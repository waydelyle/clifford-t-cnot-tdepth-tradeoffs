"""chainfloor.py bench circuit K D [secs]: CX floor of a frozen signature, split over all Hadamard chains (Theorem 5 enumeration).
For one chain (V_0..V_h) every row at a cut between event i-1 and event i lies in V_i, and the row created by event i is outside W_i.
These linear facts are added as clauses to the all-steps-free instance, one instance per chain. All UNSAT => floor K+1 (at depth <= D if D > 0)."""
import sys
from pathlib import Path
_REPO = Path(__file__).resolve().parent.parent
if str(_REPO / "verification") not in sys.path:
    sys.path.insert(0, str(_REPO / "verification"))
import lns; from lns import *; from full import full; import flags as FP
def dual(V, N):
    """basis of functionals vanishing on span V, sparse as possible (reduced echelon)"""
    R = []; piv = []
    for v in V:
        for r, p in zip(R, piv):
            if v >> p & 1: v ^= r
        if not v: continue
        p = v.bit_length() - 1; R = [r ^ v if r >> p & 1 else r for r in R]; R.append(v); piv.append(p)
    return [(1 << f) | sum(1 << p for r, p in zip(R, piv) if r >> f & 1) for f in range(N) if f not in piv]
def instance(s, K, D, ch, touch=()):
    n, h = s["n"], s["nh"]; N = n + h; w = [("h", 0, k) for k in range(h)]; sym = not D
    F = full(s, w, K, D or K + h + 1, sym, plain=True, touch=touch); m = F.meta; dn = m["done"]
    for i in range(1, h):                              # events happen in index order
        for t in range(1, len(dn)):
            if dn[t][i] != -TR: F.add(-dn[t][i], dn[t - 1][i - 1])
    par = {}
    def parity(row, e):
        a = -TR
        for j in bits(e): a = F.xor2(a, row[j])
        return a
    for i, V in enumerate(ch):
        E = dual(V, N)
        for t, M in enumerate(m["cuts"]):
            g = ([-dn[t][i - 1]] if i else []) + ([dn[t][i]] if i < h else [])
            if TR in g: continue
            for row in M:
                for e in E: F.add(*g, -parity(row, e))
        if i < h:
            W = FP.span(inter(V, ch[i + 1])); e = next(e for e in dual(W, N) if any((v & e).bit_count() & 1 for v in ch[i + 1]))
            for hh, X in m["fresh"]:
                if i in hh: F.add(-hh[i], parity(X, e))
    return F
from realise import inter
if __name__ == "__main__":
    b, p, K, D = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); lim = int(sys.argv[5]); s, w, g = load(p); C = list(FP.chains(s)); sh, ns = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (0, 1); print("chains", len(C), flush=True)
    for i, ch in list(enumerate(C))[sh::ns]:
        F = instance(s, K, D, ch); t = time.time(); st, m = run(F, f"cf{i}", lim, 1); print(i, st, "%.1fs" % (time.time() - t), F.nv, len(F.cl), flush=True)

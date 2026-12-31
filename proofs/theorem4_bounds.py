#!/usr/bin/env python3
"""Theorem 4: exact algebraic lower bounds for the 16 canonical Feynman/Nam benchmarks. Standard library, integers only.

Every number carries its scope. There are two scopes and they must never be mixed.

UNCONDITIONAL (any exact original-width Clifford+T circuit, any number of H, any global phase):
  U1 CNOT, connectivity: outputs that depend on inputs force wires into one tensor component; k wires need k-1 CNOTs.
  U2 CNOT, wire Schmidt: one CNOT across the cut {i}|rest makes the reduced Choi operator of wire i flat of rank 2.
     Rank 1 -> 0, flat rank 2 -> at least 1, anything else -> at least 2. CX >= ceil(sum/2).
  U3 T-count, unitary stabilizer nullity: each T raises 2n - log2 #{P : U P U^ is Pauli} by at most one
     (Beverland, Campbell, Howard, Kliuchnikov 2020; Jiang, Wang 2023).
  U4 T-depth: ceil(U3 / n).
FIXED WITNESS SIGNATURE (freeze the sum-over-paths variables, one per H, of a named witness circuit):
  F1 T-count, contraction rank with isotropy: S = sum p^3 over F2, r = rank of v -> S(v,.,.), g = rank(S_iij).
     Any A with the same S has rank A >= r and rank(A A^T) = g, so N >= 2r - g, and N >= 2r + 1 if g = 0 < r.
  F2 T-count, selector partition: additionally every odd parity holds at most one of a declared set of path bits.
  F3 T-depth, Edmonds: exact max over A of ceil(|A| / rank A), with the violating set and a matching partition.
  F4 T-depth, causal windows: an H consuming a label that holds v comes after open(v), the H creating v. If v is absent
     from the outputs it can only leave the register through an H consuming a label that holds v. When one such H is
     forced after all the others, call it kill(v); otherwise kill(v) is undefined and unused. A parity holding v is paid
     after open(v) and before kill(v). For a forced chain e0 < e1 < ... the parities forced into the windows
     (e_i, e_i+1) use disjoint layers, so their Edmonds numbers add. Fixed odd parities, H labels and output labels.
  F5 CNOT, label exposure: a CNOT creates one wire label. Labels needed by T, by H inputs or by outputs and absent from
     the initial and H-fresh labels must each be paid. Fixed odd parities and fixed H input and output labels.
  F6 CNOT, rank_F2(M - I) summed over the H-free sections. Fixed section operators, in the witness gate order.
  F7 T-depth, ceil(T / n) at the witness T-count (this one needs only the T-count, not the signature).
"""
import sys
sys.dont_write_bytecode = True
import argparse, hashlib, json, re
from pathlib import Path
from fractions import Fraction
LAB = Path(__file__).resolve().parent.parent
_VERIF_DIR = str(LAB / "verification")
if _VERIF_DIR not in sys.path:
    sys.path.insert(0, _VERIF_DIR)
from release_guard import parse_strict_json, read_regular_file_bytes

THEOREM4_SCOPES_DOC = (
    "Theorem 4: exact algebraic lower bounds for the 16 canonical Feynman/Nam benchmarks. "
    "Two scopes: UNCONDITIONAL (U1-U4: connectivity, wire Schmidt, stabilizer nullity, T-depth) "
    "and FIXED WITNESS SIGNATURE (F1-F7: isotropy, selector, Edmonds, causal windows, label exposure, "
    "section rank, witness T-count)."
)
BENCH = ["mod5_4", "tof_3", "barenco_tof_3", "tof_4", "barenco_tof_4", "mod_mult_55", "tof_5", "barenco_tof_5", "vbe_adder_3", "mod_red_21", "gf2^4_mult", "rc_adder_6", "csla_mux_3", "gf2^5_mult", "tof_10", "barenco_tof_10"]
pc = int.bit_count

# ---------- F2 linear algebra on integer bit vectors ----------
class Basis:
    def __init__(s, vs=()):
        s.b = {}
        for v in vs: s.add(v)
    def red(s, v):
        while v:
            h = v.bit_length()
            if h not in s.b: return v
            v ^= s.b[h]
        return 0
    def add(s, v):
        v = s.red(v)
        if v: s.b[v.bit_length()] = v
        return bool(v)
    def __len__(s): return len(s.b)
def rank(vs): return len(Basis(vs))
def bits(v):
    while v:
        l = v & -v; yield l.bit_length() - 1; v ^= l

# ---------- parsing ----------
_RE_TD_NAME = re.compile(r"\A.+_td([0-9]+)\.qasm\Z")
_RE_WIRE_ARG = re.compile(r"\A[A-Za-z_][A-Za-z0-9_]*\[([0-9]+)\]\Z")


def read_qc(p):
    v, g, on = None, [], False
    for l in p.read_text(encoding="ascii").split("\n"):
        t = l.split("#")[0].split()
        if not t: continue
        if t[0] == ".v": v = {x: i for i, x in enumerate(t[1:])}
        elif t[0] == "BEGIN": on = True
        elif t[0] == "END": on = False
        elif on:
            w = tuple(v[x] for x in t[1:])
            if len(set(w)) != len(w):
                raise ValueError(f"Duplicate wires in .qc line: {l!r}")
            k = {"H": "h", "X": "x"}.get(t[0]) or (("x", "cx", "ccx")[len(w) - 1] if t[0] in ("tof", "cnot") else ("z", "cz", "ccz")[len(w) - 1] if t[0] in ("Z", "Zd") else None)
            if not k:
                raise ValueError(f"Unsupported .qc gate line: {l!r}")
            g.append((k, *w))
    return len(v), g
def read_qasm(p):
    n, g = None, []
    for l in p.read_text(encoding="ascii").split("\n"):
        l = l.split("//")[0].strip().rstrip(";")
        if not l or l.startswith(("OPENQASM", "include")): continue
        op, a = l.split(None, 1)
        w_list = []
        for tok in a.split(","):
            mw = _RE_WIRE_ARG.fullmatch(tok.strip())
            if mw is None:
                raise ValueError(f"Malformed wire operand {tok!r} in {l!r}")
            w_list.append(int(mw.group(1)))
        w = tuple(w_list)
        if op == "qreg": n = w[0]
        else:
            if op not in ("cx", "h", "t", "tdg", "s", "sdg", "x", "y", "z"):
                raise ValueError(f"Unsupported gate op: {op!r}")
            g.append((op, *w))
    return n, g

# ---------- reference map as F2 polynomials (all reference phases are signs) ----------
def mul(a, b):
    o = set()
    for x in a:
        for y in b: o ^= {x | y}
    return o
def reference_map(n, g):
    w = [{1 << i} for i in range(n)]; Q = set(); nv = n
    for op, *q in g:
        if op == "x": w[q[0]] = w[q[0]] ^ {0}
        elif op == "cx": w[q[1]] = w[q[1]] ^ w[q[0]]
        elif op == "ccx": w[q[2]] = w[q[2]] ^ mul(w[q[0]], w[q[1]])
        elif op in ("z", "cz", "ccz"):
            t = {0}
            for i in q: t = mul(t, w[i])
            Q ^= t
        else: v = 1 << nv; nv += 1; Q ^= {m | v for m in w[q[0]]}; w[q[0]] = {v}
    live = set(range(n, nv))
    while live:
        for u in sorted(live):
            ub = 1 << u
            if any(m & ub for p in w for m in p): continue
            f = {m ^ ub for m in Q if m & ub}
            piv = next((z for z in sorted(live) if z != u and (1 << z) in f and all(m == 1 << z or not m >> z & 1 for m in f)), None)
            if piv is None: continue
            zb = 1 << piv; rep = f ^ {zb}
            def sub(p):
                o = set()
                for m in p: o ^= mul({m ^ zb}, rep) if m & zb else {m}
                return o
            Q = sub({m for m in Q if not m & ub}); w = [sub(p) for p in w]; live -= {u, piv}; break
        else: raise SystemExit("reference path sum did not close")
    if Q - {0}:
        raise RuntimeError("reference has a nonconstant phase")
    return w

# ---------- unconditional bounds ----------
def tables(n, w):
    N = 1 << n; full = (1 << N) - 1; var = []
    for i in range(n):
        s = 1 << i; t = ((1 << s) - 1) << s; k = 2 * s
        while k < N: t |= t << k; k *= 2
        var.append(t)
    out = []
    for p in w:
        t = 0
        for m in p:
            a = full
            for i in bits(m): a &= var[i]
            t ^= a
        out.append(t)
    return full, var, out
def ratrank(M):
    M = [[Fraction(x) for x in r] for r in M]; k = 0
    for c in range(len(M)):
        p = next((r for r in range(k, len(M)) if M[r][c]), None)
        if p is None: continue
        M[k], M[p] = M[p], M[k]
        for r in range(k + 1, len(M)):
            f = M[r][c] / M[k][c]; M[r] = [a - f * b for a, b in zip(M[r], M[k])]
        k += 1
    return k
def unconditional(n, w):
    full, var, F = tables(n, w); par = list(range(n))
    def find(i):
        while par[i] != i: i = par[i]
        return i
    for j, p in enumerate(w):
        for m in p:
            for i in bits(m): par[find(i)] = find(j)
    comp = {}
    for i in range(n): comp.setdefault(find(i), []).append(i)
    conn = sum(len(c) - 1 for c in comp.values()); dem = []; info = []
    for i in range(n):
        lo = full ^ var[i]; s = 1 << i                       # rest inputs indexed by positions with x_i = 0
        eq = lo
        for j in range(n):
            if j != i: eq &= ~(F[j] ^ (F[j] >> s))
        f0, f1 = F[i] & lo, (F[i] >> s) & lo; c = [[lo & ~f0, f0], [lo & ~f1, f1]]
        G = [[0] * 4 for _ in range(4)]
        for a in range(2):
            G[a][a] = pc(c[0][a]); G[2 + a][2 + a] = pc(c[1][a])
            for b in range(2): G[a][2 + b] = G[2 + b][a] = pc(eq & c[0][a] & c[1][b])
        r = ratrank(G); tr = sum(G[k][k] for k in range(4))
        flat = all(r * sum(G[a][k] * G[k][b] for k in range(4)) == tr * G[a][b] for a in range(4) for b in range(4))
        d = 0 if r == 1 else 1 if r == 2 and flat else 2
        dem.append(d); info.append(dict(wire=i, operator_schmidt_rank=r, flat=flat, min_cnots_touching=d))
    # Paulis kept Pauli: Z^b with b.x affine in f(x), X^a with f(x+a)+f(x) constant
    nl = [{m for m in p if pc(m) > 1} for p in w]; mons = {m: k for k, m in enumerate(sorted(set().union(*nl)))}
    dimZ = n - rank([sum(1 << mons[m] for m in p) for p in nl])
    val = [0] * (1 << n)
    for j, t in enumerate(F):
        b = t.to_bytes(((1 << n) + 7) // 8, "little"); jb = 1 << j
        for k, y in enumerate(b):
            while y: l = y & -y; val[8 * k + l.bit_length() - 1] |= jb; y ^= l
    if len(set(val)) != (1 << n):
        raise RuntimeError("reference is not a bijection")
    probes = [(37 * k * k + 11 * k + 5) % (1 << n) for k in range(1, 9)]; A = Basis()
    for a in range(1, 1 << n):
        c = val[a] ^ val[0]
        if all(val[x ^ a] ^ val[x] == c for x in probes) and A.red(a):
            if all(val[x ^ a] ^ val[x] == c for x in range(1 << n)): A.add(a)
    nu = 2 * n - dimZ - len(A); sch = -(-sum(dem) // 2)
    return dict(components=sorted(comp.values()), cx_connectivity=conn, cx_wire_schmidt=sch, cx=max(conn, sch), wire_data=info, pauli_z_dim=dimZ, pauli_x_dim=len(A), t_count=nu, t_depth=-(-nu // n))

# ---------- fixed-signature bounds ----------
def trace(n, g):
    rows = [1 << i for i in range(n)]; nv = n; T = {}; H = []; sec = []; start = rows[:]; hist = []; cx = 0; nt = 0
    for op, *q in g:
        if op == "cx": rows[q[1]] ^= rows[q[0]]; cx += 1
        elif op in ("t", "tdg"): T[rows[q[0]]] = T.get(rows[q[0]], 0) + 1; nt += 1
        elif op == "h":
            sec.append((start, rows[:])); old = rows[q[0]]; rows[q[0]] = 1 << nv; H.append((old, nv, rows[:])); nv += 1; start = rows[:]
    sec.append((start, rows[:]))
    return dict(rows=rows, T=T, H=H, sec=sec, nv=nv, cx=cx, t=nt)
def edmonds(P):
    """Matroid partition. Returns (k, classes, violator A) with |A| > (k-1) rank A, so k is exact."""
    k = max(1, -(-len(P) // max(1, rank(P)))); cls = [[] for _ in range(k)]; cert = list(P)
    for e in P:
        while True:
            prev = {e: None}; Q = [e]; done = False
            for x in Q:
                for i, c in enumerate(cls):
                    if x in c: continue
                    if Basis(c).red(x):
                        while x is not None:
                            up = prev[x]
                            for d in cls:
                                if x in d: d.remove(x); j = d; break
                            else: j = None
                            c.append(x); c = j; x = up
                        done = True; break
                    for y in c:
                        if y not in prev and Basis([z for z in c if z != y]).red(x): prev[y] = x; Q.append(y)
                if done: break
            if done: break
            cert = list(prev); cls.append([]); k += 1
    if not (sorted(x for c in cls for x in c) == sorted(P) and all(rank(c) == len(c) for c in cls)):
        raise RuntimeError("Edmonds partition validity check failed")
    if not (k == 1 or -(-len(cert) // rank(cert)) >= k):
        raise RuntimeError("Edmonds violator certificate check failed")
    return k, cls, cert
def signature(P, nv):
    """S as slices: slice i is the symmetric matrix sum p p^T over p with bit i, flattened to an integer."""
    S = []
    for i in range(nv):
        M = [0] * nv
        for p in P:
            if p >> i & 1:
                for a in bits(p): M[a] ^= p
        S.append(M)
    return S
def flat(M, nv): return sum(r << (nv * a) for a, r in enumerate(M))
def selector_bound(P, S, nv, sel, G):
    """Class s has even length and even rows when S_sss = S_ssi = 0, so its length is >= rank B_s + 2. The ordinary class
    has Gram matrix (A A^T restricted) + sum B_s, fixed by S; length >= its rank, plus one if it is alternating and nonzero."""
    if any(pc(p & sel) > 1 for p in P): return None
    rest = ~sel; tot = 0; B0 = [0 if sel >> a & 1 else G[a] & rest for a in range(nv)]; parts = []
    for s in bits(sel):
        B = [r & rest if not sel >> a & 1 else 0 for a, r in enumerate(S[s])]
        if S[s][s]: return None                                     # S_ssi for every i, including i = s
        if any(B[a] >> a & 1 for a in range(nv)):
            raise RuntimeError("Selector diagonal invariant S_sii == S_ssi violated")
        r = rank(B); B0 = [x ^ y for x, y in zip(B0, B)]; lo = r + 2 if r else 0; tot += lo; parts.append([s, r, lo])
    r0 = rank(B0); alt = not any(B0[a] >> a & 1 for a in range(nv)); tot += r0 + (1 if r0 and alt else 0)
    return tot, parts, r0
def fixed(n, g):
    t = trace(n, g); nv = t["nv"]; P = sorted(p for p, m in t["T"].items() if m & 1); S = signature(P, nv)
    r = rank([flat(M, nv) for M in S]); g_ = rank([sum((S[i][i] >> j & 1) << j for j in range(nv)) for i in range(nv)])
    gram = [0] * nv
    for p in P:
        for a in bits(p): gram[a] ^= p
    if g_ != rank(gram):
        raise RuntimeError("Gram rank consistency check failed")
    F1 = 2 * r + 1 if g_ == 0 and r else 2 * r - g_
    # F2: choose path bits as selectors, best of deterministic greedy completions
    best = None
    if True:
        hv = [v for v in range(n, nv) if any(p >> v & 1 for p in P) and not S[v][v]]; clash = {v: {u for u in hv if u != v and any(p >> v & 1 and p >> u & 1 for p in P)} for v in hv}; gain = {v: rank(S[v]) for v in hv}
        def grow(first, keys):
            s = [first]
            for v in sorted(hv, key=keys):
                if v not in s and not any(u in clash[v] for u in s): s.append(v)
            return s
        cand = [grow(f, k) for f in hv for k in (lambda v: (len(clash[v]), -gain[v], v), lambda v: (-gain[v], len(clash[v]), v), lambda v: v)]
        for s in cand:
            for _ in range(2 * len(s) + 1):
                m = sum(1 << v for v in s); b = selector_bound(P, S, nv, m, gram)
                if b and (best is None or b[0] > best[0]): best = (b[0], sorted(s), b[1], b[2])
                alt = [(selector_bound(P, S, nv, m ^ (1 << v), gram) or (0,))[0] for v in s] if len(s) > 1 else []
                if not alt or max(alt) <= (b[0] if b else 0): break
                s.pop(alt.index(max(alt)))
    k, cls, cert = edmonds(P)
    H = t["H"]; F4, F4w = windows(n, nv, t, P)
    free = {1 << i for i in range(nv)}; need = set(P) | {o for o, _, _ in H} | set(t["rows"])
    F6 = sum(rank([a ^ b for a, b in zip(coords(s), coords_of(s, e))]) for s, e in t["sec"])
    return dict(cx=t["cx"], t=t["t"], odd_parities=len(P), path_bits=nv - n, support_rank=rank(P), contraction_rank=r, gram_rank=g_, F1_t_isotropy=F1,
                F2_t_selector=best and best[0], F2_selectors=best and best[1], F2_parts=best and dict(selector_bit_rank_floor=best[2], ordinary_rank=best[3]),
                F3_td_edmonds=k, F3_violating_set=[hex(x) for x in cert], F3_rank=rank(cert), F3_partition=[[hex(x) for x in c] for c in cls],
                F4_td_chain=F4, F4_windows=F4w, F5_cx_labels=len(need - free), F6_cx_section_rank=F6, F7_td_ceil=-(-t["t"] // n), signature_sha256=hashlib.sha256(",".join(map(hex, P)).encode()).hexdigest())
CACHE = {}
def windows(n, nv, t, P):
    H = t["H"]; m = len(H); INF = m + 1                            # events: 0 start, j + 1 = H_j, m + 1 end
    key = (tuple(P), tuple((o, v) for o, v, _ in H), tuple(t["rows"]))
    if key in CACHE: return CACHE[key]
    opn = {i: 0 for i in range(n)}; opn.update({v: j + 1 for j, (_, v, _) in enumerate(H)}); kill = {}
    eat = {v: [j + 1 for j, (o, _, _) in enumerate(H) if o >> v & 1] for v in range(nv) if not any(q >> v & 1 for q in t["rows"])}
    while True:                                                    # more kills give more order, which can define more kills
        lt = [0] * (m + 2)                                         # lt[e] = events forced strictly after e
        for e in range(m + 1): lt[e] |= 1 << INF
        for e in range(1, m + 2): lt[0] |= 1 << e
        for j, (old, v, _) in enumerate(H):
            for u in bits(old):
                lt[opn[u]] |= 1 << (j + 1)
                if u in kill and kill[u] != j + 1: lt[j + 1] |= 1 << kill[u]
            if v in kill: lt[j + 1] |= 1 << kill[v]
        for e in range(m, -1, -1):                                 # the witness order is a linear extension, one sweep closes it
            for f in bits(lt[e]):
                if f <= e:
                    raise RuntimeError("Causal order is not a linear extension")
                lt[e] |= lt[f]
        new = {v: f for v, c in eat.items() if v not in kill for f in c if all(e == f or lt[e] >> f & 1 for e in c)}
        if not new: break
        kill.update(new)
    for v in range(nv): kill.setdefault(v, INF)
    aft = [0] * len(P); bef = [0] * len(P)                         # events forced before / after each parity
    for i, p in enumerate(P):
        for v in bits(p):
            for e in range(m + 2):
                if e == opn[v] or lt[e] >> opn[v] & 1: aft[i] |= 1 << e
            bef[i] |= 1 << kill[v] | lt[kill[v]]
        if aft[i] & bef[i]:
            raise RuntimeError("Causal window overlap detected")
    best = [(0, [])] + [None] * (m + 1); memo = {}
    for f in range(1, m + 2):
        c = (0, [])
        for e in range(f):
            if not lt[e] >> f & 1 or best[e] is None: continue
            A = tuple(p for i, p in enumerate(P) if aft[i] >> e & 1 and bef[i] >> f & 1)
            if A not in memo: memo[A] = edmonds(list(A))[0] if A else 0
            if best[e][0] + memo[A] > c[0]: c = (best[e][0] + memo[A], best[e][1] + [[e, f, memo[A], len(A)]])
        best[f] = c
    CACHE[key] = best[m + 1]; return best[m + 1]
def coords(s): return [1 << i for i in range(len(s))]
def coords_of(s, e):
    """Rows e written in the basis s (both span the same space inside one H-free section)."""
    B = {}
    def red(v, c):
        while v:
            h = v.bit_length()
            if h not in B: return v, c
            v ^= B[h][0]; c ^= B[h][1]
        return 0, c
    for i, v in enumerate(s):
        v, c = red(v, 1 << i)
        if not v:
            raise RuntimeError("Dependent basis row in coords_of")
        B[v.bit_length()] = (v, c)
    out = []
    for v in e:
        v, c = red(v, 0)
        if v != 0:
            raise RuntimeError("Target row outside section span in coords_of")
        out.append(c)
    return out

def run(b):
    n, g = read_qc(LAB / "benchmarks/qc" / (b + ".qc")); w = reference_map(n, g); U = unconditional(n, w); W = []
    for p in sorted((LAB / "circuits").glob(b + "_cx*.qasm")):
        m, c = read_qasm(p)
        if m != n:
            raise RuntimeError(f"Qubit count mismatch in {p}: {m} != {n}")
        f = fixed(n, c)
        m_td = _RE_TD_NAME.fullmatch(p.name)
        if m_td is None:
            raise ValueError(f"Unexpected circuit filename: {p.name}")
        td = int(m_td.group(1)); W.append(dict(file=f"circuits/{p.name}", sha256=hashlib.sha256(p.read_bytes()).hexdigest(), td=td, **f))
        if not (f["t"] >= U["t_count"] and f["cx"] >= max(U["cx"], f["F5_cx_labels"], f["F6_cx_section_rank"]) and td >= max(U["t_depth"], f["F3_td_edmonds"], f["F4_td_chain"], f["F7_td_ceil"]) and f["odd_parities"] >= max(f["F1_t_isotropy"], f["F2_t_selector"] or 0)):
            raise RuntimeError(f"Lower bound consistency check failed for {p}")
    return dict(benchmark=b, qubits=n, reference_qc_sha256=hashlib.sha256((LAB / "benchmarks/qc" / (b + ".qc")).read_bytes()).hexdigest(), unconditional=U, witnesses=W)
if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("bench", nargs="*"); ap.add_argument("--part-dir", default=str(Path(__file__).resolve().parent / "work")); ap.add_argument("--merge", action="store_true"); a = ap.parse_args()
    D = Path(a.part_dir)
    if a.merge:
        R = [
            parse_strict_json(
                read_regular_file_bytes(D / f"t4_{b}.json", max_bytes=32 * 1024 * 1024),
                f"t4_{b}.json",
                max_bytes=32 * 1024 * 1024,
                max_depth=32,
            )
            for b in BENCH
        ]
        O = Path(__file__).resolve().parent
        script_bytes = read_regular_file_bytes(Path(__file__), max_bytes=16 * 1024 * 1024)
        payload = json.dumps(
            dict(
                scopes=THEOREM4_SCOPES_DOC,
                script_sha256=hashlib.sha256(script_bytes).hexdigest(),
                benchmarks=R,
            ),
            indent=1,
            allow_nan=False,
        ) + "\n"
        (O / "theorem4_bounds.json").write_text(payload, encoding="utf-8")
        for r in R:
            u = r["unconditional"]; print(f"{r['benchmark']:15s} n={r['qubits']:2d} | ANY CIRCUIT cx>={u['cx']} (conn {u['cx_connectivity']}, schmidt {u['cx_wire_schmidt']}) t>={u['t_count']} td>={u['t_depth']}")
            for q in r["witnesses"]: print(f"    {q['file'].split('/')[0][8:]:5s} ({q['cx']},{q['t']},{q['td']})  T: iso {q['F1_t_isotropy']} (r={q['contraction_rank']}, g={q['gram_rank']}) sel {q['F2_t_selector']}  Td: edmonds {q['F3_td_edmonds']} chain {q['F4_td_chain']} ceil {q['F7_td_ceil']}  CX: labels {q['F5_cx_labels']} rank {q['F6_cx_section_rank']}")
    else:
        for b in a.bench or BENCH:
            (D / f"t4_{b}.json").write_text(json.dumps(run(b), allow_nan=False), encoding="utf-8")
            print(b, "ok", flush=True)

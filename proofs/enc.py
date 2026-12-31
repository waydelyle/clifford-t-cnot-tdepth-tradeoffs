"""CNF encoder for layered {CNOT, diag Clifford+T, H} circuits.
Rows of an F2 matrix are the linear functional carried by each wire.  A model has
  ncol columns, start rows, a list of H events (each a row-replacement rule) and a final requirement.
Steps: each step is a CNOT, an H event, or a no-op (so the bound is '<= K CNOTs').
T-layer flags L[t] (at most D of them) mark times at which T gates may act; every odd parity must
equal some wire row at a flagged time.  All other phase conditions are dropped, so UNSAT is a valid lower bound."""
import sys
sys.dont_write_bytecode = True
import itertools, subprocess, time, hashlib, json, os
from pathlib import Path
HERE = Path(__file__).resolve().parent
class CNF:
    def __init__(s): s.nv = 0; s.cl = []
    def new(s): s.nv += 1; return s.nv
    def add(s, *c): s.cl.append(c)
    def amo(s, xs):
        for i in range(len(xs)):
            for j in range(i): s.add(-xs[i], -xs[j])
    def exactly1(s, xs): s.add(*xs); s.amo(xs)
    def atmost(s, xs, k):  # sequential counter
        if k >= len(xs): return
        if k == 0:
            for x in xs: s.add(-x)
            return
        prev = None
        for i, x in enumerate(xs):
            cur = [s.new() for _ in range(k)]
            s.add(-x, cur[0])
            if prev:
                for j in range(k): s.add(-prev[j], cur[j])
                for j in range(1, k): s.add(-x, -prev[j - 1], cur[j])
                s.add(-x, -prev[k - 1])
            prev = cur
    def write(s, path, comments=()):
        with open(path, "w") as f:
            for c in comments: f.write("c " + c + "\n")
            f.write(f"p cnf {s.nv} {len(s.cl)}\n")
            f.write("".join(" ".join(map(str, c)) + " 0\n" for c in s.cl))

def encode(n, ncol, start, final, parities, K, D, hev=(), symbreak=True, quad=None, care=None):
    """hev: list of dict(set={col:val}, zero_others=[cols]) ; new row columns not in 'set' are free.
    final: list of (wire, {col: val}) partial row requirements. start: list of row masks."""
    F = CNF(); S = K + len(hev)
    M = [[[F.new() for _ in range(ncol)] for _ in range(n)] for _ in range(S + 1)]
    for i in range(n):
        for j in range(ncol): F.add(M[0][i][j] if start[i] >> j & 1 else -M[0][i][j])
    C, T, NOP, HV = [], [], [], []
    for t in range(S):
        c = [F.new() for _ in range(n)]; g = [F.new() for _ in range(n)]   # control one-hot, target one-hot
        nop = F.new(); hv = [[F.new() for _ in range(n)] for _ in hev]
        allh = [x for h in hv for x in h]
        F.exactly1(c + [nop] + allh)          # a step is a CNOT (some control), a no-op or an H event
        F.exactly1(g + [nop] + allh)
        for i in range(n): F.add(-c[i], -g[i])
        x = [F.new() for _ in range(ncol)]
        for j in range(ncol):
            for a in range(n):
                F.add(-c[a], -M[t][a][j], x[j]); F.add(-c[a], M[t][a][j], -x[j])
            for i in range(n):
                p, q = M[t][i][j], M[t + 1][i][j]
                F.add(-g[i], -p, -x[j], -q); F.add(-g[i], -p, x[j], q); F.add(-g[i], p, -x[j], q); F.add(-g[i], p, x[j], -q)
                keep = [g[i]] + [h[i] for h in hv]
                F.add(-p, q, *keep); F.add(p, -q, *keep)
        for e, h in enumerate(hv):
            for i in range(n):
                for j, v in hev[e]["set"].items(): F.add(-h[i], M[t + 1][i][j] if v else -M[t + 1][i][j])
                for j in hev[e]["zero_others"]:
                    for k in range(n):
                        if k != i: F.add(-h[i], -M[t][k][j])
        C.append(c); T.append(g); NOP.append(nop); HV.append(hv)
    for e in range(len(hev)):
        F.exactly1([x for t in range(S) for x in HV[t][e]])
        if e:   # order of H events
            for t in range(S):
                for x in HV[t][e]: F.add(-x, *[y for u in range(t) for y in HV[u][e - 1]])
    if symbreak:  # sound: no-ops can be pushed to the end
        for t in range(S - 1): F.add(-NOP[t], NOP[t + 1])
    for i, req in final:
        for j, v in req.items(): F.add(M[S][i][j] if v else -M[S][i][j])
    L = [F.new() for _ in range(S + 1)]
    F.atmost(L, D)
    if symbreak:
        # sound: identical consecutive CNOTs with nothing between cancel to fewer CNOTs + no-ops only if no layer is flagged between
        pass
    cov = []
    for p in parities:
        ors = []
        for t in range(S + 1):
            for i in range(n):
                z = F.new(); ors.append(z); F.add(-z, L[t])
                for j in range(ncol): F.add(-z, M[t][i][j] if p >> j & 1 else -M[t][i][j])
        F.add(*ors); cov.append(ors)
    if quad is not None:
        # exact Clifford remainder: sum_t s_t r_t^r_t + sum_H (new^old) == quad  (off-diagonal F2 pairs)
        pairs = [(j, k) for j in range(ncol) for k in range(j + 1, ncol)]
        acc = {pq: None for pq in pairs}; Sg = []
        def and2(a, b):
            z = F.new(); F.add(-z, a); F.add(-z, b); F.add(z, -a, -b); return z
        def xor2(a, b):
            z = F.new(); F.add(-z, a, b); F.add(-z, -a, -b); F.add(z, -a, b); F.add(z, a, -b); return z
        for t in range(S):
            act = []
            for i in range(n):
                z = F.new(); act.append(z); src = [T[t][i]] + [h[i] for h in HV[t]]
                for q in src: F.add(-q, z)
                F.add(-z, *src)
            Nw = [F.new() for _ in range(ncol)]; Od = [F.new() for _ in range(ncol)] if hev else None
            for j in range(ncol):
                for i in range(n):
                    F.add(-act[i], -M[t + 1][i][j], Nw[j]); F.add(-act[i], M[t + 1][i][j], -Nw[j])
                    if hev: F.add(-act[i], -M[t][i][j], Od[j]); F.add(-act[i], M[t][i][j], -Od[j])
            sg = F.new(); Sg.append(sg)          # S gate (mod Z) on the freshly produced parity (after a CNOT or an H)
            isc = [x for x in C[t]]
            F.add(-NOP[t], -sg)
            SN = [and2(sg, Nw[j]) for j in range(ncol)]
            hh = None
            if hev:
                hh = F.new(); allh = [y for x in HV[t] for y in x]
                for y in allh: F.add(-y, hh)
                F.add(-hh, *allh)
                HN = [and2(hh, Nw[j]) for j in range(ncol)]
            for j, k in pairs:
                term = and2(SN[j], Nw[k])
                if hev:
                    e = xor2(and2(HN[j], Od[k]), and2(HN[k], Od[j])); term = xor2(term, e)   # an S on the fresh row of an H event is allowed
                acc[j, k] = term if acc[j, k] is None else xor2(acc[j, k], term)
        for j, k in pairs:
            if S and (care is None or (j, k) in care): F.add(acc[j, k] if (j, k) in quad else -acc[j, k])
    F.meta = dict(M=M, C=C, T=T, NOP=NOP, HV=HV, L=L, S=S)
    return F

def decode(F, model, n, ncol):
    v = set(x for x in model if x > 0); m = F.meta; w = []
    rows = lambda t: [sum(1 << j for j in range(ncol) if m["M"][t][i][j] in v) for i in range(n)]
    for t in range(m["S"] + 1):
        if m["L"][t] in v: w.append(("layer", rows(t)))
        if t == m["S"]: break
        if m["NOP"][t] in v: continue
        for e, h in enumerate(m["HV"][t]):
            for i in range(n):
                if h[i] in v: w.append(("h", i, rows(t + 1)[i]))
        c = [i for i in range(n) if m["C"][t][i] in v]; g = [i for i in range(n) if m["T"][t][i] in v]
        if c: w.append(("cx", c[0], g[0]))
    return w

def solve(F, name, proof=True, limit=None, comments=()):
    d = HERE.parent / "work"; cnf = d / f"{name}.cnf"; F.write(cnf, comments); prf = d / f"{name}.lrat"
    cmd = ["nice", "-n", "15", "/opt/homebrew/bin/cadical", "-q"] + (["-t", str(limit)] if limit else []) + (["--lrat", "--no-binary"] if proof else []) + [str(cnf)] + ([str(prf)] if proof else [])
    t = time.time(); r = subprocess.run(cmd, capture_output=True, text=True); dt = time.time() - t
    st = {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNKNOWN")
    model = [int(x) for l in r.stdout.split("\n") if l.startswith("v") for x in l.split()[1:]]
    return st, model, dt, cnf, prf

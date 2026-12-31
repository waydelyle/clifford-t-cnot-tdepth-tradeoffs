"""SAT large-neighbourhood search on exact CNOT/H words. One incumbent word; a window of consecutive steps is freed, everything else keeps
its gate operands (rows behind the window stay symbolic).  Constraints: final rows, every odd label on a flagged cut, at most D flagged cuts,
exact alternating residue (S on any produced row), H events keep their path variable with a free linear offset.  A model is an exact circuit
up to Z/S bookkeeping, which finish() solves over F2.  Only the frozen verifier decides."""
import sys
sys.dont_write_bytecode = True
import random, subprocess, time, os
from sig import *
from collections import defaultdict
TR = 1
class B:
    def __init__(s): s.nv = 1; s.cl = [(1,)]; s.h = {}
    def new(s): s.nv += 1; return s.nv
    def add(s, *c):
        o = []
        for x in c:
            if x == TR: return
            if x != -TR: o.append(x)
        s.cl.append(tuple(o))
    def xor2(s, a, b):
        if a == TR: return -b
        if a == -TR: return b
        if b == TR: return -a
        if b == -TR: return a
        if a == b: return -TR
        if a == -b: return TR
        sg = (a < 0) ^ (b < 0); a, b = sorted((abs(a), abs(b))); z = s.h.get(("x", a, b))
        if z is None:
            z = s.h["x", a, b] = s.new(); s.cl += [(-z, a, b), (-z, -a, -b), (z, -a, b), (z, a, -b)]
        return -z if sg else z
    def and2(s, a, b):
        if a == TR: return b
        if b == TR: return a
        if -TR in (a, b) or a == -b: return -TR
        if a == b: return a
        a, b = sorted((a, b)); z = s.h.get(("a", a, b))
        if z is None: z = s.h["a", a, b] = s.new(); s.cl += [(-z, a), (-z, b), (z, -a, -b)]
        return z
    def amo(s, xs):
        for i in range(len(xs)):
            for j in range(i): s.add(-xs[i], -xs[j])
    def atmost(s, xs, k):
        c = sum(x == TR for x in xs); xs = [x for x in xs if abs(x) != TR]; k -= c
        if k < 0: s.cl.append(()); return
        if k >= len(xs): return
        prev = None
        for x in xs:
            if k == 0: s.add(-x); continue
            cur = [s.new() for _ in range(k)]; s.add(-x, cur[0])
            if prev:
                for j in range(k): s.add(-prev[j], cur[j])
                for j in range(1, k): s.add(-x, -prev[j - 1], cur[j])
                s.add(-x, -prev[k - 1])
            prev = cur
    def xorsum0(s, xs, rhs):
        a = -TR
        for x in xs: a = s.xor2(a, x)
        s.add(a if rhs else -a)
def build(n, h, rows, T, Q, word, lo, hi, K, D, act=None, tight=False, forbid=(), anyoff=False, plain=False, touch=()):
    """word: list of ('cx',c,t) | ('h',w,k) (k = path index). window [lo,hi) is replaced by K CNOT slots plus the same H set, any order."""
    act = list(act) if act is not None else list(range(n)); idle = [i for i in range(n) if i not in act]
    F = B(); N = n + h; ev = [w[2] for w in word[lo:hi] if w[0] == "h"]
    M = [[TR if j == i else -TR for j in range(N)] for i in range(n)]
    done = [-TR] * h; cuts = [M]; S = []; HT = []; meta = []; dn = [done[:]]; fresh = []; tot = lo + K + len(ev) + len(word) - hi
    seq = word[:lo] + [None] * (K + len(ev)) + word[hi:]; opsv = []; nops = []
    evdone = {k: [] for k in ev}
    for st, w in enumerate(seq):
        P = M; M = [r for r in P]
        if w is not None and w[0] == "cx":
            M[w[2]] = [F.xor2(a, b) for a, b in zip(P[w[2]], P[w[1]])]; S.append((F.new(), M[w[2]])); meta.append(w)
        elif w is not None:
            i, k = w[1], w[2]; off = [F.new() for _ in range(n)] + [(-TR if done[f] == -TR else F.new()) for f in range(h)]
            for f in range(h):
                if abs(off[n + f]) != TR: F.add(-off[n + f], done[f])
            if st < lo or tight: off = [TR if gauge[k] >> j & 1 else -TR for j in range(N)]
            off[n + k] = TR; HT.append((P[i], off)); M[i] = off; S.append((F.new(), off)); done = done[:]; done[k] = TR; meta.append(w)
        else:
            c = [F.new() for _ in range(n)]; g = [F.new() for _ in range(n)]; nop = F.new(); hv = {k: [F.new() for _ in range(n)] for k in ev}
            allh = [x for k in ev for x in hv[k]]
            for x in (c, g): F.add(*x, nop, *allh); F.amo(x + [nop] + allh)
            for i in idle:
                for x in [c[i], g[i]] + [hv[k][i] for k in ev]: F.add(-x)
            for a, b in forbid: F.add(-c[a], -g[b])
            for i in range(n): F.add(-c[i], -g[i])
            if nops: F.add(-nops[-1], nop)
            nops.append(nop); X = [F.new() for _ in range(N)]; nd = done[:]; hh = {}
            for j in range(N):
                for a in act: F.add(-c[a], -P[a][j], X[j]); F.add(-c[a], P[a][j], -X[j])
            if ev:
                H = F.new(); F.add(-H, *allh); O = [F.new() for _ in range(N)]
                for x in allh: F.add(-x, H)
                for k in ev:
                    hk = F.new(); hh[k] = hk; F.add(-hk, *hv[k])
                    for x in hv[k]: F.add(-x, hk)
                    F.add(-hk, -done[k]) if done[k] != -TR else None
                    (None if plain else F.add(-hk, X[n + k])); d2 = F.new(); F.add(-d2, done[k], hk); F.add(d2, -done[k]); F.add(d2, -hk); nd[k] = d2
                for f in range(h if not anyoff else 0):              # offsets only on variables already created
                    F.add(-H, -X[n + f], nd[f])
                for i in act:
                    for k in ev:
                        for j in range(N): F.add(-hv[k][i], -P[i][j], O[j]); F.add(-hv[k][i], P[i][j], -O[j])
                HT.append(([F.and2(H, x) for x in O], X))
            for i in act:
                hi_ = [hv[k][i] for k in ev]; R = []
                for j in range(N):
                    p, q = P[i][j], F.new(); R.append(q)
                    F.add(-g[i], -p, -X[j], -q); F.add(-g[i], -p, X[j], q); F.add(-g[i], p, -X[j], q); F.add(-g[i], p, X[j], -q)
                    for x in hi_: F.add(-x, -X[j], q); F.add(-x, X[j], -q)
                    F.add(-p, q, g[i], *hi_); F.add(p, -q, g[i], *hi_)
                M[i] = R
            NR = [F.new() for _ in range(N)]     # produced row
            for i in act:
                for j in range(N):
                    for x in [g[i]] + [hv[k][i] for k in ev]: F.add(-x, -M[i][j], NR[j]); F.add(-x, M[i][j], -NR[j])
            sg = F.new(); F.add(-nop, -sg); S.append((sg, NR)); done = nd; meta.append(None); opsv.append((c, g, nop, hv)); fresh.append((hh, X))
        cuts.append(M); dn.append(done[:])
    for i in range(n):
        for j in range(N): F.add(M[i][j] if rows[i] >> j & 1 else -M[i][j])
    L = [F.new() for _ in cuts]; F.atmost(L, D)
    for p in T:
        ors = []
        for t, m in enumerate(cuts):
            for i in range(n):
                if False: pass
                lits = [m[i][j] if p >> j & 1 else -m[i][j] for j in range(N)]
                if -TR in lits: continue
                lits = [x for x in lits if x != TR]
                if not lits: ors.append(L[t]); continue
                z = F.new(); ors.append(z); F.add(-z, L[t])
                for x in lits: F.add(-z, x)
        F.add(*ors)
    for p in touch:                              # rows that must appear on some wire at any time (no layer needed)
        ors = []
        for m in cuts:
            for r in m:
                lits = [x if p >> j & 1 else -x for j, x in enumerate(r)]
                if -TR in lits: continue
                z = F.new(); ors.append(z); [F.add(-z, x) for x in lits if x != TR]
        F.add(*ors)
    for a in range(N):
        for b in range(a, N):
            if a == b and a < n: continue        # unit rows of inputs are free S sites
            ts = [F.and2(F.and2(s, r[a]), r[b]) for s, r in S]
            for u, v in HT:
                if a != b: ts += [F.and2(u[a], v[b]), F.and2(u[b], v[a])]
            F.xorsum0(ts, (a, b) in Q)
    F.meta = dict(cuts=cuts, S=S, L=L, seq=seq, opsv=opsv, n=n, h=h, done=dn, fresh=fresh); return F
def run(F, tag, lim, seed=0, proof=None, keep=False):
    p = O / "work" / f"{tag}_{os.getpid()}.cnf"
    with open(p, "w") as f: f.write(f"p cnf {F.nv} {len(F.cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in F.cl))
    r = subprocess.run(["nice", "-n", "15", "/opt/homebrew/bin/cadical", "-q", "-t", str(int(lim)), f"--seed={seed}", "--phase=%d" % (seed & 1), str(p)], capture_output=True, text=True)
    if not keep: p.unlink()
    return {10: "SAT", 20: "UNSAT"}.get(r.returncode, "UNK"), set(int(x) for l in r.stdout.split("\n") if l.startswith("v") for x in l.split()[1:] if int(x) > 0)
def read(F, m):
    """model -> (word, gauges, cut flags as set of positions)"""
    q = F.meta; w = []; it = iter(q["opsv"]); val = lambda x: (abs(x) in m) == (x > 0)
    gauge = {}; cuts = q["cuts"]; flag = []; pos = 0; fl = [val(x) for x in q["L"]]; N = q["n"] + q["h"]
    if fl[0]: flag.append(0)
    for t, s in enumerate(q["seq"]):
        if s is None:
            c, g, nop, hv = next(it)
            if val(nop): s = None
            else:
                hs = [(i, k) for k in hv for i in range(q["n"]) if val(hv[k][i])]
                s = ("h", *hs[0]) if hs else ("cx", next(i for i in range(q["n"]) if val(c[i])), next(i for i in range(q["n"]) if val(g[i])))
        if s is not None:
            w.append(s); pos += 1
            if s[0] == "h": gauge[s[2]] = sum(1 << j for j in range(N) if val(cuts[t + 1][s[1]][j]))
        if fl[t + 1]: flag.append(pos)
    return w, gauge, sorted(set(flag))
def f2solve(cols, rhs):
    Bz = {}
    def red(v, m):
        while v:
            b = v.bit_length()
            if b not in Bz: return v, m
            v ^= Bz[b][0]; m ^= Bz[b][1]
        return 0, m
    for i, v in enumerate(cols):
        v, m = red(v, 1 << i)
        if v: Bz[v.bit_length()] = (v, m)
    v, m = red(rhs, 0); return None if v else m
def finish(s, w, gauge, flag=None, order=None):
    """turn a word into a gate list with the exact phase polynomial of signature s. T sites: latest greedy (ASAP) choice improved by repay()."""
    n, h = s["n"], s["nh"]; N = n + h; R = defaultdict(int, s["P"]); T = odd(s); r = [1 << i for i in range(n)]; vis = defaultdict(list)
    for i in range(n): vis[r[i]].append((0, i))
    for t, o in enumerate(w, 1):
        if o[0] == "cx": r[o[2]] ^= r[o[1]]; vis[r[o[2]]].append((t, o[2])); vis[r[o[1]]].append((t, o[1]))
        else: hterm(R, r[o[1]], gauge[o[2]], 4); r[o[1]] = gauge[o[2]]; vis[r[o[1]]].append((t, o[1]))
    if r != s["rows"]: return None
    for l in T:
        if l not in vis: return None
        zadd(R, l, -1)
    prs = [(a, b) for a in range(N) for b in range(a)]; ix = {1 << a | 1 << b: k for k, (a, b) in enumerate(prs)}; V = list(vis)
    if any(c and k.bit_count() > 2 for k, c in R.items()): return None
    def col(l):
        b = bits(l); return sum(1 << ix[1 << x | 1 << y] for i, x in enumerate(b) for y in b[:i]) | l << len(prs)
    rhs = sum(1 << ix[k] for k, c in R.items() if c and k.bit_count() == 2) | sum(1 << len(prs) + i for i in range(N) if R[1 << i] % 4)
    m = f2solve([col(l) for l in V], rhs)
    if m is None: return None
    ph = defaultdict(int, {l: 1 for l in T})
    for i, l in enumerate(V):
        if m >> i & 1: ph[l] += 2; zadd(R, l, -2)
    m = f2solve(V, sum(1 << i for i in range(N) if R[1 << i] % 8))
    for i, l in enumerate(V):
        if m >> i & 1: ph[l] += 4; zadd(R, l, -4)
    if any(R.values()):
        raise RuntimeError("Nonzero phase residue after F2 completion")
    return dict(ph={l: c % 8 for l, c in ph.items() if c % 8}, vis=dict(vis))
def pay(s, w, fin, flags=None, secs=0.5, rng=random):
    """choose T sites to minimise DAG T-depth (flags give a start), return gate list."""
    n = s["n"]; ph, vis = fin["ph"], fin["vis"]; T = [l for l, c in ph.items() if c & 1]; at = {}
    for l in T:
        c = [i for i, (t, _) in enumerate(vis[l]) if flags and t in flags]
        at[l] = c[0] if c else 0
    W = [(o[1], o[2]) if o[0] == "cx" else None for o in w]; m = len(W)
    def cost(at):
        pp = [[] for _ in range(m + 1)]
        for l in T: t, q = vis[l][at[l]]; pp[t].append(q)
        d = [0] * n; lev = []
        for t in range(m + 1):
            if t and W[t - 1]: a, b = W[t - 1]; d[a] = d[b] = max(d[a], d[b])
            for q in pp[t]: d[q] += 1; lev.append((t, d[q]))
        D = max(d); e = [0] * n; i = len(lev); cr = 0
        for t in range(m, -1, -1):
            for q in reversed(pp[t]): i -= 1; e[q] += 1; cr += lev[i][1] + e[q] - 1 == D
            if t and W[t - 1]: a, b = W[t - 1]; e[a] = e[b] = max(e[a], e[b])
        return D + cr / (len(T) + 1)
    # flags may mark a cut whose wire was produced earlier: map each flagged cut to the visit live at that cut
    if flags:
        r = [None] * n
        live = {}
        for l in T:
            for i, (t, q) in enumerate(vis[l]):
                end = next((u for u in range(t, m) if (w[u][0] == "cx" and w[u][2] == q) or (w[u][0] == "h" and w[u][1] == q)), m)
                hit = [f for f in flags if t <= f <= end]
                if hit: live[l] = i; break
        at.update(live)
    cur = cost(at); best = cur, dict(at); t0 = time.time(); fr = [l for l in T if len(vis[l]) > 1]
    import math
    while fr and time.time() - t0 < secs:
        l = rng.choice(fr); o = at[l]; at[l] = rng.randrange(len(vis[l])); q = cost(at)
        if q <= cur or rng.random() < math.exp((cur - q) / max(.02, .35 * (1 - (time.time() - t0) / secs))):
            cur = q
            if q < best[0]: best = q, dict(at)
        else: at[l] = o
    at = best[1]; sl = defaultdict(list)
    for l, c in ph.items():
        t, q = vis[l][at.get(l, 0)]; sl[t] += [(x, q) for x in OUT[c]]
    g = list(sl[0])
    for t, o in enumerate(w, 1): g.append(o if o[0] == "cx" else ("h", o[1])); g += sl[t]
    return g
gauge = {}
def closeup(s, g):
    """final constants (X) and global phase via an exact constant bookkeeping of the source."""
    g = g + [("x", i) for i, f in enumerate(s["flips"]) if f]; return g
def load(path):
    n, g = parse(path); s = signature(n, g); w = []; k = 0
    for o in s["ops"]:
        if o[0] == "h": w.append(("h", o[1], k)); k += 1
        else: w.append(o)
    return s, w, {k: s["hs"][k][2] for k in range(s["nh"])}
def shuffle(n, w, rng):
    """random topological order of the gate DAG (exchange of commuting neighbours: disjoint wires, shared control or shared target)."""
    w = list(w); 
    def com(a, b):
        A, Bq = set(a[1:3] if a[0] == "cx" else a[1:2]), set(b[1:3] if b[0] == "cx" else b[1:2])
        if not A & Bq: return True
        return a[0] == b[0] == "cx" and a[1] != b[2] and a[2] != b[1]
    for _ in range(len(w) * 12):
        i = rng.randrange(len(w) - 1)
        if com(w[i], w[i + 1]): w[i], w[i + 1] = w[i + 1], w[i]
    return w
def com(a, b):
    A, C = set(a[1:3] if a[0] == "cx" else a[1:2]), set(b[1:3] if b[0] == "cx" else b[1:2])
    return not A & C or (a[0] == b[0] == "cx" and a[1] != b[2] and a[2] != b[1])
def level_order(path, w, rng):
    """random topological order in which all gates of T-clock d precede those of clock d+1, so a depth-D circuit needs at most D cuts."""
    n, g = parse(path); d = [0] * n; lev = []
    for o, *q in g:
        if o in ("t", "tdg"): d[q[0]] += 1
        elif o == "cx": d[q[0]] = d[q[1]] = max(d[q[0]], d[q[1]]); lev.append(d[q[0]])
        elif o == "h": lev.append(d[q[0]])
    m = len(w); W = [set(o[1:3]) if o[0] == "cx" else {o[1]} for o in w]; need = [sum(bool(W[i] & W[j]) for i in range(j)) for j in range(m)]
    todo = set(range(m)); out = []
    while todo:
        r = [j for j in todo if need[j] == 0]; mn = min(lev[j] for j in r); j = rng.choice([j for j in r if lev[j] == mn]); out.append(w[j]); todo.discard(j)
        for k in todo:
            if k > j and W[k] & W[j]: need[k] -= 1
    return out

"""Exact T-depth of a frozen signature over ALL Hadamard chains, with unlimited CNOT and Clifford phase gates.

Model. A circuit with H-count h on n wires is a chain V_0,...,V_h of n-dimensional subspaces of F2^(n+h) (the row spaces), where
event i drops u_i and creates f_{i+1}:  V_i = W_i + <u_i>,  V_{i+1} = W_i + <f_{i+1}>,  U_i = V_0 + <f_1..f_i>.
Rigidity lemma. Let Q_full be the symmetric quadratic form (including path-variable diagonal entries (a, a) for a >= n)
of the phase polynomial left after paying the odd labels. Q_full = sum_i u_i^f_{i+1} + sum_(S gates) r r^T with each r in some V_j.
For a functional e in ann(U_i) (so e_a = 0 for all input variables a < n) and any functional x in ann(W_i + <f_{i+1..h}>),
every S-gate rank-1 term r r^T vanishes on (x, e), leaving Q_full e = e(f_{i+1}) u_i mod (W_i + <f_{i+1..h}>).
So V_h (the outputs) and the flag ann(U_h) < ... < ann(U_0) determine every V_i, by backward recursion.  Enumerating flags
of F2^h is therefore exhaustive over all 6-H (h-H) circuits of the signature.  Labels created at event i must lie in V_{i+1}.
For each surviving chain the least number of T layers is an exact matroid-union problem (labels, one linear matroid per layer)."""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "proofs"))
from sig import *
def reduce(B, v):
    for b in B:
        if v ^ b < v: v ^= b
    return v
def span(vs):
    B = []
    for v in vs:
        v = reduce(B, v)
        if v: B = sorted([min(b, b ^ v) if (b ^ v) < b and (b >> (v.bit_length() - 1) & 1) else b for b in B] + [v], reverse=True)
    return B
par = lambda x: x.bit_count() & 1
def ker(B, e):
    """basis of {v in span B : e(v)=0} plus one vector with e=1 (or None)."""
    piv = None; K = []
    for b in B:
        if par(b & e):
            if piv is None: piv = b
            else: K.append(b ^ piv)
        else: K.append(b)
    return span(K), piv
class Matroid:
    pass
def indep(S): return len(span(S)) == len(S)
def partition(labels, avail, segs, skip=False):
    """matroid union: segs = list of segment index per layer. returns assignment label->layer or None. avail[l] = set of segments."""
    L = [[] for _ in segs]
    def can(k, S): return indep(S)
    for l0 in labels:
        # BFS over exchange graph
        prev = {l0: None}; q = [l0]; done = False
        for l in q:
            for k, s in enumerate(segs):
                if s not in avail[l] or l in L[k]: continue
                if indep(L[k] + [l]):
                    # augment
                    cur, tgt = l, k
                    while cur is not None:
                        src = next((j for j in range(len(segs)) if cur in L[j]), None)
                        if src is not None: L[src].remove(cur)
                        L[tgt].append(cur); tgt = src; cur = prev[cur]
                    done = True; break
                for m in L[k]:
                    if m not in prev and indep([x for x in L[k] if x != m] + [l]): prev[m] = l; q.append(m)
            if done: break
        if not done and not skip: return None, set(prev)     # violating set
    return L, None
def chains(s, stats=None, budget=None):
    n, h = s["n"], s["nh"]; T = odd(s); Q = [0] * (n + h)
    for a, b in quadtarget(s):
        if a != b: Q[a] |= 1 << b; Q[b] |= 1 << a
        elif a >= n: Q[a] |= 1 << a
    out = span(s["rows"]); assert len(out) == n; stats = stats if stats is not None else {}; stats.setdefault("nodes", 0)
    q = lambda e: __import__("functools").reduce(lambda x, k: x ^ Q[k], bits(e), 0)
    inp = span([1 << i for i in range(n)])
    def rec(i, V, E, news, chain):
        # i = index of V (V = V_i). E = basis list [(eta)] of ann(U_i). news: vectors f_{i+1..h}
        stats["nodes"] += 1
        if i == 0:
            if V == inp: yield [V] + chain
            return
        seen = set(); Eb = span(E)
        for e0 in range(1, 1 << h):
            e = reduce(Eb, e0 << n)
            if e == 0 or e in seen: continue
            seen.add(e)
            W, f = ker(V, e)
            if f is None: continue
            # labels in U_i \ U_{i-1} must lie in V_i
            ok = True
            for l in T:
                if par(l & e) and not any(par(l & x) for x in E) and reduce(V, l): ok = False; break
            if not ok: continue
            E2 = E + [e]; N2 = [f] + news
            aft = span(W + N2)
            if any(reduce(aft, q(x)) for x in E): continue
            u = q(e)                                   # representative inside U_{i-1}: clear every eta in E2 using news
            for x, g in zip(E2, reversed(N2)):         # oldest functional first: the pairing is triangular
                if par(u & x): u ^= g
            if any(par(u & x) for x in E2): raise AssertionError("news not dual")
            if reduce(W, u) == 0: continue
            yield from rec(i - 1, span(W + [u]), E2, N2, [V] + chain)
    yield from rec(h, out, [], [], [])
def avail(T, ch): return {l: {i for i, V in enumerate(ch) if reduce(V, l) == 0} for l in T}
def mindepth(T, ch, ub):
    """exact least number of layers < = ub, by iterative deepening on layer multisets; returns (depth, segs, layers)."""
    av = avail(T, ch); h = len(ch)
    if any(not a for a in av.values()): return None
    from itertools import combinations_with_replacement as C
    # segments that are maximal wrt label sets
    seg = {i: frozenset(l for l in T if i in av[l]) for i in range(h)}
    keep = [i for i in range(h) if seg[i] and not any((seg[i] < seg[j]) or (seg[i] == seg[j] and j < i) for j in range(h))]
    for d in range(1, ub + 1):
        for segs in C(keep, d):
            L, bad = partition(T, av, segs)
            if L: return d, segs, L
    return None
if __name__ == "__main__":
    n, g = parse(sys.argv[1]); s = signature(n, g); T = odd(s); st = {}; t0 = time.time(); best = {}; cnt = 0; sets = {}
    ub = int(sys.argv[2])
    for ch in chains(s, st):
        cnt += 1; key = tuple(sorted((tuple(sorted(l for l in T if reduce(V, l) == 0)) for V in ch)))
        order = tuple(tuple(sorted(l for l in T if reduce(V, l) == 0)) for V in ch)
        if order not in sets: sets[order] = mindepth(T, ch, ub); 
        if time.time() - t0 > float(sys.argv[3]): print("TIME"); break
    r = {}
    for o, m in sets.items(): r.setdefault(m and m[0], []).append(o)
    print(Path(sys.argv[1]).name, "H", s["nh"], "T", len(T), "nodes", st["nodes"], "chains", cnt, "availability patterns", len(sets), "min Td histogram", {k: len(v) for k, v in r.items()}, "%.1fs" % (time.time() - t0))

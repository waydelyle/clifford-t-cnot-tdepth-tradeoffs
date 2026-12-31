"""Turn a chain V_0..V_h plus a layer assignment into an exact circuit of that T-depth (CX not optimised). Used to seed the annealer."""
import sys
sys.dont_write_bytecode = True
import lns; from flags import *; from lns import finish, pay, closeup, f2solve
import random
FAST = [25, 3, 60]
def synth(M, X, rng, tries=12):
    """CNOT word taking row matrix M to X (same row space): greedy on the weight of A and A^-T, Gaussian elimination as fallback, best of several."""
    n = len(M); A0 = []
    for x in X:
        m = f2solve(M, x)
        if m is None:
            raise RuntimeError("Target row not in row space of M")
        A0.append(m)
    best = None
    for tr in range(tries):
        A = A0[:]; ops = []; I = inv2(A, n); wt = lambda: sum(a.bit_count() for a in A) + sum(b.bit_count() for b in I)
        while tr:                                    # greedy: row op r^=c on A acts on the inverse transpose as c^=r
            c0 = []; 
            for c in range(n):
                for r in range(n):
                    if r != c: d = (A[r] ^ A[c]).bit_count() - A[r].bit_count() + (I[c] ^ I[r]).bit_count() - I[c].bit_count(); c0.append((d, rng.random(), c, r))
            d, _, c, r = min(c0)
            if d >= 0: break
            A[r] ^= A[c]; I[c] ^= I[r]; ops.append((c, r))
            if best and len(ops) >= len(best): break
        for c in range(n):
            if not A[c] >> c & 1: p = rng.choice([r for r in range(c + 1, n) if A[r] >> c & 1]); A[c] ^= A[p]; ops.append((p, c))
            for r in range(n):
                if r != c and A[r] >> c & 1: A[r] ^= A[c]; ops.append((c, r))
        if best is None or len(ops) < len(best): best = ops
    return [("cx", a, b) for a, b in reversed(best)]
def inv2(A, n):
    """rows of the inverse transpose"""
    M = [a | 1 << n + i for i, a in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r] >> c & 1); M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r] >> c & 1: M[r] ^= M[c]
    J = [m >> n for m in M]; return [sum((J[r] >> c & 1) << r for r in range(n)) for c in range(n)]
def realise(s, ch, segs, L, rng):
    n, h = s["n"], s["nh"]; M = [1 << i for i in range(n)]; w = []; gz = {}
    def go(must):                                    # bring the independent labels in must onto wires, disturb few rows
        nonlocal M
        bst = None
        for _ in range(FAST[0]):
            X = M[:]; fixed = [l for l in must if l in X]; used = {X.index(l) for l in fixed}; ml = [l for l in must if l not in fixed]; rng.shuffle(ml)
            for l in ml: m = f2solve(X, l); i = rng.choice([i for i in bits(m) if i not in used]); X[i] = l; used.add(i)
            z = synth(M, X, rng, FAST[1])
            if bst is None or len(z) < len(bst[0]): bst = z, X
        w.extend(bst[0]); M = bst[1]
    k = 0; order = []
    for i, V in enumerate(ch):
        for sg, lay in zip(segs, L):
            if sg == i: go(lay)
        if i == h: break
        B = ch[i + 1]; W = [v for v in span([a for a in inter(V, B)])]
        if len(W) != n - 1:
            raise RuntimeError(f"Expected intersection dimension {n - 1}, got {len(W)}")
        out = [j for j in range(n) if reduce(W, M[j])]; j = rng.choice(out)
        for r in out:
            if r != j: M[r] ^= M[j]; w.append(("cx", j, r))
        f = next(b for b in B if reduce(W, b)); cand = [f] + [f ^ x for x in W]; T = set(odd(s)); g = next((x for x in cand if x in T), f)
        w.append(("h", j, k)); gz[k] = g; M[j] = g; k += 1
    w.extend(synth(M, s["rows"], rng, FAST[2])); return w, gz
def inter(A, B):                                     # intersection basis
    rows = [(a, a) for a in A] + [(b, 0) for b in B]; P = {}; out = []
    for v, t in rows:
        while v:
            q = v.bit_length()
            if q not in P: P[q] = (v, t); break
            v ^= P[q][0]; t ^= P[q][1]
        else:
            if t: out.append(t)
    return span(out)
def repair(s, w, gz, rng=random, trials=12):
    """Place the alternating residue in the span of visited r^r. Candidate fixes: one CX into the wire just before an H (adds row^fresh, cost 1),
    or a CX/undo detour that makes a sum of two rows visible (cost 2). Low-cost solution by randomised elimination."""
    n = s["n"]; N = n + s["nh"]; r = [1 << i for i in range(n)]; ix = {}
    for a in range(N):
        for b in range(a, N):
            if a != b or a >= n: ix[a, b] = len(ix)
    memo = {}
    def sy(l):
        if l not in memo: b = bits(l); memo[l] = sum(1 << ix[x, y] for i, x in enumerate(b) for y in b[i:] if (x, y) in ix)
        return memo[l]
    def wd(u, v): return sy(u) ^ sy(v) ^ sy(u ^ v) if u and v and u != v else 0          # u^v with even diagonal
    R = 0; B = {}
    for q in quadtarget(s):
        if q in ix: R ^= 1 << ix[q]
    def red(v, B=B):
        while v:
            h = v.bit_length()
            if h not in B: return v
            v ^= B[h]
        return 0
    cand = {}; vis = set(r); off = lambda v: v & ~DG; DG = sum(1 << ix[i, i] for i in range(n, N))
    for t in range(len(w) + 1):
        if t:
            o = w[t - 1]
            if o[0] == "cx": r[o[2]] ^= r[o[1]]
            else:
                for i in range(n):
                    if i != o[1]: cand.setdefault(off(wd(r[i], gz[o[2]])), (1, t - 1, [("cx", i, o[1])]))
                R ^= off(wd(r[o[1]], gz[o[2]])); r[o[1]] = gz[o[2]]
            vis |= set(r)
        for i in range(n):
            for j in range(i): cand.setdefault(sy(r[i] ^ r[j]), (2, t, [("cx", j, i), ("cx", j, i)]))
    for l in vis:
        v = red(sy(l))
        if v: B[v.bit_length()] = v
    R = red(R)
    if not R: return w
    C = {}
    for v, c in cand.items():
        v = red(v)
        if v and (v not in C or C[v][0] > c[0]): C[v] = c
    L = list(C.items()); best = None
    for _ in range(trials):
        rng.shuffle(L); md = _ % 6; jt = rng.choice([0, 0, 3]); Z = sorted(L, key=lambda q: ([-q[1][0], q[1][0], 0][md // 2], (1 if md % 2 else -1) * (q[1][1] + rng.random() * jt))); m = f2solve([v for v, _ in Z], R)
        if m is None: return None
        k = [Z[i][1] for i in bits(m)]; c = sum(q[0] for q in k)
        if best is None or c < best[0]: best = c, k
    ins = {}
    for c, t, g in best[1]: (ins.setdefault(t, []) if c == 2 else ins.setdefault((t, 1), [])).extend(g)
    out = []
    for t in range(len(w) + 1): out += ins.get(t, []); out += ins.get((t, 1), []); out += w[t:t + 1]
    return out
if __name__ == "__main__":
    ar, src, D, secs, sd = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]); n, g = parse(src); s = signature(n, g); T = odd(s); rng = random.Random(sd); A = O / "work" / f"arch_{ar}"; t0 = time.time(); best = 10**9; ok = 0
    seen = set(); C = []
    for ch in chains(s):
        key = tuple(tuple(l for l in T if reduce(V, l) == 0) for V in ch)
        if key in seen: continue
        seen.add(key)
        if rng.random() < .15: C.append(ch)
        if time.time() - t0 > secs / 3: break
    rng.shuffle(C)
    for ch in C:
        if time.time() - t0 > secs: break
        m = mindepth(T, ch, D)
        if not m: continue
        for _ in range(12):
            w, gz = realise(s, ch, m[1], m[2], rng); w = repair(s, w, gz)
            if not w: continue
            f = finish(s, w, gz)
            if not f: continue
            ok += 1; o = closeup(s, pay(s, w, f, None, .5, rng)); c = metrics(n, o)
            if c[2] <= D + 1 and c[0] < best: r = verify(ar.split("@")[0], o, n); best = c[0]; print(c, m[0], r["status"], r.get("global_phase_omega_power"), flush=True); (A / ("%03d_%03d_re%d.qasm" % (c[0], c[2], sd))).write_text(emit(n, o))
    print("chains", len(C), "realised", ok)

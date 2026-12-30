"""Enumerate VBE blocks over all 168 control frames with carry arrival/release windows, assemble, finish phases, verify.
Window modes: ('all',D) total layers; ('late',p,q) carry wire untouched during the first p layers, then <= q more;
('early',p,q) carry wire released after the first p layers, then <= q more."""
import itertools, pickle
from vbe import *
W = HERE.parent / "work"
def window(F, mode):
    m = F.meta; S, L = m["S"], m["L"]
    if mode[0] == "all": return
    touch = lambda t: [m["C"][t][0], m["T"][t][0]] + [h[0] for h in m["HV"][t]]
    q = [F.new() for _ in range(S + 1)]           # late: carry already touched before time t.  early: will be touched at or after t
    if mode[0] == "late":
        for t in range(S):
            F.add(-q[t], q[t + 1])
            for x in touch(t): F.add(-x, q[t + 1])
    else:
        for t in range(S):
            F.add(-q[t + 1], q[t])
            for x in touch(t): F.add(-x, q[t])
    A, B = [F.new() for _ in L], [F.new() for _ in L]
    for t in range(S + 1): F.add(-L[t], q[t], A[t]); F.add(-L[t], -q[t], B[t])
    p, r = (mode[1], mode[2]) if mode[0] == "late" else (mode[2], mode[1])
    F.atmost(A, p); F.atmost(B, r)                # A: layers with the carry idle, B: layers with the carry busy
def deep(mode): return mode[1] if mode[0] == "all" else mode[1] + mode[2]
def frames():
    for r in itertools.product(range(1, 8), repeat=3):
        if r[1] != r[0] and r[2] not in (r[0], r[1], r[0] ^ r[1]): yield r
def get(kind, frame, mode, K, tag):
    D = deep(mode)
    if kind == "ctr": F = center(K, D)
    elif kind == "fwd": F = arm(K, D, final=frame)
    else: F = arm(K, D, start=(*frame, 8), final=(1, 2, 7), rev=True)
    window(F, mode); st, m, dt, *_ = solve(F, f"vb_{tag}", proof=False, limit=60)
    return st, decode(F, m, 4, 6) if st == "SAT" else None
if __name__ == "__main__":
    kind, mode, lo, hi = sys.argv[1], eval(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); tag = kind + "_" + "".join(map(str, mode)); out = {}
    for fr in ([None] if kind == "ctr" else frames()):
        for K in range(lo, hi + 1):
            st, w = get(kind, fr, mode, K, tag)
            if st == "SAT": out[fr] = (K, w); break
    pickle.dump(out, open(W / f"vb_{tag}.pk", "wb")); c = {}
    for k, w in out.values(): c[k] = c.get(k, 0) + 1
    print(tag, "min", min(c, default=None), c, flush=True)

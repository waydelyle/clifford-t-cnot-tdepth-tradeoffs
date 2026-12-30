"""full.py: solve a frozen-signature synthesis instance from scratch (all steps free).
UNSAT is a certified lower bound for the frozen signature."""
import sys, lns
from lns import *

def full(s, w, K, D, sym=True, plain=False, touch=()):
    n, h = s["n"], s["nh"]
    F = build(n, h, s["rows"], odd(s), quadtarget(s), w, 0, len(w), K, D, anyoff=True, plain=plain, touch=touch)
    op = F.meta["opsv"]
    if sym:
        # Order commuting neighbours whose exchange leaves the set of visited rows unchanged
        # (valid only without a T-depth cut budget). Consecutive identical CNOTs CX(a,b); CX(a,b)
        # are intentionally NOT forbidden because a T or S gate can act on the intermediate row.
        P = [(a, b) for a in range(n) for b in range(n) if a != b]
        for (c1, g1, n1, v1), (c2, g2, n2, v2) in zip(op, op[1:]):
            for a, b in P:
                for c, d in P:
                    if (not {a, b} & {c, d} or (a == c and b != d)) and (a, b) > (c, d):
                        F.add(-c1[a], -g1[b], -c2[c], -g2[d])
                for k in v2:
                    for q in range(n):
                        if q not in (a, b):
                            F.add(-c1[a], -g1[b], -v2[k][q])  # an H moves before a disjoint CX
            for k in v1:
                for k2 in v2:
                    for q in range(n):
                        for q2 in range(q):
                            F.add(-v1[k][q], -v2[k2][q2])
    return F

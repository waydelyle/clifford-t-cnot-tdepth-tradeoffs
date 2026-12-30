"""VBE block minima by SAT. Columns 0..5 = c, a, b, d (target in), y (first H), o (target out).
MAJ(a,b,c) = a + uv, u = a+b, v = a+c. Two H events. Fresh rows are free up to the declared unit column."""
from enc import *
Cc, Aa, Bb, Dd, Yy, Oo = 1, 2, 4, 8, 16, 32
U, V = Aa | Bb, Aa | Cc
HEV = [dict(set={4: 1, 3: 0, 5: 0}, zero_others=[3]), dict(set={5: 1, 4: 0, 3: 0}, zero_others=[4])]
def full(i, m): return (i, {j: m >> j & 1 for j in range(6)})
def wedge(p, q):  # off-diagonal F2 pairs of p^q
    r = set()
    for j in range(6):
        for k in range(j + 1, 6):
            if ((p >> j & 1) & (q >> k & 1)) ^ ((p >> k & 1) & (q >> j & 1)): r.add((j, k))
    return r
def add(*s):
    r = set()
    for x in s: r ^= x
    return r
COSET = [Yy, Yy ^ U, Yy ^ V, Yy ^ U ^ V]
def center(K, D, start=(1, 2, 4, 8), summ=True):
    # all-plus sum over <y,u,v> equals 4yuv + 4(yu+yv+uv) + linear
    q = add(wedge(Yy, Dd | Oo | Aa), wedge(Yy, U), wedge(Yy, V), wedge(U, V))
    fin = [full(0, Cc), full(1, Aa), full(2, Aa | Bb | Cc if summ else Bb), full(3, Oo)]
    return encode(4, 6, list(start), fin, COSET + [U, V, U ^ V], K, D, HEV, quad=q)
def arm(K, D, start=(1, 2, 4, 8), final=None, g=None, rev=False):
    """relative phase free (g None) or its bilinear part fixed to g, a set of pairs in {0,1,2}."""
    q = add(wedge(Yy, Dd | Oo | Aa), wedge(Yy, U ^ V)); xs = {(0, 1), (0, 2), (1, 2)}
    care = {(j, k) for j in range(6) for k in range(j + 1, 6)} - (xs if g is None else set()) - ({(i, 3) for i in range(3)} if rev else {(i, 5) for i in range(3)})  # phase D(x, live carry) cancels against the mirrored arm
    if g: q = add(q, g)
    fin = [full(3, Oo)] + ([full(i, final[i]) for i in range(3)] if final else [(i, {3: 0, 4: 0, 5: 0}) for i in range(3)])
    return encode(4, 6, list(start), fin, COSET, K, D, HEV, quad=q, care=care)
if __name__ == "__main__":
    which = sys.argv[1]
    jobs = {"fwd": lambda K, D: arm(K, D), "rev": lambda K, D: arm(K, D, start=(1, 2, U, 8), final=(1, 2, 7), rev=True), "ctr": center}
    for D in map(int, sys.argv[2].split(",")):
        for K in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
            F = jobs[which](K, D); st, m, dt, *_ = solve(F, f"vbe_{which}_{D}", proof=False, limit=110)
            print(which, "Td", D, "K", K, st, "%.1fs" % dt, decode(F, m, 4, 6) if st == "SAT" else "", flush=True)
            if st != "UNSAT": break

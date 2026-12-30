"""Centre with the complementary 8-parity support <u,v,y,c> minus <u,v,y>. The 15 nonzero labels of a 4-space sum to 0 mod 8,
so both supports carry the same phase up to Clifford and the same quadratic target applies."""
import pickle
from vbe import *
from vbe_build import window
def center8(K, D):
    q = add(wedge(Yy, Dd | Oo | Aa), wedge(Yy, U), wedge(Yy, V), wedge(U, V)); sp = lambda g: {0} if not g else {x ^ e for x in sp(g[1:]) for e in (0, g[0])}
    P = sorted(sp([U, V, Yy, Cc]) - sp([U, V, Yy])); return encode(4, 6, [1, 2, 4, 8], [full(0, Cc), full(1, Aa), full(2, 7), full(3, Oo)], P, K, D, HEV, quad=q)
if __name__ == "__main__":
    K, D = int(sys.argv[1]), int(sys.argv[2]); mode = eval(sys.argv[3]) if len(sys.argv) > 3 else ("all", D)
    F = center8(K, D); window(F, mode); st, m, dt, *_ = solve(F, f"c8_{K}_{D}_{mode[0]}", proof=False, limit=900); w = decode(F, m, 4, 6) if st == "SAT" else None
    print("ctr8 K", K, "Td", D, mode, st, "%.1fs" % dt, w or "", flush=True)
    if w: pickle.dump((K, w), open(HERE.parent / "work" / f"c8_{K}_{'_'.join(map(str, mode))}.pk", "wb"))

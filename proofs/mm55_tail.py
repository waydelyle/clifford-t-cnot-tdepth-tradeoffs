"""mod_mult_55 terminal block: wires a,v,b,d,e, six parities, final shear e -> e + a. Min CX at a given T-depth."""
from enc import *
LAB = [16, 19, 18, 21, 25, 29]; END = [1, 2, 4, 8, 17]
def tail(K, D, end=END): return encode(5, 5, [1, 2, 4, 8, 16], [(i, {j: end[i] >> j & 1 for j in range(5)}) for i in range(5)], LAB, K, D)
if __name__ == "__main__":
    D, K = int(sys.argv[1]), int(sys.argv[2]); F = tail(K, D); st, m, dt, *_ = solve(F, f"tail_{D}_{K}", proof=False, limit=600)
    print("tail Td", D, "K", K, st, "%.1fs" % dt, decode(F, m, 5, 5) if st == "SAT" else "", flush=True)

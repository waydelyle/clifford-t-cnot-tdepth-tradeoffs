from enc import *
import sys
# columns: 0..3 = b,c,d,e ; 4 = a (input) ; 5 = y (path variable of H1) ; 6 = o (output wire a, variable of H2)
U, V, Y = 0b000101, 0b001010, 0b100000
PAR = [U, V, U ^ V, Y, Y ^ U, Y ^ V, Y ^ U ^ V]
QUAD = {(4, 5), (5, 6), (0, 1), (0, 3), (1, 2), (2, 3)}   # y^(a+o) + u^v (all-plus sign convention for the 7 odd parities)
def mod5(K, D, exact=True, parities=PAR):
    hev = [dict(set={5: 1, 4: 0, 6: 0}, zero_others=[4]), dict(set={6: 1, 5: 0, 4: 0}, zero_others=[5])]
    fin = [(i, {j: int(i == j) for j in range(7)}) for i in range(4)] + [(4, {j: int(j == 6) for j in range(7)})]
    return encode(5, 7, [1, 2, 4, 8, 16], fin, parities, K, D, hev, quad=QUAD if exact else None)
if __name__ == "__main__":
    K, D, lim = map(int, sys.argv[1:4]); F = mod5(K, D)
    st, m, dt, *_ = solve(F, f"tmp_mod5_{K}_{D}", proof=False, limit=lim)
    print("mod5_4 K", K, "D", D, st, "%.1fs" % dt, F.nv, len(F.cl)); 
    if st == "SAT": print(decode(F, m, 5, 7))

"""Every archived CNF, rebuilt from its generator. name -> (builder(K,D), K, D, comments)."""
import sys
sys.dont_write_bytecode = True
import re, json
from enc import *
import vbe, vbe_ctr8, mm55_tail
from mod5 import mod5
I = lambda n: [(i, {j: int(i == j) for j in range(n)}) for i in range(n)]
def ccz(K, D): return encode(3, 3, [1, 2, 4], I(3), list(range(1, 8)), K, D, quad={(0, 1), (0, 2), (1, 2)})
def rtof(K, D):
    hev = [dict(set={3: 1, 2: 0, 4: 0}, zero_others=[2]), dict(set={4: 1, 2: 0, 3: 0}, zero_others=[3])]; c = {(0, 3), (1, 3), (2, 3), (3, 4)}
    return encode(3, 5, [1, 2, 4], [(0, {j: int(j == 0) for j in range(5)}), (1, {j: int(j == 1) for j in range(5)}), (2, {j: int(j == 4) for j in range(5)})], [8, 9, 10, 11], K, D, hev, quad=c, care=c)
P6 = [3, 7, 13, 15, 11, 9]                      # wires and columns x (q7), s (q8), a (q1), p (q5)
def sh6(K, D): return encode(4, 4, [1, 2, 4, 8], I(4), P6, K, D)
def sh6a(K, D): return encode(4, 4, [1, 2, 4, 8], I(4), P6 + [4], K, D)
def rev(K, D):
    from vbe import wedge, add, Yy, Dd, Oo, Aa, Bb, Cc, V, HEV, COSET, full
    U2 = Bb | Cc; q = add(wedge(Yy, Dd | Oo | Aa), wedge(Yy, U2 ^ V)); care = {(j, k) for j in range(6) for k in range(j + 1, 6)} - {(0, 1), (0, 2), (1, 2)} - {(i, 5) for i in range(3)}
    return encode(4, 6, [1, 2, 4, 8], [full(3, Oo)] + [(i, {3: 0, 4: 0, 5: 0}) for i in range(3)], COSET, K, D, HEV, quad=q, care=care)
def ablock(kind, n):
    end = [1 << i for i in range(n)]; end[2] ^= 2 * (kind == "shear"); par = list(range(1, 8)) if kind == "exact" else [4, 5, 6, 7]
    return lambda K, D: encode(n, n, [1 << i for i in range(n)], [(i, {j: end[i] >> j & 1 for j in range(n)}) for i in range(n)], par, K, D)
FAM = dict(T1_ccz=(ccz, dict(theorem=1, block="ccz")), T1_rtof=(rtof, dict(theorem=1, block="rtof")), T2_mod5_4=(mod5, dict(theorem=2, block="mod5_4 two-H 7-T circuits")), T3_mm55_shifted6=(sh6, dict(theorem=3, block="mm55_shifted6")), T3_mm55_shifted6_plus_a=(sh6a, dict(theorem=3, block="mm55_shifted6_plus_a")),
           V_vbe_arm=(vbe.arm, None), V_vbe_revarm=(rev, dict(theorem=3, block="reverse arm")), V_vbe_center7T=(vbe.center, None), V_vbe_center8T=(vbe_ctr8.center8, None), M_mm55_tail=(mm55_tail.tail, None))
for k in ("closed", "shear", "exact"):
    for n in (3, 4): FAM[f"A_{k}_w{n}"] = (ablock(k, n), dict(theorem="phase_blocks", block=k, wires=n))
def get(name):
    f, K, D = re.fullmatch(r"\A(.*)_cx([0-9]+)_td([0-9]+)\Z", name).groups(); K, D = int(K), int(D); b, m = FAM[f]; m = dict(m) if m else dict(theorem=3, block=name)
    return b, K, D, [f"{k}: {v}" for k, v in dict(m, max_cx=K, max_td=D).items()]

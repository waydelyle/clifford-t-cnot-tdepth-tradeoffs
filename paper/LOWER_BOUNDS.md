# Exact Lower Bounds and LRAT-Certified Frontiers

Every bound below explicitly states the exact circuit class it covers. A lower bound for a sub-block or a frozen phase-polynomial signature is never presented as an unconditional lower bound for the full benchmark operator.

Gate set: primitive Clifford+T `{cx, h, t, tdg, s, sdg, x, y, z}` on original benchmark width `n` (zero ancillas, unrestricted arbitrary inputs, exact output wire order). Depth is exact wire-DAG T-depth: a circuit of T-depth `D` admits a topological order whose `T`/`Tdg` gates occupy at most `D` cuts.

---

## Proof Archive Summary

| Verification Item | Status |
|---|---|
| Total LRAT UNSAT proofs certified | **530 LRAT UNSAT proofs (485 stream-checked + 45 stored-file checked)** |
| Theorem 1-3 LRAT proofs (`proofs/receipts/`) | 55 / 55 VERIFIED (45 stored `.lrat.gz` + 10 stream-checked, 2.51 GB) |
| Theorem 5 `D > 0` chain LRAT proofs (`proofs/chain_receipts/`) | 370 / 370 VERIFIED (stream-checked, 89.75 GB) |
| Theorem 5 `any Td` Clause-1-free regenerated proofs (`proofs/theorem5_any_td_lrat_receipts.json`) | 105 / 105 VERIFIED (dual RUP-LRAT stream-checked, 4.23 GB) |
| Total LRAT proof text checked | **96.49 GB** across 530 certificates |
| Hostile LRAT negative controls (`proofs/hostile_controls.py`) | **21 / 21 REJECTED** (10 required + 11 extra malformed inputs) |
| Theorem 5 T-depth flag enumerations (`verification/flags.cpp` + `flags.py` with `Q_full`) | **10 / 10 complete** (5 / 5 cross-checked in Python with exact agreement) |

---

## Theorem 1: Joint `(CX, T-Depth)` Optima for Three-Wire `CCZ` and Two-H Relative Toffoli

### Prior Art Attribution
Several one-dimensional bounds for `CCZ` / Toffoli and relative-phase Toffoli are classical results in the literature:
- **Shende & Markov (2008, arXiv:0803.2316):** Any exact CNOT+single-qubit implementation of Toffoli / `CCZ` requires **`CX >= 6`** (even with arbitrary ancillas).
- **Gosset, Kliuchnikov, Mosca & Russo (2013, arXiv:1308.4134):** Any exact Clifford+T implementation of Toffoli / `CCZ` requires **`T >= 7`**.
- **Amy, Maslov, Mosca & Roetteler (2012/2013, arXiv:1206.0758) and Gheorghiu, Mosca & Mukhopadhyay (2021, arXiv:2101.03142, Table 2):** Conjectured and reported **`T-depth = 3`** optimal for zero-ancilla Toffoli / `CCZ`.
- **Song & Klappenecker (2003, arXiv:quant-ph/0312225):** Any exact CNOT+single-qubit implementation of a relative-phase Toffoli (`RTOF`) requires **`CX >= 3`** (over a broader gate class than two-H Clifford+T).

### New Joint `(CX, Td)` Result
What is certified here is the **joint `(CX, T-depth)` trade-off** within each fixed circuit class via stored LRAT UNSAT certificates (`proofs/cnf/T1_*.lrat.gz`):
- **Three-wire H-free `CCZ`:** Requiring `Td <= 3` strictly forces **`CX >= 7`** (`T1_ccz_cx6_td3` UNSAT, 344,723 B LRAT). At `Td >= 4`, `CX = 6` is exact (`T1_ccz_cx5_td4..7` UNSAT). Exact `(CX, Td)` frontier: **`(6, 4)`** and **`(7, 3)`** (`Td >= 3` unconditionally in this class since seven rank-3 labels cannot fit in 2 cuts).
- **Three-wire two-H `RTOF` (both controls restored):** Requiring `Td <= 3` strictly forces **`CX >= 4`** (`T1_rtof_cx3_td2`, `T1_rtof_cx3_td3` UNSAT). At `Td = 4`, `CX = 3` is exact (`T1_rtof_cx2_td4` UNSAT). Exact `(CX, Td)` frontier: **`(3, 4)`** and **`(4, 2)`** (`Td >= 2` since four odd labels cannot sit on a single cut).

**Scope.** Strictly these two circuit classes (three-wire H-free `CCZ`, and three-wire two-H `RTOF` with restored controls). Additional Hadamards, ancillas, or altered end frames are outside scope.

---

## Theorem 2: Exact `(CX, T-Depth)` Frontier of `mod5_4` with Two Hadamards and `<= 7` T Gates

Every exact original-width circuit for the canonical 5-qubit `mod5_4` operator using primitive Clifford+T gates, exactly two Hadamard gates, and at most seven `T`/`Tdg` gates satisfies:
1. **`CX >= 10`** at any T-depth (`T2_mod5_4_cx9_td7` UNSAT),
2. **`Td <= 3` forces `CX >= 11`** (`T2_mod5_4_cx10_td3` UNSAT), and
3. **`Td >= 3`** unconditionally in this class.

Thus **`(10, 7, 4)`** and **`(11, 7, 3)`** are the **exact `(CX, T-depth)` optima** of the 5-wire, 2-H, `<= 7`-T class (zero optimality gap).

**Prior-art credit:** The witness point `mod5_4 (10, 7, 4)` was already achieved publicly in the **Tokens for Progress** Clifford+T campaign (`art_nc1vny6jjf`); Theorem 2 contributes the machine-checked optimality certificate for both `(10, 7, 4)` and `(11, 7, 3)` in the 2-H, `<= 7`-T class.

| Refuted Budget | LRAT Size | Additions Checked | CNF SHA-256 | LRAT SHA-256 |
|---|---:|---:|---|---|
| `CX <= 9, Td <= 7` | 707,576,505 B (708 MB) | 885,384 | `cd771a90c1e25c208b86a3989a33a36e079dd16980090a6df6814639a03a927e` | `01ca640576fb9d022253cc034f9194258ef56c9d2f8a431b83d0c2ed7ec0bd68` |
| `CX <= 10, Td <= 3` | 1,446,405,224 B (1.45 GB) | 2,330,446 | `d806bb91cbc5e0bb77b580f48925b90a13fd837cd85dd1a425e46a019ad2fcbe` | `fce4e09f249b6662805ef5a9057d88c305b4271078e8ccc99d5e5ed580adff2a` |

### Circuit-to-CNF Reduction Outline
1. **Rank-1 two-Hadamard path sum:** Writing `mod5_4` as `o = a ^ 1 ^ U ^ V ^ U*V` with `U = b^d`, `V = c^e`, the 2-H path sum has 4 branches `(y, o)` with amplitude magnitude `1/2`. Because `a ^ f(x)` is quadratic, the affine map `(y, o) -> R(x, a, y, o)` has rank strictly 1, forcing `y` out of all non-H2 wires at H2 and forcing the pre-H1 and pre-H2 wire spaces onto `span(b, c, d, e)`. Free columns `0..3` at both H events capture arbitrary affine relabelings `y_phys = y ^ r_lin(x)` and `o_phys = o ^ l_end(x)`.
2. **Uniqueness of the 7 odd parities:** Modulo 4 analysis forces `N_a = N_o = 0` and `N_y >= 4`; matching degree 1, 2, 3 moments of `4*y*U*V` puts the symmetric difference against the canonical 7-parity set in `RM(3,5)^perp = RM(1,5)` (minimum nonzero weight `16 > 15`), forcing exact equality with zero canceling T pairs.
3. **Constant-shift equisatisfiability (`y -> 1 - y`):** Shifting the path bit by a constant toggles the quadratic target by `U*V`, which is equisatisfiable in the CNF via toggling the free S-gate variables on the three mandatory parities `{U, V, U^V}` using `S(U)S(V)S(U^V) = Z(U)Z(V)CZ(U,V)`.
4. **DAG T-depth layering:** Topological sorting by `(t_clock(g), is_non_T(g))` preserves all wire dependencies and maps any DAG T-depth `<= D` circuit onto at most `D` flagged cuts.

**Scope.** Two Hadamard gates, at most seven `T`/`Tdg` gates, five wires (zero ancillas). Circuits with three or more Hadamard gates or eight or more T gates are outside scope.

---

## Theorem 3: LRAT-Certified Exact Sub-Block Minima

Exact minimum CNOT counts for fixed phase-polynomial sub-blocks (each with fixed odd parities, declared start/end frames, and a T-depth budget), building on SAT-based `{CNOT, T}` synthesis methods (Meuli et al. 2018; Amy, Azimzadeh & Mosca 2018):

| Sub-Block | Exact Minimum CX per T-Depth Budget |
|---|---|
| `mod_mult_55` shifted 6 parities | `10` (`Td<=2`), `8` (`Td<=3..6`) |
| `mod_mult_55` shifted 6+1 parities | `10` (`Td<=2`), `9` (`Td<=3`), `8` (`Td<=4..7`) |
| `mod_mult_55` 5-wire terminal tail | `10` (`Td<=2`), `9` (`Td<=3`) |
| `vbe_adder_3` forward MAJ arm | `6` (`Td<=3`), `5` (`Td<=4`) |
| `vbe_adder_3` reverse MAJ arm | `5` (`Td<=4`) |
| `vbe_adder_3` centre 7T | `9` (`Td<=7`) |
| `vbe_adder_3` centre 8T | `8` (`Td<=8`) |
| Phase block, 3 wires, closed | `5` (`Td<=2..3`), `4` (`Td<=4`) |
| Phase block, 3 wires, shear | `4` (`Td<=2..3`), `3` (`Td<=4`) |
| Phase block, 3 wires, exact | `7` (`Td<=3`), `6` (`Td<=4..7`) |
| Phase block, 4 wires, closed | `5` (`Td<=2..3`), `4` (`Td<=4`) |
| Phase block, 4 wires, shear | `4` (`Td<=2..3`), `3` (`Td<=4`) |
| Phase block, 4 wires, exact | `7` (`Td<=3`), `6` (`Td<=4..7`) |

**Scope.** Sub-block lower bounds are NOT additive across whole circuits because full-circuit synthesis shares CNOTs across block boundaries.

---

## Theorem 4: Algebraic Lower Bounds Across All 16 Benchmarks

Column 1 holds **unconditionally** for any exact original-width Clifford+T circuit (any number of Hadamards, any global phase) via wire connectivity (`U1`), reduced Choi wire-Schmidt rank (`U2`), unitary stabilizer nullity (`U3`, Beverland et al. 2020; Jiang & Wang 2023), and `ceil(U3 / n)` (`U4`). Columns 2-6 hold only for the **initial phase-polynomial signature set** (e.g., `mod_red_21` `T, selector = 67` applies to the initial 68-T signature rather than the later 66-T signature).

| Benchmark | Unconditional (`CX, T, Td`) | `T` (isotropy) | `T` (selector) | `Td` (Edmonds) | `Td` (causal) | `CX` (labels) |
|---|---|---:|---:|---:|---:|---:|
| `mod5_4` | `5, 3, 1` | 7 | 7 | 3 | 3 | 6 |
| `tof_3` | `5, 5, 1` | 13 | 15 | 3 | 4 to 6 | 10 to 11 |
| `barenco_tof_3` | `4, 4, 1` | 13 to 14 | 15 to 16 | 2 | 8 | 13 |
| `tof_4` | `7, 7, 1` | 19 | 23 | 3 | 5 to 7 | 16 to 17 |
| `barenco_tof_4` | `5, 5, 1` | 20 to 22 | 19 to 24 | 2 | 8 to 10 | 18 to 22 |
| `mod_mult_55` | `8, 8, 1` | 17 | 17 | 3 | 4 | 20 to 21 |
| `tof_5` | `9, 9, 1` | 25 | 31 | 3 | 8 | 22 |
| `barenco_tof_5` | `6, 6, 1` | 28 | 19 | 2 | 8 | 28 |
| `vbe_adder_3` | `9, 9, 1` | 19 | 23 | 3 | 5 | 26 |
| `mod_red_21` | `11, 17, 2` | 46 | 67 | 3 | 11 | 55 to 60 |
| `gf2^4_mult` | `12, 12, 1` | 25 | 29 | 4 | 4 | 40 |
| `rc_adder_6` | `13, 18, 2` | 37 | 47 | 3 | 8 | 52 |
| `csla_mux_3` | `14, 19, 2` | 39 to 41 | 25 to 29 | 3 | 5 | 48 to 50 |
| `gf2^5_mult` | `15, 15, 1` | 31 | 23 to 35 | 5 | 5 | 65 to 67 |
| `tof_10` | `19, 19, 1` | 55 | 71 | 3 | 13 | 52 |
| `barenco_tof_10` | `11, 11, 1` | 68 | 29 | 2 | 13 | 68 |

---

## Theorem 5: Exhaustive Hadamard-Chain T-Depth Floors and Certified 2D `(CX, Td)` Frontiers

### Rigidity Lemma (Full Symmetric Quadratic Form `Q_full`)
Let `V_0, ..., V_h` be the `n`-dimensional wire row spaces between the `h` Hadamard events in `F_2^(n+h)`, with `V_i = W_i + <u_i>`, `V_(i+1) = W_i + <f_(i+1)>`, and `U_i = V_0 + <f_1, ..., f_i>`.

Let **`Q_full`** be the **full symmetric `F_2` quadratic matrix** of the phase polynomial remaining after paying all odd-parity labels, **retaining path-variable diagonal entries `(a, a)` for all `a >= n`** (where each `(a, a)` records the `mod 4` linear phase residue `sum_{S on r} r_a mod 2` on path variable `a`). Every `S` gate on row `r` contributes the rank-1 symmetric matrix `r r^T` (including its diagonal on path variables `a >= n`), while Hadamard event `i` contributes the bilinear coupling `u_i f_(i+1)^T + f_(i+1) u_i^T`. Hence:

```
Q_full = sum_{i=0}^{h-1} (u_i f_(i+1)^T + f_(i+1) u_i^T)  +  sum_{S on r} r r^T   (restricted to path-variable columns a >= n).
```

For any functional `e in ann(U_i)` (so `e_a = 0` for all input bits `a < n` and `e(r) = 0` for every `r in V_j` with `j <= i`) and any functional `x in ann(W_i + <f_(i+1), ..., f_h>)`, every S-gate term `(x^T r)(r^T e)` vanishes identically (either `r in V_j` for `j <= i` gives `r^T e = 0`, or `r in V_j` for `j > i` lies in `W_i + <f_(i+1), ..., f_h>` giving `x^T r = 0`). Crucially, retaining diagonal entries `(a, a)` for `a >= n` in `Q_full` is necessary: dropping the diagonal leaves a spurious error `diag(sum r) * e` whenever a path variable has odd `S`-gate degree. With `Q_full`, every term except `u_i f_(i+1)^T` vanishes modulo `W_i + <f_(i+1), ..., f_h>`, yielding:

```
Q_full * e  =  e(f_(i+1)) * u_i   (mod W_i + <f_(i+1), ..., f_h>).
```

Therefore, the output row space `V_h` and the flag of annihilators `ann(U_h) < ... < ann(U_0)` uniquely determine every intermediate row space `V_i` by backward recursion. Enumerating all flags exhaustively covers all `h`-Hadamard realizations of the frozen signature up to invertible linear changes of path variables. An odd label created at event `i` must lie in `V_(i+1)`. For each chain, the T-depth lower bound sums exact matroid-partition numbers (via Edmonds' theorem / augmenting paths, cf. T-par, Amy et al. 2013) over disjoint segment windows.

### Exhaustive T-Depth Floors (`verification/flags.cpp` & `verification/flags.py`)

All 10 signatures below were run with the patched `Q_full` implementations (`verification/flags.cpp` and `verification/flags.py`, verified against a 1-H path-variable diagonal counterexample). Note that for `gf2^4_mult`, `Td >= 4` also follows directly from the counting bound `ceil(39 / 12) = 4` (as previously noted in Agudo Moreno, Zenodo 25722485, and Race, Zenodo 25393577).

| Frozen Signature | `H` | Odd Labels | Chains Enumerated | `Td` Floor | Achieved | Tight? |
|---|---:|---:|---:|---:|---:|---|
| `mod5_4` | 2 | 7 | 1 | 3 | 3 | Exact (`mod5_4_cx11_t7_td3.qasm`) |
| `tof_3` | 6 | 15 | 25 | 6 | 6 | Exact (`tof_3_cx14_t15_td6.qasm`) |
| `barenco_tof_3` | 8 | 16 | 80 | 8 | 8 | Exact (`barenco_tof_3_cx17_t16_td8.qasm`) |
| `mod_mult_55` | 6 | 17 | 25 | 6 | 6 | Exact (`mod_mult_55_cx33_t17_td6.qasm`) |
| `tof_4` | 10 | 23 | 3,721 | 8 | 8 | Exact (`tof_4_cx22_t23_td8.qasm`) |
| `vbe_adder_3_23T` | 10 | 23 | 3,721 | 7 | 7 | Exact (signature witness `proofs/signatures/vbe_adder_3_23T.qasm`) |
| `vbe_adder_3_24T` | 10 | 24 | 3,721 | 7 | open | Open |
| `gf2^4_mult` | 8 | 39 | 121,581 | 4 | 4 | Exact (also `ceil(39/12) = 4`; witness at 131 CX / PR #498 at 138 CX) |
| `barenco_tof_4` | 14 | 24 | 1,979,778 | 12 | 12 | Exact (`barenco_tof_4_cx30_t24_td12.qasm`) |
| `tof_5` | 14 | 31 | 2,301,289 | 10 | 10 | Exact (`tof_5_cx30_t31_td10.qasm`) |

In particular, `mod_mult_55` cannot reach `Td <= 5` under its 17-label, 6-H signature at any CNOT count.

### LRAT-Certified Exact 2D `(CX, Td)` Frontiers for `tof_3` and `barenco_tof_3`

Splitting over all enumerated Hadamard chains (`25` for `tof_3`, `80` for `barenco_tof_3`) and certifying every chain with a stream-checked LRAT UNSAT proof establishes the complete exact 2D `(CX, Td)` frontier for each frozen signature. All **105 `any Td` proofs** (`25` for `tof_3 CX <= 11` and `80` for `barenco_tof_3 CX <= 12`) were regenerated cleanly with `proofs/full.py` **without** the unsound consecutive-identical-CNOT forbidding clause (allowing intermediate T/S phase-gadget detours) and passed dual independent RUP-LRAT verification (`proofs/theorem5_any_td_lrat_receipts.json`).

| Frozen Signature | Refuted Budget | Chains (All UNSAT) | LRAT Checked | Additions | Notes |
|---|---|---:|---:|---:|---|
| `tof_3` | `CX <= 11, any Td` | 25 / 25 | 1.11 GB | 3,521,255 | Regenerated Clause-1-free, dual-LRAT verified |
| `tof_3` | `CX <= 12, Td <= 9` | 25 / 25 | 4.17 GB | 9,656,552 | `D > 0` (`sym=False`) |
| `tof_3` | `CX <= 13, Td <= 7` | 25 / 25 | 7.20 GB | 16,357,007 | `D > 0` (`sym=False`) |
| `barenco_tof_3` | `CX <= 12, any Td` | 80 / 80 | 3.12 GB | 10,766,049 | Regenerated Clause-1-free, dual-LRAT verified |
| `barenco_tof_3` | `CX <= 13, Td <= 15` | 80 / 80 | 6.95 GB | 18,656,518 | `D > 0` (`sym=False`) |
| `barenco_tof_3` | `CX <= 14, Td <= 13` | 80 / 80 | 11.83 GB | 28,838,043 | `D > 0` (`sym=False`) |
| `barenco_tof_3` | `CX <= 15, Td <= 11` | 80 / 80 | 22.70 GB | 51,235,855 | `D > 0` (`sym=False`) |
| `barenco_tof_3` | `CX <= 16, Td <= 9` | 80 / 80 | 36.90 GB | 78,737,201 | `D > 0` (`sym=False`) |

- **`tof_3` (frozen 15-T, 6-H signature):** Exact 2D `(CX, Td)` frontier is **`(12, 10), (13, 8), (14, 6)`**.
- **`barenco_tof_3` (frozen 16-T, 8-H signature):** Exact 2D `(CX, Td)` frontier is **`(13, 16), (14, 14), (15, 12), (16, 10), (17, 8)`**.

**Scope.** Frozen odd-parity signature, output row space, and Hadamard count. Alternate signatures, additional Hadamards, or ancillas are outside scope.

---

## Reproducing the Proofs

```bash
# 1. Verify 21/21 hostile LRAT controls
python3 -B proofs/hostile_controls.py

# 2. Re-run Theorem 5 T-depth flag enumerations (patched Q_full flags.cpp + flags.py)
python3 -B proofs/theorem5.py

# 3. Replay Theorem 1 & Theorem 3 stored/streamed LRAT certificates
python3 -B proofs/replay.py 0 1

# 4. Replay Theorem 2 large LRAT streams (requires cadical in PATH)
python3 -B proofs/replay.py 0 1 T2

# 5. Regenerate and stream-check Theorem 5 Clause-1-free any-Td LRAT proofs
python3 -B proofs/chain_prove.py tof_3 11 0 0 1
python3 -B proofs/chain_prove.py barenco_tof_3 12 0 0 1
```

# Exact Clifford+T CNOT, T-Count, and T-Depth Trade-Off Circuits and LRAT-Certified Lower Bounds Across 16 Benchmarks

**Author:** Wayde Lyle (ORCID: `0009-0002-3379-4540`, Independent, Isle of Man)  
**Date:** 2026-12-30 UTC

---

## Abstract

We present **115 exact, zero-ancilla, non-dominated `(CX, T, Td)` Clifford+T trade-off circuits** across 16 canonical Feynman/Nam reversible arithmetic and multi-controlled-Toffoli benchmarks (`n = 5` to `19` qubits), alongside **530 machine-checked LRAT UNSAT lower-bound proofs (485 stream-checked + 45 stored-file checked, 96.49 GB total)** and exhaustive Hadamard-chain T-depth lower bounds. Every released circuit is verified across all `2^n` computational basis columns (`14,983,360` columns total) in exact 128-bit dyadic cyclotomic arithmetic `Z[1/2, omega_8]` with exact global phase `+1` (`omega_8^0`), zero ancillas, unrestricted arbitrary inputs, fixed output wire order, and strictly primitive gates `{cx, h, t, tdg, s, sdg, x, y, z}`.

Compared against public original-width unitary baselines as of `2026-12-30 UTC` -- including `Foundation-0/math0` PR `#498` (`2026-12-30 03:20 UTC`), PR `#499` (`2026-12-30 04:01 UTC`), PR `#462`, and PR `#454`, `seglovmaksim695-creator/qopt` (both `best_unitary` and zero-ancilla `strict` unitary files), the **Tokens for Progress** Clifford+T campaign, and **Quarl** (OOPSLA 2024, Table 3, CNOT only) -- our strongest new circuit results are:
- **`mod_mult_55` (`n = 9`):** A 5-point 17-T curve from `(28, 17, 11)` to `(33, 17, 6)`, reducing CNOT count by **-19.5%** vs `math0 PR #498 (41, 17, 6)` at `Td = 6` (`-44.1%` vs `PR #462 (59, 17, 6)`), **-24.3%** vs `PR #454 (37, 17, 14)`, and **-22.2%** vs `Quarl (36 CX)`, while Theorem 5 proves `Td <= 5` is impossible for this 17-label, 6-H signature at any CNOT count.
- **Multi-controlled Toffoli families (`tof_3..10`, `barenco_tof_3..10`):** Complete 3D trade-off families cutting CNOT count at minimum T-depth by **-29.2% to -48.5%** vs `PR #462`, strictly dominating `qopt` on all 8 benchmarks, and lowering CNOT count below `Quarl` on `barenco_tof_4`, `barenco_tof_5`, `tof_10`, and `barenco_tof_10`.
- **`mod5_4` (`n = 5`) exact optimality:** `(11, 7, 3)` cuts CNOT count by **-15.4%** vs `PR #498 (13, 7, 3)`; `(10, 7, 4)` matches the public **Tokens for Progress** witness (`art_nc1vny6jjf`); and **Theorem 2** provides dual-checked LRAT proofs (`2.15 GB`) certifying both points as the exact `(CX, Td)` optima of the 5-wire, 2-H, `<= 7`-T class.
- **Certified 2D `(CX, Td)` frontiers (`tof_3`, `barenco_tof_3`):** 475 stream-checked LRAT proofs (including 105 freshly regenerated Clause-1-free `any Td` proofs) certify the exact 2D `(CX, Td)` frontiers of the frozen signatures of `tof_3` and `barenco_tof_3`.

---

## 1. Strict Ruleset and Verification Protocol

Every released circuit satisfies all seven rules simultaneously:
1. **Exact unitary equivalence:** `U_cand = U_ref` on all `2^n` computational basis inputs (unrestricted arbitrary inputs, NOT restricted to `|0>` target inputs).
2. **Exact global phase `+1` (`omega_8^0`):** Verified directly in `Z[1/2, omega_8]` with zero floating-point arithmetic (`verification/exact_verify.cpp`, 128-bit integer overflow guards at `2^114`).
3. **Zero ancillas (original width `n`):** Exact qubit count of the canonical `meamy/feynman` benchmark.
4. **Fixed canonical output wire order:** No implicit output qubit permutation.
5. **All-to-all connectivity, strictly primitive Clifford+T gate set:** Only `{cx, h, t, tdg, s, sdg, x, y, z}` (no `ccx`, `cz`, `rz`, custom `gate` definitions, `measure`, `reset`, or `barrier`).
6. **Exact wire-DAG T-depth (`Td`):** Longest path of `T`/`Tdg` gates in the circuit wire dependency DAG (all non-T Clifford gates have weight 0; each `T`/`Tdg` has weight 1).
7. **Canonical `.qc == .qasm` reference agreement:** All 16 canonical Feynman `.qc` and `.qasm` benchmark files were cross-checked across all `2^n` columns (`16/16 PASS` at global phase `+1`).

Running `scripts/verify_all_circuits.py --jobs 4` confirms:
- **115 / 115** surviving circuits PASS exact `Z[1/2, omega_8]` verification across **14,983,360** basis columns (including `n = 14, 15, 19`).
- **0** metric discrepancies and **0** pairwise 3D nondomination violations `(CX, T, Td)` within any benchmark.
- **18 / 18** hostile corrupted-circuit negative controls REJECTED (dropped `t`, dropped `cx`, `t -> tdg`, `tdg -> t`, wire swap, reversed `cx`, extra ancilla, global phase `omega_8^1`, global phase `-1`, relative phase `z`, output bit flip `x`, `cz`, `ccx`, `creg`/`measure`, `reset`, custom `gate`, duplicate `cx q[0],q[0]`, and `barrier`).

---

## 2. Explicit Pruning of 17 Dominated Circuits

An initial candidate pool contained 132 verified circuits across the 16 benchmarks. To avoid presenting locally unpolished points as a trade-off frontier, we tested the pool against a fast (15-20 second, single-threaded) random-walk CNOT local optimizer using only standard gate commutations and four CNOT rewrite identities seeded solely from public circuits (`math0 PR #454`, `PR #462`, `PR #498`, `qopt`).

That walk strictly dominated **17 of the 132 circuits**:
- `vbe_adder_3` (1 pruned): `(41, 23, 7)` (walk from `#498` reached `(39, 23, 7)`).
- `gf2^4_mult` (3 pruned): `(131, 39, 4)`, `(119, 39, 11)`, `(117, 39, 15)` (walk from `#498` reached `(115, 39, 4)`). Note that prior to pruning, `(131, 39, 4)` reduced CNOT count by `-5.1%` vs `PR #498 / PR #499 (138, 39, 4)` (not `-63.5%` vs `PR #462`).
- `rc_adder_6` (4 pruned): `(103, 47, 13)`, `(73, 47, 14)`, `(72, 47, 15)`, `(71, 47, 16)` (walk from `#498` reached `(71, 47, 13)` and `(70, 47, 14)`).
- `csla_mux_3` (5 pruned): `(125, 39, 7)`, `(108, 39, 9)`, `(106, 39, 10)`, `(103, 39, 11)`, `(79, 39, 34)` (walks from `#462` and `#454` reached `(117, 39, 7)`, `(102, 39, 9)`, and `(75, 39, 31)`).
- `gf2^5_mult` (4 pruned): `(240, 61, 5)`, `(226, 61, 17)`, `(224, 61, 19)`, `(218, 61, 20)` (walk from `#498` reached `(233, 59, 4)` and `(213, 59, 15)`).

All **17** dominated circuits were removed from `circuits/`, leaving strictly the **115 surviving non-dominated circuits**. Because uncertified circuits may still be improvable by further optimization, we describe the surviving curves as **non-dominated `(CX, T, Td)` Clifford+T trade-off circuits (best known to us as of 2026-12-30 UTC)** rather than claiming global Pareto optimality except where backed by an explicit machine-checked proof (Theorems 1, 2, and 5).

---

## 3. Complete 16-Benchmark Comparison Against Public Baselines

Baselines compared (`data/BASELINES.json`, verified `2026-12-30 UTC`):
- **`Foundation-0/math0` PR #498** (`62cd1a3a`, open, `2026-12-30 03:20 UTC`): Fixed-width arithmetic trade-offs covering 7 of the 16 benchmarks (`mod5_4`, `mod_mult_55`, `vbe_adder_3`, `mod_red_21`, `gf2^4_mult`, `rc_adder_6`, `gf2^5_mult`).
- **`Foundation-0/math0` PR #499** (`e15f901b`, open, `2026-12-30 04:01 UTC`): Lean formal verification of `gf2^4_mult (138, 39, 4)` and exact arithmetic circuits.
- **`Foundation-0/math0` PR #462** (`c3c04c36`, open): Lexicographic `(T, T-depth, CX)` optimizer across all 16 benchmarks (often high CNOT count because CNOT is tertiary).
- **`Foundation-0/math0` PR #454** (`8b10b516`, open): Covers `mod_mult_55`, `rc_adder_6`, `csla_mux_3`.
- **`seglovmaksim695-creator/qopt`** (`f5034614`): Unitary mode (`best_unitary` on all 16 benchmarks) PLUS zero-ancilla measurement-free unitary files from `strict` (`gf2^4_mult (115, 58, 31)`, `gf2^5_mult (183, 90, 53)`, `csla_mux_3 (70, 64, 25)`). Measurement-based/ancilla-expanded files are excluded.
- **Tokens for Progress (`TfP`)**: Public Clifford+T leaderboard (`tokensforprogress.org/campaigns/clifford-t-records`), notably including `mod5_4 (10, 7, 4)` (`art_nc1vny6jjf`), `mod_mult_55 (46, 18, 11)`, `mod_red_21 (102, 65, 41)`, `gf2^4_mult (122, 39, 37)`, `csla_mux_3 (169, 40, 34)`, and `gf2^5_mult (195, 59, 54)`.
- **Quarl (Li et al., PACMPL OOPSLA 2024, arXiv:2307.10120, Table 3):** Nam gate set, CNOT count only (no T-depth reported, so compared on CNOT only). Across the 16 benchmarks, our minimum CNOT beats Quarl on **9 / 16**, ties Quarl on **6 / 16** (`tof_3`, `barenco_tof_3`, `tof_4`, `tof_5`, `rc_adder_6`, `gf2^4_mult`), and is 1 CX above Quarl on **`csla_mux_3`** (`64 vs 63`).

### 3.1 Recomputed Honest Reductions Against Best Public `(T, Td)` Comparators

| Benchmark | Representative Circuit (Ours) | Best Public Comparator at `<= T, <= Td` | Honest CNOT / T-Depth Delta | Secondary Comparison (`PR #462`) |
|---|---|---|---|---|
| `mod_mult_55` | `(33, 17, 6)` | `PR #498 (41, 17, 6)` | **-19.5% CX** (`41 -> 33`, equal `17 T, Td=6`) | `-44.1%` vs `(59, 17, 6)` |
| `mod_mult_55` | `(28, 17, 11)` | `PR #454 (37, 17, 14)` | **-24.3% CX, -3 Td** (`37 -> 28`, `14 -> 11`) | `-28.2%` CX vs `qopt (39, 35, 19)` |
| `mod5_4` | `(11, 7, 3)` | `PR #498 (13, 7, 3)` | **-15.4% CX** (`13 -> 11`, equal `7 T, Td=3`) | `-60.7%` vs `(28, 7, 3)` |
| `vbe_adder_3` | `(33, 23, 9)` | `PR #498 (39, 23, 10)` | **-15.4% CX, -1 Td** (`39 -> 33`, `10 -> 9`) | `-40.0%` vs `(55, 23, 9)` |
| `vbe_adder_3` | `(34, 23, 8)` | `PR #498 (39, 23, 10)` | **-12.8% CX, -2 Td** (`39 -> 34`, `10 -> 8`) | `-38.2%` & `-1 Td` vs `(55, 23, 9)` |
| `tof_3` | `(14, 15, 6)` | `PR #462 (20, 15, 6)` | **-30.0% CX** (`20 -> 14`) | (no `#498` entry) |
| `barenco_tof_3` | `(17, 16, 8)` | `PR #462 (24, 16, 8)` | **-29.2% CX** (`24 -> 17`) | (no `#498` entry) |
| `tof_4` | `(22, 23, 8)` | `PR #462 (36, 23, 8)` | **-38.9% CX** (`36 -> 22`) | (no `#498` entry) |
| `barenco_tof_4` | `(30, 24, 12)` | `PR #462 (46, 24, 12)` | **-34.8% CX** (`46 -> 30`) | (no `#498` entry) |
| `tof_5` | `(30, 31, 10)` | `PR #462 (56, 31, 10)` | **-46.4% CX** (`56 -> 30`) | (no `#498` entry) |
| `barenco_tof_5` | `(42, 32, 16)` | `PR #462 (68, 32, 16)` | **-38.2% CX** (`68 -> 42`) | (no `#498` entry) |
| `tof_10` | `(70, 71, 20)` | `PR #462 (136, 71, 20)` | **-48.5% CX** (`136 -> 70`) | (no `#498` entry) |
| `barenco_tof_10` | `(102, 72, 36)` | `PR #462 (178, 72, 36)` | **-42.7% CX** (`178 -> 102`) | (no `#498` entry) |
| `mod_red_21` | `(67, 66, 29)` | `PR #498 (116, 70, 29)` | **-42.2% CX, -4 T** (non-dominated vs `PR #462` 62T & `TfP` 65T) | `-46.8%` CX & `Td 22 vs 23` at `66T` |
| `rc_adder_6` | `(63, 47, 22)` | `PR #498 (63, 47, 27)` | **0% CX, -5 Td** (`(61,47,26)` cuts `-3.2% CX, -1 Td`) | low-CX trade-off vs `PR #498 (73,47,15)` |
| `csla_mux_3` | `(82, 39, 30)` | `PR #454 (86, 39, 39)` | **-4.7% CX, -9 Td** (`(64,48,15)` dominates `qopt (64,64,28)`) | low-CX trade-off vs `PR #462 (374,39,9)` |
| `gf2^4_mult` | `(79, 63, 20)` | `qopt (86, 68, 28)` | **-8.1% CX, -5 T, -8 Td** (low-CX trade-off vs `#498/#499` 39T) | pre-pruning `(131,39,4)` was `-5.1%` vs `#498 (138,39,4)` |
| `gf2^5_mult` | `(118, 91, 36)` | `qopt (132, 115, 43)` | **-10.6% CX, -24 T, -7 Td** (low-CX trade-off vs `#498` 59T) | pre-pruning `(240,61,5)` was `-1.6%` CX at `+2 T, +1 Td` |

Across all 16 benchmarks, our 115 surviving circuits strictly dominate **`16 / 16` `qopt` unitary** baselines, **`3 / 3` `math0 PR #454`** baselines, and **`11 / 16` `math0 PR #462`** baselines directly (`mod5_4`, `tof_3`, `barenco_tof_3`, `tof_4`, `barenco_tof_4`, `mod_mult_55`, `tof_5`, `barenco_tof_5`, `vbe_adder_3`, `tof_10`, `barenco_tof_10`), while providing non-dominated low-CX trade-offs on the remaining **5 / 16** benchmarks (`mod_red_21`, `gf2^4_mult`, `rc_adder_6`, `csla_mux_3`, `gf2^5_mult`).

---

## 4. Machine-Checked Lower Bounds (Theorems 1-5)

Full mathematical statements, scope qualifiers, CNF hashes, and reproduction instructions are given in `paper/LOWER_BOUNDS.md` and `data/LOWER_BOUNDS_MASTER.json`. In summary:

1. **530 LRAT UNSAT proofs (485 stream-checked + 45 stored-file checked, 96.49 GB total)** verified by `proofs/strict_lrat_check.cpp` (which rejects `21/21` hostile LRAT mutations in `proofs/hostile_controls.py`).
2. **Theorem 1 (`CCZ` & `RTOF`):** Explicitly credits classical 1D lower bounds by **Shende & Markov (2008)** (`CCZ CX >= 6`), **Gosset et al. (2013)** (`CCZ T >= 7`), **Amy et al. (2012) & Gheorghiu et al. (2021)** (`Toffoli Td = 3`), and **Song & Klappenecker (2003)** (`RTOF CX >= 3`). Certifies the joint `(CX, Td)` trade-offs: `Td <= 3` forces `CX >= 7` for 3-wire H-free `CCZ`, and `Td <= 3` forces `CX >= 4` for 3-wire 2-H `RTOF`.
3. **Theorem 2 (`mod5_4` Exact Frontier):** Explicitly credits **Tokens for Progress** (`art_nc1vny6jjf`) for the public `(10, 7, 4)` witness, and certifies via two stream-checked LRAT proofs (`708 MB` and `1.45 GB`) that `(10, 7, 4)` and `(11, 7, 3)` are the exact `(CX, Td)` optima over all 5-wire, 2-H, `<= 7`-T primitive Clifford+T circuits.
4. **Theorem 3 (Sub-Block Minima):** Exact LRAT-certified CNOT minima for fixed phase-polynomial sub-blocks (explicitly scoped as non-additive across full circuits).
5. **Theorem 4 (Algebraic Bounds):** Cleanly separates unconditional any-circuit lower bounds (connectivity, reduced Choi wire-Schmidt rank, stabilizer nullity) from frozen-signature algebraic bounds covering the **initial phase-polynomial signature set** (`data/theorem4_bounds.json`).
6. **Theorem 5 (Exhaustive Hadamard-Chain T-Depth & 2D Frontiers):**
   - **Rigidity Lemma & `Q_full` fix:** Both `paper/LOWER_BOUNDS.md` and `verification/flags.cpp` / `verification/flags.py` use the full symmetric quadratic form `Q_full` retaining path-variable diagonal entries `(a, a)` for `a >= n`, verified against an explicit 1-H path-variable diagonal counterexample. All 10 frozen signatures reproduce identical node counts, chain counts, and T-depth floors (`data/theorem5_tdepth.json`), with 9 tight signatures (noting `gf2^4_mult` `Td >= 4` also follows from `ceil(39 / 12) = 4`).
   - **Clause-1-free regenerated `any Td` LRAT proofs:** Removing the unsound consecutive-identical-CNOT symmetry-breaking clause from `proofs/full.py` (which could wrongly prune `CX(a,b); T(b); CX(a,b)` phase-gadget detours), all **105 `any Td` chain instances** (`25` chains for `tof_3 CX <= 11` and `80` chains for `barenco_tof_3 CX <= 12`) were freshly regenerated and passed **dual independent RUP-LRAT verification** (`4.23 GB`, `14,287,304` additions, recorded in `proofs/theorem5_any_td_lrat_receipts.json`), confirming the exact 2D `(CX, Td)` frontiers of `tof_3` (`(12,10), (13,8), (14,6)`) and `barenco_tof_3` (`(13,16), (14,14), (15,12), (16,10), (17,8)`).

---

## 5. Honest Limitations and Open Questions

1. **Zero-ancilla baselines not dominated by our 115-circuit set:** Public zero-ancilla circuits outside our surviving trade-off set include `math0 PR #498` 59-T `gf2^5_mult` circuits (`(244, 59, 4)` to `(227, 59, 21)`), `math0 PR #498/#499` 39-T `gf2^4_mult (138, 39, 4)`, `math0 PR #462` `mod_red_21 (139, 62, 23)`, `Tokens for Progress` `gf2^5_mult (195, 59, 54)` and `mod_red_21 (102, 65, 41)`, `qopt` zero-ancilla `strict` files `gf2^4_mult (115, 58, 31)` and `gf2^5_mult (183, 90, 53)`, and `Quarl`'s `63 CX` `csla_mux_3` (Nam gate set, CNOT only).
2. **Scope of exact lower bounds:** Theorems 1, 2, 3, and 5 certify optimality within explicitly stated circuit/signature classes (e.g., 2-H `<= 7`-T circuits for Theorem 2; frozen phase-polynomial signatures for Theorem 5). Closing the gap between unconditional any-circuit lower bounds (Theorem 4 Column 1) and upper bounds when arbitrary extra Hadamards or alternate path-sum signatures are permitted remains open in general.
3. **Excluded benchmark `grover_5`:** Independently known to simplify to a pure Clifford circuit (`0 T, 0 CX`); excluded from the 16-benchmark suite to avoid inflating comparisons.

---

## References

- M. Amy, D. Maslov, M. Mosca, M. Roetteler (2012/2013), *A Meet-in-the-Middle Algorithm for Fast Synthesis of Depth-Optimal Quantum Circuits*, IEEE TCAD / arXiv:1206.0758.
- M. Amy, D. Maslov, M. Mosca (2013/2014), *Polynomial-Time T-Depth Optimization of Clifford+T Circuits via Matroid Partitioning (T-par)*, IEEE TCAD / arXiv:1303.2042.
- M. Amy, P. Azimzadeh, M. Mosca (2018), *On the Controlled-NOT Complexity of Controlled-NOT-Phase Circuits*, QST / arXiv:1712.01859.
- M. Beverland, E. Campbell, M. Howard, V. Kliuchnikov (2020), *Lower Bounds on the Non-Clifford Resources for Quantum Computations*, QST / arXiv:1904.01124.
- V. Gheorghiu, M. Mosca, P. Mukhopadhyay (2021), *T-Count and T-Depth of Any Multi-Qubit Unitary*, npj QI / arXiv:2101.03142.
- D. Gosset, V. Kliuchnikov, M. Mosca, V. Russo (2013/2014), *An Algorithm for the T-Count*, QIC / arXiv:1308.4134.
- J. Jiang, X. Wang (2023), *Lower Bound for the T-Count via Unitary Stabilizer Nullity*, PRA.
- Z. Li et al. (2024), *Quarl: A Learning-Based Quantum Circuit Optimizer*, PACMPL OOPSLA 2024 / arXiv:2307.10120.
- G. Meuli, M. Soeken, G. De Micheli (2018), *SAT-Based {CNOT, T} Quantum Circuit Synthesis*, RC 2018.
- Y. Nam, N. J. Ross, Y. Su, A. M. Childs, D. Maslov (2018), *Automated Optimization of Large Quantum Circuits with Continuous Parameters*, npj QI / arXiv:1710.07345.
- V. V. Shende, I. L. Markov (2008/2009), *On the CNOT-Cost of TOFFOLI Gates*, QIC / arXiv:0803.2316.
- G. Song, A. Klappenecker (2003), *Optimal Realizations of Simplified Toffoli Gates*, QIC / arXiv:quant-ph/0312225.
- Public benchmark and baseline archives: `meamy/feynman`, `Foundation-0/math0` (PRs `#454`, `#462`, `#498`, `#499`), `seglovmaksim695-creator/qopt`, and Tokens for Progress (`tokensforprogress.org/campaigns/clifford-t-records`).

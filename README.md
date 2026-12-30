# Exact Clifford+T CNOT, T-Count, and T-Depth Trade-Off Circuits and LRAT-Certified Lower Bounds Across 16 Benchmarks

This repository releases **115 exact, zero-ancilla, non-dominated `(CX, T, Td)` Clifford+T trade-off circuits** across 16 canonical Feynman/Nam benchmarks (`n = 5..19` qubits), together with **530 machine-checked LRAT UNSAT lower-bound proofs (485 stream-checked + 45 stored-file checked, 96.49 GB total proof text)** and exhaustive Hadamard-chain T-depth lower bounds.

Every circuit is verified across **all `2^n` computational basis columns** (`14,983,360` columns total) in exact 128-bit dyadic cyclotomic arithmetic `Z[1/2, omega_8]` with exact global phase `+1` (`omega_8^0`), zero ancillas, unrestricted arbitrary inputs, fixed canonical output wire order, and strictly primitive gates `{cx, h, t, tdg, s, sdg, x, y, z}`.

---

## Key Results

1. **Strongest Circuit Trade-Offs (Best Known to Us as of 2026-12-30 UTC):**
   - **`mod_mult_55` (`n = 9`):** Complete 5-point 17-T trade-off curve `(28, 17, 11)`, `(29, 17, 10)`, `(30, 17, 9)`, `(31, 17, 7)`, and `(33, 17, 6)`. At `(17 T, Td = 6)`, `(33, 17, 6)` reduces CNOT count by **-19.5%** vs the best public comparator `math0 PR #498 (41, 17, 6)` (and `-44.1%` vs `math0 PR #462 (59, 17, 6)`). At minimum CNOT, `(28, 17, 11)` cuts CNOT count by **-24.3%** vs `math0 PR #454 (37, 17, 14)` and **-22.2%** vs `Quarl (36 CX)`, while Theorem 5 certifies `Td <= 5` is impossible for this 17-label, 6-H signature at any CNOT count.
   - **`tof_*` and `barenco_tof_*` Families (`n = 5, 7, 9, 19`):** Strong 3D `(CX, T, Td)` curves across all 8 benchmarks, cutting CNOT count at minimum T-depth by **-29.2% to -48.5%** vs `math0 PR #462`, strictly dominating `qopt` unitary across all 8 benchmarks, and lowering minimum CNOT below `Quarl` on `barenco_tof_4` (`22 vs 24`), `barenco_tof_5` (`30 vs 36`), `tof_10` (`54 vs 64`), and `barenco_tof_10` (`70 vs 102`).
   - **`mod5_4` (`n = 5`) and Theorem 2 Exact Optimality:** `(11, 7, 3)` cuts CNOT count by **-15.4%** vs the best public comparator `math0 PR #498 (13, 7, 3)` (and `-60.7%` vs `math0 PR #462 (28, 7, 3)`). The low-CX point `(10, 7, 4)` was already achieved publicly by **Tokens for Progress** (`art_nc1vny6jjf`); **Theorem 2** provides the dual-checked LRAT optimality proof (`2.15 GB`) certifying that `(10, 7, 4)` and `(11, 7, 3)` are the **exact `(CX, Td)` optima among all 5-wire, 2-H, `<= 7`-T circuits**.
   - **Low-CX Trade-Offs on Arithmetic Benchmarks:** Non-dominated low-CX circuits on `vbe_adder_3` (`(33, 23, 9)` cuts `-15.4% CX` and `-1 Td` vs `math0 PR #498 (39, 23, 10)`), `mod_red_21` (`58 CX` vs `qopt 61 CX` and `Quarl 74 CX`), `rc_adder_6` (`61..68 CX`), `csla_mux_3` (`64..98 CX`, noting `Quarl` reports `63 CX` without T-depth), `gf2^4_mult` (`79..81 CX` at 63 T), and `gf2^5_mult` (`118..122 CX` at 91 T).
2. **Certified Lower Bounds (`paper/LOWER_BOUNDS.md`):**
   - **Theorem 1 (Joint `(CX, Td)` Bounds for `CCZ` and `RTOF`):** Building on classical 1D bounds (Shende & Markov 2008 for `CCZ CX >= 6`; Gosset et al. 2013 for `T >= 7`; Amy et al. 2012 & Gheorghiu et al. 2021 for Toffoli `Td = 3`; Song & Klappenecker 2003 for `RTOF CX >= 3`), LRAT certificates prove the joint trade-offs: `Td <= 3` forces `CX >= 7` for 3-wire H-free `CCZ`, and `Td <= 3` forces `CX >= 4` for 3-wire 2-H `RTOF`.
   - **Theorem 2 (`mod5_4`):** Exact `(CX, Td)` optimality of `(10, 7, 4)` and `(11, 7, 3)` over all 5-wire, 2-H, `<= 7`-T primitive Clifford+T circuits.
   - **Theorem 3 (Sub-Blocks):** LRAT-certified exact CNOT minima for fixed phase-polynomial sub-blocks (explicitly non-additive across full circuits).
   - **Theorem 4 (Suite-Wide Algebraic Bounds):** Unconditional any-circuit bounds cleanly separated from frozen-signature bounds for the initial phase-polynomial signature set.
   - **Theorem 5 (Exhaustive Hadamard-Chain T-Depth & 2D Frontiers):** Using the full symmetric quadratic form `Q_full` (retaining path-variable diagonal entries `(a, a)` for `a >= n`), exhaustive flag enumeration certifies exact T-depth floors across 10 frozen signatures (9 tight, noting `gf2^4_mult` `Td >= 4` also follows from `ceil(39/12) = 4`), and 475 stream-checked LRAT proofs (including **105 freshly regenerated Clause-1-free `any Td` proofs**, dual-checked in `proofs/theorem5_any_td_lrat_receipts.json`) certify the exact 2D `(CX, Td)` frontiers for the frozen signatures of `tof_3` and `barenco_tof_3`.

---

## 16-Benchmark Summary vs Public Baselines

All tuples are `(CX, T+Tdg, DAG T-depth)`. Baselines were verified as of `2026-12-30 UTC` (`data/BASELINES.json`). `math0` PRs `#454`, `#462`, `#498` (`2026-12-30 03:20 UTC`), and `#499` (`2026-12-30 04:01 UTC`, Lean proof of `gf2^4_mult (138, 39, 4)`) were open PRs on `Foundation-0/math0`. `Quarl` (OOPSLA 2024, Table 3, Nam gate set) reports CNOT count only without T-depth.

| Benchmark | `n` | `qopt` Unitary | `math0 PR #462` | `math0 PR #498` / `#454` / `TfP` | `Quarl` CX | Ours Min-CX | Ours Min-Td | Pts | Best Honest Comparison vs Public |
|---|---:|---|---|---|---:|---|---|---:|---|
| `mod5_4` | 5 | `(10, 7, 5)` | `(28, 7, 3)` | `#498 (13,7,3)`; `TfP (10,7,4)` | 13 | `(10, 7, 4)` | `(11, 7, 3)` | 2 | `-15.4%` CX vs `#498` at `Td=3`; ties `TfP` at `(10,7,4)`; Thm 2 exact |
| `tof_3` | 5 | `(12, 15, 12)` | `(20, 15, 6)` | -- | 12 | `(12, 15, 10)` | `(14, 15, 6)` | 3 | `-30.0%` CX vs `#462` at `Td=6`; ties `Quarl`; Thm 5 exact |
| `barenco_tof_3` | 5 | `(14, 16, 16)` | `(24, 16, 8)` | -- | 13 | `(13, 16, 16)` | `(17, 16, 8)` | 5 | `-29.2%` CX vs `#462` at `Td=8`; ties `Quarl`; Thm 5 exact |
| `tof_4` | 7 | `(18, 23, 18)` | `(36, 23, 8)` | -- | 18 | `(18, 23, 14)` | `(22, 23, 8)` | 5 | `-38.9%` CX vs `#462` at `Td=8`; ties `Quarl`; `Td=8` exact |
| `barenco_tof_4` | 7 | `(24, 24, 24)` | `(46, 24, 12)` | -- | 24 | `(22, 24, 24)` | `(30, 24, 12)` | 6 | `-34.8%` CX vs `#462` at `Td=12`; `-2` CX vs `Quarl`; `Td=12` exact |
| `mod_mult_55` | 9 | `(39, 35, 19)` | `(59, 17, 6)` | `#498 (41,17,6)`; `#454 (37,17,14)`; `TfP (46,18,11)` | 36 | **`(28, 17, 11)`** | **`(33, 17, 6)`** | 5 | **`-19.5%` CX vs `#498` at `Td=6`**; `-24.3%` vs `#454`; `Td=6` exact |
| `tof_5` | 9 | `(24, 31, 24)` | `(56, 31, 10)` | -- | 24 | `(24, 31, 18)` | `(30, 31, 10)` | 7 | `-46.4%` CX vs `#462` at `Td=10`; ties `Quarl`; `Td=10` exact |
| `barenco_tof_5` | 9 | `(32, 32, 32)` | `(68, 32, 16)` | -- | 36 | `(30, 32, 32)` | `(42, 32, 16)` | 5 | `-38.2%` CX vs `#462` at `Td=16`; `-6` CX vs `Quarl` |
| `vbe_adder_3` | 10 | `(28, 24, 15)` | `(55, 23, 9)` | `#498 (39,23,10), (35,23,16)` | 32 | `(28, 24, 14)` | `(34, 23, 8)` | 8 | **`-15.4%` CX & `-1 Td`** vs `#498` at `(33,23,9)`; `-12.8%` & `-2 Td` at `(34,23,8)` |
| `mod_red_21` | 11 | `(61, 73, 45)` | `(139, 62, 23)` | `#498 (116,70,29)..(85,73,48)`; `TfP (102,65,41)` | 74 | `(58, 66, 38)` | `(74, 66, 22)` | 13 | Beats `qopt` & `#498` on all 3 axes; trade-off vs `#462` (`62T`) & `TfP` (`65T`) |
| `gf2^4_mult` | 12 | `(86, 68, 28)` | `(359, 39, 4)` | `#498/#499 (138,39,4)`; `TfP (122,39,37)`; `qopt* (115,58,31)` | 79 | `(79, 63, 20)` | `(81, 63, 14)` | 3 | Beats `qopt` unitary; ties `Quarl` CX; 39-T points pruned (see below) |
| `rc_adder_6` | 14 | `(65, 47, 42)` | `(109, 47, 14)` | `#498 (73,47,15), (63,47,27)`; `#454 (73,47,35)` | 61 | `(61, 47, 26)` | `(68, 47, 17)` | 5 | Beats `qopt`, `#454`, & `#498 (63,47,27)`; ties `Quarl`; low-CX trade-off |
| `csla_mux_3` | 15 | `(64, 64, 28)` | `(374, 39, 9)` | `#454 (86,39,39)`; `TfP (169,40,34)`; `qopt* (70,64,25)` | 63 | `(64, 48, 15)` | `(93, 44, 12)` | 16 | Beats `qopt`, `#454`, `TfP`; `Quarl` has `63 CX` (no Td); trade-off vs `#462` |
| `gf2^5_mult` | 15 | `(132, 115, 43)` | `(610, 59, 4)` | `#498 (244,59,4)..(227,59,21)`; `TfP (195,59,54)`; `qopt* (183,90,53)` | 132 | `(118, 91, 36)` | `(122, 91, 18)` | 5 | Beats `qopt` unitary & `Quarl` CX (`-14 CX`); low-CX trade-off vs 59-T baselines |
| `tof_10` | 19 | `(54, 71, 54)` | `(136, 71, 20)` | -- | 64 | `(54, 71, 38)` | `(70, 71, 20)` | 17 | `-48.5%` CX vs `#462` at `Td=20`; `-10` CX vs `Quarl` |
| `barenco_tof_10` | 19 | `(72, 72, 72)` | `(178, 72, 36)` | -- | 102 | `(70, 72, 72)` | `(102, 72, 36)` | 10 | `-42.7%` CX vs `#462` at `Td=36`; `-32` CX vs `Quarl` |

*Notes:* `qopt*` denotes zero-ancilla, measurement-free unitary circuits from the `qopt` `strict` directory (`gf2^4_mult (115, 58, 31)`, `gf2^5_mult (183, 90, 53)`, `csla_mux_3 (70, 64, 25)`). Seventeen circuits from an earlier 132-circuit set (`vbe_adder_3 (41,23,7)`, three 39-T `gf2^4_mult` points including `(131,39,4)` which was `-5.1%` vs `#498 (138,39,4)`, four high-CX `rc_adder_6` points, five 39-T `csla_mux_3` points, and four 61-T `gf2^5_mult` points) were pruned because a 15-20 second local CNOT random walk seeded from public circuits strictly dominated them; only the **115 surviving non-dominated circuits** are released here.

---

## Figures

| Figure | Description |
|---|---|
| `figures/fig1_tradeoff_frontiers.png` | Non-dominated `(CX, T, Td)` trade-off curves for `mod_mult_55`, `vbe_adder_3`, `tof_5`, and `csla_mux_3` against `math0 PR #498`, `PR #462`, `PR #454`, `qopt`, and `Tokens for Progress`, with Theorem 5 infeasible walls. |
| `figures/fig2_suite_comparison.png` | 16-benchmark comparison showing honest CNOT reductions against the best public `(T, Td)` comparator (`PR #498` where present, else `PR #462`) and T-depth reductions against `qopt` unitary (`16/16`). |
| `figures/fig3_certified_lower_bounds.png` | Machine-checked LRAT exact 2D `(CX, Td)` frontiers for `mod5_4`, `tof_3`, and `barenco_tof_3` alongside Theorem 5's 9 tight exact T-depth signatures. |

---

## Repository Structure

- `benchmarks/qc/`, `benchmarks/qasm/`: Canonical 16 Feynman/Nam reference operators (verified 16/16 `.qc == .qasm` at global phase `+1`).
- `circuits/`: All **115** verified non-dominated OpenQASM 2.0 Clifford+T circuits.
- `data/`: `CIRCUIT_SUMMARY.json`, `BASELINES.json`, `LOWER_BOUNDS_MASTER.json`, `theorem4_bounds.json`, and `theorem5_tdepth.json`.
- `figures/`: Publication-grade PNG and SVG figures (`scripts/generate_figures.py`).
- `paper/`: Full technical manuscript (`paper/MANUSCRIPT.md`) and mathematical lower-bound documentation (`paper/LOWER_BOUNDS.md`).
- `proofs/`: Patched Clause-1-free `full.py`, `chainfloor.py`, `chain_prove.py`, `strict_lrat_check.cpp`, `hostile_controls.py`, 55 Theorem 1-3 CNFs & receipts (45 stored `.lrat.gz`), 475 Theorem 5 chain receipts, and `theorem5_any_td_lrat_receipts.json` (105 regenerated Clause-1-free `any Td` proofs).
- `verification/`: Standalone C++20 128-bit exact `Z[1/2, omega_8]` verifier (`exact_verify.cpp`), Python exact verifier (`verifier_exact.py`), and `Q_full`-patched Hadamard-chain flag enumerators (`flags.cpp`, `flags.py`).
- `SHA256SUMS`: Cryptographic manifest covering all repository files.

---

## Quick Verification

```bash
# 1. Verify file integrity manifest
shasum -a 256 -c SHA256SUMS

# 2. Run full exact Z[1/2, omega_8] unitary verification across all 115 circuits,
#    16 canonical .qc == .qasm checks, 3D nondomination, and 18 hostile controls
python3 -B scripts/verify_all_circuits.py --jobs 4

# 3. Verify 21/21 hostile LRAT controls on strict_lrat_check.cpp
python3 -B proofs/hostile_controls.py

# 4. Re-run patched Q_full Theorem 5 T-depth flag enumerations (flags.cpp + flags.py)
python3 -B proofs/theorem5.py

# 5. Replay Theorem 1 & 3 stored LRAT proofs (requires cadical for stream-checked proofs)
python3 -B proofs/replay.py 0 1
```

## License

MIT License (see `LICENSE`).

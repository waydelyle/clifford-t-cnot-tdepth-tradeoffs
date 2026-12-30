#!/usr/bin/env python3
"""Independent exact Z[1/2, omega_8] full-unitary verification of all surviving circuits,
16 canonical .qc == .qasm reference checks, 3D nondomination checks, and 18 hostile
corrupted-circuit negative controls.

Compiles verification/exact_verify.cpp to a temporary directory and runs exact 128-bit
dyadic cyclotomic simulation over all 2^n computational basis columns.
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
BENCHES = [
    "mod5_4", "tof_3", "barenco_tof_3", "tof_4", "barenco_tof_4",
    "mod_mult_55", "tof_5", "barenco_tof_5", "vbe_adder_3", "mod_red_21",
    "gf2^4_mult", "rc_adder_6", "csla_mux_3", "gf2^5_mult", "tof_10", "barenco_tof_10",
]


def compile_verifier(work: Path) -> Path:
    bin_p = work / "exact_verify"
    cxx = shutil.which("clang++") or shutil.which("g++") or "c++"
    subprocess.run(
        [cxx, "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-o", str(bin_p), str(REPO / "verification/exact_verify.cpp")],
        check=True,
    )
    return bin_p


def make_hostile_controls(work: Path) -> list[tuple[str, Path, Path]]:
    hdir = work / "hostile"
    hdir.mkdir(exist_ok=True)
    mm_ref = REPO / "benchmarks/qc/mod_mult_55.qc"
    mm_src = (REPO / "circuits/mod_mult_55_cx28_t17_td11.qasm").read_text()
    m5_ref = REPO / "benchmarks/qc/mod5_4.qc"
    m5_src = (REPO / "circuits/mod5_4_cx10_t7_td4.qasm").read_text()
    # Pick a circuit containing tdg for H04
    tdg_file = next(p for p in sorted((REPO / "circuits").glob("*.qasm")) if "\ntdg " in p.read_text())
    tdg_bench = re.fullmatch(r"(.+)_cx\d+_t\d+_td\d+\.qasm", tdg_file.name).group(1)
    tdg_ref = REPO / f"benchmarks/qc/{tdg_bench}.qc"
    tdg_src = tdg_file.read_text()

    def write(name: str, orig: str, text: str) -> Path:
        assert text != orig, f"Hostile mutation {name} produced identical text!"
        p = hdir / f"{name}.qasm"
        p.write_text(text)
        return p

    controls = [
        ("H01_drop_t", mm_ref, write("H01", mm_src, re.sub(r"t q\[\d+\];\n", "", mm_src, count=1))),
        ("H02_drop_cx", mm_ref, write("H02", mm_src, re.sub(r"cx q\[\d+\],q\[\d+\];\n", "", mm_src, count=1))),
        ("H03_t_to_tdg", mm_ref, write("H03", mm_src, re.sub(r"\bt (q\[\d+\];)", r"tdg \1", mm_src, count=1))),
        ("H04_tdg_to_t", tdg_ref, write("H04", tdg_src, re.sub(r"\btdg (q\[\d+\];)", r"t \1", tdg_src, count=1))),
        ("H05_wire_swap", m5_ref, write("H05", m5_src, m5_src.replace("q[0]", "Q_TMP").replace("q[1]", "q[0]").replace("Q_TMP", "q[1]"))),
        ("H06_cx_reverse", m5_ref, write("H06", m5_src, re.sub(r"cx q\[(\d+)\],q\[(\d+)\];", r"cx q[\2],q[\1];", m5_src, count=1))),
        ("H07_extra_ancilla", m5_ref, write("H07", m5_src, m5_src.replace("qreg q[5];", "qreg q[6];"))),
        ("H08_global_phase_w1", m5_ref, write("H08", m5_src, m5_src + "t q[0];\nx q[0];\nt q[0];\nx q[0];\n")),
        ("H09_global_phase_minus1", m5_ref, write("H09", m5_src, m5_src + "z q[0];\nx q[0];\nz q[0];\nx q[0];\n")),
        ("H10_relative_phase_z", m5_ref, write("H10", m5_src, m5_src + "z q[3];\n")),
        ("H11_output_bit_flip", m5_ref, write("H11", m5_src, m5_src + "x q[4];\n")),
        ("H12_illegal_cz", m5_ref, write("H12", m5_src, m5_src + "cz q[0],q[1];\n")),
        ("H13_illegal_ccx", m5_ref, write("H13", m5_src, m5_src + "ccx q[0],q[1],q[2];\n")),
        ("H14_illegal_measure", m5_ref, write("H14", m5_src, m5_src + "creg c[1];\nmeasure q[0] -> c[0];\n")),
        ("H15_illegal_reset", m5_ref, write("H15", m5_src, m5_src + "reset q[0];\n")),
        ("H16_custom_gate", m5_ref, write("H16", m5_src, m5_src.replace("qreg q[5];", "gate myg a { z a; }\nqreg q[5];"))),
        ("H17_self_cx", m5_ref, write("H17", m5_src, m5_src + "cx q[0],q[0];\n")),
        ("H18_barrier", m5_ref, write("H18", m5_src, m5_src + "barrier q[0];\n")),
    ]
    return controls


def main() -> None:
    t_start = time.time()
    with tempfile.TemporaryDirectory(prefix="ct_verify_") as td:
        work = Path(td)
        bin_p = compile_verifier(work)

        all_files = sorted((REPO / "circuits").glob("*.qasm"))
        grouped: dict[str, list[Path]] = {b: [] for b in BENCHES}
        for p in all_files:
            m = re.fullmatch(r"(.+)_cx(\d+)_t(\d+)_td(\d+)\.qasm", p.name)
            assert m is not None, f"Unexpected filename: {p.name}"
            grouped[m.group(1)].append(p)

        by_bench: dict[str, list[dict]] = {b: [] for b in BENCHES}
        total_cols = 0
        qc_parity_pass = 0

        def verify_bench_chunk(task: tuple[str, list[Path], bool]) -> tuple[str, bool, list[tuple[Path, dict]]]:
            b, cands, check_ref = task
            if check_ref:
                cmd = [
                    "nice", "-n", "15", str(bin_p), "batch",
                    str(REPO / f"benchmarks/qc/{b}.qc"),
                    str(REPO / f"benchmarks/qasm/{b}.qasm"),
                    *[str(p) for p in cands],
                ]
                r = subprocess.run(cmd, capture_output=True, text=True)
                lines = [json.loads(l) for l in r.stdout.splitlines() if l.strip()]
                assert r.returncode == 0 and lines and lines[0].get("ref_check") == "PASS", (b, r.returncode, r.stdout, r.stderr)
                return b, True, list(zip(cands, lines[1:]))
            else:
                out_pairs = []
                for p in cands:
                    r = subprocess.run(
                        ["nice", "-n", "15", str(bin_p), "single", str(REPO / f"benchmarks/qc/{b}.qc"), str(p)],
                        capture_output=True, text=True,
                    )
                    res = json.loads(r.stdout.strip())
                    assert r.returncode == 0 and res["ok"], (p.name, res)
                    out_pairs.append((p, res))
                return b, False, out_pairs

        jobs = 1
        if "--jobs" in sys.argv:
            jobs = max(1, int(sys.argv[sys.argv.index("--jobs") + 1]))

        tasks: list[tuple[str, list[Path], bool]] = []
        for b in BENCHES:
            cands = grouped[b]
            assert cands, f"No circuits for {b}"
            if jobs > 1 and b == "barenco_tof_10" and len(cands) > 1:
                tasks.append((b, cands[:1], True))
                for p in cands[1:]:
                    tasks.append((b, [p], False))
            else:
                tasks.append((b, cands, True))

        chunk_results = []
        if jobs > 1:
            with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
                chunk_results = list(ex.map(verify_bench_chunk, tasks))
        else:
            chunk_results = [verify_bench_chunk(t) for t in tasks]

        for b, checked_ref, pairs in chunk_results:
            if checked_ref:
                qc_parity_pass += 1
            for p, res in pairs:
                assert res["ok"] and res["status"] == "PASS" and res["detail"] == "EXACT_UNITARY_PHASE_PLUS_1", (p.name, res)
                m = re.fullmatch(r"(.+)_cx(\d+)_t(\d+)_td(\d+)\.qasm", p.name)
                f_cx, f_t, f_td = int(m.group(2)), int(m.group(3)), int(m.group(4))
                assert (res["cx"], res["t"], res["td_dag"]) == (f_cx, f_t, f_td), (p.name, res)
                total_cols += res["cols_checked"]
                by_bench[b].append({
                    "file": f"circuits/{p.name}",
                    "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
                    "qubits": res["width"],
                    "cx": res["cx"],
                    "t": res["t"],
                    "t_pos": res["t_pos"],
                    "tdg": res["tdg"],
                    "td_dag": res["td_dag"],
                    "h": res["h"],
                    "s": res["s"],
                    "s_pos": res["s_pos"],
                    "sdg": res["sdg"],
                    "x": res["x"],
                    "y": res["y"],
                    "z": res["z"],
                    "total_gates": res["total_gates"],
                    "asap_depth": res["asap_depth"],
                    "cx_depth": res["cx_depth"],
                    "global_phase_omega_power": 0,
                    "columns_checked": res["cols_checked"],
                    "max_nnz": res["max_nnz"],
                })
        for b in BENCHES:
            by_bench[b].sort(key=lambda x: (x["cx"], x["t"], x["td_dag"]))
            p0 = by_bench[b][0]
            print(f"  {b:15s}: .qc==.qasm PASS | {len(by_bench[b]):2d}/{len(by_bench[b]):2d} PASS | cols={p0['columns_checked']:,} | minCX=({p0['cx']},{p0['t']},{p0['td_dag']})", flush=True)

        # Pairwise 3D nondomination check within every benchmark
        dom_violations = 0
        for b in BENCHES:
            pts = by_bench[b]
            for i, a in enumerate(pts):
                for j, c in enumerate(pts):
                    if i == j:
                        continue
                    if a["cx"] <= c["cx"] and a["t"] <= c["t"] and a["td_dag"] <= c["td_dag"]:
                        dom_violations += 1
                        print(f"DOMINATION VIOLATION on {b}: {a['file']} dominates {c['file']}")
        assert dom_violations == 0

        # Run 18 hostile negative controls
        controls = make_hostile_controls(work)
        rejected = 0
        ctrl_results = []
        for name, ref_p, bad_p in controls:
            r = subprocess.run(
                ["nice", "-n", "15", str(bin_p), "single", str(ref_p), str(bad_p)],
                capture_output=True, text=True,
            )
            res = json.loads(r.stdout.strip())
            ok_rej = (r.returncode != 0 and not res["ok"])
            if ok_rej:
                rejected += 1
            ctrl_results.append({"control": name, "status": res["status"], "detail": res["detail"], "rejected": ok_rej})
        assert rejected == len(controls), f"Hostile controls: {rejected}/{len(controls)}"
        print(f"Canonical .qc == .qasm parity: {qc_parity_pass}/16 PASS", flush=True)
        print(f"Hostile circuit controls: {rejected}/{len(controls)} REJECTED", flush=True)

        dt = round(time.time() - t_start, 2)
        print(f"ALL {len(all_files)}/{len(all_files)} CIRCUITS VERIFIED ({total_cols:,} total columns, 0 nondomination violations) in {dt}s!", flush=True)

        if "--write-receipt" in sys.argv:
            out = {
                "verifier_source": "verification/exact_verify.cpp",
                "verifier_sha256": hashlib.sha256((REPO / "verification/exact_verify.cpp").read_bytes()).hexdigest(),
                "canonical_qc_qasm_parity": f"{qc_parity_pass}/16 PASS",
                "circuits_verified": len(all_files),
                "total_columns_checked": total_cols,
                "nondomination_violations": dom_violations,
                "hostile_controls_rejected": f"{rejected}/{len(controls)}",
                "seconds": dt,
                "benchmarks": by_bench,
                "hostile_controls": ctrl_results,
            }
            out_p = Path(sys.argv[sys.argv.index("--write-receipt") + 1])
            out_p.write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()

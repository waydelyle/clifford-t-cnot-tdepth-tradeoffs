#!/usr/bin/env python3
"""Independent exact Z[1/2, omega_8] full-unitary verification of all surviving circuits,
16 canonical .qc == .qasm reference checks, 3D nondomination checks, and 18 hostile
corrupted-circuit negative controls.

Compiles verification/exact_verify.cpp to a temporary directory and runs exact 128-bit
dyadic cyclotomic simulation over all 2^n computational basis columns.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import concurrent.futures
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

REPO = Path(__file__).resolve().parent.parent
_VERIF_DIR = REPO / "verification"
if str(_VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIF_DIR))

from release_guard import (  # noqa: E402
    _expect_error,
    decode_strict_utf8_lf,
    dumps_strict_json,
    is_clean_filename,
    is_same_or_descendant_inode,
    parse_bounded_int_str,
    parse_strict_json,
    publish_files_atomic,
    python_subprocess_flags,
    read_regular_file_bytes,
    require_exact_bool,
    require_exact_int,
    require_exact_mapping,
    require_exact_sequence,
    require_exact_str,
    resolve_safe_posix_path,
    split_lf_lines,
    verify_release_integrity,
)

BENCHES: tuple[str, ...] = (
    "mod5_4",
    "tof_3",
    "barenco_tof_3",
    "tof_4",
    "barenco_tof_4",
    "mod_mult_55",
    "tof_5",
    "barenco_tof_5",
    "vbe_adder_3",
    "mod_red_21",
    "gf2^4_mult",
    "rc_adder_6",
    "csla_mux_3",
    "gf2^5_mult",
    "tof_10",
    "barenco_tof_10",
)

_RE_CIRCUIT_FILE = re.compile(r"\A(.+)_cx([0-9]+)_t([0-9]+)_td([0-9]+)\.qasm\Z")
_RE_T_LINE = re.compile(r"\At q\[([0-9]+)\];\Z")
_RE_TDG_LINE = re.compile(r"\Atdg q\[([0-9]+)\];\Z")
_RE_CX_LINE = re.compile(r"\Acx q\[([0-9]+)\],q\[([0-9]+)\];\Z")


def parse_circuit_filename(filename: str) -> tuple[str, int, int, int]:
    require_exact_str(filename, "filename", non_empty=True)
    m = _RE_CIRCUIT_FILE.fullmatch(filename)
    if m is None:
        raise ValueError(f"Unexpected circuit filename: {filename!r}")
    bench = m.group(1)
    if bench not in BENCHES:
        raise ValueError(f"Unknown benchmark {bench!r} in filename {filename!r}")
    cx = parse_bounded_int_str(m.group(2), "cx", max_digits=6, min_value=0)
    t_cnt = parse_bounded_int_str(m.group(3), "t", max_digits=6, min_value=0)
    td = parse_bounded_int_str(m.group(4), "td", max_digits=6, min_value=0)
    return bench, cx, t_cnt, td


def compile_verifier(work: Path, repo_root: Path = REPO) -> Path:
    safe_work = resolve_safe_posix_path(work, allow_missing_leaf=False)
    safe_repo = resolve_safe_posix_path(repo_root, allow_missing_leaf=False)
    src_p = resolve_safe_posix_path(safe_repo / "verification/exact_verify.cpp", allow_missing_leaf=False)
    bin_p = safe_work / "exact_verify"
    cxx = shutil.which("clang++") or shutil.which("g++") or "c++"
    subprocess.run(
        [cxx, "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-o", str(bin_p), str(src_p)],
        check=True,
    )
    return bin_p


def _mutate_first_matching_line(
    src: str,
    matcher: re.Pattern[str],
    transform: Any,
    label: str,
) -> str:
    require_exact_str(src, "src", non_empty=True)
    require_exact_str(label, "label", non_empty=True)
    lines = split_lf_lines(src, keep_trailing_empty=False)
    out: list[str] = []
    mutated = False
    for ln in lines:
        if not mutated:
            m = matcher.fullmatch(ln)
            if m is not None:
                repl = transform(m)
                mutated = True
                if repl is not None:
                    out.append(repl)
                continue
        out.append(ln)
    if not mutated:
        raise RuntimeError(f"Hostile mutation {label} found no target line")
    return "\n".join(out) + "\n"


def make_hostile_controls(
    work: Path,
    repo_root: Path = REPO,
    *,
    bytes_cache: dict[tuple[int, int], bytes] | None = None,
) -> list[tuple[str, Path, Path]]:
    safe_work = resolve_safe_posix_path(work, allow_missing_leaf=False)
    safe_repo = resolve_safe_posix_path(repo_root, allow_missing_leaf=False)
    hdir = safe_work / "hostile"
    hdir.mkdir(exist_ok=True)

    mm_ref = resolve_safe_posix_path(safe_repo / "benchmarks/qc/mod_mult_55.qc")
    mm_src = decode_strict_utf8_lf(
        read_regular_file_bytes(safe_repo / "circuits/mod_mult_55_cx28_t17_td11.qasm", bytes_cache=bytes_cache),
        "mod_mult_55_cx28_t17_td11.qasm",
        allow_ascii_only=True,
    )
    m5_ref = resolve_safe_posix_path(safe_repo / "benchmarks/qc/mod5_4.qc")
    m5_src = decode_strict_utf8_lf(
        read_regular_file_bytes(safe_repo / "circuits/mod5_4_cx10_t7_td4.qasm", bytes_cache=bytes_cache),
        "mod5_4_cx10_t7_td4.qasm",
        allow_ascii_only=True,
    )

    tdg_file: Path | None = None
    tdg_src = ""
    for p in sorted((safe_repo / "circuits").glob("*.qasm")):
        txt = decode_strict_utf8_lf(
            read_regular_file_bytes(p, bytes_cache=bytes_cache),
            p.name,
            allow_ascii_only=True,
        )
        if "\ntdg " in txt:
            tdg_file = p
            tdg_src = txt
            break
    if tdg_file is None:
        raise RuntimeError("No circuit containing tdg gate found for hostile control H04")
    tdg_bench, _, _, _ = parse_circuit_filename(tdg_file.name)
    tdg_ref = resolve_safe_posix_path(safe_repo / f"benchmarks/qc/{tdg_bench}.qc")

    def write(name: str, orig: str, text: str) -> Path:
        require_exact_str(name, "name", non_empty=True)
        require_exact_str(orig, "orig", non_empty=True)
        require_exact_str(text, "text", non_empty=True)
        if text == orig:
            raise RuntimeError(f"Hostile mutation {name} produced identical text")
        p = hdir / f"{name}.qasm"
        p.write_bytes(text.encode("ascii"))
        return p

    controls: list[tuple[str, Path, Path]] = [
        ("H01_drop_t", mm_ref, write("H01", mm_src, _mutate_first_matching_line(mm_src, _RE_T_LINE, lambda _m: None, "H01"))),
        ("H02_drop_cx", mm_ref, write("H02", mm_src, _mutate_first_matching_line(mm_src, _RE_CX_LINE, lambda _m: None, "H02"))),
        ("H03_t_to_tdg", mm_ref, write("H03", mm_src, _mutate_first_matching_line(mm_src, _RE_T_LINE, lambda m: f"tdg q[{m.group(1)}];", "H03"))),
        ("H04_tdg_to_t", tdg_ref, write("H04", tdg_src, _mutate_first_matching_line(tdg_src, _RE_TDG_LINE, lambda m: f"t q[{m.group(1)}];", "H04"))),
        ("H05_wire_swap", m5_ref, write("H05", m5_src, m5_src.replace("q[0]", "Q_TMP").replace("q[1]", "q[0]").replace("Q_TMP", "q[1]"))),
        ("H06_cx_reverse", m5_ref, write("H06", m5_src, _mutate_first_matching_line(m5_src, _RE_CX_LINE, lambda m: f"cx q[{m.group(2)}],q[{m.group(1)}];", "H06"))),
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


def _validate_receipt_output_path(out_raw: str, repo_root: Path) -> tuple[Path, str]:
    require_exact_str(out_raw, "write_receipt", non_empty=True)
    safe_out = resolve_safe_posix_path(out_raw, allow_missing_leaf=True)
    safe_parent = resolve_safe_posix_path(safe_out.parent, allow_missing_leaf=False)
    leaf = safe_out.name
    if not is_clean_filename(leaf) or not leaf.endswith(".json"):
        raise ValueError(f"Receipt output filename must be a clean .json filename: {leaf!r}")
    repo_st = os.lstat(resolve_safe_posix_path(repo_root, allow_missing_leaf=False))
    repo_inode = (repo_st.st_dev, repo_st.st_ino)
    if is_same_or_descendant_inode(safe_parent, repo_inode):
        raise ValueError(
            f"Refusing to write receipt inside repository directory: {safe_out}"
        )
    return safe_parent, leaf


def _run_check_only(repo_root: Path) -> int:
    cache: dict[tuple[int, int], bytes] = {}
    report = verify_release_integrity(repo_root, bytes_cache=cache)
    summary_raw = read_regular_file_bytes(repo_root / "data/CIRCUIT_SUMMARY.json", bytes_cache=cache)
    summary = parse_strict_json(summary_raw, "data/CIRCUIT_SUMMARY.json")
    require_exact_mapping(summary, "data/CIRCUIT_SUMMARY.json")
    benches_map = require_exact_mapping(summary.get("benchmarks"), "benchmarks")
    if set(benches_map.keys()) != set(BENCHES):
        raise ValueError("CIRCUIT_SUMMARY.json benchmark set mismatch")
    total_circuits = 0
    for b in BENCHES:
        binfo = require_exact_mapping(benches_map[b], f"benchmarks[{b}]")
        circs = require_exact_sequence(binfo.get("circuits"), f"benchmarks[{b}].circuits", allowed_types=(list,), min_len=1)
        for c in circs:
            require_exact_mapping(c, "circuit_entry")
            rel = require_exact_str(c.get("file"), "circuit.file", non_empty=True)
            sha = require_exact_str(c.get("sha256"), "circuit.sha256", non_empty=True)
            raw = read_regular_file_bytes(repo_root / rel, bytes_cache=cache)
            actual_sha = hashlib.sha256(raw).hexdigest()
            if actual_sha != sha:
                raise ValueError(f"CIRCUIT_SUMMARY.json SHA-256 mismatch for {rel}")
            total_circuits += 1
    if total_circuits != 115:
        raise ValueError(f"Expected 115 circuits in CIRCUIT_SUMMARY.json, got {total_circuits}")
    print(
        f"CHECK-ONLY PASS: {report['files_verified']} files verified, "
        f"{report['pinned_immutable_verified']} immutable pins verified, "
        f"{total_circuits} circuits cross-checked, .zenodo.json={report['zenodo_version']}"
    )
    return 0


def _run_selftest() -> int:
    _expect_error(lambda: parse_circuit_filename("bad.qasm"), ValueError, "bad circuit filename")
    _expect_error(lambda: parse_circuit_filename(123), TypeError, "non-str circuit filename")  # type: ignore[arg-type]
    if parse_circuit_filename("mod5_4_cx10_t7_td4.qasm") != ("mod5_4", 10, 7, 4):
        raise RuntimeError("parse_circuit_filename valid case failed")
    _expect_error(
        lambda: _validate_receipt_output_path(str(REPO / "receipt.json"), REPO),
        ValueError,
        "in-repo receipt write rejected",
    )
    _run_check_only(REPO)
    # Propagate interpreter flags (-B/-O/-OO/-S) into subprocess invocation of verifier_exact.py
    cmd = [
        sys.executable,
        *python_subprocess_flags(),
        str(REPO / "verification/verifier_exact.py"),
        "--selftest",
    ]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"verifier_exact.py --selftest failed: {r.stdout}\n{r.stderr}")
    print("SELFTEST PASS: scripts/verify_all_circuits.py")
    return 0


def run_full_verification(jobs: int, write_receipt: str | None) -> int:
    require_exact_int(jobs, "jobs", min_value=1, max_value=128)
    if write_receipt is not None:
        receipt_dir, receipt_leaf = _validate_receipt_output_path(write_receipt, REPO)
    else:
        receipt_dir, receipt_leaf = None, None

    t_start = time.time()
    cache: dict[tuple[int, int], bytes] = {}
    verify_release_integrity(REPO, bytes_cache=cache)

    with tempfile.TemporaryDirectory(prefix="ct_verify_") as td:
        work = Path(td)
        bin_p = compile_verifier(work, REPO)

        all_files = sorted((REPO / "circuits").glob("*.qasm"))
        grouped: dict[str, list[Path]] = {b: [] for b in BENCHES}
        for p in all_files:
            bench, _, _, _ = parse_circuit_filename(p.name)
            grouped[bench].append(p)

        by_bench: dict[str, list[dict[str, Any]]] = {b: [] for b in BENCHES}
        total_cols = 0
        qc_parity_pass = 0

        def verify_bench_chunk(
            task: tuple[str, list[Path], bool],
        ) -> tuple[str, bool, list[tuple[Path, dict[str, Any]]]]:
            b, cands, check_ref = task
            require_exact_str(b, "bench", non_empty=True)
            require_exact_sequence(cands, "cands", allowed_types=(list,), min_len=1)
            require_exact_bool(check_ref, "check_ref")
            if check_ref:
                cmd = [
                    "nice",
                    "-n",
                    "15",
                    str(bin_p),
                    "batch",
                    str(REPO / f"benchmarks/qc/{b}.qc"),
                    str(REPO / f"benchmarks/qasm/{b}.qasm"),
                    *[str(p) for p in cands],
                ]
                r = subprocess.run(cmd, capture_output=True, text=True)
                raw_lines = [ln for ln in split_lf_lines(r.stdout) if ln.strip()]
                lines = [parse_strict_json(ln, f"exact_verify[{b}]") for ln in raw_lines]
                if r.returncode != 0 or not lines or lines[0].get("ref_check") != "PASS":
                    raise RuntimeError(
                        f"Reference check failed for {b}: rc={r.returncode} stdout={r.stdout!r} stderr={r.stderr!r}"
                    )
                if len(lines) - 1 != len(cands):
                    raise RuntimeError(
                        f"Verifier output line count mismatch for {b}: {len(lines) - 1} != {len(cands)}"
                    )
                return b, True, list(zip(cands, lines[1:]))
            out_pairs: list[tuple[Path, dict[str, Any]]] = []
            for p in cands:
                r = subprocess.run(
                    [
                        "nice",
                        "-n",
                        "15",
                        str(bin_p),
                        "single",
                        str(REPO / f"benchmarks/qc/{b}.qc"),
                        str(p),
                    ],
                    capture_output=True,
                    text=True,
                )
                res = parse_strict_json(r.stdout.strip(), p.name)
                if r.returncode != 0 or not res.get("ok"):
                    raise RuntimeError(f"Verification failed for {p.name}: {res}")
                out_pairs.append((p, res))
            return b, False, out_pairs

        tasks: list[tuple[str, list[Path], bool]] = []
        for b in BENCHES:
            cands = grouped[b]
            if not cands:
                raise RuntimeError(f"No circuits found for benchmark {b}")
            if jobs > 1 and b == "barenco_tof_10" and len(cands) > 1:
                tasks.append((b, cands[:1], True))
                for p in cands[1:]:
                    tasks.append((b, [p], False))
            else:
                tasks.append((b, cands, True))

        if jobs > 1:
            with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
                chunk_results = list(ex.map(verify_bench_chunk, tasks))
        else:
            chunk_results = [verify_bench_chunk(t) for t in tasks]

        for b, checked_ref, pairs in chunk_results:
            if checked_ref:
                qc_parity_pass += 1
            for p, res in pairs:
                if (
                    not res.get("ok")
                    or res.get("status") != "PASS"
                    or res.get("detail") != "EXACT_UNITARY_PHASE_PLUS_1"
                ):
                    raise RuntimeError(f"Exact unitary verification failed for {p.name}: {res}")
                _, f_cx, f_t, f_td = parse_circuit_filename(p.name)
                if (res["cx"], res["t"], res["td_dag"]) != (f_cx, f_t, f_td):
                    raise RuntimeError(
                        f"Filename metric mismatch for {p.name}: "
                        f"got {(res['cx'], res['t'], res['td_dag'])}, expected {(f_cx, f_t, f_td)}"
                    )
                cols_checked = require_exact_int(res["cols_checked"], "cols_checked", min_value=1)
                total_cols += cols_checked
                c_bytes = read_regular_file_bytes(p, bytes_cache=cache)
                by_bench[b].append(
                    {
                        "file": f"circuits/{p.name}",
                        "sha256": hashlib.sha256(c_bytes).hexdigest(),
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
                        "columns_checked": cols_checked,
                        "max_nnz": res["max_nnz"],
                    }
                )

        for b in BENCHES:
            by_bench[b].sort(key=lambda x: (x["cx"], x["t"], x["td_dag"]))
            p0 = by_bench[b][0]
            print(
                f"  {b:15s}: .qc==.qasm PASS | {len(by_bench[b]):2d}/{len(by_bench[b]):2d} PASS | "
                f"cols={p0['columns_checked']:,} | minCX=({p0['cx']},{p0['t']},{p0['td_dag']})",
                flush=True,
            )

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
        if dom_violations != 0:
            raise RuntimeError(f"Found {dom_violations} 3D nondomination violations")

        controls = make_hostile_controls(work, REPO, bytes_cache=cache)
        rejected = 0
        ctrl_results: list[dict[str, Any]] = []
        for name, ref_p, bad_p in controls:
            r = subprocess.run(
                ["nice", "-n", "15", str(bin_p), "single", str(ref_p), str(bad_p)],
                capture_output=True,
                text=True,
            )
            res = parse_strict_json(r.stdout.strip(), name)
            ok_rej = r.returncode != 0 and not res.get("ok")
            if ok_rej:
                rejected += 1
            ctrl_results.append(
                {"control": name, "status": res["status"], "detail": res["detail"], "rejected": ok_rej}
            )
        if rejected != len(controls):
            raise RuntimeError(f"Hostile controls rejected: {rejected}/{len(controls)}")

        print(f"Canonical .qc == .qasm parity: {qc_parity_pass}/16 PASS", flush=True)
        print(f"Hostile circuit controls: {rejected}/{len(controls)} REJECTED", flush=True)

        dt = round(time.time() - t_start, 2)
        print(
            f"ALL {len(all_files)}/{len(all_files)} CIRCUITS VERIFIED "
            f"({total_cols:,} total columns, 0 nondomination violations) in {dt}s!",
            flush=True,
        )

        if receipt_dir is not None and receipt_leaf is not None:
            verifier_bytes = read_regular_file_bytes(
                REPO / "verification/exact_verify.cpp", bytes_cache=cache
            )
            out = {
                "verifier_source": "verification/exact_verify.cpp",
                "verifier_sha256": hashlib.sha256(verifier_bytes).hexdigest(),
                "canonical_qc_qasm_parity": f"{qc_parity_pass}/16 PASS",
                "circuits_verified": len(all_files),
                "total_columns_checked": total_cols,
                "nondomination_violations": dom_violations,
                "hostile_controls_rejected": f"{rejected}/{len(controls)}",
                "seconds": dt,
                "benchmarks": by_bench,
                "hostile_controls": ctrl_results,
            }
            payload = (dumps_strict_json(out, indent=2) + "\n").encode("utf-8")
            publish_files_atomic(receipt_dir, [(receipt_leaf, payload)])

    return 0


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Independent exact Z[1/2, omega_8] verifier for all 115 circuits."
    )
    ap.add_argument("--jobs", type=str, default="1", help="Number of parallel verification jobs (1..128)")
    ap.add_argument("--write-receipt", type=str, default=None, help="Write JSON receipt outside repo")
    ap.add_argument("--check-only", action="store_true", help="Verify release integrity and circuit summary only")
    ap.add_argument("--selftest", action="store_true", help="Run built-in self-tests")
    args = ap.parse_args()

    if args.selftest:
        return _run_selftest()
    if args.check_only:
        return _run_check_only(REPO)
    jobs = parse_bounded_int_str(args.jobs, "jobs", max_digits=3, min_value=1, max_value=128)
    return run_full_verification(jobs=jobs, write_receipt=args.write_receipt)


if __name__ == "__main__":
    sys.exit(main())

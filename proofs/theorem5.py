"""Theorem 5: exact T-depth floors by exhaustive Hadamard-chain enumeration.
Two independent implementations (verification/flags.cpp and verification/flags.py) share only the rigidity lemma
(with full symmetric quadratic form Q_full retaining path-variable diagonal entries (a, a) for a >= n)."""
import hashlib, json, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path

H = Path(__file__).resolve().parent
REPO = H.parent
sys.path.insert(0, str(H))
sys.path.insert(0, str(REPO / "verification"))

from sa import prep, odd, quadtarget
import flags as FP

BEST = {
    "mod5_4": ("mod5_4_cx11_t7_td3.qasm", 3),
    "tof_3": ("tof_3_cx14_t15_td6.qasm", 6),
    "barenco_tof_3": ("barenco_tof_3_cx17_t16_td8.qasm", 8),
    "tof_4": ("tof_4_cx22_t23_td8.qasm", 8),
    "barenco_tof_4": ("barenco_tof_4_cx30_t24_td12.qasm", 12),
    "tof_5": ("tof_5_cx30_t31_td10.qasm", 10),
    "mod_mult_55": ("mod_mult_55_cx33_t17_td6.qasm", 6),
    "vbe_adder_3_23T": ("proofs/signatures/vbe_adder_3_23T.qasm (42 CX, 23 T, Td=7; signature witness)", 7),
    "vbe_adder_3_24T": (None, None),
    "gf2^4_mult": ("gf2^4_mult (131 CX, 39 T, Td=4 signature witness; also achieved by math0 PR #498 at 138 CX)", 4),
}


def compile_flags(build_dir: Path) -> Path:
    bin_path = build_dir / "flags_bin"
    if not bin_path.exists():
        cxx = shutil.which("clang++") or shutil.which("g++") or "c++"
        subprocess.run(
            [cxx, "-std=c++17", "-O3", "-o", str(bin_path), str(REPO / "verification/flags.cpp")],
            check=True,
        )
    return bin_path


def run_one(k: str, flags_bin: Path, build_dir: Path):
    p = H / "signatures" / f"{k}.qasm"
    q = build_dir / f"t5_{k}.in"
    s = prep([p], q)
    r = subprocess.run(["nice", "-n", "15", str(flags_bin), str(q), "300"], capture_output=True, text=True, check=True)
    q.unlink(missing_ok=True)
    j = json.loads(r.stdout)
    j["td_floor"] = min(map(int, j["floor_histogram"]))
    j["signature_circuit_sha256"] = hashlib.sha256(p.read_bytes()).hexdigest()
    j["achieved"], j["achieved_by"] = BEST[k][1], BEST[k][0]
    j["tight"] = j["td_floor"] == BEST[k][1]
    j["signature_sha256"] = hashlib.sha256(
        repr((s["n"], s["nh"], sorted(s["rows"]), odd(s), sorted(quadtarget(s)))).encode()
    ).hexdigest()
    j["flags_cpp_sha256"] = hashlib.sha256((REPO / "verification/flags.cpp").read_bytes()).hexdigest()
    j["flags_py_sha256"] = hashlib.sha256((REPO / "verification/flags.py").read_bytes()).hexdigest()
    if (s["nh"] <= 8 and "gf2" not in k) or (s["nh"] == 10 and s["n"] == 10 and "23T" in k):
        st = {}
        cnt = 0
        pats = set()
        T = odd(s)
        t0 = time.time()
        for ch in FP.chains(s, st):
            cnt += 1
            pats.add(tuple((min(a), max(a)) for a in FP.avail(T, ch).values()))
        j["python_crosscheck"] = dict(
            nodes=st["nodes"],
            chains=cnt,
            patterns=len(pats),
            agrees=(st["nodes"], cnt, len(pats)) == (j["nodes"], j["chains"], j["availability_patterns"]),
            seconds=round(time.time() - t0, 1),
        )
    return k, j


if __name__ == "__main__":
    keys = sys.argv[1:] or list(BEST.keys())
    with tempfile.TemporaryDirectory(prefix="ct_flags_") as td:
        build_dir = Path(td)
        flags_bin = compile_flags(build_dir)
        out_path = REPO / "data/theorem5_tdepth.json"
        out_path.parent.mkdir(parents=True, exist_ok=True)
        res = {}
        for k in keys:
            _, j = run_one(k, flags_bin, build_dir)
            res[k] = j
            print(k, "complete", j["complete"], "floor", j["td_floor"], "achieved", j["achieved"], "chains", j["chains"], j.get("python_crosscheck"), flush=True)
        out_path.write_text(json.dumps(res, indent=2) + "\n")

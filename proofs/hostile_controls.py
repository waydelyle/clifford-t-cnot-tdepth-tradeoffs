"""Hostile LRAT negative control suite (10 required + 11 extra malformed inputs).
All 21 hostile mutations must be rejected by strict_lrat_check; the untouched proof must pass."""
import sys
sys.dont_write_bytecode = True
import gzip, json, shutil, subprocess, tempfile
from pathlib import Path

H = Path(__file__).resolve().parent
_VERIF_DIR = str(H.parent / "verification")
if _VERIF_DIR not in sys.path:
    sys.path.insert(0, _VERIF_DIR)
from release_guard import decode_strict_utf8_lf, read_regular_file_bytes
N = "T1_ccz_cx5_td4"
cnf = decode_strict_utf8_lf(
    gzip.decompress(read_regular_file_bytes(H / f"cnf/{N}.cnf.gz")), f"{N}.cnf"
)
prf = decode_strict_utf8_lf(
    gzip.decompress(read_regular_file_bytes(H / f"cnf/{N}.lrat.gz")), f"{N}.lrat"
)
ln = [l for l in prf.split("\n") if l]
isadd = lambda l: l.split()[1] != "d"
A = [i for i, l in enumerate(ln) if isadd(l)]
f, e = A[0], next(i for i in A if ln[i].split()[1] == "0")
W = lambda i: ln[i].split()
def rep(i, t): q = ln[:]; q[i] = t; return "\n".join(q) + "\n"
def hint(i, k, v): w = W(i); z = w.index("0"); w[z + k] = v; return rep(i, " ".join(w))
def flip(i): w = W(i); w[1] = str(-int(w[1])); return rep(i, " ".join(w))
prev = W([i for i in A if i < e][-1])[0]

M = [
    ("missing_hint", cnf, hint(f, 1, "9999999")),
    ("flipped_literal", cnf, flip(f)),
    ("no_empty_clause", cnf, "\n".join(ln[:e]) + "\n"),
    ("negative_first_hint", cnf, hint(f, 1, "-" + W(f)[W(f).index("0") + 1])),
    ("delete_nonexistent", cnf, "\n".join(ln[:f + 1] + [f"{W(f)[0]} d 9999999 0"] + ln[f + 1:]) + "\n"),
    ("reused_addition_id", cnf, rep(e, " ".join([prev] + W(e)[1:]))),
    ("negative_hint_after_conflict", cnf, rep(e, " ".join(W(e)[:-1] + ["-1", "0"]))),
    ("missing_hint_terminator", cnf, "\n".join(ln[:e] + [" ".join(W(e)[:-1])]) + "\n"),
    ("junk_after_empty_clause", cnf, "\n".join(ln[:e + 1]) + "\njunk\n"),
    ("missing_dimacs_header", "".join(l + "\n" for l in cnf.split("\n") if l and not l.startswith("p ")), prf),
]
hd = next(l for l in cnf.split("\n") if l.startswith("p "))
v, c = map(int, hd.split()[2:])
d = next(i for i, l in enumerate(ln) if not isadd(l))
X = [
    ("clause_count_too_high", cnf.replace(hd, f"p cnf {v} {c+1}"), prf),
    ("clause_count_too_low", cnf.replace(hd, f"p cnf {v} {c-1}"), prf),
    ("cnf_literal_out_of_range", cnf.replace(hd, f"p cnf {v-1} {c}"), prf),
    ("id_gap", cnf, rep(e, " ".join([str(int(W(e)[0]) + 1)] + W(e)[1:]))),
    ("proof_literal_out_of_range", cnf, rep(f, " ".join([W(f)[0], str(v + 1)] + W(f)[1:]))),
    ("truncated_last_line", cnf, "\n".join(ln[:e + 1])),
    ("empty_proof", cnf, ""),
    ("empty_cnf", "", prf),
    ("dropped_needed_hint", cnf, rep(e, " ".join(W(e)[:2] + W(e)[3:]))),
    ("double_delete", cnf, "\n".join(ln[:d + 1] + [ln[d]] + ln[d + 1:]) + "\n"),
    ("satisfiable_cnf_same_proof", hd + "\n" + "1 0\n" * c, prf),
]

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="ct_hc_") as td:
        work = Path(td)
        chk = work / "strict_lrat_check"
        cxx = shutil.which("clang++") or shutil.which("g++") or "c++"
        subprocess.run([cxx, "-std=c++17", "-O3", "-o", str(chk), str(H / "strict_lrat_check.cpp")], check=True)
        def run(c_txt, p_txt):
            t = work / "ctl.cnf"
            t.write_text(c_txt)
            r = subprocess.run(["nice", "-n", "15", str(chk), str(t)], input=p_txt, capture_output=True, text=True)
            t.unlink(missing_ok=True)
            return r.returncode, r.stdout.strip()
        pos = run(cnf, prf)
        out = dict(control_proof=N, untouched=dict(exit=pos[0], verdict=pos[1]), required=[], extra=[])
        for k, S in (("required", M), ("extra", X)):
            for nm, c_txt, p_txt in S:
                q = run(c_txt, p_txt)
                out[k].append(dict(mutation=nm, exit=q[0], verdict=q[1], rejected=(q[0] != 0 and q[1].startswith("REJECT"))))
        out["required_rejected"] = f"{sum(x['rejected'] for x in out['required'])}/{len(M)}"
        out["extra_rejected"] = f"{sum(x['rejected'] for x in out['extra'])}/{len(X)}"
        print(pos, out["required_rejected"], out["extra_rejected"])
        if not (pos[0] == 0 and pos[1].startswith("VERIFIED")):
            raise RuntimeError(f"Untouched control proof failed: {pos}")
        if not (out["required_rejected"] == f"{len(M)}/{len(M)}" and out["extra_rejected"] == f"{len(X)}/{len(X)}"):
            raise RuntimeError(f"Hostile LRAT controls incomplete: {out['required_rejected']}, {out['extra_rejected']}")

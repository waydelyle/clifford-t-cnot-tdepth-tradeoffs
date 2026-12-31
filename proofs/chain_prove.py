"""chain_prove.py bench K D shard nshards : LRAT-certify one frontier step of a frozen signature,
one instance per Hadamard chain (using Clause-1-free full.py and Q_full-patched flags.py).
Statement when every chain of the complete enumeration is UNSAT: no circuit of the signature has
CX <= K and T-depth <= D (D = 0: any depth).
Each receipt line holds the CNF hash, LRAT hash and size, cadical exit code and strict checker verdict."""
import sys
sys.dont_write_bytecode = True
import hashlib, json, os, shutil, subprocess, tempfile, time
from pathlib import Path

H = Path(__file__).resolve().parent
REPO = H.parent
sys.path.insert(0, str(H))
sys.path.insert(0, str(REPO / "verification"))

from chainfloor import instance, load, FP
import replay

if __name__ == "__main__":
    b, K, D, sh, ns = sys.argv[1], *map(int, sys.argv[2:6])
    s, w, g = load(str(H / "signatures" / f"{b}.qasm"))
    C = list(FP.chains(s))
    out = H / "chain_receipts"
    out.mkdir(exist_ok=True)
    f = out / f"{b}_cx{K}_{'td%d' % D if D else 'anytd'}_{sh}of{ns}.jsonl"
    done = {json.loads(l)["chain"] for l in f.read_text(encoding="utf-8").split("\n") if l} if f.exists() else set()
    with tempfile.TemporaryDirectory(prefix="ct_lrat_") as td:
        work = Path(td)
        chk = replay.ensure_checker(work)
        for i in range(sh, len(C), ns):
            if i in done:
                continue
            F = instance(s, K, D, C[i])
            cnf = work / f"cp_{b}_{K}_{D}_{i}.cnf"
            raw = (f"p cnf {F.nv} {len(F.cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in F.cl)).encode()
            cnf.write_bytes(raw)
            t0 = time.time()
            rc, v, e, h, nb, _ = replay.stream(cnf, chk, work)
            cnf.unlink(missing_ok=True)
            r = dict(
                bench=b,
                max_cx=K,
                max_td=D or None,
                chain=i,
                chains=len(C),
                vars=F.nv,
                clauses=len(F.cl),
                cnf_sha256=hashlib.sha256(raw).hexdigest(),
                cadical_exit=rc,
                lrat_sha256=h,
                lrat_bytes=nb,
                strict_verdict=v,
                strict_exit=e,
                seconds=round(time.time() - t0, 1),
                ok=(rc == 20 and e == 0 and v.startswith("VERIFIED")),
            )
            with open(f, "a") as q:
                q.write(json.dumps(r) + "\n")
            print(b, K, D, i, rc, "ok" if r["ok"] else "FAIL", v[:60], r["seconds"], flush=True)
    print("shard done", flush=True)

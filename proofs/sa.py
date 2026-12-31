"""sa.py archive DT secs seed [T0 T1 cycle LT] [--from key-prefixes]: anneal from archive words of one signature, finish, verify, store."""
import sys
sys.dont_write_bytecode = True
import lns, shutil; from lns import *
def prep(files, path):
    """all words must share one signature; words are translated by matching H events through the file's own columns, so only same-signature files are kept."""
    base = None; words = []
    for p in files:
        s, w, g = load(p); key = (s["n"], s["nh"], tuple(s["rows"]), tuple(odd(s)), frozenset(quadtarget(s)))
        if base is None: base = (key, s)
        if key == base[0]: words.append([(0, o[1], o[2], 0) if o[0] == "cx" else (1, o[1], o[2], g[o[2]]) for o in w])
    s = base[1]; Q = sorted(quadtarget(s)); T = odd(s)
    path.write_text(f"{s['n']} {s['nh']} {len(T)}\n" + " ".join(map(str, s["rows"])) + "\n" + " ".join(map(str, T)) + f"\n{len(Q)}\n" + "".join(f"{a} {b}\n" for a, b in Q) + f"{len(words)}\n" + "".join(f"{len(w)}\n" + "".join("%d %d %d %d\n" % g for g in w) for w in words)); return s
def harvest(ar, s, pre, tag, secs=.4):
    b = ar.split("@")[0]; A = O / "work" / f"arch_{ar}"; got = []
    for q in sorted(O.glob(f"work/{pre}_*.w"), key=lambda q: q.stat().st_mtime):
        L = [tuple(map(int, l.split())) for l in q.read_text(encoding="utf-8").split("\n") if l]; w = [("cx", a, b_) if t == 0 else ("h", a, b_) for t, a, b_, _ in L[1:]]; gz = {b_: g for t, a, b_, g in L[1:] if t}; q.unlink()
        have = [(int(p.name[:3]), int(p.name[4:7])) for p in A.glob("*.qasm")]
        if any(c <= L[0][0] and d <= L[0][1] for c, d in have): continue
        f = finish(s, w, gz)
        if not f: print("finish failed", L[0]); continue
        g = closeup(s, pay(s, w, f, None, 2.0)); c, t, d = metrics(s["n"], g)
        if any(x <= c and y <= d for x, y in have): continue
        r = verify(b, g, s["n"]); print("NEW", ar, (c, t, d), "sa", L[0], tag, r["status"], r.get("global_phase_omega_power"), flush=True)
        if r["status"] == "PASS": (A / ("%03d_%03d_%s.qasm" % (c, d, hashlib.sha1(repr(w).encode()).hexdigest()[:8]))).write_text(emit(s["n"], g)); got.append((c, d))
    return got
if __name__ == "__main__":
    ar, DT, secs, seed = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); ex = sys.argv[5:]; pat = "*"
    if "--from" in ex: i = ex.index("--from"); pat = ex[i + 1]; ex = ex[:i]
    fs = sorted((O / "work" / f"arch_{ar}").glob(pat + ".qasm")); rng = random.Random(seed); rng.shuffle(fs); mc = min(int(p.name[:3]) for p in fs) if '_*' in pat else 0; fs = [p for p in fs if not mc or int(p.name[:3]) <= mc + 3]; pre = f"sa_{ar}_{os.getpid()}"; inp = O / "work" / f"{pre}.in"; s = prep(fs[:40], inp); N = s["n"] + s["nh"]
    r = subprocess.run(["nice", "-n", "15", str(O / "work" / ("anneal4" if N * (N + 1) // 2 <= 256 else "anneal12" if N * (N + 1) // 2 <= 768 else "anneal24")), str(inp), str(O / "work" / pre), str(DT), str(secs), str(seed)] + ex, capture_output=True, text=True); inp.unlink()
    print(ar, "DT", DT, "seed", seed, ex, r.stdout.strip(), r.stderr.strip()); harvest(ar, s, pre, f"DT{DT}")

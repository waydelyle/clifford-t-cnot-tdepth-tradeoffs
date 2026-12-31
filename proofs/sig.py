"""Common library: QASM parsing, X push-out, path-sum signature extraction (columns = inputs then one per H), metrics, frozen verification."""
import sys
sys.dont_write_bytecode = True
import json, re, subprocess, hashlib, tempfile
from collections import defaultdict
from pathlib import Path
REPO = Path(__file__).resolve().parent.parent
_VERIF_DIR = str(REPO / "verification")
if _VERIF_DIR not in sys.path:
    sys.path.insert(0, _VERIF_DIR)
from release_guard import (
    decode_strict_utf8_lf,
    read_regular_file_bytes,
    require_exact_int,
)
O = REPO / "proofs"
LAB = REPO
E8 = dict(t=1, s=2, z=4, sdg=6, tdg=7); OUT = {1: ["t"], 2: ["s"], 3: ["s", "t"], 4: ["z"], 5: ["z", "t"], 6: ["sdg"], 7: ["tdg"]}
_RE_QUBIT_HDR = re.compile(r"\Aqubit\[([0-9]+)\]\s+[A-Za-z_][A-Za-z0-9_]*;\Z")
_RE_QREG_HDR = re.compile(r"\Aqreg\s+[A-Za-z_][A-Za-z0-9_]*\[([0-9]+)\];\Z")
_RE_GATE_LINE = re.compile(r"\A(cx|h|t|tdg|s|sdg|x|y|z)\s+(.*);\Z")
_RE_WIRE_TOK = re.compile(r"\A[A-Za-z_][A-Za-z0-9_]*\[([0-9]+)\]\Z")


def parse(p):
    raw = read_regular_file_bytes(p, max_bytes=32 * 1024 * 1024)
    x = decode_strict_utf8_lf(raw, str(p), max_bytes=32 * 1024 * 1024)
    try:
        x.encode("ascii")
    except UnicodeEncodeError as exc:
        raise ValueError(f"{p}: non-ASCII byte in QASM file") from exc
    n = None
    gates = []
    for raw_ln in x.split("\n"):
        ln = raw_ln.split("//", 1)[0].strip()
        if not ln:
            continue
        m_q3 = _RE_QUBIT_HDR.fullmatch(ln)
        if m_q3 is not None:
            n = int(m_q3.group(1))
            continue
        m_q2 = _RE_QREG_HDR.fullmatch(ln)
        if m_q2 is not None:
            n = int(m_q2.group(1))
            continue
        m_g = _RE_GATE_LINE.fullmatch(ln)
        if m_g is not None:
            op, arg_s = m_g.group(1), m_g.group(2)
            wires = []
            for tok in arg_s.split(","):
                mw = _RE_WIRE_TOK.fullmatch(tok.strip())
                if mw is None:
                    raise ValueError(f"Malformed wire operand {tok!r} in {ln!r}")
                wires.append(int(mw.group(1)))
            gates.append((op, *wires))
    if n is None:
        raise ValueError(f"{p}: missing qubit register declaration")
    return n, gates
def emit(n, g):
    require_exact_int(n, "n", min_value=1, max_value=1024)
    return 'OPENQASM 2.0;\ninclude "qelib1.inc";\nqreg q[%d];\n' % n + "".join(f"{o} {','.join(f'q[{i}]' for i in w)};\n" for o, *w in g)
def metrics(n, g):
    require_exact_int(n, "n", min_value=1, max_value=1024)
    d = [0] * n; c = t = 0
    for o, *w in g:
        if o == "cx": c += 1; d[w[0]] = d[w[1]] = max(d[w[0]], d[w[1]])
        elif o in ("t", "tdg"): t += 1; d[w[0]] += 1
    return c, t, max(d)
def zadd(P, lab, c):
    """P += c*|lab| as a Z8 multilinear polynomial."""
    v = [1 << i for i in range(lab.bit_length()) if lab >> i & 1]
    for i, x in enumerate(v):
        P[x] = (P[x] + c) % 8
        for j in range(i):
            P[x | v[j]] = (P[x | v[j]] - 2 * c) % 8
            for k in range(j): P[x | v[j] | v[k]] = (P[x | v[j] | v[k]] + 4 * c) % 8
def bits(m): return [i for i in range(m.bit_length()) if m >> i & 1]
def hterm(P, u, v, c=4):
    for i in bits(u):
        for j in bits(v): k = 1 << i | 1 << j; P[k] = (P[k] + c) % 8
def signature(n, g, orig=None):
    """Returns dict: n, nh, ops (cx/h skeleton), ph {label: Z8 coefficient}, P phase polynomial incl. H terms, rows (final), flips (final constants), k0 global."""
    require_exact_int(n, "n", min_value=1, max_value=1024)
    r = [1 << i for i in range(n)]; f = [0] * n; nv = n; ph = defaultdict(int); P = defaultdict(int); k0 = 0; ops = []; hs = []
    for o, *w in g:
        if o in E8:
            c = E8[o]
            if f[w[0]]: k0 += c; c = -c
            ph[r[w[0]]] = (ph[r[w[0]]] + c) % 8; zadd(P, r[w[0]], c)
        elif o == "x": f[w[0]] ^= 1
        elif o == "cx": r[w[1]] ^= r[w[0]]; f[w[1]] ^= f[w[0]]; ops.append((o, *w))
        elif o == "h":
            v = 1 << nv; hterm(P, r[w[0]], v)
            if f[w[0]]: ph[v] = (ph[v] + 4) % 8; zadd(P, v, 4)
            hs.append((w[0], r[w[0]], v)); r[w[0]] = v; f[w[0]] = 0; nv += 1; ops.append((o, *w))
        else: raise ValueError(o)
    return dict(n=n, nh=nv - n, ops=ops, ph={k: c for k, c in ph.items() if c}, P={k: c for k, c in P.items() if c}, rows=r, flips=f, k0=k0 % 8, hs=hs)
def odd(s): return sorted(k for k, c in s["ph"].items() if c & 1)
def quadtarget(s):
    """symmetric F2 matrix (dict of (i<=j)) still owed after paying +1 on every odd label; diagonal on input columns is free."""
    P = defaultdict(int, s["P"])
    for l in odd(s): zadd(P, l, -1)
    Q = set()
    for k, c in P.items():
        if not c: continue
        b = bits(k)
        if len(b) == 1:
            if c % 2 != 0:
                raise RuntimeError(f"Expected even diagonal residue, got {c}")
            (c % 4) and Q.add((b[0], b[0]))
        elif len(b) == 2:
            if c != 4:
                raise RuntimeError(f"Expected off-diagonal residue 4, got {c}")
            Q.add((b[0], b[1]))
        else:
            raise RuntimeError("cubic residue")
    return Q
def verify(bench, g, n=None, path=None, td=None):
    n = n or max(max(x[1:]) for x in g) + 1
    tmp_path = Path(tempfile.gettempdir()) / f"ct_ver_{hashlib.sha1(repr(g).encode()).hexdigest()[:12]}.qasm"
    p = path or tmp_path
    p.write_text(emit(n, g))
    py_flags = ["-I", "-B"]
    if sys.flags.optimize >= 2:
        py_flags.append("-OO")
    elif sys.flags.optimize == 1:
        py_flags.append("-O")
    if sys.flags.no_site:
        py_flags.append("-S")
    r = subprocess.run([sys.executable, *py_flags, str(REPO / "verification/verifier_exact.py"), "--strict-phase", str(REPO / f"benchmarks/qasm/{bench}.qasm"), str(p), "--json"], capture_output=True, text=True)
    if not path: p.unlink(missing_ok=True)
    try: return json.loads(r.stdout)
    except Exception: return dict(status="ERR", error=r.stdout + r.stderr)

"""Shared pure-stdlib release integrity, strict parsing, W3C PNG validation,
and atomic dir_fd publishing guard for clifford-t-cnot-tdepth-tradeoffs.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import calendar
import errno
import hashlib
import io
import json
import math
import os
import re
import secrets
import stat
import struct
import unicodedata
import zlib
from pathlib import Path, PosixPath
from typing import Any, Callable, Sequence

EXPECTED_ZENODO_VERSION = "v1.0.1"
EXPECTED_CREATOR_ORCID = "0009-0002-3379-4540"
EXPECTED_CREATOR_NAME = "Lyle, Wayde"
EXPECTED_CREATOR_AFFILIATION = "Independent (Isle of Man)"

CANONICAL_PNG_NAMES: tuple[str, ...] = (
    "fig1_tradeoff_frontiers.png",
    "fig2_suite_comparison.png",
    "fig3_certified_lower_bounds.png",
)
CANONICAL_SVG_NAMES: tuple[str, ...] = (
    "fig1_tradeoff_frontiers.svg",
    "fig2_suite_comparison.svg",
    "fig3_certified_lower_bounds.svg",
)

_UNSUPPORTED_DIR_FSYNC_ERRNOS: frozenset[int] = frozenset(
    {errno.EINVAL, errno.ENOTSUP, errno.EOPNOTSUPP}
)

MAX_PNG_BYTES = 16 * 1024 * 1024
MAX_PNG_DIMENSION = 16384
MAX_PNG_PIXELS = 64_000_000
MAX_PNG_DECOMPRESSED_BYTES = 64 * 1024 * 1024
MAX_ICCP_DECOMPRESSED_BYTES = 4 * 1024 * 1024
MAX_INT_DIGITS_HARD_CAP = 1000

_RE_UNSIGNED_INT = re.compile(r"\A[0-9]+\Z")
_RE_SIGNED_INT = re.compile(r"\A-?[0-9]+\Z")
_RE_UNSIGNED_DEC = re.compile(r"\A[0-9]+(?:\.[0-9]+)?\Z")
_RE_SIGNED_DEC = re.compile(r"\A-?[0-9]+(?:\.[0-9]+)?\Z")
_RE_UNSIGNED_FRAC = re.compile(r"\A([0-9]+)(?:/([0-9]+))?\Z")
_RE_SIGNED_FRAC = re.compile(r"\A(-?[0-9]+)(?:/([0-9]+))?\Z")
_RE_SHA256SUM_LINE = re.compile(
    r"\A([0-9a-f]{64})  ([^\x00\r\n/]+(?:/[^\x00\r\n/]+)*)\Z"
)
_RE_CLEAN_PNG_LEAF = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._-]*\.png\Z")
_RE_CLEAN_FILENAME = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._-]*\Z")
_RE_ORCID = re.compile(r"\A[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]\Z")

_PNG_SIGNATURE = b"\x89PNG\r\n\x1a\n"
_PNG_CRITICAL_TYPES = frozenset({b"IHDR", b"PLTE", b"IDAT", b"IEND"})
_PNG_VALID_BIT_DEPTHS: dict[int, frozenset[int]] = {
    0: frozenset({1, 2, 4, 8, 16}),
    2: frozenset({8, 16}),
    3: frozenset({1, 2, 4, 8}),
    4: frozenset({8, 16}),
    6: frozenset({8, 16}),
}
_PNG_SAMPLES_PER_PIXEL: dict[int, int] = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
_PNG_ADAM7_PASSES: tuple[tuple[int, int, int, int], ...] = (
    (0, 8, 0, 8),
    (4, 8, 0, 8),
    (0, 4, 4, 8),
    (2, 4, 0, 4),
    (0, 2, 2, 4),
    (1, 2, 0, 2),
    (0, 1, 1, 2),
)
_PNG_MAX_UINT31 = (1 << 31) - 1
_MACOS_OS_SYMLINK_ROOTS: dict[str, tuple[str, ...]] = {
    "tmp": ("private/tmp", "/private/tmp"),
    "var": ("private/var", "/private/var"),
    "etc": ("private/etc", "/private/etc"),
}


# ---------------------------------------------------------------------------
# Strict exact-type and numeric-bound validators
# ---------------------------------------------------------------------------


def require_exact_bool(val: Any, name: str) -> bool:
    if type(name) is not str or not name:
        raise TypeError("name must be a non-empty exact str")
    if type(val) is not bool:
        raise TypeError(f"{name} must be an exact bool, got {type(val).__name__}")
    return val


def require_exact_int(
    val: Any,
    name: str,
    *,
    min_value: int | None = None,
    max_value: int | None = None,
    max_digits: int | None = None,
) -> int:
    if type(name) is not str or not name:
        raise TypeError("name must be a non-empty exact str")
    if type(val) is not int:
        raise TypeError(f"{name} must be an exact int, got {type(val).__name__}")
    if max_digits is not None:
        if type(max_digits) is not int:
            raise TypeError("max_digits must be an exact int")
        if max_digits < 1 or max_digits > MAX_INT_DIGITS_HARD_CAP:
            raise ValueError(f"max_digits out of range: {max_digits}")
        if abs(val) >= 10**max_digits:
            raise ValueError(f"{name} exceeds {max_digits} base-10 digits")
    if min_value is not None:
        if type(min_value) is not int:
            raise TypeError("min_value must be an exact int")
        if val < min_value:
            raise ValueError(f"{name} must be >= {min_value}, got {val}")
    if max_value is not None:
        if type(max_value) is not int:
            raise TypeError("max_value must be an exact int")
        if val > max_value:
            raise ValueError(f"{name} must be <= {max_value}, got {val}")
    return val


def require_exact_str(
    val: Any,
    name: str,
    *,
    max_len: int | None = None,
    non_empty: bool = False,
) -> str:
    if type(name) is not str or not name:
        raise TypeError("name must be a non-empty exact str")
    require_exact_bool(non_empty, "non_empty")
    if type(val) is not str:
        raise TypeError(f"{name} must be an exact str, got {type(val).__name__}")
    if non_empty and not val:
        raise ValueError(f"{name} must be non-empty")
    if max_len is not None:
        require_exact_int(max_len, "max_len", min_value=0)
        if len(val) > max_len:
            raise ValueError(f"{name} exceeds max_len={max_len}")
    return val


def require_exact_bytes(
    val: Any,
    name: str,
    *,
    max_len: int | None = None,
    non_empty: bool = False,
) -> bytes:
    if type(name) is not str or not name:
        raise TypeError("name must be a non-empty exact str")
    require_exact_bool(non_empty, "non_empty")
    if type(val) is not bytes:
        raise TypeError(f"{name} must be exact bytes, got {type(val).__name__}")
    if non_empty and not val:
        raise ValueError(f"{name} must be non-empty")
    if max_len is not None:
        require_exact_int(max_len, "max_len", min_value=0)
        if len(val) > max_len:
            raise ValueError(f"{name} exceeds max_len={max_len}")
    return val


def require_finite_real(
    val: Any,
    name: str,
    *,
    min_value: int | float | None = None,
    max_value: int | float | None = None,
) -> int | float:
    require_exact_str(name, "name", non_empty=True)
    t = type(val)
    if t is int:
        fval = val
    elif t is float:
        if math.isnan(val) or math.isinf(val):
            raise ValueError(f"{name} must be a finite real number, got {val!r}")
        fval = val
    else:
        raise TypeError(f"{name} must be an exact int or float, got {t.__name__}")
    if min_value is not None:
        if type(min_value) not in (int, float) or (
            type(min_value) is float and (math.isnan(min_value) or math.isinf(min_value))
        ):
            raise TypeError("min_value must be a finite exact int or float")
        if fval < min_value:
            raise ValueError(f"{name} must be >= {min_value}, got {fval}")
    if max_value is not None:
        if type(max_value) not in (int, float) or (
            type(max_value) is float and (math.isnan(max_value) or math.isinf(max_value))
        ):
            raise TypeError("max_value must be a finite exact int or float")
        if fval > max_value:
            raise ValueError(f"{name} must be <= {max_value}, got {fval}")
    return fval


def require_exact_ndarray(
    arr: Any,
    name: str,
    *,
    expected_ndim: int | None = None,
    reject_bool: bool = True,
) -> Any:
    require_exact_str(name, "name", non_empty=True)
    require_exact_bool(reject_bool, "reject_bool")
    np_mod = sys.modules.get("numpy")
    if np_mod is None:
        raise TypeError(f"{name} requires numpy.ndarray, but numpy is not loaded")
    if type(arr) is not np_mod.ndarray:
        raise TypeError(f"{name} must be an exact numpy.ndarray, got {type(arr).__name__}")
    if reject_bool and arr.dtype.kind == "b":
        raise TypeError(f"{name} must not have boolean dtype")
    if expected_ndim is not None:
        require_exact_int(expected_ndim, "expected_ndim", min_value=0, max_value=32)
        if arr.ndim != expected_ndim:
            raise ValueError(f"{name} expected ndim={expected_ndim}, got {arr.ndim}")
    return arr


def require_exact_sequence(
    val: Any,
    name: str,
    *,
    allowed_types: tuple[type, ...] = (list, tuple),
    min_len: int | None = None,
    max_len: int | None = None,
) -> list[Any] | tuple[Any, ...]:
    require_exact_str(name, "name", non_empty=True)
    if type(allowed_types) is not tuple or not allowed_types:
        raise TypeError("allowed_types must be a non-empty exact tuple of types")
    for tp in allowed_types:
        if type(tp) is not type:
            raise TypeError("allowed_types elements must be types")
    if type(val) not in allowed_types:
        allowed_names = ", ".join(tp.__name__ for tp in allowed_types)
        raise TypeError(f"{name} must be exact ({allowed_names}), got {type(val).__name__}")
    if min_len is not None:
        require_exact_int(min_len, "min_len", min_value=0)
        if len(val) < min_len:
            raise ValueError(f"{name} length {len(val)} < min_len {min_len}")
    if max_len is not None:
        require_exact_int(max_len, "max_len", min_value=0)
        if len(val) > max_len:
            raise ValueError(f"{name} length {len(val)} > max_len {max_len}")
    return val


def require_exact_mapping(
    val: Any,
    name: str,
    *,
    allowed_types: tuple[type, ...] = (dict,),
) -> dict[Any, Any]:
    require_exact_str(name, "name", non_empty=True)
    if type(allowed_types) is not tuple or not allowed_types:
        raise TypeError("allowed_types must be a non-empty exact tuple of types")
    for tp in allowed_types:
        if type(tp) is not type:
            raise TypeError("allowed_types elements must be types")
    if type(val) not in allowed_types:
        allowed_names = ", ".join(tp.__name__ for tp in allowed_types)
        raise TypeError(f"{name} must be exact ({allowed_names}), got {type(val).__name__}")
    return val


def parse_bounded_int_str(
    token: Any,
    name: str,
    *,
    allow_negative: bool = False,
    max_digits: int = 18,
    min_value: int | None = None,
    max_value: int | None = None,
) -> int:
    require_exact_str(token, name, non_empty=True)
    require_exact_bool(allow_negative, "allow_negative")
    require_exact_int(max_digits, "max_digits", min_value=1, max_value=MAX_INT_DIGITS_HARD_CAP)
    rx = _RE_SIGNED_INT if allow_negative else _RE_UNSIGNED_INT
    if rx.fullmatch(token) is None:
        raise ValueError(f"{name} is not a valid base-10 integer token: {token!r}")
    digits = token[1:] if token.startswith("-") else token
    if len(digits) > max_digits:
        raise ValueError(f"{name} exceeds {max_digits} base-10 digits")
    val = int(token, 10)
    return require_exact_int(
        val,
        name,
        min_value=min_value,
        max_value=max_value,
        max_digits=max_digits,
    )


def parse_bounded_decimal_str(
    token: Any,
    name: str,
    *,
    allow_negative: bool = True,
    max_digits: int = 18,
) -> float:
    require_exact_str(token, name, non_empty=True)
    require_exact_bool(allow_negative, "allow_negative")
    require_exact_int(max_digits, "max_digits", min_value=1, max_value=MAX_INT_DIGITS_HARD_CAP)
    rx = _RE_SIGNED_DEC if allow_negative else _RE_UNSIGNED_DEC
    if rx.fullmatch(token) is None:
        raise ValueError(f"{name} is not a valid decimal token: {token!r}")
    unsigned = token[1:] if token.startswith("-") else token
    digit_count = len(unsigned) - (1 if "." in unsigned else 0)
    if digit_count > max_digits:
        raise ValueError(f"{name} exceeds {max_digits} base-10 digits")
    val = float(token)
    if math.isnan(val) or math.isinf(val):
        raise ValueError(f"{name} parsed to non-finite float")
    return val


def parse_bounded_fraction_str(
    token: Any,
    name: str,
    *,
    allow_negative: bool = True,
    max_digits: int = 18,
) -> tuple[int, int]:
    require_exact_str(token, name, non_empty=True)
    require_exact_bool(allow_negative, "allow_negative")
    require_exact_int(max_digits, "max_digits", min_value=1, max_value=MAX_INT_DIGITS_HARD_CAP)
    rx = _RE_SIGNED_FRAC if allow_negative else _RE_UNSIGNED_FRAC
    m = rx.fullmatch(token)
    if m is None:
        raise ValueError(f"{name} is not a valid fraction token: {token!r}")
    num_tok = m.group(1)
    den_tok = m.group(2)
    num = parse_bounded_int_str(
        num_tok,
        f"{name}.numerator",
        allow_negative=allow_negative,
        max_digits=max_digits,
    )
    if den_tok is None:
        return num, 1
    den = parse_bounded_int_str(
        den_tok,
        f"{name}.denominator",
        allow_negative=False,
        max_digits=max_digits,
        min_value=1,
    )
    return num, den


def python_subprocess_flags() -> list[str]:
    flags = ["-B"]
    if sys.flags.optimize >= 2:
        flags.append("-OO")
    elif sys.flags.optimize == 1:
        flags.append("-O")
    if sys.flags.no_site:
        flags.append("-S")
    if sys.flags.isolated:
        flags.append("-I")
    return flags


# ---------------------------------------------------------------------------
# Strict UTF-8 LF-only text, JSON, and RFC 4180 CSV parsers
# ---------------------------------------------------------------------------


def _contains_forbidden_line_breaks(text: str) -> bool:
    require_exact_str(text, "text")
    for ch in ("\r", "\u0085", "\u2028", "\u2029"):
        if ch in text:
            return True
    return False


def _is_forbidden_csv_control(ch: str) -> bool:
    require_exact_str(ch, "ch", max_len=1, non_empty=True)
    cp = ord(ch)
    if cp < 0x20 or cp == 0x7F or (0x80 <= cp <= 0x9F):
        return True
    return unicodedata.category(ch) in ("Cc", "Zl", "Zp")


def decode_strict_utf8_lf(
    raw: Any,
    label: str,
    *,
    max_bytes: int | None = None,
    allow_ascii_only: bool = False,
) -> str:
    require_exact_str(label, "label", non_empty=True)
    require_exact_bool(allow_ascii_only, "allow_ascii_only")
    require_exact_bytes(raw, label, max_len=max_bytes)
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"{label}: UTF-8 BOM is forbidden")
    if b"\x00" in raw:
        raise ValueError(f"{label}: NUL byte is forbidden")
    if b"\r" in raw:
        raise ValueError(f"{label}: CR/CRLF line endings are forbidden")
    encoding = "ascii" if allow_ascii_only else "utf-8"
    try:
        text = raw.decode(encoding, errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{label}: invalid {encoding} encoding: {exc}") from exc
    if _contains_forbidden_line_breaks(text):
        raise ValueError(f"{label}: non-LF Unicode line separator is forbidden")
    return text


def validate_strict_lf_text(
    text: Any,
    label: str,
    *,
    max_chars: int | None = None,
    allow_ascii_only: bool = False,
) -> str:
    require_exact_str(label, "label", non_empty=True)
    require_exact_bool(allow_ascii_only, "allow_ascii_only")
    require_exact_str(text, label, max_len=max_chars)
    if text.startswith("\ufeff"):
        raise ValueError(f"{label}: BOM character is forbidden")
    if "\x00" in text:
        raise ValueError(f"{label}: NUL character is forbidden")
    if _contains_forbidden_line_breaks(text):
        raise ValueError(f"{label}: CR/CRLF or Unicode line separator is forbidden")
    if allow_ascii_only and not text.isascii():
        raise ValueError(f"{label}: non-ASCII characters are forbidden")
    return text


def split_lf_lines(text: Any, *, keep_trailing_empty: bool = False) -> list[str]:
    require_exact_bool(keep_trailing_empty, "keep_trailing_empty")
    validate_strict_lf_text(text, "text")
    if not text:
        return []
    body = text[:-1] if (not keep_trailing_empty and text.endswith("\n")) else text
    return body.split("\n")


def _check_json_depth(obj: Any, max_depth: int) -> None:
    require_exact_int(max_depth, "max_depth", min_value=1, max_value=256)
    stack: list[tuple[Any, int]] = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        t = type(cur)
        if t is dict:
            if depth > max_depth:
                raise ValueError(f"JSON nesting depth exceeds limit {max_depth}")
            for k, v in cur.items():
                if type(k) is not str:
                    raise TypeError("JSON object key must be an exact str")
                stack.append((v, depth + 1))
        elif t is list:
            if depth > max_depth:
                raise ValueError(f"JSON nesting depth exceeds limit {max_depth}")
            for item in cur:
                stack.append((item, depth + 1))
        elif t is str or t is int or t is bool or cur is None:
            continue
        elif t is float:
            if math.isnan(cur) or math.isinf(cur):
                raise ValueError("JSON contains non-finite float")
        else:
            raise TypeError(f"Unsupported JSON value type: {t.__name__}")


def _json_reject_constant(token: str) -> Any:
    require_exact_str(token, "token")
    raise ValueError(f"Non-standard JSON constant rejected: {token!r}")


def _json_parse_int(token: str) -> int:
    return parse_bounded_int_str(token, "json_int", allow_negative=True, max_digits=64)


def _json_parse_float(token: str) -> float:
    require_exact_str(token, "json_float", max_len=128, non_empty=True)
    val = float(token)
    if math.isnan(val) or math.isinf(val):
        raise ValueError(f"Non-finite JSON float rejected: {token!r}")
    return val


def _json_unique_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    require_exact_sequence(pairs, "pairs", allowed_types=(list, tuple))
    out: dict[str, Any] = {}
    for pair in pairs:
        require_exact_sequence(pair, "pair", allowed_types=(tuple,), min_len=2, max_len=2)
        k, v = pair
        if type(k) is not str:
            raise TypeError("JSON object key must be exact str")
        if k in out:
            raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
        out[k] = v
    return out


def parse_strict_json(
    raw_or_text: Any,
    label: str,
    *,
    max_bytes: int = 32 * 1024 * 1024,
    max_depth: int = 32,
) -> Any:
    require_exact_str(label, "label", non_empty=True)
    require_exact_int(max_bytes, "max_bytes", min_value=1)
    require_exact_int(max_depth, "max_depth", min_value=1, max_value=256)
    if type(raw_or_text) is bytes:
        text = decode_strict_utf8_lf(raw_or_text, label, max_bytes=max_bytes)
    elif type(raw_or_text) is str:
        raw_len = len(raw_or_text.encode("utf-8"))
        if raw_len > max_bytes:
            raise ValueError(f"{label}: JSON text exceeds max_bytes={max_bytes}")
        text = validate_strict_lf_text(raw_or_text, label)
    else:
        raise TypeError(
            f"{label}: expected exact bytes or str, got {type(raw_or_text).__name__}"
        )

    decoder = json.JSONDecoder(
        object_pairs_hook=_json_unique_pairs,
        parse_constant=_json_reject_constant,
        parse_int=_json_parse_int,
        parse_float=_json_parse_float,
    )
    stripped = text.lstrip(" \t\n")
    if not stripped:
        raise ValueError(f"{label}: empty JSON payload")
    try:
        obj, end_idx = decoder.raw_decode(stripped)
    except json.JSONDecodeError as exc:
        raise ValueError(f"{label}: malformed JSON: {exc}") from exc
    trailing = stripped[end_idx:]
    if trailing.strip(" \t\n"):
        raise ValueError(f"{label}: trailing data after JSON value")
    _check_json_depth(obj, max_depth)
    return obj


def dumps_strict_json(obj: Any, *, indent: int | None = 2) -> str:
    if indent is not None:
        require_exact_int(indent, "indent", min_value=0, max_value=16)
    return json.dumps(obj, indent=indent, allow_nan=False)


def _parse_rfc4180_csv_line(line: str, label: str, lineno: int) -> list[str]:
    require_exact_str(line, "line")
    require_exact_str(label, "label", non_empty=True)
    require_exact_int(lineno, "lineno", min_value=1)
    for ch in line:
        if _is_forbidden_csv_control(ch):
            raise ValueError(
                f"{label}:{lineno}: control character U+{ord(ch):04X} rejected in CSV"
            )
    fields: list[str] = []
    n = len(line)
    i = 0
    while True:
        if i < n and line[i] == '"':
            i += 1
            buf: list[str] = []
            closed = False
            while i < n:
                ch = line[i]
                if ch == '"':
                    if i + 1 < n and line[i + 1] == '"':
                        buf.append('"')
                        i += 2
                    else:
                        closed = True
                        i += 1
                        break
                else:
                    buf.append(ch)
                    i += 1
            if not closed:
                raise ValueError(f"{label}:{lineno}: unclosed or multiline quoted CSV field")
            fields.append("".join(buf))
            if i == n:
                break
            if line[i] != ",":
                raise ValueError(f"{label}:{lineno}: unexpected character after closing quote")
            i += 1
        else:
            start = i
            while i < n and line[i] != ",":
                if line[i] == '"':
                    raise ValueError(f"{label}:{lineno}: bare quote in unquoted CSV field")
                i += 1
            fields.append(line[start:i])
            if i == n:
                break
            i += 1
    return fields


def parse_strict_csv(
    raw_or_text: Any,
    label: str,
    *,
    expected_headers: tuple[str, ...] | None = None,
    reject_duplicate_rows: bool = True,
    max_bytes: int = 16 * 1024 * 1024,
) -> tuple[list[str], list[list[str]]]:
    require_exact_str(label, "label", non_empty=True)
    require_exact_bool(reject_duplicate_rows, "reject_duplicate_rows")
    require_exact_int(max_bytes, "max_bytes", min_value=1)
    if expected_headers is not None:
        require_exact_sequence(expected_headers, "expected_headers", allowed_types=(tuple,), min_len=1)
        for h in expected_headers:
            require_exact_str(h, "expected_header", non_empty=True)
    if type(raw_or_text) is bytes:
        text = decode_strict_utf8_lf(raw_or_text, label, max_bytes=max_bytes)
    elif type(raw_or_text) is str:
        if len(raw_or_text.encode("utf-8")) > max_bytes:
            raise ValueError(f"{label}: CSV exceeds max_bytes={max_bytes}")
        text = validate_strict_lf_text(raw_or_text, label)
    else:
        raise TypeError(
            f"{label}: expected exact bytes or str, got {type(raw_or_text).__name__}"
        )
    lines = split_lf_lines(text, keep_trailing_empty=False)
    if not lines:
        raise ValueError(f"{label}: empty CSV")
    headers = _parse_rfc4180_csv_line(lines[0], label, 1)
    if not headers or any(not h for h in headers):
        raise ValueError(f"{label}: empty header column")
    if len(set(headers)) != len(headers):
        raise ValueError(f"{label}: duplicate CSV header column")
    if expected_headers is not None and tuple(headers) != expected_headers:
        raise ValueError(
            f"{label}: header mismatch: got {tuple(headers)!r}, expected {expected_headers!r}"
        )
    rows: list[list[str]] = []
    seen: set[tuple[str, ...]] = set()
    for idx, ln in enumerate(lines[1:], start=2):
        if not ln:
            raise ValueError(f"{label}:{idx}: blank line rejected in CSV")
        row = _parse_rfc4180_csv_line(ln, label, idx)
        if len(row) != len(headers):
            raise ValueError(
                f"{label}:{idx}: expected {len(headers)} columns, got {len(row)}"
            )
        row_key = tuple(row)
        if reject_duplicate_rows:
            if row_key in seen:
                raise ValueError(f"{label}:{idx}: duplicate CSV row rejected")
            seen.add(row_key)
        rows.append(row)
    return headers, rows


# ---------------------------------------------------------------------------
# Raw-component POSIX path resolver & non-blocking regular-file I/O
# ---------------------------------------------------------------------------


def _raw_path_to_str(path: Any, name: str) -> str:
    require_exact_str(name, "name", non_empty=True)
    if type(path) is str:
        raw = path
    elif type(path) is PosixPath or type(path) is Path:
        raw = str(path)
    else:
        raise TypeError(f"{name} must be exact str or PosixPath, got {type(path).__name__}")
    if not raw:
        raise ValueError(f"{name}: empty path rejected")
    if "\x00" in raw or "\r" in raw or "\n" in raw:
        raise ValueError(f"{name}: control character in path rejected")
    return raw


def _resolve_cwd_safe() -> str:
    cwd_raw = os.getcwd()
    return str(resolve_safe_posix_path(cwd_raw, allow_missing_leaf=False, allow_dot_git_component=False))


def resolve_safe_posix_path(
    path: str | Path,
    *,
    allow_missing_leaf: bool = False,
    allow_dot_git_component: bool = False,
) -> Path:
    require_exact_bool(allow_missing_leaf, "allow_missing_leaf")
    require_exact_bool(allow_dot_git_component, "allow_dot_git_component")
    raw = _raw_path_to_str(path, "path")

    if "//" in raw:
        raise ValueError(f"Repeated slash '//' rejected in path: {raw!r}")
    if len(raw) > 1 and raw.endswith("/"):
        raise ValueError(f"Trailing slash rejected in path: {raw!r}")
    if raw == "." or raw == "/." or raw.endswith("/."):
        raise ValueError(f"Trailing '/.' or '.' rejected in path: {raw!r}")

    if raw == "/":
        return Path("/")

    if raw.startswith("/"):
        cur = "/"
        parts = raw[1:].split("/")
    else:
        cur = _resolve_cwd_safe()
        parts = raw.split("/")

    for idx, comp in enumerate(parts):
        if not comp:
            raise ValueError(f"Empty path component rejected in path: {raw!r}")
        if not allow_dot_git_component and comp.lower() == ".git":
            raise ValueError(f"'.git' path component rejected: {raw!r}")
        is_last = idx == len(parts) - 1

        if comp == ".":
            raise ValueError(f"Dot component '/.' rejected in path: {raw!r}")

        if comp == "..":
            # Must check current prefix BEFORE popping '..' to reject file/../ and sym/../
            try:
                cur_st = os.lstat(cur)
            except OSError as exc:
                raise ValueError(f"Cannot traverse '..' from non-existent path {cur!r}") from exc
            if stat.S_ISLNK(cur_st.st_mode):
                raise ValueError(f"Symlink parent before '..' rejected: {cur!r}")
            if not stat.S_ISDIR(cur_st.st_mode):
                raise ValueError(f"Non-directory parent before '..' rejected: {cur!r}")
            if cur != "/":
                slash = cur.rfind("/")
                cur = "/" if slash <= 0 else cur[:slash]
            continue

        # Verify cur is an existing real directory before descending
        try:
            parent_st = os.lstat(cur)
        except OSError as exc:
            raise ValueError(f"Missing intermediate directory {cur!r}") from exc
        if stat.S_ISLNK(parent_st.st_mode) or not stat.S_ISDIR(parent_st.st_mode):
            raise ValueError(f"Non-directory intermediate path {cur!r}")

        nxt = f"/{comp}" if cur == "/" else f"{cur}/{comp}"
        try:
            st = os.lstat(nxt)
        except FileNotFoundError:
            if allow_missing_leaf and is_last:
                cur = nxt
                break
            raise

        if stat.S_ISLNK(st.st_mode):
            allowed_targets = _MACOS_OS_SYMLINK_ROOTS.get(comp) if cur == "/" else None
            if allowed_targets is not None:
                link_target = os.readlink(nxt)
                if link_target in allowed_targets:
                    real_os_dir = f"/private/{comp}"
                    real_st = os.lstat(real_os_dir)
                    if not stat.S_ISLNK(real_st.st_mode) and stat.S_ISDIR(real_st.st_mode):
                        cur = real_os_dir
                        continue
            raise ValueError(f"Symlink component rejected: {nxt!r}")

        if not is_last and not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Non-directory intermediate component rejected: {nxt!r}")
        cur = nxt

    return Path(cur)


def read_regular_file_bytes(
    path: str | Path,
    *,
    max_bytes: int = 64 * 1024 * 1024,
    bytes_cache: dict[tuple[int, int], bytes] | None = None,
) -> bytes:
    require_exact_int(max_bytes, "max_bytes", min_value=1)
    if bytes_cache is not None:
        require_exact_mapping(bytes_cache, "bytes_cache")
    safe_path = resolve_safe_posix_path(path, allow_missing_leaf=False)
    lst = os.lstat(safe_path)
    if stat.S_ISLNK(lst.st_mode) or not stat.S_ISREG(lst.st_mode):
        raise ValueError(f"Not a regular file (symlink/FIFO/device/dir rejected): {safe_path}")
    if lst.st_size > max_bytes:
        raise ValueError(f"File exceeds max_bytes={max_bytes}: {safe_path}")
    key = (lst.st_dev, lst.st_ino)
    if bytes_cache is not None and key in bytes_cache:
        cached = bytes_cache[key]
        require_exact_bytes(cached, "bytes_cache_entry", max_len=max_bytes)
        return cached

    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(safe_path), flags)
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode):
            raise ValueError(f"Opened fd is not a regular file: {safe_path}")
        if (fst.st_dev, fst.st_ino) != key:
            raise ValueError(f"TOCTOU inode mismatch while reading {safe_path}")
        if fst.st_size > max_bytes:
            raise ValueError(f"File exceeds max_bytes={max_bytes}: {safe_path}")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise ValueError(f"File exceeded max_bytes={max_bytes} during read: {safe_path}")
            chunks.append(chunk)
        data = b"".join(chunks)
    finally:
        os.close(fd)

    if bytes_cache is not None:
        bytes_cache[key] = data
    return data


# ---------------------------------------------------------------------------
# APFS spelling & inode containment helpers
# ---------------------------------------------------------------------------


def is_clean_png_leaf(name: Any) -> bool:
    require_exact_str(name, "name")
    if ".." in name or "/" in name or "\\" in name:
        return False
    return _RE_CLEAN_PNG_LEAF.fullmatch(name) is not None


def is_clean_filename(name: Any) -> bool:
    require_exact_str(name, "name")
    if ".." in name or "/" in name or "\\" in name:
        return False
    return _RE_CLEAN_FILENAME.fullmatch(name) is not None


def apfs_spelling_matches(a: Any, b: Any) -> bool:
    require_exact_str(a, "a", non_empty=True)
    require_exact_str(b, "b", non_empty=True)
    if unicodedata.normalize("NFC", a).casefold() == unicodedata.normalize("NFC", b).casefold():
        return True
    return unicodedata.normalize("NFD", a).casefold() == unicodedata.normalize("NFD", b).casefold()


def directory_exact_entry_exists(parent_dir: Path, entry_name: str) -> bool:
    require_exact_str(entry_name, "entry_name", non_empty=True)
    safe_parent = resolve_safe_posix_path(parent_dir, allow_missing_leaf=False)
    entries = os.listdir(safe_parent)
    return entry_name in entries


def directory_has_exact_path_spelling(path: Path, anchor: Path) -> bool:
    """Verify every component from anchor down to path matches the exact on-disk
    directory entry spelling (catching macOS case-insensitive/Unicode aliases)."""
    safe_path = resolve_safe_posix_path(path, allow_missing_leaf=False)
    safe_anchor = resolve_safe_posix_path(anchor, allow_missing_leaf=False)
    anchor_st = os.lstat(safe_anchor)
    anchor_id = (anchor_st.st_dev, anchor_st.st_ino)
    cur = safe_path
    while True:
        st = os.lstat(cur)
        if (st.st_dev, st.st_ino) == anchor_id:
            return True
        parent = cur.parent
        if parent == cur:
            return False
        if cur.name not in os.listdir(parent):
            return False
        cur = parent


def is_same_or_descendant_inode(path: Path, ancestor_inode: tuple[int, int]) -> bool:
    require_exact_sequence(ancestor_inode, "ancestor_inode", allowed_types=(tuple,), min_len=2, max_len=2)
    require_exact_int(ancestor_inode[0], "ancestor_dev")
    require_exact_int(ancestor_inode[1], "ancestor_ino")
    safe_path = resolve_safe_posix_path(path, allow_missing_leaf=False)
    cur = safe_path
    while True:
        st = os.lstat(cur)
        if (st.st_dev, st.st_ino) == ancestor_inode:
            return True
        parent = cur.parent
        if parent == cur:
            return False
        cur = parent


# ---------------------------------------------------------------------------
# W3C PNG 3rd ed. validator and test helpers
# ---------------------------------------------------------------------------


def _expect_error(
    fn: Callable[[], Any],
    expected_exc: type[BaseException] | tuple[type[BaseException], ...],
    label: str,
) -> BaseException:
    if not callable(fn):
        raise TypeError("fn must be callable")
    require_exact_str(label, "label", non_empty=True)
    if type(expected_exc) is type:
        if not issubclass(expected_exc, BaseException):
            raise TypeError("expected_exc must be a BaseException subclass")
        exc_tuple: tuple[type[BaseException], ...] = (expected_exc,)
    elif type(expected_exc) is tuple and expected_exc:
        for tp in expected_exc:
            if type(tp) is not type or not issubclass(tp, BaseException):
                raise TypeError("expected_exc tuple elements must be BaseException subclasses")
        exc_tuple = expected_exc
    else:
        raise TypeError("expected_exc must be a BaseException type or non-empty tuple of types")
    try:
        fn()
    except exc_tuple as exc:
        return exc
    raise RuntimeError(f"Expected {exc_tuple} for {label}, but no error was raised")


def _build_chunk(chunk_type: bytes, data: bytes) -> bytes:
    require_exact_bytes(chunk_type, "chunk_type", max_len=4, non_empty=True)
    if len(chunk_type) != 4:
        raise ValueError(f"chunk_type must be 4 bytes, got {len(chunk_type)}")
    require_exact_bytes(data, "data")
    if len(data) > _PNG_MAX_UINT31:
        raise ValueError("PNG chunk data exceeds 2^31 - 1 bytes")
    crc = zlib.crc32(chunk_type + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + chunk_type + data + struct.pack(">I", crc)


def _build_test_png(
    width: int,
    height: int,
    *,
    bit_depth: int = 8,
    color_type: int = 2,
    interlace_method: int = 0,
    scanlines: bytes | None = None,
    pre_plte_chunks: Sequence[tuple[bytes, bytes]] = (),
    extra_chunks: Sequence[tuple[bytes, bytes]] = (),
    post_idat_chunks: Sequence[tuple[bytes, bytes]] = (),
    plte: bytes | None = None,
    trailing_bytes: bytes = b"",
) -> bytes:
    require_exact_int(width, "width", min_value=1, max_value=MAX_PNG_DIMENSION)
    require_exact_int(height, "height", min_value=1, max_value=MAX_PNG_DIMENSION)
    require_exact_int(bit_depth, "bit_depth", min_value=1, max_value=16)
    require_exact_int(color_type, "color_type", min_value=0, max_value=6)
    require_exact_int(interlace_method, "interlace_method", min_value=0, max_value=1)
    for seq_name, seq_val in (
        ("pre_plte_chunks", pre_plte_chunks),
        ("extra_chunks", extra_chunks),
        ("post_idat_chunks", post_idat_chunks),
    ):
        require_exact_sequence(seq_val, seq_name, allowed_types=(list, tuple))
        for idx, pair in enumerate(seq_val):
            require_exact_sequence(pair, f"{seq_name}[{idx}]", allowed_types=(tuple,), min_len=2, max_len=2)
            require_exact_bytes(pair[0], f"{seq_name}[{idx}][0]", max_len=4, non_empty=True)
            require_exact_bytes(pair[1], f"{seq_name}[{idx}][1]")
    if plte is not None:
        require_exact_bytes(plte, "plte")
    require_exact_bytes(trailing_bytes, "trailing_bytes")

    if scanlines is None:
        spp = _PNG_SAMPLES_PER_PIXEL.get(color_type, 3)
        bpp = spp * bit_depth
        if interlace_method == 0:
            row_bytes = (width * bpp + 7) // 8
            scanlines = (b"\x00" + b"\x00" * row_bytes) * height
        else:
            parts: list[bytes] = []
            for x0, xs, y0, ys in _PNG_ADAM7_PASSES:
                pw = (width - x0 + xs - 1) // xs if width > x0 else 0
                ph = (height - y0 + ys - 1) // ys if height > y0 else 0
                if pw > 0 and ph > 0:
                    rb = (pw * bpp + 7) // 8
                    parts.append((b"\x00" + b"\x00" * rb) * ph)
            scanlines = b"".join(parts)
    else:
        require_exact_bytes(scanlines, "scanlines")

    ihdr = struct.pack(">IIBBBBB", width, height, bit_depth, color_type, 0, 0, interlace_method)
    out = [_PNG_SIGNATURE, _build_chunk(b"IHDR", ihdr)]
    for ctype, cdata in pre_plte_chunks:
        out.append(_build_chunk(ctype, cdata))
    if plte is not None:
        out.append(_build_chunk(b"PLTE", plte))
    for ctype, cdata in extra_chunks:
        out.append(_build_chunk(ctype, cdata))
    out.append(_build_chunk(b"IDAT", zlib.compress(scanlines)))
    for ctype, cdata in post_idat_chunks:
        out.append(_build_chunk(ctype, cdata))
    out.append(_build_chunk(b"IEND", b""))
    if trailing_bytes:
        out.append(trailing_bytes)
    return b"".join(out)


def _validate_png_latin1_keyword(kw: bytes, label: str) -> None:
    require_exact_str(label, "label", non_empty=True)
    require_exact_bytes(kw, "kw")
    if not (1 <= len(kw) <= 79):
        raise ValueError(f"{label}: PNG keyword length must be 1..79, got {len(kw)}")
    if kw[0] == 0x20 or kw[-1] == 0x20:
        raise ValueError(f"{label}: PNG keyword has leading or trailing space")
    if b"  " in kw:
        raise ValueError(f"{label}: PNG keyword has consecutive spaces")
    for b in kw:
        if not ((0x20 <= b <= 0x7E) or (0xA1 <= b <= 0xFF)):
            raise ValueError(f"{label}: invalid Latin-1 byte 0x{b:02X} in PNG keyword")


def _bounded_zlib_decompress(data: bytes, max_out: int, label: str) -> bytes:
    require_exact_bytes(data, "data")
    require_exact_int(max_out, "max_out", min_value=1)
    require_exact_str(label, "label", non_empty=True)
    if not data:
        raise ValueError(f"{label}: empty zlib stream")
    decomp = zlib.decompressobj()
    try:
        out = decomp.decompress(data, max_out + 1)
        if len(out) > max_out:
            raise ValueError(f"{label}: decompressed data exceeds {max_out} bytes")
        tail = decomp.flush(max_out + 1 - len(out))
    except zlib.error as exc:
        raise ValueError(f"{label}: invalid zlib stream: {exc}") from exc
    if len(out) + len(tail) > max_out:
        raise ValueError(f"{label}: decompressed data exceeds {max_out} bytes")
    if not decomp.eof:
        raise ValueError(f"{label}: truncated zlib stream")
    if decomp.unused_data or decomp.unconsumed_tail:
        raise ValueError(f"{label}: trailing data after zlib stream")
    return out + tail


def _expected_png_scanline_layout(
    width: int,
    height: int,
    bit_depth: int,
    color_type: int,
    interlace_method: int,
) -> tuple[int, list[tuple[int, int]]]:
    require_exact_int(width, "width", min_value=1, max_value=MAX_PNG_DIMENSION)
    require_exact_int(height, "height", min_value=1, max_value=MAX_PNG_DIMENSION)
    require_exact_int(bit_depth, "bit_depth", min_value=1, max_value=16)
    require_exact_int(color_type, "color_type", min_value=0, max_value=6)
    require_exact_int(interlace_method, "interlace_method", min_value=0, max_value=1)
    bpp = _PNG_SAMPLES_PER_PIXEL[color_type] * bit_depth
    passes: list[tuple[int, int]] = []
    if interlace_method == 0:
        row_bytes = (width * bpp + 7) // 8
        passes.append((height, row_bytes))
        return height * (1 + row_bytes), passes
    total = 0
    for x0, xs, y0, ys in _PNG_ADAM7_PASSES:
        pw = (width - x0 + xs - 1) // xs if width > x0 else 0
        ph = (height - y0 + ys - 1) // ys if height > y0 else 0
        if pw > 0 and ph > 0:
            rb = (pw * bpp + 7) // 8
            passes.append((ph, rb))
            total += ph * (1 + rb)
    return total, passes


def _paeth_predictor(a: int, b: int, c: int) -> int:
    if type(a) is not int or type(b) is not int or type(c) is not int:
        raise TypeError("Paeth predictor inputs must be exact ints")
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def _validate_indexed_palette_bounds(
    raw_scanlines: bytes,
    width: int,
    height: int,
    bit_depth: int,
    interlace_method: int,
    plte_entries: int,
    label: str,
) -> None:
    """Verify every decoded palette index in an indexed-color PNG is < plte_entries."""
    require_exact_bytes(raw_scanlines, "raw_scanlines")
    require_exact_int(width, "width", min_value=1, max_value=MAX_PNG_DIMENSION)
    require_exact_int(height, "height", min_value=1, max_value=MAX_PNG_DIMENSION)
    require_exact_int(bit_depth, "bit_depth", min_value=1, max_value=8)
    require_exact_int(interlace_method, "interlace_method", min_value=0, max_value=1)
    require_exact_int(plte_entries, "plte_entries", min_value=1, max_value=256)
    require_exact_str(label, "label", non_empty=True)
    if plte_entries >= (1 << bit_depth):
        return
    passes_dims: list[tuple[int, int]] = []
    if interlace_method == 0:
        passes_dims.append((width, height))
    else:
        for x0, xs, y0, ys in _PNG_ADAM7_PASSES:
            pw = (width - x0 + xs - 1) // xs if width > x0 else 0
            ph = (height - y0 + ys - 1) // ys if height > y0 else 0
            if pw > 0 and ph > 0:
                passes_dims.append((pw, ph))

    pos = 0
    mask = (1 << bit_depth) - 1
    for pw, ph in passes_dims:
        row_bytes = (pw * bit_depth + 7) // 8
        prev_row = bytes(row_bytes)
        for _ in range(ph):
            ftype = raw_scanlines[pos]
            src = raw_scanlines[pos + 1 : pos + 1 + row_bytes]
            pos += 1 + row_bytes
            if ftype == 0:
                recon = src
            else:
                vals: list[int] = [0] * row_bytes
                for i in range(row_bytes):
                    x = src[i]
                    a = vals[i - 1] if i >= 1 else 0
                    b = prev_row[i]
                    c = prev_row[i - 1] if i >= 1 else 0
                    if ftype == 1:
                        vals[i] = (x + a) & 0xFF
                    elif ftype == 2:
                        vals[i] = (x + b) & 0xFF
                    elif ftype == 3:
                        vals[i] = (x + ((a + b) >> 1)) & 0xFF
                    elif ftype == 4:
                        vals[i] = (x + _paeth_predictor(a, b, c)) & 0xFF
                    else:
                        raise ValueError(f"{label}: invalid PNG filter type {ftype}")
                recon = bytes(vals)
            prev_row = recon
            if bit_depth == 8:
                for idx_val in recon:
                    if idx_val >= plte_entries:
                        raise ValueError(
                            f"{label}: palette index {idx_val} >= PLTE entries {plte_entries}"
                        )
            else:
                pixels_checked = 0
                for byte_val in recon:
                    shift = 8 - bit_depth
                    while shift >= 0 and pixels_checked < pw:
                        idx_val = (byte_val >> shift) & mask
                        if idx_val >= plte_entries:
                            raise ValueError(
                                f"{label}: palette index {idx_val} >= PLTE entries {plte_entries}"
                            )
                        pixels_checked += 1
                        shift -= bit_depth


def validate_png_bytes(
    raw: Any,
    label: str = "png",
    *,
    require_pillow: bool = False,
) -> dict[str, Any]:
    """Full W3C PNG 3rd ed. structural, chunk-ordering, CRC32, ancillary-chunk,
    bounded IDAT decompression, scanline-filter, and optional Pillow verify/load check.
    """
    require_exact_str(label, "label", non_empty=True)
    require_exact_bool(require_pillow, "require_pillow")
    require_exact_bytes(raw, label, max_len=MAX_PNG_BYTES, non_empty=True)

    if len(raw) < 8 or raw[:8] != _PNG_SIGNATURE:
        raise ValueError(f"{label}: invalid PNG signature")

    pos = 8
    n = len(raw)
    chunk_index = 0
    width = 0
    height = 0
    bit_depth = 0
    color_type = 0
    interlace_method = 0

    seen_ihdr = False
    seen_plte = False
    plte_entries = 0
    seen_idat = False
    idat_closed = False
    seen_iend = False
    seen_unique: set[bytes] = set()
    idat_chunks: list[bytes] = []

    while pos < n:
        if seen_iend:
            raise ValueError(f"{label}: trailing bytes after IEND chunk")
        if pos + 12 > n:
            raise ValueError(f"{label}: truncated PNG chunk header at offset {pos}")
        length = struct.unpack(">I", raw[pos : pos + 4])[0]
        if length > _PNG_MAX_UINT31:
            raise ValueError(f"{label}: chunk length {length} exceeds 2^31 - 1")
        ctype = raw[pos + 4 : pos + 8]
        for b in ctype:
            if not ((0x41 <= b <= 0x5A) or (0x61 <= b <= 0x7A)):
                raise ValueError(f"{label}: non-ASCII-letter chunk type {ctype!r}")
        if (ctype[2] & 0x20) != 0:
            raise ValueError(f"{label}: reserved bit set in chunk type {ctype!r}")
        end_data = pos + 8 + length
        if end_data + 4 > n:
            raise ValueError(f"{label}: truncated PNG chunk {ctype!r} at offset {pos}")
        data = raw[pos + 8 : end_data]
        expected_crc = struct.unpack(">I", raw[end_data : end_data + 4])[0]
        actual_crc = zlib.crc32(ctype + data) & 0xFFFFFFFF
        if actual_crc != expected_crc:
            raise ValueError(
                f"{label}: CRC32 mismatch on chunk {ctype.decode('ascii')} "
                f"(expected 0x{expected_crc:08x}, got 0x{actual_crc:08x})"
            )
        pos = end_data + 4

        is_critical = (ctype[0] & 0x20) == 0
        if is_critical and ctype not in _PNG_CRITICAL_TYPES:
            raise ValueError(f"{label}: unknown critical PNG chunk {ctype.decode('ascii')!r}")

        if chunk_index == 0 and ctype != b"IHDR":
            raise ValueError(f"{label}: first chunk must be IHDR, got {ctype!r}")
        chunk_index += 1

        if seen_idat and ctype != b"IDAT":
            idat_closed = True

        if ctype == b"IHDR":
            if seen_ihdr:
                raise ValueError(f"{label}: duplicate IHDR chunk")
            if length != 13:
                raise ValueError(f"{label}: IHDR length must be 13, got {length}")
            width, height, bit_depth, color_type, comp_m, filt_m, interlace_method = struct.unpack(
                ">IIBBBBB", data
            )
            if width < 1 or width > _PNG_MAX_UINT31 or height < 1 or height > _PNG_MAX_UINT31:
                raise ValueError(f"{label}: invalid PNG dimensions {width}x{height}")
            if width > MAX_PNG_DIMENSION or height > MAX_PNG_DIMENSION or width * height > MAX_PNG_PIXELS:
                raise ValueError(f"{label}: PNG dimensions {width}x{height} exceed safety bounds")
            if color_type not in _PNG_VALID_BIT_DEPTHS:
                raise ValueError(f"{label}: invalid PNG color_type {color_type}")
            if bit_depth not in _PNG_VALID_BIT_DEPTHS[color_type]:
                raise ValueError(
                    f"{label}: invalid bit_depth {bit_depth} for color_type {color_type}"
                )
            if comp_m != 0:
                raise ValueError(f"{label}: unsupported compression method {comp_m}")
            if filt_m != 0:
                raise ValueError(f"{label}: unsupported filter method {filt_m}")
            if interlace_method not in (0, 1):
                raise ValueError(f"{label}: unsupported interlace method {interlace_method}")
            seen_ihdr = True

        elif ctype == b"PLTE":
            if seen_plte:
                raise ValueError(f"{label}: duplicate PLTE chunk")
            if seen_idat:
                raise ValueError(f"{label}: PLTE must precede IDAT")
            if color_type in (0, 4):
                raise ValueError(f"{label}: PLTE forbidden for color_type {color_type}")
            if b"tRNS" in seen_unique:
                raise ValueError(f"{label}: PLTE must precede tRNS for all color types")
            if b"bKGD" in seen_unique:
                raise ValueError(f"{label}: PLTE must precede bKGD for all color types")
            if length == 0 or (length % 3) != 0:
                raise ValueError(f"{label}: PLTE length {length} must be positive multiple of 3")
            plte_entries = length // 3
            max_entries = (1 << bit_depth) if color_type == 3 else 256
            if plte_entries > 256 or plte_entries > max_entries:
                raise ValueError(
                    f"{label}: PLTE entries {plte_entries} exceeds max {max_entries}"
                )
            seen_plte = True

        elif ctype == b"tRNS":
            if b"tRNS" in seen_unique:
                raise ValueError(f"{label}: duplicate tRNS chunk")
            if seen_idat:
                raise ValueError(f"{label}: tRNS must precede IDAT")
            if color_type in (4, 6):
                raise ValueError(f"{label}: tRNS forbidden for color_type {color_type}")
            if color_type == 0:
                if length != 2:
                    raise ValueError(f"{label}: tRNS length must be 2 for grayscale, got {length}")
                sample = struct.unpack(">H", data)[0]
                if sample >= (1 << bit_depth):
                    raise ValueError(f"{label}: tRNS gray sample {sample} out of bit depth range")
            elif color_type == 2:
                if length != 6:
                    raise ValueError(f"{label}: tRNS length must be 6 for RGB, got {length}")
                r_s, g_s, b_s = struct.unpack(">HHH", data)
                limit = 1 << bit_depth
                if r_s >= limit or g_s >= limit or b_s >= limit:
                    raise ValueError(f"{label}: tRNS RGB sample out of bit depth range")
            elif color_type == 3:
                if not seen_plte:
                    raise ValueError(f"{label}: tRNS must follow PLTE for indexed PNG")
                if length > plte_entries:
                    raise ValueError(
                        f"{label}: tRNS length {length} exceeds PLTE entries {plte_entries}"
                    )
            seen_unique.add(b"tRNS")

        elif ctype == b"bKGD":
            if b"bKGD" in seen_unique:
                raise ValueError(f"{label}: duplicate bKGD chunk")
            if seen_idat:
                raise ValueError(f"{label}: bKGD must precede IDAT")
            if color_type in (0, 4):
                if length != 2:
                    raise ValueError(f"{label}: bKGD length must be 2 for color_type {color_type}")
                val = struct.unpack(">H", data)[0]
                if val >= (1 << bit_depth):
                    raise ValueError(f"{label}: bKGD gray value {val} out of bit depth range")
            elif color_type in (2, 6):
                if length != 6:
                    raise ValueError(f"{label}: bKGD length must be 6 for color_type {color_type}")
                r_v, g_v, b_v = struct.unpack(">HHH", data)
                limit = 1 << bit_depth
                if r_v >= limit or g_v >= limit or b_v >= limit:
                    raise ValueError(f"{label}: bKGD RGB value out of bit depth range")
            elif color_type == 3:
                if not seen_plte:
                    raise ValueError(f"{label}: bKGD must follow PLTE for indexed PNG")
                if length != 1:
                    raise ValueError(f"{label}: bKGD length must be 1 for indexed PNG")
                if data[0] >= plte_entries:
                    raise ValueError(
                        f"{label}: bKGD palette index {data[0]} >= PLTE entries {plte_entries}"
                    )
            seen_unique.add(b"bKGD")

        elif ctype == b"gAMA":
            if b"gAMA" in seen_unique:
                raise ValueError(f"{label}: duplicate gAMA chunk")
            if seen_plte or seen_idat:
                raise ValueError(f"{label}: gAMA must precede PLTE and IDAT")
            if length != 4:
                raise ValueError(f"{label}: gAMA length must be 4, got {length}")
            gamma = struct.unpack(">I", data)[0]
            if gamma < 1 or gamma > _PNG_MAX_UINT31:
                raise ValueError(f"{label}: gAMA value {gamma} out of range 1..2^31-1")
            seen_unique.add(b"gAMA")

        elif ctype == b"sRGB":
            if b"sRGB" in seen_unique:
                raise ValueError(f"{label}: duplicate sRGB chunk")
            if b"iCCP" in seen_unique:
                raise ValueError(f"{label}: sRGB and iCCP must not both appear")
            if seen_plte or seen_idat:
                raise ValueError(f"{label}: sRGB must precede PLTE and IDAT")
            if length != 1 or data[0] not in (0, 1, 2, 3):
                raise ValueError(f"{label}: invalid sRGB rendering intent")
            seen_unique.add(b"sRGB")

        elif ctype == b"cHRM":
            if b"cHRM" in seen_unique:
                raise ValueError(f"{label}: duplicate cHRM chunk")
            if seen_plte or seen_idat:
                raise ValueError(f"{label}: cHRM must precede PLTE and IDAT")
            if length != 32:
                raise ValueError(f"{label}: cHRM length must be 32, got {length}")
            vals = struct.unpack(">8I", data)
            if any(v > _PNG_MAX_UINT31 for v in vals):
                raise ValueError(f"{label}: cHRM value exceeds 2^31 - 1")
            seen_unique.add(b"cHRM")

        elif ctype == b"cICP":
            if b"cICP" in seen_unique:
                raise ValueError(f"{label}: duplicate cICP chunk")
            if seen_plte or seen_idat:
                raise ValueError(f"{label}: cICP must precede PLTE and IDAT")
            if length != 4 or data[2] != 0 or data[3] not in (0, 1):
                raise ValueError(f"{label}: invalid cICP chunk (matrix must be 0, range 0..1)")
            seen_unique.add(b"cICP")

        elif ctype == b"iCCP":
            if b"iCCP" in seen_unique:
                raise ValueError(f"{label}: duplicate iCCP chunk")
            if b"sRGB" in seen_unique:
                raise ValueError(f"{label}: iCCP and sRGB must not both appear")
            if seen_plte or seen_idat:
                raise ValueError(f"{label}: iCCP must precede PLTE and IDAT")
            nul_idx = data.find(b"\x00")
            if nul_idx < 1 or nul_idx + 2 > length:
                raise ValueError(f"{label}: malformed iCCP chunk")
            _validate_png_latin1_keyword(data[:nul_idx], f"{label}:iCCP")
            if data[nul_idx + 1] != 0:
                raise ValueError(f"{label}: unsupported iCCP compression method {data[nul_idx + 1]}")
            comp_profile = data[nul_idx + 2 :]
            profile = _bounded_zlib_decompress(
                comp_profile, MAX_ICCP_DECOMPRESSED_BYTES, f"{label}:iCCP"
            )
            if len(profile) < 132:
                raise ValueError(f"{label}: iCCP profile too short for ICC header ({len(profile)} bytes)")
            profile_size = struct.unpack(">I", profile[0:4])[0]
            if profile_size != len(profile):
                raise ValueError(f"{label}: iCCP header size {profile_size} != actual length {len(profile)}")
            if profile[36:40] != b"acsp":
                raise ValueError(f"{label}: iCCP missing required 'acsp' signature")
            data_cs = profile[16:20]
            if color_type in (0, 4):
                if data_cs != b"GRAY":
                    raise ValueError(f"{label}: iCCP color space {data_cs!r} incompatible with grayscale PNG")
            elif color_type in (2, 3, 6):
                if data_cs != b"RGB ":
                    raise ValueError(f"{label}: iCCP color space {data_cs!r} incompatible with RGB/indexed PNG")
            pcs = profile[20:24]
            if pcs not in (b"XYZ ", b"Lab "):
                raise ValueError(f"{label}: invalid iCCP profile connection space {pcs!r}")
            tag_count = struct.unpack(">I", profile[128:132])[0]
            tag_table_end = 132 + 12 * tag_count
            if tag_table_end > len(profile):
                raise ValueError(f"{label}: iCCP tag table exceeds profile length")
            for t_idx in range(tag_count):
                t_off = 132 + 12 * t_idx
                _tsig, toff, tsize = struct.unpack(">4sII", profile[t_off : t_off + 12])
                if toff % 4 != 0:
                    raise ValueError(f"{label}: iCCP tag {t_idx} offset {toff} not 4-byte aligned")
                if tsize < 8:
                    raise ValueError(f"{label}: iCCP tag {t_idx} size {tsize} < minimum 8 bytes")
                if toff < tag_table_end or toff + tsize > len(profile):
                    raise ValueError(f"{label}: iCCP tag {t_idx} range out of bounds")
            seen_unique.add(b"iCCP")

        elif ctype == b"sBIT":
            if b"sBIT" in seen_unique:
                raise ValueError(f"{label}: duplicate sBIT chunk")
            if seen_plte or seen_idat:
                raise ValueError(f"{label}: sBIT must precede PLTE and IDAT")
            expected_sbit_len = {0: 1, 2: 3, 3: 3, 4: 2, 6: 4}[color_type]
            if length != expected_sbit_len:
                raise ValueError(
                    f"{label}: sBIT length must be {expected_sbit_len} for color_type {color_type}"
                )
            max_bits = 8 if color_type == 3 else bit_depth
            if any(b < 1 or b > max_bits for b in data):
                raise ValueError(f"{label}: sBIT values out of range 1..{max_bits}")
            seen_unique.add(b"sBIT")

        elif ctype == b"pHYs":
            if b"pHYs" in seen_unique:
                raise ValueError(f"{label}: duplicate pHYs chunk")
            if seen_idat:
                raise ValueError(f"{label}: pHYs must precede IDAT")
            if length != 9:
                raise ValueError(f"{label}: pHYs length must be 9, got {length}")
            ppu_x, ppu_y, unit = struct.unpack(">IIB", data)
            if ppu_x > _PNG_MAX_UINT31 or ppu_y > _PNG_MAX_UINT31 or unit not in (0, 1):
                raise ValueError(f"{label}: invalid pHYs fields ({ppu_x}, {ppu_y}, {unit})")
            seen_unique.add(b"pHYs")

        elif ctype == b"hIST":
            if b"hIST" in seen_unique:
                raise ValueError(f"{label}: duplicate hIST chunk")
            if not seen_plte or plte_entries is None:
                raise ValueError(f"{label}: hIST must appear after PLTE")
            if seen_idat:
                raise ValueError(f"{label}: hIST must precede IDAT")
            if length != 2 * plte_entries:
                raise ValueError(
                    f"{label}: hIST length {length} != 2 * palette_entries ({2 * plte_entries})"
                )
            seen_unique.add(b"hIST")

        elif ctype == b"tIME":
            if b"tIME" in seen_unique:
                raise ValueError(f"{label}: duplicate tIME chunk")
            if length != 7:
                raise ValueError(f"{label}: tIME length must be 7, got {length}")
            yr, mo, dy, hr, mn, sc = struct.unpack(">HBBBBB", data)
            if not (1 <= mo <= 12):
                raise ValueError(f"{label}: invalid tIME month {mo}")
            max_day = calendar.monthrange(yr if yr >= 1 else 2000, mo)[1]
            if not (1 <= dy <= max_day):
                raise ValueError(f"{label}: invalid tIME day {dy} for {yr:04d}-{mo:02d}")
            if not (0 <= hr <= 23 and 0 <= mn <= 59 and 0 <= sc <= 60):
                raise ValueError(f"{label}: invalid tIME clock {hr}:{mn}:{sc}")
            seen_unique.add(b"tIME")

        elif ctype == b"IDAT":
            if idat_closed:
                raise ValueError(f"{label}: non-contiguous IDAT chunks")
            if color_type == 3 and not seen_plte:
                raise ValueError(f"{label}: indexed PNG missing required PLTE before IDAT")
            seen_idat = True
            idat_chunks.append(data)

        elif ctype == b"IEND":
            if length != 0:
                raise ValueError(f"{label}: IEND length must be 0, got {length}")
            seen_iend = True

    if not seen_ihdr or not seen_idat or not seen_iend:
        raise ValueError(f"{label}: missing required PNG chunk (IHDR/IDAT/IEND)")
    if color_type == 3 and not seen_plte:
        raise ValueError(f"{label}: indexed PNG missing PLTE")

    expected_len, pass_layout = _expected_png_scanline_layout(
        width, height, bit_depth, color_type, interlace_method
    )
    if expected_len > MAX_PNG_DECOMPRESSED_BYTES:
        raise ValueError(
            f"{label}: expected decompressed scanlines {expected_len} exceeds safety limit"
        )

    decomp = zlib.decompressobj()
    out_parts: list[bytes] = []
    total_out = 0
    try:
        for chunk in idat_chunks:
            remaining = expected_len + 1 - total_out
            piece = decomp.decompress(chunk, remaining)
            total_out += len(piece)
            if total_out > expected_len:
                raise ValueError(f"{label}: decompressed IDAT exceeds expected {expected_len} bytes")
            out_parts.append(piece)
            if decomp.unconsumed_tail:
                raise ValueError(f"{label}: decompressed IDAT exceeded expected {expected_len} bytes")
        tail = decomp.flush(expected_len + 1 - total_out)
        total_out += len(tail)
        if total_out > expected_len:
            raise ValueError(f"{label}: decompressed IDAT flush exceeds expected {expected_len} bytes")
        out_parts.append(tail)
    except zlib.error as exc:
        raise ValueError(f"{label}: invalid IDAT zlib stream: {exc}") from exc

    if not decomp.eof:
        raise ValueError(f"{label}: truncated IDAT zlib stream")
    if decomp.unused_data or decomp.unconsumed_tail:
        raise ValueError(f"{label}: trailing bytes after IDAT zlib stream")

    raw_scanlines = b"".join(out_parts)
    if type(raw_scanlines) is not bytes or len(raw_scanlines) != expected_len:
        raise ValueError(
            f"{label}: scanline byte length mismatch (got {len(raw_scanlines)}, expected {expected_len})"
        )

    offset = 0
    for ph, row_bytes in pass_layout:
        stride = 1 + row_bytes
        for _ in range(ph):
            ftype = raw_scanlines[offset]
            if ftype > 4:
                raise ValueError(f"{label}: invalid PNG scanline filter type {ftype}")
            offset += stride

    if color_type == 3:
        _validate_indexed_palette_bounds(
            raw_scanlines, width, height, bit_depth, interlace_method, plte_entries, label
        )

    pillow_checked = False
    try:
        from PIL import Image  # type: ignore
    except ImportError:
        if require_pillow:
            raise RuntimeError("Pillow (PIL) is required but unavailable")
    else:
        with Image.open(io.BytesIO(raw)) as img_v:
            if img_v.format != "PNG":
                raise ValueError(f"{label}: Pillow format mismatch: {img_v.format!r}")
            img_v.verify()
        with Image.open(io.BytesIO(raw)) as img_l:
            img_l.load()
            if img_l.size != (width, height):
                raise ValueError(
                    f"{label}: Pillow dimensions {img_l.size} != IHDR {(width, height)}"
                )
        pillow_checked = True

    return {
        "width": width,
        "height": height,
        "bit_depth": bit_depth,
        "color_type": color_type,
        "interlace_method": interlace_method,
        "bytes": len(raw),
        "pillow_checked": pillow_checked,
    }


# ---------------------------------------------------------------------------
# Atomic multi-figure dir_fd publisher with O_CREAT | O_EXCL
# ---------------------------------------------------------------------------


def _fsync_dir_fd(dir_fd: int) -> None:
    require_exact_int(dir_fd, "dir_fd", min_value=0)
    try:
        os.fsync(dir_fd)
    except OSError as exc:
        if exc.errno in _UNSUPPORTED_DIR_FSYNC_ERRNOS:
            return
        raise


def _open_dir_fd(target_dir: Path) -> int:
    safe_dir = resolve_safe_posix_path(target_dir, allow_missing_leaf=False)
    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    dir_fd = os.open(str(safe_dir), flags)
    try:
        st = os.fstat(dir_fd)
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Not a directory: {safe_dir}")
    except BaseException:
        os.close(dir_fd)
        raise
    return dir_fd


def _create_excl_temp_file(
    dir_fd: int,
    prefix: str,
    payload: bytes,
    created_temps: list[str],
) -> str:
    require_exact_int(dir_fd, "dir_fd", min_value=0)
    require_exact_str(prefix, "prefix", non_empty=True)
    require_exact_bytes(payload, "payload")
    require_exact_sequence(created_temps, "created_temps", allowed_types=(list,))

    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    fd = -1
    tmp_name = ""
    for _ in range(64):
        cand = f".{prefix}.{os.getpid()}.{secrets.token_hex(12)}.tmp"
        try:
            fd = os.open(cand, flags, 0o644, dir_fd=dir_fd)
            tmp_name = cand
            # Register immediately after os.open succeeds, before any write/fsync/close
            created_temps.append(tmp_name)
            break
        except FileExistsError:
            continue
    if fd < 0:
        raise OSError(errno.EEXIST, "Failed to allocate unique temp file with O_EXCL")

    try:
        view = memoryview(payload)
        written = 0
        total = len(payload)
        while written < total:
            n = os.write(fd, view[written:])
            if n <= 0:
                raise OSError(errno.EIO, f"Short write while writing {tmp_name}")
            written += n
        os.fsync(fd)
    finally:
        os.close(fd)
    return tmp_name


def _create_hardlink_backup(dir_fd: int, src_name: str, prefix: str) -> str:
    require_exact_int(dir_fd, "dir_fd", min_value=0)
    require_exact_str(src_name, "src_name", non_empty=True)
    require_exact_str(prefix, "prefix", non_empty=True)

    for _ in range(64):
        bak_name = f".{prefix}.{os.getpid()}.{secrets.token_hex(12)}.bak"
        try:
            os.link(src_name, bak_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
            return bak_name
        except FileExistsError:
            continue
    raise OSError(errno.EEXIST, f"Failed to allocate unique hardlink backup for {src_name}")


def _restore_backup(dir_fd: int, bak_name: str, dst_name: str) -> tuple[bool, list[str]]:
    """Restore bak_name -> dst_name using os.replace with a link/unlink fallback
    on persistent os.replace faults. Returns (backup_consumed, errors)."""
    require_exact_int(dir_fd, "dir_fd", min_value=0)
    require_exact_str(bak_name, "bak_name", non_empty=True)
    require_exact_str(dst_name, "dst_name", non_empty=True)

    errors: list[str] = []
    try:
        os.replace(bak_name, dst_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        return True, errors
    except OSError as replace_exc:
        # Fallback: unlink dst_name (if present), hardlink bak_name -> dst_name, unlink bak_name
        try:
            try:
                os.unlink(dst_name, dir_fd=dir_fd)
            except FileNotFoundError:
                pass
            os.link(bak_name, dst_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        except OSError as fb_exc:
            errors.append(
                f"restore {bak_name}->{dst_name} failed (replace: {replace_exc}; fallback: {fb_exc})"
            )
            return False, errors
        try:
            os.unlink(bak_name, dir_fd=dir_fd)
            return True, errors
        except FileNotFoundError:
            return True, errors
        except OSError as unlink_exc:
            errors.append(
                f"restored {dst_name} via fallback but failed to unlink {bak_name}: {unlink_exc}"
            )
            return False, errors


def publish_files_atomic(
    target_dir: Path,
    items: Sequence[tuple[str, bytes]],
    *,
    forbidden_inodes: frozenset[tuple[int, int]] = frozenset(),
) -> list[Path]:
    """Atomically publish one or more files into target_dir using dir_fd and O_CREAT|O_EXCL.

    Guarantees:
    - All rollback structures initialized before try.
    - Each temp registered immediately after os.open.
    - All upfront hardlink backups prepared before the first unlink/swap (no byte-copy fallback).
    - Spelling-only APFS alias matching (NFC/NFD case-folded), never matching by inode.
    - Commit dir_fd fsync before unlinking backups while rollback state is intact.
    - Rollback uses os.replace with link/unlink fallback and records rollback fsync errors.
    - Post-commit backup unlinking and post-cleanup dir_fd fsync are separated outside the
      rollback except block, retrying transient os.unlink OSErrors up to 3 attempts, never
      reverting committed targets, and reporting any unrecoverable leftover backup names.
    """
    safe_dir = resolve_safe_posix_path(target_dir, allow_missing_leaf=False)
    require_exact_sequence(items, "items", allowed_types=(list, tuple), min_len=1)
    if type(forbidden_inodes) is not frozenset:
        raise TypeError("forbidden_inodes must be an exact frozenset")
    for ino_pair in forbidden_inodes:
        require_exact_sequence(ino_pair, "forbidden_inode", allowed_types=(tuple,), min_len=2, max_len=2)
        require_exact_int(ino_pair[0], "forbidden_dev")
        require_exact_int(ino_pair[1], "forbidden_ino")

    validated_items: list[tuple[str, bytes]] = []
    for idx, pair in enumerate(items):
        require_exact_sequence(pair, f"items[{idx}]", allowed_types=(tuple,), min_len=2, max_len=2)
        fname = require_exact_str(pair[0], f"items[{idx}][0]", non_empty=True)
        payload = require_exact_bytes(pair[1], f"items[{idx}][1]")
        if not is_clean_filename(fname):
            raise ValueError(f"Unsafe target filename rejected: {fname!r}")
        for prev_name, _ in validated_items:
            if apfs_spelling_matches(prev_name, fname):
                raise ValueError(
                    f"Duplicate/APFS-colliding target filenames rejected: {prev_name!r} vs {fname!r}"
                )
        validated_items.append((fname, payload))

    dir_fd = _open_dir_fd(safe_dir)
    try:
        # Initialize ALL rollback structures BEFORE try:
        created_temps: list[str] = []
        # all_backups: list of (original_entry_name, backup_name)
        all_backups: list[tuple[str, str]] = []
        # committed_swaps: list of (target_name, exact_orig_backup_name_or_None)
        committed_swaps: list[tuple[str, str | None]] = []
        # removed_aliases: list of (alias_entry_name, backup_name)
        removed_aliases: list[tuple[str, str]] = []

        try:
            existing_entries = os.listdir(dir_fd)

            # Plan spelling-only APFS alias matches (NEVER match by shared inode!)
            # per_target_plan: list of (target_name, payload, exact_bak_or_None, diff_aliases)
            per_target_plan: list[
                tuple[str, bytes, str | None, list[tuple[str, str]]]
            ] = []

            # Phase 1: Prepare ALL upfront hardlink backups BEFORE any temp/unlink/swap
            for target_name, payload in validated_items:
                matching_entries = [
                    e for e in existing_entries if apfs_spelling_matches(e, target_name)
                ]
                exact_bak: str | None = None
                diff_aliases: list[tuple[str, str]] = []
                for entry_name in matching_entries:
                    st = os.lstat(entry_name, dir_fd=dir_fd)
                    if stat.S_ISLNK(st.st_mode) or not stat.S_ISREG(st.st_mode):
                        raise ValueError(
                            f"Existing target entry is not a regular file: {entry_name!r}"
                        )
                    if (st.st_dev, st.st_ino) in forbidden_inodes:
                        raise ValueError(
                            f"Refusing to overwrite/unlink hardlink to protected repository file: {entry_name!r}"
                        )
                    bak_name = _create_hardlink_backup(dir_fd, entry_name, "pub")
                    all_backups.append((entry_name, bak_name))
                    if entry_name == target_name:
                        exact_bak = bak_name
                    else:
                        diff_aliases.append((entry_name, bak_name))
                per_target_plan.append((target_name, payload, exact_bak, diff_aliases))

            # Phase 2: Stage and fsync ALL O_CREAT | O_EXCL temp files BEFORE first swap
            staged_plan: list[
                tuple[str, str, str | None, list[tuple[str, str]]]
            ] = []
            for target_name, payload, exact_bak, diff_aliases in per_target_plan:
                tmp_name = _create_excl_temp_file(dir_fd, "pub", payload, created_temps)
                staged_plan.append((target_name, tmp_name, exact_bak, diff_aliases))

            # Phase 3: Swap all targets into place
            for target_name, tmp_name, exact_bak, diff_aliases in staged_plan:
                for alias_name, alias_bak in diff_aliases:
                    os.unlink(alias_name, dir_fd=dir_fd)
                    removed_aliases.append((alias_name, alias_bak))
                os.replace(tmp_name, target_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                if tmp_name in created_temps:
                    created_temps.remove(tmp_name)
                committed_swaps.append((target_name, exact_bak))

            # Phase 4: Commit durability BEFORE unlinking backups while rollback state is intact
            _fsync_dir_fd(dir_fd)

        except BaseException as orig_exc:
            rollback_errors: list[str] = []
            consumed_backups: set[str] = set()
            retain_backups: set[str] = set()

            # R1: Unlink any unswapped temp files
            for tmp_name in list(created_temps):
                try:
                    os.unlink(tmp_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as exc:
                    rollback_errors.append(f"unlink temp {tmp_name}: {exc}")

            # R2: Undo all committed swaps in reverse order
            for target_name, exact_bak in reversed(committed_swaps):
                if exact_bak is not None:
                    consumed, errs = _restore_backup(dir_fd, exact_bak, target_name)
                    if consumed:
                        consumed_backups.add(exact_bak)
                    else:
                        retain_backups.add(exact_bak)
                        rollback_errors.append(
                            f"retained backup for {target_name} at {safe_dir / exact_bak}"
                        )
                    rollback_errors.extend(errs)
                else:
                    try:
                        os.unlink(target_name, dir_fd=dir_fd)
                    except FileNotFoundError:
                        pass
                    except OSError as exc:
                        rollback_errors.append(f"unlink new target {target_name}: {exc}")

            # R3: Restore any unlinked differently-spelled aliases in reverse order
            for alias_name, alias_bak in reversed(removed_aliases):
                consumed, errs = _restore_backup(dir_fd, alias_bak, alias_name)
                if consumed:
                    consumed_backups.add(alias_bak)
                else:
                    retain_backups.add(alias_bak)
                    rollback_errors.append(
                        f"retained alias backup for {alias_name} at {safe_dir / alias_bak}"
                    )
                rollback_errors.extend(errs)

            # R4: Unlink remaining unconsumed backups (NEVER delete retained failed-restore backups!)
            for _, bak_name in all_backups:
                if bak_name in consumed_backups or bak_name in retain_backups:
                    continue
                try:
                    os.unlink(bak_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as exc:
                    rollback_errors.append(f"unlink backup {bak_name}: {exc}")

            # R5: Rollback dir_fd fsync (record any error in rollback_errors)
            try:
                _fsync_dir_fd(dir_fd)
            except OSError as fsync_exc:
                rollback_errors.append(f"rollback dir_fd fsync failed: {fsync_exc}")

            if rollback_errors:
                raise OSError(
                    f"Atomic publish failed ({orig_exc}); rollback errors: "
                    + "; ".join(rollback_errors)
                ) from orig_exc
            raise

        # Phase 5: Separated post-commit cleanup (OUTSIDE rollback except block!)
        # NEVER delete or revert committed targets here.
        leftover_backups: list[str] = []
        cleanup_errors: list[str] = []
        for _, bak_name in all_backups:
            last_exc: OSError | None = None
            cleaned = False
            for _ in range(3):
                try:
                    os.unlink(bak_name, dir_fd=dir_fd)
                    cleaned = True
                    break
                except FileNotFoundError:
                    cleaned = True
                    break
                except OSError as exc:
                    last_exc = exc
            if not cleaned:
                leftover_backups.append(bak_name)
                cleanup_errors.append(f"unlink {bak_name}: {last_exc}")

        try:
            _fsync_dir_fd(dir_fd)
        except OSError as exc:
            cleanup_errors.append(f"post-cleanup dir_fd fsync failed: {exc}")

        if leftover_backups or cleanup_errors:
            raise OSError(
                f"Atomic publish committed, but post-commit cleanup failed; "
                f"leftover_backups={leftover_backups}; details={'; '.join(cleanup_errors)}"
            )

        return [safe_dir / fname for fname, _ in validated_items]
    finally:
        os.close(dir_fd)


# ---------------------------------------------------------------------------
# Zero-exclusion repository inventory, .git, SHA256SUMS & .zenodo.json checks
# ---------------------------------------------------------------------------


def _validate_git_dir(git_dir: Path) -> None:
    safe_git = resolve_safe_posix_path(
        git_dir, allow_missing_leaf=False, allow_dot_git_component=True
    )
    st = os.lstat(safe_git)
    if stat.S_ISLNK(st.st_mode) or not stat.S_ISDIR(st.st_mode):
        raise ValueError(f".git must be a real directory (symlink/file rejected): {safe_git}")
    for req_file in ("HEAD", "config"):
        p = safe_git / req_file
        try:
            fst = os.lstat(p)
        except FileNotFoundError as exc:
            raise ValueError(f".git missing required file {req_file}") from exc
        if stat.S_ISLNK(fst.st_mode) or not stat.S_ISREG(fst.st_mode):
            raise ValueError(f".git/{req_file} must be a regular non-symlink file")
    for req_dir in ("objects", "refs"):
        p = safe_git / req_dir
        try:
            dst = os.lstat(p)
        except FileNotFoundError as exc:
            raise ValueError(f".git missing required directory {req_dir}") from exc
        if stat.S_ISLNK(dst.st_mode) or not stat.S_ISDIR(dst.st_mode):
            raise ValueError(f".git/{req_dir} must be a real non-symlink directory")


def _validate_zenodo_metadata(raw: bytes) -> dict[str, Any]:
    require_exact_bytes(raw, ".zenodo.json", max_len=1024 * 1024, non_empty=True)
    meta = parse_strict_json(raw, ".zenodo.json", max_bytes=1024 * 1024, max_depth=16)
    require_exact_mapping(meta, ".zenodo.json")
    if meta.get("version") != EXPECTED_ZENODO_VERSION:
        raise ValueError(
            f".zenodo.json version mismatch: expected {EXPECTED_ZENODO_VERSION!r}, "
            f"got {meta.get('version')!r}"
        )
    if meta.get("license") != "MIT":
        raise ValueError(f".zenodo.json unexpected license: {meta.get('license')!r}")
    if meta.get("upload_type") != "dataset":
        raise ValueError(f".zenodo.json unexpected upload_type: {meta.get('upload_type')!r}")
    require_exact_str(meta.get("title"), ".zenodo.json.title", non_empty=True)
    require_exact_str(meta.get("description"), ".zenodo.json.description", non_empty=True)
    keywords = require_exact_sequence(
        meta.get("keywords"), ".zenodo.json.keywords", allowed_types=(list,), min_len=1
    )
    for idx, kw in enumerate(keywords):
        require_exact_str(kw, f".zenodo.json.keywords[{idx}]", non_empty=True)
    creators = require_exact_sequence(
        meta.get("creators"), ".zenodo.json.creators", allowed_types=(list,), min_len=1
    )
    found_orcid = False
    for idx, creator in enumerate(creators):
        require_exact_mapping(creator, f".zenodo.json.creators[{idx}]")
        cname = require_exact_str(
            creator.get("name"), f".zenodo.json.creators[{idx}].name", non_empty=True
        )
        affiliation = require_exact_str(
            creator.get("affiliation"),
            f".zenodo.json.creators[{idx}].affiliation",
            non_empty=True,
        )
        orcid = require_exact_str(
            creator.get("orcid"), f".zenodo.json.creators[{idx}].orcid", non_empty=True
        )
        if _RE_ORCID.fullmatch(orcid) is None:
            raise ValueError(f".zenodo.json invalid ORCID format: {orcid!r}")
        if (
            cname == EXPECTED_CREATOR_NAME
            and affiliation == EXPECTED_CREATOR_AFFILIATION
            and orcid == EXPECTED_CREATOR_ORCID
        ):
            found_orcid = True
    if not found_orcid:
        raise ValueError(
            f".zenodo.json missing expected creator {EXPECTED_CREATOR_NAME!r} "
            f"({EXPECTED_CREATOR_AFFILIATION!r}) with ORCID {EXPECTED_CREATOR_ORCID!r}"
        )
    return meta


def parse_sha256sums_bytes(raw: bytes) -> dict[str, str]:
    require_exact_bytes(raw, "SHA256SUMS", max_len=4 * 1024 * 1024, non_empty=True)
    text = decode_strict_utf8_lf(raw, "SHA256SUMS", max_bytes=4 * 1024 * 1024, allow_ascii_only=True)
    if not text.endswith("\n"):
        raise ValueError("SHA256SUMS must end with a single LF newline")
    lines = split_lf_lines(text, keep_trailing_empty=False)
    if not lines:
        raise ValueError("SHA256SUMS is empty")
    entries: dict[str, str] = {}
    prev_path: str | None = None
    for idx, line in enumerate(lines, start=1):
        m = _RE_SHA256SUM_LINE.fullmatch(line)
        if m is None:
            raise ValueError(f"SHA256SUMS:{idx}: malformed checksum line: {line!r}")
        digest, rel_path = m.group(1), m.group(2)
        parts = rel_path.split("/")
        if any(p in ("", ".", "..") or p.lower() == ".git" for p in parts):
            raise ValueError(f"SHA256SUMS:{idx}: unsafe relative path: {rel_path!r}")
        if rel_path == "SHA256SUMS":
            raise ValueError("SHA256SUMS must not list itself")
        if prev_path is not None:
            if rel_path == prev_path:
                raise ValueError(f"SHA256SUMS:{idx}: duplicate entry {rel_path!r}")
            if rel_path < prev_path:
                raise ValueError(
                    f"SHA256SUMS:{idx}: not strictly sorted ({rel_path!r} < {prev_path!r})"
                )
        prev_path = rel_path
        entries[rel_path] = digest
    return entries


def _walk_repo_zero_exclusion(repo_root: Path) -> tuple[set[str], bool]:
    safe_root = resolve_safe_posix_path(repo_root, allow_missing_leaf=False)
    found_files: set[str] = set()
    has_git_dir = False

    def _scan(cur_dir: Path, rel_prefix: str, is_root: bool) -> None:
        nonlocal has_git_dir
        entry_count = 0
        with os.scandir(cur_dir) as it:
            for entry in it:
                name = entry.name
                if is_root and name == ".git":
                    _validate_git_dir(cur_dir / ".git")
                    has_git_dir = True
                    continue
                if name.lower() == ".git":
                    raise ValueError(
                        f"Forbidden .git entry in repository tree: {rel_prefix + name!r}"
                    )
                entry_count += 1
                if entry.is_symlink():
                    raise ValueError(
                        f"Symlink rejected in repository inventory: {rel_prefix + name!r}"
                    )
                st = entry.stat(follow_symlinks=False)
                if stat.S_ISDIR(st.st_mode):
                    _scan(cur_dir / name, f"{rel_prefix}{name}/", False)
                elif stat.S_ISREG(st.st_mode):
                    found_files.add(f"{rel_prefix}{name}")
                else:
                    raise ValueError(
                        f"Special file (FIFO/socket/device) rejected in repository: {rel_prefix + name!r}"
                    )
        if not is_root and entry_count == 0:
            raise ValueError(f"Empty directory rejected in repository inventory: {rel_prefix!r}")

    _scan(safe_root, "", True)
    return found_files, has_git_dir


def verify_release_integrity(
    repo_root: Path,
    *,
    bytes_cache: dict[tuple[int, int], bytes] | None = None,
    validate_canonical_pngs: bool = True,
) -> dict[str, Any]:
    """Full zero-exclusion release integrity verification:
    - Safe POSIX resolution of repo_root
    - Zero-exclusion filesystem inventory check (no extra/untracked/hidden/symlink/FIFO/empty dirs)
    - Strict .git directory validation if .git is present
    - Strict SHA256SUMS parsing, sorting, and digest verification via single-read bytes_cache
    - Pinned SHA-256 verification of ALL immutable release inputs (including proofs/full.py,
      verification/flags.py, and all 3 canonical PNGs)
    - .zenodo.json version/ORCID/metadata verification
    - Full W3C PNG 3rd ed. validation of all 3 canonical PNGs
    """
    require_exact_bool(validate_canonical_pngs, "validate_canonical_pngs")
    if bytes_cache is not None:
        require_exact_mapping(bytes_cache, "bytes_cache")
    cache = bytes_cache if bytes_cache is not None else {}

    safe_root = resolve_safe_posix_path(repo_root, allow_missing_leaf=False)
    root_st = os.lstat(safe_root)
    if stat.S_ISLNK(root_st.st_mode) or not stat.S_ISDIR(root_st.st_mode):
        raise ValueError(f"Repository root is not a real directory: {safe_root}")

    found_files, has_git_dir = _walk_repo_zero_exclusion(safe_root)
    expected_with_sums = set(EXPECTED_REPO_FILES) | {"SHA256SUMS"}
    missing = sorted(expected_with_sums - found_files)
    extra = sorted(found_files - expected_with_sums)
    if missing or extra:
        raise ValueError(
            f"Repository inventory mismatch: missing={missing[:10]} (total {len(missing)}), "
            f"extra={extra[:10]} (total {len(extra)})"
        )

    sums_raw = read_regular_file_bytes(safe_root / "SHA256SUMS", bytes_cache=cache)
    sums_map = parse_sha256sums_bytes(sums_raw)
    if set(sums_map.keys()) != set(EXPECTED_REPO_FILES):
        raise ValueError("SHA256SUMS entry set does not match expected repository inventory")

    for rel_path in sorted(EXPECTED_REPO_FILES):
        data = read_regular_file_bytes(safe_root / rel_path, bytes_cache=cache)
        digest = hashlib.sha256(data).hexdigest()
        if digest != sums_map[rel_path]:
            raise ValueError(
                f"SHA256SUMS mismatch for {rel_path}: expected {sums_map[rel_path]}, got {digest}"
            )
        pinned = PINNED_IMMUTABLE_SHA256.get(rel_path)
        if pinned is not None and digest != pinned:
            raise ValueError(
                f"Pinned immutable file SHA-256 mismatch for {rel_path}: "
                f"expected {pinned}, got {digest}"
            )

    zenodo_raw = read_regular_file_bytes(safe_root / ".zenodo.json", bytes_cache=cache)
    zenodo_meta = _validate_zenodo_metadata(zenodo_raw)

    png_reports: dict[str, dict[str, Any]] = {}
    if validate_canonical_pngs:
        for png_name in CANONICAL_PNG_NAMES:
            rel = f"figures/{png_name}"
            png_raw = read_regular_file_bytes(safe_root / rel, bytes_cache=cache)
            png_reports[png_name] = validate_png_bytes(png_raw, rel)

    return {
        "repo_root": str(safe_root),
        "files_verified": len(EXPECTED_REPO_FILES),
        "pinned_immutable_verified": len(PINNED_IMMUTABLE_SHA256),
        "has_git_dir": has_git_dir,
        "zenodo_version": zenodo_meta["version"],
        "zenodo_orcid": EXPECTED_CREATOR_ORCID,
        "canonical_pngs": png_reports,
    }


# ---------------------------------------------------------------------------
# Pinned SHA-256 digests of all immutable release inputs & expected inventory
# ---------------------------------------------------------------------------

PINNED_CANONICAL_PNG_SHA256: dict[str, str] = {
    "fig1_tradeoff_frontiers.png": "6dfba46d6b2762ccca02c4e1aa5abaac228697cb81d932e701bf6463c085788a",
    "fig2_suite_comparison.png": "fa9cfb8fa7f6229bc5b0f6eecc26e6c99fae793b6c09efd6c8bd2a741ef17b80",
    "fig3_certified_lower_bounds.png": "4850020460e26690c3549cd2177f7df33514cd61d059e26f86e928b799ff7a9f",
}

PINNED_CANONICAL_SVG_SHA256: dict[str, str] = {
    "fig1_tradeoff_frontiers.svg": "632909b78b6edd32e8a9227d5454283335519f47acd21a84c8185edb14a8e835",
    "fig2_suite_comparison.svg": "e96bc24eb5ae1f5dfa88a4709e12a9cd0745fee6640edab2043adc02c679c2ec",
    "fig3_certified_lower_bounds.svg": "433e175e3ea7b5b485035dfc903887a8523f38df9902870cdea8d1e51ddaef2a",
}

PINNED_IMMUTABLE_SHA256: dict[str, str] = {
    ".gitignore": "3f9542dab0e3c9ec4326540048bb833affab99034a40285b8b92d2b05cdc34ec",
    "LICENSE": "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b",
    "README.md": "2d3c74b0d798942afcfcfc675c1e9f879667f7612e013f720f00a20f3ee4688f",
    "benchmarks/qasm/barenco_tof_10.qasm": "6b6294651b862f1ad550c149bf7d40f166ab3ed0d8d3d176337074f3980902ee",
    "benchmarks/qasm/barenco_tof_3.qasm": "6913a18024094864139fc782419ebfa498b54486adedaf2451af4eccadaecaa5",
    "benchmarks/qasm/barenco_tof_4.qasm": "9af0895aa14872eeafae773852ac8359bfa830d675b873bf152bcd89dae387e1",
    "benchmarks/qasm/barenco_tof_5.qasm": "440b1858934ced233dc990e1507ddb4cdf1ed899a85dc674ddf4bfdc7411b43e",
    "benchmarks/qasm/csla_mux_3.qasm": "197f68bfba0de75e4e5b2b014a1fbc52b79c27f4ff80d886a624b62ca5c429b4",
    "benchmarks/qasm/gf2^4_mult.qasm": "f3a787e9044b62fa616f39a2520ec0661f7233b1d9aa21404eb1ce87200e81af",
    "benchmarks/qasm/gf2^5_mult.qasm": "13d6539fe10cce1835535ab762d2b5c7cf67c43951031e06b643fd5a451bb1ee",
    "benchmarks/qasm/mod5_4.qasm": "c277690c4715fc8241062a142b30770c3b50a197d3f1ee8722881c1f6510656e",
    "benchmarks/qasm/mod_mult_55.qasm": "331cdd418872c0f2e627b83e7a72ecf95ec78630f294459563d92bef4c46c0fe",
    "benchmarks/qasm/mod_red_21.qasm": "d0c8553e0687e6e1c5fb9dd9ab0ba8b9dbce2dec869b08c41bdcbdbcf4590368",
    "benchmarks/qasm/rc_adder_6.qasm": "b7fff2267fe08799a7b50eb69a27c498fd890ca3e965cca16a1ad7b121179174",
    "benchmarks/qasm/tof_10.qasm": "9eb83815d7311c8ec758b6ad9c37f2af9dd13a7a77d301b16f3d33a1442ca3f6",
    "benchmarks/qasm/tof_3.qasm": "68903280e338ac920da6177eef589267c416e23c63babd33442724e3dc2b21f1",
    "benchmarks/qasm/tof_4.qasm": "41bf670cc96f749419ab8fa29753c4dbf1cbc5803cbdcd73f633989a0118fe3f",
    "benchmarks/qasm/tof_5.qasm": "97307839a9b339737cb082cbd6de2e82306b63d6cf438d6165a33fb1d11ef57f",
    "benchmarks/qasm/vbe_adder_3.qasm": "661014e32278b9dc2193d5342838c3c8050cd98e6f49f456af7c77612826efdb",
    "benchmarks/qc/barenco_tof_10.qc": "d814308c0d467a1b39aba659988dd0cf06af9fde4eb1ef89cd9072336cc585ce",
    "benchmarks/qc/barenco_tof_3.qc": "a9da7bd5e06c530f40ddc7ff039d01174480d2e0f6b5da07fe49bf1603fa15b0",
    "benchmarks/qc/barenco_tof_4.qc": "70b275c1b9955b3a1a637585a4ee9e51fa2daea6afa26e81d921b78a76a2c64b",
    "benchmarks/qc/barenco_tof_5.qc": "4a80dd02decea89f1694ef32551ba3cce670420673d12dcb1d8f856ed344c90c",
    "benchmarks/qc/csla_mux_3.qc": "c7efd4da4994e05dc1f8e797ae26090cb3d8e626338dc93db5ab7d3d0eb64de0",
    "benchmarks/qc/gf2^4_mult.qc": "18a65bfd1da21420667677af10b5d900d6897918dd4258626ae9c5d6d011d285",
    "benchmarks/qc/gf2^5_mult.qc": "b2f132b8f67fad9226d881b42da47f4cc6bd06047d53e014cc77ea9070246f48",
    "benchmarks/qc/mod5_4.qc": "40bb75955526922fb348421a151119e6284739872492a260b9acf39f2dedf0d4",
    "benchmarks/qc/mod_mult_55.qc": "353063b69de6db4c1902611c2480fa47851a9a5ec946bc7747161ccae4d8121f",
    "benchmarks/qc/mod_red_21.qc": "03601fcdd43164d7fe52855a853cd3eaadca948fed67c92b6b51fb582bccfb82",
    "benchmarks/qc/rc_adder_6.qc": "1e9ec1c095cfe62143259c58e76f9494fa21ad248d5dd60ec0dce4f68aa1d246",
    "benchmarks/qc/tof_10.qc": "b704f60f63d867b5f09b13f63ad6008c7b8e89a1697e46cce84fa09b2782a6b9",
    "benchmarks/qc/tof_3.qc": "191b2524f586e14d89701d4b37e9493dae5d36fdf725696ec0cf5425b4470892",
    "benchmarks/qc/tof_4.qc": "58605d2fffaafb70a38d80e70a8b20a8bc755270edd603d791837d7506ddf754",
    "benchmarks/qc/tof_5.qc": "400340d009c53812c186824ccc33e7fd1935549f04c5f70c2185f9502367b8b9",
    "benchmarks/qc/vbe_adder_3.qc": "61f426d2225192d384a3a561b70fb8ed76d6d4babb0f27817ef4d1a5f3c7bc7c",
    "circuits/barenco_tof_10_cx102_t72_td36.qasm": "615e91caaa7092e3c737862c4eca9389407081d08d1356455ad90df8f6cdcc36",
    "circuits/barenco_tof_10_cx70_t72_td72.qasm": "6c58f9b726434b534f07ad169166d28584379a518ec3b3fb2bccf51ab9f9a32b",
    "circuits/barenco_tof_10_cx72_t72_td68.qasm": "dfd3633f9cb07afe34fa9d5bc7828011e2331c87e750113991df25d7719ef24f",
    "circuits/barenco_tof_10_cx74_t72_td64.qasm": "8df6e7076209a63e05f845229b78498a4d48e81056a7031da0e0525e4ea76932",
    "circuits/barenco_tof_10_cx78_t72_td60.qasm": "39a33d224330adc2b2c77da5375f0dda6ee69a7c1f39d601b79b6dc053cd6cb9",
    "circuits/barenco_tof_10_cx82_t72_td56.qasm": "187c9cec7e0caaf15ace2c7106913b33979756081f39033cfc3f06f8c6208577",
    "circuits/barenco_tof_10_cx86_t72_td52.qasm": "4ff00a14cc3dc1ec9ece5758a65119ab2765e78f7e7081ab2db34223d7080b1c",
    "circuits/barenco_tof_10_cx90_t72_td48.qasm": "4eec6d7f3d5681ff2de539ca3bcd4ed0ab1be3c54bfca6a1acca43c5cbe81638",
    "circuits/barenco_tof_10_cx94_t72_td44.qasm": "ae519a2260475fe76daae54b36ab7f41a76e629cdd278d3a998dbeb8f54fb77d",
    "circuits/barenco_tof_10_cx98_t72_td40.qasm": "a17738f2b17e574a595503f148fde8597f518ad8939ef5fdf8025bb20e162181",
    "circuits/barenco_tof_3_cx13_t16_td16.qasm": "7af56b8ab7e7987481c3332f7c477a8498c3c08c1fcff376c3a024fa2428dc25",
    "circuits/barenco_tof_3_cx14_t16_td14.qasm": "d3effd61a0161b9c6f15ac53ca95c0747945cb5cf16ef9eae517d078b5e057d9",
    "circuits/barenco_tof_3_cx15_t16_td12.qasm": "1e624c9f184e45626ec51c53e5e5fe58fa48ca7f29f07adc9df3b1dd50b7c042",
    "circuits/barenco_tof_3_cx16_t16_td10.qasm": "de6c1ea38c5bcf1d3c5b66fe178e0f7ed7d4433ca25edd387c51e9434d372c47",
    "circuits/barenco_tof_3_cx17_t16_td8.qasm": "bf792d6d063dd2f493400cdce98d5c0daef3c9732a75c1c6986074006d67cec6",
    "circuits/barenco_tof_4_cx22_t24_td24.qasm": "bc57ecd3897bebb288898c9e60f6238e3f3362d34e4ab6e8d9233756f90caaf7",
    "circuits/barenco_tof_4_cx23_t24_td22.qasm": "f46b74c91b722f7435535da88c3ad2fa6b44b7b284424638cc3b01001b402e84",
    "circuits/barenco_tof_4_cx24_t24_td20.qasm": "ebb464d935fd101fdb2dabe96f6dee6ba835be381d9990b1a7f191366b9907ea",
    "circuits/barenco_tof_4_cx25_t24_td18.qasm": "53ba4306ebeb89fc41e5c44fbfe9535fecd7f9335f846d7c3f1de96fc3334bc4",
    "circuits/barenco_tof_4_cx26_t24_td16.qasm": "c596ec7be76d0fd4d269c3dae06409ca92907879ccb3c45fa3d663ca34ce568f",
    "circuits/barenco_tof_4_cx30_t24_td12.qasm": "8bc7a92e2e63109bc4018c5c28bcb5ffa638c11e13c9e128dd4ac235cedf45dc",
    "circuits/barenco_tof_5_cx30_t32_td32.qasm": "aec3b01a93e8ecc94ef16449de33c1335c43a4069a30d632eeda4fc293ff6796",
    "circuits/barenco_tof_5_cx32_t32_td28.qasm": "a31e39ce16aa4dcaf4904d0868827fb5cb3c98ce7dd8bccef4d9d1f69e9763a8",
    "circuits/barenco_tof_5_cx34_t32_td24.qasm": "d059b2f86695a509f04acd9d232cde1db9516b72082225fa7403f1ca6e1c925c",
    "circuits/barenco_tof_5_cx38_t32_td20.qasm": "f16191f3fcd4453c6d61eaf3402b64fb77ff3b49fa47f03cd4576be782367a36",
    "circuits/barenco_tof_5_cx42_t32_td16.qasm": "8a7e34a265e8e5be99c80e2ae6d949c5884de72f33c763a1c98417b51792edf8",
    "circuits/csla_mux_3_cx64_t48_td15.qasm": "ed13cb0a2f72c11d639fd6c5df15718e1fba54c84711689df5b8476c8d1b85cb",
    "circuits/csla_mux_3_cx77_t44_td19.qasm": "2e0d5e458b4892bea65a3f782165c0d1519c840a14bd707fdc05eee1baef6e64",
    "circuits/csla_mux_3_cx78_t44_td18.qasm": "38b75c063b4e92794cef80f7ab7b014982b24e84b89133f6d3b34cc5d89665a3",
    "circuits/csla_mux_3_cx81_t44_td17.qasm": "2b1f00a3029c12f9f57db52be2472e1bd68a75fc9634693b92a9524c468a9604",
    "circuits/csla_mux_3_cx82_t39_td30.qasm": "eac4532845801a763dcd381594f5f6d163ff673defad54b6875406a5cb680a2b",
    "circuits/csla_mux_3_cx82_t44_td16.qasm": "83bcfe947842913c8a526264e8eab6abf07384837047517b149b0c1f315ebb06",
    "circuits/csla_mux_3_cx83_t39_td29.qasm": "d069c536eb36f7e4c736626b7c7fafeafe275f1491d01ba5f7e893c146e33814",
    "circuits/csla_mux_3_cx85_t39_td25.qasm": "edb69535cf5466cc89ab22b529a1f189ff8a4b2aa8992b0b898bbaf027038768",
    "circuits/csla_mux_3_cx85_t44_td15.qasm": "72e906b1e15b498f4b7809e1d4db29ff0113465311b8e569c4848f2dbd7ba045",
    "circuits/csla_mux_3_cx88_t44_td13.qasm": "835ded5184b958e8ad13ac3de4f60e2758dfa19ad1463be2814c45349f64c9fb",
    "circuits/csla_mux_3_cx89_t39_td20.qasm": "b88181d652f08653456d4494d255ec8dc7c86e84be3e620a7c185beea07348d5",
    "circuits/csla_mux_3_cx90_t39_td19.qasm": "522a2a49ff4e2cd162231a2af7d44f660cee342c3aeaf5a7ed0fa41aec143ae1",
    "circuits/csla_mux_3_cx92_t39_td15.qasm": "c4534005a3e781c64c712b3aee682f58a4c50ad68a492ba9374046c2f581ed4d",
    "circuits/csla_mux_3_cx93_t44_td12.qasm": "e3dc509df2505413f2d883ab29d3192dfbd2a9e2eb30c84930a2b559f6dc86cd",
    "circuits/csla_mux_3_cx96_t39_td14.qasm": "5ca9ca8575ac4d03c6d11a3fb24d8f71748ce4a5d5023fd157b5bff767a91522",
    "circuits/csla_mux_3_cx98_t39_td12.qasm": "db25f02ca4eff4ba1226490be0423aeac351f27dcd6498ed2b053ccfb6eb8a51",
    "circuits/gf2^4_mult_cx79_t63_td20.qasm": "b2a877dfe5b096b47b78792c10120d933e0d333875b2095ee85d850d70f03c11",
    "circuits/gf2^4_mult_cx80_t63_td15.qasm": "b4edfffa4f7dd742145713260e646ee96bfcefe7d4d1661b7b8b1b42eda6a580",
    "circuits/gf2^4_mult_cx81_t63_td14.qasm": "913289558e27fac2f0a3c41cda35c43a64e10c136b83dcd78f4bc04c4981c8d2",
    "circuits/gf2^5_mult_cx118_t91_td36.qasm": "4c3c1a4a097396adf56bf72462c89e6b761deb1a546f1370c9e6e2c7190030a2",
    "circuits/gf2^5_mult_cx119_t91_td29.qasm": "fc7a25a02ac2a3c5594000cbaf552fc21ba7c4a4b72259dbe2e63b0512bcbdf6",
    "circuits/gf2^5_mult_cx120_t91_td24.qasm": "475d93f56a89de112ea3b6d515512b0ab61157f18a4393a91120a23efbb2a0be",
    "circuits/gf2^5_mult_cx121_t91_td23.qasm": "006a3fe87629224e4ee93bf4978b5e0749820f38dbdac5006adb5ddf5f3c7f57",
    "circuits/gf2^5_mult_cx122_t91_td18.qasm": "2e41f11741a3df9b6173f1f565308863657918ad5597182c346afa331ae4a9a5",
    "circuits/mod5_4_cx10_t7_td4.qasm": "4333d7c5e267b1209c386d6c5ad58211b6b4c06c78d3f68b7e81b0376c5ce2d8",
    "circuits/mod5_4_cx11_t7_td3.qasm": "be9e0ee138a93b0b5dc9a38822b193a038695bd66da1e8c011cc0ad6e398c336",
    "circuits/mod_mult_55_cx28_t17_td11.qasm": "2adc0167a605bf10d321b8ef04c2c897ef8803cdac6bb72ebf3fbe6952a0af55",
    "circuits/mod_mult_55_cx29_t17_td10.qasm": "a817d9a18624156efffbd0b1d04b53f16ea21c23fabdef603eab1438a659c4a7",
    "circuits/mod_mult_55_cx30_t17_td9.qasm": "37e8ad5f4a8a8a83c579e3e972f5dc306e891e8edd4faf3d2a6ec092993d4382",
    "circuits/mod_mult_55_cx31_t17_td7.qasm": "c948805945bef77b2ff3657bfb56500c944c5d08c7fb6814350faddb221f21c9",
    "circuits/mod_mult_55_cx33_t17_td6.qasm": "58348a58df4d53517ffebe1613f4e31d13ae466a8566d7b2baf14862e0c06f12",
    "circuits/mod_red_21_cx58_t66_td38.qasm": "c24cb538b2c2673daf4d3804231d7a01d8ca0f3f0ddab505f0203efcd01efd92",
    "circuits/mod_red_21_cx61_t66_td35.qasm": "e8e11e587bdfa9db20a34bb931a655decbeae9e5dd8c093a458a9e06725fc7dd",
    "circuits/mod_red_21_cx63_t66_td33.qasm": "706a08051a83bdd3a6e5488ebf64aa6948b2eb773b5bc63c36ae7b61980daeb0",
    "circuits/mod_red_21_cx65_t66_td31.qasm": "c83c6218eb0f00154d9931e15789055814ef768d395372487c85d96ee664fc3a",
    "circuits/mod_red_21_cx66_t66_td30.qasm": "484b329e9e4b1a1c74112b280b9da0f7c6e6ad85b48f399a00959b79b512638f",
    "circuits/mod_red_21_cx67_t66_td29.qasm": "33360eb786863434d1ff7a0ea7b83fffc2963d45bb71817f76ed34b95d938d2b",
    "circuits/mod_red_21_cx68_t66_td28.qasm": "b0f89f437a6eb9c3c30c449fd95c7f3c73218ccada5ce88e30455b43f9866c4c",
    "circuits/mod_red_21_cx69_t66_td27.qasm": "56f5eefa470ba8707e3a5895d75e746093e511f5ec32bcbf94d6d470e1fddfd3",
    "circuits/mod_red_21_cx70_t66_td26.qasm": "51eea754b9bbaeb82f86abf6a9d802cd82bbf94fba89ea6dfb32e168cbbe6089",
    "circuits/mod_red_21_cx71_t66_td25.qasm": "1068821b16bb9ea3d7d5a0a08bb58e2b9672ed017e97428818f57b84503335a0",
    "circuits/mod_red_21_cx72_t66_td24.qasm": "60af5b78ff7f85c293592f92ffa4a143b3ab8443892f42b8df9d2649ac98eabb",
    "circuits/mod_red_21_cx73_t66_td23.qasm": "89eb3a128d72836ba076024786cdbeeb24a7ddb41dc227ace69d8cfcea1c04b8",
    "circuits/mod_red_21_cx74_t66_td22.qasm": "8670cbe40db8fc6eb6a4c42732e874ff948da795a7b13f9df361394646346d52",
    "circuits/rc_adder_6_cx61_t47_td26.qasm": "df4904158e921a2660eb6518b7182f8a333a87db327322fb57849ff986e29424",
    "circuits/rc_adder_6_cx63_t47_td22.qasm": "57a097620034b99085e9fab76c31458009b32ddeb73b982c4934814bb378b742",
    "circuits/rc_adder_6_cx66_t47_td20.qasm": "c76c14317b118a11f964b2acc56c5c80487b48853c8c756f6d328f4b509a09da",
    "circuits/rc_adder_6_cx67_t47_td19.qasm": "4f374b27707adabeb45f0f451fd8cd74aa14993529c6ccdcfa2caa9830f1d12f",
    "circuits/rc_adder_6_cx68_t47_td17.qasm": "001d02901523b920585aacceafd789502d6934b798d5ac5e16b358ae1e22e73e",
    "circuits/tof_10_cx54_t71_td38.qasm": "9e7da148631c036efa9956c3a6af24127106117856d80840a736986a442a913d",
    "circuits/tof_10_cx55_t71_td36.qasm": "cfd4284566ef760be30f27a2f2358fb5fe6479de161e604dfc472be993a30688",
    "circuits/tof_10_cx56_t71_td34.qasm": "3b4271e3784bfb2d50320be8dd17aed5159339295d9d9d0207497b50d209d6ca",
    "circuits/tof_10_cx57_t71_td33.qasm": "46d5d1677132e67f9c1a53df63a76fe19ac3c8cb0738ea7c9dd12486ee842692",
    "circuits/tof_10_cx58_t71_td32.qasm": "99ff009c47bbd705a1ec1ce51464d11f6fd8db047349b64914af6f05fb35ef15",
    "circuits/tof_10_cx59_t71_td31.qasm": "86639afd32c030db45ecf12ffb9e8b9879447587213a27839e6768ce9ab25012",
    "circuits/tof_10_cx60_t71_td30.qasm": "6bda0a295eb6948d8c8834344a53e2d480b98460f0f0240f871b1d9d8b4d7cec",
    "circuits/tof_10_cx61_t71_td29.qasm": "b001923d074dcaad7aa44ebebc1419dc8b4cea4fa3265cf779ac44f038e7405a",
    "circuits/tof_10_cx62_t71_td28.qasm": "ebbc2d3dc7396fbc7531b26ee65d2533bfd937b34fc55e051e10bf945c2b4025",
    "circuits/tof_10_cx63_t71_td27.qasm": "beb0a6a07b94aa5b49c51a4b2df0f1f735fc6c4122254c35e31aa3530f69dde3",
    "circuits/tof_10_cx64_t71_td26.qasm": "7d97275972282cea123960534931ec1be036f0125fa82ec437e94a123ab3c463",
    "circuits/tof_10_cx65_t71_td25.qasm": "c006907767aa936731d8d537ec7ed81a1f13ebc1370f6b8bd1cc35b119c416ea",
    "circuits/tof_10_cx66_t71_td24.qasm": "9f9d8c1d6b3ef836446958538b6e4bda176e25c05f5f856fb4279f2929f14172",
    "circuits/tof_10_cx67_t71_td23.qasm": "3b776cd17fe075e630495f3bfeeb3540d66838571a79758dafd51fe7cae1f4ba",
    "circuits/tof_10_cx68_t71_td22.qasm": "52e81ad022a1578b43a5552c22371524c583b529247151a24a822ada06fcbe45",
    "circuits/tof_10_cx69_t71_td21.qasm": "8f63019a55535267552d96e3e60482704d08ea32a368225d79db12aa115e2a6c",
    "circuits/tof_10_cx70_t71_td20.qasm": "d2fd33b4093a896f8c7201d24ee77f602e695b6c58f6e6442d88ff0d7c751952",
    "circuits/tof_3_cx12_t15_td10.qasm": "0eb609ff095b1f524a71b64e4e59fd319ca6b997d446cd9f41e459e30ea90220",
    "circuits/tof_3_cx13_t15_td8.qasm": "44ff49da20fa4cb234b60a5ca97ecb04aac27dcbbb5c8b93e3ad452a000edeb1",
    "circuits/tof_3_cx14_t15_td6.qasm": "7f1c04bceecacb797b8aa9010337347feec7de5c59d75780495639a663d1c674",
    "circuits/tof_4_cx18_t23_td14.qasm": "3a977a61c788fb67670f2ebe9b5e5a2efbb174b64e80b310874adc27411a4d09",
    "circuits/tof_4_cx19_t23_td12.qasm": "d4f75922fc72f704e2d4a43de930f991dc5613eadc0f85311cefaf330dccc19e",
    "circuits/tof_4_cx20_t23_td10.qasm": "4c2a2c9f3cad1a5de396edcc5f4f82c2bc64e2fac7d6a629c40b3d5e970dc682",
    "circuits/tof_4_cx21_t23_td9.qasm": "b70966b7d2c355ab0006f897a670ed4a6c30fe0feda70e32cc21379060e32156",
    "circuits/tof_4_cx22_t23_td8.qasm": "cabc690ca99fbe2e7dd8f108f3251eda1a828981622ae4c5bf63dc42de000caa",
    "circuits/tof_5_cx24_t31_td18.qasm": "4b491b0c0b0316b26d1be8fc25936a2ca58e6cf8d8471b0db64d7738d4c64055",
    "circuits/tof_5_cx25_t31_td16.qasm": "bc80058200e6a930595261fd05ce1338db2962f793127d60920a7fd4dfd2d475",
    "circuits/tof_5_cx26_t31_td14.qasm": "886a3866e5da3a77fa941bd1dc43eb788c123ddbcfe7b89138311994f922ffec",
    "circuits/tof_5_cx27_t31_td13.qasm": "7c9fc7a3f523c450c8193d7dffab9469283ffc34d486e5c2b722a7fcd0f5d000",
    "circuits/tof_5_cx28_t31_td12.qasm": "cc9022dd38e2499e2631eda915c962c09ba4017cc889da544246245f7f65f3af",
    "circuits/tof_5_cx29_t31_td11.qasm": "a4fc07f729adde57f017a5217f427448cc09804e7ef65fc927bc54297a6468e5",
    "circuits/tof_5_cx30_t31_td10.qasm": "f625e3121be94a39bcdd64d443c730aff52876e8aeee62a54836b2be8459c725",
    "circuits/vbe_adder_3_cx28_t24_td14.qasm": "1cc79e1c9754258df8f7c030c31a150e21ca19b2a1329ca3f9c43f84c27271fb",
    "circuits/vbe_adder_3_cx29_t23_td15.qasm": "d39f5b7eb22502f161683160061d75f88a6955762203e97ece89370725bd2cf4",
    "circuits/vbe_adder_3_cx30_t23_td14.qasm": "f08aa08fedfb7dd2aabae32824f70a1a151834e942db57a9b54f613649119b4a",
    "circuits/vbe_adder_3_cx30_t24_td13.qasm": "a0d1835c5447c581b1674286b9e9c665ce55c09a02e24ac25732ae601378be2e",
    "circuits/vbe_adder_3_cx31_t23_td11.qasm": "f3db36aad0b413249274750774eed4594648c01121b9fafd3a45256339937c72",
    "circuits/vbe_adder_3_cx31_t24_td10.qasm": "c002d6c69d86ed5db02da20d8aecb537e516f9dd851bdc0da178e16af67c774b",
    "circuits/vbe_adder_3_cx33_t23_td9.qasm": "dbac1b351b13fe969bfb7093bd10ea09a5a1db59dfd6ee550c4a5d6bcb582758",
    "circuits/vbe_adder_3_cx34_t23_td8.qasm": "b1d6690c6f164977f0f2cf53322fd3420c9c33ff9b297967b3c4a581bdc1116c",
    "data/BASELINES.json": "b098070353d4cd15c25ce56ff6ac91f009e1f63cbbca6e51f7c287464475035f",
    "data/CIRCUIT_SUMMARY.json": "4f9f73233458d127806f67bbf31cec28a56cc8d906e6dc6fc3bab88cc8fa4f14",
    "data/LOWER_BOUNDS_MASTER.json": "2d69e1b715bed983fc4b3cb639672f0d375d838435d1c5b542948d5422aded37",
    "data/theorem4_bounds.json": "5fe6142d90ff5b121af19857ec84d7a7b8a90c8a1d6bbc5806166d27544c7366",
    "data/theorem5_tdepth.json": "8b059c406558783815ad26a2170cbe9c4f8e389ae0686c3dc331898a20ce7f9e",
    "figures/fig1_tradeoff_frontiers.png": "6dfba46d6b2762ccca02c4e1aa5abaac228697cb81d932e701bf6463c085788a",
    "figures/fig1_tradeoff_frontiers.svg": "632909b78b6edd32e8a9227d5454283335519f47acd21a84c8185edb14a8e835",
    "figures/fig2_suite_comparison.png": "fa9cfb8fa7f6229bc5b0f6eecc26e6c99fae793b6c09efd6c8bd2a741ef17b80",
    "figures/fig2_suite_comparison.svg": "e96bc24eb5ae1f5dfa88a4709e12a9cd0745fee6640edab2043adc02c679c2ec",
    "figures/fig3_certified_lower_bounds.png": "4850020460e26690c3549cd2177f7df33514cd61d059e26f86e928b799ff7a9f",
    "figures/fig3_certified_lower_bounds.svg": "433e175e3ea7b5b485035dfc903887a8523f38df9902870cdea8d1e51ddaef2a",
    "paper/LOWER_BOUNDS.md": "4836e9a510ea0282e69e5a78d9389706bf0a2febe8b857d0907de95907bd6b24",
    "paper/MANUSCRIPT.md": "a18d02975de45cfee0e691e8e83661f1d44a44193d619216f3bddf29d85a8a05",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_0of5.jsonl": "5db6f72237b65fb8690f1b0e194b180b46c0da5096c5c13ef690ebc7264da06e",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_1of5.jsonl": "1b8b663f6ac4dfc74525da87ddf7e03ac465691e8b1a4c1fb68f4b61665d9bdb",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_2of5.jsonl": "8a833611c81f8f8107d8beb07876b3a852dfc5732e24edbec4829cc16ff21a2b",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_3of5.jsonl": "ee283b33032f2fbeca579403c2f48d4e96863d146575eee72c02ea9186131e8e",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_4of5.jsonl": "34c90d15cf02fcad5766f65204cc7febe20b9575b37dc2d6a75101276a774c31",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_0of5.jsonl": "1f271a196dc6bfd281b64052e14601be13854906f0b016b44eadea554e98c97f",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_1of5.jsonl": "5976e2a8cd76beac0cc4c2693c58f1744c0ad6059ea89a306c43e805c2b60c66",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_2of5.jsonl": "6f88787fcc323dd67e393f44171d997b7641235d31cb9c95e2f53b9697df950a",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_3of5.jsonl": "e2d9857f4215f2d9d862a651c3a32b36eb9f33bcf09b5d5f3d136267f3dc03a2",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_4of5.jsonl": "a4fe74dd4f5c56000939cc0872593da0f8a6027ecc2267f8275193510dfab91d",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_0of5.jsonl": "30d6bf79092924f4f73721fe8bb114b0e3427a9fe53d3dd454cea1cce455fbd3",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_1of5.jsonl": "e9f967f078b4ffdb52fe9106d83e8a7052548b96be2ee31f1da727bced5d4271",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_2of5.jsonl": "cfb91236e87839b21489792311133fb098cb4de079d47ca4160827238ff0f5cf",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_3of5.jsonl": "c355e8d65692acc16feae0dabf9fac8ff98dc0ff68c7d83248ec43cbce2f194f",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_4of5.jsonl": "a407082f6e9cf71cda20f43b36abf496ed23d2da420dc045e95a7bbe42b3d9dc",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_0of5.jsonl": "fcc95eb8e3912747af71f4d567401c98307ad6a4f109488e8be54a6bc359e9f7",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_1of5.jsonl": "51d3d9e1b39567407e55019af9896067850580412793f15ba3f3c0e8e36b325d",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_2of5.jsonl": "dd2db5e6841c548a0ea335f076813b13bef3357d946b15589cbec5fbed43fc63",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_3of5.jsonl": "5e849ab712077240de474a42877d127f1bde5b172ff09647a84e890cb7a5c0da",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_4of5.jsonl": "3fb081f7c8df9cc63b9c4189b1d3acd8eb3ba391eb8f325673b36aad60b9dffb",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_0of5.jsonl": "4aefb6850771b3c376cd64334e9470d3f764de6560400aecba6fa9ff8fe93aa4",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_1of5.jsonl": "6de9fac19da2074624795b80a5d70938fad62d8440d477ef117fcef94a5feb9c",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_2of5.jsonl": "d967852bda2c531e164902fa6db32b4ed70f55b93bb3cd1c0324b12ce015c672",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_3of5.jsonl": "6b11c912dd7af26b2d99dfb221cbd712d727d76cd79addf4ea56368d9fca2f5a",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_4of5.jsonl": "36bc4e37d3010dc5bd037fbc63f676957a890dee2521b7ce0a6dd2ed26199387",
    "proofs/chain_receipts/tof_3_cx11_anytd_0of5.jsonl": "306e189f00e742ece4725a886b0fb0d4f09be4c77eb91e69560d70c1d2589422",
    "proofs/chain_receipts/tof_3_cx11_anytd_1of5.jsonl": "fa2d0977228cb65ae83ef133f4c55214752fc3b424ae38f53d1e7e674e9ff5a9",
    "proofs/chain_receipts/tof_3_cx11_anytd_2of5.jsonl": "f9298ddbc492cf29651db4b7f883edbfa1e75ea17c9ddab764d7392e59c088d0",
    "proofs/chain_receipts/tof_3_cx11_anytd_3of5.jsonl": "08f29ef7b0f241057fa9df122f40df942df47fa56c228ce762ab444c7ea4719f",
    "proofs/chain_receipts/tof_3_cx11_anytd_4of5.jsonl": "f2e11e29750317095907909a40f80e97ba341f663947193e231a6cc2194193be",
    "proofs/chain_receipts/tof_3_cx12_td9_0of5.jsonl": "e0c97203ac2072bce7a4bfa6153b786c4a75aba15771aad3c9a6d1b279d1ea49",
    "proofs/chain_receipts/tof_3_cx12_td9_1of5.jsonl": "78517771a818659cc70528d21ed8b8c6ebb384ca60c0c74f78a23e68cd3ea0c8",
    "proofs/chain_receipts/tof_3_cx12_td9_2of5.jsonl": "9f7f3b3fd65fb4f64a62ba81803ca9feabbf01b13399eb795f4e2241b7c415ba",
    "proofs/chain_receipts/tof_3_cx12_td9_3of5.jsonl": "a6c1cac2413a899f38147e395969fd87132608ab58fa4d1572c43f832d6dd539",
    "proofs/chain_receipts/tof_3_cx12_td9_4of5.jsonl": "326af7d8d13a9f53ff67f056398412747697102ed510e6cb84ec772da6e49496",
    "proofs/chain_receipts/tof_3_cx13_td7_0of5.jsonl": "af99763cf04b687c3f9597904aa339fe3e386be1eb84524491a08eac8dd3136c",
    "proofs/chain_receipts/tof_3_cx13_td7_1of5.jsonl": "95a294f22fefcc535d0c7e81b62defc539b985194ee2ad6f79a5a96980d92f50",
    "proofs/chain_receipts/tof_3_cx13_td7_2of5.jsonl": "ff46acf9d48c25186dffd17488db90042f4f0625e3cd34dfd431c0737a0c6686",
    "proofs/chain_receipts/tof_3_cx13_td7_3of5.jsonl": "c576662bef26e6dc4c275b2d98396932ce1ac5fd30af5c4ad3e65fa89700217d",
    "proofs/chain_receipts/tof_3_cx13_td7_4of5.jsonl": "57ff9e06a6a1e325926c46dcd6405cfce96f39ef86d025ab4e8e9bef4c4bf4e3",
    "proofs/chainfloor.py": "cb18bfcfac340c5e29a25f3cd93b0cc1eea22e584822583f5bbc2b76573f8cda",
    "proofs/cnf/A_closed_w3_cx3_td4.cnf.gz": "02d82978b6e7571b2b3ae5bfcd09c47d545484ae48c56e484f679f668ad73fde",
    "proofs/cnf/A_closed_w3_cx3_td4.lrat.gz": "a712102e9fdf0dda58eb0d686479e2487baa1d79e4665012c2580d5f616cdbe6",
    "proofs/cnf/A_closed_w3_cx4_td2.cnf.gz": "4bb7c0335a5be030088bcabf4b494669b4b0c7d654dafcfcf1c55c975af29de9",
    "proofs/cnf/A_closed_w3_cx4_td2.lrat.gz": "638a2f24dab76b111a79ee5f1e810f39b197e9d5ec32ad60efde5f79cae32dbd",
    "proofs/cnf/A_closed_w3_cx4_td3.cnf.gz": "25f690250dfa51c639a74fa18025037ec05e35dc413ceee9ac31e1de77c8b847",
    "proofs/cnf/A_closed_w3_cx4_td3.lrat.gz": "8069058157942d0dc62a2c0c2c71f76fa7d2e512eb52994787eeda06c144e217",
    "proofs/cnf/A_closed_w4_cx3_td4.cnf.gz": "0479358d83118ee41bd4c43cce87f233fb83ab98e75ab7cd552e6b3370609949",
    "proofs/cnf/A_closed_w4_cx3_td4.lrat.gz": "aa7962f1cb16813df206ce1ddd71976e50ea582d4480971508322e830285e2dc",
    "proofs/cnf/A_closed_w4_cx4_td2.cnf.gz": "eced926b01203536ff962c967bebdce54ff32fe0772e62f1751f19be8ab056ad",
    "proofs/cnf/A_closed_w4_cx4_td2.lrat.gz": "1365c204ed437922c5078bfeb2312cd3106cd96a7f4513100baf094af2bfd074",
    "proofs/cnf/A_closed_w4_cx4_td3.cnf.gz": "418c2087c1e822d47564b6fae173fd9f26e40c2725809fa73cced0c302b17da7",
    "proofs/cnf/A_closed_w4_cx4_td3.lrat.gz": "f196f997006a37a44a08285b160182fe78ab36fcd5ae7b30a98c8d86a150bc71",
    "proofs/cnf/A_exact_w3_cx5_td4.cnf.gz": "f739aaa77bc61c5b08a55633eeccf30371e0b9b1f4c6c8ef9482f6f95c8fdbae",
    "proofs/cnf/A_exact_w3_cx5_td4.lrat.gz": "00df68a506a21bff5e6ae9389188b8799eb482416feaddd0124282cb461ab957",
    "proofs/cnf/A_exact_w3_cx5_td5.cnf.gz": "ae159e44821b51773ff1b26524dc1e1869c27cd8794f339f56b672e6680d14dc",
    "proofs/cnf/A_exact_w3_cx5_td5.lrat.gz": "a8d2ef7ca39a87f905521c92ec7627a35be6bca8a74d9d0186a160a12e7ed9f0",
    "proofs/cnf/A_exact_w3_cx5_td6.cnf.gz": "356e995c0bf5ce31bf8381ebbd55b2d824b39c38a943d827b9b3f7b580ead154",
    "proofs/cnf/A_exact_w3_cx5_td6.lrat.gz": "f7549d099d2a7262c61d02a9b955f662f534093db435e2b667e2797cfb470013",
    "proofs/cnf/A_exact_w3_cx5_td7.cnf.gz": "08c7d5a2d6df217d85d5fd804a4fbad00ce41da8c0497d1d5c007f1b70281a42",
    "proofs/cnf/A_exact_w3_cx5_td7.lrat.gz": "f7549d099d2a7262c61d02a9b955f662f534093db435e2b667e2797cfb470013",
    "proofs/cnf/A_exact_w3_cx6_td3.cnf.gz": "bbbf432f5508165ff1000fbbcc682819448fa3df3bdb6ed54c278d7cf2ac68d5",
    "proofs/cnf/A_exact_w3_cx6_td3.lrat.gz": "186d13b53c9814c0f0ba2707988d8ce388e4c4da5d6b4c800e36a07dcf87327e",
    "proofs/cnf/A_exact_w4_cx5_td4.cnf.gz": "1001099c2084e520618d7f2ec00371e67f7216106a8d3e30c714997bee12ac88",
    "proofs/cnf/A_exact_w4_cx5_td4.lrat.gz": "363b885104cd1ccfe290e986bb9f174c5f8350e3623d86515eb509196c48a279",
    "proofs/cnf/A_exact_w4_cx5_td5.cnf.gz": "d61a9bc1c9a486476b53bac5eff266ee47d75a30f3f53ec92182b00ff2d1d5bb",
    "proofs/cnf/A_exact_w4_cx5_td5.lrat.gz": "291fe90413de281ebf2875e210657cac4d238f449f10e6f3624b5b99e056c04f",
    "proofs/cnf/A_exact_w4_cx5_td6.cnf.gz": "530e17d6c0640784ae377682fde6ebf88bd143c6e6085f55c72e2f721030bed2",
    "proofs/cnf/A_exact_w4_cx5_td6.lrat.gz": "8f48a1429c0a97796e9677d2e347b3ddf6d949d85bed67089bda7fac1dec5614",
    "proofs/cnf/A_exact_w4_cx5_td7.cnf.gz": "b640ee0e161c19137a6eb081f17ae6bf772cc996ab049f6a464a6282a987597c",
    "proofs/cnf/A_exact_w4_cx5_td7.lrat.gz": "8f48a1429c0a97796e9677d2e347b3ddf6d949d85bed67089bda7fac1dec5614",
    "proofs/cnf/A_exact_w4_cx6_td3.cnf.gz": "c7f12ea0326d91ca0353a11647c5a5ff0eb7e042cab8f9275a871dccf8c28bf2",
    "proofs/cnf/A_exact_w4_cx6_td3.lrat.gz": "72718f816cf6335cf182c097e5ad699006d1bcdfc98d550db431b7c394fb8565",
    "proofs/cnf/A_shear_w3_cx2_td4.cnf.gz": "463697107be1f4ba63cdc485a7fd86796f2dd51d25e6ce95190bc58bc091946e",
    "proofs/cnf/A_shear_w3_cx2_td4.lrat.gz": "a21e0c6ffb6bc475d2b45df9de71c2b15089173c2b8fdddf3b789922d9165c46",
    "proofs/cnf/A_shear_w3_cx3_td2.cnf.gz": "6bc99a8813f34bf1c753b41b35b9d612ef6e50c159067d579c9d61145912cf79",
    "proofs/cnf/A_shear_w3_cx3_td2.lrat.gz": "6ac56b7a0a1fddba9f35698504a9a98fcead79b716ca4664c8f599a988451a8a",
    "proofs/cnf/A_shear_w3_cx3_td3.cnf.gz": "15e2d0f29c04b8b8c311046fa00e2d87350ddfa87e5fb041cf758959f067355d",
    "proofs/cnf/A_shear_w3_cx3_td3.lrat.gz": "8024216a2241a4e34990a983fe85ea1874b2802ed6bc1b742af8dab3eee3d52b",
    "proofs/cnf/A_shear_w4_cx2_td4.cnf.gz": "c1c6761abc5728a5915661c01c9ff89d6840bbe2d7a9206af0630e2b32115f81",
    "proofs/cnf/A_shear_w4_cx2_td4.lrat.gz": "40bd1327a5a7cef1137370d46b116e9aca5b6162194f2a2377d9df6f16566dce",
    "proofs/cnf/A_shear_w4_cx3_td2.cnf.gz": "aabce45edefafa5b852a8bd7f259c9528c9e08265fd3a72363d56462ef0f0c1b",
    "proofs/cnf/A_shear_w4_cx3_td2.lrat.gz": "939103d742c23d586020472b109a54ab9581ea041e41ba44c77d45784fa57bdf",
    "proofs/cnf/A_shear_w4_cx3_td3.cnf.gz": "9875b82602094a9286dd7f0d96711ac4635ccc54e75fc0bdfe642791383c8d03",
    "proofs/cnf/A_shear_w4_cx3_td3.lrat.gz": "eee143c82cede1b7584bdc3988bc1647be357de9d2ceb2caa62bb2ddddaae1ab",
    "proofs/cnf/M_mm55_tail_cx8_td3.cnf.gz": "caf563f59d98a0d1ad66dd5ba86d9e5c31ad90a06d8f377f2eff0cc67df265fc",
    "proofs/cnf/M_mm55_tail_cx9_td2.cnf.gz": "b82d7c6da042e2562d2b85990e81999861e7660d7f52184166704d76855bb7db",
    "proofs/cnf/T1_ccz_cx12_td1.cnf.gz": "1df6fa4580d4b967c21f40ebdec4b97448a2466d0bad2fb66f8710bd1f646fd6",
    "proofs/cnf/T1_ccz_cx12_td1.lrat.gz": "bb9acc636943e5ece524f9643c512e1d3bf1e3c65f675a727713100ce17bd9f7",
    "proofs/cnf/T1_ccz_cx12_td2.cnf.gz": "43b936ff70b648f65e9a772a14b42fb86f8fdecf88a629f143710ae54aa47b85",
    "proofs/cnf/T1_ccz_cx5_td4.cnf.gz": "2d5e91c08460d5898191970995989a71696211b1052d29a93c34108274019040",
    "proofs/cnf/T1_ccz_cx5_td4.lrat.gz": "575b5a8a41855499d01cbe46159f3bbb5843e4ce886524dc923df347c98f2dc7",
    "proofs/cnf/T1_ccz_cx5_td5.cnf.gz": "b20629b69090e9f9c95cb4fbd80142cbfb3d9f51038dbce05a9f455535545dc8",
    "proofs/cnf/T1_ccz_cx5_td5.lrat.gz": "9b891486257d1ca6088fe4831a3ce178fa2c8016058dd2d7ba17bfb0f6fbff3e",
    "proofs/cnf/T1_ccz_cx5_td6.cnf.gz": "6eb00f192388dcb922c127026545a0e26e3af86cb8bc5b654e580ee8b4ad8356",
    "proofs/cnf/T1_ccz_cx5_td6.lrat.gz": "3e93746544b63aeafeec055a87e6834f2def16ec8bca00ae8db413f2b939c27c",
    "proofs/cnf/T1_ccz_cx5_td7.cnf.gz": "d5332d1ebb5deb64e4639bc4c45c40551ebb3489aeb472f3e9cbce273f714b51",
    "proofs/cnf/T1_ccz_cx5_td7.lrat.gz": "3e93746544b63aeafeec055a87e6834f2def16ec8bca00ae8db413f2b939c27c",
    "proofs/cnf/T1_ccz_cx6_td3.cnf.gz": "8f776f89a65fbb42d67948a82a2aa75ec93c2cd81f0c35a6aa35d90db7c63787",
    "proofs/cnf/T1_ccz_cx6_td3.lrat.gz": "65de4ac8d200501453507ab54e8138b6209934fce1945e96ec9fdb3fab9190fa",
    "proofs/cnf/T1_rtof_cx12_td1.cnf.gz": "1c28533c954e0b4e1efb7904de6660f68baa34624fa39ea569c8b68a399e4956",
    "proofs/cnf/T1_rtof_cx12_td1.lrat.gz": "dff3c54b70f3390c27e3e22bc3d3dca553d33535ae2eff0ae43c301eac6e0ee4",
    "proofs/cnf/T1_rtof_cx2_td4.cnf.gz": "de2e4dbdd52bfc448e0a1e913be90a2746850e42ea4d9759025218b75f777989",
    "proofs/cnf/T1_rtof_cx2_td4.lrat.gz": "9ac23d1f396240ebbbfeaa44763e3ffabbeaff9ea1c7bd0c0341c1a3ac11d8c5",
    "proofs/cnf/T1_rtof_cx3_td2.cnf.gz": "9e89e4ccdd76f0aca431f629c2d9643485c7bc950579ca7f06562ee83bc65c53",
    "proofs/cnf/T1_rtof_cx3_td2.lrat.gz": "37becde7aa0b63c96ddaab4ac8bcc708fcfee052dacada66d29691300585d45f",
    "proofs/cnf/T1_rtof_cx3_td3.cnf.gz": "8795992a9eaf4b840142d292673ffda57b6c447271ef8dcecc4d06a8e9ca1b23",
    "proofs/cnf/T1_rtof_cx3_td3.lrat.gz": "e74e487c05186ba4014c5a520b2aa1fc574f4a46ee2d57ebabacfc879cf23908",
    "proofs/cnf/T2_mod5_4_cx10_td3.cnf.gz": "cea39acf23fafb354054f5994d949a7cb2e2e81dd7cd2775791ea132fff03096",
    "proofs/cnf/T2_mod5_4_cx9_td7.cnf.gz": "e51fe0cf8045f7eda97f453ff30231adabf351fbd5fa8f657b182a494390ce41",
    "proofs/cnf/T3_mm55_shifted6_cx11_td1.cnf.gz": "debe0eae9bb9c466b4685499665bf8ed33e88b8d3d46f2cab2dd3a0124971a48",
    "proofs/cnf/T3_mm55_shifted6_cx11_td1.lrat.gz": "49f3070c674997008a1db3744cb0805f65abc456be06a23ff27d0fc189e95ee5",
    "proofs/cnf/T3_mm55_shifted6_cx7_td3.cnf.gz": "791de85274356474e8a0a06166ffde6e7f56d70ad9875bee90ba7b1debf4620e",
    "proofs/cnf/T3_mm55_shifted6_cx7_td3.lrat.gz": "b5d5fce24caf470210b6a736526e504b9b58953c500b31b91cbdbc9ab0ccc7ae",
    "proofs/cnf/T3_mm55_shifted6_cx7_td4.cnf.gz": "94bffdeeeb961c6f3d8b54d3bb791ccf77a8a0297bd0e200db3610f59e1a22f9",
    "proofs/cnf/T3_mm55_shifted6_cx7_td4.lrat.gz": "3c62139cb5728d8bfbdcf19bef31fe0144c1d9844f9010a1a1104e8f7f88c9c3",
    "proofs/cnf/T3_mm55_shifted6_cx7_td5.cnf.gz": "2b75c4d22700e870303792ec61c6ecbb0ef8711b1f38919ae13dea626d94b03f",
    "proofs/cnf/T3_mm55_shifted6_cx7_td5.lrat.gz": "c4220626b578a4c6c1ae810e58cc2c007ae6134e68203da33cd57d6e8abd8109",
    "proofs/cnf/T3_mm55_shifted6_cx7_td6.cnf.gz": "9f63f0bc74552dfee8c50edd7ec0455676a1367623adee3cd77e46f88d7c2465",
    "proofs/cnf/T3_mm55_shifted6_cx7_td6.lrat.gz": "6654ac53b00870d3fb2b258820af6e927754d15420a11e72f38811b699bae73b",
    "proofs/cnf/T3_mm55_shifted6_cx9_td2.cnf.gz": "86ec96c9d6f400c06ab0fcdc96bde7fc3321868327876475189ca07ab9903055",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx11_td1.cnf.gz": "b2ee6f3395747ad0337c05383ebafffa985a449b34b5ede92e01e2e180b3412d",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx11_td1.lrat.gz": "01bc3c1ea556432e7e9f4422edc7737435f878c6b323094e595bbf323d30e59c",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td4.cnf.gz": "9eb55b38d48f08c8e10cd1a2735a65eccb2d120a91ad9e583adc025978e3a349",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td4.lrat.gz": "629e538326522419e1d695914ee12e45bd05545267916e2a1435b22ea1f4e374",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td5.cnf.gz": "f09d154cc820ea6ee7c691d2a780afdb6dd8615a9b5ffa44804c3380ea2eb78a",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td5.lrat.gz": "efb53bc89a342887a3fd4ad93f43a692e1463de810746abb3ec30380096e3b90",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td6.cnf.gz": "071f9ec8f1794f20230463300b965823d95b5f192e29d618db96f06470c82571",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td6.lrat.gz": "865af570b5f4723e2c8dd88c8a88aa4c7387494b40a11e2be1a1ac230a5a0c17",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td7.cnf.gz": "607471b5f46d700b94bc1ff755c10c6f53ce3a0ac12c2faf5f08e59f954a2618",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td7.lrat.gz": "c30452728872a9870e346dc7c1528e8a0e9f8699f1dd6ab3c41d32d60e332838",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx8_td3.cnf.gz": "b3af8d9be047898f95cb0ec66c917e0e7fb293ff5775d0b032f112ca6c44c2f3",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx9_td2.cnf.gz": "efc31140b89428a35e0c6e61abd6c163a3e67d30545e05071c30baa6553d50cc",
    "proofs/cnf/V_vbe_arm_cx4_td4.cnf.gz": "f2cfd9c4aa39b9fee51713ce1803a6308430f13629c379e87e4a393de07e36b7",
    "proofs/cnf/V_vbe_arm_cx4_td4.lrat.gz": "4672f2d66be9e1580cf1cf2c67eeb8302335e19bf2e9014409463acd50ab31f8",
    "proofs/cnf/V_vbe_arm_cx5_td3.cnf.gz": "a3177b20879193c63092e171d47a1d1e43738e69012f1717147416c087eb799d",
    "proofs/cnf/V_vbe_arm_cx5_td3.lrat.gz": "b56dc17c7f52d003662178df970e48c7fbd688be496f6cbea13c299911bf52e7",
    "proofs/cnf/V_vbe_center7T_cx8_td7.cnf.gz": "7df5d88e2ec26f3a9575cd06d308cace6c83c014ba04c753171c8853d8d12c28",
    "proofs/cnf/V_vbe_center8T_cx7_td8.cnf.gz": "8205ee3f444d28465d7537a687adcbd80471c6e320f0b92b644c934acc0c8664",
    "proofs/cnf/V_vbe_revarm_cx4_td4.cnf.gz": "361bf7e650d3ca6ca098f51d0ca47dc29a6c13e0085eb2c64e80ebc2d4fbd4f0",
    "proofs/cnf/V_vbe_revarm_cx4_td4.lrat.gz": "db8dbbbb37088ccb7b7eac66c9f96fb2df850996018b9bf6595bb850908b1f48",
    "proofs/full.py": "a82217bfbf0668e323b59f14dc1e452ea1bab160435f61d6aee013073f1148ab",
    "proofs/mm55_tail.py": "5e525354aa3355f112aff8890e212728a14f831ec0a27d17031917493f4cf73e",
    "proofs/mod5.py": "469121b21554f81bf6561568b18e9dafa76ca29ac26ee5d4fc0c45c4e04a3be3",
    "proofs/receipts/A_closed_w3_cx3_td4.json": "6752f8eb293af25c8d2612de4e4754e26e5402048edf53626bd24ef93a731926",
    "proofs/receipts/A_closed_w3_cx4_td2.json": "5927ea6780bcce964344d8b6de8239138edcf0dddd88c06037c47ba464c81f54",
    "proofs/receipts/A_closed_w3_cx4_td3.json": "bbca12bb184947e438cfe7627a825538e981451b01d4c3468f847cb0a7314144",
    "proofs/receipts/A_closed_w4_cx3_td4.json": "c3a5d3d0aa6dab40f24cc05b5e0a1e395f81a0fc2ef296ab2ba992b8051e8946",
    "proofs/receipts/A_closed_w4_cx4_td2.json": "d243a1324869df4b3469717bcfc1a7915534ac1667f6df24a9fd00adf2d09903",
    "proofs/receipts/A_closed_w4_cx4_td3.json": "83945cad0c0655df954b062e0be4b879c87037c5074b6e85dc87b019e85af13c",
    "proofs/receipts/A_exact_w3_cx5_td4.json": "6ebf0ce388945b094c462d5d51944bb6913c8bde662a9da847e5665d3ad8be35",
    "proofs/receipts/A_exact_w3_cx5_td5.json": "08b45e8e32606c8166a03c2ff6f68332ba705ec1407927442b777197f3d4a0c1",
    "proofs/receipts/A_exact_w3_cx5_td6.json": "194c0bbd15df352f4e6210f4470a3ab1b9976ac659879316c0e61e0c45f6095b",
    "proofs/receipts/A_exact_w3_cx5_td7.json": "a981ac69eb0fe8f13e79c448d5f2fb9ef03f38a3be03a761cebf27a566eaeae0",
    "proofs/receipts/A_exact_w3_cx6_td3.json": "6597cc08452249dc1b51f87b73c111cf93da4b9a49022eeff1e31bd17e969d42",
    "proofs/receipts/A_exact_w4_cx5_td4.json": "343c64c3d1ced66b8d634db12a5f962708ddbfe02d5ba1855b86fee613027db1",
    "proofs/receipts/A_exact_w4_cx5_td5.json": "43de5647986d34c06987a0315738ecf50c6bf2b540d3565ec833d5b3a44bcd75",
    "proofs/receipts/A_exact_w4_cx5_td6.json": "a2abf99ab59d1115e66cab35d37ccd3c13e1d0349b63e3188246c3eef8d1796e",
    "proofs/receipts/A_exact_w4_cx5_td7.json": "bdb7ebe916e8406b6ea4bae94834398bf5b7999934261f50e834ad95a6d1479b",
    "proofs/receipts/A_exact_w4_cx6_td3.json": "4a725eac27b879e68c72052c71e216642e0a4539506441ddfa2abf07def0bb1e",
    "proofs/receipts/A_shear_w3_cx2_td4.json": "3e1eebf28625ef5c7c3b33ebc51bc88757e710688f9149324aa5e8e890e9fefb",
    "proofs/receipts/A_shear_w3_cx3_td2.json": "930779df172516bab7b4ebc26120310a77455a69257573d377677b93f3541355",
    "proofs/receipts/A_shear_w3_cx3_td3.json": "5524c223818bbc4127ea84202600268bb7f9567097ef81dd611eda1fea6581a8",
    "proofs/receipts/A_shear_w4_cx2_td4.json": "e716464949610eb2c3313c882769bc11b043fdef54ee76558ea4925244060f88",
    "proofs/receipts/A_shear_w4_cx3_td2.json": "a64b2e2c8407d34f72811365e9398b6f12520606bb335e8fbce3e139d12be79d",
    "proofs/receipts/A_shear_w4_cx3_td3.json": "4e0bb8ac865a5726a87ba4921f4f59846361209f4df9f96b1e886a6764923f1e",
    "proofs/receipts/M_mm55_tail_cx8_td3.json": "5c27b66915b2101d72464631db02b2fed49fcfe117491d804a48bf68ce538159",
    "proofs/receipts/M_mm55_tail_cx9_td2.json": "b9ee2c916d417f6d0d2ed9e46f4533d49310c498575e17e31761d84cb488c8b0",
    "proofs/receipts/T1_ccz_cx12_td1.json": "545847cfe3b62ac182ad088f59a12778656e2d9d4d1c9abfded3a179dd915db3",
    "proofs/receipts/T1_ccz_cx12_td2.json": "9ca22c6824a3a43c949c7fcba271bc2ac271f847f5e7c909e2bdcd2c3aff2c18",
    "proofs/receipts/T1_ccz_cx5_td4.json": "090b60f49afc18193b7c26160d744826c829e49d16da750a06a09743ba9be9ee",
    "proofs/receipts/T1_ccz_cx5_td5.json": "0429c1f7dd5c417361c4541a59e7677af453ef436812baf77b3a6671e67ea9a2",
    "proofs/receipts/T1_ccz_cx5_td6.json": "1f641591f104f19e22d5395262886e9475533f66f1a1ea514b20e355fc8a5c88",
    "proofs/receipts/T1_ccz_cx5_td7.json": "aafff76e08a791fbf37e1568133ee681b5e3ca7a7219fb1c5f321e20512c13d6",
    "proofs/receipts/T1_ccz_cx6_td3.json": "16ca5739c563dc0d38033e573ad7bdfef5d6326a532cc39ee0f30667fb0c4e20",
    "proofs/receipts/T1_rtof_cx12_td1.json": "6f39a082d8706807c4fd936438bf66fcb4fa8b4e53c9d593363f8dd2cea96879",
    "proofs/receipts/T1_rtof_cx2_td4.json": "9c1b69afd0987bf020b1da90cb561fa8318f51f342fdf360aae50b8ba3156e54",
    "proofs/receipts/T1_rtof_cx3_td2.json": "8026e2b52bcd41dfa4a3126f377d9215ca2cfda9d623d80578a7e4593ae9729b",
    "proofs/receipts/T1_rtof_cx3_td3.json": "22a5f25cda2ee36b0c6f211ad408dedea99487d530a5fcc0668b46430e732777",
    "proofs/receipts/T2_mod5_4_cx10_td3.json": "3ccba06950a9ec5e3d95aa121d9c44618ea90dcf212756a2b74f71932568cf60",
    "proofs/receipts/T2_mod5_4_cx9_td7.json": "a5df0306b7e43eb8a89e42f65f0e0e273ea1f310004314a4f13004a6bae8fae9",
    "proofs/receipts/T3_mm55_shifted6_cx11_td1.json": "67167cbeb6de4238830e05b612b3c36b5fe042f917530f440d25484fd23c1982",
    "proofs/receipts/T3_mm55_shifted6_cx7_td3.json": "b70651f16b9ae2f12defcf63b35868993347d65d50d4d51e867a2d5e8bb9fcdd",
    "proofs/receipts/T3_mm55_shifted6_cx7_td4.json": "1f1936ccca4a25f070c6f96b2585cc055ba83e765da0bf1d36e56bdabff0e4b8",
    "proofs/receipts/T3_mm55_shifted6_cx7_td5.json": "8d7f227538820f905d15e94eb601d2717f49876f4eaca8c602c822d68027407e",
    "proofs/receipts/T3_mm55_shifted6_cx7_td6.json": "1095e31967ff72e917d7e90ad53dcbedd25fb39263fe0b9c05947d6ef2991f47",
    "proofs/receipts/T3_mm55_shifted6_cx9_td2.json": "c8e994059e5550c7553c5de323f1a3eda454463069bae17e5126d018b97a415c",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx11_td1.json": "0abb8a137d8cac779f9d2f24836df11bf693ff177c049cb3fdf5c7aaccaa2294",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td4.json": "728cdc80579b725711d6bbbd927290abaaebf9ac69f9d453846677ee32d4ceca",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td5.json": "71f9ed635ac8577fe5cda9a88990fc6e77ef256c43aeb2b1aab26778b08c1a98",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td6.json": "892cc49a9207782d794772b4524a32d4d4705a689f91c1de5ec133c7d2f63d17",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td7.json": "dafbf1ec46c55469227d3935ae775294651d428b27cbadf19fa022701f2bdcfa",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx8_td3.json": "5da0ab4723a24e417e6b6d90badcb0f1637321721f6f98a3ab21788ea5b1b86e",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx9_td2.json": "cc21a9efa4f1632f12d62825256d3f9f5b19d1d3275ae7c658c6dcf28cf8b864",
    "proofs/receipts/V_vbe_arm_cx4_td4.json": "2b4a631323d097055d915ce35eed067a62e5a679ed4fbd835672374d36a073df",
    "proofs/receipts/V_vbe_arm_cx5_td3.json": "da8909352dc4f59e1ee26b3c67e22a3efdcf7d5fc748428785fdecbdebfeebd9",
    "proofs/receipts/V_vbe_center7T_cx8_td7.json": "eea01048719f5890aa49607009d4a6137427facca4e0a60a12e642728f6afbc2",
    "proofs/receipts/V_vbe_center8T_cx7_td8.json": "eaa72210d3e16523fe51e8d144aa0dba502f617c322b560402471a5321d6f086",
    "proofs/receipts/V_vbe_revarm_cx4_td4.json": "c7c988467e11f1bc0d6c1d1cded4df9616d63c1dd2d0b73fe1cd4cf81c84d464",
    "proofs/replay.py": "f85bdece7372691ae96c4cbcbf5423967291e2939fbb359d60abb0b4f9ecb005",
    "proofs/signatures/barenco_tof_3.qasm": "d90e985f99988d4adf83dca8b86a39526d01aa7ad63b6a86942274eb9337351d",
    "proofs/signatures/barenco_tof_4.qasm": "8bc7a92e2e63109bc4018c5c28bcb5ffa638c11e13c9e128dd4ac235cedf45dc",
    "proofs/signatures/gf2^4_mult.qasm": "b2f9bf2ac5fd02ab4775e61ce4e36a828ed2cbf9fae47962837145f4483ed070",
    "proofs/signatures/mod5_4.qasm": "be9e0ee138a93b0b5dc9a38822b193a038695bd66da1e8c011cc0ad6e398c336",
    "proofs/signatures/mod_mult_55.qasm": "2adc0167a605bf10d321b8ef04c2c897ef8803cdac6bb72ebf3fbe6952a0af55",
    "proofs/signatures/tof_3.qasm": "93478630a889d59f844fb60ddb28860b31e999dd4fc6ae3247b1ba67a8f6090d",
    "proofs/signatures/tof_4.qasm": "cabc690ca99fbe2e7dd8f108f3251eda1a828981622ae4c5bf63dc42de000caa",
    "proofs/signatures/tof_5.qasm": "f625e3121be94a39bcdd64d443c730aff52876e8aeee62a54836b2be8459c725",
    "proofs/signatures/vbe_adder_3_23T.qasm": "f7e7826295ca5a6f6f3feaa64ad80fe133b877c95dcc45a86d3570131e76327a",
    "proofs/signatures/vbe_adder_3_24T.qasm": "5e1484ac4ffe70eca9e5f1b49d9764e5b2f41a669dc28d74e48cf69e508bd845",
    "proofs/strict_lrat_check.cpp": "477af338d60ad84cb375b79a88f49f468bbb983ac005f1a1b7e414553bd251ba",
    "proofs/theorem5.py": "6e282df601999ba435c19825c51dc33806acd5f4bbfbf1725f60cd20aa665bb7",
    "proofs/theorem5_any_td_lrat_receipts.json": "9d5132935b540a49e42e764ba15e2dfa373cd3f91facd5f15056ffd2f5573761",
    "proofs/vbe.py": "698ab5291f7034e4f295aab314b826aa0ce44544bc6ae32ece1d51ad93b950ee",
    "proofs/vbe_build.py": "6fd54db3147354485a9731b5c3da95e208ab833c19fd9011e891ee5510179aaa",
    "proofs/vbe_ctr8.py": "88b9124e4fde4d0f2471b7991fde90693c17cb83d8cc21df79acca1a4bae1a16",
    "verification/exact_verify.cpp": "fb86da502d9b7375e40ad46d7ff1ebaf2a0e7e7ea1580ddb7d01e8cfda3e6984",
    "verification/flags.cpp": "bdfa4d4984fa6cf0f0d020fac84e38f7b28d6f0013088158ff7bbfdd1ad3579f",
    "verification/flags.py": "30002fea9916d6c5df3b9a639716cdcabd218081762f7584f45c24550dc17fa0",
}

EXPECTED_REPO_FILES: frozenset[str] = frozenset({
    ".gitignore",
    ".zenodo.json",
    "LICENSE",
    "README.md",
    "benchmarks/qasm/barenco_tof_10.qasm",
    "benchmarks/qasm/barenco_tof_3.qasm",
    "benchmarks/qasm/barenco_tof_4.qasm",
    "benchmarks/qasm/barenco_tof_5.qasm",
    "benchmarks/qasm/csla_mux_3.qasm",
    "benchmarks/qasm/gf2^4_mult.qasm",
    "benchmarks/qasm/gf2^5_mult.qasm",
    "benchmarks/qasm/mod5_4.qasm",
    "benchmarks/qasm/mod_mult_55.qasm",
    "benchmarks/qasm/mod_red_21.qasm",
    "benchmarks/qasm/rc_adder_6.qasm",
    "benchmarks/qasm/tof_10.qasm",
    "benchmarks/qasm/tof_3.qasm",
    "benchmarks/qasm/tof_4.qasm",
    "benchmarks/qasm/tof_5.qasm",
    "benchmarks/qasm/vbe_adder_3.qasm",
    "benchmarks/qc/barenco_tof_10.qc",
    "benchmarks/qc/barenco_tof_3.qc",
    "benchmarks/qc/barenco_tof_4.qc",
    "benchmarks/qc/barenco_tof_5.qc",
    "benchmarks/qc/csla_mux_3.qc",
    "benchmarks/qc/gf2^4_mult.qc",
    "benchmarks/qc/gf2^5_mult.qc",
    "benchmarks/qc/mod5_4.qc",
    "benchmarks/qc/mod_mult_55.qc",
    "benchmarks/qc/mod_red_21.qc",
    "benchmarks/qc/rc_adder_6.qc",
    "benchmarks/qc/tof_10.qc",
    "benchmarks/qc/tof_3.qc",
    "benchmarks/qc/tof_4.qc",
    "benchmarks/qc/tof_5.qc",
    "benchmarks/qc/vbe_adder_3.qc",
    "circuits/barenco_tof_10_cx102_t72_td36.qasm",
    "circuits/barenco_tof_10_cx70_t72_td72.qasm",
    "circuits/barenco_tof_10_cx72_t72_td68.qasm",
    "circuits/barenco_tof_10_cx74_t72_td64.qasm",
    "circuits/barenco_tof_10_cx78_t72_td60.qasm",
    "circuits/barenco_tof_10_cx82_t72_td56.qasm",
    "circuits/barenco_tof_10_cx86_t72_td52.qasm",
    "circuits/barenco_tof_10_cx90_t72_td48.qasm",
    "circuits/barenco_tof_10_cx94_t72_td44.qasm",
    "circuits/barenco_tof_10_cx98_t72_td40.qasm",
    "circuits/barenco_tof_3_cx13_t16_td16.qasm",
    "circuits/barenco_tof_3_cx14_t16_td14.qasm",
    "circuits/barenco_tof_3_cx15_t16_td12.qasm",
    "circuits/barenco_tof_3_cx16_t16_td10.qasm",
    "circuits/barenco_tof_3_cx17_t16_td8.qasm",
    "circuits/barenco_tof_4_cx22_t24_td24.qasm",
    "circuits/barenco_tof_4_cx23_t24_td22.qasm",
    "circuits/barenco_tof_4_cx24_t24_td20.qasm",
    "circuits/barenco_tof_4_cx25_t24_td18.qasm",
    "circuits/barenco_tof_4_cx26_t24_td16.qasm",
    "circuits/barenco_tof_4_cx30_t24_td12.qasm",
    "circuits/barenco_tof_5_cx30_t32_td32.qasm",
    "circuits/barenco_tof_5_cx32_t32_td28.qasm",
    "circuits/barenco_tof_5_cx34_t32_td24.qasm",
    "circuits/barenco_tof_5_cx38_t32_td20.qasm",
    "circuits/barenco_tof_5_cx42_t32_td16.qasm",
    "circuits/csla_mux_3_cx64_t48_td15.qasm",
    "circuits/csla_mux_3_cx77_t44_td19.qasm",
    "circuits/csla_mux_3_cx78_t44_td18.qasm",
    "circuits/csla_mux_3_cx81_t44_td17.qasm",
    "circuits/csla_mux_3_cx82_t39_td30.qasm",
    "circuits/csla_mux_3_cx82_t44_td16.qasm",
    "circuits/csla_mux_3_cx83_t39_td29.qasm",
    "circuits/csla_mux_3_cx85_t39_td25.qasm",
    "circuits/csla_mux_3_cx85_t44_td15.qasm",
    "circuits/csla_mux_3_cx88_t44_td13.qasm",
    "circuits/csla_mux_3_cx89_t39_td20.qasm",
    "circuits/csla_mux_3_cx90_t39_td19.qasm",
    "circuits/csla_mux_3_cx92_t39_td15.qasm",
    "circuits/csla_mux_3_cx93_t44_td12.qasm",
    "circuits/csla_mux_3_cx96_t39_td14.qasm",
    "circuits/csla_mux_3_cx98_t39_td12.qasm",
    "circuits/gf2^4_mult_cx79_t63_td20.qasm",
    "circuits/gf2^4_mult_cx80_t63_td15.qasm",
    "circuits/gf2^4_mult_cx81_t63_td14.qasm",
    "circuits/gf2^5_mult_cx118_t91_td36.qasm",
    "circuits/gf2^5_mult_cx119_t91_td29.qasm",
    "circuits/gf2^5_mult_cx120_t91_td24.qasm",
    "circuits/gf2^5_mult_cx121_t91_td23.qasm",
    "circuits/gf2^5_mult_cx122_t91_td18.qasm",
    "circuits/mod5_4_cx10_t7_td4.qasm",
    "circuits/mod5_4_cx11_t7_td3.qasm",
    "circuits/mod_mult_55_cx28_t17_td11.qasm",
    "circuits/mod_mult_55_cx29_t17_td10.qasm",
    "circuits/mod_mult_55_cx30_t17_td9.qasm",
    "circuits/mod_mult_55_cx31_t17_td7.qasm",
    "circuits/mod_mult_55_cx33_t17_td6.qasm",
    "circuits/mod_red_21_cx58_t66_td38.qasm",
    "circuits/mod_red_21_cx61_t66_td35.qasm",
    "circuits/mod_red_21_cx63_t66_td33.qasm",
    "circuits/mod_red_21_cx65_t66_td31.qasm",
    "circuits/mod_red_21_cx66_t66_td30.qasm",
    "circuits/mod_red_21_cx67_t66_td29.qasm",
    "circuits/mod_red_21_cx68_t66_td28.qasm",
    "circuits/mod_red_21_cx69_t66_td27.qasm",
    "circuits/mod_red_21_cx70_t66_td26.qasm",
    "circuits/mod_red_21_cx71_t66_td25.qasm",
    "circuits/mod_red_21_cx72_t66_td24.qasm",
    "circuits/mod_red_21_cx73_t66_td23.qasm",
    "circuits/mod_red_21_cx74_t66_td22.qasm",
    "circuits/rc_adder_6_cx61_t47_td26.qasm",
    "circuits/rc_adder_6_cx63_t47_td22.qasm",
    "circuits/rc_adder_6_cx66_t47_td20.qasm",
    "circuits/rc_adder_6_cx67_t47_td19.qasm",
    "circuits/rc_adder_6_cx68_t47_td17.qasm",
    "circuits/tof_10_cx54_t71_td38.qasm",
    "circuits/tof_10_cx55_t71_td36.qasm",
    "circuits/tof_10_cx56_t71_td34.qasm",
    "circuits/tof_10_cx57_t71_td33.qasm",
    "circuits/tof_10_cx58_t71_td32.qasm",
    "circuits/tof_10_cx59_t71_td31.qasm",
    "circuits/tof_10_cx60_t71_td30.qasm",
    "circuits/tof_10_cx61_t71_td29.qasm",
    "circuits/tof_10_cx62_t71_td28.qasm",
    "circuits/tof_10_cx63_t71_td27.qasm",
    "circuits/tof_10_cx64_t71_td26.qasm",
    "circuits/tof_10_cx65_t71_td25.qasm",
    "circuits/tof_10_cx66_t71_td24.qasm",
    "circuits/tof_10_cx67_t71_td23.qasm",
    "circuits/tof_10_cx68_t71_td22.qasm",
    "circuits/tof_10_cx69_t71_td21.qasm",
    "circuits/tof_10_cx70_t71_td20.qasm",
    "circuits/tof_3_cx12_t15_td10.qasm",
    "circuits/tof_3_cx13_t15_td8.qasm",
    "circuits/tof_3_cx14_t15_td6.qasm",
    "circuits/tof_4_cx18_t23_td14.qasm",
    "circuits/tof_4_cx19_t23_td12.qasm",
    "circuits/tof_4_cx20_t23_td10.qasm",
    "circuits/tof_4_cx21_t23_td9.qasm",
    "circuits/tof_4_cx22_t23_td8.qasm",
    "circuits/tof_5_cx24_t31_td18.qasm",
    "circuits/tof_5_cx25_t31_td16.qasm",
    "circuits/tof_5_cx26_t31_td14.qasm",
    "circuits/tof_5_cx27_t31_td13.qasm",
    "circuits/tof_5_cx28_t31_td12.qasm",
    "circuits/tof_5_cx29_t31_td11.qasm",
    "circuits/tof_5_cx30_t31_td10.qasm",
    "circuits/vbe_adder_3_cx28_t24_td14.qasm",
    "circuits/vbe_adder_3_cx29_t23_td15.qasm",
    "circuits/vbe_adder_3_cx30_t23_td14.qasm",
    "circuits/vbe_adder_3_cx30_t24_td13.qasm",
    "circuits/vbe_adder_3_cx31_t23_td11.qasm",
    "circuits/vbe_adder_3_cx31_t24_td10.qasm",
    "circuits/vbe_adder_3_cx33_t23_td9.qasm",
    "circuits/vbe_adder_3_cx34_t23_td8.qasm",
    "data/BASELINES.json",
    "data/CIRCUIT_SUMMARY.json",
    "data/LOWER_BOUNDS_MASTER.json",
    "data/theorem4_bounds.json",
    "data/theorem5_tdepth.json",
    "figures/fig1_tradeoff_frontiers.png",
    "figures/fig1_tradeoff_frontiers.svg",
    "figures/fig2_suite_comparison.png",
    "figures/fig2_suite_comparison.svg",
    "figures/fig3_certified_lower_bounds.png",
    "figures/fig3_certified_lower_bounds.svg",
    "paper/LOWER_BOUNDS.md",
    "paper/MANUSCRIPT.md",
    "proofs/chain_prove.py",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_0of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_1of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_2of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_3of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx12_anytd_4of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_0of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_1of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_2of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_3of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx13_td15_4of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_0of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_1of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_2of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_3of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx14_td13_4of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_0of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_1of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_2of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_3of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx15_td11_4of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_0of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_1of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_2of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_3of5.jsonl",
    "proofs/chain_receipts/barenco_tof_3_cx16_td9_4of5.jsonl",
    "proofs/chain_receipts/tof_3_cx11_anytd_0of5.jsonl",
    "proofs/chain_receipts/tof_3_cx11_anytd_1of5.jsonl",
    "proofs/chain_receipts/tof_3_cx11_anytd_2of5.jsonl",
    "proofs/chain_receipts/tof_3_cx11_anytd_3of5.jsonl",
    "proofs/chain_receipts/tof_3_cx11_anytd_4of5.jsonl",
    "proofs/chain_receipts/tof_3_cx12_td9_0of5.jsonl",
    "proofs/chain_receipts/tof_3_cx12_td9_1of5.jsonl",
    "proofs/chain_receipts/tof_3_cx12_td9_2of5.jsonl",
    "proofs/chain_receipts/tof_3_cx12_td9_3of5.jsonl",
    "proofs/chain_receipts/tof_3_cx12_td9_4of5.jsonl",
    "proofs/chain_receipts/tof_3_cx13_td7_0of5.jsonl",
    "proofs/chain_receipts/tof_3_cx13_td7_1of5.jsonl",
    "proofs/chain_receipts/tof_3_cx13_td7_2of5.jsonl",
    "proofs/chain_receipts/tof_3_cx13_td7_3of5.jsonl",
    "proofs/chain_receipts/tof_3_cx13_td7_4of5.jsonl",
    "proofs/chainfloor.py",
    "proofs/cnf/A_closed_w3_cx3_td4.cnf.gz",
    "proofs/cnf/A_closed_w3_cx3_td4.lrat.gz",
    "proofs/cnf/A_closed_w3_cx4_td2.cnf.gz",
    "proofs/cnf/A_closed_w3_cx4_td2.lrat.gz",
    "proofs/cnf/A_closed_w3_cx4_td3.cnf.gz",
    "proofs/cnf/A_closed_w3_cx4_td3.lrat.gz",
    "proofs/cnf/A_closed_w4_cx3_td4.cnf.gz",
    "proofs/cnf/A_closed_w4_cx3_td4.lrat.gz",
    "proofs/cnf/A_closed_w4_cx4_td2.cnf.gz",
    "proofs/cnf/A_closed_w4_cx4_td2.lrat.gz",
    "proofs/cnf/A_closed_w4_cx4_td3.cnf.gz",
    "proofs/cnf/A_closed_w4_cx4_td3.lrat.gz",
    "proofs/cnf/A_exact_w3_cx5_td4.cnf.gz",
    "proofs/cnf/A_exact_w3_cx5_td4.lrat.gz",
    "proofs/cnf/A_exact_w3_cx5_td5.cnf.gz",
    "proofs/cnf/A_exact_w3_cx5_td5.lrat.gz",
    "proofs/cnf/A_exact_w3_cx5_td6.cnf.gz",
    "proofs/cnf/A_exact_w3_cx5_td6.lrat.gz",
    "proofs/cnf/A_exact_w3_cx5_td7.cnf.gz",
    "proofs/cnf/A_exact_w3_cx5_td7.lrat.gz",
    "proofs/cnf/A_exact_w3_cx6_td3.cnf.gz",
    "proofs/cnf/A_exact_w3_cx6_td3.lrat.gz",
    "proofs/cnf/A_exact_w4_cx5_td4.cnf.gz",
    "proofs/cnf/A_exact_w4_cx5_td4.lrat.gz",
    "proofs/cnf/A_exact_w4_cx5_td5.cnf.gz",
    "proofs/cnf/A_exact_w4_cx5_td5.lrat.gz",
    "proofs/cnf/A_exact_w4_cx5_td6.cnf.gz",
    "proofs/cnf/A_exact_w4_cx5_td6.lrat.gz",
    "proofs/cnf/A_exact_w4_cx5_td7.cnf.gz",
    "proofs/cnf/A_exact_w4_cx5_td7.lrat.gz",
    "proofs/cnf/A_exact_w4_cx6_td3.cnf.gz",
    "proofs/cnf/A_exact_w4_cx6_td3.lrat.gz",
    "proofs/cnf/A_shear_w3_cx2_td4.cnf.gz",
    "proofs/cnf/A_shear_w3_cx2_td4.lrat.gz",
    "proofs/cnf/A_shear_w3_cx3_td2.cnf.gz",
    "proofs/cnf/A_shear_w3_cx3_td2.lrat.gz",
    "proofs/cnf/A_shear_w3_cx3_td3.cnf.gz",
    "proofs/cnf/A_shear_w3_cx3_td3.lrat.gz",
    "proofs/cnf/A_shear_w4_cx2_td4.cnf.gz",
    "proofs/cnf/A_shear_w4_cx2_td4.lrat.gz",
    "proofs/cnf/A_shear_w4_cx3_td2.cnf.gz",
    "proofs/cnf/A_shear_w4_cx3_td2.lrat.gz",
    "proofs/cnf/A_shear_w4_cx3_td3.cnf.gz",
    "proofs/cnf/A_shear_w4_cx3_td3.lrat.gz",
    "proofs/cnf/M_mm55_tail_cx8_td3.cnf.gz",
    "proofs/cnf/M_mm55_tail_cx9_td2.cnf.gz",
    "proofs/cnf/T1_ccz_cx12_td1.cnf.gz",
    "proofs/cnf/T1_ccz_cx12_td1.lrat.gz",
    "proofs/cnf/T1_ccz_cx12_td2.cnf.gz",
    "proofs/cnf/T1_ccz_cx5_td4.cnf.gz",
    "proofs/cnf/T1_ccz_cx5_td4.lrat.gz",
    "proofs/cnf/T1_ccz_cx5_td5.cnf.gz",
    "proofs/cnf/T1_ccz_cx5_td5.lrat.gz",
    "proofs/cnf/T1_ccz_cx5_td6.cnf.gz",
    "proofs/cnf/T1_ccz_cx5_td6.lrat.gz",
    "proofs/cnf/T1_ccz_cx5_td7.cnf.gz",
    "proofs/cnf/T1_ccz_cx5_td7.lrat.gz",
    "proofs/cnf/T1_ccz_cx6_td3.cnf.gz",
    "proofs/cnf/T1_ccz_cx6_td3.lrat.gz",
    "proofs/cnf/T1_rtof_cx12_td1.cnf.gz",
    "proofs/cnf/T1_rtof_cx12_td1.lrat.gz",
    "proofs/cnf/T1_rtof_cx2_td4.cnf.gz",
    "proofs/cnf/T1_rtof_cx2_td4.lrat.gz",
    "proofs/cnf/T1_rtof_cx3_td2.cnf.gz",
    "proofs/cnf/T1_rtof_cx3_td2.lrat.gz",
    "proofs/cnf/T1_rtof_cx3_td3.cnf.gz",
    "proofs/cnf/T1_rtof_cx3_td3.lrat.gz",
    "proofs/cnf/T2_mod5_4_cx10_td3.cnf.gz",
    "proofs/cnf/T2_mod5_4_cx9_td7.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_cx11_td1.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_cx11_td1.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td3.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td3.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td4.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td4.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td5.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td5.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td6.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_cx7_td6.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_cx9_td2.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx11_td1.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx11_td1.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td4.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td4.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td5.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td5.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td6.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td6.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td7.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx7_td7.lrat.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx8_td3.cnf.gz",
    "proofs/cnf/T3_mm55_shifted6_plus_a_cx9_td2.cnf.gz",
    "proofs/cnf/V_vbe_arm_cx4_td4.cnf.gz",
    "proofs/cnf/V_vbe_arm_cx4_td4.lrat.gz",
    "proofs/cnf/V_vbe_arm_cx5_td3.cnf.gz",
    "proofs/cnf/V_vbe_arm_cx5_td3.lrat.gz",
    "proofs/cnf/V_vbe_center7T_cx8_td7.cnf.gz",
    "proofs/cnf/V_vbe_center8T_cx7_td8.cnf.gz",
    "proofs/cnf/V_vbe_revarm_cx4_td4.cnf.gz",
    "proofs/cnf/V_vbe_revarm_cx4_td4.lrat.gz",
    "proofs/enc.py",
    "proofs/full.py",
    "proofs/hostile_controls.py",
    "proofs/instances.py",
    "proofs/lns.py",
    "proofs/mm55_tail.py",
    "proofs/mod5.py",
    "proofs/realise.py",
    "proofs/receipts/A_closed_w3_cx3_td4.json",
    "proofs/receipts/A_closed_w3_cx4_td2.json",
    "proofs/receipts/A_closed_w3_cx4_td3.json",
    "proofs/receipts/A_closed_w4_cx3_td4.json",
    "proofs/receipts/A_closed_w4_cx4_td2.json",
    "proofs/receipts/A_closed_w4_cx4_td3.json",
    "proofs/receipts/A_exact_w3_cx5_td4.json",
    "proofs/receipts/A_exact_w3_cx5_td5.json",
    "proofs/receipts/A_exact_w3_cx5_td6.json",
    "proofs/receipts/A_exact_w3_cx5_td7.json",
    "proofs/receipts/A_exact_w3_cx6_td3.json",
    "proofs/receipts/A_exact_w4_cx5_td4.json",
    "proofs/receipts/A_exact_w4_cx5_td5.json",
    "proofs/receipts/A_exact_w4_cx5_td6.json",
    "proofs/receipts/A_exact_w4_cx5_td7.json",
    "proofs/receipts/A_exact_w4_cx6_td3.json",
    "proofs/receipts/A_shear_w3_cx2_td4.json",
    "proofs/receipts/A_shear_w3_cx3_td2.json",
    "proofs/receipts/A_shear_w3_cx3_td3.json",
    "proofs/receipts/A_shear_w4_cx2_td4.json",
    "proofs/receipts/A_shear_w4_cx3_td2.json",
    "proofs/receipts/A_shear_w4_cx3_td3.json",
    "proofs/receipts/M_mm55_tail_cx8_td3.json",
    "proofs/receipts/M_mm55_tail_cx9_td2.json",
    "proofs/receipts/T1_ccz_cx12_td1.json",
    "proofs/receipts/T1_ccz_cx12_td2.json",
    "proofs/receipts/T1_ccz_cx5_td4.json",
    "proofs/receipts/T1_ccz_cx5_td5.json",
    "proofs/receipts/T1_ccz_cx5_td6.json",
    "proofs/receipts/T1_ccz_cx5_td7.json",
    "proofs/receipts/T1_ccz_cx6_td3.json",
    "proofs/receipts/T1_rtof_cx12_td1.json",
    "proofs/receipts/T1_rtof_cx2_td4.json",
    "proofs/receipts/T1_rtof_cx3_td2.json",
    "proofs/receipts/T1_rtof_cx3_td3.json",
    "proofs/receipts/T2_mod5_4_cx10_td3.json",
    "proofs/receipts/T2_mod5_4_cx9_td7.json",
    "proofs/receipts/T3_mm55_shifted6_cx11_td1.json",
    "proofs/receipts/T3_mm55_shifted6_cx7_td3.json",
    "proofs/receipts/T3_mm55_shifted6_cx7_td4.json",
    "proofs/receipts/T3_mm55_shifted6_cx7_td5.json",
    "proofs/receipts/T3_mm55_shifted6_cx7_td6.json",
    "proofs/receipts/T3_mm55_shifted6_cx9_td2.json",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx11_td1.json",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td4.json",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td5.json",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td6.json",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx7_td7.json",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx8_td3.json",
    "proofs/receipts/T3_mm55_shifted6_plus_a_cx9_td2.json",
    "proofs/receipts/V_vbe_arm_cx4_td4.json",
    "proofs/receipts/V_vbe_arm_cx5_td3.json",
    "proofs/receipts/V_vbe_center7T_cx8_td7.json",
    "proofs/receipts/V_vbe_center8T_cx7_td8.json",
    "proofs/receipts/V_vbe_revarm_cx4_td4.json",
    "proofs/replay.py",
    "proofs/sa.py",
    "proofs/sig.py",
    "proofs/signatures/barenco_tof_3.qasm",
    "proofs/signatures/barenco_tof_4.qasm",
    "proofs/signatures/gf2^4_mult.qasm",
    "proofs/signatures/mod5_4.qasm",
    "proofs/signatures/mod_mult_55.qasm",
    "proofs/signatures/tof_3.qasm",
    "proofs/signatures/tof_4.qasm",
    "proofs/signatures/tof_5.qasm",
    "proofs/signatures/vbe_adder_3_23T.qasm",
    "proofs/signatures/vbe_adder_3_24T.qasm",
    "proofs/strict_lrat_check.cpp",
    "proofs/theorem4_bounds.py",
    "proofs/theorem5.py",
    "proofs/theorem5_any_td_lrat_receipts.json",
    "proofs/vbe.py",
    "proofs/vbe_build.py",
    "proofs/vbe_ctr8.py",
    "scripts/generate_figures.py",
    "scripts/verify_all_circuits.py",
    "verification/exact_verify.cpp",
    "verification/flags.cpp",
    "verification/flags.py",
    "verification/release_guard.py",
    "verification/verifier_exact.py",
})

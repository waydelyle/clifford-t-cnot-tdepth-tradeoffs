#!/usr/bin/env python3
"""Generate 3 publication-grade vector SVG and optimized PNG figures from
data/CIRCUIT_SUMMARY.json, data/BASELINES.json, and data/LOWER_BOUNDS_MASTER.json.
Zero em/en dashes; every PNG <= 150 KB.

Enforces full release integrity verification, W3C PNG 3rd ed. validation,
APFS inode-based repository output containment, canonical PNG pin protection,
and atomic multi-figure dir_fd publishing.
"""
from __future__ import annotations

import sys

sys.dont_write_bytecode = True

import argparse
import errno
import hashlib
import os
import re
import struct
import subprocess
import tempfile
import unicodedata
import zlib
from pathlib import Path
from typing import Any, Callable
from unittest import mock

REPO = Path(__file__).resolve().parent.parent
_VERIF_DIR = REPO / "verification"
if str(_VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIF_DIR))

from release_guard import (  # noqa: E402
    CANONICAL_PNG_NAMES,
    CANONICAL_SVG_NAMES,
    EXPECTED_REPO_FILES,
    PINNED_CANONICAL_PNG_SHA256,
    PINNED_CANONICAL_SVG_SHA256,
    _UNSUPPORTED_DIR_FSYNC_ERRNOS,
    _build_chunk,
    _build_test_png,
    _check_json_depth,
    _expect_error,
    _fsync_dir_fd,
    apfs_spelling_matches,
    decode_strict_utf8_lf,
    directory_has_exact_path_spelling,
    is_clean_filename,
    is_clean_png_leaf,
    is_same_or_descendant_inode,
    parse_bounded_decimal_str,
    parse_bounded_fraction_str,
    parse_bounded_int_str,
    parse_strict_csv,
    parse_strict_json,
    publish_files_atomic,
    read_regular_file_bytes,
    require_exact_bool,
    require_exact_bytes,
    require_exact_int,
    require_exact_mapping,
    require_exact_ndarray,
    require_exact_sequence,
    require_exact_str,
    require_finite_real,
    resolve_safe_posix_path,
    split_lf_lines,
    validate_png_bytes,
    verify_release_integrity,
)

FONT = "Helvetica Neue, Helvetica, Arial, sans-serif"
C_OURS = "#0B5ED7"
C_OURS2 = "#0D9488"
C_PR498 = "#EA580C"
C_PR462 = "#DC2626"
C_PR454 = "#CA8A04"
C_QOPT = "#7C3AED"
C_TFP = "#059669"
C_UNSAT = "#FEE2E2"
C_UNSAT_EDGE = "#B91C1C"
C_GRID = "#E2E8F0"
C_TEXT = "#0F172A"
C_SUB = "#475569"

MAX_PUBLISHED_PNG_BYTES = 150_000

_RE_SVG_OPEN_TAG = re.compile(
    r'\A<svg xmlns="http://www\.w3\.org/2000/svg" width="([0-9]+)" '
    r'height="([0-9]+)" viewBox="0 0 ([0-9]+) ([0-9]+)">\Z'
)

FIGURE_ALIASES: dict[str, str] = {
    "fig1": "fig1_tradeoff_frontiers.png",
    "fig1_tradeoff_frontiers": "fig1_tradeoff_frontiers.png",
    "fig1_tradeoff_frontiers.png": "fig1_tradeoff_frontiers.png",
    "fig2": "fig2_suite_comparison.png",
    "fig2_suite_comparison": "fig2_suite_comparison.png",
    "fig2_suite_comparison.png": "fig2_suite_comparison.png",
    "fig3": "fig3_certified_lower_bounds.png",
    "fig3_certified_lower_bounds": "fig3_certified_lower_bounds.png",
    "fig3_certified_lower_bounds.png": "fig3_certified_lower_bounds.png",
}

PNG_TO_SVG_NAME: dict[str, str] = {
    "fig1_tradeoff_frontiers.png": "fig1_tradeoff_frontiers.svg",
    "fig2_suite_comparison.png": "fig2_suite_comparison.svg",
    "fig3_certified_lower_bounds.png": "fig3_certified_lower_bounds.svg",
}


def esc(s: str) -> str:
    require_exact_str(s, "s")
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def svg_header(w: int, h: int, title: str, subtitle: str) -> list[str]:
    require_exact_int(w, "w", min_value=1, max_value=16384)
    require_exact_int(h, "h", min_value=1, max_value=16384)
    require_exact_str(title, "title", non_empty=True)
    require_exact_str(subtitle, "subtitle", non_empty=True)
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        f'<rect width="{w}" height="{h}" fill="#FFFFFF"/>',
        f'<text x="36" y="38" font-family="{FONT}" font-size="21" font-weight="700" fill="{C_TEXT}">{esc(title)}</text>',
        f'<text x="36" y="60" font-family="{FONT}" font-size="12.5" fill="{C_SUB}">{esc(subtitle)}</text>',
    ]


def draw_axes(
    lines: list[str],
    x0: float,
    y0: float,
    pw: float,
    ph: float,
    xmin: float,
    xmax: float,
    ymin: float,
    ymax: float,
    xlabel: str,
    ylabel: str,
    title: str,
    xticks: list[float] | list[int],
    yticks: list[float] | list[int],
) -> tuple[Callable[[float], float], Callable[[float], float]]:
    require_exact_sequence(lines, "lines", allowed_types=(list,))
    require_finite_real(x0, "x0")
    require_finite_real(y0, "y0")
    require_finite_real(pw, "pw", min_value=1)
    require_finite_real(ph, "ph", min_value=1)
    require_finite_real(xmin, "xmin")
    require_finite_real(xmax, "xmax")
    require_finite_real(ymin, "ymin")
    require_finite_real(ymax, "ymax")
    if xmax <= xmin or ymax <= ymin:
        raise ValueError("Axis limits must satisfy xmax > xmin and ymax > ymin")
    require_exact_str(xlabel, "xlabel")
    require_exact_str(ylabel, "ylabel", non_empty=True)
    require_exact_str(title, "title", non_empty=True)
    require_exact_sequence(xticks, "xticks", allowed_types=(list, tuple), min_len=1)
    require_exact_sequence(yticks, "yticks", allowed_types=(list, tuple), min_len=1)
    for xv in xticks:
        require_finite_real(xv, "xtick")
    for yv in yticks:
        require_finite_real(yv, "ytick")

    def sx(v: float) -> float:
        require_finite_real(v, "v")
        return x0 + (v - xmin) / (xmax - xmin) * pw

    def sy(v: float) -> float:
        require_finite_real(v, "v")
        return y0 + ph - (v - ymin) / (ymax - ymin) * ph

    lines.append(
        f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{pw:.1f}" height="{ph:.1f}" fill="#F8FAFC" stroke="#CBD5E1" stroke-width="1.2"/>'
    )
    lines.append(
        f'<text x="{x0:.1f}" y="{y0 - 11:.1f}" font-family="{FONT}" font-size="14.5" font-weight="700" fill="{C_TEXT}">{esc(title)}</text>'
    )

    for xv in xticks:
        px = sx(xv)
        lines.append(
            f'<line x1="{px:.1f}" y1="{y0:.1f}" x2="{px:.1f}" y2="{y0 + ph:.1f}" stroke="{C_GRID}" stroke-width="1"/>'
        )
        lines.append(
            f'<text x="{px:.1f}" y="{y0 + ph + 18:.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">{int(xv)}</text>'
        )
    for yv in yticks:
        py = sy(yv)
        lines.append(
            f'<line x1="{x0:.1f}" y1="{py:.1f}" x2="{x0 + pw:.1f}" y2="{py:.1f}" stroke="{C_GRID}" stroke-width="1"/>'
        )
        lines.append(
            f'<text x="{x0 - 8:.1f}" y="{py + 4:.1f}" text-anchor="end" font-family="{FONT}" font-size="11" fill="{C_SUB}">{int(yv)}</text>'
        )

    lines.append(
        f'<line x1="{x0:.1f}" y1="{y0 + ph:.1f}" x2="{x0 + pw:.1f}" y2="{y0 + ph:.1f}" stroke="#64748B" stroke-width="1.4"/>'
    )
    lines.append(
        f'<line x1="{x0:.1f}" y1="{y0:.1f}" x2="{x0:.1f}" y2="{y0 + ph:.1f}" stroke="#64748B" stroke-width="1.4"/>'
    )
    if xlabel:
        lines.append(
            f'<text x="{x0 + pw / 2:.1f}" y="{y0 + ph + 38:.1f}" text-anchor="middle" font-family="{FONT}" font-size="12" font-weight="600" fill="{C_TEXT}">{esc(xlabel)}</text>'
        )
    lines.append(
        f'<text x="{x0 - 42:.1f}" y="{y0 + ph / 2:.1f}" text-anchor="middle" font-family="{FONT}" '
        f'font-size="12" font-weight="600" fill="{C_TEXT}" transform="rotate(-90 {x0 - 42:.1f} {y0 + ph / 2:.1f})">{esc(ylabel)}</text>'
    )
    return sx, sy


def marker_circle(
    lines: list[str], x: float, y: float, r: float, fill: str, stroke: str = "#FFFFFF"
) -> None:
    require_exact_sequence(lines, "lines", allowed_types=(list,))
    require_finite_real(x, "x")
    require_finite_real(y, "y")
    require_finite_real(r, "r", min_value=0)
    require_exact_str(fill, "fill", non_empty=True)
    require_exact_str(stroke, "stroke", non_empty=True)
    lines.append(
        f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>'
    )


def marker_diamond(lines: list[str], x: float, y: float, r: float, fill: str) -> None:
    require_exact_sequence(lines, "lines", allowed_types=(list,))
    require_finite_real(x, "x")
    require_finite_real(y, "y")
    require_finite_real(r, "r", min_value=0)
    require_exact_str(fill, "fill", non_empty=True)
    pts = f"{x:.1f},{y-r:.1f} {x+r:.1f},{y:.1f} {x:.1f},{y+r:.1f} {x-r:.1f},{y:.1f}"
    lines.append(f'<polygon points="{pts}" fill="{fill}" stroke="#FFFFFF" stroke-width="1.3"/>')


def marker_square(lines: list[str], x: float, y: float, r: float, fill: str) -> None:
    require_exact_sequence(lines, "lines", allowed_types=(list,))
    require_finite_real(x, "x")
    require_finite_real(y, "y")
    require_finite_real(r, "r", min_value=0)
    require_exact_str(fill, "fill", non_empty=True)
    lines.append(
        f'<rect x="{x-r:.1f}" y="{y-r:.1f}" width="{2*r:.1f}" height="{2*r:.1f}" fill="{fill}" stroke="#FFFFFF" stroke-width="1.3"/>'
    )


def marker_triangle(lines: list[str], x: float, y: float, r: float, fill: str) -> None:
    require_exact_sequence(lines, "lines", allowed_types=(list,))
    require_finite_real(x, "x")
    require_finite_real(y, "y")
    require_finite_real(r, "r", min_value=0)
    require_exact_str(fill, "fill", non_empty=True)
    pts = f"{x:.1f},{y-r:.1f} {x+r:.1f},{y+r:.1f} {x-r:.1f},{y+r:.1f}"
    lines.append(f'<polygon points="{pts}" fill="{fill}" stroke="#FFFFFF" stroke-width="1.3"/>')


def load_release_data(
    repo_root: Path,
    *,
    bytes_cache: dict[tuple[int, int], bytes],
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    require_exact_mapping(bytes_cache, "bytes_cache")
    safe_root = resolve_safe_posix_path(repo_root, allow_missing_leaf=False)
    summary = parse_strict_json(
        read_regular_file_bytes(safe_root / "data/CIRCUIT_SUMMARY.json", bytes_cache=bytes_cache),
        "data/CIRCUIT_SUMMARY.json",
    )
    baselines = parse_strict_json(
        read_regular_file_bytes(safe_root / "data/BASELINES.json", bytes_cache=bytes_cache),
        "data/BASELINES.json",
    )
    lbs = parse_strict_json(
        read_regular_file_bytes(safe_root / "data/LOWER_BOUNDS_MASTER.json", bytes_cache=bytes_cache),
        "data/LOWER_BOUNDS_MASTER.json",
    )
    require_exact_mapping(summary, "CIRCUIT_SUMMARY")
    require_exact_mapping(baselines, "BASELINES")
    require_exact_mapping(lbs, "LOWER_BOUNDS_MASTER")
    return summary, baselines, lbs


def make_fig1_svg(summary: dict[str, Any]) -> str:
    require_exact_mapping(summary, "summary")
    W, H = 1360, 960
    lines = svg_header(
        W,
        H,
        "Non-Dominated Exact Clifford+T (CX, T, Td) Trade-Off Curves vs Public Baselines",
        "Pruned 115-circuit suite (zero-ancilla, arbitrary-input, exact phase +1) vs math0 PR #498/#462/#454, qopt, and Tokens for Progress",
    )

    lx, ly = 44, 84
    items = [
        ("circle", C_OURS, "This work (primary T)", 0),
        ("circle", C_OURS2, "This work (low-CX T)", 195),
        ("diamond", C_PR498, "math0 PR #498", 385),
        ("square", C_PR462, "math0 PR #462", 540),
        ("triangle", C_PR454, "math0 PR #454", 695),
        ("diamond", C_QOPT, "qopt unitary", 850),
        ("circle", C_TFP, "Tokens for Progress", 990),
    ]
    for shape, col, lbl, dx in items:
        cx, cy = lx + dx, ly
        if shape == "circle":
            marker_circle(lines, cx, cy, 5.2, col)
        elif shape == "square":
            marker_square(lines, cx, cy, 4.8, col)
        elif shape == "triangle":
            marker_triangle(lines, cx, cy, 5.2, col)
        else:
            marker_diamond(lines, cx, cy, 5.8, col)
        lines.append(
            f'<text x="{cx + 10}" y="{cy + 4}" font-family="{FONT}" font-size="11.5" fill="{C_TEXT}">{esc(lbl)}</text>'
        )

    # Panel A: mod_mult_55 (n=9)
    sx, sy = draw_axes(
        lines,
        85,
        134,
        560,
        320,
        xmin=25,
        xmax=62,
        ymin=4,
        ymax=21,
        xlabel="CNOT Count (CX)",
        ylabel="DAG T-Depth",
        title="A. mod_mult_55 (n=9): -19.5% CX vs PR #498 at Td=6 & 28-CX Min",
        xticks=[25, 30, 35, 40, 45, 50, 55, 60],
        yticks=[5, 8, 11, 14, 17, 20],
    )
    y_wall = sy(6.0)
    lines.append(
        f'<rect x="{sx(25):.1f}" y="{y_wall:.1f}" width="{sx(62)-sx(25):.1f}" height="{sy(4)-y_wall:.1f}" fill="{C_UNSAT}" opacity="0.65"/>'
    )
    lines.append(
        f'<line x1="{sx(25):.1f}" y1="{y_wall:.1f}" x2="{sx(62):.1f}" y2="{y_wall:.1f}" stroke="{C_UNSAT_EDGE}" stroke-width="1.5" stroke-dasharray="6,4"/>'
    )
    lines.append(
        f'<text x="{sx(43.5):.1f}" y="{sy(4.8):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="600" fill="{C_UNSAT_EDGE}">Thm 5: Td &lt;= 5 impossible for 17-label 6-H signature</text>'
    )

    mm_pts = sorted(summary["benchmarks"]["mod_mult_55"]["circuits"], key=lambda p: p["cx"])
    lines.append(
        f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in mm_pts)}" fill="none" stroke="{C_OURS}" stroke-width="2.5"/>'
    )
    mm_off = [(28, 11, -6, -11), (29, 10, 8, -7), (30, 9, 8, -2), (31, 7, -42, 4), (33, 6, -4, -12)]
    for p, (_, _, dx, dy) in zip(mm_pts, mm_off):
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.8, C_OURS)
        lines.append(
            f'<text x="{sx(p["cx"])+dx:.1f}" y="{sy(p["td_dag"])+dy:.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_OURS}">({p["cx"]},{p["td_dag"]})</text>'
        )

    marker_diamond(lines, sx(41), sy(6), 6.5, C_PR498)
    lines.append(
        f'<text x="{sx(41)+8:.1f}" y="{sy(6)-10:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_PR498}">PR #498 (41, 17T, Td=6)</text>'
    )
    marker_square(lines, sx(59), sy(6), 5.8, C_PR462)
    lines.append(
        f'<text x="{sx(59)-6:.1f}" y="{sy(6)-25:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR462}">PR #462 (59, 17T, Td=6)</text>'
    )
    marker_triangle(lines, sx(37), sy(14), 6.2, C_PR454)
    lines.append(
        f'<text x="{sx(37)+9:.1f}" y="{sy(14)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR454}">PR #454 (37, 17T, Td=14)</text>'
    )
    marker_diamond(lines, sx(39), sy(19), 6.2, C_QOPT)
    lines.append(
        f'<text x="{sx(39)+9:.1f}" y="{sy(19)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_QOPT}">qopt (39, 35T, Td=19)</text>'
    )
    marker_circle(lines, sx(46), sy(11), 5.0, C_TFP)
    lines.append(
        f'<text x="{sx(46)+8:.1f}" y="{sy(11)+4:.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_TFP}">TfP (46, 18T, Td=11)</text>'
    )
    lines.append(
        f'<line x1="{sx(40.2):.1f}" y1="{sy(8.1):.1f}" x2="{sx(33.8):.1f}" y2="{sy(8.1):.1f}" stroke="{C_PR498}" stroke-width="1.4" stroke-dasharray="3,2"/>'
    )
    lines.append(
        f'<text x="{sx(37.5):.1f}" y="{sy(8.6):.1f}" text-anchor="middle" font-family="{FONT}" font-size="10.5" font-weight="700" fill="{C_PR498}">-19.5% vs #498</text>'
    )

    # Panel B: vbe_adder_3 (n=10, 8 surviving points)
    sx, sy = draw_axes(
        lines,
        755,
        134,
        560,
        320,
        xmin=25,
        xmax=58,
        ymin=5,
        ymax=18,
        xlabel="CNOT Count (CX)",
        ylabel="DAG T-Depth",
        title="B. vbe_adder_3 (n=10): -15.4% CX & -1 Td vs PR #498",
        xticks=[25, 30, 35, 40, 45, 50, 55],
        yticks=[6, 8, 10, 12, 14, 16, 18],
    )
    y_vbe = sy(7.0)
    lines.append(
        f'<rect x="{sx(25):.1f}" y="{y_vbe:.1f}" width="{sx(58)-sx(25):.1f}" height="{sy(5)-y_vbe:.1f}" fill="{C_UNSAT}" opacity="0.65"/>'
    )
    lines.append(
        f'<line x1="{sx(25):.1f}" y1="{y_vbe:.1f}" x2="{sx(58):.1f}" y2="{y_vbe:.1f}" stroke="{C_UNSAT_EDGE}" stroke-width="1.5" stroke-dasharray="6,4"/>'
    )
    lines.append(
        f'<text x="{sx(41.5):.1f}" y="{sy(5.7):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="600" fill="{C_UNSAT_EDGE}">Thm 5: Td &lt;= 6 impossible for 23-T signature</text>'
    )

    vbe_pts = summary["benchmarks"]["vbe_adder_3"]["circuits"]
    vbe_23 = sorted([p for p in vbe_pts if p["t"] == 23], key=lambda p: p["cx"])
    vbe_24 = sorted([p for p in vbe_pts if p["t"] == 24], key=lambda p: p["cx"])
    lines.append(
        f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in vbe_23)}" fill="none" stroke="{C_OURS}" stroke-width="2.4"/>'
    )
    lines.append(
        f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in vbe_24)}" fill="none" stroke="{C_OURS2}" stroke-width="2.0" stroke-dasharray="5,3"/>'
    )
    for p in vbe_23:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.4, C_OURS)
    for p in vbe_24:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.0, C_OURS2)
    lines.append(
        f'<text x="{sx(34)+9:.1f}" y="{sy(8)+3:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(34, 23T, Td=8)</text>'
    )
    lines.append(
        f'<text x="{sx(33)+9:.1f}" y="{sy(9)-3:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_OURS}">(33, 23T, Td=9)</text>'
    )
    lines.append(
        f'<text x="{sx(32.5):.1f}" y="{sy(12.2):.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_OURS2}">(28, 24T, Td=14)</text>'
    )
    lines.append(
        f'<line x1="{sx(32.2):.1f}" y1="{sy(12.4):.1f}" x2="{sx(28.4):.1f}" y2="{sy(13.8):.1f}" stroke="{C_OURS2}" stroke-width="1" stroke-dasharray="2,2"/>'
    )

    marker_diamond(lines, sx(39), sy(10), 6.5, C_PR498)
    lines.append(
        f'<text x="{sx(39)+9:.1f}" y="{sy(10)+4:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_PR498}">PR #498 (39, 23T, Td=10)</text>'
    )
    marker_diamond(lines, sx(35), sy(16), 6.0, C_PR498)
    lines.append(
        f'<text x="{sx(35)+9:.1f}" y="{sy(16)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR498}">PR #498 (35, 23T, Td=16)</text>'
    )
    marker_square(lines, sx(55), sy(9), 5.8, C_PR462)
    lines.append(
        f'<text x="{sx(55)-6:.1f}" y="{sy(9)-10:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR462}">PR #462 (55, 23T, Td=9)</text>'
    )
    marker_diamond(lines, sx(28), sy(15), 6.0, C_QOPT)
    lines.append(
        f'<text x="{sx(28)+8:.1f}" y="{sy(15)-8:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_QOPT}">qopt (28, 24T, Td=15)</text>'
    )

    # Panel C: tof_5 (n=9)
    sx, sy = draw_axes(
        lines,
        85,
        550,
        560,
        320,
        xmin=22,
        xmax=59,
        ymin=7,
        ymax=26,
        xlabel="CNOT Count (CX)",
        ylabel="DAG T-Depth",
        title="C. tof_5 (n=9): -46.4% CX vs PR #462 & Exact Td=10 Floor",
        xticks=[24, 30, 36, 42, 48, 54, 58],
        yticks=[8, 10, 14, 18, 22, 26],
    )
    y_t5 = sy(10.0)
    lines.append(
        f'<rect x="{sx(22):.1f}" y="{y_t5:.1f}" width="{sx(59)-sx(22):.1f}" height="{sy(7)-y_t5:.1f}" fill="{C_UNSAT}" opacity="0.65"/>'
    )
    lines.append(
        f'<line x1="{sx(22):.1f}" y1="{y_t5:.1f}" x2="{sx(59):.1f}" y2="{y_t5:.1f}" stroke="{C_UNSAT_EDGE}" stroke-width="1.5" stroke-dasharray="6,4"/>'
    )
    lines.append(
        f'<text x="{sx(40.5):.1f}" y="{sy(8.1):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="600" fill="{C_UNSAT_EDGE}">Thm 5: Td &lt;= 9 impossible for 31-T, 14-H signature (2.30M chains)</text>'
    )

    t5_pts = sorted(summary["benchmarks"]["tof_5"]["circuits"], key=lambda p: p["cx"])
    lines.append(
        f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in t5_pts)}" fill="none" stroke="{C_OURS}" stroke-width="2.4"/>'
    )
    for p in t5_pts:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.4, C_OURS)
    lines.append(
        f'<text x="{sx(24)+8:.1f}" y="{sy(18)-6:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(24, 31T, Td=18)</text>'
    )
    lines.append(
        f'<text x="{sx(30)+8:.1f}" y="{sy(10)-8:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(30, 31T, Td=10)</text>'
    )
    marker_diamond(lines, sx(24), sy(24), 6.2, C_QOPT)
    lines.append(
        f'<text x="{sx(24)+9:.1f}" y="{sy(24)+4:.1f}" font-family="{FONT}" font-size="10.8" font-weight="600" fill="{C_QOPT}">qopt (24, 31T, Td=24)</text>'
    )
    marker_square(lines, sx(56), sy(10), 6.0, C_PR462)
    lines.append(
        f'<text x="{sx(56)-6:.1f}" y="{sy(10)-11:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.8" font-weight="600" fill="{C_PR462}">PR #462 (56, 31T, Td=10)</text>'
    )
    lines.append(
        f'<line x1="{sx(55):.1f}" y1="{sy(13.2):.1f}" x2="{sx(31.5):.1f}" y2="{sy(13.2):.1f}" stroke="{C_PR462}" stroke-width="1.3" stroke-dasharray="3,2"/>'
    )
    lines.append(
        f'<text x="{sx(43.2):.1f}" y="{sy(13.8):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="700" fill="{C_PR462}">-26 CX (-46.4%) at Td=10</text>'
    )

    # Panel D: csla_mux_3 (n=15, 16 surviving points)
    sx, sy = draw_axes(
        lines,
        755,
        550,
        560,
        320,
        xmin=55,
        xmax=390,
        ymin=6,
        ymax=42,
        xlabel="CNOT Count (CX)",
        ylabel="DAG T-Depth",
        title="D. csla_mux_3 (n=15): 16 Surviving Low-CX Trade-Off Points",
        xticks=[60, 120, 180, 240, 300, 360],
        yticks=[8, 14, 20, 26, 32, 38],
    )
    cs_pts = summary["benchmarks"]["csla_mux_3"]["circuits"]
    cs_39 = sorted([p for p in cs_pts if p["t"] == 39], key=lambda p: p["cx"])
    cs_hi = sorted([p for p in cs_pts if p["t"] > 39], key=lambda p: p["cx"])
    lines.append(
        f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in cs_39)}" fill="none" stroke="{C_OURS}" stroke-width="2.3"/>'
    )
    lines.append(
        f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in cs_hi)}" fill="none" stroke="{C_OURS2}" stroke-width="2.0" stroke-dasharray="5,3"/>'
    )
    for p in cs_39:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 4.6, C_OURS)
    for p in cs_hi:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 4.4, C_OURS2)
    lines.append(
        f'<text x="{sx(98)+10:.1f}" y="{sy(12)+4:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(98, 39T, Td=12)</text>'
    )
    lines.append(
        f'<text x="{sx(118):.1f}" y="{sy(18.5):.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_OURS2}">(64, 48T, Td=15) [Quarl: 63 CX, no Td]</text>'
    )
    lines.append(
        f'<line x1="{sx(116):.1f}" y1="{sy(18.1):.1f}" x2="{sx(67):.1f}" y2="{sy(15.2):.1f}" stroke="{C_OURS2}" stroke-width="1" stroke-dasharray="2,2"/>'
    )
    marker_diamond(lines, sx(64), sy(28), 6.2, C_QOPT)
    lines.append(
        f'<text x="{sx(108):.1f}" y="{sy(28)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_QOPT}">qopt (64, 64T, Td=28)</text>'
    )
    marker_triangle(lines, sx(86), sy(39), 6.2, C_PR454)
    lines.append(
        f'<text x="{sx(86)+10:.1f}" y="{sy(39)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR454}">PR #454 (86, 39T, Td=39)</text>'
    )
    marker_circle(lines, sx(169), sy(34), 5.0, C_TFP)
    lines.append(
        f'<text x="{sx(169)+9:.1f}" y="{sy(34)+4:.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_TFP}">TfP (169, 40T, Td=34)</text>'
    )
    marker_square(lines, sx(374), sy(9), 6.0, C_PR462)
    lines.append(
        f'<text x="{sx(374)-6:.1f}" y="{sy(9)-11:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.8" font-weight="600" fill="{C_PR462}">PR #462 (374, 39T, Td=9)</text>'
    )

    lines.append("</svg>")
    return "\n".join(lines)


def make_fig2_svg(summary: dict[str, Any], baselines: dict[str, Any]) -> str:
    require_exact_mapping(summary, "summary")
    require_exact_mapping(baselines, "baselines")
    W, H = 1360, 760
    lines = svg_header(
        W,
        H,
        "16-Benchmark Comparison vs Best Public (T, Td) Comparators and qopt Unitary",
        "Honest recomputed CNOT cuts vs math0 PR #498 (where present) or PR #462 (left) and 16/16 T-depth cuts vs qopt unitary (right)",
    )

    benches = list(summary["benchmarks"].keys())
    y_top, row_h = 122, 36
    x_lbl = 148

    ax0, aw = 160, 445
    lines.append(
        f'<text x="{ax0}" y="102" font-family="{FONT}" font-size="14" font-weight="700" fill="{C_TEXT}">A. CNOT Cut vs Best Public Comparator (PR #498 / PR #462)</text>'
    )
    for pct in [0, 15, 30, 45, 60]:
        px = ax0 + pct / 82.0 * aw
        lines.append(
            f'<line x1="{px:.1f}" y1="{y_top-8}" x2="{px:.1f}" y2="{y_top+16*row_h}" stroke="{C_GRID}" stroke-width="1"/>'
        )
        lines.append(
            f'<text x="{px:.1f}" y="{y_top+16*row_h+18}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">-{pct}%</text>'
        )
    lines.append(
        f'<text x="{ax0+aw/2:.1f}" y="{y_top+16*row_h+38}" text-anchor="middle" font-family="{FONT}" font-size="11.5" font-weight="600" fill="{C_TEXT}">CNOT Reduction at &lt;= T and &lt;= Td (Solid = Direct Win, Gray = Trade-Off)</text>'
    )

    bx0, bw = 790, 445
    lines.append(
        f'<text x="{bx0}" y="102" font-family="{FONT}" font-size="14" font-weight="700" fill="{C_TEXT}">B. DAG T-Depth Cut vs qopt Unitary (16/16 Strict Sweep)</text>'
    )
    for pct in [0, 15, 30, 45, 60]:
        px = bx0 + pct / 88.0 * bw
        lines.append(
            f'<line x1="{px:.1f}" y1="{y_top-8}" x2="{px:.1f}" y2="{y_top+16*row_h}" stroke="{C_GRID}" stroke-width="1"/>'
        )
        lines.append(
            f'<text x="{px:.1f}" y="{y_top+16*row_h+18}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">-{pct}%</text>'
        )
    lines.append(
        f'<text x="{bx0+bw/2:.1f}" y="{y_top+16*row_h+38}" text-anchor="middle" font-family="{FONT}" font-size="11.5" font-weight="600" fill="{C_TEXT}">DAG T-Depth Reduction vs qopt at &lt;= CX and &lt;= T (%)</text>'
    )

    comp_map = {
        "mod5_4": ("#498", 13, 7, 3),
        "tof_3": ("#462", 20, 15, 6),
        "barenco_tof_3": ("#462", 24, 16, 8),
        "tof_4": ("#462", 36, 23, 8),
        "barenco_tof_4": ("#462", 46, 24, 12),
        "mod_mult_55": ("#498", 41, 17, 6),
        "tof_5": ("#462", 56, 31, 10),
        "barenco_tof_5": ("#462", 68, 32, 16),
        "vbe_adder_3": ("#498", 39, 23, 10),
        "mod_red_21": ("#498", 116, 70, 29),
        "gf2^4_mult": ("#498", 138, 39, 4),
        "rc_adder_6": ("#498", 73, 47, 15),
        "csla_mux_3": ("#462", 374, 39, 9),
        "gf2^5_mult": ("#498", 244, 59, 4),
        "tof_10": ("#462", 136, 71, 20),
        "barenco_tof_10": ("#462", 178, 72, 36),
    }

    for idx, b in enumerate(benches):
        yc = y_top + idx * row_h + 14
        info = summary["benchmarks"][b]
        fr = info["circuits"]
        qopt = baselines["benchmarks"][b]["qopt_unitary"]
        tag, c_cx, c_t, c_td = comp_map[b]

        lines.append(
            f'<text x="{x_lbl}" y="{yc+4}" text-anchor="end" font-family="{FONT}" font-size="11.5" font-weight="600" fill="{C_TEXT}">{esc(b)}</text>'
        )

        dom = [
            p
            for p in fr
            if p["cx"] <= c_cx
            and p["t"] <= c_t
            and p["td_dag"] <= c_td
            and (p["cx"], p["t"], p["td_dag"]) != (c_cx, c_t, c_td)
        ]
        if dom:
            best = min(dom, key=lambda p: (p["cx"], p["td_dag"]))
            pct = (c_cx - best["cx"]) / c_cx * 100.0
            bw_bar = max(4.0, pct / 82.0 * aw)
            col = C_PR498 if tag == "#498" else C_OURS
            lines.append(
                f'<rect x="{ax0:.1f}" y="{yc-9}" width="{bw_bar:.1f}" height="18" rx="3" fill="{col}"/>'
            )
            extra = f', Td {c_td}->{best["td_dag"]}' if best["td_dag"] < c_td else ""
            if best["t"] < c_t:
                extra += f', {best["t"]}T vs {c_t}T'
            note = f'-{pct:.1f}% vs {tag} ({c_cx}->{best["cx"]} CX{extra})'
            lines.append(
                f'<text x="{ax0+bw_bar+6:.1f}" y="{yc+4}" font-family="{FONT}" font-size="10.0" fill="{C_TEXT}">{esc(note)}</text>'
            )
        else:
            best = min(fr, key=lambda p: (p["cx"], p["td_dag"]))
            pct = (c_cx - best["cx"]) / c_cx * 100.0
            bw_bar = max(4.0, min(pct, 68.0) / 82.0 * aw)
            lines.append(
                f'<rect x="{ax0:.1f}" y="{yc-9}" width="{bw_bar:.1f}" height="18" rx="3" fill="#CBD5E1" stroke="{C_SUB}" stroke-dasharray="3,2"/>'
            )
            note = f'low-CX ({best["cx"]},{best["t"]}T,Td={best["td_dag"]}) vs {tag} ({c_cx},{c_t}T,Td={c_td})'
            lines.append(
                f'<text x="{ax0+bw_bar+6:.1f}" y="{yc+4}" font-family="{FONT}" font-size="9.6" fill="{C_SUB}">{esc(note)}</text>'
            )

        domq = [
            p
            for p in fr
            if p["cx"] <= qopt["cx"]
            and p["t"] <= qopt["t"]
            and p["td_dag"] <= qopt["td_dag"]
            and (p["cx"], p["t"], p["td_dag"]) != (qopt["cx"], qopt["t"], qopt["td_dag"])
        ]
        if domq:
            bestq = min(domq, key=lambda p: (p["td_dag"], p["cx"], p["t"]))
            pctq = (qopt["td_dag"] - bestq["td_dag"]) / qopt["td_dag"] * 100.0
            cx_diff = qopt["cx"] - bestq["cx"]
            bw_bar = max(4.0, pctq / 88.0 * bw)
            lines.append(
                f'<rect x="{bx0:.1f}" y="{yc-9}" width="{bw_bar:.1f}" height="18" rx="3" fill="{C_OURS2}"/>'
            )
            extra = f", -{cx_diff} CX" if cx_diff > 0 else ""
            if bestq["t"] < qopt["t"]:
                extra += f', -{qopt["t"]-bestq["t"]} T'
            noteq = f'-{pctq:.1f}% Td ({qopt["td_dag"]}->{bestq["td_dag"]}{extra})'
            lines.append(
                f'<text x="{bx0+bw_bar+6:.1f}" y="{yc+4}" font-family="{FONT}" font-size="10.0" fill="{C_TEXT}">{esc(noteq)}</text>'
            )

    lines.append("</svg>")
    return "\n".join(lines)


def make_fig3_svg(lbs: dict[str, Any]) -> str:
    require_exact_mapping(lbs, "lbs")
    W, H = 1360, 745
    lines = svg_header(
        W,
        H,
        "Machine-Checked LRAT Exact 2D Frontiers & Theorem 5 T-Depth Floors",
        "530 LRAT UNSAT proofs (485 stream-checked + 45 stored-file checked, 96.49 GB; 105 any-Td proofs Clause-1-free) + Q_full flag enumeration",
    )

    exact_specs = [
        (
            "A1. mod5_4 (2-H, <=7T exact, 2.15 GB LRAT; TfP achieved (10,7,4))",
            [(10, 4), (11, 3)],
            (8, 15),
            (2, 6),
            [8, 9, 10, 11, 12, 13, 14, 15],
            [2, 3, 4, 5, 6],
            [(8, 2, 10, 6), (10, 2, 11, 4), (11, 2, 15, 3)],
            (13, 3, "PR #498 (13,3)", C_PR498),
        ),
        (
            "A2. tof_3 (frozen 15T sig, 25 chains, 12.48 GB LRAT, Clause-1-free)",
            [(12, 10), (13, 8), (14, 6)],
            (10, 21),
            (4, 13),
            [10, 12, 14, 16, 18, 20],
            [4, 6, 8, 10, 12],
            [(10, 4, 12, 13), (12, 4, 13, 10), (13, 4, 14, 8), (14, 4, 21, 6)],
            (20, 6, "PR #462 (20,6)", C_PR462),
        ),
        (
            "A3. barenco_tof_3 (frozen 16T sig, 80 chains, 81.50 GB LRAT, Clause-1-free)",
            [(13, 16), (14, 14), (15, 12), (16, 10), (17, 8)],
            (11, 25),
            (6, 18),
            [12, 14, 16, 18, 20, 22, 24],
            [6, 8, 10, 12, 14, 16, 18],
            [
                (11, 6, 13, 18),
                (13, 6, 14, 16),
                (14, 6, 15, 14),
                (15, 6, 16, 12),
                (16, 6, 17, 10),
                (17, 6, 25, 8),
            ],
            (24, 8, "PR #462 (24,8)", C_PR462),
        ),
    ]

    for idx, (title, pts, (xmin, xmax), (ymin, ymax), xticks, yticks, unsat_boxes, ref_pt) in enumerate(
        exact_specs
    ):
        y0 = 108 + idx * 210
        sx, sy = draw_axes(
            lines,
            85,
            y0,
            520,
            146,
            xmin=xmin,
            xmax=xmax,
            ymin=ymin,
            ymax=ymax,
            xlabel="CNOT Count (CX)" if idx == 2 else "",
            ylabel="DAG T-Depth",
            title=title,
            xticks=xticks,
            yticks=yticks,
        )
        for bx0, by0, bx1, by1 in unsat_boxes:
            lines.append(
                f'<rect x="{sx(bx0):.1f}" y="{sy(by1):.1f}" width="{sx(bx1)-sx(bx0):.1f}" '
                f'height="{sy(by0)-sy(by1):.1f}" fill="{C_UNSAT}" opacity="0.82"/>'
            )
        stair = []
        for i, (cxv, tdv) in enumerate(pts):
            if i == 0:
                stair.append((cxv, ymax))
            stair.append((cxv, tdv))
            if i + 1 < len(pts):
                stair.append((pts[i + 1][0], tdv))
            else:
                stair.append((xmax, tdv))
        lines.append(
            f'<polyline points="{" ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in stair)}" fill="none" stroke="{C_UNSAT_EDGE}" stroke-width="1.6" stroke-dasharray="4,3"/>'
        )
        lines.append(
            f'<polyline points="{" ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in pts)}" fill="none" stroke="{C_OURS}" stroke-width="2.4"/>'
        )
        for cxv, tdv in pts:
            marker_circle(lines, sx(cxv), sy(tdv), 5.2, C_OURS)
        rx, ry, rlbl, rcol = ref_pt
        if "498" in rlbl:
            marker_diamond(lines, sx(rx), sy(ry), 5.8, rcol)
        else:
            marker_square(lines, sx(rx), sy(ry), 5.2, rcol)
        lines.append(
            f'<text x="{sx(rx)-7:.1f}" y="{sy(ry)-9:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{rcol}">{esc(rlbl)}</text>'
        )
        lines.append(
            f'<text x="{sx(xmin + 0.12*(xmax-xmin)):.1f}" y="{sy(ymin + 0.22*(ymax-ymin)):.1f}" font-family="{FONT}" font-size="10.5" font-weight="700" fill="{C_UNSAT_EDGE}">LRAT UNSAT</text>'
        )

    t5_rows = [
        ("mod5_4 (7T, 2H)", 3, "1 chain"),
        ("gf2^4_mult (39T, 8H)*", 4, "121,581 ch; ceil(39/12)=4"),
        ("mod_mult_55 (17T, 6H)", 6, "25 chains"),
        ("tof_3 (15T, 6H)", 6, "25 chains"),
        ("vbe_adder_3 (23T, 10H)", 7, "3,721 chains"),
        ("barenco_tof_3 (16T, 8H)", 8, "80 chains"),
        ("tof_4 (23T, 10H)", 8, "3,721 chains"),
        ("tof_5 (31T, 14H)", 10, "2.30M chains"),
        ("barenco_tof_4 (24T, 14H)", 12, "1.98M chains"),
    ]
    bx0, by0, bw = 820, 124, 480
    lines.append(
        f'<text x="665" y="102" font-family="{FONT}" font-size="14.5" font-weight="700" fill="{C_TEXT}">B. Theorem 5 (Q_full): 9 Tight Frozen-Signature T-Depth Floors</text>'
    )
    for tv in [0, 2, 4, 6, 8, 10, 12, 14]:
        px = bx0 + tv / 20.5 * bw
        lines.append(
            f'<line x1="{px:.1f}" y1="{by0-8}" x2="{px:.1f}" y2="{by0+len(t5_rows)*54}" stroke="{C_GRID}" stroke-width="1"/>'
        )
        lines.append(
            f'<text x="{px:.1f}" y="{by0+len(t5_rows)*54+18}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">{tv}</text>'
        )
    lines.append(
        f'<text x="{bx0+bw/2-20:.1f}" y="{by0+len(t5_rows)*54+40}" text-anchor="middle" font-family="{FONT}" font-size="12" font-weight="600" fill="{C_TEXT}">Exact Frozen-Signature DAG T-Depth (Floor == Witness, 0 Gap)</text>'
    )

    for idx, (lbl, flr, ch_str) in enumerate(t5_rows):
        yc = by0 + idx * 54 + 22
        lines.append(
            f'<text x="{bx0-10}" y="{yc+4}" text-anchor="end" font-family="{FONT}" font-size="11.2" font-weight="600" fill="{C_TEXT}">{esc(lbl)}</text>'
        )
        w_bar = flr / 20.5 * bw
        lines.append(
            f'<rect x="{bx0:.1f}" y="{yc-13}" width="{w_bar:.1f}" height="26" rx="4" fill="{C_OURS2}" opacity="0.9"/>'
        )
        lines.append(
            f'<line x1="{bx0+w_bar:.1f}" y1="{yc-16}" x2="{bx0+w_bar:.1f}" y2="{yc+16}" stroke="{C_UNSAT_EDGE}" stroke-width="2.6"/>'
        )
        lines.append(
            f'<text x="{bx0+w_bar+9:.1f}" y="{yc+4}" font-family="{FONT}" font-size="10.2" font-weight="700" fill="{C_TEXT}">Td={flr} ({ch_str})</text>'
        )
    lines.append(
        f'<text x="665" y="{by0+len(t5_rows)*54+66}" font-family="{FONT}" font-size="10.2" fill="{C_SUB}">*gf2^4_mult Td=4 also follows directly from ceil(39/12)=4; witness pruned from trade-off suite (PR #498 achieves Td=4 at 138 CX).</text>'
    )

    lines.append("</svg>")
    return "\n".join(lines)


def _parse_svg_dimensions(svg_text: str) -> tuple[int, int]:
    require_exact_str(svg_text, "svg_text", non_empty=True)
    lines = split_lf_lines(svg_text)
    if not lines:
        raise ValueError("SVG text is empty")
    m = _RE_SVG_OPEN_TAG.fullmatch(lines[0])
    if m is None:
        raise ValueError(f"Unexpected SVG root tag: {lines[0]!r}")
    w = parse_bounded_int_str(m.group(1), "svg_width", max_digits=5, min_value=1, max_value=16384)
    h = parse_bounded_int_str(m.group(2), "svg_height", max_digits=5, min_value=1, max_value=16384)
    vw = parse_bounded_int_str(m.group(3), "svg_vb_width", max_digits=5, min_value=1, max_value=16384)
    vh = parse_bounded_int_str(m.group(4), "svg_vb_height", max_digits=5, min_value=1, max_value=16384)
    if (w, h) != (vw, vh):
        raise ValueError(f"SVG width/height {(w, h)} != viewBox {(vw, vh)}")
    return w, h


def rasterize_svg_to_png_bytes(svg_text: str, stem: str, target_w: int = 1800) -> bytes:
    require_exact_str(svg_text, "svg_text", non_empty=True)
    require_exact_str(stem, "stem", non_empty=True)
    require_exact_int(target_w, "target_w", min_value=64, max_value=8192)
    w, h = _parse_svg_dimensions(svg_text)
    side = max(w, h)
    dy_pad = (side - h) / 2.0
    first_gt = svg_text.find(">")
    end_idx = svg_text.rfind("</svg>")
    if first_gt < 0 or end_idx < first_gt:
        raise ValueError("Malformed SVG structure")
    inner = svg_text[first_gt + 1 : end_idx]
    padded = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{side}" height="{side}" viewBox="0 0 {side} {side}">'
        f'<rect width="{side}" height="{side}" fill="#FFFFFF"/>'
        f'<g transform="translate(0,{dy_pad:.2f})">{inner}</g></svg>'
    )
    with tempfile.TemporaryDirectory(prefix="ct_fig_render_") as td:
        work = Path(td)
        sq_svg = work / f"_sq_{stem}.svg"
        sq_svg.write_bytes(padded.encode("ascii"))
        png_path = work / f"{stem}.png"
        subprocess.run(
            ["qlmanage", "-t", "-s", str(target_w), "-o", str(work), str(sq_svg)],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        ql_out = work / f"{sq_svg.name}.png"
        if not ql_out.exists():
            raise RuntimeError(f"qlmanage did not produce expected output: {ql_out.name}")
        ql_out.replace(png_path)
        target_h = int(round(target_w * h / w))
        subprocess.run(
            ["sips", "-c", str(target_h), str(target_w), str(png_path)],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        opt_path = work / f"_opt_{stem}.png"
        r = subprocess.run(
            [
                "ffmpeg",
                "-y",
                "-loglevel",
                "error",
                "-i",
                str(png_path),
                "-filter_complex",
                "[0:v]split[a][b];[a]palettegen=max_colors=128:reserve_transparent=0[p];[b][p]paletteuse=dither=none",
                "-compression_level",
                "9",
                str(opt_path),
            ],
            capture_output=True,
        )
        if r.returncode == 0 and opt_path.exists() and opt_path.stat().st_size < png_path.stat().st_size:
            opt_path.replace(png_path)
        raw = read_regular_file_bytes(png_path)
    return raw


def render_figure_png_bytes(
    canonical_png_name: str,
    svg_text: str,
) -> bytes:
    require_exact_str(canonical_png_name, "canonical_png_name", non_empty=True)
    require_exact_str(svg_text, "svg_text", non_empty=True)
    stem = canonical_png_name[:-4]
    raw = rasterize_svg_to_png_bytes(svg_text, stem, target_w=1800)
    if len(raw) > MAX_PUBLISHED_PNG_BYTES:
        raw = rasterize_svg_to_png_bytes(svg_text, stem, target_w=1440)
    if len(raw) > MAX_PUBLISHED_PNG_BYTES:
        raise ValueError(
            f"{canonical_png_name} exceeds {MAX_PUBLISHED_PNG_BYTES} bytes ({len(raw)} bytes)"
        )
    validate_png_bytes(raw, canonical_png_name)
    return raw


def _collect_protected_repo_inodes(repo_root: Path) -> frozenset[tuple[int, int]]:
    safe_root = resolve_safe_posix_path(repo_root, allow_missing_leaf=False)
    inodes: set[tuple[int, int]] = set()
    for rel in EXPECTED_REPO_FILES:
        st = os.lstat(safe_root / rel)
        inodes.add((st.st_dev, st.st_ino))
    return frozenset(inodes)


def _select_figures(figure_arg: str | None) -> tuple[str, ...]:
    if figure_arg is None:
        return CANONICAL_PNG_NAMES
    require_exact_str(figure_arg, "figure", non_empty=True)
    if figure_arg == "all":
        return CANONICAL_PNG_NAMES
    if figure_arg not in FIGURE_ALIASES:
        raise ValueError(
            f"Unknown --figure selector {figure_arg!r}; "
            f"expected one of all, fig1, fig2, fig3, or a canonical figure filename"
        )
    return (FIGURE_ALIASES[figure_arg],)


def resolve_output_plan(
    repo_root: Path,
    *,
    output_dir: str | None,
    output_path: str | None,
    figure: str | None,
) -> dict[str, Any]:
    """APFS inode-based repository output containment & target planner.

    Returns dict with:
      - target_dir: Path (existing or creatable outside repo)
      - create_target_dir: bool
      - in_repo_figures: bool
      - targets: list[tuple[str, str]] mapping (canonical_png_name, output_leaf_name)
    """
    if output_dir is not None and output_path is not None:
        raise ValueError("--output-dir and -o/--output are mutually exclusive")
    if output_dir is not None:
        require_exact_str(output_dir, "output_dir", non_empty=True)
    if output_path is not None:
        require_exact_str(output_path, "output_path", non_empty=True)
    if figure is not None:
        require_exact_str(figure, "figure", non_empty=True)

    safe_repo = resolve_safe_posix_path(repo_root, allow_missing_leaf=False)
    safe_figures = resolve_safe_posix_path(safe_repo / "figures", allow_missing_leaf=False)
    repo_st = os.lstat(safe_repo)
    repo_inode = (repo_st.st_dev, repo_st.st_ino)
    fig_st = os.lstat(safe_figures)
    fig_inode = (fig_st.st_dev, fig_st.st_ino)

    # Case 1: Default (no --output-dir, no -o/--output) -> REPO/figures
    if output_dir is None and output_path is None:
        selected = _select_figures(figure)
        return {
            "target_dir": safe_figures,
            "create_target_dir": False,
            "in_repo_figures": True,
            "targets": [(name, name) for name in selected],
        }

    # Case 2: --output-dir DIR
    if output_dir is not None:
        selected = _select_figures(figure)
        safe_dir = resolve_safe_posix_path(output_dir, allow_missing_leaf=True)
        if safe_dir.exists():
            dir_st = os.lstat(safe_dir)
            if os.path.islink(safe_dir) or not os.path.isdir(safe_dir):
                raise ValueError(f"--output-dir must be a real non-symlink directory: {safe_dir}")
            dir_inode = (dir_st.st_dev, dir_st.st_ino)
            if is_same_or_descendant_inode(safe_dir, repo_inode):
                if dir_inode != fig_inode:
                    raise ValueError(
                        f"Refusing in-repository --output-dir outside figures/: {output_dir!r}"
                    )
                if not directory_has_exact_path_spelling(safe_dir, safe_repo):
                    raise ValueError(
                        f"Case/Unicode alias spelling rejected for in-repository figures/: {output_dir!r}"
                    )
                return {
                    "target_dir": safe_figures,
                    "create_target_dir": False,
                    "in_repo_figures": True,
                    "targets": [(name, name) for name in selected],
                }
            return {
                "target_dir": safe_dir,
                "create_target_dir": False,
                "in_repo_figures": False,
                "targets": [(name, name) for name in selected],
            }
        # Missing leaf directory: parent must exist, be real dir, and be outside REPO
        safe_parent = resolve_safe_posix_path(safe_dir.parent, allow_missing_leaf=False)
        if is_same_or_descendant_inode(safe_parent, repo_inode):
            raise ValueError(
                f"Refusing to create new directory inside repository: {output_dir!r}"
            )
        if not is_clean_filename(safe_dir.name):
            raise ValueError(f"Unsafe directory name for --output-dir: {safe_dir.name!r}")
        return {
            "target_dir": safe_dir,
            "create_target_dir": True,
            "in_repo_figures": False,
            "targets": [(name, name) for name in selected],
        }

    # Case 3: -o / --output PATH
    assert_path = output_path
    if assert_path is None:
        raise ValueError("Missing output path")
    safe_out = resolve_safe_posix_path(assert_path, allow_missing_leaf=True)
    leaf = safe_out.name
    if not is_clean_png_leaf(leaf):
        raise ValueError(
            f"Output path must have a clean lowercase .png leaf filename, got {leaf!r}"
        )
    safe_parent = resolve_safe_posix_path(safe_out.parent, allow_missing_leaf=False)
    parent_st = os.lstat(safe_parent)
    if os.path.islink(safe_parent) or not os.path.isdir(safe_parent):
        raise ValueError(f"Output parent is not a real directory: {safe_parent}")
    parent_inode = (parent_st.st_dev, parent_st.st_ino)

    in_repo = is_same_or_descendant_inode(safe_parent, repo_inode)
    if in_repo:
        if parent_inode != fig_inode:
            raise ValueError(
                f"Refusing in-repository output outside figures/: {assert_path!r}"
            )
        if not directory_has_exact_path_spelling(safe_parent, safe_repo):
            raise ValueError(
                f"Case/Unicode alias spelling rejected for in-repository directory: {assert_path!r}"
            )
        if leaf not in CANONICAL_PNG_NAMES:
            raise ValueError(
                f"In-repository writes are strictly limited to exact canonical figure filenames "
                f"{CANONICAL_PNG_NAMES}, got {leaf!r}"
            )
        if figure is not None and figure != "all":
            selected = _select_figures(figure)
            if selected != (leaf,):
                raise ValueError(
                    f"--figure {figure!r} conflicts with canonical output filename {leaf!r}"
                )
        return {
            "target_dir": safe_figures,
            "create_target_dir": False,
            "in_repo_figures": True,
            "targets": [(leaf, leaf)],
        }

    # External -o/--output PATH
    if figure is not None:
        if figure == "all":
            raise ValueError("-o/--output writes a single figure and cannot be combined with --figure all")
        canonical = _select_figures(figure)[0]
    elif leaf in CANONICAL_PNG_NAMES:
        canonical = leaf
    else:
        raise ValueError(
            f"-o/--output with custom filename {leaf!r} requires --figure (fig1, fig2, or fig3)"
        )
    return {
        "target_dir": safe_parent,
        "create_target_dir": False,
        "in_repo_figures": False,
        "targets": [(canonical, leaf)],
    }


def _check_external_hardlink_conflicts(
    target_dir: Path,
    target_leaves: list[str],
    protected_inodes: frozenset[tuple[int, int]],
) -> None:
    if not target_dir.exists():
        return
    entries = os.listdir(target_dir)
    for leaf in target_leaves:
        for entry in entries:
            if apfs_spelling_matches(entry, leaf):
                st = os.lstat(target_dir / entry)
                if (st.st_dev, st.st_ino) in protected_inodes:
                    raise ValueError(
                        f"Refusing to overwrite/unlink external hardlink to canonical repository file: "
                        f"{target_dir / entry}"
                    )


def _generate_all_svg_texts(
    repo_root: Path,
    bytes_cache: dict[tuple[int, int], bytes],
) -> dict[str, str]:
    summary, baselines, lbs = load_release_data(repo_root, bytes_cache=bytes_cache)
    return {
        "fig1_tradeoff_frontiers.png": make_fig1_svg(summary),
        "fig2_suite_comparison.png": make_fig2_svg(summary, baselines),
        "fig3_certified_lower_bounds.png": make_fig3_svg(lbs),
    }


def run_check_only(repo_root: Path = REPO) -> int:
    cache: dict[tuple[int, int], bytes] = {}
    report = verify_release_integrity(repo_root, bytes_cache=cache, validate_canonical_pngs=True)
    svg_texts = _generate_all_svg_texts(repo_root, cache)
    for png_name in CANONICAL_PNG_NAMES:
        svg_name = PNG_TO_SVG_NAME[png_name]
        rendered_svg_bytes = svg_texts[png_name].encode("ascii")
        rendered_svg_sha = hashlib.sha256(rendered_svg_bytes).hexdigest()
        pinned_svg_sha = PINNED_CANONICAL_SVG_SHA256[svg_name]
        if rendered_svg_sha != pinned_svg_sha:
            raise ValueError(
                f"Generated SVG {svg_name} SHA-256 mismatch: "
                f"expected {pinned_svg_sha}, got {rendered_svg_sha}"
            )
    print(
        f"CHECK-ONLY PASS: {report['files_verified']} files verified, "
        f"{report['pinned_immutable_verified']} immutable pins verified, "
        f"3 canonical PNGs W3C-validated, 3 canonical SVGs byte-matched, "
        f".zenodo.json={report['zenodo_version']}"
    )
    return 0


def run_generate(
    repo_root: Path = REPO,
    *,
    output_dir: str | None = None,
    output_path: str | None = None,
    figure: str | None = None,
) -> int:
    # 1. Always verify full release integrity & canonical PNG pins FIRST
    cache: dict[tuple[int, int], bytes] = {}
    verify_release_integrity(repo_root, bytes_cache=cache, validate_canonical_pngs=True)

    # 2. Resolve and validate output containment BEFORE rendering
    plan = resolve_output_plan(
        repo_root,
        output_dir=output_dir,
        output_path=output_path,
        figure=figure,
    )
    target_dir: Path = plan["target_dir"]
    in_repo_figures: bool = plan["in_repo_figures"]
    targets: list[tuple[str, str]] = plan["targets"]
    protected_inodes = _collect_protected_repo_inodes(repo_root)

    if not in_repo_figures:
        _check_external_hardlink_conflicts(
            target_dir, [leaf for _, leaf in targets], protected_inodes
        )

    # 3. Generate deterministic SVG texts & verify against pinned SVG hashes
    svg_texts = _generate_all_svg_texts(repo_root, cache)
    for canonical_png, _ in targets:
        svg_name = PNG_TO_SVG_NAME[canonical_png]
        svg_sha = hashlib.sha256(svg_texts[canonical_png].encode("ascii")).hexdigest()
        if svg_sha != PINNED_CANONICAL_SVG_SHA256[svg_name]:
            raise ValueError(f"Generated SVG {svg_name} diverged from pinned SHA-256")

    # 4. Render requested PNG(s) in isolated temp dir and W3C-validate each PNG
    rendered_items: list[tuple[str, bytes]] = []
    mismatched_canonical: list[str] = []
    for canonical_png, out_leaf in targets:
        png_bytes = render_figure_png_bytes(canonical_png, svg_texts[canonical_png])
        rendered_sha = hashlib.sha256(png_bytes).hexdigest()
        if in_repo_figures and rendered_sha != PINNED_CANONICAL_PNG_SHA256[canonical_png]:
            mismatched_canonical.append(
                f"{canonical_png} (rendered={rendered_sha[:16]}, "
                f"pinned={PINNED_CANONICAL_PNG_SHA256[canonical_png][:16]})"
            )
        rendered_items.append((out_leaf, png_bytes))

    # 5. Canonical PNG protection: refuse to overwrite canonical in-repo PNGs if bytes differ
    if in_repo_figures and mismatched_canonical:
        raise ValueError(
            "Rendered PNG bytes differ from pinned canonical SHA-256 on this host: "
            + ", ".join(mismatched_canonical)
            + ". Refusing to overwrite canonical figures/; re-run with "
            "--output-dir DIR or -o/--output PATH outside the repository."
        )

    # 6. Publish atomically via dir_fd + O_CREAT | O_EXCL
    if plan["create_target_dir"]:
        target_dir.mkdir(mode=0o755, exist_ok=False)

    forbidden = frozenset() if in_repo_figures else protected_inodes
    published_paths = publish_files_atomic(
        target_dir,
        rendered_items,
        forbidden_inodes=forbidden,
    )
    for pub_path, (_, payload) in zip(published_paths, rendered_items):
        print(f"Published {pub_path} ({len(payload):,} bytes)")
    return 0


# ---------------------------------------------------------------------------
# Comprehensive built-in self-test (--selftest)
# ---------------------------------------------------------------------------


def _selftest_validators() -> None:
    class _SubInt(int):
        pass

    class _SubStr(str):
        pass

    class _SubBytes(bytes):
        pass

    _expect_error(lambda: require_exact_int(True, "x"), TypeError, "bool rejected as int")
    _expect_error(lambda: require_exact_int(_SubInt(1), "x"), TypeError, "int subclass rejected")
    _expect_error(lambda: require_exact_int(10**5, "x", max_digits=5), ValueError, "max_digits bound")
    _expect_error(lambda: require_exact_bool(1, "b"), TypeError, "int rejected as bool")
    _expect_error(lambda: require_exact_str(_SubStr("a"), "s"), TypeError, "str subclass rejected")
    _expect_error(lambda: require_exact_bytes(bytearray(b"a"), "b"), TypeError, "bytearray rejected")
    _expect_error(lambda: require_exact_bytes(_SubBytes(b"a"), "b"), TypeError, "bytes subclass rejected")
    _expect_error(lambda: require_finite_real(True, "r"), TypeError, "bool rejected as real")
    _expect_error(lambda: require_finite_real(float("nan"), "r"), ValueError, "NaN rejected")
    _expect_error(lambda: require_finite_real(float("inf"), "r"), ValueError, "Inf rejected")
    _expect_error(lambda: parse_bounded_int_str("123456", "n", max_digits=5), ValueError, "int token digits")
    _expect_error(lambda: parse_bounded_decimal_str("123.456", "d", max_digits=5), ValueError, "dec token digits")
    _expect_error(lambda: parse_bounded_fraction_str("1/0", "f"), ValueError, "zero denominator")
    if parse_bounded_fraction_str("-7/4", "f") != (-7, 4):
        raise RuntimeError("parse_bounded_fraction_str valid failed")

    # Optional numpy exact ndarray test (when not under -S)
    try:
        import numpy as np  # type: ignore
    except ImportError:
        pass
    else:
        arr = np.array([1.0, 2.0])
        require_exact_ndarray(arr, "arr", expected_ndim=1)
        _expect_error(
            lambda: require_exact_ndarray(np.ma.masked_array([1.0, 2.0]), "ma"),
            TypeError,
            "MaskedArray rejected",
        )
        _expect_error(
            lambda: require_exact_ndarray(np.array([True, False]), "bool_arr"),
            TypeError,
            "bool ndarray rejected",
        )
        _expect_error(
            lambda: require_finite_real(np.bool_(True), "np_bool"),
            TypeError,
            "np.bool_ rejected as finite real",
        )

    # Strict UTF-8 LF-only & JSON & CSV tests
    _expect_error(lambda: decode_strict_utf8_lf(b"\xef\xbb\xbfhi\n", "bom"), ValueError, "BOM rejected")
    _expect_error(lambda: decode_strict_utf8_lf(b"a\r\nb\n", "crlf"), ValueError, "CRLF rejected")
    _expect_error(lambda: decode_strict_utf8_lf(b"a\x00b\n", "nul"), ValueError, "NUL rejected")
    _expect_error(
        lambda: decode_strict_utf8_lf("a\u2028b\n".encode("utf-8"), "ls"),
        ValueError,
        "U+2028 rejected",
    )
    _expect_error(
        lambda: parse_strict_json('{"a": 1, "a": 2}', "dup"), ValueError, "duplicate JSON key"
    )
    _expect_error(lambda: parse_strict_json('{"a": NaN}', "nan"), ValueError, "JSON NaN rejected")
    _expect_error(lambda: parse_strict_json('{"a": 1} extra', "trail"), ValueError, "JSON trailing")
    _expect_error(lambda: _check_json_depth({"a": [1]}, True), TypeError, "bool max_depth")
    _expect_error(lambda: parse_strict_json("[[[1]]]", "deep", max_depth=2), ValueError, "JSON depth")

    # Strict CSV parser
    hdrs, rows = parse_strict_csv('a,b\n"x,y",1\n"z""w",2\n', "ok.csv", expected_headers=("a", "b"))
    if hdrs != ["a", "b"] or rows != [["x,y", "1"], ['z"w', "2"]]:
        raise RuntimeError("valid CSV parse failed")
    _expect_error(lambda: parse_strict_csv('a,b\nx"y,1\n', "bareq"), ValueError, "CSV bare quote")
    _expect_error(lambda: parse_strict_csv('a,b\n"multi\nline",1\n', "ml"), ValueError, "CSV multiline")
    _expect_error(lambda: parse_strict_csv("a,b\nx\x07,1\n", "ctrl"), ValueError, "CSV control char")
    _expect_error(lambda: parse_strict_csv("a,b\nx\x85,1\n", "c1"), ValueError, "CSV C1 control")
    _expect_error(lambda: parse_strict_csv("a,b\n1,2\n1,2\n", "dup"), ValueError, "CSV dup row")
    _expect_error(
        lambda: parse_strict_csv("a,c\n1,2\n", "hdr", expected_headers=("a", "b")),
        ValueError,
        "CSV bad header",
    )

    # Helper exact-type checks
    _expect_error(lambda: _expect_error("not_callable", ValueError, "x"), TypeError, "_expect_error non-callable")
    _expect_error(lambda: _build_chunk(bytearray(b"IHDR"), b""), TypeError, "_build_chunk bytearray type")
    _expect_error(lambda: _build_test_png(True, 1), TypeError, "_build_test_png bool width")


def _selftest_png_validator() -> None:
    # Valid PNGs across color types 0, 2, 3, 4, 6 and Adam7 interlacing
    valid_rgb = _build_test_png(2, 2, bit_depth=8, color_type=2)
    validate_png_bytes(valid_rgb, "valid_rgb")
    valid_gray = _build_test_png(
        2, 2, bit_depth=8, color_type=0, extra_chunks=[(b"tRNS", struct.pack(">H", 0))]
    )
    validate_png_bytes(valid_gray, "valid_gray")
    valid_idx = _build_test_png(
        2,
        2,
        bit_depth=8,
        color_type=3,
        plte=b"\x00\x00\x00\xff\xff\xff",
        pre_plte_chunks=[
            (b"gAMA", struct.pack(">I", 45455)),
            (b"sRGB", b"\x00"),
            (b"cHRM", struct.pack(">8I", 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000)),
            (b"sBIT", b"\x08\x08\x08"),
            (b"pHYs", struct.pack(">IIB", 2835, 2835, 1)),
        ],
        extra_chunks=[
            (b"tRNS", b"\xff\x80"),
            (b"bKGD", b"\x01"),
            (b"hIST", b"\x00\x01\x00\x02"),
        ],
        post_idat_chunks=[
            (b"tIME", struct.pack(">HBBBBB", 2026, 12, 30, 12, 0, 0)),
        ],
    )
    validate_png_bytes(valid_idx, "valid_idx")
    valid_rgb_icc = bytearray(132)
    valid_rgb_icc[0:4] = struct.pack(">I", 132)
    valid_rgb_icc[16:20] = b"RGB "
    valid_rgb_icc[20:24] = b"XYZ "
    valid_rgb_icc[36:40] = b"acsp"
    validate_png_bytes(
        _build_test_png(
            2,
            2,
            bit_depth=8,
            color_type=2,
            pre_plte_chunks=[(b"iCCP", b"sRGB\x00\x00" + zlib.compress(bytes(valid_rgb_icc)))],
        ),
        "valid_iccp",
    )
    validate_png_bytes(_build_test_png(3, 3, bit_depth=8, color_type=4), "valid_ga")
    validate_png_bytes(_build_test_png(3, 3, bit_depth=8, color_type=6, interlace_method=1), "valid_rgba_adam7")

    # Negative PNG checks
    _expect_error(lambda: validate_png_bytes(bytearray(valid_rgb), "ba"), TypeError, "bytearray PNG")
    _expect_error(lambda: validate_png_bytes(b"not-a-png", "sig"), ValueError, "bad signature")
    # Bad CRC
    bad_crc = bytearray(valid_rgb)
    bad_crc[-1] ^= 0xFF
    _expect_error(lambda: validate_png_bytes(bytes(bad_crc), "crc"), ValueError, "bad CRC32")
    # Unknown critical chunk
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, extra_chunks=[(b"AbCD", b"\x00")]), "unk_crit"
        ),
        ValueError,
        "unknown critical chunk",
    )
    # PLTE after tRNS / bKGD on RGB (color_type 2)
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(
                1, 1, color_type=2, pre_plte_chunks=[(b"tRNS", struct.pack(">HHH", 0, 0, 0))], plte=b"\x00\x00\x00"
            ),
            "trns_before_plte_rgb",
        ),
        ValueError,
        "tRNS before PLTE on RGB",
    )
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(
                1, 1, color_type=2, pre_plte_chunks=[(b"bKGD", struct.pack(">HHH", 0, 0, 0))], plte=b"\x00\x00\x00"
            ),
            "bkgd_before_plte_rgb",
        ),
        ValueError,
        "bKGD before PLTE on RGB",
    )
    # tRNS forbidden on RGBA (color_type 6)
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, color_type=6, extra_chunks=[(b"tRNS", b"\x00")]), "trns_rgba"
        ),
        ValueError,
        "tRNS on RGBA",
    )
    # gAMA == 0 and gAMA after PLTE
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, pre_plte_chunks=[(b"gAMA", struct.pack(">I", 0))]), "gama0"
        ),
        ValueError,
        "gAMA == 0",
    )
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, color_type=3, plte=b"\x00\x00\x00", extra_chunks=[(b"gAMA", struct.pack(">I", 45455))]),
            "gama_after_plte",
        ),
        ValueError,
        "gAMA after PLTE",
    )
    # Bad sRGB, pHYs unit, tIME, bKGD palette index, bad filter byte, trailing bytes
    _expect_error(
        lambda: validate_png_bytes(_build_test_png(1, 1, pre_plte_chunks=[(b"sRGB", b"\x04")]), "srgb4"),
        ValueError,
        "sRGB > 3",
    )
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, pre_plte_chunks=[(b"pHYs", struct.pack(">IIB", 100, 100, 2))]),
            "phys_unit",
        ),
        ValueError,
        "pHYs unit 2",
    )
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, color_type=3, plte=b"\x00\x00\x00", extra_chunks=[(b"bKGD", b"\x01")]),
            "bkgd_oob",
        ),
        ValueError,
        "bKGD palette OOB",
    )
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, post_idat_chunks=[(b"tIME", struct.pack(">HBBBBB", 2026, 2, 30, 0, 0, 0))]),
            "time_feb30",
        ),
        ValueError,
        "tIME Feb 30",
    )
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, color_type=2, scanlines=b"\x05\x00\x00\x00"), "bad_filter"
        ),
        ValueError,
        "invalid PNG filter byte",
    )
    _expect_error(
        lambda: validate_png_bytes(
            _build_test_png(1, 1, trailing_bytes=b"\x00"), "trailing"
        ),
        ValueError,
        "trailing bytes after IEND",
    )


def _selftest_paths_containment_and_publisher() -> None:
    with tempfile.TemporaryDirectory(prefix="ct_fig_selftest_") as td:
        tdp = resolve_safe_posix_path(td)
        # Path resolver negative checks
        f_reg = tdp / "reg.txt"
        f_reg.write_bytes(b"hello\n")
        sym = tdp / "sym_dir"
        sub = tdp / "real_dir"
        sub.mkdir()
        sym.symlink_to(sub)
        fifo = tdp / "pipe.fifo"
        os.mkfifo(fifo)

        _expect_error(lambda: resolve_safe_posix_path(f"{tdp}/"), ValueError, "trailing slash")
        _expect_error(lambda: resolve_safe_posix_path(f"{tdp}/."), ValueError, "trailing /.")
        _expect_error(lambda: resolve_safe_posix_path(f"{tdp}//reg.txt"), ValueError, "double slash")
        _expect_error(lambda: resolve_safe_posix_path(f"{f_reg}/../reg.txt"), ValueError, "file/../")
        _expect_error(lambda: resolve_safe_posix_path(f"{sym}/../reg.txt"), ValueError, "sym/../")
        _expect_error(lambda: resolve_safe_posix_path(f"{tdp}/.git/HEAD"), ValueError, ".git component")
        _expect_error(lambda: resolve_safe_posix_path(f"{tdp}/.GIT/HEAD"), ValueError, ".GIT component")
        _expect_error(lambda: read_regular_file_bytes(fifo), ValueError, "FIFO read rejected")
        _expect_error(lambda: read_regular_file_bytes(sym), ValueError, "symlink read rejected")

        # Containment negative checks
        _expect_error(
            lambda: resolve_output_plan(REPO, output_dir=None, output_path=str(REPO / "README.md"), figure="fig1"),
            ValueError,
            "-o README.md rejected",
        )
        _expect_error(
            lambda: resolve_output_plan(REPO, output_dir=None, output_path=str(REPO / "figures/extra.png"), figure="fig1"),
            ValueError,
            "-o figures/extra.png rejected",
        )
        _expect_error(
            lambda: resolve_output_plan(REPO, output_dir=str(REPO / "verification"), output_path=None, figure=None),
            ValueError,
            "--output-dir verification rejected",
        )
        _expect_error(
            lambda: resolve_output_plan(
                REPO,
                output_dir=None,
                output_path=str(REPO / "figures/FIG1_TRADEOFF_FRONTIERS.png"),
                figure="fig1",
            ),
            ValueError,
            "case alias in-repo filename rejected",
        )
        # External hardlink to canonical PNG rejected
        hl_dir = tdp / "hl_test"
        hl_dir.mkdir()
        canon_png = REPO / "figures/fig1_tradeoff_frontiers.png"
        ext_hl = hl_dir / "fig1_tradeoff_frontiers.png"
        try:
            os.link(canon_png, ext_hl)
        except OSError:
            pass
        else:
            prot = _collect_protected_repo_inodes(REPO)
            _expect_error(
                lambda: _check_external_hardlink_conflicts(hl_dir, ["fig1_tradeoff_frontiers.png"], prot),
                ValueError,
                "external hardlink to canonical PNG rejected",
            )
            ext_hl.unlink()

        # Atomic publisher: spelling-only APFS alias cleanup preserves unrelated hardlink retain.txt
        pub_dir = tdp / "pub_alias"
        pub_dir.mkdir()
        orig_file = pub_dir / "FIG1.PNG"
        orig_file.write_bytes(b"old-payload")
        retain = pub_dir / "retain.txt"
        os.link(orig_file, retain)
        publish_files_atomic(pub_dir, [("fig1.png", b"new-payload")])
        entries = set(os.listdir(pub_dir))
        if "fig1.png" not in entries or "retain.txt" not in entries:
            raise RuntimeError(f"Expected fig1.png and retain.txt, got {entries}")
        if (pub_dir / "fig1.png").read_bytes() != b"new-payload":
            raise RuntimeError("fig1.png content mismatch after alias publish")
        if retain.read_bytes() != b"old-payload":
            raise RuntimeError("retain.txt hardlink was unexpectedly altered")

        # _fsync_dir_fd errnos: EINVAL/ENOTSUP/EOPNOTSUPP tolerated, EIO fails
        for ok_errno in _UNSUPPORTED_DIR_FSYNC_ERRNOS:
            with mock.patch("os.fsync", side_effect=OSError(ok_errno, "unsupported")):
                _fsync_dir_fd(0)
        with mock.patch("os.fsync", side_effect=OSError(errno.EIO, "disk I/O error")):
            _expect_error(lambda: _fsync_dir_fd(0), OSError, "dir fsync EIO propagates")

        # Fault test 1: Persistent os.replace fault on 2nd target -> rollback uses link/unlink fallback
        pub_fb = tdp / "pub_fb"
        pub_fb.mkdir()
        (pub_fb / "a.png").write_bytes(b"orig-a")
        (pub_fb / "b.png").write_bytes(b"orig-b")
        real_replace = os.replace
        call_count = {"n": 0}

        def flaky_replace(src: Any, dst: Any, **kw: Any) -> None:
            call_count["n"] += 1
            if call_count["n"] == 1:
                return real_replace(src, dst, **kw)
            raise OSError(errno.EIO, "injected persistent replace fault")

        with mock.patch("os.replace", side_effect=flaky_replace):
            _expect_error(
                lambda: publish_files_atomic(pub_fb, [("a.png", b"new-a"), ("b.png", b"new-b")]),
                OSError,
                "replace fault rolls back via link/unlink fallback",
            )
        if (pub_fb / "a.png").read_bytes() != b"orig-a" or (pub_fb / "b.png").read_bytes() != b"orig-b":
            raise RuntimeError("Rollback link/unlink fallback did not restore originals")
        if sorted(os.listdir(pub_fb)) != ["a.png", "b.png"]:
            raise RuntimeError(f"Leftover temp/backup after rollback: {os.listdir(pub_fb)}")

        # Fault test 2: Commit dir_fd fsync EIO + rollback dir_fd fsync EIO -> chained OSError from orig_exc
        pub_fsync = tdp / "pub_fsync"
        pub_fsync.mkdir()
        (pub_fsync / "a.png").write_bytes(b"orig-a")
        real_fsync = os.fsync
        dir_fd_seen: set[int] = set()

        def fail_dir_fsync(fd: int) -> None:
            st = os.fstat(fd)
            if os.path.isdir(f"/dev/fd/{fd}") or (st.st_mode & 0o170000) == 0o040000:
                dir_fd_seen.add(fd)
                raise OSError(errno.EIO, "injected dir fsync EIO")
            return real_fsync(fd)

        with mock.patch("os.fsync", side_effect=fail_dir_fsync):
            exc = _expect_error(
                lambda: publish_files_atomic(pub_fsync, [("a.png", b"new-a")]),
                OSError,
                "commit+rollback dir fsync failure chains OSError",
            )
            if exc.__cause__ is None:
                raise RuntimeError("Rollback OSError did not chain original exception via __cause__")
        if (pub_fsync / "a.png").read_bytes() != b"orig-a":
            raise RuntimeError("Commit dir fsync failure did not roll back a.png")

        # Fault test 3: Post-commit cleanup transient os.unlink retry succeeds without reverting target
        pub_retry = tdp / "pub_retry"
        pub_retry.mkdir()
        (pub_retry / "a.png").write_bytes(b"orig-a")
        real_unlink = os.unlink
        unlink_attempts = {"n": 0}

        def transient_unlink(path: Any, **kw: Any) -> None:
            unlink_attempts["n"] += 1
            if unlink_attempts["n"] <= 2:
                raise OSError(errno.EBUSY, "transient busy")
            return real_unlink(path, **kw)

        with mock.patch("os.unlink", side_effect=transient_unlink):
            publish_files_atomic(pub_retry, [("a.png", b"committed-a")])
        if (pub_retry / "a.png").read_bytes() != b"committed-a":
            raise RuntimeError("Committed target lost during cleanup retry")
        if sorted(os.listdir(pub_retry)) != ["a.png"]:
            raise RuntimeError(f"Backup not cleaned on 3rd attempt: {os.listdir(pub_retry)}")

        # Fault test 4: Persistent post-commit os.unlink failure reports leftover backup without reverting target
        pub_left = tdp / "pub_left"
        pub_left.mkdir()
        (pub_left / "a.png").write_bytes(b"orig-a")
        with mock.patch("os.unlink", side_effect=OSError(errno.EPERM, "persistent unlink fail")):
            exc = _expect_error(
                lambda: publish_files_atomic(pub_left, [("a.png", b"committed-a")]),
                OSError,
                "persistent post-commit cleanup error reported",
            )
            if ".bak" not in str(exc):
                raise RuntimeError(f"Cleanup OSError did not name leftover backup: {exc}")
        if (pub_left / "a.png").read_bytes() != b"committed-a":
            raise RuntimeError("Post-commit cleanup failure must NEVER revert committed target")


def run_selftest() -> int:
    _selftest_validators()
    _selftest_png_validator()
    _selftest_paths_containment_and_publisher()
    run_check_only(REPO)
    print("SELFTEST PASS: scripts/generate_figures.py")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Verify or generate publication figures for clifford-t-cnot-tdepth-tradeoffs."
    )
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Verify release integrity, canonical PNGs, and deterministic SVGs without writing files",
    )
    ap.add_argument(
        "--selftest",
        action="store_true",
        help="Run built-in validator, PNG, containment, and atomic publisher self-tests",
    )
    ap.add_argument(
        "--output-dir",
        type=str,
        default=None,
        help="Output directory for rendered PNG figures (outside repo if non-identical to canonical pins)",
    )
    ap.add_argument(
        "-o",
        "--output",
        type=str,
        default=None,
        help="Single output PNG file path (outside repo if non-identical to canonical pins)",
    )
    ap.add_argument(
        "--figure",
        type=str,
        default=None,
        help="Figure selector: all, fig1, fig2, fig3, or canonical filename",
    )
    args = ap.parse_args()

    if args.selftest:
        return run_selftest()
    if args.check_only:
        return run_check_only(REPO)
    return run_generate(
        REPO,
        output_dir=args.output_dir,
        output_path=args.output,
        figure=args.figure,
    )


if __name__ == "__main__":
    sys.exit(main())

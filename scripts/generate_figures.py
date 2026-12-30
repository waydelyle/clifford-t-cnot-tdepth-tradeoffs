#!/usr/bin/env python3
"""Generate 3 publication-grade vector SVG and optimized PNG figures from
data/CIRCUIT_SUMMARY.json, data/BASELINES.json, and data/LOWER_BOUNDS_MASTER.json.
Zero em/en dashes; every PNG <= 150 KB.
"""
from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path
from typing import List, Tuple

REPO = Path(__file__).resolve().parent.parent
FIG_DIR = REPO / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

SUMMARY = json.loads((REPO / "data/CIRCUIT_SUMMARY.json").read_text())
BASELINES = json.loads((REPO / "data/BASELINES.json").read_text())
LBS = json.loads((REPO / "data/LOWER_BOUNDS_MASTER.json").read_text())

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


def esc(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def svg_header(w: int, h: int, title: str, subtitle: str) -> List[str]:
    return [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        f'<rect width="{w}" height="{h}" fill="#FFFFFF"/>',
        f'<text x="36" y="38" font-family="{FONT}" font-size="21" font-weight="700" fill="{C_TEXT}">{esc(title)}</text>',
        f'<text x="36" y="60" font-family="{FONT}" font-size="12.5" fill="{C_SUB}">{esc(subtitle)}</text>',
    ]


def draw_axes(
    lines: List[str],
    x0: float, y0: float, pw: float, ph: float,
    xmin: float, xmax: float, ymin: float, ymax: float,
    xlabel: str, ylabel: str, title: str,
    xticks: List[float], yticks: List[float],
) -> Tuple:
    def sx(v: float) -> float:
        return x0 + (v - xmin) / (xmax - xmin) * pw

    def sy(v: float) -> float:
        return y0 + ph - (v - ymin) / (ymax - ymin) * ph

    lines.append(f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{pw:.1f}" height="{ph:.1f}" fill="#F8FAFC" stroke="#CBD5E1" stroke-width="1.2"/>')
    lines.append(f'<text x="{x0:.1f}" y="{y0 - 11:.1f}" font-family="{FONT}" font-size="14.5" font-weight="700" fill="{C_TEXT}">{esc(title)}</text>')

    for xv in xticks:
        px = sx(xv)
        lines.append(f'<line x1="{px:.1f}" y1="{y0:.1f}" x2="{px:.1f}" y2="{y0 + ph:.1f}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(f'<text x="{px:.1f}" y="{y0 + ph + 18:.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">{int(xv)}</text>')
    for yv in yticks:
        py = sy(yv)
        lines.append(f'<line x1="{x0:.1f}" y1="{py:.1f}" x2="{x0 + pw:.1f}" y2="{py:.1f}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(f'<text x="{x0 - 8:.1f}" y="{py + 4:.1f}" text-anchor="end" font-family="{FONT}" font-size="11" fill="{C_SUB}">{int(yv)}</text>')

    lines.append(f'<line x1="{x0:.1f}" y1="{y0 + ph:.1f}" x2="{x0 + pw:.1f}" y2="{y0 + ph:.1f}" stroke="#64748B" stroke-width="1.4"/>')
    lines.append(f'<line x1="{x0:.1f}" y1="{y0:.1f}" x2="{x0:.1f}" y2="{y0 + ph:.1f}" stroke="#64748B" stroke-width="1.4"/>')
    if xlabel:
        lines.append(f'<text x="{x0 + pw / 2:.1f}" y="{y0 + ph + 38:.1f}" text-anchor="middle" font-family="{FONT}" font-size="12" font-weight="600" fill="{C_TEXT}">{esc(xlabel)}</text>')
    lines.append(
        f'<text x="{x0 - 42:.1f}" y="{y0 + ph / 2:.1f}" text-anchor="middle" font-family="{FONT}" '
        f'font-size="12" font-weight="600" fill="{C_TEXT}" transform="rotate(-90 {x0 - 42:.1f} {y0 + ph / 2:.1f})">{esc(ylabel)}</text>'
    )
    return sx, sy


def marker_circle(lines: List[str], x: float, y: float, r: float, fill: str, stroke: str = "#FFFFFF") -> None:
    lines.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>')


def marker_diamond(lines: List[str], x: float, y: float, r: float, fill: str) -> None:
    pts = f"{x:.1f},{y-r:.1f} {x+r:.1f},{y:.1f} {x:.1f},{y+r:.1f} {x-r:.1f},{y:.1f}"
    lines.append(f'<polygon points="{pts}" fill="{fill}" stroke="#FFFFFF" stroke-width="1.3"/>')


def marker_square(lines: List[str], x: float, y: float, r: float, fill: str) -> None:
    lines.append(f'<rect x="{x-r:.1f}" y="{y-r:.1f}" width="{2*r:.1f}" height="{2*r:.1f}" fill="{fill}" stroke="#FFFFFF" stroke-width="1.3"/>')


def marker_triangle(lines: List[str], x: float, y: float, r: float, fill: str) -> None:
    pts = f"{x:.1f},{y-r:.1f} {x+r:.1f},{y+r:.1f} {x-r:.1f},{y+r:.1f}"
    lines.append(f'<polygon points="{pts}" fill="{fill}" stroke="#FFFFFF" stroke-width="1.3"/>')


def make_fig1() -> Path:
    W, H = 1360, 960
    lines = svg_header(
        W, H,
        "Non-Dominated Exact Clifford+T (CX, T, Td) Trade-Off Curves vs Public Baselines",
        "Pruned 115-circuit suite (zero-ancilla, arbitrary-input, exact phase +1) vs math0 PR #498/#462/#454, qopt, and Tokens for Progress",
    )

    # Dedicated clean single-row legend bar below subtitle (zero overlap with title or panels)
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
        lines.append(f'<text x="{cx + 10}" y="{cy + 4}" font-family="{FONT}" font-size="11.5" fill="{C_TEXT}">{esc(lbl)}</text>')

    # --- Panel A: mod_mult_55 (n=9) ---
    sx, sy = draw_axes(
        lines, 85, 134, 560, 320,
        xmin=25, xmax=62, ymin=4, ymax=21,
        xlabel="CNOT Count (CX)", ylabel="DAG T-Depth",
        title="A. mod_mult_55 (n=9): -19.5% CX vs PR #498 at Td=6 & 28-CX Min",
        xticks=[25, 30, 35, 40, 45, 50, 55, 60], yticks=[5, 8, 11, 14, 17, 20],
    )
    y_wall = sy(6.0)
    lines.append(f'<rect x="{sx(25):.1f}" y="{y_wall:.1f}" width="{sx(62)-sx(25):.1f}" height="{sy(4)-y_wall:.1f}" fill="{C_UNSAT}" opacity="0.65"/>')
    lines.append(f'<line x1="{sx(25):.1f}" y1="{y_wall:.1f}" x2="{sx(62):.1f}" y2="{y_wall:.1f}" stroke="{C_UNSAT_EDGE}" stroke-width="1.5" stroke-dasharray="6,4"/>')
    lines.append(f'<text x="{sx(43.5):.1f}" y="{sy(4.8):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="600" fill="{C_UNSAT_EDGE}">Thm 5: Td &lt;= 5 impossible for 17-label 6-H signature</text>')

    mm_pts = sorted(SUMMARY["benchmarks"]["mod_mult_55"]["circuits"], key=lambda p: p["cx"])
    lines.append(f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in mm_pts)}" fill="none" stroke="{C_OURS}" stroke-width="2.5"/>')
    mm_off = [(28, 11, -6, -11), (29, 10, 8, -7), (30, 9, 8, -2), (31, 7, -42, 4), (33, 6, -4, -12)]
    for p, (_, _, dx, dy) in zip(mm_pts, mm_off):
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.8, C_OURS)
        lines.append(f'<text x="{sx(p["cx"])+dx:.1f}" y="{sy(p["td_dag"])+dy:.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_OURS}">({p["cx"]},{p["td_dag"]})</text>')

    marker_diamond(lines, sx(41), sy(6), 6.5, C_PR498)
    lines.append(f'<text x="{sx(41)+8:.1f}" y="{sy(6)-10:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_PR498}">PR #498 (41, 17T, Td=6)</text>')
    marker_square(lines, sx(59), sy(6), 5.8, C_PR462)
    lines.append(f'<text x="{sx(59)-6:.1f}" y="{sy(6)-25:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR462}">PR #462 (59, 17T, Td=6)</text>')
    marker_triangle(lines, sx(37), sy(14), 6.2, C_PR454)
    lines.append(f'<text x="{sx(37)+9:.1f}" y="{sy(14)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR454}">PR #454 (37, 17T, Td=14)</text>')
    marker_diamond(lines, sx(39), sy(19), 6.2, C_QOPT)
    lines.append(f'<text x="{sx(39)+9:.1f}" y="{sy(19)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_QOPT}">qopt (39, 35T, Td=19)</text>')
    marker_circle(lines, sx(46), sy(11), 5.0, C_TFP)
    lines.append(f'<text x="{sx(46)+8:.1f}" y="{sy(11)+4:.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_TFP}">TfP (46, 18T, Td=11)</text>')
    # -19.5% callout vs PR #498
    lines.append(f'<line x1="{sx(40.2):.1f}" y1="{sy(8.1):.1f}" x2="{sx(33.8):.1f}" y2="{sy(8.1):.1f}" stroke="{C_PR498}" stroke-width="1.4" stroke-dasharray="3,2"/>')
    lines.append(f'<text x="{sx(37.5):.1f}" y="{sy(8.6):.1f}" text-anchor="middle" font-family="{FONT}" font-size="10.5" font-weight="700" fill="{C_PR498}">-19.5% vs #498</text>')

    # --- Panel B: vbe_adder_3 (n=10, 8 surviving points) ---
    sx, sy = draw_axes(
        lines, 755, 134, 560, 320,
        xmin=25, xmax=58, ymin=5, ymax=18,
        xlabel="CNOT Count (CX)", ylabel="DAG T-Depth",
        title="B. vbe_adder_3 (n=10): -15.4% CX & -1 Td vs PR #498",
        xticks=[25, 30, 35, 40, 45, 50, 55], yticks=[6, 8, 10, 12, 14, 16, 18],
    )
    y_vbe = sy(7.0)
    lines.append(f'<rect x="{sx(25):.1f}" y="{y_vbe:.1f}" width="{sx(58)-sx(25):.1f}" height="{sy(5)-y_vbe:.1f}" fill="{C_UNSAT}" opacity="0.65"/>')
    lines.append(f'<line x1="{sx(25):.1f}" y1="{y_vbe:.1f}" x2="{sx(58):.1f}" y2="{y_vbe:.1f}" stroke="{C_UNSAT_EDGE}" stroke-width="1.5" stroke-dasharray="6,4"/>')
    lines.append(f'<text x="{sx(41.5):.1f}" y="{sy(5.7):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="600" fill="{C_UNSAT_EDGE}">Thm 5: Td &lt;= 6 impossible for 23-T signature</text>')

    vbe_pts = SUMMARY["benchmarks"]["vbe_adder_3"]["circuits"]
    vbe_23 = sorted([p for p in vbe_pts if p["t"] == 23], key=lambda p: p["cx"])
    vbe_24 = sorted([p for p in vbe_pts if p["t"] == 24], key=lambda p: p["cx"])
    lines.append(f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in vbe_23)}" fill="none" stroke="{C_OURS}" stroke-width="2.4"/>')
    lines.append(f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in vbe_24)}" fill="none" stroke="{C_OURS2}" stroke-width="2.0" stroke-dasharray="5,3"/>')
    for p in vbe_23:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.4, C_OURS)
    for p in vbe_24:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.0, C_OURS2)
    lines.append(f'<text x="{sx(34)+9:.1f}" y="{sy(8)+3:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(34, 23T, Td=8)</text>')
    lines.append(f'<text x="{sx(33)+9:.1f}" y="{sy(9)-3:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_OURS}">(33, 23T, Td=9)</text>')
    lines.append(f'<text x="{sx(32.5):.1f}" y="{sy(12.2):.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_OURS2}">(28, 24T, Td=14)</text>')
    lines.append(f'<line x1="{sx(32.2):.1f}" y1="{sy(12.4):.1f}" x2="{sx(28.4):.1f}" y2="{sy(13.8):.1f}" stroke="{C_OURS2}" stroke-width="1" stroke-dasharray="2,2"/>')

    marker_diamond(lines, sx(39), sy(10), 6.5, C_PR498)
    lines.append(f'<text x="{sx(39)+9:.1f}" y="{sy(10)+4:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_PR498}">PR #498 (39, 23T, Td=10)</text>')
    marker_diamond(lines, sx(35), sy(16), 6.0, C_PR498)
    lines.append(f'<text x="{sx(35)+9:.1f}" y="{sy(16)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR498}">PR #498 (35, 23T, Td=16)</text>')
    marker_square(lines, sx(55), sy(9), 5.8, C_PR462)
    lines.append(f'<text x="{sx(55)-6:.1f}" y="{sy(9)-10:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR462}">PR #462 (55, 23T, Td=9)</text>')
    marker_diamond(lines, sx(28), sy(15), 6.0, C_QOPT)
    lines.append(f'<text x="{sx(28)+8:.1f}" y="{sy(15)-8:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_QOPT}">qopt (28, 24T, Td=15)</text>')

    # --- Panel C: tof_5 (n=9) ---
    sx, sy = draw_axes(
        lines, 85, 550, 560, 320,
        xmin=22, xmax=59, ymin=7, ymax=26,
        xlabel="CNOT Count (CX)", ylabel="DAG T-Depth",
        title="C. tof_5 (n=9): -46.4% CX vs PR #462 & Exact Td=10 Floor",
        xticks=[24, 30, 36, 42, 48, 54, 58], yticks=[8, 10, 14, 18, 22, 26],
    )
    y_t5 = sy(10.0)
    lines.append(f'<rect x="{sx(22):.1f}" y="{y_t5:.1f}" width="{sx(59)-sx(22):.1f}" height="{sy(7)-y_t5:.1f}" fill="{C_UNSAT}" opacity="0.65"/>')
    lines.append(f'<line x1="{sx(22):.1f}" y1="{y_t5:.1f}" x2="{sx(59):.1f}" y2="{y_t5:.1f}" stroke="{C_UNSAT_EDGE}" stroke-width="1.5" stroke-dasharray="6,4"/>')
    lines.append(f'<text x="{sx(40.5):.1f}" y="{sy(8.1):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="600" fill="{C_UNSAT_EDGE}">Thm 5: Td &lt;= 9 impossible for 31-T, 14-H signature (2.30M chains)</text>')

    t5_pts = sorted(SUMMARY["benchmarks"]["tof_5"]["circuits"], key=lambda p: p["cx"])
    lines.append(f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in t5_pts)}" fill="none" stroke="{C_OURS}" stroke-width="2.4"/>')
    for p in t5_pts:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 5.4, C_OURS)
    lines.append(f'<text x="{sx(24)+8:.1f}" y="{sy(18)-6:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(24, 31T, Td=18)</text>')
    lines.append(f'<text x="{sx(30)+8:.1f}" y="{sy(10)-8:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(30, 31T, Td=10)</text>')
    marker_diamond(lines, sx(24), sy(24), 6.2, C_QOPT)
    lines.append(f'<text x="{sx(24)+9:.1f}" y="{sy(24)+4:.1f}" font-family="{FONT}" font-size="10.8" font-weight="600" fill="{C_QOPT}">qopt (24, 31T, Td=24)</text>')
    marker_square(lines, sx(56), sy(10), 6.0, C_PR462)
    lines.append(f'<text x="{sx(56)-6:.1f}" y="{sy(10)-11:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.8" font-weight="600" fill="{C_PR462}">PR #462 (56, 31T, Td=10)</text>')
    lines.append(f'<line x1="{sx(55):.1f}" y1="{sy(13.2):.1f}" x2="{sx(31.5):.1f}" y2="{sy(13.2):.1f}" stroke="{C_PR462}" stroke-width="1.3" stroke-dasharray="3,2"/>')
    lines.append(f'<text x="{sx(43.2):.1f}" y="{sy(13.8):.1f}" text-anchor="middle" font-family="{FONT}" font-size="11" font-weight="700" fill="{C_PR462}">-26 CX (-46.4%) at Td=10</text>')

    # --- Panel D: csla_mux_3 (n=15, 16 surviving points) ---
    sx, sy = draw_axes(
        lines, 755, 550, 560, 320,
        xmin=55, xmax=390, ymin=6, ymax=42,
        xlabel="CNOT Count (CX)", ylabel="DAG T-Depth",
        title="D. csla_mux_3 (n=15): 16 Surviving Low-CX Trade-Off Points",
        xticks=[60, 120, 180, 240, 300, 360], yticks=[8, 14, 20, 26, 32, 38],
    )
    cs_pts = SUMMARY["benchmarks"]["csla_mux_3"]["circuits"]
    cs_39 = sorted([p for p in cs_pts if p["t"] == 39], key=lambda p: p["cx"])
    cs_hi = sorted([p for p in cs_pts if p["t"] > 39], key=lambda p: p["cx"])
    lines.append(f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in cs_39)}" fill="none" stroke="{C_OURS}" stroke-width="2.3"/>')
    lines.append(f'<polyline points="{" ".join(f"{sx(p["cx"]):.1f},{sy(p["td_dag"]):.1f}" for p in cs_hi)}" fill="none" stroke="{C_OURS2}" stroke-width="2.0" stroke-dasharray="5,3"/>')
    for p in cs_39:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 4.6, C_OURS)
    for p in cs_hi:
        marker_circle(lines, sx(p["cx"]), sy(p["td_dag"]), 4.4, C_OURS2)
    lines.append(f'<text x="{sx(98)+10:.1f}" y="{sy(12)+4:.1f}" font-family="{FONT}" font-size="10.8" font-weight="700" fill="{C_OURS}">(98, 39T, Td=12)</text>')
    lines.append(f'<text x="{sx(118):.1f}" y="{sy(18.5):.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_OURS2}">(64, 48T, Td=15) [Quarl: 63 CX, no Td]</text>')
    lines.append(f'<line x1="{sx(116):.1f}" y1="{sy(18.1):.1f}" x2="{sx(67):.1f}" y2="{sy(15.2):.1f}" stroke="{C_OURS2}" stroke-width="1" stroke-dasharray="2,2"/>')
    marker_diamond(lines, sx(64), sy(28), 6.2, C_QOPT)
    lines.append(f'<text x="{sx(108):.1f}" y="{sy(28)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_QOPT}">qopt (64, 64T, Td=28)</text>')
    marker_triangle(lines, sx(86), sy(39), 6.2, C_PR454)
    lines.append(f'<text x="{sx(86)+10:.1f}" y="{sy(39)+4:.1f}" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{C_PR454}">PR #454 (86, 39T, Td=39)</text>')
    marker_circle(lines, sx(169), sy(34), 5.0, C_TFP)
    lines.append(f'<text x="{sx(169)+9:.1f}" y="{sy(34)+4:.1f}" font-family="{FONT}" font-size="10.2" font-weight="600" fill="{C_TFP}">TfP (169, 40T, Td=34)</text>')
    marker_square(lines, sx(374), sy(9), 6.0, C_PR462)
    lines.append(f'<text x="{sx(374)-6:.1f}" y="{sy(9)-11:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.8" font-weight="600" fill="{C_PR462}">PR #462 (374, 39T, Td=9)</text>')

    lines.append("</svg>")
    svg_path = FIG_DIR / "fig1_tradeoff_frontiers.svg"
    svg_path.write_text("\n".join(lines), encoding="ascii")
    return svg_path


def make_fig2() -> Path:
    W, H = 1360, 760
    lines = svg_header(
        W, H,
        "16-Benchmark Comparison vs Best Public (T, Td) Comparators and qopt Unitary",
        "Honest recomputed CNOT cuts vs math0 PR #498 (where present) or PR #462 (left) and 16/16 T-depth cuts vs qopt unitary (right)",
    )

    benches = list(SUMMARY["benchmarks"].keys())
    y_top, row_h = 122, 36
    x_lbl = 148

    # Panel A
    ax0, aw = 160, 445
    lines.append(f'<text x="{ax0}" y="102" font-family="{FONT}" font-size="14" font-weight="700" fill="{C_TEXT}">A. CNOT Cut vs Best Public Comparator (PR #498 / PR #462)</text>')
    for pct in [0, 15, 30, 45, 60]:
        px = ax0 + pct / 82.0 * aw
        lines.append(f'<line x1="{px:.1f}" y1="{y_top-8}" x2="{px:.1f}" y2="{y_top+16*row_h}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(f'<text x="{px:.1f}" y="{y_top+16*row_h+18}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">-{pct}%</text>')
    lines.append(f'<text x="{ax0+aw/2:.1f}" y="{y_top+16*row_h+38}" text-anchor="middle" font-family="{FONT}" font-size="11.5" font-weight="600" fill="{C_TEXT}">CNOT Reduction at &lt;= T and &lt;= Td (Solid = Direct Win, Gray = Trade-Off)</text>')

    # Panel B
    bx0, bw = 790, 445
    lines.append(f'<text x="{bx0}" y="102" font-family="{FONT}" font-size="14" font-weight="700" fill="{C_TEXT}">B. DAG T-Depth Cut vs qopt Unitary (16/16 Strict Sweep)</text>')
    for pct in [0, 15, 30, 45, 60]:
        px = bx0 + pct / 88.0 * bw
        lines.append(f'<line x1="{px:.1f}" y1="{y_top-8}" x2="{px:.1f}" y2="{y_top+16*row_h}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(f'<text x="{px:.1f}" y="{y_top+16*row_h+18}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">-{pct}%</text>')
    lines.append(f'<text x="{bx0+bw/2:.1f}" y="{y_top+16*row_h+38}" text-anchor="middle" font-family="{FONT}" font-size="11.5" font-weight="600" fill="{C_TEXT}">DAG T-Depth Reduction vs qopt at &lt;= CX and &lt;= T (%)</text>')

    # Explicit honest comparator selection per benchmark (using PR #498 where present, else PR #462)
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
        info = SUMMARY["benchmarks"][b]
        fr = info["circuits"]
        qopt = BASELINES["benchmarks"][b]["qopt_unitary"]
        tag, c_cx, c_t, c_td = comp_map[b]

        lines.append(f'<text x="{x_lbl}" y="{yc+4}" text-anchor="end" font-family="{FONT}" font-size="11.5" font-weight="600" fill="{C_TEXT}">{esc(b)}</text>')

        dom = [p for p in fr if p["cx"] <= c_cx and p["t"] <= c_t and p["td_dag"] <= c_td and (p["cx"], p["t"], p["td_dag"]) != (c_cx, c_t, c_td)]
        if dom:
            best = min(dom, key=lambda p: (p["cx"], p["td_dag"]))
            pct = (c_cx - best["cx"]) / c_cx * 100.0
            bw_bar = max(4.0, pct / 82.0 * aw)
            col = C_PR498 if tag == "#498" else C_OURS
            lines.append(f'<rect x="{ax0:.1f}" y="{yc-9}" width="{bw_bar:.1f}" height="18" rx="3" fill="{col}"/>')
            extra = f', Td {c_td}->{best["td_dag"]}' if best["td_dag"] < c_td else ""
            if best["t"] < c_t:
                extra += f', {best["t"]}T vs {c_t}T'
            note = f'-{pct:.1f}% vs {tag} ({c_cx}->{best["cx"]} CX{extra})'
            lines.append(f'<text x="{ax0+bw_bar+6:.1f}" y="{yc+4}" font-family="{FONT}" font-size="10.0" fill="{C_TEXT}">{esc(note)}</text>')
        else:
            best = min(fr, key=lambda p: (p["cx"], p["td_dag"]))
            pct = (c_cx - best["cx"]) / c_cx * 100.0
            bw_bar = max(4.0, min(pct, 68.0) / 82.0 * aw)
            lines.append(f'<rect x="{ax0:.1f}" y="{yc-9}" width="{bw_bar:.1f}" height="18" rx="3" fill="#CBD5E1" stroke="{C_SUB}" stroke-dasharray="3,2"/>')
            note = f'low-CX ({best["cx"]},{best["t"]}T,Td={best["td_dag"]}) vs {tag} ({c_cx},{c_t}T,Td={c_td})'
            lines.append(f'<text x="{ax0+bw_bar+6:.1f}" y="{yc+4}" font-family="{FONT}" font-size="9.6" fill="{C_SUB}">{esc(note)}</text>')

        domq = [p for p in fr if p["cx"] <= qopt["cx"] and p["t"] <= qopt["t"] and p["td_dag"] <= qopt["td_dag"] and (p["cx"], p["t"], p["td_dag"]) != (qopt["cx"], qopt["t"], qopt["td_dag"])]
        if domq:
            bestq = min(domq, key=lambda p: (p["td_dag"], p["cx"], p["t"]))
            pctq = (qopt["td_dag"] - bestq["td_dag"]) / qopt["td_dag"] * 100.0
            cx_diff = qopt["cx"] - bestq["cx"]
            bw_bar = max(4.0, pctq / 88.0 * bw)
            lines.append(f'<rect x="{bx0:.1f}" y="{yc-9}" width="{bw_bar:.1f}" height="18" rx="3" fill="{C_OURS2}"/>')
            extra = f', -{cx_diff} CX' if cx_diff > 0 else ""
            if bestq["t"] < qopt["t"]:
                extra += f', -{qopt["t"]-bestq["t"]} T'
            noteq = f'-{pctq:.1f}% Td ({qopt["td_dag"]}->{bestq["td_dag"]}{extra})'
            lines.append(f'<text x="{bx0+bw_bar+6:.1f}" y="{yc+4}" font-family="{FONT}" font-size="10.0" fill="{C_TEXT}">{esc(noteq)}</text>')

    lines.append("</svg>")
    svg_path = FIG_DIR / "fig2_suite_comparison.svg"
    svg_path.write_text("\n".join(lines), encoding="ascii")
    return svg_path


def make_fig3() -> Path:
    W, H = 1360, 745
    lines = svg_header(
        W, H,
        "Machine-Checked LRAT Exact 2D Frontiers & Theorem 5 T-Depth Floors",
        "530 LRAT UNSAT proofs (485 stream-checked + 45 stored-file checked, 96.49 GB; 105 any-Td proofs Clause-1-free) + Q_full flag enumeration",
    )

    exact_specs = [
        (
            "A1. mod5_4 (2-H, <=7T exact, 2.15 GB LRAT; TfP achieved (10,7,4))",
            [(10, 4), (11, 3)], (8, 15), (2, 6), [8, 9, 10, 11, 12, 13, 14, 15], [2, 3, 4, 5, 6],
            [(8, 2, 10, 6), (10, 2, 11, 4), (11, 2, 15, 3)],
            (13, 3, "PR #498 (13,3)", C_PR498),
        ),
        (
            "A2. tof_3 (frozen 15T sig, 25 chains, 12.48 GB LRAT, Clause-1-free)",
            [(12, 10), (13, 8), (14, 6)], (10, 21), (4, 13), [10, 12, 14, 16, 18, 20], [4, 6, 8, 10, 12],
            [(10, 4, 12, 13), (12, 4, 13, 10), (13, 4, 14, 8), (14, 4, 21, 6)],
            (20, 6, "PR #462 (20,6)", C_PR462),
        ),
        (
            "A3. barenco_tof_3 (frozen 16T sig, 80 chains, 81.50 GB LRAT, Clause-1-free)",
            [(13, 16), (14, 14), (15, 12), (16, 10), (17, 8)], (11, 25), (6, 18), [12, 14, 16, 18, 20, 22, 24], [6, 8, 10, 12, 14, 16, 18],
            [(11, 6, 13, 18), (13, 6, 14, 16), (14, 6, 15, 14), (15, 6, 16, 12), (16, 6, 17, 10), (17, 6, 25, 8)],
            (24, 8, "PR #462 (24,8)", C_PR462),
        ),
    ]

    for idx, (title, pts, (xmin, xmax), (ymin, ymax), xticks, yticks, unsat_boxes, ref_pt) in enumerate(exact_specs):
        y0 = 108 + idx * 210
        sx, sy = draw_axes(
            lines, 85, y0, 520, 146,
            xmin=xmin, xmax=xmax, ymin=ymin, ymax=ymax,
            xlabel="CNOT Count (CX)" if idx == 2 else "",
            ylabel="DAG T-Depth",
            title=title, xticks=xticks, yticks=yticks,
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
        lines.append(f'<polyline points="{" ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in stair)}" fill="none" stroke="{C_UNSAT_EDGE}" stroke-width="1.6" stroke-dasharray="4,3"/>')
        lines.append(f'<polyline points="{" ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in pts)}" fill="none" stroke="{C_OURS}" stroke-width="2.4"/>')
        for cxv, tdv in pts:
            marker_circle(lines, sx(cxv), sy(tdv), 5.2, C_OURS)
        rx, ry, rlbl, rcol = ref_pt
        marker_diamond(lines, sx(rx), sy(ry), 5.8, rcol) if "498" in rlbl else marker_square(lines, sx(rx), sy(ry), 5.2, rcol)
        lines.append(f'<text x="{sx(rx)-7:.1f}" y="{sy(ry)-9:.1f}" text-anchor="end" font-family="{FONT}" font-size="10.5" font-weight="600" fill="{rcol}">{esc(rlbl)}</text>')
        lines.append(f'<text x="{sx(xmin + 0.12*(xmax-xmin)):.1f}" y="{sy(ymin + 0.22*(ymax-ymin)):.1f}" font-family="{FONT}" font-size="10.5" font-weight="700" fill="{C_UNSAT_EDGE}">LRAT UNSAT</text>')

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
    lines.append(f'<text x="665" y="102" font-family="{FONT}" font-size="14.5" font-weight="700" fill="{C_TEXT}">B. Theorem 5 (Q_full): 9 Tight Frozen-Signature T-Depth Floors</text>')
    for tv in [0, 2, 4, 6, 8, 10, 12, 14]:
        px = bx0 + tv / 20.5 * bw
        lines.append(f'<line x1="{px:.1f}" y1="{by0-8}" x2="{px:.1f}" y2="{by0+len(t5_rows)*54}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(f'<text x="{px:.1f}" y="{by0+len(t5_rows)*54+18}" text-anchor="middle" font-family="{FONT}" font-size="11" fill="{C_SUB}">{tv}</text>')
    lines.append(f'<text x="{bx0+bw/2-20:.1f}" y="{by0+len(t5_rows)*54+40}" text-anchor="middle" font-family="{FONT}" font-size="12" font-weight="600" fill="{C_TEXT}">Exact Frozen-Signature DAG T-Depth (Floor == Witness, 0 Gap)</text>')

    for idx, (lbl, flr, ch_str) in enumerate(t5_rows):
        yc = by0 + idx * 54 + 22
        lines.append(f'<text x="{bx0-10}" y="{yc+4}" text-anchor="end" font-family="{FONT}" font-size="11.2" font-weight="600" fill="{C_TEXT}">{esc(lbl)}</text>')
        w_bar = flr / 20.5 * bw
        lines.append(f'<rect x="{bx0:.1f}" y="{yc-13}" width="{w_bar:.1f}" height="26" rx="4" fill="{C_OURS2}" opacity="0.9"/>')
        lines.append(f'<line x1="{bx0+w_bar:.1f}" y1="{yc-16}" x2="{bx0+w_bar:.1f}" y2="{yc+16}" stroke="{C_UNSAT_EDGE}" stroke-width="2.6"/>')
        lines.append(f'<text x="{bx0+w_bar+9:.1f}" y="{yc+4}" font-family="{FONT}" font-size="10.2" font-weight="700" fill="{C_TEXT}">Td={flr} ({ch_str})</text>')
    lines.append(f'<text x="665" y="{by0+len(t5_rows)*54+66}" font-family="{FONT}" font-size="10.2" fill="{C_SUB}">*gf2^4_mult Td=4 also follows directly from ceil(39/12)=4; witness pruned from trade-off suite (PR #498 achieves Td=4 at 138 CX).</text>')

    lines.append("</svg>")
    svg_path = FIG_DIR / "fig3_certified_lower_bounds.svg"
    svg_path.write_text("\n".join(lines), encoding="ascii")
    return svg_path


def rasterize_svg(svg_path: Path, target_w: int = 1600) -> Path:
    txt = svg_path.read_text(encoding="ascii")
    m = re.search(r'width="(\d+)" height="(\d+)" viewBox="0 0 (\d+) (\d+)"', txt)
    assert m is not None
    w, h = int(m.group(1)), int(m.group(2))
    side = max(w, h)
    dy_pad = (side - h) / 2.0
    first_gt = txt.find(">")
    inner = txt[first_gt + 1 : txt.rfind("</svg>")]
    padded = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{side}" height="{side}" viewBox="0 0 {side} {side}">'
        f'<rect width="{side}" height="{side}" fill="#FFFFFF"/>'
        f'<g transform="translate(0,{dy_pad:.2f})">{inner}</g></svg>'
    )
    sq_svg = svg_path.with_name("_sq_" + svg_path.name)
    sq_svg.write_text(padded, encoding="ascii")
    png_path = svg_path.with_suffix(".png")
    subprocess.run(
        ["qlmanage", "-t", "-s", str(target_w), "-o", str(svg_path.parent), str(sq_svg)],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    ql_out = svg_path.parent / (sq_svg.name + ".png")
    ql_out.replace(png_path)
    sq_svg.unlink()
    target_h = int(round(target_w * h / w))
    subprocess.run(
        ["sips", "-c", str(target_h), str(target_w), str(png_path)],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    # Palette-optimize PNG via ffmpeg (zero-dither 128-color indexed PNG) so crisp high-res figures stay <= 150 KB
    opt_path = svg_path.with_name("_opt_" + png_path.name)
    r = subprocess.run(
        [
            "ffmpeg", "-y", "-loglevel", "error", "-i", str(png_path),
            "-filter_complex", "[0:v]split[a][b];[a]palettegen=max_colors=128:reserve_transparent=0[p];[b][p]paletteuse=dither=none",
            "-compression_level", "9", str(opt_path),
        ],
        capture_output=True,
    )
    if r.returncode == 0 and opt_path.exists() and opt_path.stat().st_size < png_path.stat().st_size:
        opt_path.replace(png_path)
    elif opt_path.exists():
        opt_path.unlink()
    return png_path


def main() -> None:
    for fn in (make_fig1, make_fig2, make_fig3):
        svg_p = fn()
        png_p = rasterize_svg(svg_p, target_w=1800)
        sz = png_p.stat().st_size
        if sz > 150_000:
            png_p = rasterize_svg(svg_p, target_w=1440)
            sz = png_p.stat().st_size
        print(f"Generated {svg_p.name} -> {png_p.name} ({sz:,} bytes)")
        assert sz <= 150_000, f"{png_p.name} exceeds 150 KB ({sz} bytes)"


if __name__ == "__main__":
    main()

"""Figure 2: Peaucellier's straight-line linkage (L=17, r=10 from Examples.lean)
vs. folded-rhombus counterexample when C != P is dropped (OC·OP = 81 != 189).
"""

from __future__ import annotations

LABELS = {
    "zh": {
        "aria": "双联对照图：(a) 杆长 17 与 10 的波塞利耶直线机构，OC=9、OP=21、乘积 189；(b) 去掉 C≠P 前提后菱形压扁使 C 与 P 重合，乘积变为 81",
        "a_title": "(a) 正常波塞利耶单元（L=17, r=10）",
        "b_title": "(b) 去掉 C ≠ P：菱形压扁反例",
        "a_stat": "OC = 9，OP = 21 ⇒ OC·OP = 189 = 17²−10²",
        "b_stat": "C = P = (9, 0) ⇒ OC·OP = 9×9 = 81 ≠ 189",
        "line_lbl": "直线轨迹",
        "same_len": "所有杆长仍严格为 17 与 10",
        "folded": "A-C-B 与 A-P-B 重叠",
        "a_note": "附加杆 QC=OQ 迫使 C 走圆 ⇒ P 沿竖直线移动",
        "b_note": "未排除 C=P 时，公式 OC·OP = L²−r² 直接失效",
    },
    "en": {
        "aria": "Two-panel comparison: (a) valid Peaucellier linkage with L=17, r=10 giving OC·OP=189; (b) folded rhombus counterexample with C=P giving OC·OP=81",
        "a_title": "(a) Valid Peaucellier cell (L=17, r=10)",
        "b_title": "(b) Dropping C ≠ P: folded rhombus",
        "a_stat": "OC = 9, OP = 21 ⇒ OC·OP = 189 = 17²−10²",
        "b_stat": "C = P = (9, 0) ⇒ OC·OP = 9×9 = 81 ≠ 189",
        "line_lbl": "straight line",
        "same_len": "All bar lengths remain 17 and 10",
        "folded": "A-C-B, A-P-B coincide",
        "a_note": "Extra bar QC=OQ guides C on a circle ⇒ P traces a line",
        "b_note": "Without C ≠ P, the inversion product OC·OP = L²−r² fails",
    },
}


def render(lang: str = "zh") -> str:
    if lang not in LABELS:
        raise ValueError(f"unsupported lang: {lang!r}")
    t = LABELS[lang]

    w, h = 740, 312
    halo = 'paint-order="stroke" stroke="#fffdf4" stroke-width="3.2"'

    # Map math coordinates [0..22] x [-9..9] into panel (a) [36..340] x [62..246]
    # Scale s = 11.2 px/unit
    def map_a(x: float, y: float) -> tuple[float, float]:
        return 56.0 + x * 11.2, 162.0 - y * 10.0

    def map_b(x: float, y: float) -> tuple[float, float]:
        return 442.0 + x * 11.2, 162.0 - y * 10.0

    O = (0.0, 0.0)
    A = (15.0, 8.0)
    B = (15.0, -8.0)
    C = (9.0, 0.0)
    P = (21.0, 0.0)
    Q = (4.5, 0.0)

    pO, pA, pB, pC, pP, pQ = [map_a(*pt) for pt in (O, A, B, C, P, Q)]
    bO, bA, bB, bC = [map_b(*pt) for pt in (O, A, B, C)]

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        f'role="img" aria-label="{t["aria"]}" '
        'font-family="Georgia,Songti SC,STSong,Noto Serif CJK SC,serif" '
        'stroke-linejoin="round" stroke-linecap="round">',
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#fbf8ef"/>',
        f'<text x="188" y="24" font-size="14.5" fill="#302e28" font-weight="600" text-anchor="middle">{t["a_title"]}</text>',
        f'<text x="552" y="24" font-size="14.5" fill="#a63426" font-weight="600" text-anchor="middle">{t["b_title"]}</text>',
        '<rect x="20" y="38" width="336" height="236" rx="4" fill="#fffdf4" stroke="#cfc5b0" stroke-width="1.3"/>',
        '<rect x="384" y="38" width="336" height="236" rx="4" fill="#fffdf4" stroke="#d8b9b0" stroke-width="1.3"/>',
        f'<text x="188" y="296" font-size="13" fill="#544b42" text-anchor="middle">{t["a_note"]}</text>',
        f'<text x="552" y="296" font-size="13" fill="#544b42" text-anchor="middle">{t["b_note"]}</text>',
    ]

    # === PANEL (a): VALID PEAUCELLIER CELL ===
    # Guiding circle centered at Q through O and C
    r_q = 4.5 * 11.2
    lines.append(f'<circle cx="{pQ[0]:.1f}" cy="{pQ[1]:.1f}" r="{r_q:.1f}" fill="#e6f0ef" fill-opacity="0.35" stroke="#2d5a6b" stroke-width="1.3" stroke-dasharray="4,3"/>')
    # Straight line locus through P
    lines.append(f'<line x1="{pP[0]:.1f}" y1="68" x2="{pP[0]:.1f}" y2="248" stroke="#a63426" stroke-width="2.1" stroke-dasharray="6,3"/>')
    # Collinear axis O-C-P
    lines.append(f'<line x1="{pO[0]:.1f}" y1="{pO[1]:.1f}" x2="{pP[0]:.1f}" y2="{pP[1]:.1f}" stroke="#b9a88a" stroke-width="1.2" stroke-dasharray="3,3"/>')
    # Rhombus fill
    lines.append(f'<polygon points="{pA[0]:.1f},{pA[1]:.1f} {pC[0]:.1f},{pC[1]:.1f} {pB[0]:.1f},{pB[1]:.1f} {pP[0]:.1f},{pP[1]:.1f}" fill="#e3cf9b" fill-opacity="0.22" stroke="none"/>')
    # Long bars OA, OB (length 17)
    lines.append(f'<line x1="{pO[0]:.1f}" y1="{pO[1]:.1f}" x2="{pA[0]:.1f}" y2="{pA[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    lines.append(f'<line x1="{pO[0]:.1f}" y1="{pO[1]:.1f}" x2="{pB[0]:.1f}" y2="{pB[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    # Rhombus bars AC, BC, AP, BP (length 10)
    for u, v in ((pA, pC), (pB, pC), (pA, pP), (pB, pP)):
        lines.append(f'<line x1="{u[0]:.1f}" y1="{u[1]:.1f}" x2="{v[0]:.1f}" y2="{v[1]:.1f}" stroke="#a63426" stroke-width="2.1"/>')
    # Extra bar QC
    lines.append(f'<line x1="{pQ[0]:.1f}" y1="{pQ[1]:.1f}" x2="{pC[0]:.1f}" y2="{pC[1]:.1f}" stroke="#302e28" stroke-width="1.8"/>')

    # Joints in (a)
    for pt, lbl, dx, dy, col in (
        (pO, "O", -13, 5, "#302e28"),
        (pQ, "Q", 0, 17, "#2d5a6b"),
        (pA, "A", 2, -10, "#302e28"),
        (pB, "B", 2, 17, "#302e28"),
        (pC, "C", 0, -11, "#2d5a6b"),
        (pP, "P", 14, 5, "#a63426"),
    ):
        r = 4.4 if lbl in ("O", "C", "P") else 3.8
        lines.append(f'<circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="{r}" fill="{col}" stroke="#fffdf4" stroke-width="1.3"/>')
        lines.append(f'<text x="{pt[0]+dx:.1f}" y="{pt[1]+dy:.1f}" font-size="13" fill="{col}" font-style="italic" font-weight="600" text-anchor="middle" {halo}>{lbl}</text>')

    lines.append(f'<text x="122" y="106" font-size="11.5" fill="#2d5a6b" font-weight="600" text-anchor="middle" {halo}>17</text>')
    lines.append(f'<text x="268" y="114" font-size="11.5" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>10</text>')
    lines.append(f'<text x="294" y="262" font-size="11" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>{t["line_lbl"]}</text>')
    lines.append(f'<text x="188" y="58" font-size="12" fill="#302e28" font-weight="600" text-anchor="middle">{t["a_stat"]}</text>')

    # === PANEL (b): FOLDED RHOMBUS COUNTEREXAMPLE (C = P) ===
    lines.append(f'<line x1="{bO[0]:.1f}" y1="{bO[1]:.1f}" x2="{bC[0]+60:.1f}" y2="{bC[1]:.1f}" stroke="#cfc5b0" stroke-width="1.2" stroke-dasharray="3,3"/>')
    # Long bars OA, OB (length 17)
    lines.append(f'<line x1="{bO[0]:.1f}" y1="{bO[1]:.1f}" x2="{bA[0]:.1f}" y2="{bA[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    lines.append(f'<line x1="{bO[0]:.1f}" y1="{bO[1]:.1f}" x2="{bB[0]:.1f}" y2="{bB[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    # Doubled overlapping short bars AC/AP and BC/BP (draw slightly double-stroked to show coincidence!)
    for u, v in ((bA, bC), (bB, bC)):
        lines.append(f'<line x1="{u[0]:.1f}" y1="{u[1]:.1f}" x2="{v[0]:.1f}" y2="{v[1]:.1f}" stroke="#a63426" stroke-width="4.4" stroke-opacity="0.28"/>')
        lines.append(f'<line x1="{u[0]:.1f}" y1="{u[1]:.1f}" x2="{v[0]:.1f}" y2="{v[1]:.1f}" stroke="#a63426" stroke-width="2.0"/>')

    # Highlight C = P coincidence ring
    lines.append(f'<circle cx="{bC[0]:.1f}" cy="{bC[1]:.1f}" r="9.5" fill="none" stroke="#a63426" stroke-width="1.5" stroke-dasharray="3,2"/>')
    for pt, lbl, dx, dy, col in (
        (bO, "O", -13, 5, "#302e28"),
        (bA, "A", 4, -10, "#302e28"),
        (bB, "B", 13, 5, "#302e28"),
        (bC, "C = P", 34, 5, "#a63426"),
    ):
        r = 4.6 if lbl.startswith("C") else 3.9
        lines.append(f'<circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="{r}" fill="{col}" stroke="#fffdf4" stroke-width="1.3"/>')
        lines.append(f'<text x="{pt[0]+dx:.1f}" y="{pt[1]+dy:.1f}" font-size="13" fill="{col}" font-style="italic" font-weight="600" text-anchor="middle" {halo}>{lbl}</text>')

    lines.append(f'<text x="506" y="106" font-size="11.5" fill="#2d5a6b" font-weight="600" text-anchor="middle" {halo}>17</text>')
    lines.append(f'<text x="564" y="114" font-size="11.5" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>10</text>')
    lines.append(f'<text x="648" y="188" font-size="10.8" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>{t["folded"]}</text>')
    lines.append(f'<text x="488" y="258" font-size="11.5" fill="#7a6352" text-anchor="middle">{t["same_len"]}</text>')
    lines.append(f'<text x="552" y="58" font-size="12" fill="#a63426" font-weight="600" text-anchor="middle">{t["b_stat"]}</text>')

    lines.append("</svg>\n")
    return "\n".join(lines)

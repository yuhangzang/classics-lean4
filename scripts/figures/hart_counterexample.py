"""Figure 3: Hart's crossed antiparallelogram (a=26, b=40 from Examples.lean)
vs. ordinary 3x4 rectangle counterexample when not_parallelogram is dropped (25/4 != 7/4).
"""

from __future__ import annotations

LABELS = {
    "zh": {
        "aria": "双联对照图：(a) 哈特反平行四边形四根杆交叉连接，中点 O、C′、P、O′ 共线且乘积恒定；(b) 去掉交叉前提后杆长 3,4,3,4 围成矩形，中点不共线且乘积为 25/4 而非 7/4",
        "a_title": "(a) 哈特反平行四边形（a=26, b=40）",
        "b_title": "(b) 去掉交叉前提：3×4 矩形反例",
        "a_stat": "四中点共线：OC′·OP = ¼(40²−26²) = 231",
        "b_stat": "中点不共线：OC′·OP = 25/4 ≠ 7/4",
        "col_lbl": "O, C′, P, O′ 恒共线",
        "tri_lbl": "O, C′, P 构成三角形",
        "a_note": "四杆交叉时，按同一比例 t 分割的四点恒共线且反演成立",
        "b_note": "同样四杆展成普通平行四边形，共线与反演乘积同时失效",
    },
    "en": {
        "aria": "Two-panel comparison: (a) Hart crossed antiparallelogram with collinear midpoints O, C', P, O'; (b) uncrossed 3x4 rectangle counterexample where OC'·OP = 25/4 instead of 7/4",
        "a_title": "(a) Hart’s antiparallelogram (a=26, b=40)",
        "b_title": "(b) Dropping crossedness: 3×4 rectangle",
        "a_stat": "Collinear midpoints: OC′·OP = ¼(40²−26²) = 231",
        "b_stat": "Not collinear: OC′·OP = 25/4 ≠ 7/4",
        "col_lbl": "O, C′, P, O′ collinear",
        "tri_lbl": "O, C′, P form a triangle",
        "a_note": "Crossed bars keep O, C′, P, O′ collinear with constant product",
        "b_note": "Uncrossed into a rectangle, both collinearity and product fail",
    },
}


def render(lang: str = "zh") -> str:
    if lang not in LABELS:
        raise ValueError(f"unsupported lang: {lang!r}")
    t = LABELS[lang]

    w, h = 740, 312
    halo = 'paint-order="stroke" stroke="#fffdf4" stroke-width="3.2"'

    # Panel (a): exact Hart coordinates A=(-11,24), B=(-21,0), C=(11,24), D=(21,0)
    # Scale: x in [-21,21] -> 188 + x*6.0; y in [0,24] -> 232 - y*5.5
    def map_a(x: float, y: float) -> tuple[float, float]:
        return 188.0 + x * 6.0, 232.0 - y * 5.6

    A = map_a(-11, 24)
    B = map_a(-21, 0)
    C = map_a(11, 24)
    D = map_a(21, 0)
    O = map_a(-16, 12)
    Cp = map_a(-5, 12)
    P = map_a(5, 12)
    Op = map_a(16, 12)

    # Panel (b): exact 3x4 rectangle A=(0,0), B=(3,0), C=(3,4), D=(0,4)
    # Center around x=552, y=166; scale 44 px/unit in x, 36 px/unit in y
    def map_b(x: float, y: float) -> tuple[float, float]:
        return 486.0 + x * 44.0, 238.0 - y * 36.0

    rA = map_b(0, 0)
    rB = map_b(3, 0)
    rC = map_b(3, 4)
    rD = map_b(0, 4)
    rO = map_b(1.5, 0)
    rCp = map_b(3, 2)
    rP = map_b(0, 2)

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
        f'<text x="188" y="58" font-size="12" fill="#302e28" font-weight="600" text-anchor="middle">{t["a_stat"]}</text>',
        f'<text x="552" y="58" font-size="12" fill="#a63426" font-weight="600" text-anchor="middle">{t["b_stat"]}</text>',
    ]

    # === PANEL (a): HART'S ANTIPARALLELOGRAM ===
    # Crossed long bars AD, CB (length b=40)
    lines.append(f'<line x1="{A[0]:.1f}" y1="{A[1]:.1f}" x2="{D[0]:.1f}" y2="{D[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    lines.append(f'<line x1="{C[0]:.1f}" y1="{C[1]:.1f}" x2="{B[0]:.1f}" y2="{B[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    # Short bars AB, CD (length a=26)
    lines.append(f'<line x1="{A[0]:.1f}" y1="{A[1]:.1f}" x2="{B[0]:.1f}" y2="{B[1]:.1f}" stroke="#8b6f5c" stroke-width="2.3"/>')
    lines.append(f'<line x1="{C[0]:.1f}" y1="{C[1]:.1f}" x2="{D[0]:.1f}" y2="{D[1]:.1f}" stroke="#8b6f5c" stroke-width="2.3"/>')
    # Collinear line through O, C', P, O'
    lines.append(f'<line x1="48" y1="{O[1]:.1f}" x2="328" y2="{O[1]:.1f}" stroke="#a63426" stroke-width="2.0" stroke-dasharray="5,3"/>')

    # Hinges A, B, C, D
    for pt, lbl, dx, dy in ((A, "A", -10, -8), (B, "B", -12, 13), (C, "C", 10, -8), (D, "D", 12, 13)):
        lines.append(f'<circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="3.8" fill="#302e28" stroke="#fffdf4" stroke-width="1.2"/>')
        lines.append(f'<text x="{pt[0]+dx:.1f}" y="{pt[1]+dy:.1f}" font-size="12.5" fill="#544b42" font-style="italic" font-weight="600" text-anchor="middle">{lbl}</text>')

    # Collinear points O, C', P, O'
    for pt, lbl, dy in ((O, "O", -11), (Cp, "C′", -11), (P, "P", -11), (Op, "O′", -11)):
        lines.append(f'<circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="4.6" fill="#a63426" stroke="#fffdf4" stroke-width="1.3"/>')
        lines.append(f'<text x="{pt[0]:.1f}" y="{pt[1]+dy:.1f}" font-size="13" fill="#a63426" font-style="italic" font-weight="700" text-anchor="middle" {halo}>{lbl}</text>')

    lines.append(f'<text x="188" y="258" font-size="11.5" fill="#a63426" font-weight="600" text-anchor="middle">{t["col_lbl"]}</text>')

    # === PANEL (b): 3x4 RECTANGLE COUNTEREXAMPLE ===
    # Triangle O-C'-P shaded
    lines.append(f'<polygon points="{rO[0]:.1f},{rO[1]:.1f} {rCp[0]:.1f},{rCp[1]:.1f} {rP[0]:.1f},{rP[1]:.1f}" fill="#f6d7cb" fill-opacity="0.45" stroke="none"/>')
    # Rectangle bars: short AB, CD (3) and long AD, CB (4)
    lines.append(f'<line x1="{rA[0]:.1f}" y1="{rA[1]:.1f}" x2="{rB[0]:.1f}" y2="{rB[1]:.1f}" stroke="#8b6f5c" stroke-width="2.3"/>')
    lines.append(f'<line x1="{rC[0]:.1f}" y1="{rC[1]:.1f}" x2="{rD[0]:.1f}" y2="{rD[1]:.1f}" stroke="#8b6f5c" stroke-width="2.3"/>')
    lines.append(f'<line x1="{rA[0]:.1f}" y1="{rA[1]:.1f}" x2="{rD[0]:.1f}" y2="{rD[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    lines.append(f'<line x1="{rC[0]:.1f}" y1="{rC[1]:.1f}" x2="{rB[0]:.1f}" y2="{rB[1]:.1f}" stroke="#2d5a6b" stroke-width="2.3"/>')
    # Segments OC' and OP (both length 5/2)
    lines.append(f'<line x1="{rO[0]:.1f}" y1="{rO[1]:.1f}" x2="{rCp[0]:.1f}" y2="{rCp[1]:.1f}" stroke="#a63426" stroke-width="2.1" stroke-dasharray="4,2.5"/>')
    lines.append(f'<line x1="{rO[0]:.1f}" y1="{rO[1]:.1f}" x2="{rP[0]:.1f}" y2="{rP[1]:.1f}" stroke="#a63426" stroke-width="2.1" stroke-dasharray="4,2.5"/>')

    for pt, lbl, dx, dy in ((rA, "A", -12, 12), (rB, "B", 12, 12), (rC, "C", 12, -8), (rD, "D", -12, -8)):
        lines.append(f'<circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="3.8" fill="#302e28" stroke="#fffdf4" stroke-width="1.2"/>')
        lines.append(f'<text x="{pt[0]+dx:.1f}" y="{pt[1]+dy:.1f}" font-size="12.5" fill="#544b42" font-style="italic" font-weight="600" text-anchor="middle">{lbl}</text>')

    for pt, lbl, dx, dy in ((rO, "O", 0, 18), (rCp, "C′", 15, 5), (rP, "P", -14, 5)):
        lines.append(f'<circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="4.6" fill="#a63426" stroke="#fffdf4" stroke-width="1.3"/>')
        lines.append(f'<text x="{pt[0]+dx:.1f}" y="{pt[1]+dy:.1f}" font-size="13" fill="#a63426" font-style="italic" font-weight="700" text-anchor="middle" {halo}>{lbl}</text>')

    # Side lengths and 5/2 labels
    lines.append(f'<text x="552" y="86" font-size="11.5" fill="#8b6f5c" font-weight="600" text-anchor="middle">a = 3</text>')
    lines.append(f'<text x="462" y="132" font-size="11.5" fill="#2d5a6b" font-weight="600" text-anchor="middle">b = 4</text>')
    lines.append(f'<text x="505" y="213" font-size="11.2" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>5/2</text>')
    lines.append(f'<text x="599" y="213" font-size="11.2" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>5/2</text>')
    lines.append(f'<text x="552" y="150" font-size="10.4" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>{t["tri_lbl"]}</text>')

    lines.append("</svg>\n")
    return "\n".join(lines)

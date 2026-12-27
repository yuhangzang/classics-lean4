"""Figure 1: Circle inversion theorem (circle through O -> straight line)
and how three linkages in Kempe (1877) grow out of inversion and antiparallelograms.
"""

from __future__ import annotations

import math

LABELS = {
    "zh": {
        "aria": "双联示意图：(a) 圆反演把经过反演中心 O 的圆映成一条严格直线；(b) 肯普 1877 年三套连杆的统一结构脉络",
        "a_title": "(a) 圆反演：过原点的圆映成直线",
        "b_title": "(b) 本篇形式化的三套连杆",
        "inv_circle": "反演圆（半径 R）",
        "in_circle": "输入圆（过 O）",
        "out_line": "严格直线（⊥ OQ）",
        "eq": "OC · OP = R²（常数）",
        "a_note": "点 C 沿过 O 的圆运动 ⇒ 点 P 严丝合缝走直线",
        "b1_t": "波塞利耶单元（7 杆直线机构）",
        "b1_s": "菱形实现 OC·OP = L²−r²；需排除压扁菱形",
        "b2_t": "哈特单元（5 杆直线机构）",
        "b2_s": "反平行四边形省去 2 杆；需排除普通平行四边形",
        "b3_t": "反向机构与三等分角器（6 / 8 杆）",
        "b3_s": "相似反平行四边形嵌套；需铰接与 |θ| &lt; 60°",
        "b_note": "九条命题经 Lean 4 机器验证，并附四条反例",
    },
    "en": {
        "aria": "Two-panel schematic: (a) circle inversion maps a circle through O to an exact straight line; (b) overview of the three linkages formalized in Lean 4",
        "a_title": "(a) Circle inversion: circle through O → line",
        "b_title": "(b) Three linkages formalized in Lean 4",
        "inv_circle": "inversion circle (r = R)",
        "in_circle": "input circle (through O)",
        "out_line": "exact line (⊥ OQ)",
        "eq": "OC · OP = R² (const.)",
        "a_note": "As C moves on a circle through O, P traces an exact line",
        "b1_t": "Peaucellier cell (7-bar straight-line)",
        "b1_s": "Rhombus: OC·OP = L²−r²; excludes flat case",
        "b2_t": "Hart’s cell (5-bar straight-line)",
        "b2_s": "Antiparallelogram: 5 bars; no parallelogram",
        "b3_t": "Reversor &amp; angle trisector (6 / 8 bars)",
        "b3_s": "Nested similar cells; needs pinning &amp; |θ| &lt; 60°",
        "b_note": "9 machine-checked theorems + 4 verified counterexamples",
    },
}


def render(lang: str = "zh") -> str:
    if lang not in LABELS:
        raise ValueError(f"unsupported lang: {lang!r}")
    t = LABELS[lang]

    w, h = 740, 312
    halo = 'paint-order="stroke" stroke="#fffdf4" stroke-width="3.4"'

    # Panel (a) exact inversion geometry:
    # O at (64, 156), Q at (116, 156) -> input circle radius r_in = 52 (diameter 104, rightmost point (168, 156))
    # Inversion radius R = 148 -> R^2 = 21904; diameter 104 maps to vertical line at x = 64 + R^2/104 = 64 + 210.6 = 274.6
    ox, oy = 64.0, 160.0
    r_in = 50.0
    qx, qy = ox + r_in, oy
    R_inv = 144.0
    x_line = ox + (R_inv * R_inv) / (2.0 * r_in)  # 64 + 207.36 = 271.36

    # Pick two sample rays at angles -17 deg and +20 deg
    ang1 = math.radians(-17.0)
    d1_c = 2.0 * r_in * math.cos(ang1)
    cx1, cy1 = ox + d1_c * math.cos(ang1), oy + d1_c * math.sin(ang1)
    d1_p = (R_inv * R_inv) / d1_c
    px1, py1 = ox + d1_p * math.cos(ang1), oy + d1_p * math.sin(ang1)

    ang2 = math.radians(20.0)
    d2_c = 2.0 * r_in * math.cos(ang2)
    cx2, cy2 = ox + d2_c * math.cos(ang2), oy + d2_c * math.sin(ang2)
    d2_p = (R_inv * R_inv) / d2_c
    px2, py2 = ox + d2_p * math.cos(ang2), oy + d2_p * math.sin(ang2)

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        f'role="img" aria-label="{t["aria"]}" '
        'font-family="Georgia,Songti SC,STSong,Noto Serif CJK SC,serif" '
        'stroke-linejoin="round" stroke-linecap="round">',
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#fbf8ef"/>',
        f'<text x="188" y="24" font-size="14.5" fill="#302e28" font-weight="600" text-anchor="middle">{t["a_title"]}</text>',
        f'<text x="552" y="24" font-size="14.5" fill="#302e28" font-weight="600" text-anchor="middle">{t["b_title"]}</text>',
        '<rect x="20" y="38" width="336" height="236" rx="4" fill="#fffdf4" stroke="#cfc5b0" stroke-width="1.3"/>',
        '<rect x="384" y="38" width="336" height="236" rx="4" fill="#fffdf4" stroke="#cfc5b0" stroke-width="1.3"/>',
        f'<text x="188" y="296" font-size="13" fill="#544b42" text-anchor="middle">{t["a_note"]}</text>',
        f'<text x="552" y="296" font-size="13" fill="#544b42" text-anchor="middle">{t["b_note"]}</text>',
        # Clip panel (a) so the dashed inversion circle arc stays cleanly inside card
        '<defs><clipPath id="clip-a"><rect x="22" y="40" width="332" height="232" rx="3"/></clipPath></defs>',
        '<g clip-path="url(#clip-a)">',
        # Inversion circle (dashed gold-brown)
        f'  <circle cx="{ox}" cy="{oy}" r="{R_inv}" fill="none" stroke="#b9a88a" stroke-width="1.2" stroke-dasharray="5,4"/>',
        # Axis OQ extended to line
        f'  <line x1="{ox}" y1="{oy}" x2="{x_line + 18:.1f}" y2="{oy}" stroke="#cfc5b0" stroke-width="1.2" stroke-dasharray="3,3"/>',
        # Input circle through O centered at Q
        f'  <circle cx="{qx}" cy="{qy}" r="{r_in}" fill="#e6f0ef" fill-opacity="0.45" stroke="#2d5a6b" stroke-width="2.0"/>',
        # Output straight line (crimson)
        f'  <line x1="{x_line:.1f}" y1="54" x2="{x_line:.1f}" y2="260" stroke="#a63426" stroke-width="2.4"/>',
        # Right-angle marker at foot of perpendicular
        f'  <polyline points="{x_line-9:.1f},{oy} {x_line-9:.1f},{oy-9} {x_line:.1f},{oy-9}" fill="none" stroke="#8b6f5c" stroke-width="1.2"/>',
        # Secondary faint ray (ang2)
        f'  <line x1="{ox}" y1="{oy}" x2="{px2:.1f}" y2="{py2:.1f}" stroke="#8b6f5c" stroke-width="1.15" stroke-dasharray="3,3" stroke-opacity="0.7"/>',
        f'  <circle cx="{cx2:.1f}" cy="{cy2:.1f}" r="3.4" fill="#2d5a6b" stroke="#fffdf4" stroke-width="1.1"/>',
        f'  <circle cx="{px2:.1f}" cy="{py2:.1f}" r="3.6" fill="#a63426" stroke="#fffdf4" stroke-width="1.1"/>',
        # Primary ray (ang1)
        f'  <line x1="{ox}" y1="{oy}" x2="{px1:.1f}" y2="{py1:.1f}" stroke="#302e28" stroke-width="1.65"/>',
        # Radius bar Q-C
        f'  <line x1="{qx}" y1="{qy}" x2="{cx1:.1f}" y2="{cy1:.1f}" stroke="#2d5a6b" stroke-width="1.35" stroke-dasharray="4,2.5"/>',
        # Key points O, Q, C, P
        f'  <circle cx="{ox}" cy="{oy}" r="4.5" fill="#302e28" stroke="#fffdf4" stroke-width="1.3"/>',
        f'  <circle cx="{qx}" cy="{qy}" r="3.6" fill="#2d5a6b" stroke="#fffdf4" stroke-width="1.2"/>',
        f'  <circle cx="{cx1:.1f}" cy="{cy1:.1f}" r="4.5" fill="#2d5a6b" stroke="#fffdf4" stroke-width="1.3"/>',
        f'  <circle cx="{px1:.1f}" cy="{py1:.1f}" r="4.8" fill="#a63426" stroke="#fffdf4" stroke-width="1.3"/>',
        # Point labels
        f'  <text x="{ox-14}" y="{oy+5}" font-size="13.5" fill="#302e28" font-style="italic" font-weight="600" text-anchor="middle" {halo}>O</text>',
        f'  <text x="{qx}" y="{qy+17}" font-size="13" fill="#2d5a6b" font-style="italic" font-weight="600" text-anchor="middle" {halo}>Q</text>',
        f'  <text x="{cx1-4:.1f}" y="{cy1-11:.1f}" font-size="13.5" fill="#2d5a6b" font-style="italic" font-weight="600" text-anchor="middle" {halo}>C</text>',
        f'  <text x="{px1+14:.1f}" y="{py1+4:.1f}" font-size="13.5" fill="#a63426" font-style="italic" font-weight="600" text-anchor="middle" {halo}>P</text>',
        # Annotations
        f'  <text x="114" y="232" font-size="11.5" fill="#2d5a6b" font-weight="600" text-anchor="middle" {halo}>{t["in_circle"]}</text>',
        f'  <text x="200" y="256" font-size="11" fill="#8b6f5c" text-anchor="middle" {halo}>{t["inv_circle"]}</text>',
        f'  <text x="294" y="60" font-size="11.5" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>{t["out_line"]}</text>',
        f'  <text x="148" y="64" font-size="12.5" fill="#302e28" font-weight="600" text-anchor="middle" {halo}>{t["eq"]}</text>',
        "</g>",
    ]

    # === PANEL (b): THREE LINKAGE CARDS ===
    cards = [
        (54, "#f9ece6", "#a63426", "1", t["b1_t"], t["b1_s"]),
        (126, "#e6f0ef", "#2d5a6b", "2", t["b2_t"], t["b2_s"]),
        (198, "#f4eedc", "#8b6f5c", "3", t["b3_t"], t["b3_s"]),
    ]
    for cy, bg, col, badge, title, sub in cards:
        lines.append(f'<rect x="400" y="{cy}" width="304" height="58" rx="5" fill="{bg}" stroke="{col}" stroke-width="1.4"/>')
        lines.append(f'<circle cx="422" cy="{cy+29}" r="11" fill="{col}"/>')
        lines.append(f'<text x="422" y="{cy+33.5}" font-size="12.5" fill="#fffdf4" font-weight="700" text-anchor="middle">{badge}</text>')
        lines.append(f'<text x="444" y="{cy+24}" font-size="13" fill="#302e28" font-weight="700" text-anchor="start">{title}</text>')
        lines.append(f'<text x="444" y="{cy+44}" font-size="11.2" fill="#544b42" text-anchor="start">{sub}</text>')

    lines.append("</svg>\n")
    return "\n".join(lines)

"""Figure 4: Kempe's angle trisector (8, 4, 2, 1 from Examples.lean) with outer bars at 0° and −90°:
(a) smallTurns (step −30°, |θ| < 60°): genuinely trisects the 90° angle;
(b) rightTurns (step +90°, |θ| ≥ 60°): same bar lengths & same outer bars, fails to trisect!
"""

from __future__ import annotations

import math

LABELS = {
    "zh": {
        "aria": "双联对照图：杆长 8、4、2、1 且外侧两杆同为 0° 与 −90° 时，(a) 每步 −30° 将 90° 角真正三等分；(b) 每步 +90° 的构型虽满足相邻等角，却不三等分该 90° 角",
        "a_title": "(a) 每步 θ = −30°（|θ| &lt; 60°）：真三等分",
        "b_title": "(b) 每步 θ = +90°（去掉限制）：伪三等分",
        "outer": "外侧两杆（夹角 90°）",
        "inner_ok": "中间两杆：−30° 与 −60°",
        "inner_bad": "中间两杆：+90° 与 180°",
        "a_note": "三步等角之和未超 180°，中间两杆精准三等分 90°",
        "b_note": "同样杆长、同样外侧两杆，绕远路转 270° 并不三等分",
    },
    "en": {
        "aria": "Two-panel comparison for Kempe's trisector (bars 8, 4, 2, 1) with outer bars at 0° and -90°: (a) step -30° genuinely trisects 90°; (b) step +90° keeps equal turns yet fails to trisect",
        "a_title": "(a) Step θ = −30° (|θ| &lt; 60°): trisects",
        "b_title": "(b) Step θ = +90° (unbounded): fails",
        "outer": "outer bars (90° apart)",
        "inner_ok": "inner bars: −30°, −60°",
        "inner_bad": "inner bars: +90°, 180°",
        "a_note": "Three −30° steps stay inside the 90° wedge and trisect it",
        "b_note": "Same bars &amp; same outer angle, yet +90° steps wrap 270°",
    },
}


def _arc(cx: float, cy: float, r: float, a0_deg: float, a1_deg: float, sweep: int = 0) -> str:
    # Math angle (CCW positive) -> SVG y-down
    x0 = cx + r * math.cos(math.radians(a0_deg))
    y0 = cy - r * math.sin(math.radians(a0_deg))
    x1 = cx + r * math.cos(math.radians(a1_deg))
    y1 = cy - r * math.sin(math.radians(a1_deg))
    large = 1 if abs(a1_deg - a0_deg) > 180 else 0
    return f"M {x0:.1f} {y0:.1f} A {r:.1f} {r:.1f} 0 {large} {sweep} {x1:.1f} {y1:.1f}"


def render(lang: str = "zh") -> str:
    if lang not in LABELS:
        raise ValueError(f"unsupported lang: {lang!r}")
    t = LABELS[lang]

    w, h = 740, 312
    halo = 'paint-order="stroke" stroke="#fffdf4" stroke-width="3.2"'

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        f'role="img" aria-label="{t["aria"]}" '
        'font-family="Georgia,Songti SC,STSong,Noto Serif CJK SC,serif" '
        'stroke-linejoin="round" stroke-linecap="round">',
        "<defs>",
        '  <marker id="arr-teal" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="5.5" markerHeight="5.5" '
        'orient="auto-start-reverse"><path d="M1 1.5 L8.5 5 L1 8.5 z" fill="#2d5a6b"/></marker>',
        '  <marker id="arr-red" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="5.5" markerHeight="5.5" '
        'orient="auto-start-reverse"><path d="M1 1.5 L8.5 5 L1 8.5 z" fill="#a63426"/></marker>',
        "</defs>",
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#fbf8ef"/>',
        f'<text x="188" y="24" font-size="14.5" fill="#302e28" font-weight="600" text-anchor="middle">{t["a_title"]}</text>',
        f'<text x="552" y="24" font-size="14.5" fill="#a63426" font-weight="600" text-anchor="middle">{t["b_title"]}</text>',
        '<rect x="20" y="38" width="336" height="236" rx="4" fill="#fffdf4" stroke="#cfc5b0" stroke-width="1.3"/>',
        '<rect x="384" y="38" width="336" height="236" rx="4" fill="#fffdf4" stroke="#d8b9b0" stroke-width="1.3"/>',
        f'<text x="188" y="296" font-size="13" fill="#544b42" text-anchor="middle">{t["a_note"]}</text>',
        f'<text x="552" y="296" font-size="13" fill="#544b42" text-anchor="middle">{t["b_note"]}</text>',
    ]

    # === PANEL (a): smallTurns (step -30 deg, genuine trisection of 0° to -90°) ===
    cx1, cy1 = 112.0, 118.0
    # Light shaded 90° wedge (from 0° down to -90°)
    lines.append(
        f'<path d="M {cx1} {cy1} L {cx1+122} {cy1} A 122 122 0 0 1 {cx1} {cy1+122} Z" '
        'fill="#e6f0ef" fill-opacity="0.45"/>'
    )
    # Draw faint connecting linkage bars (exact smallTurns coordinates scaled by 14.5 so all pivots stay cleanly inside card)
    s = 14.5
    s3 = math.sqrt(3.0)
    def ma(x: float, y: float) -> tuple[float, float]:
        return cx1 + x * s, cy1 - y * s

    # Exact E pivots from Examples.lean `smallTurns`
    lA = ma(8, 0)
    lB = ma(2 * s3, -2)
    lE = ma((84 + 18 * s3) / 13, (30 + 12 * s3) / 13)
    sB = ma(1, -s3)
    sE = ma((21 + 24 * s3) / 13, (-12 + 3 * s3) / 13)
    tB = ma(0, -1)
    tE = ma((15 + 6 * s3) / 13, (-3 - 9 * s3) / 13)

    # Background linkage struts (muted)
    for u, v in ((lA, lE), (lB, lE), (lB, sE), (sB, sE), (sB, tE), (tB, tE)):
        lines.append(f'<line x1="{u[0]:.1f}" y1="{u[1]:.1f}" x2="{v[0]:.1f}" y2="{v[1]:.1f}" stroke="#c4b59b" stroke-width="1.35"/>')

    # Four pointed rays from origin
    for deg, col, sw, lbl, r_lbl in (
        (0.0, "#302e28", "2.6", "0°", 136),
        (-30.0, "#2d5a6b", "2.2", "−30°", 142),
        (-60.0, "#2d5a6b", "2.2", "−60°", 142),
        (-90.0, "#302e28", "2.6", "−90°", 136),
    ):
        rad = math.radians(deg)
        ex, ey = cx1 + 120 * math.cos(rad), cy1 - 120 * math.sin(rad)
        lines.append(f'<line x1="{cx1}" y1="{cy1}" x2="{ex:.1f}" y2="{ey:.1f}" stroke="{col}" stroke-width="{sw}"/>')
        lx, ly = cx1 + r_lbl * math.cos(rad), cy1 - r_lbl * math.sin(rad)
        lines.append(f'<text x="{lx:.1f}" y="{ly+4:.1f}" font-size="11.5" fill="{col}" font-weight="600" text-anchor="middle">{lbl}</text>')

    # Three equal 30° arcs
    for a0, a1 in ((0, -30), (-30, -60), (-60, -90)):
        lines.append(f'<path d="{_arc(cx1, cy1, 60, a0, a1, sweep=1)}" fill="none" stroke="#2d5a6b" stroke-width="1.4"/>')
    lines.append(f'<text x="{cx1+76:.1f}" y="{cy1+22:.1f}" font-size="10.5" fill="#2d5a6b" font-weight="600" text-anchor="middle" {halo}>30°</text>')
    lines.append(f'<text x="{cx1+55:.1f}" y="{cy1+57:.1f}" font-size="10.5" fill="#2d5a6b" font-weight="600" text-anchor="middle" {halo}>30°</text>')
    lines.append(f'<text x="{cx1+21:.1f}" y="{cy1+78:.1f}" font-size="10.5" fill="#2d5a6b" font-weight="600" text-anchor="middle" {halo}>30°</text>')

    lines.append(f'<circle cx="{cx1}" cy="{cy1}" r="4.6" fill="#302e28" stroke="#fffdf4" stroke-width="1.3"/>')
    lines.append(f'<text x="{cx1-14}" y="{cy1-6}" font-size="12.5" fill="#302e28" font-style="italic" font-weight="600" text-anchor="middle">O</text>')
    lines.append(f'<text x="278" y="246" font-size="11.2" fill="#2d5a6b" font-weight="600" text-anchor="middle">{t["inner_ok"]}</text>')
    lines.append(f'<text x="278" y="263" font-size="11" fill="#544b42" text-anchor="middle">{t["outer"]}</text>')

    # === PANEL (b): rightTurns (step +90 deg, wrapping 270° outside the 90° wedge!) ===
    cx2, cy2 = 552.0, 158.0
    # Light shaded 90° target wedge (from 0° to -90°, empty of inner bars!)
    lines.append(
        f'<path d="M {cx2} {cy2} L {cx2+86} {cy2} A 86 86 0 0 1 {cx2} {cy2+86} Z" '
        'fill="#e6f0ef" fill-opacity="0.35"/>'
    )
    # Exact rightTurns background struts (scaled by 10.5)
    s2 = 10.5
    def mb(x: float, y: float) -> tuple[float, float]:
        return cx2 + x * s2, cy2 - y * s2

    rlA, rlB, rlE = mb(8, 0), mb(0, 4), mb(24 / 5, -12 / 5)
    rsB, rsE = mb(-2, 0), mb(6 / 5, 12 / 5)
    rtB, rtE = mb(0, -1), mb(-6 / 5, 3 / 5)
    for u, v in ((rlA, rlE), (rlB, rlE), (rlB, rsE), (rsB, rsE), (rsB, rtE), (rtB, rtE)):
        lines.append(f'<line x1="{u[0]:.1f}" y1="{u[1]:.1f}" x2="{v[0]:.1f}" y2="{v[1]:.1f}" stroke="#d2c3a8" stroke-width="1.3"/>')

    # Four rays at 0°, +90°, 180°, −90° (same 0° and −90° outer bars!)
    for deg, col, sw, lbl, r_lbl in (
        (0.0, "#302e28", "2.6", "0°", 104),
        (90.0, "#a63426", "2.2", "+90°", 98),
        (180.0, "#a63426", "2.2", "180°", 112),
        (-90.0, "#302e28", "2.6", "−90° (270°)", 98),
    ):
        rad = math.radians(deg)
        ex, ey = cx2 + 86 * math.cos(rad), cy2 - 86 * math.sin(rad)
        lines.append(f'<line x1="{cx2}" y1="{cy2}" x2="{ex:.1f}" y2="{ey:.1f}" stroke="{col}" stroke-width="{sw}"/>')
        lx, ly = cx2 + r_lbl * math.cos(rad), cy2 - r_lbl * math.sin(rad)
        if deg == -90.0:
            ly += 4
        lines.append(f'<text x="{lx:.1f}" y="{ly+4:.1f}" font-size="11.5" fill="{col}" font-weight="600" text-anchor="middle">{lbl}</text>')

    # Three +90° CCW wrap-around arcs (crimson)
    for a0, a1, r_arc in ((4, 86, 54), (94, 176, 54), (184, 266, 54)):
        lines.append(f'<path d="{_arc(cx2, cy2, r_arc, a0, a1, sweep=0)}" fill="none" stroke="#a63426" stroke-width="1.5" marker-end="url(#arr-red)"/>')
    lines.append(f'<text x="{cx2+48:.1f}" y="{cy2-40:.1f}" font-size="10.5" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>+90°</text>')
    lines.append(f'<text x="{cx2-48:.1f}" y="{cy2-40:.1f}" font-size="10.5" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>+90°</text>')
    lines.append(f'<text x="{cx2-48:.1f}" y="{cy2+48:.1f}" font-size="10.5" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>+90°</text>')

    lines.append(f'<circle cx="{cx2}" cy="{cy2}" r="4.6" fill="#302e28" stroke="#fffdf4" stroke-width="1.3"/>')
    lines.append(f'<text x="{cx2+34:.1f}" y="{cy2+54:.1f}" font-size="11" fill="#2d5a6b" font-weight="600" text-anchor="middle" {halo}>90°</text>')
    lines.append(f'<text x="652" y="238" font-size="10.8" fill="#a63426" font-weight="600" text-anchor="middle" {halo}>{t["inner_bad"]}</text>')

    lines.append("</svg>\n")
    return "\n".join(lines)

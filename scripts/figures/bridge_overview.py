"""Figure 1 for kruppa-demazure: Stacked mobile-friendly equivalence chain from Kruppa (1913)
to Demazure (1988) (2x2 flow) and the four boundary counterexamples when conditions are dropped.
"""

from __future__ import annotations

LABELS = {
    "zh": {
        "aria": "上下叠排图：上方为克鲁帕 1913 原式经倒数换元与二次映射、伴随 2×2 Gram 矩阵到德马聚尔 1988 本质矩阵三次方程的形式化桥梁；下方为删去四条充分条件时在 Examples.lean 中触发的边界反例",
        "title": "克鲁帕（1913）↔ 德马聚尔（1988）形式化桥梁与四处条件边界",
        "s1_t": "① 克鲁帕原式 (1913)",
        "s1_1": "交叉相乘式 (4)(4a)(4b)",
        "s1_2": "原核点齐次坐标 x, x′",
        "s2_t": "② 倒数换元 Φ 与映射 Σ",
        "s2_1": "x = Φ(u),  u′ = Σ(u)",
        "s2_2": "交比式 (6) 与六次式 A, B",
        "s3_t": "③ 伴随 2×2 Gram 矩阵",
        "s3_1": "L̂ = adj(H)ᵀ D_u W（无除法）",
        "s3_2": "Ĝ = L̂ᵀL̂ = [[N, C], [C, M]]",
        "s4_t": "④ 德马聚尔三次式 (1988)",
        "s4_1": "Ê = L̂′ J L̂ᵀ,  det Ê = 0",
        "s4_2": "2ÊÊᵀÊ − tr(ÊÊᵀ)Ê = 0",
        "c_header": "各步推导的充分条件与直接删去条件时的反例（Examples.lean）",
        "e1_h": "条件 1：坐标非零 u₁u₂u₃ ≠ 0",
        "e1_b": "删去：u = (0,1,1) 时公因子归零",
        "e1_c": "原式 (4) = 0，但化简式 (6) = −1",
        "e2_h": "条件 2：非基点 Σ(u) ≠ 0",
        "e2_b": "删去：基点 u = Φ(d) 处 Σ(u) = 0",
        "e2_c": "式 (6) 降秩，(1,1,1) 与 (4,1,0) 同解",
        "e3_h": "条件 3：C ≠ 0 ∨ C′ ≠ 0（或补 T = 0）",
        "e3_b": "删去：ℚ 上 C = C′ = 0 使 A = B = 0",
        "e3_c": "但 T = −12 ≠ 0，三次矩阵非零",
        "e4_h": "条件 4：域特征 char K ≠ 2",
        "e4_b": "删去：𝔽₂ 上系数 2 = 0 抹去 2A, 2B",
        "e4_c": "三次式 = 0，但六次式 A = B = 1",
    },
    "en": {
        "aria": "Stacked diagram: top 2x2 flow shows the formalized bridge from Kruppa (1913) to Demazure (1988); bottom 2x2 grid shows the four Examples.lean counterexamples when sufficient conditions are dropped",
        "title": "Kruppa (1913) ↔ Demazure (1988): Formal Bridge &amp; Four Boundaries",
        "s1_t": "① Kruppa Eqs. (1913)",
        "s1_1": "Cross-multiplied (4)(4a)(4b)",
        "s1_2": "Original epipoles x, x′",
        "s2_t": "② Reciprocal Φ &amp; Map Σ",
        "s2_1": "x = Φ(u),  u′ = Σ(u)",
        "s2_2": "Eq. (6) &amp; sextics A, B",
        "s3_t": "③ Adjugate 2×2 Gram",
        "s3_1": "L̂ = adj(H)ᵀ D_u W (no H⁻¹)",
        "s3_2": "Ĝ = L̂ᵀL̂ = [[N, C], [C, M]]",
        "s4_t": "④ Demazure Cubics (1988)",
        "s4_1": "Ê = L̂′ J L̂ᵀ,  det Ê = 0",
        "s4_2": "2ÊÊᵀÊ − tr(ÊÊᵀ)Ê = 0",
        "c_header": "Sufficiency Conditions &amp; Counterexamples When Dropped (Examples.lean)",
        "e1_h": "Cond. 1: u₁u₂u₃ ≠ 0, u′₁u′₂u′₃ ≠ 0",
        "e1_b": "Drop: at u = (0,1,1), factor = 0",
        "e1_c": "Eq. (4) = 0 yet Eq. (6) = −1",
        "e2_h": "Cond. 2: Non-base point Σ(u) ≠ 0",
        "e2_b": "Drop: at u = Φ(d), Σ(u) = 0",
        "e2_c": "Eq. (6) drops rank in u′",
        "e3_h": "Cond. 3: C ≠ 0 ∨ C′ ≠ 0 (or T = 0)",
        "e3_b": "Drop: C = C′ = 0 ⇒ A = B = 0 in ℚ",
        "e3_c": "yet T = −12 ≠ 0, cubics ≠ 0",
        "e4_h": "Cond. 4: Characteristic char K ≠ 2",
        "e4_b": "Drop: in 𝔽₂, 2A = 2B = 0 mod 2",
        "e4_c": "cubics = 0 yet A = B = 1 ≠ 0",
    },
}


def render(lang: str = "zh") -> str:
    if lang not in LABELS:
        raise ValueError(f"unsupported lang: {lang!r}")
    t = LABELS[lang]
    w, h = 560, 474

    box_pos = [
        (20, 44),
        (304, 44),
        (20, 162),
        (304, 162),
    ]
    bw, bh = 236, 84
    styles = [
        ("#fffdf4", "#8b6f5c", "#302e28", "1.6"),
        ("#fffdf4", "#8b6f5c", "#302e28", "1.6"),
        ("#f9ece6", "#a63426", "#a63426", "2.0"),
        ("#e6f0ef", "#2d5a6b", "#2d5a6b", "1.8"),
    ]

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        f'role="img" aria-label="{t["aria"]}" '
        'font-family="Georgia,Songti SC,STSong,Noto Serif CJK SC,serif" '
        'stroke-linejoin="round" stroke-linecap="round">',
        "<defs>",
        '  <marker id="arr-dk" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" '
        'orient="auto-start-reverse"><path d="M1.5 1.5 L8.5 5 L1.5 8.5 z" fill="#2d5a6b"/></marker>',
        "</defs>",
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#fbf8ef"/>',
        f'<text x="280" y="26" font-size="14.8" fill="#302e28" font-weight="700" text-anchor="middle">{t["title"]}</text>',
    ]

    for idx, (x0, y0) in enumerate(box_pos, 1):
        fill, stroke, tcol, sw = styles[idx - 1]
        cx = x0 + bw / 2
        lines += [
            f'<rect x="{x0}" y="{y0}" width="{bw}" height="{bh}" rx="6" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>',
            f'<text x="{cx:.0f}" y="{y0 + 24}" font-size="13.8" fill="{tcol}" font-weight="700" text-anchor="middle">{t[f"s{idx}_t"]}</text>',
            f'<text x="{cx:.0f}" y="{y0 + 48}" font-size="12.6" fill="#302e28" text-anchor="middle">{t[f"s{idx}_1"]}</text>',
            f'<text x="{cx:.0f}" y="{y0 + 70}" font-size="12.4" fill="#544b42" text-anchor="middle">{t[f"s{idx}_2"]}</text>',
        ]

    # Bidirectional connectors: ① <-> ②, ② <-> ③ (stepped), ③ <-> ④
    lines += [
        '<line x1="260" y1="86" x2="300" y2="86" stroke="#2d5a6b" stroke-width="1.9" '
        'marker-start="url(#arr-dk)" marker-end="url(#arr-dk)"/>',
        '<path d="M 422 132 L 422 145 L 138 145 L 138 158" fill="none" stroke="#2d5a6b" stroke-width="1.8" '
        'marker-start="url(#arr-dk)" marker-end="url(#arr-dk)"/>',
        '<line x1="260" y1="204" x2="300" y2="204" stroke="#2d5a6b" stroke-width="1.9" '
        'marker-start="url(#arr-dk)" marker-end="url(#arr-dk)"/>',
        '<line x1="20" y1="262" x2="540" y2="262" stroke="#d8ceb8" stroke-width="1.2" stroke-dasharray="4,3"/>',
        f'<text x="280" y="281" font-size="13" fill="#a63426" font-weight="700" text-anchor="middle">{t["c_header"]}</text>',
    ]

    card_pos = [
        (20, 294),
        (292, 294),
        (20, 380),
        (292, 380),
    ]
    cw, ch = 248, 76
    for idx, (x0, y0) in enumerate(card_pos, 1):
        cx = x0 + cw / 2
        lines += [
            f'<rect x="{x0}" y="{y0}" width="{cw}" height="{ch}" rx="5" fill="#fffdf4" stroke="#c99b8e" stroke-width="1.4"/>',
            f'<rect x="{x0}" y="{y0}" width="{cw}" height="24" rx="5" fill="#f9ece6" stroke="none"/>',
            f'<line x1="{x0}" y1="{y0 + 24}" x2="{x0 + cw}" y2="{y0 + 24}" stroke="#e2c6bc" stroke-width="1.0"/>',
            f'<text x="{cx:.0f}" y="{y0 + 17}" font-size="12.5" fill="#a63426" font-weight="700" text-anchor="middle">{t[f"e{idx}_h"]}</text>',
            f'<text x="{cx:.0f}" y="{y0 + 44}" font-size="12.2" fill="#302e28" text-anchor="middle">{t[f"e{idx}_b"]}</text>',
            f'<text x="{cx:.0f}" y="{y0 + 64}" font-size="12.2" fill="#544b42" font-weight="600" text-anchor="middle">{t[f"e{idx}_c"]}</text>',
        ]

    lines.append("</svg>\n")
    return "\n".join(lines)

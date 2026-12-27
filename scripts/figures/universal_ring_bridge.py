"""Figure 3 for kruppa-demazure: Why the adjugate Gram formulation L_hat = adj(H)^T D_u W
eliminates matrix inverses and Delta factors, holding over every CommRing R.
"""

from __future__ import annotations

LABELS = {
    "zh": {
        "aria": "泛交换环无分母分解图：伴随极线矩阵使 Gram 矩阵与德马聚尔三次分解在任意交换环 CommRing R 上无除法成立，并同时实例化到实数、复数、整数及有限域",
        "title": "伴随矩阵换元消去逆矩阵与 Δ：一条 CommRing R 定理覆盖四类代数结构",
        "hero_1": "L̂ = adj(H)ᵀ D_u W,   Ê = L̂′ J L̂ᵀ   ⇒   L̂ᵀL̂ = [[N, C], [C, M]]",
        "hero_2": "2ÊÊᵀÊ − tr(ÊÊᵀ)Ê  =  L̂′ [[T, 2A], [2B, −T]] J L̂ᵀ   （任意 CommRing R，零除法）",
        "c1_t": "实数标定相机 (R = ℝ)",
        "c1_1": "det H ≠ 0 时 L̂ = (det H) L",
        "c1_2": "直接恢复欧氏极线几何",
        "c1_3": "与 FM 1990 十实根算例",
        "c2_t": "复射影解空间 (R = ℂ)",
        "c2_1": "普通转置双线性型（不取共轭）",
        "c2_2": "同一证明覆盖全部复根",
        "c2_3": "构造 10 个复本质矩阵",
        "c3_t": "奇异标架与商环 (ℤ, ℚ[x]/(h))",
        "c3_1": "即使 det H = 0 或环含零因子",
        "c3_2": "无需清分母 ΔΔ′，恒等式",
        "c3_3": "在多项式商环中仍逐项成立",
    },
    "en": {
        "aria": "Universal commutative-ring factorization diagram: the adjugate line matrix removes matrix inverses and Delta factors so one CommRing R theorem covers R, C, and quotient rings",
        "title": "Adjugate Frame Removes H⁻¹ and Δ: One CommRing R Theorem Across All Rings",
        "hero_1": "L̂ = adj(H)ᵀ D_u W,   Ê = L̂′ J L̂ᵀ   ⇒   L̂ᵀL̂ = [[N, C], [C, M]]",
        "hero_2": "2ÊÊᵀÊ − tr(ÊÊᵀ)Ê  =  L̂′ [[T, 2A], [2B, −T]] J L̂ᵀ   (any CommRing R, zero division)",
        "c1_t": "Real Cameras (R = ℝ)",
        "c1_1": "L̂ = (det H) L when det H ≠ 0;",
        "c1_2": "recovers Euclidean epipolar",
        "c1_3": "geometry &amp; FM 1990 real roots",
        "c2_t": "Complex Solutions (R = ℂ)",
        "c2_1": "Bilinear transpose (no conj.);",
        "c2_2": "the exact same proof covers",
        "c2_3": "all 10 complex epipole pairs",
        "c3_t": "Singular Frames &amp; Quotients",
        "c3_1": "Holds over ℤ, 𝔽_p, ℚ[x]/(h)",
        "c3_2": "even when det H = 0 or the",
        "c3_3": "ring has zero divisors",
    },
}


def render(lang: str = "zh") -> str:
    if lang not in LABELS:
        raise ValueError(f"unsupported lang: {lang!r}")
    t = LABELS[lang]
    w, h = 740, 266

    cols = [22, 262, 502]
    cw = 216

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        f'role="img" aria-label="{t["aria"]}" '
        'font-family="Georgia,Songti SC,STSong,Noto Serif CJK SC,serif" '
        'stroke-linejoin="round" stroke-linecap="round">',
        "<defs>",
        '  <marker id="arr-tl" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" '
        'orient="auto-start-reverse"><path d="M1.5 1.5 L8.5 5 L1.5 8.5 z" fill="#2d5a6b"/></marker>',
        "</defs>",
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#fbf8ef"/>',
        f'<text x="370" y="25" font-size="14" fill="#302e28" font-weight="700" text-anchor="middle">{t["title"]}</text>',
        # Top hero universal-ring box
        '<rect x="38" y="42" width="664" height="72" rx="6" fill="#f9ece6" stroke="#a63426" stroke-width="1.9"/>',
        f'<text x="370" y="68" font-size="13" fill="#302e28" font-weight="600" text-anchor="middle">{t["hero_1"]}</text>',
        f'<text x="370" y="96" font-size="13.5" fill="#a63426" font-weight="700" text-anchor="middle">{t["hero_2"]}</text>',
        # Three downward specialization arrows
        '<path d="M 220 114 L 130 146" fill="none" stroke="#2d5a6b" stroke-width="1.7" marker-end="url(#arr-tl)"/>',
        '<line x1="370" y1="114" x2="370" y2="146" stroke="#2d5a6b" stroke-width="1.7" marker-end="url(#arr-tl)"/>',
        '<path d="M 520 114 L 610 146" fill="none" stroke="#2d5a6b" stroke-width="1.7" marker-end="url(#arr-tl)"/>',
    ]

    for idx, x0 in enumerate(cols, 1):
        cx = x0 + cw / 2
        lines += [
            f'<rect x="{x0}" y="150" width="{cw}" height="98" rx="5" fill="#fffdf4" stroke="#2d5a6b" stroke-width="1.4"/>',
            f'<text x="{cx:.0f}" y="173" font-size="12.5" fill="#2d5a6b" font-weight="700" text-anchor="middle">{t[f"c{idx}_t"]}</text>',
            f'<text x="{cx:.0f}" y="196" font-size="11.5" fill="#302e28" text-anchor="middle">{t[f"c{idx}_1"]}</text>',
            f'<text x="{cx:.0f}" y="216" font-size="11.5" fill="#544b42" text-anchor="middle">{t[f"c{idx}_2"]}</text>',
            f'<text x="{cx:.0f}" y="235" font-size="11.5" fill="#544b42" text-anchor="middle">{t[f"c{idx}_3"]}</text>',
        ]

    lines.append("</svg>\n")
    return "\n".join(lines)

"""Figure 2 for kruppa-demazure: Two matrix counterexamples uncovered by formalization:
(a) C = C' = 0 over QQ where A = B = 0 yet T = -12 != 0;
(b) Characteristic 2 (ZMod 2) where Demazure's cubics vanish yet A = B = 1 != 0.
"""

from __future__ import annotations

LABELS = {
    "zh": {
        "aria": "双联对照图：(a) 有理数域上分母圆锥公共零点 C=C′=0 使 A=B=0 但 T=−12，三次式非零；(b) 二元域 F2 上 2A=2B=0 吞掉非零六次式，三次式为零而 A=B=1",
        "a_title": "(a) 分母假解反例（ℚ 上 C = C′ = 0）",
        "b_title": "(b) 特征 2 逆向反例（𝔽₂ 上 2 = 0）",
        "a_frames": "可逆标架 det H₁ = 1, det H₂ = 4，u = u′ = (1,1,1)",
        "a_g": "Ĝ = [[1, 0], [0, 1]],   Ĝ′ = [[4, 0], [0, 16]]",
        "a_vals": "A = 1·0 − 16·0 = 0,   B = 1·0 − 4·0 = 0",
        "a_t": "但第三个子式  T = MN′ − NM′ = −12 ≠ 0",
        "a_def": "缺陷矩阵  [[T, 2A], [2B, −T]] = [[−12, 0], [0, 12]] ≠ 0",
        "a_foot": "A = B = 0 不足以推出德马聚尔三次式为零（缺少 T = 0）",
        "b_frames": "可逆标架 det H₁ = det H₂ = 1，L̂, L̂′ 均有左逆 P",
        "b_g": "Ĝ = [[1, 0], [0, 1]],   Ĝ′ = [[0, 1], [1, 0]]  (in 𝔽₂)",
        "b_vals": "A = 1·1 − 0·0 = 1 ≠ 0,   B = 1·1 − 0·0 = 1 ≠ 0",
        "b_t": "系数 2 在 𝔽₂ 中恒为零：2A = 2B = 0,  T = 0",
        "b_def": "缺陷矩阵  [[0, 2·1], [2·1, 0]] ≡ [[0, 0], [0, 0]] (mod 2)",
        "b_foot": "三次式恒为零却推不出 A = B = 0（逆向定理必须要求 char K ≠ 2）",
    },
    "en": {
        "aria": "Two-panel comparison: (a) over QQ, C=C'=0 gives A=B=0 yet T=-12 and nonzero Demazure cubics; (b) over F2, 2A=2B=0 kills off-diagonal terms so Demazure cubics vanish while A=B=1",
        "a_title": "(a) Denominator-conic spurious root (C = C′ = 0 in ℚ)",
        "b_title": "(b) Characteristic-2 converse failure (2 = 0 in 𝔽₂)",
        "a_frames": "Invertible frames det H₁ = 1, det H₂ = 4, u = u′ = (1,1,1)",
        "a_g": "Ĝ = [[1, 0], [0, 1]],   Ĝ′ = [[4, 0], [0, 16]]",
        "a_vals": "A = 1·0 − 16·0 = 0,   B = 1·0 − 4·0 = 0",
        "a_t": "Yet the third minor is  T = MN′ − NM′ = −12 ≠ 0",
        "a_def": "Defect  [[T, 2A], [2B, −T]] = [[−12, 0], [0, 12]] ≠ 0",
        "a_foot": "A = B = 0 fails to imply Demazure's cubics when C = C′ = 0",
        "b_frames": "Invertible frames det H₁ = det H₂ = 1, P L̂ = P L̂′ = I₂",
        "b_g": "Ĝ = [[1, 0], [0, 1]],   Ĝ′ = [[0, 1], [1, 0]]  (in 𝔽₂)",
        "b_vals": "A = 1·1 − 0·0 = 1 ≠ 0,   B = 1·1 − 0·0 = 1 ≠ 0",
        "b_t": "Factor 2 vanishes in 𝔽₂:  2A = 2B = 0,  T = 0",
        "b_def": "Defect  [[0, 2·1], [2·1, 0]] ≡ [[0, 0], [0, 0]] (mod 2)",
        "b_foot": "Demazure cubics vanish while A = B = 1 (char K ≠ 2 is sharp)",
    },
}


def render(lang: str = "zh") -> str:
    if lang not in LABELS:
        raise ValueError(f"unsupported lang: {lang!r}")
    t = LABELS[lang]
    w, h = 740, 286

    lines = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        f'role="img" aria-label="{t["aria"]}" '
        'font-family="Georgia,Songti SC,STSong,Noto Serif CJK SC,serif" '
        'stroke-linejoin="round" stroke-linecap="round">',
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#fbf8ef"/>',
        f'<text x="188" y="24" font-size="14" fill="#302e28" font-weight="700" text-anchor="middle">{t["a_title"]}</text>',
        f'<text x="552" y="24" font-size="14" fill="#302e28" font-weight="700" text-anchor="middle">{t["b_title"]}</text>',
        '<rect x="20" y="38" width="336" height="212" rx="5" fill="#fffdf4" stroke="#cfc5b0" stroke-width="1.4"/>',
        '<rect x="384" y="38" width="336" height="212" rx="5" fill="#fffdf4" stroke="#cfc5b0" stroke-width="1.4"/>',
        # Panel A content
        f'<text x="188" y="64" font-size="12" fill="#544b42" text-anchor="middle">{t["a_frames"]}</text>',
        '<rect x="38" y="76" width="300" height="32" rx="4" fill="#e6f0ef" stroke="#2d5a6b" stroke-width="1.2"/>',
        f'<text x="188" y="97" font-size="12.5" fill="#2d5a6b" font-weight="600" text-anchor="middle">{t["a_g"]}</text>',
        f'<text x="188" y="132" font-size="12.5" fill="#302e28" text-anchor="middle">{t["a_vals"]}</text>',
        f'<text x="188" y="159" font-size="12.5" fill="#a63426" font-weight="700" text-anchor="middle">{t["a_t"]}</text>',
        '<rect x="36" y="176" width="304" height="56" rx="4" fill="#f9ece6" stroke="#a63426" stroke-width="1.5"/>',
        f'<text x="188" y="200" font-size="12" fill="#302e28" font-weight="600" text-anchor="middle">{t["a_def"]}</text>',
        '<text x="188" y="221" font-size="12" fill="#a63426" font-weight="700" text-anchor="middle">⇒  2ÊÊᵀÊ − tr(ÊÊᵀ)Ê ≠ 0</text>',
        f'<text x="188" y="272" font-size="12" fill="#544b42" text-anchor="middle">{t["a_foot"]}</text>',
        # Panel B content
        f'<text x="552" y="64" font-size="12" fill="#544b42" text-anchor="middle">{t["b_frames"]}</text>',
        '<rect x="402" y="76" width="300" height="32" rx="4" fill="#e6f0ef" stroke="#2d5a6b" stroke-width="1.2"/>',
        f'<text x="552" y="97" font-size="12.5" fill="#2d5a6b" font-weight="600" text-anchor="middle">{t["b_g"]}</text>',
        f'<text x="552" y="132" font-size="12.5" fill="#a63426" font-weight="700" text-anchor="middle">{t["b_vals"]}</text>',
        f'<text x="552" y="159" font-size="12.5" fill="#302e28" text-anchor="middle">{t["b_t"]}</text>',
        '<rect x="400" y="176" width="304" height="56" rx="4" fill="#f9ece6" stroke="#a63426" stroke-width="1.5"/>',
        f'<text x="552" y="200" font-size="12" fill="#302e28" font-weight="600" text-anchor="middle">{t["b_def"]}</text>',
        '<text x="552" y="221" font-size="12" fill="#a63426" font-weight="700" text-anchor="middle">⇒  2ÊÊᵀÊ − tr(ÊÊᵀ)Ê = 0  (in 𝔽₂)</text>',
        f'<text x="552" y="272" font-size="12" fill="#544b42" text-anchor="middle">{t["b_foot"]}</text>',
        "</svg>\n",
    ]
    return "\n".join(lines)

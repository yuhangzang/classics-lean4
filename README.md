# Classics in Lean 4

[![Lean CI](https://github.com/yuhangzang/classics-lean4/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/yuhangzang/classics-lean4/actions/workflows/lean_action_ci.yml)

Machine-checked Lean 4 / Mathlib4 formalizations of classic theorems from the history of mathematics, geometry, and computing—companion repository to the bilingual translation series at [yuhangzang.github.io/translations/](https://yuhangzang.github.io/translations/).

## Formalized Modules

### A. B. Kempe, *How to Draw a Straight Line* (1877)

Companion translation: [《怎样画一条直线》](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/)

| Module | Classic Mechanism & Theorems | Key Results (zero `sorry`) |
|:--|:--|:--|
| [`ClassicsLean4/Kempe1877/Peaucellier.lean`](ClassicsLean4/Kempe1877/Peaucellier.lean) | **Peaucellier–Lipkin 7-bar linkage** (1864; Ch. 3, Figs. 5–9) | `midpoint_eq`, `inner_eq` (`⟪C - O, P - O⟫ = L² - r²`), `mul_dist_eq`, `eq_inversion` (via Mathlib `EuclideanGeometry.inversion`), `mem_perpBisector`, unified positive/negative cell straight-line theorem `inner_tracer_eq` |
| [`ClassicsLean4/Kempe1877/Hart.lean`](ClassicsLean4/Kempe1877/Hart.lean) | **Hart's 4-bar inversor / 5-bar straight-line linkage** (1874; Ch. 4, Fig. 12) | Purely from the four bar lengths + `A + C ≠ B + D`: `C_sub_A_eq_smul_u`, `hart_inner_eq` (`⟪C'(t) - O(t), P(t) - O(t)⟫ = t(1-t)(b² - a²)`), `hart_eq_inversion`, `hart_mem_perpBisector`, `hart_straight_line` |
| [`ClassicsLean4/Kempe1877/Trisector.lean`](ClassicsLean4/Kempe1877/Trisector.lean) | **Kempe's angle doubler (reversor) & angle trisector** (1875; Ch. 6, Figs. 30–32) | Exact antiparallelogram closed form `E_eq`, similarity identity `pinned_point_eq_mul`, `kempe_angle_doubler` (`C / B = B / A`), `kempe_angle_trisector` (`D / A = (B / A) ^ 3`) |

## Build & Verify

```bash
lake exe cache get
lake build
```

All theorems build cleanly against Mathlib4 with **zero `sorry`** and **no custom axioms**.

## License

Apache-2.0

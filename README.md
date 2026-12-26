<h1 align="center">Classics in Lean 4</h1>

<p align="center">
  <strong>English</strong> · <a href="./README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="Formalized Theorems" width="480">
</p>

Lean 4 proofs of results from historical texts, with the assumptions behind the diagrams made explicit.

## F001 · Linkage Theorems for Straight-Line Motion and Angle Trisection

A. B. Kempe (1877) · *How to Draw a Straight Line*

Both straight-line mechanisms use the **circle inversion theorem**. A circle through the center of inversion, with the center itself excluded, maps to a straight line.

- **Exact straight-line motion of the Peaucellier–Lipkin linkage.** For bar lengths $L > r$, the input $C$ and tracer $P$ satisfy $OC \cdot OP = L^2 - r^2$. As $C$ moves along a circle through the fixed pivot $O$ with $C \ne O$, the tracer $P$ stays on a fixed line.
- **Exact inversion by Hart’s four-bar linkage.** For bar lengths $a < b$ and a common division ratio $0 < t < 1$, the crossed linkage makes the input and output points inverse to each other in a circle of radius $R$, where $R^2 = t(1-t)(b^2-a^2)$.
- **Exactness of Kempe’s angle trisector.** The nested linkages force equal signed turns between successive rays. When each turn $\theta$ satisfies $0 < |\theta| < 60^\circ$, the two inner rays trisect the smaller angle between the outer rays.

[Claim-by-claim comparison](ClassicsLean4/Kempe1877/README.md) · [Statements](ClassicsLean4/Kempe1877/Statements.lean) · [Proofs](ClassicsLean4/Kempe1877/) · [Chinese translation](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [English write-up](https://yuhangzang.github.io/translations/formalization/kempe-1877/) · [Chinese write-up](https://yuhangzang.github.io/zh/translations/formalization/kempe-1877/)

## Quick Start

```bash
lake exe cache get
lake build
python3 scripts/check_statements.py
```

[Classics in Translation](https://yuhangzang.github.io/translations/) · [Executable Classics](https://github.com/yuhangzang/classics-sim)

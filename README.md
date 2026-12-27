<h1 align="center">Classics in Lean 4</h1>

<p align="center">
  <strong>English</strong> · <a href="./README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="Formalized Theorems" width="480">
</p>

Lean 4 proofs of results from historical texts, with the assumptions behind the diagrams made explicit.

## Kempe (1877): Linkage Theorems for Straight-Line Motion and Angle Trisection

A. B. Kempe (1877) · *How to Draw a Straight Line*

Can pin-jointed bars alone (without a straightedge) draw an exact straight line and trisect an arbitrary angle? In his 1877 lecture, Kempe presented Peaucellier’s straight-line cell, Hart’s five-bar inversor, and an eight-bar angle trisector, leaving several non-degeneracy conditions and turn-angle bounds implicit in the diagrams. This directory formalizes nine core claims from the lecture in Lean 4 with machine-checked proofs and accompanies them with verified counterexamples when the implicit hypotheses are dropped.

[Claim-by-claim comparison](ClassicsLean4/Kempe1877/README.md) · [Statements](ClassicsLean4/Kempe1877/Statements.lean) · [Proofs](ClassicsLean4/Kempe1877/) · [Chinese translation](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [English write-up](https://yuhangzang.github.io/blog/math/kempe-1877/) · [Chinese write-up](https://yuhangzang.github.io/zh/blog/math/kempe-1877/)

## Quick Start

```bash
lake exe cache get
lake build
python3 scripts/check_statements.py
```

[Math & Proofs](https://yuhangzang.github.io/blog/math/) · [Classics in Translation](https://yuhangzang.github.io/translations/) · [Executable Classics](https://github.com/yuhangzang/classics-sim)

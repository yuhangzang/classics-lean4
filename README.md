<h1 align="center">Classics in Lean 4</h1>

<p align="center">
  <strong>English</strong> · <a href="./README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="Formalized Theorems" width="480">
</p>

Lean 4 proofs of results from historical texts, with the assumptions behind the diagrams made explicit.

## F001 · A. B. Kempe (1877)

We use circle inversion to prove that the Peaucellier–Lipkin and Hart linkages in *How to Draw a Straight Line* trace straight lines.

Kempe’s trisector illustrates a subtlety. Three successive 90° turns leave the outer rays only 90° apart. The proof of internal trisection works in either direction when each turn has magnitude strictly between 0° and 60°.

[Proofs](ClassicsLean4/Kempe1877/) · [Chinese translation](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [English write-up](https://yuhangzang.github.io/translations/formalization/kempe-1877/) · [Chinese write-up](https://yuhangzang.github.io/zh/translations/formalization/kempe-1877/)

## Quick Start

```bash
lake exe cache get
lake build
```

[Classics in Translation](https://yuhangzang.github.io/translations/) · [Executable Classics](https://github.com/yuhangzang/classics-sim)

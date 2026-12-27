<h1 align="center">Classics in Lean 4</h1>

<p align="center">
  <strong>English</strong> · <a href="./README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="Formalized Theorems" width="480">
</p>

Lean 4 proofs of results from historical texts, with the assumptions behind the diagrams and algebraic reductions made explicit.

## Kruppa (1913) – Demazure (1988): Formalizing the Bridge from Epipolar Sextics to Essential-Matrix Cubics

E. Kruppa (1913) · *Zur Ermittlung eines Objektes aus zwei Perspektiven mit innerer Orientierung* & M. Demazure (1988) · *Sur deux problèmes de reconstruction*

How do Erwin Kruppa’s 1913 epipolar sextics for the calibrated five-point problem connect to Michel Demazure’s 1988 cubic essential-matrix equations, and what algebraic conditions govern each step of the equivalence? Replacing camera-frame inverses with adjugates turns the shared `2 × 2` Gram-matrix factorization into a completely division-free identity over arbitrary commutative rings, pairs the four sufficient bridge conditions with verified boundary counterexamples when dropped (including `char K = 2` over `𝔽₂`), and certifies both Faugeras & Maybank’s 1990 ten-real-root decic and exact ten-representative unique coverage (`∃! i`) of complex solutions on a calibrated stereo scene.

[Claim-by-claim comparison](ClassicsLean4/KruppaDemazure/README.md) · [Statements](ClassicsLean4/KruppaDemazure/Statements.lean) · [Proofs](ClassicsLean4/KruppaDemazure/) · [Chinese translation](https://yuhangzang.github.io/zh/translations/kruppa-1913/) · [English write-up](https://yuhangzang.github.io/blog/math/kruppa-demazure/) · [Chinese write-up](https://yuhangzang.github.io/zh/blog/math/kruppa-demazure/)

## Kempe (1877): Linkage Theorems for Straight-Line Motion and Angle Trisection

A. B. Kempe (1877) · *How to Draw a Straight Line*

Can pin-jointed bars alone (without a straightedge) draw an exact straight line and trisect an arbitrary angle? In his 1877 lecture, Kempe presented Peaucellier’s straight-line cell, Hart’s five-bar inversor, and an eight-bar angle trisector, leaving several non-degeneracy conditions and turn-angle bounds implicit in the diagrams. This directory formalizes nine core claims from the lecture in Lean 4 with machine-checked proofs and accompanies them with verified counterexamples when the implicit hypotheses are dropped.

[Claim-by-claim comparison](ClassicsLean4/Kempe1877/README.md) · [Statements](ClassicsLean4/Kempe1877/Statements.lean) · [Proofs](ClassicsLean4/Kempe1877/) · [Chinese translation](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [English write-up](https://yuhangzang.github.io/blog/math/kempe-1877/) · [Chinese write-up](https://yuhangzang.github.io/zh/blog/math/kempe-1877/)

## Quick Start

```bash
lake exe cache get
lake build
python3 scripts/check_statements.py
python3 scripts/verify_kruppa_certificates.py
```

[Math & Proofs](https://yuhangzang.github.io/blog/math/) · [Classics in Translation](https://yuhangzang.github.io/translations/) · [Executable Classics](https://github.com/yuhangzang/classics-sim)

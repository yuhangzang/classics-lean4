<h1 align="center">Classics in Lean 4 (<code>classics-lean4</code>)</h1>

<p align="center">
  <img src="assets/cover.svg" alt="Classics in Lean 4 Cover" width="560">
</p>

<div align="center">

[![Lean CI](https://github.com/yuhangzang/classics-lean4/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/yuhangzang/classics-lean4/actions/workflows/lean_action_ci.yml)
[![Modules](https://img.shields.io/badge/Modules-1_Published-1b2c44)](#modules)
[![Lean 4](https://img.shields.io/badge/Lean_4-Mathlib4-4c6ef5)](#quick-start)
[![License](https://img.shields.io/badge/License-Apache--2.0-green)](LICENSE)
<br>
[![Translations](https://img.shields.io/badge/📚_Classics_in_Translation-30_Books-1f3b4d)](https://yuhangzang.github.io/translations/)
[![Textual Notes](https://img.shields.io/badge/📝_Textual_Notes-yuhangzang.github.io-213630)](https://yuhangzang.github.io/translations/notes/)
[![Simulations](https://img.shields.io/badge/🔬_Executable_Classics-classics--sim-462229)](https://github.com/yuhangzang/classics-sim)
[![Write-ups](https://img.shields.io/badge/✓_Formalized_Theorems-Write--ups-2b4c7e)](https://yuhangzang.github.io/translations/formalization/)

</div>

> **Classic theorems from the history of geometry, logic, and computing — formalized in Lean 4 and built on Mathlib4.**

---

Historical lectures and treatises often prove landmark results through geometric symmetry and diagrams, leaving non-degeneracy and branch conditions implicit. **Classics in Lean 4 (`classics-lean4`)** formalizes selected theorems directly from primary texts in Lean 4 / Mathlib4, connecting classic proofs to reusable modern abstractions.

### Design Principles

- **Built directly on Mathlib4.** Rather than creating isolated toy axioms, proofs connect historical constructions to existing Mathlib4 abstractions (such as `EuclideanGeometry.inversion` and `AffineSubspace.perpBisector`).
- **Explicit hypotheses.** Every hidden geometric branch or non-degeneracy condition (e.g., crossed antiparallelogram vs. uncrossed parallelogram) is stated and proved cleanly.
- **Modular & extensible.** Each classic occupies its own namespace under `ClassicsLean4/<AuthorYear>/`, designed to expand steadily alongside our translation series.

---

## The Classics Family

This repository is part of an open-scholarship series connecting primary-source translations, textual collation, formal proofs, and executable reproductions:

| Project | What’s inside | Use it when you want to |
|---|---|---|
| **[Classics in Translation](https://yuhangzang.github.io/translations/)** | 30 annotated translations of public-domain classics in computing, vision, and optics (Leibniz, Lambert, Babbage, Lovelace, Boole, Wheatstone, Panum, Helmholtz, Kempe, Kruppa, …) | Read the primary texts with redrawn figures, interactive demos, and historical context |
| **[Textual Notes](https://yuhangzang.github.io/translations/notes/)** | Primary-edition collation, experimental apparatus audits, and quantitative recalculations (Lambert 1760, Panum 1858, …) | Check printing discrepancies, experimental setups, and line-by-line table recalculations |
| **[Classics in Lean 4](https://github.com/yuhangzang/classics-lean4)** *(this repo)* | Machine-checked Lean 4 / Mathlib4 formalizations of classic theorems (Kempe 1877 linkages, …) | Inspect or reuse formal proofs built on Mathlib4 |
| **[Executable Classics](https://github.com/yuhangzang/classics-sim)** | Exact symbolic & numerical reproductions of classic equations and algorithms (Kruppa 1913, …) | Run primary-source equations directly and audit them against modern algorithms |

---

## Modules

| ID | Status | Classic | Namespace | Theorems Formalized | Links |
|:--:|:--:|---|---|---|---|
| **F001** | Published | **A. B. Kempe (1877)** — *How to Draw a Straight Line* | [`Kempe1877`](ClassicsLean4/Kempe1877/) | Peaucellier–Lipkin 7-bar linkage (positive & negative cells), Hart 4-bar inversor / 5-bar straight line, Kempe angle doubler & trisector | [Details](#f001--a-b-kempe-1877) · [Write-up (EN)](https://yuhangzang.github.io/translations/formalization/kempe-1877/) · [中文](https://yuhangzang.github.io/zh/translations/formalization/kempe-1877/) |
| **F002** | Planned | **George Boole (1847)** — *The Mathematical Analysis of Logic* | `Boole1847` | Boolean expansion theorem and elective-equation solvability conditions | [Translation](https://yuhangzang.github.io/zh/translations/boole-logic-1847/) |
| **F003** | Planned | **J. H. Lambert (1760)** — *Photometria* | `Lambert1760` | Lambert cosine law & diffuse sphere-to-plane radiometric identities | [Translation](https://yuhangzang.github.io/zh/translations/lambert-photometria-1760/) |
| **F004** | Planned | **Charles Babbage (1822 / 1837)** — Method of Finite Differences | `Babbage1822` | Polynomial $n$-th constant-difference recurrence and piecewise-law shift theorem | [Translation](https://yuhangzang.github.io/zh/translations/babbage-bridgewater-1837/) |

---

## F001 · A. B. Kempe (1877)

- **Source:** A. B. Kempe, *How to Draw a Straight Line: A Lecture on Linkages*, Macmillan, London, 1877.
- **Companion translation:** [《怎样画一条直线》](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/)
- **Companion write-up:** [English](https://yuhangzang.github.io/translations/formalization/kempe-1877/) · [中文](https://yuhangzang.github.io/zh/translations/formalization/kempe-1877/)

| Module | Classic Mechanism | Main Theorems |
|---|---|---|
| [`Peaucellier.lean`](ClassicsLean4/Kempe1877/Peaucellier.lean) | **Peaucellier–Lipkin 7-bar linkage** (1864; Ch. 3, Figs. 5–9) | `midpoint_eq`, `inner_eq`, `mul_dist_eq`, `eq_inversion`, `mem_perpBisector`, `inner_tracer_eq` (unified positive & negative cells) |
| [`Hart.lean`](ClassicsLean4/Kempe1877/Hart.lean) | **Hart’s 4-bar inversor / 5-bar straight-line linkage** (1874; Ch. 4, Fig. 12) | Purely from the four bar lengths + `A + C ≠ B + D`: `C_sub_A_eq_smul_u`, `hart_inner_eq`, `hart_eq_inversion`, `hart_mem_perpBisector`, `hart_straight_line` |
| [`Trisector.lean`](ClassicsLean4/Kempe1877/Trisector.lean) | **Kempe’s angle doubler & angle trisector** (1875; Ch. 6, Figs. 30–32) | `E_eq`, `pinned_point_eq_mul`, `kempe_angle_doubler`, `kempe_angle_trisector`, `kempe_internal_trisection` |

**Which angle is trisected?** `kempe_angle_trisector` proves equal successive complex ratios and $D/A=(B/A)^3$. Three 90° turns, for example, accumulate to 270° even though the outer rays enclose a smaller angle of 90°. For $0 < |\arg(B/A)| < \pi/3$, `kempe_internal_trisection` proves that the rays OB and OC lie one third and two thirds of the way from OA to OD along the smaller angle, in either orientation.

---

## Repository Layout

```text
classics-lean4/
├── assets/
│   └── cover.svg
├── ClassicsLean4.lean
├── ClassicsLean4/
│   └── Kempe1877/               # F001: A. B. Kempe (1877)
│       ├── Peaucellier.lean
│       ├── Hart.lean
│       └── Trisector.lean
└── lakefile.toml
```

## Quick Start

```bash
git clone https://github.com/yuhangzang/classics-lean4.git
cd classics-lean4
lake exe cache get
lake build
```

All main theorems rely solely on Lean 4’s standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## License

Apache-2.0

import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Peaucellier–Lipkin Linkage (1864; Kempe, *How to Draw a Straight Line*, 1877, Ch. 3)

We formalize the exact straight-line motion of the Peaucellier–Lipkin seven-bar linkage
directly on top of Mathlib's `EuclideanGeometry.inversion` and `AffineSubspace.perpBisector`.

## Main definitions and theorems

* `Kempe1877.PeaucellierCell`: a six-bar Peaucellier cell `(O, A, B, C, P)` in the Euclidean
  plane `ℝ²` consisting of two equal long bars `OA = OB = L` and a non-degenerate rhombus
  `ACBP` of side `r` (`A ≠ B`, `C ≠ P`).
* `Kempe1877.PeaucellierCell.midpoint_eq`: in a non-degenerate Peaucellier cell, the diagonals
  `AB` and `CP` share the same midpoint (`C + P = A + B`).
* `Kempe1877.PeaucellierCell.inner_eq`: coordinate-free signed inversion identity
  `⟪C - O, P - O⟫ = L ^ 2 - r ^ 2`.
* `Kempe1877.PeaucellierCell.eq_inversion`: when `L > r`, the tracer joint `P` is literally
  `EuclideanGeometry.inversion O (Real.sqrt (L ^ 2 - r ^ 2)) C`.
* `Kempe1877.PeaucellierCell.mem_perpBisector`: when the input joint `C` is driven on a circle
  through `O` centered at `Q ≠ O` (`dist C Q = dist Q O`, `C ≠ O`), the tracer `P` lies strictly
  on the fixed straight line `AffineSubspace.perpBisector O (inversion O √(L² - r²) Q)`.
* `Kempe1877.PeaucellierCell.inner_tracer_eq`: explicit straight-line equation
  `⟪P - O, Q - O⟫ = (L ^ 2 - r ^ 2) / 2`, corresponding to Kempe's formula `OM = (L² - r²) / (2·OQ)`.
* `Kempe1877.PeaucellierCell.eq_neg_inversion_and_line`: Kempe's compact negative cell (`L < r`,
  Fig. 9), where `C` and `P` lie on opposite sides of `O` with `⟪C - O, P - O⟫ = -(r ^ 2 - L ^ 2)`,
  still tracing an exact straight line `⟪P - O, Q - O⟫ = -(r ^ 2 - L ^ 2) / 2`.
-/

noncomputable section

open scoped RealInnerProductSpace
open EuclideanGeometry AffineSubspace

namespace Kempe1877

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Helper: in `ℝ²`, two vectors orthogonal to the same nonzero vector are collinear
(one is a scalar multiple of the other, or symmetrically their cross product vanishes). -/
lemma inner_zero_det_zero {v u w : Plane} (hv : v ≠ 0)
    (hu : ⟪v, u⟫ = 0) (hw : ⟪v, w⟫ = 0) :
    u 0 * w 1 - u 1 * w 0 = 0 := by
  have h1 : v 0 * u 0 + v 1 * u 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hu
  have h2 : v 0 * w 0 + v 1 * w 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hw
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hv01 with hv0 | hv1
  · apply mul_left_cancel₀ hv0
    linear_combination w 1 * h1 - u 1 * h2
  · apply mul_left_cancel₀ hv1
    linear_combination u 0 * h2 - w 0 * h1

/-- In `ℝ²`, if `u` and `w` are both orthogonal to a nonzero vector `v`, then
`⟪u, w⟫ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2`. -/
lemma sq_inner_eq_mul_sq_norm_of_perp {v u w : Plane} (hv : v ≠ 0)
    (hu : ⟪v, u⟫ = 0) (hw : ⟪v, w⟫ = 0) :
    ⟪u, w⟫ ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  have hdet := inner_zero_det_zero hv hu hw
  have hiu : ⟪u, w⟫ = u 0 * w 0 + u 1 * w 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hnu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq]
  have hnw : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq]
  rw [hiu, hnu, hnw]
  linear_combination -(u 0 * w 1 - u 1 * w 0) * hdet

/-- In `ℝ²`, if `u` and `w` are both orthogonal to a nonzero vector `v` and `u ≠ 0`, then
`w = (⟪u, w⟫ / ‖u‖ ^ 2) • u`. -/
lemma eq_smul_of_perp {v u w : Plane} (hv : v ≠ 0) (hu0 : u ≠ 0)
    (hu : ⟪v, u⟫ = 0) (hw : ⟪v, w⟫ = 0) :
    w = (⟪u, w⟫ / ‖u‖ ^ 2) • u := by
  have hdet := inner_zero_det_zero hv hu hw
  have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  have hiu : ⟪u, w⟫ = u 0 * w 0 + u 1 * w 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hnu_eq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, sq]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [hiu, hnu_eq]
  have hden : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by rwa [← hnu_eq]
  fin_cases i
  · change w 0 = (u 0 * w 0 + u 1 * w 1) / (u 0 ^ 2 + u 1 ^ 2) * u 0
    field_simp [hden]
    linear_combination -u 1 * hdet
  · change w 1 = (u 0 * w 0 + u 1 * w 1) / (u 0 ^ 2 + u 1 ^ 2) * u 1
    field_simp [hden]
    linear_combination u 0 * hdet

/-- A six-bar Peaucellier cell `(O, A, B, C, P)` in the Euclidean plane:
two equal drive arms `OA = OB = L` attached to opposite vertices `A, B` of a non-degenerate
rhombus `ACBP` of side `r` (`A ≠ B` and `C ≠ P`). -/
structure PeaucellierCell (L r : ℝ) where
  O : Plane
  A : Plane
  B : Plane
  C : Plane
  P : Plane
  dist_OA : dist O A = L
  dist_OB : dist O B = L
  dist_AC : dist A C = r
  dist_BC : dist B C = r
  dist_AP : dist A P = r
  dist_BP : dist B P = r
  ne_AB : A ≠ B
  ne_CP : C ≠ P

namespace PeaucellierCell

variable {L r : ℝ} (cell : PeaucellierCell L r)

/-- The center `M` of the diagonal `AB`. -/
def M : Plane := midpoint ℝ cell.A cell.B

/-- Helper: if a point `X` is equidistant from `A` and `B`, then `X - M ⊥ A - B`. -/
lemma inner_sub_M_eq_zero {X : Plane} (hX : dist X cell.A = dist X cell.B) :
    ⟪cell.A - cell.B, X - cell.M⟫ = 0 := by
  have hsq : ‖X - cell.A‖ ^ 2 = ‖X - cell.B‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hX]
  have hM : cell.M = (2 : ℝ)⁻¹ • (cell.A + cell.B) := by
    simp [M, midpoint_eq_smul_add]
  have hnorm : ‖X - cell.A‖ ^ 2 - ‖X - cell.B‖ ^ 2 =
      -2 * ⟪cell.A - cell.B, X - cell.M⟫ := by
    rw [hM, norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, inner_smul_right,
      inner_sub_left, inner_sub_left, inner_add_right, inner_add_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm cell.B cell.A, real_inner_comm cell.A X, real_inner_comm cell.B X]
    ring
  linarith

lemma O_perp : ⟪cell.A - cell.B, cell.O - cell.M⟫ = 0 :=
  cell.inner_sub_M_eq_zero (cell.dist_OA.trans cell.dist_OB.symm)

lemma C_perp : ⟪cell.A - cell.B, cell.C - cell.M⟫ = 0 :=
  cell.inner_sub_M_eq_zero (by rw [dist_comm, cell.dist_AC, dist_comm, cell.dist_BC])

lemma P_perp : ⟪cell.A - cell.B, cell.P - cell.M⟫ = 0 :=
  cell.inner_sub_M_eq_zero (by rw [dist_comm, cell.dist_AP, dist_comm, cell.dist_BP])

lemma AB_sub_ne_zero : cell.A - cell.B ≠ 0 := sub_ne_zero.mpr cell.ne_AB

/-- The squared norm of `C - M` equals the squared norm of `P - M`, both equal to
`r ^ 2 - ‖A - M‖ ^ 2`. -/
lemma norm_sq_C_sub_M : ‖cell.C - cell.M‖ ^ 2 = r ^ 2 - ‖cell.A - cell.M‖ ^ 2 := by
  have hAM : cell.A - cell.M = (2 : ℝ)⁻¹ • (cell.A - cell.B) := by
    simp [M, midpoint_eq_smul_add]; module
  have hperp : ⟪cell.A - cell.M, cell.C - cell.M⟫ = 0 := by
    rw [hAM, inner_smul_left]; simp [cell.C_perp]
  have hAC : ‖cell.A - cell.C‖ ^ 2 = r ^ 2 := by
    simpa [dist_eq_norm] using congrArg (· ^ 2) cell.dist_AC
  have hpyth : ‖cell.A - cell.C‖ ^ 2 = ‖cell.A - cell.M‖ ^ 2 + ‖cell.C - cell.M‖ ^ 2 := by
    have : cell.A - cell.C = (cell.A - cell.M) - (cell.C - cell.M) := by abel
    rw [this, norm_sub_sq_real, hperp]; ring
  linarith

lemma norm_sq_P_sub_M : ‖cell.P - cell.M‖ ^ 2 = r ^ 2 - ‖cell.A - cell.M‖ ^ 2 := by
  have hAM : cell.A - cell.M = (2 : ℝ)⁻¹ • (cell.A - cell.B) := by
    simp [M, midpoint_eq_smul_add]; module
  have hperp : ⟪cell.A - cell.M, cell.P - cell.M⟫ = 0 := by
    rw [hAM, inner_smul_left]; simp [cell.P_perp]
  have hAP : ‖cell.A - cell.P‖ ^ 2 = r ^ 2 := by
    simpa [dist_eq_norm] using congrArg (· ^ 2) cell.dist_AP
  have hpyth : ‖cell.A - cell.P‖ ^ 2 = ‖cell.A - cell.M‖ ^ 2 + ‖cell.P - cell.M‖ ^ 2 := by
    have : cell.A - cell.P = (cell.A - cell.M) - (cell.P - cell.M) := by abel
    rw [this, norm_sub_sq_real, hperp]; ring
  linarith

lemma norm_sq_O_sub_M : ‖cell.O - cell.M‖ ^ 2 = L ^ 2 - ‖cell.A - cell.M‖ ^ 2 := by
  have hAM : cell.A - cell.M = (2 : ℝ)⁻¹ • (cell.A - cell.B) := by
    simp [M, midpoint_eq_smul_add]; module
  have hperp : ⟪cell.A - cell.M, cell.O - cell.M⟫ = 0 := by
    rw [hAM, inner_smul_left]; simp [cell.O_perp]
  have hOA : ‖cell.O - cell.A‖ ^ 2 = L ^ 2 := by
    simpa [dist_eq_norm] using congrArg (· ^ 2) cell.dist_OA
  have hpyth : ‖cell.O - cell.A‖ ^ 2 = ‖cell.O - cell.M‖ ^ 2 + ‖cell.A - cell.M‖ ^ 2 := by
    have : cell.O - cell.A = (cell.O - cell.M) - (cell.A - cell.M) := by abel
    rw [this, norm_sub_sq_real, real_inner_comm, hperp]; ring
  linarith

/-- In a non-degenerate rhombus (`A ≠ B`, `C ≠ P`), `P - M = -(C - M)`. -/
lemma P_sub_M_eq_neg_C_sub_M : cell.P - cell.M = -(cell.C - cell.M) := by
  have hnorm_eq : ‖cell.C - cell.M‖ ^ 2 = ‖cell.P - cell.M‖ ^ 2 := by
    rw [cell.norm_sq_C_sub_M, cell.norm_sq_P_sub_M]
  have hC0 : cell.C - cell.M ≠ 0 := by
    intro h0
    have hP0 : cell.P - cell.M = 0 := by
      have : ‖cell.P - cell.M‖ ^ 2 = 0 := by rw [← hnorm_eq, h0, norm_zero, zero_pow two_ne_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
    apply cell.ne_CP
    have hCM : cell.C = cell.M := sub_eq_zero.mp h0
    have hPM : cell.P = cell.M := sub_eq_zero.mp hP0
    exact hCM.trans hPM.symm
  have hsmul := eq_smul_of_perp cell.AB_sub_ne_zero hC0 cell.C_perp cell.P_perp
  set k : ℝ := ⟪cell.C - cell.M, cell.P - cell.M⟫ / ‖cell.C - cell.M‖ ^ 2
  have hk2 : k ^ 2 = 1 := by
    have hsq := sq_inner_eq_mul_sq_norm_of_perp cell.AB_sub_ne_zero cell.C_perp cell.P_perp
    have hnu : ‖cell.C - cell.M‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hC0)
    dsimp only [k]
    rw [div_pow, hsq, ← hnorm_eq, ← sq, div_self (pow_ne_zero 2 hnu)]
  rcases sq_eq_one_iff.mp hk2 with hk1 | hkneg1
  · exfalso
    apply cell.ne_CP
    have : cell.P - cell.M = cell.C - cell.M := by simpa [hk1] using hsmul
    exact (sub_left_inj.mp this).symm
  · simpa [hkneg1] using hsmul

/-- The diagonals of the Peaucellier rhombus share the same midpoint: `C + P = A + B`. -/
theorem midpoint_eq : midpoint ℝ cell.C cell.P = midpoint ℝ cell.A cell.B := by
  have h := cell.P_sub_M_eq_neg_C_sub_M
  have hsum : cell.C + cell.P = (2 : ℝ) • cell.M := by
    have : cell.C + cell.P - (2 : ℝ) • cell.M = 0 := by
      rw [two_smul]
      have h1 : cell.C + cell.P - (cell.M + cell.M) = (cell.C - cell.M) + (cell.P - cell.M) := by
        abel
      rw [h1, h, add_neg_cancel]
    exact sub_eq_zero.mp this
  rw [midpoint_eq_smul_add, hsum, smul_smul]
  norm_num [M]

/-- **Fundamental signed inversion identity of the Peaucellier cell**:
`⟪C - O, P - O⟫ = L ^ 2 - r ^ 2`, independent of the linkage angle. -/
theorem inner_eq : ⟪cell.C - cell.O, cell.P - cell.O⟫ = L ^ 2 - r ^ 2 := by
  have hgen : ∀ u v : Plane, ⟪v - u, -v - u⟫ = ‖u‖ ^ 2 - ‖v‖ ^ 2 := fun u v => by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  have hCO : cell.C - cell.O = (cell.C - cell.M) - (cell.O - cell.M) := by abel
  have hPO : cell.P - cell.O = -(cell.C - cell.M) - (cell.O - cell.M) := by
    rw [← cell.P_sub_M_eq_neg_C_sub_M]; abel
  rw [hCO, hPO, hgen, cell.norm_sq_O_sub_M, cell.norm_sq_C_sub_M]
  ring

/-- The vectors `C - O` and `P - O` are both orthogonal to `A - B`, hence `O, C, P` are collinear. -/
lemma C_sub_O_perp : ⟪cell.A - cell.B, cell.C - cell.O⟫ = 0 := by
  have : cell.C - cell.O = (cell.C - cell.M) - (cell.O - cell.M) := by abel
  rw [this, inner_sub_right, cell.C_perp, cell.O_perp, sub_self]

lemma P_sub_O_perp : ⟪cell.A - cell.B, cell.P - cell.O⟫ = 0 := by
  have : cell.P - cell.O = (cell.P - cell.M) - (cell.O - cell.M) := by abel
  rw [this, inner_sub_right, cell.P_perp, cell.O_perp, sub_self]

/-- **Vector inversion formula**: whenever `C ≠ O`,
`P - O = ((L ^ 2 - r ^ 2) / dist C O ^ 2) • (C - O)`.
This covers both the positive cell (`L > r`, Fig. 5–7) and Kempe's compact negative cell
(`L < r`, Fig. 9). -/
theorem vsub_eq_smul (hCO : cell.C ≠ cell.O) :
    cell.P - cell.O = ((L ^ 2 - r ^ 2) / dist cell.C cell.O ^ 2) • (cell.C - cell.O) := by
  have hCO0 : cell.C - cell.O ≠ 0 := sub_ne_zero.mpr hCO
  have hsmul := eq_smul_of_perp cell.AB_sub_ne_zero hCO0 cell.C_sub_O_perp cell.P_sub_O_perp
  rwa [cell.inner_eq, ← dist_eq_norm] at hsmul

/-- **Product of distances invariant** (`OC · OP = |L² - r²|`, Kempe Ch. 3, Fig. 7). -/
theorem mul_dist_eq : dist cell.C cell.O * dist cell.P cell.O = |L ^ 2 - r ^ 2| := by
  have hsq := sq_inner_eq_mul_sq_norm_of_perp cell.AB_sub_ne_zero cell.C_sub_O_perp cell.P_sub_O_perp
  rw [cell.inner_eq, ← dist_eq_norm, ← dist_eq_norm, ← mul_pow] at hsq
  have hnn : 0 ≤ dist cell.C cell.O * dist cell.P cell.O := mul_nonneg dist_nonneg dist_nonneg
  have h1 := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnn] at h1
  exact h1.symm

/-- **Peaucellier cell as exact Mathlib circle inversion** (when `L > r` and `C ≠ O`):
`P = EuclideanGeometry.inversion O (Real.sqrt (L ^ 2 - r ^ 2)) C`. -/
theorem eq_inversion (hLr : r ^ 2 < L ^ 2) (hCO : cell.C ≠ cell.O) :
    cell.P = EuclideanGeometry.inversion cell.O (Real.sqrt (L ^ 2 - r ^ 2)) cell.C := by
  have hpos : 0 ≤ L ^ 2 - r ^ 2 := by linarith
  have h := cell.vsub_eq_smul hCO
  rw [EuclideanGeometry.inversion, vadd_eq_add, vsub_eq_sub, div_pow, Real.sq_sqrt hpos]
  exact eq_add_of_sub_eq h

/-- **Peaucellier–Lipkin Straight-Line Theorem (Mathlib `perpBisector` form)**:
When `L > r` and the input joint `C` moves along the circle through `O` centered at `Q ≠ O`
(`dist C Q = dist Q O`, `C ≠ O`), the tracer `P` lies strictly on the fixed straight line
`perpBisector O (inversion O √(L² - r²) Q)`. -/
theorem mem_perpBisector (hLr : r ^ 2 < L ^ 2) {Q : Plane}
    (hQO : Q ≠ cell.O) (hCO : cell.C ≠ cell.O) (hcircle : dist cell.C Q = dist Q cell.O) :
    cell.P ∈ perpBisector cell.O
      (EuclideanGeometry.inversion cell.O (Real.sqrt (L ^ 2 - r ^ 2)) Q) := by
  rw [cell.eq_inversion hLr hCO]
  have hR : Real.sqrt (L ^ 2 - r ^ 2) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  exact (EuclideanGeometry.inversion_mem_perpBisector_inversion_iff hR hCO hQO).2 hcircle

/-- **Unified Straight-Line Equation (both positive `L > r` and negative `L < r` cells)**:
If the driving link keeps `dist C Q = dist Q O` (circle passing through `O`) with `C ≠ O`,
then the tracer `P` satisfies the exact straight-line equation
`⟪P - O, Q - O⟫ = (L ^ 2 - r ^ 2) / 2`, i.e., `P` moves along a fixed line perpendicular to `OQ`
at signed distance `(L ^ 2 - r ^ 2) / (2 · dist Q O)` from `O` (Kempe Ch. 3, Fig. 6 & Fig. 9). -/
theorem inner_tracer_eq {Q : Plane} (hCO : cell.C ≠ cell.O)
    (hcircle : dist cell.C Q = dist Q cell.O) :
    ⟪cell.P - cell.O, Q - cell.O⟫ = (L ^ 2 - r ^ 2) / 2 := by
  have hsq : ‖cell.C - Q‖ ^ 2 = ‖Q - cell.O‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hcircle]
  have hproj : ⟪cell.C - cell.O, Q - cell.O⟫ = dist cell.C cell.O ^ 2 / 2 := by
    have hsplit : cell.C - Q = (cell.C - cell.O) - (Q - cell.O) := by abel
    rw [hsplit, norm_sub_sq_real] at hsq
    rw [dist_eq_norm]
    linarith
  rw [cell.vsub_eq_smul hCO, inner_smul_left, hproj]
  simp only [RCLike.conj_to_real]
  have hd : dist cell.C cell.O ≠ 0 := dist_ne_zero.mpr hCO
  field_simp [hd]

end PeaucellierCell

end Kempe1877

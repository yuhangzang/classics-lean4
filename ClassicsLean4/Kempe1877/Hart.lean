import ClassicsLean4.Kempe1877.Peaucellier

/-!
# Hart's Four-Bar Inversor (1874; Kempe, *How to Draw a Straight Line*, 1877, Ch. 4)

Harry Hart (1874) discovered that Peaucellier's six-bar cell can be replaced by a crossed
parallelogram (**antiparallelogram**) of only **four** bars, reducing the full straight-line
mechanism from seven bars to five.

## Main definitions and theorems

* `Kempe1877.Antiparallelogram`: four vertices `(A, B, C, D)` in `ℝ²` with equal opposite bars
  `dist A B = dist C D = a`, `dist A D = dist C B = b`, non-degenerate diagonal `B ≠ D`, and
  non-parallelogram condition `A + C ≠ B + D` (crossed configuration).
* `Kempe1877.Antiparallelogram.C_sub_A_eq`: purely from the four bar lengths and `A + C ≠ B + D`,
  the diagonal `C - A` is parallel to `D - B` with exact scalar formula
  `C - A = (-(a ^ 2 - b ^ 2) / ‖D - B‖ ^ 2) • (D - B)`.
* `Kempe1877.Antiparallelogram.collinear_points`: the four proportionally dividing points
  `O(t)`, `P(t)`, `C'(t)`, `O'(t)` on the four bars (`t ∈ ℝ`) are collinear for every configuration.
* `Kempe1877.Antiparallelogram.hart_inner_eq`: **Hart's Fundamental Inversion Identity**:
  `⟪C'(t) - O(t), P(t) - O(t)⟫ = t * (1 - t) * (b ^ 2 - a ^ 2)`, independent of the linkage angle.
* `Kempe1877.Antiparallelogram.hart_eq_inversion`: when `0 < t < 1` and `a ^ 2 < b ^ 2`,
  `P(t) = EuclideanGeometry.inversion (O t) (Real.sqrt (t * (1 - t) * (b ^ 2 - a ^ 2))) (C' t)`.
* `Kempe1877.Antiparallelogram.hart_mem_perpBisector` and
  `Kempe1877.Antiparallelogram.hart_straight_line`: driving `C'(t)` along a circle through `O(t)`
  centered at `Q ≠ O(t)` makes `P(t)` trace an exact straight line perpendicular to `O(t)Q`.
-/

noncomputable section

open scoped RealInnerProductSpace
open EuclideanGeometry AffineSubspace

namespace Kempe1877

/-- A crossed four-bar **antiparallelogram** `(A, B, C, D)` in the Euclidean plane `ℝ²`:
opposite bars have equal lengths (`AB = CD = a`, `AD = CB = b`), `B ≠ D`, and the linkage is
in its crossed configuration rather than a parallelogram (`A + C ≠ B + D`). -/
structure Antiparallelogram (a b : ℝ) where
  A : Plane
  B : Plane
  C : Plane
  D : Plane
  dist_AB : dist A B = a
  dist_CD : dist C D = a
  dist_AD : dist A D = b
  dist_CB : dist C B = b
  ne_BD : B ≠ D
  not_parallelogram : A + C ≠ B + D

namespace Antiparallelogram

variable {a b : ℝ} (ap : Antiparallelogram a b)

/-- Midpoint of the diagonal `BD`. -/
def M : Plane := midpoint ℝ ap.B ap.D

/-- Half-diagonal vector `u = (D - B) / 2`. -/
def u : Plane := (2 : ℝ)⁻¹ • (ap.D - ap.B)

lemma u_ne_zero : ap.u ≠ 0 := by
  dsimp [u]
  exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr ap.ne_BD.symm)

lemma B_eq_M_sub_u : ap.B = ap.M - ap.u := by
  simp [M, u, midpoint_eq_smul_add]; module

lemma D_eq_M_add_u : ap.D = ap.M + ap.u := by
  simp [M, u, midpoint_eq_smul_add]; module

lemma D_sub_B_eq : ap.D - ap.B = (2 : ℝ) • ap.u := by
  simp [u]

lemma inner_A_sub_M_u : 4 * ⟪ap.A - ap.M, ap.u⟫ = a ^ 2 - b ^ 2 := by
  have hAB : ‖ap.A - ap.B‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, ap.dist_AB]
  have hAD : ‖ap.A - ap.D‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, ap.dist_AD]
  have h1 : ap.A - ap.B = (ap.A - ap.M) + ap.u := by rw [ap.B_eq_M_sub_u]; abel
  have h2 : ap.A - ap.D = (ap.A - ap.M) - ap.u := by rw [ap.D_eq_M_add_u]; abel
  rw [h1, norm_add_sq_real] at hAB
  rw [h2, norm_sub_sq_real] at hAD
  linarith

lemma inner_C_sub_M_u : 4 * ⟪ap.C - ap.M, ap.u⟫ = -(a ^ 2 - b ^ 2) := by
  have hCD : ‖ap.C - ap.D‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, ap.dist_CD]
  have hCB : ‖ap.C - ap.B‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, ap.dist_CB]
  have h1 : ap.C - ap.D = (ap.C - ap.M) - ap.u := by rw [ap.D_eq_M_add_u]; abel
  have h2 : ap.C - ap.B = (ap.C - ap.M) + ap.u := by rw [ap.B_eq_M_sub_u]; abel
  rw [h1, norm_sub_sq_real] at hCD
  rw [h2, norm_add_sq_real] at hCB
  linarith

lemma norm_sq_A_sub_M_eq_C_sub_M : ‖ap.A - ap.M‖ ^ 2 = ‖ap.C - ap.M‖ ^ 2 := by
  have hAB : ‖ap.A - ap.B‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, ap.dist_AB]
  have hAD : ‖ap.A - ap.D‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, ap.dist_AD]
  have hCD : ‖ap.C - ap.D‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, ap.dist_CD]
  have hCB : ‖ap.C - ap.B‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, ap.dist_CB]
  have h1 : ap.A - ap.B = (ap.A - ap.M) + ap.u := by rw [ap.B_eq_M_sub_u]; abel
  have h2 : ap.A - ap.D = (ap.A - ap.M) - ap.u := by rw [ap.D_eq_M_add_u]; abel
  have h3 : ap.C - ap.D = (ap.C - ap.M) - ap.u := by rw [ap.D_eq_M_add_u]; abel
  have h4 : ap.C - ap.B = (ap.C - ap.M) + ap.u := by rw [ap.B_eq_M_sub_u]; abel
  rw [h1, norm_add_sq_real] at hAB
  rw [h2, norm_sub_sq_real] at hAD
  rw [h3, norm_sub_sq_real] at hCD
  rw [h4, norm_add_sq_real] at hCB
  linarith

/-- **Core reflection lemma for crossed antiparallelograms**:
purely from the four bar lengths and the non-parallelogram hypothesis `A + C ≠ B + D`,
the vector `C - A` is parallel to `u = (D - B) / 2` with exact formula
`C - A = (-2 * ⟪A - M, u⟫ / ‖u‖ ^ 2) • u`. -/
theorem C_sub_A_eq_smul_u :
    ap.C - ap.A = (-(a ^ 2 - b ^ 2) / (2 * ‖ap.u‖ ^ 2)) • ap.u := by
  -- Decompose A - M and C - M into components parallel and orthogonal to u.
  set k : ℝ := ⟪ap.A - ap.M, ap.u⟫ / ‖ap.u‖ ^ 2
  set pA : Plane := (ap.A - ap.M) - k • ap.u
  set pC : Plane := (ap.C - ap.M) + k • ap.u
  have hu : ‖ap.u‖ ≠ 0 := norm_ne_zero_iff.mpr ap.u_ne_zero
  have hA_inner : ⟪ap.A - ap.M, ap.u⟫ = k * ‖ap.u‖ ^ 2 := by
    dsimp [k]; field_simp [hu]
  have hC_inner : ⟪ap.C - ap.M, ap.u⟫ = -(k * ‖ap.u‖ ^ 2) := by
    have := ap.inner_A_sub_M_u
    have := ap.inner_C_sub_M_u
    linarith
  have hpA : ⟪ap.u, pA⟫ = 0 := by
    dsimp [pA]
    rw [inner_sub_right, inner_smul_right, real_inner_comm (ap.A - ap.M) ap.u,
      real_inner_self_eq_norm_sq, hA_inner]
    ring
  have hpC : ⟪ap.u, pC⟫ = 0 := by
    dsimp [pC]
    rw [inner_add_right, inner_smul_right, real_inner_comm (ap.C - ap.M) ap.u,
      real_inner_self_eq_norm_sq, hC_inner]
    ring
  have hnorm_p : ‖pA‖ ^ 2 = ‖pC‖ ^ 2 := by
    have h1 : ‖pA‖ ^ 2 = ‖ap.A - ap.M‖ ^ 2 - k ^ 2 * ‖ap.u‖ ^ 2 := by
      dsimp [pA]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hA_inner]
      ring
    have h2 : ‖pC‖ ^ 2 = ‖ap.C - ap.M‖ ^ 2 - k ^ 2 * ‖ap.u‖ ^ 2 := by
      dsimp [pC]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hC_inner]
      ring
    rw [h1, h2, ap.norm_sq_A_sub_M_eq_C_sub_M]
  have hp_eq : pC = pA := by
    by_cases hpA0 : pA = 0
    · have hpC0 : pC = 0 := by
        have : ‖pC‖ ^ 2 = 0 := by rw [← hnorm_p, hpA0, norm_zero, zero_pow two_ne_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      rw [hpA0, hpC0]
    · have hsmul := eq_smul_of_perp ap.u_ne_zero hpA0 hpA hpC
      set s : ℝ := ⟪pA, pC⟫ / ‖pA‖ ^ 2
      have hs2 : s ^ 2 = 1 := by
        have hsq := sq_inner_eq_mul_sq_norm_of_perp ap.u_ne_zero hpA hpC
        have hnp : ‖pA‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hpA0)
        dsimp [s]
        rw [div_pow, hsq, ← hnorm_p, ← sq, div_self (pow_ne_zero 2 hnp)]
      rcases sq_eq_one_iff.mp hs2 with hs1 | hsneg1
      · simpa [hs1] using hsmul
      · exfalso
        have hp_neg : pC = -pA := by simpa [hsneg1] using hsmul
        apply ap.not_parallelogram
        have hsum : (ap.A - ap.M) + (ap.C - ap.M) = 0 := by
          have : (ap.A - ap.M) + (ap.C - ap.M) = pA + pC := by dsimp [pA, pC]; abel
          rw [this, hp_neg, add_neg_cancel]
        have h2M : (2 : ℝ) • ap.M = ap.B + ap.D := by
          simp [M, midpoint_eq_smul_add]
        have hAC : ap.A + ap.C = (2 : ℝ) • ap.M := by
          have : ap.A + ap.C - (2 : ℝ) • ap.M = (ap.A - ap.M) + (ap.C - ap.M) := by
            rw [two_smul]; abel
          exact sub_eq_zero.mp (this.trans hsum)
        exact hAC.trans h2M
  have hCA : ap.C - ap.A = (-2 * k) • ap.u := by
    have hdiff : ap.C - ap.A = (pC - pA) + (-2 * k) • ap.u := by
      dsimp [pA, pC]; module
    rw [hdiff, hp_eq, sub_self, zero_add]
  rw [hCA]
  congr 1
  have h4 := ap.inner_A_sub_M_u
  have hk : ⟪ap.A - ap.M, ap.u⟫ = (a ^ 2 - b ^ 2) / 4 := by linarith
  dsimp [k]
  rw [hk]
  field_simp [hu]
  ring

/-- The four proportionally dividing points on Hart's four bars (at ratio `t : ℝ`, Kempe Fig. 12):
* `O t` on bar `AB`,
* `P t` on bar `AD`,
* `C' t` on bar `CB`,
* `O' t` on bar `CD`. -/
def O (t : ℝ) : Plane := (1 - t) • ap.A + t • ap.B
def P (t : ℝ) : Plane := (1 - t) • ap.A + t • ap.D
def C' (t : ℝ) : Plane := (1 - t) • ap.C + t • ap.B
def O' (t : ℝ) : Plane := (1 - t) • ap.C + t • ap.D

lemma P_sub_O (t : ℝ) : ap.P t - ap.O t = (2 * t) • ap.u := by
  have : ap.P t - ap.O t = t • (ap.D - ap.B) := by dsimp [P, O]; module
  rw [this, ap.D_sub_B_eq, smul_smul]
  ring_nf

lemma C'_sub_O (t : ℝ) :
    ap.C' t - ap.O t = ((1 - t) * (b ^ 2 - a ^ 2) / (2 * ‖ap.u‖ ^ 2)) • ap.u := by
  have : ap.C' t - ap.O t = (1 - t) • (ap.C - ap.A) := by dsimp [C', O]; module
  rw [this, ap.C_sub_A_eq_smul_u, smul_smul]
  congr 1
  ring

lemma O'_sub_O (t : ℝ) :
    ap.O' t - ap.O t = ((1 - t) * (b ^ 2 - a ^ 2) / (2 * ‖ap.u‖ ^ 2) + 2 * t) • ap.u := by
  have : ap.O' t - ap.O t = (ap.C' t - ap.O t) + (ap.P t - ap.O t) := by
    dsimp [O', C', P, O]; module
  rw [this, ap.C'_sub_O t, ap.P_sub_O t, ← add_smul]

/-- **Hart's Fundamental Signed Inversion Identity**:
`⟪C'(t) - O(t), P(t) - O(t)⟫ = t * (1 - t) * (b ^ 2 - a ^ 2)`,
completely independent of the linkage angle! -/
theorem hart_inner_eq (t : ℝ) :
    ⟪ap.C' t - ap.O t, ap.P t - ap.O t⟫ = t * (1 - t) * (b ^ 2 - a ^ 2) := by
  rw [ap.C'_sub_O t, ap.P_sub_O t, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  have hu : ‖ap.u‖ ≠ 0 := norm_ne_zero_iff.mpr ap.u_ne_zero
  field_simp [hu]

/-- **Vector inversion formula for Hart's four-bar inversor**:
whenever `C'(t) ≠ O(t)`,
`P(t) - O(t) = (t * (1 - t) * (b ^ 2 - a ^ 2) / dist (C' t) (O t) ^ 2) • (C'(t) - O(t))`. -/
theorem hart_vsub_eq_smul {t : ℝ} (hCO : ap.C' t ≠ ap.O t) :
    ap.P t - ap.O t =
      (t * (1 - t) * (b ^ 2 - a ^ 2) / dist (ap.C' t) (ap.O t) ^ 2) • (ap.C' t - ap.O t) := by
  have hu : ‖ap.u‖ ≠ 0 := norm_ne_zero_iff.mpr ap.u_ne_zero
  have hc_num : (1 - t) * (b ^ 2 - a ^ 2) ≠ 0 := by
    intro h0
    apply hCO
    apply sub_eq_zero.mp
    rw [ap.C'_sub_O t, h0, zero_div, zero_smul]
  have h1t : 1 - t ≠ 0 := left_ne_zero_of_mul hc_num
  have hba : b ^ 2 - a ^ 2 ≠ 0 := right_ne_zero_of_mul hc_num
  have hd : dist (ap.C' t) (ap.O t) ^ 2 =
      ((1 - t) * (b ^ 2 - a ^ 2) / (2 * ‖ap.u‖ ^ 2)) ^ 2 * ‖ap.u‖ ^ 2 := by
    rw [dist_eq_norm, ap.C'_sub_O t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [ap.P_sub_O t, ap.C'_sub_O t, smul_smul, hd]
  congr 1
  field_simp [hu, h1t, hba]

/-- **Hart's four-bar inversor as exact Mathlib circle inversion** (when `0 < t < 1` and `a ^ 2 < b ^ 2`):
`P(t) = EuclideanGeometry.inversion (O t) (Real.sqrt (t * (1 - t) * (b ^ 2 - a ^ 2))) (C' t)`. -/
theorem hart_eq_inversion {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hab : a ^ 2 < b ^ 2) :
    ap.P t = EuclideanGeometry.inversion (ap.O t)
      (Real.sqrt (t * (1 - t) * (b ^ 2 - a ^ 2))) (ap.C' t) := by
  have hpos : 0 < t * (1 - t) * (b ^ 2 - a ^ 2) := by
    have : 0 < 1 - t := by linarith
    have : 0 < b ^ 2 - a ^ 2 := by linarith
    positivity
  have hCO : ap.C' t ≠ ap.O t := by
    intro h0
    have hinner := ap.hart_inner_eq t
    rw [h0, sub_self, inner_zero_left] at hinner
    linarith
  have h := ap.hart_vsub_eq_smul hCO
  rw [EuclideanGeometry.inversion, vadd_eq_add, vsub_eq_sub, div_pow, Real.sq_sqrt (le_of_lt hpos)]
  exact eq_add_of_sub_eq h

/-- **Hart's Five-Bar Straight-Line Theorem (Mathlib `perpBisector` form)**:
fixing `O(t)` and driving `C'(t)` along a circle through `O(t)` centered at `Q ≠ O(t)`
forces `P(t)` onto the fixed straight line
`perpBisector (O t) (inversion (O t) √(t(1-t)(b² - a²)) Q)`. -/
theorem hart_mem_perpBisector {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hab : a ^ 2 < b ^ 2)
    {Q : Plane} (hQO : Q ≠ ap.O t) (hcircle : dist (ap.C' t) Q = dist Q (ap.O t)) :
    ap.P t ∈ perpBisector (ap.O t)
      (EuclideanGeometry.inversion (ap.O t)
        (Real.sqrt (t * (1 - t) * (b ^ 2 - a ^ 2))) Q) := by
  have hpos : 0 < t * (1 - t) * (b ^ 2 - a ^ 2) := by
    have : 0 < 1 - t := by linarith
    have : 0 < b ^ 2 - a ^ 2 := by linarith
    positivity
  have hCO : ap.C' t ≠ ap.O t := by
    intro h0
    have hinner := ap.hart_inner_eq t
    rw [h0, sub_self, inner_zero_left] at hinner
    linarith
  rw [ap.hart_eq_inversion ht0 ht1 hab]
  have hR : Real.sqrt (t * (1 - t) * (b ^ 2 - a ^ 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  exact (EuclideanGeometry.inversion_mem_perpBisector_inversion_iff hR hCO hQO).2 hcircle

/-- **Unified straight-line equation for Hart's five-bar linkage** (valid for both `a < b` and `b < a`):
`⟪P(t) - O(t), Q - O(t)⟫ = t * (1 - t) * (b ^ 2 - a ^ 2) / 2`. -/
theorem hart_straight_line {t : ℝ} {Q : Plane} (hCO : ap.C' t ≠ ap.O t)
    (hcircle : dist (ap.C' t) Q = dist Q (ap.O t)) :
    ⟪ap.P t - ap.O t, Q - ap.O t⟫ = t * (1 - t) * (b ^ 2 - a ^ 2) / 2 := by
  have hsq : ‖ap.C' t - Q‖ ^ 2 = ‖Q - ap.O t‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hcircle]
  have hproj : ⟪ap.C' t - ap.O t, Q - ap.O t⟫ = dist (ap.C' t) (ap.O t) ^ 2 / 2 := by
    have hsplit : ap.C' t - Q = (ap.C' t - ap.O t) - (Q - ap.O t) := by abel
    rw [hsplit, norm_sub_sq_real] at hsq
    rw [dist_eq_norm]
    linarith
  rw [ap.hart_vsub_eq_smul hCO, inner_smul_left, hproj]
  simp only [RCLike.conj_to_real]
  have hd : dist (ap.C' t) (ap.O t) ≠ 0 := dist_ne_zero.mpr hCO
  field_simp [hd]

end Antiparallelogram

end Kempe1877

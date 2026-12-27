import ClassicsLean4.KruppaDemazure.GramBridge
import Mathlib.Tactic.NormNum

/-!
# Witnesses and Counterexamples for the Kruppa–Demazure Bridge

Positive calibrated witnesses and machine-checked counterexamples proving
`BridgeCounterexamples` (Claim 10), demonstrating that every non-degeneracy and characteristic
hypothesis in `Statements.lean` is necessary.
-/

noncomputable section

open Matrix

namespace KruppaDemazure

/-- Witness showing `witnessScene` arises from an exact integer rotation `R ∈ SO(3, ℤ)` and
translation `t = (1, -1, 2)` via `X'ᵢ = R Xᵢ + t`. -/
def witnessRotation : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 0, -1; 0, 1, 0]

def witnessTranslation : Vec3 ℤ := ![1, -1, 2]

theorem witnessScene_is_calibrated :
    witnessRotationᵀ * witnessRotation = 1 ∧
    witnessRotation.det = 1 ∧
    (∀ m : Fin 5, (witnessScene ℤ).rays2 m =
      witnessRotation.mulVec ((witnessScene ℤ).rays1 m) + witnessTranslation) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · simp [Matrix.det_fin_three, witnessRotation]
  · intro m; fin_cases m <;> (ext i; fin_cases i <;> decide)

/-- Counterexample 1: when `u₀ = 0`, the divided-out factor vanishes; cross-multiplied Eq. (4)
holds while reduced Eq. (6) evaluates to `-1 ≠ 0`. -/
theorem zero_coord_counterexample :
    let d : Vec3 ℚ := ![1, 1, 1]
    let u : Vec3 ℚ := ![0, 1, 1]
    let up : Vec3 ℚ := ![1, 2, 1]
    eq4 d d (phi u) (phi up) = 0 ∧ eq6 d d u up = -1 := by
  dsimp [eq4, eq6, phi]
  norm_num

/-- Counterexample 2: at the base point `u = Φ(d) = (1, 1, 1)`, `Σ(u) = (0, 0, 0)` and the two
linear cross-ratio equations (6) admit two non-proportional nonzero solutions `u'₁, u'₂`. -/
theorem base_point_non_uniqueness :
    let d : Vec3 ℚ := ![1, 1, 1]
    let e : Vec3 ℚ := ![1, 2, 3]
    let u : Vec3 ℚ := ![1, 1, 1]
    let up1 : Vec3 ℚ := ![1, 1, 1]
    let up2 : Vec3 ℚ := ![4, 1, 0]
    sigma d e d e u = 0 ∧
    up1 ≠ 0 ∧ up2 ≠ 0 ∧ ¬ ProjectivelyEquivalent ℚ up1 up2 ∧
    eq6 d d u up1 = 0 ∧ eq6 e e u up1 = 0 ∧
    eq6 d d u up2 = 0 ∧ eq6 e e u up2 = 0 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [sigma, bracket]
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 0; norm_num at this
  · rintro ⟨c, _, h⟩
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp_all
  · simp [eq6]
  · simp [eq6]
  · simp [eq6]
  · simp [eq6]; norm_num

/-- Invertible rational camera frames where `C = C' = 0` at `u = u' = (1, 1, 1)`. -/
def denomSpuriousH1 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, -1; 0, 1, -1; 0, 0, 1]

def denomSpuriousH2 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![2, 0, -2; 0, 1, -1; 0, 0, 2]

/-- Counterexample 3: at a common zero `C = C' = 0` of the denominator conics, `A = B = 0` holds
automatically while `T = -12 ≠ 0`, so Demazure's cubic matrix is nonzero. -/
theorem denominator_conic_spurious :
    let u : Vec3 ℚ := ![1, 1, 1]
    let k := minorsOfSymmetric (denomSpuriousH1ᵀ * denomSpuriousH1)
    let kp := minorsOfSymmetric (denomSpuriousH2ᵀ * denomSpuriousH2)
    denomSpuriousH1.det ≠ 0 ∧ denomSpuriousH2.det ≠ 0 ∧
    u 0 * u 1 * u 2 ≠ 0 ∧
    conicC k u = 0 ∧ conicC kp u = 0 ∧
    sexticA k kp u u = 0 ∧ sexticB k kp u u = 0 ∧ minorT k kp u u = -12 ∧
    demazureCubic (adjugateEssential denomSpuriousH1 denomSpuriousH2 u u) ≠ 0 := by
  dsimp
  have hd1 : denomSpuriousH1.det ≠ 0 := by simp [Matrix.det_fin_three, denomSpuriousH1]
  have hd2 : denomSpuriousH2.det ≠ 0 := by simp [Matrix.det_fin_three, denomSpuriousH2]
  have hu : (![1, 1, 1] : Vec3 ℚ) 0 * (![1, 1, 1] : Vec3 ℚ) 1 * (![1, 1, 1] : Vec3 ℚ) 2 ≠ 0 := by
    norm_num
  have hT : minorT (minorsOfSymmetric (denomSpuriousH1ᵀ * denomSpuriousH1))
      (minorsOfSymmetric (denomSpuriousH2ᵀ * denomSpuriousH2)) ![1, 1, 1] ![1, 1, 1] = -12 := by
    simp [minorT, conicM, conicN, minorsOfSymmetric, denomSpuriousH1, denomSpuriousH2,
      Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  refine ⟨hd1, hd2, hu, ?_, ?_, ?_, ?_, hT, ?_⟩
  · simp [conicC, minorsOfSymmetric, denomSpuriousH1, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [conicC, minorsOfSymmetric, denomSpuriousH2, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [sexticA, conicM, conicC, minorsOfSymmetric, denomSpuriousH1, denomSpuriousH2,
      Matrix.mul_apply, Fin.sum_univ_three]
  · simp [sexticB, conicN, conicC, minorsOfSymmetric, denomSpuriousH1, denomSpuriousH2,
      Matrix.mul_apply, Fin.sum_univ_three]
  · intro hzero
    have hT0 := ((prove_demazure_cubic_bridge.2 denomSpuriousH1 denomSpuriousH2 ![1, 1, 1]
      ![1, 1, 1] (by norm_num) hd1 hd2 hu hu).1.mp hzero).2.2
    rw [hT] at hT0
    norm_num at hT0

/-- Invertible frames over `𝔽₂` demonstrating why `char K ≠ 2` is required in Claim 8. -/
def charTwoFrame1 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 0, 1; 0, 1, 1; 0, 0, 1]

def charTwoFrame2 : Matrix (Fin 3) (Fin 3) (ZMod 2) := 1

def charTwoLeftInv : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
  !![1, 0, 0; 0, 1, 0]

/-- Counterexample 4: over `𝔽₂`, `2 A = 2 B = 0` annihilates the off-diagonal entries of
`kruppaDefect`, so `demazureCubic Ê = 0` holds even though `A = B = 1 ≠ 0`. -/
theorem char_two_counterexample :
    let u : Vec3 (ZMod 2) := ![1, 1, 1]
    let k := minorsOfSymmetric (charTwoFrame1ᵀ * charTwoFrame1)
    let kp := minorsOfSymmetric (charTwoFrame2ᵀ * charTwoFrame2)
    charTwoFrame1.det ≠ 0 ∧ charTwoFrame2.det ≠ 0 ∧ u 0 * u 1 * u 2 ≠ 0 ∧
    charTwoLeftInv * adjugateLineMatrix charTwoFrame1 u = 1 ∧
    charTwoLeftInv * adjugateLineMatrix charTwoFrame2 u = 1 ∧
    demazureCubic (adjugateEssential charTwoFrame1 charTwoFrame2 u u) = 0 ∧
    sexticA k kp u u ≠ 0 ∧ sexticB k kp u u ≠ 0 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide

/-- In Faugeras & Maybank's 1990 Table 1 scene, the first three rays of view 1 are pairwise
orthogonal in exact integer arithmetic, collapsing the denominator conic `C` to a double line. -/
def fm1990Frame1 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1000, 1414, -1732;
     2000, -1414, 0;
     1000, 1414, 1732]

theorem fm1990_orthogonal_conic_degenerate (u : Vec3 ℤ) :
    let k := minorsOfSymmetric (fm1990Frame1ᵀ * fm1990Frame1)
    k.d1 = 0 ∧ k.d2 = 0 ∧ k.d3 = 0 ∧ conicC k u = k.d12 * u 2 ^ 2 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · simp [conicC, minorsOfSymmetric, fm1990Frame1, Matrix.mul_apply, Fin.sum_univ_three]

theorem prove_bridge_counterexamples : BridgeCounterexamples := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨![1, 1, 1], ![0, 1, 1], ![1, 2, 1], zero_coord_counterexample.1, ?_⟩
    rw [zero_coord_counterexample.2]
    norm_num
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := base_point_non_uniqueness
    exact ⟨![1, 1, 1], ![1, 2, 3], ![1, 1, 1], ![1, 2, 3], ![1, 1, 1], ![1, 1, 1], ![4, 1, 0],
      h1, h2, h3, h4, h5, h6, h7, h8⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := denominator_conic_spurious
    refine ⟨denomSpuriousH1, denomSpuriousH2, ![1, 1, 1], ![1, 1, 1], h1, h2, h3, h3,
      h4, h5, h6, h7, ?_, h9⟩
    rw [h8]
    norm_num
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := char_two_counterexample
    exact ⟨charTwoFrame1, charTwoFrame2, ![1, 1, 1], ![1, 1, 1], h1, h2, h3, h3,
      ⟨charTwoLeftInv, h4, h5⟩, h6, h7, h8⟩

end KruppaDemazure

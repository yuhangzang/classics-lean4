import ClassicsLean4.KruppaDemazure.Equations
import ClassicsLean4.KruppaDemazure.Tangency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Denominator-Free `2 × 2` Gram Matrix and the Kruppa–Demazure Cubic Bridge

Proofs of `AdjugateConicsGram` (Claim 6), `EpipolarMatchingBridge` (Claim 7),
`DemazureCubicBridge` (Claim 8), and `EssentialMatrixConverse` (Claim 9).
-/

noncomputable section

open Matrix

namespace KruppaDemazure

private def cofactor3 {R : Type*} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![H 1 1 * H 2 2 - H 1 2 * H 2 1,
     -(H 0 1 * H 2 2 - H 0 2 * H 2 1),
     H 0 1 * H 1 2 - H 0 2 * H 1 1;
     -(H 1 0 * H 2 2 - H 1 2 * H 2 0),
     H 0 0 * H 2 2 - H 0 2 * H 2 0,
     -(H 0 0 * H 1 2 - H 0 2 * H 1 0);
     H 1 0 * H 2 1 - H 1 1 * H 2 0,
     -(H 0 0 * H 2 1 - H 0 1 * H 2 0),
     H 0 0 * H 1 1 - H 0 1 * H 1 0]

private lemma adjugate_eq_cofactor3 {R : Type*} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R) :
    H.adjugate = cofactor3 H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.det_fin_three, cofactor3] <;>
    ring

lemma adjugateLineMatrix_gram {R : Type*} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R)
    (u : Vec3 R) :
    let k := minorsOfSymmetric (Hᵀ * H)
    let L := adjugateLineMatrix H u
    Lᵀ * L = !![conicN k u, conicC k u; conicC k u, conicM k u] := by
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjugateLineMatrix, adjugate_eq_cofactor3, cofactor3, epipolarW, minorsOfSymmetric,
      conicM, conicN, conicC, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

lemma adjugateLineMatrix_diff_sq {R : Type*} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R)
    (u : Vec3 R) :
    let k := minorsOfSymmetric (Hᵀ * H)
    let L := adjugateLineMatrix H u
    (fun i => L i 0 - L i 1) ⬝ᵥ (fun i => L i 0 - L i 1) = cornerQ k u := by
  dsimp
  set k := minorsOfSymmetric (Hᵀ * H)
  set L := adjugateLineMatrix H u
  have hG := adjugateLineMatrix_gram H u
  have h00 : (Lᵀ * L) 0 0 = conicN k u := by rw [hG]; rfl
  have h01 : (Lᵀ * L) 0 1 = conicC k u := by rw [hG]; rfl
  have h11 : (Lᵀ * L) 1 1 = conicM k u := by rw [hG]; rfl
  have hexp : (fun i => L i 0 - L i 1) ⬝ᵥ (fun i => L i 0 - L i 1) =
      (Lᵀ * L) 1 1 + (Lᵀ * L) 0 0 - 2 * (Lᵀ * L) 0 1 := by
    simp [dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  rw [hexp, h11, h00, h01, conic_sum_sub_two_c]

theorem prove_adjugate_conics_gram : AdjugateConicsGram :=
  fun H u => ⟨adjugateLineMatrix_gram H u, adjugateLineMatrix_diff_sq H u⟩

lemma adjugateLineMatrix_transpose_mul {R : Type*} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R)
    (u : Vec3 R) :
    (adjugateLineMatrix H u)ᵀ * H = H.det • ((epipolarW R)ᵀ * Matrix.diagonal u) := by
  dsimp [adjugateLineMatrix]
  calc
    (H.adjugateᵀ * Matrix.diagonal u * epipolarW R)ᵀ * H
        = (epipolarW R)ᵀ * Matrix.diagonal u * (H.adjugate * H) := by
          simp [Matrix.mul_assoc]
    _ = H.det • ((epipolarW R)ᵀ * Matrix.diagonal u) := by
          rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]

lemma frame_transpose_mul_adjugateEssential_mul {R : Type*} [CommRing R]
    (H H' : Matrix (Fin 3) (Fin 3) R) (u u' : Vec3 R) :
    H'ᵀ * adjugateEssential H H' u u' * H =
      (H.det * H'.det) •
        (Matrix.diagonal u' * epipolarW R * symplecticJ R * (epipolarW R)ᵀ *
          Matrix.diagonal u) := by
  have h1 := adjugateLineMatrix_transpose_mul H u
  have h2 : H'ᵀ * adjugateLineMatrix H' u' =
      H'.det • (Matrix.diagonal u' * epipolarW R) := by
    have h2t := congrArg Matrix.transpose (adjugateLineMatrix_transpose_mul H' u')
    simpa [Matrix.mul_assoc] using h2t
  calc
    H'ᵀ * adjugateEssential H H' u u' * H
        = (H'ᵀ * adjugateLineMatrix H' u') * symplecticJ R *
            ((adjugateLineMatrix H u)ᵀ * H) := by
          dsimp [adjugateEssential]
          simp [Matrix.mul_assoc]
    _ = (H.det * H'.det) •
          (Matrix.diagonal u' * epipolarW R * symplecticJ R * (epipolarW R)ᵀ *
            Matrix.diagonal u) := by
          rw [h1, h2]
          ext i j
          simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
          ring

lemma epipolar_bilinear_eq6 {R : Type*} [CommRing R]
    (H H' : Matrix (Fin 3) (Fin 3) R) (u u' d d' : Vec3 R) :
    (H'.mulVec d') ⬝ᵥ (adjugateEssential H H' u u').mulVec (H.mulVec d) =
      H.det * H'.det * eq6 d d' u u' := by
  have hform : (H'.mulVec d') ⬝ᵥ (adjugateEssential H H' u u').mulVec (H.mulVec d) =
      d' ⬝ᵥ (H'ᵀ * adjugateEssential H H' u u' * H).mulVec d := by
    simp [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mul_assoc]
  rw [hform, frame_transpose_mul_adjugateEssential_mul]
  simp [epipolarW, symplecticJ, eq6, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]
  ring

private lemma det_mul_fin_three_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 2) R) (B : Matrix (Fin 2) (Fin 3) R) :
    (A * B).det = 0 := by
  simp [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem prove_epipolar_matching_bridge : EpipolarMatchingBridge := by
  intro R _ H H' u u'
  dsimp
  refine ⟨?_, fun d d' => epipolar_bilinear_eq6 H H' u u' d d', ?_, ?_, ?_⟩
  · intro i
    rw [epipolar_bilinear_eq6]
    have hi : eq6 (Pi.single i (1 : R)) (Pi.single i (1 : R)) u u' = 0 := by
      fin_cases i
      · simp [eq6]
      · simp [eq6]
      · simp [eq6]; ring
    rw [hi, mul_zero]
  · have hker : ((adjugateLineMatrix H u)ᵀ).mulVec (H.mulVec (phi u)) = 0 := by
      rw [Matrix.mulVec_mulVec, adjugateLineMatrix_transpose_mul]
      ext j
      fin_cases j <;>
        simp [epipolarW, phi, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring
    dsimp [adjugateEssential]
    simp only [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  · have hker' : ((adjugateLineMatrix H' u')ᵀ).mulVec (H'.mulVec (phi u')) = 0 := by
      rw [Matrix.mulVec_mulVec, adjugateLineMatrix_transpose_mul]
      ext j
      fin_cases j <;>
        simp [epipolarW, phi, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring
    have hEt : (adjugateEssential H H' u u')ᵀ =
        adjugateLineMatrix H u * (symplecticJ R)ᵀ * (adjugateLineMatrix H' u')ᵀ := by
      dsimp [adjugateEssential]
      simp [Matrix.mul_assoc]
    rw [hEt]
    simp only [← Matrix.mulVec_mulVec, hker', Matrix.mulVec_zero]
  · dsimp [adjugateEssential]
    exact det_mul_fin_three_two (adjugateLineMatrix H' u' * symplecticJ R)
      (adjugateLineMatrix H u)ᵀ

lemma demazureCubic_adjugateEssential {R : Type*} [CommRing R]
    (H H' : Matrix (Fin 3) (Fin 3) R) (u u' : Vec3 R) :
    let k := minorsOfSymmetric (Hᵀ * H)
    let kp := minorsOfSymmetric (H'ᵀ * H')
    demazureCubic (adjugateEssential H H' u u') =
      adjugateLineMatrix H' u' * kruppaDefect k kp u u' * symplecticJ R *
        (adjugateLineMatrix H u)ᵀ := by
  dsimp
  set k := minorsOfSymmetric (Hᵀ * H)
  set kp := minorsOfSymmetric (H'ᵀ * H')
  set L := adjugateLineMatrix H u
  set L' := adjugateLineMatrix H' u'
  set J := symplecticJ R
  set G : Matrix (Fin 2) (Fin 2) R := !![conicN k u, conicC k u; conicC k u, conicM k u]
  set G' : Matrix (Fin 2) (Fin 2) R := !![conicN kp u', conicC kp u'; conicC kp u', conicM kp u']
  have hG : Lᵀ * L = G := adjugateLineMatrix_gram H u
  have hG' : L'ᵀ * L' = G' := adjugateLineMatrix_gram H' u'
  have hEEt : adjugateEssential H H' u u' * (adjugateEssential H H' u u')ᵀ =
      L' * (J * G * Jᵀ) * L'ᵀ := by
    dsimp [adjugateEssential]
    calc
      (L' * J * Lᵀ) * (L' * J * Lᵀ)ᵀ
          = L' * (J * (Lᵀ * L) * Jᵀ) * L'ᵀ := by simp [Matrix.mul_assoc]
      _ = L' * (J * G * Jᵀ) * L'ᵀ := by rw [hG]
  have htr : (adjugateEssential H H' u u' * (adjugateEssential H H' u u')ᵀ).trace =
      (G' * (J * G * Jᵀ)).trace := by
    rw [hEEt, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hG']
  have hEEE : adjugateEssential H H' u u' * (adjugateEssential H H' u u')ᵀ *
      adjugateEssential H H' u u' = L' * (J * G * Jᵀ * G') * J * Lᵀ := by
    rw [hEEt]
    dsimp [adjugateEssential]
    calc
      (L' * (J * G * Jᵀ) * L'ᵀ) * (L' * J * Lᵀ)
          = L' * (J * G * Jᵀ * (L'ᵀ * L')) * J * Lᵀ := by simp [Matrix.mul_assoc]
      _ = L' * (J * G * Jᵀ * G') * J * Lᵀ := by rw [hG']
  have hJt : Jᵀ = -J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, symplecticJ]
  have h2x2 : (2 : R) • (J * G * Jᵀ * G') -
      (G' * (J * G * Jᵀ)).trace • (1 : Matrix (Fin 2) (Fin 2) R) = kruppaDefect k kp u u' := by
    rw [hJt]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, symplecticJ, G, G', kruppaDefect, sexticA, sexticB, minorT, Matrix.trace,
        Fin.sum_univ_two] <;>
      ring
  dsimp [demazureCubic]
  rw [hEEE, htr]
  calc
    (2 : R) • (L' * (J * G * Jᵀ * G') * J * Lᵀ) -
        (G' * (J * G * Jᵀ)).trace • adjugateEssential H H' u u'
        = L' * ((2 : R) • (J * G * Jᵀ * G') -
            (G' * (J * G * Jᵀ)).trace • (1 : Matrix (Fin 2) (Fin 2) R)) * J * Lᵀ := by
          change (2 : R) • (L' * (J * G * Jᵀ * G') * J * Lᵀ) -
              (G' * (J * G * Jᵀ)).trace • (L' * J * Lᵀ) = _
          ext i j
          simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = L' * kruppaDefect k kp u u' * J * Lᵀ := by rw [h2x2]

private def adjugateLineLeftInv {K : Type*} [Field K] (H : Matrix (Fin 3) (Fin 3) K)
    (u : Vec3 K) : Matrix (Fin 2) (Fin 3) K :=
  !![(H.det * u 0)⁻¹, 0, 0; 0, (H.det * u 1)⁻¹, 0] * Hᵀ

private lemma adjugateLineLeftInv_mul {K : Type*} [Field K] (H : Matrix (Fin 3) (Fin 3) K)
    (u : Vec3 K) (hH : H.det ≠ 0) (hu0 : u 0 ≠ 0) (hu1 : u 1 ≠ 0) :
    adjugateLineLeftInv H u * adjugateLineMatrix H u = 1 := by
  have hHL : Hᵀ * adjugateLineMatrix H u = H.det • (Matrix.diagonal u * epipolarW K) := by
    have ht := congrArg Matrix.transpose (adjugateLineMatrix_transpose_mul H u)
    simpa [Matrix.mul_assoc] using ht
  dsimp [adjugateLineLeftInv]
  rw [Matrix.mul_assoc, hHL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [epipolarW, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp

theorem prove_demazure_cubic_bridge : DemazureCubicBridge := by
  refine ⟨fun H H' u u' => demazureCubic_adjugateEssential H H' u u', ?_⟩
  intro K _ H H' u u' h2 hH hH' hu hu'
  dsimp
  set k := minorsOfSymmetric (Hᵀ * H)
  set kp := minorsOfSymmetric (H'ᵀ * H')
  set L := adjugateLineMatrix H u
  set L' := adjugateLineMatrix H' u'
  set J := symplecticJ K
  obtain ⟨hu0, hu1, _⟩ := coord_ne_zero_of_prod hu
  obtain ⟨hu0', hu1', _⟩ := coord_ne_zero_of_prod hu'
  have hleft' : adjugateLineLeftInv H' u' * L' = 1 :=
    adjugateLineLeftInv_mul H' u' hH' hu0' hu1'
  have hleft : adjugateLineLeftInv H u * L = 1 :=
    adjugateLineLeftInv_mul H u hH hu0 hu1
  have hright : (J * Lᵀ) * ((adjugateLineLeftInv H u)ᵀ * (-J)) = 1 := by
    have hlt : Lᵀ * (adjugateLineLeftInv H u)ᵀ = 1 := by
      simpa using congrArg Matrix.transpose hleft
    calc
      (J * Lᵀ) * ((adjugateLineLeftInv H u)ᵀ * (-J))
          = J * (Lᵀ * (adjugateLineLeftInv H u)ᵀ) * (-J) := by simp [Matrix.mul_assoc]
      _ = J * (-J) := by rw [hlt, Matrix.mul_one]
      _ = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [J, symplecticJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hiff : demazureCubic (adjugateEssential H H' u u') = 0 ↔
      sexticA k kp u u' = 0 ∧ sexticB k kp u u' = 0 ∧ minorT k kp u u' = 0 := by
    rw [demazureCubic_adjugateEssential]
    constructor
    · intro hzero
      have hmid : kruppaDefect k kp u u' = 0 := by
        have hstep :=
          congrArg (fun M => adjugateLineLeftInv H' u' * M * ((adjugateLineLeftInv H u)ᵀ * (-J)))
            hzero
        simp only [Matrix.mul_zero, Matrix.zero_mul] at hstep
        have hassoc :
            adjugateLineLeftInv H' u' * (L' * kruppaDefect k kp u u' * J * Lᵀ) *
              ((adjugateLineLeftInv H u)ᵀ * (-J)) =
            (adjugateLineLeftInv H' u' * L') * kruppaDefect k kp u u' *
              ((J * Lᵀ) * ((adjugateLineLeftInv H u)ᵀ * (-J))) := by
          simp [Matrix.mul_assoc]
        rw [hassoc, hleft', Matrix.one_mul, hright, Matrix.mul_one] at hstep
        exact hstep
      have h00 : kruppaDefect k kp u u' 0 0 = 0 := by rw [hmid]; rfl
      have h01 : kruppaDefect k kp u u' 0 1 = 0 := by rw [hmid]; rfl
      have h10 : kruppaDefect k kp u u' 1 0 = 0 := by rw [hmid]; rfl
      simp only [kruppaDefect, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_eq_zero, h2, false_or] at h00 h01 h10
      exact ⟨h01, h10, h00⟩
    · rintro ⟨hA, hB, hT⟩
      have hdef : kruppaDefect k kp u u' = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [kruppaDefect, hA, hB, hT]
      rw [hdef, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  refine ⟨hiff, ?_⟩
  intro hC
  rw [hiff]
  constructor
  · rintro ⟨hA, hB, _⟩
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    refine ⟨hA, hB, ?_⟩
    rcases hC with hc | hc'
    · have hid : conicC k u * minorT k kp u u' =
          conicN k u * sexticA k kp u u' - conicM k u * sexticB k kp u u' := by
        simp [sexticA, sexticB, minorT]; ring
      rw [hA, hB, mul_zero, mul_zero, sub_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left hc
    · have hid' : conicC kp u' * minorT k kp u u' =
          conicN kp u' * sexticA k kp u u' - conicM kp u' * sexticB k kp u u' := by
        simp [sexticA, sexticB, minorT]; ring
      rw [hA, hB, mul_zero, mul_zero, sub_zero] at hid'
      exact (mul_eq_zero.mp hid').resolve_left hc'

lemma demazureCubic_smul {R : Type*} [CommRing R] (c : R) (E : Matrix (Fin 3) (Fin 3) R) :
    demazureCubic (c • E) = (c ^ 3) • demazureCubic E := by
  ext i j
  simp [demazureCubic, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem prove_essential_matrix_converse : EssentialMatrixConverse := by
  intro K _ H H' d e d' e' u u' E0 h2 hH hH' hu hu' hE0 hbasis hd he hkerR hkerL hcub
  dsimp
  obtain ⟨hu0, hu1, hu2⟩ := coord_ne_zero_of_prod hu
  obtain ⟨hu0', hu1', hu2'⟩ := coord_ne_zero_of_prod hu'
  set F : Matrix (Fin 3) (Fin 3) K := H'ᵀ * E0 * H
  have hdiag : ∀ i : Fin 3, F i i = 0 := by
    intro i
    have hi := hbasis i
    have hfi : (H'.mulVec (Pi.single i (1 : K))) ⬝ᵥ E0.mulVec (H.mulVec (Pi.single i (1 : K))) =
        F i i := by
      fin_cases i <;>
        simp [F, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring
    rwa [hfi] at hi
  have hFR : F.mulVec (phi u) = 0 := by
    dsimp [F]
    simp only [← Matrix.mulVec_mulVec, hkerR, Matrix.mulVec_zero]
  have hFL : Fᵀ.mulVec (phi u') = 0 := by
    have hFt : Fᵀ = Hᵀ * E0ᵀ * H' := by dsimp [F]; simp [Matrix.mul_assoc]
    rw [hFt]
    simp only [← Matrix.mulVec_mulVec, hkerL, Matrix.mulVec_zero]
  have hF00 : F 0 0 = 0 := hdiag 0
  have hF11 : F 1 1 = 0 := hdiag 1
  have hF22 : F 2 2 = 0 := hdiag 2
  have hr0 := congrFun hFR 0
  have hr1 := congrFun hFR 1
  have hr2 := congrFun hFR 2
  have hc0 := congrFun hFL 0
  have hc1 := congrFun hFL 1
  simp [phi, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hF00, hF11, hF22] at hr0 hr1 hr2 hc0 hc1
  -- Solve all 9 entries of `F` in terms of `lam = F 1 0 / (u' 1 * u 0)`.
  set lam : K := F 1 0 / (u' 1 * u 0)
  have h10 : F 1 0 = lam * (u' 1 * u 0) := by
    dsimp [lam]
    rw [div_mul_cancel₀ _ (mul_ne_zero hu1' hu0)]
  have h20 : F 2 0 = -lam * (u' 2 * u 0) := by
    rw [h10] at hc0
    have hcancel : u' 0 * u' 1 * (F 2 0 + lam * (u' 2 * u 0)) = 0 := by linear_combination hc0
    have hsum := ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hu0' hu1'))
    linear_combination hsum
  have h12 : F 1 2 = -lam * (u' 1 * u 2) := by
    rw [h10] at hr1
    have hcancel : u 0 * u 1 * (F 1 2 + lam * (u' 1 * u 2)) = 0 := by linear_combination hr1
    have hsum := ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hu0 hu1))
    linear_combination hsum
  have h21 : F 2 1 = lam * (u' 2 * u 1) := by
    rw [h20] at hr2
    have hcancel : u 2 * u 0 * (F 2 1 - lam * (u' 2 * u 1)) = 0 := by linear_combination hr2
    have hsum := ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hu2 hu0))
    linear_combination hsum
  have h01 : F 0 1 = -lam * (u' 0 * u 1) := by
    rw [h21] at hc1
    have hcancel : u' 1 * u' 2 * (F 0 1 + lam * (u' 0 * u 1)) = 0 := by linear_combination hc1
    have hsum := ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hu1' hu2'))
    linear_combination hsum
  have h02 : F 0 2 = lam * (u' 0 * u 2) := by
    rw [h01] at hr0
    have hcancel : u 0 * u 1 * (F 0 2 - lam * (u' 0 * u 2)) = 0 := by linear_combination hr0
    have hsum := ((mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero hu0 hu1))
    linear_combination hsum
  have hF_eq : F = lam •
      (Matrix.diagonal u' * epipolarW K * symplecticJ K * (epipolarW K)ᵀ * Matrix.diagonal u) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hF00, hF11, hF22, h10, h20, h12, h21, h01, h02, epipolarW, symplecticJ,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hscale_det : (H.det * H'.det) • E0 = lam • adjugateEssential H H' u u' := by
    have hmul : H'.adjugateᵀ * F * H.adjugate = (H.det * H'.det) • E0 := by
      dsimp [F]
      have hadj' : H'.adjugateᵀ * H'ᵀ = H'.det • (1 : Matrix (Fin 3) (Fin 3) K) := by
        simpa using congrArg Matrix.transpose (Matrix.mul_adjugate H')
      calc
        H'.adjugateᵀ * (H'ᵀ * E0 * H) * H.adjugate
            = (H'.adjugateᵀ * H'ᵀ) * E0 * (H * H.adjugate) := by simp [Matrix.mul_assoc]
        _ = (H.det * H'.det) • E0 := by
            rw [hadj', Matrix.mul_adjugate]
            ext i j
            simp [mul_comm, mul_left_comm]
    rw [← hmul, hF_eq]
    dsimp [adjugateEssential, adjugateLineMatrix]
    ext i j
    simp [Matrix.mul_assoc]
  set c : K := lam / (H.det * H'.det)
  have hdd : H.det * H'.det ≠ 0 := mul_ne_zero hH hH'
  have hE0_eq : E0 = c • adjugateEssential H H' u u' := by
    have hstep := congrArg (fun M => (H.det * H'.det)⁻¹ • M) hscale_det
    rw [smul_smul, inv_mul_cancel₀ hdd, one_smul, smul_smul] at hstep
    have hc_eq : (H.det * H'.det)⁻¹ * lam = c := by
      dsimp [c]; rw [div_eq_mul_inv, mul_comm]
    rwa [hc_eq] at hstep
  have hc_ne : c ≠ 0 := by
    intro hc0_eq
    rw [hc0_eq, zero_smul] at hE0_eq
    exact hE0 hE0_eq
  have hproj : ProjectivelyEquivalent K E0 (adjugateEssential H H' u u') := ⟨c, hc_ne, hE0_eq⟩
  have heq6_d : eq6 d d' u u' = 0 := by
    rw [hE0_eq] at hd
    have hsmul : (H'.mulVec d') ⬝ᵥ (c • adjugateEssential H H' u u').mulVec (H.mulVec d) =
        c * (H.det * H'.det * eq6 d d' u u') := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, epipolar_bilinear_eq6]
    rw [hsmul] at hd
    have hprod_ne : c * (H.det * H'.det) ≠ 0 := mul_ne_zero hc_ne hdd
    rw [← mul_assoc] at hd
    exact (mul_eq_zero.mp hd).resolve_left hprod_ne
  have heq6_e : eq6 e e' u u' = 0 := by
    rw [hE0_eq] at he
    have hsmul : (H'.mulVec e') ⬝ᵥ (c • adjugateEssential H H' u u').mulVec (H.mulVec e) =
        c * (H.det * H'.det * eq6 e e' u u') := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, epipolar_bilinear_eq6]
    rw [hsmul] at he
    have hprod_ne : c * (H.det * H'.det) ≠ 0 := mul_ne_zero hc_ne hdd
    rw [← mul_assoc] at he
    exact (mul_eq_zero.mp he).resolve_left hprod_ne
  have hcub_hat : demazureCubic (adjugateEssential H H' u u') = 0 := by
    rw [hE0_eq, demazureCubic_smul] at hcub
    have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc_ne
    ext i j
    have hij := congrFun (congrFun hcub i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left hc3
  have hbridge := (prove_demazure_cubic_bridge.2 H H' u u' h2 hH hH' hu hu').1.mp hcub_hat
  exact ⟨hproj, heq6_d, heq6_e, hbridge.1, hbridge.2.1, hbridge.2.2⟩

end KruppaDemazure

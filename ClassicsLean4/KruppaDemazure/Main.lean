import ClassicsLean4.KruppaDemazure.Decic1990
import ClassicsLean4.KruppaDemazure.Examples
import ClassicsLean4.KruppaDemazure.LowerBound
import ClassicsLean4.KruppaDemazure.UpperBound

/-!
# Main Theorems for the Kruppa (1913) – Demazure (1988) Bridge

Top-level proofs of all 14 claims declared in `Statements.lean`.
-/

noncomputable section

open Matrix Polynomial

namespace KruppaDemazure

theorem reciprocal_reduction_equiv : ReciprocalReductionEquiv := by
  refine ⟨fun k kp d dp u up =>
    ⟨phi_involutive u, eq4_phi d dp u up, eq4a_phi k kp u up, eq4b_phi k kp u up⟩, ?_⟩
  exact prove_reciprocal_reduction_equiv.2

theorem quadratic_map_characterization : QuadraticMapCharacterization := by
  refine ⟨fun d e dp ep u s t =>
    ⟨sigma_eq_cross3 d e dp ep u, eq6_sigma_left d e dp ep u, eq6_sigma_right d e dp ep u,
      pencil_det_eq d e dp ep s t, sigma_phi_left d e dp ep, sigma_phi_right d e dp ep,
      sigma_thirdBasePoint d e dp ep⟩, ?_⟩
  intro K _ d e dp ep u up hsig hd he
  exact sigma_unique_of_ne_zero d e dp ep u up hsig hd he

theorem corner_c_sum_identity : CornerCSumIdentity := by
  intro R _ k kp u up
  exact ⟨conic_sum_sub_two_c k u, sextic_add_eq_cornerQ k kp u up⟩

theorem universal_tangency_at_c : UniversalTangencyAtC := by
  intro R _ k kp d e dp ep vx vy
  exact prove_universal_tangency_at_c k kp d e dp ep vx vy

theorem simple_tangency_witness_at_c : SimpleTangencyWitnessAtC := by
  exact prove_simple_tangency_witness_at_c

theorem adjugate_conics_gram : AdjugateConicsGram := by
  intro R _ H u
  exact ⟨adjugateLineMatrix_gram H u, adjugateLineMatrix_diff_sq H u⟩

theorem epipolar_matching_bridge : EpipolarMatchingBridge := by
  intro R _ H H' u u'
  exact prove_epipolar_matching_bridge H H' u u'

theorem demazure_cubic_bridge : DemazureCubicBridge := by
  refine ⟨fun H H' u u' => demazureCubic_adjugateEssential H H' u u', ?_⟩
  intro K _ H H' u u' h2 hH hH' hu hu'
  exact prove_demazure_cubic_bridge.2 H H' u u' h2 hH hH' hu hu'

theorem essential_matrix_converse : EssentialMatrixConverse := by
  intro K _ H H' d e d' e' u u' E0 h2 hH hH' hu hu' hE0 hbasis hd he hkerR hkerL hcub
  exact prove_essential_matrix_converse H H' d e d' e' u u' E0
    h2 hH hH' hu hu' hE0 hbasis hd he hkerR hkerL hcub

theorem bridge_counterexamples : BridgeCounterexamples := by
  exact prove_bridge_counterexamples

theorem fm1990_ten_real_roots : FM1990TenRealRoots := by
  exact ⟨fm1990Decic_natDegree, prove_fm1990_ten_real_roots.2⟩

theorem rational_scene_at_least_ten_solutions : RationalSceneAtLeastTenSolutions := by
  exact prove_rational_scene_at_least_ten_solutions

theorem rational_scene_at_most_ten_solutions : RationalSceneAtMostTenSolutions := by
  intro n sols hsol hneq
  exact prove_rational_scene_at_most_ten_solutions n sols hsol hneq

theorem rational_scene_exact_ten_solutions : RationalSceneExactTenSolutions := by
  have rev : ∀ {A B : Matrix (Fin 3) (Fin 3) ℂ},
      ProjectivelyEquivalent ℂ A B → ProjectivelyEquivalent ℂ B A := by
    rintro A B ⟨c, hc, e⟩
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  obtain ⟨u, v, h, sep⟩ := rational_scene_at_least_ten_solutions
  let S := witnessScene ℂ
  let rep : Fin 10 → Matrix (Fin 3) (Fin 3) ℂ :=
    fun i => adjugateEssential (sceneFrame1 S) (sceneFrame2 S) (u i) (v i)
  have valid (i : Fin 10) : IsEssentialSolution S (rep i) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hv, _⟩ := h i
    exact hv
  have apart (i j : Fin 10) (ne : i ≠ j) : ¬ ProjectivelyEquivalent ℂ (rep i) (rep j) :=
    (sep i j ne).2
  refine ⟨rep, valid, apart, ?_⟩
  intro E hE
  have cover : ∃ i : Fin 10, ProjectivelyEquivalent ℂ E (rep i) := by
    by_contra no
    have miss (i : Fin 10) : ¬ ProjectivelyEquivalent ℂ E (rep i) := fun he => no ⟨i, he⟩
    let f : Fin 11 → Matrix (Fin 3) (Fin 3) ℂ := Fin.cons E rep
    have vf : ∀ i : Fin 11, IsEssentialSolution S (f i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact hE
      | succ j => exact valid j
    have pf : ∀ i j : Fin 11, i ≠ j → ¬ ProjectivelyEquivalent ℂ (f i) (f j) := by
      intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact fun ne => (ne rfl).elim
        | succ b => exact fun _ => miss b
      | succ a =>
        cases j using Fin.cases with
        | zero => exact fun _ he => miss a (rev he)
        | succ b => exact fun ne => apart a b (fun e => ne (congrArg Fin.succ e))
    exact (by decide : ¬ (11 : ℕ) ≤ 10) (rational_scene_at_most_ten_solutions 11 f vf pf)
  obtain ⟨i, hi⟩ := cover
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra ne
  obtain ⟨c, hc, e1⟩ := rev hj
  obtain ⟨d, hd, e2⟩ := hi
  exact apart j i ne ⟨c * d, mul_ne_zero hc hd, by rw [e1, e2, mul_smul]⟩

end KruppaDemazure

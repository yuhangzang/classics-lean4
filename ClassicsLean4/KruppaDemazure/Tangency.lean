import ClassicsLean4.KruppaDemazure.Statements
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Universal Tangency at Corner `c = (0 : 0 : 1)`

Proofs of `CornerCSumIdentity` (Claim 3), `UniversalTangencyAtC` (Claim 4), and
`SimpleTangencyWitnessAtC` (Claim 5) without expanding the symbolic degree-6 polynomials.
-/

noncomputable section

open Matrix

namespace KruppaDemazure

lemma conic_sum_sub_two_c {R : Type*} [CommRing R] (k : ConicMinors R) (u : Vec3 R) :
    conicM k u + conicN k u - 2 * conicC k u = cornerQ k u := by
  simp [conicM, conicN, conicC, cornerQ]
  ring

lemma sextic_add_eq_cornerQ {R : Type*} [CommRing R] (k kp : ConicMinors R) (u up : Vec3 R) :
    sexticA k kp u up + sexticB k kp u up =
      cornerQ k u * conicC kp up - cornerQ kp up * conicC k u := by
  have h1 := conic_sum_sub_two_c k u
  have h2 := conic_sum_sub_two_c kp up
  have hmn : conicM k u + conicN k u = 2 * conicC k u + cornerQ k u := by linear_combination h1
  have hmnp : conicM kp up + conicN kp up = 2 * conicC kp up + cornerQ kp up := by
    linear_combination h2
  calc
    sexticA k kp u up + sexticB k kp u up
        = (conicM k u + conicN k u) * conicC kp up -
            (conicM kp up + conicN kp up) * conicC k u := by
          simp [sexticA, sexticB]; ring
    _ = cornerQ k u * conicC kp up - cornerQ kp up * conicC k u := by
          rw [hmn, hmnp]; ring

theorem prove_corner_c_sum_identity : CornerCSumIdentity :=
  fun k kp u up => ⟨conic_sum_sub_two_c k u, sextic_add_eq_cornerQ k kp u up⟩

private def sigmaRayCoeff0 {R : Type*} [CommRing R] (d e dp ep : Vec3 R) (vx vy t : R) : R :=
  dp 1 * ep 2 * (d 2 - d 0 * (t * vx)) * (e 0 * vx - e 1 * vy) -
    dp 2 * ep 1 * (d 0 * vx - d 1 * vy) * (e 2 - e 0 * (t * vx))

private def sigmaRayCoeff1 {R : Type*} [CommRing R] (d e dp ep : Vec3 R) (vx vy t : R) : R :=
  dp 2 * ep 0 * (d 0 * vx - d 1 * vy) * (e 1 * (t * vy) - e 2) -
    dp 0 * ep 2 * (d 1 * (t * vy) - d 2) * (e 0 * vx - e 1 * vy)

private lemma sigma_ray_0 {R : Type*} [CommRing R] (d e dp ep : Vec3 R) (vx vy t : R) :
    sigma d e dp ep ![t * vx, t * vy, 1] 0 = t * sigmaRayCoeff0 d e dp ep vx vy t := by
  simp [sigma, bracket, sigmaRayCoeff0]
  ring

private lemma sigma_ray_1 {R : Type*} [CommRing R] (d e dp ep : Vec3 R) (vx vy t : R) :
    sigma d e dp ep ![t * vx, t * vy, 1] 1 = t * sigmaRayCoeff1 d e dp ep vx vy t := by
  simp [sigma, bracket, sigmaRayCoeff1]
  ring

theorem prove_universal_tangency_at_c : UniversalTangencyAtC := by
  intro R _ k kp d e dp ep vx vy
  have hc0 : sigma d e dp ep ![0, 0, 1] 0 = 0 := by
    simpa using sigma_ray_0 d e dp ep vx vy (0 : R)
  have hc1 : sigma d e dp ep ![0, 0, 1] 1 = 0 := by
    simpa using sigma_ray_1 d e dp ep vx vy (0 : R)
  have hAc : sexticA k kp ![0, 0, 1] (sigma d e dp ep ![0, 0, 1]) = 0 := by
    simp [sexticA, conicM, conicC, hc0, hc1]
    ring
  have hBc : sexticB k kp ![0, 0, 1] (sigma d e dp ep ![0, 0, 1]) = 0 := by
    simp [sexticB, conicN, conicC, hc0, hc1]
    ring
  refine ⟨hc0, hc1, hAc, hBc, ?_⟩
  refine ⟨fun t =>
    cornerQ k ![vx, vy, 0] * conicC kp (sigma d e dp ep ![t * vx, t * vy, 1]) -
      cornerQ kp ![sigmaRayCoeff0 d e dp ep vx vy t, sigmaRayCoeff1 d e dp ep vx vy t, 0] *
        conicC k ![t * vx, t * vy, 1], ?_⟩
  intro t
  rw [sextic_add_eq_cornerQ]
  have hQ : cornerQ k ![t * vx, t * vy, 1] = t ^ 2 * cornerQ k ![vx, vy, 0] := by
    simp [cornerQ]
    ring
  have hQp : cornerQ kp (sigma d e dp ep ![t * vx, t * vy, 1]) =
      t ^ 2 *
        cornerQ kp ![sigmaRayCoeff0 d e dp ep vx vy t, sigmaRayCoeff1 d e dp ep vx vy t, 0] := by
    simp [cornerQ, sigma_ray_0, sigma_ray_1]
    ring
  rw [hQ, hQp]
  ring

theorem prove_simple_tangency_witness_at_c : SimpleTangencyWitnessAtC := by
  dsimp [SimpleTangencyWitnessAtC]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [tangencyWitnessD, tangencyWitnessE, sigma, bracket]
  · intro x
    constructor <;>
      (simp [tangencyWitnessH1, tangencyWitnessH2, tangencyWitnessD, tangencyWitnessE,
        minorsOfSymmetric, sexticA, sexticB, conicM, conicN, conicC, sigma, bracket,
        Matrix.mul_apply, Fin.sum_univ_three]; ring)
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;>
      (simp [tangencyWitnessH1, tangencyWitnessH2, tangencyWitnessD, tangencyWitnessE,
        minorsOfSymmetric, sexticA, sexticB, conicM, conicN, conicC, sigma, bracket,
        Matrix.mul_apply, Fin.sum_univ_three]; ring)

end KruppaDemazure

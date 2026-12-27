import ClassicsLean4.KruppaDemazure.Statements
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kruppa's Reciprocal Substitution and Quadratic Map `Σ`

Proofs of `ReciprocalReductionEquiv` (Claim 1) and `QuadraticMapCharacterization` (Claim 2).
-/

noncomputable section

open Matrix

namespace KruppaDemazure

lemma phi_involutive {R : Type*} [CommRing R] (u : Vec3 R) :
    phi (phi u) = (u 0 * u 1 * u 2) • u := by
  ext i
  fin_cases i <;> simp [phi] <;> ring

lemma eq4_phi {R : Type*} [CommRing R] (d dp u up : Vec3 R) :
    eq4 d dp (phi u) (phi up) = (u 0 * u 1 * u 2) * (up 0 * up 1 * up 2) * eq6 d dp u up := by
  simp [eq4, phi, eq6]
  ring

lemma eq4a_phi {R : Type*} [CommRing R] (k kp : ConicMinors R) (u up : Vec3 R) :
    eq4a k kp (phi u) (phi up) =
      -(u 0 ^ 2 * u 1 * u 2 * up 0 ^ 2 * up 1 * up 2) * sexticA k kp u up := by
  simp [eq4a, tangentA11, tangentA12, phi, sexticA, conicM, conicC]
  ring

lemma eq4b_phi {R : Type*} [CommRing R] (k kp : ConicMinors R) (u up : Vec3 R) :
    eq4b k kp (phi u) (phi up) =
      -(u 0 * u 1 ^ 2 * u 2 * up 0 * up 1 ^ 2 * up 2) * sexticB k kp u up := by
  simp [eq4b, tangentA22, tangentA12, phi, sexticB, conicN, conicC]
  ring

lemma coord_ne_zero_of_prod {K : Type*} [CommRing K] [IsDomain K] {u : Vec3 K}
    (hu : u 0 * u 1 * u 2 ≠ 0) : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 := by
  have h01 : u 0 * u 1 ≠ 0 := left_ne_zero_of_mul hu
  exact ⟨left_ne_zero_of_mul h01, right_ne_zero_of_mul h01, right_ne_zero_of_mul hu⟩

theorem prove_reciprocal_reduction_equiv : ReciprocalReductionEquiv := by
  refine ⟨fun k kp d dp u up => ⟨phi_involutive u, eq4_phi d dp u up, eq4a_phi k kp u up,
    eq4b_phi k kp u up⟩, ?_⟩
  intro K _ _ k kp d dp u up hu hup
  obtain ⟨hu0, hu1, hu2⟩ := coord_ne_zero_of_prod hu
  obtain ⟨hv0, hv1, hv2⟩ := coord_ne_zero_of_prod hup
  have hf0 : (u 0 * u 1 * u 2) * (up 0 * up 1 * up 2) ≠ 0 := mul_ne_zero hu hup
  have hfa : -(u 0 ^ 2 * u 1 * u 2 * up 0 ^ 2 * up 1 * up 2) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 hu0) hu1) hu2) (pow_ne_zero 2 hv0)) hv1) hv2
  have hfb : -(u 0 * u 1 ^ 2 * u 2 * up 0 * up 1 ^ 2 * up 2) ≠ 0 := by
    apply neg_ne_zero.mpr
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hu0 (pow_ne_zero 2 hu1)) hu2) hv0) (pow_ne_zero 2 hv1)) hv2
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [eq4_phi] at h1
    rw [eq4a_phi] at h2
    rw [eq4b_phi] at h3
    exact ⟨(mul_eq_zero.mp h1).resolve_left hf0,
      (mul_eq_zero.mp h2).resolve_left hfa,
      (mul_eq_zero.mp h3).resolve_left hfb⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [eq4_phi, h1, mul_zero]
    · rw [eq4a_phi, h2, mul_zero]
    · rw [eq4b_phi, h3, mul_zero]

lemma eq6_eq_neg_dot {R : Type*} [CommRing R] (d dp u up : Vec3 R) :
    eq6 d dp u up = -(((sigmaFactor d dp).mulVec u) ⬝ᵥ up) := by
  simp [eq6, sigmaFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma sigma_eq_cross3 {R : Type*} [CommRing R] (d e dp ep u : Vec3 R) :
    sigma d e dp ep u = cross3 ((sigmaFactor d dp).mulVec u) ((sigmaFactor e ep).mulVec u) := by
  ext i
  fin_cases i <;>
    simp [sigma, bracket, cross3, sigmaFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

lemma dot_cross3_self_left {R : Type*} [CommRing R] (a b : Vec3 R) :
    a ⬝ᵥ cross3 a b = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

lemma dot_cross3_self_right {R : Type*} [CommRing R] (a b : Vec3 R) :
    b ⬝ᵥ cross3 a b = 0 := by
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

lemma eq6_sigma_left {R : Type*} [CommRing R] (d e dp ep u : Vec3 R) :
    eq6 d dp u (sigma d e dp ep u) = 0 := by
  rw [eq6_eq_neg_dot, sigma_eq_cross3, dot_cross3_self_left, neg_zero]

lemma eq6_sigma_right {R : Type*} [CommRing R] (d e dp ep u : Vec3 R) :
    eq6 e ep u (sigma d e dp ep u) = 0 := by
  rw [eq6_eq_neg_dot, sigma_eq_cross3, dot_cross3_self_right, neg_zero]

lemma pencil_det_eq {R : Type*} [CommRing R] (d e dp ep : Vec3 R) (s t : R) :
    (s • sigmaFactor d dp + t • sigmaFactor e ep).det =
      s * t * (pencilCoeffG d e dp ep * s + pencilCoeffH d e dp ep * t) := by
  simp [Matrix.det_fin_three, pencilCoeffG, pencilCoeffH, sigmaFactor]
  ring

lemma singularPencilMember_det {R : Type*} [CommRing R] (d e dp ep : Vec3 R) :
    (singularPencilMember d e dp ep).det = 0 := by
  have h := pencil_det_eq d e dp ep (pencilCoeffH d e dp ep) (-pencilCoeffG d e dp ep)
  have hmat : pencilCoeffH d e dp ep • sigmaFactor d dp +
      (-pencilCoeffG d e dp ep) • sigmaFactor e ep = singularPencilMember d e dp ep := by
    ext i j
    simp [singularPencilMember, sub_eq_add_neg]
  rw [← hmat, h]
  ring

lemma mulVec_cross3_rows {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.mulVec (cross3 (M 0) (M 1)) = ![0, 0, M.det] := by
  ext i
  fin_cases i <;>
    simp [cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] <;>
    ring

lemma singularPencilMember_mulVec_thirdBasePoint {R : Type*} [CommRing R] (d e dp ep : Vec3 R) :
    (singularPencilMember d e dp ep).mulVec (thirdBasePoint d e dp ep) = 0 := by
  dsimp [thirdBasePoint]
  rw [mulVec_cross3_rows, singularPencilMember_det]
  ext i
  fin_cases i <;> simp

lemma sigma_phi_left {R : Type*} [CommRing R] (d e dp ep : Vec3 R) :
    sigma d e dp ep (phi d) = 0 := by
  ext i
  fin_cases i <;> simp [sigma, bracket, phi] <;> ring

lemma sigma_phi_right {R : Type*} [CommRing R] (d e dp ep : Vec3 R) :
    sigma d e dp ep (phi e) = 0 := by
  ext i
  fin_cases i <;> simp [sigma, bracket, phi] <;> ring

private lemma cross3_smul_left {R : Type*} [CommRing R] (c : R) (a b : Vec3 R) :
    cross3 (c • a) b = c • cross3 a b := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma cross3_smul_right {R : Type*} [CommRing R] (c : R) (a b : Vec3 R) :
    cross3 a (c • b) = c • cross3 a b := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private lemma cross3_self {R : Type*} [CommRing R] (a : Vec3 R) : cross3 a a = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Over an integral domain, `Σ(p̄) = 0` follows without expanding the degree-36 polynomial. -/
lemma sigma_thirdBasePoint_domain {K : Type*} [CommRing K] [IsDomain K] (d e dp ep : Vec3 K) :
    sigma d e dp ep (thirdBasePoint d e dp ep) = 0 := by
  set X := sigmaFactor d dp
  set Y := sigmaFactor e ep
  set g := pencilCoeffG d e dp ep
  set h := pencilCoeffH d e dp ep
  set p := thirdBasePoint d e dp ep
  have hker : (h • X - g • Y).mulVec p = 0 := singularPencilMember_mulVec_thirdBasePoint d e dp ep
  have hrel : h • X.mulVec p = g • Y.mulVec p := by
    ext i
    have hi := congrFun hker i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.smul_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi
  by_cases hh : h = 0
  · by_cases hg : g = 0
    · have hp : p = 0 := by
        dsimp [p, thirdBasePoint, singularPencilMember]
        rw [show pencilCoeffH d e dp ep = 0 from hh, show pencilCoeffG d e dp ep = 0 from hg]
        ext i
        fin_cases i <;> simp [cross3]
      rw [sigma_eq_cross3, hp]
      ext i
      fin_cases i <;> simp [cross3]
    · have hgsig : g • sigma d e dp ep p = 0 := by
        rw [sigma_eq_cross3, ← cross3_smul_right, ← hrel, hh, zero_smul]
        ext i
        fin_cases i <;> simp [cross3]
      ext i
      have hi := congrFun hgsig i
      simp at hi
      exact ( hi.resolve_left hg )
  · have hhsig : h • sigma d e dp ep p = 0 := by
      rw [sigma_eq_cross3, ← cross3_smul_left, hrel, cross3_smul_left, cross3_self, smul_zero]
    ext i
    have hi := congrFun hhsig i
    simp at hi
    exact ( hi.resolve_left hh )

private lemma map_cross3 {P R : Type*} [CommRing P] [CommRing R] (f : P →+* R) (a b : Vec3 P) :
    (fun i => f (cross3 a b i)) = cross3 (f ∘ a) (f ∘ b) := by
  ext i
  fin_cases i <;> simp [cross3]

private lemma map_sigmaFactor {P R : Type*} [CommRing P] [CommRing R] (f : P →+* R)
    (d dp : Vec3 P) :
    (sigmaFactor d dp).map f = sigmaFactor (f ∘ d) (f ∘ dp) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaFactor]

private lemma map_pencilCoeffG {P R : Type*} [CommRing P] [CommRing R] (f : P →+* R)
    (d e dp ep : Vec3 P) :
    f (pencilCoeffG d e dp ep) = pencilCoeffG (f ∘ d) (f ∘ e) (f ∘ dp) (f ∘ ep) := by
  simp [pencilCoeffG, Matrix.det_fin_three, sigmaFactor]

private lemma map_pencilCoeffH {P R : Type*} [CommRing P] [CommRing R] (f : P →+* R)
    (d e dp ep : Vec3 P) :
    f (pencilCoeffH d e dp ep) = pencilCoeffH (f ∘ d) (f ∘ e) (f ∘ dp) (f ∘ ep) := by
  simp [pencilCoeffH, Matrix.det_fin_three, sigmaFactor]

private lemma map_thirdBasePoint {P R : Type*} [CommRing P] [CommRing R] (f : P →+* R)
    (d e dp ep : Vec3 P) :
    (f ∘ thirdBasePoint d e dp ep) =
      thirdBasePoint (f ∘ d) (f ∘ e) (f ∘ dp) (f ∘ ep) := by
  have hM : ∀ r c : Fin 3,
      f (singularPencilMember d e dp ep r c) =
        singularPencilMember (f ∘ d) (f ∘ e) (f ∘ dp) (f ∘ ep) r c := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp [singularPencilMember, sigmaFactor, map_pencilCoeffH, map_pencilCoeffG]
  ext i
  fin_cases i <;> simp [Function.comp_apply, thirdBasePoint, cross3, hM]

private lemma map_sigma {P R : Type*} [CommRing P] [CommRing R] (f : P →+* R)
    (d e dp ep u : Vec3 P) :
    (f ∘ sigma d e dp ep u) =
      sigma (f ∘ d) (f ∘ e) (f ∘ dp) (f ∘ ep) (f ∘ u) := by
  ext i
  fin_cases i <;> simp [Function.comp_apply, sigma, bracket]

/-- By evaluating the universal polynomial identity over `ℤ[X_{k,i}]`, `Σ(p̄) = 0` holds over
every commutative ring (even rings with zero divisors). -/
lemma sigma_thirdBasePoint {R : Type*} [CommRing R] (d e dp ep : Vec3 R) :
    sigma d e dp ep (thirdBasePoint d e dp ep) = 0 := by
  let P := MvPolynomial (Fin 4 × Fin 3) ℤ
  let D : Vec3 P := fun i => MvPolynomial.X (0, i)
  let E : Vec3 P := fun i => MvPolynomial.X (1, i)
  let DP : Vec3 P := fun i => MvPolynomial.X (2, i)
  let EP : Vec3 P := fun i => MvPolynomial.X (3, i)
  let vals : Fin 4 × Fin 3 → R := fun p =>
    match p.1 with
    | 0 => d p.2
    | 1 => e p.2
    | 2 => dp p.2
    | 3 => ep p.2
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) vals
  have hD : φ ∘ D = d := funext fun i => MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals (0, i)
  have hE : φ ∘ E = e := funext fun i => MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals (1, i)
  have hDP : φ ∘ DP = dp := funext fun i => MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals (2, i)
  have hEP : φ ∘ EP = ep := funext fun i => MvPolynomial.eval₂Hom_X' (Int.castRingHom R) vals (3, i)
  have huniv : sigma D E DP EP (thirdBasePoint D E DP EP) = 0 :=
    sigma_thirdBasePoint_domain D E DP EP
  have hmap := map_sigma φ D E DP EP (thirdBasePoint D E DP EP)
  rw [map_thirdBasePoint, hD, hE, hDP, hEP] at hmap
  rw [← hmap, huniv]
  ext i
  simp

private lemma cross3_cross3 {R : Type*} [CommRing R] (a b u : Vec3 R) :
    cross3 (cross3 a b) u = (a ⬝ᵥ u) • b - (b ⬝ᵥ u) • a := by
  ext i
  fin_cases i <;> simp [cross3, dotProduct, Fin.sum_univ_three] <;> ring

lemma sigma_unique_of_ne_zero {K : Type*} [Field K] (d e dp ep u up : Vec3 K)
    (hsig : sigma d e dp ep u ≠ 0) (hd : eq6 d dp u up = 0) (he : eq6 e ep u up = 0) :
    ∃ c : K, up = c • sigma d e dp ep u := by
  set a := (sigmaFactor d dp).mulVec u
  set b := (sigmaFactor e ep).mulVec u
  set s := sigma d e dp ep u
  have hadot : a ⬝ᵥ up = 0 := by
    rw [eq6_eq_neg_dot, neg_eq_zero] at hd
    exact hd
  have hbdot : b ⬝ᵥ up = 0 := by
    rw [eq6_eq_neg_dot, neg_eq_zero] at he
    exact he
  have hcross : cross3 s up = 0 := by
    have hs : s = cross3 a b := sigma_eq_cross3 d e dp ep u
    rw [hs, cross3_cross3, hadot, hbdot, zero_smul, zero_smul, sub_zero]
  have hex : ∃ i : Fin 3, s i ≠ 0 := by
    by_contra hall
    exact hsig (funext fun i => Classical.not_not.mp fun hne => hall ⟨i, hne⟩)
  obtain ⟨i, hi⟩ := hex
  refine ⟨up i / s i, ?_⟩
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  have h0 : s 1 * up 2 - s 2 * up 1 = 0 := by
    simpa [cross3] using congrFun hcross 0
  have h1 : s 2 * up 0 - s 0 * up 2 = 0 := by
    simpa [cross3] using congrFun hcross 1
  have h2 : s 0 * up 1 - s 1 * up 0 = 0 := by
    simpa [cross3] using congrFun hcross 2
  have hij : s i * up j - s j * up i = 0 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | ring | linear_combination h0 | linear_combination -h0
            | linear_combination h1 | linear_combination -h1
            | linear_combination h2 | linear_combination -h2
  have hmul : up j * s i = up i * s j := by linear_combination hij
  rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_right₀ _ hi]

theorem prove_quadratic_map_characterization : QuadraticMapCharacterization := by
  refine ⟨fun d e dp ep u s t => ⟨sigma_eq_cross3 d e dp ep u, eq6_sigma_left d e dp ep u,
    eq6_sigma_right d e dp ep u, pencil_det_eq d e dp ep s t, sigma_phi_left d e dp ep,
    sigma_phi_right d e dp ep, sigma_thirdBasePoint d e dp ep⟩, ?_⟩
  intro K _ d e dp ep u up hsig hd he
  exact sigma_unique_of_ne_zero d e dp ep u up hsig hd he

end KruppaDemazure

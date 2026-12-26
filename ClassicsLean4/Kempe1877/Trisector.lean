import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Kempe's Angle Doubler (Reversor) and Angle Trisector (1875; *How to Draw a Straight Line*, 1877, Ch. 6)

Alfred Bray Kempe (1875; 1877, Ch. 6, Figs. 30–32) showed that nesting geometrically similar
crossed antiparallelograms around a shared pivot `O` yields a linkage that **multiplies** (or
**trisects**, and in general **$n$-sects**) any arbitrary angle—achieving with pin-jointed bars
what Wantzel (1837) proved impossible with straightedge and compass alone.

## Algebraic core in `ℂ`

Representing the Euclidean plane as `ℂ` with the common pivot at `0`:

* For any crossed antiparallelogram `(0, A, E, B)` with bar lengths `‖A‖ = ‖E - B‖ = a` and
  `‖B‖ = ‖E - A‖ = b` (`a ≠ b`, `A ≠ B`, `E ≠ A + B`), the fourth vertex satisfies the exact
  complex identity
  $$E = \frac{a^2 - b^2}{\overline{A} - \overline{B}}.$$
* Pinning `F` along bar `BE` at distance `c = b^2 / a` from `B`, i.e., `F - B = (b^2 / a^2) • (E - B)`,
  we prove `F = (B / A) * E`.
* Consequently, the second similar crossed antiparallelogram `(0, B, F, C)` with bars `b, c`
  has fourth vertex `C = (B / A) * B`, so `C / B = B / A`: the two consecutive angles `∠AOB` and
  `∠BOC` are **identical** (`Kempe1877.kempe_angle_doubler`).
* Stacking a third similar antiparallelogram `(0, C, G, D)` with bars `c, d` (`b * d = c ^ 2`)
  gives `D / C = C / B = B / A` and `D / A = (B / A) ^ 3` (`Kempe1877.kempe_angle_trisector`).
  When each turn has magnitude strictly between 0 and π/3, the intermediate rays lie at
  one and two thirds of the smaller angle (`Kempe1877.kempe_internal_trisection`).
-/

noncomputable section

open Complex

namespace Kempe1877

/-- A crossed antiparallelogram `(0, A, E, B)` pivoted at `0 ∈ ℂ`, with bar lengths
`‖A‖ = ‖E - B‖ = a` and `‖B‖ = ‖E - A‖ = b`, `A ≠ B`, and crossed (non-parallelogram)
configuration `E ≠ A + B`. -/
structure ComplexAntiparallelogram (a b : ℝ) where
  A : ℂ
  B : ℂ
  E : ℂ
  norm_A : ‖A‖ = a
  norm_B : ‖B‖ = b
  norm_EA : ‖E - A‖ = b
  norm_EB : ‖E - B‖ = a
  ne_AB : A ≠ B
  not_parallelogram : E ≠ A + B

namespace ComplexAntiparallelogram

variable {a b : ℝ} (ap : ComplexAntiparallelogram a b)

private lemma mul_conj_eq_norm_sq (z : ℂ) : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- **Exact complex closed form for the fourth vertex of any crossed antiparallelogram**:
`E * (conj A - conj B) = (a : ℂ) ^ 2 - (b : ℂ) ^ 2`. -/
theorem E_mul_conj_sub :
    ap.E * (starRingEnd ℂ ap.A - starRingEnd ℂ ap.B) = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 := by
  have hEA : (ap.E - ap.A) * starRingEnd ℂ (ap.E - ap.A) = (b : ℂ) ^ 2 := by
    rw [mul_conj_eq_norm_sq, ap.norm_EA]
  have hEB : (ap.E - ap.B) * starRingEnd ℂ (ap.E - ap.B) = (a : ℂ) ^ 2 := by
    rw [mul_conj_eq_norm_sq, ap.norm_EB]
  have hA2 : ap.A * starRingEnd ℂ ap.A = (a : ℂ) ^ 2 := by
    rw [mul_conj_eq_norm_sq, ap.norm_A]
  have hB2 : ap.B * starRingEnd ℂ ap.B = (b : ℂ) ^ 2 := by
    rw [mul_conj_eq_norm_sq, ap.norm_B]
  have hL : (ap.E - ap.A) * starRingEnd ℂ ap.E =
      ap.E * starRingEnd ℂ ap.A + ((b : ℂ) ^ 2 - (a : ℂ) ^ 2) := by
    have hexp : (ap.E - ap.A) * starRingEnd ℂ (ap.E - ap.A) =
        (ap.E - ap.A) * starRingEnd ℂ ap.E - ap.E * starRingEnd ℂ ap.A +
        ap.A * starRingEnd ℂ ap.A := by
      rw [map_sub]; ring
    linear_combination hEA - hexp - hA2
  have hR : (ap.E - ap.B) * starRingEnd ℂ ap.E =
      ap.E * starRingEnd ℂ ap.B + ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
    have hexp : (ap.E - ap.B) * starRingEnd ℂ (ap.E - ap.B) =
        (ap.E - ap.B) * starRingEnd ℂ ap.E - ap.E * starRingEnd ℂ ap.B +
        ap.B * starRingEnd ℂ ap.B := by
      rw [map_sub]; ring
    linear_combination hEB - hexp - hB2
  have helim : (ap.E - ap.A) * (ap.E * starRingEnd ℂ ap.B + ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) =
      (ap.E - ap.B) * (ap.E * starRingEnd ℂ ap.A + ((b : ℂ) ^ 2 - (a : ℂ) ^ 2)) := by
    rw [← hL, ← hR]; ring
  have hquad : (ap.E - (ap.A + ap.B)) *
      (ap.E * (starRingEnd ℂ ap.A - starRingEnd ℂ ap.B) - ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)) = 0 := by
    linear_combination -helim - ap.E * hA2 + ap.E * hB2
  have hne : ap.E - (ap.A + ap.B) ≠ 0 := sub_ne_zero.mpr ap.not_parallelogram
  exact sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left hne)

/-- Exact closed form `E = (a² - b²) / (conj A - conj B)`. -/
theorem E_eq :
    ap.E = ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / (starRingEnd ℂ ap.A - starRingEnd ℂ ap.B) := by
  have hden : starRingEnd ℂ ap.A - starRingEnd ℂ ap.B ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr (sub_ne_zero.mpr ap.ne_AB)
  exact eq_div_of_mul_eq hden ap.E_mul_conj_sub

/-- **Key similarity identity of Kempe's nested antiparallelogram**:
if `A ≠ 0`, `a ≠ 0`, and `F` is pinned on bar `BE` at ratio `b^2 / a^2` from `B`
(i.e. `F - B = ((b ^ 2 / a ^ 2 : ℝ) : ℂ) * (E - B)`), then `F = (B / A) * E`! -/
theorem pinned_point_eq_mul (ha : a ≠ 0) (hA : ap.A ≠ 0) :
    ap.B + (((b ^ 2 / a ^ 2 : ℝ) : ℂ)) * (ap.E - ap.B) = (ap.B / ap.A) * ap.E := by
  have hA2 : ap.A * starRingEnd ℂ ap.A = (a : ℂ) ^ 2 := by
    rw [mul_conj_eq_norm_sq, ap.norm_A]
  have hB2 : ap.B * starRingEnd ℂ ap.B = (b : ℂ) ^ 2 := by
    rw [mul_conj_eq_norm_sq, ap.norm_B]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have ha2C : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 haC
  have hE := ap.E_mul_conj_sub
  apply mul_left_cancel₀ (mul_ne_zero hA ha2C)
  have hfrac : (a : ℂ) ^ 2 * (((b ^ 2 / a ^ 2 : ℝ) : ℂ)) = (b : ℂ) ^ 2 := by
    push_cast
    field_simp [haC]
  calc (ap.A * (a : ℂ) ^ 2) * (ap.B + ((b ^ 2 / a ^ 2 : ℝ) : ℂ) * (ap.E - ap.B))
      = ap.A * ap.B * (a : ℂ) ^ 2 +
        ap.A * ((a : ℂ) ^ 2 * ((b ^ 2 / a ^ 2 : ℝ) : ℂ)) * (ap.E - ap.B) := by ring
    _ = ap.A * ap.B * (a : ℂ) ^ 2 + ap.A * (b : ℂ) ^ 2 * (ap.E - ap.B) := by rw [hfrac]
    _ = ap.B * (a : ℂ) ^ 2 * ap.E := by
        linear_combination -ap.A * ap.B * hE + ap.B * ap.E * hA2 - ap.A * ap.E * hB2
    _ = (ap.A * (a : ℂ) ^ 2) * ((ap.B / ap.A) * ap.E) := by
        field_simp [hA]

end ComplexAntiparallelogram

/-- **Kempe's Angle Doubler / Reversor Theorem (1875; 1877, Ch. 6, Figs. 30–31)**:
Let `ap1 = (0, A, E, B)` be a crossed antiparallelogram with bar lengths `a, b` (`a > 0, b > 0, a ≠ b`).
Pin `F` on bar `BE` at distance `c = b^2 / a` from `B`, and attach a second similar crossed
antiparallelogram `ap2 = (0, B, F, C)` with bar lengths `b, c` sharing bar `OB` and joint `F`.
Then `C = (B / A) * B`, i.e., **`C / B = B / A`**—the link `OC` turns at exactly twice the
angular displacement of `OB` relative to `OA` (so `∠AOB = ∠BOC`). -/
theorem kempe_angle_doubler {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsim : a * c = b ^ 2)
    (ap1 : ComplexAntiparallelogram a b)
    (ap2 : ComplexAntiparallelogram b c)
    (hshareB : ap2.A = ap1.B)
    (hpinF : ap2.E = ap1.B + (((b ^ 2 / a ^ 2 : ℝ) : ℂ)) * (ap1.E - ap1.B)) :
    ap2.B = (ap1.B / ap1.A) * ap1.B := by
  have hA0 : ap1.A ≠ 0 := by
    intro h; have h1 := ap1.norm_A; rw [h, norm_zero] at h1; linarith
  have hB0 : ap1.B ≠ 0 := by
    intro h; have h1 := ap1.norm_B; rw [h, norm_zero] at h1; linarith
  have hc : c = b ^ 2 / a := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp [ha0]; linarith
  have hF : ap2.E = (ap1.B / ap1.A) * ap1.E := by
    rw [hpinF, ap1.pinned_point_eq_mul (ne_of_gt ha) hA0]
  have hE1 := ap1.E_mul_conj_sub
  have hE2 := ap2.E_mul_conj_sub
  rw [hshareB, hF] at hE2
  have hab2R : a ^ 2 - b ^ 2 ≠ 0 := by
    intro h0
    have hfac : (a - b) * (a + b) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hab (sub_eq_zero.mp h1)
    · linarith
  have hab2 : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 ≠ 0 := by
    have : (a : ℂ) ^ 2 - (b : ℂ) ^ 2 = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_ne_zero.mpr hab2R
  have hE1_ne : ap1.E ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hE1
    exact hab2 hE1.symm
  have hA2 : ap1.A * starRingEnd ℂ ap1.A = (a : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ap1.norm_A]; push_cast; rfl
  have hB2 : ap1.B * starRingEnd ℂ ap1.B = (b : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ap1.norm_B]; push_cast; rfl
  have hconjA : starRingEnd ℂ ap1.A ≠ 0 :=
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hA0
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hscale : (b : ℂ) ^ 2 - (c : ℂ) ^ 2 =
      (ap1.B / ap1.A) * starRingEnd ℂ (ap1.B / ap1.A) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) := by
    have hmul : (ap1.B / ap1.A) * starRingEnd ℂ (ap1.B / ap1.A) = (b : ℂ) ^ 2 / (a : ℂ) ^ 2 := by
      rw [map_div₀]
      field_simp [hA0, hconjA, ha0]
      linear_combination (a : ℂ) ^ 2 * hB2 - (b : ℂ) ^ 2 * hA2
    rw [hmul, hc]
    push_cast
    field_simp [ha0]
  rw [hscale, ← hE1] at hE2
  have hBA_ne : ap1.B / ap1.A ≠ 0 := div_ne_zero hB0 hA0
  have hconj_eq : starRingEnd ℂ ap1.B - starRingEnd ℂ ap2.B =
      starRingEnd ℂ (ap1.B / ap1.A) * (starRingEnd ℂ ap1.A - starRingEnd ℂ ap1.B) := by
    apply mul_left_cancel₀ (mul_ne_zero hBA_ne hE1_ne)
    linear_combination hE2
  have hconj_target : starRingEnd ℂ ap2.B = starRingEnd ℂ ((ap1.B / ap1.A) * ap1.B) := by
    rw [map_mul, map_div₀]
    rw [map_div₀] at hconj_eq
    have h1 : starRingEnd ℂ ap1.B / starRingEnd ℂ ap1.A * starRingEnd ℂ ap1.A =
        starRingEnd ℂ ap1.B := div_mul_cancel₀ _ hconjA
    linear_combination -hconj_eq - h1
  exact (RingHom.injective (starRingEnd ℂ)) hconj_target

/-- **Kempe's Angle Trisector Theorem (1875; 1877, Ch. 6, Fig. 32)**:
Nesting three similar crossed antiparallelograms `(0, A, E, B)`, `(0, B, F, C)`, `(0, C, G, D)`
with geometric progression of bar lengths `a : b = b : c = c : d` (`a > 0, b > 0, a ≠ b`)
forces the four radial bars `OA, OB, OC, OD` to satisfy
`D / C = C / B = B / A` and hence `D / A = (B / A) ^ 3`.
These are directed turns modulo a full revolution. See `kempe_internal_trisection`
for the branch on which the two intermediate bars trisect the smaller angle. -/
theorem kempe_angle_trisector {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsim1 : a * c = b ^ 2) (hsim2 : b * d = c ^ 2)
    (ap1 : ComplexAntiparallelogram a b)
    (ap2 : ComplexAntiparallelogram b c)
    (ap3 : ComplexAntiparallelogram c d)
    (hshareB : ap2.A = ap1.B)
    (hpinF : ap2.E = ap1.B + (((b ^ 2 / a ^ 2 : ℝ) : ℂ)) * (ap1.E - ap1.B))
    (hshareC : ap3.A = ap2.B)
    (hpinG : ap3.E = ap2.B + (((c ^ 2 / b ^ 2 : ℝ) : ℂ)) * (ap2.E - ap2.B)) :
    ap2.B / ap1.B = ap1.B / ap1.A ∧
    ap3.B / ap2.B = ap1.B / ap1.A ∧
    ap3.B / ap1.A = (ap1.B / ap1.A) ^ 3 := by
  have hc : 0 < c := by
    have : 0 < a * c := by rw [hsim1]; positivity
    nlinarith
  have hbc : b ≠ c := by
    intro heq
    have h1 : a * b = b ^ 2 := by rw [← heq] at hsim1; exact hsim1
    have h2 : a = b := by nlinarith
    exact hab h2
  have hA0 : ap1.A ≠ 0 := by intro h; have h1 := ap1.norm_A; rw [h, norm_zero] at h1; linarith
  have hB0 : ap1.B ≠ 0 := by intro h; have h1 := ap1.norm_B; rw [h, norm_zero] at h1; linarith
  have hC : ap2.B = (ap1.B / ap1.A) * ap1.B :=
    kempe_angle_doubler ha hb hab hsim1 ap1 ap2 hshareB hpinF
  have hC0 : ap2.B ≠ 0 := by
    rw [hC]; exact mul_ne_zero (div_ne_zero hB0 hA0) hB0
  have hD : ap3.B = (ap2.B / ap2.A) * ap2.B :=
    kempe_angle_doubler hb hc hbc hsim2 ap2 ap3 hshareC hpinG
  have hratio1 : ap2.B / ap1.B = ap1.B / ap1.A := by
    rw [hC, mul_div_cancel_right₀ _ hB0]
  have hratio2 : ap3.B / ap2.B = ap1.B / ap1.A := by
    rw [hD, hshareB, hratio1, mul_div_cancel_right₀ _ hC0]
  refine ⟨hratio1, hratio2, ?_⟩
  rw [hD, hshareB, hC]
  field_simp [hA0, hB0]

/-- Apply this to the output of `kempe_angle_trisector`. On either orientation of the
linkage, a step of magnitude strictly between 0 and π/3 keeps all three turns inside
the principal argument interval. The two intermediate rays then trisect the interior
angle, measured from OA towards OD. -/
theorem kempe_internal_trisection {A B C D : ℂ}
    (ratios : C / B = B / A ∧ D / C = B / A ∧ D / A = (B / A) ^ 3)
    (hpos : 0 < |arg (B / A)|) (hbound : |arg (B / A)| < Real.pi / 3) :
    arg (B / A) = arg (D / A) / 3 ∧
    arg (C / A) = 2 * arg (D / A) / 3 := by
  have hz : B / A ≠ 0 := by
    intro h
    simp [h] at hpos
  have hB : B ≠ 0 := fun h => hz (by rw [h, zero_div])
  have hCA : C / A = (B / A) ^ 2 := by
    calc
      C / A = C / B * (B / A) := (div_mul_div_cancel₀ hB).symm
      _ = (B / A) ^ 2 := by rw [ratios.1, pow_two]
  obtain ⟨lo, hi⟩ := abs_lt.mp hbound
  have h2 : arg ((B / A) ^ 2) = arg (B / A) + arg (B / A) := by
    rw [pow_two]
    exact Complex.arg_mul hz hz ⟨by linarith, by linarith⟩
  have h3 : arg ((B / A) ^ 3) = arg ((B / A) ^ 2) + arg (B / A) := by
    rw [pow_succ]
    exact Complex.arg_mul (pow_ne_zero 2 hz) hz ⟨by linarith, by linarith⟩
  rw [ratios.2.2, hCA, h3, h2]
  constructor <;> ring

end Kempe1877

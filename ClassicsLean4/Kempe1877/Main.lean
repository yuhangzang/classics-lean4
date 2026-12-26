import ClassicsLean4.Kempe1877.Hart
import ClassicsLean4.Kempe1877.Trisector

/-! Proofs of the claims in `Statements.lean`. -/

noncomputable section

open scoped RealInnerProductSpace

namespace Kempe1877

private lemma collinear_of_sub_eq_smul {s : Set Plane} (p v : Plane)
    (h : ∀ q ∈ s, ∃ k : ℝ, q - p = k • v) : Collinear ℝ s :=
  (collinear_iff_exists_forall_eq_smul_vadd s).mpr ⟨p, v, fun q hq => by
    obtain ⟨k, hk⟩ := h q hq
    exact ⟨k, by rw [← hk, vadd_eq_add, sub_add_cancel]⟩⟩

theorem peaucellier_collinear : PeaucellierCollinear := by
  intro L r cell
  by_cases h : cell.C = cell.O
  · rw [h, Set.insert_eq_of_mem (Set.mem_insert_self _ _)]
    exact collinear_pair ℝ _ _
  · refine collinear_of_sub_eq_smul cell.O (cell.C - cell.O) ?_
    rintro q (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨_, cell.vsub_eq_smul h⟩

theorem peaucellier_product : PeaucellierProduct := by
  intro L r cell
  refine ⟨cell.inner_eq, ?_⟩
  rw [dist_comm cell.O, dist_comm cell.O]
  exact cell.mul_dist_eq

theorem peaucellier_straight_line : PeaucellierStraightLine := by
  intro L r cell Q hCO h
  exact cell.inner_tracer_eq hCO (by rwa [dist_comm])

theorem hart_collinear : HartCollinear := by
  intro a b ap t
  refine collinear_of_sub_eq_smul (ap.O t) ap.u ?_
  rintro q (rfl | rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨_, ap.C'_sub_O t⟩
  · exact ⟨_, ap.P_sub_O t⟩
  · exact ⟨_, ap.O'_sub_O t⟩

theorem hart_products : HartProducts := by
  intro a b ap t
  have hu : ‖ap.u‖ ≠ 0 := norm_ne_zero_iff.mpr ap.u_ne_zero
  have hOC : dist (ap.O t) (ap.C' t) = |(1 - t) * (b ^ 2 - a ^ 2) / (2 * ‖ap.u‖ ^ 2)| * ‖ap.u‖ := by
    rw [dist_comm, dist_eq_norm, ap.C'_sub_O, norm_smul, Real.norm_eq_abs]
  have hOP : dist (ap.O t) (ap.P t) = |2 * t| * ‖ap.u‖ := by
    rw [dist_comm, dist_eq_norm, ap.P_sub_O, norm_smul, Real.norm_eq_abs]
  have h : dist (ap.O t) (ap.C' t) * dist (ap.O t) (ap.P t) =
      |t * (1 - t) * (b ^ 2 - a ^ 2)| := by
    rw [hOC, hOP, ← abs_of_nonneg (norm_nonneg ap.u), ← abs_mul, ← abs_mul, ← abs_mul,
      abs_of_nonneg (norm_nonneg ap.u)]
    congr 1
    field_simp
  -- `O C' O' P` is a flat parallelogram, so opposite sides agree.
  have h1 : dist (ap.O' t) (ap.P t) = dist (ap.O t) (ap.C' t) := by
    rw [dist_comm (ap.O t), dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [Antiparallelogram.O', Antiparallelogram.P, Antiparallelogram.C', Antiparallelogram.O]
    module
  have h2 : dist (ap.O' t) (ap.C' t) = dist (ap.O t) (ap.P t) := by
    rw [dist_comm (ap.O t), dist_eq_norm, dist_eq_norm]
    congr 1
    dsimp [Antiparallelogram.O', Antiparallelogram.P, Antiparallelogram.C', Antiparallelogram.O]
    module
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h1, h2, h]
  · rw [dist_comm (ap.C' t), h2, h]
  · rw [dist_comm (ap.P t), h1, mul_comm, h]

theorem hart_straight_line : HartStraightLine := by
  intro a b ap t Q hCO h
  exact ap.hart_straight_line hCO (by rwa [dist_comm])

private lemma Reversor.A_ne_zero {a b c : ℝ} (k : Reversor a b c) : k.large.A ≠ 0 :=
  norm_pos_iff.mp (k.large.norm_A.symm ▸ k.pos_a)

private lemma Reversor.B_ne_zero {a b c : ℝ} (k : Reversor a b c) : k.large.B ≠ 0 :=
  norm_pos_iff.mp (k.large.norm_B.symm ▸ k.pos_b)

private lemma Reversor.ratio {a b c : ℝ} (k : Reversor a b c) :
    k.small.B / k.large.B = k.large.B / k.large.A := by
  rw [kempe_angle_doubler k.pos_a k.pos_b k.ne_ab k.similar k.large k.small k.shared k.pinned,
    mul_div_cancel_right₀ _ k.B_ne_zero]

private lemma Trisector.ratios {a b c d : ℝ} (k : Trisector a b c d) :
    k.small.B / k.large.B = k.large.B / k.large.A ∧
    k.third.B / k.small.B = k.large.B / k.large.A ∧
    k.third.B / k.large.A = (k.large.B / k.large.A) ^ 3 :=
  kempe_angle_trisector k.pos_a k.pos_b k.ne_ab k.similar k.similar' k.large k.small k.third
    k.shared k.pinned k.shared' k.pinned'

theorem reversor_equal_turns : ReversorEqualTurns := by
  intro a b c k
  rw [k.ratio]

theorem trisector_equal_turns : TrisectorEqualTurns := by
  intro a b c d k
  rw [k.ratios.1, k.ratios.2.1]
  exact ⟨rfl, rfl⟩

theorem trisector_trisects : TrisectorTrisects := by
  intro a b c d k hbound
  rcases (abs_nonneg (k.large.B / k.large.A).arg).eq_or_lt with h0 | hpos
  · -- A zero turn would put `A` and `B` on one ray; the formula still holds.
    have harg : (k.large.B / k.large.A).arg = 0 := abs_eq_zero.mp h0.symm
    have h2 : k.small.B / k.large.A = (k.large.B / k.large.A) ^ 2 := by
      calc
        _ = k.small.B / k.large.B * (k.large.B / k.large.A) := (div_mul_div_cancel₀ k.B_ne_zero).symm
        _ = _ := by rw [k.ratios.1, pow_two]
    obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.mp harg
    have hreal : k.large.B / k.large.A = (((k.large.B / k.large.A).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using him)
    rw [k.ratios.2.2, h2, harg, hreal, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.arg_ofReal_of_nonneg (pow_nonneg hre 3),
      Complex.arg_ofReal_of_nonneg (pow_nonneg hre 2)]
    simp
  · exact kempe_internal_trisection k.ratios hpos hbound

end Kempe1877

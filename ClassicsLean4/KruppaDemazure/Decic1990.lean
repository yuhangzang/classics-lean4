import ClassicsLean4.KruppaDemazure.Statements
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ten Distinct Real Roots of Faugeras & Maybank's 1990 Decic

Proof of `FM1990TenRealRoots` (Claim 11): evaluating the 80-digit integer decic polynomial at
11 rational sample points produces strict sign alternation, locking 10 distinct real roots into
10 disjoint open intervals by the intermediate value theorem.
-/

noncomputable section

open Polynomial

namespace KruppaDemazure

/-- The 11 rational sample points from `-6` to `11` isolating all 10 real roots of `fm1990Decic`. -/
def fm1990Sample : Fin 11 → ℝ :=
  ![-6, -1, 0, 1 / 10, 1 / 2, 1, 6 / 5, 2, 4, 6, 11]

lemma fm1990Decic_natDegree : fm1990Decic.natDegree = 10 := by
  dsimp [fm1990Decic]
  compute_degree!

lemma fm1990Decic_ne_zero : fm1990Decic ≠ 0 := by
  intro h
  have hd := fm1990Decic_natDegree
  rw [h, natDegree_zero] at hd
  norm_num at hd

private lemma fm1990Sample_strictMono : StrictMono fm1990Sample := by
  refine Fin.strictMono_iff_lt_succ.mpr ?_
  intro k
  fin_cases k <;> norm_num [fm1990Sample]

private lemma fm1990Decic_root_in_interval (k : Fin 10) :
    ∃ r : ℝ,
      fm1990Sample (Fin.castSucc k) < r ∧
      r < fm1990Sample k.succ ∧
      fm1990Decic.eval r = 0 := by
  have hcont : ContinuousOn (fun x => fm1990Decic.eval x)
      (Set.Icc (fm1990Sample (Fin.castSucc k)) (fm1990Sample k.succ)) :=
    fm1990Decic.continuous.continuousOn
  have hlt : fm1990Sample (Fin.castSucc k) < fm1990Sample k.succ :=
    fm1990Sample_strictMono Fin.castSucc_lt_succ
  fin_cases k
  · have ha : 0 < fm1990Decic.eval (fm1990Sample 0) := by norm_num [fm1990Decic, fm1990Sample]
    have hb : fm1990Decic.eval (fm1990Sample 1) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont ⟨hb, ha⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : fm1990Decic.eval (fm1990Sample 1) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    have hb : 0 < fm1990Decic.eval (fm1990Sample 2) := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo (le_of_lt hlt) hcont ⟨ha, hb⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : 0 < fm1990Decic.eval (fm1990Sample 2) := by norm_num [fm1990Decic, fm1990Sample]
    have hb : fm1990Decic.eval (fm1990Sample 3) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont ⟨hb, ha⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : fm1990Decic.eval (fm1990Sample 3) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    have hb : 0 < fm1990Decic.eval (fm1990Sample 4) := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo (le_of_lt hlt) hcont ⟨ha, hb⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : 0 < fm1990Decic.eval (fm1990Sample 4) := by norm_num [fm1990Decic, fm1990Sample]
    have hb : fm1990Decic.eval (fm1990Sample 5) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont ⟨hb, ha⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : fm1990Decic.eval (fm1990Sample 5) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    have hb : 0 < fm1990Decic.eval (fm1990Sample 6) := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo (le_of_lt hlt) hcont ⟨ha, hb⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : 0 < fm1990Decic.eval (fm1990Sample 6) := by norm_num [fm1990Decic, fm1990Sample]
    have hb : fm1990Decic.eval (fm1990Sample 7) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont ⟨hb, ha⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : fm1990Decic.eval (fm1990Sample 7) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    have hb : 0 < fm1990Decic.eval (fm1990Sample 8) := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo (le_of_lt hlt) hcont ⟨ha, hb⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : 0 < fm1990Decic.eval (fm1990Sample 8) := by norm_num [fm1990Decic, fm1990Sample]
    have hb : fm1990Decic.eval (fm1990Sample 9) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo' (le_of_lt hlt) hcont ⟨hb, ha⟩
    exact ⟨r, hr1, hr2, hr0⟩
  · have ha : fm1990Decic.eval (fm1990Sample 9) < 0 := by norm_num [fm1990Decic, fm1990Sample]
    have hb : 0 < fm1990Decic.eval (fm1990Sample 10) := by norm_num [fm1990Decic, fm1990Sample]
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := intermediate_value_Ioo (le_of_lt hlt) hcont ⟨ha, hb⟩
    exact ⟨r, hr1, hr2, hr0⟩

theorem prove_fm1990_ten_real_roots : FM1990TenRealRoots := by
  refine ⟨fm1990Decic_natDegree, ?_⟩
  let r : Fin 10 → ℝ := fun k => (fm1990Decic_root_in_interval k).choose
  have hr_spec : ∀ k : Fin 10,
      fm1990Sample (Fin.castSucc k) < r k ∧
      r k < fm1990Sample k.succ ∧
      fm1990Decic.eval (r k) = 0 :=
    fun k => (fm1990Decic_root_in_interval k).choose_spec
  have hr_mono : StrictMono r := by
    intro i j hij
    have hi : r i < fm1990Sample i.succ := (hr_spec i).2.1
    have hmid : fm1990Sample i.succ ≤ fm1990Sample (Fin.castSucc j) :=
      fm1990Sample_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have hj : fm1990Sample (Fin.castSucc j) < r j := (hr_spec j).1
    exact lt_trans (lt_of_lt_of_le hi hmid) hj
  have hsub : Finset.univ.image r ⊆ fm1990Decic.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots fm1990Decic_ne_zero]
    exact (hr_spec k).2.2
  have hge : 10 ≤ fm1990Decic.roots.toFinset.card := by
    calc
      10 = (Finset.univ : Finset (Fin 10)).card := by simp
      _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hr_mono.injective).symm
      _ ≤ fm1990Decic.roots.toFinset.card := Finset.card_le_card hsub
  have hle : fm1990Decic.roots.toFinset.card ≤ 10 := by
    calc
      fm1990Decic.roots.toFinset.card ≤ fm1990Decic.roots.card := Multiset.toFinset_card_le _
      _ ≤ fm1990Decic.natDegree := Polynomial.card_roots' fm1990Decic
      _ = 10 := fm1990Decic_natDegree
  exact le_antisymm hle hge

end KruppaDemazure

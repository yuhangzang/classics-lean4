import ClassicsLean4.Kempe1877.Main

/-!
Concrete linkages. The first group shows that the hypotheses in `Statements.lean` can be met.
The second shows what goes wrong when a hypothesis that Kempe leaves to the figures is dropped.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace Kempe1877.Examples

private lemma dist_eq {x y u v r : ℝ} (hr : 0 ≤ r) (h : (x - u) ^ 2 + (y - v) ^ 2 = r ^ 2) :
    dist (!₂[x, y] : Plane) !₂[u, v] = r := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Real.sqrt_sq hr]

private lemma ne_of_fst {x y u v : ℝ} (h : x ≠ u) : (!₂[x, y] : Plane) ≠ !₂[u, v] :=
  fun e => h (by simpa using congrFun (congrArg WithLp.ofLp e) 0)

private lemma ne_of_snd {x y u v : ℝ} (h : y ≠ v) : (!₂[x, y] : Plane) ≠ !₂[u, v] :=
  fun e => h (by simpa using congrFun (congrArg WithLp.ofLp e) 1)

/-! ## The hypotheses can be met -/

/-- Fig. 7 with long bars 17 and short bars 10. Here `OC = 9` and `OP = 21`. -/
def cell : PeaucellierCell 17 10 where
  O := !₂[0, 0]
  A := !₂[15, 8]
  B := !₂[15, -8]
  C := !₂[9, 0]
  P := !₂[21, 0]
  dist_OA := dist_eq (by norm_num) (by norm_num)
  dist_OB := dist_eq (by norm_num) (by norm_num)
  dist_AC := dist_eq (by norm_num) (by norm_num)
  dist_BC := dist_eq (by norm_num) (by norm_num)
  dist_AP := dist_eq (by norm_num) (by norm_num)
  dist_BP := dist_eq (by norm_num) (by norm_num)
  ne_AB := ne_of_snd (by norm_num)
  ne_CP := ne_of_fst (by norm_num)

/-- Fig. 9: the bars change places and `O` lies between `C` and `P`. -/
def negativeCell : PeaucellierCell 10 17 where
  O := !₂[0, 0]
  A := !₂[6, 8]
  B := !₂[6, -8]
  C := !₂[-9, 0]
  P := !₂[21, 0]
  dist_OA := dist_eq (by norm_num) (by norm_num)
  dist_OB := dist_eq (by norm_num) (by norm_num)
  dist_AC := dist_eq (by norm_num) (by norm_num)
  dist_BC := dist_eq (by norm_num) (by norm_num)
  dist_AP := dist_eq (by norm_num) (by norm_num)
  dist_BP := dist_eq (by norm_num) (by norm_num)
  ne_AB := ne_of_snd (by norm_num)
  ne_CP := ne_of_fst (by norm_num)

/-- The extra bar can be added to `cell`. -/
example : cell.C ≠ cell.O ∧ dist !₂[9 / 2, 0] cell.C = dist !₂[9 / 2, 0] cell.O :=
  ⟨ne_of_fst (by norm_num),
    (dist_eq (r := 9 / 2) (by norm_num) (by norm_num)).trans
      (dist_eq (by norm_num) (by norm_num)).symm⟩

/-- Fig. 12 with bars 26 and 40. -/
def hart : Antiparallelogram 26 40 where
  A := !₂[-11, 24]
  B := !₂[-21, 0]
  C := !₂[11, 24]
  D := !₂[21, 0]
  dist_AB := dist_eq (by norm_num) (by norm_num)
  dist_CD := dist_eq (by norm_num) (by norm_num)
  dist_AD := dist_eq (by norm_num) (by norm_num)
  dist_CB := dist_eq (by norm_num) (by norm_num)
  ne_BD := ne_of_fst (by norm_num)
  not_parallelogram := fun e => by
    have := congrFun (congrArg WithLp.ofLp e) 1
    norm_num at this

private lemma norm_mk {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖(⟨x, y⟩ : ℂ)‖ = r := by
  rw [← Real.sqrt_sq hr, ← h, Complex.norm_eq_sqrt_sq_add_sq]

private lemma sub_mk (x y u v : ℝ) : (⟨x, y⟩ - ⟨u, v⟩ : ℂ) = ⟨x - u, y - v⟩ := rfl

/-- Builds a cell from coordinates. -/
private def mkCell (a b x y u v p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : x ^ 2 + y ^ 2 = a ^ 2) (hB : u ^ 2 + v ^ 2 = b ^ 2)
    (hEA : (p - x) ^ 2 + (q - y) ^ 2 = b ^ 2) (hEB : (p - u) ^ 2 + (q - v) ^ 2 = a ^ 2)
    (hAB : x ≠ u) (hE : p ≠ x + u) : ComplexAntiparallelogram a b where
  A := ⟨x, y⟩
  B := ⟨u, v⟩
  E := ⟨p, q⟩
  norm_A := norm_mk ha hA
  norm_B := norm_mk hb hB
  norm_EA := by rw [sub_mk]; exact norm_mk hb hEA
  norm_EB := by rw [sub_mk]; exact norm_mk ha hEB
  ne_AB := fun e => hAB (congrArg Complex.re e)
  not_parallelogram := fun e => hE (congrArg Complex.re e)

/-- The extra bar can be added to `hart` when the bars are pivoted at their midpoints. -/
example : hart.C' (1 / 2) ≠ hart.O (1 / 2) ∧
    dist !₂[-21 / 2, 12] (hart.C' (1 / 2)) = dist !₂[-21 / 2, 12] (hart.O (1 / 2)) := by
  have hC : hart.C' (1 / 2) = !₂[-5, 12] := by
    ext i; fin_cases i <;> norm_num [Antiparallelogram.C', hart]
  have hO : hart.O (1 / 2) = !₂[-16, 12] := by
    ext i; fin_cases i <;> norm_num [Antiparallelogram.O, hart]
  rw [hC, hO]
  exact ⟨ne_of_fst (by norm_num),
    (dist_eq (r := 11 / 2) (by norm_num) (by norm_num)).trans
      (dist_eq (by norm_num) (by norm_num)).symm⟩

/-- Kempe's sizes, with every bar half as long as the one before. Each turn is `arctan (3 / 4)`,
which is below `π / 3`. -/
def trisector : Trisector 8 4 2 1 where
  pos_a := by norm_num
  pos_b := by norm_num
  ne_ab := by norm_num
  similar := by norm_num
  similar' := by norm_num
  large := mkCell 8 4 8 0 (16 / 5) (12 / 5) 8 (-4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  small := mkCell 4 2 (16 / 5) (12 / 5) (14 / 25) (48 / 25) (22 / 5) (4 / 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  third := mkCell 2 1 (14 / 25) (48 / 25) (-44 / 125) (117 / 125) (38 / 25) (41 / 25) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  shared := rfl
  shared' := rfl
  pinned := by apply Complex.ext <;> norm_num [mkCell, Complex.div_re, Complex.div_im]
  pinned' := by apply Complex.ext <;> norm_num [mkCell, Complex.div_re, Complex.div_im]

/-- The angle bound in `TrisectorTrisects` holds for this linkage. -/
example : |(trisector.large.B / trisector.large.A).arg| < Real.pi / 3 := by
  have hz : trisector.large.B / trisector.large.A = ⟨2 / 5, 3 / 10⟩ := by
    apply Complex.ext <;> norm_num [trisector, mkCell, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have hn : ‖(⟨2 / 5, 3 / 10⟩ : ℂ)‖ = 1 / 2 := norm_mk (by norm_num) (by norm_num)
  have h3 : (3 / 5 : ℝ) < √3 / 2 := by
    have : (6 / 5 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hpi := Real.pi_pos
  rw [hz, Complex.arg_of_re_nonneg (by norm_num), hn,
    abs_of_nonneg (Real.arcsin_nonneg.mpr (by norm_num)),
    Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩, Real.sin_pi_div_three]
  norm_num
  linarith

/-! ## The extra hypotheses are needed -/

/-- Without `ne_CP` the rhombus may fold flat, with `C = P`. Every bar keeps its length, but
`OC · OP` is 81 instead of 189. -/
example : ∃ O A B C P : Plane,
    dist O A = 17 ∧ dist O B = 17 ∧ dist A C = 10 ∧ dist B C = 10 ∧ dist A P = 10 ∧
    dist B P = 10 ∧ A ≠ B ∧ dist O C * dist O P ≠ |(17 : ℝ) ^ 2 - 10 ^ 2| := by
  refine ⟨!₂[0, 0], !₂[15, 8], !₂[15, -8], !₂[9, 0], !₂[9, 0],
    dist_eq (by norm_num) (by norm_num), dist_eq (by norm_num) (by norm_num),
    dist_eq (by norm_num) (by norm_num), dist_eq (by norm_num) (by norm_num),
    dist_eq (by norm_num) (by norm_num), dist_eq (by norm_num) (by norm_num),
    ne_of_snd (by norm_num), ?_⟩
  rw [dist_eq (r := 9) (by norm_num) (by norm_num)]
  norm_num

/-- Without `not_parallelogram` the same four bars may form a 3 by 4 rectangle. The product of
distances from the midpoint `O` is then `25 / 4` instead of `7 / 4`. -/
example : ∃ A B C D O C' P : Plane,
    dist A B = 3 ∧ dist C D = 3 ∧ dist A D = 4 ∧ dist C B = 4 ∧ B ≠ D ∧
    O = midpoint ℝ A B ∧ C' = midpoint ℝ C B ∧ P = midpoint ℝ A D ∧
    dist O C' * dist O P ≠ |1 / 2 * (1 - 1 / 2) * ((4 : ℝ) ^ 2 - 3 ^ 2)| := by
  refine ⟨!₂[0, 0], !₂[3, 0], !₂[3, 4], !₂[0, 4], !₂[3 / 2, 0], !₂[3, 2], !₂[0, 2],
    dist_eq (by norm_num) (by norm_num), dist_eq (by norm_num) (by norm_num),
    dist_eq (by norm_num) (by norm_num), dist_eq (by norm_num) (by norm_num),
    ne_of_fst (by norm_num), ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [midpoint_eq_smul_add]
  · ext i; fin_cases i <;> norm_num [midpoint_eq_smul_add]
  · ext i; fin_cases i <;> norm_num [midpoint_eq_smul_add]
  · rw [dist_eq (r := 5 / 2) (by norm_num) (by norm_num),
      dist_eq (r := 5 / 2) (by norm_num) (by norm_num)]
    norm_num

/-- Without `pinned`, two similar cells that share a bar are not enough. Here the smaller cell of
`trisector` is reflected in the shared bar, and the two turns are opposite instead of equal. -/
example : ∃ (large : ComplexAntiparallelogram 8 4) (small : ComplexAntiparallelogram 4 2),
    small.A = large.B ∧ (small.B / large.B).arg ≠ (large.B / large.A).arg := by
  refine ⟨trisector.large, mkCell 4 2 (16 / 5) (12 / 5) 2 0 2 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    rfl, fun h => ?_⟩
  have h1 : 0 ≤ (trisector.large.B / trisector.large.A).arg := by
    rw [Complex.arg_nonneg_iff]
    norm_num [trisector, mkCell, Complex.div_im, Complex.normSq_apply]
  rw [← h, Complex.arg_nonneg_iff] at h1
  norm_num [trisector, mkCell, Complex.div_im, Complex.normSq_apply] at h1

/-- The same bars as `trisector`, with each turn a right angle. -/
def rightTurns : Trisector 8 4 2 1 where
  pos_a := by norm_num
  pos_b := by norm_num
  ne_ab := by norm_num
  similar := by norm_num
  similar' := by norm_num
  large := mkCell 8 4 8 0 0 4 (24 / 5) (-12 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  small := mkCell 4 2 0 4 (-2) 0 (6 / 5) (12 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  third := mkCell 2 1 (-2) 0 0 (-1) (-6 / 5) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  shared := rfl
  shared' := rfl
  pinned := by apply Complex.ext <;> norm_num [mkCell, Complex.div_re, Complex.div_im]
  pinned' := by apply Complex.ext <;> norm_num [mkCell, Complex.div_re, Complex.div_im]

private lemma sq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sq3_lt : √(3 : ℝ) < 2 := by nlinarith [sq3, Real.sqrt_nonneg 3]

/-- The same bars again, with each turn 30° the other way. -/
def smallTurns : Trisector 8 4 2 1 where
  pos_a := by norm_num
  pos_b := by norm_num
  ne_ab := by norm_num
  similar := by norm_num
  similar' := by norm_num
  large := mkCell 8 4 8 0 (2 * √3) (-2) ((84 + 18 * √3) / 13) ((30 + 12 * √3) / 13)
    (by norm_num) (by norm_num) (by norm_num) (by linear_combination 4 * sq3)
    (by linear_combination 36 / 13 * sq3) (by linear_combination 16 / 13 * sq3)
    (by linarith [sq3_lt]) (by linarith [Real.sqrt_nonneg 3])
  small := mkCell 4 2 (2 * √3) (-2) 1 (-√3) ((21 + 24 * √3) / 13) ((-12 + 3 * √3) / 13)
    (by norm_num) (by norm_num) (by linear_combination 4 * sq3) (by linear_combination sq3)
    (by linear_combination 1 / 13 * sq3) (by linear_combination 64 / 13 * sq3)
    (by nlinarith [sq3, Real.sqrt_nonneg 3]) (by nlinarith [sq3, Real.sqrt_nonneg 3])
  third := mkCell 2 1 1 (-√3) 0 (-1) ((15 + 6 * √3) / 13) ((-3 - 9 * √3) / 13)
    (by norm_num) (by norm_num) (by linear_combination sq3) (by norm_num)
    (by linear_combination 4 / 13 * sq3) (by linear_combination 9 / 13 * sq3)
    (by norm_num) (by nlinarith [sq3, Real.sqrt_nonneg 3])
  shared := rfl
  shared' := rfl
  pinned := by apply Complex.ext <;> norm_num [mkCell, Complex.div_re, Complex.div_im] <;> ring
  pinned' := by apply Complex.ext <;> norm_num [mkCell, Complex.div_re, Complex.div_im] <;> ring

/-- `smallTurns` meets the bound in `TrisectorTrisects`, so its inner bars do trisect the angle. -/
example : |(smallTurns.large.B / smallTurns.large.A).arg| < Real.pi / 3 := by
  have hz : smallTurns.large.B / smallTurns.large.A = ⟨√3 / 4, -(1 / 4)⟩ := by
    apply Complex.ext <;> norm_num [smallTurns, mkCell, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]; ring
  have hn : ‖(⟨√3 / 4, -(1 / 4)⟩ : ℂ)‖ = 1 / 2 :=
    norm_mk (by norm_num) (by linear_combination 1 / 16 * sq3)
  have hpi := Real.pi_pos
  rw [hz, Complex.arg_of_re_nonneg (by positivity), hn]
  norm_num [Real.arcsin_neg]
  rw [abs_of_nonneg (Real.arcsin_nonneg.mpr (by norm_num)),
    Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩, Real.sin_pi_div_three]
  nlinarith [sq3, Real.sqrt_nonneg 3]

/-- The outer bars alone do not settle where the inner bars are: `rightTurns` and `smallTurns`
have the same bar lengths and the same outer bars, but different inner bars. -/
example : rightTurns.large.A = smallTurns.large.A ∧ rightTurns.third.B = smallTurns.third.B ∧
    rightTurns.large.B ≠ smallTurns.large.B := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have := congrArg Complex.im h
  norm_num [rightTurns, smallTurns, mkCell] at this

/-- Without the bound in `TrisectorTrisects`: in `rightTurns` the three equal turns add up to more
than half a revolution, so the inner bars do not trisect the smaller angle between the outer ones.
That angle is still trisected by the same bars in the position `smallTurns`. -/
example : (rightTurns.large.B / rightTurns.large.A).arg ≠
    (rightTurns.third.B / rightTurns.large.A).arg / 3 := by
  have h1 : rightTurns.large.B / rightTurns.large.A = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> norm_num [rightTurns, mkCell, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  have h3 : rightTurns.third.B / rightTurns.large.A = ((1 / 8 : ℝ) : ℂ) * -Complex.I := by
    apply Complex.ext <;> norm_num [rightTurns, mkCell, Complex.div_re, Complex.div_im,
      Complex.normSq_apply]
  rw [h1, h3, Complex.arg_ofReal_mul (by norm_num), Complex.arg_ofReal_mul (by norm_num),
    Complex.arg_I, Complex.arg_neg_I]
  have := Real.pi_pos
  intro h
  linarith

end Kempe1877.Examples

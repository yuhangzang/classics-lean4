import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Statements for Kempe, *How to Draw a Straight Line* (1877)

This file holds every definition and claim that needs to be compared with the book. It contains
no proofs. `Main.lean` proves each claim, `Examples.lean` shows that the hypotheses can be met and
that the extra ones are needed, and `README.md` sets the claims beside Kempe's words.
Each claim starts with the number of its row there.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace Kempe1877

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ## Peaucellier's cell (figs. 5–7 and 9) -/

/-- Two bars of length `L` from `O` to `A` and `B`, and a rhombus `ACBP` of side `r`.
The last two fields exclude a rhombus folded flat onto one of its diagonals. -/
structure PeaucellierCell (L r : ℝ) where
  O : Plane
  A : Plane
  B : Plane
  C : Plane
  P : Plane
  dist_OA : dist O A = L
  dist_OB : dist O B = L
  dist_AC : dist A C = r
  dist_BC : dist B C = r
  dist_AP : dist A P = r
  dist_BP : dist B P = r
  ne_AB : A ≠ B
  ne_CP : C ≠ P

/-- K1. `O`, `C` and `P` lie on one straight line. -/
def PeaucellierCollinear : Prop :=
  ∀ {L r : ℝ} (cell : PeaucellierCell L r), Collinear ℝ {cell.O, cell.C, cell.P}

/-- K2. `OC · OP = OA² - AP²`. The inner product carries a sign: it is negative when `O` lies between
`C` and `P`, as in the compact cell of fig. 9. -/
def PeaucellierProduct : Prop :=
  ∀ {L r : ℝ} (cell : PeaucellierCell L r),
    ⟪cell.C - cell.O, cell.P - cell.O⟫ = L ^ 2 - r ^ 2 ∧
    dist cell.O cell.C * dist cell.O cell.P = |L ^ 2 - r ^ 2|

/-- K3. If the extra bar `QC` is as long as `OQ`, then `P` stays on a fixed line perpendicular
to `OQ`. -/
def PeaucellierStraightLine : Prop :=
  ∀ {L r : ℝ} (cell : PeaucellierCell L r) {Q : Plane},
    cell.C ≠ cell.O → dist Q cell.C = dist Q cell.O →
    ⟪cell.P - cell.O, Q - cell.O⟫ = (L ^ 2 - r ^ 2) / 2

/-! ## Hart's contra-parallelogram (fig. 12)

Kempe's pivots `a, b, c, d` are `A, B, C, D` here. -/

/-- Four bars with `AB = CD = a` and `AD = CB = b`. These lengths also fit an ordinary
parallelogram, which `not_parallelogram` excludes. -/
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

/-! The four points that divide the bars in the same proportion `t : 1 - t`.
`C'` is Kempe's `C`. -/

def O (t : ℝ) : Plane := (1 - t) • ap.A + t • ap.B
def P (t : ℝ) : Plane := (1 - t) • ap.A + t • ap.D
def C' (t : ℝ) : Plane := (1 - t) • ap.C + t • ap.B
def O' (t : ℝ) : Plane := (1 - t) • ap.C + t • ap.D

end Antiparallelogram

/-- K4. `O`, `C`, `P` and `O'` lie on one straight line. -/
def HartCollinear : Prop :=
  ∀ {a b : ℝ} (ap : Antiparallelogram a b) (t : ℝ),
    Collinear ℝ {ap.O t, ap.C' t, ap.P t, ap.O' t}

/-- K5. All four products named by Kempe are constant, and they are equal. -/
def HartProducts : Prop :=
  ∀ {a b : ℝ} (ap : Antiparallelogram a b) (t : ℝ),
    dist (ap.O t) (ap.C' t) * dist (ap.O t) (ap.P t) = |t * (1 - t) * (b ^ 2 - a ^ 2)| ∧
    dist (ap.O' t) (ap.P t) * dist (ap.O' t) (ap.C' t) = |t * (1 - t) * (b ^ 2 - a ^ 2)| ∧
    dist (ap.O t) (ap.C' t) * dist (ap.C' t) (ap.O' t) = |t * (1 - t) * (b ^ 2 - a ^ 2)| ∧
    dist (ap.O t) (ap.P t) * dist (ap.P t) (ap.O' t) = |t * (1 - t) * (b ^ 2 - a ^ 2)|

/-- K6. With the extra bar `QC` as long as `OQ`, Hart's cell also draws a line perpendicular
to `OQ`. -/
def HartStraightLine : Prop :=
  ∀ {a b : ℝ} (ap : Antiparallelogram a b) {t : ℝ} {Q : Plane},
    ap.C' t ≠ ap.O t → dist Q (ap.C' t) = dist Q (ap.O t) →
    ⟪ap.P t - ap.O t, Q - ap.O t⟫ = t * (1 - t) * (b ^ 2 - a ^ 2) / 2

/-! ## Kempe's reversor and trisector (figs. 30–32)

The common pivot is the origin of the complex plane. -/

/-- A contra-parallelogram with pivots `0, A, E, B`, where `OA = EB = a` and `OB = EA = b`. -/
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

/-- The six-bar linkage. The smaller cell shares the bar `OB` with the larger one, and its pivot
`E` is fixed to the larger cell's bar `BE`. `similar` makes the two cells similar. Kempe's own
sizes are `a : b : c = 4 : 2 : 1`. -/
structure Reversor (a b c : ℝ) where
  pos_a : 0 < a
  pos_b : 0 < b
  ne_ab : a ≠ b
  similar : a * c = b ^ 2
  large : ComplexAntiparallelogram a b
  small : ComplexAntiparallelogram b c
  shared : small.A = large.B
  pinned : small.E = large.B + ((b ^ 2 / a ^ 2 : ℝ) : ℂ) * (large.E - large.B)

/-- The eight-bar linkage: a third, still smaller cell is fitted to the second in the same way.
The four pointed bars run from the origin to `large.A`, `large.B`, `small.B` and `third.B`. -/
structure Trisector (a b c d : ℝ) extends Reversor a b c where
  similar' : b * d = c ^ 2
  third : ComplexAntiparallelogram c d
  shared' : third.A = small.B
  pinned' : third.E = small.B + ((c ^ 2 / b ^ 2 : ℝ) : ℂ) * (small.E - small.B)

/-- K7. The outer bars make equal and opposite turns with the middle bar. -/
def ReversorEqualTurns : Prop :=
  ∀ {a b c : ℝ} (k : Reversor a b c),
    (k.small.B / k.large.B).arg = (k.large.B / k.large.A).arg

/-- K8. Adjacent pointed bars make equal turns. -/
def TrisectorEqualTurns : Prop :=
  ∀ {a b c d : ℝ} (k : Trisector a b c d),
    (k.small.B / k.large.B).arg = (k.large.B / k.large.A).arg ∧
    (k.third.B / k.small.B).arg = (k.large.B / k.large.A).arg

/-- K9. The inner bars trisect the angle between the outer bars, as long as each of the three equal
turns is less than `π / 3`. -/
def TrisectorTrisects : Prop :=
  ∀ {a b c d : ℝ} (k : Trisector a b c d),
    |(k.large.B / k.large.A).arg| < Real.pi / 3 →
    (k.large.B / k.large.A).arg = (k.third.B / k.large.A).arg / 3 ∧
    (k.small.B / k.large.A).arg = 2 * (k.third.B / k.large.A).arg / 3

end Kempe1877

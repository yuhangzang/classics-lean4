import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Statements for the Kruppa (1913) – Demazure (1988) Bridge

This file holds every algebraic definition and top-level claim comparing Erwin Kruppa's 1913
epipolar sextics with Michel Demazure's 1988 cubic essential-matrix equations, including the
denominator-free `2 × 2` Gram-matrix factorization over arbitrary commutative rings, verified
counterexamples when non-degeneracy or characteristic hypotheses are dropped, and root-count
certificates. It contains no proofs.
-/

noncomputable section

open Matrix Polynomial

namespace KruppaDemazure

/-- Homogeneous 3-tuples representing image rays, triangle coordinates, or reciprocal coordinates. -/
abbrev Vec3 (R : Type*) := Fin 3 → R

/-! ## Kruppa's conic minors, reciprocal substitution, and sextics (1913, Eqs. 1–9) -/

/-- The six `2 × 2` minors of the absolute-conic matrix in triangle coordinates (before Eq. 1). -/
structure ConicMinors (R : Type*) where
  d12 : R
  d13 : R
  d23 : R
  d1 : R
  d2 : R
  d3 : R

/-- Extracts Kruppa's six minors `δ₁₂, δ₁₃, δ₂₃, δ₁, δ₂, δ₃` from a `3 × 3` Gram matrix `S`. -/
def minorsOfSymmetric {R : Type*} [CommRing R] (S : Matrix (Fin 3) (Fin 3) R) : ConicMinors R where
  d12 := S 0 0 * S 1 1 - S 0 1 ^ 2
  d13 := S 0 0 * S 2 2 - S 0 2 ^ 2
  d23 := S 1 1 * S 2 2 - S 1 2 ^ 2
  d1 := S 0 0 * S 2 1 - S 2 0 * S 0 1
  d2 := S 1 1 * S 0 2 - S 0 1 * S 1 2
  d3 := S 2 2 * S 1 0 - S 1 2 * S 2 0

/-- Kruppa's `A₁₁`, `A₁₂`, `A₂₂` (Eq. 1): coefficients of the tangent pair from epipole `x`. -/
def tangentA11 {R : Type*} [CommRing R] (k : ConicMinors R) (x : Vec3 R) : R :=
  k.d12 * x 1 ^ 2 + k.d13 * x 2 ^ 2 + 2 * k.d1 * x 1 * x 2

def tangentA12 {R : Type*} [CommRing R] (k : ConicMinors R) (x : Vec3 R) : R :=
  k.d3 * x 2 ^ 2 - k.d12 * x 0 * x 1 - k.d1 * x 0 * x 2 - k.d2 * x 1 * x 2

def tangentA22 {R : Type*} [CommRing R] (k : ConicMinors R) (x : Vec3 R) : R :=
  k.d12 * x 0 ^ 2 + k.d23 * x 2 ^ 2 + 2 * k.d2 * x 0 * x 2

/-- Kruppa's Eqs. (4), (4a), and (4b), cross-multiplied to clear denominators. -/
def eq4 {R : Type*} [CommRing R] (d dp x xp : Vec3 R) : R :=
  (d 2 * x 0 - d 0 * x 2) * x 1 * (dp 2 * xp 1 - dp 1 * xp 2) * xp 0 -
    (dp 2 * xp 0 - dp 0 * xp 2) * xp 1 * (d 2 * x 1 - d 1 * x 2) * x 0

def eq4a {R : Type*} [CommRing R] (k kp : ConicMinors R) (x xp : Vec3 R) : R :=
  tangentA11 k x * x 0 * tangentA12 kp xp * xp 1 -
    tangentA11 kp xp * xp 0 * tangentA12 k x * x 1

def eq4b {R : Type*} [CommRing R] (k kp : ConicMinors R) (x xp : Vec3 R) : R :=
  tangentA22 k x * x 1 * tangentA12 kp xp * xp 0 -
    tangentA22 kp xp * xp 1 * tangentA12 k x * x 0

/-- Kruppa's reciprocal coordinate substitution `Φ(u) = (u₂u₃, u₃u₁, u₁u₂)` (Eq. 5). -/
def phi {R : Type*} [CommRing R] (u : Vec3 R) : Vec3 R :=
  ![u 1 * u 2, u 2 * u 0, u 0 * u 1]

/-- The three quadratic forms `M, N, C` of Eq. (9) and the `u₃`-free corner combination `Q`. -/
def conicM {R : Type*} [CommRing R] (k : ConicMinors R) (u : Vec3 R) : R :=
  k.d12 * u 2 ^ 2 + k.d13 * u 1 ^ 2 + 2 * k.d1 * u 1 * u 2

def conicN {R : Type*} [CommRing R] (k : ConicMinors R) (u : Vec3 R) : R :=
  k.d12 * u 2 ^ 2 + k.d23 * u 0 ^ 2 + 2 * k.d2 * u 0 * u 2

def conicC {R : Type*} [CommRing R] (k : ConicMinors R) (u : Vec3 R) : R :=
  k.d12 * u 2 ^ 2 + k.d1 * u 1 * u 2 + k.d2 * u 0 * u 2 - k.d3 * u 0 * u 1

def cornerQ {R : Type*} [CommRing R] (k : ConicMinors R) (u : Vec3 R) : R :=
  k.d23 * u 0 ^ 2 + 2 * k.d3 * u 0 * u 1 + k.d13 * u 1 ^ 2

/-- Kruppa's reduced cross-ratio equation (6), sextic forms `A` (6a) and `B` (6b), and third minor `T`. -/
def eq6 {R : Type*} [CommRing R] (d dp u up : Vec3 R) : R :=
  (d 0 * u 0 - d 2 * u 2) * (dp 1 * up 1 - dp 2 * up 2) -
    (dp 0 * up 0 - dp 2 * up 2) * (d 1 * u 1 - d 2 * u 2)

def sexticA {R : Type*} [CommRing R] (k kp : ConicMinors R) (u up : Vec3 R) : R :=
  conicM k u * conicC kp up - conicM kp up * conicC k u

def sexticB {R : Type*} [CommRing R] (k kp : ConicMinors R) (u up : Vec3 R) : R :=
  conicN k u * conicC kp up - conicN kp up * conicC k u

def minorT {R : Type*} [CommRing R] (k kp : ConicMinors R) (u up : Vec3 R) : R :=
  conicM k u * conicN kp up - conicN k u * conicM kp up

/-! ## Quadratic transformation `Σ` and its three base points (Eq. 7) -/

/-- Three-dimensional cross product on `Vec3 R`. -/
def cross3 {R : Type*} [CommRing R] (a b : Vec3 R) : Vec3 R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Kruppa's bracket `[du]` from the footnote to Eq. (7). -/
def bracket {R : Type*} [CommRing R] (d u : Vec3 R) : Vec3 R :=
  ![d 1 * u 1 - d 2 * u 2, d 2 * u 2 - d 0 * u 0, d 0 * u 0 - d 1 * u 1]

/-- Kruppa's quadratic map `Σ` solving the two equations (6) for `u'` (Eq. 7). -/
def sigma {R : Type*} [CommRing R] (d e dp ep u : Vec3 R) : Vec3 R :=
  let du := bracket d u
  let eu := bracket e u
  ![dp 1 * ep 2 * du 1 * eu 2 - dp 2 * ep 1 * du 2 * eu 1,
    dp 2 * ep 0 * du 2 * eu 0 - dp 0 * ep 2 * du 0 * eu 2,
    dp 0 * ep 1 * du 0 * eu 1 - dp 1 * ep 0 * du 1 * eu 0]

/-- Linear matrix `X` with `eq6 d dp u up = -((X u) ⬝ᵥ up)` and `Σ(u) = (X u) × (Y u)`. -/
def sigmaFactor {R : Type*} [CommRing R] (d dp : Vec3 R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, dp 0 * d 1, -dp 0 * d 2;
    -dp 1 * d 0, 0, dp 1 * d 2;
    dp 2 * d 0, -dp 2 * d 1, 0]

/-- Coefficients `g, h` in `det(s X + t Y) = s t (g s + h t)` defining Sturm's third base point `p̄`. -/
def pencilCoeffG {R : Type*} [CommRing R] (d e dp ep : Vec3 R) : R :=
  let X := sigmaFactor d dp
  let Y := sigmaFactor e ep
  (Matrix.of ![Y 0, X 1, X 2]).det + (Matrix.of ![X 0, Y 1, X 2]).det +
    (Matrix.of ![X 0, X 1, Y 2]).det

def pencilCoeffH {R : Type*} [CommRing R] (d e dp ep : Vec3 R) : R :=
  let X := sigmaFactor d dp
  let Y := sigmaFactor e ep
  (Matrix.of ![X 0, Y 1, Y 2]).det + (Matrix.of ![Y 0, X 1, Y 2]).det +
    (Matrix.of ![Y 0, Y 1, X 2]).det

def singularPencilMember {R : Type*} [CommRing R] (d e dp ep : Vec3 R) : Matrix (Fin 3) (Fin 3) R :=
  pencilCoeffH d e dp ep • sigmaFactor d dp - pencilCoeffG d e dp ep • sigmaFactor e ep

def thirdBasePoint {R : Type*} [CommRing R] (d e dp ep : Vec3 R) : Vec3 R :=
  let M := singularPencilMember d e dp ep
  cross3 (M 0) (M 1)

/-! ## Denominator-free `2 × 2` Gram matrix and Demazure cubic bridge -/

/-- Difference matrix `W` whose columns `(1, 0, -1)ᵀ` and `(0, 1, -1)ᵀ` build the two epipolar lines. -/
def epipolarW (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 2) R :=
  !![1, 0; 0, 1; -1, -1]

/-- Standard `2 × 2` skew-symmetric matrix `J`. -/
def symplecticJ (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, -1; 1, 0]

/-- Adjugate epipolar-line frame `L̂ = adj(H)ᵀ diag(u) W`, requiring no matrix inversion. -/
def adjugateLineMatrix {R : Type*} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R) (u : Vec3 R) :
    Matrix (Fin 3) (Fin 2) R :=
  H.adjugateᵀ * Matrix.diagonal u * epipolarW R

/-- Denominator-free rank-at-most-2 matrix `Ê = L̂' J L̂ᵀ`. -/
def adjugateEssential {R : Type*} [CommRing R] (H H' : Matrix (Fin 3) (Fin 3) R) (u u' : Vec3 R) :
    Matrix (Fin 3) (Fin 3) R :=
  adjugateLineMatrix H' u' * symplecticJ R * (adjugateLineMatrix H u)ᵀ

/-- Demazure's `3 × 3` cubic essential-matrix polynomial `2 E Eᵀ E - tr(E Eᵀ) E` (1988). -/
def demazureCubic {R : Type*} [CommRing R] (E : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  (2 : R) • (E * Eᵀ * E) - (E * Eᵀ).trace • E

/-- The `2 × 2` defect matrix embedding Kruppa's sextics `A, B` and minor `T` into `demazureCubic`. -/
def kruppaDefect {R : Type*} [CommRing R] (k kp : ConicMinors R) (u u' : Vec3 R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![minorT k kp u u', 2 * sexticA k kp u u';
    2 * sexticB k kp u u', -minorT k kp u u']

/-! ## Calibrated five-point scenes, witnesses, and Faugeras–Maybank (1990) decic -/

/-- Five calibrated image-ray correspondences `(Xᵢ, X'ᵢ)` in two views. -/
structure StereoScene (R : Type*) where
  rays1 : Fin 5 → Vec3 R
  rays2 : Fin 5 → Vec3 R

/-- Matrix whose columns are the first three rays of view 1 (coordinate triangle `abc`). -/
def sceneFrame1 {R : Type*} [CommRing R] (s : StereoScene R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of (fun i j => s.rays1 (Fin.castAdd 2 j) i)

/-- Matrix whose columns are the first three rays of view 2 (coordinate triangle `a'b'c'`). -/
def sceneFrame2 {R : Type*} [CommRing R] (s : StereoScene R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of (fun i j => s.rays2 (Fin.castAdd 2 j) i)

/-- Denominator-free triangle coordinates `adj(H₁) Xᵢ` and `adj(H₂) X'ᵢ`. -/
def sceneCoord1 {R : Type*} [CommRing R] (s : StereoScene R) (m : Fin 5) : Vec3 R :=
  (sceneFrame1 s).adjugate.mulVec (s.rays1 m)

def sceneCoord2 {R : Type*} [CommRing R] (s : StereoScene R) (m : Fin 5) : Vec3 R :=
  (sceneFrame2 s).adjugate.mulVec (s.rays2 m)

/-- A nonzero `3 × 3` matrix satisfying all five epipolar matches, `det E = 0`, and Demazure's cubics. -/
def IsEssentialSolution {R : Type*} [CommRing R] (s : StereoScene R)
    (E : Matrix (Fin 3) (Fin 3) R) : Prop :=
  E ≠ 0 ∧
  (∀ m : Fin 5, (s.rays2 m) ⬝ᵥ E.mulVec (s.rays1 m) = 0) ∧
  E.det = 0 ∧
  demazureCubic E = 0

/-- Projective equality over `K` up to a nonzero scalar factor. -/
def ProjectivelyEquivalent (K : Type*) [Field K] {α : Type*} [SMul K α] (a b : α) : Prop :=
  ∃ c : K, c ≠ 0 ∧ a = c • b

/-- Integer stereo witness for second-order contact at `c = (0 : 0 : 1)`. -/
def tangencyWitnessH1 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R := 1

def tangencyWitnessH2 (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, -1; -1, 1, 1; 0, 0, 1]

def tangencyWitnessD (R : Type*) [CommRing R] : Vec3 R := ![1, 1, 1]

def tangencyWitnessE (R : Type*) [CommRing R] : Vec3 R := ![1, 2, 3]

/-- Calibrated integer-ray five-point stereo scene (`R = cayley(1, 0, 0)`, `t = (1, -1, 2)`). -/
def witnessScene (R : Type*) [CommRing R] : StereoScene R where
  rays1 := ![![1, 0, 2], ![0, 1, 3], ![-1, 1, 4], ![1, -1, 5], ![2, 1, 3]]
  rays2 := ![![2, -3, 2], ![1, -4, 3], ![0, -5, 3], ![2, -6, 1], ![3, -4, 3]]

/-- Faugeras & Maybank (1990, Table 1, pp. 20–21) primitive decic polynomial with positive lead. -/
def fm1990Decic : ℝ[X] :=
  C 14498440799382031552996164385823829445312901164585110982089724065259581626379 +
  C (-184691377803329029347748808309849217411128727619802792461137606190158844207633) * X +
  C (-1684333277242284457324151473311925152563541433777632963271483194648714284047009) * X ^ 2 +
  C 24427098149339043141459891722203904911600557159986882512793434428682338733253738 * X ^ 3 +
  C (-63397105152646554594325265942738311478943744974390668059471392570469189409708382) * X ^ 4 +
  C 66151900614213127592772967699668516337828354201756170648550776930882551225154496 * X ^ 5 +
  C (-29828529069911862072961630690477591478744475395915921663681143920847921768444928) * X ^ 6 +
  C 3904560778519106865353130510371494328962126741245973466076501192834224843200512 * X ^ 7 +
  C 808621896460637264694457561633024483115106410882501572723905296052700194564096 * X ^ 8 +
  C (-229346556720403191339947215738208465290131961576188304798361255541787487305728) * X ^ 9 +
  C 13141657256468899620669682070871427278101139616988962559826955187185776721920 * X ^ 10

/-! ## Top-level formalized claims -/

/-- Claim 1: Under `x = Φ(u)` and `x' = Φ(u')`, Kruppa's cross-multiplied Eqs. (4), (4a), (4b)
factor out coordinate products over any commutative ring, and are equivalent to reduced Eq. (6)
and `A = B = 0` over any integral domain whenever `u₁u₂u₃ ≠ 0` and `u'₁u'₂u'₃ ≠ 0`. -/
def ReciprocalReductionEquiv : Prop :=
  (∀ {R : Type} [CommRing R] (k kp : ConicMinors R) (d dp u up : Vec3 R),
    phi (phi u) = (u 0 * u 1 * u 2) • u ∧
    eq4 d dp (phi u) (phi up) = (u 0 * u 1 * u 2) * (up 0 * up 1 * up 2) * eq6 d dp u up ∧
    eq4a k kp (phi u) (phi up) =
      -(u 0 ^ 2 * u 1 * u 2 * up 0 ^ 2 * up 1 * up 2) * sexticA k kp u up ∧
    eq4b k kp (phi u) (phi up) =
      -(u 0 * u 1 ^ 2 * u 2 * up 0 * up 1 ^ 2 * up 2) * sexticB k kp u up) ∧
  (∀ {K : Type} [CommRing K] [IsDomain K] (k kp : ConicMinors K) (d dp u up : Vec3 K),
    u 0 * u 1 * u 2 ≠ 0 → up 0 * up 1 * up 2 ≠ 0 →
    ((eq4 d dp (phi u) (phi up) = 0 ∧
      eq4a k kp (phi u) (phi up) = 0 ∧
      eq4b k kp (phi u) (phi up) = 0) ↔
     (eq6 d dp u up = 0 ∧ sexticA k kp u up = 0 ∧ sexticB k kp u up = 0)))

/-- Claim 2: `Σ(u) = (X u) × (Y u)` always solves both equations (6), uniquely fixes the projective
class of `u'` whenever `Σ(u) ≠ 0`, and vanishes identically at `Φ(d)`, `Φ(e)`, and `p̄`. -/
def QuadraticMapCharacterization : Prop :=
  (∀ {R : Type} [CommRing R] (d e dp ep u : Vec3 R) (s t : R),
    sigma d e dp ep u = cross3 ((sigmaFactor d dp).mulVec u) ((sigmaFactor e ep).mulVec u) ∧
    eq6 d dp u (sigma d e dp ep u) = 0 ∧
    eq6 e ep u (sigma d e dp ep u) = 0 ∧
    (s • sigmaFactor d dp + t • sigmaFactor e ep).det =
      s * t * (pencilCoeffG d e dp ep * s + pencilCoeffH d e dp ep * t) ∧
    sigma d e dp ep (phi d) = 0 ∧
    sigma d e dp ep (phi e) = 0 ∧
    sigma d e dp ep (thirdBasePoint d e dp ep) = 0) ∧
  (∀ {K : Type} [Field K] (d e dp ep u up : Vec3 K),
    sigma d e dp ep u ≠ 0 → eq6 d dp u up = 0 → eq6 e ep u up = 0 →
    ∃ c : K, up = c • sigma d e dp ep u)

/-- Claim 3: `M + N - 2C = Q` eliminates `u₃`, yielding `A + B = Q C' - Q' C` without expansion. -/
def CornerCSumIdentity : Prop :=
  ∀ {R : Type} [CommRing R] (k kp : ConicMinors R) (u up : Vec3 R),
    conicM k u + conicN k u - 2 * conicC k u = cornerQ k u ∧
    sexticA k kp u up + sexticB k kp u up =
      cornerQ k u * conicC kp up - cornerQ kp up * conicC k u

/-- Claim 4: At `c = (0 : 0 : 1)`, `Σ(c)` lies along `c'`, both sextics vanish, and along every ray
`(t vx, t vy, 1)` the sum `A + B` vanishes to at least second order (`∇A(c) + ∇B(c) = 0`). -/
def UniversalTangencyAtC : Prop :=
  ∀ {R : Type} [CommRing R] (k kp : ConicMinors R) (d e dp ep : Vec3 R) (vx vy : R),
    sigma d e dp ep ![0, 0, 1] 0 = 0 ∧
    sigma d e dp ep ![0, 0, 1] 1 = 0 ∧
    sexticA k kp ![0, 0, 1] (sigma d e dp ep ![0, 0, 1]) = 0 ∧
    sexticB k kp ![0, 0, 1] (sigma d e dp ep ![0, 0, 1]) = 0 ∧
    ∃ rem : R → R, ∀ t : R,
      sexticA k kp ![t * vx, t * vy, 1] (sigma d e dp ep ![t * vx, t * vy, 1]) +
        sexticB k kp ![t * vx, t * vy, 1] (sigma d e dp ep ![t * vx, t * vy, 1]) =
      t ^ 2 * rem t

/-- Claim 5: On the integer witness at `c = (0 : 0 : 1)`, `Σ(c) = (0, 0, -3) ≠ 0`, `A` and `B`
have nonzero opposite first-order terms `∓9 x`, `B` vanishes identically on the tangent branch
`(0, t, 1)`, and `A` restricts to `-9 t² + 24 t³ - 16 t⁴` (or `-t²` after normalizing `u'₃ = 1`). -/
def SimpleTangencyWitnessAtC : Prop :=
  let H1 := tangencyWitnessH1 ℤ
  let H2 := tangencyWitnessH2 ℤ
  let d := tangencyWitnessD ℤ
  let e := tangencyWitnessE ℤ
  let k := minorsOfSymmetric (H1ᵀ * H1)
  let kp := minorsOfSymmetric (H2ᵀ * H2)
  sigma d e d e ![0, 0, 1] = ![0, 0, -3] ∧
  (∀ x : ℤ,
    sexticA k kp ![x, 0, 1] (sigma d e d e ![x, 0, 1]) = -9 * x - 6 * x ^ 2 - x ^ 3 ∧
    sexticB k kp ![x, 0, 1] (sigma d e d e ![x, 0, 1]) =
      9 * x - 3 * x ^ 2 - 14 * x ^ 3 - 7 * x ^ 4 - x ^ 5) ∧
  (∀ t : ℤ,
    sexticB k kp ![0, t, 1] (sigma d e d e ![0, t, 1]) = 0 ∧
    sexticA k kp ![0, t, 1] (sigma d e d e ![0, t, 1]) = -9 * t ^ 2 + 24 * t ^ 3 - 16 * t ^ 4 ∧
    sexticA k kp ![0, t, 1] ![0, t, 1] = -t ^ 2)

/-- Claim 6: Over any commutative ring and for any `3 × 3` matrix `H`, the adjugate line frame
`L̂ = adj(H)ᵀ diag(u) W` satisfies `L̂ᵀ L̂ = [[N, C], [C, M]]` and `‖p̂ - q̂‖² = Q` with no division. -/
def AdjugateConicsGram : Prop :=
  ∀ {R : Type} [CommRing R] (H : Matrix (Fin 3) (Fin 3) R) (u : Vec3 R),
    let k := minorsOfSymmetric (Hᵀ * H)
    let L := adjugateLineMatrix H u
    Lᵀ * L = !![conicN k u, conicC k u; conicC k u, conicM k u] ∧
    (fun i => L i 0 - L i 1) ⬝ᵥ (fun i => L i 0 - L i 1) = cornerQ k u

/-- Claim 7: `Ê = L̂' J L̂ᵀ` satisfies the first three epipolar matches unconditionally, maps any
pair `(H d, H' d')` to `(det H)(det H') eq6(d, d', u, u')`, and has null vectors `H Φ(u)`, `H' Φ(u')`. -/
def EpipolarMatchingBridge : Prop :=
  ∀ {R : Type} [CommRing R] (H H' : Matrix (Fin 3) (Fin 3) R) (u u' : Vec3 R),
    let E := adjugateEssential H H' u u'
    (∀ i : Fin 3, (H'.mulVec (Pi.single i 1)) ⬝ᵥ E.mulVec (H.mulVec (Pi.single i 1)) = 0) ∧
    (∀ d d' : Vec3 R, (H'.mulVec d') ⬝ᵥ E.mulVec (H.mulVec d) = H.det * H'.det * eq6 d d' u u') ∧
    E.mulVec (H.mulVec (phi u)) = 0 ∧
    (Eᵀ).mulVec (H'.mulVec (phi u')) = 0 ∧
    E.det = 0

/-- Claim 8: Over any commutative ring, `2 Ê Êᵀ Ê - tr(Ê Êᵀ) Ê = L̂' [[T, 2A], [2B, -T]] J L̂ᵀ`;
over any field of characteristic `≠ 2` with invertible frames and nonzero `u, u'` coordinates,
Demazure's cubics vanish iff `A = B = T = 0` (and iff `A = B = 0` when `C ≠ 0` or `C' ≠ 0`). -/
def DemazureCubicBridge : Prop :=
  (∀ {R : Type} [CommRing R] (H H' : Matrix (Fin 3) (Fin 3) R) (u u' : Vec3 R),
    let k := minorsOfSymmetric (Hᵀ * H)
    let kp := minorsOfSymmetric (H'ᵀ * H')
    demazureCubic (adjugateEssential H H' u u') =
      adjugateLineMatrix H' u' * kruppaDefect k kp u u' * symplecticJ R *
        (adjugateLineMatrix H u)ᵀ) ∧
  (∀ {K : Type} [Field K] (H H' : Matrix (Fin 3) (Fin 3) K) (u u' : Vec3 K),
    (2 : K) ≠ 0 → H.det ≠ 0 → H'.det ≠ 0 →
    u 0 * u 1 * u 2 ≠ 0 → u' 0 * u' 1 * u' 2 ≠ 0 →
    let k := minorsOfSymmetric (Hᵀ * H)
    let kp := minorsOfSymmetric (H'ᵀ * H')
    let E := adjugateEssential H H' u u'
    (demazureCubic E = 0 ↔
      sexticA k kp u u' = 0 ∧ sexticB k kp u u' = 0 ∧ minorT k kp u u' = 0) ∧
    ((conicC k u ≠ 0 ∨ conicC kp u' ≠ 0) →
      (demazureCubic E = 0 ↔ sexticA k kp u u' = 0 ∧ sexticB k kp u u' = 0)))

/-- Claim 9: Over any field of characteristic `≠ 2`, every nonzero `3 × 3` matrix solving the five
point matches and Demazure's cubics with off-side epipoles `H Φ(u)` and `H' Φ(u')` is a nonzero
scalar multiple of `Ê(u, u')`, and `(u, u')` solves Eq. (6) and `A = B = T = 0`. -/
def EssentialMatrixConverse : Prop :=
  ∀ {K : Type} [Field K] (H H' : Matrix (Fin 3) (Fin 3) K) (d e d' e' u u' : Vec3 K)
    (E0 : Matrix (Fin 3) (Fin 3) K),
    (2 : K) ≠ 0 → H.det ≠ 0 → H'.det ≠ 0 →
    u 0 * u 1 * u 2 ≠ 0 → u' 0 * u' 1 * u' 2 ≠ 0 →
    E0 ≠ 0 →
    (∀ i : Fin 3, (H'.mulVec (Pi.single i 1)) ⬝ᵥ E0.mulVec (H.mulVec (Pi.single i 1)) = 0) →
    (H'.mulVec d') ⬝ᵥ E0.mulVec (H.mulVec d) = 0 →
    (H'.mulVec e') ⬝ᵥ E0.mulVec (H.mulVec e) = 0 →
    E0.mulVec (H.mulVec (phi u)) = 0 →
    (E0ᵀ).mulVec (H'.mulVec (phi u')) = 0 →
    demazureCubic E0 = 0 →
    let k := minorsOfSymmetric (Hᵀ * H)
    let kp := minorsOfSymmetric (H'ᵀ * H')
    ProjectivelyEquivalent K E0 (adjugateEssential H H' u u') ∧
    eq6 d d' u u' = 0 ∧ eq6 e e' u u' = 0 ∧
    sexticA k kp u u' = 0 ∧ sexticB k kp u u' = 0 ∧ minorT k kp u u' = 0

/-- Claim 10: Verified counterexamples when dropping each of four key hypotheses:
(1) a zero coordinate in Eq. (4) → Eq. (6); (2) `Σ(u) ≠ 0` uniqueness at a base point;
(3) `C ≠ 0 ∨ C' ≠ 0` when `C = C' = 0` and `T ≠ 0`; (4) `char K ≠ 2` over `𝔽₂`. -/
def BridgeCounterexamples : Prop :=
  (∃ d u up : Vec3 ℚ, eq4 d d (phi u) (phi up) = 0 ∧ eq6 d d u up ≠ 0) ∧
  (∃ d e dp ep u up1 up2 : Vec3 ℚ,
    sigma d e dp ep u = 0 ∧ up1 ≠ 0 ∧ up2 ≠ 0 ∧ ¬ ProjectivelyEquivalent ℚ up1 up2 ∧
    eq6 d dp u up1 = 0 ∧ eq6 e ep u up1 = 0 ∧
    eq6 d dp u up2 = 0 ∧ eq6 e ep u up2 = 0) ∧
  (∃ (H H' : Matrix (Fin 3) (Fin 3) ℚ) (u u' : Vec3 ℚ),
    H.det ≠ 0 ∧ H'.det ≠ 0 ∧ u 0 * u 1 * u 2 ≠ 0 ∧ u' 0 * u' 1 * u' 2 ≠ 0 ∧
    let k := minorsOfSymmetric (Hᵀ * H)
    let kp := minorsOfSymmetric (H'ᵀ * H')
    conicC k u = 0 ∧ conicC kp u' = 0 ∧
    sexticA k kp u u' = 0 ∧ sexticB k kp u u' = 0 ∧ minorT k kp u u' ≠ 0 ∧
    demazureCubic (adjugateEssential H H' u u') ≠ 0) ∧
  (∃ (H H' : Matrix (Fin 3) (Fin 3) (ZMod 2)) (u u' : Vec3 (ZMod 2)),
    H.det ≠ 0 ∧ H'.det ≠ 0 ∧ u 0 * u 1 * u 2 ≠ 0 ∧ u' 0 * u' 1 * u' 2 ≠ 0 ∧
    (∃ P : Matrix (Fin 2) (Fin 3) (ZMod 2),
      P * adjugateLineMatrix H u = 1 ∧ P * adjugateLineMatrix H' u' = 1) ∧
    let k := minorsOfSymmetric (Hᵀ * H)
    let kp := minorsOfSymmetric (H'ᵀ * H')
    demazureCubic (adjugateEssential H H' u u') = 0 ∧
    sexticA k kp u u' ≠ 0 ∧ sexticB k kp u u' ≠ 0)

/-- Claim 11: Faugeras & Maybank's 1990 Table 1 decic polynomial has degree 10 and 10 distinct
real roots. -/
def FM1990TenRealRoots : Prop :=
  fm1990Decic.natDegree = 10 ∧ fm1990Decic.roots.toFinset.card = 10

/-- Claim 12: On `witnessScene ℂ`, Kruppa's sextic intersections construct 10 pairwise
non-proportional valid reciprocal-epipole pairs and 10 pairwise non-proportional non-isotropic
Demazure essential matrices solving all five point matches. -/
def RationalSceneAtLeastTenSolutions : Prop :=
  let s := witnessScene ℂ
  let H1 := sceneFrame1 s
  let H2 := sceneFrame2 s
  let d1 := sceneCoord1 s 3
  let e1 := sceneCoord1 s 4
  let d2 := sceneCoord2 s 3
  let e2 := sceneCoord2 s 4
  let k := minorsOfSymmetric (H1ᵀ * H1)
  let kp := minorsOfSymmetric (H2ᵀ * H2)
  ∃ u u' : Fin 10 → Vec3 ℂ,
    (∀ m : Fin 10,
      u m 0 * u m 1 * u m 2 ≠ 0 ∧ u' m 0 * u' m 1 * u' m 2 ≠ 0 ∧
      eq6 d1 d2 (u m) (u' m) = 0 ∧ eq6 e1 e2 (u m) (u' m) = 0 ∧
      sexticA k kp (u m) (u' m) = 0 ∧ sexticB k kp (u m) (u' m) = 0 ∧
      eq4 d1 d2 (phi (u m)) (phi (u' m)) = 0 ∧ eq4 e1 e2 (phi (u m)) (phi (u' m)) = 0 ∧
      eq4a k kp (phi (u m)) (phi (u' m)) = 0 ∧ eq4b k kp (phi (u m)) (phi (u' m)) = 0 ∧
      IsEssentialSolution s (adjugateEssential H1 H2 (u m) (u' m)) ∧
      ((adjugateEssential H1 H2 (u m) (u' m)) *
        (adjugateEssential H1 H2 (u m) (u' m))ᵀ).trace ≠ 0) ∧
    (∀ i j : Fin 10, i ≠ j →
      ¬ ProjectivelyEquivalent ℂ (u i) (u j) ∧
      ¬ ProjectivelyEquivalent ℂ (adjugateEssential H1 H2 (u i) (u' i))
          (adjugateEssential H1 H2 (u j) (u' j)))

/-- Claim 13: On `witnessScene ℂ`, any pairwise projectively inequivalent family of Demazure
essential-matrix solutions has size at most 10 (hence combined with Claim 12, the scene has
finitely many projective solutions and its exact count is 10). -/
def RationalSceneAtMostTenSolutions : Prop :=
  ∀ (n : ℕ) (sols : Fin n → Matrix (Fin 3) (Fin 3) ℂ),
    (∀ i : Fin n, IsEssentialSolution (witnessScene ℂ) (sols i)) →
    (∀ i j : Fin n, i ≠ j → ¬ ProjectivelyEquivalent ℂ (sols i) (sols j)) →
    n ≤ 10

/-- Claim 14: Combining Claims 12 and 13, `witnessScene ℂ` admits 10 pairwise projectively
inequivalent Demazure essential-matrix representatives (constructed from Kruppa's sextics) such
that every essential-matrix solution on the scene is projectively equivalent to a unique
representative among the ten (`∃! i`). -/
def RationalSceneExactTenSolutions : Prop :=
  ∃ rep : Fin 10 → Matrix (Fin 3) (Fin 3) ℂ,
    (∀ i : Fin 10, IsEssentialSolution (witnessScene ℂ) (rep i)) ∧
    (∀ i j : Fin 10, i ≠ j → ¬ ProjectivelyEquivalent ℂ (rep i) (rep j)) ∧
    ∀ E : Matrix (Fin 3) (Fin 3) ℂ, IsEssentialSolution (witnessScene ℂ) E →
      ∃! i : Fin 10, ProjectivelyEquivalent ℂ E (rep i)

end KruppaDemazure

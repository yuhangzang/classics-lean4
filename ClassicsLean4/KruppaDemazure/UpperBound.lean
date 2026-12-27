import ClassicsLean4.KruppaDemazure.Statements
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper Bound of Ten Projective Essential-Matrix Solutions on `witnessScene`

Proof of `RationalSceneAtMostTenSolutions` (Claim 13): restricting `det E = 0` and the nine
Demazure cubics to the 4D linear match nullspace `E(x, y, z, d)` yields an invertible `10 × 10`
pure-cubic coefficient matrix. Its rational inverse rules out projective solutions at `d = 0` and
reduces every degree-3 monomial at `d = 1` to the 10 monomials of degree `≤ 2`, bounding the
number of pairwise non-proportional complex solutions by `10`.
-/

noncomputable section

open Matrix

namespace KruppaDemazure

/-- Parameterization of the 4D subspace of `3 × 3` matrices solving the five linear matches
of `witnessScene ℂ`, in terms of the four free entries `(x, y, z, d) = (E₁₂, E₂₀, E₂₁, E₂₂)`. -/
def witnessNullParam (x y z d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(4 / 3 : ℂ) * x + (-1 / 5 : ℂ) * y + (1 / 5 : ℂ) * z + (-1 / 5 : ℂ) * d, (53 / 8 : ℂ) * x + (13 / 16 : ℂ) * y + (-23 / 16 : ℂ) * z + (29 / 16 : ℂ) * d, (155 / 24 : ℂ) * x + (37 / 80 : ℂ) * y + (-47 / 80 : ℂ) * z + (-123 / 80 : ℂ) * d;
     (15 / 2 : ℂ) * x + (23 / 20 : ℂ) * y + (-13 / 20 : ℂ) * z + (-17 / 20 : ℂ) * d, (7 / 2 : ℂ) * x + (11 / 20 : ℂ) * y + (-1 / 20 : ℂ) * z + (31 / 20 : ℂ) * d, x;
     y, z, d]

private lemma witness_eq_nullParam (E : Matrix (Fin 3) (Fin 3) ℂ)
    (hm : ∀ m : Fin 5, ((witnessScene ℂ).rays2 m) ⬝ᵥ E.mulVec ((witnessScene ℂ).rays1 m) = 0) :
    E = witnessNullParam (E 1 2) (E 2 0) (E 2 1) (E 2 2) := by
  have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3; have hm4 := hm 4
  simp [witnessScene, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hm0 hm1 hm2 hm3 hm4
  have he00 : E 0 0 = witnessNullParam (E 1 2) (E 2 0) (E 2 1) (E 2 2) 0 0 := by
    dsimp [witnessNullParam]
    linear_combination (-1 / 2 : ℂ) * hm1 + (4 / 15 : ℂ) * hm2 + (1 / 6 : ℂ) * hm4
  have he01 : E 0 1 = witnessNullParam (E 1 2) (E 2 0) (E 2 1) (E 2 2) 0 1 := by
    dsimp [witnessNullParam]
    linear_combination (-5 / 2 : ℂ) * hm0 + (-3 / 16 : ℂ) * hm1 + (1 / 8 : ℂ) * hm2 + (7 / 16 : ℂ) * hm3 + (11 / 16 : ℂ) * hm4
  have he02 : E 0 2 = witnessNullParam (E 1 2) (E 2 0) (E 2 1) (E 2 2) 0 2 := by
    dsimp [witnessNullParam]
    linear_combination (-1 / 2 : ℂ) * hm0 + (1 / 16 : ℂ) * hm1 + (11 / 120 : ℂ) * hm2 + (3 / 16 : ℂ) * hm3 + (5 / 48 : ℂ) * hm4
  have he10 : E 1 0 = witnessNullParam (E 1 2) (E 2 0) (E 2 1) (E 2 2) 1 0 := by
    dsimp [witnessNullParam]
    linear_combination (-1 : ℂ) * hm0 + (-1 / 4 : ℂ) * hm1 + (3 / 10 : ℂ) * hm2 + (1 / 4 : ℂ) * hm3 + (1 / 4 : ℂ) * hm4
  have he11 : E 1 1 = witnessNullParam (E 1 2) (E 2 0) (E 2 1) (E 2 2) 1 1 := by
    dsimp [witnessNullParam]
    linear_combination (-1 : ℂ) * hm0 + (-1 / 4 : ℂ) * hm1 + (1 / 10 : ℂ) * hm2 + (1 / 4 : ℂ) * hm3 + (1 / 4 : ℂ) * hm4
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | exact he00 | exact he01 | exact he02 | exact he10 | exact he11 | rfl

private structure NullCubicSol (x y z d : ℂ) : Prop where
  hdet : (witnessNullParam x y z d).det = 0
  hcub : demazureCubic (witnessNullParam x y z d) = 0

private lemma cubic_red_0 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    x ^ 3 = (-1015627905936699168688575607354263 / 57035261361146331571642716463360000 : ℂ) * (d ^ 3) + (-430529810277577279336014022225391 / 2851763068057316578582135823168000 : ℂ) * (d ^ 2 * x) + (-542423100975391689291946879873623 / 28517630680573165785821358231680000 : ℂ) * (d ^ 2 * y) + (-1443864011443638956304644331172467 / 28517630680573165785821358231680000 : ℂ) * (d ^ 2 * z) + (24867658159024490888874768368597 / 114070522722292663143285432926720 : ℂ) * (d * x ^ 2) + (-182194949156012563124398449333871 / 2851763068057316578582135823168000 : ℂ) * (d * x * y) + (621457067648204605551740636315381 / 2851763068057316578582135823168000 : ℂ) * (d * x * z) + (-69218296014084209895318152392983 / 57035261361146331571642716463360000 : ℂ) * (d * y ^ 2) + (136846259198994661916154503199693 / 28517630680573165785821358231680000 : ℂ) * (d * y * z) + (-349017757248638581157191812738303 / 57035261361146331571642716463360000 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (144092479778013231486261268611 / 8911759587679114308069174447400 : ℂ) * hdet + (-37734459065205014634513324027 / 35647038350716457232276697789600 : ℂ) * hc00 + (379663867656466959301909239 / 4455879793839557154034587223700 : ℂ) * hc01 + (-2006830266247378384643571351 / 1782351917535822861613834889480 : ℂ) * hc02 + (65318339825080922101171704579 / 35647038350716457232276697789600 : ℂ) * hc10 + (-1314378484063418278337506827 / 17823519175358228616138348894800 : ℂ) * hc11 + (2778969602566849715177678559 / 712940767014329144645533955792 : ℂ) * hc12 + (-79941680221959161083193528253 / 35647038350716457232276697789600 : ℂ) * hc20 + (30376626836289294966455959623 / 35647038350716457232276697789600 : ℂ) * hc21 + (-55162823610429138698505483483 / 7129407670143291446455339557920 : ℂ) * hc22

private lemma cubic_red_1 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    x ^ 2 * y = (2685796597790984710850103566286181 / 11407052272229266314328543292672000 : ℂ) * (d ^ 3) + (2121986904905129946105338032490791 / 1711057840834389947149281493900800 : ℂ) * (d ^ 2 * x) + (1265873567421773186899575291875301 / 5703526136114633157164271646336000 : ℂ) * (d ^ 2 * y) + (825375619485102445412955392134329 / 5703526136114633157164271646336000 : ℂ) * (d ^ 2 * z) + (22328276099683938386353061561507 / 68442313633375597885971259756032 : ℂ) * (d * x ^ 2) + (883393667634699778118904539373671 / 1711057840834389947149281493900800 : ℂ) * (d * x * y) + (-1566858472445621911454190846301981 / 1711057840834389947149281493900800 : ℂ) * (d * x * z) + (-154049462947438337050952982535579 / 11407052272229266314328543292672000 : ℂ) * (d * y ^ 2) + (180870596583374165813868779831609 / 5703526136114633157164271646336000 : ℂ) * (d * y * z) + (188491521965167631787394245157661 / 11407052272229266314328543292672000 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (-96142566189971086461880864897 / 1782351917535822861613834889480 : ℂ) * hdet + (84949109064211459633681479529 / 7129407670143291446455339557920 : ℂ) * hc00 + (-4051655321754103058604062003 / 891175958767911430806917444740 : ℂ) * hc01 + (-2845272504114163572239702063 / 356470383507164572322766977896 : ℂ) * hc02 + (-186871467106500319288262341593 / 7129407670143291446455339557920 : ℂ) * hc10 + (-11829753925655367941865524831 / 3564703835071645723227669778960 : ℂ) * hc11 + (-4649561027348584388537274753 / 712940767014329144645533955792 : ℂ) * hc12 + (169411732992013607728324379471 / 7129407670143291446455339557920 : ℂ) * hc20 + (-7345337991857724750632406621 / 7129407670143291446455339557920 : ℂ) * hc21 + (50025460857337871880290264921 / 1425881534028658289291067911584 : ℂ) * hc22

private lemma cubic_red_2 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    x ^ 2 * z = (688119828962577474852370997847973 / 11407052272229266314328543292672000 : ℂ) * (d ^ 3) + (857252978832756256224987183098023 / 1711057840834389947149281493900800 : ℂ) * (d ^ 2 * x) + (372465881320396056503597111175333 / 5703526136114633157164271646336000 : ℂ) * (d ^ 2 * y) + (-390411207265141383607288970059143 / 5703526136114633157164271646336000 : ℂ) * (d ^ 2 * z) + (124696285694791217633718904297955 / 68442313633375597885971259756032 : ℂ) * (d * x ^ 2) + (723191635337526656889385460181863 / 1711057840834389947149281493900800 : ℂ) * (d * x * y) + (98397298392088197301115917006307 / 1711057840834389947149281493900800 : ℂ) * (d * x * z) + (56811933678214638154823224502693 / 11407052272229266314328543292672000 : ℂ) * (d * y ^ 2) + (-62943322684150800721516203655303 / 5703526136114633157164271646336000 : ℂ) * (d * y * z) + (341164816049511568410992154782813 / 11407052272229266314328543292672000 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (76149608526234712405556492879 / 1782351917535822861613834889480 : ℂ) * hdet + (73238064209309268701477695897 / 7129407670143291446455339557920 : ℂ) * hc00 + (2265911950670884623295849921 / 891175958767911430806917444740 : ℂ) * hc01 + (-6958694974290460741418717879 / 356470383507164572322766977896 : ℂ) * hc02 + (-113492115651764393864738043129 / 7129407670143291446455339557920 : ℂ) * hc10 + (-49545783415049565184833792863 / 3564703835071645723227669778960 : ℂ) * hc11 + (3492663665550354715851289887 / 712940767014329144645533955792 : ℂ) * hc12 + (67271345698515256578352319423 / 7129407670143291446455339557920 : ℂ) * hc20 + (97874775103004309588778830547 / 7129407670143291446455339557920 : ℂ) * hc21 + (-10560368757771489582574255447 / 1425881534028658289291067911584 : ℂ) * hc22

private lemma cubic_red_3 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    x * y ^ 2 = (-14783750395283245904550752036535173 / 6844231363337559788597125975603200 : ℂ) * (d ^ 3) + (-1942700303056659227069829649249531 / 205326940900126793657913779268096 : ℂ) * (d ^ 2 * x) + (-2361174295682404627510173486654871 / 1140705227222926631432854329267200 : ℂ) * (d ^ 2 * y) + (536742277434802612767975225293261 / 1140705227222926631432854329267200 : ℂ) * (d ^ 2 * z) + (-2717105679361024751415385364993615 / 205326940900126793657913779268096 : ℂ) * (d * x ^ 2) + (-956341790970105792350965022680187 / 205326940900126793657913779268096 : ℂ) * (d * x * y) + (1532695652442356173355883402920377 / 205326940900126793657913779268096 : ℂ) * (d * x * z) + (616704621188818139489711116605947 / 6844231363337559788597125975603200 : ℂ) * (d * y ^ 2) + (1778201878374378708311664636042023 / 3422115681668779894298562987801600 : ℂ) * (d * y * z) + (-3783045566344082400526991345020093 / 6844231363337559788597125975603200 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (236921482843201484774131641161 / 1069411150521493716968300933688 : ℂ) * hdet + (-394940860723094422787000016161 / 4277644602085974867873203734752 : ℂ) * hc00 + (15788803007807337756599169205 / 534705575260746858484150466844 : ℂ) * hc01 + (15935700919146080805536069591 / 1069411150521493716968300933688 : ℂ) * hc02 + (231438196887758942151813067923 / 1425881534028658289291067911584 : ℂ) * hc10 + (176149243593237446336971352047 / 2138822301042987433936601867376 : ℂ) * hc11 + (12992756797824071762408266183 / 712940767014329144645533955792 : ℂ) * hc12 + (-700571165164510764941118504583 / 4277644602085974867873203734752 : ℂ) * hc20 + (-29990608098587577380416255593 / 1425881534028658289291067911584 : ℂ) * hc21 + (-739820293994245021960277699525 / 4277644602085974867873203734752 : ℂ) * hc22

private lemma cubic_red_4 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    x * y * z = (-649846552381322082223999541467633 / 1368846272667511957719425195120640 : ℂ) * (d ^ 3) + (-1937724470548814222572008971911607 / 1026634704500633968289568896340480 : ℂ) * (d ^ 2 * x) + (-88561801523214465391407169108283 / 228141045444585326286570865853440 : ℂ) * (d ^ 2 * y) + (137185901735874770847550867174297 / 228141045444585326286570865853440 : ℂ) * (d ^ 2 * z) + (-917908533972281075141798893440095 / 205326940900126793657913779268096 : ℂ) * (d * x ^ 2) + (-519484170636651717762138888995767 / 1026634704500633968289568896340480 : ℂ) * (d * x * y) + (1375989540120504867902162793858317 / 1026634704500633968289568896340480 : ℂ) * (d * x * z) + (23695148648407057975111305363587 / 273769254533502391543885039024128 : ℂ) * (d * y ^ 2) + (449741264586106463693191721540107 / 684423136333755978859712597560320 : ℂ) * (d * y * z) + (-405647358551883560082282757378889 / 1368846272667511957719425195120640 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (-114627514312473533169440415415 / 1069411150521493716968300933688 : ℂ) * hdet + (-206020121114157890711513177729 / 4277644602085974867873203734752 : ℂ) * hc00 + (-30773877271054214444145787079 / 534705575260746858484150466844 : ℂ) * hc01 + (9636631928748461066495072351 / 1069411150521493716968300933688 : ℂ) * hc02 + (-5812447715877733922607458205 / 1425881534028658289291067911584 : ℂ) * hc10 + (237277381614046933200391737439 / 2138822301042987433936601867376 : ℂ) * hc11 + (-904439324518732779725902217 / 712940767014329144645533955792 : ℂ) * hc12 + (8961678991349600203048860665 / 4277644602085974867873203734752 : ℂ) * hc20 + (-124478876200944311113483156329 / 1425881534028658289291067911584 : ℂ) * hc21 + (-20039886415621973994748849925 / 4277644602085974867873203734752 : ℂ) * hc22

private lemma cubic_red_5 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    x * z ^ 2 = (1731503514340209179819245941987259 / 6844231363337559788597125975603200 : ℂ) * (d ^ 3) + (731388880198383812996780671524697 / 1026634704500633968289568896340480 : ℂ) * (d ^ 2 * x) + (223115253786313229205967519341353 / 1140705227222926631432854329267200 : ℂ) * (d ^ 2 * y) + (-36042496190233940258961697110643 / 1140705227222926631432854329267200 : ℂ) * (d ^ 2 * z) + (819932214002201081137788539236465 / 205326940900126793657913779268096 : ℂ) * (d * x ^ 2) + (246245625153877508128712834007257 / 1026634704500633968289568896340480 : ℂ) * (d * x * y) + (690115019483937973431008967923933 / 1026634704500633968289568896340480 : ℂ) * (d * x * z) + (-392811991622329804583440825939141 / 6844231363337559788597125975603200 : ℂ) * (d * y ^ 2) + (1530844377535540232115828011968871 / 3422115681668779894298562987801600 : ℂ) * (d * y * z) + (1640990518146734452212396557664899 / 6844231363337559788597125975603200 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (121312480390465588884123940457 / 1069411150521493716968300933688 : ℂ) * hdet + (227310965525859240667324155967 / 4277644602085974867873203734752 : ℂ) * hc00 + (-27263802205201083627274974611 / 534705575260746858484150466844 : ℂ) * hc01 + (-99428475363938835568849283929 / 1069411150521493716968300933688 : ℂ) * hc02 + (-189623064888643584852142476909 / 1425881534028658289291067911584 : ℂ) * hc10 + (27861627969775293244955675695 / 2138822301042987433936601867376 : ℂ) * hc11 + (-6305500130952371259656879417 / 712940767014329144645533955792 : ℂ) * hc12 + (350997500845717395230608782809 / 4277644602085974867873203734752 : ℂ) * hc20 + (25295264798333489644417645623 / 1425881534028658289291067911584 : ℂ) * hc21 + (-197127966660525433032204644645 / 4277644602085974867873203734752 : ℂ) * hc22

private lemma cubic_red_6 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    y ^ 3 = (317304451287557398595607471153756449 / 20532694090012679365791377926809600 : ℂ) * (d ^ 3) + (182776309781967551780954094057020603 / 3079904113501901904868706689021440 : ℂ) * (d ^ 2 * x) + (58209828294714885372424698491318923 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * y) + (-19367457505156455658628185302366473 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * z) + (36668153774747263039608616256011235 / 615980822700380380973741337804288 : ℂ) * (d * x ^ 2) + (74759139860177144669124288547853563 / 3079904113501901904868706689021440 : ℂ) * (d * x * y) + (-181244193717559191910119555391172153 / 3079904113501901904868706689021440 : ℂ) * (d * x * z) + (11421824390719234273149341867347489 / 20532694090012679365791377926809600 : ℂ) * (d * y ^ 2) + (-89662169865944815886199912857347739 / 10266347045006339682895688963404800 : ℂ) * (d * y * z) + (122872669044262654468356468914516089 / 20532694090012679365791377926809600 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (-4522076325369413329985473603421 / 3208233451564481150904902801064 : ℂ) * hdet + (7976673493883091870535910603045 / 12832933806257924603619611204256 : ℂ) * hc00 + (-29522936081806696305951979975 / 1604116725782240575452451400532 : ℂ) * hc01 + (-419254464000426920191219950815 / 3208233451564481150904902801064 : ℂ) * hc02 + (-1002766383084288573395721146605 / 1425881534028658289291067911584 : ℂ) * hc10 + (-5636067039175916239852531368355 / 6416466903128962301809805602128 : ℂ) * hc11 + (150520883073585444666684407525 / 2138822301042987433936601867376 : ℂ) * hc12 + (15067713605678468919166632759379 / 12832933806257924603619611204256 : ℂ) * hc20 + (704778324071912550844487643583 / 1425881534028658289291067911584 : ℂ) * hc21 + (9422949027819511000196892010889 / 12832933806257924603619611204256 : ℂ) * hc22

private lemma cubic_red_7 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    y ^ 2 * z = (-68008453865106487222206258011707231 / 20532694090012679365791377926809600 : ℂ) * (d ^ 3) + (-49746830352633660373596554308232197 / 3079904113501901904868706689021440 : ℂ) * (d ^ 2 * x) + (-9897253886418051270712958290046837 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * y) + (1863851527450932170653748060567287 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * z) + (-33555286453625109567148945904546845 / 615980822700380380973741337804288 : ℂ) * (d * x ^ 2) + (-27331366831821490981418447055853637 / 3079904113501901904868706689021440 : ℂ) * (d * x * y) + (2614084868180962229626081949485447 / 3079904113501901904868706689021440 : ℂ) * (d * x * z) + (8624930546598179597928508271426209 / 20532694090012679365791377926809600 : ℂ) * (d * y ^ 2) + (-38315637183233904562292126004664859 / 10266347045006339682895688963404800 : ℂ) * (d * y * z) + (8484252103061157399873959556521209 / 20532694090012679365791377926809600 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (3121314110926740381560505716179 / 3208233451564481150904902801064 : ℂ) * hdet + (-113937776373087546159045150955 / 12832933806257924603619611204256 : ℂ) * hc00 + (825985997370740550709141753085 / 1604116725782240575452451400532 : ℂ) * hc01 + (553472706950519222803274167705 / 3208233451564481150904902801064 : ℂ) * hc02 + (591516259154378560738807143155 / 1425881534028658289291067911584 : ℂ) * hc10 + (-2319861395572610446382162605795 / 6416466903128962301809805602128 : ℂ) * hc11 + (-229061078293581199407410106715 / 2138822301042987433936601867376 : ℂ) * hc12 + (-2800825328015914082802934313021 / 12832933806257924603619611204256 : ℂ) * hc20 + (811384137702323338931987499823 / 1425881534028658289291067911584 : ℂ) * hc21 + (-1109001896112757250461892577511 / 12832933806257924603619611204256 : ℂ) * hc22

private lemma cubic_red_8 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    y * z ^ 2 = (-92542873238618808104244193046230591 / 20532694090012679365791377926809600 : ℂ) * (d ^ 3) + (-67134561537912648758617241534389477 / 3079904113501901904868706689021440 : ℂ) * (d ^ 2 * x) + (-13281984580550516822893389097367957 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * y) + (4998090235508691238935432772050007 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * z) + (-30757709659211505850568311753860925 / 615980822700380380973741337804288 : ℂ) * (d * x ^ 2) + (-27476156044668945228826552645367717 / 3079904113501901904868706689021440 : ℂ) * (d * x * y) + (24086747692765214613396224590146727 / 3079904113501901904868706689021440 : ℂ) * (d * x * z) + (12850965755315707166883858462022849 / 20532694090012679365791377926809600 : ℂ) * (d * y ^ 2) + (16299989305864350974167262357204101 / 10266347045006339682895688963404800 : ℂ) * (d * y * z) + (-40663479501107741392631531945227751 / 20532694090012679365791377926809600 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (502663160474811238140499469539 / 3208233451564481150904902801064 : ℂ) * hdet + (-7756963156941580788835325424475 / 12832933806257924603619611204256 : ℂ) * hc00 + (129040151539137670908732915185 / 1604116725782240575452451400532 : ℂ) * hc01 + (556499655416748577394199286225 / 3208233451564481150904902801064 : ℂ) * hc02 + (645002004235423017244991273075 / 1425881534028658289291067911584 : ℂ) * hc10 + (2398238856023001886194924016445 / 6416466903128962301809805602128 : ℂ) * hc11 + (641007413150662372886785611845 / 2138822301042987433936601867376 : ℂ) * hc12 + (-4562379220940766563892488699501 / 12832933806257924603619611204256 : ℂ) * hc20 + (-109079263678998747747697289217 / 1425881534028658289291067911584 : ℂ) * hc21 + (-3234711350471281353257262694711 / 12832933806257924603619611204256 : ℂ) * hc22

private lemma cubic_red_9 {x y z d : ℂ} (hs : NullCubicSol x y z d) :
    z ^ 3 = (28236340938251046137417493458679809 / 20532694090012679365791377926809600 : ℂ) * (d ^ 3) + (-16709229954583137562323358471498597 / 3079904113501901904868706689021440 : ℂ) * (d ^ 2 * x) + (2132509722737025617746018880323243 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * y) + (-17576785752090089192111486666175593 / 3422115681668779894298562987801600 : ℂ) * (d ^ 2 * z) + (13670374024043656149902223363982595 / 615980822700380380973741337804288 : ℂ) * (d * x ^ 2) + (-18262316455213242509761949376476837 / 3079904113501901904868706689021440 : ℂ) * (d * x * y) + (-14302490779930552148409535829950553 / 3079904113501901904868706689021440 : ℂ) * (d * x * z) + (-15441282601828892430941380176740351 / 20532694090012679365791377926809600 : ℂ) * (d * y ^ 2) + (26838711236393635840569020107964101 / 10266347045006339682895688963404800 : ℂ) * (d * y * z) + (39671346565061540764419767905929049 / 20532694090012679365791377926809600 : ℂ) * (d * z ^ 2) := by
  have hdet := hs.hdet
  rw [Matrix.det_fin_three] at hdet
  have hc00 := congrFun (congrFun hs.hcub 0) 0
  have hc01 := congrFun (congrFun hs.hcub 0) 1
  have hc02 := congrFun (congrFun hs.hcub 0) 2
  have hc10 := congrFun (congrFun hs.hcub 1) 0
  have hc11 := congrFun (congrFun hs.hcub 1) 1
  have hc12 := congrFun (congrFun hs.hcub 1) 2
  have hc20 := congrFun (congrFun hs.hcub 2) 0
  have hc21 := congrFun (congrFun hs.hcub 2) 1
  have hc22 := congrFun (congrFun hs.hcub 2) 2
  dsimp [demazureCubic, Matrix.trace, Matrix.diag] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  simp only [witnessNullParam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdet hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  linear_combination (2728855954261572459171747092179 / 3208233451564481150904902801064 : ℂ) * hdet + (-3032146691378988550027163978155 / 12832933806257924603619611204256 : ℂ) * hc00 + (-822427568161710466516909201195 / 1604116725782240575452451400532 : ℂ) * hc01 + (-675530728605825829307758796855 / 3208233451564481150904902801064 : ℂ) * hc02 + (-640823437837921137312884626925 / 1425881534028658289291067911584 : ℂ) * hc10 + (3525131688897697630617225489725 / 6416466903128962301809805602128 : ℂ) * hc11 + (533154987629132155672419019205 / 2138822301042987433936601867376 : ℂ) * hc12 + (1729210883944290139966129446979 / 12832933806257924603619611204256 : ℂ) * hc20 + (5135629236615639954836803503 / 1425881534028658289291067911584 : ℂ) * hc21 + (-6198313841597797187938336065511 / 12832933806257924603619611204256 : ℂ) * hc22

private lemma cube_eq_zero {a : ℂ} (h : a ^ 3 = 0) : a = 0 := by
  have h' : a * (a * a) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with ha | haa
  · exact ha
  · exact (mul_eq_zero.mp haa).elim id id

private lemma d_ne_zero_of_isEssentialSolution {E : Matrix (Fin 3) (Fin 3) ℂ}
    (hE : IsEssentialSolution (witnessScene ℂ) E) : E 2 2 ≠ 0 := by
  obtain ⟨hne, hm, hdet, hcub⟩ := hE
  have hparam := witness_eq_nullParam E hm
  intro hd0
  rw [hparam, hd0] at hdet hcub
  have hs : NullCubicSol (E 1 2) (E 2 0) (E 2 1) 0 := ⟨hdet, hcub⟩
  have hx3 := cubic_red_0 hs
  have hy3 := cubic_red_6 hs
  have hz3 := cubic_red_9 hs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
    add_zero] at hx3 hy3 hz3
  have hx : E 1 2 = 0 := cube_eq_zero hx3
  have hy : E 2 0 = 0 := cube_eq_zero hy3
  have hz : E 2 1 = 0 := cube_eq_zero hz3
  apply hne
  rw [hparam, hx, hy, hz, hd0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessNullParam]

private lemma witnessNullParam_smul (c x y z d : ℂ) :
    c • witnessNullParam x y z d = witnessNullParam (c * x) (c * y) (c * z) (c * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessNullParam] <;> ring

private def basis10 {n : ℕ} (vx vy vz : Fin n → ℂ) : Fin 10 → (Fin n → ℂ)
  | 0 => 1
  | 1 => vx
  | 2 => vy
  | 3 => vz
  | 4 => vx * vx
  | 5 => vx * vy
  | 6 => vx * vz
  | 7 => vy * vy
  | 8 => vy * vz
  | 9 => vz * vz

private structure InPerp {n : ℕ} (vx vy vz : Fin n → ℂ) (v : Fin n → ℂ) : Prop where
  run : ∀ α : Fin n → ℂ, (∀ k : Fin 10, ∑ i : Fin n, α i * basis10 vx vy vz k i = 0) →
    ∑ i : Fin n, α i * v i = 0

private lemma inPerp_basis {n : ℕ} (vx vy vz : Fin n → ℂ) (k : Fin 10) :
    InPerp vx vy vz (basis10 vx vy vz k) :=
  ⟨fun _ hα => hα k⟩

private lemma inPerp_add {n : ℕ} {vx vy vz u v : Fin n → ℂ}
    (hu : InPerp vx vy vz u) (hv : InPerp vx vy vz v) :
    InPerp vx vy vz (u + v) := ⟨by
  intro α hα
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.run α hα, hv.run α hα, add_zero]⟩

private lemma inPerp_smul {n : ℕ} {vx vy vz v : Fin n → ℂ} (c : ℂ)
    (hv : InPerp vx vy vz v) :
    InPerp vx vy vz (c • v) := ⟨by
  intro α hα
  have : (∑ i : Fin n, α i * (c • v) i) = c * ∑ i : Fin n, α i * v i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
  rw [this, hv.run α hα, mul_zero]⟩

private lemma inPerp_of_pointwise {n : ℕ} {vx vy vz v : Fin n → ℂ}
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℂ)
    (h : ∀ i : Fin n, v i =
      c0 * 1 + c1 * vx i + c2 * vy i + c3 * vz i +
      c4 * (vx i * vx i) + c5 * (vx i * vy i) + c6 * (vx i * vz i) +
      c7 * (vy i * vy i) + c8 * (vy i * vz i) + c9 * (vz i * vz i)) :
    InPerp vx vy vz v := by
  have hveq : v =
      c0 • basis10 vx vy vz 0 + c1 • basis10 vx vy vz 1 +
      c2 • basis10 vx vy vz 2 + c3 • basis10 vx vy vz 3 +
      c4 • basis10 vx vy vz 4 + c5 • basis10 vx vy vz 5 +
      c6 • basis10 vx vy vz 6 + c7 • basis10 vx vy vz 7 +
      c8 • basis10 vx vy vz 8 + c9 • basis10 vx vy vz 9 := by
    ext i; rw [h i]; simp [basis10]
  rw [hveq]
  exact inPerp_add (inPerp_add (inPerp_add (inPerp_add (inPerp_add
    (inPerp_add (inPerp_add (inPerp_add (inPerp_add
      (inPerp_smul c0 (inPerp_basis vx vy vz 0))
      (inPerp_smul c1 (inPerp_basis vx vy vz 1)))
      (inPerp_smul c2 (inPerp_basis vx vy vz 2)))
      (inPerp_smul c3 (inPerp_basis vx vy vz 3)))
      (inPerp_smul c4 (inPerp_basis vx vy vz 4)))
      (inPerp_smul c5 (inPerp_basis vx vy vz 5)))
      (inPerp_smul c6 (inPerp_basis vx vy vz 6)))
      (inPerp_smul c7 (inPerp_basis vx vy vz 7)))
      (inPerp_smul c8 (inPerp_basis vx vy vz 8)))
      (inPerp_smul c9 (inPerp_basis vx vy vz 9))

private lemma inPerp_cub_0 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vx ^ 3) := by
  refine inPerp_of_pointwise (-1015627905936699168688575607354263 / 57035261361146331571642716463360000 : ℂ) (-430529810277577279336014022225391 / 2851763068057316578582135823168000 : ℂ) (-542423100975391689291946879873623 / 28517630680573165785821358231680000 : ℂ) (-1443864011443638956304644331172467 / 28517630680573165785821358231680000 : ℂ) (24867658159024490888874768368597 / 114070522722292663143285432926720 : ℂ) (-182194949156012563124398449333871 / 2851763068057316578582135823168000 : ℂ) (621457067648204605551740636315381 / 2851763068057316578582135823168000 : ℂ) (-69218296014084209895318152392983 / 57035261361146331571642716463360000 : ℂ) (136846259198994661916154503199693 / 28517630680573165785821358231680000 : ℂ) (-349017757248638581157191812738303 / 57035261361146331571642716463360000 : ℂ) fun i => ?_
  have hred := cubic_red_0 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_1 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vx ^ 2 * vy) := by
  refine inPerp_of_pointwise (2685796597790984710850103566286181 / 11407052272229266314328543292672000 : ℂ) (2121986904905129946105338032490791 / 1711057840834389947149281493900800 : ℂ) (1265873567421773186899575291875301 / 5703526136114633157164271646336000 : ℂ) (825375619485102445412955392134329 / 5703526136114633157164271646336000 : ℂ) (22328276099683938386353061561507 / 68442313633375597885971259756032 : ℂ) (883393667634699778118904539373671 / 1711057840834389947149281493900800 : ℂ) (-1566858472445621911454190846301981 / 1711057840834389947149281493900800 : ℂ) (-154049462947438337050952982535579 / 11407052272229266314328543292672000 : ℂ) (180870596583374165813868779831609 / 5703526136114633157164271646336000 : ℂ) (188491521965167631787394245157661 / 11407052272229266314328543292672000 : ℂ) fun i => ?_
  have hred := cubic_red_1 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_2 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vx ^ 2 * vz) := by
  refine inPerp_of_pointwise (688119828962577474852370997847973 / 11407052272229266314328543292672000 : ℂ) (857252978832756256224987183098023 / 1711057840834389947149281493900800 : ℂ) (372465881320396056503597111175333 / 5703526136114633157164271646336000 : ℂ) (-390411207265141383607288970059143 / 5703526136114633157164271646336000 : ℂ) (124696285694791217633718904297955 / 68442313633375597885971259756032 : ℂ) (723191635337526656889385460181863 / 1711057840834389947149281493900800 : ℂ) (98397298392088197301115917006307 / 1711057840834389947149281493900800 : ℂ) (56811933678214638154823224502693 / 11407052272229266314328543292672000 : ℂ) (-62943322684150800721516203655303 / 5703526136114633157164271646336000 : ℂ) (341164816049511568410992154782813 / 11407052272229266314328543292672000 : ℂ) fun i => ?_
  have hred := cubic_red_2 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_3 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vx * vy ^ 2) := by
  refine inPerp_of_pointwise (-14783750395283245904550752036535173 / 6844231363337559788597125975603200 : ℂ) (-1942700303056659227069829649249531 / 205326940900126793657913779268096 : ℂ) (-2361174295682404627510173486654871 / 1140705227222926631432854329267200 : ℂ) (536742277434802612767975225293261 / 1140705227222926631432854329267200 : ℂ) (-2717105679361024751415385364993615 / 205326940900126793657913779268096 : ℂ) (-956341790970105792350965022680187 / 205326940900126793657913779268096 : ℂ) (1532695652442356173355883402920377 / 205326940900126793657913779268096 : ℂ) (616704621188818139489711116605947 / 6844231363337559788597125975603200 : ℂ) (1778201878374378708311664636042023 / 3422115681668779894298562987801600 : ℂ) (-3783045566344082400526991345020093 / 6844231363337559788597125975603200 : ℂ) fun i => ?_
  have hred := cubic_red_3 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_4 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vx * vy * vz) := by
  refine inPerp_of_pointwise (-649846552381322082223999541467633 / 1368846272667511957719425195120640 : ℂ) (-1937724470548814222572008971911607 / 1026634704500633968289568896340480 : ℂ) (-88561801523214465391407169108283 / 228141045444585326286570865853440 : ℂ) (137185901735874770847550867174297 / 228141045444585326286570865853440 : ℂ) (-917908533972281075141798893440095 / 205326940900126793657913779268096 : ℂ) (-519484170636651717762138888995767 / 1026634704500633968289568896340480 : ℂ) (1375989540120504867902162793858317 / 1026634704500633968289568896340480 : ℂ) (23695148648407057975111305363587 / 273769254533502391543885039024128 : ℂ) (449741264586106463693191721540107 / 684423136333755978859712597560320 : ℂ) (-405647358551883560082282757378889 / 1368846272667511957719425195120640 : ℂ) fun i => ?_
  have hred := cubic_red_4 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_5 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vx * vz ^ 2) := by
  refine inPerp_of_pointwise (1731503514340209179819245941987259 / 6844231363337559788597125975603200 : ℂ) (731388880198383812996780671524697 / 1026634704500633968289568896340480 : ℂ) (223115253786313229205967519341353 / 1140705227222926631432854329267200 : ℂ) (-36042496190233940258961697110643 / 1140705227222926631432854329267200 : ℂ) (819932214002201081137788539236465 / 205326940900126793657913779268096 : ℂ) (246245625153877508128712834007257 / 1026634704500633968289568896340480 : ℂ) (690115019483937973431008967923933 / 1026634704500633968289568896340480 : ℂ) (-392811991622329804583440825939141 / 6844231363337559788597125975603200 : ℂ) (1530844377535540232115828011968871 / 3422115681668779894298562987801600 : ℂ) (1640990518146734452212396557664899 / 6844231363337559788597125975603200 : ℂ) fun i => ?_
  have hred := cubic_red_5 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_6 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vy ^ 3) := by
  refine inPerp_of_pointwise (317304451287557398595607471153756449 / 20532694090012679365791377926809600 : ℂ) (182776309781967551780954094057020603 / 3079904113501901904868706689021440 : ℂ) (58209828294714885372424698491318923 / 3422115681668779894298562987801600 : ℂ) (-19367457505156455658628185302366473 / 3422115681668779894298562987801600 : ℂ) (36668153774747263039608616256011235 / 615980822700380380973741337804288 : ℂ) (74759139860177144669124288547853563 / 3079904113501901904868706689021440 : ℂ) (-181244193717559191910119555391172153 / 3079904113501901904868706689021440 : ℂ) (11421824390719234273149341867347489 / 20532694090012679365791377926809600 : ℂ) (-89662169865944815886199912857347739 / 10266347045006339682895688963404800 : ℂ) (122872669044262654468356468914516089 / 20532694090012679365791377926809600 : ℂ) fun i => ?_
  have hred := cubic_red_6 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_7 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vy ^ 2 * vz) := by
  refine inPerp_of_pointwise (-68008453865106487222206258011707231 / 20532694090012679365791377926809600 : ℂ) (-49746830352633660373596554308232197 / 3079904113501901904868706689021440 : ℂ) (-9897253886418051270712958290046837 / 3422115681668779894298562987801600 : ℂ) (1863851527450932170653748060567287 / 3422115681668779894298562987801600 : ℂ) (-33555286453625109567148945904546845 / 615980822700380380973741337804288 : ℂ) (-27331366831821490981418447055853637 / 3079904113501901904868706689021440 : ℂ) (2614084868180962229626081949485447 / 3079904113501901904868706689021440 : ℂ) (8624930546598179597928508271426209 / 20532694090012679365791377926809600 : ℂ) (-38315637183233904562292126004664859 / 10266347045006339682895688963404800 : ℂ) (8484252103061157399873959556521209 / 20532694090012679365791377926809600 : ℂ) fun i => ?_
  have hred := cubic_red_7 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_8 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vy * vz ^ 2) := by
  refine inPerp_of_pointwise (-92542873238618808104244193046230591 / 20532694090012679365791377926809600 : ℂ) (-67134561537912648758617241534389477 / 3079904113501901904868706689021440 : ℂ) (-13281984580550516822893389097367957 / 3422115681668779894298562987801600 : ℂ) (4998090235508691238935432772050007 / 3422115681668779894298562987801600 : ℂ) (-30757709659211505850568311753860925 / 615980822700380380973741337804288 : ℂ) (-27476156044668945228826552645367717 / 3079904113501901904868706689021440 : ℂ) (24086747692765214613396224590146727 / 3079904113501901904868706689021440 : ℂ) (12850965755315707166883858462022849 / 20532694090012679365791377926809600 : ℂ) (16299989305864350974167262357204101 / 10266347045006339682895688963404800 : ℂ) (-40663479501107741392631531945227751 / 20532694090012679365791377926809600 : ℂ) fun i => ?_
  have hred := cubic_red_8 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_cub_9 {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1) :
    InPerp vx vy vz (vz ^ 3) := by
  refine inPerp_of_pointwise (28236340938251046137417493458679809 / 20532694090012679365791377926809600 : ℂ) (-16709229954583137562323358471498597 / 3079904113501901904868706689021440 : ℂ) (2132509722737025617746018880323243 / 3422115681668779894298562987801600 : ℂ) (-17576785752090089192111486666175593 / 3422115681668779894298562987801600 : ℂ) (13670374024043656149902223363982595 / 615980822700380380973741337804288 : ℂ) (-18262316455213242509761949376476837 / 3079904113501901904868706689021440 : ℂ) (-14302490779930552148409535829950553 / 3079904113501901904868706689021440 : ℂ) (-15441282601828892430941380176740351 / 20532694090012679365791377926809600 : ℂ) (26838711236393635840569020107964101 / 10266347045006339682895688963404800 : ℂ) (39671346565061540764419767905929049 / 20532694090012679365791377926809600 : ℂ) fun i => ?_
  have hred := cubic_red_9 (hnull i)
  dsimp
  linear_combination hred

private lemma inPerp_mul_vx {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1)
    {v : Fin n → ℂ} (hv : InPerp vx vy vz v) : InPerp vx vy vz (vx * v) := ⟨by
  intro α hα
  have hα' : ∀ k : Fin 10, ∑ i : Fin n, (α i * vx i) * basis10 vx vy vz k i = 0 := by
    intro k
    fin_cases k
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 1).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 4).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 5).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 6).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_0 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_1 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_2 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_3 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_4 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_5 hnull).run α hα); dsimp [basis10]; ring
  have hres := hv.run (fun i => α i * vx i) hα'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hres
  dsimp; ring⟩

private lemma inPerp_mul_vy {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1)
    {v : Fin n → ℂ} (hv : InPerp vx vy vz v) : InPerp vx vy vz (vy * v) := ⟨by
  intro α hα
  have hα' : ∀ k : Fin 10, ∑ i : Fin n, (α i * vy i) * basis10 vx vy vz k i = 0 := by
    intro k
    fin_cases k
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 2).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 5).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 7).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 8).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_1 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_3 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_4 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_6 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_7 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_8 hnull).run α hα); dsimp [basis10]; ring
  have hres := hv.run (fun i => α i * vy i) hα'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hres
  dsimp; ring⟩

private lemma inPerp_mul_vz {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1)
    {v : Fin n → ℂ} (hv : InPerp vx vy vz v) : InPerp vx vy vz (vz * v) := ⟨by
  intro α hα
  have hα' : ∀ k : Fin 10, ∑ i : Fin n, (α i * vz i) * basis10 vx vy vz k i = 0 := by
    intro k
    fin_cases k
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 3).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 6).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 8).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_basis vx vy vz 9).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_2 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_4 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_5 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_7 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_8 hnull).run α hα); dsimp [basis10]; ring
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((inPerp_cub_9 hnull).run α hα); dsimp [basis10]; ring
  have hres := hv.run (fun i => α i * vz i) hα'
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hres
  dsimp; ring⟩

private lemma inPerp_sub_const {n : ℕ} {vx vy vz : Fin n → ℂ} (w : Fin n → ℂ)
    (hw : ∀ {u : Fin n → ℂ}, InPerp vx vy vz u → InPerp vx vy vz (w * u)) (c : ℂ)
    {v : Fin n → ℂ} (hv : InPerp vx vy vz v) :
    InPerp vx vy vz ((w - c • (1 : Fin n → ℂ)) * v) := by
  have hrew : (w - c • (1 : Fin n → ℂ)) * v = w * v + (-c) • v := by
    ext i; simp; ring
  rw [hrew]
  exact inPerp_add (hw hv) (inPerp_smul (-c) hv)

private lemma inPerp_single {n : ℕ} {vx vy vz : Fin n → ℂ}
    (hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1)
    (hpt_inj : ∀ i j : Fin n, i ≠ j → vx i ≠ vx j ∨ vy i ≠ vy j ∨ vz i ≠ vz j)
    (j : Fin n) : InPerp vx vy vz (Pi.single j 1) := by
  let sep (m : Fin n) : Fin n → ℂ :=
    if vx j = vx m then
      if vy j = vy m then vz - (vz m) • (1 : Fin n → ℂ)
      else vy - (vy m) • (1 : Fin n → ℂ)
    else vx - (vx m) • (1 : Fin n → ℂ)
  have hsep_mul : ∀ (m : Fin n) {v : Fin n → ℂ}, InPerp vx vy vz v → InPerp vx vy vz (sep m * v) := by
    intro m v hv
    dsimp only [sep]
    by_cases hx : vx j = vx m
    · simp only [hx, ↓reduceIte]
      by_cases hy : vy j = vy m
      · simp only [hy, ↓reduceIte]; exact inPerp_sub_const vz (inPerp_mul_vz hnull) (vz m) hv
      · simp only [hy, ↓reduceIte]; exact inPerp_sub_const vy (inPerp_mul_vy hnull) (vy m) hv
    · simp only [hx, ↓reduceIte]; exact inPerp_sub_const vx (inPerp_mul_vx hnull) (vx m) hv
  have hsep_zero : ∀ m : Fin n, sep m m = 0 := by
    intro m; dsimp [sep]; split_ifs <;> simp
  have hsep_ne : ∀ m : Fin n, j ≠ m → sep m j ≠ 0 := by
    intro m hjm
    dsimp only [sep]
    by_cases hx : vx j = vx m
    · simp only [hx, ↓reduceIte]
      by_cases hy : vy j = vy m
      · simp only [hy, ↓reduceIte]
        rcases hpt_inj j m hjm with h1 | h2 | h3
        · exact absurd hx h1
        · exact absurd hy h2
        · intro h0; apply h3; dsimp at h0; linear_combination h0
      · simp only [hy, ↓reduceIte]; intro h0; apply hy; dsimp at h0; linear_combination h0
    · simp only [hx, ↓reduceIte]; intro h0; apply hx; dsimp at h0; linear_combination h0
  have hP_perp : ∀ S : Finset (Fin n), InPerp vx vy vz (∏ m ∈ S, sep m) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact inPerp_basis vx vy vz 0
    | @insert m s hm ih =>
      rw [Finset.prod_insert hm]
      exact hsep_mul m ih
  let P : Fin n → ℂ := ∏ m ∈ Finset.univ.erase j, sep m
  have hPj_ne : P j ≠ 0 := by
    dsimp [P]
    rw [Finset.prod_apply]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro m hm
    exact hsep_ne m (Finset.ne_of_mem_erase hm).symm
  have hPm_zero : ∀ m : Fin n, m ≠ j → P m = 0 := by
    intro m hmj
    dsimp [P]
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (hsep_zero m)
  have hsingle_eq : Pi.single j (1 : ℂ) = (P j)⁻¹ • P := by
    ext m
    by_cases hmj : m = j
    · subst hmj; simp [inv_mul_cancel₀ hPj_ne]
    · simp [Pi.single_eq_of_ne hmj, hPm_zero m hmj]
  rw [hsingle_eq]
  exact inPerp_smul (P j)⁻¹ (hP_perp (Finset.univ.erase j))

theorem prove_rational_scene_at_most_ten_solutions : RationalSceneAtMostTenSolutions := by
  intro n sols hsol hneq
  let d : Fin n → ℂ := fun i => sols i 2 2
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i => d_ne_zero_of_isEssentialSolution (hsol i)
  let vx : Fin n → ℂ := fun i => sols i 1 2 / d i
  let vy : Fin n → ℂ := fun i => sols i 2 0 / d i
  let vz : Fin n → ℂ := fun i => sols i 2 1 / d i
  have hnorm_eq : ∀ i : Fin n, (d i)⁻¹ • sols i = witnessNullParam (vx i) (vy i) (vz i) 1 := by
    intro i
    have hp := witness_eq_nullParam (sols i) (hsol i).2.1
    conv_lhs => rw [hp]
    rw [witnessNullParam_smul]
    have hdi : sols i 2 2 ≠ 0 := hd_ne i
    dsimp [vx, vy, vz, d]
    congr 1
    · rw [div_eq_mul_inv]; ring
    · rw [div_eq_mul_inv]; ring
    · rw [div_eq_mul_inv]; ring
    · exact inv_mul_cancel₀ hdi
  have hnull : ∀ i : Fin n, NullCubicSol (vx i) (vy i) (vz i) 1 := by
    intro i
    have hdet_i : ((d i)⁻¹ • sols i).det = 0 := by
      rw [Matrix.det_smul, Fintype.card_fin, (hsol i).2.2.1, mul_zero]
    have hcub_i : demazureCubic ((d i)⁻¹ • sols i) = 0 := by
      have hsm : demazureCubic ((d i)⁻¹ • sols i) = ((d i)⁻¹ ^ 3) • demazureCubic (sols i) := by
        ext r c; simp [demazureCubic, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [hsm, (hsol i).2.2.2, smul_zero]
    rw [hnorm_eq i] at hdet_i hcub_i
    exact ⟨hdet_i, hcub_i⟩
  have hpt_inj : ∀ i j : Fin n, i ≠ j → vx i ≠ vx j ∨ vy i ≠ vy j ∨ vz i ≠ vz j := by
    intro i j hij
    by_contra hsame
    have hx : vx i = vx j := Classical.not_not.mp fun h => hsame (Or.inl h)
    have hy : vy i = vy j := Classical.not_not.mp fun h => hsame (Or.inr (Or.inl h))
    have hz : vz i = vz j := Classical.not_not.mp fun h => hsame (Or.inr (Or.inr h))
    have heq : (d i)⁻¹ • sols i = (d j)⁻¹ • sols j := by
      rw [hnorm_eq i, hnorm_eq j, hx, hy, hz]
    have hprop : ProjectivelyEquivalent ℂ (sols i) (sols j) := by
      refine ⟨d i * (d j)⁻¹, mul_ne_zero (hd_ne i) (inv_ne_zero (hd_ne j)), ?_⟩
      have := congrArg (fun M => d i • M) heq
      simpa [smul_smul, mul_inv_cancel₀ (hd_ne i)] using this
    exact hneq i j hij hprop
  let Dmap : (Fin n → ℂ) →ₗ[ℂ] (Fin 10 → ℂ) :=
    { toFun := fun α k => ∑ i : Fin n, α i * basis10 vx vy vz k i
      map_add' := fun α β => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_; ring }
  have hD_inj : Function.Injective Dmap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    have hα0 : ∀ k : Fin 10, ∑ i : Fin n, α i * basis10 vx vy vz k i = 0 := fun k => congrFun hα k
    ext j
    have hj := (inPerp_single hnull hpt_inj j).run α hα0
    simpa [Pi.single_apply] using hj
  have hfin := LinearMap.finrank_le_finrank_of_injective hD_inj
  simpa [Module.finrank_fin_fun] using hfin

end KruppaDemazure

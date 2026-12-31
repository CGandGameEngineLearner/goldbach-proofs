import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindPairing
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindDiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRTRes
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalGRT

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 7-Adic Jacobian Logarithm and Coleman-Gross Local Height Pairing

1. 7-adic Jacobian logarithm `log7Pic0Q7 : Stage2.Pic0 ℚ_[7] →+ (Fin 3 → ℤ_[7])` and
   `log7Pic0 : Stage2.Pic0 ℚ →+ (Fin 3 → ℤ_[7])`, proved to be group homomorphisms via
   `abel_tiny_principal`, divisible by `7`, and matching `intOmega` on tiny disks.
2. Canonical tiny-divisor pairing `pairTinyList`, general-position disk quads `DiskQuad`
   with avoiding tiny decompositions `DiskQuad.exists_avoiding_tiny_decomp`.
3. 7-adic Coleman-Gross local height pairing `h7LocQ7` (over `ℚ_[7]`) and `h7Loc` (over `ℚ`),
   satisfying all four fundamental axioms: symmetry, bi-additivity, principal divisor rule
   `h7Loc (divFunc f) E = log7 (evalDiv f E)`, and tiny-disk rule `pairThirdKindAll`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 1: Tiny Divisor Lists and 7-Adic Jacobian Logarithm -/

/-- The degree-0 divisor over `ℚ_[7]` associated to a list of tiny pairs `(Q, m₁, m₀)`. -/
noncomputable def tinyDiv : List (Disk11 × ℤ_[7] × ℤ_[7]) → Stage2.Div ℚ_[7]
  | [] => 0
  | t :: rest =>
      (Finsupp.single (Stage2.ptPlace (diskParamPt t.1 t.2.1)) (1 : ℤ) -
       Finsupp.single (Stage2.ptPlace (diskParamPt t.1 t.2.2)) 1) + tinyDiv rest

/-- Negate every tiny pair `(Q, m₁, m₀) ↦ (Q, m₀, m₁)`. -/
def tinyNeg (L : List (Disk11 × ℤ_[7] × ℤ_[7])) : List (Disk11 × ℤ_[7] × ℤ_[7]) :=
  L.map fun t => (t.1, t.2.2, t.2.1)

/-- Repeat a tiny pair list `n` times (realizing `n • tinyDiv L`). -/
def tinyRepN : ℕ → List (Disk11 × ℤ_[7] × ℤ_[7]) → List (Disk11 × ℤ_[7] × ℤ_[7])
  | 0, _ => []
  | n + 1, L => L ++ tinyRepN n L

/-- Sum of `intOmega` over a list of tiny pairs. -/
noncomputable def tinyIntOmega (i : Fin 3) : List (Disk11 × ℤ_[7] × ℤ_[7]) → ℤ_[7]
  | [] => 0
  | t :: rest => (intOmega t.1 i t.2.1 - intOmega t.1 i t.2.2) + tinyIntOmega i rest

theorem tinyDiv_nil : tinyDiv [] = 0 := rfl

theorem tinyDiv_cons (t : Disk11 × ℤ_[7] × ℤ_[7]) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyDiv (t :: L) =
      (Finsupp.single (Stage2.ptPlace (diskParamPt t.1 t.2.1)) (1 : ℤ) -
       Finsupp.single (Stage2.ptPlace (diskParamPt t.1 t.2.2)) 1) + tinyDiv L := rfl

theorem tinyDiv_append (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyDiv (L₁ ++ L₂) = tinyDiv L₁ + tinyDiv L₂ := by
  induction L₁ with
  | nil => simp [tinyDiv]
  | cons t rest ih => simp [tinyDiv, ih, add_assoc]

theorem tinyDiv_tinyNeg (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyDiv (tinyNeg L) = -tinyDiv L := by
  induction L with
  | nil => simp [tinyNeg, tinyDiv]
  | cons t rest ih =>
    rw [tinyNeg, List.map_cons, tinyDiv_cons, tinyDiv_cons]
    change _ + tinyDiv (tinyNeg rest) = _
    rw [ih]; abel

theorem tinyDiv_tinyRepN (n : ℕ) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyDiv (tinyRepN n L) = n • tinyDiv L := by
  induction n with
  | zero => simp [tinyRepN, tinyDiv]
  | succ k ih => rw [tinyRepN, tinyDiv_append, ih, succ_nsmul']

theorem degDiv_tinyDiv (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    Stage2.degDiv (tinyDiv L) = 0 := by
  induction L with
  | nil => simp [tinyDiv]
  | cons t rest ih =>
    rw [tinyDiv_cons, map_add, map_sub, Stage2.degDiv_single, Stage2.degDiv_single,
      Stage2.placeDeg_ptPlace, Stage2.placeDeg_ptPlace, sub_self, zero_add, ih]

theorem tinyIntOmega_append (i : Fin 3) (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyIntOmega i (L₁ ++ L₂) = tinyIntOmega i L₁ + tinyIntOmega i L₂ := by
  induction L₁ with
  | nil => simp [tinyIntOmega]
  | cons t rest ih => simp [tinyIntOmega, ih, add_assoc]

theorem tinyIntOmega_tinyNeg (i : Fin 3) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyIntOmega i (tinyNeg L) = -tinyIntOmega i L := by
  induction L with
  | nil => simp [tinyNeg, tinyIntOmega]
  | cons t rest ih =>
    rw [tinyNeg, List.map_cons, tinyIntOmega, tinyIntOmega]
    change _ + tinyIntOmega i (tinyNeg rest) = _
    rw [ih]; ring

theorem tinyIntOmega_tinyRepN (i : Fin 3) (n : ℕ) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyIntOmega i (tinyRepN n L) = (n : ℤ_[7]) * tinyIntOmega i L := by
  induction n with
  | zero => simp [tinyRepN, tinyIntOmega]
  | succ k ih => rw [tinyRepN, tinyIntOmega_append, ih, Nat.cast_succ]; ring

theorem mem_tinyNeg_iff {t : Disk11 × ℤ_[7] × ℤ_[7]} {L : List (Disk11 × ℤ_[7] × ℤ_[7])} :
    t ∈ tinyNeg L ↔ (t.1, t.2.2, t.2.1) ∈ L := by
  simp only [tinyNeg, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hs
  · intro h; exact ⟨(t.1, t.2.2, t.2.1), h, rfl⟩

theorem mem_tinyRepN_iff {n : ℕ} {t : Disk11 × ℤ_[7] × ℤ_[7]} {L : List (Disk11 × ℤ_[7] × ℤ_[7])} :
    t ∈ tinyRepN n L → t ∈ L := by
  induction n with
  | zero => simp [tinyRepN]
  | succ k ih =>
    intro h; rw [tinyRepN, List.mem_append] at h
    exact h.elim id ih

theorem tinyDiv_eq_fin_sum (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyDiv L = ∑ k : Fin L.length,
      (Finsupp.single (Stage2.ptPlace (diskParamPt (L.get k).1 (L.get k).2.1)) (1 : ℤ) -
       Finsupp.single (Stage2.ptPlace (diskParamPt (L.get k).1 (L.get k).2.2)) 1) := by
  induction L with
  | nil => simp [tinyDiv]
  | cons t rest ih =>
    rw [tinyDiv_cons, ih]
    exact (Fin.sum_univ_succ (fun k : Fin (t :: rest).length =>
      Finsupp.single (Stage2.ptPlace (diskParamPt ((t :: rest).get k).1 ((t :: rest).get k).2.1)) (1 : ℤ) -
      Finsupp.single (Stage2.ptPlace (diskParamPt ((t :: rest).get k).1 ((t :: rest).get k).2.2)) 1)).symm

theorem tinyIntOmega_eq_fin_sum (i : Fin 3) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    tinyIntOmega i L = ∑ k : Fin L.length,
      (intOmega (L.get k).1 i (L.get k).2.1 - intOmega (L.get k).1 i (L.get k).2.2) := by
  induction L with
  | nil => simp [tinyIntOmega]
  | cons t rest ih =>
    rw [tinyIntOmega, ih]
    exact (Fin.sum_univ_succ (fun k : Fin (t :: rest).length =>
      intOmega ((t :: rest).get k).1 i ((t :: rest).get k).2.1 -
      intOmega ((t :: rest).get k).1 i ((t :: rest).get k).2.2)).symm

private theorem mkPic0_nsmul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (D : Stage2.Div F) (hD : Stage2.degDiv D = 0) (n : ℕ) :
    n • Stage2.mkPic0 D hD = Stage2.mkPic0 (n • D) (by rw [map_nsmul, hD, smul_zero]) := by
  induction n with
  | zero =>
    rw [zero_nsmul (Stage2.mkPic0 D hD)]
    symm; rw [Stage2.mkPic0_eq_zero_iff]
    exact ⟨1, by simp [Stage2.divFuncRaw_one]⟩
  | succ k ih =>
    rw [succ_nsmul', ih, ← Stage2.mkPic0_add]
    exact mkPic0_congr (succ_nsmul' D k).symm _ _

private theorem divFuncRaw_div (f g : (Stage2.QfFuncField ℚ_[7])ˣ) :
    Stage2.divFuncRaw (f / g) = Stage2.divFuncRaw f - Stage2.divFuncRaw g := by
  rw [div_eq_mul_inv, Stage2.divFuncRaw_mul]
  ext v; simp [Stage2.divFuncRaw_apply, Stage2.ordAt_inv, sub_eq_add_neg]

private theorem divFuncRaw_pow (f : (Stage2.QfFuncField ℚ_[7])ˣ) (n : ℕ) :
    Stage2.divFuncRaw (f ^ n) = n • Stage2.divFuncRaw f := by
  induction n with
  | zero => simp [Stage2.divFuncRaw_one]
  | succ k ih => rw [pow_succ, Stage2.divFuncRaw_mul, ih, succ_nsmul]

private theorem evalDiv_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (D : Stage2.Div F) :
    Stage2.evalDiv (1 : (Stage2.QfFuncField F)ˣ) D = 1 := by
  have h1 : Stage2.evalDiv (1 : (Stage2.QfFuncField F)ˣ) D ≠ 0 := by
    unfold Stage2.evalDiv
    refine Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero (D v) ?_
    have h0 : Stage2.ordAt v (1 : (Stage2.QfFuncField F)ˣ) = 0 := by
      have h := Finsupp.ext_iff.mp (Stage2.divFuncRaw_one (F := F)) v
      simpa [Stage2.divFuncRaw_apply] using h
    exact Stage2.normRes_ne_zero v h0
  have hm := Stage2.evalDiv_mul (D := D) (1 : (Stage2.QfFuncField F)ˣ) 1
    (fun v _ => by
      have h := Finsupp.ext_iff.mp (Stage2.divFuncRaw_one (F := F)) v
      simpa [Stage2.divFuncRaw_apply] using h)
    (fun v _ => by
      have h := Finsupp.ext_iff.mp (Stage2.divFuncRaw_one (F := F)) v
      simpa [Stage2.divFuncRaw_apply] using h)
  rw [mul_one] at hm
  exact mul_left_cancel₀ h1 (by rw [mul_one]; exact hm.symm)

theorem abel_tinyList (L : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (f : (Stage2.QfFuncField ℚ_[7])ˣ) (hf : tinyDiv L = Stage2.divFuncRaw f) (i : Fin 3) :
    tinyIntOmega i L = 0 := by
  rw [tinyIntOmega_eq_fin_sum]
  exact abel_tiny_principal Finset.univ (fun k : Fin L.length => (L.get k).1)
    (fun k => (L.get k).2.1) (fun k => (L.get k).2.2) f (hf.symm.trans (tinyDiv_eq_fin_sum L)) i

theorem seven_dvd_tinyIntOmega (i : Fin 3) (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    (7 : ℤ_[7]) ∣ tinyIntOmega i L := by
  induction L with
  | nil => simp [tinyIntOmega]
  | cons t rest ih =>
    exact dvd_add (dvd_sub (seven_dvd_intOmega _ _ _) (seven_dvd_intOmega _ _ _)) ih

theorem redPic07_659_smul (x : Stage2.Pic0 ℚ_[7]) : redPic07 (659 • x) = 0 := by
  rw [map_nsmul]; exact Stage2.pic0_ZMod7_659_smul (redPic07 x)

private theorem diskTriple_diff_eq_tinyDiv (T : DiskTriple) (r0 r1 r2 m0 m1 m2 : ℤ_[7]) :
    T.divQ7 r0 r1 r2 - T.divQ7 m0 m1 m2 =
      tinyDiv [(T.q0, r0, m0), (T.q1, r1, m1), (T.q2, r2, m2)] := by
  simp only [DiskTriple.divQ7, tinyDiv, add_zero]; abel

/-- Underlying function of the 7-adic Jacobian logarithm on `Pic0 ℚ_[7]`. -/
noncomputable def log7Pic0Q7Fun (x : Stage2.Pic0 ℚ_[7]) (i : Fin 3) : ℤ_[7] :=
  let r := Classical.choose (B3_A.existsUnique_tiny_rep 0 0 0 (redPic07_659_smul x))
  inv659Z7 * (intOmega .P1 i r.1 + intOmega .P2 i r.2.1 + intOmega .P3 i r.2.2)

/-- Universal formula for `log7Pic0Q7Fun` from ANY tiny representation of `659 • x`. -/
theorem log7Pic0Q7Fun_eq_of_tinyList {x : Stage2.Pic0 ℚ_[7]} (L : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (hL : 659 • x = Stage2.mkPic0 (tinyDiv L) (degDiv_tinyDiv L)) (i : Fin 3) :
    log7Pic0Q7Fun x i = inv659Z7 * tinyIntOmega i L := by
  unfold log7Pic0Q7Fun
  set r := Classical.choose (B3_A.existsUnique_tiny_rep 0 0 0 (redPic07_659_smul x))
  have hr : 659 • x = Stage2.mkPic0 (B3_A.divQ7 r.1 r.2.1 r.2.2 - B3_A.divQ7 0 0 0) _ :=
    (Classical.choose_spec (B3_A.existsUnique_tiny_rep 0 0 0 (redPic07_659_smul x))).1
  let Lr : List (Disk11 × ℤ_[7] × ℤ_[7]) := [(.P1, r.1, 0), (.P2, r.2.1, 0), (.P3, r.2.2, 0)]
  have hLr : B3_A.divQ7 r.1 r.2.1 r.2.2 - B3_A.divQ7 0 0 0 = tinyDiv Lr :=
    diskTriple_diff_eq_tinyDiv B3_A r.1 r.2.1 r.2.2 0 0 0
  have hmk : Stage2.mkPic0 (tinyDiv (Lr ++ tinyNeg L)) (degDiv_tinyDiv _) = 0 := by
    have hdeg_diff : Stage2.degDiv (B3_A.divQ7 r.1 r.2.1 r.2.2 - B3_A.divQ7 0 0 0 - tinyDiv L) = 0 := by
      rw [map_sub, map_sub, B3_A.degDiv_divQ7, B3_A.degDiv_divQ7, degDiv_tinyDiv]; norm_num
    rw [mkPic0_congr (by rw [tinyDiv_append, tinyDiv_tinyNeg, ← hLr, ← sub_eq_add_neg]) _ hdeg_diff,
      Stage2.mkPic0_sub (by rw [hLr]; exact degDiv_tinyDiv Lr) (degDiv_tinyDiv L),
      ← hr, ← hL, sub_self]
  obtain ⟨f, hf⟩ := (Stage2.mkPic0_eq_zero_iff _).mp hmk
  have hab := abel_tinyList (Lr ++ tinyNeg L) f hf.symm i
  rw [tinyIntOmega_append, tinyIntOmega_tinyNeg] at hab
  have hLr_int : tinyIntOmega i Lr = intOmega .P1 i r.1 + intOmega .P2 i r.2.1 + intOmega .P3 i r.2.2 := by
    simp only [Lr, tinyIntOmega, intOmega_zero, sub_zero, add_zero, add_assoc]
  rw [hLr_int] at hab
  linear_combination inv659Z7 * hab

/-- Universal formula for `log7Pic0Q7Fun` on a tiny divisor class (no factor `659`). -/
theorem log7Pic0Q7Fun_eq_of_tinyList_one {x : Stage2.Pic0 ℚ_[7]} (L : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (hL : x = Stage2.mkPic0 (tinyDiv L) (degDiv_tinyDiv L)) (i : Fin 3) :
    log7Pic0Q7Fun x i = tinyIntOmega i L := by
  have h659 : 659 • x = Stage2.mkPic0 (tinyDiv (tinyRepN 659 L)) (degDiv_tinyDiv _) := by
    rw [hL, mkPic0_nsmul]
    exact mkPic0_congr (tinyDiv_tinyRepN 659 L).symm _ _
  rw [log7Pic0Q7Fun_eq_of_tinyList (tinyRepN 659 L) h659 i, tinyIntOmega_tinyRepN, ← mul_assoc,
    mul_comm inv659Z7, show ((659 : ℕ) : ℤ_[7]) = (659 : ℤ_[7]) from rfl, mul_inv659Z7, one_mul]

/-- The 7-adic Jacobian logarithm group homomorphism `Pic0 ℚ_[7] →+ (Fin 3 → ℤ_[7])`. -/
noncomputable def log7Pic0Q7 : Stage2.Pic0 ℚ_[7] →+ (Fin 3 → ℤ_[7]) where
  toFun := log7Pic0Q7Fun
  map_zero' := by
    funext i
    have h0 : (0 : Stage2.Pic0 ℚ_[7]) = Stage2.mkPic0 (tinyDiv []) (degDiv_tinyDiv []) := by
      symm; rw [Stage2.mkPic0_eq_zero_iff]; exact ⟨1, by simp [tinyDiv, Stage2.divFuncRaw_one]⟩
    rw [log7Pic0Q7Fun_eq_of_tinyList_one [] h0 i]; rfl
  map_add' x y := by
    funext i
    set rx := Classical.choose (B3_A.existsUnique_tiny_rep 0 0 0 (redPic07_659_smul x))
    set ry := Classical.choose (B3_A.existsUnique_tiny_rep 0 0 0 (redPic07_659_smul y))
    have hrx : 659 • x = Stage2.mkPic0 (B3_A.divQ7 rx.1 rx.2.1 rx.2.2 - B3_A.divQ7 0 0 0) _ :=
      (Classical.choose_spec (B3_A.existsUnique_tiny_rep 0 0 0 (redPic07_659_smul x))).1
    have hry : 659 • y = Stage2.mkPic0 (B3_A.divQ7 ry.1 ry.2.1 ry.2.2 - B3_A.divQ7 0 0 0) _ :=
      (Classical.choose_spec (B3_A.existsUnique_tiny_rep 0 0 0 (redPic07_659_smul y))).1
    let Lx : List (Disk11 × ℤ_[7] × ℤ_[7]) := [(.P1, rx.1, 0), (.P2, rx.2.1, 0), (.P3, rx.2.2, 0)]
    let Ly : List (Disk11 × ℤ_[7] × ℤ_[7]) := [(.P1, ry.1, 0), (.P2, ry.2.1, 0), (.P3, ry.2.2, 0)]
    have hLx : 659 • x = Stage2.mkPic0 (tinyDiv Lx) (degDiv_tinyDiv Lx) :=
      hrx.trans (mkPic0_congr (diskTriple_diff_eq_tinyDiv B3_A rx.1 rx.2.1 rx.2.2 0 0 0) _ _)
    have hLy : 659 • y = Stage2.mkPic0 (tinyDiv Ly) (degDiv_tinyDiv Ly) :=
      hry.trans (mkPic0_congr (diskTriple_diff_eq_tinyDiv B3_A ry.1 ry.2.1 ry.2.2 0 0 0) _ _)
    have hLxy : 659 • (x + y) = Stage2.mkPic0 (tinyDiv (Lx ++ Ly)) (degDiv_tinyDiv _) := by
      rw [nsmul_add, hLx, hLy, ← Stage2.mkPic0_add]
      exact mkPic0_congr (tinyDiv_append Lx Ly).symm _ _
    rw [log7Pic0Q7Fun_eq_of_tinyList (Lx ++ Ly) hLxy i, tinyIntOmega_append, mul_add]
    change _ = log7Pic0Q7Fun x i + log7Pic0Q7Fun y i
    rw [log7Pic0Q7Fun_eq_of_tinyList Lx hLx i, log7Pic0Q7Fun_eq_of_tinyList Ly hLy i]

/-- The 7-adic Jacobian logarithm group homomorphism `Pic0 ℚ →+ (Fin 3 → ℤ_[7])`. -/
noncomputable def log7Pic0 : Stage2.Pic0 ℚ →+ (Fin 3 → ℤ_[7]) :=
  log7Pic0Q7.comp (Stage2.mapPic0 (algebraMap ℚ ℚ_[7]))

theorem log7Pic0Q7_eq_of_tinyList {x : Stage2.Pic0 ℚ_[7]} (L : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (hL : 659 • x = Stage2.mkPic0 (tinyDiv L) (degDiv_tinyDiv L)) (i : Fin 3) :
    log7Pic0Q7 x i = inv659Z7 * tinyIntOmega i L :=
  log7Pic0Q7Fun_eq_of_tinyList L hL i

theorem log7Pic0Q7_eq_of_tinyList_one {x : Stage2.Pic0 ℚ_[7]} (L : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (hL : x = Stage2.mkPic0 (tinyDiv L) (degDiv_tinyDiv L)) (i : Fin 3) :
    log7Pic0Q7 x i = tinyIntOmega i L :=
  log7Pic0Q7Fun_eq_of_tinyList_one L hL i

theorem seven_dvd_log7Pic0Q7 (x : Stage2.Pic0 ℚ_[7]) (i : Fin 3) :
    (7 : ℤ_[7]) ∣ log7Pic0Q7 x i := by
  change (7 : ℤ_[7]) ∣ log7Pic0Q7Fun x i
  unfold log7Pic0Q7Fun
  exact dvd_mul_of_dvd_right (dvd_add (dvd_add (seven_dvd_intOmega _ _ _) (seven_dvd_intOmega _ _ _))
    (seven_dvd_intOmega _ _ _)) inv659Z7

theorem seven_dvd_log7Pic0 (x : Stage2.Pic0 ℚ) (i : Fin 3) :
    (7 : ℤ_[7]) ∣ log7Pic0 x i :=
  seven_dvd_log7Pic0Q7 (Stage2.mapPic0 (algebraMap ℚ ℚ_[7]) x) i

/-- Tiny-disk formula over `ℚ_[7]`: `log7Pic0Q7 (jEmb P(Q, m₁) - jEmb P(Q, m₀)) i = intOmega Q i m₁ - intOmega Q i m₀`. -/
theorem log7Pic0Q7_tiny (Q : Disk11) (m₁ m₀ : ℤ_[7]) (i : Fin 3) :
    log7Pic0Q7 (Stage2.jEmb (diskParamPt Q m₁) - Stage2.jEmb (diskParamPt Q m₀)) i =
      intOmega Q i m₁ - intOmega Q i m₀ := by
  have hL : Stage2.jEmb (diskParamPt Q m₁) - Stage2.jEmb (diskParamPt Q m₀) =
      Stage2.mkPic0 (tinyDiv [(Q, m₁, m₀)]) (degDiv_tinyDiv [(Q, m₁, m₀)]) := by
    unfold Stage2.jEmb
    rw [← Stage2.mkPic0_sub]
    exact mkPic0_congr (by simp [tinyDiv]) _ _
  rw [log7Pic0Q7_eq_of_tinyList_one [(Q, m₁, m₀)] hL i]
  simp [tinyIntOmega]

/-- Tiny-disk formula over `ℚ`: if `P, Q'` map into the same disk `Q` with parameters `m₁, m₀`,
then `log7Pic0 (jEmb P - jEmb Q') i = intOmega Q i m₁ - intOmega Q i m₀`. -/
theorem log7Pic0_tiny {P Q' : Stage2.QfPoint ℚ} {Q : Disk11} {m₁ m₀ : ℤ_[7]}
    (hP : Stage2.mapPt (algebraMap ℚ ℚ_[7]) P = diskParamPt Q m₁)
    (hQ' : Stage2.mapPt (algebraMap ℚ ℚ_[7]) Q' = diskParamPt Q m₀) (i : Fin 3) :
    log7Pic0 (Stage2.jEmb P - Stage2.jEmb Q') i = intOmega Q i m₁ - intOmega Q i m₀ := by
  change log7Pic0Q7 (Stage2.mapPic0 (algebraMap ℚ ℚ_[7]) (Stage2.jEmb P - Stage2.jEmb Q')) i = _
  rw [map_sub, Stage2.mapPic0_jEmb, Stage2.mapPic0_jEmb, hP, hQ']
  exact log7Pic0Q7_tiny Q m₁ m₀ i

/-! ## Section 2: Canonical Tiny-Divisor Pairing `pairTinyList` -/

/-- Pair a tiny list `L` against a single tiny pair `(Q, n₁, n₀)` on a disjoint disk `Q`. -/
noncomputable def pairTinySingle :
    (L : List (Disk11 × ℤ_[7] × ℤ_[7])) → (Q : Disk11) → (∀ t ∈ L, Q ≠ t.1) → ℤ_[7] → ℤ_[7] → ℤ_[7]
  | [], _, _, _, _ => 0
  | t :: rest, Q, hne, n₁, n₀ =>
      pairThirdKindAll t.1 t.2.1 t.2.2 Q (hne t (by simp)) n₁ n₀ +
      pairTinySingle rest Q (fun s hs => hne s (by simp [hs])) n₁ n₀

/-- Bilinear pairing on two disk-disjoint lists of tiny pairs. -/
noncomputable def pairTinyList :
    (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7])) →
    (∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) → ℤ_[7]
  | _, [], _ => 0
  | L₁, t₂ :: rest, hdisj =>
      pairTinySingle L₁ t₂.1 (fun t₁ ht₁ => hdisj t₁ ht₁ t₂ (by simp)) t₂.2.1 t₂.2.2 +
      pairTinyList L₁ rest (fun t₁ ht₁ s hs => hdisj t₁ ht₁ s (by simp [hs]))

theorem pairTinySingle_proof_irrel (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (Q : Disk11)
    (h1 h2 : ∀ t ∈ L, Q ≠ t.1) (n₁ n₀ : ℤ_[7]) :
    pairTinySingle L Q h1 n₁ n₀ = pairTinySingle L Q h2 n₁ n₀ := rfl

theorem pairTinyList_proof_irrel (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h1 h2 : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList L₁ L₂ h1 = pairTinyList L₁ L₂ h2 := rfl

theorem pairTinySingle_append (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7])) (Q : Disk11)
    (hne : ∀ t ∈ L₁ ++ L₂, Q ≠ t.1) (n₁ n₀ : ℤ_[7]) :
    pairTinySingle (L₁ ++ L₂) Q hne n₁ n₀ =
      pairTinySingle L₁ Q (fun t ht => hne t (List.mem_append_left L₂ ht)) n₁ n₀ +
      pairTinySingle L₂ Q (fun t ht => hne t (List.mem_append_right L₁ ht)) n₁ n₀ := by
  induction L₁ with
  | nil => simp [pairTinySingle]
  | cons t rest ih =>
    simp only [List.cons_append, pairTinySingle, ih, add_assoc]

theorem pairTinySingle_tinyNeg (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (Q : Disk11)
    (hne : ∀ t ∈ tinyNeg L, Q ≠ t.1) (n₁ n₀ : ℤ_[7]) :
    pairTinySingle (tinyNeg L) Q hne n₁ n₀ =
      -pairTinySingle L Q (fun t ht => hne (t.1, t.2.2, t.2.1) (mem_tinyNeg_iff.mpr ht)) n₁ n₀ := by
  induction L with
  | nil => simp [tinyNeg, pairTinySingle]
  | cons t rest ih =>
    have hne' : ∀ s ∈ (t.1, t.2.2, t.2.1) :: tinyNeg rest, Q ≠ s.1 := hne
    change pairTinySingle ((t.1, t.2.2, t.2.1) :: tinyNeg rest) Q hne' n₁ n₀ = _
    rw [pairTinySingle, pairTinySingle, pairThirdKindAll_swap_left, ih]; ring

theorem pairTinySingle_swap_right (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (Q : Disk11)
    (hne : ∀ t ∈ L, Q ≠ t.1) (n₁ n₀ : ℤ_[7]) :
    pairTinySingle L Q hne n₀ n₁ = -pairTinySingle L Q hne n₁ n₀ := by
  induction L with
  | nil => simp [pairTinySingle]
  | cons t rest ih =>
    rw [pairTinySingle, pairTinySingle, pairThirdKindAll_swap_right, ih]; ring

theorem pairTinyList_nil_left (L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ ([] : List (Disk11 × ℤ_[7] × ℤ_[7])), ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList [] L₂ h = 0 := by
  induction L₂ with
  | nil => rfl
  | cons t rest ih => simp [pairTinyList, pairTinySingle, ih]

theorem pairTinyList_nil_right (L₁ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ L₁, ∀ t₂ ∈ ([] : List (Disk11 × ℤ_[7] × ℤ_[7])), t₂.1 ≠ t₁.1) :
    pairTinyList L₁ [] h = 0 := rfl

theorem pairTinyList_append_left (L₁ L₁' L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ L₁ ++ L₁', ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList (L₁ ++ L₁') L₂ h =
      pairTinyList L₁ L₂ (fun t₁ ht₁ t₂ ht₂ => h t₁ (List.mem_append_left L₁' ht₁) t₂ ht₂) +
      pairTinyList L₁' L₂ (fun t₁ ht₁ t₂ ht₂ => h t₁ (List.mem_append_right L₁ ht₁) t₂ ht₂) := by
  induction L₂ with
  | nil => simp [pairTinyList]
  | cons t₂ rest ih =>
    simp only [pairTinyList, pairTinySingle_append, ih]; ring

theorem pairTinyList_append_right (L₁ L₂ L₂' : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂ ++ L₂', t₂.1 ≠ t₁.1) :
    pairTinyList L₁ (L₂ ++ L₂') h =
      pairTinyList L₁ L₂ (fun t₁ ht₁ t₂ ht₂ => h t₁ ht₁ t₂ (List.mem_append_left L₂' ht₂)) +
      pairTinyList L₁ L₂' (fun t₁ ht₁ t₂ ht₂ => h t₁ ht₁ t₂ (List.mem_append_right L₂ ht₂)) := by
  induction L₂ with
  | nil => simp [pairTinyList]
  | cons t₂ rest ih =>
    simp only [List.cons_append, pairTinyList, ih, add_assoc]

theorem pairTinyList_tinyNeg_left (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ tinyNeg L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList (tinyNeg L₁) L₂ h =
      -pairTinyList L₁ L₂ (fun t₁ ht₁ t₂ ht₂ => h (t₁.1, t₁.2.2, t₁.2.1) (mem_tinyNeg_iff.mpr ht₁) t₂ ht₂) := by
  induction L₂ with
  | nil => simp [pairTinyList]
  | cons t₂ rest ih =>
    simp only [pairTinyList, pairTinySingle_tinyNeg, ih]; ring

theorem pairTinyList_tinyNeg_right (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ L₁, ∀ t₂ ∈ tinyNeg L₂, t₂.1 ≠ t₁.1) :
    pairTinyList L₁ (tinyNeg L₂) h =
      -pairTinyList L₁ L₂ (fun t₁ ht₁ t₂ ht₂ => h t₁ ht₁ (t₂.1, t₂.2.2, t₂.2.1) (mem_tinyNeg_iff.mpr ht₂)) := by
  induction L₂ with
  | nil => simp [tinyNeg, pairTinyList]
  | cons t₂ rest ih =>
    have h' : ∀ t₁ ∈ L₁, ∀ s ∈ (t₂.1, t₂.2.2, t₂.2.1) :: tinyNeg rest, s.1 ≠ t₁.1 := h
    change pairTinyList L₁ ((t₂.1, t₂.2.2, t₂.2.1) :: tinyNeg rest) h' = _
    rw [pairTinyList, pairTinyList, pairTinySingle_swap_right, ih]; ring

theorem pairTinyList_tinyRepN_left (n : ℕ) (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList (tinyRepN n L₁) L₂ (fun t₁ ht₁ t₂ ht₂ => h t₁ (mem_tinyRepN_iff ht₁) t₂ ht₂) =
      (n : ℤ_[7]) * pairTinyList L₁ L₂ h := by
  induction n with
  | zero => simp [tinyRepN, pairTinyList_nil_left]
  | succ k ih =>
    simp only [tinyRepN, pairTinyList_append_left, ih, Nat.cast_succ]; ring

theorem pairTinyList_tinyRepN_right (n : ℕ) (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList L₁ (tinyRepN n L₂) (fun t₁ ht₁ t₂ ht₂ => h t₁ ht₁ t₂ (mem_tinyRepN_iff ht₂)) =
      (n : ℤ_[7]) * pairTinyList L₁ L₂ h := by
  induction n with
  | zero => simp [tinyRepN, pairTinyList_nil_right]
  | succ k ih =>
    simp only [tinyRepN, pairTinyList_append_right, ih, Nat.cast_succ]; ring

theorem pairTinyList_symm (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (h : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    pairTinyList L₁ L₂ h = pairTinyList L₂ L₁ (fun t₂ ht₂ t₁ ht₁ => (h t₁ ht₁ t₂ ht₂).symm) := by
  induction L₂ with
  | nil => simp [pairTinyList, pairTinyList_nil_left]
  | cons t₂ rest ih =>
    have hcons : ∀ (L : List (Disk11 × ℤ_[7] × ℤ_[7]))
        (h' : ∀ s ∈ L, ∀ t ∈ t₂ :: rest, t.1 ≠ s.1),
        pairTinyList (t₂ :: rest) L (fun t ht s hs => (h' s hs t ht).symm) =
          pairTinySingle L t₂.1 (fun s hs => h' s hs t₂ (by simp)) t₂.2.1 t₂.2.2 +
          pairTinyList rest L (fun t ht s hs => (h' s hs t (by simp [ht])).symm) := by
      intro L
      induction L with
      | nil => intro _; simp [pairTinyList, pairTinySingle]
      | cons t₁ rest₁ ih₁ =>
        intro h'
        rw [pairTinyList, pairTinySingle, pairTinySingle, pairTinyList,
          ih₁ (fun s hs t ht => h' s (by simp [hs]) t ht),
          pairThirdKindAll_reciprocity t₂.1 t₂.2.1 t₂.2.2 t₁.1 _ t₁.2.1 t₁.2.2]; ring
    rw [hcons L₁ h, pairTinyList, ih]

theorem pairTinySingle_eq_fin_sum (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (Q : Disk11)
    (hne : ∀ t ∈ L, Q ≠ t.1) (n₁ n₀ : ℤ_[7]) :
    pairTinySingle L Q hne n₁ n₀ =
      ∑ k ∈ (Finset.univ : Finset (Fin L.length)).attach,
        pairThirdKindAll (L.get k.1).1 (L.get k.1).2.1 (L.get k.1).2.2 Q (hne (L.get k.1) (List.get_mem _ _)) n₁ n₀ := by
  induction L with
  | nil => simp [pairTinySingle]
  | cons t rest ih =>
    rw [pairTinySingle, ih (fun s hs => hne s (by simp [hs]))]
    have hL : (∑ k ∈ (Finset.univ : Finset (Fin rest.length)).attach,
        pairThirdKindAll (rest.get k.1).1 (rest.get k.1).2.1 (rest.get k.1).2.2 Q
          (hne (rest.get k.1) (by simp)) n₁ n₀) =
        ∑ k : Fin rest.length,
        pairThirdKindAll (rest.get k).1 (rest.get k).2.1 (rest.get k).2.2 Q
          (hne (rest.get k) (by simp)) n₁ n₀ :=
      Finset.sum_attach (Finset.univ : Finset (Fin rest.length))
        (fun k : Fin rest.length =>
          pairThirdKindAll (rest.get k).1 (rest.get k).2.1 (rest.get k).2.2 Q
            (hne (rest.get k) (by simp)) n₁ n₀)
    have hR : (∑ k ∈ (Finset.univ : Finset (Fin (t :: rest).length)).attach,
        pairThirdKindAll ((t :: rest).get k.1).1 ((t :: rest).get k.1).2.1 ((t :: rest).get k.1).2.2 Q
          (hne ((t :: rest).get k.1) (List.get_mem _ _)) n₁ n₀) =
        ∑ k : Fin (t :: rest).length,
        pairThirdKindAll ((t :: rest).get k).1 ((t :: rest).get k).2.1 ((t :: rest).get k).2.2 Q
          (hne ((t :: rest).get k) (List.get_mem _ _)) n₁ n₀ :=
      Finset.sum_attach (Finset.univ : Finset (Fin (t :: rest).length))
        (fun k : Fin (t :: rest).length =>
          pairThirdKindAll ((t :: rest).get k).1 ((t :: rest).get k).2.1 ((t :: rest).get k).2.2 Q
            (hne ((t :: rest).get k) (List.get_mem _ _)) n₁ n₀)
    rw [hL, hR]
    exact (Fin.sum_univ_succ (fun k : Fin (t :: rest).length =>
      pairThirdKindAll ((t :: rest).get k).1 ((t :: rest).get k).2.1 ((t :: rest).get k).2.2 Q
        (hne ((t :: rest).get k) (List.get_mem _ _)) n₁ n₀)).symm

theorem evalDiv_ne_zero_of_disj {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (f : (Stage2.QfFuncField F)ˣ) {D : Stage2.Div F}
    (hdisj : Disjoint (Stage2.divFuncRaw f).support D.support) :
    Stage2.evalDiv f D ≠ 0 := by
  unfold Stage2.evalDiv
  refine Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero (D v) ?_
  have hord : Stage2.ordAt v f = 0 := by
    have hnot := Finset.disjoint_right.mp hdisj hv
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp hnot
  exact Stage2.normRes_ne_zero v hord

private theorem tinyDiv_support_subset (L : List (Disk11 × ℤ_[7] × ℤ_[7])) :
    ∀ p ∈ (tinyDiv L).support, ∃ t ∈ L,
      p = Stage2.ptPlace (diskParamPt t.1 t.2.1) ∨ p = Stage2.ptPlace (diskParamPt t.1 t.2.2) := by
  induction L with
  | nil => intro p hp; simp [tinyDiv] at hp
  | cons t rest ih =>
    intro p hp
    rw [tinyDiv_cons] at hp
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h1 | h2
    · by_cases heq1 : p = Stage2.ptPlace (diskParamPt t.1 t.2.1)
      · exact ⟨t, by simp, Or.inl heq1⟩
      · by_cases heq2 : p = Stage2.ptPlace (diskParamPt t.1 t.2.2)
        · exact ⟨t, by simp, Or.inr heq2⟩
        · rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne heq1,
            Finsupp.single_eq_of_ne heq2, sub_self] at h1
          exact (h1 rfl).elim
    · rcases ih p h2 with ⟨s, hs, hor⟩
      exact ⟨s, by simp [hs], hor⟩

theorem disjoint_tinyDiv_support {L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7])}
    (hdisj : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1) :
    Disjoint (tinyDiv L₁).support (tinyDiv L₂).support := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases tinyDiv_support_subset L₁ p hp1 with ⟨t₁, ht₁, rfl | rfl⟩ <;>
  rcases tinyDiv_support_subset L₂ _ hp2 with ⟨t₂, ht₂, h | h⟩
  · exact hdisj t₁ ht₁ t₂ ht₂ (ptPlace_diskParamPt_inj h).1.symm
  · exact hdisj t₁ ht₁ t₂ ht₂ (ptPlace_diskParamPt_inj h).1.symm
  · exact hdisj t₁ ht₁ t₂ ht₂ (ptPlace_diskParamPt_inj h).1.symm
  · exact hdisj t₁ ht₁ t₂ ht₂ (ptPlace_diskParamPt_inj h).1.symm

/-- **Exactness for `pairTinyList`**: if `tinyDiv L₁ = divFuncRaw f`, then
`pairTinyList L₁ L₂ hdisj = log7 (evalDiv f (tinyDiv L₂))`! -/
theorem pairTinyList_divFunc_eq_log7 (L₁ L₂ : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (hdisj : ∀ t₁ ∈ L₁, ∀ t₂ ∈ L₂, t₂.1 ≠ t₁.1)
    (f : (Stage2.QfFuncField ℚ_[7])ˣ) (hf : tinyDiv L₁ = Stage2.divFuncRaw f) :
    pairTinyList L₁ L₂ hdisj = log7 (Stage2.evalDiv f (tinyDiv L₂)) := by
  induction L₂ with
  | nil => simp [pairTinyList, tinyDiv, Stage2.evalDiv_zero, log7_one]
  | cons t₂ rest ih =>
    have hdisj_r : ∀ t₁ ∈ L₁, ∀ s ∈ rest, s.1 ≠ t₁.1 := fun t₁ ht₁ s hs => hdisj t₁ ht₁ s (by simp [hs])
    have hdisj_t : ∀ t₁ ∈ L₁, t₂.1 ≠ t₁.1 := fun t₁ ht₁ => hdisj t₁ ht₁ t₂ (by simp)
    have h1 := exactness_tiny_principal (Finset.univ : Finset (Fin L₁.length))
      (fun k => (L₁.get k).1) (fun k => (L₁.get k).2.1) (fun k => (L₁.get k).2.2)
      f (hf.symm.trans (tinyDiv_eq_fin_sum L₁)) t₂.1 (fun k _ => hdisj_t (L₁.get k) (List.get_mem _ _))
      t₂.2.1 t₂.2.2
    rw [← pairTinySingle_eq_fin_sum L₁ t₂.1 hdisj_t t₂.2.1 t₂.2.2] at h1
    have hd_t : Disjoint (Stage2.divFuncRaw f).support
        (Finsupp.single (Stage2.ptPlace (diskParamPt t₂.1 t₂.2.1)) (1 : ℤ) -
         Finsupp.single (Stage2.ptPlace (diskParamPt t₂.1 t₂.2.2)) 1).support := by
      have hsub : (Finsupp.single (Stage2.ptPlace (diskParamPt t₂.1 t₂.2.1)) (1 : ℤ) -
          Finsupp.single (Stage2.ptPlace (diskParamPt t₂.1 t₂.2.2)) 1) = tinyDiv [t₂] := by simp [tinyDiv]
      rw [← hf, hsub]
      exact disjoint_tinyDiv_support (fun t₁ ht₁ s hs => by rw [List.mem_singleton.mp hs]; exact hdisj_t t₁ ht₁)
    have hd_r : Disjoint (Stage2.divFuncRaw f).support (tinyDiv rest).support := by
      rw [← hf]; exact disjoint_tinyDiv_support hdisj_r
    have hord_t : ∀ v ∈ (Finsupp.single (Stage2.ptPlace (diskParamPt t₂.1 t₂.2.1)) (1 : ℤ) -
        Finsupp.single (Stage2.ptPlace (diskParamPt t₂.1 t₂.2.2)) 1).support, Stage2.ordAt v f = 0 := fun v hv => by
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd_t hv)
    have hord_r : ∀ v ∈ (tinyDiv rest).support, Stage2.ordAt v f = 0 := fun v hv => by
      simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd_r hv)
    rw [pairTinyList, h1, ih hdisj_r, tinyDiv_cons, Stage2.evalDiv_add f hord_t hord_r,
      log7_mul (evalDiv_ne_zero_of_disj f hd_t) (evalDiv_ne_zero_of_disj f hd_r)]

/-! ## Section 3: General-Position Disk Quads and Avoiding Tiny Decompositions -/

/-- Four distinct disks in `Disk11` in general position over `𝔽_7` (all four triples noncollinear). -/
structure DiskQuad where
  q0 : Disk11
  q1 : Disk11
  q2 : Disk11
  q3 : Disk11
  h01 : q0 ≠ q1
  h02 : q0 ≠ q2
  h03 : q0 ≠ q3
  h12 : q1 ≠ q2
  h13 : q1 ≠ q3
  h23 : q2 ≠ q3
  d012 : Matrix.det ![![(diskF7Pt q0).1, (diskF7Pt q0).2.1, (diskF7Pt q0).2.2],
                      ![(diskF7Pt q1).1, (diskF7Pt q1).2.1, (diskF7Pt q1).2.2],
                      ![(diskF7Pt q2).1, (diskF7Pt q2).2.1, (diskF7Pt q2).2.2]] ≠ 0
  d123 : Matrix.det ![![(diskF7Pt q1).1, (diskF7Pt q1).2.1, (diskF7Pt q1).2.2],
                      ![(diskF7Pt q2).1, (diskF7Pt q2).2.1, (diskF7Pt q2).2.2],
                      ![(diskF7Pt q3).1, (diskF7Pt q3).2.1, (diskF7Pt q3).2.2]] ≠ 0
  d023 : Matrix.det ![![(diskF7Pt q0).1, (diskF7Pt q0).2.1, (diskF7Pt q0).2.2],
                      ![(diskF7Pt q2).1, (diskF7Pt q2).2.1, (diskF7Pt q2).2.2],
                      ![(diskF7Pt q3).1, (diskF7Pt q3).2.1, (diskF7Pt q3).2.2]] ≠ 0
  d013 : Matrix.det ![![(diskF7Pt q0).1, (diskF7Pt q0).2.1, (diskF7Pt q0).2.2],
                      ![(diskF7Pt q1).1, (diskF7Pt q1).2.1, (diskF7Pt q1).2.2],
                      ![(diskF7Pt q3).1, (diskF7Pt q3).2.1, (diskF7Pt q3).2.2]] ≠ 0

def DiskQuad.toFinset (Q : DiskQuad) : Finset Disk11 := {Q.q0, Q.q1, Q.q2, Q.q3}
def DiskQuad.T012 (Q : DiskQuad) : DiskTriple := ⟨Q.q0, Q.q1, Q.q2, Q.h01, Q.h02, Q.h12, Q.d012⟩
def DiskQuad.T123 (Q : DiskQuad) : DiskTriple := ⟨Q.q1, Q.q2, Q.q3, Q.h12, Q.h13, Q.h23, Q.d123⟩
def DiskQuad.T023 (Q : DiskQuad) : DiskTriple := ⟨Q.q0, Q.q2, Q.q3, Q.h02, Q.h03, Q.h23, Q.d023⟩
def DiskQuad.T013 (Q : DiskQuad) : DiskTriple := ⟨Q.q0, Q.q1, Q.q3, Q.h01, Q.h03, Q.h13, Q.d013⟩

def quadA : DiskQuad :=
  ⟨.P1, .P2, .P3, .V3, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

def quadB : DiskQuad :=
  ⟨.V0, .V1, .V2, .P5, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

def quad1 : DiskQuad :=
  ⟨.P0, .P4, .P5, .P6, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

def quad2 : DiskQuad :=
  ⟨.P1, .P2, .P3, .V0, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

def quad3 : DiskQuad :=
  ⟨.P0, .P4, .P6, .V3, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide⟩

theorem disjoint_quadA_quadB : Disjoint quadA.toFinset quadB.toFinset := by decide
theorem disjoint_quad1_quadA : Disjoint quad1.toFinset quadA.toFinset := by decide
theorem disjoint_quad1_quad2 : Disjoint quad1.toFinset quad2.toFinset := by decide
theorem disjoint_quad3_quad2 : Disjoint quad3.toFinset quad2.toFinset := by decide
theorem disjoint_quad3_quadB : Disjoint quad3.toFinset quadB.toFinset := by decide

private theorem exists_nat_avoiding_finset {α : Type*} (f : ℕ → α) (hf : Function.Injective f)
    (S : Finset α) : ∃ n : ℕ, f n ∉ S := by
  by_contra hall
  push Not at hall
  have hle : S.card + 1 ≤ S.card := by
    have hsub : (Finset.range (S.card + 1)).image f ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      exact hall n
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hf, Finset.card_range] at hcard
  omega

private theorem exists_param_avoiding (Q : Disk11) (S : Finset (Stage2.Place ℚ_[7])) :
    ∃ m : ℤ_[7], Stage2.ptPlace (diskParamPt Q m) ∉ S := by
  have hinj : Function.Injective (fun n : ℕ => Stage2.ptPlace (diskParamPt Q (n : ℤ_[7]))) := by
    intro a b hab
    exact Nat.cast_injective (ptPlace_diskParamPt_inj hab).2
  obtain ⟨n, hn⟩ := exists_nat_avoiding_finset _ hinj S
  exact ⟨(n : ℤ_[7]), hn⟩

private theorem diskTriple_tiny_rep_inj (T : DiskTriple) {a b c a' b' c' : ℤ_[7]}
    (h : Stage2.mkPic0 (T.divQ7 a b c - T.divQ7 0 0 0)
        (by rw [map_sub, T.degDiv_divQ7, T.degDiv_divQ7, sub_self]) =
      Stage2.mkPic0 (T.divQ7 a' b' c' - T.divQ7 0 0 0)
        (by rw [map_sub, T.degDiv_divQ7, T.degDiv_divQ7, sub_self])) :
    (a, b, c) = (a', b', c') := by
  have hred0 : redPic07 (Stage2.mkPic0 (T.divQ7 a b c - T.divQ7 0 0 0)
      (by rw [map_sub, T.degDiv_divQ7, T.degDiv_divQ7, sub_self])) = 0 := by
    rw [redPic07, Stage2.specPic0_mkPic0]
    have h0' : Stage2.specDiv ℤ_[7] PadicInt.toZMod (T.divQ7 a b c - T.divQ7 0 0 0) = 0 := by
      change redDiv7 _ = 0
      rw [map_sub, T.redDiv7_divQ7, T.redDiv7_divQ7, sub_self]
    rw [mkPic0_congr h0' _ (map_zero Stage2.degDiv), Stage2.mkPic0_eq_zero_iff]
    exact ⟨1, by simp [Stage2.divFuncRaw_one]⟩
  exact (T.existsUnique_tiny_rep 0 0 0 hred0).unique rfl h

/-- **Universal Avoiding Tiny Decomposition**: for ANY general-position disk quad `quad`,
ANY degree-0 divisor `D : Div0 ℚ_[7]`, and ANY finite set of places `S`, there exist
a tiny list `L` supported in `quad` with `Disjoint (tinyDiv L).support S` and a function
`f ∈ (QfFuncField ℚ_[7])ˣ` such that `659 • D.1 = tinyDiv L + divFuncRaw f`! -/
theorem DiskQuad.exists_avoiding_tiny_decomp (quad : DiskQuad) (D : Stage2.Div0 ℚ_[7])
    (S : Finset (Stage2.Place ℚ_[7])) :
    ∃ (L : List (Disk11 × ℤ_[7] × ℤ_[7])) (f : (Stage2.QfFuncField ℚ_[7])ˣ),
      (∀ t ∈ L, t.1 ∈ quad.toFinset) ∧
      Disjoint (tinyDiv L).support S ∧
      659 • D.1 = tinyDiv L + Stage2.divFuncRaw f := by
  obtain ⟨m0, hm0⟩ := exists_param_avoiding quad.q0 S
  obtain ⟨m1, hm1⟩ := exists_param_avoiding quad.q1 S
  obtain ⟨m2, hm2⟩ := exists_param_avoiding quad.q2 S
  obtain ⟨r0, hr0⟩ := exists_param_avoiding quad.q3 S
  let xD : Stage2.Pic0 ℚ_[7] := Stage2.mkPic0 D.1 D.2
  have hx_r : ∀ r : ℤ_[7], redPic07 (659 • xD -
      Stage2.mkPic0 (Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r)) 1 -
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r0)) 1)
        (by rw [map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
              Stage2.placeDeg_ptPlace, sub_self])) = 0 := fun r => by
    rw [map_sub, redPic07_659_smul, zero_sub, neg_eq_zero, redPic07, Stage2.specPic0_mkPic0]
    have h0 : Stage2.specDiv ℤ_[7] PadicInt.toZMod
        (Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r)) 1 -
         Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r0)) 1) = 0 := by
      change redDiv7 _ = 0
      rw [map_sub, redDiv7_ptPlace, redDiv7_ptPlace, redPt7_diskParamPt, redPt7_diskParamPt, sub_self]
    rw [mkPic0_congr h0 _ (map_zero Stage2.degDiv), Stage2.mkPic0_eq_zero_iff]
    exact ⟨1, by simp [Stage2.divFuncRaw_one]⟩
  have hex_e : ∀ r : ℤ_[7], ∃ p : ℤ_[7] × ℤ_[7] × ℤ_[7],
      659 • xD - Stage2.mkPic0 (Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r)) 1 -
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r0)) 1)
        (by rw [map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
              Stage2.placeDeg_ptPlace, sub_self]) =
      Stage2.mkPic0 (quad.T012.divQ7 p.1 p.2.1 p.2.2 - quad.T012.divQ7 m0 m1 m2)
        (by rw [map_sub, quad.T012.degDiv_divQ7, quad.T012.degDiv_divQ7, sub_self]) :=
    fun r => (quad.T012.existsUnique_tiny_rep m0 m1 m2 (hx_r r)).exists
  choose e he_spec using hex_e
  -- Injectivity of each of the 4 coordinates `r ↦ (e r)_0, (e r)_1, (e r)_2, r`!
  have he_pic_eq : ∀ r r' : ℤ_[7],
      Stage2.mkPic0 (quad.T012.divQ7 (e r).1 (e r).2.1 (e r).2.2 +
          Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r)) 1 -
        (quad.T012.divQ7 (e r').1 (e r').2.1 (e r').2.2 +
          Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r')) 1))
        (by rw [map_sub, map_add, map_add, quad.T012.degDiv_divQ7, quad.T012.degDiv_divQ7,
              Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
              Stage2.placeDeg_ptPlace]; ring) = 0 := by
    intro r r'
    have h1 := he_spec r; have h2 := he_spec r'
    have hdiff := (sub_eq_iff_eq_add.mp h1).symm.trans (sub_eq_iff_eq_add.mp h2)
    have hsub0 := sub_eq_zero.mpr hdiff
    rw [← Stage2.mkPic0_add, ← Stage2.mkPic0_add, ← Stage2.mkPic0_sub] at hsub0
    exact (mkPic0_congr (by abel) _ _).trans hsub0
  have hinj0 : Function.Injective (fun r : ℤ_[7] => (e r).1) := by
    intro r r' h0
    have h1 := he_pic_eq r r'
    have hdiv : quad.T012.divQ7 (e r).1 (e r).2.1 (e r).2.2 +
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r)) 1 -
        (quad.T012.divQ7 (e r').1 (e r').2.1 (e r').2.2 +
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r')) 1) =
        quad.T123.divQ7 (e r).2.1 (e r).2.2 r - quad.T123.divQ7 (e r').2.1 (e r').2.2 r' := by
      simp only [DiskTriple.divQ7, DiskQuad.T012, DiskQuad.T123, h0]; abel
    have hmk : Stage2.mkPic0 (quad.T123.divQ7 (e r).2.1 (e r).2.2 r - quad.T123.divQ7 0 0 0)
        (by rw [map_sub, quad.T123.degDiv_divQ7, quad.T123.degDiv_divQ7, sub_self]) =
        Stage2.mkPic0 (quad.T123.divQ7 (e r').2.1 (e r').2.2 r' - quad.T123.divQ7 0 0 0)
        (by rw [map_sub, quad.T123.degDiv_divQ7, quad.T123.degDiv_divQ7, sub_self]) := by
      rw [← sub_eq_zero, ← Stage2.mkPic0_sub]
      exact (mkPic0_congr (by rw [hdiv]; abel) _ _).trans h1
    exact congrArg (fun p : ℤ_[7] × ℤ_[7] × ℤ_[7] => p.2.2) (diskTriple_tiny_rep_inj quad.T123 hmk)
  have hinj1 : Function.Injective (fun r : ℤ_[7] => (e r).2.1) := by
    intro r r' h0
    have h1 := he_pic_eq r r'
    have hdiv : quad.T012.divQ7 (e r).1 (e r).2.1 (e r).2.2 +
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r)) 1 -
        (quad.T012.divQ7 (e r').1 (e r').2.1 (e r').2.2 +
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r')) 1) =
        quad.T023.divQ7 (e r).1 (e r).2.2 r - quad.T023.divQ7 (e r').1 (e r').2.2 r' := by
      simp only [DiskTriple.divQ7, DiskQuad.T012, DiskQuad.T023, h0]; abel
    have hmk : Stage2.mkPic0 (quad.T023.divQ7 (e r).1 (e r).2.2 r - quad.T023.divQ7 0 0 0)
        (by rw [map_sub, quad.T023.degDiv_divQ7, quad.T023.degDiv_divQ7, sub_self]) =
        Stage2.mkPic0 (quad.T023.divQ7 (e r').1 (e r').2.2 r' - quad.T023.divQ7 0 0 0)
        (by rw [map_sub, quad.T023.degDiv_divQ7, quad.T023.degDiv_divQ7, sub_self]) := by
      rw [← sub_eq_zero, ← Stage2.mkPic0_sub]
      exact (mkPic0_congr (by rw [hdiv]; abel) _ _).trans h1
    exact congrArg (fun p : ℤ_[7] × ℤ_[7] × ℤ_[7] => p.2.2) (diskTriple_tiny_rep_inj quad.T023 hmk)
  have hinj2 : Function.Injective (fun r : ℤ_[7] => (e r).2.2) := by
    intro r r' h0
    have h1 := he_pic_eq r r'
    have hdiv : quad.T012.divQ7 (e r).1 (e r).2.1 (e r).2.2 +
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r)) 1 -
        (quad.T012.divQ7 (e r').1 (e r').2.1 (e r').2.2 +
        Finsupp.single (Stage2.ptPlace (diskParamPt quad.q3 r')) 1) =
        quad.T013.divQ7 (e r).1 (e r).2.1 r - quad.T013.divQ7 (e r').1 (e r').2.1 r' := by
      simp only [DiskTriple.divQ7, DiskQuad.T012, DiskQuad.T013, h0]; abel
    have hmk : Stage2.mkPic0 (quad.T013.divQ7 (e r).1 (e r).2.1 r - quad.T013.divQ7 0 0 0)
        (by rw [map_sub, quad.T013.degDiv_divQ7, quad.T013.degDiv_divQ7, sub_self]) =
        Stage2.mkPic0 (quad.T013.divQ7 (e r').1 (e r').2.1 r' - quad.T013.divQ7 0 0 0)
        (by rw [map_sub, quad.T013.degDiv_divQ7, quad.T013.degDiv_divQ7, sub_self]) := by
      rw [← sub_eq_zero, ← Stage2.mkPic0_sub]
      exact (mkPic0_congr (by rw [hdiv]; abel) _ _).trans h1
    exact congrArg (fun p : ℤ_[7] × ℤ_[7] × ℤ_[7] => p.2.2) (diskTriple_tiny_rep_inj quad.T013 hmk)
  -- By pigeonhole over `n : Fin (4 * S.card + 1)`, pick `n` where NONE of the 4 points hits `S`!
  have hex_good : ∃ n : ℕ,
      Stage2.ptPlace (diskParamPt quad.q0 (e (n : ℤ_[7])).1) ∉ S ∧
      Stage2.ptPlace (diskParamPt quad.q1 (e (n : ℤ_[7])).2.1) ∉ S ∧
      Stage2.ptPlace (diskParamPt quad.q2 (e (n : ℤ_[7])).2.2) ∉ S ∧
      Stage2.ptPlace (diskParamPt quad.q3 (n : ℤ_[7])) ∉ S := by
    let N := 4 * S.card + 1
    let g0 : ℕ → Stage2.Place ℚ_[7] := fun n => Stage2.ptPlace (diskParamPt quad.q0 (e (n : ℤ_[7])).1)
    let g1 : ℕ → Stage2.Place ℚ_[7] := fun n => Stage2.ptPlace (diskParamPt quad.q1 (e (n : ℤ_[7])).2.1)
    let g2 : ℕ → Stage2.Place ℚ_[7] := fun n => Stage2.ptPlace (diskParamPt quad.q2 (e (n : ℤ_[7])).2.2)
    let g3 : ℕ → Stage2.Place ℚ_[7] := fun n => Stage2.ptPlace (diskParamPt quad.q3 (n : ℤ_[7]))
    have hg0 : Function.Injective g0 := fun a b h => Nat.cast_injective (hinj0 (ptPlace_diskParamPt_inj h).2)
    have hg1 : Function.Injective g1 := fun a b h => Nat.cast_injective (hinj1 (ptPlace_diskParamPt_inj h).2)
    have hg2 : Function.Injective g2 := fun a b h => Nat.cast_injective (hinj2 (ptPlace_diskParamPt_inj h).2)
    have hg3 : Function.Injective g3 := fun a b h => Nat.cast_injective (ptPlace_diskParamPt_inj h).2
    have hcard_le : ∀ (g : ℕ → Stage2.Place ℚ_[7]), Function.Injective g →
        ((Finset.range N).filter (fun n => g n ∈ S)).card ≤ S.card := fun g hg => by
      have hsub : ((Finset.range N).filter (fun n => g n ∈ S)).image g ⊆ S := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hg] at hc
    by_contra hnone; push Not at hnone
    have hcov : Finset.range N ⊆
        ((Finset.range N).filter (fun n => g0 n ∈ S)) ∪
        ((Finset.range N).filter (fun n => g1 n ∈ S)) ∪
        ((Finset.range N).filter (fun n => g2 n ∈ S)) ∪
        ((Finset.range N).filter (fun n => g3 n ∈ S)) := by
      intro n hn
      by_cases h0 : g0 n ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h0⟩)))
      · by_cases h1 : g1 n ∈ S
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h1⟩)))
        · by_cases h2 : g2 n ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hnone n h0 h1 h2⟩)
    have hle := Finset.card_le_card hcov
    rw [Finset.card_range] at hle
    have hu1 := Finset.card_union_le (((Finset.range N).filter (fun n => g0 n ∈ S)) ∪
        ((Finset.range N).filter (fun n => g1 n ∈ S)) ∪ ((Finset.range N).filter (fun n => g2 n ∈ S)))
        ((Finset.range N).filter (fun n => g3 n ∈ S))
    have hu2 := Finset.card_union_le (((Finset.range N).filter (fun n => g0 n ∈ S)) ∪
        ((Finset.range N).filter (fun n => g1 n ∈ S))) ((Finset.range N).filter (fun n => g2 n ∈ S))
    have hu3 := Finset.card_union_le ((Finset.range N).filter (fun n => g0 n ∈ S))
        ((Finset.range N).filter (fun n => g1 n ∈ S))
    have c0 := hcard_le g0 hg0; have c1 := hcard_le g1 hg1; have c2 := hcard_le g2 hg2; have c3 := hcard_le g3 hg3
    omega
  obtain ⟨n, hn0, hn1, hn2, hn3⟩ := hex_good
  let r : ℤ_[7] := (n : ℤ_[7])
  let L : List (Disk11 × ℤ_[7] × ℤ_[7]) :=
    [(quad.q0, (e r).1, m0), (quad.q1, (e r).2.1, m1), (quad.q2, (e r).2.2, m2), (quad.q3, r, r0)]
  have hL_pic : 659 • xD = Stage2.mkPic0 (tinyDiv L) (degDiv_tinyDiv L) := by
    have h1 := he_spec r
    have h2 := sub_eq_iff_eq_add.mp h1
    rw [h2, ← Stage2.mkPic0_add]
    refine mkPic0_congr ?_ _ _
    simp only [L, DiskTriple.divQ7, DiskQuad.T012, tinyDiv, add_zero]; abel
  have hmk0 : Stage2.mkPic0 (659 • D.1 - tinyDiv L)
      (by rw [map_sub, map_nsmul, D.2, degDiv_tinyDiv]; simp) = 0 := by
    rw [Stage2.mkPic0_sub (by rw [map_nsmul, D.2, smul_zero]) (degDiv_tinyDiv L),
      ← mkPic0_nsmul D.1 D.2 659, hL_pic, sub_self]
  obtain ⟨f, hf⟩ := (Stage2.mkPic0_eq_zero_iff _).mp hmk0
  refine ⟨L, f, ?_, ?_, ?_⟩
  · intro t ht
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [DiskQuad.toFinset]
  · rw [Finset.disjoint_left]
    intro p hp hpS
    rcases tinyDiv_support_subset L p hp with ⟨t, ht, rfl | rfl⟩ <;>
    · simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · first | exact hn0 hpS | exact hm0 hpS
      · first | exact hn1 hpS | exact hm1 hpS
      · first | exact hn2 hpS | exact hm2 hpS
      · first | exact hn3 hpS | exact hr0 hpS
  · exact sub_eq_iff_eq_add'.mp hf.symm

/-! ## Section 4: 7-Adic Coleman-Gross Local Height Pairing `h7LocQ7` and `h7Loc` -/

/-- Raw 659-multiple height pairing formula over `ℚ_[7]`. -/
noncomputable def h7Raw (D : Stage2.Div0 ℚ_[7])
    (L_D L_E : List (Disk11 × ℤ_[7] × ℤ_[7]))
    (hdisj : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
    (f_D g_E : (Stage2.QfFuncField ℚ_[7])ˣ) : ℤ_[7] :=
  inv659Z7 ^ 2 *
    (pairTinyList L_D L_E hdisj +
     log7 (Stage2.evalDiv f_D (tinyDiv L_E)) +
     (659 : ℤ_[7]) * log7 (Stage2.evalDiv g_E D.1))

private theorem support_sub_subset {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (A B : Stage2.Div F) :
    (A - B).support ⊆ A.support ∪ B.support := by
  intro v hv
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
  by_contra hnot
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
  rw [hnot.1, hnot.2, sub_self] at hv; exact hv rfl

private theorem support_nsmul_subset {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (n : ℕ) (A : Stage2.Div F) :
    (n • A).support ⊆ A.support := by
  intro v hv
  rw [Finsupp.mem_support_iff, Finsupp.smul_apply] at hv
  rw [Finsupp.mem_support_iff]
  intro h0; rw [h0, smul_zero] at hv; exact hv rfl

/-- Core symmetry of `h7Raw` via `pairTinyList_symm` and `Stage2.weil_reciprocity`. -/
theorem h7Raw_symm {D E : Stage2.Div0 ℚ_[7]}
    (hDE : Disjoint D.1.support E.1.support)
    {L_D L_E : List (Disk11 × ℤ_[7] × ℤ_[7])}
    (hdisj : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
    (hLD_E : Disjoint (tinyDiv L_D).support E.1.support)
    (hLE_D : Disjoint (tinyDiv L_E).support D.1.support)
    {f_D g_E : (Stage2.QfFuncField ℚ_[7])ˣ}
    (hf : 659 • D.1 = tinyDiv L_D + Stage2.divFuncRaw f_D)
    (hg : 659 • E.1 = tinyDiv L_E + Stage2.divFuncRaw g_E) :
    h7Raw D L_D L_E hdisj f_D g_E =
      h7Raw E L_E L_D (fun t₂ ht₂ t₁ ht₁ => (hdisj t₁ ht₁ t₂ ht₂).symm) g_E f_D := by
  unfold h7Raw
  have hf_eq : Stage2.divFuncRaw f_D = 659 • D.1 - tinyDiv L_D := eq_sub_of_add_eq' hf.symm
  have hg_eq : Stage2.divFuncRaw g_E = 659 • E.1 - tinyDiv L_E := eq_sub_of_add_eq' hg.symm
  have hdisj_LD_LE : Disjoint (tinyDiv L_D).support (tinyDiv L_E).support := disjoint_tinyDiv_support hdisj
  have hdisj_fg : Disjoint (Stage2.divFuncRaw f_D).support (Stage2.divFuncRaw g_E).support := by
    rw [hf_eq, hg_eq]
    refine Disjoint.mono (support_sub_subset _ _) (support_sub_subset _ _) ?_
    refine Disjoint.mono (Finset.union_subset_union_left (support_nsmul_subset 659 D.1))
      (Finset.union_subset_union_left (support_nsmul_subset 659 E.1)) ?_
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hDE, hLE_D.symm⟩, ⟨hLD_E, hdisj_LD_LE⟩⟩
  have hdisj_g_LD : Disjoint (Stage2.divFuncRaw g_E).support (tinyDiv L_D).support := by
    rw [hg_eq]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 E.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨hLD_E.symm, hdisj_LD_LE.symm⟩
  have hdisj_f_LE : Disjoint (Stage2.divFuncRaw f_D).support (tinyDiv L_E).support := by
    rw [hf_eq]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 D.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨hLE_D.symm, hdisj_LD_LE⟩
  have hdisj_g_D : Disjoint (Stage2.divFuncRaw g_E).support D.1.support := by
    rw [hg_eq]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 E.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨hDE.symm, hLE_D⟩
  have hdisj_f_E : Disjoint (Stage2.divFuncRaw f_D).support E.1.support := by
    rw [hf_eq]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 D.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨hDE, hLD_E⟩
  have hord : ∀ (u : (Stage2.QfFuncField ℚ_[7])ˣ) {A : Stage2.Div ℚ_[7]},
      Disjoint (Stage2.divFuncRaw u).support A.support → ∀ v ∈ A.support, Stage2.ordAt v u = 0 :=
    fun u _ hd v hv => by simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd hv)
  have hgD : (659 : ℤ_[7]) * log7 (Stage2.evalDiv g_E D.1) =
      log7 (Stage2.evalDiv g_E (tinyDiv L_D)) + log7 (Stage2.evalDiv g_E (Stage2.divFuncRaw f_D)) := by
    have h1 : Stage2.evalDiv g_E (659 • D.1) =
        Stage2.evalDiv g_E (tinyDiv L_D) * Stage2.evalDiv g_E (Stage2.divFuncRaw f_D) := by
      rw [hf, Stage2.evalDiv_add g_E (hord g_E hdisj_g_LD) (hord g_E hdisj_fg.symm)]
    have h2 : Stage2.evalDiv g_E (659 • D.1) = (Stage2.evalDiv g_E D.1) ^ (659 : ℕ) := by
      have hsm : (659 : ℕ) • D.1 = ((659 : ℕ) : ℤ) • D.1 := (natCast_zsmul D.1 659).symm
      rw [hsm, Stage2.evalDiv_zsmul g_E ((659 : ℕ) : ℤ) (hord g_E hdisj_g_D), zpow_natCast]
    have h3 := congrArg log7 (h2.symm.trans h1)
    rw [log7_pow (evalDiv_ne_zero_of_disj g_E hdisj_g_D),
      log7_mul (evalDiv_ne_zero_of_disj g_E hdisj_g_LD) (evalDiv_ne_zero_of_disj g_E hdisj_fg.symm)] at h3
    exact h3
  have hfE : (659 : ℤ_[7]) * log7 (Stage2.evalDiv f_D E.1) =
      log7 (Stage2.evalDiv f_D (tinyDiv L_E)) + log7 (Stage2.evalDiv f_D (Stage2.divFuncRaw g_E)) := by
    have h1 : Stage2.evalDiv f_D (659 • E.1) =
        Stage2.evalDiv f_D (tinyDiv L_E) * Stage2.evalDiv f_D (Stage2.divFuncRaw g_E) := by
      rw [hg, Stage2.evalDiv_add f_D (hord f_D hdisj_f_LE) (hord f_D hdisj_fg)]
    have h2 : Stage2.evalDiv f_D (659 • E.1) = (Stage2.evalDiv f_D E.1) ^ (659 : ℕ) := by
      have hsm : (659 : ℕ) • E.1 = ((659 : ℕ) : ℤ) • E.1 := (natCast_zsmul E.1 659).symm
      rw [hsm, Stage2.evalDiv_zsmul f_D ((659 : ℕ) : ℤ) (hord f_D hdisj_f_E), zpow_natCast]
    have h3 := congrArg log7 (h2.symm.trans h1)
    rw [log7_pow (evalDiv_ne_zero_of_disj f_D hdisj_f_E),
      log7_mul (evalDiv_ne_zero_of_disj f_D hdisj_f_LE) (evalDiv_ne_zero_of_disj f_D hdisj_fg)] at h3
    exact h3
  have hweil : Stage2.evalDiv f_D (Stage2.divFuncRaw g_E) = Stage2.evalDiv g_E (Stage2.divFuncRaw f_D) :=
    Stage2.weil_reciprocity hdisj_fg
  rw [pairTinyList_symm L_D L_E hdisj, hgD, ← hweil]
  congr 1; linear_combination -hfE

/-- Invariance of `h7Raw` when changing `(L_D, f_D)` with `L_E` fixed (via `pairTinyList_divFunc_eq_log7`). -/
theorem h7Raw_eq_left {D : Stage2.Div0 ℚ_[7]}
    {L_D L_D' L_E : List (Disk11 × ℤ_[7] × ℤ_[7])}
    (h1 : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
    (h2 : ∀ t₁ ∈ L_D', ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
    (hLE_D : Disjoint (tinyDiv L_E).support D.1.support)
    {f_D f_D' g_E : (Stage2.QfFuncField ℚ_[7])ˣ}
    (hf1 : 659 • D.1 = tinyDiv L_D + Stage2.divFuncRaw f_D)
    (hf2 : 659 • D.1 = tinyDiv L_D' + Stage2.divFuncRaw f_D') :
    h7Raw D L_D L_E h1 f_D g_E = h7Raw D L_D' L_E h2 f_D' g_E := by
  unfold h7Raw
  have hdiff : tinyDiv (L_D ++ tinyNeg L_D') = Stage2.divFuncRaw (f_D' / f_D) := by
    rw [tinyDiv_append, tinyDiv_tinyNeg, divFuncRaw_div, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]
    rw [← hf1, add_comm (Stage2.divFuncRaw f_D'), ← hf2]
  have hdisj_diff : ∀ t₁ ∈ L_D ++ tinyNeg L_D', ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 := by
    intro t₁ ht₁ t₂ ht₂
    rcases List.mem_append.mp ht₁ with ha | hb
    · exact h1 t₁ ha t₂ ht₂
    · exact h2 (t₁.1, t₁.2.2, t₁.2.1) (mem_tinyNeg_iff.mp hb) t₂ ht₂
  have hex := pairTinyList_divFunc_eq_log7 (L_D ++ tinyNeg L_D') L_E hdisj_diff (f_D' / f_D) hdiff
  rw [pairTinyList_append_left, pairTinyList_tinyNeg_left] at hex
  have hord : ∀ (u : (Stage2.QfFuncField ℚ_[7])ˣ) (L : List (Disk11 × ℤ_[7] × ℤ_[7])),
      (∀ t₁ ∈ L, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1) → 659 • D.1 = tinyDiv L + Stage2.divFuncRaw u →
      Disjoint (Stage2.divFuncRaw u).support (tinyDiv L_E).support := by
    intro u L hL hu
    have hu_eq : Stage2.divFuncRaw u = 659 • D.1 - tinyDiv L := eq_sub_of_add_eq' hu.symm
    rw [hu_eq]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 D.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨hLE_D.symm, disjoint_tinyDiv_support hL⟩
  have hd1 := hord f_D L_D h1 hf1
  have hd2 := hord f_D' L_D' h2 hf2
  have hord_fn : ∀ (u : (Stage2.QfFuncField ℚ_[7])ˣ), Disjoint (Stage2.divFuncRaw u).support (tinyDiv L_E).support →
      ∀ v ∈ (tinyDiv L_E).support, Stage2.ordAt v u = 0 := fun u hd v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd hv)
  have hinv_ord : ∀ v ∈ (tinyDiv L_E).support, Stage2.ordAt v f_D⁻¹ = 0 := fun v hv => by
    rw [Stage2.ordAt_inv, hord_fn f_D hd1 v hv, neg_zero]
  have hev_div : Stage2.evalDiv (f_D' / f_D) (tinyDiv L_E) =
      Stage2.evalDiv f_D' (tinyDiv L_E) / Stage2.evalDiv f_D (tinyDiv L_E) := by
    rw [div_eq_mul_inv, Stage2.evalDiv_mul f_D' f_D⁻¹ (hord_fn f_D' hd2) hinv_ord]
    have hinv_ev : Stage2.evalDiv f_D⁻¹ (tinyDiv L_E) = (Stage2.evalDiv f_D (tinyDiv L_E))⁻¹ := by
      have hm := Stage2.evalDiv_mul f_D f_D⁻¹ (hord_fn f_D hd1) hinv_ord
      rw [mul_inv_cancel, evalDiv_one] at hm
      exact eq_inv_of_mul_eq_one_right hm.symm
    rw [hinv_ev, div_eq_mul_inv]
  rw [hev_div, log7_div (evalDiv_ne_zero_of_disj f_D' hd2) (evalDiv_ne_zero_of_disj f_D hd1)] at hex
  congr 1; linear_combination hex

/-- Invariance of `h7Raw` when changing `(L_E, g_E)` with `L_D` fixed. -/
theorem h7Raw_eq_right {D E : Stage2.Div0 ℚ_[7]}
    (hDE : Disjoint D.1.support E.1.support)
    {L_D L_E L_E' : List (Disk11 × ℤ_[7] × ℤ_[7])}
    (h1 : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
    (h2 : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E', t₂.1 ≠ t₁.1)
    (hLD_E : Disjoint (tinyDiv L_D).support E.1.support)
    (hLE_D : Disjoint (tinyDiv L_E).support D.1.support)
    (hLE'_D : Disjoint (tinyDiv L_E').support D.1.support)
    {f_D g_E g_E' : (Stage2.QfFuncField ℚ_[7])ˣ}
    (hf : 659 • D.1 = tinyDiv L_D + Stage2.divFuncRaw f_D)
    (hg1 : 659 • E.1 = tinyDiv L_E + Stage2.divFuncRaw g_E)
    (hg2 : 659 • E.1 = tinyDiv L_E' + Stage2.divFuncRaw g_E') :
    h7Raw D L_D L_E h1 f_D g_E = h7Raw D L_D L_E' h2 f_D g_E' := by
  rw [h7Raw_symm hDE h1 hLD_E hLE_D hf hg1, h7Raw_symm hDE h2 hLD_E hLE'_D hf hg2]
  exact h7Raw_eq_left _ _ hLD_E hg1 hg2

/-- **The 7-adic Coleman-Gross local height pairing on disjoint `Div0 ℚ_[7]`**. -/
noncomputable def h7LocQ7 (D E : Stage2.Div0 ℚ_[7]) : ℤ_[7] :=
  if _ : Disjoint D.1.support E.1.support then
    let exD := quadA.exists_avoiding_tiny_decomp D E.1.support
    let exE := quadB.exists_avoiding_tiny_decomp E D.1.support
    let L_D := Classical.choose exD
    let f_D := Classical.choose (Classical.choose_spec exD)
    let L_E := Classical.choose exE
    let g_E := Classical.choose (Classical.choose_spec exE)
    have hdisj : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quadA_quadB
        ((Classical.choose_spec (Classical.choose_spec exD)).1 t₁ ht₁)
        (heq ▸ (Classical.choose_spec (Classical.choose_spec exE)).1 t₂ ht₂)
    h7Raw D L_D L_E hdisj f_D g_E
  else 0

/-- Evaluation of `h7LocQ7` from ANY avoiding decomposition where `L_D` avoids `quadB`. -/
theorem h7LocQ7_eq_h7Raw_of_disj_quadB {D E : Stage2.Div0 ℚ_[7]}
    (hDE : Disjoint D.1.support E.1.support)
    {L_D L_E : List (Disk11 × ℤ_[7] × ℤ_[7])}
    (hdisj : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1)
    (hD_notB : ∀ t₁ ∈ L_D, t₁.1 ∉ quadB.toFinset)
    (hLD_E : Disjoint (tinyDiv L_D).support E.1.support)
    (hLE_D : Disjoint (tinyDiv L_E).support D.1.support)
    {f_D g_E : (Stage2.QfFuncField ℚ_[7])ˣ}
    (hf : 659 • D.1 = tinyDiv L_D + Stage2.divFuncRaw f_D)
    (hg : 659 • E.1 = tinyDiv L_E + Stage2.divFuncRaw g_E) :
    h7LocQ7 D E = h7Raw D L_D L_E hdisj f_D g_E := by
  unfold h7LocQ7
  rw [dite_eq_left_iff.mpr (fun hn => (hn hDE).elim)]
  set exD := quadA.exists_avoiding_tiny_decomp D E.1.support
  set exE := quadB.exists_avoiding_tiny_decomp E D.1.support
  set L_DA := Classical.choose exD
  set f_DA := Classical.choose (Classical.choose_spec exD)
  set L_EB := Classical.choose exE
  set g_EB := Classical.choose (Classical.choose_spec exE)
  have hspecD := Classical.choose_spec (Classical.choose_spec exD)
  have hspecE := Classical.choose_spec (Classical.choose_spec exE)
  have hD_EB : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_EB, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
    hD_notB t₁ ht₁ (heq ▸ hspecE.1 t₂ ht₂)
  have hDA_EB : ∀ t₁ ∈ L_DA, ∀ t₂ ∈ L_EB, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
    Finset.disjoint_left.mp disjoint_quadA_quadB (hspecD.1 t₁ ht₁) (heq ▸ hspecE.1 t₂ ht₂)
  have hstep1 : h7Raw D L_DA L_EB hDA_EB f_DA g_EB = h7Raw D L_D L_EB hD_EB f_D g_EB :=
    h7Raw_eq_left hDA_EB hD_EB hspecE.2.1 hspecD.2.2 hf
  have hstep2 : h7Raw D L_D L_EB hD_EB f_D g_EB = h7Raw D L_D L_E hdisj f_D g_E :=
    h7Raw_eq_right hDE hD_EB hdisj hLD_E hspecE.2.1 hLE_D hf hspecE.2.2 hg
  exact hstep1.trans hstep2

/-- **Axiom 1 (Symmetry)**: `h7LocQ7 D E = h7LocQ7 E D` for all `D, E : Div0 ℚ_[7]`. -/
theorem h7LocQ7_symm (D E : Stage2.Div0 ℚ_[7]) : h7LocQ7 D E = h7LocQ7 E D := by
  by_cases hDE : Disjoint D.1.support E.1.support
  · obtain ⟨L_DA, f_DA, hDA_q, hDA_E, hf_DA⟩ := quadA.exists_avoiding_tiny_decomp D E.1.support
    obtain ⟨L_EB, g_EB, hEB_q, hEB_D, hg_EB⟩ := quadB.exists_avoiding_tiny_decomp E D.1.support
    obtain ⟨L_EA, g_EA, hEA_q, hEA_D, hg_EA⟩ := quadA.exists_avoiding_tiny_decomp E D.1.support
    obtain ⟨L_DB, f_DB, hDB_q, hDB_E, hf_DB⟩ := quadB.exists_avoiding_tiny_decomp D E.1.support
    obtain ⟨L_E1, g_E1, hE1_q, hE1_D, hg_E1⟩ := quad1.exists_avoiding_tiny_decomp E D.1.support
    obtain ⟨L_D2, f_D2, hD2_q, hD2_E, hf_D2⟩ := quad2.exists_avoiding_tiny_decomp D E.1.support
    obtain ⟨L_E3, g_E3, hE3_q, hE3_D, hg_E3⟩ := quad3.exists_avoiding_tiny_decomp E D.1.support
    have hdisj_AB : ∀ t₁ ∈ L_DA, ∀ t₂ ∈ L_EB, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quadA_quadB (hDA_q t₁ ht₁) (heq ▸ hEB_q t₂ ht₂)
    have hdisj_BA : ∀ t₁ ∈ L_EB, ∀ t₂ ∈ L_DA, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ => (hdisj_AB t₂ ht₂ t₁ ht₁).symm
    have hdisj_1A : ∀ t₁ ∈ L_E1, ∀ t₂ ∈ L_DA, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quad1_quadA (hE1_q t₁ ht₁) (heq ▸ hDA_q t₂ ht₂)
    have hdisj_12 : ∀ t₁ ∈ L_E1, ∀ t₂ ∈ L_D2, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quad1_quad2 (hE1_q t₁ ht₁) (heq ▸ hD2_q t₂ ht₂)
    have hdisj_32 : ∀ t₁ ∈ L_E3, ∀ t₂ ∈ L_D2, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quad3_quad2 (hE3_q t₁ ht₁) (heq ▸ hD2_q t₂ ht₂)
    have hdisj_3B : ∀ t₁ ∈ L_E3, ∀ t₂ ∈ L_DB, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quad3_quadB (hE3_q t₁ ht₁) (heq ▸ hDB_q t₂ ht₂)
    have hdisj_EADB : ∀ t₁ ∈ L_EA, ∀ t₂ ∈ L_DB, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quadA_quadB (hEA_q t₁ ht₁) (heq ▸ hDB_q t₂ ht₂)
    have hL : h7LocQ7 D E = h7Raw D L_DA L_EB hdisj_AB f_DA g_EB :=
      h7LocQ7_eq_h7Raw_of_disj_quadB hDE hdisj_AB
        (fun t ht => Finset.disjoint_left.mp disjoint_quadA_quadB (hDA_q t ht)) hDA_E hEB_D hf_DA hg_EB
    have hR : h7LocQ7 E D = h7Raw E L_EA L_DB hdisj_EADB g_EA f_DB :=
      h7LocQ7_eq_h7Raw_of_disj_quadB hDE.symm hdisj_EADB
        (fun t ht => Finset.disjoint_left.mp disjoint_quadA_quadB (hEA_q t ht)) hEA_D hDB_E hg_EA hf_DB
    rw [hL, hR]
    calc h7Raw D L_DA L_EB hdisj_AB f_DA g_EB
        = h7Raw E L_EB L_DA hdisj_BA g_EB f_DA := h7Raw_symm hDE hdisj_AB hDA_E hEB_D hf_DA hg_EB
      _ = h7Raw E L_E1 L_DA hdisj_1A g_E1 f_DA := h7Raw_eq_left hdisj_BA hdisj_1A hDA_E hg_EB hg_E1
      _ = h7Raw E L_E1 L_D2 hdisj_12 g_E1 f_D2 := h7Raw_eq_right hDE.symm hdisj_1A hdisj_12 hE1_D hDA_E hD2_E hg_E1 hf_DA hf_D2
      _ = h7Raw E L_E3 L_D2 hdisj_32 g_E3 f_D2 := h7Raw_eq_left hdisj_12 hdisj_32 hD2_E hg_E1 hg_E3
      _ = h7Raw E L_E3 L_DB hdisj_3B g_E3 f_DB := h7Raw_eq_right hDE.symm hdisj_32 hdisj_3B hE3_D hD2_E hDB_E hg_E3 hf_D2 hf_DB
      _ = h7Raw E L_EA L_DB hdisj_EADB g_EA f_DB := h7Raw_eq_left hdisj_3B hdisj_EADB hDB_E hg_E3 hg_EA
  · have hED : ¬ Disjoint E.1.support D.1.support := fun h => hDE h.symm
    unfold h7LocQ7
    rw [dite_eq_right_iff.mpr (fun h => (hDE h).elim), dite_eq_right_iff.mpr (fun h => (hED h).elim)]

/-- **Axiom 2a (Left Additivity)**: `h7LocQ7 (D₁ + D₂) E = h7LocQ7 D₁ E + h7LocQ7 D₂ E` for disjoint divisors. -/
theorem h7LocQ7_add_left {D₁ D₂ E : Stage2.Div0 ℚ_[7]}
    (h1 : Disjoint D₁.1.support E.1.support) (h2 : Disjoint D₂.1.support E.1.support) :
    h7LocQ7 (D₁ + D₂) E = h7LocQ7 D₁ E + h7LocQ7 D₂ E := by
  have h12 : Disjoint (D₁ + D₂).1.support E.1.support :=
    Disjoint.mono_left (Finsupp.support_add) (Finset.disjoint_union_left.mpr ⟨h1, h2⟩)
  obtain ⟨L1, f1, hL1_q, hL1_E, hf1⟩ := quadA.exists_avoiding_tiny_decomp D₁ E.1.support
  obtain ⟨L2, f2, hL2_q, hL2_E, hf2⟩ := quadA.exists_avoiding_tiny_decomp D₂ E.1.support
  obtain ⟨LE, gE, hLE_q, hLE_12, hgE⟩ := quadB.exists_avoiding_tiny_decomp E (D₁.1.support ∪ D₂.1.support)
  have hLE_1 : Disjoint (tinyDiv LE).support D₁.1.support :=
    Disjoint.mono_right Finset.subset_union_left hLE_12
  have hLE_2 : Disjoint (tinyDiv LE).support D₂.1.support :=
    Disjoint.mono_right Finset.subset_union_right hLE_12
  have hLE_sum : Disjoint (tinyDiv LE).support (D₁ + D₂).1.support :=
    Disjoint.mono_right Finsupp.support_add hLE_12
  have hL12_E : Disjoint (tinyDiv (L1 ++ L2)).support E.1.support := by
    rw [tinyDiv_append]
    exact Disjoint.mono_left Finsupp.support_add (Finset.disjoint_union_left.mpr ⟨hL1_E, hL2_E⟩)
  have hdisj1 : ∀ t₁ ∈ L1, ∀ t₂ ∈ LE, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
    Finset.disjoint_left.mp disjoint_quadA_quadB (hL1_q t₁ ht₁) (heq ▸ hLE_q t₂ ht₂)
  have hdisj2 : ∀ t₁ ∈ L2, ∀ t₂ ∈ LE, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
    Finset.disjoint_left.mp disjoint_quadA_quadB (hL2_q t₁ ht₁) (heq ▸ hLE_q t₂ ht₂)
  have hdisj12 : ∀ t₁ ∈ L1 ++ L2, ∀ t₂ ∈ LE, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ =>
    (List.mem_append.mp ht₁).elim (fun h => hdisj1 t₁ h t₂ ht₂) (fun h => hdisj2 t₁ h t₂ ht₂)
  have hf12 : 659 • (D₁ + D₂).1 = tinyDiv (L1 ++ L2) + Stage2.divFuncRaw (f1 * f2) := by
    change 659 • (D₁.1 + D₂.1) = _
    rw [smul_add, hf1, hf2, tinyDiv_append, Stage2.divFuncRaw_mul]; abel
  rw [h7LocQ7_eq_h7Raw_of_disj_quadB h12 hdisj12
      (fun t ht => (List.mem_append.mp ht).elim
        (fun h => Finset.disjoint_left.mp disjoint_quadA_quadB (hL1_q t h))
        (fun h => Finset.disjoint_left.mp disjoint_quadA_quadB (hL2_q t h)))
      hL12_E hLE_sum hf12 hgE,
    h7LocQ7_eq_h7Raw_of_disj_quadB h1 hdisj1
      (fun t ht => Finset.disjoint_left.mp disjoint_quadA_quadB (hL1_q t ht)) hL1_E hLE_1 hf1 hgE,
    h7LocQ7_eq_h7Raw_of_disj_quadB h2 hdisj2
      (fun t ht => Finset.disjoint_left.mp disjoint_quadA_quadB (hL2_q t ht)) hL2_E hLE_2 hf2 hgE]
  unfold h7Raw
  have hdisj_f1 : Disjoint (Stage2.divFuncRaw f1).support (tinyDiv LE).support := by
    rw [eq_sub_of_add_eq' hf1.symm]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 D₁.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨hLE_1.symm, disjoint_tinyDiv_support hdisj1⟩
  have hdisj_f2 : Disjoint (Stage2.divFuncRaw f2).support (tinyDiv LE).support := by
    rw [eq_sub_of_add_eq' hf2.symm]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 D₂.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨hLE_2.symm, disjoint_tinyDiv_support hdisj2⟩
  have hdisj_g1 : Disjoint (Stage2.divFuncRaw gE).support D₁.1.support := by
    rw [eq_sub_of_add_eq' hgE.symm]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 E.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨h1.symm, hLE_1⟩
  have hdisj_g2 : Disjoint (Stage2.divFuncRaw gE).support D₂.1.support := by
    rw [eq_sub_of_add_eq' hgE.symm]
    refine Disjoint.mono_left ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 E.1))) ?_
    rw [Finset.disjoint_union_left]; exact ⟨h2.symm, hLE_2⟩
  have hord : ∀ (u : (Stage2.QfFuncField ℚ_[7])ˣ) {A : Stage2.Div ℚ_[7]},
      Disjoint (Stage2.divFuncRaw u).support A.support → ∀ v ∈ A.support, Stage2.ordAt v u = 0 :=
    fun u _ hd v hv => by simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd hv)
  rw [pairTinyList_append_left,
    Stage2.evalDiv_mul f1 f2 (hord f1 hdisj_f1) (hord f2 hdisj_f2),
    log7_mul (evalDiv_ne_zero_of_disj f1 hdisj_f1) (evalDiv_ne_zero_of_disj f2 hdisj_f2)]
  change inv659Z7 ^ 2 * (_ + (659 : ℤ_[7]) * log7 (Stage2.evalDiv gE (D₁.1 + D₂.1))) = _
  rw [Stage2.evalDiv_add gE (hord gE hdisj_g1) (hord gE hdisj_g2),
    log7_mul (evalDiv_ne_zero_of_disj gE hdisj_g1) (evalDiv_ne_zero_of_disj gE hdisj_g2)]
  ring

/-- **Axiom 2b (Right Additivity)**: `h7LocQ7 D (E₁ + E₂) = h7LocQ7 D E₁ + h7LocQ7 D E₂`. -/
theorem h7LocQ7_add_right {D E₁ E₂ : Stage2.Div0 ℚ_[7]}
    (h1 : Disjoint D.1.support E₁.1.support) (h2 : Disjoint D.1.support E₂.1.support) :
    h7LocQ7 D (E₁ + E₂) = h7LocQ7 D E₁ + h7LocQ7 D E₂ := by
  rw [h7LocQ7_symm, h7LocQ7_add_left h1.symm h2.symm, h7LocQ7_symm E₁ D, h7LocQ7_symm E₂ D]

theorem h7LocQ7_zero_left (E : Stage2.Div0 ℚ_[7]) : h7LocQ7 0 E = 0 := by
  have h := h7LocQ7_add_left (D₁ := 0) (D₂ := 0) (E := E) (by simp) (by simp)
  rw [add_zero] at h; linear_combination -h

theorem h7LocQ7_neg_left {D E : Stage2.Div0 ℚ_[7]} (hDE : Disjoint D.1.support E.1.support) :
    h7LocQ7 (-D) E = -h7LocQ7 D E := by
  have hn : Disjoint (-D).1.support E.1.support := by
    have hs : (-D).1.support = D.1.support := Finsupp.support_neg D.1
    rwa [hs]
  have h := h7LocQ7_add_left hn hDE
  rw [neg_add_cancel, h7LocQ7_zero_left] at h; linear_combination -h

theorem h7LocQ7_sub_left {D₁ D₂ E : Stage2.Div0 ℚ_[7]}
    (h1 : Disjoint D₁.1.support E.1.support) (h2 : Disjoint D₂.1.support E.1.support) :
    h7LocQ7 (D₁ - D₂) E = h7LocQ7 D₁ E - h7LocQ7 D₂ E := by
  have hn : Disjoint (-D₂).1.support E.1.support := by
    have hs : (-D₂).1.support = D₂.1.support := Finsupp.support_neg D₂.1
    rwa [hs]
  rw [sub_eq_add_neg, h7LocQ7_add_left h1 hn, h7LocQ7_neg_left h2, ← sub_eq_add_neg]

/-- **Axiom 3 (Principal Divisor Rule)**: `h7LocQ7 (divFunc f) E = log7 (evalDiv f E.1)`! -/
theorem h7LocQ7_divFunc (f : (Stage2.QfFuncField ℚ_[7])ˣ) (E : Stage2.Div0 ℚ_[7])
    (hdisj : Disjoint (Stage2.divFuncRaw f).support E.1.support) :
    h7LocQ7 (Stage2.divFunc f) E = log7 (Stage2.evalDiv f E.1) := by
  obtain ⟨LE, gE, _, hLE_f, hgE⟩ := quadB.exists_avoiding_tiny_decomp E (Stage2.divFuncRaw f).support
  have hf659 : 659 • (Stage2.divFunc f).1 = tinyDiv [] + Stage2.divFuncRaw (f ^ 659) := by
    change 659 • Stage2.divFuncRaw f = 0 + Stage2.divFuncRaw (f ^ 659)
    rw [zero_add, divFuncRaw_pow]
  have hdisj_nil : ∀ t₁ ∈ ([] : List (Disk11 × ℤ_[7] × ℤ_[7])), ∀ t₂ ∈ LE, t₂.1 ≠ t₁.1 := by simp
  rw [h7LocQ7_eq_h7Raw_of_disj_quadB hdisj hdisj_nil (by simp) (by simp [tinyDiv]) hLE_f hf659 hgE]
  unfold h7Raw
  rw [pairTinyList_nil_left]
  have hdisj_f_g : Disjoint (Stage2.divFuncRaw f).support (Stage2.divFuncRaw gE).support := by
    rw [eq_sub_of_add_eq' hgE.symm]
    refine Disjoint.mono_right ((support_sub_subset _ _).trans (Finset.union_subset_union_left (support_nsmul_subset 659 E.1))) ?_
    rw [Finset.disjoint_union_right]; exact ⟨hdisj, hLE_f.symm⟩
  have hweil : Stage2.evalDiv gE (Stage2.divFuncRaw f) = Stage2.evalDiv f (Stage2.divFuncRaw gE) :=
    Stage2.weil_reciprocity hdisj_f_g.symm
  have hord_f_LE : ∀ v ∈ (tinyDiv LE).support, Stage2.ordAt v f = 0 := fun v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hLE_f.symm hv)
  have hord_f_g : ∀ v ∈ (Stage2.divFuncRaw gE).support, Stage2.ordAt v f = 0 := fun v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj_f_g hv)
  have hord_f_E : ∀ v ∈ E.1.support, Stage2.ordAt v f = 0 := fun v hv => by
    simpa [Stage2.divFuncRaw_apply] using Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)
  have hf_pow_ev : Stage2.evalDiv (f ^ 659) (tinyDiv LE) = (Stage2.evalDiv f (tinyDiv LE)) ^ (659 : ℕ) := by
    have hpow : ∀ n : ℕ, Stage2.evalDiv (f ^ n) (tinyDiv LE) = (Stage2.evalDiv f (tinyDiv LE)) ^ n := by
      intro n; induction n with
      | zero => rw [pow_zero, pow_zero, evalDiv_one]
      | succ k ih =>
        rw [pow_succ, Stage2.evalDiv_mul (f ^ k) f
          (fun v hv => by rw [Stage2.ordAt_pow, hord_f_LE v hv, mul_zero]) hord_f_LE, ih, pow_succ]
    exact hpow 659
  have h659_E : Stage2.evalDiv f (659 • E.1) = (Stage2.evalDiv f E.1) ^ (659 : ℕ) := by
    have hsm : (659 : ℕ) • E.1 = ((659 : ℕ) : ℤ) • E.1 := (natCast_zsmul E.1 659).symm
    rw [hsm, Stage2.evalDiv_zsmul f ((659 : ℕ) : ℤ) hord_f_E, zpow_natCast]
  have hsum : Stage2.evalDiv f (659 • E.1) = Stage2.evalDiv f (tinyDiv LE) * Stage2.evalDiv f (Stage2.divFuncRaw gE) := by
    rw [hgE, Stage2.evalDiv_add f hord_f_LE hord_f_g]
  have hlog_sum := congrArg log7 (h659_E.symm.trans hsum)
  rw [log7_pow (evalDiv_ne_zero_of_disj f hdisj),
    log7_mul (evalDiv_ne_zero_of_disj f hLE_f.symm) (evalDiv_ne_zero_of_disj f hdisj_f_g)] at hlog_sum
  change inv659Z7 ^ 2 * (0 + log7 (Stage2.evalDiv (f ^ 659) (tinyDiv LE)) +
    (659 : ℤ_[7]) * log7 (Stage2.evalDiv gE (Stage2.divFuncRaw f))) = _
  rw [zero_add, hf_pow_ev, log7_pow (evalDiv_ne_zero_of_disj f hLE_f.symm), hweil,
    show ((659 : ℕ) : ℤ_[7]) = (659 : ℤ_[7]) from rfl]
  have hmul : inv659Z7 * (659 : ℤ_[7]) = 1 := by rw [mul_comm]; exact mul_inv659Z7
  calc inv659Z7 ^ 2 * ((659 : ℤ_[7]) * log7 (Stage2.evalDiv f (tinyDiv LE)) +
        (659 : ℤ_[7]) * log7 (Stage2.evalDiv f (Stage2.divFuncRaw gE)))
      = inv659Z7 ^ 2 * ((659 : ℤ_[7]) * ((659 : ℤ_[7]) * log7 (Stage2.evalDiv f E.1))) := by
          rw [← mul_add, ← hlog_sum]; rfl
    _ = (inv659Z7 * 659) ^ 2 * log7 (Stage2.evalDiv f E.1) := by ring
    _ = log7 (Stage2.evalDiv f E.1) := by rw [hmul, one_pow, one_mul]

/-- **Axiom 4 (Tiny-Disk Rule)**: for two tiny divisors on disjoint disks `Q₂ ≠ Q₁`,
`h7LocQ7 ([P(Q₁, m₁)] - [P(Q₁, m₀)]) ([P(Q₂, n₁)] - [P(Q₂, n₀)]) = pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀`! -/
theorem h7LocQ7_tiny_disk (Q₁ : Disk11) (m₁ m₀ : ℤ_[7]) (Q₂ : Disk11) (hne : Q₂ ≠ Q₁) (n₁ n₀ : ℤ_[7]) :
    let D : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(Q₁, m₁, m₀)], degDiv_tinyDiv _⟩
    let E : Stage2.Div0 ℚ_[7] := ⟨tinyDiv [(Q₂, n₁, n₀)], degDiv_tinyDiv _⟩
    h7LocQ7 D E = pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by
  intro D E
  let L_D := tinyRepN 659 [(Q₁, m₁, m₀)]
  let L_E := tinyRepN 659 [(Q₂, n₁, n₀)]
  have hdisj_12 : ∀ t₁ ∈ [(Q₁, m₁, m₀)], ∀ t₂ ∈ [(Q₂, n₁, n₀)], t₂.1 ≠ t₁.1 := by
    intro t₁ ht₁ t₂ ht₂; rw [List.mem_singleton.mp ht₁, List.mem_singleton.mp ht₂]; exact hne
  have hdisj_LE : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_E, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ =>
    hdisj_12 t₁ (mem_tinyRepN_iff ht₁) t₂ (mem_tinyRepN_iff ht₂)
  have hDE : Disjoint D.1.support E.1.support := disjoint_tinyDiv_support hdisj_12
  have hfD : 659 • D.1 = tinyDiv L_D + Stage2.divFuncRaw 1 := by
    rw [Stage2.divFuncRaw_one, add_zero, tinyDiv_tinyRepN]
  have hgE : 659 • E.1 = tinyDiv L_E + Stage2.divFuncRaw 1 := by
    rw [Stage2.divFuncRaw_one, add_zero, tinyDiv_tinyRepN]
  have hLD_E : Disjoint (tinyDiv L_D).support E.1.support := by
    rw [tinyDiv_tinyRepN]; exact Disjoint.mono_left (support_nsmul_subset 659 D.1) hDE
  have hLE_D : Disjoint (tinyDiv L_E).support D.1.support := by
    rw [tinyDiv_tinyRepN]; exact Disjoint.mono_left (support_nsmul_subset 659 E.1) hDE.symm
  have hraw_val : h7Raw D L_D L_E hdisj_LE 1 1 = pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by
    unfold h7Raw
    rw [evalDiv_one, evalDiv_one, log7_one, add_zero, mul_zero, add_zero,
      pairTinyList_tinyRepN_left 659 [(Q₁, m₁, m₀)] L_E (fun t₁ ht₁ t₂ ht₂ => hdisj_12 t₁ ht₁ t₂ (mem_tinyRepN_iff ht₂)),
      pairTinyList_tinyRepN_right 659 [(Q₁, m₁, m₀)] [(Q₂, n₁, n₀)] hdisj_12]
    have hsing : pairTinyList [(Q₁, m₁, m₀)] [(Q₂, n₁, n₀)] hdisj_12 = pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by
      simp [pairTinyList, pairTinySingle]
    rw [hsing, show ((659 : ℕ) : ℤ_[7]) = (659 : ℤ_[7]) from rfl]
    have hmul : inv659Z7 * (659 : ℤ_[7]) = 1 := by rw [mul_comm]; exact mul_inv659Z7
    calc inv659Z7 ^ 2 * ((659 : ℤ_[7]) * ((659 : ℤ_[7]) * pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀))
        = (inv659Z7 * 659) ^ 2 * pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by ring
      _ = pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by rw [hmul, one_pow, one_mul]
  rw [← hraw_val]
  by_cases hQB : Q₁ ∉ quadB.toFinset
  · exact h7LocQ7_eq_h7Raw_of_disj_quadB hDE hdisj_LE
      (fun t ht => by rw [List.mem_singleton.mp (mem_tinyRepN_iff ht)]; exact hQB)
      hLD_E hLE_D hfD hgE
  · push Not at hQB
    have hQA : Q₁ ∉ quadA.toFinset := Finset.disjoint_right.mp disjoint_quadA_quadB hQB
    obtain ⟨L_EA, g_EA, hEA_q, hEA_D, hg_EA⟩ := quadA.exists_avoiding_tiny_decomp E D.1.support
    obtain ⟨L_DB, f_DB, hDB_q, hDB_E, hf_DB⟩ := quadB.exists_avoiding_tiny_decomp D E.1.support
    have hdisj_DEA : ∀ t₁ ∈ L_D, ∀ t₂ ∈ L_EA, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq => by
      have htq : t₁.1 = Q₁ := by rw [List.mem_singleton.mp (mem_tinyRepN_iff ht₁)]
      exact hQA (htq ▸ heq ▸ hEA_q t₂ ht₂)
    have hdisj_EADB : ∀ t₁ ∈ L_EA, ∀ t₂ ∈ L_DB, t₂.1 ≠ t₁.1 := fun t₁ ht₁ t₂ ht₂ heq =>
      Finset.disjoint_left.mp disjoint_quadA_quadB (hEA_q t₁ ht₁) (heq ▸ hDB_q t₂ ht₂)
    have h1 : h7Raw D L_D L_E hdisj_LE 1 1 = h7Raw D L_D L_EA hdisj_DEA 1 g_EA :=
      h7Raw_eq_right hDE hdisj_LE hdisj_DEA hLD_E hLE_D hEA_D hfD hgE hg_EA
    have h2 : h7Raw D L_D L_EA hdisj_DEA 1 g_EA =
        h7Raw D L_DB L_EA (fun t₁ ht₁ t₂ ht₂ => (hdisj_EADB t₂ ht₂ t₁ ht₁).symm) f_DB g_EA :=
      h7Raw_eq_left hdisj_DEA _ hEA_D hfD hf_DB
    have h3 : h7Raw D L_DB L_EA (fun t₁ ht₁ t₂ ht₂ => (hdisj_EADB t₂ ht₂ t₁ ht₁).symm) f_DB g_EA =
        h7Raw E L_EA L_DB hdisj_EADB g_EA f_DB :=
      h7Raw_symm hDE _ hDB_E hEA_D hf_DB hg_EA
    have h4 : h7LocQ7 E D = h7Raw E L_EA L_DB hdisj_EADB g_EA f_DB :=
      h7LocQ7_eq_h7Raw_of_disj_quadB hDE.symm hdisj_EADB
        (fun t ht => Finset.disjoint_left.mp disjoint_quadA_quadB (hEA_q t ht)) hEA_D hDB_E hg_EA hf_DB
    rw [h7LocQ7_symm D E, h4, ← h3, ← h2, ← h1]

/-! ## Section 5: 7-Adic Coleman-Gross Local Height Pairing `h7Loc` over `ℚ` -/

/-- **The 7-adic Coleman-Gross local height pairing on disjoint `Stage2.Div0 ℚ`**. -/
noncomputable def h7Loc (D E : Stage2.Div0 ℚ) : ℤ_[7] :=
  h7LocQ7 (mapDiv0Q7 D) (mapDiv0Q7 E)

/-- **Axiom 1 over `ℚ` (Symmetry)**: `h7Loc D E = h7Loc E D`. -/
theorem h7Loc_symm (D E : Stage2.Div0 ℚ) : h7Loc D E = h7Loc E D :=
  h7LocQ7_symm (mapDiv0Q7 D) (mapDiv0Q7 E)

/-- **Axiom 2a over `ℚ` (Left Additivity)**: `h7Loc (D₁ + D₂) E = h7Loc D₁ E + h7Loc D₂ E`. -/
theorem h7Loc_add_left {D₁ D₂ E : Stage2.Div0 ℚ}
    (h1 : Disjoint D₁.1.support E.1.support) (h2 : Disjoint D₂.1.support E.1.support) :
    h7Loc (D₁ + D₂) E = h7Loc D₁ E + h7Loc D₂ E := by
  unfold h7Loc
  rw [map_add]
  exact h7LocQ7_add_left (disjoint_mapDiv (algebraMap ℚ ℚ_[7]) h1)
    (disjoint_mapDiv (algebraMap ℚ ℚ_[7]) h2)

/-- **Axiom 2b over `ℚ` (Right Additivity)**: `h7Loc D (E₁ + E₂) = h7Loc D E₁ + h7Loc D E₂`. -/
theorem h7Loc_add_right {D E₁ E₂ : Stage2.Div0 ℚ}
    (h1 : Disjoint D.1.support E₁.1.support) (h2 : Disjoint D.1.support E₂.1.support) :
    h7Loc D (E₁ + E₂) = h7Loc D E₁ + h7Loc D E₂ := by
  rw [h7Loc_symm, h7Loc_add_left h1.symm h2.symm, h7Loc_symm E₁ D, h7Loc_symm E₂ D]

theorem h7Loc_zero_left (E : Stage2.Div0 ℚ) : h7Loc 0 E = 0 := by
  unfold h7Loc; rw [map_zero]; exact h7LocQ7_zero_left _

theorem h7Loc_neg_left {D E : Stage2.Div0 ℚ} (hDE : Disjoint D.1.support E.1.support) :
    h7Loc (-D) E = -h7Loc D E := by
  unfold h7Loc; rw [map_neg]; exact h7LocQ7_neg_left (disjoint_mapDiv (algebraMap ℚ ℚ_[7]) hDE)

theorem h7Loc_sub_left {D₁ D₂ E : Stage2.Div0 ℚ}
    (h1 : Disjoint D₁.1.support E.1.support) (h2 : Disjoint D₂.1.support E.1.support) :
    h7Loc (D₁ - D₂) E = h7Loc D₁ E - h7Loc D₂ E := by
  unfold h7Loc; rw [map_sub]
  exact h7LocQ7_sub_left (disjoint_mapDiv (algebraMap ℚ ℚ_[7]) h1)
    (disjoint_mapDiv (algebraMap ℚ ℚ_[7]) h2)

/-- **Axiom 3 over `ℚ` (Principal Divisor Rule)**:
`h7Loc (Stage2.divFunc f) E = log7 (Stage2.evalDiv f E.1 : ℚ_[7])`! -/
theorem h7Loc_divFunc (f : (Stage2.QfFuncField ℚ)ˣ) (E : Stage2.Div0 ℚ)
    (hdisj : Disjoint (Stage2.divFuncRaw f).support E.1.support) :
    h7Loc (Stage2.divFunc f) E = log7 ((Stage2.evalDiv f E.1 : ℚ) : ℚ_[7]) := by
  unfold h7Loc
  have hmf : mapDiv0Q7 (Stage2.divFunc f) = Stage2.divFunc (mapFuncFieldUnit (algebraMap ℚ ℚ_[7]) f) := by
    ext : 1; exact mapDiv_divFuncRaw (algebraMap ℚ ℚ_[7]) f
  have hdisj7 : Disjoint (Stage2.divFuncRaw (mapFuncFieldUnit (algebraMap ℚ ℚ_[7]) f)).support
      (mapDiv0Q7 E).1.support := by
    rw [← mapDiv_divFuncRaw (algebraMap ℚ ℚ_[7]) f]
    exact disjoint_mapDiv (algebraMap ℚ ℚ_[7]) hdisj
  rw [hmf, h7LocQ7_divFunc _ _ hdisj7]
  change log7 (Stage2.evalDiv (mapFuncFieldUnit (algebraMap ℚ ℚ_[7]) f) (Stage2.mapDiv (algebraMap ℚ ℚ_[7]) E.1)) = _
  rw [evalDiv_mapDiv (algebraMap ℚ ℚ_[7]) f hdisj]; rfl

/-- **Axiom 4 over `ℚ` (Tiny-Disk Rule)**: if `P₁, P₀'` map to `diskParamPt Q₁ m₁, diskParamPt Q₁ m₀`
and `R₁, R₀` map to `diskParamPt Q₂ n₁, diskParamPt Q₂ n₀` with `Q₂ ≠ Q₁`, then
`h7Loc ([P₁] - [P₀']) ([R₁] - [R₀]) = pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀`! -/
theorem h7Loc_tiny_disk {P₁ P₀' R₁ R₀ : Stage2.QfPoint ℚ}
    {Q₁ Q₂ : Disk11} (hne : Q₂ ≠ Q₁) {m₁ m₀ n₁ n₀ : ℤ_[7]}
    (hP₁ : Stage2.mapPt (algebraMap ℚ ℚ_[7]) P₁ = diskParamPt Q₁ m₁)
    (hP₀ : Stage2.mapPt (algebraMap ℚ ℚ_[7]) P₀' = diskParamPt Q₁ m₀)
    (hR₁ : Stage2.mapPt (algebraMap ℚ ℚ_[7]) R₁ = diskParamPt Q₂ n₁)
    (hR₀ : Stage2.mapPt (algebraMap ℚ ℚ_[7]) R₀ = diskParamPt Q₂ n₀) :
    let D : Stage2.Div0 ℚ := ⟨Finsupp.single (Stage2.ptPlace P₁) 1 - Finsupp.single (Stage2.ptPlace P₀') 1,
      by show Stage2.degDiv _ = 0
         rw [map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
            Stage2.placeDeg_ptPlace, sub_self]⟩
    let E : Stage2.Div0 ℚ := ⟨Finsupp.single (Stage2.ptPlace R₁) 1 - Finsupp.single (Stage2.ptPlace R₀) 1,
      by show Stage2.degDiv _ = 0
         rw [map_sub, Stage2.degDiv_single, Stage2.degDiv_single, Stage2.placeDeg_ptPlace,
            Stage2.placeDeg_ptPlace, sub_self]⟩
    h7Loc D E = pairThirdKindAll Q₁ m₁ m₀ Q₂ hne n₁ n₀ := by
  intro D E
  unfold h7Loc
  have hD : mapDiv0Q7 D = ⟨tinyDiv [(Q₁, m₁, m₀)], degDiv_tinyDiv _⟩ := by
    ext : 1; change Stage2.mapDiv (algebraMap ℚ ℚ_[7]) _ = _
    rw [map_sub, Stage2.mapDiv_ptPlace, Stage2.mapDiv_ptPlace, hP₁, hP₀]
    simp [tinyDiv]
  have hE : mapDiv0Q7 E = ⟨tinyDiv [(Q₂, n₁, n₀)], degDiv_tinyDiv _⟩ := by
    ext : 1; change Stage2.mapDiv (algebraMap ℚ ℚ_[7]) _ = _
    rw [map_sub, Stage2.mapDiv_ptPlace, Stage2.mapDiv_ptPlace, hR₁, hR₀]
    simp [tinyDiv]
  rw [hD, hE]
  exact h7LocQ7_tiny_disk Q₁ m₁ m₀ Q₂ hne n₁ n₀

end BdmtvSplitCartan13.Stage4

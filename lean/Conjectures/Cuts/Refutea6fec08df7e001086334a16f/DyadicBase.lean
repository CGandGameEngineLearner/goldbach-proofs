import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-!
Dyadic graded KB-vector-space Sheet model with ProductLength whose object ranks
fill all nonnegative dyadic rationals (so 1/3 is a limit point of ranks not achieved
by any object). Used to refute OriPDClosureTheory.
-/

noncomputable section

namespace Conjectures.Cuts.DyadicRefute

open scoped BigOperators Classical
open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet

/-! ## 1. Strictly associative graded dimensions (GObj) -/

structure GObj where
  dim : ℕ
  deg : Fin dim → ℕ

namespace GObj

lemma ext {a b : GObj} (hd : a.dim = b.dim)
    (hg : ∀ i (hi : i < a.dim), a.deg ⟨i, hi⟩ = b.deg ⟨i, hd ▸ hi⟩) : a = b := by
  cases a with
  | mk da ga =>
    cases b with
    | mk db gb =>
      dsimp at hd hg
      subst hd
      congr
      funext ⟨i, hi⟩
      exact hg i hi

def zero : GObj where
  dim := 0
  deg := Fin.elim0

def one : GObj where
  dim := 1
  deg _ := 0

def plus (a b : GObj) : GObj where
  dim := a.dim + b.dim
  deg i := if h : i.val < a.dim then a.deg ⟨i.val, h⟩ else b.deg ⟨i.val - a.dim, by omega⟩

lemma pos_right_of_lt_mul {a b k : ℕ} (h : k < a * b) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at h
  · exact hb

lemma div_lt_of_lt_mul_left {a b k : ℕ} (h : k < a * b) : k / b < a :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)

lemma mod_lt_of_lt_mul_right {a b k : ℕ} (h : k < a * b) : k % b < b :=
  Nat.mod_lt k (pos_right_of_lt_mul h)

def mul (a b : GObj) : GObj where
  dim := a.dim * b.dim
  deg k :=
    a.deg ⟨k.val / b.dim, div_lt_of_lt_mul_left k.isLt⟩ +
      b.deg ⟨k.val % b.dim, mod_lt_of_lt_mul_right k.isLt⟩

lemma div_mod_assoc_mid (k b c : ℕ) : (k / c) % b = (k % (b * c)) / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 : k = b * c * (k / (b * c)) + k % (b * c) := (Nat.div_add_mod k (b * c)).symm
  have h2 : k / c = b * (k / (b * c)) + (k % (b * c)) / c := by
    conv_lhs => rw [h1]
    rw [show b * c * (k / (b * c)) = c * (b * (k / (b * c))) by ring, Nat.mul_add_div hc]
  have hlt : (k % (b * c)) / c < b :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt k (Nat.mul_pos hc hb))
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma mod_mul_right_mod' (k b c : ℕ) : (k % (b * c)) % c = k % c := by
  rw [mul_comm b c]
  exact Nat.mod_mul_right_mod k c b

instance : Monoid GObj where
  one := GObj.one
  mul := GObj.mul
  mul_assoc a b c := by
    apply GObj.ext (Nat.mul_assoc a.dim b.dim c.dim)
    intro i hi
    change (a.deg ⟨(i / c.dim) / b.dim, _⟩ + b.deg ⟨(i / c.dim) % b.dim, _⟩) +
        c.deg ⟨i % c.dim, _⟩ =
      a.deg ⟨i / (b.dim * c.dim), _⟩ +
        (b.deg ⟨(i % (b.dim * c.dim)) / c.dim, _⟩ +
          c.deg ⟨(i % (b.dim * c.dim)) % c.dim, _⟩)
    have h1 : (i / c.dim) / b.dim = i / (b.dim * c.dim) := by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    have h2 : (i / c.dim) % b.dim = (i % (b.dim * c.dim)) / c.dim :=
      div_mod_assoc_mid i b.dim c.dim
    have h3 : i % c.dim = (i % (b.dim * c.dim)) % c.dim :=
      (mod_mul_right_mod' i b.dim c.dim).symm
    rw [add_assoc]
    congr 1
    · congr 1; exact Fin.ext h1
    · congr 1
      · congr 1; exact Fin.ext h2
      · congr 1; exact Fin.ext h3
  one_mul a := by
    apply GObj.ext (Nat.one_mul a.dim)
    intro i hi
    have hi' : i < a.dim := by change i < 1 * a.dim at hi; omega
    change GObj.one.deg ⟨i / a.dim, _⟩ + a.deg ⟨i % a.dim, _⟩ = a.deg ⟨i, hi'⟩
    simp only [GObj.one, zero_add]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt hi')
  mul_one a := by
    apply GObj.ext (Nat.mul_one a.dim)
    intro i hi
    have hi' : i < a.dim := by change i < a.dim * 1 at hi; omega
    change a.deg ⟨i / 1, _⟩ + GObj.one.deg ⟨i % 1, _⟩ = a.deg ⟨i, hi'⟩
    simp only [GObj.one, add_zero]
    congr 1
    exact Fin.ext (Nat.div_one i)

def maxDeg (X : GObj) : ℕ :=
  Finset.univ.sup X.deg

lemma deg_le_maxDeg (X : GObj) (i : Fin X.dim) : X.deg i ≤ X.maxDeg :=
  Finset.le_sup (f := X.deg) (Finset.mem_univ i)

end GObj

/-! ## 2. Objects, Elements, Projections, Grading, and Sheet D -/

abbrev ObD : Type 1 := ULift.{1} GObj
abbrev ElD : Type 1 := ULift.{1} (DFinsupp (fun X : GObj => Fin X.dim → KB))

def mkEl (X : GObj) (v : Fin X.dim → KB) : ElD :=
  ULift.up (DFinsupp.single X v)

def smulEl (a : KB) (x : ElD) : ElD :=
  ULift.up (a • x.down)

lemma mkEl_apply_same (X : GObj) (v : Fin X.dim → KB) :
    (mkEl X v).down X = v :=
  DFinsupp.single_eq_same

lemma mkEl_apply_ne {X Y : GObj} (h : Y ≠ X) (v : Fin X.dim → KB) :
    (mkEl X v).down Y = 0 :=
  DFinsupp.single_eq_of_ne h

lemma mkEl_down_cast {A B : GObj} (h : A = B) (v : Fin A.dim → KB) :
    (mkEl A v).down B = fun k : Fin B.dim => v ⟨k.val, by rw [h]; exact k.isLt⟩ := by
  subst h
  rw [mkEl_apply_same]

lemma mkEl_zero (X : GObj) : mkEl X 0 = 0 := by
  apply ULift.ext; simp [mkEl]

lemma mkEl_add (X : GObj) (u v : Fin X.dim → KB) :
    mkEl X (u + v) = mkEl X u + mkEl X v := by
  apply ULift.ext; simp [mkEl, DFinsupp.single_add]

lemma mkEl_smul (a : KB) (X : GObj) (v : Fin X.dim → KB) :
    mkEl X (a • v) = smulEl a (mkEl X v) := by
  apply ULift.ext; apply DFinsupp.ext; intro Y
  by_cases h : Y = X
  · subst h; simp [mkEl, smulEl]
  · change (mkEl X (a • v)).down Y = a • (mkEl X v).down Y
    rw [mkEl_apply_ne h, mkEl_apply_ne h, smul_zero]

lemma smulEl_add (a : KB) (x y : ElD) : smulEl a (x + y) = smulEl a x + smulEl a y := by
  apply ULift.ext; exact smul_add a x.down y.down

lemma smulEl_zero (a : KB) : smulEl a 0 = 0 := by
  apply ULift.ext; exact smul_zero a

lemma smulEl_one (x : ElD) : smulEl 1 x = x := by
  apply ULift.ext; exact one_smul KB x.down

lemma smulEl_mul (a b : KB) (x : ElD) : smulEl (a * b) x = smulEl a (smulEl b x) := by
  apply ULift.ext; exact mul_smul a b x.down

lemma add_smulEl (a b : KB) (x : ElD) : smulEl (a + b) x = smulEl a x + smulEl b x := by
  apply ULift.ext; exact add_smul a b x.down

def prD (X : ObD) : ElD →+ ElD where
  toFun x := mkEl X.down (x.down X.down)
  map_zero' := by apply ULift.ext; simp [mkEl]
  map_add' x y := by apply ULift.ext; simp [mkEl, DFinsupp.single_add]

def fiberD (X : ObD) : AddSubgroup ElD :=
  { carrier := { x | ∀ Y, Y ≠ X.down → x.down Y = 0 }, zero_mem' := fun _ _ => rfl, add_mem' := fun {x y} hx hy Y hY => by
      change x.down Y + y.down Y = 0
      rw [hx Y hY, hy Y hY, add_zero],
    neg_mem' := fun {x} hx Y hY => by
      change -x.down Y = 0
      rw [hx Y hY, neg_zero] }

lemma mkEl_mem_fiberD (X : ObD) (v : Fin X.down.dim → KB) : mkEl X.down v ∈ fiberD X := by
  intro Y hY; exact mkEl_apply_ne hY v

lemma prD_mem (X : ObD) (x : ElD) : prD X x ∈ fiberD X :=
  mkEl_mem_fiberD X _

lemma prD_self (X : ObD) {x : ElD} (hx : x ∈ fiberD X) : prD X x = x := by
  apply ULift.ext; apply DFinsupp.ext; intro Y
  by_cases h : Y = X.down
  · rw [h]; exact mkEl_apply_same X.down _
  · rw [show (prD X x).down Y = (mkEl X.down (x.down X.down)).down Y from rfl,
      mkEl_apply_ne h, hx Y h]

lemma prD_ne {X Y : ObD} {x : ElD} (hne : X ≠ Y) (hx : x ∈ fiberD Y) : prD X x = 0 := by
  have hne' : X.down ≠ Y.down := fun h => hne (ULift.ext h)
  apply ULift.ext; apply DFinsupp.ext; intro Z
  by_cases h : Z = X.down
  · rw [h, show (prD X x).down X.down = (mkEl X.down (x.down X.down)).down X.down from rfl,
      mkEl_apply_same, hx X.down hne']; rfl
  · rw [show (prD X x).down Z = (mkEl X.down (x.down X.down)).down Z from rfl,
      mkEl_apply_ne h]; rfl

lemma prD_smul (X : ObD) (a : KB) (x : ElD) : prD X (smulEl a x) = smulEl a (prD X x) := by
  change mkEl X.down (a • x.down X.down) = smulEl a (mkEl X.down (x.down X.down))
  exact mkEl_smul a X.down (x.down X.down)

def projDegVec (X : GObj) (d : ℕ) (v : Fin X.dim → KB) : Fin X.dim → KB :=
  fun i => if X.deg i = d then v i else 0

lemma projDegVec_zero (X : GObj) (d : ℕ) : projDegVec X d 0 = 0 := by
  funext i; simp [projDegVec]

lemma projDegVec_add (X : GObj) (d : ℕ) (u v : Fin X.dim → KB) :
    projDegVec X d (u + v) = projDegVec X d u + projDegVec X d v := by
  funext i; simp only [projDegVec, Pi.add_apply]; split_ifs <;> simp

lemma projDegVec_smul (X : GObj) (d : ℕ) (a : KB) (v : Fin X.dim → KB) :
    projDegVec X d (a • v) = a • projDegVec X d v := by
  funext i; simp only [projDegVec, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma projDegVec_idem (X : GObj) (d : ℕ) (v : Fin X.dim → KB) :
    projDegVec X d (projDegVec X d v) = projDegVec X d v := by
  funext i; simp only [projDegVec]; split_ifs <;> rfl

lemma sum_projDegVec (X : GObj) (v : Fin X.dim → KB) :
    ∑ d ∈ Finset.range (X.maxDeg + 1), projDegVec X d v = v := by
  funext i
  rw [Finset.sum_apply]
  simp only [projDegVec]
  rw [Finset.sum_ite_eq]
  have hmem : X.deg i ∈ Finset.range (X.maxDeg + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (X.deg_le_maxDeg i))
  simp [hmem]

def projDegEl (X : GObj) (d : ℕ) : ElD →+ ElD where
  toFun x := mkEl X (projDegVec X d (x.down X))
  map_zero' := by change mkEl X (projDegVec X d 0) = 0; rw [projDegVec_zero, mkEl_zero]
  map_add' x y := by
    change mkEl X (projDegVec X d (x.down X + y.down X)) = _
    rw [projDegVec_add, mkEl_add]

lemma projDegEl_smul (X : GObj) (d : ℕ) (a : KB) (x : ElD) :
    projDegEl X d (smulEl a x) = smulEl a (projDegEl X d x) := by
  change mkEl X (projDegVec X d (a • x.down X)) = smulEl a (mkEl X (projDegVec X d (x.down X)))
  rw [projDegVec_smul, mkEl_smul]

lemma projDegEl_ne_fiber {X Y : GObj} (h : X ≠ Y) (d : ℕ) {x : ElD}
    (hx : x ∈ fiberD (ULift.up Y)) : projDegEl X d x = 0 := by
  change mkEl X (projDegVec X d (x.down X)) = 0
  rw [hx X h, projDegVec_zero, mkEl_zero]

def admD (U : AddSubgroup ElD) : Prop :=
  (∀ a : KB, ∀ x ∈ U, smulEl a x ∈ U) ∧
  (∀ X : ObD, ∀ x ∈ U, prD X x ∈ U) ∧
  (∀ X : GObj, ∀ d : ℕ, ∀ x ∈ U, projDegEl X d x ∈ U) ∧
  (∃ s : Finset ObD, ∀ x ∈ U, ∀ Y : GObj, x.down Y ≠ 0 → ULift.up Y ∈ s)

def arrowsD (X Y : ObD) : AddSubgroup (ElD →+ ElD) where
  carrier := { f |
    (∀ x, f (prD X x) = f x) ∧
    (∀ x, f x ∈ fiberD Y) ∧
    (∀ a : KB, ∀ x, f (smulEl a x) = smulEl a (f x)) ∧
    (∀ d : ℕ, ∀ x, f (projDegEl X.down d x) = projDegEl Y.down d (f x)) }
  zero_mem' := ⟨fun _ => rfl, fun _ => AddSubgroup.zero_mem _,
    fun _ _ => (smulEl_zero _).symm, fun _ _ => (map_zero _).symm⟩; add_mem' {f g} hf hg :=
    ⟨fun x => by change f (prD X x) + g (prD X x) = f x + g x; rw [hf.1, hg.1],
     fun x => (fiberD Y).add_mem (hf.2.1 x) (hg.2.1 x),
     fun a x => by change f (smulEl a x) + g (smulEl a x) = smulEl a (f x + g x); rw [hf.2.2.1, hg.2.2.1, smulEl_add],
     fun d x => by change f (projDegEl X.down d x) + g (projDegEl X.down d x) = projDegEl Y.down d (f x + g x); rw [hf.2.2.2, hg.2.2.2, map_add]⟩
  neg_mem' {f} hf :=
    ⟨fun x => by change -f (prD X x) = -f x; rw [hf.1],
     fun x => (fiberD Y).neg_mem (hf.2.1 x),
     fun a x => by
       change -f (smulEl a x) = smulEl a (-f x)
       rw [hf.2.2.1]; apply ULift.ext; exact (smul_neg a (f x).down).symm,
     fun d x => by change -f (projDegEl X.down d x) = projDegEl Y.down d (-f x); rw [hf.2.2.2, map_neg]⟩

def mkArrFun (X Y : GObj) (φ : (Fin X.dim → KB) →ₗ[KB] (Fin Y.dim → KB)) : ElD →+ ElD where
  toFun x := mkEl Y (φ (x.down X))
  map_zero' := by change mkEl Y (φ 0) = 0; rw [map_zero, mkEl_zero]
  map_add' x y := by change mkEl Y (φ (x.down X + y.down X)) = _; rw [map_add, mkEl_add]

lemma mkArrFun_mem (X Y : GObj) (φ : (Fin X.dim → KB) →ₗ[KB] (Fin Y.dim → KB))
    (hdeg : ∀ d v, φ (projDegVec X d v) = projDegVec Y d (φ v)) :
    mkArrFun X Y φ ∈ arrowsD (ULift.up X) (ULift.up Y) := by
  refine ⟨fun x => ?_, fun x => mkEl_mem_fiberD (ULift.up Y) _, fun a x => ?_, fun d x => ?_⟩
  · change mkEl Y (φ ((mkEl X (x.down X)).down X)) = mkEl Y (φ (x.down X))
    rw [mkEl_apply_same]
  · change mkEl Y (φ (a • x.down X)) = smulEl a (mkEl Y (φ (x.down X)))
    rw [map_smul, mkEl_smul]
  · change mkEl Y (φ ((mkEl X (projDegVec X d (x.down X))).down X)) =
      mkEl Y (projDegVec Y d ((mkEl Y (φ (x.down X))).down Y))
    rw [mkEl_apply_same, mkEl_apply_same, hdeg]

def inlLin (X Y : GObj) : (Fin X.dim → KB) →ₗ[KB] (Fin (X.plus Y).dim → KB) where
  toFun v i := if h : i.val < X.dim then v ⟨i.val, h⟩ else 0
  map_add' u v := by funext i; dsimp; split_ifs <;> simp
  map_smul' a v := by funext i; dsimp; split_ifs <;> simp

def inrLin (X Y : GObj) : (Fin Y.dim → KB) →ₗ[KB] (Fin (X.plus Y).dim → KB) where
  toFun v i := if h : i.val < X.dim then 0 else v ⟨i.val - X.dim, by have hlt : i.val < X.dim + Y.dim := i.isLt; omega⟩
  map_add' u v := by funext i; dsimp; split_ifs <;> simp
  map_smul' a v := by funext i; dsimp; split_ifs <;> simp

def fstLin (X Y : GObj) : (Fin (X.plus Y).dim → KB) →ₗ[KB] (Fin X.dim → KB) where
  toFun v i := v ⟨i.val, Nat.lt_add_right Y.dim i.isLt⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sndLin (X Y : GObj) : (Fin (X.plus Y).dim → KB) →ₗ[KB] (Fin Y.dim → KB) where
  toFun v i := v ⟨X.dim + i.val, Nat.add_lt_add_left i.isLt X.dim⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inlLin_deg (X Y : GObj) (d : ℕ) (v : Fin X.dim → KB) :
    inlLin X Y (projDegVec X d v) = projDegVec (X.plus Y) d (inlLin X Y v) := by
  funext i
  change (if h : i.val < X.dim then projDegVec X d v ⟨i.val, h⟩ else 0) =
    if (X.plus Y).deg i = d then (if h : i.val < X.dim then v ⟨i.val, h⟩ else 0) else 0
  by_cases h : i.val < X.dim
  · simp [h, projDegVec, GObj.plus]
  · simp [h]

lemma inrLin_deg (X Y : GObj) (d : ℕ) (v : Fin Y.dim → KB) :
    inrLin X Y (projDegVec Y d v) = projDegVec (X.plus Y) d (inrLin X Y v) := by
  funext i
  change (if h : i.val < X.dim then 0 else projDegVec Y d v ⟨i.val - X.dim, _⟩) =
    if (X.plus Y).deg i = d then (if h : i.val < X.dim then 0 else v ⟨i.val - X.dim, _⟩) else 0
  by_cases h : i.val < X.dim
  · simp [h]
  · simp [h, projDegVec, GObj.plus]

lemma fstLin_deg (X Y : GObj) (d : ℕ) (v : Fin (X.plus Y).dim → KB) :
    fstLin X Y (projDegVec (X.plus Y) d v) = projDegVec X d (fstLin X Y v) := by
  funext i
  change (if (X.plus Y).deg ⟨i.val, _⟩ = d then v ⟨i.val, _⟩ else 0) =
    if X.deg i = d then v ⟨i.val, _⟩ else 0
  simp [GObj.plus, i.isLt]

lemma sndLin_deg (X Y : GObj) (d : ℕ) (v : Fin (X.plus Y).dim → KB) :
    sndLin X Y (projDegVec (X.plus Y) d v) = projDegVec Y d (sndLin X Y v) := by
  funext i
  have hnot : ¬ (X.dim + i.val < X.dim) := by omega
  change (if (X.plus Y).deg ⟨X.dim + i.val, _⟩ = d then v ⟨X.dim + i.val, _⟩ else 0) =
    if Y.deg i = d then v ⟨X.dim + i.val, _⟩ else 0
  simp [GObj.plus, hnot]

def inlD (X Y : ObD) : ElD →+ ElD := mkArrFun X.down (X.down.plus Y.down) (inlLin X.down Y.down)
def inrD (X Y : ObD) : ElD →+ ElD := mkArrFun Y.down (X.down.plus Y.down) (inrLin X.down Y.down)
def fstD (X Y : ObD) : ElD →+ ElD := mkArrFun (X.down.plus Y.down) X.down (fstLin X.down Y.down)
def sndD (X Y : ObD) : ElD →+ ElD := mkArrFun (X.down.plus Y.down) Y.down (sndLin X.down Y.down)

lemma inlD_smul (X Y : ObD) (a : KB) (x : ElD) : inlD X Y (smulEl a x) = smulEl a (inlD X Y x) :=
  (mkArrFun_mem X.down (X.down.plus Y.down) (inlLin X.down Y.down) (inlLin_deg X.down Y.down)).2.2.1 a x

lemma inrD_smul (X Y : ObD) (a : KB) (x : ElD) : inrD X Y (smulEl a x) = smulEl a (inrD X Y x) :=
  (mkArrFun_mem Y.down (X.down.plus Y.down) (inrLin X.down Y.down) (inrLin_deg X.down Y.down)).2.2.1 a x

lemma inlD_deg (X Y : ObD) (d : ℕ) (x : ElD) :
    inlD X Y (projDegEl X.down d x) = projDegEl (X.down.plus Y.down) d (inlD X Y x) :=
  (mkArrFun_mem X.down (X.down.plus Y.down) (inlLin X.down Y.down) (inlLin_deg X.down Y.down)).2.2.2 d x

lemma inrD_deg (X Y : ObD) (d : ℕ) (x : ElD) :
    inrD X Y (projDegEl Y.down d x) = projDegEl (X.down.plus Y.down) d (inrD X Y x) :=
  (mkArrFun_mem Y.down (X.down.plus Y.down) (inrLin X.down Y.down) (inrLin_deg X.down Y.down)).2.2.2 d x

lemma fstD_pair (X Y : ObD) (x y : ElD) : fstD X Y (inlD X Y x + inrD X Y y) = prD X x := by
  change mkEl X.down (fstLin X.down Y.down
    ((mkEl (X.down.plus Y.down) (inlLin X.down Y.down (x.down X.down)) +
      mkEl (X.down.plus Y.down) (inrLin X.down Y.down (y.down Y.down))).down (X.down.plus Y.down))) =
    mkEl X.down (x.down X.down)
  congr 1; funext i
  simp only [fstLin, inlLin, inrLin, LinearMap.coe_mk, AddHom.coe_mk, ← mkEl_add,
    mkEl_apply_same, Pi.add_apply, i.isLt, ↓reduceDIte, add_zero]

lemma sndD_pair (X Y : ObD) (x y : ElD) : sndD X Y (inlD X Y x + inrD X Y y) = prD Y y := by
  change mkEl Y.down (sndLin X.down Y.down
    ((mkEl (X.down.plus Y.down) (inlLin X.down Y.down (x.down X.down)) +
      mkEl (X.down.plus Y.down) (inrLin X.down Y.down (y.down Y.down))).down (X.down.plus Y.down))) =
    mkEl Y.down (y.down Y.down)
  congr 1; funext i
  have hnot : ¬ (X.down.dim + i.val < X.down.dim) := by omega
  simp only [sndLin, inlLin, inrLin, LinearMap.coe_mk, AddHom.coe_mk, ← mkEl_add,
    mkEl_apply_same, Pi.add_apply, hnot, ↓reduceDIte, zero_add, Nat.add_sub_cancel_left]

lemma pair_fstD_sndD (X Y : ObD) (z : ElD) :
    inlD X Y (fstD X Y z) + inrD X Y (sndD X Y z) = prD (ULift.up (X.down.plus Y.down)) z := by
  change mkEl (X.down.plus Y.down) (inlLin X.down Y.down ((mkEl X.down (fstLin X.down Y.down (z.down (X.down.plus Y.down)))).down X.down)) +
    mkEl (X.down.plus Y.down) (inrLin X.down Y.down ((mkEl Y.down (sndLin X.down Y.down (z.down (X.down.plus Y.down)))).down Y.down)) =
    mkEl (X.down.plus Y.down) (z.down (X.down.plus Y.down))
  rw [mkEl_apply_same, mkEl_apply_same, ← mkEl_add]
  congr 1; funext i
  simp only [Pi.add_apply, inlLin, inrLin, fstLin, sndLin, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : i.val < X.down.dim
  · simp [h]
  · simp only [h, ↓reduceDIte, zero_add]
    exact congrArg (z.down (X.down.plus Y.down)) (Fin.ext (by dsimp; omega))

abbrev D : Sheet where
  Ob := ObD
  El := ElD
  grp := inferInstance
  adm := admD
  fiber := fiberD
  pr := prD
  arrows := arrowsD
  zero := ULift.up GObj.zero
  plus X Y := ULift.up (X.down.plus Y.down)
  fst := fstD
  snd := sndD
  inl := inlD
  inr := inrD
  adm_bot := ⟨fun _ _ hx => by rw [AddSubgroup.mem_bot.mp hx, smulEl_zero]; exact AddSubgroup.zero_mem _,
    fun _ _ hx => by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact AddSubgroup.zero_mem _,
    fun _ _ _ hx => by rw [AddSubgroup.mem_bot.mp hx, map_zero]; exact AddSubgroup.zero_mem _,
    ⟨∅, fun _ hx _ hne => absurd (by rw [AddSubgroup.mem_bot.mp hx]; rfl) hne⟩⟩
  adm_inf {U V} hU hV :=
    ⟨fun a x hx => ⟨hU.1 a x hx.1, hV.1 a x hx.2⟩,
     fun X x hx => ⟨hU.2.1 X x hx.1, hV.2.1 X x hx.2⟩,
     fun X d x hx => ⟨hU.2.2.1 X d x hx.1, hV.2.2.1 X d x hx.2⟩,
     let ⟨s, hs⟩ := hU.2.2.2; ⟨s, fun x hx Y hY => hs x hx.1 Y hY⟩⟩
  adm_sup {U V} hU hV := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a x hx
      rw [AddSubgroup.mem_sup] at hx ⊢
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      exact ⟨smulEl a u, hU.1 a u hu, smulEl a v, hV.1 a v hv, (smulEl_add a u v).symm⟩
    · intro X x hx
      rw [AddSubgroup.mem_sup] at hx ⊢
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      exact ⟨prD X u, hU.2.1 X u hu, prD X v, hV.2.1 X v hv, (map_add (prD X) u v).symm⟩
    · intro X d x hx
      rw [AddSubgroup.mem_sup] at hx ⊢
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      exact ⟨projDegEl X d u, hU.2.2.1 X d u hu, projDegEl X d v, hV.2.2.1 X d v hv,
        (map_add (projDegEl X d) u v).symm⟩
    · rcases hU.2.2.2 with ⟨sU, hsU⟩
      rcases hV.2.2.2 with ⟨sV, hsV⟩
      refine ⟨sU ∪ sV, fun x hx Y hY => ?_⟩
      rw [AddSubgroup.mem_sup] at hx
      rcases hx with ⟨u, hu, v, hv, rfl⟩
      by_cases hu0 : u.down Y = 0
      · have hv0 : v.down Y ≠ 0 := by
          intro h0; apply hY; change u.down Y + v.down Y = 0; rw [hu0, h0, add_zero]
        exact Finset.mem_union_right _ (hsV v hv Y hv0)
      · exact Finset.mem_union_left _ (hsU u hu Y hu0)
  adm_fiber X :=
    ⟨fun a x hx Y hY => by change a • x.down Y = 0; rw [hx Y hY, smul_zero],
     fun Z x hx => by
       by_cases h : Z = X
       · subst h; rw [prD_self Z hx]; exact hx
       · rw [prD_ne h hx]; exact AddSubgroup.zero_mem _,
     fun Z d x hx => by
       by_cases h : Z = X.down
       · subst h; exact mkEl_mem_fiberD X _
       · rw [projDegEl_ne_fiber h d hx]; exact AddSubgroup.zero_mem _,
     ⟨{X}, fun x hx Y hY => by
       rw [Finset.mem_singleton]
       by_contra hne
       exact hY (hx Y (fun h => hne (ULift.ext h)))⟩⟩
  pr_mem := prD_mem
  pr_self := prD_self
  pr_ne := prD_ne
  adm_closed hU := hU.2.1
  adm_finite {U} hU := by
    rcases hU.2.2.2 with ⟨s, hs⟩
    refine ⟨s, fun x hx => ?_⟩
    apply ULift.ext; apply DFinsupp.ext; intro Y
    have hsum : (∑ X ∈ s, prD X x).down Y = ∑ X ∈ s, (prD X x).down Y := by
      clear hx hs
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (prD a x).down Y + (∑ X ∈ t, prD X x).down Y = _
        rw [ih]
    rw [hsum]
    by_cases hmem : ULift.up Y ∈ s
    · rw [Finset.sum_eq_single (ULift.up Y)]
      · exact mkEl_apply_same Y _
      · intro Z _ hZ
        exact mkEl_apply_ne (fun h => hZ (ULift.ext h.symm)) _
      · intro h; exact (h hmem).elim
    · have h0 : x.down Y = 0 := by
        by_contra hne; exact hmem (hs x hx Y hne)
      rw [h0]
      apply Finset.sum_eq_zero
      intro Z hZ
      exact mkEl_apply_ne (fun h => hmem (by convert hZ using 1; exact ULift.ext h)) _
  src_rule hf := hf.1
  tgt_rule hf := hf.2.1
  adm_map {X Y f U} hf hU := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a z hz
      rcases AddSubgroup.mem_map.mp hz with ⟨u, hu, rfl⟩
      exact AddSubgroup.mem_map.mpr ⟨smulEl a u, hU.1 a u hu, hf.2.2.1 a u⟩
    · intro Z z hz
      rcases AddSubgroup.mem_map.mp hz with ⟨u, hu, rfl⟩
      by_cases h : Z = Y
      · subst h; rw [prD_self Z (hf.2.1 u)]; exact AddSubgroup.mem_map.mpr ⟨u, hu, rfl⟩
      · rw [prD_ne h (hf.2.1 u)]; exact AddSubgroup.zero_mem _
    · intro Z d z hz
      rcases AddSubgroup.mem_map.mp hz with ⟨u, hu, rfl⟩
      by_cases h : Z = Y.down
      · subst h
        rw [← hf.2.2.2 d u]
        exact AddSubgroup.mem_map.mpr ⟨projDegEl X.down d u, hU.2.2.1 X.down d u hu, rfl⟩
      · rw [projDegEl_ne_fiber h d (hf.2.1 u)]; exact AddSubgroup.zero_mem _
    · refine ⟨{Y}, fun z hz Z hZ => ?_⟩
      rcases AddSubgroup.mem_map.mp hz with ⟨u, _, rfl⟩
      rw [Finset.mem_singleton]
      by_contra hne
      exact hZ (hf.2.1 u Z (fun h => hne (ULift.ext h)))
  adm_comap {X Y f V} hf hV := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a x hx
      refine ⟨?_, ?_⟩
      · intro Z hZ; change a • x.down Z = 0; rw [hx.1 Z hZ, smul_zero]
      · change f (smulEl a x) ∈ V; rw [hf.2.2.1 a x]; exact hV.1 a (f x) hx.2
    · intro Z x hx
      by_cases h : Z = X
      · subst h; rw [prD_self Z hx.1]; exact hx
      · rw [prD_ne h hx.1]; exact AddSubgroup.zero_mem _
    · intro Z d x hx
      by_cases h : Z = X.down
      · subst h
        refine ⟨mkEl_mem_fiberD X _, ?_⟩
        change f (projDegEl X.down d x) ∈ V
        rw [hf.2.2.2 d x]
        exact hV.2.2.1 Y.down d (f x) hx.2
      · rw [projDegEl_ne_fiber h d hx.1]; exact AddSubgroup.zero_mem _
    · refine ⟨{X}, fun x hx Z hZ => ?_⟩
      rw [Finset.mem_singleton]
      by_contra hne
      exact hZ (hx.1 Z (fun h => hne (ULift.ext h)))
  id_rule X :=
    ⟨fun x => prD_self X (prD_mem X x),
     fun x => prD_mem X x,
     fun a x => prD_smul X a x,
     fun d x => by
       change mkEl X.down ((mkEl X.down (projDegVec X.down d (x.down X.down))).down X.down) =
         mkEl X.down (projDegVec X.down d ((mkEl X.down (x.down X.down)).down X.down))
       rw [mkEl_apply_same, mkEl_apply_same]⟩
  comp_rule {X Y Z f g} hf hg :=
    ⟨fun x => by change g (f (prD X x)) = g (f x); rw [hf.1],
     fun x => hg.2.1 (f x),
     fun a x => by change g (f (smulEl a x)) = smulEl a (g (f x)); rw [hf.2.2.1, hg.2.2.1],
     fun d x => by change g (f (projDegEl X.down d x)) = projDegEl Z.down d (g (f x)); rw [hf.2.2.2, hg.2.2.2]⟩
  fiber_zero := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [AddSubgroup.mem_bot]
    apply ULift.ext; apply DFinsupp.ext; intro Y
    by_cases h : Y = GObj.zero
    · subst h; funext i; exact Fin.elim0 i
    · exact hx Y h
  fst_rule X Y := mkArrFun_mem (X.down.plus Y.down) X.down (fstLin X.down Y.down) (fstLin_deg X.down Y.down)
  snd_rule X Y := mkArrFun_mem (X.down.plus Y.down) Y.down (sndLin X.down Y.down) (sndLin_deg X.down Y.down)
  inl_rule X Y := mkArrFun_mem X.down (X.down.plus Y.down) (inlLin X.down Y.down) (inlLin_deg X.down Y.down)
  inr_rule X Y := mkArrFun_mem Y.down (X.down.plus Y.down) (inrLin X.down Y.down) (inrLin_deg X.down Y.down)
  fst_pair := fstD_pair
  snd_pair := sndD_pair
  pair_fst_snd := pair_fstD_sndD
  graph_rule X Y f hsrc htgt hadm := by
    refine ⟨hsrc, htgt, ?_, ?_⟩
    · intro a x
      have hmem : inlD X Y (prD X x) + inrD X Y (f (prD X x)) ∈
          (fiberD X).map (inlD X Y + (inrD X Y).comp f) :=
        AddSubgroup.mem_map.mpr ⟨prD X x, prD_mem X x, rfl⟩
      have hsm := hadm.1 a _ hmem
      rw [smulEl_add, ← inlD_smul, ← inrD_smul] at hsm
      rcases AddSubgroup.mem_map.mp hsm with ⟨u, hu, heq⟩
      have hu_eq : u = smulEl a (prD X x) := by
        have h1 := congrArg (fstD X Y) heq
        change fstD X Y (inlD X Y u + inrD X Y (f u)) =
          fstD X Y (inlD X Y (smulEl a (prD X x)) + inrD X Y (smulEl a (f (prD X x)))) at h1
        rw [fstD_pair, fstD_pair, prD_self X hu, ← prD_smul, prD_self X (prD_mem X _), prD_smul] at h1
        exact h1
      have hfu_eq : f u = smulEl a (f (prD X x)) := by
        have h2 := congrArg (sndD X Y) heq
        change sndD X Y (inlD X Y u + inrD X Y (f u)) =
          sndD X Y (inlD X Y (smulEl a (prD X x)) + inrD X Y (smulEl a (f (prD X x)))) at h2
        rw [sndD_pair, sndD_pair, prD_self Y (htgt u), prD_smul, prD_self Y (htgt _)] at h2
        exact h2
      rw [← hsrc (smulEl a x), prD_smul, ← hu_eq, hfu_eq, hsrc]
    · intro d x
      have hmem : inlD X Y (prD X x) + inrD X Y (f (prD X x)) ∈
          (fiberD X).map (inlD X Y + (inrD X Y).comp f) :=
        AddSubgroup.mem_map.mpr ⟨prD X x, prD_mem X x, rfl⟩
      have hpr := hadm.2.2.1 (X.down.plus Y.down) d _ hmem
      rw [map_add, ← inlD_deg, ← inrD_deg] at hpr
      rcases AddSubgroup.mem_map.mp hpr with ⟨u, hu, heq⟩
      have hpx : projDegEl X.down d (prD X x) = projDegEl X.down d x := by
        change mkEl X.down (projDegVec X.down d ((mkEl X.down (x.down X.down)).down X.down)) =
          mkEl X.down (projDegVec X.down d (x.down X.down))
        rw [mkEl_apply_same]
      have hu_eq : u = projDegEl X.down d x := by
        have h1 := congrArg (fstD X Y) heq
        change fstD X Y (inlD X Y u + inrD X Y (f u)) =
          fstD X Y (inlD X Y (projDegEl X.down d (prD X x)) +
            inrD X Y (projDegEl Y.down d (f (prD X x)))) at h1
        have hpf : projDegEl X.down d x ∈ fiberD X := mkEl_mem_fiberD X _
        rw [fstD_pair, fstD_pair, prD_self X hu, hpx, prD_self X hpf] at h1
        exact h1
      have hfu_eq : f u = projDegEl Y.down d (f (prD X x)) := by
        have h2 := congrArg (sndD X Y) heq
        change sndD X Y (inlD X Y u + inrD X Y (f u)) =
          sndD X Y (inlD X Y (projDegEl X.down d (prD X x)) +
            inrD X Y (projDegEl Y.down d (f (prD X x)))) at h2
        have hpf : projDegEl Y.down d (f (prD X x)) ∈ fiberD Y := mkEl_mem_fiberD Y _
        rw [sndD_pair, sndD_pair, prD_self Y (htgt u), prD_self Y hpf] at h2
        exact h2
      rw [← hu_eq, hfu_eq, hsrc]

/-! ## 3. Linear Algebra Slice Helpers, Ab (Reg + Coker), and Linear KB -/

lemma ker_le_full (f : D.Arr) : f.ker ≤ f.src.full := fun _ hx => hx.1

lemma im_le_full (f : D.Arr) : f.im ≤ f.tgt.full := fun _ hx => by
  rcases AddSubgroup.mem_map.mp hx with ⟨u, _, rfl⟩
  exact f.good.2.1 u

def degSpace (X : GObj) (d : ℕ) : Submodule KB (Fin X.dim → KB) where
  carrier := { v | ∀ i, X.deg i ≠ d → v i = 0 }; add_mem' {u v} hu hv i hi := by change u i + v i = 0; rw [hu i hi, hv i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a {v} hv i hi := by change a * v i = 0; rw [hv i hi, mul_zero]

def slice (U : D.Cut) (X : GObj) : Submodule KB (Fin X.dim → KB) where
  carrier := { v | mkEl X v ∈ U }; add_mem' {u v} hu hv := by change mkEl X (u + v) ∈ U; rw [mkEl_add]; exact U.sg.add_mem hu hv
  zero_mem' := by change mkEl X 0 ∈ U; rw [mkEl_zero]; exact U.sg.zero_mem
  smul_mem' a {v} hv := by change mkEl X (a • v) ∈ U; rw [mkEl_smul]; exact U.adm.1 a _ hv

def sliceDeg (U : D.Cut) (X : GObj) (d : ℕ) : Submodule KB (Fin X.dim → KB) :=
  slice U X ⊓ degSpace X d

lemma projDegVec_mem_sliceDeg {U : D.Cut} {X : GObj} {v : Fin X.dim → KB}
    (hv : v ∈ slice U X) (d : ℕ) : projDegVec X d v ∈ sliceDeg U X d := by
  refine ⟨?_, fun i hi => by simp [projDegVec, hi]⟩
  have h := U.adm.2.2.1 X d (mkEl X v) hv
  change mkEl X (projDegVec X d ((mkEl X v).down X)) ∈ U at h
  rwa [mkEl_apply_same] at h

lemma projDegVec_eq_self_of_mem_degSpace {X : GObj} {d : ℕ} {v : Fin X.dim → KB}
    (hv : v ∈ degSpace X d) : projDegVec X d v = v := by
  funext i
  by_cases h : X.deg i = d
  · simp [projDegVec, h]
  · simp [projDegVec, h, hv i h]

lemma sliceDeg_inf (U V : D.Cut) (X : GObj) (d : ℕ) :
    sliceDeg (U ⊓ V) X d = sliceDeg U X d ⊓ sliceDeg V X d := by
  ext v; simp only [sliceDeg, Submodule.mem_inf, slice, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  change (mkEl X v ∈ U ∧ mkEl X v ∈ V) ∧ v ∈ degSpace X d ↔ _
  tauto

lemma sliceDeg_sup (U V : D.Cut) (X : GObj) (d : ℕ) :
    sliceDeg (U ⊔ V) X d = sliceDeg U X d ⊔ sliceDeg V X d := by
  apply le_antisymm
  · intro w hw
    rcases hw with ⟨hwUV, hwdeg⟩
    have hmem : mkEl X w ∈ U.sg ⊔ V.sg := hwUV
    rw [AddSubgroup.mem_sup] at hmem
    rcases hmem with ⟨u, hu, v, hv, huv⟩
    have hu' : projDegVec X d (u.down X) ∈ sliceDeg U X d := by
      refine ⟨?_, fun i hi => by simp [projDegVec, hi]⟩
      exact U.adm.2.2.1 X d u hu
    have hv' : projDegVec X d (v.down X) ∈ sliceDeg V X d := by
      refine ⟨?_, fun i hi => by simp [projDegVec, hi]⟩
      exact V.adm.2.2.1 X d v hv
    have heq : w = projDegVec X d (u.down X) + projDegVec X d (v.down X) := by
      have h1 : w = u.down X + v.down X := by
        have := congrArg (fun z : ElD => z.down X) huv
        rw [mkEl_apply_same] at this
        exact this.symm
      rw [← projDegVec_eq_self_of_mem_degSpace hwdeg, h1, projDegVec_add]
    rw [heq]
    exact Submodule.add_mem_sup hu' hv'
  · refine sup_le ?_ ?_
    · intro v hv; exact ⟨AddSubgroup.mem_sup_left hv.1, hv.2⟩
    · intro v hv; exact ⟨AddSubgroup.mem_sup_right hv.1, hv.2⟩

lemma cut_eq_of_slice_eq {X : D.Ob} {U V : D.Cut} (hU : U ≤ X.full) (hV : V ≤ X.full)
    (h : slice U X.down = slice V X.down) : U = V := by
  apply Cut.sg_injective; ext x
  constructor
  · intro hx
    have hfx : x ∈ fiberD X := hU hx
    have heq : x = mkEl X.down (x.down X.down) := (prD_self X hfx).symm
    have hm : x.down X.down ∈ slice U X.down := by change mkEl X.down (x.down X.down) ∈ U; rwa [← heq]
    rw [h] at hm
    change mkEl X.down (x.down X.down) ∈ V at hm
    rwa [heq]
  · intro hx
    have hfx : x ∈ fiberD X := hV hx
    have heq : x = mkEl X.down (x.down X.down) := (prD_self X hfx).symm
    have hm : x.down X.down ∈ slice V X.down := by change mkEl X.down (x.down X.down) ∈ V; rwa [← heq]
    rw [← h] at hm
    change mkEl X.down (x.down X.down) ∈ U at hm
    rwa [heq]

def arrLin (f : D.Arr) : (Fin f.src.down.dim → KB) →ₗ[KB] (Fin f.tgt.down.dim → KB) where
  toFun v := (f.run (mkEl f.src.down v)).down f.tgt.down
  map_add' u v := by rw [mkEl_add, map_add]; rfl
  map_smul' a v := by rw [mkEl_smul, f.good.2.2.1]; rfl

lemma arr_run_eq_arrLin (f : D.Arr) (x : ElD) :
    f.run x = mkEl f.tgt.down (arrLin f (x.down f.src.down)) := by
  rw [← f.good.1 x, ← prD_self f.tgt (f.good.2.1 _)]
  rfl

lemma arrLin_deg (f : D.Arr) (d : ℕ) (v : Fin f.src.down.dim → KB) :
    arrLin f (projDegVec f.src.down d v) = projDegVec f.tgt.down d (arrLin f v) := by
  have h := f.good.2.2.2 d (mkEl f.src.down v)
  have h1 := congrArg (fun z : ElD => z.down f.tgt.down) h
  change (f.run (mkEl f.src.down (projDegVec f.src.down d ((mkEl f.src.down v).down f.src.down)))).down f.tgt.down =
    (mkEl f.tgt.down (projDegVec f.tgt.down d ((f.run (mkEl f.src.down v)).down f.tgt.down))).down f.tgt.down at h1
  rwa [mkEl_apply_same, mkEl_apply_same] at h1

lemma slice_map (f : D.Arr) {U : D.Cut} (hU : U ≤ f.src.full) :
    slice (f.map U) f.tgt.down = (slice U f.src.down).map (arrLin f) := by
  ext w
  simp only [slice, Submodule.mem_map, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hw
    change mkEl f.tgt.down w ∈ U.sg.map f.run at hw
    rcases AddSubgroup.mem_map.mp hw with ⟨u, hu, heq⟩
    have hfu : u ∈ fiberD f.src := hU hu
    have hu' : u = mkEl f.src.down (u.down f.src.down) := (prD_self f.src hfu).symm
    refine ⟨u.down f.src.down, by rwa [← hu'], ?_⟩
    rw [arr_run_eq_arrLin] at heq
    have h2 := congrArg (fun z : ElD => z.down f.tgt.down) heq
    rwa [mkEl_apply_same, mkEl_apply_same] at h2
  · rintro ⟨v, hv, rfl⟩
    change mkEl f.tgt.down (arrLin f v) ∈ U.sg.map f.run
    refine AddSubgroup.mem_map.mpr ⟨mkEl f.src.down v, hv, ?_⟩
    rw [arr_run_eq_arrLin, mkEl_apply_same]

lemma sliceDeg_map (f : D.Arr) {U : D.Cut} (hU : U ≤ f.src.full) (d : ℕ) :
    sliceDeg (f.map U) f.tgt.down d = (sliceDeg U f.src.down d).map (arrLin f) := by
  apply le_antisymm
  · intro w ⟨hw, hwdeg⟩
    rw [slice_map f hU] at hw
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    refine Submodule.mem_map.mpr ⟨projDegVec f.src.down d v, projDegVec_mem_sliceDeg hv d, ?_⟩
    rw [arrLin_deg, projDegVec_eq_self_of_mem_degSpace hwdeg]
  · rintro w hw
    rcases Submodule.mem_map.mp hw with ⟨v, ⟨hv, hvdeg⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [slice_map f hU]; exact Submodule.mem_map.mpr ⟨v, hv, rfl⟩
    · have h := arrLin_deg f d v
      rw [projDegVec_eq_self_of_mem_degSpace hvdeg] at h
      intro i hi
      rw [h]; simp [projDegVec, hi]

lemma slice_inf_ker (f : D.Arr) {U : D.Cut} :
    slice (U ⊓ f.ker) f.src.down = slice U f.src.down ⊓ LinearMap.ker (arrLin f) := by
  ext v
  simp only [slice, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  change (mkEl f.src.down v ∈ U ∧ mkEl f.src.down v ∈ f.ker) ↔ _
  constructor
  · rintro ⟨hv, hker⟩
    refine ⟨hv, ?_⟩
    have h0 : f.run (mkEl f.src.down v) = 0 := AddSubgroup.mem_bot.mp hker.2
    rw [arr_run_eq_arrLin, mkEl_apply_same] at h0
    have h1 := congrArg (fun z : ElD => z.down f.tgt.down) h0
    rwa [mkEl_apply_same] at h1
  · rintro ⟨hv, hker⟩
    refine ⟨hv, mkEl_mem_fiberD f.src v, ?_⟩
    change f.run (mkEl f.src.down v) = 0
    rw [arr_run_eq_arrLin, mkEl_apply_same, hker, mkEl_zero]

lemma sliceDeg_inf_ker (f : D.Arr) (U : D.Cut) (d : ℕ) :
    sliceDeg (U ⊓ f.ker) f.src.down d = sliceDeg U f.src.down d ⊓ LinearMap.ker (arrLin f) := by
  unfold sliceDeg
  rw [slice_inf_ker]
  exact inf_right_comm _ _ _

lemma slice_full (X : D.Ob) : slice X.full X.down = ⊤ := by
  ext v
  simp only [slice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_top, iff_true]
  exact mkEl_mem_fiberD X v

lemma slice_bot (X : D.Ob) : slice (⊥ : D.Cut) X.down = ⊥ := by
  ext v
  simp only [slice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_bot]
  constructor
  · intro hv
    have h0 : mkEl X.down v = 0 := AddSubgroup.mem_bot.mp hv
    have h1 := congrArg (fun z : ElD => z.down X.down) h0
    rwa [mkEl_apply_same] at h1
  · rintro rfl; rw [mkEl_zero]; exact AddSubgroup.zero_mem _

lemma slice_ker (f : D.Arr) : slice f.ker f.src.down = LinearMap.ker (arrLin f) := by
  have h := slice_inf_ker f (U := f.src.full)
  rw [inf_eq_right.mpr (ker_le_full f), slice_full, top_inf_eq] at h
  exact h

lemma slice_im (f : D.Arr) : slice f.im f.tgt.down = LinearMap.range (arrLin f) := by
  change slice (f.map f.src.full) f.tgt.down = _
  rw [slice_map f le_rfl, slice_full, Submodule.map_top]

def basisVec (m : ℕ) (j : ℕ) : Fin m → KB :=
  fun i => if i.val = j then 1 else 0

lemma vec_eq_sum_basis (m : ℕ) (v : Fin m → KB) :
    v = ∑ j : Fin m, v j • basisVec m j.val := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, basisVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [show i.val ≠ b.val from fun h => hb (Fin.ext h.symm)]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-! ### Reg construction -/

private abbrev inclIdx (X : D.Ob) (U : D.Cut) : Type :=
  Σ d : Fin (X.down.maxDeg + 1), Fin (Module.finrank KB (sliceDeg U X.down d.val))

private def inclEquiv (X : D.Ob) (U : D.Cut) :
    inclIdx X U ≃ Fin (Fintype.card (inclIdx X U)) :=
  Fintype.equivFin (inclIdx X U)

private def inclObj (X : D.Ob) (U : D.Cut) : GObj :=
  ⟨Fintype.card (inclIdx X U), fun i => ((inclEquiv X U).symm i).1.val⟩

private def inclBasis (X : D.Ob) (U : D.Cut) (d : Fin (X.down.maxDeg + 1)) :
    Module.Basis (Fin (Module.finrank KB (sliceDeg U X.down d.val))) KB (sliceDeg U X.down d.val) :=
  Module.finBasis KB (sliceDeg U X.down d.val)

private def inclLin (X : D.Ob) (U : D.Cut) :
    (Fin (inclObj X U).dim → KB) →ₗ[KB] (Fin X.down.dim → KB) where
  toFun w := ∑ p : inclIdx X U, w (inclEquiv X U p) • ((inclBasis X U p.1 p.2 : sliceDeg U X.down p.1.val) : Fin X.down.dim → KB)
  map_add' w1 w2 := by
    have h : ∀ p : inclIdx X U, (w1 + w2) (inclEquiv X U p) = w1 (inclEquiv X U p) + w2 (inclEquiv X U p) := fun _ => rfl
    simp_rw [h, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by
    have h : ∀ p : inclIdx X U, (a • w) (inclEquiv X U p) = a * w (inclEquiv X U p) := fun _ => rfl
    simp_rw [h, mul_smul, ← Finset.smul_sum]; rfl

private lemma inclLin_deg (X : D.Ob) (U : D.Cut) (d : ℕ) (w : Fin (inclObj X U).dim → KB) :
    inclLin X U (projDegVec (inclObj X U) d w) = projDegVec X.down d (inclLin X U w) := by
  dsimp only [inclLin, LinearMap.coe_mk, AddHom.coe_mk]
  have hdist : projDegVec X.down d (∑ p : inclIdx X U, w (inclEquiv X U p) •
      ((inclBasis X U p.1 p.2 : sliceDeg U X.down p.1.val) : Fin X.down.dim → KB)) =
      ∑ p : inclIdx X U, projDegVec X.down d (w (inclEquiv X U p) •
      ((inclBasis X U p.1 p.2 : sliceDeg U X.down p.1.val) : Fin X.down.dim → KB)) := by
    funext i; rw [Finset.sum_apply]; simp only [projDegVec]; split_ifs
    · rw [Finset.sum_apply]
    · exact (Finset.sum_eq_zero fun _ _ => rfl).symm
  rw [hdist]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [projDegVec_smul]
  simp only [projDegVec, inclObj, Equiv.symm_apply_apply]
  by_cases hp : p.1.val = d
  · rw [if_pos hp]
    congr 1
    rw [projDegVec_eq_self_of_mem_degSpace (hp ▸ (inclBasis X U p.1 p.2).property.2)]
  · rw [if_neg hp, zero_smul]
    symm
    have hz : projDegVec X.down d ((inclBasis X U p.1 p.2 : sliceDeg U X.down p.1.val) : Fin X.down.dim → KB) = 0 := by
      funext i; simp only [projDegVec, Pi.zero_apply]
      split_ifs with hi
      · exact (inclBasis X U p.1 p.2).property.2 i (by omega)
      · rfl
    rw [hz, smul_zero]

private abbrev inclArr (X : D.Ob) (U : D.Cut) : D.Arr :=
  ⟨ULift.up (inclObj X U), X, mkArrFun (inclObj X U) X.down (inclLin X U),
    mkArrFun_mem (inclObj X U) X.down (inclLin X U) (inclLin_deg X U)⟩

private lemma arrLin_inclArr (X : D.Ob) (U : D.Cut) :
    arrLin (inclArr X U) = inclLin X U := by
  apply LinearMap.ext; intro w; funext i
  change (mkEl X.down (inclLin X U ((mkEl (inclObj X U) w).down (inclObj X U)))).down X.down i = _
  rw [mkEl_apply_same, mkEl_apply_same]

instance instRegD : D.Reg where
  incl X U _ := inclArr X U
  incl_tgt _ _ _ := rfl
  incl_mono X U _ := by
    apply cut_eq_of_slice_eq (ker_le_full _) bot_le
    rw [slice_bot, slice_ker, arrLin_inclArr, eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hzero_d : ∀ d : Fin (X.down.maxDeg + 1),
        ∑ j : Fin (Module.finrank KB (sliceDeg U X.down d.val)),
          w (inclEquiv X U ⟨d, j⟩) • ((inclBasis X U d j : sliceDeg U X.down d.val) : Fin X.down.dim → KB) = 0 := by
      intro d
      have hp := congrArg (projDegVec X.down d.val) hw
      rw [projDegVec_zero] at hp
      have hdist : projDegVec X.down d.val (∑ p : inclIdx X U, w (inclEquiv X U p) •
          ((inclBasis X U p.1 p.2 : sliceDeg U X.down p.1.val) : Fin X.down.dim → KB)) =
          ∑ p : inclIdx X U, projDegVec X.down d.val (w (inclEquiv X U p) •
          ((inclBasis X U p.1 p.2 : sliceDeg U X.down p.1.val) : Fin X.down.dim → KB)) := by
        funext i; rw [Finset.sum_apply]; simp only [projDegVec]; split_ifs
        · rw [Finset.sum_apply]
        · exact (Finset.sum_eq_zero fun _ _ => rfl).symm
      change projDegVec X.down d.val (∑ p : inclIdx X U, _) = 0 at hp
      rw [hdist, Fintype.sum_sigma] at hp
      rw [Finset.sum_eq_single d] at hp
      · convert hp using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [projDegVec_smul, projDegVec_eq_self_of_mem_degSpace (inclBasis X U d j).property.2]
      · intro d' _ hd'
        apply Finset.sum_eq_zero; intro j _
        rw [projDegVec_smul]
        have hz : projDegVec X.down d.val ((inclBasis X U d' j : sliceDeg U X.down d'.val) : Fin X.down.dim → KB) = 0 := by
          funext i; simp only [projDegVec, Pi.zero_apply]
          split_ifs with hi
          · exact (inclBasis X U d' j).property.2 i (fun heq => hd' (Fin.ext (heq.symm.trans hi)))
          · rfl
        rw [hz, smul_zero]
      · intro h; exact (h (Finset.mem_univ d)).elim
    funext i
    have hcoeff : ∀ p : inclIdx X U, w (inclEquiv X U p) = 0 := by
      intro ⟨d, j⟩
      have hsub : ∑ k : Fin (Module.finrank KB (sliceDeg U X.down d.val)),
          w (inclEquiv X U ⟨d, k⟩) • inclBasis X U d k = 0 := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, Submodule.coe_smul] using hzero_d d
      exact Fintype.linearIndependent_iff.mp (inclBasis X U d).linearIndependent
        (fun k => w (inclEquiv X U ⟨d, k⟩)) hsub j
    have h1 := hcoeff ((inclEquiv X U).symm i)
    have h2 : inclEquiv X U ((inclEquiv X U).symm i) = i := Equiv.apply_symm_apply (inclEquiv X U) i
    change w i = 0
    rw [← h2]; exact h1
  incl_im X U hU := by
    apply cut_eq_of_slice_eq (im_le_full _) hU
    rw [slice_im, arrLin_inclArr]
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (inclBasis X U p.1 p.2).property.1
    · intro v hv
      let w : Fin (inclObj X U).dim → KB := fun i =>
        let p := (inclEquiv X U).symm i
        (inclBasis X U p.1).repr ⟨projDegVec X.down p.1.val v, projDegVec_mem_sliceDeg hv p.1.val⟩ p.2
      refine ⟨w, ?_⟩
      change ∑ p : inclIdx X U, w (inclEquiv X U p) •
        ((inclBasis X U p.1 p.2 : sliceDeg U X.down p.1.val) : Fin X.down.dim → KB) = v
      rw [Fintype.sum_sigma]
      have hterm : ∀ d : Fin (X.down.maxDeg + 1),
          ∑ j : Fin (Module.finrank KB (sliceDeg U X.down d.val)),
            w (inclEquiv X U ⟨d, j⟩) • ((inclBasis X U d j : sliceDeg U X.down d.val) : Fin X.down.dim → KB) =
            projDegVec X.down d.val v := by
        intro d
        have hsr := congrArg Subtype.val ((inclBasis X U d).sum_repr
          ⟨projDegVec X.down d.val v, projDegVec_mem_sliceDeg hv d.val⟩)
        rw [Submodule.coe_sum] at hsr
        convert hsr using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [w]
        generalize hp : (inclEquiv X U).symm (inclEquiv X U ⟨d, j⟩) = p
        rw [Equiv.symm_apply_apply] at hp
        subst hp; rfl
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun d => projDegVec X.down d v) (X.down.maxDeg + 1)]
      exact sum_projDegVec X.down v

/-! ### Coker construction -/

private def subDegMod (X : D.Ob) (U : D.Cut) (d : Fin (X.down.maxDeg + 1)) :
    Submodule KB (degSpace X.down d.val) :=
  (sliceDeg U X.down d.val).comap (degSpace X.down d.val).subtype

private abbrev QMod (X : D.Ob) (U : D.Cut) (d : Fin (X.down.maxDeg + 1)) : Type :=
  (degSpace X.down d.val) ⧸ subDegMod X U d

private abbrev projIdx (X : D.Ob) (U : D.Cut) : Type :=
  Σ d : Fin (X.down.maxDeg + 1), Fin (Module.finrank KB (QMod X U d))

private def projEquiv (X : D.Ob) (U : D.Cut) :
    projIdx X U ≃ Fin (Fintype.card (projIdx X U)) :=
  Fintype.equivFin (projIdx X U)

private def projObj (X : D.Ob) (U : D.Cut) : GObj :=
  ⟨Fintype.card (projIdx X U), fun i => ((projEquiv X U).symm i).1.val⟩

private def projBasis (X : D.Ob) (U : D.Cut) (d : Fin (X.down.maxDeg + 1)) :
    Module.Basis (Fin (Module.finrank KB (QMod X U d))) KB (QMod X U d) :=
  Module.finBasis KB (QMod X U d)

private def mkDegMap (X : D.Ob) (d : Fin (X.down.maxDeg + 1)) :
    (Fin X.down.dim → KB) →ₗ[KB] degSpace X.down d.val where
  toFun v := ⟨projDegVec X.down d.val v, fun i hi => by simp [projDegVec, hi]⟩
  map_add' u v := Subtype.ext (projDegVec_add X.down d.val u v)
  map_smul' a v := Subtype.ext (projDegVec_smul X.down d.val a v)

private def projLin (X : D.Ob) (U : D.Cut) :
    (Fin X.down.dim → KB) →ₗ[KB] (Fin (projObj X U).dim → KB) where
  toFun v i :=
    let p := (projEquiv X U).symm i
    (projBasis X U p.1).repr (Submodule.Quotient.mk (mkDegMap X p.1 v)) p.2
  map_add' u v := by funext i; simp [map_add]
  map_smul' a v := by funext i; simp [map_smul]

private lemma projLin_deg (X : D.Ob) (U : D.Cut) (d : ℕ) (v : Fin X.down.dim → KB) :
    projLin X U (projDegVec X.down d v) = projDegVec (projObj X U) d (projLin X U v) := by
  funext i
  let p := (projEquiv X U).symm i
  change (projBasis X U p.1).repr (Submodule.Quotient.mk (mkDegMap X p.1 (projDegVec X.down d v))) p.2 =
    if p.1.val = d then (projBasis X U p.1).repr (Submodule.Quotient.mk (mkDegMap X p.1 v)) p.2 else 0
  split_ifs with h
  · have harg : mkDegMap X p.1 (projDegVec X.down d v) = mkDegMap X p.1 v := by
      apply Subtype.ext
      change projDegVec X.down p.1.val (projDegVec X.down d v) = projDegVec X.down p.1.val v
      rw [← h, projDegVec_idem]
    rw [harg]
  · have hz : mkDegMap X p.1 (projDegVec X.down d v) = 0 := by
      apply Subtype.ext; funext j
      change projDegVec X.down p.1.val (projDegVec X.down d v) j = 0
      simp only [projDegVec]
      split_ifs with h1 h2
      · exact (h (h1.symm.trans h2)).elim
      · rfl
      · rfl
    rw [hz]
    have hq0 : (Submodule.Quotient.mk (0 : degSpace X.down p.1.val) : QMod X U p.1) = 0 := rfl
    rw [hq0, map_zero]; rfl

private abbrev projArr (X : D.Ob) (U : D.Cut) : D.Arr :=
  ⟨X, ULift.up (projObj X U), mkArrFun X.down (projObj X U) (projLin X U),
    mkArrFun_mem X.down (projObj X U) (projLin X U) (projLin_deg X U)⟩

private lemma arrLin_projArr (X : D.Ob) (U : D.Cut) :
    arrLin (projArr X U) = projLin X U := by
  apply LinearMap.ext; intro v; funext i
  change (mkEl (projObj X U) (projLin X U ((mkEl X.down v).down X.down))).down (projObj X U) i = _
  rw [mkEl_apply_same, mkEl_apply_same]

instance instCokerD : D.Coker where
  proj X U _ := projArr X U
  proj_src _ _ _ := rfl
  proj_epi X U _ := by
    apply cut_eq_of_slice_eq (im_le_full _) le_rfl
    rw [slice_im, slice_full, arrLin_projArr, eq_top_iff]
    intro w _
    have hlift : ∀ d : Fin (X.down.maxDeg + 1), ∃ u : degSpace X.down d.val,
        (Submodule.Quotient.mk u : QMod X U d) =
          ∑ j : Fin (Module.finrank KB (QMod X U d)), w (projEquiv X U ⟨d, j⟩) • projBasis X U d j :=
      fun d => Submodule.Quotient.mk_surjective _ _
    choose u hu using hlift
    refine ⟨∑ d : Fin (X.down.maxDeg + 1), (u d : Fin X.down.dim → KB), ?_⟩
    funext i
    let p := (projEquiv X U).symm i
    have hproj : mkDegMap X p.1 (∑ d : Fin (X.down.maxDeg + 1), (u d : Fin X.down.dim → KB)) = u p.1 := by
      apply Subtype.ext; funext j
      change (if X.down.deg j = p.1.val then (∑ d : Fin (X.down.maxDeg + 1), (u d : Fin X.down.dim → KB)) j else 0) = _
      rw [Finset.sum_apply]
      by_cases hj : X.down.deg j = p.1.val
      · rw [if_pos hj, Finset.sum_eq_single p.1]
        · intro d _ hd
          exact (u d).property j (fun heq => hd (Fin.ext (heq.symm.trans hj)))
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg hj]; exact ((u p.1).property j hj).symm
    change (projBasis X U p.1).repr (Submodule.Quotient.mk (mkDegMap X p.1 _)) p.2 = w i
    rw [hproj, hu p.1, map_sum]
    have hfs : ∀ (s : Finset (Fin (Module.finrank KB (QMod X U p.1))))
        (f : Fin (Module.finrank KB (QMod X U p.1)) → Fin (Module.finrank KB (QMod X U p.1)) →₀ KB),
        (∑ x ∈ s, f x) p.2 = ∑ x ∈ s, f x p.2 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    rw [hfs, Finset.sum_eq_single p.2]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      have hi : projEquiv X U p = i := Equiv.apply_symm_apply (projEquiv X U) i
      exact congrArg w hi
    · intro j _ hj
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
      have h0 : (Finsupp.single j (1 : KB)) p.2 = 0 := Finsupp.single_eq_of_ne hj.symm
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  proj_ker X U hU := by
    apply cut_eq_of_slice_eq (ker_le_full _) hU
    rw [slice_ker, arrLin_projArr]
    ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro hv
      have hmem_d : ∀ d : Fin (X.down.maxDeg + 1), projDegVec X.down d.val v ∈ sliceDeg U X.down d.val := by
        intro d
        have hq0 : (Submodule.Quotient.mk (mkDegMap X d v) : QMod X U d) = 0 := by
          apply (projBasis X U d).repr.injective
          ext j
          have hvi := congrFun hv (projEquiv X U ⟨d, j⟩)
          change (projBasis X U ((projEquiv X U).symm (projEquiv X U ⟨d, j⟩)).1).repr
            (Submodule.Quotient.mk (mkDegMap X ((projEquiv X U).symm (projEquiv X U ⟨d, j⟩)).1 v))
            ((projEquiv X U).symm (projEquiv X U ⟨d, j⟩)).2 = 0 at hvi
          generalize hp : (projEquiv X U).symm (projEquiv X U ⟨d, j⟩) = p at hvi
          rw [Equiv.symm_apply_apply] at hp
          subst hp; rw [map_zero]; exact hvi
        exact (Submodule.Quotient.mk_eq_zero (subDegMod X U d)).mp hq0
      rw [← sum_projDegVec X.down v,
        ← Fin.sum_univ_eq_sum_range (fun d => projDegVec X.down d v) (X.down.maxDeg + 1)]
      exact Submodule.sum_mem _ fun d _ => (hmem_d d).1
    · intro hv
      funext i
      let p := (projEquiv X U).symm i
      have hmem : mkDegMap X p.1 v ∈ subDegMod X U p.1 := projDegVec_mem_sliceDeg hv p.1.val
      have hq0 : (Submodule.Quotient.mk (mkDegMap X p.1 v) : QMod X U p.1) = 0 :=
        (Submodule.Quotient.mk_eq_zero (subDegMod X U p.1)).mpr hmem
      change (projBasis X U p.1).repr (Submodule.Quotient.mk (mkDegMap X p.1 v)) p.2 = 0
      rw [hq0, map_zero]; rfl

instance instAbD : D.Ab where

def scaArr (a : KB) (X : D.Ob) : D.Arr :=
  ⟨X, X, mkArrFun X.down X.down (a • LinearMap.id),
    mkArrFun_mem X.down X.down (a • LinearMap.id) fun d v => by
      simp [projDegVec_smul]⟩

lemma scaArr_run (a : KB) (X : D.Ob) (x : ElD) :
    (scaArr a X).run x = smulEl a (prD X x) := by
  change mkEl X.down (a • x.down X.down) = smulEl a (mkEl X.down (x.down X.down))
  exact mkEl_smul a X.down (x.down X.down)

lemma arr_ext {f g : D.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ x, f.run x = g.run x) : f = g := by
  cases f; cases g; dsimp at hs ht h
  subst hs; subst ht; congr; exact AddMonoidHom.ext h

instance instLinearD : D.Linear KB where
  scalar a := {
    app := scaArr a
    on := fun _ => ⟨rfl, rfl⟩
    natural := fun f => arr_ext rfl rfl fun x => by
      change f.run ((scaArr a f.src).run x) = (scaArr a f.tgt).run (f.run x)
      rw [scaArr_run, scaArr_run, f.good.2.2.1, f.good.1, prD_self f.tgt (f.good.2.1 x)]
    stable := fun X U hU => by
      intro y hy
      rcases AddSubgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [scaArr_run, prD_self X (hU hx)]
      exact U.adm.1 a x hx
  }
  add X a b := arr_ext rfl rfl fun x => by
    change (scaArr (a + b) X).run x = (scaArr a X).run x + prD X ((scaArr b X).run (prD X x))
    rw [scaArr_run, scaArr_run, scaArr_run, prD_self X (prD_mem X x),
      prD_smul, prD_self X (prD_mem X x), add_smulEl]
  mul X a b := arr_ext rfl rfl fun x => by
    change (scaArr (a * b) X).run x = (scaArr a X).run ((scaArr b X).run x)
    rw [scaArr_run, scaArr_run, scaArr_run, prD_smul, prD_self X (prD_mem X x), smulEl_mul]
  one X := arr_ext rfl rfl fun x => by
    change (scaArr 1 X).run x = prD X x
    rw [scaArr_run, smulEl_one]

/-! ## 4. Matrix Representation, Tensor, and Biexact -/

def matEntry (f : D.Arr) (i j : ℕ) : KB :=
  if hi : i < f.tgt.down.dim then
    if hj : j < f.src.down.dim then
      arrLin f (basisVec f.src.down.dim j) ⟨i, hi⟩
    else 0
  else 0

lemma arrLin_apply_eq_sum (f : D.Arr) (v : Fin f.src.down.dim → KB) (i : Fin f.tgt.down.dim) :
    arrLin f v i = ∑ j : Fin f.src.down.dim, matEntry f i.val j.val * v j := by
  conv_lhs => rw [vec_eq_sum_basis f.src.down.dim v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, matEntry, dite_eq_left i.isLt, dite_eq_left j.isLt, mul_comm]

lemma matEntry_deg (f : D.Arr) {i : Fin f.tgt.down.dim} {j : Fin f.src.down.dim}
    (hne : matEntry f i.val j.val ≠ 0) : f.tgt.down.deg i = f.src.down.deg j := by
  by_contra hdeg
  apply hne
  rw [matEntry, dite_eq_left i.isLt, dite_eq_left j.isLt]
  have hb : projDegVec f.src.down (f.src.down.deg j) (basisVec f.src.down.dim j.val) =
      basisVec f.src.down.dim j.val := by
    funext k; simp only [projDegVec, basisVec]
    by_cases hk : k.val = j.val
    · have hk' : k = j := Fin.ext hk; subst hk'; simp
    · simp [hk]
  rw [← hb, arrLin_deg]
  simp [projDegVec, hdeg]

lemma arr_ext_mat {f g : D.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hm : ∀ i j, i < f.tgt.down.dim → j < f.src.down.dim → matEntry f i j = matEntry g i j) :
    f = g := by
  refine arr_ext hs ht fun x => ?_
  rw [arr_run_eq_arrLin f, arr_run_eq_arrLin g]
  cases f with | mk sf tf rf gf =>
  cases g with | mk sg tg rg gg =>
  dsimp at hs ht hm
  subst hs; subst ht
  congr 1; funext i
  rw [arrLin_apply_eq_sum, arrLin_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm i.val j.val i.isLt j.isLt]

def arrOfMat (X Y : GObj) (M : ℕ → ℕ → KB)
    (hdeg : ∀ (i : Fin Y.dim) (j : Fin X.dim), M i.val j.val ≠ 0 → Y.deg i = X.deg j) : D.Arr :=
  let φ : (Fin X.dim → KB) →ₗ[KB] (Fin Y.dim → KB) :=
    { toFun := fun v i => ∑ j : Fin X.dim, M i.val j.val * v j
      map_add' := fun u v => by funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  ⟨ULift.up X, ULift.up Y, mkArrFun X Y φ, mkArrFun_mem X Y φ fun d v => by
    funext i
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, projDegVec]
    split_ifs with hi
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : X.deg j = d
      · simp [hj]
      · simp only [hj, ↓reduceIte, mul_zero]
        by_cases hm : M i.val j.val = 0
        · simp [hm]
        · exact absurd ((hdeg i j hm).symm.trans hi) hj
    · apply Finset.sum_eq_zero
      intro j _
      by_cases hj : X.deg j = d
      · simp only [hj, ↓reduceIte]
        by_cases hm : M i.val j.val = 0
        · simp [hm]
        · exact absurd ((hdeg i j hm).trans hj) hi
      · simp [hj]⟩

lemma matEntry_arrOfMat (X Y : GObj) (M : ℕ → ℕ → KB)
    (hdeg : ∀ (i : Fin Y.dim) (j : Fin X.dim), M i.val j.val ≠ 0 → Y.deg i = X.deg j)
    {i j : ℕ} (hi : i < Y.dim) (hj : j < X.dim) :
    matEntry (arrOfMat X Y M hdeg) i j = M i j := by
  have hi' : i < (arrOfMat X Y M hdeg).tgt.down.dim := hi
  have hj' : j < (arrOfMat X Y M hdeg).src.down.dim := hj
  rw [matEntry, dite_eq_left hi', dite_eq_left hj']
  change (mkEl Y (fun r : Fin Y.dim => ∑ k : Fin X.dim, M r.val k.val *
    ((mkEl X (basisVec X.dim j)).down X k))).down Y ⟨i, hi⟩ = M i j
  rw [mkEl_apply_same, mkEl_apply_same]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp [basisVec]
  · intro k _ hk
    simp [basisVec, show k.val ≠ j from fun h => hk (Fin.ext h)]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma matEntry_id (X : D.Ob) {i j : ℕ} (hi : i < X.down.dim) (hj : j < X.down.dim) :
    matEntry X.id i j = if i = j then 1 else 0 := by
  have hi' : i < X.id.tgt.down.dim := hi
  have hj' : j < X.id.src.down.dim := hj
  rw [matEntry, dite_eq_left hi', dite_eq_left hj']
  change ((mkEl X.down ((mkEl X.down (basisVec X.down.dim j)).down X.down)).down X.down) ⟨i, hi⟩ = _
  rw [mkEl_apply_same, mkEl_apply_same]; rfl

lemma matEntry_comp {f g : D.Arr} (hm : g.tgt = f.src)
    {i k : ℕ} (hi : i < f.tgt.down.dim) (hk : k < g.src.down.dim) :
    matEntry (Arr.comp f g) i k =
      ∑ j : Fin f.src.down.dim, matEntry f i j.val * matEntry g j.val k := by
  have hi' : i < (Arr.comp f g).tgt.down.dim := hi
  have hk' : k < (Arr.comp f g).src.down.dim := hk
  rw [matEntry, dite_eq_left hi', dite_eq_left hk']
  change (f.run (g.run (mkEl g.src.down (basisVec g.src.down.dim k)))).down f.tgt.down ⟨i, hi⟩ = _
  rw [arr_run_eq_arrLin f, arr_run_eq_arrLin g, mkEl_apply_same, mkEl_apply_same]
  have hcast : (mkEl g.tgt.down (arrLin g (basisVec g.src.down.dim k))).down f.src.down =
      fun j : Fin f.src.down.dim => matEntry g j.val k := by
    cases f with | mk sf tf rf gf =>
    cases g with | mk sg tg rg gg =>
    dsimp at hm; subst hm
    rw [mkEl_apply_same]
    funext j
    rw [matEntry, dite_eq_left j.isLt, dite_eq_left hk]
  rw [hcast, arrLin_apply_eq_sum]

lemma matEntry_add {f g : D.Arr} (hp : f.Par g)
    {i j : ℕ} (hi : i < f.tgt.down.dim) (hj : j < f.src.down.dim) :
    matEntry (f + g) i j = matEntry f i j + matEntry g i j := by
  cases f with | mk sf tf rf gf =>
  cases g with | mk sg tg rg gg =>
  obtain ⟨hs, ht⟩ := hp; dsimp at hs ht; subst hs; subst ht
  have hi' : i < ((⟨sf, tf, rf, gf⟩ : D.Arr) + ⟨sf, tf, rg, gg⟩).tgt.down.dim := hi
  have hj' : j < ((⟨sf, tf, rf, gf⟩ : D.Arr) + ⟨sf, tf, rg, gg⟩).src.down.dim := hj
  rw [matEntry, dite_eq_left hi', dite_eq_left hj', matEntry, dite_eq_left hi, dite_eq_left hj,
    matEntry, dite_eq_left hi, dite_eq_left hj]
  change (rf (mkEl sf.down (basisVec sf.down.dim j))).down tf.down ⟨i, hi⟩ +
    (tf.id (rg (sf.id (mkEl sf.down (basisVec sf.down.dim j))))).down tf.down ⟨i, hi⟩ = _
  have h1 : sf.id (mkEl sf.down (basisVec sf.down.dim j)) = mkEl sf.down (basisVec sf.down.dim j) :=
    prD_self sf (mkEl_mem_fiberD sf _)
  have h2 : tf.id (rg (mkEl sf.down (basisVec sf.down.dim j))) = rg (mkEl sf.down (basisVec sf.down.dim j)) :=
    prD_self tf (gg.2.1 _)
  rw [h1, h2]; rfl

def kronArr (f g : D.Arr) : D.Arr :=
  arrOfMat (f.src.down * g.src.down) (f.tgt.down * g.tgt.down)
    (fun i j => matEntry f (i / g.tgt.down.dim) (j / g.src.down.dim) *
      matEntry g (i % g.tgt.down.dim) (j % g.src.down.dim))
    (fun i j hne => by
      have h1 : matEntry f (i.val / g.tgt.down.dim) (j.val / g.src.down.dim) ≠ 0 :=
        left_ne_zero_of_mul hne
      have h2 : matEntry g (i.val % g.tgt.down.dim) (j.val % g.src.down.dim) ≠ 0 :=
        right_ne_zero_of_mul hne
      have hd1 := matEntry_deg f (i := ⟨i.val / g.tgt.down.dim, GObj.div_lt_of_lt_mul_left i.isLt⟩)
        (j := ⟨j.val / g.src.down.dim, GObj.div_lt_of_lt_mul_left j.isLt⟩) h1
      have hd2 := matEntry_deg g (i := ⟨i.val % g.tgt.down.dim, GObj.mod_lt_of_lt_mul_right i.isLt⟩)
        (j := ⟨j.val % g.src.down.dim, GObj.mod_lt_of_lt_mul_right j.isLt⟩) h2
      change f.tgt.down.deg ⟨i.val / g.tgt.down.dim, _⟩ + g.tgt.down.deg ⟨i.val % g.tgt.down.dim, _⟩ =
        f.src.down.deg ⟨j.val / g.src.down.dim, _⟩ + g.src.down.deg ⟨j.val % g.src.down.dim, _⟩
      rw [hd1, hd2])

lemma matEntry_kron (f g : D.Arr) {i j : ℕ}
    (hi : i < (f.tgt.down * g.tgt.down).dim) (hj : j < (f.src.down * g.src.down).dim) :
    matEntry (kronArr f g) i j =
      matEntry f (i / g.tgt.down.dim) (j / g.src.down.dim) *
        matEntry g (i % g.tgt.down.dim) (j % g.src.down.dim) :=
  matEntry_arrOfMat _ _ _ _ hi hj

abbrev obMonoidD : Monoid D.Ob where
  one := ULift.up (1 : GObj)
  mul X Y := ULift.up (X.down * Y.down)
  mul_assoc X Y Z := ULift.ext (mul_assoc X.down Y.down Z.down)
  one_mul X := ULift.ext (one_mul X.down)
  mul_one X := ULift.ext (mul_one X.down)

abbrev arrMonoidD : Monoid D.Arr where
  one := Ob.id (C := D) (ULift.up (1 : GObj))
  mul := kronArr
  mul_assoc f g h := arr_ext_mat (ULift.ext (mul_assoc f.src.down g.src.down h.src.down))
    (ULift.ext (mul_assoc f.tgt.down g.tgt.down h.tgt.down)) fun i j hi hj => by
      have hi' : i < (f.tgt.down * (g.tgt.down * h.tgt.down)).dim := by
        rwa [← mul_assoc]
      have hj' : j < (f.src.down * (g.src.down * h.src.down)).dim := by
        rwa [← mul_assoc]
      change matEntry (kronArr (kronArr f g) h) i j = matEntry (kronArr f (kronArr g h)) i j
      rw [matEntry_kron (kronArr f g) h hi hj, matEntry_kron f (kronArr g h) hi' hj']
      have hi1 : i / h.tgt.down.dim < (f.tgt.down * g.tgt.down).dim := GObj.div_lt_of_lt_mul_left hi
      have hj1 : j / h.src.down.dim < (f.src.down * g.src.down).dim := GObj.div_lt_of_lt_mul_left hj
      have hi2 : i % (g.tgt.down * h.tgt.down).dim < (g.tgt.down * h.tgt.down).dim :=
        GObj.mod_lt_of_lt_mul_right hi'
      have hj2 : j % (g.src.down * h.src.down).dim < (g.src.down * h.src.down).dim :=
        GObj.mod_lt_of_lt_mul_right hj'
      rw [matEntry_kron f g hi1 hj1]
      change _ = matEntry f (i / (g.tgt.down * h.tgt.down).dim) (j / (g.src.down * h.src.down).dim) *
        matEntry (kronArr g h) (i % (g.tgt.down * h.tgt.down).dim) (j % (g.src.down * h.src.down).dim)
      rw [matEntry_kron g h hi2 hj2]
      have hdt1 : (i / h.tgt.down.dim) / g.tgt.down.dim = i / (g.tgt.down.dim * h.tgt.down.dim) := by
        rw [Nat.div_div_eq_div_mul, mul_comm]
      have hds1 : (j / h.src.down.dim) / g.src.down.dim = j / (g.src.down.dim * h.src.down.dim) := by
        rw [Nat.div_div_eq_div_mul, mul_comm]
      have hmt1 : (i / h.tgt.down.dim) % g.tgt.down.dim =
          (i % (g.tgt.down.dim * h.tgt.down.dim)) / h.tgt.down.dim :=
        GObj.div_mod_assoc_mid i g.tgt.down.dim h.tgt.down.dim
      have hms1 : (j / h.src.down.dim) % g.src.down.dim =
          (j % (g.src.down.dim * h.src.down.dim)) / h.src.down.dim :=
        GObj.div_mod_assoc_mid j g.src.down.dim h.src.down.dim
      have hmt2 : i % h.tgt.down.dim =
          (i % (g.tgt.down.dim * h.tgt.down.dim)) % h.tgt.down.dim :=
        (GObj.mod_mul_right_mod' i g.tgt.down.dim h.tgt.down.dim).symm
      have hms2 : j % h.src.down.dim =
          (j % (g.src.down.dim * h.src.down.dim)) % h.src.down.dim :=
        (GObj.mod_mul_right_mod' j g.src.down.dim h.src.down.dim).symm
      change matEntry f ((i / h.tgt.down.dim) / g.tgt.down.dim) ((j / h.src.down.dim) / g.src.down.dim) *
        matEntry g ((i / h.tgt.down.dim) % g.tgt.down.dim) ((j / h.src.down.dim) % g.src.down.dim) *
        matEntry h (i % h.tgt.down.dim) (j % h.src.down.dim) =
        matEntry f (i / (g.tgt.down.dim * h.tgt.down.dim)) (j / (g.src.down.dim * h.src.down.dim)) *
        (matEntry g ((i % (g.tgt.down.dim * h.tgt.down.dim)) / h.tgt.down.dim)
          ((j % (g.src.down.dim * h.src.down.dim)) / h.src.down.dim) *
        matEntry h ((i % (g.tgt.down.dim * h.tgt.down.dim)) % h.tgt.down.dim)
          ((j % (g.src.down.dim * h.src.down.dim)) % h.src.down.dim))
      rw [hdt1, hds1, hmt1, hms1, hmt2, hms2, mul_assoc]
  one_mul f := arr_ext_mat (ULift.ext (one_mul f.src.down)) (ULift.ext (one_mul f.tgt.down)) fun i j hi hj => by
    change matEntry (kronArr (Ob.id (C := D) (ULift.up (1 : GObj))) f) i j = matEntry f i j
    rw [matEntry_kron (Ob.id (C := D) (ULift.up (1 : GObj))) f hi hj]
    have hi' : i < f.tgt.down.dim := by change i < 1 * f.tgt.down.dim at hi; omega
    have hj' : j < f.src.down.dim := by change j < 1 * f.src.down.dim at hj; omega
    rw [Nat.div_eq_of_lt hi', Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj',
      matEntry_id (ULift.up (1 : GObj)) (by decide) (by decide)]
    simp
  mul_one f := arr_ext_mat (ULift.ext (mul_one f.src.down)) (ULift.ext (mul_one f.tgt.down)) fun i j hi hj => by
    change matEntry (kronArr f (Ob.id (C := D) (ULift.up (1 : GObj)))) i j = matEntry f i j
    rw [matEntry_kron f (Ob.id (C := D) (ULift.up (1 : GObj))) hi hj]
    change matEntry f (i / 1) (j / 1) * matEntry (Ob.id (C := D) (ULift.up (1 : GObj))) (i % 1) (j % 1) = _
    rw [Nat.div_one, Nat.div_one, Nat.mod_one, Nat.mod_one,
      matEntry_id (ULift.up (1 : GObj)) (by decide) (by decide)]
    simp

def braidArr (X Y : D.Ob) : D.Arr :=
  arrOfMat (X.down * Y.down) (Y.down * X.down)
    (fun i j => if i / X.down.dim = j % Y.down.dim ∧ i % X.down.dim = j / Y.down.dim
      then 1 else 0)
    (fun i j hne => by
      have h : i.val / X.down.dim = j.val % Y.down.dim ∧
          i.val % X.down.dim = j.val / Y.down.dim := by
        by_contra hnot; simp [hnot] at hne
      change Y.down.deg ⟨i.val / X.down.dim, _⟩ + X.down.deg ⟨i.val % X.down.dim, _⟩ =
        X.down.deg ⟨j.val / Y.down.dim, _⟩ + Y.down.deg ⟨j.val % Y.down.dim, _⟩
      rw [add_comm]
      congr 1
      · congr 1; exact Fin.ext h.2
      · congr 1; exact Fin.ext h.1)

lemma matEntry_braid (X Y : D.Ob) {i j : ℕ}
    (hi : i < (Y.down * X.down).dim) (hj : j < (X.down * Y.down).dim) :
    matEntry (braidArr X Y) i j =
      if i / X.down.dim = j % Y.down.dim ∧ i % X.down.dim = j / Y.down.dim
      then 1 else 0 :=
  matEntry_arrOfMat _ _ _ _ hi hj

lemma div_add_mod_unique {a b m : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b := by
  have hm : 0 < m := Nat.zero_lt_of_lt hb
  refine ⟨?_, ?_⟩
  · rw [mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, add_zero]
  · rw [mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

instance instTensorD : D.Tensor where
  obMonoid := obMonoidD
  arrMonoid := arrMonoidD
  braid := braidArr
  src_mul _ _ := rfl
  tgt_mul _ _ := rfl
  id_one := rfl
  id_mul X Y := arr_ext_mat rfl rfl fun i j hi hj => by
    change matEntry (Ob.id (C := D) (ULift.up (X.down * Y.down))) i j = matEntry (kronArr X.id Y.id) i j
    rw [matEntry_id (ULift.up (X.down * Y.down)) hi hj, matEntry_kron X.id Y.id hi hj]
    have hi1 := GObj.div_lt_of_lt_mul_left hi
    have hj1 := GObj.div_lt_of_lt_mul_left hj
    have hi2 := GObj.mod_lt_of_lt_mul_right hi
    have hj2 := GObj.mod_lt_of_lt_mul_right hj
    change _ = matEntry X.id (i / Y.down.dim) (j / Y.down.dim) * matEntry Y.id (i % Y.down.dim) (j % Y.down.dim)
    rw [matEntry_id X hi1 hj1, matEntry_id Y hi2 hj2]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      by_cases h1 : i / Y.down.dim = j / Y.down.dim
      · by_cases h2 : i % Y.down.dim = j % Y.down.dim
        · exfalso; apply hij
          rw [← Nat.div_add_mod i Y.down.dim, ← Nat.div_add_mod j Y.down.dim, h1, h2]
        · simp [h1, h2]
      · simp [h1]
  comp_mul_comp {f g h k} hfg hhk := arr_ext_mat rfl rfl fun i l hi hl => by
    have hmid : (kronArr g k).tgt = (kronArr f h).src :=
      ULift.ext (by change g.tgt.down * k.tgt.down = f.src.down * h.src.down; rw [congrArg ULift.down hfg, congrArg ULift.down hhk])
    change matEntry (kronArr (Arr.comp f g) (Arr.comp h k)) i l =
      matEntry (Arr.comp (kronArr f h) (kronArr g k)) i l
    rw [matEntry_kron (Arr.comp f g) (Arr.comp h k) hi hl, matEntry_comp hmid hi hl]
    have hi1 := GObj.div_lt_of_lt_mul_left hi
    have hi2 := GObj.mod_lt_of_lt_mul_right hi
    have hl1 := GObj.div_lt_of_lt_mul_left hl
    have hl2 := GObj.mod_lt_of_lt_mul_right hl
    rw [matEntry_comp hfg hi1 hl1, matEntry_comp hhk hi2 hl2, Finset.sum_mul_sum]
    let hequiv : Fin f.src.down.dim × Fin h.src.down.dim ≃ Fin (f.src.down * h.src.down).dim :=
      { toFun := fun p => ⟨p.1.val * h.src.down.dim + p.2.val, by
          calc p.1.val * h.src.down.dim + p.2.val
              < p.1.val * h.src.down.dim + h.src.down.dim := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * h.src.down.dim := by ring
            _ ≤ f.src.down.dim * h.src.down.dim := Nat.mul_le_mul_right _ p.1.isLt⟩
        invFun := fun q => (⟨q.val / h.src.down.dim, GObj.div_lt_of_lt_mul_left q.isLt⟩,
          ⟨q.val % h.src.down.dim, GObj.mod_lt_of_lt_mul_right q.isLt⟩)
        left_inv := fun p => by
          have hd := div_add_mod_unique (a := p.1.val) p.2.isLt
          exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
        right_inv := fun q => Fin.ext (by
          change q.val / h.src.down.dim * h.src.down.dim + q.val % h.src.down.dim = q.val
          rw [mul_comm]; exact Nat.div_add_mod q.val h.src.down.dim) }
    rw [← Fintype.sum_prod_type']
    change _ = ∑ j : Fin (f.src.down * h.src.down).dim, matEntry (kronArr f h) i j.val * matEntry (kronArr g k) j.val l
    refine Fintype.sum_equiv hequiv _ _ fun p => ?_
    have hq := (hequiv p).isLt
    have hq' : (hequiv p).val < (g.tgt.down * k.tgt.down).dim := by
      have : f.src.down * h.src.down = g.tgt.down * k.tgt.down := by
        rw [congrArg ULift.down hfg, congrArg ULift.down hhk]
      rwa [← this]
    rw [matEntry_kron f h hi hq, matEntry_kron g k hq' hl]
    have hd := div_add_mod_unique (a := p.1.val) p.2.isLt
    have hhk_dim : k.tgt.down.dim = h.src.down.dim :=
      congrArg (fun Z : D.Ob => Z.down.dim) hhk
    change matEntry f (i / h.tgt.down.dim) p.1.val * matEntry g p.1.val (l / k.src.down.dim) *
        (matEntry h (i % h.tgt.down.dim) p.2.val * matEntry k p.2.val (l % k.src.down.dim)) =
      (matEntry f (i / h.tgt.down.dim) ((p.1.val * h.src.down.dim + p.2.val) / h.src.down.dim) *
        matEntry h (i % h.tgt.down.dim) ((p.1.val * h.src.down.dim + p.2.val) % h.src.down.dim)) *
      (matEntry g ((p.1.val * h.src.down.dim + p.2.val) / k.tgt.down.dim) (l / k.src.down.dim) *
        matEntry k ((p.1.val * h.src.down.dim + p.2.val) % k.tgt.down.dim) (l % k.src.down.dim))
    rw [hhk_dim, hd.1, hd.2]
    ring
  addMul {f g} hp h := arr_ext_mat rfl rfl fun i j hi hj => by
    have hp' : (kronArr f h).Par (kronArr g h) := by
      obtain ⟨hs, ht⟩ := hp
      exact ⟨ULift.ext (by change f.src.down * h.src.down = g.src.down * h.src.down; rw [congrArg ULift.down hs]),
        ULift.ext (by change f.tgt.down * h.tgt.down = g.tgt.down * h.tgt.down; rw [congrArg ULift.down ht])⟩
    have hi_g : i < (g.tgt.down * h.tgt.down).dim := by
      have : f.tgt.down * h.tgt.down = g.tgt.down * h.tgt.down := by rw [congrArg ULift.down hp.2]
      rwa [← this]
    have hj_g : j < (g.src.down * h.src.down).dim := by
      have : f.src.down * h.src.down = g.src.down * h.src.down := by rw [congrArg ULift.down hp.1]
      rwa [← this]
    change matEntry (kronArr (f + g) h) i j = matEntry (kronArr f h + kronArr g h) i j
    rw [matEntry_kron (f + g) h hi hj, matEntry_add hp' hi hj,
      matEntry_kron f h hi hj, matEntry_kron g h hi_g hj_g]
    have hi1 := GObj.div_lt_of_lt_mul_left hi
    have hj1 := GObj.div_lt_of_lt_mul_left hj
    rw [matEntry_add hp hi1 hj1, add_mul]
  braid_on X Y := ⟨rfl, rfl⟩
  braid_braid X Y := arr_ext_mat rfl rfl fun i k hi hk => by
    change matEntry (Arr.comp (braidArr X Y) (braidArr Y X)) i k =
      matEntry (Ob.id (C := D) (ULift.up (Y.down * X.down))) i k
    rw [matEntry_comp (f := braidArr X Y) (g := braidArr Y X) rfl hi hk,
      matEntry_id (ULift.up (Y.down * X.down)) hi hk]
    let j0_val := i % X.down.dim * Y.down.dim + i / X.down.dim
    have hj0_lt : j0_val < (X.down * Y.down).dim := by
      have hi1 := GObj.div_lt_of_lt_mul_left hi
      have hi2 := GObj.mod_lt_of_lt_mul_right hi
      calc i % X.down.dim * Y.down.dim + i / X.down.dim
          < i % X.down.dim * Y.down.dim + Y.down.dim := Nat.add_lt_add_left hi1 _
        _ = (i % X.down.dim + 1) * Y.down.dim := by ring
        _ ≤ X.down.dim * Y.down.dim := Nat.mul_le_mul_right _ hi2
    rw [Finset.sum_eq_single ⟨j0_val, hj0_lt⟩]
    · rw [matEntry_braid X Y hi hj0_lt, matEntry_braid Y X hj0_lt hk]
      have hd := div_add_mod_unique (a := i % X.down.dim) (GObj.div_lt_of_lt_mul_left hi)
      simp only [j0_val, hd.1, hd.2, and_self, ↓reduceIte, one_mul]
      by_cases hik : i = k
      · subst hik; simp
      · rw [if_neg hik, if_neg]
        rintro ⟨h1, h2⟩
        apply hik
        rw [← Nat.div_add_mod i X.down.dim, ← Nat.div_add_mod k X.down.dim, h1, h2]
    · intro j _ hj
      rw [matEntry_braid X Y hi j.isLt, if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      apply hj; apply Fin.ext
      change j.val = i % X.down.dim * Y.down.dim + i / X.down.dim
      rw [h1, h2, mul_comm]
      exact (Nat.div_add_mod j.val Y.down.dim).symm
    · intro h; exact (h (Finset.mem_univ _)).elim
  braid_nat f g := arr_ext_mat rfl rfl fun i k hi hk => by
    change matEntry (Arr.comp (braidArr f.tgt g.tgt) (kronArr f g)) i k =
      matEntry (Arr.comp (kronArr g f) (braidArr f.src g.src)) i k
    rw [matEntry_comp (f := braidArr f.tgt g.tgt) (g := kronArr f g) rfl hi hk,
      matEntry_comp (f := kronArr g f) (g := braidArr f.src g.src) rfl hi hk]
    have hi1 := GObj.div_lt_of_lt_mul_left hi
    have hi2 := GObj.mod_lt_of_lt_mul_right hi
    have hk1 := GObj.div_lt_of_lt_mul_left hk
    have hk2 := GObj.mod_lt_of_lt_mul_right hk
    let jL := i % f.tgt.down.dim * g.tgt.down.dim + i / f.tgt.down.dim
    have hjL : jL < (f.tgt.down * g.tgt.down).dim := by
      calc i % f.tgt.down.dim * g.tgt.down.dim + i / f.tgt.down.dim
          < i % f.tgt.down.dim * g.tgt.down.dim + g.tgt.down.dim := Nat.add_lt_add_left hi1 _
        _ = (i % f.tgt.down.dim + 1) * g.tgt.down.dim := by ring
        _ ≤ f.tgt.down.dim * g.tgt.down.dim := Nat.mul_le_mul_right _ hi2
    let jR := k % g.src.down.dim * f.src.down.dim + k / g.src.down.dim
    have hjR : jR < (g.src.down * f.src.down).dim := by
      calc k % g.src.down.dim * f.src.down.dim + k / g.src.down.dim
          < k % g.src.down.dim * f.src.down.dim + f.src.down.dim := Nat.add_lt_add_left hk1 _
        _ = (k % g.src.down.dim + 1) * f.src.down.dim := by ring
        _ ≤ g.src.down.dim * f.src.down.dim := Nat.mul_le_mul_right _ hk2
    rw [Finset.sum_eq_single ⟨jL, hjL⟩, Finset.sum_eq_single ⟨jR, hjR⟩]
    · rw [matEntry_braid f.tgt g.tgt hi hjL, matEntry_kron f g hjL hk,
        matEntry_kron g f hi hjR, matEntry_braid f.src g.src hjR hk]
      have hdL := div_add_mod_unique (a := i % f.tgt.down.dim) hi1
      have hdR := div_add_mod_unique (a := k % g.src.down.dim) hk1
      dsimp only [jL, jR]
      rw [hdL.1, hdL.2, hdR.1, hdR.2]
      simp only [and_self, ↓reduceIte, one_mul, mul_one]
      rw [mul_comm]
    · intro j _ hj
      rw [matEntry_braid f.src g.src j.isLt hk, if_neg, mul_zero]
      rintro ⟨h1, h2⟩; apply hj; apply Fin.ext
      change j.val = k % g.src.down.dim * f.src.down.dim + k / g.src.down.dim
      rw [← h1, ← h2, mul_comm]; exact (Nat.div_add_mod j.val f.src.down.dim).symm
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj
      rw [matEntry_braid f.tgt g.tgt hi j.isLt, if_neg, zero_mul]
      rintro ⟨h1, h2⟩; apply hj; apply Fin.ext
      change j.val = i % f.tgt.down.dim * g.tgt.down.dim + i / f.tgt.down.dim
      rw [h1, h2, mul_comm]; exact (Nat.div_add_mod j.val g.tgt.down.dim).symm
    · intro h; exact (h (Finset.mem_univ _)).elim
  braid_mul X Y Z := arr_ext_mat (ULift.ext (mul_assoc X.down Y.down Z.down))
    (ULift.ext (mul_assoc Z.down X.down Y.down).symm) fun i k hi hk => by
    have hmid : (kronArr X.id (braidArr Y Z)).tgt = (kronArr (braidArr X Z) Y.id).src :=
      ULift.ext (mul_assoc X.down Z.down Y.down).symm
    change matEntry (braidArr (ULift.up (X.down * Y.down)) Z) i k =
      matEntry (Arr.comp (kronArr (braidArr X Z) Y.id) (kronArr X.id (braidArr Y Z))) i k
    have hi' : i < ((Z.down * X.down) * Y.down).dim := by
      have : (Z.down * (X.down * Y.down)).dim = ((Z.down * X.down) * Y.down).dim :=
        congrArg GObj.dim (mul_assoc Z.down X.down Y.down).symm
      rwa [← this]
    have hk' : k < (X.down * (Y.down * Z.down)).dim := by
      have : ((X.down * Y.down) * Z.down).dim = (X.down * (Y.down * Z.down)).dim :=
        congrArg GObj.dim (mul_assoc X.down Y.down Z.down)
      rwa [← this]
    rw [matEntry_braid (ULift.up (X.down * Y.down)) Z hi hk, matEntry_comp hmid hi' hk']
    have hZ : 0 < Z.down.dim := GObj.pos_right_of_lt_mul hk
    have hXY : 0 < (X.down * Y.down).dim := GObj.pos_right_of_lt_mul hi
    have hY : 0 < Y.down.dim := Nat.pos_of_mul_pos_left hXY
    let z0 := i / (X.down.dim * Y.down.dim)
    let x0 := (i % (X.down.dim * Y.down.dim)) / Y.down.dim
    let y0 := i % Y.down.dim
    have hz0 : z0 < Z.down.dim := GObj.div_lt_of_lt_mul_left hi
    have hx0 : x0 < X.down.dim := GObj.div_lt_of_lt_mul_left (GObj.mod_lt_of_lt_mul_right hi)
    have hy0 : y0 < Y.down.dim := Nat.mod_lt i hY
    let j0 := (x0 * Z.down.dim + z0) * Y.down.dim + y0
    have hj0 : j0 < ((X.down * Z.down) * Y.down).dim := by
      have hxz : x0 * Z.down.dim + z0 < X.down.dim * Z.down.dim := by
        calc x0 * Z.down.dim + z0 < x0 * Z.down.dim + Z.down.dim := Nat.add_lt_add_left hz0 _
          _ = (x0 + 1) * Z.down.dim := by ring
          _ ≤ X.down.dim * Z.down.dim := Nat.mul_le_mul_right _ hx0
      calc (x0 * Z.down.dim + z0) * Y.down.dim + y0
          < (x0 * Z.down.dim + z0) * Y.down.dim + Y.down.dim := Nat.add_lt_add_left hy0 _
        _ = (x0 * Z.down.dim + z0 + 1) * Y.down.dim := by ring
        _ ≤ (X.down.dim * Z.down.dim) * Y.down.dim := Nat.mul_le_mul_right _ hxz
    have hdi_div : (i / Y.down.dim) / X.down.dim = z0 := by
      dsimp only [z0]; rw [Nat.div_div_eq_div_mul, mul_comm]
    have hdi_mod : (i / Y.down.dim) % X.down.dim = x0 :=
      GObj.div_mod_assoc_mid i X.down.dim Y.down.dim
    rw [Finset.sum_eq_single ⟨j0, hj0⟩]
    · have hj0' : j0 < (X.down * (Z.down * Y.down)).dim := by
        have : ((X.down * Z.down) * Y.down).dim = (X.down * (Z.down * Y.down)).dim :=
          congrArg GObj.dim (mul_assoc X.down Z.down Y.down)
        rwa [← this]
      rw [matEntry_kron (braidArr X Z) Y.id hi' hj0, matEntry_kron X.id (braidArr Y Z) hj0' hk']
      have hd_j0 := div_add_mod_unique (a := x0 * Z.down.dim + z0) hy0
      have hd_xz := div_add_mod_unique (a := x0) hz0
      have h_j0_zy : j0 / (Z.down.dim * Y.down.dim) = x0 ∧
          j0 % (Z.down.dim * Y.down.dim) = z0 * Y.down.dim + y0 := by
        have hzy : z0 * Y.down.dim + y0 < Z.down.dim * Y.down.dim := by
          calc z0 * Y.down.dim + y0 < z0 * Y.down.dim + Y.down.dim := Nat.add_lt_add_left hy0 _
            _ = (z0 + 1) * Y.down.dim := by ring
            _ ≤ Z.down.dim * Y.down.dim := Nat.mul_le_mul_right _ hz0
        have heq : j0 = x0 * (Z.down.dim * Y.down.dim) + (z0 * Y.down.dim + y0) := by
          dsimp only [j0]; ring
        rw [heq]
        exact div_add_mod_unique hzy
      have hd_zy := div_add_mod_unique (a := z0) hy0
      change _ = (matEntry (braidArr X Z) (i / Y.down.dim) (j0 / Y.down.dim) *
          matEntry Y.id (i % Y.down.dim) (j0 % Y.down.dim)) *
        (matEntry X.id (j0 / (Z.down * Y.down).dim) (k / (Y.down * Z.down).dim) *
          matEntry (braidArr Y Z) (j0 % (Z.down * Y.down).dim) (k % (Y.down * Z.down).dim))
      rw [matEntry_braid X Z (GObj.div_lt_of_lt_mul_left hi') (GObj.div_lt_of_lt_mul_left hj0),
        matEntry_id Y (GObj.mod_lt_of_lt_mul_right hi') (GObj.mod_lt_of_lt_mul_right hj0),
        matEntry_id X (GObj.div_lt_of_lt_mul_left hj0') (GObj.div_lt_of_lt_mul_left hk'),
        matEntry_braid Y Z (GObj.mod_lt_of_lt_mul_right hj0') (GObj.mod_lt_of_lt_mul_right hk')]
      change (if i / (X.down.dim * Y.down.dim) = k % Z.down.dim ∧
          i % (X.down.dim * Y.down.dim) = k / Z.down.dim then 1 else 0) =
        ((if (i / Y.down.dim) / X.down.dim = (j0 / Y.down.dim) % Z.down.dim ∧
            (i / Y.down.dim) % X.down.dim = (j0 / Y.down.dim) / Z.down.dim then 1 else 0) *
          (if i % Y.down.dim = j0 % Y.down.dim then 1 else 0)) *
        ((if j0 / (Z.down.dim * Y.down.dim) = k / (Y.down.dim * Z.down.dim) then 1 else 0) *
          (if (j0 % (Z.down.dim * Y.down.dim)) / Y.down.dim = (k % (Y.down.dim * Z.down.dim)) % Z.down.dim ∧
            (j0 % (Z.down.dim * Y.down.dim)) % Y.down.dim = (k % (Y.down.dim * Z.down.dim)) / Z.down.dim then 1 else 0))
      rw [hdi_div, hdi_mod, hd_j0.1, hd_j0.2, hd_xz.1, hd_xz.2, h_j0_zy.1, h_j0_zy.2, hd_zy.1, hd_zy.2,
        GObj.mod_mul_right_mod']
      simp only [and_self, ↓reduceIte, mul_one, one_mul, y0]
      have hk_x : k / (Y.down.dim * Z.down.dim) = (k / Z.down.dim) / Y.down.dim := by
        rw [Nat.div_div_eq_div_mul, mul_comm]
      have hk_y : (k % (Y.down.dim * Z.down.dim)) / Z.down.dim = (k / Z.down.dim) % Y.down.dim :=
        (GObj.div_mod_assoc_mid k Y.down.dim Z.down.dim).symm
      rw [hk_x, hk_y]
      by_cases hcond : z0 = k % Z.down.dim ∧ i % (X.down.dim * Y.down.dim) = k / Z.down.dim
      · have hx_eq : x0 = (k / Z.down.dim) / Y.down.dim := by dsimp only [x0]; rw [hcond.2]
        have hy_eq : i % Y.down.dim = (k / Z.down.dim) % Y.down.dim := by
          rw [← GObj.mod_mul_right_mod' i X.down.dim Y.down.dim, hcond.2]
        simp [z0, hcond.1, hcond.2, hx_eq, hy_eq]
      · rw [if_neg hcond]
        by_cases h1 : x0 = (k / Z.down.dim) / Y.down.dim
        · rw [if_pos h1, one_mul, if_neg]
          rintro ⟨h2, h3⟩
          apply hcond
          refine ⟨h2, ?_⟩
          rw [← Nat.div_add_mod (i % (X.down.dim * Y.down.dim)) Y.down.dim,
            ← Nat.div_add_mod (k / Z.down.dim) Y.down.dim, GObj.mod_mul_right_mod']
          change Y.down.dim * x0 + i % Y.down.dim = _
          rw [h1, h3]
        · simp [h1]
    · intro j _ hj
      have hj_lt : j.val < ((X.down * Z.down) * Y.down).dim := j.isLt
      rw [matEntry_kron (braidArr X Z) Y.id hi' hj_lt]
      change matEntry (braidArr X Z) (i / Y.down.dim) (j.val / Y.down.dim) *
          matEntry Y.id (i % Y.down.dim) (j.val % Y.down.dim) * _ = 0
      rw [matEntry_braid X Z (GObj.div_lt_of_lt_mul_left hi') (GObj.div_lt_of_lt_mul_left hj_lt),
        matEntry_id Y (GObj.mod_lt_of_lt_mul_right hi') (GObj.mod_lt_of_lt_mul_right hj_lt)]
      by_cases hcond : ((i / Y.down.dim) / X.down.dim = (j.val / Y.down.dim) % Z.down.dim ∧
          (i / Y.down.dim) % X.down.dim = (j.val / Y.down.dim) / Z.down.dim) ∧
          i % Y.down.dim = j.val % Y.down.dim
      · exfalso; apply hj; apply Fin.ext
        change j.val = (x0 * Z.down.dim + z0) * Y.down.dim + y0
        rw [← Nat.div_add_mod j.val Y.down.dim, ← Nat.div_add_mod (j.val / Y.down.dim) Z.down.dim]
        rw [← hcond.1.1, ← hcond.1.2, ← hcond.2, hdi_div, hdi_mod]
        dsimp only [y0]; ring
      · by_cases h1 : (i / Y.down.dim) / X.down.dim = (j.val / Y.down.dim) % Z.down.dim ∧
            (i / Y.down.dim) % X.down.dim = (j.val / Y.down.dim) / Z.down.dim
        · have h2 : i % Y.down.dim ≠ j.val % Y.down.dim := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma arrLin_kron_id (f : D.Arr) (X : D.Ob) (v : Fin (f.src.down * X.down).dim → KB)
    (i : Fin f.tgt.down.dim) (t : Fin X.down.dim) :
    arrLin (f * X.id) v ⟨i.val * X.down.dim + t.val, by
      change i.val * X.down.dim + t.val < f.tgt.down.dim * X.down.dim
      calc i.val * X.down.dim + t.val < i.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
        _ = (i.val + 1) * X.down.dim := by ring
        _ ≤ f.tgt.down.dim * X.down.dim := Nat.mul_le_mul_right _ i.isLt⟩ =
      arrLin f (fun j : Fin f.src.down.dim => v ⟨j.val * X.down.dim + t.val, by
        change j.val * X.down.dim + t.val < f.src.down.dim * X.down.dim
        calc j.val * X.down.dim + t.val < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
          _ = (j.val + 1) * X.down.dim := by ring
          _ ≤ f.src.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt⟩) i := by
  change arrLin (kronArr f X.id) v _ = _
  have hL := arrLin_apply_eq_sum (kronArr f X.id) v ⟨i.val * X.down.dim + t.val, by
    change i.val * X.down.dim + t.val < f.tgt.down.dim * X.down.dim
    calc i.val * X.down.dim + t.val < i.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
      _ = (i.val + 1) * X.down.dim := by ring
      _ ≤ f.tgt.down.dim * X.down.dim := Nat.mul_le_mul_right _ i.isLt⟩
  rw [hL, arrLin_apply_eq_sum]
  let hequiv : Fin f.src.down.dim × Fin X.down.dim ≃ Fin (f.src.down * X.down).dim :=
    { toFun := fun p => ⟨p.1.val * X.down.dim + p.2.val, by
        change p.1.val * X.down.dim + p.2.val < f.src.down.dim * X.down.dim
        calc p.1.val * X.down.dim + p.2.val < p.1.val * X.down.dim + X.down.dim := Nat.add_lt_add_left p.2.isLt _
          _ = (p.1.val + 1) * X.down.dim := by ring
          _ ≤ f.src.down.dim * X.down.dim := Nat.mul_le_mul_right _ p.1.isLt⟩
      invFun := fun q => (⟨q.val / X.down.dim, GObj.div_lt_of_lt_mul_left q.isLt⟩,
        ⟨q.val % X.down.dim, GObj.mod_lt_of_lt_mul_right q.isLt⟩)
      left_inv := fun p => by
        have hd := div_add_mod_unique (a := p.1.val) p.2.isLt
        exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
      right_inv := fun q => Fin.ext (by
        change q.val / X.down.dim * X.down.dim + q.val % X.down.dim = q.val
        rw [mul_comm]; exact Nat.div_add_mod q.val X.down.dim) }
  change ∑ q : Fin (f.src.down * X.down).dim, matEntry (kronArr f X.id) (i.val * X.down.dim + t.val) q.val * v q = _
  rw [← Fintype.sum_equiv hequiv
    (fun p => matEntry (kronArr f X.id) (i.val * X.down.dim + t.val) (hequiv p).val * v (hequiv p))
    (fun q => matEntry (kronArr f X.id) (i.val * X.down.dim + t.val) q.val * v q)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single t]
  · have hi : i.val * X.down.dim + t.val < (f.tgt.down * X.down).dim := by
      change i.val * X.down.dim + t.val < f.tgt.down.dim * X.down.dim
      calc i.val * X.down.dim + t.val < i.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
        _ = (i.val + 1) * X.down.dim := by ring
        _ ≤ f.tgt.down.dim * X.down.dim := Nat.mul_le_mul_right _ i.isLt
    have hj : j.val * X.down.dim + t.val < (f.src.down * X.down).dim := by
      change j.val * X.down.dim + t.val < f.src.down.dim * X.down.dim
      calc j.val * X.down.dim + t.val < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
        _ = (j.val + 1) * X.down.dim := by ring
        _ ≤ f.src.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt
    change matEntry (kronArr f X.id) (i.val * X.down.dim + t.val) (j.val * X.down.dim + t.val) * _ = _
    rw [matEntry_kron f X.id hi hj]
    change matEntry f ((i.val * X.down.dim + t.val) / X.down.dim) ((j.val * X.down.dim + t.val) / X.down.dim) *
      matEntry X.id ((i.val * X.down.dim + t.val) % X.down.dim) ((j.val * X.down.dim + t.val) % X.down.dim) * _ = _
    have hdi := div_add_mod_unique (a := i.val) t.isLt
    have hdj := div_add_mod_unique (a := j.val) t.isLt
    rw [hdi.1, hdi.2, hdj.1, hdj.2, matEntry_id X t.isLt t.isLt]
    simp [hequiv]
  · intro s _ hs
    have hi : i.val * X.down.dim + t.val < (f.tgt.down * X.down).dim := by
      change i.val * X.down.dim + t.val < f.tgt.down.dim * X.down.dim
      calc i.val * X.down.dim + t.val < i.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
        _ = (i.val + 1) * X.down.dim := by ring
        _ ≤ f.tgt.down.dim * X.down.dim := Nat.mul_le_mul_right _ i.isLt
    have hj : j.val * X.down.dim + s.val < (f.src.down * X.down).dim := by
      change j.val * X.down.dim + s.val < f.src.down.dim * X.down.dim
      calc j.val * X.down.dim + s.val < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left s.isLt _
        _ = (j.val + 1) * X.down.dim := by ring
        _ ≤ f.src.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt
    change matEntry (kronArr f X.id) (i.val * X.down.dim + t.val) (j.val * X.down.dim + s.val) * _ = 0
    rw [matEntry_kron f X.id hi hj]
    change matEntry f ((i.val * X.down.dim + t.val) / X.down.dim) ((j.val * X.down.dim + s.val) / X.down.dim) *
      matEntry X.id ((i.val * X.down.dim + t.val) % X.down.dim) ((j.val * X.down.dim + s.val) % X.down.dim) * _ = 0
    have hdi := div_add_mod_unique (a := i.val) t.isLt
    have hdj := div_add_mod_unique (a := j.val) s.isLt
    rw [hdi.2, hdj.2, matEntry_id X t.isLt s.isLt,
      if_neg (fun h => hs (Fin.ext h.symm)), mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ t)).elim

instance instBiexactD : D.Biexact where
  flat X f g hex := by
    refine ⟨by rw [Tensor.tgt_mul, Tensor.src_mul, hex.mid]; rfl, ?_⟩
    cases f with | mk sf tf rf gf =>
    cases g with | mk sg tg rg gg =>
    have hmid : tf = sg := hex.mid
    dsimp at hmid; subst hmid
    apply cut_eq_of_slice_eq (im_le_full _) (ker_le_full _)
    have hker : slice (({ src := tf, tgt := tg, run := rg, good := gg } : D.Arr) * X.id).ker
        (({ src := sf, tgt := tf, run := rf, good := gf } : D.Arr) * X.id).tgt.down =
        LinearMap.ker (arrLin (({ src := tf, tgt := tg, run := rg, good := gg } : D.Arr) * X.id)) :=
      slice_ker _
    rw [slice_im, hker]
    have hex_sub : LinearMap.range (arrLin ⟨sf, tf, rf, gf⟩) = LinearMap.ker (arrLin ⟨tf, tg, rg, gg⟩) := by
      rw [← slice_im, ← slice_ker]
      exact congrArg (fun U => slice U tf.down) hex.eq
    ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      funext k
      have hk1 : k.val / X.down.dim < tg.down.dim := GObj.div_lt_of_lt_mul_left k.isLt
      have hk2 : k.val % X.down.dim < X.down.dim := GObj.mod_lt_of_lt_mul_right k.isLt
      have hk_eq : k = ⟨(k.val / X.down.dim) * X.down.dim + k.val % X.down.dim, by
          change (k.val / X.down.dim) * X.down.dim + k.val % X.down.dim < tg.down.dim * X.down.dim
          rw [mul_comm, Nat.div_add_mod]; exact k.isLt⟩ :=
        Fin.ext (by change k.val = (k.val / X.down.dim) * X.down.dim + k.val % X.down.dim; rw [mul_comm, Nat.div_add_mod])
      have hstep := arrLin_kron_id ⟨tf, tg, rg, gg⟩ X (arrLin (⟨sf, tf, rf, gf⟩ * X.id) u)
        ⟨k.val / X.down.dim, hk1⟩ ⟨k.val % X.down.dim, hk2⟩
      rw [hk_eq]
      change arrLin (⟨tf, tg, rg, gg⟩ * X.id) (arrLin (⟨sf, tf, rf, gf⟩ * X.id) u) _ = 0
      rw [hstep]
      dsimp only
      have hcol : (fun j : Fin tf.down.dim => arrLin (⟨sf, tf, rf, gf⟩ * X.id) u
            ⟨j.val * X.down.dim + k.val % X.down.dim, by
              change j.val * X.down.dim + k.val % X.down.dim < tf.down.dim * X.down.dim
              calc j.val * X.down.dim + k.val % X.down.dim < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left hk2 _
                _ = (j.val + 1) * X.down.dim := by ring
                _ ≤ tf.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt⟩) =
          arrLin ⟨sf, tf, rf, gf⟩ (fun j : Fin sf.down.dim => u
            ⟨j.val * X.down.dim + k.val % X.down.dim, by
              change j.val * X.down.dim + k.val % X.down.dim < sf.down.dim * X.down.dim
              calc j.val * X.down.dim + k.val % X.down.dim < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left hk2 _
                _ = (j.val + 1) * X.down.dim := by ring
                _ ≤ sf.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt⟩) := by
        funext j; exact arrLin_kron_id ⟨sf, tf, rf, gf⟩ X u j ⟨k.val % X.down.dim, hk2⟩
      have hmem : arrLin ⟨sf, tf, rf, gf⟩ (fun j : Fin sf.down.dim => u
          ⟨j.val * X.down.dim + k.val % X.down.dim, by
            change j.val * X.down.dim + k.val % X.down.dim < sf.down.dim * X.down.dim
            calc j.val * X.down.dim + k.val % X.down.dim < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left hk2 _
              _ = (j.val + 1) * X.down.dim := by ring
              _ ≤ sf.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt⟩) ∈ LinearMap.ker (arrLin ⟨tf, tg, rg, gg⟩) := by
        rw [← hex_sub]; exact ⟨_, rfl⟩
      rw [LinearMap.mem_ker] at hmem
      exact (congrFun (congrArg (arrLin ⟨tf, tg, rg, gg⟩) hcol) ⟨k.val / X.down.dim, hk1⟩).trans
        (congrFun hmem ⟨k.val / X.down.dim, hk1⟩)
    · intro hw
      have hw0 : arrLin (⟨tf, tg, rg, gg⟩ * X.id) w = 0 := hw
      have hcol_ker : ∀ t : Fin X.down.dim,
          ∃ u : Fin sf.down.dim → KB,
            arrLin ⟨sf, tf, rf, gf⟩ u = fun i : Fin tf.down.dim => w ⟨i.val * X.down.dim + t.val, by
              change i.val * X.down.dim + t.val < tf.down.dim * X.down.dim
              calc i.val * X.down.dim + t.val < i.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
                _ = (i.val + 1) * X.down.dim := by ring
                _ ≤ tf.down.dim * X.down.dim := Nat.mul_le_mul_right _ i.isLt⟩ := by
        intro t
        have hmem : (fun i : Fin tf.down.dim => w ⟨i.val * X.down.dim + t.val, by
            change i.val * X.down.dim + t.val < tf.down.dim * X.down.dim
            calc i.val * X.down.dim + t.val < i.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
              _ = (i.val + 1) * X.down.dim := by ring
              _ ≤ tf.down.dim * X.down.dim := Nat.mul_le_mul_right _ i.isLt⟩) ∈
            LinearMap.ker (arrLin ⟨tf, tg, rg, gg⟩) := by
          rw [LinearMap.mem_ker]
          funext i
          exact (arrLin_kron_id ⟨tf, tg, rg, gg⟩ X w i t).symm.trans (congrFun hw0 ⟨i.val * X.down.dim + t.val, by
            change i.val * X.down.dim + t.val < tg.down.dim * X.down.dim
            calc i.val * X.down.dim + t.val < i.val * X.down.dim + X.down.dim := Nat.add_lt_add_left t.isLt _
              _ = (i.val + 1) * X.down.dim := by ring
              _ ≤ tg.down.dim * X.down.dim := Nat.mul_le_mul_right _ i.isLt⟩)
        rw [← hex_sub] at hmem
        exact hmem
      choose u hu using hcol_ker
      refine ⟨fun k => u ⟨k.val % X.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩
        ⟨k.val / X.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩, ?_⟩
      funext k
      have hk1 : k.val / X.down.dim < tf.down.dim := GObj.div_lt_of_lt_mul_left k.isLt
      have hk2 : k.val % X.down.dim < X.down.dim := GObj.mod_lt_of_lt_mul_right k.isLt
      have hk_eq : k = ⟨(k.val / X.down.dim) * X.down.dim + k.val % X.down.dim, by
          change (k.val / X.down.dim) * X.down.dim + k.val % X.down.dim < tf.down.dim * X.down.dim
          rw [mul_comm, Nat.div_add_mod]; exact k.isLt⟩ :=
        Fin.ext (by change k.val = (k.val / X.down.dim) * X.down.dim + k.val % X.down.dim; rw [mul_comm, Nat.div_add_mod])
      have hstep := arrLin_kron_id ⟨sf, tf, rf, gf⟩ X
        (fun k : Fin (sf.down * X.down).dim => u ⟨k.val % X.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩
          ⟨k.val / X.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩)
        ⟨k.val / X.down.dim, hk1⟩ ⟨k.val % X.down.dim, hk2⟩
      rw [hk_eq]
      change arrLin (⟨sf, tf, rf, gf⟩ * X.id)
        (fun k : Fin (sf.down * X.down).dim => u ⟨k.val % X.down.dim, GObj.mod_lt_of_lt_mul_right k.isLt⟩
          ⟨k.val / X.down.dim, GObj.div_lt_of_lt_mul_left k.isLt⟩) _ = _
      rw [hstep]
      dsimp only
      have harg : (fun j : Fin sf.down.dim => u ⟨(j.val * X.down.dim + k.val % X.down.dim) % X.down.dim,
            GObj.mod_lt_of_lt_mul_right (a := sf.down.dim) (b := X.down.dim) (by
              calc j.val * X.down.dim + k.val % X.down.dim < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left hk2 _
                _ = (j.val + 1) * X.down.dim := by ring
                _ ≤ sf.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt)⟩
            ⟨(j.val * X.down.dim + k.val % X.down.dim) / X.down.dim,
            GObj.div_lt_of_lt_mul_left (a := sf.down.dim) (b := X.down.dim) (by
              calc j.val * X.down.dim + k.val % X.down.dim < j.val * X.down.dim + X.down.dim := Nat.add_lt_add_left hk2 _
                _ = (j.val + 1) * X.down.dim := by ring
                _ ≤ sf.down.dim * X.down.dim := Nat.mul_le_mul_right _ j.isLt)⟩) =
          u ⟨k.val % X.down.dim, hk2⟩ := by
        funext j
        have hd := div_add_mod_unique (a := j.val) hk2
        exact congrArg₂ u (Fin.ext hd.2) (Fin.ext hd.1)
      exact (congrFun (congrArg (arrLin ⟨sf, tf, rf, gf⟩) harg) ⟨k.val / X.down.dim, hk1⟩).trans
        (congrFun (hu ⟨k.val % X.down.dim, hk2⟩) ⟨k.val / X.down.dim, hk1⟩)

end Conjectures.Cuts.DyadicRefute

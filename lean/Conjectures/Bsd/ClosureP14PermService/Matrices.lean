import Mathlib
import Conjectures.Bsd.ClosureExportRadcomCatStackB
import Conjectures.Bsd.ClosureP14PermService.Estimates

noncomputable section

/- Act on stacks by rational matrices. Prove composition and invertibility of the row maps directly by block multiplication. -/

section P14RatLinear

namespace Conjectures.Bsd.SeedC03.Sheet.Ob

variable {C : Sheet} {W X Y Z : C.Ob}

structure Hom (X Y : C.Ob) where
  arr : C.Arr
  on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On arr X Y)

abbrev End (X : C.Ob) := X.Hom X

namespace Hom

variable {f g : X.Hom Y}

theorem ext (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

theorem arr_injective : Function.Injective (Hom.arr : X.Hom Y → _) :=
  fun _ _ => ext

@[simp] theorem src_arr (f : X.Hom Y) : f.arr.src = X := f.on.src
@[simp] theorem tgt_arr (f : X.Hom Y) : f.arr.tgt = Y := f.on.tgt

theorem par (f g : X.Hom Y) : f.arr.Par g.arr := f.on.par g.on

def comp (g : Y.Hom Z) (f : X.Hom Y) : X.Hom Z :=
  ⟨(Conjectures.Bsd.SeedC03.Sheet.Arr.comp g.arr f.arr), g.on.comp f.on⟩

@[simp] theorem arr_comp (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).arr = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp g.arr f.arr) := rfl

theorem comp_assoc (h : Y.Hom Z) (g : X.Hom Y) (f : W.Hom X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (X.Hom Y) := ⟨⟨X.zero Y, ⟨rfl, rfl⟩⟩⟩
instance : Add (X.Hom Y) := ⟨fun f g => ⟨f.arr + g.arr, ⟨f.on.src, f.on.tgt⟩⟩⟩
instance : Neg (X.Hom Y) := ⟨fun f => ⟨-f.arr, f.on.neg⟩⟩
instance : One (X.Hom X) := ⟨⟨X.id, ⟨rfl, rfl⟩⟩⟩
instance : Mul (X.Hom X) := ⟨comp⟩

@[simp] theorem arr_zero : (0 : X.Hom Y).arr = X.zero Y := rfl
@[simp] theorem arr_add (f g : X.Hom Y) : (f + g).arr = f.arr + g.arr := rfl
@[simp] theorem arr_neg (f : X.Hom Y) : (-f).arr = -f.arr := rfl

@[simp] theorem arr_one : (1 : X.Hom X).arr = X.id := rfl
@[simp] theorem arr_mul (f g : X.Hom X) : (f * g).arr = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f.arr g.arr) := rfl

instance : AddCommGroup (X.Hom Y) where
  nsmul := nsmulRec
  zsmul := zsmulRec; add_assoc f g h := ext (Arr.add_assoc_of (f.par g) (g.par h)); add_comm f g := ext (Arr.add_comm_of (f.par g)); add_zero f := ext (Arr.add_zero_arr f.arr _ _)
  zero_add f := ext ((Arr.add_comm_of (par 0 f)).trans (Arr.add_zero_arr f.arr _ _))
  neg_add_cancel f := by
    apply ext
    rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr]
    simp

@[simp] theorem arr_sub (f g : X.Hom Y) : (f - g).arr = f.arr - g.arr := rfl

@[simp] theorem one_comp (f : X.Hom Y) : (1 : Y.End).comp f = f :=
  ext (Arr.id_comp f.on.tgt)

@[simp] theorem comp_one (f : X.Hom Y) : f.comp 1 = f :=
  ext (Arr.comp_id f.on.src)

@[simp] theorem zero_comp (f : X.Hom Y) : (0 : Y.Hom Z).comp f = 0 := by
  apply ext
  simp [Arr.zero_comp]

@[simp] theorem comp_zero (f : X.Hom Y) : f.comp (0 : Z.Hom X) = 0 := by
  apply ext
  simp [Arr.comp_zero]

theorem add_comp (g g' : Y.Hom Z) (f : X.Hom Y) :
    (g + g').comp f = g.comp f + g'.comp f :=
  ext (Arr.add_comp (g.par g') _)

theorem comp_add (g : Y.Hom Z) (f f' : X.Hom Y) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext (Arr.comp_add _ (f.par f'))

instance : Ring (X.Hom X) where
  mul_assoc := comp_assoc
  one_mul := one_comp
  mul_one := comp_one
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

end Hom

end Conjectures.Bsd.SeedC03.Sheet.Ob

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} {X Y : C.Ob} {f g : C.Arr}

namespace Center

theorem ext {z w : C.Center} (h : ∀ X, z.app X = w.app X) : z = w := by
  cases z; cases w; cases funext h; rfl

@[simp] theorem src_app (z : C.Center) (X) : (z.app X).src = X := (z.on X).src
@[simp] theorem tgt_app (z : C.Center) (X) : (z.app X).tgt = X := (z.on X).tgt

theorem natural_on (z : C.Center) (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (z.app X)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (z.app Y) f) := h.src ▸ h.tgt ▸ z.natural f

theorem app_mem (z : C.Center) {U : C.Cut} (hu : U ≤ X.full) {x : C.El}
    (hx : x ∈ U) : z.app X x ∈ U :=
  Arr.map_le_iff.mp (z.stable X U hu) _ hx

instance : Zero C.Center := ⟨{
  app X := X.zero X
  on X := ⟨rfl, rfl⟩
  natural f := by rw [Arr.comp_zero, Arr.zero_comp]
  stable X U _ := Arr.map_le_iff.mpr fun _ _ => U.zero_mem }⟩

instance : One C.Center := ⟨{
  app X := X.id
  on X := ⟨rfl, rfl⟩
  natural f := by rw [Arr.comp_id rfl, Arr.id_comp rfl]
  stable X U _ := Arr.map_le_iff.mpr fun _ hx => X.id_mem_of_mem hx }⟩

instance : Add C.Center := ⟨fun z w => {
  app X := z.app X + w.app X
  on X := ⟨(z.on X).src, (z.on X).tgt⟩
  natural f := by
    rw [Arr.comp_add, Arr.add_comp, z.natural, w.natural] <;> simp [Arr.par_iff]
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => by
    rw [Arr.add_apply (by simp [Arr.par_iff])]
    exact U.add_mem (z.app_mem hu hx) (w.app_mem hu hx) }⟩

instance : Neg C.Center := ⟨fun z => {
  app X := - z.app X
  on X := ⟨(z.on X).src, (z.on X).tgt⟩
  natural f := by rw [Arr.comp_neg, Arr.neg_comp, z.natural]
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => U.neg_mem (z.app_mem hu hx) }⟩

instance : Mul C.Center := ⟨fun z w => {
  app X := (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (z.app X) (w.app X))
  on X := ⟨(w.on X).src, (z.on X).tgt⟩
  natural f := by rw [← Arr.comp_assoc, z.natural, Arr.comp_assoc, w.natural, ← Arr.comp_assoc]
  stable X U hu := Arr.map_le_iff.mpr fun _ hx => z.app_mem hu (w.app_mem hu hx) }⟩

@[simp] theorem zero_app (X : C.Ob) : (0 : C.Center).app X = X.zero X := rfl
@[simp] theorem one_app (X : C.Ob) : (1 : C.Center).app X = X.id := rfl
@[simp] theorem add_app (z w : C.Center) (X) :
    (z + w).app X = z.app X + w.app X := rfl
@[simp] theorem neg_app (z : C.Center) (X) : (-z).app X = -z.app X := rfl
@[simp] theorem mul_app (z w : C.Center) (X) :
    (z * w).app X = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (z.app X) (w.app X)) := rfl

def atEnd (z : C.Center) (X : C.Ob) : X.End := ⟨z.app X, z.on X⟩

theorem at_ext {z w : C.Center} (h : ∀ X, atEnd z X = atEnd w X) :
    z = w := ext fun X => congrArg Ob.Hom.arr (h X)

instance : CommRing C.Center where
  nsmul := nsmulRec
  zsmul := zsmulRec; add_assoc x y z := at_ext fun X => add_assoc (atEnd x X) (atEnd y X) (atEnd z X); add_zero x := at_ext fun X => add_zero (atEnd x X)
  zero_add x := at_ext fun X => zero_add (atEnd x X); add_comm x y := at_ext fun X => add_comm (atEnd x X) (atEnd y X)
  neg_add_cancel x := at_ext fun X => neg_add_cancel (atEnd x X)
  mul_assoc x y z := at_ext fun X => mul_assoc (atEnd x X) (atEnd y X) (atEnd z X)
  mul_zero x := at_ext fun X => mul_zero (atEnd x X)
  zero_mul x := at_ext fun X => zero_mul (atEnd x X)
  mul_one x := at_ext fun X => mul_one (atEnd x X)
  one_mul x := at_ext fun X => one_mul (atEnd x X)
  left_distrib x y z := at_ext fun X => mul_add (atEnd x X) (atEnd y X) (atEnd z X)
  right_distrib x y z := at_ext fun X => add_mul (atEnd x X) (atEnd y X) (atEnd z X)
  mul_comm x y := ext fun X => y.natural_on (x.on X)

end Center

def Ob.center (X : C.Ob) : C.Center →+* X.End where
  toFun z := ⟨z.app X, z.on X⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem Ob.arr_center (X : C.Ob) (z) : (X.center z).arr = z.app X := rfl

universe u
variable {K : Type u} [Field K]

variable [C.Linear K]

def scalar (C : Sheet) (K : Type u) [Field K] [C.Linear K] : K →+* C.Center where
  toFun := Linear.scalar
  map_one' := Center.ext fun X => Linear.one X
  map_add' a b := Center.ext fun X => Linear.add X a b
  map_mul' a b := Center.ext fun X => Linear.mul X a b
  map_zero' := by
    have h : Linear.scalar (0 + 0 : K) =
        Linear.scalar (0 : K) + Linear.scalar (C := C) (0 : K) :=
      Center.ext fun X => Linear.add X (0 : K) 0
    rwa [add_zero, eq_comm, add_eq_left] at h

@[simp] theorem scalar_app (X : C.Ob) (a : K) : (C.scalar K a).app X = X.sca a := rfl

namespace Ob

@[simp] theorem src_sca (X : C.Ob) (a : K) : (X.sca a).src = X :=
  (C.scalar K a).src_app X

@[simp] theorem tgt_sca (X : C.Ob) (a : K) : (X.sca a).tgt = X :=
  (C.scalar K a).tgt_app X

theorem sca_on (X : C.Ob) (a : K) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.sca a) X X) :=
  (C.scalar K a).on X

@[simp] theorem sca_zero (X : C.Ob) : X.sca (0 : K) = X.zero X := by
  rw [← scalar_app, map_zero, Center.zero_app]

@[simp] theorem sca_one (X : C.Ob) : X.sca (1 : K) = X.id := Linear.one (K := K) X

theorem sca_add (X : C.Ob) (a b : K) : X.sca (a+b) = X.sca a + X.sca b :=
  Linear.add X a b

theorem sca_mul (X : C.Ob) (a b : K) : X.sca (a*b) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.sca a) (X.sca b)) :=
  Linear.mul X a b

@[simp] theorem sca_neg (X : C.Ob) (a : K) : X.sca (-a) = -X.sca a := by
  rw [← scalar_app, map_neg, Center.neg_app, scalar_app]

theorem sca_sub (X : C.Ob) (a b : K) : X.sca (a-b) = X.sca a - X.sca b := by
  rw [sub_eq_add_neg, sca_add, sca_neg]
  rfl

theorem sca_mem {U : C.Cut} (hu : U ≤ X.full) (a : K) {x : C.El} (hx : x ∈ U) :
    X.sca a x ∈ U :=
  (C.scalar K a).app_mem hu hx

end Ob

namespace Arr

@[simp] theorem src_smul (a : K) (f : C.Arr) : (a • f).src = f.src := rfl

@[simp] theorem tgt_smul (a : K) (f : C.Arr) : (a • f).tgt = f.tgt :=
  f.tgt.tgt_sca a

theorem On.smul (h : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f X Y)) (a : K) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (a • f) X Y) :=
  ⟨h.src, (tgt_smul a f).trans h.tgt⟩

theorem sca_comp (a : K) (h : f.tgt = X) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.sca a) f) = a • f := by subst h; rfl

theorem comp_sca (a : K) (h : f.src = X) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (X.sca a)) = a • f := by
  subst h
  exact (C.scalar K a).natural f

@[simp] theorem smul_id (X : C.Ob) (a : K) : a • X.id = X.sca a := by
  rw [← sca_comp a (X.tgt_id), comp_id (X.src_sca a)]

@[simp] theorem smul_zero (X Y : C.Ob) (a : K) : a • X.zero Y = X.zero Y := by
  rw [← sca_comp a (X.tgt_zero Y), comp_zero, Ob.tgt_sca]

@[simp] theorem zero_smul (f : C.Arr) : (0 : K) • f = f.src.zero f.tgt := by
  rw [← sca_comp _ rfl, Ob.sca_zero, zero_comp]

theorem smul_comp (a : K) (f g : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (a • f) g) = a • ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g)) :=
  rfl

theorem comp_smul (f : C.Arr) (a : K) (g : C.Arr) : (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f (a • g)) = a • ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f g)) := by
  rw [← comp_sca _ rfl, ← comp_assoc, comp_sca a (src_comp f g)]

instance : MulAction K C.Arr where
  one_smul f := by rw [← sca_comp _ rfl, Ob.sca_one, id_comp rfl]
  mul_smul a b f := by
    rw [← sca_comp _ rfl, Ob.sca_mul, comp_assoc, sca_comp b rfl, sca_comp a (tgt_smul b f)]

@[simp] theorem smul_sca (a b : K) (X : C.Ob) : a • X.sca b = X.sca (a*b) := by
  rw [← sca_comp _ (X.tgt_sca b), Ob.sca_mul]

theorem add_smul (a b : K) (f : C.Arr) : (a+b) • f = a • f + b • f := by
  rw [← sca_comp _ rfl, Ob.sca_add, add_comp (by simp [par_iff]), sca_comp a rfl, sca_comp b rfl]

@[simp] theorem neg_smul (a : K) (f : C.Arr) : (-a) • f = -(a • f) := by
  rw [← sca_comp _ rfl, Ob.sca_neg, neg_comp, sca_comp a rfl]

@[simp] theorem smul_neg (a : K) (f : C.Arr) : a • (-f) = -(a • f) := by
  rw [← sca_comp _ (tgt_neg f), comp_neg, sca_comp a rfl]

theorem sub_smul (a b : K) (f : C.Arr) : (a-b) • f = a • f - b • f := by
  rw [sub_eq_add_neg, add_smul, neg_smul]
  rfl

theorem smul_add (a : K) (f g : C.Arr) : a • (f + g) = a • f + a • g := by
  refine Arr.ext rfl rfl fun x => ?_

  change f.tgt.sca a (f x + f.tgt.id (g (f.src.id x))) =
    (a • f) x + (a • f).tgt.id ((a • g) ((a • f).src.id x))
  rw [tgt_smul, src_smul, map_add]
  refine congrArg ((a • f) x + ·) ?_
  have h : ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.tgt.sca a) ((Conjectures.Bsd.SeedC03.Sheet.Arr.comp f.tgt.id g)))) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f.tgt.id (a • g)) := by
    rw [comp_smul]
    rfl
  exact congr_apply h (f.src.id x)

theorem smul_sub (a : K) (f g : C.Arr) : a • (f - g) = a • f - a • g := by
  change a • (f + -g) = _
  rw [smul_add, smul_neg]
  rfl

end Arr

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet} (K L : Type*) [Field K] [Field L]

lemma Linear.eq_of_scalar (s t : C.Linear K) (h : @Sheet.scalar C K _ s = @Sheet.scalar C K _ t) :
    s = t := by
  cases s; cases t
  congr
  exact congrArg (fun e : K →+* C.Center => ⇑e) h

instance : Subsingleton (C.Linear ℚ) :=
  ⟨fun s t => Linear.eq_of_scalar _ s t (Subsingleton.elim ..)⟩

lemma Arr.qsmul_rat [s : C.Linear ℚ] (q : ℚ) (f : C.Arr) : f.qsmul q = q • f := by
  have h : Nonempty (C.Linear ℚ) := ⟨s⟩
  rw [qsmul, dite_eq_left h, Subsingleton.elim (Classical.choice h) s]

end Conjectures.Bsd.SeedC03.Sheet

end P14RatLinear

section P14StackScalar

namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

variable {K : Type*} [Field K] [C.Linear K]

namespace Ob

variable (X Y : C.Ob)

theorem sca_sum (s : Finset ι) (a : ι → K) :
    X.sca (∑ i ∈ s, a i) = X.sum X s (fun i => X.sca (a i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, sca_add, ih,
      sum_insert (f := fun i => X.sca (a i)) hi (X.sca_on _)]

theorem sca_sumAll [Fintype ι] (a : ι → K) :
    X.sca (∑ i, a i) = X.sumAll X (fun i => X.sca (a i)) := by
  rw [sca_sum, sumAll_eq]

theorem sum_const_smul (s : Finset ι) (a : K) (f : ι → C.Arr) :
    X.sum Y s (fun i => a • f i) = a • X.sum Y s f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert' X Y hi, ih, sum_insert' X Y hi, Arr.smul_comp, Arr.comp_smul, Arr.smul_add]

theorem sumAll_const_smul [Finite ι] (a : K) (f : ι → C.Arr) :
    X.sumAll Y (fun i => a • f i) = a • X.sumAll Y f := by
  let := Fintype.ofFinite ι
  rw [sumAll_eq, sumAll_eq, sum_const_smul]

end Ob

theorem Arr.sum_smul_arr (s : Finset ι) (a : ι → K) (f : C.Arr) :
    (∑ i ∈ s, a i) • f = f.src.sum f.tgt s (fun i => a i • f) := by
  rw [← Arr.sca_comp _ rfl, Ob.sca_sum, Ob.sum_comp _ (a := f) ⟨rfl,rfl⟩]
  rfl

namespace Stack

variable [Finite ι] [Finite κ] (s t : C.Stack ι) (X : C.Ob)

theorem lift_smul (a : K) (f : ι → C.Arr) :
    s.lift X (fun i => a • f i) = a • s.lift X f := by
  simp only [lift, Arr.comp_smul, Ob.sumAll_const_smul]

theorem desc_smul (a : K) (f : ι → C.Arr) :
    s.desc X (fun i => a • f i) = a • s.desc X f := by
  simp only [desc, Arr.smul_comp, Ob.sumAll_const_smul]

theorem diag_smul (a : K) (f : ι → C.Arr) :
    s.diag t (fun i => a • f i) = a • s.diag t f := by
  simp only [diag, Arr.smul_comp, Arr.comp_smul, Ob.sumAll_const_smul]

theorem mat_smul (u : C.Stack κ) (a : K) (f : κ → ι → C.Arr) :
    s.mat u (fun j i => a • f j i) = a • s.mat u f := by
  simp only [mat, desc_smul, lift_smul]

theorem diag_sca (a : K) :
    s.diag s (fun i => (s.part i).sca a) = s.total.sca a := by
  simpa only [Arr.smul_id, s.diag_id] using s.diag_smul s a (fun i => (s.part i).id)

end Stack
end Conjectures.Bsd.SeedC03.Sheet

end P14StackScalar

section P14Matrices

namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

namespace Ob

def colsStack (X : C.Ob) (ι : Type*) [Finite ι] : C.Stack ι := stack fun _ => X

def cols (X : C.Ob) (ι : Type*) [Finite ι] : C.Ob := (X.colsStack ι).total

variable [Finite ι] [Finite κ]

@[simp] theorem colsStack_total (X : C.Ob) : (X.colsStack ι).total = X.cols ι := rfl
@[simp] theorem colsStack_part (X : C.Ob) : (X.colsStack ι).part = fun _ => X := rfl

section Scalar

variable {K : Type*} [Field K] [C.Linear K]

def mtrx (X : C.Ob) (M : Matrix ι κ K) : C.Arr :=
  (X.colsStack κ).mat (X.colsStack ι) fun i j => X.sca (M i j)

end Scalar

end Ob

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
open scoped Classical

namespace Ob

variable (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

theorem colsStack_part_apply (i : ι) : (X.colsStack ι).part i = X := rfl

section
variable {ι κ} {K : Type*} [Field K] [C.Linear K] (M : Matrix ι κ K) (f : ι → K)

theorem mtrx_on : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (X.mtrx M) (X.cols κ) (X.cols ι)) := ⟨rfl,rfl⟩

@[simp] theorem src_mtrx : (X.mtrx M).src = X.cols κ := rfl
@[simp] theorem tgt_mtrx : (X.mtrx M).tgt = X.cols ι := rfl

end

end Ob
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

namespace Ob
open Arr
variable {K : Type*} [Field K] [C.Linear K] {τ : Type*} (X Y : C.Ob)

section
variable [Finite ι] [Finite κ]

theorem pr_mtrx_inc (M : Matrix ι κ K) (i j) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((X.colsStack ι).pr i) (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.mtrx M) ((X.colsStack κ).inc j))) = X.sca (M i j) :=
  Stack.pr_mat_inc _ _ (M := fun i j => X.sca (M i j)) (fun _ _ => X.sca_on _) i j

theorem eq_mtrx_iff {f : C.Arr} (M : Matrix ι κ K) (hf : (Conjectures.Bsd.SeedC03.Sheet.Arr.On f (X.cols κ) (X.cols ι))) :
    f = X.mtrx M ↔
      ∀ i j, (Conjectures.Bsd.SeedC03.Sheet.Arr.comp ((X.colsStack ι).pr i) (Conjectures.Bsd.SeedC03.Sheet.Arr.comp f ((X.colsStack κ).inc j))) = X.sca (M i j) :=
  Stack.eq_mat_iff _ _ (fun _ _ => X.sca_on _) hf

theorem mtrx_zero : X.mtrx (0 : Matrix ι κ K) = (X.cols κ).zero (X.cols ι) := by
  simp only [mtrx, Matrix.zero_apply, sca_zero]
  exact Stack.mat_zero ..

theorem mtrx_smul (x : K) (a : Matrix ι κ K) : X.mtrx (x • a) = x • X.mtrx a := by
  simp only [mtrx, Matrix.smul_apply, smul_eq_mul, ← smul_sca, Stack.mat_smul]

theorem mtrx_diagonal [DecidableEq ι] (d : ι → K) :
    X.mtrx (Matrix.diagonal d) = (X.colsStack ι).diag (X.colsStack ι) (fun i => X.sca (d i)) := by
  rw [Stack.diag_eq_mat]
  · unfold mtrx
    simp only [Matrix.diagonal_apply, apply_ite (X.sca),sca_zero,colsStack_part]
  · exact fun _ => X.sca_on _

theorem mtrx_one [DecidableEq ι] : X.mtrx (1 : Matrix ι ι K) = (X.cols ι).id := by
  change X.mtrx (Matrix.diagonal (fun _ => 1)) = _
  rw [mtrx_diagonal, X.sca_one]
  exact (X.colsStack ι).diag_id

end

open scoped Matrix

section
variable [Fintype κ] [Finite ι] [Finite τ]

theorem mtrx_mul (M : Matrix ι κ K) (N : Matrix κ τ K) :
    X.mtrx (M * N) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (X.mtrx M) (X.mtrx N)) := by
  unfold mtrx
  rw [Stack.mat_comp_mat]
  · simp only [Matrix.mul_apply, sca_sumAll, sca_mul, colsStack_part]
  · exact fun i j => X.sca_on _

theorem mono_mtrx [DecidableEq ι] (M : Matrix κ ι K) (N : Matrix ι κ K) (h : N * M = 1) :
    (X.mtrx M).Mono := by
  apply mono_of_left_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, src_mtrx]

theorem epi_mtrx [DecidableEq ι] (M : Matrix ι κ K) (N : Matrix κ ι K) (h : M * N = 1) :
    (X.mtrx M).Epi := by
  apply epi_of_right_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, tgt_mtrx]

theorem iso_mtrx_unit [DecidableEq κ] (M : (Matrix κ κ K)ˣ) :
    (X.mtrx (M : Matrix κ κ K)).Iso :=
  ⟨X.mono_mtrx _ _ M.inv_val, X.epi_mtrx _ _ M.val_inv⟩

theorem iso_mtrx [DecidableEq κ] {M : Matrix κ κ K} (h : IsUnit M) : (X.mtrx M).Iso := by
  obtain ⟨M,rfl⟩ := h
  exact X.iso_mtrx_unit M

end
end Ob
end Conjectures.Bsd.SeedC03.Sheet

end P14Matrices

section P14RowMatrices

namespace Conjectures.Bsd.SeedC05.Permutations
open Conjectures.Bsd.SeedC03
open scoped BigOperators
open Real PermCharge

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC02.Sep Sheet

variable {D k : ℕ}

abbrev Gate (D : ℕ) := (Fin D → ℚ) ≃ₗ[ℚ] (Fin D → ℚ)

def localGates (b : Fin k → Gate D) : Mixer k D where
  toFun v := fun (i,a) => b i (fun j => v (i,j)) a
  invFun v := fun (i,a) => (b i).symm (fun j => v (i,j)) a
  map_add' x _ := funext fun (i,a) => congrFun ((b i).map_add (fun j => x (i,j)) _) a
  map_smul' c x := funext fun (i,a) => congrFun ((b i).map_smul c (fun j => x (i,j))) a
  left_inv x := funext fun (i,a) => congrFun ((b i).symm_apply_apply (fun j => x (i,j))) a
  right_inv x := funext fun (i,a) => congrFun ((b i).apply_symm_apply (fun j => x (i,j))) a

def copyGate (b : Gate D) : Mixer D D :=
  (transpose D).trans ((localGates fun _ => b).trans (transpose D))

def phase (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

def signGate (a : Fin D → ZMod 2) : Gate D where
  toFun v i := phase (a i) * v i
  invFun v i := phase (a i) * v i
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
  left_inv v := funext fun i => by dsimp [phase]; split <;> simp
  right_inv v := funext fun i => by dsimp [phase]; split <;> simp

variable {C : Sheet} [C.Linear ℚ] (A : C.Ob)

def matrix (b : Gate D) : Matrix (Fin D) (Fin D) ℚ :=
  LinearMap.toMatrix' b.toLinearMap

theorem matrix_apply (b : Gate D) (i j) :
    matrix b i j = b (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply ..

theorem matrix_unit (b : Gate D) : IsUnit (matrix b) := by
  refine ⟨⟨_, matrix b.symm, ?_, ?_⟩, rfl⟩ <;>
    simp only [matrix, ← LinearMap.toMatrix'_comp] <;> simp

theorem rowMix_on (g : Mixer k D) :
    (Conjectures.Bsd.SeedC03.Sheet.Arr.On (rowMix A g) ((rows A k D).total) ((rows A k D).total)) :=
  Stack.mat_on ..

def blockMatrix (f : Mixer k D) (i j : Fin k) : Matrix (Fin D) (Fin D) ℚ :=
  Matrix.of fun a b => f (Pi.single (j,b) 1) (i,a)

theorem rowMix_eq (f : Mixer k D) :
    rowMix A f = (rows A k D).mat (rows A k D) fun i j => A.mtrx (blockMatrix f i j) := by
  unfold rowMix
  simp only [Arr.qsmul_rat, Arr.smul_id]
  rfl

theorem rowMix_local (b : Fin k → Gate D) :
    rowMix A (localGates b) = (rows A k D).diag (rows A k D) fun i => A.mtrx (matrix (b i)) := by
  rw [rowMix_eq, Stack.diag_eq_mat _ _ (fun i => A.mtrx_on _)]
  refine congrArg _ (funext fun i => funext fun j => ?_)
  by_cases e : i = j
  · rw [ite_eq_left e, ← e]
    apply congrArg
    ext a c
    change b i (fun t => Pi.single (M := fun _ => ℚ) (i,c) 1 (i,t)) a = _
    rw [matrix_apply]
    apply congrArg (fun v => b i v a)
    ext; simp [Pi.single_apply]
  · have z : blockMatrix (localGates b) i j = 0 := by
      ext a c
      change b i (fun t => Pi.single (M := fun _ => ℚ) (j,c) 1 (i,t)) a = 0
      simp [e, show (fun _ : Fin D => (0:ℚ)) = 0 by rfl]
    rw [ite_eq_right e, z, Ob.mtrx_zero]
    rfl

theorem rowMix_copy (b : Gate D) :
    rowMix A (copyGate b) = (row A D).total.mtrx (matrix b) := by
  rw [rowMix_eq]
  change _ = (rows A D D).mat (rows A D D) fun i j => (row A D).total.sca (matrix b i j)
  refine congrArg _ (funext fun i => funext fun j => ?_)
  have e : blockMatrix (copyGate b) i j = matrix b i j • 1 := by
    ext a c
    change b (fun t => Pi.single (M := fun _ => ℚ) (j,c) 1 (t,a)) i = _
    by_cases h : a = c <;> simp [Pi.single_apply, h, matrix_apply,
      show (fun _ : Fin D => (0:ℚ)) = 0 by rfl]
    apply congrArg (fun v => b v i)
    ext; simp [Pi.single_apply]
  rw [e, Ob.mtrx_smul, Ob.mtrx_one, Arr.smul_id]
  rfl

theorem mtrx_signGate (a : Fin D → ZMod 2) :
    A.mtrx (matrix (signGate a)) = (row A D).diagSign a := by
  have e : matrix (signGate a) = Matrix.diagonal (phase ∘ a) := by
    ext i j
    rw [matrix_apply]
    change phase _ * _ = _
    simp [Matrix.diagonal_apply, Pi.single_apply, mul_ite]
  rw [e, Ob.mtrx_diagonal]
  unfold Stack.diagSign
  refine congrArg _ (funext fun i => ?_)
  by_cases t : a i = 0 <;> simp [phase,t,row]

theorem blockMatrix_trans (f g : Mixer k D) (i j : Fin k) (a b : Fin D) :
    blockMatrix (f.trans g) i j a b =
      ∑ t, (blockMatrix g i t * blockMatrix f t j) a b := by
  change LinearMap.toMatrix' (g.toLinearMap.comp f.toLinearMap) (i,a) (j,b) = _
  rw [LinearMap.toMatrix'_comp, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply]
  rfl

theorem rowMix_trans (f g : Mixer k D) :
    rowMix A (f.trans g) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (rowMix A g) (rowMix A f)) := by
  rw [rowMix_eq, rowMix_eq, rowMix_eq, Stack.mat_comp_mat]
  · refine congrArg _ (funext fun i => funext fun j => ?_)
    symm
    refine (A.eq_mtrx_iff _ ⟨rfl,rfl⟩).mpr ?_
    intro a b
    erw [Ob.sumAll_comp _ ((A.colsStack (Fin D)).inc_on b),
      Ob.comp_sumAll _ ((A.colsStack (Fin D)).pr_on a)]
    simp only [← Ob.mtrx_mul, Ob.pr_mtrx_inc, Ob.colsStack_part]
    rw [blockMatrix_trans, Ob.sca_sumAll]
  · exact fun _ _ => A.mtrx_on _

theorem rowMix_refl :
    rowMix A (LinearEquiv.refl ℚ (Fin k × Fin D → ℚ)) = (rows A k D).total.id := by
  let e := LinearEquiv.refl ℚ (Fin D → ℚ)
  have h : LinearEquiv.refl ℚ (Fin k × Fin D → ℚ) = localGates (fun _ => e) := by
    ext; rfl
  have he : matrix e = 1 := by simp [matrix, e]
  rw [h, rowMix_local, he, Ob.mtrx_one]
  exact (rows A k D).diag_id

theorem rowMix_iso (g : Mixer k D) : (rowMix A g).Iso := by
  constructor
  · apply Arr.mono_of_left_inv (g := rowMix A g.symm)
    rw [← rowMix_trans, LinearEquiv.self_trans_symm, rowMix_refl, (rowMix_on ..).src]
  · apply Arr.epi_of_right_inv (g := rowMix A g.symm)
    rw [← rowMix_trans, LinearEquiv.symm_trans_self, rowMix_refl, (rowMix_on ..).tgt]

end Conjectures.Bsd.SeedC05.Permutations

end P14RowMatrices

end

/-
Adapted from OpenAI, openai/math, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
BSD/RADCOM/Cat/Hom.lean
BSD/RADCOM/Cat/Linear/Basic.lean
BSD/RADCOM/Cat/Linear/TowerBasic.lean
BSD/RADCOM/Cat/Stack/Scalar.lean
BSD/RADCOM/Cat/Stack/Cols.lean
BSD/RADCOM/Cat/Stack/ColsWt.lean
BSD/RADCOM/Cat/Stack/Mtrx.lean
BSD/RADCOM/C02/SepMap.lean
BSD/RADCOM/C02/SepMix.lean
BSD/RADCOM/C05/Perm/Mixing.lean
This version uses the verified BSD definitions and replaces project operators and tactics
with explicit terms and proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/

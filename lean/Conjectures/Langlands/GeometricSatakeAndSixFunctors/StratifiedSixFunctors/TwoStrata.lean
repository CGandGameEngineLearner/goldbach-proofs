import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Strata
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Action.Limits


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits ZeroObject

/-! Cohomology concentrated in one specified degree, including negative degrees. -/
namespace Single
variable {C : Coeff} {E : Type 1} [Category.{0} E]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def grades (V : E ⥤ Rep C) (m : ℤ) : Six.Grades C E :=
  fun i => if i = m then V else (Functor.const E).obj (0 : Rep C)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def cut (V : E ⥤ Rep C) (m : ℤ) (A : E) : Six.Cut (grades V m) A where
  degrees := {m}
  outside i hi := by
    rw [Finset.mem_singleton] at hi
    rw [grades, ite_eq_right hi]
    exact isZero_zero (Rep C)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem trace (V : E ⥤ Rep C) (m : ℤ) (A : E) (r : ℕ) :
    (cut V m A).matrices.trace r = (-1 : ℂ)^m * C.ι ((V.obj A).character (.ofAdd r)) := by
  rw [Six.Cut.computed, Six.Cut.trace, show (cut V m A).degrees = {m} from rfl,
    Finset.sum_singleton]
  simp only [grades, ↓reduceIte]
end Single

open ZeroObject Module

namespace TwoStrata

variable {C : Coeff}

section Linear
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (CoeffField C) M] [Module (CoeffField C) N]
  [Module.Finite (CoeffField C) M] [Module.Finite (CoeffField C) N]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev rep (a : Module.End (CoeffField C) M) : Rep C := FDRep.of (powersHom _ a)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def arrow {a : Module.End (CoeffField C) M} {b : Module.End (CoeffField C) N}
    (f : M →ₗ[CoeffField C] N) (hf : ∀ x, f (a x) = b (f x)) : rep a ⟶ rep b where
  hom := FGModuleCat.ofHom f
  comm g := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f ((a ^ g.toAdd) x) = (b ^ g.toAdd) (f x)
    induction g.toAdd with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hf, ih]
end Linear

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev scalar (a : CoeffField C) : Module.End (CoeffField C) (CoeffField C) := a • (1 : Module.End (CoeffField C) (CoeffField C))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- In coordinates the matrix is [[a,c],[0,b]]. -/
def upper (a b c : CoeffField C) : Module.End (CoeffField C) ((CoeffField C) × (CoeffField C)) :=
  ((scalar a).coprod (scalar c)).prod ((scalar b).comp (LinearMap.snd (CoeffField C) (CoeffField C) (CoeffField C)))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem entries (a b c x y : CoeffField C) :
    upper a b c (x,y) = (a*x + c*y, b*y) := rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def first (a b c : CoeffField C) : rep (scalar a) ⟶ rep (upper a b c) :=
  arrow (LinearMap.inl (CoeffField C) (CoeffField C) (CoeffField C)) fun x => by
    change (a*x, (0 : CoeffField C)) = upper a b c (x,0)
    rw [entries, mul_zero, mul_zero, add_zero]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def second (a b c : CoeffField C) : rep (upper a b c) ⟶ rep (scalar b) :=
  arrow (LinearMap.snd (CoeffField C) (CoeffField C) (CoeffField C)) (fun _ => rfl)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- In the Jordan case the equivariant quotient has no equivariant section. -/
theorem nonsplit (a c : CoeffField C) (hc : c ≠ 0) :
    ¬ ∃ t : rep (scalar a) ⟶ rep (upper a a c), t ≫ second a a c = 𝟙 _ := by
  rintro ⟨t, ht⟩
  let f : CoeffField C →ₗ[CoeffField C] ((CoeffField C) × (CoeffField C)) := ActionMap.linear t
  have y : (f 1).2 = 1 := LinearMap.congr_fun
    (congrArg (fun l : rep (scalar a) ⟶ rep (scalar a) => ActionMap.linear l) ht) 1
  have h := LinearMap.congr_fun (ActionMap.intertwine t 1) 1
  change f ((scalar a ^ (1 : ℕ)) 1) = (upper a a c ^ (1 : ℕ)) (f 1) at h
  rw [pow_one, pow_one] at h
  change f (a • (1 : CoeffField C)) = upper a a c ((f 1).1, (f 1).2) at h
  rw [map_smul, entries] at h
  have eq : a * (f 1).1 = a * (f 1).1 + c * (f 1).2 := congrArg Prod.fst h
  rw [y, mul_one] at eq
  exact hc (add_left_cancel ((add_zero _).trans eq)).symm

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev H (C : Coeff) (m : ℤ) := Single.grades (𝟭 (Rep C)) m
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev cut (m : ℤ) (A : Rep C) := Single.cut (𝟭 (Rep C)) m A

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem zeroExact {V W T : Rep C} (u : V ⟶ W) (p : W ⟶ T)
    (a : IsZero V) (b : IsZero W) (d : IsZero T) :
    Function.Injective (ActionMap.linear u) ∧
    LinearMap.range (ActionMap.linear u) = LinearMap.ker (ActionMap.linear p) ∧
    Function.Surjective (ActionMap.linear p) := by
  let := ActionMap.trivial a
  let := ActionMap.trivial b
  let := ActionMap.trivial d
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  ext x
  rw [Subsingleton.elim x 0]
  simp

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def ses (m : ℤ) (a b c : CoeffField C) :
    Excision (H C m) (rep (scalar a)) (rep (upper a b c)) (rep (scalar b)) where
  inc := first a b c
  res := second a b c
  exactAt i := by
    by_cases hi : i = m
    · subst i
      rw [show H C m m = 𝟭 _ from ite_eq_left rfl]
      change Function.Injective (LinearMap.inl (CoeffField C) (CoeffField C) (CoeffField C)) ∧
        LinearMap.range (LinearMap.inl (CoeffField C) (CoeffField C) (CoeffField C)) = LinearMap.ker (LinearMap.snd (CoeffField C) (CoeffField C) (CoeffField C)) ∧
        Function.Surjective (LinearMap.snd (CoeffField C) (CoeffField C) (CoeffField C))
      refine ⟨fun x y h => congrArg Prod.fst h, ?_, fun y => ⟨(0,y),rfl⟩⟩
      ext ⟨x,y⟩
      simp [eq_comm]
    · rw [show H C m i = (Functor.const _).obj (0 : Rep C) from ite_eq_right hi]
      exact zeroExact _ _ (isZero_zero _) (isZero_zero _) (isZero_zero _)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem line (m : ℤ) (a : CoeffField C) (r : ℕ) :
    (cut m (rep (scalar a))).matrices.trace r = (-1 : ℂ) ^ m * C.ι (a ^ r) := by
  rw [Single.trace]
  change _ * C.ι (LinearMap.trace (CoeffField C) (CoeffField C) ((a • (1 : Module.End (CoeffField C) (CoeffField C))) ^ r)) = _
  rw [smul_pow, one_pow, map_smul, LinearMap.trace_one, finrank_self, Nat.cast_one,
    smul_eq_mul, mul_one]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem double (m : ℤ) (a b c : CoeffField C) (r : ℕ) :
    (cut m (rep (upper a b c))).matrices.trace r =
      (-1 : ℂ) ^ m * (C.ι (a ^ r) + C.ι (b ^ r)) := by
  rw [(ses m a b c).add (cut m _) (cut m _) (cut m _), line, line, mul_add]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem dimension (m : ℤ) (a b c : CoeffField C) :
    (cut m (rep (upper a b c))).matrices.dim m = 2 := by
  change finrank (CoeffField C) (((H C m) m).obj (rep (upper a b c))).V = 2
  rw [show H C m m = 𝟭 _ from ite_eq_left rfl]
  change finrank (CoeffField C) ((CoeffField C) × (CoeffField C)) = 2
  rw [Module.finrank_prod, finrank_self]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A two-point space with the generic point open and different inertia orders. -/
abbrev points : FrobeniusSpace where
  Y := Bool
  fr := id
  finite _ _ := inferInstance
  aut x := if x then 2 else 3
  pos x := by cases x <;> decide

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev topology : TopologicalSpace points.Y := TopologicalSpace.generateFrom {{true}}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def j : OpenCut points topology where
  U := {true}
  opened := TopologicalSpace.GenerateOpen.basic _ (Set.mem_singleton _)
  stable _ := Iff.rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def stalk (m : ℤ) (a b : CoeffField C) (r : ℕ) (x : points.Y) : ℂ :=
  (points.aut x : ℂ) * ((-1 : ℂ)^m * C.ι ((if x = true then a else b) ^ r))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem onOpen (m : ℤ) (a b : CoeffField C) :
    j.openedSpace.Lefschetz (cut m (rep (scalar a))).matrices
      (fun r x => stalk m a b r x.val) := by
  intro r _ inst
  let y : j.openedSpace.Fix r := ⟨⟨true, rfl⟩, Subtype.ext
    ((Piece.iterate _ (fun _ hx => hx) r _).trans (congrFun (Function.iterate_id r) _))⟩
  let : Unique (j.openedSpace.Fix r) :=
    ⟨⟨y⟩,fun x => Subtype.ext (Subtype.ext (show x.val.val = true from x.val.property))⟩
  rw [line, Fintype.sum_unique]
  change _ = ((2 : ℂ) * ((-1 : ℂ)^m * C.ι (a ^ r))) / 2
  ring

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem onClosed (m : ℤ) (a b : CoeffField C) :
    j.closedSpace.Lefschetz (cut m (rep (scalar b))).matrices
      (fun r x => stalk m a b r x.val) := by
  intro r _ inst
  let y : j.closedSpace.Fix r := ⟨⟨false, Bool.false_ne_true⟩, Subtype.ext
    ((Piece.iterate _ (fun _ hx => hx) r _).trans (congrFun (Function.iterate_id r) _))⟩
  let : Unique (j.closedSpace.Fix r) := ⟨⟨y⟩,fun x => Subtype.ext
    (Subtype.ext (Bool.eq_false_iff.mpr (show x.val.val ≠ true from x.val.property)))⟩
  rw [line, Fintype.sum_unique]
  change _ = ((3 : ℂ) * ((-1 : ℂ)^m * C.ι (b ^ r))) / 3
  ring

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem stratified (m : ℤ) (a b c : CoeffField C) :
    Stratification (H C m) points topology (stalk m a b) (cut m (rep (upper a b c))) 2 :=
  .split (m := 1) (n := 1) (a := cut m (rep (scalar a))) (d := cut m (rep (scalar b)))
    j (ses m a b c) (.leaf (onOpen m a b)) (.leaf (onClosed m a b))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem formula (m : ℤ) (a b c : CoeffField C) :
    points.Lefschetz (cut m (rep (upper a b c))).matrices (stalk m a b) :=
  (stratified m a b c).lefschetz

end TwoStrata

end LFInfra.StratifiedSixFunctors

import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.ClosedDerived
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Algebra.Category.ModuleCat.Kernels


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Cohomological degree and a stratum label. A basis is chosen for calculation only.
Morphisms may mix all the basis vectors of a given bidegree. -/
abbrev Colour (Λ : Type) := ℤ × Λ
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
structure Space (k Λ : Type) [Field k] where
  V : ModuleCat.{0} k
  I : Type
  [fin : Fintype I]
  b : Basis I k V
  wt : I → Colour Λ

scoped instance instSpaceFin {k Λ : Type} [Field k] (X : Space k Λ) : Fintype X.I := X.fin
namespace Space
variable (X : Space k Λ)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finite : Module.Finite k X.V := Module.Finite.of_basis X.b

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def grades := Finset.univ.image X.wt
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem present (i : X.I) : X.wt i ∈ X.grades :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def pr (c : Colour Λ) : Module.End k X.V :=
  X.b.constr k fun i => if X.wt i = c then X.b i else 0

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pr_b (c : Colour Λ) (i : X.I) :
    X.pr c (X.b i) = if X.wt i = c then X.b i else 0 := by rw [pr,Basis.constr_basis]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem complete (z : X.V) : ∑ c ∈ X.grades, X.pr c z = z := by
  have e : (∑ c ∈ X.grades, X.pr c) = (LinearMap.id : Module.End k X.V) := by
    apply X.b.ext
    intro i
    rw [LinearMap.sum_apply]
    simp [pr_b,present]
  exact (LinearMap.sum_apply _ _ _).symm.trans (DFunLike.congr_fun e z)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem orthogonal (c d : Colour Λ) (z : X.V) :
    X.pr c (X.pr d z) = if d = c then X.pr d z else 0 := by
  have e : (X.pr c).comp (X.pr d) = if d = c then X.pr d else 0 := by
    apply X.b.ext
    intro i
    by_cases h : X.wt i = d
    · by_cases u : d = c <;> simp [pr_b,h,u]
    rw [LinearMap.comp_apply,pr_b,ite_eq_right h,map_zero]
    split
    · rw [pr_b,ite_eq_right h]
    rfl
  rw [← LinearMap.comp_apply,e]
  split <;> rfl

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def Pure (c : Colour Λ) (z : X.V) := X.pr c z = z

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pure_b (i : X.I) : X.Pure (X.wt i) (X.b i) := by simp [Pure,pr_b]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Pure.cut {X : Space k Λ} {c} {z : X.V} (h : X.Pure c z) (d : Colour Λ) :
    X.pr d z = if c = d then z else 0 := by
  have e := X.orthogonal d c z
  rwa [show X.pr c z = z from h] at e

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Pure.coord {X : Space k Λ} {c} {z : X.V} (h : X.Pure c z) (j : X.I)
    (ne : X.wt j ≠ c) : X.b.repr z j = 0 := by
  have t (y : X.V) : X.b.repr (X.pr c y) j = 0 := by
    have e : (X.b.coord j).comp (X.pr c) = 0 := by
      apply X.b.ext
      intro i
      by_cases p : X.wt i = c
      · have u : i ≠ j := by rintro rfl; exact ne p
        simp [pr_b,p,u.symm]
      simp [pr_b,p]
    exact DFunLike.congr_fun e y
  exact (congrArg (fun x => X.b.repr x j) h).symm.trans (t z)
end Space

variable {X Y Z : Space k Λ}

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def Maps (X Y : Space k Λ) : AddSubgroup (X.V ⟶ Y.V) :=
  { carrier := {f | ∀ c z, Y.pr c (f z) = f (X.pr c z)}, zero_mem' := by intro c z; simp, add_mem' := by
      intro f g h l c z
      change Y.pr c (f z + g z) = f (X.pr c z) + g (X.pr c z)
      rw [map_add,h c z,l c z],
    neg_mem' := by
      intro f h c z
      change Y.pr c (-f z) = -f (X.pr c z)
      rw [map_neg,h c z] }

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem maps_basis (f : X.V ⟶ Y.V) (h : ∀ i, Y.Pure (X.wt i) (f (X.b i))) :
    f ∈ Maps X Y := by
  intro c z
  have e : (Y.pr c).comp f.hom = f.hom.comp (X.pr c) := by
    apply X.b.ext
    intro i
    change Y.pr c (f (X.b i)) = f (X.pr c (X.b i))
    rw [(h i).cut,Space.pr_b]
    split <;> simp
  exact DFunLike.congr_fun e z

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance cat : Category.{0} (Space k Λ) where
  Hom A B := ↥(Maps A B)
  id A := ⟨𝟙 A.V, fun _ _ => rfl⟩
  comp f g := ⟨f.val ≫ g.val,fun c z =>
    (g.property c (f.val z)).trans (congrArg g.val (f.property c z))⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

open scoped LFInfra.StratifiedSixFunctors.Graded
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev arrow (f : X ⟶ Y) : X.V ⟶ Y.V := f.val
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ext {f g : X ⟶ Y} (h : arrow f = arrow g) : f = g := Subtype.ext h
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eval_ext {f g : X ⟶ Y} (h : ∀ z, arrow f z = arrow g z) : f = g :=
  ext (ModuleCat.hom_ext (LinearMap.ext h))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem comm (f : X ⟶ Y) (c : Colour Λ) (z : X.V) :
    Y.pr c (arrow f z) = arrow f (X.pr c z) := f.property c z

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pure_map (f : X ⟶ Y) {c} {z : X.V} (h : X.Pure c z) :
    Y.Pure c (arrow f z) := (comm f c z).trans (congrArg (arrow f) h)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance preadd : Preadditive (Space k Λ) :=
  { homGroup := fun A B => inferInstanceAs (AddCommGroup (Maps A B)), add_comp := fun _ _ _ _ _ _ => ext (Preadditive.add_comp _ _ _ _ _ _),
    comp_add := fun _ _ _ _ _ _ => ext (Preadditive.comp_add _ _ _ _ _ _) }
open scoped LFInfra.StratifiedSixFunctors.Graded

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def plain (k Λ : Type) [Field k] : Space k Λ ⥤ ModuleCat.{0} k where
  obj X := X.V
  map f := arrow f

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance faithful : (plain k Λ).Faithful := ⟨fun p => ext p⟩
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance additive : (plain k Λ).Additive := ⟨rfl⟩

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
def empty (k Λ : Type) [Field k] : Space k Λ where
  V := ModuleCat.of k (Fin 0 → k)
  I := Fin 0
  b := Pi.basisFun _ _
  wt := Fin.elim0

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem zero : IsZero (empty k Λ) :=
  (IsZero.iff_id_eq_zero _).mpr (eval_ext fun _ => Subsingleton.elim (α := Fin 0 → k) _ _)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 200000 in
scoped instance hasZero : HasZeroObject (Space k Λ) := zero.hasZeroObject

end Graded

end LFInfra.StratifiedSixFunctors
end

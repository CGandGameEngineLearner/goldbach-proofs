import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedTensor
import Mathlib.GroupTheory.FreeAbelianGroup


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}
namespace Ray
variable (c : Colour Λ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The projective points of a homogeneous summand. The free integral cycles
on these points are functorial for all linear maps (a contracted point maps
to zero). This is a functor of ordinary categories, not an additive functor. -/
def Points (X : Space k Λ) := {S : Submodule k X.V //
    ∃ x : X.V, x ≠ 0 ∧ X.Pure c x ∧ S = Submodule.span k {x}}

variable {c}

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nonzero (r : Points c X) : r.val ≠ ⊥ := by
  obtain ⟨x,h,_,e⟩ := r.property
  rw [e,Ne,Submodule.span_singleton_eq_bot]
  exact h

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def image (f : X ⟶ Y) (r : Points c X)
    (h : Submodule.map (arrow f).hom r.val ≠ ⊥) : Points c Y :=
  ⟨Submodule.map (arrow f).hom r.val,by
    obtain ⟨x,_,q,e⟩ := r.property
    rw [e,Submodule.map_span,Set.image_singleton] at h ⊢
    exact ⟨_,mt Submodule.span_singleton_eq_bot.mpr h,pure_map f q,rfl⟩⟩

open FreeAbelianGroup
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def cycle (f : X ⟶ Y) (r : Points c X) : FreeAbelianGroup (Points c Y) :=
  if h : Submodule.map (arrow f).hom r.val ≠ ⊥ then of (image f r h) else 0

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cycle_id (r : Points c X) : cycle (𝟙 X) r = of r := by
  have e : Submodule.map (arrow (𝟙 X)).hom r.val = r.val := Submodule.map_id _
  rw [cycle,dite_eq_left (fun a => nonzero r (e.symm.trans a))]
  exact congrArg of (Subtype.ext e)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cycle_comp (f : X ⟶ Y) (g : Y ⟶ Z) (r : Points c X) :
    cycle (f ≫ g) r = lift (cycle g) (cycle f r) := by
  have e : Submodule.map (arrow (f ≫ g)).hom r.val =
      Submodule.map (arrow g).hom (Submodule.map (arrow f).hom r.val) :=
    Submodule.map_comp _ _ _
  by_cases h : Submodule.map (arrow f).hom r.val = ⊥
  · rw [h,Submodule.map_bot] at e
    rw [cycle,dite_eq_right (not_not.mpr e),cycle,dite_eq_right (not_not.mpr h),map_zero]
  conv_rhs => rw [cycle,dite_eq_left h,lift_apply_of]
  have u : Submodule.map (arrow (f ≫ g)).hom r.val =
      Submodule.map (arrow g).hom (image f r h).val := e
  by_cases l : Submodule.map (arrow (f ≫ g)).hom r.val = ⊥
  · rw [cycle,dite_eq_right (not_not.mpr l),cycle,dite_eq_right (not_not.mpr (u.symm.trans l))]
  rw [cycle,dite_eq_left l,cycle,dite_eq_left (fun a => l (u.trans a))]
  exact congrArg of (Subtype.ext u)

variable (k c)
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def cycles : Space k Λ ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of (FreeAbelianGroup (Points c X))
  map f := AddCommGrpCat.ofHom (lift (cycle f))
  map_id X := by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro x
    exact (lift_unique _ (AddMonoidHom.id _) (fun r => (cycle_id r).symm) (x := x)).symm
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro x
    refine (lift_unique (cycle (f ≫ g)) ((lift (cycle g)).comp (lift (cycle f))) ?_ (x := x)).symm
    intro r
    rw [AddMonoidHom.comp_apply,lift_apply_of,cycle_comp]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem on_line : Nonempty (Unique (Points c (line k c))) := by
  have one : (line k c).Pure c ((1 : k) : (line k c).V) := by
    have e : (line k c).pr c = LinearMap.id := (line k c).b.ext fun i => by
      rw [Space.pr_b,ite_eq_left (show (line k c).wt i = c from rfl)]
      rfl
    rw [Space.Pure,e]; rfl
  have all (r : Points c (line k c)) : r.val = ⊤ := by
    obtain ⟨x,h,_,e⟩ := r.property
    rw [e,Submodule.span_singleton_eq_top_iff]
    intro y
    exact ⟨(y : k) / x,div_mul_cancel₀ _ h⟩
  let r : Points c (line k c) := ⟨_,1,one_ne_zero,one,rfl⟩
  exact ⟨⟨⟨r⟩,fun s => Subtype.ext ((all s).trans (all r).symm)⟩⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def lineIso : (cycles k c).obj (line k c) ≅ AddCommGrpCat.of ℤ :=
  letI := Classical.choice (on_line k c)
  AddEquiv.toAddCommGrpIso (uniqueEquiv _)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem absent (d : Colour Λ) (h : c ≠ d) : IsZero ((cycles k c).obj (line k d)) := by
  have : IsEmpty (Points c (line k d)) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨x,hx,q,_⟩ := r.property
    have z : (line k d).pr c = 0 := (line k d).b.ext fun i => by
      rw [Space.pr_b,ite_eq_right (show (line k d).wt i ≠ c from h.symm)]
      rfl
    rw [Space.Pure,z,LinearMap.zero_apply] at q
    exact hx q.symm
  rw [IsZero.iff_id_eq_zero]
  exact AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun _ =>
    Subsingleton.elim (α := FreeAbelianGroup (Points c (line k d))) _ _)

end Ray
end Graded

end LFInfra.StratifiedSixFunctors
end

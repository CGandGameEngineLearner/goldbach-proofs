import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedSplit


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- An image basis can be extracted from the images of the original homogeneous
vectors without extending the coefficient field. -/
theorem image_basis (f : X ⟶ Y) :
    ∃ (J : Type) (s : J → X.I), Function.Injective s ∧
      ∃ b : Basis J k (LinearMap.range (arrow f).hom),
        ∀ j, (b j).val = arrow f (X.b (s j)) := by
  let r := (arrow f).hom.rangeRestrict
  obtain ⟨J,s,hs,t,h⟩ := exists_linearIndependent' k (r ∘ X.b)
  have a : ⊤ ≤ Submodule.span k (Set.range (r ∘ X.b ∘ s)) := by
    change ⊤ ≤ Submodule.span k (Set.range ((r ∘ X.b) ∘ s))
    rw [t,Set.range_comp,← Submodule.map_span,X.b.span_eq,Submodule.map_top]
    exact (LinearMap.range_rangeRestrict _).ge
  refine ⟨J,s,hs,Basis.mk h a,fun j => ?_⟩
  rw [Basis.mk_apply]
  rfl

namespace Im
variable (f : X ⟶ Y)
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Idx := (image_basis f).choose
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev sel := (image_basis f).choose_spec.choose
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev base := (image_basis f).choose_spec.choose_spec.2.choose

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def obj : Space k Λ where
  V := ModuleCat.of k (LinearMap.range (arrow f).hom)
  I := Idx f
  fin := Fintype.ofInjective (sel f) (image_basis f).choose_spec.choose_spec.1
  b := base f
  wt := X.wt ∘ sel f

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def incl : obj f ⟶ Y := by
  refine ⟨ModuleCat.ofHom (LinearMap.range (arrow f).hom).subtype,maps_basis _ (fun i => ?_)⟩
  change Y.Pure (X.wt (sel f i)) (base f i).val
  rw [(image_basis f).choose_spec.choose_spec.2.choose_spec i]
  exact pure_map f (X.pure_b _)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem inj : Function.Injective (arrow (incl f)) :=
  fun _ _ h => Subtype.ext h

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def project : X ⟶ obj f := by
  refine ⟨ModuleCat.ofHom (arrow f).hom.rangeRestrict,fun c z => inj f ?_⟩
  rw [← comm (incl f)]
  exact comm f c z

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem factor : project f ≫ incl f = f := rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem onto : Function.Surjective (arrow (project f)) :=
  LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eval (x : X.V) : arrow (incl f) (arrow (project f) x) = arrow f x := rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem basis_ne (i : (obj f).I) : arrow f (X.b (sel f i)) ≠ 0 := by
  rw [← (image_basis f).choose_spec.choose_spec.2.choose_spec i]
  intro h
  exact (base f).ne_zero i (Subtype.ext h)
end Im

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The direct sum with disjoint homogeneous bases. -/
abbrev joint (X Y : Space k Λ) : Space k Λ where
  V := ModuleCat.of k (X.V × Y.V)
  I := X.I ⊕ Y.I
  b := X.b.prod Y.b
  wt := Sum.elim X.wt Y.wt

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pr_joint (c : Colour Λ) (z : X.V × Y.V) :
    (joint X Y).pr c z = (X.pr c z.1,Y.pr c z.2) := by
  have eq : (joint X Y).pr c = (X.pr c).prodMap (Y.pr c) := by
    apply (joint X Y).b.ext
    intro i
    rw [Space.pr_b]
    change X.I ⊕ Y.I at i
    change (if Sum.elim X.wt Y.wt i = c then (X.b.prod Y.b) i else (0 : X.V × Y.V)) =
      ((X.pr c).prodMap (Y.pr c)) ((X.b.prod Y.b) i)
    rw [Basis.prod_apply]
    rcases i with i|i
    · by_cases h : X.wt i = c <;> simp [Space.pr_b,h]; rfl
    by_cases h : Y.wt i = c <;> simp [Space.pr_b,h]; rfl
  exact DFunLike.congr_fun eq z

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def left (X Y : Space k Λ) : X ⟶ joint X Y :=
  ⟨ModuleCat.ofHom (LinearMap.inl _ _ _),fun c z => (pr_joint c (z,(0 : Y.V))).trans
    (Prod.ext rfl (map_zero _))⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def right (X Y : Space k Λ) : joint X Y ⟶ Y :=
  ⟨ModuleCat.ofHom (LinearMap.snd _ _ _),fun c z => congrArg Prod.snd (pr_joint c z).symm⟩
end Graded

end LFInfra.StratifiedSixFunctors
end

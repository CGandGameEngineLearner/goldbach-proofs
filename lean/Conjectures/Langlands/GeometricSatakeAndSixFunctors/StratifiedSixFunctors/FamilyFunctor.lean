import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.RayFunctor


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace Family
variable {Λ : Type} {D B : Type 1} [Category.{0} D] [Category.{1} B]
  [HasZeroMorphisms B] [HasColimitsOfSize.{0,0} B]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Sum in the target category, using only small diagrams. -/
def assemble (F : Λ → D ⥤ B) : D ⥤ B where
  obj X := ∐ fun a => (F a).obj X
  map f := Limits.Sigma.map fun a => (F a).map f
  map_id X := by simp only [CategoryTheory.Functor.map_id,Limits.Sigma.map_id]
  map_comp f g := by simp only [CategoryTheory.Functor.map_comp,Limits.Sigma.map_comp_map]

variable (F : Λ → D ⥤ B) (X : D)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem none (h : ∀ a, IsZero ((F a).obj X)) : IsZero ((assemble F).obj X) := by
  rw [IsZero.iff_id_eq_zero]
  exact Limits.Sigma.hom_ext _ _ fun a => (h a).eq_of_src _ _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def only (a : Λ) (h : ∀ b, b ≠ a → IsZero ((F b).obj X)) :
    (assemble F).obj X ≅ (F a).obj X :=
  let u := fun b => (F b).obj X
  let e : ∀ b, u b ⟶ u a := fun b => if p : b = a then eqToHom (congrArg u p) else 0
  have w : e a = 𝟙 _ := by simp [e]
  { hom := Limits.Sigma.desc e
    inv := Limits.Sigma.ι u a
    hom_inv_id := Limits.Sigma.hom_ext _ _ fun b => by
      by_cases d : b = a
      · subst b
        erw [Limits.Sigma.ι_comp_desc_assoc e,w,Category.id_comp,Category.comp_id]
      exact (h b d).eq_of_src _ _
    inv_hom_id := (Limits.Sigma.ι_comp_desc e a).trans w }

end Family

end LFInfra.StratifiedSixFunctors
end

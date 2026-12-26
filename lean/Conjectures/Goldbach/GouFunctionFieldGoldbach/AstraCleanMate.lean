import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCleanMate
section
section
open CategoryTheory
namespace AstraClean
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {F₁ : A ⥤ C} {U₁ : C ⥤ A} {F₂ : B ⥤ D} {U₂ : D ⥤ B}
variable {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
variable (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : F₁ ⊣ U₁) (adj₄ : F₂ ⊣ U₂)
    (α : TwoSquare F₁ L₁ L₂ F₂) [IsIso α] [IsIso adj₃.counit] [IsIso adj₄.counit]
include adj₃ adj₄ in
lemma onClosed (d : D) :
    IsIso ((mateEquiv adj₁ adj₂ α).app (U₂.obj d)) := by
  have hβ : IsIso (mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ α)) := by
    rw [iterated_mateEquiv_conjugateEquiv]
    infer_instance
  have e := mateEquiv_counit adj₄ adj₃ (mateEquiv adj₁ adj₂ α) d
  have t : IsIso ((mateEquiv adj₁ adj₂ α).app (U₂.obj d) ≫ R₂.map (adj₄.counit.app d)) := by
    rw [←e]; infer_instance
  exact IsIso.of_isIso_comp_right _ (R₂.map (adj₄.counit.app d))
include adj₃ adj₄ in
lemma onUnit {b : B} {d : D} (w : b ⟶ U₂.obj d)
    (h : IsIso ((mateEquiv adj₁ adj₂ α).app b)) (hw : IsIso (F₂.map w)) :
    IsIso (F₁.map (R₁.map w)) := by
  let e := mateEquiv adj₁ adj₂ α
  have r := onClosed adj₁ adj₂ adj₃ adj₄ α d
  have t : IsIso ((R₁ ⋙ F₁).map w ≫ e.app (U₂.obj d)) := by
    rw [e.naturality]
    exact inferInstanceAs (IsIso ((mateEquiv adj₁ adj₂ α).app b ≫ R₂.map (F₂.map w)))
  exact IsIso.of_isIso_comp_right ((R₁ ⋙ F₁).map w) (e.app (U₂.obj d))
include adj₃ adj₄ in
lemma onUnitIso {b b' : B} {d : D} (w : b ⟶ b') (i : b' ≅ U₂.obj d)
    (h : IsIso ((mateEquiv adj₁ adj₂ α).app b)) (hw : IsIso (F₂.map w)) :
    IsIso (F₁.map (R₁.map w)) := by
  have hi : IsIso (F₂.map (w ≫ i.hom)) := by rw [Functor.map_comp];infer_instance
  have z := onUnit adj₁ adj₂ adj₃ adj₄ α (w ≫ i.hom) h hi
  rw [R₁.map_comp,F₁.map_comp] at z
  exact IsIso.of_isIso_comp_right _ (F₁.map (R₁.map i.hom))


end AstraClean

end
end

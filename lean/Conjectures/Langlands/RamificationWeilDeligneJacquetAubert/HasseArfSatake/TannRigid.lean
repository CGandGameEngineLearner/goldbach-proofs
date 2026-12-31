
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Endomorphisms are automorphisms for rigid sources

In a dual pair every compatible pair of maps is invertible. We transport
both triangle identities through a strong monoidal functor and apply this
criterion componentwise. The target need not itself be rigid.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open CategoryTheory CategoryTheory.Category MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C : Type v} [Category C] [MonoidalCategory C]
  {D : Type u} [Category D] [MonoidalCategory D]

/-- Preservation of both zigzag identities by a strong monoidal functor. -/
scoped instance imagePairing (F : C ⥤ D) [F.Monoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
    apply (cancel_epi (F.obj Y ◁ η F)).mp
    apply (cancel_mono (ε F ▷ F.obj Y)).mp
    apply (cancel_epi (δ F Y (𝟙_ C))).mp
    apply (cancel_mono (μ F (𝟙_ C) Y)).mp
    simpa only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator_inv,
      map_rightUnitor, map_leftUnitor_inv, whiskerLeft_comp, comp_whiskerRight, assoc,
      μ_δ_assoc, whiskerLeft_η_ε_assoc, whiskerRight_η_ε_assoc] using h
  evaluation_coevaluation' := by
    have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
    apply (cancel_epi (η F ▷ F.obj X)).mp
    apply (cancel_mono (F.obj X ◁ ε F)).mp
    apply (cancel_epi (δ F (𝟙_ C) X)).mp
    apply (cancel_mono (μ F X (𝟙_ C))).mp
    simpa only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator,
      map_leftUnitor, map_rightUnitor_inv, whiskerLeft_comp, comp_whiskerRight, assoc,
      μ_δ_assoc, whiskerLeft_η_ε_assoc, whiskerRight_η_ε_assoc] using h

/-- Invariance of the two duality arrows supplies a two-sided inverse. -/
theorem pair_isIso (Y : D) [HasLeftDual Y] (f : (ᘁY : D) ⟶ ᘁY) (g : Y ⟶ Y)
    (he : (g ⊗ₘ f) ≫ ε_ (ᘁY : D) Y = ε_ (ᘁY : D) Y)
    (hc : η_ (ᘁY : D) Y ≫ (f ⊗ₘ g) = η_ (ᘁY : D) Y) : IsIso f := by
  refine ⟨⟨ᘁg, ?_, ?_⟩⟩
  · have h : Y ◁ (f ≫ ᘁg) ≫ ε_ (ᘁY : D) Y = Y ◁ 𝟙 _ ≫ ε_ (ᘁY : D) Y := by
      rw [whiskerLeft_comp, assoc, leftAdjointMate_comp_evaluation, ← assoc, ← tensorHom_def', he,
        whiskerLeft_id, id_comp]
    apply_fun tensorLeftHomEquiv _ (ᘁY : D) Y _ at h
    simp only [tensorLeftHomEquiv_whiskerLeft_comp_evaluation] at h
    exact (cancel_mono _).mp h
  · have h : η_ (ᘁY : D) Y ≫ ((ᘁg) ≫ f) ▷ Y = η_ (ᘁY : D) Y ≫ (𝟙 _) ▷ Y := by
      rw [comp_whiskerRight, ← assoc, coevaluation_comp_leftAdjointMate, assoc,
        ← tensorHom_def', hc, id_whiskerRight, comp_id]
    apply_fun (tensorRightHomEquiv _ (ᘁY : D) Y _).symm at h
    simp only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] at h
    exact (cancel_epi _).mp h

variable (F : C ⥤ D) [F.Monoidal]

/-- Every monoidal endomorphism is pointwise invertible on dualizable objects. -/
theorem rigid_component (τ : F ⟶ F) [τ.IsMonoidal] (X : C) [HasRightDual X] :
    IsIso (τ.app X) := by
  let Y := (Xᘁ : C)
  let _ : HasLeftDual (F.obj Y) :=
    { leftDual := F.obj X, exact := imagePairing F X Y }
  have hu : τ.app (𝟙_ C) = 𝟙 _ := by
    apply (cancel_epi (ε F)).mp
    rw [comp_id, NatTrans.IsMonoidal.unit]
  have hd : δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ F X Y := by
    apply (cancel_epi (μ F X Y)).mp
    rw [μ_δ_assoc, ← assoc, NatTrans.IsMonoidal.tensor, assoc, μ_δ, comp_id]
  apply pair_isIso (F.obj Y) (τ.app X) (τ.app Y)
  · change (τ.app Y ⊗ₘ τ.app X) ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ η F =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F
    rw [← assoc, ← NatTrans.IsMonoidal.tensor, assoc, ← τ.naturality_assoc, hu, id_comp]
  · change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (τ.app X ⊗ₘ τ.app Y) =
      ε F ≫ F.map (η_ X Y) ≫ δ F X Y
    rw [assoc, assoc, hd, τ.naturality_assoc, hu, id_comp]

/-- Endomorphisms and automorphisms agree as monoids for a right rigid source. -/
def rigidEnd [RightRigidCategory C] :
    End (LaxMonoidalFunctor.of F) ≃* Aut (LaxMonoidalFunctor.of F) := by
  refine (MulEquiv.ofBijective Aut.toEnd ⟨?_, ?_⟩).symm
  · intro a b h
    apply Aut.ext
    apply Iso.ext
    exact congrArg End.asHom h
  · intro a
    let τ : F ⟶ F := a.asHom.hom
    let _ : τ.IsMonoidal := a.asHom.isMonoidal
    let _ : ∀ X, IsIso (τ.app X) := fun X => rigid_component F τ X
    let _ : IsIso τ := NatIso.isIso_of_isIso_app τ
    let e : F ≅ F := asIso τ
    exact ⟨.of (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ e a.asHom.isMonoidal), rfl⟩

/-- The group acting on fibres already captures every tensor endomorphism. -/
def rigidLinearEnd {K : Type u} [Field K] [RightRigidCategory C]
    (ω : C ⥤ ModuleCat.{u} K) [ω.Monoidal] :
    End (LaxMonoidalFunctor.of ω) ≃* (Fiber.ofFunctor ω).Aut :=
  (rigidEnd ω).trans (categoricalAut ω)

end LanglandsGaloisGeo.HasseArfSatake.Tannaka

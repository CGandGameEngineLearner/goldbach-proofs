import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory


/-
Adapted from weil-conjectures 0475f6c2, Apache 2.0.
Copyright (c) 2026 Nailin Guan and Christian Merten.
See report.md for source paths and changes.
-/
noncomputable section
universe w v u
open CategoryTheory Category Limits Opposite AlgebraicGeometry

namespace LFInfra.StratifiedSixFunctors.EtaleSheaves

section Compatibility

variable {T : Type u} [Category.{v} T] {P : MorphismProperty T}
  [P.IsMultiplicative] [P.HasOfPostcompProperty P]
  {V U : T} {f : V ⟶ U} (h : P f) (K : GrothendieckTopology (P.Over ⊤ U))

/-- The localization functor `MorphismProperty.Over.map ⊤ h` preserves compatible families
of elements, for an arbitrary Grothendieck topology `K` on `P.Over ⊤ U`. -/
lemma compatiblePreserving_map : CompatiblePreserving.{w} K (MorphismProperty.Over.map ⊤ h) where
  compatible := by
    intro ℱ Z S x hx Y₁ Y₂ T' f₁ f₂ g₁ g₂ hg₁ hg₂ hcomp
    have hleft : f₁.left ≫ g₁.left = f₂.left ≫ g₂.left := by
      have h' : (f₁ ≫ (MorphismProperty.Over.map ⊤ h).map g₁).left =
          (f₂ ≫ (MorphismProperty.Over.map ⊤ h).map g₂).left := by
        rw [hcomp]
      exact h'
    have hw : f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom := by
      have w₁ : g₁.left ≫ Z.hom = Y₁.hom := MorphismProperty.Over.w g₁
      have w₂ : g₂.left ≫ Z.hom = Y₂.hom := MorphismProperty.Over.w g₂
      erw [← w₁, ← w₂, ← Category.assoc, ← Category.assoc, hleft]
    -- `f₁.left` satisfies `P` since it is a morphism between `P`-objects over `U`.
    have hf₁P : P f₁.left := by
      apply P.of_postcomp (W' := P) f₁.left
        ((MorphismProperty.Over.map ⊤ h).obj Y₁).hom (MorphismProperty.Comma.prop _)
      rw [MorphismProperty.Over.w f₁]
      exact MorphismProperty.Comma.prop _
    let W' : P.Over ⊤ V := MorphismProperty.Over.mk ⊤ (f₁.left ≫ Y₁.hom)
      (P.comp_mem _ _ hf₁P Y₁.prop)
    let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left rfl
    let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left hw
    have hcomm : g₁' ≫ g₁ = g₂' ≫ g₂ := by
      apply MorphismProperty.Over.Hom.ext
      change f₁.left ≫ g₁.left = f₂.left ≫ g₂.left
      exact hleft
    have hT' : 𝟙 T'.left ≫ (f₁.left ≫ Y₁.hom) ≫ f = T'.hom := by
      erw [Category.id_comp, Category.assoc]
      exact MorphismProperty.Over.w f₁
    let e : T' ⟶ (MorphismProperty.Over.map ⊤ h).obj W' :=
      MorphismProperty.Over.homMk (𝟙 T'.left) hT'
    have hf₁ : f₁ = e ≫ (MorphismProperty.Over.map ⊤ h).map g₁' := by
      apply MorphismProperty.Over.Hom.ext
      change f₁.left = 𝟙 T'.left ≫ f₁.left
      exact (Category.id_comp _).symm
    have hf₂ : f₂ = e ≫ (MorphismProperty.Over.map ⊤ h).map g₂' := by
      apply MorphismProperty.Over.Hom.ext
      change f₂.left = 𝟙 T'.left ≫ f₂.left
      exact (Category.id_comp _).symm
    have key := hx g₁' g₂' hg₁ hg₂ hcomm
    rw [hf₁, hf₂, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (ℱ.obj.map e.op) key
end Compatibility

section Covers
open AlgebraicGeometry.Scheme
variable (P Q : MorphismProperty Scheme.{u})
  [P.IsMultiplicative] [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty P]
  [Q.IsMultiplicative] [Q.IsStableUnderBaseChange]
variable {P Q} {V U : Scheme.{u}} {f : V ⟶ U} (h : P f)

/-- For `Q ≤ P` the localization functor is cocontinuous for the small `Q`-topologies. -/
lemma isCocontinuous_overMap (hQP : Q ≤ P) :
    (MorphismProperty.Over.map ⊤ h).IsCocontinuous
      (V.smallGrothendieckTopology Q (Q := P)) (U.smallGrothendieckTopology Q (Q := P)) where
  cover_lift {W S} hS := by
    have heqV : V.smallGrothendieckTopology Q (Q := P) =
        (V.smallPretopology Q P).toGrothendieck :=
      smallGrothendieckTopology_eq_toGrothendieck_smallPretopology V hQP
    have heqU : U.smallGrothendieckTopology Q (Q := P) =
        (U.smallPretopology Q P).toGrothendieck :=
      smallGrothendieckTopology_eq_toGrothendieck_smallPretopology U hQP
    rw [heqU] at hS
    rw [heqV]
    replace hS := (mem_toGrothendieck_smallPretopology _ _).mp hS
    refine (mem_toGrothendieck_smallPretopology _ _).mpr fun x => ?_
    obtain ⟨Y, φ, y, hSφ, hφl, hφy⟩ := hS x
    let W' : P.Over ⊤ V := MorphismProperty.Over.mk ⊤ (φ.left ≫ W.hom)
      (P.comp_mem _ _ (hQP _ hφl) W.prop)
    let ψ : W' ⟶ W := MorphismProperty.Over.homMk φ.left rfl
    refine ⟨W', ψ, y, ?_, hφl, hφy⟩
    -- Compare the image of `ψ` under the localization functor with `φ` via the identity
    -- on `Y.left`.
    have hY : 𝟙 Y.left ≫ Y.hom = (φ.left ≫ W.hom) ≫ f := by
      simp only [Category.id_comp]
      exact (MorphismProperty.Over.w φ).symm
    let e : (MorphismProperty.Over.map ⊤ h).obj W' ⟶ Y :=
      MorphismProperty.Over.homMk (𝟙 Y.left) hY
    have hge : (MorphismProperty.Over.map ⊤ h).map ψ = e ≫ φ := by
      apply MorphismProperty.Over.Hom.ext
      change φ.left = 𝟙 Y.left ≫ φ.left
      exact (Category.id_comp _).symm
    change S.arrows ((MorphismProperty.Over.map ⊤ h).map ψ)
    rw [hge]
    exact S.downward_closed hSφ e

/-- For `Q ≤ P` the localization functor preserves covering sieves of the small
`Q`-topologies. -/
lemma coverPreserving_overMap (hQP : Q ≤ P) :
    CoverPreserving (V.smallGrothendieckTopology Q (Q := P))
      (U.smallGrothendieckTopology Q (Q := P)) (MorphismProperty.Over.map ⊤ h) where
  cover_preserve {W S} hS := by
    have heqV : V.smallGrothendieckTopology Q (Q := P) =
        (V.smallPretopology Q P).toGrothendieck :=
      smallGrothendieckTopology_eq_toGrothendieck_smallPretopology V hQP
    have heqU : U.smallGrothendieckTopology Q (Q := P) =
        (U.smallPretopology Q P).toGrothendieck :=
      smallGrothendieckTopology_eq_toGrothendieck_smallPretopology U hQP
    rw [heqV] at hS
    rw [heqU]
    replace hS := (mem_toGrothendieck_smallPretopology _ _).mp hS
    refine (mem_toGrothendieck_smallPretopology _ _).mpr fun v => ?_
    obtain ⟨Z, g, z, hSg, hgl, hgz⟩ := hS v
    exact ⟨(MorphismProperty.Over.map ⊤ h).obj Z, (MorphismProperty.Over.map ⊤ h).map g, z,
      ⟨Z, g, 𝟙 _, hSg, (Category.id_comp _).symm⟩, hgl, hgz⟩

end Covers

section Limits

universe w₁ w₂ vC uC vD uD vA uA

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D] (F : C ⥤ D)
  (A : Type uA) [Category.{vA} A] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K]

/-- The pushforward of sheaves along a continuous functor preserves limits of any shape
that exists in the coefficient category. -/
scoped instance preservesLimitsOfShape_sheafPushforwardContinuous (E : Type w₁) [Category.{w₂} E]
    [HasLimitsOfShape E A] :
    PreservesLimitsOfShape E (F.sheafPushforwardContinuous A J K) := by
  have : PreservesLimitsOfShape E
      (F.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A) :=
    preservesLimitsOfShape_of_natIso
      (F.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (sheafToPresheaf J A)

/-- The pushforward of sheaves along a continuous functor is left exact. -/
lemma preservesFiniteLimits_sheafPushforwardContinuous [HasFiniteLimits A] :
    PreservesFiniteLimits (F.sheafPushforwardContinuous A J K) where
  preservesFiniteLimits _ := inferInstance

end Limits

variable {X Y Z : Scheme.{u}}

abbrev etaleProperty : MorphismProperty Scheme.{u} := @Etale

scoped instance siteContinuous (f : Y ⟶ X) [hf : Etale f] :
    (MorphismProperty.Over.map (P := etaleProperty) ⊤ hf).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_map (P := etaleProperty) hf _)
    (coverPreserving_overMap (P := etaleProperty) hf le_rfl)

scoped instance siteCocontinuous (f : Y ⟶ X) [hf : Etale f] :
    (MorphismProperty.Over.map (P := etaleProperty) ⊤ hf).IsCocontinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  isCocontinuous_overMap (P := etaleProperty) hf le_rfl

abbrev EtSh (R : Type u) [Ring R] [Finite R] (X : Scheme.{u}) :=
  Sheaf X.smallEtaleTopology (ModuleCat.{u} R)

variable (R : Type u) [Ring R] [Finite R]

/-- Restriction by postcomposition of objects on the small site. -/
def res (f : Y ⟶ X) [hf : Etale f] : EtSh R X ⥤ EtSh R Y :=
  (MorphismProperty.Over.map (P := etaleProperty) ⊤ hf).sheafPushforwardContinuous (ModuleCat.{u} R)
    Y.smallEtaleTopology X.smallEtaleTopology

end LFInfra.StratifiedSixFunctors.EtaleSheaves

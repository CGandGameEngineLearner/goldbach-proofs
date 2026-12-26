/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.ProjectiveLine.StrictHenselian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.SmoothBaseChange.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveLineStrictLocalModelComparison

/-!
# Reduction of the geometric-stalk exchange to the strict-local exchange

## References

* Stacks Project, Tag 095T (proof of Theorem 59.91.11).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u
set_option autoImplicit false

open CategoryTheory Limits

namespace AlgebraicGeometry

open Scheme Etale

/-- Eliminate the strictly henselian local rings of
`Etale.projectiveLine_strictLocal_modelComparison` for an arbitrary remaining property `P`.
Stated generically so that the kernel does not recheck the remaining property at each
existential. -/
private theorem strictLocalModel_elim
    {P : ∀ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (_ : HenselianLocalRing A)
      (_ : HenselianLocalRing B) (_ : IsSepClosed (IsLocalRing.ResidueField A))
      (_ : IsSepClosed (IsLocalRing.ResidueField B)) (φ : A →+* B) (_ : IsLocalHom φ), Prop}
    {C : Prop}
    (h : ∃ (A B : Type u) (cA : CommRing A) (cB : CommRing B),
      letI := cA
      letI := cB
      ∃ (hA : HenselianLocalRing A) (hB : HenselianLocalRing B),
        letI := hA
        letI := hB
        ∃ (sA : IsSepClosed (IsLocalRing.ResidueField A))
          (sB : IsSepClosed (IsLocalRing.ResidueField B)),
          letI := sA
          letI := sB
          ∃ (φ : A →+* B) (hφ : IsLocalHom φ), P A B cA cB hA hB sA sB φ hφ)
    (k : ∀ (A B : Type u) (cA : CommRing A) (cB : CommRing B) (hA : HenselianLocalRing A)
      (hB : HenselianLocalRing B) (sA : IsSepClosed (IsLocalRing.ResidueField A))
      (sB : IsSepClosed (IsLocalRing.ResidueField B)) (φ : A →+* B) (hφ : IsLocalHom φ),
      P A B cA cB hA hB sA sB φ hφ → C) : C := by
  obtain ⟨A, B, cA, cB, hA, hB, sA, sB, φ, hφ, h⟩ := h
  exact k A B cA cB hA hB sA sB φ hφ h

/-- It suffices to identify the exchange for local maps of strictly henselian local rings.
The premise is precisely the existing strict-local exchange statement, for every pair
of strictly henselian bases and every degree. The conclusion applies it to the strict
henselizations of the two arbitrary bases (Stacks, Tag 095T). -/
theorem Etale.geometricStalk_projectiveLine_of_strictLocal
    (Λ : Type (u + 1)) [CommRing Λ]
    (hLocal : ∀ (A B : Type u) [CommRing A] [HenselianLocalRing A]
      [IsSepClosed (IsLocalRing.ResidueField A)] [CommRing B] [HenselianLocalRing B]
      [IsSepClosed (IsLocalRing.ResidueField B)] (φ : A →+* B) [IsLocalHom φ]
      (F : Sheaf (ProjectiveLine (Spec (.of A))).smallEtaleTopology
        (ModuleCat.{u + 1} Λ)) [IsTorsionModuleSheaf F] (q : ℕ),
      ∃ (e₁ : ((pointSmallEtale (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))).sheafFiber
          (A := ModuleCat.{u + 1} Λ)).obj
          ((Etale.baseChangeSourceFunctor Λ (Spec.map (CommRingCat.ofHom φ))
            (ProjectiveLine (Spec (.of A)) ↘ Spec (.of A)) q).obj F) ≃+
        Sheaf.H ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((ProjectiveSpace.map _ (Spec.map (CommRingCat.ofHom
            (IsLocalRing.residue A))))^*[ModuleCat.{u + 1} Λ].obj F)) q)
      (e₂ : ((pointSmallEtale (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))).sheafFiber
          (A := ModuleCat.{u + 1} Λ)).obj
          ((Etale.baseChangeTargetFunctor Λ (ProjectiveSpace.map _ (Spec.map (CommRingCat.ofHom φ)))
            (ProjectiveLine (Spec (.of B)) ↘ Spec (.of B)) q).obj F) ≃+
        Sheaf.H ((ProjectiveSpace.map _ (Spec.map (CommRingCat.ofHom
            (IsLocalRing.ResidueField.map φ))))^*[AddCommGrpCat.{u + 1}].obj
          ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
            ((ProjectiveSpace.map _ (Spec.map (CommRingCat.ofHom
              (IsLocalRing.residue A))))^*[ModuleCat.{u + 1} Λ].obj F))) q),
      ∀ x, e₂ ((((pointSmallEtale (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))).sheafFiber
          (A := ModuleCat.{u + 1} Λ)).map (Etale.baseChangeHomologyMap Λ
            (ProjectiveSpace.isPullback_map _ (Spec.map (CommRingCat.ofHom φ))) q F)).hom x) =
        Etale.cohomologyMap (ProjectiveSpace.map _ (Spec.map (CommRingCat.ofHom
            (IsLocalRing.ResidueField.map φ))))
          ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
            ((ProjectiveSpace.map _ (Spec.map (CommRingCat.ofHom
              (IsLocalRing.residue A))))^*[ModuleCat.{u + 1} Λ].obj F)) q (e₁ x))
    {S T X' : Scheme.{u}} {g : T ⟶ S} {f' : X' ⟶ T} {g' : X' ⟶ ProjectiveLine S}
    (sq : IsPullback g' f' (ProjectiveLine S ↘ S) g)
    {k k' : Type u} [Field k] [IsSepClosed k] [Field k'] [IsSepClosed k']
    (σ : Spec (.of k) ⟶ S) (τ : Spec (.of k') ⟶ T) (ι : Spec (.of k') ⟶ Spec (.of k))
    (hι : ι ≫ σ = τ ≫ g)
    (hσ : ∃ (s : S) (φ : S.residueField s ⟶ .of k),
      φ.hom.IsIntegral ∧ Spec.map φ ≫ S.fromSpecResidueField s = σ)
    (hτ : ∃ (t : T) (φ : T.residueField t ⟶ .of k'),
      φ.hom.IsIntegral ∧ Spec.map φ ≫ T.fromSpecResidueField t = τ)
    (F : Sheaf (ProjectiveLine S).smallEtaleTopology (ModuleCat.{u + 1} Λ))
    [IsTorsionModuleSheaf F] (q : ℕ) :
    ∃ (e₁ : ((pointSmallEtale τ).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
          ((Etale.baseChangeSourceFunctor Λ g (ProjectiveLine S ↘ S) q).obj F) ≃+
        Sheaf.H ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((ProjectiveSpace.map _ σ)^*[ModuleCat.{u + 1} Λ].obj F)) q)
      (e₂ : ((pointSmallEtale τ).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
          ((Etale.baseChangeTargetFunctor Λ g' f' q).obj F) ≃+
        Sheaf.H ((ProjectiveSpace.map _ ι)^*[AddCommGrpCat.{u + 1}].obj
          ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
            ((ProjectiveSpace.map _ σ)^*[ModuleCat.{u + 1} Λ].obj F))) q),
      ∀ x, e₂ ((((pointSmallEtale τ).sheafFiber (A := ModuleCat.{u + 1} Λ)).map
          (Etale.baseChangeHomologyMap Λ sq q F)).hom x) =
        Etale.cohomologyMap (ProjectiveSpace.map _ ι)
          ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
            ((ProjectiveSpace.map _ σ)^*[ModuleCat.{u + 1} Λ].obj F)) q (e₁ x) := by
  refine strictLocalModel_elim
    (Etale.projectiveLine_strictLocal_modelComparison Λ sq σ τ ι hι hσ hτ F q)
    fun A B cA cB hA hB sA sB φ hφ hmodel ↦ ?_
  obtain ⟨F₀, hF₀, a₁, a₂, b₁, b₂, ha, hb⟩ := hmodel
  obtain ⟨e₁, e₂, he⟩ := hLocal A B φ F₀ q
  refine ⟨(a₁.trans e₁).trans b₁, (a₂.trans e₂).trans b₂, ?_⟩
  intro x
  change b₂ (e₂ (a₂ _)) = _
  rw [ha, he, hb]
  rfl

end AlgebraicGeometry

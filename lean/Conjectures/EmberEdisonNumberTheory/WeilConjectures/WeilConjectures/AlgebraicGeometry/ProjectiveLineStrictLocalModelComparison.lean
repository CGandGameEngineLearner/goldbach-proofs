/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.ProjectiveLine.StrictHenselian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.SmoothBaseChange.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveLineCompatibleStrictHenselizationResidues
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveLineStrictLocalStalkExchangeComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveLineResidueCohomologyComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedExchangeTermwise
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleCohomologyPullbackFunctorial
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictHenselizationStalkFormula
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictHenselizationFunctoriality
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.TopologicalInvariance

/-!
# Strict-local model for the two maps in geometric-stalk reduction

This comparison does not use strict-local closed-fibre base change: it transports
stalk exchange to a local model and residue-field pullback to the chosen fields.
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

/-- Introduce the strictly henselian local rings of
`Etale.projectiveLine_strictLocal_modelComparison` for an arbitrary remaining property `P`.
Stated generically so that the kernel does not recheck the remaining property at each
existential. -/
private theorem exists_strictLocalModel_of
    (P : ∀ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (_ : HenselianLocalRing A)
      (_ : HenselianLocalRing B) (_ : IsSepClosed (IsLocalRing.ResidueField A))
      (_ : IsSepClosed (IsLocalRing.ResidueField B)) (φ : A →+* B) (_ : IsLocalHom φ), Prop)
    (A B : Type u) (cA : CommRing A) (cB : CommRing B) (hA : HenselianLocalRing A)
    (hB : HenselianLocalRing B) (sA : IsSepClosed (IsLocalRing.ResidueField A))
    (sB : IsSepClosed (IsLocalRing.ResidueField B)) (φ : A →+* B) (hφ : IsLocalHom φ)
    (h : P A B cA cB hA hB sA sB φ hφ) :
    ∃ (A B : Type u) (cA : CommRing A) (cB : CommRing B),
      letI := cA
      letI := cB
      ∃ (hA : HenselianLocalRing A) (hB : HenselianLocalRing B),
        letI := hA
        letI := hB
        ∃ (sA : IsSepClosed (IsLocalRing.ResidueField A))
          (sB : IsSepClosed (IsLocalRing.ResidueField B)),
          letI := sA
          letI := sB
          ∃ (φ : A →+* B) (hφ : IsLocalHom φ), P A B cA cB hA hB sA sB φ hφ :=
  ⟨A, B, cA, cB, hA, hB, sA, sB, φ, hφ, h⟩

/-- The stalk exchange and the residue-field pullback admit a common strict-local model.
No equivalence between local stalks and closed-fibre cohomology is asserted here, and
no strict-local exchange hypothesis is assumed (Stacks, Tags 095T, 03Q9, 04DY). -/
theorem Etale.projectiveLine_strictLocal_modelComparison
    (Λ : Type (u + 1)) [CommRing Λ]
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
    ∃ (A B : Type u) (cA : CommRing A) (cB : CommRing B),
      letI := cA
      letI := cB
      ∃ (hA : HenselianLocalRing A) (hB : HenselianLocalRing B),
        letI := hA
        letI := hB
        ∃ (sA : IsSepClosed (IsLocalRing.ResidueField A))
          (sB : IsSepClosed (IsLocalRing.ResidueField B)),
          letI := sA
          letI := sB
          ∃ (φ : A →+* B) (hφ : IsLocalHom φ),
            letI := hφ
            ∃ (F₀ : Sheaf (ProjectiveLine (Spec (.of A))).smallEtaleTopology
                (ModuleCat.{u + 1} Λ)) (hF₀ : IsTorsionModuleSheaf F₀),
              letI := hF₀
              let t₀ := pointSmallEtale (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))
              let rA := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
              let g₀ := Spec.map (CommRingCat.ofHom φ)
              let i₀ := Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.map φ))
              let G₀ := (sheafCompose _
                (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
                ((ProjectiveSpace.map _ rA)^*[ModuleCat.{u + 1} Λ].obj F₀)
              let G := (sheafCompose _
                (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
                ((ProjectiveSpace.map _ σ)^*[ModuleCat.{u + 1} Λ].obj F)
              ∃ (a₁ : ((pointSmallEtale τ).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
                  ((Etale.baseChangeSourceFunctor Λ g (ProjectiveLine S ↘ S) q).obj F) ≃+
                (t₀.sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
                  ((Etale.baseChangeSourceFunctor Λ g₀
                    (ProjectiveLine (Spec (.of A)) ↘ Spec (.of A)) q).obj F₀))
                (a₂ : ((pointSmallEtale τ).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
                  ((Etale.baseChangeTargetFunctor Λ g' f' q).obj F) ≃+
                (t₀.sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
                  ((Etale.baseChangeTargetFunctor Λ (ProjectiveSpace.map _ g₀)
                    (ProjectiveLine (Spec (.of B)) ↘ Spec (.of B)) q).obj F₀))
                (b₁ : Sheaf.H G₀ q ≃+ Sheaf.H G q)
                (b₂ : Sheaf.H ((ProjectiveSpace.map _ i₀)^*[AddCommGrpCat.{u + 1}].obj G₀) q ≃+
                  Sheaf.H ((ProjectiveSpace.map _ ι)^*[AddCommGrpCat.{u + 1}].obj G) q),
                (∀ x, a₂ ((((pointSmallEtale τ).sheafFiber
                    (A := ModuleCat.{u + 1} Λ)).map
                    (Etale.baseChangeHomologyMap Λ sq q F)).hom x) =
                  ((t₀.sheafFiber (A := ModuleCat.{u + 1} Λ)).map
                    (Etale.baseChangeHomologyMap Λ
                      (ProjectiveSpace.isPullback_map _ g₀) q F₀)).hom (a₁ x)) ∧
                (∀ y, b₂ (Etale.cohomologyMap (ProjectiveSpace.map _ i₀) G₀ q y) =
                  Etale.cohomologyMap (ProjectiveSpace.map _ ι) G q (b₁ y)) := by
  let ν := Spec.map (CommRingCat.ofHom (algebraMap k' (AlgebraicClosure k')))
  obtain ⟨A, B, cA, cB, hA, hB, sA, sB, φ, hφ, eA, eB,
      ρA, ρB, hUA, hUB, hbase, hρA, hρB, hρ⟩ :=
    Etale.projectiveLine_compatibleStrictHenselizationResidues σ τ ι hι hσ hτ ν
  obtain ⟨a₁, a₂, ha⟩ :=
    Etale.projectiveLine_strictLocal_stalkExchangeComparison Λ sq σ τ ι hι ν eA eB φ
      ρA ρB hbase hρA hρB hρ F q
  obtain ⟨b₁, b₂, hb⟩ :=
    Etale.projectiveLine_residueCohomologyComparison Λ (A := A) (B := B)
      (eA.hom ≫ strictLocalizationToBase (ν ≫ ι ≫ σ)) φ σ ι ρA ρB hρA hρ F q
  refine exists_strictLocalModel_of _ A B cA cB hA hB sA sB φ hφ ?_
  exact ⟨_, inferInstance, a₁, a₂, b₁, b₂, ha, hb⟩


end AlgebraicGeometry

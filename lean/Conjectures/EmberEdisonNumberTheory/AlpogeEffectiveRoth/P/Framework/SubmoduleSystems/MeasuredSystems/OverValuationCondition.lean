module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.MeasuredSubmoduleSystem
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SizeBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SurjectiveIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.WittVector

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem relBound_2 (A B C : M.toSubmoduleSystem.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := RelAddEdistTheory.relBound_2 M A B C
theorem relBound_7 (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := RelAddEdistTheory.relBound_7 M A B C
theorem relLeENNReal (A B C : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := RelAddEdistTheory.relLeENNReal M A B C
theorem relBound_5 (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  RelAddEdistTheory.relBound_5 M t A B
theorem relBound_8 (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub κ) : M.rel (A.comap t) (B.comap t) ≤ M.rel A B :=
  RelAddEdistTheory.relBound_8 M t A B
end MeasuredSubmoduleSystem
namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R]
theorem surjectiveEqRel (M : MeasuredSubmoduleSystem.{u} R) (h : M.IsComplete) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelAddEdistTheory.surjectiveEqRel M h
def _root_.ArithmeticProofFramework.SubmoduleSystem.Hom.OverValuationCondition_2 {M : SubmoduleSystem.{u} R} {N : MeasuredSubmoduleSystem.{u} R} (φ : M.Hom N.toSubmoduleSystem) : Prop :=
  ∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem IsComplete.existsLimSig {M : MeasuredSubmoduleSystem.{u} R} (h : M.IsComplete) {ι : Type} [Fintype ι]
    (A : ℕ → M.toSubmoduleSystem.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (RelAddEdistTheory.existsLimSig h (RelAddEdistTheory.cauchySeqIffRel.2 hA)).imp fun _ => RelAddEdistTheory.filterIff.1
theorem cauchySeqTendstoConstNhds {M : MeasuredSubmoduleSystem.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubmoduleSystem.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.IsComplete :=
  RelAddEdistTheory.cauchySeqTendstoConstNhds fun ι _ A hA => (h ι A (RelAddEdistTheory.cauchySeqIffRel.1 hA)).imp fun _ => RelAddEdistTheory.filterIff.2
theorem _root_.ArithmeticProofFramework.SubmoduleSystem.Hom.OverValuationCondition_2.castSuccEqLast {M : SubmoduleSystem.{u} R} {N P : CompleteMeasuredSubmoduleSystem.{u} R} {φ : M.Hom N.toSubmoduleSystem}
    (hφ : SubmoduleSystem.Hom.OverValuationCondition_2 (N := N.toMeasuredSubmoduleSystem) φ) (ψ : M.Hom P.toSubmoduleSystem) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := RelAddEdistTheory.appEqRel hφ h
theorem relIdentity_26 (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.toSubmoduleSystem.subalgebraEnd)
    (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) : M.rel (A.subInProof_34 t ⊔ B) B = M.rel A (B.subInProof_53 t) :=
  (RelAddEdistTheory.relIdentity M _ B).trans (RelAddEdistTheory.relIdentity_52 M t A B)
theorem relIdentity_56 (M : MeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι] (f : M.toSubmoduleSystem.subalgebraEnd) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.subInProof_3 f ⊔ B) B = M.rel A (B.subInProof_18 f) :=
  (RelAddEdistTheory.relIdentity M _ B).trans (RelAddEdistTheory.relIdentity_24 M f A B)
theorem relIdentity_12 (M : MeasuredSubmoduleSystem.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toSubmoduleSystem.Sub ι) :
    M.rel (SubmoduleSystem.Sub.pi A) (SubmoduleSystem.Sub.pi B) = ∑ j, M.rel (A j) (B j) := RelAddEdistTheory.relIdentity_12 M A B
theorem relEqCard_2 (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.mvPolynomialIffEval ι) (B.mvPolynomialIffEval ι) = Fintype.card ι * M.rel A B := RelAddEdistTheory.relEqCard_2 M A B
theorem existsSubmoduleSystem_2 (M : MeasuredSubmoduleSystem.{u} R) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem), SubmoduleSystem.Hom.OverValuationCondition_2 (N := N.toMeasuredSubmoduleSystem) φ ∧
      ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := RelAddEdistTheory.algebraicIndependentLeCard M
theorem algebraicIndependentLeCard (M : MeasuredSubmoduleSystem.{u} R) : ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.existsSubmoduleSystem_2
  ⟨N, φ, h.2⟩
end MeasuredSubmoduleSystem

end ArithmeticProofFramework

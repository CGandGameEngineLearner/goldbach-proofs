module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.SingleIdentityCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

inductive SubSumMatrixCases {M : FiniteMassSubmoduleSystem.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → SubSumMatrixCases B ι (⨆ k, SubmoduleSystem.Sub.columnImage (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      SubSumMatrixCases B ι ((⨆ i, SubmoduleSystem.Sub.columnImage (Pi.single i 1) (U i)) ⊓ SubmoduleSystem.Sub.comap v ⊥)

section
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem submoduleSystemIdentity_48 (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (SubmoduleSystem.Sub.pi U).map t = (⨆ j, SubmoduleSystem.Sub.columnImage (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (FiniteMassSubmoduleSystem.submoduleSystemIdentity_2 (fun i j => t i ((), j)) U).symm

private theorem submoduleSystemSub_32 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    SubSumMatrixCases B ρ ((SubmoduleSystem.Sub.pi U).map t) :=
  submoduleSystemIdentity_48 t U ▸ SubSumMatrixCases.sum (fun i j => t i ((), j)) U hU

private theorem submoduleSystemSub_30 (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    SubSumMatrixCases B (Unit × J) (SubmoduleSystem.Sub.pi U ⊓ SubmoduleSystem.Sub.comap t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, SubmoduleSystem.Sub.columnImage (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = SubmoduleSystem.Sub.pi U := by
    rw [← SubmoduleSystem.Sub.matrixEqS (SubmoduleSystem.Sub.pi U), submoduleSystemIdentity_48, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (SubmoduleSystem.Sub.columnImage · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ SubSumMatrixCases.ker t (fun i => U i.2) fun i => hU i.2

private theorem comapSubmodule_17 {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), SubSumMatrixCases B ρ S → KernelsElementsTheory.SingleIdentityCondition T S) {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy B ι S) :
    KernelsElementsTheory.SingleIdentityCondition T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.subEqSubmoduleSystem
  exact KernelsElementsTheory.comapSubmodule_8 (fun t => h _ (submoduleSystemSub_32 hU t)) (fun t => h _ (submoduleSystemSub_30 hU t)) k p

end

theorem singleIdentitySub {M : FiniteMassSubmoduleSystem.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubSumMatrixCases B ι S → SubSumMatrixCases B' κ T →
      FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : SubmoduleSystem.GeneratedBy B ι S)
    (hT : SubmoduleSystem.GeneratedBy B' κ T) : FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), SubSumMatrixCases B' ρ T → KernelsElementsTheory.SingleIdentityCondition S T := fun T hT => by
    have : KernelsElementsTheory.SingleIdentityCondition T S := comapSubmodule_17 (fun A hA => h A T hA hT) hS
    rw [KernelsElementsTheory.SingleIdentityCondition, KernelsElementsTheory.singleIdentity_32, this, mul_comm]
  rw [KernelsElementsTheory.singleIdentity_32, comapSubmodule_17 left hT, mul_comm]

end ArithmeticProofFramework.FlatRealization

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

def Indep (𝒰 𝒰' : Set (M.Sub Unit)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), SubmoduleSystem.GeneratedBy 𝒰 ι S → SubmoduleSystem.GeneratedBy 𝒰' κ T →
    FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T
theorem add [Infinite K] {𝒰 𝒰' : Set (M.Sub Unit)} (h : Indep 𝒰 𝒰') (E E' E'' : Data M k)
    (hE : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰 Unit ((E.z v).step a)) (hEImpl : ∀ v a, SubmoduleSystem.GeneratedBy 𝒰' Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : K × K) (hp : p ≠ 0) :
    E''.saturatedFiltration.fiber p = E.saturatedFiltration.fiber p ⊞₂ E'.saturatedFiltration.fiber p := by
  let D : Data M k :=
    { E'' with R := fun v => E.R v + E'.R v, int := fun v => hz v ▸ (E.int v).box (E'.int v) }
  have ranges : E''.saturatedFiltration.fiber p = D.saturatedFiltration.fiber p := by
    simpa [L2Filtration.natAbsEqX] using natAbsIdentity_4 D E'' (.refl _) 0 (fun v => ⟨1, (one_smul K _).symm⟩)
      (fun v => by simp [D, L2Filtration.natAbsEqX]) (by simp) p 1 one_ne_zero
  exact ranges.trans (KroneckerWordTheory.UltrafilterTendstoTendstoCharZero.add (D := E) (D' := E') (D'' := D) ⟨@h, hE, hEImpl, hg.1, hg.2, hz, fun _ => rfl⟩ hp)
end BinaryForms
end ArithmeticProofFramework

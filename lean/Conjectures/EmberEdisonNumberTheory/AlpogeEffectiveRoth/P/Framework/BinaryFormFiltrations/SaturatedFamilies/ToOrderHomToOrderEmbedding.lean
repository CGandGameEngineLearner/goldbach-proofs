module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MonotoneMapRelIff

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

abbrev submonoidEnd (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) := L2Filtration (submonoidEnd_2 Λ M)

namespace submonoidEnd
def ringHomBound (ξ : submonoidEnd Λ M) (s : OnePoint K) : M.F := L2Filtration.mapRankPreserving (submonoidEnd_2.ev s) (submonoidEnd_2.aevalEqEval_2 s) (submonoidEnd_2.submonoidEndEqTop s) ξ
theorem orderHomClassMonoEq (S : M.Sub Unit) : val (submonoidEnd_2.coeffEqSupport Λ S) = val S := rfl
def coeffEqSupport (Λ : Frobenius K) (z : M.F) : submonoidEnd Λ M :=
  L2Filtration.mapRankPreserving (⟨submonoidEnd_2.coeffEqSupport Λ, OrderHomClass.mono (submonoidEnd_2.boundedLatticeHomSub Λ M)⟩ : M.Sub Unit →o submonoidEnd_2 Λ M) orderHomClassMonoEq submonoidEnd_2.subEqTop_4 z
def isIntegralToSubring (s : OnePoint K) (z : M.F) (ξ : submonoidEnd Λ M) : ℝ := L2Filtration.integratedDegree (submonoidEnd_2.isIntegralToSubring s z) ξ
def matrixInProof_16 (ξ : submonoidEnd Λ M) : ℝ≥0∞ := ∫⁻ a, submonoidEnd_2.ringHomEqSupport (ξ.step a)
def MatrixSubmonoidEndCondition (ξ : submonoidEnd Λ M) : Prop := ξ.matrixInProof_16 ≠ ∞
def ringHomEqSupport (ξ : submonoidEnd Λ M) : ℝ := ξ.matrixInProof_16.toReal
def TotalDegreeTopCondition (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : submonoidEnd Λ M) : ℝ := ∑ v ∈ N, isIntegralToSubring v (z v) ξ - ξ.ringHomEqSupport
def hom {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (ξ : submonoidEnd Λ M) : submonoidEnd Λ N :=
  L2Filtration.mapRankPreserving (submonoidEnd_2.hom φ hφ) (submonoidEnd_2.submonoidEndAppEq φ hφ) (submonoidEnd_2.submonoidEndEqTop_2 φ hφ) ξ
def algebraMapInProof_7 [DecidableEq K] (γ : GL (Fin 2) K) (ξ : submonoidEnd Λ M) : submonoidEnd Λ M :=
  L2Filtration.mapRankPreserving (submonoidEnd_2.algebraMapInProof_7 γ).toOrderEmbedding.toOrderHom (submonoidEnd_2.algebraMapIdentity_53 γ) (submonoidEnd_2.algebraMapInProof_7 γ).map_top ξ
def valuationBound_3 (ξ : submonoidEnd Λ M) : submonoidEnd Λ M := L2Filtration.mapRankPreserving submonoidEnd_2.valuationBound_3.toOrderEmbedding.toOrderHom submonoidEnd_2.valuationBoundIdentity_19 submonoidEnd_2.valuationBound_3.map_top ξ
def valueNonnegPolynomialLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (ξ : submonoidEnd Λ M) : submonoidEnd Λ N :=
  L2Filtration.mapRankPreserving (submonoidEnd_2.valueNonnegPolynomialLe d) (submonoidEnd_2.clsIdentitySubmonoidEndEq d) (submonoidEnd_2.submonoidEndEqTop_3 d) ξ
end submonoidEnd
theorem SaturatedFiltration.submonoidEndGt (c : SaturatedFiltration M) (Λ : Frobenius K) (f : ℕ) : IsL2Filtration fun a => submonoidEnd_2.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = SaturatedFamily.const S → submonoidEnd_2.gen Λ f (c.step a) (c.deg a) = submonoidEnd_2.coeffEqSupport Λ S := fun a S h =>
    submonoidEnd_2.ext fun s => (congrArg (fun 𝔟 => SaturatedFamily.at 𝔟 Λ f s) h).trans (SaturatedFamily.constEqS S _)
  refine IsL2Filtration.lowInt (fun a b h s => SaturatedFamily.iSupMonoSubmoduleSystemLe (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans submonoidEnd_2.subEqTop_4) (c.high.imp fun a h => (const a _ h).trans submonoidEnd_2.subEqBot_7)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => submonoidEnd_2.ext fun s => congrArg (fun 𝔟 => SaturatedFamily.at 𝔟 Λ f s) (h b hb)⟩
def SaturatedFiltration.submonoidEnd_3 (c : SaturatedFiltration M) (Λ : Frobenius K) (f : ℕ) : submonoidEnd Λ M := (c.submonoidEndGt Λ f).toL2Filtration

end BinaryForms
end ArithmeticProofFramework

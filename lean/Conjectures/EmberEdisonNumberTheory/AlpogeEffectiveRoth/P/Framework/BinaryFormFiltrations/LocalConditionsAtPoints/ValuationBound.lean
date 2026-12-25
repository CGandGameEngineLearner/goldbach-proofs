module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.DistBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.PowIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem geOfTendstoEventuallyGtAtTopLe (D : Data M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : SaturatedFiltration M) :
    D.saturatedFiltration.limUnderCofinite c / ξ ≤ c.isIntegralToSubring g (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) := submoduleInProof_28.geOfTendstoEventuallyGtAtTopLe hg D hk hoff hξ h0 c
theorem addBound_2 (hM : M.mass = 1) (D : Data M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.subalgebraMvPolynomial (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : IsIntegerStepWithin z' R') : let x := (D.ringHomBound (-g 0 1, g 0 0)).shiftByNegFirstMoment
    radius x ^ 2 / ξ - dist z'.shiftByNegFirstMoment (ξ⁻¹ • x) * radius x ≤
      (D.h hM).matrixLimUnder g z' R' - z'.firstMoment * ∑ v, (D.z v).firstMoment := by
  have := submoduleInProof_28.distBound_149 hg D hk hoff hξ h0 hM z'
  rw [D.saturatedFiltration.natAbsInlBoundEq hg hz, onePointMatrix, D.sumIdentity_3 hoff.1, D.stepIdentityUnusedVariablesEq hoff] at this
  exact le_sub_iff_add_le.2 this
theorem submodulePowIdentityGe (Λ : Frobenius K) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (Λ.q : ℝ≥0) • D.saturatedFiltration.fiber (Λ.φ p.1, Λ.φ p.2) := by
  rw [Λ.apply_eq_pow, Λ.apply_eq_pow]
  exact submoduleInProof_28.powIdentity_140 (submoduleInProof_28.expandCondition_2 Λ) D D' (fun v a => (hg v a).trans (Λ.apply_eq_pow _)) hz hp
theorem valuationBound_3 (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : Data M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.saturatedFiltration.fiber p = ((P : ℝ≥0) ^ i) • D.saturatedFiltration.fiber (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  simpa only [Nat.cast_pow] using submoduleInProof_28.powIdentity_140 (submoduleInProof_28.expandCondition P i) D D' hg (by simpa only [Nat.cast_pow] using hz) hp
end BinaryForms
end ArithmeticProofFramework

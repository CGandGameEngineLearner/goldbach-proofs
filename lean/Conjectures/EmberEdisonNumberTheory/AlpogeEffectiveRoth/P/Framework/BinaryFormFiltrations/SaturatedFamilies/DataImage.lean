module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SimpleLim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : Data M k) (Λ : Frobenius K)
variable {nd : Fin k → OnePoint K}

theorem phaseEqMul {v : Fin k} {s : OnePoint K} (h : D.natDegreeNeEval v (homogeneousCoords s) = 0) : ∃ c : K, D.g v 0 = c • toZeroMatrix s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [Data.natDegreeNeEval, homogeneousCoords, toZeroMatrix] using h
    · simp [toZeroMatrix]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [toZeroMatrix]
    · simpa [Data.natDegreeNeEval, homogeneousCoords, toZeroMatrix, eq_neg_iff_add_eq_zero, add_comm] using h

theorem injectiveInProof_27 (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := phaseEqMul D (hg v)
  obtain ⟨c', hc'⟩ := phaseEqMul D (hg w)
  refine D.pairwise_point_ne ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem finCasesEq_2 (s : OnePoint K) (a : Fin 2) : toZeroMatrix (Λ.up 1 s) 0 a = Λ.φ (toZeroMatrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [toZeroMatrix, Frobenius.up]

def dataImage (inj : Function.Injective nd) (f : ℕ) : Data M k :=
  dataInProof ((injectiveInProof_24 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)

include hg in
theorem dataImageIdentity_3 (f : ℕ) (s : OnePoint K) :
    (dataImage D Λ inj f).saturatedFiltration.fiber (homogeneousCoords (Λ.down f s)) = Λ.Q f • D.saturatedFiltration.fiber (homogeneousCoords s) := by
  induction f with
  | zero =>
    have := natAbsIdentity_4 (dataImage D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [dataImage, dataInProof] using phaseEqMul D (hg v))
      (fun v => by simp [dataImage, dataInProof, oneIdentity_54]) (fun w hw => absurd ⟨w, rfl⟩ hw) (homogeneousCoords s) 1 one_ne_zero
    simpa [oneIdentity_54] using this.symm
  | succ f ih =>
    rw [submodulePowIdentityGe Λ (dataImage D Λ inj f) (dataImage D Λ inj (f + 1))
      (fun v a => (congrArg (toZeroMatrix · 0 a) (Λ.addIdentity_84 f (nd v)).symm).trans (finCasesEq_2 Λ _ a))
      (fun v => (congrArg (· • D.z v) (addEqMul_6 Λ f)).trans (mul_smul _ _ _)) _ (valueNeZero_4 _),
      ← Λ.supportMonomialEq_2, Λ.addIdentity_84, ih, addEqMul_6, mul_smul]

include hg in
theorem dataImageIdentity (f : ℕ) : (dataImage D Λ inj f).saturatedFiltration.submonoidEnd_3 Λ f = Λ.Q f • D.saturatedFiltration.submonoidEnd_3 Λ 0 :=
  submonoidEnd.submonoidEndStepEq _ _ fun s => by
    rw [SaturatedFiltration.matrixTendstoNhdsUniqueEq, dataImageIdentity_3 D Λ inj hg, submonoidEnd.matrixMatrixIdentityEq, SaturatedFiltration.matrixTendstoNhdsUniqueEq, Λ.sIdentity_9]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : OnePointInjInjectiveData N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem dataImageIdentity_2 (f : ℕ) (c : SaturatedFiltration M) : submonoidEnd_5 Λ N z f c = (dataImage D Λ hN.inj f).TotalDegreeTopCondition c / Λ.Q f := by
  rw [submonoidEnd_5, hN.supportEqHeight, Data.TotalDegreeTopCondition, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [SaturatedFiltration.constSubmonoidEndEq, ← hz, ← c.natAbsInlBoundEq ((dataImage D Λ hN.inj f).det v) ((dataImage D Λ hN.inj f).int v)]
  rfl

include hg

theorem matrixBound_183 (f : ℕ) (c : SaturatedFiltration M) : submonoidEnd_5 Λ N z f c ≤ conePairing (c.submonoidEnd_3 Λ f) (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  rw [dataImageIdentity_2 D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.starPos f)), ← matrixIdentity_2,
    ← dataImageIdentity D Λ hN.inj hg, SaturatedFiltration.matrixIdentity_123]
  exact Data.finrankPos _ c

theorem matrixBound_85 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) : submonoidEnd.TotalDegreeTopCondition N z ξ ≤ conePairing ξ (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  obtain ⟨f, c, low, lim, hlowImpl, le⟩ := tendstoBound_9 N z h
  exact le_of_tendsto_of_tendsto' hlowImpl ((continuousGtMatrix.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (matrixBound_183 D Λ hg hN hz _ _)

theorem powBoundInProof_308 : radius (D.saturatedFiltration.submonoidEnd_3 Λ 0) ^ 2 ≤ submonoidEnd.TotalDegreeTopCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have e : D.saturatedFiltration.submonoidEnd_3 Λ 0 = (dataImage D Λ hN.inj 0).saturatedFiltration.submonoidEnd_3 Λ 0 := by
    rw [dataImageIdentity D Λ hN.inj hg, oneIdentity_54, one_smul]
  rw [e, ← matrixEqPow, SaturatedFiltration.matrixIdentity_123, ← Data.onePointInftyEq]
  simpa [dataImageIdentity_2 D Λ hN hz, oneIdentity_54] using subLeSubLeftLe (Λ := Λ) N z 0 (dataImage D Λ hN.inj 0).saturatedFiltration

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework

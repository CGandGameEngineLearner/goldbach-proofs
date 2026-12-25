import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.GaussianReal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.LatticeSystem

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
open ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace DegSubSummableDegData
open ArithmeticProofFramework.ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ}
theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.finInlBound {C : ℝ} (hC : (3 + 4 *
    √gaussianRealInProof) * Real.pi ≤ C) :
    d.InlBoundCondition C := by
  intro x δ θ hδ a hx
  have fin : A.IsFiniteStepGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2Filtration.rangeInlBound _ θ hδ a, fun b => ?_⟩
    rw [L2Filtration.stepIdentity]
    split_ifs
    exacts [subInProof_24, submoduleSystemGen ⟨x, _, hx, rfl⟩, subInProof_21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gaussianRealInProof) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2Filtration.stepIdentity]
    split_ifs
    · rw [d.degEqZero_2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGaussianGeometry.stepEqNorm hx]
      refine binEntropyLeGaussianReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrableGtDeg fin).neg
      ((integrableGtPow hs).const_mul _) bound
  rw [integral_const_mul, integralEqMul hs] at le
  rw [D, ← integral_neg, (A.toGaussianGeometry.normIdentity hx).2]
  exact le.trans (by nlinarith)
theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_3 {C : ℝ} (hC : 96 ≤
    C) : d.LogPrimesLogCondition C := by
  intro y z δ R hδ hR xEqZero subringInProof_8 hy hz
  have h := d.stepBoundInProof_10 hδ hR xEqZero subringInProof_8 hy hz d.deg d.degEqZero d.degEqZero_2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBoundInProof hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith

end DegSubSummableDegData
namespace DegSubSummableDegData
open ArithmeticProofFramework.ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.logBound_58 {C : ℝ} (hC : 90 ≤
    C) : d.LogCondition_6 C := by
  intro k E ν e he
  linarith [RedDisjointEmptyLeftTheory.logBound_59 E d ν he, logBound_121 hC E.H e]

private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedDisjointEmptyLeftTheory.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finInProof E.toData E.fin e), logBound_121 hC E.H E.sumR]

theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.eNNRealToRealNonneg {C : ℝ} (hC : 90 ≤
    C) : d.LogDegCondition C := by
  intro k E e he hR
  refine ⟨?_, fun P => A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e),
      fun _ => ENNReal.toReal_nonneg,
    (logBound_49 d) hC E hR he, fun P E' h => RedDisjointEmptyLeftTheory.subBound_10 E d h e⟩
  have law := RedDisjointEmptyLeftTheory.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121 hC E.H E.sumR]

theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.hpSumLeSum {C : ℝ} (hC : 90 ≤ C) :
    d.EvalPrimesCondition C := by
  intro k E
  refine ⟨RedDisjointEmptyLeftTheory.evalInProof_2 E, RedDisjointEmptyLeftTheory.evalNonnegInProof E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedDisjointEmptyLeftTheory.powEqEval E h hp hp',
        fun p hp => RedDisjointEmptyLeftTheory.distIdentity_31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedDisjointEmptyLeftTheory.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
      (logBound_49 d) hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end DegSubSummableDegData
end ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.EHp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {k : ℕ}
theorem finInProof (E : BinaryForms.Data A.M k) (h : ∀ v, A.IsFiniteStepGenerated (E.z v)) (e : ℕ) : A.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (h v).2) e e).2
theorem massInProof (E : BinaryForms.Data A.M k) (h : ∀ v, A.IsFiniteStepGenerated (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.IsFiniteStepGenerated ((E.h A.mass).fiber p) := by
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.stepIdentity_4, E.isSaturatedIdentity _ hp]
  exact subInProof_16 _ (E.submoduleSystem_2 (fun v => (h v).2) _ _).1
theorem imageSubset (E : BinaryForms.Data A.M k) (h : ∀ v, A.IsFiniteStepGenerated (E.z v)) (p : ℚ × ℚ) : A.IsFiniteStepGenerated (E.ringHomBound p) := by
  by_cases hp : E.subalgebraMvPolynomial p
  · exact E.stepIdentityUnusedVariablesEq hp ▸ massInProof E h hp.1
  · rw [BinaryForms.Data.ringHomBound, dite_eq_right hp]
    exact IsFiniteStepGenerated.aevalIff
theorem SupportMonomialDataMatrixDegData.existsResInt (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0) :
    ∃ E', E.ResCondition P E' := by
  refine ⟨⟨fun v => intMatrixCast _ (E.existsIsUnitFactorial v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.reduceFiltration P (E.z v), E.R,
    fun v => supportMonomialRes P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P)]
    push_cast
    exact sub_eq_zero.2 e
theorem resBound (E : SupportMonomialDataMatrixDegData A k) (P : Nat.Primes) (E' : BinaryForms.Data (A.res P).M k) (h : E.ResCondition P E') (e : ℕ) :
    A.red P (E.sections e) ≤ E'.sections e := RedDisjointEmptyLeftTheory.resBound E h e
end ArithmeticGaussianGeometry

namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (C : ℝ)

def LogCondition_6 : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (ν : CharZeroInjectiveCondition A) (e : ℕ), 2 * E.sumR ≤ e →
  ∑ v, -d.suppLog ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degSupp ν (E.sections e)
def LogDegCondition : Prop := ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (e : ℕ), e ≤ 2 * E.sumR + 1 → 1 ≤ E.sumR →
  ∑ v, -d.D (E.z v) - C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ d.deg (E.sections e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) ∧
    ∀ P (E' : BinaryForms.Data (A.res P).M k), E.ResCondition P E' → FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) ≤ δ P

private theorem logBound_121 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem atTopLogCondition : ∀ᶠ C in atTop, d.LogCondition_6 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [RedDisjointEmptyLeftTheory.logBound_59 E d ν he, logBound_121 hC E.H e]

private theorem logBound_49 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (hR : 1 ≤ E.sumR) {e : ℕ}
    (he : e ≤ 2 * E.sumR + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
  have law := RedDisjointEmptyLeftTheory.logLeDeg E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (finInProof E.toData E.fin e), logBound_121 hC E.H E.sumR]

theorem atTopInProof_5 : ∀ᶠ C in atTop, d.LogDegCondition C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.localImageDefect P (RedDisjointEmptyLeftTheory.generalTypeAdjoin E e) (RedDisjointEmptyLeftTheory.numMemSpan E e), fun _ => ENNReal.toReal_nonneg,
    d.logBound_49 hC E hR he, fun P E' h => RedDisjointEmptyLeftTheory.subBound_10 E d h e⟩
  have law := RedDisjointEmptyLeftTheory.logLeDeg E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [logBound_121 hC E.H E.sumR]

theorem atTopInProof_10 : ∀ᶠ C in atTop, d.EvalPrimesCondition C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨RedDisjointEmptyLeftTheory.evalInProof_2 E, RedDisjointEmptyLeftTheory.evalNonnegInProof E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => RedDisjointEmptyLeftTheory.powEqEval E h hp hp', fun p hp => RedDisjointEmptyLeftTheory.distIdentity_31 E h hp⟩⟩
  have powNeZero := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (RedDisjointEmptyLeftTheory.evalLeRange E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at powNeZero
  rw [Finset.sum_comm] at powNeZero
  refine powNeZero.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.logBound_49 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end ArakelovDegree
end ArithmeticProofFramework

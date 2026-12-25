import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Range
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.GeneralTypeAdjoin

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ}

private theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), d.deg (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range, Finset.mem_Ioc] at he ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro e _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro e _
    push_cast
    rfl

private theorem logLeDeg_2 (E : SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (s : Finset Nat.Primes)
    (e : ℕ) :
    ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      d.deg (E.sections e) - d.deg (E.sections (e + 1)) + d.deg ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEntropy (2 * e + 2) := by
  have word := finInProof E.toData E.fin
  have part : ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
      A.globalImageDefect (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) := by
    simp only [mul_comm _ (Real.log _)]
    exact (summableGtLog (d.summable _ _ (word (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have im : rationalImage (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) =
      (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e) := by
    simpa [hq] using IsCoprimePadicValIntTheory.evalDistinctEqStep (p := (0, 1)) E (by rw [hq]; exact h₀) e
  have ev := PadicValIntPureTheory.integralIdentityLeAdd d (word (e + 1))
  have mul := PadicValIntPureTheory.degBoundInProof_5 d (word e)
  have h₁ : lamBinEntropy (e + 1 + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  have h₂ : lamBinEntropy (2 * e + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  rw [ArakelovDegree.integralMapDegreeDefect, PadicValIntPureTheory.addEqEvalDistinct_2 E h₀, im] at ev
  linarith

theorem rangeBound_34 (E : SupportMonomialDataMatrixDegData A k) (h₀ : E.subalgebraMvPolynomial (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, PadicValIntPureTheory.rangeInProof_2 E ℓ * Real.log ℓ ≤ logInProof_69 d E := by
  have word := finInProof E.toData E.fin
  have hq : atTopElim (0, 1) = ((0 : ℚ), (1 : ℚ)) := by simp [atTopElim]
  have lab : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) E.sumR := by
    simpa [hq] using IsCoprimePadicValIntTheory.onePointInfty (p := (0, 1)) E (by rw [hq]; exact h₀)
  have hD := d.iocIdentity_2 (CharZeroInjectiveCondition.triv A) (imageSubset E.toData E.fin (0, 1)) lab
  simp only [d.trivIdentity, d.trivEqDeg] at hD
  have lhs : ∑ ℓ ∈ s, PadicValIntPureTheory.rangeInProof_2 E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ := by
    simp only [PadicValIntPureTheory.rangeInProof_2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.valueNonneg_4 (E.fin v)
  rw [logInProof_69, lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : d.D (E.ringHomBound (0, 1)) = 0 := by simp [hD, hR]
    simp only [hSLeUniv, hR, mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  have one : ∀ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) * Real.log ℓ ≤
        (d.deg (E.sections e) - d.deg (E.sections (e + 1))) +
          d.deg ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) + 4 * lamBinEntropy (4 * E.sumR) := fun e he => by
    have step := logLeDeg_2 d E h₀ s e
    have matrixEqFinitePlace : lamBinEntropy (2 * e + 2) ≤ lamBinEntropy (4 * E.sumR) := monotoneInProof_4 (by have := Finset.mem_range.1 he; omega)
    linarith
  have steps : ∑ e ∈ Finset.range (2 * E.sumR), d.deg ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) =
      -d.D (E.ringHomBound (0, 1)) := by
    rw [rangeEqIoc, hD, neg_neg]
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub', steps,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  push_cast at sum
  have gam := RedDisjointEmptyLeftTheory.logLeDeg E d hR (e := 2 * E.sumR) (by omega) ∅
  simp only [Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at gam
  have top := d.nonpos _ (word 0)
  have powLeAdd := PadicValIntPureTheory.logBound_9 hR (PadicValIntPureTheory.oneBound_4 E hR)
  linarith

end ExplicitBounds.PrimesStepTheory

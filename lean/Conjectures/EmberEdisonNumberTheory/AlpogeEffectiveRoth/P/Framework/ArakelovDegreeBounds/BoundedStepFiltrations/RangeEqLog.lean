module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.PadicValIntLog
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ToTowerConstantsImpl

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace IsCoprimePadicValIntTheory
open ArithmeticGaussianGeometry BinaryForms
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ} (ν : CharZeroInjectiveCondition A) {𝔓 : Fin k → Finset Nat.Primes}

theorem coeffLeCard (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (j : ℕ) :
    d.degSupp ν (E.sections (j + 1)) - d.degSupp ν (E.sections j) + FiniteMassSubmoduleSystem.rank (E.sections j) * ht p - 2 * lamBinEntropy (2 * j + 1) +
      (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
        FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) -
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.grpOverPrimes ℓ ((E.ringHomBound (atTopElim p)).step (E.sumR - j))
        ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) -
      d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤ d.degSupp ν ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) := by
  classical
  have integralIdentity := d.evalDistinctLeIntegralIdentity ν (monomialRow p (j + 1)) (finInProof _ E.fin (j + 1)) (Finset.univ.biUnion 𝔓)
    ((Finset.disjoint_biUnion_left _ _ _).2 fun v _ => hν v)
  have div := degSuppBound d ν hc (finInProof _ E.fin j)
  have tau := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔓 v) =>
    mul_le_mul_of_nonneg_left (padicValIntBound_4 ℓ E d hp v (j + 1)) (Real.log_natCast_nonneg ℓ)
  rw [Finset.sum_biUnion fun v _ w _ h => hd h, addEqEvalDistinct E hp, evalDistinctEqStep E hp] at integralIdentity
  simp only [evalDistinctEqStep E hp, mul_sub (Real.log _), Finset.sum_sub_distrib] at tau
  have main : (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ) *
      FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ *
        ((E.R v - (E.z v).firstMoment) * padicValInt ℓ (E.u v p) * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j))) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => by ring
  linarith

theorem infinitePlaceLeLogHeight (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) (hd : Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w))
    (hν : ∀ v, Disjoint (𝔓 v) ν.supp) (V : ℕ → ℝ)
    (hV : ∀ j < 2 * E.sumR, d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) + V j + 3 * lamBinEntropy (4 * E.sumR + 1)) :
    d.degSupp ν (E.sections (2 * E.sumR)) + ht p * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ -
      200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
    ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) + ∑ j ∈ Finset.range (2 * E.sumR), V j -
      d.suppLog ν (E.ringHomBound (atTopElim p)) := by
  have int := onePointInfty E hp
  set y := E.ringHomBound (atTopElim p)
  set L := ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (E.u v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.grpOverPrimes ℓ (y.step (E.sumR - j))
    ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.sumR), ((d.degSupp ν (E.sections (j + 1)) - d.degSupp ν (E.sections j)) +
      ht p * (FiniteMassSubmoduleSystem.rank (E.sections j) - j * FiniteMassSubmoduleSystem.rank (y.step (E.sumR - j))) + FiniteMassSubmoduleSystem.rank (y.step (E.sumR - j)) * L -
      5 * lamBinEntropy (4 * E.sumR + 1)) ≤ ∑ j ∈ Finset.range (2 * E.sumR), (b j + V j + d.degSupp ν (y.step (E.sumR - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [coeffLeCard d E ν hc hp hd hν j, hV j hj, monotoneInProof_4 (show 2 * j + 1 ≤ 4 * E.sumR + 1 by omega)]
  have expIdentityMemSubalgebra : ∑ j ∈ Finset.range (2 * E.sumR), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) y (E.z v) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [logPadicValInt, iocIdentity_3 ℓ int _ ((A.pl ℓ).integralIdentityIdentity _ 0).2.1, ← Finset.mul_sum,
      iocEqRange_2 _ fun a => A.grpOverPrimes ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.sumR), d.degSupp ν (y.step (E.sumR - j)) = -d.suppLog ν y := by
    rw [d.iocIdentity_2 ν (imageSubset _ E.fin _) int, neg_neg, iocEqRange_2 _ fun a => d.degSupp ν (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * lamBinEntropy _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => d.degSupp ν (E.sections j), SubmoduleSystem.Sub.sIdentity_2 (E.sections 0) ⊥, d.subEqZero_9,
    rangeEqPow E hp, rangeEqAdd int, expIdentityMemSubalgebra, height, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at steps
  linarith [logBound_9 E.sumR]

theorem integralIdentityLeStep (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) {j : ℕ} (hj : j < 2 * E.sumR) :
    d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤
      j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) + 0 + 3 * lamBinEntropy (4 * E.sumR + 1) := by
  have integralIdentity := integralIdentityLeEvalDistinct_2 d hc (finInProof _ E.fin (j + 1))
  rw [evalDistinctEqStep E hp] at integralIdentity
  linarith [monotoneInProof_4 (show j + 2 ≤ 4 * E.sumR + 1 by omega), valueNonneg_22 (4 * E.sumR + 1)]

theorem integralIdentityLeStep_2 (hp : E.subalgebraMvPolynomial (atTopElim p)) {v : Fin k} (hvImpl : E.existsIsUnitFactorial v = 1) (h : p.1.natAbs < p.2.natAbs) {j : ℕ}
    (hj : j < 2 * E.sumR) :
    d.integralMapDegreeDefect (E.sections (j + 1)) (monomialRow p (j + 1)) ≤ j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) +
      (d.supportGtLog (subInProof_37 (E.z v) (E.R v)) (matrixInProof_110 (p.2 / p.1) (E.R v)) ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) -
        FiniteMassSubmoduleSystem.rank ((E.ringHomBound (atTopElim p)).step (E.sumR - j)) * (E.R v * Real.log |((p.2 / p.1 : ℚ) : ℝ)|)) +
      3 * lamBinEntropy (4 * E.sumR + 1) := by
  have h₀ : p.1 ≠ 0 := by simpa [SupportMonomialDataMatrixDegData.u, hvImpl] using valueNeZero_23 E hp v
  have range : E.R v ≤ E.sumR := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have integralIdentity := integralIdentityLeLog d h₀ h (E.fin v) (E.int v) (finInProof _ E.fin (j + 1)) (stepBoundInProof_13 E hvImpl _)
  rw [evalDistinctEqStep E hp] at integralIdentity
  linarith [monotoneInProof_4 (show 2 * E.R v + 1 + (j + 1) ≤ 4 * E.sumR + 1 by omega)]

theorem rangeEqLog {y : A.M.F} {R' : ℕ} (hy : IsIntegerStepWithin y R') (z : A.M.F) (R : ℕ) (x : ℚ) :
    ∑ j ∈ Finset.range (2 * R'), (d.supportGtLog (subInProof_37 z R) (matrixInProof_110 x R) (y.step (R' - j)) -
      FiniteMassSubmoduleSystem.rank (y.step (R' - j)) * (R * Real.log |(x : ℝ)|)) =
    d.logBound_16 y z R' R x - (R' + y.firstMoment) * ((R - z.firstMoment) * Real.log |(x : ℝ)|) := by
  rw [ArakelovDegree.logBound_16, iocEqRange_2 _ fun a => d.supportGtLog (subInProof_37 z R) (matrixInProof_110 x R) (y.step a) -
    FiniteMassSubmoduleSystem.rank (y.step a) * (z.firstMoment * Real.log |(x : ℝ)|)]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, rangeEqAdd hy]
  ring

end IsCoprimePadicValIntTheory
end ArithmeticProofFramework

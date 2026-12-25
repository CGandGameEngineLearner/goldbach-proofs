import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RangeEqLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MDvdMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.HpSumLeSum2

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
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (C : ℝ)
private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.mulLeMulOfNonnegRightMulNonneg {C : ℝ} (hC : 200 ≤
    C) : d.PrimesIsCoprimeCondition C := by
  intro k E p ν 𝔓 hc hp hd hν
  have powLeAdd := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.sumR : ℝ))
      (logNonneg_20 E.sumR))
  refine ⟨?_, fun v hvImpl h => ?_⟩
  · have sum := IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight d E ν hc hp hd hν
      (fun _ => 0) fun _ => IsCoprimePadicValIntTheory.integralIdentityLeStep d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [padicValIntLog]
    linarith
  · have sum := IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight d E ν hc hp hd hν _ fun _ => IsCoprimePadicValIntTheory.integralIdentityLeStep_2 d E hp hvImpl h
    rw [IsCoprimePadicValIntTheory.rangeEqLog d (IsCoprimePadicValIntTheory.onePointInfty E hp)] at sum
    simp only [padicValIntLog]
    linarith

section CoprimeCardCondition
variable {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

private theorem natCastNatAbsCastLeLe (v : Fin k) (i j : Fin 2) : |E.existsIsUnitFactorial v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v q.1 q.2).natAbs)
      (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem oneBound_4 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.existsIsUnitFactorial v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((natCastNatAbsCastLeLe E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  refine E.sumR.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast oneBound_4 E v⟩

private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H)
    (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast IsCoprimePadicValIntTheory.oneLeMax_2 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast oneBound_4 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    addLeMax_6 (natCastNatAbsCastLeLe E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (natCastNatAbsCastLeLe E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (IsCoprimePadicValIntTheory.valueNeZero_23 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using
          (Int.cast_le (R := ℝ)).2 le)

private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D
        := fun v w h => by
  have ne : E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0 ≠ 0 := fun e => E.pairwise_point_ne h <| by
    simp only [E.cast, intMatrixCast, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := addLeMax_6 (natCastNatAbsCastLeLe E v 0 0) (natCastNatAbsCastLeLe E w 0 1) (natCastNatAbsCastLeLe E v 0 1)
      ((abs_neg _).trans_le (natCastNatAbsCastLeLe E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => IsCoprimePadicValIntTheory.mDvdMul hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem primesLePadicValInt (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicValIntLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) y z ≤
        A.mvPolynomialInProof_4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimePadicValIntTheory.primesLePadicValInt (IsCoprimePadicValIntTheory.valueNeZero_23 E hp)
    (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← IsCoprimePadicValIntTheory.logIdentity_5 all, Finset.sum_union disjointSpan, padicValIntLog]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans
      (IsCoprimePadicValIntTheory.padicValIntLog_2 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [mvPolynomialEqSum_2 (IsCoprimePadicValIntTheory.valueNeZero_23 E hp v) y z _ all, Finset.sum_union disjointSpan]
    linarith [mul_le_mul_of_nonneg_right lamBinEntropy_2 (mul_nonneg (valueNonneg z.shiftByNegFirstMoment) (valueNonneg y.shiftByNegFirstMoment))]

variable {d C} in
private theorem LogCondition_6.logLeMul_6 (h : d.LogCondition_6 C) (ν : CharZeroInjectiveCondition A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log
        (2 * E.H) + E.sumR ^ 2 * Real.log (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem sumBound_21 (hp : E.subalgebraMvPolynomial (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t *
        (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinaryForms.Data.sumR, hR]
  have inner : t * (E.sumR - (E.ringHomBound (atTopElim p)).firstMoment) - 2 * R * ∑ v, δ v ≤ ∑ v,
      (E.R v - (E.z v).firstMoment) * ln v := by
    rw [IsCoprimePadicValIntTheory.sumIdentity_3 E hp, BinaryForms.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (IsCoprimePadicValIntTheory.rBound_5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (IsCoprimePadicValIntTheory.rBound_5 (IsCoprimePadicValIntTheory.onePointInfty E hp))
  have dualNumber_2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2Filtration.powIdentity_3 (show totalRank (A.M.Sub Unit) = 1 from A.mass)]
  rw [dEqAdd] at dualNumber_2 range ⊢
  linarith
end CoprimeCardCondition

theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.lowGam {C₁ C₂ C : ℝ} (gam :
    d.LogCondition_6 C₁)
    (h₁ : 0 ≤ C₁) (star : d.PrimesIsCoprimeCondition C₂) (h₂ : 0 ≤ C₂) (hC : 8 * C₁ + C₂ ≤ C) :
    d.IsCoprimeLogCondition C := by
  intro k E p hc hp
  have low := (LogCondition_6.logLeMul_6 (h := gam)) E (CharZeroInjectiveCondition.triv A)
  have main := (star E p (CharZeroInjectiveCondition.triv A) (fun _ => ∅) hc hp
      (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs))
      (sq_nonneg (radius (E.ringHomBound (atTopElim p))))
  simp only [padicValIntLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, trivIdentity] at low main
  rw [← ht] at height
  rcases eqZeroOrPosImpRightLe E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have hLogEqLogLeLog_11 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log
      (by positivity) (by nlinarith)
  have hLogEqLogLeLog_6 : Real.log (2 * E.sumR) ≤ Real.log (2 * E.H * E.sumR) := Real.log_le_log
      (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.sumR : ℝ)
  linarith [mul_le_mul_of_nonneg_left hLogEqLogLeLog_11 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left hLogEqLogLeLog_6
      (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left hLogEqLogLeLog_6 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((logNonneg_20 E.sumR).trans hLogEqLogLeLog_6))]



theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.arithmeticLowGam {C : ℝ} (hC : 8 * 90 +
    200 ≤ C) :
    d.IsCoprimeLogCondition C :=
  ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.lowGam d (gam :=
      ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.logBound_58 d
      (le_refl (90 :
          ℝ))) (h₁ := by norm_num) (star :=
              ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.mulLeMulOfNonnegRightMulNonneg d
                                      (le_refl (200 : ℝ))) (h₂ := by norm_num) hC

private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 *
          (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ logInProof_7 C k R H := by
  have expIdentity : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (logNonneg_20 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (logNonneg_20 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [logInProof_7, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right expIdentity (mul_nonneg h₁ X)]

theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.dataShare {C₁ C₂ C : ℝ} (gam :
    d.LogCondition_6 C₁)
    (h₁ : 0 ≤ C₁) (star : d.PrimesIsCoprimeCondition C₂) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) :
    d.IsCoprimeSuppCondition C := by
  intro k E R p ν hR hc hp hν
  have dEqAdd : E.sumR = k * R := by simp [BinaryForms.Data.sumR, hR]
  obtain ⟨𝔓, hd, share⟩ := primesLePadicValInt E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ hDecIdentity => hν ℓ hDecIdentity v ((share v).1 ℓ hℓ)
  have low := (LogCondition_6.logLeMul_6 (h := gam)) E ν
  have err := dEqAdd ▸ logBound_110 h₁ h₂ hC k R E.H
  have hLogEqLogLeLog_11 := logNonneg_20 E.H
  have dualInProof_3 : ∀ v, radius (E.z v).shiftByNegFirstMoment * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (IsCoprimePadicValIntTheory.rBound_2 (E.int v))
        (IsCoprimePadicValIntTheory.rBound_2 (IsCoprimePadicValIntTheory.onePointInfty E hp)) (valueNonneg _) (by positivity)
    rw [hR, dEqAdd, Nat.cast_mul] at this
    linarith
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (dualInProof_3 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln hMaxIdentity_3 : Fin k → ℝ, (∀ v, 0 ≤ hMaxIdentity_3 v) →
      (∀ v, ht p - hMaxIdentity_3 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, hMaxIdentity_3 v - 8 *
          (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) + (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) *
          (∑ v, (E.R v - (E.z v).firstMoment) * padicValIntLog (𝔓 v) (E.u v p) + ∑ v,
              (E.R v - (E.z v).firstMoment) * ln v) := by
    intro ln hMaxIdentity_3 pos h
    have := sumBound_21 E hp hR (ht p) (ln := fun v => padicValIntLog (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => hMaxIdentity_3 v + k * (2 * Real.log (2 * E.H)))
          (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have hMaxIdentity_3 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0
      := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ hvImpl h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) hMaxIdentity_3
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have mvPolynomialInProof_4 := (le_abs_self _).trans (mvPolynomialLog (IsCoprimePadicValIntTheory.valueNeZero_23 E hp v)
      (E.ringHomBound (atTopElim p)) (E.z v))
    have err := logBound_110 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have expIdentity : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) hLogEqLogLeLog_11
    linarith [mul_le_mul_of_nonneg_right (logBound_80 E hc hp v)
        (mul_nonneg (valueNonneg (E.z v).shiftByNegFirstMoment) (valueNonneg (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment)),
      mul_le_mul_of_nonneg_left (dualInProof_3 v) hLogEqLogLeLog_11, mul_le_mul_of_nonneg_right expIdentity X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [SupportMonomialDataMatrixDegData.u, hvImpl]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ IsCoprimePadicValIntTheory.valueNeZero_23 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, IsCoprimePadicValIntTheory.logIdentity_15 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0)
          (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using hMaxIdentity_3 v
    have main := inf v₀ hvImpl h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_filter] at this
    rw [show d.logBound_16 (E.ringHomBound (atTopElim p)) (E.z v₀) (k * R) R = d.logBound_16 _ _ E.sumR (E.R v₀) by rw [dEqAdd, hR]]
    linarith


theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.arithmeticDataShare {C : ℝ} (hC : 4 * 90 +
    200 + 10 ≤ C) :
    d.IsCoprimeSuppCondition C :=
  ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.dataShare d (gam :=
      ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.logBound_58 d
      (le_refl (90 :
          ℝ))) (h₁ := by norm_num) (star :=
              ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.mulLeMulOfNonnegRightMulNonneg d
                                      (le_refl (200 : ℝ))) (h₂ := by norm_num) hC

end DegSubSummableDegData
end ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.PsiLeSupp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.HpSumLeSum2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.LatticeSystem

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds
open ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace CastRingHomSeparableCondition
open ArithmeticProofFramework.CastRingHomSeparableCondition
private theorem powBoundInProof_274 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (hLamBound_3 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
             (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have hValuePos_27 : 0 < β := one_pos.trans_le hβ
  have hValueNonneg_39 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have mvPolynomialInProof_4 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analyticAtEqEval : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem logBound_98 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem inlInrCastPos {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F}
    {R N : ℕ} (hN : 0 < N)
    (h : BinaryForms.IsIntegerStepWithin y R) : StepLogCondition y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (supportMonomialIff.2 h).2⟩
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have statement_eq_proof_type : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ inlInr_2, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ inlInr_2]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, statement_eq_proof_type]

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (ν : A.CharZeroInjectiveCondition) {B : ℕ} (c : Nat.Primes → Fin B)
    {a : ℝ} {y : A.M.F}

private theorem logBound_112 [NeZero B] {I : Fin B → Finset MixedAlphabetIndex}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.LogPrimesLogCondition C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3)
        (hBBound_13 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y R) :
    -d.suppLog ν y ≤ 3 * β * a * radius y.shiftByNegFirstMoment + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have B1Impl : (1 : ℝ) ≤ B := hβ.trans hBBound_13
  have hLogBoundIdentity := logBound_98 hR B1Impl ha
  have mulMemOfReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have hPowEqLeCeil_4 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have y0Impl := valueNonneg y.shiftByNegFirstMoment
  set ϱ := radius y.shiftByNegFirstMoment + a⁻¹ with hLamBound_3
  have hMulEqFieldSimp_5 : a * ϱ = a * radius y.shiftByNegFirstMoment + 1 := by rw [hLamBound_3]; field_simp
  have hSizeLe : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have hValueNonneg_39 : 0 < Λ := by positivity
  have hMulEqBy_6 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ hSizeLe]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [hMulEqFieldSimp_5]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := ptsLeEval d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) hValueNonneg_39 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ submoduleMatrix).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left hLogBoundIdentity (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left hMulEqBy_6 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mulMemOfReal (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨xEqZero, by rw [range]; exact inlInrCastPos hN hy⟩
  have total := powBoundInProof_274 hβ hB (by positivity) hSizeLe (by positivity) hΛ ht
  have penalty : Λ / 2 * radius y.shiftByNegFirstMoment ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have sumMemSubmodule_2 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * radius y.shiftByNegFirstMoment + 1) := by rw [hMulEqFieldSimp_5]
  linarith

private theorem mulBoundInProof_70 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y R) : -d.suppLog ν y ≤ B * R := by
  have a0 : 0 ≤ a := (sizeNonneg ν c 0).trans (size_le 0)
  have le := suppLogLeMul d ν c size_le .univ xEqZero
  have range := rBound_7 (matrixIdentity_7 A) R.cast_nonneg (supportMonomialIff.2 hy)
  rw [univEqFinrankIdentity] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset MixedAlphabetIndex}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.LogPrimesLogCondition C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (xEqZero : A.IsFiniteStepGenerated y)
    (hy : BinaryForms.IsIntegerStepWithin y R) : -d.suppLog ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * radius y.shiftByNegFirstMoment + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (sizeNonneg ν c 0).trans (size_le 0)
  have B1Impl : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow B1Impl (by norm_num)
  have hBBound_13 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1Impl (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have hPowEqBy_3 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le B1Impl (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mulMemOfReal : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have y0Impl := valueNonneg y.shiftByNegFirstMoment
  have C2Impl : 2 ≤ C := by linarith
  rw [two] at hPowEqBy_3 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.suppLog ν y ≤ B * R := mulBoundInProof_70 d ν c size_le small xEqZero hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (logBound_112 d ν c hI fixed size_le hC₀ C0 hβ four hBBound_13 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) xEqZero hy).trans ?_
    gcongr
    norm_num
end CastRingHomSeparableCondition

namespace DegSubSummableDegData
open ArithmeticProofFramework.ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.fixedSizeLe {C₀ C : ℝ} (box : d.LogPrimesLogCondition
    C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.SubgroupEquivPrimesCondition C := by
  intro B I g ν c a hI fixed size_le y R xEqZero hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← CastRingHomSeparableCondition.suppLogIdentity d ν g⁻¹ xEqZero, ← CastRingHomSeparableCondition.isometryDistEqEq_3 g⁻¹ y]
  refine CastRingHomSeparableCondition.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (CastRingHomSeparableCondition.sizeIdentity_4 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (xEqZero.valuationStrictBound g⁻¹) (supportMonomialIff.1 (CastRingHomSeparableCondition.actApp_2 g⁻¹ (supportMonomialIff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.arithmeticBox {C : ℝ} (hC : 18 * 96 + 33
    ≤ C) :
    d.SubgroupEquivPrimesCondition C :=
  ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.fixedSizeLe d (box :=
      ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds.degLog_3 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end DegSubSummableDegData
end ExplicitBounds.EffectiveInequalities.FiltrationHeightBounds

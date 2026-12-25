import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardRootAckLamSizesData

open scoped NNReal
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

private lemma binEntropyLeLog_3 {q : ℝ} (hq1Impl : q < 1) :
    Real.binEntropy q ≤ q * (Real.log q⁻¹ + 1) := by
  have hResDistinct : 0 < 1 - q := sub_pos.2 hq1Impl
  have h : (1 - q) * Real.log (1 - q)⁻¹ ≤ q :=
    calc (1 - q) * Real.log (1 - q)⁻¹ ≤ (1 - q) * ((1 - q)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hResDistinct)) hResDistinct.le
      _ = q := by rw [mul_sub, mul_inv_cancel₀ hResDistinct.ne']; ring
  rw [Real.binEntropy]
  linarith

def RootAckLamCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n)
  (b C : ℕ) (J t : ℝ), CardRootAckLamSizesData S b J t → LogBoundLogScaleData n b C S.rootAck J t →
  S.rootAck_2 ≤ 5 * J ^ 5 ∧ S.dimCondition_2 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.lamBinEntropy_3 p ≤ S.lam / t ^ 6

theorem castNonneg_3 : RootAckLamCondition := by
  intro A d n S b C J t hS hL
  have hJImpl : (20 : ℝ) ≤ J := hL.hJBound
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have ht : (20 : ℝ) ≤ t := by linarith [hL.hPowBound_14.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hPowEqBy_529 : t ^ 500 ≤ J := by
    have hb := hL.hBBound_2
    exact (pow_le_pow_right₀ ht1Impl (by omega)).trans hL.hPowLeJ_3
  have ht2Impl : t ^ 2 ≤ J := (pow_le_pow_right₀ ht1Impl (by norm_num)).trans hPowEqBy_529
  set w : ℝ := J ^ (1 / 24 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
  have hwJ : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl]; norm_num
  have hAlgOfSizeIdentity_5 : J ^ (1 / 4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl]; norm_num
  have hMaxEqBy_18 : J ^ (-7 / 8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl, ← Real.rpow_neg hJ0Impl]; norm_num
  have hPowEqLeSelfPow_3 : J ^ (-1 / 3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl, ← Real.rpow_neg hJ0Impl]; norm_num
  have hR : (S.dimCondition : ℝ) ≤ w ^ 6 := by
    rw [hS.dimCondition, ← hAlgOfSizeIdentity_5]; exact Nat.floor_le (by positivity)
  refine ⟨?_, ?_, ?_⟩
  ·
    have hR2Impl : (S.dimCondition : ℝ) ^ 2 ≤ J :=
      calc (S.dimCondition : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := by gcongr
        _ ≤ w ^ 24 := by rw [← pow_mul]; exact pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwJ
    have hc : S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ J ^ 2 :=
      calc S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ t ^ 2 * (S.dimCondition : ℝ) ^ 2 := by
            gcongr; exact hS.rootAck
        _ ≤ J * J := by gcongr
        _ = J ^ 2 := by ring
    rw [RootAckPrimesLogSizesData.rootAck_2, hS.ackCondition, hS.η, inv_pow, div_inv_eq_mul]
    calc 4 * (J ^ 3 + S.rootAck * (S.dimCondition : ℝ) ^ 2) * J ^ 2
        ≤ 4 * (J ^ 3 + J ^ 2) * J ^ 2 := by gcongr
      _ ≤ 5 * J ^ 5 := by linarith [mul_nonneg (pow_nonneg hJ0Impl 4) (by linarith : (0 : ℝ) ≤ J - 4)]
  ·
    rw [RootAckPrimesLogSizesData.dimCondition_2, hS.η, hMaxEqBy_18, ← hwJ]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc 8 * (S.dimCondition : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 9 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by
          gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp; ring
  ·
    intro p hp0 hp
    rw [hPowEqLeSelfPow_3] at hp
    have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
      have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 :=
        calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
          _ ≤ t ^ 4 * t ^ 42 := by
            gcongr
            exact (by norm_num : (32768 : ℝ) ≤ 20 ^ 4).trans (pow_le_pow_left₀ (by norm_num) ht 4)
          _ = t ^ 46 := by ring
          _ ≤ J := (pow_le_pow_right₀ ht1Impl (by norm_num)).trans hPowEqBy_529
          _ = (w ^ 8) ^ 3 := by rw [← hwJ]; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
    have hPowEqU : (32 : ℝ) ≤ w ^ 8 := by linarith [one_le_pow₀ (n := 14) ht1Impl]
    set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
    have hq0Impl : 0 < q := by positivity
    have hq2Impl : q ≤ 2⁻¹ :=
      calc q ≤ 2 * (4 : ℝ)⁻¹ := by rw [hq]; gcongr; linarith
        _ = 2⁻¹ := by norm_num
    have realInProof_60 : q⁻¹ ≤ J := by
      rw [hq, mul_inv, inv_inv, ← hwJ]
      linarith [pow_le_pow_right₀ hw1 (show 8 ≤ 24 by norm_num)]
    have hH : Real.binEntropy p ≤ q * (t + 1) :=
      calc Real.binEntropy p ≤ Real.binEntropy q :=
            Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hp.trans hq2Impl⟩ ⟨hq0Impl.le, hq2Impl⟩ hp
        _ ≤ q * (Real.log q⁻¹ + 1) := binEntropyLeLog_3 (by linarith)
        _ ≤ q * (t + 1) := by
            gcongr; exact (Real.log_le_log (by positivity) realInProof_60).trans hL.logBound_7
    have hsum : Real.binEntropy p + p * (n * S.realInProof_18) ≤ (1 / (4 * t ^ 6)) ^ 2 := by
      rw [hS.realInProof_18]
      have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := by gcongr
      have subIff_4 : t + 1 + n * (11 * t) ≤ t ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hL.hPowBound_14.2.1 (by linarith : (0 : ℝ) ≤ t)]
      have hqt : q * t ^ 2 ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [hq, show (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) by ring,
          le_div_iff₀ (by positivity)]
        calc 2 * (w ^ 8)⁻¹ * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 / w ^ 8 := by ring
          _ ≤ 1 := (div_le_one (by positivity)).2 hwt
      linarith [mul_le_mul_of_nonneg_left subIff_4 hq0Impl.le]
    rw [RootAckPrimesLogSizesData.lamBinEntropy_3]
    calc 4 * (S.lam : ℝ) * √(Real.binEntropy p + p * (n * S.realInProof_18))
        ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by
          gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩
      _ = S.lam / t ^ 6 := by field_simp

end ExplicitBounds

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.LogFinrankBound

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace NumFactorialBoundRootAckLevelData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {S : RootAckPrimesLogSizesData d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

private theorem powIdentity_50 {J : ℝ} (hJImpl : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJImpl]
  ring_nf

private theorem powLeJ {q t : ℝ} {a : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) : q ^ a ≤ t :=
  (pow_le_pow_right₀ hq ha).trans ht

private theorem powLeT_6 {c q t : ℝ} {a : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) : c * q ^ a ≤ t :=
  calc c * q ^ a ≤ q * q ^ a := by gcongr
    _ = q ^ (a + 1) := (pow_succ' q a).symm
    _ ≤ t := powLeJ hq (by         omega) ht

private theorem mulLePow_52 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) :
    2 * n ≤ (2 * q) ^ 2 := by
  nlinarith

private theorem powLeMul_31 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

private theorem powLeMul_24 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by
  nlinarith

private theorem powBoundInProof_530 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

private theorem powStrictBound_20 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem normLeEval (h : NumFactorialBoundRootAckLevelData S b C J t Q) :
    4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧
      t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast h.hLe_4
  have hPowEqLeTrans_33 : (4000 : ℝ) ≤ t :=
    calc (4000 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t := h.hLe_6
  have ht1Impl : (1 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.factorialBound.hBBound_2
  have hlam : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have expInProof_154 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have : t ^ b * 2 ≤ t ^ b * t := by gcongr; linarith
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) ht1Impl]
  have oneLeExpExp : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    have hp : (t ^ (b + 30)) ^ 10 ≤ J := by rw [← pow_mul, Nat.mul_comm]; exact h.factorialBound.hPowLeJ_3
    calc t ^ (b + 30) = ((t ^ (b + 30)) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := by gcongr
      _ = J ^ (1 / 10 : ℝ) := by norm_num
  have hJImpl : 0 < J := by linarith [h.factorialBound.hJBound]
  refine ⟨hPowEqLeTrans_33, (pow_le_pow_right₀ ht1Impl hb).trans hlam, ?_, oneLeExpExp, ?_⟩
  · calc (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := by gcongr
      _ = t ^ (b + 30) := by ring
      _ ≤ J ^ (1 / 10 : ℝ) := oneLeExpExp
  · rw [Real.exp_neg]
    exact inv_anti₀ hJImpl ((Real.exp_log hJImpl).symm.le.trans (Real.exp_le_exp.2 h.factorialBound.logBound_7))

theorem levelInProof_4 (h : NumFactorialBoundRootAckLevelData S b C J t Q) : (levelInProof_6 S b J t Q).AddBoundPowBoundLevelLamLevelData := by
  obtain ⟨hPowEqLeTrans_33, hlam, hSizes_3, hSizes_2, hexpImpl⟩ := h.normLeEval
  have hByIdentity_5 : (20 : ℝ) ≤ J := h.factorialBound.hJBound
  have hJ0Impl : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [powIdentity_50 hJ0Impl]; norm_num
  have hvImpl : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by
    rw [powIdentity_50 hJ0Impl]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by
    rw [powIdentity_50 hJ0Impl]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [powIdentity_50 hJ0Impl, ← Real.rpow_neg hJ0Impl]; norm_num
  have hValuePos_35 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [powIdentity_50 hJ0Impl]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg hJ0Impl _
  have isLtInProof_6 : (S.dimCondition : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
    rw [h.num.dimCondition]; exact Nat.floor_le (Real.rpow_nonneg hJ0Impl _)
  rw [hu] at hSizes_2 hSizes_3
  rw [hvImpl] at isLtInProof_6
  generalize J ^ (1 / 20 : ℝ) = w at hu hvImpl hD hpi hValuePos_35 hw0 isLtInProof_6 hSizes_2 hSizes_3
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h.hLe_4
  have hq1Impl : (1 : ℝ) ≤ Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := h.hLe_6
  have ht1Impl : 1 ≤ t := by linarith
  have ht0Impl : 0 ≤ t := by linarith
  have hb : 20 ≤ b := h.factorialBound.hBBound_2
  have hPowEqPowLePowRight_115 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ ht1Impl (by omega)).trans hSizes_2
  have htwImpl : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ ht1Impl (by norm_num)).trans hPowEqPowLePowRight_115
    exact (pow_le_pow_iff_left₀ ht0Impl hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := ht1Impl.trans htwImpl
  have hwk : ∀ {k : ℕ}, k ≠ 0 → t ≤ w ^ k := fun hk => htwImpl.trans (le_self_pow₀ hw1 hk)
  have hLamNonneg_2 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamEqLeMulOfOneLeRight_2 : (S.lam : ℝ) ≤ w ^ 2 := (le_mul_of_one_le_right hLamNonneg_2 (one_le_pow₀ ht1Impl)).trans hSizes_3
  have realInProof_60 : (Q : ℝ) ^ 60 ≤ J := by
    rw [hValuePos_35]; exact (powLeJ hq1Impl (by norm_num) ht).trans (hwk (by norm_num))
  have hc₀ : S.rootAck ≤ t ^ 2 := h.num.rootAck
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have hPowEqFieldSimp_3 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have idealMembershipAddBound : t ^ 4 ≤ J := by
    rw [hValuePos_35]
    exact (pow_le_pow_left₀ ht0Impl htwImpl 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
  refine
    { hLe_4 := h.hLe_4
      nStrictBound := h.nStrictBound
      addBound_6 := h.addBound_6
      powBoundInProof_9 := realInProof_60
      hPowLeLevelLam := ((powLeJ hq1Impl (by norm_num) ht).trans
        (le_self_pow₀ ht1Impl (by norm_num))).trans hlam
      toFunToLex := ?_
      hLevelNonneg := ?_
      trace := ?_
      powLeAdd := ?_
      low := ?_
      lamBinEntropy_2 := ?_
      logBound := ?_
      arithmeticOrder := ?_
      powLeLog := ?_
      sqrtBoundMembership := ?_
      logPos := ?_
      nodes := ?_ }
  · obtain ⟨k1Impl, k2Impl, -, k4⟩ := h.num.toFunToLex
    exact ⟨k1Impl, k2Impl, k4⟩
  ·
    change 0 ≤ S.subringMembershipScale ∧ S.subringMembershipScale * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := h.num.subringMembershipScale
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast h.addBound_6
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q :=
      Real.sqrt_le_iff.2 ⟨by positivity, mulLePow_52 hn hq1Impl⟩
    have hPowIdentity_137 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      (powLeT_6 (by linarith) hq1Impl (by norm_num) ht).trans (le_self_pow₀ ht1Impl two_ne_zero)
    calc S.subringMembershipScale * (Q : ℝ) ^ 2 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by
          gcongr; exact e1.trans (by gcongr)
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ) ^ 63) := by
              ring
          _ ≤ S.lam * t ^ 2 := by gcongr
  ·
    change S.dimCondition_2 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold RootAckPrimesLogSizesData.dimCondition_2
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        (powLeT_6 (by linarith) hq1Impl (by norm_num) ht).trans (hwk (by norm_num))
      calc 8 * (S.dimCondition : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [hValuePos_35, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (realInProof_60.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    change 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have hPowEqOneLePow : 2 * (Q : ℝ) ^ 60 ≤ t := powLeT_6 (by linarith) hq1Impl (by norm_num) ht
    calc 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.rootAck *
        (S.dimCondition : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by
          ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t := by gcongr
      _ = t ^ 3 * w ^ 10 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ ht0Impl htwImpl 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [hValuePos_35]; ring
  ·
    change Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.dimCondition ∧
      (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.ackCondition ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [h.num.dimCondition, hvImpl]
      apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by
            gcongr
            · exact (powLeJ hq1Impl (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = w ^ 5 := by ring
    · rw [h.num.ackCondition]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by
            gcongr
            · exact (powLeJ hq1Impl (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = J ^ 3 := by rw [hValuePos_35]; ring
    · have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := h.num.lam ▸ hLamEqLeMulOfOneLeRight_2
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ S.rootAck_2 ∧ S.rootAck_2 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.rootAck * (S.dimCondition : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
        _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by
          gcongr
          exact (pow_le_pow_left₀ ht0Impl htwImpl 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
        _ = J := by rw [hValuePos_35]; ring
        _ ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
    have hByIdentity_2 : S.rootAck_2 = 4 * (J ^ 3 + S.rootAck * (S.dimCondition : ℝ) ^ 2) / (J ^
        2)⁻¹ := by
      unfold RootAckPrimesLogSizesData.rootAck_2; rw [h.num.ackCondition, hη]
    rw [hByIdentity_2, hη, hPowEqFieldSimp_3]
    have hPowerSeriesDistinct_2 : 0 ≤ S.rootAck := S.finrankFinrankPos_2.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), hPowEqFieldSimp_3]
      calc 4 * (J ^ 3 + S.rootAck * (S.dimCondition : ℝ) ^ 2) ≤ 8 * J ^ 3 := by linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ hq1Impl (by norm_num)).trans realInProof_60).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.idealNeZero.card
    have hcard : J ^ 9 / 2 ≤ S.idealNeZero.card := h.num.hPowLeCard
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact powStrictBound_20 hByIdentity_5
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.idealNeZero.card := hcard
  ·
    change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.realInProof_18 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hExpEqBy_60 : Real.exp (20 * -t) ≤ (w ^ 20)⁻¹ ^ 20 := by
      rw [← hValuePos_35, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have hPowEqPowBound_26 : (Q : ℝ) ^ 60 ≤ w ^ 390 :=
        (powLeJ hq1Impl (by norm_num) ht).trans (hwk (by norm_num))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * (w ^ 20)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact powLeMul_31 (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.realInProof_18]
      exact powLeMul_24 h.factorialBound.hPowBound_14.2.1 ht0Impl
  ·
    change 0 ≤ t ^ 2 ∧ 0 ≤ S.realInProof_18 ∧ t ^ 2 + S.realInProof_18 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ levelInProof_11 J t Q ∧
        levelInProof_11 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have addBound_7 : t ^ 2 + 11 * t ≤ t ^ 3 := powBoundInProof_530 hPowEqLeTrans_33
    refine ⟨sq_nonneg t, by rw [h.num.realInProof_18]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.realInProof_18, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by
            gcongr; exact powLeJ hq1Impl (by norm_num) ht
        _ = t ^ 4 := by ring
        _ ≤ J := idealMembershipAddBound
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t := powLeT_6 (by linarith) hq1Impl (by norm_num) ht
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr; exact h12.trans (le_self_pow₀ ht1Impl two_ne_zero)
          _ = t ^ 4 := by ring
          _ ≤ J := idealMembershipAddBound
      unfold levelInProof_11
      linarith
  ·
    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 →
      levelInProof_11 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := h.num.hPowBound_41 P hPW
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have hLamEqDivEqMulInv : (S.lam : ℝ) ≤ J := by
      rw [hValuePos_35]; exact hLamEqLeMulOfOneLeRight_2.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    have hValueEqZero_38 : (Q : ℝ) ^ 122 ≤ t := powLeJ hq1Impl (by norm_num) ht
    refine ⟨(show 2 ≤ Q by have := h.hLe_4; omega).trans (Nat.le_self_pow (by norm_num) Q), ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Impl (by omega)
        _ ≤ w ^ 2 := hSizes_2
    · push_cast
      rw [hD, hValuePos_35]
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by
            gcongr; exact hValueEqZero_38.trans (hwk (by norm_num))
        _ = (w ^ 20) ^ 2 := by ring

end NumFactorialBoundRootAckLevelData

end ExplicitBounds.PrimeLevels

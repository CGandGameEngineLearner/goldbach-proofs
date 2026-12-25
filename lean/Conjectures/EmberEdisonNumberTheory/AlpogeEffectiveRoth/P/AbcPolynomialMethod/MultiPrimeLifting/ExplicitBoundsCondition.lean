import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardRootAckLamSizesData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExplicitBoundsCondition3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ScaleCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ScaleSubringMembershipCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.PrimesScaleCondition

noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

def ScaleCardCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.logScale_3 ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.logScale_3 ^ 3 →
  ∃ S : RootAckPrimesLogSizesData d n, CardRootAckLamSizesData S W.naturalInProof_14 W.scale W.logScale_3 ∧ S.sizes = 𝔖 ∧
    S.rootAck = W.rootAck ∧ S.matrixNeZero = W.matrixNeZero ∧ S.hResIdentity = W.hResIdentity

def ExplicitBoundsCondition_38 : Prop := PrimesCardCondition_7 → LogScaleScaleCondition → PrimesScaleCondition →
  PrimesScaleCondition_2 → ScaleSubringMembershipCondition → ScaleCardCondition

private theorem powBoundInProof_640 {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hY0Impl : 0 ≤ Y)
    (hY : Y ≤ J) (hJImpl : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have hClosedBallMembership : 0 ≤ X := le_trans (by positivity) hX
  have hJ0Impl : 0 ≤ J := le_trans (by positivity) hJImpl
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hY0Impl (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hClosedBallMembership hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 hJ0Impl

private theorem powBoundInProof_823 {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have ht0Impl : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have h6Impl : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem hcardRootAck : ExplicitBoundsCondition_38 := by
  intro sizesInProof_7 submatrixInProof_9 argumentInProof_14 logHeightInProof_12 hcardInProof_21 A d n W 𝔖 h𝔖 hcard
  have hL : LogBoundLogScaleData n W.naturalInProof_14 W.naturalInProof_19 W.rootAck W.scale W.logScale_3 :=
    W.largeImpl
  have ht : (20 : ℝ) ≤ W.logScale_3 := by linarith [hL.hPowBound_14.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have ht1Impl : 1 ≤ W.logScale_3 := by linarith
  have htJ : ∀ i ≤ 500, W.logScale_3 ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ ht1Impl (by have := hL.hBBound_2; omega)).trans hL.hPowLeJ_3
  have hJImpl : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have hJ0Impl : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => submatrixInProof_9 W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set supportLeLog := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have hCardEqBy_150 : (supportLeLog.card : ℝ) ≤ (idealNeZero W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.logScale_3⁻¹ ^ 3 * idealNeZero W.scale + 2 * W.scale ^ 4
    have h1 : (supportLeLog.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (supportLeLog.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.logScale_3⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hIsLocalRingEqIdeal : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ idealNeZero W.scale := Nat.cast_nonneg _
    calc (supportLeLog.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.logScale_3⁻¹ ^ 3) * idealNeZero W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * idealNeZero W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (idealNeZero W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos hJ0Impl 5]
  obtain ⟨hMultisetEqNatDegree, hIcoInclusion⟩ := sizesInProof_7 W.scale hJImpl supportLeLog hCardEqBy_150
  have mem : ∀ P ∈ primesInProof_5 W.scale \ supportLeLog, P ∈ primesInProof_5 W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := hcardInProof_21 W
  have hlam : W.logScale_3 ^ W.naturalInProof_14 ≤ (leCeilPrimes W.naturalInProof_14 W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    rootAck := W.rootAck
    finrankFinrankPos_2 := W.finrankFinrankPos_2
    idealNeZero := primesInProof_5 W.scale \ supportLeLog
    naturalInProof_17 := ⌈W.scale ^ 10⌉₊
    realInProof_18 := 11 * W.logScale_3
    hLogBound_17 := fun P hP => ⟨(hIcoInclusion P (mem P hP)).2.2.1, (hIcoInclusion P (mem P hP)).2.2.2⟩
    lam := leCeilPrimes W.naturalInProof_14 W.scale
    κ := zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3
    κ₁ := subringMembership_3 W.scale W.subringMembershipScale_3
    κ' := PrimePowerModules.zetaInProof (subringMembership W.scale) W.subringMembershipScale_3
    hValueNonneg_3 := le_trans (by positivity) hK.1
    subringMembershipScale := W.subringMembershipScale
    matrixNeZero := W.matrixNeZero
    hResIdentity := W.hResIdentity
    lamInProof_16 := fun P hP => (logHeightInProof_12 W P (mem P hP)).1
    carrierInProof_11 := fun P hP => (logHeightInProof_12 W P (mem P hP)).2.2.2
    isExact := fun P hP => (logHeightInProof_12 W P (mem P hP)).2.1
    carrierInProof_10 := fun P hP => (logHeightInProof_12 W P (mem P hP)).2.2.1
    subringMembershipScale_2 := W.subringMembershipScale_2
    rangeInProof_3 := fun P hP => (argumentInProof_14 W).1 P (mem P hP)
    sizes := 𝔖
    hZNonneg := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    hEvenInProof := W.hEvenInProof
    logScale := W.logScale
    logScaleRootAck := W.logScaleRootAck
    logScale_2 := W.logScale_2
    realInProof_26 := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun logHeightInProof_8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHeightInProof_8⟩⟩
    dimCondition := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    ackCondition := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    hOneLeDimCondition := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    hValuePos_2 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { hPowLeCard := hMultisetEqNatDegree
      hPowBound_41 := fun P hP => ⟨(hIcoInclusion P (mem P hP)).1, (hIcoInclusion P (mem P hP)).2.1⟩
      naturalInProof_17 := Nat.le_ceil _
      realInProof_18 := rfl
      rootAck := hL.hPowBound_14.2.2
      lam := NNReal.coe_natCast _
      toFunToLex := by dsimp only; exact_mod_cast hK
      subringMembershipScale := ?_
      subringMembershipScale_2 := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (argumentInProof_14 W).2 k s hk hs0 hs
      hEvenInProof := Nat.floor_le (by positivity)
      logScale := rfl
      logScaleRootAck := ?_
      logScale_2 := ?_
      realInProof_26 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      dimCondition := rfl
      ackCondition := rfl
      η := rfl }
  · simp only [RootAckScaleLargeScaleData.subringMembershipScale, subringMembership, NNReal.coe_natCast, RootAckScaleLargeScaleData.logScale_3]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [RootAckScaleLargeScaleData.logScaleRootAck, NNReal.coe_natCast]
    have h0 := W.finrankFinrankPos_2.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.logScale_3 ^ 19 ≤ W.logScale_3 ^ W.naturalInProof_14 := by
      calc 4 * W.logScale_3 ^ 19 ≤ W.logScale_3 * W.logScale_3 ^ 19 := by gcongr; linarith
        _ = W.logScale_3 ^ 20 := by ring
        _ ≤ W.logScale_3 ^ W.naturalInProof_14 := pow_le_pow_right₀ ht1Impl hL.hBBound_2
    have h8Impl : 8 * W.logScale_3 ^ 31 ≤ W.scale := by
      calc 8 * W.logScale_3 ^ 31 ≤ W.logScale_3 * W.logScale_3 ^ 31 := by gcongr; linarith
        _ = W.logScale_3 ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert powBoundInProof_640 ht1Impl hX (by positivity) hL.hPowLeJ_4 h8Impl hL.hPowBound_14.2.2 hlam
      using 2
    ring
  · simp only [RootAckScaleLargeScaleData.logScale_2, NNReal.coe_natCast]
    have hb := hL.hBBound_2
    refine powBoundInProof_823 ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem hzErrPartsDep : ScaleCardCondition :=
  hcardRootAck (leTransPrimes oneLePowLeTrans_2)
    (hzErr_2 hzLogBound) (logValueNonneg partsDep_2)
    hPMemIcc logScaleLarge

end ExplicitBounds

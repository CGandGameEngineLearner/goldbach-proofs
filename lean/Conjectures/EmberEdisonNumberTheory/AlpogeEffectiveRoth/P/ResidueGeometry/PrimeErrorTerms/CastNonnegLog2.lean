import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PrimesConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardCondition

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

theorem powBoundInProof_206 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hY0Impl : 0 ≤ Y) (hY : Y ≤ J)
    (hJImpl : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have evalEqSuccAbove : 0 < t := by linarith
  have hPowEqPowPos_8 : 0 < t ^ 17 := pow_pos evalEqSuccAbove 17
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := le_trans (by positivity) hX
  have J0Impl : 0 ≤ J := le_trans (by positivity) hJImpl
  rw [le_div_iff₀ hPowEqPowPos_8]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hY0Impl (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 xNeZeroIsHomogeneousXNotMem]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg xNeZeroIsHomogeneousXNotMem xNeZeroIsHomogeneousXNotMem)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL xNeZeroIsHomogeneousXNotMem (xNeZeroIsHomogeneousXNotMem.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 J0Impl

theorem powBoundInProof_237 (t L : ℝ) (k : ℕ) (hTBound_5 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have evalEqSuccAbove : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have idealInProof_2 : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have e3Impl : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hTBound_5 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

theorem castNonnegLog : PrimesConditionCondition_2 := by
  intro sizesInProof_7 isIntegralInProof_182 sizesInProof_6 hZImpl hK A d n W 𝔖 h𝔖 hc
  have hB := W.containsSpecialLinearLog
  have hTBound_5 : (20 : ℝ) ≤ W.t := by
    have h := hB.hPowBound_14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.hPowLeJ_3
  have fromRowsEqMul : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.hBBound_2; omega)).trans tb
  have hNameInProof : 0 < W.J := by have := hB.hJBound; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.hJBound; linarith
  have hPowEqBy_84 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hTBound_5 4
    have := fromRowsEqMul 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPowIdentity_88 : W.t ^ 2 ≤ 2 * W.J := by have := fromRowsEqMul 2 (by norm_num); linarith
  have hPowIdentity_93 : W.t ^ 3 ≤ W.J := fromRowsEqMul 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y W.subringMembership_7 ∧ d.D y ≤ (1 + W.subringMembership_2) * ((j : ℕ) + 1) * zilberPinkHeightsIdentity W.t W.Λ * z + W.subringMembershipCard_2 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ ExplicitBounds.primesInProof_5 W.J, P ∉ B → ∃ E, ExplicitBounds.ZModCondition_2 ((P : ℕ) ^ n) (fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.subringMembershipCard) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := isIntegralInProof_182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isIntegralInProof_182 W j (W.t ^ 2) le_rfl hPowIdentity_88
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBImpl using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with padicNormInProof
  have hBallEqBy_2 : (Ball.card : ℝ) ≤ (idealNeZero W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hyBImpl z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have addBound_7 : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have hPowEqPowNonneg_3 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) hPowEqPowNonneg_3
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [addBound_7]
    have hIsLocalRingEqIdeal : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right hIsLocalRingEqIdeal (by positivity)
    have hP0 : (0 : ℝ) ≤ idealNeZero W.J := Nat.cast_nonneg _
    have e3Impl := mul_le_mul_of_nonneg_right e1 hP0
    have GcdCondition_2 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * idealNeZero W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (idealNeZero W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, hIcoInclusion⟩ := sizesInProof_7 W.J hPowEqBy_84 Ball hBallEqBy_2
  have hsub : ∀ P ∈ ExplicitBounds.primesInProof_5 W.J \ Ball, P ∈ ExplicitBounds.primesInProof_5 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) = ((leCeilPrimes W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have hlam : W.t ^ W.b ≤ ((leCeilPrimes W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    rootAck := W.c₀
    finrankFinrankPos_2 := W.hA
    idealNeZero := ExplicitBounds.primesInProof_5 W.J \ Ball
    naturalInProof_17 := ⌈W.J ^ 10⌉₊
    realInProof_18 := 11 * W.t
    hLogBound_17 := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).2.2.1, (hIcoInclusion P (hsub P hP)).2.2.2.trans (by linarith [hB.logBound_7])⟩
    lam := (leCeilPrimes W.b W.t : ℝ≥0)
    κ := zilberPinkHeightsIdentity W.t W.Λ
    κ₁ := subringMembership_3 W.t W.Λ
    κ' := PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    subringMembershipScale := W.subringMembershipCard_3
    matrixNeZero := W.ζ
    hResIdentity := W.ζ'
    lamInProof_16 := fun P hP => (hZImpl W P (hsub P hP)).1
    carrierInProof_11 := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.2
    isExact := fun P hP => (hZImpl W P (hsub P hP)).2.1
    carrierInProof_10 := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.1
    subringMembershipScale_2 := W.subringMembershipCard_4
    rangeInProof_3 := by
      intro P hP
      exact (sizesInProof_6 W).1 P (hsub P hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    hEvenInProof := W.subringMembership_7
    logScale := W.subringMembership_2
    logScaleRootAck := W.subringMembershipCard_2
    logScale_2 := W.subringMembershipCard
    realInProof_26 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := hyBImpl z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun logHeightInProof_8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHeightInProof_8⟩⟩
    dimCondition := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    ackCondition := W.J ^ 3
    η := W.J⁻¹ ^ 2
    hOneLeDimCondition := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hNameInProof) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { hPowLeCard := hcard
      hPowBound_41 := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).1, (hIcoInclusion P (hsub P hP)).2.1⟩
      naturalInProof_17 := Nat.le_ceil _
      realInProof_18 := rfl
      rootAck := hB.hPowBound_14.2.2
      lam := ?_
      toFunToLex := ?_
      subringMembershipScale := ?_
      subringMembershipScale_2 := ?_
      hEvenInProof := Nat.floor_le (pow_nonneg t0 _)
      logScale := rfl
      logScaleRootAck := ?_
      logScale_2 := ?_
      realInProof_26 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      dimCondition := rfl
      ackCondition := rfl
      η := rfl }
  · show ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ zilberPinkHeightsIdentity W.t W.Λ ∧ zilberPinkHeightsIdentity W.t W.Λ ≤ PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ ∧
      PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * zilberPinkHeightsIdentity W.t W.Λ ∧
      PrimePowerModules.zetaInProof (subringMembership W.t) W.Λ ≤ 2 / 5 * ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.subringMembershipCard_3 ∧ W.subringMembershipCard_3 ≤ √(2 * n) * ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold PairMemDomUpperData.subringMembershipCard_3 subringMembership
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((leCeilPrimes W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((leCeilPrimes W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.subringMembershipCard_4 k s ∧ W.subringMembershipCard_4 k s ≤ n * ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (sizesInProof_6 W).2 k s hk hs0 hs
  · show 0 ≤ W.subringMembershipCard_2 ∧ W.subringMembershipCard_2 ≤ ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.subringMembershipCard_2 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold PairMemDomUpperData.subringMembershipCard_2
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have memComplSingletonIff : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.hBBound_2; omega)
      have memComplSingletonIff_6 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right hTBound_5 memComplSingletonIff_6
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := memComplSingletonIff
    have hPowEqLeSelfPow_3 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := fromRowsEqMul 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right hTBound_5 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact powBoundInProof_206 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.hPowLeJ_4 hPowEqLeSelfPow_3 c0 hB.hPowBound_14.2.2 hlam
  · show W.subringMembershipCard ≤ ((leCeilPrimes W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold PairMemDomUpperData.subringMembershipCard
    have hBernoulliEqBernoulli'EqZeroOfOdd : 5 ≤ W.b := by have := hB.hBBound_2; omega
    refine powBoundInProof_237 W.t _ (W.b - 5) hTBound_5 (by have := hB.hBBound_2; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact hlam

end Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData

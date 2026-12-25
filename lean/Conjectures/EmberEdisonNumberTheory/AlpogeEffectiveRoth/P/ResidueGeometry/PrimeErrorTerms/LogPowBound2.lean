import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PrimesConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldNonneg
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardCondition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

private theorem powBoundInProof_376 {J : ℝ} (hJImpl : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ ExplicitBounds.primesInProof_5 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

private theorem cardNonneg_4 (n k t J lam L zilberPinkHeightsIdentity card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (hJImpl : 20 ≤ J)
    (hPowLeJ_8 : t ^ 7 ≤ J) (hL : 0 ≤ L) (hLLeLam : L ≤ lam)
    (realInProof_51 : |zilberPinkHeightsIdentity - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hk0Impl : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have J0Impl : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hValuePos_3 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have hOneBound_26 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hLLeLam 2
  rw [abs_le] at realInProof_51
  have hLBound_2 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right hOneBound_26 (sq_nonneg L)
  have rowIdentity_2 : 0 ≤ zilberPinkHeightsIdentity := by nlinarith [sq_nonneg L]
  have hLamEqSqNonneg : zilberPinkHeightsIdentity ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hcomapImpl : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hcomapImpl 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with hQEqAdd
  have LatticeSubmoduleCondition : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX xNeZeroIsHomogeneousXNotMem (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have hPowEqBy_15 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hJImpl 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have e3Impl : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right hPowLeJ_8 (sq_nonneg J)
      nlinarith
    have e4 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have A0Impl : 0 ≤ n * lam ^ 2 := by positivity
  have hCardEqLam : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [hQEqAdd]; ring
  have MvPolynomialIccCondition : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have T2Impl : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left MvPolynomialIccCondition A0Impl
  have T1 : t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLamEqSqNonneg hn) hValuePos_3
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have hLamEqMulNonneg_3 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg A0Impl (div_nonneg LatticeSubmoduleCondition P0.le)
  rw [hCardEqLam]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * zilberPinkHeightsIdentity) := mul_nonneg hValuePos_3 (mul_nonneg hn rowIdentity_2)
    linarith
  · linarith

theorem logPowBound : PrimesConditionCondition := by
  intro evalEvalInProof_14 A d n W
  have hB := W.containsSpecialLinearLog
  have hT := W.logInProof_11
  have hJImpl : (0 : ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hη := valueNonneg_19 hT.largeImpl
  obtain ⟨𝒥, measurableSetInProof_35, -⟩ := hT.matrixNeZero
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ ResidueGeometry.hiEnd (subringMembership W.t) x ≤ ((leCeilPrimes W.b W.t : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast logBound_17)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hNeInProof ha hk
    obtain ⟨hc, h1, h2⟩ := powBoundInProof_376 hJImpl hP
    obtain ⟨hCNImpl, hζ⟩ := measurableSetInProof_35 P h1 h2
    have coreInProof : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := evalEvalInProof_14 hNeInProof a ha k (P : ℕ) (A.res P) (subringMembership W.t) W.Λ (𝒥 P h1 h2) ((leCeilPrimes W.b W.t : ℕ) : ℝ) hCNImpl hη.1 hη.2
      hl coreInProof
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.hJBound; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
    have hdivImpl : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.subringMembershipCard_4 k (∑ q, (a q : ℝ)) = subringMembership W.t * (n * zilberPinkHeightsIdentity W.t W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((leCeilPrimes W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hdivImpl) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := hB.hPowBound_14.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hLogIdentity_12 : (20 : ℝ) ≤ W.t := by linarith
    have hPowLeJ_8 : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.hBBound_2; omega)) hB.hPowLeJ_3
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := rangeBoundSqNonneg (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := cardNonneg_4 n k W.t W.J ((leCeilPrimes W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (zilberPinkHeightsIdentity W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) hLogIdentity_12 hB.hJBound hPowLeJ_8 hL.le logBound_17 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData

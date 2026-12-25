import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2

variable [CardNatAbsCondition]


private theorem powBoundInProof_1850 (k : ℕ) : 100 * k ^ 3 ≤ CardNatAbsCondition.sz k :=
    by have := CardNatAbsCondition.factorialBound k; omega

private theorem powPos_5 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < DepZMODTheory.explicitBounds_23 k s j ∧ 0 ≤ DepZMODTheory.explicitBounds_23 k s (j - 1) ∧ DepZMODTheory.explicitBounds_23 k s (j
        - 1) ≤ DepZMODTheory.explicitBounds_23 k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ DepZMODTheory.explicitBounds_12 k s ∧ DepZMODTheory.explicitBounds_12 k s ≤ DepZMODTheory.explicitBounds_23 k s j * (1 / (12 *
          (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * DepZMODTheory.explicitBounds_28 k) := by
    unfold DepZMODTheory.explicitBounds_28; apply one_div_pos.mpr; nlinarith
  have hr : DepZMODTheory.explicitBounds_16 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) :=
      by unfold DepZMODTheory.explicitBounds_16; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : DepZMODTheory.explicitBounds_23 k s j = 1 / (4 * DepZMODTheory.explicitBounds_28 k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - j) := by
    unfold DepZMODTheory.explicitBounds_23; rw [if_neg (by omega), hr]
  have hc1 : DepZMODTheory.explicitBounds_23 k s 1 = 1 / (4 * DepZMODTheory.explicitBounds_28 k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - 1) := by
    unfold DepZMODTheory.explicitBounds_23; rw [if_neg (by omega), hr]
  have hcpos : 0 < DepZMODTheory.explicitBounds_23 k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPosIdentity_3 : 0 < DepZMODTheory.explicitBounds_23 k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ DepZMODTheory.explicitBounds_23 k s (j - 1) ∧ DepZMODTheory.explicitBounds_23 k s (j - 1) ≤
      DepZMODTheory.explicitBounds_23 k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : DepZMODTheory.explicitBounds_23 k s (j - 1) = 1 / (4 * DepZMODTheory.explicitBounds_28 k) * (1 / (12 * (k :
        ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold DepZMODTheory.explicitBounds_23; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : DepZMODTheory.explicitBounds_23 k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold DepZMODTheory.explicitBounds_23; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53 : DepZMODTheory.explicitBounds_12 k s = DepZMODTheory.explicitBounds_23 k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 :=
      by
    unfold DepZMODTheory.explicitBounds_12; rw [← hr]; ring
  have hValuationIdentity_20 : DepZMODTheory.explicitBounds_23 k s 1 ≤ DepZMODTheory.explicitBounds_23 k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPosIdentity_3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hValuationIdentity_20 hr0.le
    linarith

private theorem addLeS_2 (K R w c e c1 polynomialMvPolynomial mu ga placeMaxMembership S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R)
    (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hC1Nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hValueNonneg_62 : 0 ≤ polynomialMvPolynomial) (intermediateFieldAdjoin_53 : polynomialMvPolynomial ≤ w / 20) (hmuImpl : mu ≤ (1 + 2 * K) * polynomialMvPolynomial) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hAddBound_25 : placeMaxMembership ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * polynomialMvPolynomial) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * polynomialMvPolynomial ≤ S) :
    c * placeMaxMembership + mu + polynomialMvPolynomial + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have subgroupInProof_124 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0Impl : 0 < R := by linarith
  have hv0Impl : 0 ≤ 1 / R := one_div_nonneg.mpr hR0Impl.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Impl
    have hValueEqZero_16 : R * (1 / R) = 1 := mul_one_div_cancel hR0Impl.ne'
    linarith
  have hExpEqExpLeExp_2 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumberFieldLamCondition := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1Impl : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have colIdentityMemValuationSubring : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinaryPolynomialImpl : polynomialMvPolynomial * (1 / K) ≤ polynomialMvPolynomial := mul_le_of_le_one_right hValueNonneg_62 hu1
  have subIff : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Impl)
  have ModelSpecCondition : 0 ≤ polynomialMvPolynomial * (K ^ 2 * (1 / R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Impl)
  have ModelSpecCondition_2 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgebraicNumbersSubgroupCondition : polynomialMvPolynomial * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2 : K * polynomialMvPolynomial ≤ K * (w / 20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumberFieldAlgebraicNumbersCondition_3 : polynomialMvPolynomial ≤ K * polynomialMvPolynomial := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft : 12 * K ^ 4 * w * placeMaxMembership ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hAddBound_25 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1Impl : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1Impl hw
  have M3Impl : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1Impl) hw
  have NumberFieldValuationCondition : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw subgroupInProof_124
  linarith

private theorem maxLePow_3 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have htermImpl : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0Impl : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0Impl
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonnegIdentity_6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => htermImpl f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

private theorem powLeMax_5 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0Impl : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hMulDistinct_2 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0Impl.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have htermImpl : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum htermImpl
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hinImpl : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlowImpl : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0
      ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpImpl : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hinImpl ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith

private theorem sumMaxInProof_le {φ : Type} [Fintype φ] (A : Finset φ)
    (k s j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) (hjs : j ≤ s) (hcard : (Fintype.card φ : ℝ) ≤ k)
    (G : φ → ℕ) (d : φ → ℝ) (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, G f ≤ k) :
    ∑ f ∈ A, d f * DepZMODTheory.maxInProof_20 k s j (G f) ≤
      DepZMODTheory.explicitBounds_23 k s j * (k : ℝ) ^ 2 / 3 := by
  obtain ⟨hc, hcPrev, -, hθ, -⟩ := powPos_5 k s j hk hj hjs
  have hb : DepZMODTheory.explicitBounds_23 k s j -
      2 * DepZMODTheory.explicitBounds_23 k s (j - 1) - 4 * DepZMODTheory.explicitBounds_12 k s ≤
      DepZMODTheory.explicitBounds_23 k s j := by linarith
  have hGreal (f : φ) : (G f : ℝ) ≤ k := by exact_mod_cast hG f
  simpa only [DepZMODTheory.maxInProof_20, DepZMODTheory.explicitBounds_55] using
    (maxLePow_3 A (k : ℝ) (DepZMODTheory.explicitBounds_23 k s j)
      (DepZMODTheory.explicitBounds_23 k s j - 2 * DepZMODTheory.explicitBounds_23 k s (j - 1) -
        4 * DepZMODTheory.explicitBounds_12 k s)
      (DepZMODTheory.explicitBounds_12 k s) G d (Nat.cast_nonneg k) hc.le hb hθ hcard hd hGreal)

set_option maxHeartbeats 800000 in
theorem oneLePow_18 : CardCondition_56 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdealIdentity_2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have subgroupInProof_124 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (CardNatAbsCondition.sz k : ℝ) := by exact_mod_cast powBoundInProof_1850 k
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k := by linarith
  have hRangeMembership : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : DepZMODTheory.explicitBounds_16 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ DepZMODTheory.explicitBounds_16 k := by rw [heC]; positivity
  have hOneDivIdentity : DepZMODTheory.explicitBounds_16 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolynomialOptionEquivPolynomial : DepZMODTheory.explicitBounds_16 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hOneDivIdentity
  have hMulEqMulNonneg_9 : 0 ≤ DepZMODTheory.explicitBounds_16 k / k := div_nonneg he0 hK0.le
  have hZModIdentity_12 : ∀ j, j < s → ∑ f, (g j f : ℝ) * natIdealIdentity_2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * natIdealIdentity_2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hRangeMembership (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hCardIdentity_22 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZModIdentity_12 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight : ∀ l, ⌈(τ l + DepZMODTheory.explicitBounds_16 k / k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ < CardNatAbsCondition.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + DepZMODTheory.explicitBounds_16 k / k) * (CardNatAbsCondition.sz k : ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) hR0Impl.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + DepZMODTheory.explicitBounds_16 k / k) * (CardNatAbsCondition.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (CardNatAbsCondition.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Impl.le
    have h3 : (⌈(τ l + DepZMODTheory.explicitBounds_16 k / k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ : ℝ) < CardNatAbsCondition.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * DepZMODTheory.explicitBounds_16 k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ ≤ k * k * CardNatAbsCondition.sz
      k := by
    intro i
    have hIsLtIdentity := hCardIdentity_22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * DepZMODTheory.explicitBounds_16 k) * (CardNatAbsCondition.sz k : ℝ) := mul_nonneg
        (by linarith) hR0Impl.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * DepZMODTheory.explicitBounds_16 k) * (CardNatAbsCondition.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) *
        (CardNatAbsCondition.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR0Impl.le
    have h4 : (CardNatAbsCondition.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (CardNatAbsCondition.sz k : ℝ) := le_mul_of_one_le_left hR0Impl.le hK2
    have h3 : (⌈(γ i + 2 * DepZMODTheory.explicitBounds_16 k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * CardNatAbsCondition.sz k :
        ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + DepZMODTheory.explicitBounds_16 k / k) * (CardNatAbsCondition.sz k : ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i + 2 * DepZMODTheory.explicitBounds_16 k) * (CardNatAbsCondition.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (CardNatAbsCondition.sz k : ℝ) ≤ natIdealIdentity_2 i f)), ?_, ?_, ?_⟩

  · unfold ExplicitBoundsMaxLexCondition
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + DepZMODTheory.explicitBounds_16 k / k) * (CardNatAbsCondition.sz k : ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) hR0Impl.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + DepZMODTheory.explicitBounds_16 k / k) * (CardNatAbsCondition.sz k : ℝ))
      have h3 : (τ l + DepZMODTheory.explicitBounds_16 k / k + 3 / (CardNatAbsCondition.sz k : ℝ)) * (CardNatAbsCondition.sz k : ℝ) = (τ l +
          DepZMODTheory.explicitBounds_16 k / k) *
          (CardNatAbsCondition.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0Impl.ne']
      unfold maxLex
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Impl]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Impl, h3]
        apply max_le <;> linarith
    · intro i
      unfold explicitBounds_43
      dsimp only
      rw [le_div_iff₀ hR0Impl]
      exact Nat.le_ceil _
  · unfold UnivFilterCondition_6
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold DepZMODTheory.explicitBounds_32 DepZMODTheory.maxInProof_20 DepZMODTheory.explicitBounds_55 explicitBounds_43
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hByIdentity_20, hValuePos_26, hEmbeddingEqNormEmbeddingLeHouse⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ DepZMODTheory.explicitBounds_23 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : DepZMODTheory.explicitBounds_23 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ DepZMODTheory.explicitBounds_23 k
          s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmuImpl : DepZMODTheory.explicitBounds_36 k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * DepZMODTheory.explicitBounds_12 k s := by
        unfold DepZMODTheory.explicitBounds_36
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBound_25 : (⌈(γ ↑i + 2 * DepZMODTheory.explicitBounds_16 k) * (CardNatAbsCondition.sz k : ℝ)⌉₊ : ℝ) / (CardNatAbsCondition.sz k : ℝ) ≤
          γ ↑i + 2 * DepZMODTheory.explicitBounds_16 k + 1 / (CardNatAbsCondition.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * DepZMODTheory.explicitBounds_16 k + 1 / (CardNatAbsCondition.sz k : ℝ)) * (CardNatAbsCondition.sz k : ℝ) =
            (γ ↑i + 2 * DepZMODTheory.explicitBounds_16 k) * (CardNatAbsCondition.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0Impl.ne'
        rw [div_le_iff₀ hR0Impl, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Impl.le)).le
      refine addLeS_2 (k : ℝ) (CardNatAbsCondition.sz k : ℝ) (DepZMODTheory.explicitBounds_23 k s (↑i + 1) * (1 / (12 * (k : ℝ)
          ^ 4))) _ _
        (DepZMODTheory.explicitBounds_23 k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-DepZMODTheory.explicitBounds_23 k s (↑i + 1)) * h12) heC hValueNonneg_36 hByIdentity_20 hValuePos_26 hEmbeddingEqNormEmbeddingLeHouse hmuImpl hi.2.1
        (hCardIdentity_22 i i.isLt) hAddBound_25 ?_
      refine powLeMax_5 _ (k : ℝ) (CardNatAbsCondition.sz k : ℝ) _ (DepZMODTheory.explicitBounds_12 k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => natIdealIdentity_2 ↑i f) hK0.le hR0Impl (by linarith) hValuePos_26 hRangeMembership (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      dsimp only
      let selected : Finset φ := Finset.univ.filter
        (fun f => decide (1 ≤ g i f ∧ 1 / (CardNatAbsCondition.sz k : ℝ) ≤ natIdealIdentity_2 i f) = true)
      let coeffs : φ → ℕ := g i
      let weights : φ → ℝ := natIdealIdentity_2 i
      change (∑ f ∈ selected, weights f * DepZMODTheory.maxInProof_20 k s (i.val + 1) (coeffs f)) ≤
        DepZMODTheory.explicitBounds_23 k s (i.val + 1) * (k : ℝ) ^ 2 / 3
      have hi := (hj i i.isLt).1
      have bound := sumMaxInProof_le selected k s (i.val + 1) hk (Nat.succ_pos i.val)
        i.isLt hRangeMembership coeffs weights (fun f => (hi f).2) (fun f => (hi f).1)
      exact bound
  · intro i f
    simp only [decide_eq_true_eq]

end ExplicitBounds.AtomDepTheory_2

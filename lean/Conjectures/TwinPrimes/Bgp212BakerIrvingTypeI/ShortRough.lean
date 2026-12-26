import Conjectures.TwinPrimes.Bgp212BakerIrvingTypeI.ShortFiber
/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

-- Modified for Baker and Irving. Use completion without dense divisibility
-- and keep the scale thresholds independent of the divisor width.
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction ContDiff
open scoped MeasureTheory.BoundedContinuousFunction Pointwise
open MeasureTheory AddChar Filter Metric PrimeGap186
namespace BI212S
open Classical in
theorem resources (C sieveOmega ε : ℝ)
    (hC : 1 ≤ C) (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hεsmall : ε ≤ 1 / 1000) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 1 ≤ x ∧ 2 ≤ x ∧ ∀ δ : ℝ, 0 < δ →
      ∀ M N R Q γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
        1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 + ε →
        N ≤ C * x ^ (δ + 4 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 ≤ N ∧ N ≤ x ∧ 1 ≤ M ∧ M ≤ x ^ 2 ∧ R ≤ x ∧ Q ≤ x ∧
          4 * x ^ ε < M := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hεquarter : ε < 1 / 4 := hεsmall.trans_lt (by norm_num)
  have hCquarter : ∀ᶠ x : ℝ in Filter.atTop, C ^ 2 ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop
      (C ^ 2)
  have hCutoff := eventually_scale_dominates_cutoff_of_product_lower
    (1 / C) 1 (1 / 2 + ε) ε 4 (by positivity) (by norm_num) (by norm_num)
    (by linarith only [hεquarter])
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
    Filter.eventually_ge_atTop (2 : ℝ), hCquarter, hCutoff]
    with x hxe hx2 hCquarterAt hCutoffAt
  refine ⟨hxe, hx2, ?_⟩
  intro δ hδ M N R Q γ hM hN _hR hQ hMNlo hMNhi hNγ hγlo hγhi hNR hRupper hRQ
  have hxone : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx2
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hγlower : 1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ := hγlo
  have hγnonneg : 0 ≤ γ := by linarith only [hγlower, hω, hδ, hε]
  have hNupper : N ≤ x ^ (1 / 2 + ε) := by
    rw [hNγ]
    exact Real.rpow_le_rpow_of_exponent_le hxone hγhi
  have hNx : N ≤ x := hNupper.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hxone
      (show 1 / 2 + ε ≤ 1 by linarith only [hεquarter]))
  have hhalf : x ^ (1 / 2 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hxone (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hNone : 1 ≤ N := by
    rw [hNγ]
    exact Real.one_le_rpow hxone hγnonneg
  have hCpow : C ≤ C ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hC hCpos.le
  have hCquarterBound : C ≤ x ^ (1 / 4 : ℝ) := hCpow.trans hCquarterAt
  have hChalf : C ≤ x ^ (1 / 2 : ℝ) := hCquarterBound.trans
    (Real.rpow_le_rpow_of_exponent_le hxone (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
  have hCx : C ≤ x := hChalf.trans hhalf
  have hMcut : 4 * x ^ ε < M := hCutoffAt M N hN
    (by simpa only [one_mul] using hNupper)
    (by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hMNlo)
  have hMone : 1 ≤ M := by
    have hxeone : 1 ≤ x ^ ε := Real.one_le_rpow hxone hε.le
    linarith only [hMcut, hxeone]
  have hMupper : M ≤ x ^ 2 := by
    calc
      M ≤ M * N := le_mul_of_one_le_right hM.le hNone
      _ ≤ C * x := hMNhi
      _ ≤ x * x := mul_le_mul_of_nonneg_right hCx hxpos.le
      _ = x ^ 2 := (pow_two x).symm
  have hRsmall : R ≤ x := by
    calc
      R ≤ C * x ^ (-2 * ε) * N := hRupper
      _ ≤ C * x ^ (-2 * ε) * x ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left hNupper
          (mul_nonneg hCpos.le (Real.rpow_nonneg hxpos.le _))
      _ = C * x ^ (1 / 2 - ε) := by
        rw [mul_assoc, ← Real.rpow_add hxpos]
        congr 2
        ring
      _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul hChalf
          (Real.rpow_le_rpow_of_exponent_le hxone (by linarith only [hε]))
          (Real.rpow_nonneg hxpos.le _) (Real.rpow_nonneg hxpos.le _)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  have hQN : Q * N ≤ C ^ 2 * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε) := by
    calc
      Q * N ≤ Q * (C * x ^ (δ + 4 * ε) * R) :=
        mul_le_mul_of_nonneg_left hNR hQ.le
      _ = (C * x ^ (δ + 4 * ε)) * (R * Q) := by ring
      _ ≤ (C * x ^ (δ + 4 * ε)) * (C * x ^ (1 / 2 + 2 * sieveOmega + ε)) :=
        mul_le_mul_of_nonneg_left hRQ (by positivity)
      _ = C ^ 2 * (x ^ (δ + 4 * ε) * x ^ (1 / 2 + 2 * sieveOmega + ε)) := by ring
      _ = C ^ 2 * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε) := by
        rw [← Real.rpow_add hxpos,
          show δ + 4 * ε + (1 / 2 + 2 * sieveOmega + ε) =
            1 / 2 + 2 * sieveOmega + δ + 5 * ε by ring]
  have hQsmall : Q ≤ x := by
    have hpower : 1 / 2 + 2 * sieveOmega + δ + 5 * ε - γ ≤ 1 / 4 := by
      linarith only [hγlower, hω, hδ, hε]
    calc
      Q ≤ (C ^ 2 * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε)) / N :=
        (le_div_iff₀ hN).mpr hQN
      _ = C ^ 2 * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε - γ) := by
        rw [hNγ, mul_div_assoc, ← Real.rpow_sub hxpos]
      _ ≤ C ^ 2 * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hxone hpower) (sq_nonneg C)
      _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hCquarterAt (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x := hhalf
  exact ⟨hNone, hNx, hMone, hMupper, hRsmall, hQsmall, hMcut⟩

open Classical in
theorem diagonal
    (d : ℕ) (sieveOmega ε K T Bβ L Eβ Eψ A : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hK : 1 ≤ K) (hT : 0 < T) (hBβ : 0 ≤ Bβ) (hL : 0 ≤ L)
    (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop,
      ∀ δ : ℝ, 0 < δ → ∀ (γ M Q R : ℝ) (N : ℕ),
        1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 + ε →
        0 < M → 0 < Q → 0 < R →
        x / K ≤ M * x ^ γ → M * x ^ γ ≤ K * x →
        x ^ (-δ - 4 * ε) * x ^ γ / K ≤ R →
        R ≤ K * x ^ (-2 * ε) * x ^ γ →
        R * Q ≤ K * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        (N : ℝ) ≤ K * x ^ γ →
        ∀ (S : Finset (ℕ × ℕ)) (β : ℕ →₀ ℂ) (c : ℕ × ℕ → ℂ),
          β.support ⊆ Finset.Icc 1 N →
          (∀ n ∈ β.support,
            ‖β n‖ ≤ Bβ * (n.divisors.card : ℝ) ^ d * (Real.log x) ^ Eβ) →
          (∀ p ∈ S, ‖c p‖ ≤ 1) →
          (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
            Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
            R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R) →
          ∀ (a b₁ b₂ : ℕ) (ψ : ℝ → ℝ),
            (∀ t : ℝ, |ψ t| ≤ L * (Real.log x) ^ Eψ) →
            let sm : Finset ℕ := Finset.Icc 1 ⌊T * M⌋₊
            let w : ℕ → ℝ := fun n => ψ ((n : ℝ) / M)
            (∑ r ∈ S.image Prod.snd,
              ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                  ‖c p₁ * star (c p₂) *
                    (∑ n ∈ β.support, β n * star (β n) *
                      (mixedFiberMass sm w p₁.1 p₂.1 r a b₁ b₂ n n : ℂ))‖) ≤
              M * (x ^ γ) ^ 2 / R * (Real.log x) ^ (-A) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨C, hC, hfinite⟩ := mixedFiberMass_diagonal_family_subpower_majorant d ε hε
  let F : ℝ := T * K ^ 2
  let H : ℝ := 24 * F + 8 * K ^ 3
  let D : ℝ := C * Bβ ^ 2 * L * F ^ ε * H
  let E : ℝ := 2 * Eβ + Eψ + 4
  have hF : 0 < F := by dsimp [F]; positivity
  have hsmall : ∀ᶠ x : ℝ in Filter.atTop,
      ‖D * K ^ 2 * (Real.log x) ^ (E + A)‖ ≤ ‖x ^ ε‖ :=
    ((isLittleO_log_rpow_rpow_atTop (E + A) hε).const_mul_left
      (D * K ^ 2)).eventuallyLE
  have hlarge : ∀ᶠ x : ℝ in Filter.atTop, 2 * K ^ 2 ≤ x ^ ((1 : ℝ) / 2) :=
    (tendsto_rpow_atTop one_half_pos).eventually_ge_atTop _
  filter_upwards [hsmall, hlarge, Filter.eventually_ge_atTop (Real.exp 1)]
    with x hxsmall hxlarge hx
  intro δ hδ γ M Q R N hγlower hγupper hM hQ hR hMNlower hMNupper hRlower hRupper hRQ hN
    S β c hsupport hβ hc hS a b₁ b₂ ψ hψ sm w
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hxone : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
  have hlogone : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlog : 0 ≤ Real.log x := zero_le_one.trans hlogone
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlogone
  have hdecay : 0 ≤ (Real.log x) ^ (-A) := by
    rw [Real.rpow_neg hlog]
    exact inv_nonneg.mpr (zero_le_one.trans (Real.one_le_rpow hlogone hA))
  have hxγ : 0 < x ^ γ := Real.rpow_pos_of_pos hxpos γ
  let U : ℕ := ⌊2 * Q⌋₊
  let V : ℕ := ⌊2 * R⌋₊
  let X : ℕ := ⌊T * M⌋₊ * N
  have hUcap : (U : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
  have hVcap : (V : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
  have hX : (X : ℝ) ≤ F * x := by
    calc
      _ = (⌊T * M⌋₊ : ℝ) * (N : ℝ) := Nat.cast_mul _ _
      _ ≤ (T * M) * (K * x ^ γ) :=
        mul_le_mul (Nat.floor_le (by positivity)) hN
          (Nat.cast_nonneg N) (mul_nonneg hT.le hM.le)
      _ = T * K * (M * x ^ γ) := by ring
      _ ≤ T * K * (K * x) :=
        mul_le_mul_of_nonneg_left hMNupper (mul_nonneg hT.le hKpos.le)
      _ = F * x := by dsimp [F]; ring
  have hQbound : Q ≤ K ^ 2 * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε - γ) := by
    calc
      _ ≤ (K * x ^ (1 / 2 + 2 * sieveOmega + ε)) /
          (x ^ (-δ - 4 * ε) * x ^ γ / K) := by
        apply (le_div_iff₀ (by positivity)).mpr
        simpa only [mul_comm] using
          (mul_le_mul_of_nonneg_right hRlower hQ.le).trans hRQ
      _ = K ^ 2 *
          (x ^ (1 / 2 + 2 * sieveOmega + ε) / (x ^ (-δ - 4 * ε) * x ^ γ)) := by
        rw [div_div_eq_mul_div]
        ring
      _ = K ^ 2 * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε - γ) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_sub hxpos]
        congr 2
        ring
  have hQhalf : Q ≤ K ^ 2 * x ^ ((1 : ℝ) / 2) :=
    hQbound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hxone
        (by linarith only [hγlower, hω, hδ, hε])) (sq_nonneg K))
  have hRhalf : R ≤ K ^ 2 * x ^ ((1 : ℝ) / 2) := by
    calc
      _ ≤ K * x ^ (-2 * ε) * x ^ γ := hRupper
      _ = K * x ^ (γ - 2 * ε) := by
        rw [mul_assoc, ← Real.rpow_add hxpos]
        congr 2
        ring
      _ ≤ K * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hxone
            (by linarith only [hγupper, hε])) hKpos.le
      _ ≤ K ^ 2 * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero)
          (Real.rpow_nonneg hxpos.le _)
  have hcap (u : ℝ) (hu : u ≤ K ^ 2 * x ^ ((1 : ℝ) / 2)) : 2 * u ≤ x := by
    calc
      _ ≤ 2 * (K ^ 2 * x ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hu zero_le_two
      _ = (2 * K ^ 2) * x ^ ((1 : ℝ) / 2) := by ring
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hxlarge (Real.rpow_nonneg hxpos.le _)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
  have hU : (U : ℝ) ≤ x := hUcap.trans (hcap Q hQhalf)
  have hV : (V : ℝ) ≤ x := hVcap.trans (hcap R hRhalf)
  have hlogcap (n : ℕ) (hn : (n : ℝ) ≤ x) : Real.log (n : ℝ) ≤ Real.log x := by
    by_cases hn0 : n = 0
    · simpa only [hn0, Nat.cast_zero, Real.log_zero] using hlog
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) hn
  have hu : 1 + Real.log (U : ℝ) ≤ 2 * Real.log x := by
    linarith [hlogcap U hU]
  have hv : 1 + Real.log (V : ℝ) ≤ 2 * Real.log x := by
    linarith [hlogcap V hV]
  have hu₃ : 2 + Real.log (U : ℝ) ≤ 3 * Real.log x := by
    linarith [hlogcap U hU]
  have hlogs :
      (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
        (2 + Real.log (U : ℝ)) ≤ 24 * (Real.log x) ^ 4 := by
    calc
      _ ≤ (2 * Real.log x) * (2 * Real.log x) ^ 2 * (3 * Real.log x) :=
        mul_le_mul
          (mul_le_mul hv (pow_le_pow_left₀ (by positivity) hu 2)
            (sq_nonneg _) (by positivity))
          hu₃ (by positivity) (by positivity)
      _ = _ := by ring
  have hendpoint : (V : ℝ) * (U : ℝ) ^ 2 ≤ 8 * K ^ 3 * x := by
    calc
      _ ≤ (2 * R) * (2 * Q) ^ 2 :=
        mul_le_mul hVcap (pow_le_pow_left₀ (Nat.cast_nonneg U) hUcap 2)
          (sq_nonneg _) (by positivity)
      _ = 8 * (R * Q) * Q := by ring
      _ ≤ 8 * (K * x ^ (1 / 2 + 2 * sieveOmega + ε)) *
          (K ^ 2 * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε - γ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRQ (by norm_num)) hQbound
          hQ.le (by positivity)
      _ = 8 * K ^ 3 *
          (x ^ (1 / 2 + 2 * sieveOmega + ε) * x ^ (1 / 2 + 2 * sieveOmega + δ + 5 * ε - γ)) := by
        ring
      _ = 8 * K ^ 3 * x ^ (1 + 4 * sieveOmega + δ + 6 * ε - γ) := by
        rw [← Real.rpow_add hxpos]
        congr 2
        ring
      _ ≤ 8 * K ^ 3 * x := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hxone
            (show 1 + 4 * sieveOmega + δ + 6 * ε - γ ≤ 1 by
              linarith only [hγlower, hω, hδ, hε])
  have hcount :
      (X : ℝ) * (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
        (2 + Real.log (U : ℝ)) + (V : ℝ) * (U : ℝ) ^ 2 ≤
          H * x * (Real.log x) ^ 4 := by
    calc
      _ = (X : ℝ) * ((1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
          (2 + Real.log (U : ℝ))) + (V : ℝ) * (U : ℝ) ^ 2 := by ring
      _ ≤ (F * x) * (24 * (Real.log x) ^ 4) + 8 * K ^ 3 * x :=
        (add_le_add) (mul_le_mul hX hlogs (by positivity) (by positivity)) hendpoint
      _ ≤ (F * x) * (24 * (Real.log x) ^ 4) +
          (8 * K ^ 3 * x) * (Real.log x) ^ 4 :=
        (add_le_add) le_rfl (le_mul_of_one_le_right (by positivity : 0 ≤ 8 * K ^ 3 * x)
          (one_le_pow₀ hlogone))
      _ = H * x * (Real.log x) ^ 4 := by dsimp [H]; ring
  have hXp : (X : ℝ) ^ ε ≤ F ^ ε * x ^ ε :=
    (Real.rpow_le_rpow (Nat.cast_nonneg X) hX hε.le).trans_eq
      (Real.mul_rpow hF.le hxpos.le)
  have hscale :
      x ^ (1 + 2 * ε) / K ^ 2 ≤ M * (x ^ γ) ^ 2 / R := by
    calc
      _ = (x / K * x ^ γ) / (K * x ^ (-2 * ε) * x ^ γ) := by
        calc
          _ = (1 / K ^ 2) * (x ^ ((1 : ℝ) - (-2 * ε))) := by
            rw [neg_mul, sub_neg_eq_add]
            ring
          _ = (x / K) / (K * x ^ (-2 * ε)) := by
            rw [Real.rpow_sub hxpos, Real.rpow_one]
            ring
          _ = _ := (mul_div_mul_right _ _ hxγ.ne').symm
      _ ≤ (M * x ^ γ * x ^ γ) / R :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hMNlower hxγ.le) hR hRupper
      _ = _ := by ring
  have hfinite' := hfinite S sm w β c ⌊T * M⌋₊ N U V
    (Bβ * (Real.log x) ^ Eβ) (L * (Real.log x) ^ Eψ)
    (by positivity) (by positivity) Finset.Subset.rfl hsupport
    (fun n hn => by simpa only [mul_right_comm] using hβ n hn)
    (fun n _ => hψ ((n : ℝ) / M)) hc
    (fun p hp => by
      rcases hS p hp with ⟨hp₁, hp₂, _, _, hpQ, _, hpR⟩
      exact ⟨hp₁, Nat.le_floor hpQ, hp₂, Nat.le_floor hpR⟩)
    (fun p hp => (hS p hp).2.2.1) a b₁ b₂
  have hlogpower :
      ((Real.log x) ^ Eβ) ^ 2 * (Real.log x) ^ Eψ * (Real.log x) ^ 4 =
        (Real.log x) ^ E := by
    rw [← Real.rpow_mul_natCast hlog, ← Real.rpow_natCast,
      ← Real.rpow_add hlogpos, ← Real.rpow_add hlogpos]
    congr 1
    norm_num [E, mul_comm]
  have henvelope :
      C * (Bβ * (Real.log x) ^ Eβ) ^ 2 * (L * (Real.log x) ^ Eψ) *
        (X : ℝ) ^ ε *
        ((X : ℝ) * (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
          (2 + Real.log (U : ℝ)) + (V : ℝ) * (U : ℝ) ^ 2) ≤
        D * x ^ (1 + ε) * (Real.log x) ^ E := by
    calc
      _ ≤ C * (Bβ * (Real.log x) ^ Eβ) ^ 2 * (L * (Real.log x) ^ Eψ) *
          (F ^ ε * x ^ ε) * (H * x * (Real.log x) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hXp (by positivity)) hcount
          (by positivity) (by positivity)
      _ = (C * Bβ ^ 2 * L * F ^ ε * H) * (x * x ^ ε) *
          (((Real.log x) ^ Eβ) ^ 2 * (Real.log x) ^ Eψ * (Real.log x) ^ 4) := by
        ring
      _ = D * x ^ (1 + ε) * (Real.log x) ^ E := by
        rw [hlogpower, Real.rpow_add hxpos, Real.rpow_one]
  have hsmall' : D * K ^ 2 * (Real.log x) ^ (E + A) ≤ x ^ ε :=
    (Real.le_norm_self _).trans
      (hxsmall.trans_eq (Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le ε)))
  have hlogcancel : (Real.log x) ^ (E + A) * (Real.log x) ^ (-A) =
      (Real.log x) ^ E := by
    rw [← Real.rpow_add hlogpos, add_neg_cancel_right]
  have hscalar : D * (Real.log x) ^ E ≤
      (x ^ ε / K ^ 2) * (Real.log x) ^ (-A) := by
    calc
      _ = (D * K ^ 2 * (Real.log x) ^ (E + A)) / K ^ 2 *
          (Real.log x) ^ (-A) := by
        rw [mul_right_comm D (K ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 hKpos.ne'),
          mul_assoc D ((Real.log x) ^ (E + A)), hlogcancel]
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hsmall' (sq_nonneg K))
          hdecay
  calc
    _ ≤ C * (Bβ * (Real.log x) ^ Eβ) ^ 2 * (L * (Real.log x) ^ Eψ) *
        (X : ℝ) ^ ε *
        ((X : ℝ) * (1 + Real.log (V : ℝ)) * (1 + Real.log (U : ℝ)) ^ 2 *
          (2 + Real.log (U : ℝ)) + (V : ℝ) * (U : ℝ) ^ 2) := hfinite'
    _ ≤ D * x ^ (1 + ε) * (Real.log x) ^ E := henvelope
    _ = x ^ (1 + ε) * (D * (Real.log x) ^ E) := by ring
    _ ≤ x ^ (1 + ε) * ((x ^ ε / K ^ 2) * (Real.log x) ^ (-A)) :=
      mul_le_mul_of_nonneg_left hscalar (Real.rpow_nonneg hxpos.le _)
    _ = (x ^ (1 + 2 * ε) / K ^ 2) * (Real.log x) ^ (-A) := by
      calc
        _ = (x ^ (1 + ε) * x ^ ε) / K ^ 2 * (Real.log x) ^ (-A) := by ring
        _ = _ := by
          rw [← Real.rpow_add hxpos, two_mul, add_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale hdecay

theorem rough
    (sieveOmega ε C cM TM cN TN : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hεsmall : ε ≤ 1 / 1000)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN)
    (dα : ℕ) (Eα Eβ A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ δ : ℝ, 0 < δ → ∀ (M N R Q γ : ℝ),
      0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ →
      γ ≤ 1 / 2 + ε →
      N ≤ C * x ^ (δ + 4 * ε) * R →
      R ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q →
      R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α : ℕ →₀ ℂ),
      (∀ n ∈ α.support,
        cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      ∀ (ψN : ℝ → ℂ), ContDiff ℝ 1 ψN →
      Function.support ψN ⊆ Set.Icc cN TN →
      (∀ t : ℝ, ‖ψN t‖ ≤ C * (Real.log x) ^ Eβ ∧
        ‖deriv ψN t‖ ≤ C * (Real.log x) ^ Eβ) →
      let β : ℕ →₀ ℂ := positiveCompactProfileSequence ψN TN N 0
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S,
        0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ),
      (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S,
        ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
          η * (M * N) * (Real.log x) ^ (-A)
:= by
  classical
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTMpos : 0 < TM := hcM.trans_le hMT
  have hTNpos : 0 < TN := hcN.trans_le hNT
  have hεone : ε ≤ 1 := hεsmall.trans (by norm_num)
  obtain ⟨ψM, hψM, hsM, hMnonneg, hMmajor, hMderivatives⟩ := opening_majorant cM TM hcM hMT
  choose CM hCM hCMbound using hMderivatives
  let C₀ : ℝ := 4 * (C + TM + TN + 1)
  have hC₀four : 4 ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hC₀ : 1 ≤ C₀ := by linarith
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hCC₀ : C ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hTN₀ : 2 * TN ≤ C₀ := by dsimp only [C₀]; nlinarith
  have hMinterval : cM / 2 ≤ 2 * TM := by linarith
  obtain ⟨Kband, Xband, hKband, _, hBandAt⟩ :=
    band sieveOmega ε C₀ (cM / 2) (2 * TM) cN TN (CM 0)
      hω hε hεsmall hC₀ (by positivity) hMinterval hcN hNT (hCM 0)
  have hMbound : ∀ t : ℝ, |ψM t| ≤ CM 0 := by
    intro t
    simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using hCMbound 0 t
  have hBetaAt : ∀ᶠ x : ℝ in Filter.atTop,
      C * (Real.log x) ^ Eβ ≤ x ^ (ε / 100) := by
    filter_upwards [((isLittleO_log_rpow_rpow_atTop Eβ
      (div_pos hε (by norm_num : (0 : ℝ) < 100))).const_mul_left C).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _)] using hx)
  obtain ⟨Kα, Fα, hKα, hMomentAt⟩ := opening_moment dα Eα C TM hCpos.le hTMpos
  let D : ℝ := 2 * A + |Fα| + 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let k : ℕ := Nat.ceil ((1 + ((2 * 0 + 5 : ℕ) : ℝ) * 2 + 2) / ε)
  let Ltail : ℝ := max (CM 0) (CM (k + 2))
  have hLtail : 0 ≤ Ltail := (hCM 0).trans (le_max_left _ _)
  have hTailAt := (opening_padded_truncation 0 Eβ 2 C ε 1
    (by norm_num) hCpos.le hε (by norm_num)).2
      (cM / 2) (2 * TM) Ltail 0 (by positivity) hMinterval hLtail
  let Lzero : ℝ := max (CM 0) (max (CM 1) (CM 2))
  have hLzero : 0 ≤ Lzero := (hCM 0).trans (le_max_left _ _)
  have hZeroAt := opening_zero_mode 0 Eβ C TN (2 * TM) Lzero ε D
    hCpos hTNpos (by positivity) hLzero hε ψM (hψM.of_le (by simp))
    (hsM.trans (Set.Icc_subset_Icc_left (by linarith))) (by
      intro t
      refine ⟨(by simpa only [iteratedDeriv_zero, Real.norm_eq_abs] using
        (hCMbound 0 t).trans (le_max_left _ _)), ?_, ?_⟩
      · simpa only [iteratedDeriv_one, Real.norm_eq_abs] using
          (hCMbound 1 t).trans ((le_max_left _ _).trans (le_max_right _ _))
      · simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
          Real.norm_eq_abs] using
          (hCMbound 2 t).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hDiagonalAt := diagonal 0 sieveOmega ε C₀
    (2 * TM) C (CM 0) Eβ 0 D hω hε hC₀ (by positivity) hCpos.le (hCM 0) hD.le
  let Bcount : ℝ := 2 + 4 / Real.log 2
  have hBcount : 0 < Bcount := by
    dsimp only [Bcount]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let Koff : ℝ := 36 * Kband * Bcount ^ 2 * (2 * TN)
  have hKoff : 0 < Koff := by dsimp only [Koff]; positivity
  have hLogAbsorb (K E ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ E ≤ x ^ ρ := by
    clear * - hρ
    filter_upwards [((isLittleO_log_rpow_rpow_atTop E hρ).const_mul_left K).eventuallyLE,
      Filter.eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 ρ)] using hx)
  have hmain : ∀ᶠ x : ℝ in Filter.atTop,
      ∀ δ : ℝ, 0 < δ → ∀ (M N R Q γ : ℝ), 0 < M → 0 < N → 0 < R → 0 < Q →
      x / C ≤ M * N → M * N ≤ C * x → N = x ^ γ →
      1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ →
      γ ≤ 1 / 2 + ε →
      N ≤ C * x ^ (δ + 4 * ε) * R → R ≤ C * x ^ (-2 * ε) * N →
      x ^ (1 / 2 - ε) ≤ C * R * Q → R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      ∀ (α : ℕ →₀ ℂ),
      (∀ n ∈ α.support, cM * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ TM * M ∧
        ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ dα * (Real.log x) ^ Eα) →
      ∀ (ψN : ℝ → ℂ), ContDiff ℝ 1 ψN →
      Function.support ψN ⊆ Set.Icc cN TN →
      (∀ t : ℝ, ‖ψN t‖ ≤ C * (Real.log x) ^ Eβ ∧
        ‖deriv ψN t‖ ≤ C * (Real.log x) ^ Eβ) →
      let β : ℕ →₀ ℂ := positiveCompactProfileSequence ψN TN N 0
      ∀ (S : Finset (ℕ × ℕ)),
      (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (∀ t ∈ p.1.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (t : ℝ))) →
      ∀ (a b₁ b₂ : ℕ), (∀ p ∈ S, Nat.Coprime (a * b₁ * b₂) (p.1 * p.2)) →
      (∑ p ∈ S, ‖deltaZero (finiteConvolution α β) p.1 p.2 a b₁ b₂‖) ≤
        η * (M * N) * (Real.log x) ^ (-A) := by
    filter_upwards [resources C₀ sieveOmega ε
      hC₀ hω hε hεsmall,
      hMomentAt, hBetaAt, hZeroAt, hDiagonalAt, hTailAt,
      hLogAbsorb Koff (4 + D) (ε / 4) (by positivity),
      hLogAbsorb 1 D 1 zero_lt_one,
      Filter.eventually_ge_atTop Xband,
      Filter.eventually_ge_atTop (max (C₀ ^ 2) (max (2 * TN)
        (Real.exp (max 1 (26 * Kα / η ^ 2)))))]
      with x hscales hmomentAt hbetaAt hzeroAt hdiagonalAt htailAt hoffAbsorb
        htailAbsorb hxband hxlarge
    obtain ⟨hxexp, hxtwo, hscaleAt⟩ := hscales
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hxtwo
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxexp
    have hlog0 : 0 < Real.log x := zero_lt_one.trans_le hlog1
    have hC₀square : C₀ ^ 2 ≤ x := (le_max_left _ _).trans hxlarge
    have hTNx : 2 * TN ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hxlarge)
    intro δ hδ M N R Q γ hM hN hR hQ hMNlo hMNhi hNγ hγlo hγhi hNR hRhi hRQlo hRQhi
      α hα ψN hψN hsN hψNbounds β S hS a b₁ b₂ hprim
    have hβsample (n : ℕ) : β n = ψN ((n : ℝ) / N) :=
      positiveCompactProfileSequence_apply cN TN N hcN hN ψN hsN n
    have hβ : ∀ n ∈ β.support,
        cN * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ TN * N ∧
        ‖β n‖ ≤ C * (n.divisors.card : ℝ) ^ (0 : ℕ) * (Real.log x) ^ Eβ := by
      intro n hn
      have hne : β n ≠ 0 := Finsupp.mem_support_iff.mp hn
      have hne' : ψN ((n : ℝ) / N) ≠ 0 := by
        rw [← hβsample n]
        exact hne
      have hmem := hsN hne'
      refine ⟨(le_div_iff₀ hN).mp hmem.1, (div_le_iff₀ hN).mp hmem.2, ?_⟩
      simpa only [hβsample n, pow_zero, mul_one] using (hψNbounds ((n : ℝ) / N)).1
    have hMNlo₀ : x / C₀ ≤ M * N :=
      (div_le_div_of_nonneg_left hx0.le hCpos hCC₀).trans hMNlo
    have hMNhi₀ : M * N ≤ C₀ * x := hMNhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ hx0.le)
    have hNR₀ : N ≤ C₀ * x ^ (δ + 4 * ε) * R := hNR.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _)) hR.le)
    have hRhi₀ : R ≤ C₀ * x ^ (-2 * ε) * N := hRhi.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _)) hN.le)
    have hRQlo₀ : x ^ (1 / 2 - ε) ≤ C₀ * R * Q := hRQlo.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC₀ hR.le) hQ.le)
    have hRQhi₀ : R * Q ≤ C₀ * x ^ (1 / 2 + 2 * sieveOmega + ε) := hRQhi.trans
      (mul_le_mul_of_nonneg_right hCC₀ (Real.rpow_nonneg hx0.le _))
    obtain ⟨hNone, hNx, hMone, hMx, hRx, hQx, hMshort⟩ :=
      hscaleAt δ hδ M N R Q γ hM hN hR hQ hMNlo₀ hMNhi₀ hNγ hγlo hγhi hNR₀ hRhi₀ hRQhi₀
    have hSsimple : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) := by
      intro p hp
      exact ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩
    have hScoprime : ∀ p ∈ S, Nat.Coprime p.1 p.2 :=
      fun p hp => Nat.coprime_of_squarefree_mul (hSsimple p hp).2.2
    have hβpos (n : ℕ) (hn : n ∈ β.support) : 0 < n := by
      exact_mod_cast (mul_pos hcN hN).trans_le (hβ n hn).1
    have hαpos (n : ℕ) (hn : n ∈ α.support) : 0 < n := by
      exact_mod_cast (mul_pos hcM hM).trans_le (hα n hn).1
    let NI : ℕ := ⌊TN * N⌋₊
    have hβsupport : β.support ⊆ Finset.Icc 1 NI := fun n hn =>
      Finset.mem_Icc.mpr ⟨hβpos n hn, Nat.le_floor (hβ n hn).2.1⟩
    have hNI : (NI : ℝ) ≤ TN * N := Nat.floor_le (by positivity)
    have hNIx : (NI : ℝ) ≤ x ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      calc
        (NI : ℝ) ≤ TN * N := hNI
        _ ≤ x * x := mul_le_mul (by linarith only [hTNx, hTNpos]) hNx hN.le hx0.le
        _ = x ^ 2 := (pow_two x).symm
    have hNIscale : (NI : ℝ) ≤ C₀ * N := hNI.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hTN₀, hTNpos]) hN.le)
    let sm : Finset ℕ := Finset.Icc 1 ⌊(2 * TM) * M⌋₊
    let w : ℕ → ℝ := fun n => ψM ((n : ℝ) / M)
    have hsm : α.support ⊆ sm := by
      intro n hn
      refine Finset.mem_Icc.mpr ⟨hαpos n hn, Nat.le_floor ?_⟩
      exact (hα n hn).2.1.trans (by nlinarith only [hTMpos, hM])
    have hw0 : ∀ n ∈ sm, 0 ≤ w n := fun n _ => hMnonneg _
    have hw1 : ∀ n ∈ α.support, 1 ≤ w n := by
      intro n hn
      exact hMmajor _ ⟨(le_div_iff₀ hM).mpr (hα n hn).1,
        (div_le_iff₀ hM).mpr (hα n hn).2.1⟩
    have hαmoment := hmomentAt M hM hMx α (fun n hn =>
      ⟨hαpos n hn, (hα n hn).2.1, (hα n hn).2.2⟩)
    let H : ℕ → ℝ := fun g => x ^ ε * R * Q ^ 2 / ((g : ℝ) * M)
    let u : ℕ → ℕ → ℕ := fun _ _ => 1
    let shells : ℕ → ℕ := fun g => if H g < 1 then 0 else Nat.log 2 ⌊H g⌋₊ + 1
    let J : ℕ → Finset ℤ := fun g =>
      (Finset.Ioo (-((2 : ℤ) ^ shells g)) ((2 : ℤ) ^ shells g)).erase 0
    have hu : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 →
        let g := Nat.gcd p₁.1 p₂.1
        0 < u g (p₁.1 / g) ∧ u g (p₁.1 / g) ∣ p₁.1 / g := by
      intro p₁ _ p₂ _ _ g
      exact ⟨Nat.zero_lt_one, one_dvd _⟩
    let Ω : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (S ×ˢ S).filter (fun p => p.1.2 = p.2.2)
    let G : Finset ℕ := Ω.image (fun p => Nat.gcd p.1.1 p.2.1)
    let 𝒜 : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g =>
      (Ω.filter (fun p => Nat.gcd p.1.1 p.2.1 = g)).image (fun p =>
        (p.1.2, u g (p.1.1 / g), (p.1.1 / g) / u g (p.1.1 / g), p.2.1 / g))
    let γβ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
    let L : ℕ → Finset ℤ := fun r =>
      ((γβ.support ×ˢ γβ.support).filter
        (fun p => p.1 ≠ p.2 ∧ Int.ModEq (r : ℤ) p.1 p.2)).image
          (fun p => (p.2 - p.1) / (r : ℤ))
    let LI : ℕ := ⌊(2 * TN) * N / R⌋₊
    let Lall : Finset ℤ := (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0
    let bins : ℕ → Finset ℕ := fun g => (𝒜 g).image (fun t => Nat.log 2 t.2.1)
    let block : ℕ → ℤ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun g ℓ i =>
      (𝒜 g).filter (fun t => ℓ ∈ L t.1 ∧ Nat.log 2 t.2.1 = i)
    have hfactor := mixedFourier_offDiagonal_gcd_shift_factorization
      sm w S β (fun _ => 0) a b₁ b₂ J u hSsimple hprim hu
    have hGdata (g : ℕ) (hg : g ∈ G) :
        0 < g ∧ Squarefree g ∧ (g : ℝ) ≤ 2 * Q ∧
        Nat.Coprime (a * b₁ * b₂) g ∧
        ∀ p ∈ g.primeFactors,
          Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (p : ℝ) := by
      obtain ⟨p, hpΩ, hpg⟩ := Finset.mem_image.mp hg
      obtain ⟨hp₁, _⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hpΩ).1
      obtain ⟨hq, _, hsf, _, hqhi, _, _, hrough⟩ := hS p.1 hp₁
      have hgdvd : g ∣ p.1.1 := by
        rw [← hpg]
        exact Nat.gcd_dvd_left _ _
      have hgpos : 0 < g := by
        rw [← hpg]
        exact Nat.gcd_pos_of_pos_left _ hq
      have hgle : (g : ℝ) ≤ (p.1.1 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hq hgdvd
      refine ⟨hgpos, hsf.of_mul_left.squarefree_of_dvd hgdvd, hgle.trans hqhi,
        (hprim p.1 hp₁).of_dvd_right (dvd_mul_of_dvd_left hgdvd p.1.2), ?_⟩
      intro t ht
      exact hrough t (Nat.primeFactors_mono hgdvd hq.ne' ht)
    have hLall : ∀ r ∈ S.image Prod.snd, L r ⊆ Lall := by
      intro r hr ℓ hℓ
      have hℓne : ℓ ≠ 0 := (hfactor.2.1 r hr ℓ hℓ).1
      have hsupport0 : β.support ⊆ Finset.Icc 0 (0 + NI) := by
        intro n hn
        exact Finset.mem_Icc.mpr
          ⟨Nat.zero_le n, by simpa only [zero_add] using (Finset.mem_Icc.mp (hβsupport hn)).2⟩
      have hnat : ℓ.natAbs * r ≤ NI := hfactor.2.2.1 0 NI hsupport0 r hr ℓ hℓ
      have hRr : R ≤ (r : ℝ) := by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨_, _, _, _, _, hrlow, _, _⟩ := hS p hp
        exact hrlow
      have hreal : (ℓ.natAbs : ℝ) * (r : ℝ) ≤ (NI : ℝ) := by exact_mod_cast hnat
      have hratio : (ℓ.natAbs : ℝ) ≤ (2 * TN) * N / R := by
        apply (le_div_iff₀ hR).2
        calc
          (ℓ.natAbs : ℝ) * R ≤ (ℓ.natAbs : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hRr (Nat.cast_nonneg _)
          _ ≤ (NI : ℝ) := hreal
          _ ≤ TN * N := hNI
          _ ≤ (2 * TN) * N :=
            mul_le_mul_of_nonneg_right (by linarith only [hTNpos]) hN.le
      have hℓLI : ℓ.natAbs ≤ LI := Nat.le_floor hratio
      have hℓabs : |ℓ| ≤ (LI : ℤ) := by
        have hh : (ℓ.natAbs : ℤ) ≤ (LI : ℤ) := by exact_mod_cast hℓLI
        simpa only [Int.natCast_natAbs] using hh
      exact Finset.mem_erase.mpr ⟨hℓne, Finset.mem_Icc.mpr (abs_le.mp hℓabs)⟩
    have hBins (g : ℕ) (hg : g ∈ G) :
        ((bins g).card : ℝ) ≤ Bcount * Real.log x := by
      have hgpos := (hGdata g hg).1
      have hQsquare : 2 * Q ≤ x ^ 2 :=
        (opening_frequency_cutoff_power_bounds x ε M R Q g hxtwo hεone hMone
          hR.le hQ.le hRx hQx hgpos).2
      have hsubset : bins g ⊆ Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1) := by
        intro i hi
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨_, huPos, _, _, htS, _, _, _, _, _⟩ := (hfactor.1 g hg).2 t ht
        have hqPos : 0 < g * t.2.1 * t.2.2.1 := (hSsimple _ htS).1
        have huDvd : t.2.1 ∣ g * t.2.1 * t.2.2.1 :=
          dvd_mul_of_dvd_left (dvd_mul_left t.2.1 g) t.2.2.1
        have huUpper : (t.2.1 : ℝ) ≤ x ^ 2 := by
          calc
            (t.2.1 : ℝ) ≤ ((g * t.2.1 * t.2.2.1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_of_dvd hqPos huDvd
            _ ≤ 2 * Q := by
              obtain ⟨_, _, _, _, hqhi, _, _, _⟩ := hS _ htS
              exact hqhi
            _ ≤ x ^ 2 := hQsquare
        simpa only [Nat.log2_eq_log_two] using
          (opening_selected_dyadic_log_budget x hx1 t.2.1 huPos huUpper).1
      have hcard : ((bins g).card : ℝ) ≤
          ((Finset.range (⌊2 * Real.log x / Real.log 2⌋₊ + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      have hbudget := (opening_selected_dyadic_log_budget x hx1 1 (by decide)
        (by simpa only [Nat.cast_one] using
          (show (1 : ℝ) ≤ x ^ 2 from by nlinarith only [hxtwo]))).2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hnonneg : 0 ≤ (2 / Real.log 2) * Real.log x := by positivity
      calc
        ((bins g).card : ℝ) ≤ 2 * Real.log x / Real.log 2 + 1 := hcard.trans hbudget
        _ = (2 / Real.log 2) * Real.log x + 1 := by ring
        _ ≤ (2 / Real.log 2) * Real.log x + Real.log x := add_le_add_right hlog1 _
        _ ≤ 2 * ((2 / Real.log 2) * Real.log x + Real.log x) := by
          linarith only [hnonneg, hlog0.le]
        _ = Bcount * Real.log x := by dsimp only [Bcount]; ring
    have hShells (g : ℕ) (hg : g ∈ G) : (shells g : ℝ) ≤ Bcount * Real.log x := by
      have hupper := (opening_frequency_cutoff_power_bounds x ε M R Q g
        hxtwo hεone hMone hR.le hQ.le
        hRx hQx (hGdata g hg).1).1
      have hupperReal : H g ≤ x ^ (4 : ℝ) := by
        simpa only [H, Real.rpow_ofNat] using hupper
      simpa only [shells, Bcount] using opening_padded_count x (H g) hxexp hupperReal
    let Ebase : ℝ := M * N ^ 2 / R * (Real.log x) ^ (-D)
    have hEbase : 0 ≤ Ebase := by dsimp only [Ebase]; positivity
    have hSwitch (q : ℕ) (hq : Nat.Coprime (a * b₁ * b₂) q)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        Nat.Coprime (a * b * b') q := by
      have ha : Nat.Coprime a q := hq.coprime_mul_right.coprime_mul_right
      have h₁ : Nat.Coprime b₁ q := hq.coprime_mul_right.coprime_mul_left
      have h₂ : Nat.Coprime b₂ q := hq.coprime_mul_left
      have hside (z : ℕ) (hz : z ∈ ({b₁, b₂} : Finset ℕ)) : Nat.Coprime z q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h₁
        · exact h₂
      exact (ha.mul_left (hside b hb)).mul_left (hside b' hb')
    have hOffDiagonalBound (c : ℕ × ℕ → ℂ)
        (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
        (b : ℕ) (hb : b ∈ ({b₁, b₂} : Finset ℕ))
        (b' : ℕ) (hb' : b' ∈ ({b₁, b₂} : Finset ℕ)) :
        ‖∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else
                    β n₁ * star (β n₂) *
                      ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                        mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                          ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)‖ ≤ Ebase := by
      clear htailAt hzeroAt hdiagonalAt hαmoment
      have hprimSides : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
        fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
      let F : ℕ → ℤ → Finset (ℕ × ℕ × ℕ × ℕ) → Finset ℤ → ℂ :=
        fun g ℓ B J' =>
          ∑ t ∈ B,
            c (g * t.2.1 * t.2.2.1, t.1) * star (c (g * t.2.2.2, t.1)) *
              ((M : ℂ) / ((t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2 : ℕ) : ℂ)) *
                ∑ n ∈ γβ.support.filter (fun n =>
                  Int.gcd n ((t.1 * g * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
                  Int.gcd (n + ℓ * (t.1 : ℤ)) ((g * t.2.2.2 : ℕ) : ℤ) = 1),
                  γβ n * star (γβ (n + ℓ * (t.1 : ℤ))) *
                    (sourceCompatibility t.1 g b b' ℓ n : ℂ) *
                      ∑ h ∈ J', sourcePhi ψM M
                        (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) h *
                          sourceTheta t.1 g t.2.1 t.2.2.1 t.2.2.2 a b b' ℓ n h
      let Jpos : ℕ → Finset ℤ := fun j =>
        Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1))
      let Jneg : ℕ → Finset ℤ := fun j =>
        Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j))
      let Fband : ℕ → ℤ → ℕ → ℕ → Bool → ℂ := fun g ℓ i j side =>
        F g ℓ (block g ℓ i) (if side then Jneg j else Jpos j)
      have hPoint : ∀ g ∈ G, ∀ ℓ ∈ (Finset.Icc (-(LI : ℤ)) (LI : ℤ)).erase 0,
          ∀ i ∈ bins g, ∀ j ∈ Finset.range (shells g), ∀ side : Bool,
            ‖Fband g ℓ i j side‖ ≤
              Kband * M * N * (Int.gcd (g : ℤ) ℓ : ℝ) / (g : ℝ) *
                x ^ (-ε / 4) := by
        intro g hg ℓ _hℓ i _hi j hj side
        by_cases hempty : block g ℓ i = ∅
        · simp only [Fband, F, hempty, Finset.sum_empty, norm_zero]
          positivity
        have hHone : 1 ≤ H g := by
          by_contra hbad
          have hsmallH : H g < 1 := lt_of_not_ge hbad
          simp [shells, hsmallH] at hj
        have hPhase : ∀ t ∈ block g ℓ i,
            ‖c (g * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
            ‖c (g * t.2.2.2, t.1)‖ ≤ 1 := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, hp₂, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          exact ⟨hc _ hp₁, hc _ hp₂⟩
        have hunit (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ block g ℓ i) : t.2.1 = 1 := by
          have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp htA
          rfl
        have hPrimitive : ∀ t ∈ block g ℓ i,
            Nat.Coprime a t.1 ∧ Nat.Coprime b (g * t.2.2.1) ∧
              Nat.Coprime b' (g * t.2.2.2) := by
          intro t ht
          obtain ⟨_, _, _, _, hp₁, hp₂, _, _, _, _⟩ :=
            (hfactor.1 g hg).2 t (Finset.mem_filter.mp ht).1
          have h₁ := hprimSides _ hp₁
          have h₂ := hprimSides _ hp₂
          refine ⟨h₁.coprime_mul_right.coprime_mul_right.of_dvd_right
            (dvd_mul_left _ _), ?_, ?_⟩
          · simpa only [hunit t ht, Nat.mul_one] using
              h₁.coprime_mul_right.coprime_mul_left.of_dvd_right (dvd_mul_right _ _)
          · exact h₂.coprime_mul_left.of_dvd_right (dvd_mul_right _ _)
        have hψNsmall : ∀ t : ℝ,
            ‖ψN t‖ ≤ x ^ (ε / 100) ∧ ‖deriv ψN t‖ ≤ x ^ (ε / 100) :=
          fun t => ⟨(hψNbounds t).1.trans hbetaAt, (hψNbounds t).2.trans hbetaAt⟩
        have hjShell : j ∈ Finset.range (Nat.log 2 ⌊H g⌋₊ + 1) := by
          simpa only [shells, ite_eq_right (not_lt_of_ge hHone)] using hj
        have hShellWindow : 1 ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ H g :=
          (padded_dyadic_cutoff_bounds (H g) hHone).2.2.2.2.2.2 j hjShell
        have hShellUpper : (2 : ℝ) ^ (j + 1) ≤ 2 * H g := by
          calc
            (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ, mul_comm]
            _ ≤ 2 * H g := mul_le_mul_of_nonneg_left hShellWindow.2 zero_le_two
        have hJband : ∀ h ∈ (if side then Jneg j else Jpos j),
            h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H g := by
          intro h hh
          cases side with
          | false =>
            change h ∈ Finset.Ico ((2 : ℤ) ^ j) ((2 : ℤ) ^ (j + 1)) at hh
            have hmem := Finset.mem_Ico.mp hh
            have hpos : 0 < h := (pow_pos (by norm_num : (0 : ℤ) < 2) j).trans_le hmem.1
            refine ⟨ne_of_gt hpos, ?_⟩
            have hreal : (h : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hmem.2
            have hrealpos : 0 ≤ (h : ℝ) := by exact_mod_cast hpos.le
            rw [abs_of_nonneg hrealpos]
            exact hreal.le.trans hShellUpper
          | true =>
            change h ∈ Finset.Ioc (-((2 : ℤ) ^ (j + 1))) (-((2 : ℤ) ^ j)) at hh
            have hmem := Finset.mem_Ioc.mp hh
            have hneg : h < 0 := hmem.2.trans_lt
              (neg_lt_zero.mpr (pow_pos (by norm_num : (0 : ℤ) < 2) j))
            refine ⟨ne_of_lt hneg, ?_⟩
            have hreal : -((2 : ℝ) ^ (j + 1)) < (h : ℝ) := by exact_mod_cast hmem.1
            have hrealneg : (h : ℝ) ≤ 0 := by exact_mod_cast hneg.le
            rw [abs_of_nonpos hrealneg]
            exact (show -(h : ℝ) ≤ (2 : ℝ) ^ (j + 1) by linarith only [hreal]).trans
              hShellUpper
        have hFamily : ∀ t ∈ block g ℓ i,
            t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
            Squarefree (t.1 * g * t.2.1 * t.2.2.1 * t.2.2.2) ∧
            R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
            Q ≤ ((g * t.2.2.1 : ℕ) : ℝ) ∧
            ((g * t.2.2.1 : ℕ) : ℝ) ≤ 2 * Q ∧
            Q ≤ ((g * t.2.2.2 : ℕ) : ℝ) ∧
            ((g * t.2.2.2 : ℕ) : ℝ) ≤ 2 * Q := by
          intro t ht
          have htA : t ∈ 𝒜 g := (Finset.mem_filter.mp ht).1
          obtain ⟨hrt, _, htv, htq, htS₁, htS₂, _, _, hsf, _⟩ :=
            (hfactor.1 g hg).2 t htA
          obtain ⟨_, _, _, hq₁lo, hq₁hi, hrlo, hrhi, _⟩ := hS _ htS₁
          obtain ⟨_, _, _, hq₂lo, hq₂hi, _, _, _⟩ := hS _ htS₂
          refine ⟨hunit t ht, hrt, htv, htq, hsf, hrlo, hrhi, ?_, ?_, hq₂lo, hq₂hi⟩
          · simpa only [hunit t ht, Nat.mul_one] using hq₁lo
          · simpa only [hunit t ht, Nat.mul_one] using hq₁hi
        have hNRsix : N ≤ C₀ * x ^ (δ + 6 * ε) * R := hNR₀.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε]))
              hC₀pos.le) hR.le)
        have hraw := hBandAt x hxband δ hδ M N R Q (H g) γ hM hN hR hQ
          hMNlo₀ hNγ hNRsix hRhi₀ hRQlo₀ hRQhi₀ hγlo hγhi
          g a b b' rfl hHone
          (block g ℓ i) (if side then Jneg j else Jpos j)
          hFamily hJband hPrimitive c hPhase ℓ ψM ψN
          hsM hMbound hψN hsN hψNsmall
        dsimp only at hraw
        dsimp only [Fband, F]
        exact (norm_sum_le _ _).trans hraw
      have htwoQ : 2 * Q ≤ x ^ 2 := by
        calc
          2 * Q ≤ 2 * x := mul_le_mul_of_nonneg_left hQx (by norm_num)
          _ ≤ x * x := mul_le_mul_of_nonneg_right hxtwo hx0.le
          _ = x ^ 2 := (pow_two x).symm
      have hQI : (⌊2 * Q⌋₊ : ℝ) ≤ x ^ 2 :=
        (Nat.floor_le (by positivity : 0 ≤ 2 * Q)).trans htwoQ
      have hGI : ∀ g ∈ G, 0 < g ∧ g ≤ ⌊2 * Q⌋₊ :=
        fun g hg => ⟨(hGdata g hg).1, Nat.le_floor (hGdata g hg).2.2.1⟩
      have hLI : (LI : ℝ) ≤ (2 * TN) * N / R := Nat.floor_le (by positivity)
      have hsum := opening_summed_bands x (ε / 6) Kband Bcount (2 * TN) M N R
        hxexp hKband.le hBcount.le (by positivity) hM.le hN.le hR
        G ⌊2 * Q⌋₊ LI bins shells Fband hGI hQI hLI hBins hShells (by
          simpa only [show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hPoint)
      have hsplit := opening_off_diagonal_split (cM / 2) (2 * TM) M
        (by positivity) hMinterval hM ψM hsM S β c a b b' shells u
        hSsimple hprimSides hu Lall hLall
      have hLogProduct :
          (Real.log x) ^ (4 + D) * (Real.log x) ^ (-D) = (Real.log x) ^ 4 := by
        rw [← Real.rpow_add hlog0, show (4 + D) + (-D) = (4 : ℝ) by ring]
        norm_num
      have hXProduct : x ^ (ε / 4) * x ^ (-ε / 4) = 1 := by
        rw [← Real.rpow_add hx0, show ε / 4 + (-ε / 4) = 0 by ring,
          Real.rpow_zero]
      have hOffScalar :
          Koff * (Real.log x) ^ 4 * x ^ (-ε / 4) ≤ (Real.log x) ^ (-D) := by
        calc
          _ = (Koff * (Real.log x) ^ (4 + D)) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) := by
            calc
              _ = Koff * ((Real.log x) ^ (4 + D) * (Real.log x) ^ (-D)) *
                  x ^ (-ε / 4) := by rw [hLogProduct]
              _ = _ := by ring
          _ ≤ x ^ (ε / 4) *
              ((Real.log x) ^ (-D) * x ^ (-ε / 4)) :=
            mul_le_mul_of_nonneg_right hoffAbsorb (by positivity)
          _ = (Real.log x) ^ (-D) := by
            calc
              _ = (Real.log x) ^ (-D) *
                  (x ^ (ε / 4) * x ^ (-ε / 4)) := by ring
              _ = _ := by rw [hXProduct, mul_one]
      calc
        _ ≤ ∑ g ∈ G, ∑ ℓ ∈ Lall, ∑ i ∈ bins g, ∑ j ∈ Finset.range (shells g),
            (‖F g ℓ (block g ℓ i) (Jpos j)‖ +
              ‖F g ℓ (block g ℓ i) (Jneg j)‖) := hsplit
        _ ≤ 36 * Kband * Bcount ^ 2 * (2 * TN) * (M * N ^ 2 / R) *
            (Real.log x) ^ 4 * x ^ (-ε / 4) := by
          simpa only [Fband, Bool.false_eq_true, ↓reduceIte,
            show -3 * (ε / 6) / 2 = -ε / 4 by ring] using hsum
        _ = (M * N ^ 2 / R) *
            (Koff * (Real.log x) ^ 4 * x ^ (-ε / 4)) := by
          dsimp only [Koff]
          ring
        _ ≤ (M * N ^ 2 / R) * (Real.log x) ^ (-D) :=
          mul_le_mul_of_nonneg_left hOffScalar (by positivity)
        _ = Ebase := rfl
    clear hBandAt hfactor hGdata hLall hBins hShells hu
    have hbaseOne : 1 ≤ M * N ^ 2 / R := by
      have hRsmall : R ≤ C₀ * N := hRhi₀.trans (by
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx1
          (show -2 * ε ≤ 0 by linarith only [hε])
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC₀pos.le) hN.le)
      have hMNbig : C₀ ≤ M * N := by
        calc
          C₀ = C₀ ^ 2 / C₀ := by field_simp
          _ ≤ x / C₀ := div_le_div_of_nonneg_right hC₀square hC₀pos.le
          _ ≤ M * N := hMNlo₀
      apply (le_div_iff₀ hR).mpr
      calc
        1 * R = R := one_mul R
        _ ≤ C₀ * N := hRsmall
        _ ≤ (M * N) * N := mul_le_mul_of_nonneg_right hMNbig hN.le
        _ = M * N ^ 2 := by ring
    have hTailSmall : x ^ (-1 : ℝ) ≤ Ebase := by
      have hlogpower : (Real.log x) ^ D ≤ x := by
        simpa only [one_mul, Real.rpow_one] using htailAbsorb
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hlog0 D) hlogpower
      calc
        x ^ (-1 : ℝ) ≤ (Real.log x) ^ (-D) := by
          simpa only [Real.rpow_neg_one, Real.rpow_neg hlog0.le] using hinv
        _ ≤ M * N ^ 2 / R * (Real.log x) ^ (-D) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hlog0.le _) hbaseOne
    have hRlower : x ^ (-δ - 4 * ε) * N / C₀ ≤ R := by
      calc
        x ^ (-δ - 4 * ε) * N / C₀ = N / (C₀ * x ^ (δ + 4 * ε)) := by
          rw [show -δ - 4 * ε = -(δ + 4 * ε) by ring, Real.rpow_neg hx0.le]
          ring_nf
        _ ≤ R := (div_le_iff₀ (mul_pos hC₀pos (Real.rpow_pos_of_pos hx0 _))).mpr
          (by simpa only [mul_comm, mul_left_comm, mul_assoc] using hNR₀)
    have hScales : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        Q ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 2 * Q ∧
        R ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * R ∧
        (p.1 : ℝ) ≤ x ^ (2 : ℝ) ∧ (p.2 : ℝ) ≤ x ^ (2 : ℝ) := by
      intro p hp
      obtain ⟨hq, hr, _, hqlo, hqhi, hrlo, hrhi, _⟩ := hS p hp
      have hQ2 : 2 * Q ≤ x ^ 2 := by nlinarith only [hQx, hxtwo]
      have hR2 : 2 * R ≤ x ^ 2 := by nlinarith only [hRx, hxtwo]
      exact ⟨hq, hr, hScoprime p hp, hqlo, hqhi, hrlo, hrhi,
        by simpa only [Real.rpow_two] using hqhi.trans hQ2,
        by simpa only [Real.rpow_two] using hrhi.trans hR2⟩
    have hEnergy : ∀ c : ℕ × ℕ → ℂ, (∀ p ∈ S, ‖c p‖ = 1) →
        dispersionEnergy sm w S β c a b₁ b₂ ≤ 13 * Ebase := by
      intro c hc
      have hc' : ∀ p ∈ S, ‖c p‖ ≤ 1 := fun p hp => (hc p hp).le
      let Dcorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n ∈ β.support, β n * star (β n) *
                  (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ)
      let Ocorr : ℕ → ℕ → ℂ := fun b b' =>
        ∑ r ∈ S.image Prod.snd,
          ∑ p₁ ∈ S.filter (fun p => p.2 = r),
            ∑ p₂ ∈ S.filter (fun p => p.2 = r),
              c p₁ * star (c p₂) *
                ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                  if n₁ = n₂ then 0 else β n₁ * star (β n₂) *
                    ∑ h ∈ J (Nat.gcd p₁.1 p₂.1),
                      mixedFiberFourierCoefficient sm w p₁.1 p₂.1 r a b b' n₁ n₂
                        ((h : ZMod (r * Nat.lcm p₁.1 p₂.1)).val)
      apply opening_four_energy sm w S β c a b₁ b₂ Ebase Dcorr Ocorr
      · intro b hb b' hb'
        have hprimitive : ∀ p ∈ S, Nat.Coprime (a * b * b') (p.1 * p.2) :=
          fun p hp => hSwitch _ (hprim p hp) b hb b' hb'
        have htail := htailAt S β c NI M Q R hM hQ hR hβsupport hNIx
          (fun n hn => (hβ n hn).2.2) hc' hScales a b b' hprimitive ψM hψM hsM
          (by
            intro t
            simp only [Real.rpow_zero, mul_one]
            exact ⟨by simpa only [iteratedDeriv_zero] using
              (hCMbound 0 t).trans (le_max_left _ _),
              (hCMbound (k + 2) t).trans (le_max_right _ _)⟩) hMshort
        let V : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun r q₁ q₂ n₁ n₂ =>
          if n₁ = n₂ then (mixedFiberMass sm w q₁ q₂ r a b b' n₁ n₂ : ℂ)
          else mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂ 0 +
            ∑ h ∈ J (Nat.gcd q₁ q₂),
              mixedFiberFourierCoefficient sm w q₁ q₂ r a b b' n₁ n₂
                ((h : ZMod (r * Nat.lcm q₁ q₂)).val)
        have htail' :
            ‖mixedCorrelation sm w S β c a b b' -
                (∑ r ∈ S.image Prod.snd,
                  ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                    ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                      c p₁ * star (c p₂) *
                        ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                          β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂)‖ ≤ x ^ (-1 : ℝ) := by
          clear * - htail
          simpa only [opening_padded_window, V, J, shells, H, sm, w] using htail
        have hidentity := opening_truncated_identity sm w S β c a b b' J
        change
          (∑ r ∈ S.image Prod.snd,
            ∑ p₁ ∈ S.filter (fun p => p.2 = r),
              ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                c p₁ * star (c p₂) *
                  ∑ n₁ ∈ β.support, ∑ n₂ ∈ β.support,
                    β n₁ * star (β n₂) * V r p₁.1 p₂.1 n₁ n₂) =
            Dcorr b b' + offDiagonalZeroMode sm w S β c a b b' + Ocorr b b' at hidentity
        rw [hidentity] at htail'
        refine ⟨htail'.trans hTailSmall, ?_, hOffDiagonalBound c hc' b hb b' hb'⟩
        have hdiag := hdiagonalAt δ hδ γ M Q R NI hγlo hγhi hM hQ hR
          (by simpa only [← hNγ] using hMNlo₀)
          (by simpa only [← hNγ] using hMNhi₀)
          (by simpa only [← hNγ] using hRlower)
          (by simpa only [← hNγ] using hRhi₀) hRQhi₀
          (by simpa only [← hNγ] using hNIscale) S β c hβsupport
          (fun n hn => (hβ n hn).2.2) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hqlo, hqhi, hrlo, hrhi⟩)
          a b b' ψM (by
            intro t
            simpa only [Real.rpow_zero, mul_one, iteratedDeriv_zero, Real.norm_eq_abs]
              using hCMbound 0 t)
        calc
          ‖Dcorr b b'‖ ≤
              ∑ r ∈ S.image Prod.snd,
                ∑ p₁ ∈ S.filter (fun p => p.2 = r),
                  ∑ p₂ ∈ S.filter (fun p => p.2 = r),
                    ‖c p₁ * star (c p₂) *
                      (∑ n ∈ β.support, β n * star (β n) *
                        (mixedFiberMass sm w p₁.1 p₂.1 r a b b' n n : ℂ))‖ := by
            dsimp only [Dcorr]
            apply norm_sum_le_of_le
            intro r _
            apply norm_sum_le_of_le
            intro p₁ _
            exact norm_sum_le _ _
          _ ≤ Ebase := by simpa only [← hNγ, sm, w, Ebase] using hdiag
      · have hz := hzeroAt M N R Q hM hN hR hQ hMone hNx hQx hRhi
          sm S β c a b₁ b₂
          (fun n hn => ⟨hβpos n hn, (hβ n hn).2.1, (hβ n hn).2.2⟩) hc'
          (fun p hp => by
            obtain ⟨hq, hr, hcp, _, hqhi, hrlo, hrhi, _, _⟩ := hScales p hp
            exact ⟨hq, hr, hcp, hrlo, hrhi, hqhi⟩)
          hprim (fun p hp => (hS p hp).2.2.2.2.2.2.2)
        exact hz
    clear hOffDiagonalBound htailAt hzeroAt hdiagonalAt
    have hCauchy := opening_final_cauchy α β S sm w a b₁ b₂ R (13 * Ebase) hR
      (mul_nonneg (by norm_num) hEbase)
      (fun p hp => by
        obtain ⟨hq, hr, _, _, _, _, hrhi, _⟩ := hS p hp
        exact ⟨hq, hr, hrhi⟩) hprim hsm hw0 hw1 hEnergy
    refine opening_cauchy_logarithmic_absorption
      hM hN hR hKα hη hlog1
      ((le_max_right _ _).trans ((le_max_right _ _).trans hxlarge))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hαmoment ?_
    simpa only [Ebase, D] using hCauchy
  obtain ⟨X₀, hX₀⟩ := hmain.exists_forall_of_atTop
  refine ⟨max (Real.exp 1) X₀, le_max_left _ _, ?_⟩
  intro x hx
  exact hX₀ x ((le_max_right _ _).trans hx)

end BI212S

import Conjectures.TwinPrimes.Bgp212PolymathTypeIi.Transfer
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
theorem terminal
    (sieveOmega δ ε C x M N R Q H q γ : ℝ)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q) (hq : 1 ≤ q)
    (hH : H = x ^ ε * R * Q ^ 2 / (q * M))
    (hMN : x / C ≤ M * N) (hNγ : N = x ^ γ)
    (hNR : N ≤ C * x ^ (δ + 6 * ε) * R)
    (hRQ : R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε))
    (hγlo : 1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ)
    (hγhi : γ ≤ 1 / 2 + ε) :
    H * Real.sqrt (8 * R * Q ^ 2 / q) / N ≤ 64 * C ^ 6 * x ^ (-50 * ε) ∧
    H * q / (R * Q ^ 2) ≤ C * x ^ (-40 * ε) := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hHpos : 0 < H := by rw [hH]; positivity
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlogtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogMN := Real.log_le_log (div_pos hxpos hCpos) hMN
  have hlogNR := Real.log_le_log hN hNR
  have hlogRQ := Real.log_le_log (mul_pos hR hQ) hRQ
  have hlogN : Real.log N = γ * Real.log x := by
    rw [hNγ, Real.log_rpow hxpos]
  have hlogH : Real.log H = ε * Real.log x + Real.log R + 2 * Real.log Q -
      Real.log q - Real.log M := by
    rw [hH]
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
      Real.log_rpow, Nat.cast_ofNat]
    ring
  simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_rpow]
    at hlogMN hlogNR hlogRQ
  have hγlower := mul_le_mul_of_nonneg_right hγlo hlogx
  have hγupper := mul_le_mul_of_nonneg_right hγhi hlogx
  have hepslog : 0 ≤ ε * Real.log x := mul_nonneg hε.le hlogx
  have hsmalllog := mul_le_mul_of_nonneg_right hεsmall hlogx
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.sqrt_eq_rpow, Real.log_div, Real.log_mul,
      Real.log_pow, Real.log_rpow, Nat.cast_ofNat]
    rw [hlogH]
    rw [show Real.log 64 = 6 * Real.log 2 by
          convert Real.log_pow (2:ℝ) 6 using 1 <;> norm_num,
        show Real.log 8 = 3 * Real.log 2 by
          convert Real.log_pow (2:ℝ) 3 using 1 <;> norm_num]
    linarith only [hlogMN, hlogNR, hlogRQ, hlogN, hγlower,
      hlogC, hlogq, hlogtwo, hepslog]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow,
      Real.log_rpow, Nat.cast_ofNat]
    rw [hlogH]
    nlinarith only [hlogMN, hlogN, hγupper, hsmalllog, hlogx]

theorem geometry
    (sieveOmega δ ε C x N R Q γ : ℝ) (r q₀ q₁ q₂ : ℕ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hC : 1 ≤ C) (hx : 1 ≤ x) (hlarge : 100 * C ^ 10 ≤ x ^ ε)
    (hN : 0 < N) (hR : 0 < R) (hQ : 0 < Q)
    (hNγ : N = x ^ γ) (hNR : N ≤ C * x ^ (δ + 6 * ε) * R)
    (hRQlo : x ^ (1 / 2 - ε) ≤ C * R * Q)
    (hRQhi : R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε))
    (hγlo : 1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ)
    (hγhi : γ ≤ 1 / 2 + ε)
    (hr : 0 < r) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hRr : R ≤ (r : ℝ)) (hrR : (r : ℝ) ≤ 2 * R)
    (hq₁lo : Q ≤ (q₀ * q₁ : ℕ)) (hq₁hi : (q₀ * q₁ : ℕ) ≤ 2 * Q)
    (_hq₂lo : Q ≤ (q₀ * q₂ : ℕ)) (hq₂hi : (q₀ * q₂ : ℕ) ≤ 2 * Q) :
    let P : ℕ := r * q₀ * q₁ * q₂
    (q₀ : ℝ) ≤ N ∧ (P : ℝ) ≤ x ^ (10 : ℝ) ∧
      N ≤ (P : ℝ) ^ (3 : ℝ) ∧
      (P : ℝ) ≤ 8 * R * Q ^ 2 / (q₀ : ℝ) ∧
      R * Q ≤ (P : ℝ) := by
  intro P
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hqpos : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hqone : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hPpos : (0 : ℝ) < P := by dsimp only [P]; positivity
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog2_100 : Real.log 2 ≤ Real.log 100 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlog8_100 : Real.log 8 ≤ Real.log 100 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hloglarge := Real.log_le_log (by positivity : 0 < 100 * C ^ 10) hlarge
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow,
    Nat.cast_ofNat] at hloglarge
  have hlogNR := Real.log_le_log hN hNR
  have hlogRQhi := Real.log_le_log (mul_pos hR hQ) hRQhi
  have hlogRQlo := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hRQlo
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
    at hlogNR hlogRQhi hlogRQlo
  have hlogN : Real.log N = γ * Real.log x := by rw [hNγ, Real.log_rpow hxpos]
  have hγlower := mul_le_mul_of_nonneg_right hγlo hlogx
  have hγupper := mul_le_mul_of_nonneg_right hγhi hlogx
  have hωlog : 0 ≤ sieveOmega * Real.log x := mul_nonneg hω.le hlogx
  have hδlog : 0 ≤ δ * Real.log x := mul_nonneg hδ.le hlogx
  have hεlog : 0 ≤ ε * Real.log x := mul_nonneg hε.le hlogx
  have hsmalllog := mul_le_mul_of_nonneg_right hεsmall hlogx
  have hPupper : (P : ℝ) ≤ 8 * R * Q ^ 2 / (q₀ : ℝ) := by
    apply (le_div_iff₀ hqpos).mpr
    calc
      (P : ℝ) * (q₀ : ℝ) =
          (r : ℝ) * ((q₀ * q₁ : ℕ) : ℝ) * ((q₀ * q₂ : ℕ) : ℝ) := by
        dsimp only [P]
        push_cast
        ring
      _ ≤ (2 * R) * (2 * Q) * (2 * Q) := by gcongr
      _ = _ := by ring
  have hPlower : R * Q ≤ (P : ℝ) := by
    have hq₂one : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
    calc
      R * Q ≤ (r : ℝ) * ((q₀ * q₁ : ℕ) : ℝ) :=
        mul_le_mul hRr hq₁lo hQ.le (Nat.cast_nonneg _)
      _ ≤ (r : ℝ) * ((q₀ * q₁ : ℕ) : ℝ) * (q₂ : ℝ) :=
        le_mul_of_one_le_right (by positivity) hq₂one
      _ = _ := by dsimp only [P]; push_cast; ring
  have hqN : (q₀ : ℝ) ≤ N := by
    have hqQ : (q₀ : ℝ) ≤ 2 * Q := by
      have hqmul : (q₀ : ℝ) ≤ ((q₀ * q₁ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right q₀ hq₁
      exact hqmul.trans hq₁hi
    apply hqQ.trans
    apply (Real.log_le_log_iff (by positivity) hN).mp
    rw [Real.log_mul (by norm_num) hQ.ne']
    nlinarith only [hlogNR, hlogRQhi, hloglarge, hlog2_100, hlogN,
      hγlower, hωlog, hδlog, hεlog, hlogC,hlogx]
  have hPx : (P : ℝ) ≤ x ^ (10 : ℝ) := by
    have hP' : (P : ℝ) ≤ 8 * R * Q ^ 2 :=
      hPupper.trans (div_le_self (by positivity) hqone)
    have hlogP := Real.log_le_log hPpos hP'
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat]
      at hlogP
    apply (Real.log_le_log_iff hPpos (Real.rpow_pos_of_pos hxpos _)).mp
    rw [Real.log_rpow hxpos]
    nlinarith only [hlogP, hlogNR, hlogRQhi, hloglarge, hlog8_100, hlogN,
      hγlower, hωlog, hδlog, hεlog, hlogC, hlogx]
  have hNP : N ≤ (P : ℝ) ^ (3 : ℝ) := by
    have hlogP := Real.log_le_log (mul_pos hR hQ) hPlower
    rw [Real.log_mul hR.ne' hQ.ne'] at hlogP
    apply (Real.log_le_log_iff hN (Real.rpow_pos_of_pos hPpos _)).mp
    rw [Real.log_rpow hPpos]
    nlinarith only [hlogP, hlogRQlo, hloglarge, hlogN, hγupper,
      hsmalllog, hlogC, hlogx, hlog2, hlog2_100]
  exact ⟨hqN, hPx, hNP, hPupper, hPlower⟩

open Classical in
theorem fiber
    (sieveOmega ε C cN TN L : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hC : 1 ≤ C) (hcN : 0 < cN) (_hNT : cN ≤ TN) (hL : 0 ≤ L) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ δ : ℝ, 0 < δ →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 6 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        x ^ (1 / 2 - ε) ≤ C * R * Q →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 + ε →
      ∀ r q₀ a b₁ b₂ : ℕ, 0 < r → 0 < q₀ →
        R ≤ (r : ℝ) → (r : ℝ) ≤ 2 * R →
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (F : Finset (ℕ × ℕ)) (J : Finset ℤ),
        (∀ q ∈ F,
          0 < q.1 ∧ 0 < q.2 ∧ Squarefree (r * q₀ * q.1 * q.2) ∧
          Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        Nat.Coprime a r →
        (∀ q ∈ F, Nat.Coprime b₁ (q₀ * q.1) ∧ Nat.Coprime b₂ (q₀ * q.2)) →
      ∀ (ℓ : ℤ) (ψN : ℝ → ℂ),
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc cN TN →
        (∀ t : ℝ, ‖ψN t‖ ≤ x ^ (ε / 100) ∧ ‖deriv ψN t‖ ≤ x ^ (ε / 100)) →
      ∀ (c : (ℕ × ℕ) → ℤ → ℂ), (∀ q ∈ F, ∀ h ∈ J, ‖c q h‖ ≤ L) →
      let β : ℕ →₀ ℂ := positiveCompactProfileSequence ψN TN N 0
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      (∑ q ∈ F, ‖∑ n ∈ βℤ.support,
        βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) := by
  obtain ⟨K₀, hK₀, hsingle⟩ := sourceTheta_single_smooth_bounds
    (max 1 TN) 1 2 (ε / 1000) (le_max_left _ _) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨Cτ, hCτ, hτraw⟩ := exists_card_divisors_bound (by positivity : 0 < ε / 2000)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 200)).eventually_ge_atTop Cτ)
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually_ge_atTop (100 * C ^ 10))
  let K : ℝ := 4 * K₀ * (L + 1) * (320 * C ^ 6 + 8 * C)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, max 1 (max X₁ X₂), hK, le_max_left _ _, ?_⟩
  intro x hx δ hδ M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQlo hRQhi hγlo hγhi
    r q₀ a b₁ b₂ hr hq₀ hRr hrR hH hHone F J hF hJ ha hb ℓ ψN
    hψ hψs hψb c hc β βℤ
  have hxone : 1 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  have hlarge : 100 * C ^ 10 ≤ x ^ ε :=
    hX₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hτconstant : Cτ ≤ x ^ (ε / 200) :=
    hX₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hqpos : (0 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hqone : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  let D : ℝ := x ^ (ε / 100)
  have hDpos : 0 < D := Real.rpow_pos_of_pos hxpos _
  have hDone : 1 ≤ D := Real.one_le_rpow hxone (by positivity)
  have hτ (n : ℕ) (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ (10 : ℝ)) :
      (n.divisors.card : ℝ) ≤ D := by
    calc
      _ ≤ Cτ * (n : ℝ) ^ (ε / 2000) := hτraw n hn.ne'
      _ ≤ x ^ (ε / 200) * (x ^ (10 : ℝ)) ^ (ε / 2000) :=
        mul_le_mul hτconstant
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hnx (by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hxpos.le _)
      _ = D := by
        rw [← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
        congr 1
        ring
  let P : (ℕ × ℕ) → ℕ := fun q => r * q₀ * q.1 * q.2
  have hmod (q : ℕ × ℕ) (hq : q ∈ F) :
      (q₀ : ℝ) ≤ N ∧ (P q : ℝ) ≤ x ^ (10 : ℝ) ∧
        N ≤ (P q : ℝ) ^ (3 : ℝ) ∧
        (P q : ℝ) ≤ 8 * R * Q ^ 2 / (q₀ : ℝ) ∧ R * Q ≤ (P q : ℝ) := by
    rcases hF q hq with ⟨hq₁, hq₂, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    exact geometry sieveOmega δ ε C x N R Q γ r q₀ q.1 q.2
      hω hδ hε hεsmall hC hxone hlarge hN hR hQ hNγ hNR hRQlo hRQhi hγlo hγhi
      hr hq₀ hq₁ hq₂ hRr hrR hq₁lo hq₁hi hq₂lo hq₂hi
  have hPlower (q : ℕ × ℕ) (hq : q ∈ F) :
      R * Q ^ 2 / (q₀ : ℝ) ≤ (P q : ℝ) := by
    rcases hF q hq with ⟨_, _, _, hq₁lo, _, hq₂lo, _⟩
    apply (div_le_iff₀ hqpos).mpr
    calc
      R * Q ^ 2 = R * Q * Q := by ring
      _ ≤ (r : ℝ) * ((q₀ * q.1 : ℕ) : ℝ) * ((q₀ * q.2 : ℕ) : ℝ) :=
        mul_le_mul (mul_le_mul hRr hq₁lo hQ.le (Nat.cast_nonneg _))
          hq₂lo hQ.le (by positivity)
      _ = _ := by dsimp only [P]; push_cast; ring
  have hPη (q : ℕ × ℕ) (hq : q ∈ F) : (P q : ℝ) ^ (ε / 1000) ≤ D := by
    calc
      _ ≤ (x ^ (10 : ℝ)) ^ (ε / 1000) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hmod q hq).2.1 (by positivity)
      _ = D := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
  let HN : ℕ := ⌊2 * H⌋₊
  have hHN : (HN : ℝ) ≤ 2 * H := Nat.floor_le (by positivity)
  have hJnat (h : ℤ) (hh : h ∈ J) : h ≠ 0 ∧ -(HN : ℤ) ≤ h ∧ h ≤ (HN : ℤ) := by
    have hcast : (h.natAbs : ℝ) = |(h : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hreal : (h.natAbs : ℝ) ≤ 2 * H := by rw [hcast]; exact (hJ h hh).2
    have habs : h.natAbs ≤ HN :=
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * H)).mpr hreal
    exact ⟨(hJ h hh).1, by omega, by omega⟩
  have hJcard : (J.card : ℝ) ≤ 5 * H := by
    have hsub : J ⊆ Finset.Icc (-(HN : ℤ)) (HN : ℤ) :=
      fun h hh => Finset.mem_Icc.mpr (hJnat h hh).2
    have hcard : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) = 2 * (HN : ℝ) + 1 := by
      have hh := Int.card_Icc_of_le (a := -(HN : ℤ)) (b := (HN : ℤ)) (by omega)
      have hh' : ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) =
          (HN : ℝ) + 1 - (-(HN : ℝ)) := by exact_mod_cast hh
      linarith only [hh']
    calc
      (J.card : ℝ) ≤ ((Finset.Icc (-(HN : ℤ)) (HN : ℤ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = 2 * (HN : ℝ) + 1 := hcard
      _ ≤ 5 * H := by linarith only [hHN, hHone]
  have hcoordinate (q : ℕ × ℕ) (hq : q ∈ F) :
      (q.1 : ℝ) ≤ 2 * Q / (q₀ : ℝ) ∧ (q.2 : ℝ) ≤ 2 * Q / (q₀ : ℝ) := by
    rcases hF q hq with ⟨_, _, _, _, hq₁hi, _, hq₂hi⟩
    constructor <;> apply (le_div_iff₀ hqpos).mpr
    · simpa only [Nat.cast_mul, mul_comm] using hq₁hi
    · simpa only [Nat.cast_mul, mul_comm] using hq₂hi
  have hFcard : (F.card : ℝ) ≤ 4 * Q ^ 2 / (q₀ : ℝ) ^ 2 := by
    let QN : ℕ := ⌊2 * Q / (q₀ : ℝ)⌋₊
    have hsub : F ⊆ (Finset.Icc 1 QN) ×ˢ (Finset.Icc 1 QN) := by
      intro q hq
      apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨(hF q hq).1,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate q hq).1⟩
      · exact Finset.mem_Icc.mpr ⟨(hF q hq).2.1,
          (Nat.le_floor_iff (by positivity)).mpr (hcoordinate q hq).2⟩
    have hcard : F.card ≤ QN ^ 2 := by
      simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, pow_two] using
        Finset.card_le_card hsub
    calc
      (F.card : ℝ) ≤ (QN : ℝ) ^ 2 := by exact_mod_cast hcard
      _ ≤ (2 * Q / (q₀ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      _ = _ := by ring
  let B : ℝ := Real.sqrt (8 * R * Q ^ 2 / (q₀ : ℝ))
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hscale := terminal sieveOmega δ ε C x M N R Q H
    (q₀ : ℝ) γ hC hxone hε hεsmall hM hN hR hQ hqone hH hMN hNγ hNR hRQhi hγlo hγhi
  have hdeep : H * B ≤ 64 * C ^ 6 * N * x ^ (-50 * ε) := by
    have hh := (div_le_iff₀ hN).mp hscale.1
    dsimp only [B]
    nlinarith only [hh]
  have hmeanScale : H * N * (q₀ : ℝ) / (R * Q ^ 2) ≤
      2 * C * N * x ^ (-40 * ε) := by
    calc
      _ = N * (H * (q₀ : ℝ) / (R * Q ^ 2)) := by ring
      _ ≤ N * (C * x ^ (-40 * ε)) := mul_le_mul_of_nonneg_left hscale.2 hN.le
      _ ≤ _ := by rw [show N * (C * x ^ (-40 * ε)) = C * N * x ^ (-40 * ε) by ring]; gcongr; linarith
  let g : ℝ := (Int.gcd (q₀ : ℤ) ℓ : ℝ)
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  obtain ⟨φ, hφ, hφs, hφb, hφeq⟩ := sourceSmoothFactor_normalized_pair
    cN TN D (((ℓ * (r : ℤ) : ℤ) : ℝ) / N) hcN hDpos ψN hψ hψs hψb
  have hβ (n : ℤ) : βℤ n = ψN ((n : ℝ) / N) :=
    positiveCompactProfileSequence_intCast_eq cN TN N hcN hN ψN hψs n
  have hproduct (n : ℤ) :
      βℤ n * star (βℤ (n + ℓ * (r : ℤ))) = ((D ^ 2 : ℝ) : ℂ) * φ ((n : ℝ) / N) := by
    rw [hβ, hβ]
    rw [show (((n + ℓ * (r : ℤ) : ℤ) : ℝ) / N) =
      (n : ℝ) / N + ((ℓ * (r : ℤ) : ℤ) : ℝ) / N by push_cast; ring]
    exact hφeq _
  have hφzero (n : ℤ) (hn : n ∉ βℤ.support) : φ ((n : ℝ) / N) = 0 := by
    have hh := hproduct n
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by exact_mod_cast (sq_pos_of_pos hDpos).ne')
  let I := Finset.Icc (⌈-((max 1 TN) * N)⌉ : ℤ) (⌊(max 1 TN) * N⌋ : ℤ)
  let S : (ℕ × ℕ) → ℤ → ℂ := fun q h =>
    ∑ n ∈ I, φ ((n : ℝ) / N) * (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
      sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h
  have hlocal (q : ℕ × ℕ) (hq : q ∈ F) (h : ℤ) :
      (∑ n ∈ βℤ.support, φ ((n : ℝ) / N) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h) = S q h ∧
      ‖S q h‖ ≤ K₀ * D * g *
        (B + (N * (q₀ : ℝ) / (R * Q ^ 2)) *
          (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ)) := by
    rcases hF q hq with ⟨hq₁, hq₂, hsq, _, _, _, _⟩
    have hh := hsingle r q₀ q.1 q.2 a b₁ b₂ hsq ha (hb q hq).1 (hb q hq).2
      ℓ h N 0 (hmod q hq).1 (hmod q hq).2.2.1 φ hφ hφs hφb
    dsimp only at hh
    simp only [sub_zero, zero_sub, zero_add] at hh
    change (∑' n : ℤ, φ ((n : ℝ) / N) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h) = S q h ∧ _ at hh
    constructor
    · rw [← hh.1]
      symm
      apply tsum_eq_sum
      intro n hn
      simp only [hφzero n hn, zero_mul]
    · have hd := hh.2.1
      have hroot : Real.sqrt (((P q / q₀ : ℕ) : ℝ)) ≤ B := by
        apply Real.sqrt_le_sqrt
        exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (hmod q hq).2.2.2.1
      have hmean : (N / (q₀ : ℝ)) *
          ((Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ) / (r * q.1 * q.2 : ℕ)) ≤
          (N * (q₀ : ℝ) / (R * Q ^ 2)) *
            (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ) := by
        have hPpos : (0 : ℝ) < P q := by dsimp only [P]; positivity
        have hinv : N / (P q : ℝ) ≤ N * (q₀ : ℝ) / (R * Q ^ 2) := by
          calc
            N / (P q : ℝ) ≤ N / (R * Q ^ 2 / (q₀ : ℝ)) :=
              div_le_div_of_nonneg_left hN.le (by positivity) (hPlower q hq)
            _ = _ := by field_simp
        calc
          _ = (N / (P q : ℝ)) * (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ) := by
            dsimp only [P]
            push_cast
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _)
      exact hd.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hPη q hq) hK₀.le) hg0)
        (add_le_add hroot hmean) (by positivity) (by positivity))
  have hgcd (q : ℕ × ℕ) (hq : q ∈ F) :
      (∑ h ∈ J, (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ)) ≤ 4 * H * D := by
    have hq₁ := (hF q hq).1
    have hq₂ := (hF q hq).2.1
    have hdpos : 0 < r * q.1 * q.2 := by positivity
    have hdP : r * q.1 * q.2 ≤ P q := by
      simpa only [P, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
        Nat.le_mul_of_pos_right (r * q.1 * q.2) hq₀
    have hdτ := hτ (r * q.1 * q.2) hdpos
      ((Nat.cast_le.mpr hdP).trans (hmod q hq).2.1)
    calc
      _ ≤ 2 * (HN : ℝ) * ((r * q.1 * q.2).divisors.card : ℝ) :=
        sourceSmoothFactor_signed_gcd_sum_le _ HN hdpos J hJnat
      _ ≤ 2 * (2 * H) * D := by gcongr
      _ = _ := by ring
  have hrow (q : ℕ × ℕ) (hq : q ∈ F) :
      ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖ ≤
      K₀ * L * g * D ^ 3 *
        (5 * H * B + 4 * H * N * (q₀ : ℝ) / (R * Q ^ 2) * D) := by
    have heq :
        (∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
          (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
          ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h) =
        ((D ^ 2 : ℝ) : ℂ) * ∑ h ∈ J, c q h * S q h := by
      simp_rw [hproduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      rw [← (hlocal q hq h).1]
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg D)]
    calc
      D ^ 2 * ‖∑ h ∈ J, c q h * S q h‖ ≤ D ^ 2 * ∑ h ∈ J,
          L * (K₀ * D * g * (B + (N * (q₀ : ℝ) / (R * Q ^ 2)) *
            (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ))) := by
        apply mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
        apply norm_sum_le_of_le
        intro h hh
        rw [norm_mul]
        exact mul_le_mul (hc q hq h hh) (hlocal q hq h).2 (norm_nonneg _) hL
      _ = K₀ * L * g * D ^ 3 *
          ((J.card : ℝ) * B + (N * (q₀ : ℝ) / (R * Q ^ 2)) *
            ∑ h ∈ J, (Int.gcd h ((r * q.1 * q.2 : ℕ) : ℤ) : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
        ring
      _ ≤ K₀ * L * g * D ^ 3 *
          ((5 * H) * B + (N * (q₀ : ℝ) / (R * Q ^ 2)) * (4 * H * D)) := by
        apply mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right hJcard hB0)
          (mul_le_mul_of_nonneg_left (hgcd q hq) (by positivity))
      _ = _ := by ring
  have hbracket :
      5 * H * B + 4 * H * N * (q₀ : ℝ) / (R * Q ^ 2) * D ≤
        (320 * C ^ 6 + 8 * C) * N * D * x ^ (-40 * ε) := by
    have hpow : x ^ (-50 * ε) ≤ x ^ (-40 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
    have hfirst : 5 * H * B ≤ 320 * C ^ 6 * N * D * x ^ (-40 * ε) := by
      calc
        5 * H * B ≤ 320 * C ^ 6 * N * x ^ (-50 * ε) := by nlinarith only [hdeep]
        _ ≤ 320 * C ^ 6 * N * x ^ (-40 * ε) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hDone
            (show 0 ≤ 320 * C ^ 6 * N * x ^ (-40 * ε) by positivity)
          nlinarith only [hh]
    have hsecond : 4 * H * N * (q₀ : ℝ) / (R * Q ^ 2) * D ≤
        8 * C * N * D * x ^ (-40 * ε) := by
      calc
        _ = (H * N * (q₀ : ℝ) / (R * Q ^ 2)) * (4 * D) := by ring
        _ ≤ (2 * C * N * x ^ (-40 * ε)) * (4 * D) :=
          mul_le_mul_of_nonneg_right hmeanScale (by positivity)
        _ = _ := by ring
    nlinarith only [hfirst, hsecond]
  have hpower : D ^ 4 * x ^ (-40 * ε) ≤ x ^ (-ε / 4) := by
    calc
      D ^ 4 * x ^ (-40 * ε) = x ^ ((ε / 100) * 4 + (-40 * ε)) := by
        dsimp only [D]
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        simp only [Nat.cast_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hxone (by linarith)
  have hrowfinal (q : ℕ × ℕ) (hq : q ∈ F) :
      ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
        (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, c q h * sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖ ≤
        K₀ * (L + 1) * (320 * C ^ 6 + 8 * C) * g * N * x ^ (-ε / 4) := by
    apply (hrow q hq).trans
    calc
      _ ≤ K₀ * L * g * D ^ 3 *
          ((320 * C ^ 6 + 8 * C) * N * D * x ^ (-40 * ε)) :=
        mul_le_mul_of_nonneg_left hbracket (by positivity)
      _ = (K₀ * L * (320 * C ^ 6 + 8 * C) * g * N) *
          (D ^ 4 * x ^ (-40 * ε)) := by ring
      _ ≤ (K₀ * L * (320 * C ^ 6 + 8 * C) * g * N) * x ^ (-ε / 4) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ ∑ _q ∈ F, K₀ * (L + 1) * (320 * C ^ 6 + 8 * C) * g * N * x ^ (-ε / 4) :=
      Finset.sum_le_sum hrowfinal
    _ = (F.card : ℝ) *
        (K₀ * (L + 1) * (320 * C ^ 6 + 8 * C) * g * N * x ^ (-ε / 4)) := by simp
    _ ≤ (4 * Q ^ 2 / (q₀ : ℝ) ^ 2) *
        (K₀ * (L + 1) * (320 * C ^ 6 + 8 * C) * g * N * x ^ (-ε / 4)) :=
      mul_le_mul_of_nonneg_right hFcard (by positivity)
    _ = _ := by dsimp only [K, g]; ring

open Classical in
theorem band
    (sieveOmega ε C cM TM cN TN LM : ℝ)
    (hω : 0 < sieveOmega) (hε : 0 < ε) (hεsmall : ε ≤ 1 / 1000)
    (hC : 1 ≤ C) (hcM : 0 < cM) (hMT : cM ≤ TM)
    (hcN : 0 < cN) (hNT : cN ≤ TN) (hLM : 0 ≤ LM) :
    ∃ K X : ℝ, 0 < K ∧ 1 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ δ : ℝ, 0 < δ →
      ∀ M N R Q H γ : ℝ,
        0 < M → 0 < N → 0 < R → 0 < Q →
        x / C ≤ M * N → N = x ^ γ →
        N ≤ C * x ^ (δ + 6 * ε) * R →
        R ≤ C * x ^ (-2 * ε) * N →
        x ^ (1 / 2 - ε) ≤ C * R * Q →
        R * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
        1 / 3 + 4 * sieveOmega + δ + 100 * ε ≤ γ →
        γ ≤ 1 / 2 + ε →
      ∀ q₀ a b₁ b₂ : ℕ,
        H = x ^ ε * R * Q ^ 2 / ((q₀ : ℝ) * M) → 1 ≤ H →
      ∀ (𝒜 : Finset (ℕ × ℕ × ℕ × ℕ)) (J : Finset ℤ),
        (∀ t ∈ 𝒜,
          t.2.1 = 1 ∧ 0 < t.1 ∧ 0 < t.2.2.1 ∧ 0 < t.2.2.2 ∧
          Squarefree (t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2) ∧
          R ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * R ∧
          Q ≤ (q₀ * t.2.2.1 : ℕ) ∧ (q₀ * t.2.2.1 : ℕ) ≤ 2 * Q ∧
          Q ≤ (q₀ * t.2.2.2 : ℕ) ∧ (q₀ * t.2.2.2 : ℕ) ≤ 2 * Q) →
        (∀ h ∈ J, h ≠ 0 ∧ |(h : ℝ)| ≤ 2 * H) →
        (∀ t ∈ 𝒜, Nat.Coprime a t.1 ∧
          Nat.Coprime b₁ (q₀ * t.2.2.1) ∧ Nat.Coprime b₂ (q₀ * t.2.2.2)) →
      ∀ (ν : ℕ × ℕ → ℂ),
        (∀ t ∈ 𝒜,
          ‖ν (q₀ * t.2.1 * t.2.2.1, t.1)‖ ≤ 1 ∧
          ‖ν (q₀ * t.2.2.2, t.1)‖ ≤ 1) →
      ∀ (ℓ : ℤ) (ψM : ℝ → ℝ) (ψN : ℝ → ℂ),
        Function.support ψM ⊆ Set.Icc cM TM → (∀ t : ℝ, |ψM t| ≤ LM) →
        ContDiff ℝ 1 ψN → Function.support ψN ⊆ Set.Icc cN TN →
        (∀ t : ℝ, ‖ψN t‖ ≤ x ^ (ε / 100) ∧ ‖deriv ψN t‖ ≤ x ^ (ε / 100)) →
      let β : ℕ →₀ ℂ := positiveCompactProfileSequence ψN TN N 0
      let βℤ : ℤ →₀ ℂ := Finsupp.embDomain (Nat.castEmbedding : ℕ ↪ ℤ) β
      let P : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun t =>
        t.1 * q₀ * t.2.1 * t.2.2.1 * t.2.2.2
      (∑ t ∈ 𝒜,
        ‖ν (q₀ * t.2.1 * t.2.2.1, t.1) * star (ν (q₀ * t.2.2.2, t.1)) *
          ((M : ℂ) / (P t : ℂ)) *
            ∑ n ∈ βℤ.support.filter (fun n =>
              Int.gcd n ((t.1 * q₀ * t.2.1 * t.2.2.1 : ℕ) : ℤ) = 1 ∧
              Int.gcd (n + ℓ * (t.1 : ℤ)) ((q₀ * t.2.2.2 : ℕ) : ℤ) = 1),
              βℤ n * star (βℤ (n + ℓ * (t.1 : ℤ))) *
                (sourceCompatibility t.1 q₀ b₁ b₂ ℓ n : ℂ) *
                  ∑ h ∈ J, sourcePhi ψM M (P t) h *
                    sourceTheta t.1 q₀ t.2.1 t.2.2.1 t.2.2.2 a b₁ b₂ ℓ n h‖) ≤
        K * M * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) * x ^ (-ε / 4) := by
  have hTM : 0 < TM := hcM.trans_le hMT
  have hPhiBound : 0 ≤ TM * LM := mul_nonneg hTM.le hLM
  obtain ⟨K, X, hK, hX, hfiber⟩ := fiber
    sieveOmega ε C cN TN (TM * LM) hω hε hεsmall hC hcN hNT hPhiBound
  refine ⟨2 * K, X, mul_pos (by norm_num) hK, hX, ?_⟩
  intro x hx δ hδ M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQlo hRQ hγlo hγhi
    q₀ a b₁ b₂ hH hHone 𝒜 J h𝒜 hJ hprimitive ν hν ℓ ψM ψN hψMs hψMb
    hψN hψNs hψNb β βℤ P
  have hxone : 1 ≤ x := hX.trans hx
  have hxpos : 0 < x := zero_lt_one.trans_le hxone
  by_cases h𝒜empty : 𝒜 = ∅
  · simp only [h𝒜empty, Finset.sum_empty]
    positivity
  obtain ⟨t₀', ht₀'⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒜empty
  have hsf := (h𝒜 t₀' ht₀').2.2.2.2.1
  have hq₀ : 0 < q₀ :=
    Nat.pos_of_ne_zero hsf.of_mul_left.of_mul_left.of_mul_left.of_mul_right.ne_zero
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hq₀
  have hPhi (d : ℕ) (h : ℤ) : ‖sourcePhi ψM M d h‖ ≤ TM * LM := by
    have hb := sourcePhiRealFactor_sampling_and_norm cM TM M LM hcM hMT hM hLM
      ψM hψMs hψMb d h
    have heq := hb.2.1 1
    simp only [Nat.cast_one, Nat.one_mul] at heq
    simpa only [heq] using hb.2.2 (1 : ℝ)
  let Rs : Finset ℕ := 𝒜.image Prod.fst
  let F : ℕ → Finset (ℕ × ℕ) := fun r =>
    (𝒜.filter (fun t => t.1 = r)).image (fun t => t.2.2)
  let w : ℕ → (ℕ × ℕ) → ℝ := fun r q =>
    ‖∑ n ∈ βℤ.support, βℤ n * star (βℤ (n + ℓ * (r : ℤ))) *
      (sourceCompatibility r q₀ b₁ b₂ ℓ n : ℂ) *
        ∑ h ∈ J, sourcePhi ψM M (r * q₀ * q.1 * q.2) h *
          sourceTheta r q₀ 1 q.1 q.2 a b₁ b₂ ℓ n h‖
  have hw (r : ℕ) (q : ℕ × ℕ) : 0 ≤ w r q := norm_nonneg _
  have hF (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      0 < q.1 ∧ 0 < q.2 ∧ Squarefree (r * q₀ * q.1 * q.2) ∧
        Q ≤ (q₀ * q.1 : ℕ) ∧ (q₀ * q.1 : ℕ) ≤ 2 * Q ∧
        Q ≤ (q₀ * q.2 : ℕ) ∧ (q₀ * q.2 : ℕ) ≤ 2 * Q := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, _, hq₁, hq₂, hsf, _, _, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩ := h𝒜 t htA
    refine ⟨hq₁, hq₂, ?_, hq₁lo, hq₁hi, hq₂lo, hq₂hi⟩
    simpa only [hu, Nat.mul_one, htr] using hsf
  have hFprimitive (r : ℕ) (q : ℕ × ℕ) (hq : q ∈ F r) :
      Nat.Coprime b₁ (q₀ * q.1) ∧ Nat.Coprime b₂ (q₀ * q.2) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    exact (hprimitive t (Finset.mem_filter.mp ht).1).2
  have hrow (t : ℕ × ℕ × ℕ × ℕ) (ht : t ∈ 𝒜) := by
    obtain ⟨hu, hr, hv, hq₂, _, hRr, _, hQ₁, _, hQ₂, _⟩ := h𝒜 t ht
    have hraw := sourceHighGamma_weighted_row_norm t.1 q₀ t.2.1 t.2.2.1 t.2.2.2
      a b₁ b₂ ℓ M R Q hM hR hQ hr hq₀ (by omega) hv hq₂ hRr
      (by simpa only [hu, Nat.mul_one] using hQ₁) hQ₂
      (ν (q₀ * t.2.1 * t.2.2.1, t.1)) (ν (q₀ * t.2.2.2, t.1))
      (hν t ht).1 (hν t ht).2 βℤ.support J βℤ (fun h => sourcePhi ψM M (P t) h)
    dsimp only at hraw
    conv_rhs at hraw => simp only [P, hu, Nat.mul_one]
    exact hraw
  have hlocal (r : ℕ) (hr : r ∈ Rs) :
      (∑ q ∈ F r, w r q) ≤
        K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, hr, _, _, _, hRr, hrR, _, _, _, _⟩ := h𝒜 t ht
    exact hfiber x hx δ hδ M N R Q H γ hM hN hR hQ hMN hNγ hNR hRN hRQlo hRQ hγlo hγhi
      t.1 q₀ a b₁ b₂ hr hq₀ hRr hrR hH hHone (F t.1) J (hF t.1)
      hJ (hprimitive t ht).1 (hFprimitive t.1) ℓ ψN hψN hψNs hψNb
      (fun q h => sourcePhi ψM M (t.1 * q₀ * q.1 * q.2) h)
      (fun _ _ h _ => hPhi _ h)
  have hsumr (r : ℕ) :
      (∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2) = ∑ q ∈ F r, w r q := by
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2)
        (𝒜.filter (fun t => t.1 = r) : Set _) := by
      intro t ht s hs heq
      obtain ⟨htA, htr⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsA, hsr⟩ := Finset.mem_filter.mp hs
      exact Prod.ext (htr.trans hsr.symm)
        (Prod.ext ((h𝒜 t htA).1.trans (h𝒜 s hsA).1.symm) heq)
    calc
      _ = ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w r t.2.2 := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      _ = _ := (Finset.sum_image hinj).symm
  have hRcard : (Rs.card : ℝ) ≤ 2 * R := by
    have hsub : Rs ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨_, hr, _, _, _, _, hrR, _, _, _, _⟩ := h𝒜 t ht
      exact Finset.mem_Icc.mpr ⟨hr, (Nat.le_floor_iff (by positivity)).mpr hrR⟩
    have hh : Rs.card ≤ ⌊2 * R⌋₊ := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))
  have hfamily : (∑ t ∈ 𝒜, w t.1 t.2.2) ≤
      (2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
        (q₀ : ℝ) ^ 2 * x ^ (-ε / 4)) := by
    calc
      _ = ∑ r ∈ Rs, ∑ t ∈ 𝒜.filter (fun t => t.1 = r), w t.1 t.2.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := 𝒜) (t := Rs) (g := Prod.fst)
          (fun t ht => Finset.mem_image_of_mem Prod.fst ht) _).symm
      _ = ∑ r ∈ Rs, ∑ q ∈ F r, w r q := Finset.sum_congr rfl (fun r _ => hsumr r)
      _ ≤ ∑ _r ∈ Rs,
          K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4) :=
        Finset.sum_le_sum hlocal
      _ = (Rs.card : ℝ) *
          (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) / (q₀ : ℝ) ^ 2 * x ^ (-ε / 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hRcard (by positivity)
  calc
    _ ≤ ∑ t ∈ 𝒜, (M * (q₀ : ℝ) / (R * Q ^ 2)) * w t.1 t.2.2 := Finset.sum_le_sum hrow
    _ = (M * (q₀ : ℝ) / (R * Q ^ 2)) * ∑ t ∈ 𝒜, w t.1 t.2.2 := (Finset.mul_sum ..).symm
    _ ≤ (M * (q₀ : ℝ) / (R * Q ^ 2)) *
        ((2 * R) * (K * Q ^ 2 * N * (Int.gcd (q₀ : ℤ) ℓ : ℝ) /
          (q₀ : ℝ) ^ 2 * x ^ (-ε / 4))) :=
      mul_le_mul_of_nonneg_left hfamily (by positivity)
    _ = _ := by field_simp [hR.ne', hQ.ne', hqpos.ne']


end BI212S

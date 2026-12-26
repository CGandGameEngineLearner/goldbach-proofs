import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted from PrimeGaps186, revision 61340d0b74163003b32756bb16e91d9209a5e330.
https://github.com/openai/PrimeGaps186
The fixed windows use the divisor normalization and finite support conversions
from the BGP212 Type II proof. The Taylor estimate uses the shortened frequency
range. The remaining divisor choices use the full range.
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
theorem stad_sourceTerminal_gcd_weight_application
    (ω δ ε CK CΛ CX CR CQ CΔ Cm : ℝ)
    (hω : 0 < ω) (hδ : 0 < δ) (hε : 0 < ε)
    (hCK : 1 ≤ CK) (hCΛ : 1 ≤ CΛ) (hCX : 1 ≤ CX)
    (hCR : 1 ≤ CR) (hCQ : 1 ≤ CQ) (hCΔ : 1 ≤ CΔ) (hCm : 1 ≤ Cm) :
    ∃ C X₀ : ℝ, 0 < C ∧ 1 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
      ∀ (m q₀ g w₁ w₂ z₁ : ℕ),
        Squarefree m → q₀ ∣ m → 0 < g → Squarefree w₁ → 0 < w₂ →
        0 < z₁ → w₁ ∣ z₁ → Nat.Coprime z₁ m →
      ∀ (M N R₀ Q H Δ₁ Λ γ : ℝ),
        0 < M → 0 < R₀ → 0 < Q → 1 ≤ H → 0 < Δ₁ → Λ ≠ 0 →
        N = Real.rpow x γ →
        (1 / 4 : ℝ) + 12 * ω + 4 * δ + 100 * ε ≤ γ →
        x / CX ≤ M * N → M * N ≤ CX * x →
        N ≤ CR * Real.rpow x (δ + 4 * ε) * R₀ →
        R₀ * Q ≤ CQ * Real.rpow x ((1 / 2 : ℝ) + 2 * ω + ε) →
        H = Real.rpow x ε * R₀ * Q ^ 2 / M →
        N ≤ CΔ * Real.rpow x (δ + 55 * ε) * H ^ 2 * Δ₁ →
        (m : ℝ) ≤ Cm * Real.rpow x δ * R₀ * Q ^ 2 * H /
          ((g : ℝ) * Δ₁) →
        |Λ| ≤ CΛ * Real.rpow x (δ + 5 * ε) * H ^ 2 /
          ((w₁ : ℝ) * (g : ℝ)) →
      ∀ (lam lamTilde B : ℤ),
      let M₀ : ℝ := Cm * CΔ * CX ^ 5 * CR ^ 4 * CQ ^ 8
      let s : ℤ := ((z₁ / w₁ : ℕ) : ℤ)
      let s₂ : ℕ := Nat.gcd w₂ m
      let J : ℤ → ℤ := fun k => s * k + (lam - lamTilde) * B
      let Klam : ℝ := (w₁ : ℝ) * |Λ| * N / (Real.rpow x (5 * ε) * Δ₁)
      let K : ℝ := CK * Klam
      let T : ℝ := max ((s₂ : ℝ)⁻¹) H⁻¹ *
        (Real.rpow x (δ + 100 * ε) * H ^ 2 * N / ((g : ℝ) * Δ₁))
      let S : Finset ℤ := (Finset.Icc (Int.ceil (-K)) (Int.floor K)).filter
        (fun k => (w₂ : ℤ) ∣ k ∧ (Int.gcd (J k) (m : ℤ) : ℝ) ≤ T)
      let ξ : ℤ → ℝ := fun k =>
        (Int.gcd (J k) (m : ℤ) : ℝ) / (Real.rpow x ε * (s₂ : ℝ) * T)
      let Δstar : ℝ := min (N / (|Λ| * Real.rpow x (5 * ε))) Δ₁
      let R : ℝ :=
        (Real.rpow x (4 * ε) * (s₂ : ℝ) * T / (q₀ : ℝ)) * (Δ₁ / Δstar) *
          (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
          (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))
      1 ≤ M₀ ∧
        H ≤ (CX * CR * CQ ^ 2) * Real.rpow x (4 * ω + δ + 7 * ε) ∧
        (m : ℝ) ≤ M₀ * Real.rpow x (1 / 2 : ℝ) ∧
        Int.gcd s (m : ℤ) = 1 ∧
        Int.gcd (s * (w₂ : ℤ)) (m : ℤ) = s₂ ∧
        0 < Klam ∧ 0 < T ∧ 0 < Δstar ∧
        Real.rpow x (100 * ε) * (Klam / (w₂ : ℝ)) ≤ CΛ * T ∧
        K / (w₂ : ℝ) ≤ T ∧
        (T < 1 → S = ∅) ∧
        (S.Nonempty → max 1 (K / (w₂ : ℝ)) ≤ T) ∧
        (∀ k : ℤ, 0 ≤ ξ k) ∧
        (∀ k : ℤ,
          ξ k * R =
            (Real.rpow x (3 * ε) * (Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) *
              (Δ₁ / Δstar) *
              (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
              (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))) ∧
        (∀ k : ℤ, Real.rpow x (3 * ε) ≤ ξ k * R) ∧
        (∑ k ∈ S, ξ k) ≤ C ∧
        (∑ k ∈ S,
          (Real.rpow x (3 * ε) * (Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) *
            (Δ₁ / Δstar) *
            (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
            (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))) ≤ C * R := by
  classical
  let M₀ : ℝ := Cm * CΔ * CX ^ 5 * CR ^ 4 * CQ ^ 8
  have hM₀ : 1 ≤ M₀ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hCm hCΔ) (one_le_pow₀ hCX))
        (one_le_pow₀ hCR)) (one_le_pow₀ hCQ)
  obtain ⟨C, hC, hUniform⟩ :=
    terminal_truncated_gcd_weights_uniform ε (1 / 2) M₀ hε (by norm_num) hM₀
  let X₀ : ℝ := max 1 (Real.rpow (CK * CΛ) (100 * ε)⁻¹)
  refine ⟨C, X₀, hC, le_max_left _ _, ?_⟩
  intro x hxX m q₀ g w₁ w₂ z₁ hm hq₀ hg hw₁ hw₂ hz₁ hw₁z hzm
    M N R₀ Q H Δ₁ Λ γ hM hR₀ hQ hH hΔ₁ hΛ hN hγ
    hMNlo hMNhi hNR hRQ hHdef hΔscale hmupper hΛupper lam lamTilde B
  dsimp only
  let s : ℤ := ((z₁ / w₁ : ℕ) : ℤ)
  let s₂ : ℕ := Nat.gcd w₂ m
  let J : ℤ → ℤ := fun k => s * k + (lam - lamTilde) * B
  let Klam : ℝ := (w₁ : ℝ) * |Λ| * N / (Real.rpow x (5 * ε) * Δ₁)
  let K : ℝ := CK * Klam
  let T : ℝ := max ((s₂ : ℝ)⁻¹) H⁻¹ *
    (Real.rpow x (δ + 100 * ε) * H ^ 2 * N / ((g : ℝ) * Δ₁))
  let S : Finset ℤ := (Finset.Icc (Int.ceil (-K)) (Int.floor K)).filter
    (fun k => (w₂ : ℤ) ∣ k ∧ (Int.gcd (J k) (m : ℤ) : ℝ) ≤ T)
  let ξ : ℤ → ℝ := fun k =>
    (Int.gcd (J k) (m : ℤ) : ℝ) / (Real.rpow x ε * (s₂ : ℝ) * T)
  let Δstar : ℝ := min (N / (|Λ| * Real.rpow x (5 * ε))) Δ₁
  let R : ℝ :=
    (Real.rpow x (4 * ε) * (s₂ : ℝ) * T / (q₀ : ℝ)) * (Δ₁ / Δstar) *
      (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
      (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))
  have hx : 1 ≤ x := (show 1 ≤ X₀ from le_max_left _ _).trans hxX
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow (a : ℝ) : 0 < Real.rpow x a := Real.rpow_pos_of_pos hxpos a
  have hCXpos : 0 < CX := lt_of_lt_of_le zero_lt_one hCX
  have hCRpos : 0 < CR := lt_of_lt_of_le zero_lt_one hCR
  have hCQpos : 0 < CQ := lt_of_lt_of_le zero_lt_one hCQ
  have hCΔpos : 0 < CΔ := lt_of_lt_of_le zero_lt_one hCΔ
  have hCmpos : 0 < Cm := lt_of_lt_of_le zero_lt_one hCm
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hqnat : 0 < q₀ := Nat.pos_of_dvd_of_pos hq₀ hmpos
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hqnat
  have hqone : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hqnat
  have hgpos : 0 < (g : ℝ) := by exact_mod_cast hg
  have hgone : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hw₁pos : 0 < (w₁ : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hw₁.ne_zero
  have hw₂pos : 0 < (w₂ : ℝ) := by exact_mod_cast hw₂
  have hs₂pos : 0 < (s₂ : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right w₂ hmpos
  have hNpos : 0 < N := hN.symm ▸ hpow γ
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hΛpos : 0 < |Λ| := abs_pos.mpr hΛ
  have hsm : Int.gcd s (m : ℤ) = 1 :=
    (Int.gcd_natCast_natCast (z₁ / w₁) m).trans
      (hzm.coprime_div_left hw₁z).gcd_eq_one
  have hswm : Int.gcd (s * (w₂ : ℤ)) (m : ℤ) = s₂ := by
    rw [Int.gcd_mul_right_left_of_gcd_eq_one hsm, Int.gcd_natCast_natCast]
  have hlarge : CK * CΛ ≤ Real.rpow x (100 * ε) := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) hxpos.le (by positivity)).mp
    exact (show Real.rpow (CK * CΛ) (100 * ε)⁻¹ ≤ X₀ from le_max_right _ _).trans hxX
  let CH : ℝ := CX * CR * CQ ^ 2
  let E : ℝ := 4 * ω + δ + 7 * ε
  have hCHpos : 0 < CH := by dsimp [CH]; positivity
  have hpow_nat (a : ℝ) (n : ℕ) :
      (Real.rpow x a) ^ n = Real.rpow x (a * (n : ℝ)) :=
    (Real.rpow_mul_natCast hxpos.le a n).symm
  have hHproduct : H * M = Real.rpow x ε * R₀ * Q ^ 2 :=
    (eq_div_iff (hM.ne')).mp hHdef
  have hRQsq : (R₀ * Q) ^ 2 ≤
      (CQ * Real.rpow x ((1 / 2 : ℝ) + 2 * ω + ε)) ^ 2 := by
    gcongr
  have hHX : H * x ≤ CH * Real.rpow x E * x := by
    calc
      H * x ≤ H * (CX * (M * N)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀' hCXpos).mp hMNlo) (by positivity)
      _ = CX * Real.rpow x ε * (R₀ * Q ^ 2) * N := by
        calc
          _ = CX * (H * M) * N := by ring
          _ = _ := by rw [hHproduct]; ring
      _ ≤ CX * Real.rpow x ε * (R₀ * Q ^ 2) *
          (CR * Real.rpow x (δ + 4 * ε) * R₀) :=
        mul_le_mul_of_nonneg_left hNR (by simp only [Real.rpow_eq_pow]; positivity)
      _ = CX * CR * Real.rpow x ε * Real.rpow x (δ + 4 * ε) *
          (R₀ * Q) ^ 2 := by ring
      _ ≤ CX * CR * Real.rpow x ε * Real.rpow x (δ + 4 * ε) *
          (CQ * Real.rpow x ((1 / 2 : ℝ) + 2 * ω + ε)) ^ 2 :=
        mul_le_mul_of_nonneg_left hRQsq (by simp only [Real.rpow_eq_pow]; positivity)
      _ = CH * (Real.rpow x ε * Real.rpow x (δ + 4 * ε) *
          Real.rpow x (((1 / 2 : ℝ) + 2 * ω + ε) * 2)) := by
        rw [mul_pow, hpow_nat]
        dsimp [CH]
        ring
      _ = CH * Real.rpow x (ε + (δ + 4 * ε) +
          ((1 / 2 : ℝ) + 2 * ω + ε) * 2) := by
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_add hxpos ε (δ + 4 * ε),
          ← Real.rpow_add hxpos (ε + (δ + 4 * ε))
            (((1 / 2 : ℝ) + 2 * ω + ε) * 2)]
      _ = CH * Real.rpow x (E + 1) := by
        congr 2
        dsimp [E]
        ring
      _ = CH * Real.rpow x E * x := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_add hxpos E 1, Real.rpow_one]
        ring
  have hHbound : H ≤ (CX * CR * CQ ^ 2) *
      Real.rpow x (4 * ω + δ + 7 * ε) := by

    exact (mul_le_mul_iff_left₀ hxpos).mp hHX
  have hHsimple : H ≤ CH * Real.rpow x E :=
    hHbound
  have hRQeq : R₀ * Q ^ 2 = H * M / Real.rpow x ε := by
    apply (eq_div_iff (hpow ε).ne').mpr
    nlinarith only [hHproduct]
  have hmfirst : (m : ℝ) ≤
      Cm * Real.rpow x (δ - ε) * M * H ^ 2 / ((g : ℝ) * Δ₁) := by
    calc
      (m : ℝ) ≤ Cm * Real.rpow x δ * R₀ * Q ^ 2 * H /
          ((g : ℝ) * Δ₁) := hmupper
      _ = Cm * Real.rpow x δ * (R₀ * Q ^ 2) * H /
          ((g : ℝ) * Δ₁) := by ring
      _ = Cm * (Real.rpow x δ / Real.rpow x ε) * M * H ^ 2 /
          ((g : ℝ) * Δ₁) := by
        rw [hRQeq]
        simp only [Real.rpow_eq_pow]
        field_simp (disch := positivity)
      _ = Cm * Real.rpow x (δ - ε) * M * H ^ 2 /
          ((g : ℝ) * Δ₁) := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_sub hxpos]
  have hΔinv : 1 / Δ₁ ≤ CΔ * Real.rpow x (δ + 55 * ε) * H ^ 2 / N := by
    apply (div_le_div_iff₀ hΔ₁ hNpos).mpr
    simpa only [one_mul] using hΔscale
  have hmsecond : (m : ℝ) ≤
      Cm * CΔ * Real.rpow x (2 * δ + 54 * ε) * M * H ^ 4 /
        ((g : ℝ) * N) := by
    calc
      (m : ℝ) ≤ Cm * Real.rpow x (δ - ε) * M * H ^ 2 /
          ((g : ℝ) * Δ₁) := hmfirst
      _ = (Cm * Real.rpow x (δ - ε) * M * H ^ 2 / (g : ℝ)) *
          (1 / Δ₁) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (Cm * Real.rpow x (δ - ε) * M * H ^ 2 / (g : ℝ)) *
          (CΔ * Real.rpow x (δ + 55 * ε) * H ^ 2 / N) :=
        mul_le_mul_of_nonneg_left hΔinv (by simp only [Real.rpow_eq_pow]; positivity)
      _ = Cm * CΔ * Real.rpow x (2 * δ + 54 * ε) * M * H ^ 4 /
          ((g : ℝ) * N) := by
        rw [show 2 * δ + 54 * ε = (δ - ε) + (δ + 55 * ε) by ring]
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_add hxpos (δ - ε) (δ + 55 * ε)]
        field_simp (disch := positivity)
  have hMupper : M ≤ CX * x / N := (le_div_iff₀ hNpos).mpr hMNhi
  have hpowers : Real.rpow x (2 * δ + 54 * ε) * x * (Real.rpow x E) ^ 4 =
      Real.rpow x ((2 * δ + 54 * ε) + 1 + E * 4) := by
    calc
      _ = Real.rpow x (2 * δ + 54 * ε) * Real.rpow x 1 *
          Real.rpow x (E * 4) := by
        rw [hpow_nat]
        norm_num only [Nat.cast_ofNat, Real.rpow_eq_pow, Real.rpow_one]
      _ = _ := by
        simp only [Real.rpow_eq_pow]
        rw [← Real.rpow_add hxpos (2 * δ + 54 * ε) 1,
          ← Real.rpow_add hxpos ((2 * δ + 54 * ε) + 1) (E * 4)]
  have hNsq : N ^ 2 = Real.rpow x (γ * 2) := by
    rw [hN, hpow_nat]
    norm_num
  have hmcap : (m : ℝ) ≤ M₀ * Real.rpow x (1 / 2 : ℝ) := by
    calc
      (m : ℝ) ≤ Cm * CΔ * Real.rpow x (2 * δ + 54 * ε) * M * H ^ 4 /
          ((g : ℝ) * N) := hmsecond
      _ = (Cm * CΔ * Real.rpow x (2 * δ + 54 * ε) * M * H ^ 4 / N) /
          (g : ℝ) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ Cm * CΔ * Real.rpow x (2 * δ + 54 * ε) * M * H ^ 4 / N :=
        div_le_self (by simp only [Real.rpow_eq_pow]; positivity) hgone
      _ ≤ Cm * CΔ * Real.rpow x (2 * δ + 54 * ε) * M *
          (CH * Real.rpow x E) ^ 4 / N := by
        simp only [Real.rpow_eq_pow]
        gcongr
        simpa only [Real.rpow_eq_pow] using hHsimple
      _ ≤ Cm * CΔ * Real.rpow x (2 * δ + 54 * ε) * (CX * x / N) *
          (CH * Real.rpow x E) ^ 4 / N := by
        simp only [Real.rpow_eq_pow]
        gcongr
      _ = M₀ * (Real.rpow x (2 * δ + 54 * ε) * x *
          (Real.rpow x E) ^ 4 / N ^ 2) := by
        dsimp [M₀, CH]
        field_simp (disch := positivity)
      _ = M₀ * (Real.rpow x ((2 * δ + 54 * ε) + 1 + E * 4) /
          Real.rpow x (γ * 2)) := by rw [hpowers, hNsq]
      _ = M₀ * Real.rpow x (((2 * δ + 54 * ε) + 1 + E * 4) - γ * 2) := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_sub hxpos]
      _ ≤ M₀ * Real.rpow x (1 / 2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx ?_) (zero_le_one.trans hM₀)
        dsimp [E]
        linarith only [hγ, hω, hδ, hε]
  have hKlampos : 0 < Klam :=
    div_pos (mul_pos (mul_pos hw₁pos hΛpos) hNpos)
      (mul_pos (hpow (5 * ε)) hΔ₁)
  have hΔstarpos : 0 < Δstar :=
    lt_min (div_pos hNpos (mul_pos hΛpos (hpow (5 * ε)))) hΔ₁
  let U : ℝ := Real.rpow x (δ + 100 * ε) * H ^ 2 * N / ((g : ℝ) * Δ₁)
  have hUpos : 0 < U :=
    div_pos (mul_pos (mul_pos (hpow (δ + 100 * ε)) (pow_pos hHpos 2)) hNpos)
      (mul_pos hgpos hΔ₁)
  have hTpos : 0 < T := by
    change 0 < max ((s₂ : ℝ)⁻¹) H⁻¹ * U
    exact mul_pos ((inv_pos.mpr hs₂pos).trans_le (le_max_left _ _)) hUpos
  have hKlam_bound : Klam ≤ CΛ * Real.rpow x δ * H ^ 2 * N / ((g : ℝ) * Δ₁) := by
    calc
      Klam ≤ (w₁ : ℝ) *
          (CΛ * Real.rpow x (δ + 5 * ε) * H ^ 2 / ((w₁ : ℝ) * (g : ℝ))) * N /
          (Real.rpow x (5 * ε) * Δ₁) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΛupper hw₁pos.le) hNpos.le)
          (mul_pos (hpow (5 * ε)) hΔ₁).le
      _ = CΛ * Real.rpow x δ * H ^ 2 * N / ((g : ℝ) * Δ₁) := by
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_add hxpos δ (5 * ε)]
        field_simp (disch := positivity)
  have hs₂le : (s₂ : ℝ) ≤ w₂ := by
    change (Nat.gcd w₂ m : ℝ) ≤ w₂
    exact_mod_cast Nat.gcd_le_left m hw₂
  have hinv : (w₂ : ℝ)⁻¹ ≤ (s₂ : ℝ)⁻¹ :=
    (inv_le_inv₀ hw₂pos hs₂pos).mpr hs₂le
  have hcutoff : Real.rpow x (100 * ε) * (Klam / (w₂ : ℝ)) ≤ CΛ * T := by
    calc
      Real.rpow x (100 * ε) * (Klam / (w₂ : ℝ)) ≤
          Real.rpow x (100 * ε) *
            ((CΛ * Real.rpow x δ * H ^ 2 * N / ((g : ℝ) * Δ₁)) / (w₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hKlam_bound hw₂pos.le) (hpow (100 * ε)).le
      _ = CΛ * ((w₂ : ℝ)⁻¹ * U) := by
        dsimp only [U]
        simp only [Real.rpow_eq_pow]
        rw [Real.rpow_add hxpos δ (100 * ε)]
        field_simp (disch := positivity)
      _ ≤ CΛ * ((s₂ : ℝ)⁻¹ * U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hUpos.le)
          (zero_le_one.trans hCΛ)
      _ ≤ CΛ * T := by
        change CΛ * ((s₂ : ℝ)⁻¹ * U) ≤ CΛ * (max ((s₂ : ℝ)⁻¹) H⁻¹ * U)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hUpos.le)
          (zero_le_one.trans hCΛ)
  have hKpos : 0 < K := mul_pos (zero_lt_one.trans_le hCK) hKlampos
  have hKT : K / (w₂ : ℝ) ≤ T := by
    have hscaled : CΛ * (K / (w₂ : ℝ)) ≤ CΛ * T := by
      calc
        CΛ * (K / (w₂ : ℝ)) = (CK * CΛ) * (Klam / (w₂ : ℝ)) := by
          dsimp only [K]
          ring
        _ ≤ Real.rpow x (100 * ε) * (Klam / (w₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hlarge (div_nonneg hKlampos.le hw₂pos.le)
        _ ≤ CΛ * T := hcutoff
    exact (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hCΛ)).mp hscaled
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hmpos.ne'
  have hgcdone (k : ℤ) : (1 : ℝ) ≤ Int.gcd (J k) (m : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_right (J k) hmZ
  have hempty (hsmall : T < 1) : S = ∅ := by
    dsimp only [S]
    apply Finset.filter_eq_empty_iff.mpr
    intro k _ hk
    exact (not_le_of_gt hsmall) ((hgcdone k).trans hk.2)
  have hnonempty (hS : S.Nonempty) : max 1 (K / (w₂ : ℝ)) ≤ T := by
    obtain ⟨k, hk⟩ := hS
    exact max_le ((hgcdone k).trans (Finset.mem_filter.mp hk).2.2) hKT
  have hξnonneg (k : ℤ) : 0 ≤ ξ k :=
    div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (mul_nonneg (hpow ε).le hs₂pos.le) hTpos.le)
  have hsqrtpos : 0 < Real.sqrt (m : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast hmpos)
  have hξproduct (k : ℤ) :
      ξ k * R =
        (Real.rpow x (3 * ε) * (Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) *
          (Δ₁ / Δstar) *
          (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
          (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) := by
    dsimp only [ξ, R]
    simp only [Real.rpow_eq_pow]
    rw [show 4 * ε = ε + 3 * ε by ring, Real.rpow_add hxpos ε (3 * ε)]
    field_simp (disch := positivity)
  let F₁ : ℝ := N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)
  let F₂ : ℝ := Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)
  have hF₁ : 0 ≤ F₁ := add_nonneg (div_nonneg hNpos.le hsqrtpos.le) hsqrtpos.le
  have hF₂ : 0 ≤ F₂ := add_nonneg (div_nonneg hΔstarpos.le hsqrtpos.le) hsqrtpos.le
  have hgeom : (m : ℝ) ≤ F₁ * F₂ := by
    calc
      (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
      _ ≤ F₁ * F₂ :=
        mul_le_mul (le_add_of_nonneg_left (div_nonneg hNpos.le hsqrtpos.le))
          (le_add_of_nonneg_left (div_nonneg hΔstarpos.le hsqrtpos.le)) hsqrtpos.le hF₁
  have hΔratio : 1 ≤ Δ₁ / Δstar :=
    (one_le_div hΔstarpos).mpr (min_le_right _ _)
  have hqle : (q₀ : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hmpos hq₀
  have hRnonneg : 0 ≤ R :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (div_nonneg (mul_nonneg (mul_nonneg (hpow (4 * ε)).le hs₂pos.le) hTpos.le)
            hqpos.le)
          (div_nonneg hΔ₁.le hΔstarpos.le)) hF₁) hF₂
  have hfloor (k : ℤ) : Real.rpow x (3 * ε) ≤ ξ k * R := by
    have hqgeom : (q₀ : ℝ) ≤ (Int.gcd (J k) (m : ℤ) : ℝ) * (F₁ * F₂) :=
      (hqle.trans hgeom).trans
        (le_mul_of_one_le_left (mul_nonneg hF₁ hF₂) (hgcdone k))
    have hbase : 1 ≤ ((Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) * (F₁ * F₂) := by
      calc
        1 ≤ ((Int.gcd (J k) (m : ℤ) : ℝ) * (F₁ * F₂)) / (q₀ : ℝ) :=
          (one_le_div hqpos).mpr hqgeom
        _ = ((Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) * (F₁ * F₂) := by ring
    have hunit :
        1 ≤ ((Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) * (Δ₁ / Δstar) * F₁ * F₂ := by
      calc
        1 ≤ ((Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) * (F₁ * F₂) := hbase
        _ ≤ (((Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) * (Δ₁ / Δstar)) *
            (F₁ * F₂) :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) hqpos.le) hΔratio)
            (mul_nonneg hF₁ hF₂)
        _ = _ := by ring
    rw [hξproduct]
    change Real.rpow x (3 * ε) ≤
      (Real.rpow x (3 * ε) * (Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) *
        (Δ₁ / Δstar) * F₁ * F₂
    calc
      Real.rpow x (3 * ε) ≤ Real.rpow x (3 * ε) *
          (((Int.gcd (J k) (m : ℤ) : ℝ) / (q₀ : ℝ)) * (Δ₁ / Δstar) * F₁ * F₂) :=
        le_mul_of_one_le_right (hpow (3 * ε)).le hunit
      _ = _ := by ring
  have hsum : (∑ k ∈ S, ξ k) ≤ C := by
    simpa only [S, ξ, J, s₂] using
      hUniform x hx m w₂ s ((lam - lamTilde) * B) K T hmpos hw₂ hsm hmcap hKpos.le hKT
  refine ⟨hM₀, hHbound, hmcap, hsm, hswm, hKlampos, hTpos, hΔstarpos,
    hcutoff, hKT, hempty, hnonempty, hξnonneg, hξproduct, hfloor, hsum, ?_⟩
  simpa only [Finset.sum_mul, hξproduct] using
    mul_le_mul_of_nonneg_right hsum hRnonneg

open scoped ContDiff
open Classical in
theorem stad_sourceTerminalSigma6_source_ranges_bound_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε cD CD cN CN : ℝ)
    (hω : 0 ≤ sieveOmega) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hcD : 0 < cD) (hCD : cD ≤ CD) (hcN : 0 < cN) (hCN : cN ≤ CN)
    (CMN CH Cm cΔ CΔ CΛ Cw : ℝ)
    (hCMN : 0 < CMN) (hCH : 0 < CH) (hCm : 0 < Cm) (hcΔ : 0 < cΔ)
    (hCΔ : 0 < CΔ) (hCΛ : 0 < CΛ) (hCw : 0 < Cw)
    (Cφ Eφ Cψ Eψ : ℕ → ℝ)
    (hCφ : ∀ r : ℕ, 0 ≤ Cφ r) (hCψ : ∀ r : ℕ, 0 ≤ Cψ r) :
    ∃ sigmaConstant X₀ : ℝ, 0 < sigmaConstant ∧ Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (m q₀ c₁ c₂ w₁ w₂ z₁ gV : ℕ) (hm : Squarefree m),
      q₀ ∣ m → c₁ ∣ m → c₂ ∣ m → 0 < gV →
      0 < w₁ → Squarefree w₁ → 0 < z₁ → w₁ ∣ z₁ → Nat.Coprime z₁ m →
      ∀ (lam lamTilde k ell A B d₀ dstar nstar : ℤ),
      ∀ (Λ Δ₁ N M Hscale γ : ℝ),
      Λ ≠ 0 → 0 < Δ₁ → 0 < N → 0 < M → 1 ≤ Hscale → 0 ≤ d₀ →
      0 ≤ γ → γ ≤ 1 → N = x ^ γ → M * N ≤ CMN * x →
      Hscale ≤ CH * x ^ (4 * sieveOmega + δ + 7 * ε) →
      cΔ * N / (x ^ (δ + 55 * ε) * Hscale ^ 2) ≤ Δ₁ →
      Δ₁ ≤ CΔ * N / (x ^ (55 * ε) * Hscale ^ 2) →
      (m : ℝ) ≤ Cm * x ^ (δ - ε) * M * Hscale ^ 2 / ((gV : ℝ) * Δ₁) →
      (w₁ : ℝ) ≤ Cw * x ^ (5 * ε) * Δ₁ →
      |Λ| ≤ CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2 / ((w₁ : ℝ) * (gV : ℝ)) →
      (1 ≤ (lam : ℝ) / Λ ∧ (lam : ℝ) / Λ < 2) →
      (1 ≤ (lamTilde : ℝ) / Λ ∧ (lamTilde : ℝ) / Λ < 2) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lam.natAbs.factorization p) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lamTilde.natAbs.factorization p) →
      Int.gcd (((z₁ / w₁ : ℕ) : ℤ)) ((m : ℤ) * lam * lamTilde) = 1 →
      IsUnit (A : ZMod m) →
      ∀ (φ ψ : ℝ → ℂ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
      Function.support φ ⊆ Set.Icc cD CD →
      Function.support ψ ⊆ Set.Icc cN CN →
      (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r φ t‖ ≤ Cφ r * (Real.log x) ^ Eφ r) →
      (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r ψ t‖ ≤ Cψ r * (Real.log x) ^ Eψ r) →
      letI : NeZero m := ⟨hm.ne_zero⟩
      let s : ℤ := ((z₁ / w₁ : ℕ) : ℤ)
      let g : ℕ := Int.gcd lam lamTilde
      let Jk : ℤ := s * k + (lam - lamTilde) * B
      let nk : ℤ → ℤ → ℤ := fun n d => (lamTilde * n + s * k * d) / lam
      let Δstar : ℝ := min (N / (|Λ| * x ^ (5 * ε))) Δ₁
      let BD : Finset ℤ :=
        Finset.Icc ⌈((d₀ : ℝ) + cD * Δ₁) / (z₁ : ℝ)⌉
          ⌊((d₀ : ℝ) + CD * Δ₁) / (z₁ : ℝ)⌋
      let BN : Finset ℤ := Finset.Icc ⌈cN * N⌉ ⌊CN * N⌋
      let H : ℤ × ℤ → ℂ := fun z =>
        if Int.ModEq (q₀ : ℤ) z.1 dstar ∧ Int.ModEq (q₀ : ℤ) z.2 nstar ∧
            Int.gcd z.1 ((m : ℤ) * lam * lamTilde) = 1 ∧
            lam ∣ lamTilde * z.2 + s * k * z.1 ∧
            Int.gcd (z.2 * nk z.2 z.1) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
            Int.gcd ((z.2 + ell * z.1) * (nk z.2 z.1 + ell * z.1)) (c₂ : ℤ) = 1
        then
          φ (((z₁ : ℝ) * (z.1 : ℝ) - (d₀ : ℝ)) / Δ₁) * ψ ((z.2 : ℝ) / N) *
            reciprocalUnitPhase m ((A : ZMod m) * (Jk : ZMod m))
              (((z.2 + B * z.1 : ℤ) : ZMod m) *
                ((nk z.2 z.1 + B * z.1 : ℤ) : ZMod m))
        else 0
      let total : ℂ := ∑ d ∈ BD, ∑ n ∈ BN, H (d, n)
      HasSum H total ∧
        (¬ (g : ℤ) ∣ s * k → total = 0) ∧
        ‖total‖ ≤ sigmaConstant * x ^ (3 * ε) * (Int.gcd Jk (m : ℤ) : ℝ) *
          (1 / (q₀ : ℝ)) * (Δ₁ / Δstar) *
          (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
          (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) := by
  let E : ℝ := 4 * sieveOmega + δ + 7 * ε
  let U : ℝ := 2 * δ + 54 * ε
  let Csrc : ℝ := 2 + 16 * sieveOmega + 6 * δ + 82 * ε
  let Km : ℝ := Cm * CMN * CH ^ 4 / cΔ
  have hCsrc2 : 2 ≤ Csrc := by dsimp only [Csrc]; linarith
  have hCsrc : 0 ≤ Csrc := le_trans (by norm_num) hCsrc2
  obtain ⟨sigmaConstant, Y, hSigma, hY, huniform⟩ :=
    sourceTerminalSigma6_uniform_bound_of_deligne hDeligne
      Csrc ε cD CD cN CN hCsrc hε hcD hCD hcN hCN
      Cφ Eφ Cψ Eψ hCφ hCψ
  let X : ℝ := max Y (max 2 (max Km (max (Cw * CΔ) (max CΔ (CΛ * CH ^ 2)))))
  refine ⟨sigmaConstant, X, hSigma, hY.trans (le_max_left _ _), ?_⟩
  intro x hx m q₀ c₁ c₂ w₁ w₂ z₁ gV hm hq₀ hc₁ hc₂ hgV
    hw₁ hsw₁ hz₁ hwz hzm lam lamTilde k ell A B d₀ dstar nstar
    Λ Δ₁ N M Hscale γ hΛ hΔ₁ hN hM hHscale hd₀ hγ0 hγ1 hNγ hMN
    hHupper hΔlower hΔupper hmupper hwupper hΛupper hdyadic hdyadicTilde
    hw₂ hw₂Tilde hprimitive hA
  have hthreshold : Y ≤ x ∧ 2 ≤ x ∧ Km ≤ x ∧ Cw * CΔ ≤ x ∧
      CΔ ≤ x ∧ CΛ * CH ^ 2 ≤ x := by
    simpa only [X, max_le_iff] using hx
  obtain ⟨hxY, hx2, hxKm, hxw, hxΔ, hxΛ⟩ := hthreshold
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hpow (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have htimes (a : ℝ) : x * x ^ a = x ^ (1 + a) := by
    rw [Real.rpow_add hx0 1 a, Real.rpow_one]
  have hqone : (1 : ℝ) ≤ q₀ := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hq₀ (Nat.pos_of_ne_zero hm.ne_zero)
  have hgone : (1 : ℝ) ≤ gV := by exact_mod_cast hgV
  have hgpos : (0 : ℝ) < gV := by exact_mod_cast hgV
  have hwone : (1 : ℝ) ≤ w₁ := by exact_mod_cast hw₁
  have hHpos : 0 < Hscale := lt_of_lt_of_le zero_lt_one hHscale
  have hHsqpos : 0 < Hscale ^ 2 := pow_pos hHpos 2
  have hHsqone : 1 ≤ Hscale ^ 2 := one_le_pow₀ hHscale
  have hNone : 1 ≤ N := by
    rw [hNγ]
    exact Real.one_le_rpow hx1 hγ0
  have hNx : N ≤ x := by
    rw [hNγ]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hγ1
  have hMx : M ≤ CMN * x :=
    (le_mul_of_one_le_right hM.le hNone).trans hMN
  have hHsimple : Hscale ≤ CH * x ^ E :=
    hHupper
  have hHpower (r : ℕ) : Hscale ^ r ≤ CH ^ r * x ^ (E * (r : ℝ)) := by
    calc
      _ ≤ (CH * x ^ E) ^ r := pow_le_pow_left₀ hHpos.le hHsimple r
      _ = _ := by rw [mul_pow, Real.rpow_mul_natCast hx0.le]
  have hΔinv : 1 / Δ₁ ≤ x ^ (δ + 55 * ε) * Hscale ^ 2 / (cΔ * N) := by
    apply (div_le_div_iff₀ hΔ₁ (mul_pos hcΔ hN)).mpr
    have h := (div_le_iff₀ (mul_pos (hpow (δ + 55 * ε)) hHsqpos)).mp hΔlower
    simpa only [one_mul, mul_one, mul_comm] using h
  have hmsecond : (m : ℝ) ≤
      (Cm / cΔ) * x ^ U * M * Hscale ^ 4 / ((gV : ℝ) * N) := by
    calc
      _ ≤ Cm * x ^ (δ - ε) * M * Hscale ^ 2 / ((gV : ℝ) * Δ₁) := hmupper
      _ = (Cm * x ^ (δ - ε) * M * Hscale ^ 2 / (gV : ℝ)) * (1 / Δ₁) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (Cm * x ^ (δ - ε) * M * Hscale ^ 2 / (gV : ℝ)) *
          (x ^ (δ + 55 * ε) * Hscale ^ 2 / (cΔ * N)) :=
        mul_le_mul_of_nonneg_left hΔinv (by positivity)
      _ = _ := by
        have hexp : U = (δ - ε) + (δ + 55 * ε) := by dsimp only [U]; ring
        rw [hexp, Real.rpow_add hx0 (δ - ε) (δ + 55 * ε)]
        field_simp [hgpos.ne', hcΔ.ne', hN.ne']
  have hmfixed : (m : ℝ) ≤ Km * x ^ (Csrc - 1) := by
    calc
      _ ≤ (Cm / cΔ) * x ^ U * M * Hscale ^ 4 / ((gV : ℝ) * N) := hmsecond
      _ ≤ (Cm / cΔ) * x ^ U * M * Hscale ^ 4 :=
        div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hgone hNone)
      _ ≤ (Cm / cΔ) * x ^ U * (CMN * x) * (CH ^ 4 * x ^ (E * 4)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hMx (by positivity)
        · exact hHpower 4
        · exact pow_nonneg hHpos.le 4
        · positivity
      _ = Km * x ^ (U + 1 + E * 4) := by
        dsimp only [Km]
        rw [Real.rpow_add hx0 (U + 1) (E * 4), Real.rpow_add hx0 U 1,
          Real.rpow_one]
        ring
      _ = Km * x ^ (Csrc - 1) := by
        have hexp : U + 1 + E * 4 = Csrc - 1 := by dsimp only [U, E, Csrc]; ring
        rw [hexp]
  have hmcap : (m : ℝ) ≤ x ^ Csrc := by
    calc
      _ ≤ Km * x ^ (Csrc - 1) := hmfixed
      _ ≤ x * x ^ (Csrc - 1) :=
        mul_le_mul_of_nonneg_right hxKm (hpow (Csrc - 1)).le
      _ = x ^ (1 + (Csrc - 1)) := htimes _
      _ = x ^ Csrc := by congr 1; ring
  have hdenone : 1 ≤ x ^ (55 * ε) * Hscale ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 (by linarith)) hHsqone
  have hΔx : Δ₁ ≤ CΔ * x := by
    calc
      _ ≤ CΔ * N / (x ^ (55 * ε) * Hscale ^ 2) := hΔupper
      _ ≤ CΔ * N := div_le_self (by positivity) hdenone
      _ ≤ CΔ * x := mul_le_mul_of_nonneg_left hNx hCΔ.le
  have hdecay : x ^ (5 * ε) ≤ x ^ (55 * ε) * Hscale ^ 2 := by
    calc
      _ ≤ x ^ (55 * ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ x ^ (55 * ε) * Hscale ^ 2 :=
        le_mul_of_one_le_right (hpow (55 * ε)).le hHsqone
  have hwx : (w₁ : ℝ) ≤ (Cw * CΔ) * x := by
    calc
      _ ≤ Cw * x ^ (5 * ε) * Δ₁ := hwupper
      _ ≤ Cw * x ^ (5 * ε) * (CΔ * N / (x ^ (55 * ε) * Hscale ^ 2)) :=
        mul_le_mul_of_nonneg_left hΔupper (by positivity)
      _ = (Cw * CΔ * N) * (x ^ (5 * ε) / (x ^ (55 * ε) * Hscale ^ 2)) := by ring
      _ ≤ (Cw * CΔ * N) * 1 :=
        mul_le_mul_of_nonneg_left
          ((div_le_one (mul_pos (hpow (55 * ε)) hHsqpos)).mpr hdecay) (by positivity)
      _ = (Cw * CΔ) * N := by ring
      _ ≤ (Cw * CΔ) * x := mul_le_mul_of_nonneg_left hNx (mul_nonneg hCw.le hCΔ.le)
  have hxx : x * x ≤ x ^ Csrc := by
    calc
      _ = x ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 hCsrc2
  have hwcap : (w₁ : ℝ) ≤ x ^ Csrc :=
    (hwx.trans (mul_le_mul_of_nonneg_right hxw hx0.le)).trans hxx
  have hΔcap : Δ₁ ≤ x ^ Csrc :=
    (hΔx.trans (mul_le_mul_of_nonneg_right hxΔ hx0.le)).trans hxx
  have hΛsmall : |Λ| ≤ (CΛ * CH ^ 2) * x ^ (δ + 5 * ε + E * 2) := by
    calc
      _ ≤ CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2 / ((w₁ : ℝ) * (gV : ℝ)) := hΛupper
      _ ≤ CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2 :=
        div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hwone hgone)
      _ ≤ CΛ * x ^ (δ + 5 * ε) * (CH ^ 2 * x ^ (E * 2)) :=
        mul_le_mul_of_nonneg_left (hHpower 2) (by positivity)
      _ = _ := by rw [Real.rpow_add hx0 (δ + 5 * ε) (E * 2)]; ring
  have hΛcap : |Λ| ≤ x ^ Csrc := by
    calc
      _ ≤ (CΛ * CH ^ 2) * x ^ (δ + 5 * ε + E * 2) := hΛsmall
      _ ≤ x * x ^ (δ + 5 * ε + E * 2) :=
        mul_le_mul_of_nonneg_right hxΛ (hpow _).le
      _ = x ^ (1 + (δ + 5 * ε + E * 2)) := htimes _
      _ ≤ x ^ Csrc := Real.rpow_le_rpow_of_exponent_le hx1 (by
        dsimp only [E, Csrc]
        linarith)
  have hNcap : N ≤ x ^ Csrc := hNx.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx1 (show (1 : ℝ) ≤ Csrc by linarith))
  exact huniform x hxY m q₀ c₁ c₂ w₁ w₂ z₁ hm hmcap hq₀ hc₁ hc₂
    hw₁ hsw₁ hz₁ hwz hzm hwcap
    lam lamTilde k ell A B d₀ dstar nstar Λ Δ₁ N hΛ hΔ₁ hN hd₀
    hΛcap hΔcap hNcap hdyadic hdyadicTilde hw₂ hw₂Tilde hprimitive hA

section
open scoped ContDiff
open Classical in
theorem stad_sourceTerminalSigma6_xi_uniform_bounds_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε CK cD CD cN CN : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε) (hCK : 1 ≤ CK)
    (hcD : 0 < cD) (hCD : cD ≤ CD) (hcN : 0 < cN) (hCN : cN ≤ CN)
    (CX CR CQ CΔlo CΔhi Cm CΛ Cw : ℝ)
    (hCX : 1 ≤ CX) (hCR : 1 ≤ CR) (hCQ : 1 ≤ CQ)
    (hCΔlo : 1 ≤ CΔlo) (hCΔhi : 1 ≤ CΔhi) (hCm : 1 ≤ Cm)
    (hCΛ : 1 ≤ CΛ) (hCw : 1 ≤ Cw)
    (Cφ Eφ Cψ Eψ : ℕ → ℝ)
    (hCφ : ∀ r : ℕ, 0 ≤ Cφ r) (hCψ : ∀ r : ℕ, 0 ≤ Cψ r) :
    ∃ Cweight Csum X₀ : ℝ, 0 < Cweight ∧ 0 < Csum ∧ Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (m q₀ c₁ c₂ w₁ w₂ z₁ gV : ℕ) (hm : Squarefree m),
      q₀ ∣ m → c₁ ∣ m → c₂ ∣ m → 0 < gV →
      0 < w₁ → Squarefree w₁ → 0 < z₁ → w₁ ∣ z₁ → Nat.Coprime z₁ m →
      ∀ (M N R₀ Q Hscale Δ₁ Λ γ : ℝ),
      0 < M → 0 < R₀ → 0 < Q → 1 ≤ Hscale → 0 < Δ₁ → Λ ≠ 0 →
      N = x ^ γ → (1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ + 100 * ε ≤ γ → γ ≤ 1 →
      x / CX ≤ M * N → M * N ≤ CX * x →
      N ≤ CR * x ^ (δ + 4 * ε) * R₀ →
      R₀ * Q ≤ CQ * x ^ ((1 / 2 : ℝ) + 2 * sieveOmega + ε) →
      Hscale = x ^ ε * R₀ * Q ^ 2 / M →
      N ≤ CΔlo * x ^ (δ + 55 * ε) * Hscale ^ 2 * Δ₁ →
      Δ₁ ≤ CΔhi * N / (x ^ (55 * ε) * Hscale ^ 2) →
      (m : ℝ) ≤ Cm * x ^ δ * R₀ * Q ^ 2 * Hscale /
        ((gV : ℝ) * Δ₁) →
      (w₁ : ℝ) ≤ Cw * x ^ (5 * ε) * Δ₁ →
      |Λ| ≤ CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2 / ((w₁ : ℝ) * (gV : ℝ)) →
      ∀ (lam lamTilde ell A B d₀ : ℤ), 0 ≤ d₀ →
      (1 ≤ (lam : ℝ) / Λ ∧ (lam : ℝ) / Λ < 2) →
      (1 ≤ (lamTilde : ℝ) / Λ ∧ (lamTilde : ℝ) / Λ < 2) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lam.natAbs.factorization p) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lamTilde.natAbs.factorization p) →
      Int.gcd (((z₁ / w₁ : ℕ) : ℤ)) ((m : ℤ) * lam * lamTilde) = 1 →
      IsUnit (A : ZMod m) →
      letI : NeZero m := ⟨hm.ne_zero⟩
      let s : ℤ := ((z₁ / w₁ : ℕ) : ℤ)
      let s₂ : ℕ := Nat.gcd w₂ m
      let Jk : ℤ → ℤ := fun k => s * k + (lam - lamTilde) * B
      let Klam : ℝ := (w₁ : ℝ) * |Λ| * N / (x ^ (5 * ε) * Δ₁)
      let K : ℝ := CK * Klam
      let T : ℝ := max ((s₂ : ℝ)⁻¹) Hscale⁻¹ *
        (x ^ (δ + 100 * ε) * Hscale ^ 2 * N / ((gV : ℝ) * Δ₁))
      let S : Finset ℤ := (Finset.Icc ⌈-K⌉ ⌊K⌋).filter
        fun k : ℤ => (w₂ : ℤ) ∣ k ∧ (Int.gcd (Jk k) (m : ℤ) : ℝ) ≤ T
      let ξ : ℤ → ℝ := fun k =>
        (Int.gcd (Jk k) (m : ℤ) : ℝ) / (x ^ ε * (s₂ : ℝ) * T)
      let Δstar : ℝ := min (N / (|Λ| * x ^ (5 * ε))) Δ₁
      let R : ℝ :=
        (x ^ (4 * ε) * (s₂ : ℝ) * T / (q₀ : ℝ)) * (Δ₁ / Δstar) *
          (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
          (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))
      Int.gcd s (m : ℤ) = 1 ∧
        Int.gcd (s * (w₂ : ℤ)) (m : ℤ) = s₂ ∧
        0 < Klam ∧ 0 < T ∧ 0 < Δstar ∧
        T ≤ x ^ (δ + 100 * ε) * Hscale ^ 2 * N / ((gV : ℝ) * Δ₁) ∧
        x ^ (100 * ε) * (Klam / (w₂ : ℝ)) ≤ CΛ * T ∧
        K / (w₂ : ℝ) ≤ T ∧
        (T < 1 → S = ∅) ∧
        (S.Nonempty → max 1 (K / (w₂ : ℝ)) ≤ T) ∧
        (∀ k : ℤ, 0 ≤ ξ k) ∧
        (∑ k ∈ S, ξ k) ≤ Cweight ∧
        (∀ k : ℤ,
          ξ k * R =
            (x ^ (3 * ε) * (Int.gcd (Jk k) (m : ℤ) : ℝ) / (q₀ : ℝ)) *
              (Δ₁ / Δstar) *
              (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
              (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))) ∧
        ∀ (φ ψ : ℝ → ℂ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
          Function.support φ ⊆ Set.Icc cD CD →
          Function.support ψ ⊆ Set.Icc cN CN →
          (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r φ t‖ ≤ Cφ r * (Real.log x) ^ Eφ r) →
          (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r ψ t‖ ≤ Cψ r * (Real.log x) ^ Eψ r) →
        ∀ (k dstar nstar : ℤ),
          let nk : ℤ → ℤ → ℤ := fun n d => (lamTilde * n + s * k * d) / lam
          let BD : Finset ℤ :=
            Finset.Icc ⌈((d₀ : ℝ) + cD * Δ₁) / (z₁ : ℝ)⌉
              ⌊((d₀ : ℝ) + CD * Δ₁) / (z₁ : ℝ)⌋
          let BN : Finset ℤ := Finset.Icc ⌈cN * N⌉ ⌊CN * N⌋
          let H : ℤ × ℤ → ℂ := fun z =>
            if Int.ModEq (q₀ : ℤ) z.1 dstar ∧ Int.ModEq (q₀ : ℤ) z.2 nstar ∧
                Int.gcd z.1 ((m : ℤ) * lam * lamTilde) = 1 ∧
                lam ∣ lamTilde * z.2 + s * k * z.1 ∧
                Int.gcd (z.2 * nk z.2 z.1) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
                Int.gcd ((z.2 + ell * z.1) * (nk z.2 z.1 + ell * z.1)) (c₂ : ℤ) = 1
            then
              φ (((z₁ : ℝ) * (z.1 : ℝ) - (d₀ : ℝ)) / Δ₁) * ψ ((z.2 : ℝ) / N) *
                reciprocalUnitPhase m ((A : ZMod m) * (Jk k : ZMod m))
                  (((z.2 + B * z.1 : ℤ) : ZMod m) *
                    ((nk z.2 z.1 + B * z.1 : ℤ) : ZMod m))
            else 0
          let total : ℂ := ∑ d ∈ BD, ∑ n ∈ BN, H (d, n)
          HasSum H total ∧
            (¬ (Int.gcd lam lamTilde : ℤ) ∣ s * k → total = 0) ∧
            ‖total‖ ≤ Csum * ξ k * R := by
  have hCXpos : 0 < CX := zero_lt_one.trans_le hCX
  have hCΔloPos : 0 < CΔlo := zero_lt_one.trans_le hCΔlo
  obtain ⟨Cweight, Xweight, hCweight, _, hweight⟩ :=
    stad_sourceTerminal_gcd_weight_application sieveOmega δ ε CK CΛ CX CR CQ CΔlo Cm
      hω hδ hε hCK hCΛ hCX hCR hCQ hCΔlo hCm
  obtain ⟨Csum, Xsum, hCsum, hXsum, hSigma⟩ :=
    stad_sourceTerminalSigma6_source_ranges_bound_of_deligne hDeligne
      sieveOmega δ ε cD CD cN CN hω.le hδ.le hε hcD hCD hcN hCN
      CX (CX * CR * CQ ^ 2) Cm (1 / CΔlo) CΔhi CΛ Cw
      hCXpos
      (mul_pos (mul_pos hCXpos (zero_lt_one.trans_le hCR))
        (pow_pos (zero_lt_one.trans_le hCQ) 2))
      (zero_lt_one.trans_le hCm) (one_div_pos.mpr hCΔloPos)
      (zero_lt_one.trans_le hCΔhi) (zero_lt_one.trans_le hCΛ)
      (zero_lt_one.trans_le hCw) Cφ Eφ Cψ Eψ hCφ hCψ
  refine ⟨Cweight, Csum, max Xweight Xsum, hCweight, hCsum,
    hXsum.trans (le_max_right _ _), ?_⟩
  intro x hx m q₀ c₁ c₂ w₁ w₂ z₁ gV hm hq₀ hc₁ hc₂ hgV
    hw₁ hsw₁ hz₁ hwz hzm M N R₀ Q Hscale Δ₁ Λ γ
    hM hR₀ hQ hH hΔ₁ hΛ hNγ hγlower hγupper hMNlo hMNhi hNR hRQ
    hHdef hΔlower hΔupper hmupper hwupper hΛupper
    lam lamTilde ell A B d₀ hd₀ hdyadic hdyadicTilde hw₂ hw₂Tilde hscop hA
  dsimp only
  have hxweight : Xweight ≤ x := (le_max_left _ _).trans hx
  have hxsum : Xsum ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le (hXsum.trans hxsum)
  have hpow (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
  have hNpos : 0 < N := hNγ.symm ▸ hpow γ
  have hHpos : 0 < Hscale := zero_lt_one.trans_le hH
  have hqpos : 0 < (q₀ : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hq₀ (Nat.pos_of_ne_zero hm.ne_zero)
  have hgVpos : 0 < (gV : ℝ) := by exact_mod_cast hgV
  have hlam0 : lam ≠ 0 := by
    intro hzero
    norm_num [hzero] at hdyadic
  have hw₂pos : 0 < w₂ := by
    rw [hw₂]
    exact (primeFactors_prod_pow_factorization_dvd_and_coprime_div m lam.natAbs hm.ne_zero
      (Int.natAbs_ne_zero.mpr hlam0)).1
  obtain ⟨_, hHbound, _, hsm, hswm, hKlam, hT, hΔstar, hcutoff, hKT,
      hempty, hnonempty, hξnonneg, hξproduct, _, hξsum, _⟩ :=
    hweight x hxweight m q₀ gV w₁ w₂ z₁ hm hq₀ hgV hsw₁ hw₂pos hz₁ hwz hzm
      M N R₀ Q Hscale Δ₁ Λ γ hM hR₀ hQ hH hΔ₁ hΛ hNγ hγlower
      hMNlo hMNhi hNR hRQ hHdef hΔlower hmupper hΛupper lam lamTilde B
  have hΔlower' :
      (1 / CΔlo) * N / (x ^ (δ + 55 * ε) * Hscale ^ 2) ≤ Δ₁ := by
    apply (div_le_iff₀ (mul_pos (hpow (δ + 55 * ε)) (pow_pos hHpos 2))).mpr
    calc
      (1 / CΔlo) * N = N / CΔlo := by ring
      _ ≤ Δ₁ * (x ^ (δ + 55 * ε) * Hscale ^ 2) :=
        (div_le_iff₀ hCΔloPos).mpr (by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using hΔlower)
  have hHproduct :
      Hscale * M = x ^ ε * R₀ * Q ^ 2 :=
    (eq_div_iff (hM.ne')).mp hHdef
  have hRQeq : R₀ * Q ^ 2 = Hscale * M / x ^ ε := by
    apply (eq_div_iff (hpow ε).ne').mpr
    nlinarith only [hHproduct]
  have hmnormalized : (m : ℝ) ≤
      Cm * x ^ (δ - ε) * M * Hscale ^ 2 / ((gV : ℝ) * Δ₁) := by
    calc
      (m : ℝ) ≤ Cm * x ^ δ * R₀ * Q ^ 2 * Hscale /
          ((gV : ℝ) * Δ₁) := hmupper
      _ = Cm * x ^ δ * (R₀ * Q ^ 2) * Hscale /
          ((gV : ℝ) * Δ₁) := by ring
      _ = Cm * (x ^ δ / x ^ ε) * M * Hscale ^ 2 / ((gV : ℝ) * Δ₁) := by
        rw [hRQeq]
        field_simp (disch := positivity)
      _ = Cm * x ^ (δ - ε) * M * Hscale ^ 2 / ((gV : ℝ) * Δ₁) := by
        rw [Real.rpow_sub hxpos]
  have hs₂one : (1 : ℝ) ≤ (Nat.gcd w₂ m : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right w₂ (Nat.pos_of_ne_zero hm.ne_zero)
  have hTupper :
      max ((Nat.gcd w₂ m : ℝ)⁻¹) Hscale⁻¹ *
          (x ^ (δ + 100 * ε) * Hscale ^ 2 * N / ((gV : ℝ) * Δ₁)) ≤
        x ^ (δ + 100 * ε) * Hscale ^ 2 * N / ((gV : ℝ) * Δ₁) := by
    exact mul_le_of_le_one_left (by positivity)
      (max_le (inv_le_one_of_one_le₀ hs₂one) (inv_le_one_of_one_le₀ hH))
  refine ⟨hsm, hswm, hKlam, hT, hΔstar, hTupper, hcutoff, hKT,
    hempty, hnonempty, hξnonneg, hξsum, hξproduct, ?_⟩
  intro φ ψ hφ hψ hsφ hsψ heφ heψ k dstar nstar
  have hγnonneg : 0 ≤ γ := by linarith only [hγlower, hω, hδ, hε]
  have hraw :=
    hSigma x hxsum m q₀ c₁ c₂ w₁ w₂ z₁ gV hm hq₀ hc₁ hc₂ hgV
      hw₁ hsw₁ hz₁ hwz hzm lam lamTilde k ell A B d₀ dstar nstar
      Λ Δ₁ N M Hscale γ hΛ hΔ₁ hNpos hM hH hd₀ hγnonneg hγupper
      hNγ hMNhi hHbound hΔlower' hΔupper hmnormalized hwupper hΛupper
      hdyadic hdyadicTilde hw₂ hw₂Tilde hscop hA φ ψ hφ hψ hsφ hsψ heφ heψ
  refine ⟨hraw.1, hraw.2.1, hraw.2.2.trans_eq ?_⟩
  simpa only [Real.rpow_eq_pow, div_eq_mul_inv, one_mul, mul_assoc] using
    congrArg (fun t : ℝ => Csum * t) (hξproduct k).symm

open Classical in
theorem stad_sourceTerminalSigma5_uniform_bound_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε Berr cD CD cN CN c₀ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε) (hBerr : 0 < Berr)
    (hcD : 0 < cD) (hCD : cD ≤ CD) (hcN : 0 < cN) (hCN : cN ≤ CN)
    (hc₀ : 0 < c₀)
    (CX CR CQ CΔlo CΔhi Cm CΛ Cw : ℝ)
    (hCX : 1 ≤ CX) (hCR : 1 ≤ CR) (hCQ : 1 ≤ CQ)
    (hCΔlo : 1 ≤ CΔlo) (hCΔhi : 1 ≤ CΔhi) (hCm : 1 ≤ Cm)
    (hCΛ : 1 ≤ CΛ) (hCw : 1 ≤ Cw)
    (Cφ Eφ Cψ Eψ : ℕ → ℝ)
    (hCφ : ∀ r : ℕ, 0 ≤ Cφ r) (hCψ : ∀ r : ℕ, 0 ≤ Cψ r) :
    ∃ Csum X₀ : ℝ, 0 < Csum ∧ Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (m q₀ c₁ c₂ w₁ w₂ z₁ gV : ℕ) (hm : Squarefree m),
      q₀ ∣ m → c₁ ∣ m → c₂ ∣ m → 0 < gV →
      0 < w₁ → Squarefree w₁ → 0 < z₁ → w₁ ∣ z₁ → Nat.Coprime z₁ m →
      ∀ (M N R₀ Q Hscale Δ₁ Λ γ : ℝ),
      0 < M → 0 < R₀ → 0 < Q → 1 ≤ Hscale → 0 < Δ₁ → Λ ≠ 0 →
      N = x ^ γ → (1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ + 100 * ε ≤ γ → γ ≤ 1 →
      x / CX ≤ M * N → M * N ≤ CX * x →
      N ≤ CR * x ^ (δ + 4 * ε) * R₀ →
      R₀ * Q ≤ CQ * x ^ ((1 / 2 : ℝ) + 2 * sieveOmega + ε) →
      Hscale = x ^ ε * R₀ * Q ^ 2 / M →
      N ≤ CΔlo * x ^ (δ + 55 * ε) * Hscale ^ 2 * Δ₁ →
      Δ₁ ≤ CΔhi * N / (x ^ (55 * ε) * Hscale ^ 2) →
      (m : ℝ) ≤ Cm * x ^ δ * R₀ * Q ^ 2 * Hscale /
        ((gV : ℝ) * Δ₁) →
      (w₁ : ℝ) ≤ Cw * x ^ (5 * ε) * Δ₁ →
      |Λ| ≤ CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2 / ((w₁ : ℝ) * (gV : ℝ)) →
      ∀ (lam lamTilde l ℓ aPhase Bshift d₀ : ℤ),
      c₀ * x ^ (5 * ε) * Δ₁ ≤ (d₀ : ℝ) →
      (1 ≤ (lam : ℝ) / Λ ∧ (lam : ℝ) / Λ < 2) →
      (1 ≤ (lamTilde : ℝ) / Λ ∧ (lamTilde : ℝ) / Λ < 2) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lam.natAbs.factorization p) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lamTilde.natAbs.factorization p) →
      Int.gcd (((z₁ / w₁ : ℕ) : ℤ)) ((m : ℤ) * lam * lamTilde) = 1 →
      IsUnit (aPhase : ZMod m) →
      ∀ (E : ZMod q₀ → Finset (ZMod q₀)),
      (∀ r, (E r).card ≤ Int.gcd (q₀ : ℤ) ℓ) →
      ∀ (φ ψ : ℝ → ℂ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
      Function.support φ ⊆ Set.Icc cD CD →
      Function.support ψ ⊆ Set.Icc cN CN →
      (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r φ t‖ ≤ Cφ r * (Real.log x) ^ Eφ r) →
      (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r ψ t‖ ≤ Cψ r * (Real.log x) ^ Eψ r) →
      letI : NeZero m := ⟨hm.ne_zero⟩
      let s : ℕ := z₁ / w₁
      let s₂ : ℕ := Nat.gcd w₂ m
      let g₀ : ℕ := Int.gcd (q₀ : ℤ) ℓ
      let T : ℝ := max ((s₂ : ℝ)⁻¹) Hscale⁻¹ *
        (x ^ (δ + 100 * ε) * Hscale ^ 2 * N / ((gV : ℝ) * Δ₁))
      let Δstar : ℝ := min (N / (|Λ| * x ^ (5 * ε))) Δ₁
      let R : ℝ :=
        (x ^ (4 * ε) * (s₂ : ℝ) * T / (q₀ : ℝ)) * (Δ₁ / Δstar) *
          (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
          (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))
      let τ : ℕ → ℝ := fun d => ((z₁ : ℝ) * (d : ℝ) - (d₀ : ℝ)) / Δ₁
      let D : Finset ℕ :=
        (Finset.Icc 1 ⌊((d₀ : ℝ) + CD * Δ₁) / (z₁ : ℝ)⌋₊).filter
          fun d : ℕ => φ (τ d) ≠ 0
      let I : Finset ℤ := (Finset.Icc ⌈cN * N⌉ ⌊CN * N⌋).filter
        fun n : ℤ => ψ ((n : ℝ) / N) ≠ 0
      let C : ℕ → ℤ → ℂ := fun d n =>
        if (n : ZMod q₀) ∈ E (d : ZMod q₀) then 1 else 0
      let Jn : ℕ → ℤ → ℤ → ℤ := fun d n nt =>
        (lam * (nt + Bshift * (d : ℤ)) -
          lamTilde * (n + Bshift * (d : ℤ))) / (d : ℤ)
      let U₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
        if Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1 ∧
            Int.gcd (n * nt) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
            Int.gcd ((n + l * (d : ℤ)) * (nt + l * (d : ℤ))) (c₂ : ℤ) = 1 ∧
            (Int.gcd (Jn d n nt) (m : ℤ) : ℝ) ≤ T then
          C d n * C d nt *
            reciprocalUnitPhase m ((aPhase : ZMod m) * (Jn d n nt : ZMod m))
              (((n + Bshift * (d : ℤ) : ℤ) : ZMod m) *
                ((nt + Bshift * (d : ℤ) : ℤ) : ZMod m))
        else 0
      let term₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
        if Int.ModEq ((s * d : ℕ) : ℤ) (lam * nt) (lamTilde * n) then
          U₅ d n nt * φ (τ d) * ψ ((n : ℝ) / N) * ψ ((nt : ℝ) / N)
        else 0
      let S₅ : ℂ := ∑ d ∈ D, ∑ n ∈ I, ∑ nt ∈ I, term₅ d n nt
      S₅ = (∑' d : ℕ, ∑' n : ℤ, ∑' nt : ℤ, term₅ d n nt) ∧
        ‖S₅‖ ≤ Csum * ((q₀ * g₀ : ℕ) : ℝ) * R + x ^ (-Berr) := by
  obtain ⟨Cstar, Estar, hstarConst, Xred, hXred, hred⟩ :=
    sourceTerminalSigma5_uniform_reduction ε Berr cD CD cN CN c₀
      CΔhi 1 1 1 hε hBerr hcD hcN (hcN.trans_le hCN) hc₀
      (zero_le_one.trans hCΔhi) (by norm_num) (by norm_num) (by norm_num)
      Cφ Eφ Cψ Eψ hCφ hCψ
  have hCstar (r : ℕ) : 0 ≤ Cstar r := (hstarConst r).1.le
  obtain ⟨Cweight, C₆, Xsix, hCweight, hC₆, hXsix, hsix⟩ :=
    stad_sourceTerminalSigma6_xi_uniform_bounds_of_deligne hDeligne
      sieveOmega δ ε (max 1 (2 * CN / c₀)) cD CD cN CN
      hω hδ hε (le_max_left _ _) hcD hCD hcN hCN
      CX CR CQ CΔlo CΔhi Cm CΛ Cw
      hCX hCR hCQ hCΔlo hCΔhi hCm hCΛ hCw
      Cstar Estar Cstar Estar hCstar hCstar
  refine ⟨C₆ * Cweight, max Xred Xsix, mul_pos hC₆ hCweight,
    hXred.trans (le_max_left _ _), ?_⟩
  intro x hx m q₀ c₁ c₂ w₁ w₂ z₁ gV hm hq₀ hc₁ hc₂ hgV
    hw₁ hw₁sq hz₁ hwz hzm M N R₀ Q Hscale Δ₁ Λ γ
    hM hR₀ hQ hHscale hΔ₁ hΛ hNγ hγlo hγhi hMNlo hMNhi hNR hRQ
    hHdef hΔlower hΔupper hmupper hwupper hΛupper
    lam lamTilde l ℓ aPhase Bshift d₀ hd₀ hlam hlamTilde hw₂ hw₂Tilde
    hprimitive hA E hE φ ψ hφ hψ hsφ hsψ hbφ hbψ
    s s₂ g₀ T Δstar R τ D I C Jn U₅ term₅ S₅
  have hxred : Xred ≤ x := (le_max_left _ _).trans hx
  have hxsix : Xsix ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans (hXred.trans hxred)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hN : 0 < N := hNγ.symm ▸ Real.rpow_pos_of_pos hx0 γ
  have hNcap : N ≤ x := hNγ.symm ▸ Real.rpow_le_self_of_one_le hx1 hγhi
  have hden : 1 ≤ x ^ (55 * ε) * Hscale ^ 2 :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hx1 (by positivity)) (one_le_pow₀ hHscale)
  have hΔcap : Δ₁ ≤ CΔhi * x := by
    calc
      Δ₁ ≤ CΔhi * N / (x ^ (55 * ε) * Hscale ^ 2) := hΔupper
      _ ≤ CΔhi * N := div_le_self (by positivity) hden
      _ ≤ CΔhi * x := mul_le_mul_of_nonneg_left hNcap (zero_le_one.trans hCΔhi)
  have hd₀nonneg : 0 ≤ d₀ := by
    have hpos : 0 < (d₀ : ℝ) :=
      (mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hx0 _)) hΔ₁).trans_le hd₀
    exact_mod_cast hpos.le
  let : NeZero m := ⟨hm.ne_zero⟩
  have hqpos : 0 < q₀ := Nat.pos_of_dvd_of_pos hq₀ (Nat.pos_of_ne_zero hm.ne_zero)
  let : NeZero q₀ := ⟨Nat.ne_of_gt hqpos⟩
  let J : ℕ := ⌈(Berr + (2 * (1 : ℝ) + 3 * 1) + 2) / (5 * ε)⌉₊
  let CK : ℝ := 2 * CN / c₀
  let Jk : ℤ → ℤ := fun k => (s : ℤ) * k + (lam - lamTilde) * Bshift
  let nk : ℤ → ℕ → ℤ → ℤ := fun k d n =>
    (lamTilde * n + (s : ℤ) * k * (d : ℤ)) / lam
  let Klam : ℝ := (w₁ : ℝ) * |Λ| * N / (x ^ (5 * ε) * Δ₁)
  let Kadm : Finset ℤ := (Finset.Icc (-⌊CK * Klam⌋) ⌊CK * Klam⌋).filter
    fun k : ℤ => (w₂ : ℤ) ∣ k ∧ (Int.gcd (Jk k) (m : ℤ) : ℝ) ≤ T
  let S : Finset ℤ := (Finset.Icc ⌈-(max 1 CK * Klam)⌉ ⌊max 1 CK * Klam⌋).filter
    fun k : ℤ => (w₂ : ℤ) ∣ k ∧ (Int.gcd (Jk k) (m : ℤ) : ℝ) ≤ T
  let ξ : ℤ → ℝ := fun k =>
    (Int.gcd (Jk k) (m : ℤ) : ℝ) / (x ^ ε * (s₂ : ℝ) * T)
  let ρ : ℝ := (lamTilde : ℝ) / (lam : ℝ)
  let σ : ℤ → ℝ := fun k => (k : ℝ) * (d₀ : ℝ) / ((w₁ : ℝ) * (lam : ℝ) * N)
  let η : ℤ → ℝ := fun k => (k : ℝ) * Δ₁ / ((w₁ : ℝ) * (lam : ℝ) * N)
  let nStar : ℕ → ℤ → ℝ → ℂ := fun j k u =>
    ψ u * iteratedDeriv j ψ (ρ * u + σ k)
  let dRaw : ℕ → ℤ → ℝ → ℂ := fun j k u =>
    ((η k * u) ^ j / (Nat.factorial j : ℝ)) • φ u
  let dStar : ℕ → ℤ → ℝ → ℂ := fun j k u =>
    ((J + 1 : ℕ) : ℝ) • dRaw j k u
  let term₆ : ℤ → ℕ → ZMod q₀ → ZMod q₀ → ℕ → ℤ → ℂ :=
    fun k j dstar nstar d n =>
      if (d : ZMod q₀) = dstar ∧ (n : ZMod q₀) = nstar ∧
          Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1 ∧
          lam ∣ lamTilde * n + (s : ℤ) * k * (d : ℤ) ∧
          Int.gcd (n * nk k d n) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
          Int.gcd ((n + l * (d : ℤ)) * (nk k d n + l * (d : ℤ))) (c₂ : ℤ) = 1 then
        dStar j k (τ d) * nStar j k ((n : ℝ) / N) *
          reciprocalUnitPhase m ((aPhase : ZMod m) * (Jk k : ZMod m))
            (((n + Bshift * (d : ℤ) : ℤ) : ZMod m) *
              ((nk k d n + Bshift * (d : ℤ) : ℤ) : ZMod m))
      else 0
  let S₆ : ℤ → ℕ → ZMod q₀ → ZMod q₀ → ℂ := fun k j dstar nstar =>
    ∑ d ∈ D, ∑ n ∈ I, term₆ k j dstar nstar d n
  let maxS₆ : ℤ → ℝ≥0 := fun k =>
    (Finset.univ : Finset (Fin (J + 1) × (ZMod q₀ × ZMod q₀))).sup fun r =>
      ‖S₆ k r.1.val r.2.1 r.2.2‖₊
  have hReduction := hred x hxred φ ψ hφ hψ hsφ hsψ hbφ hbψ
    Δ₁ N Λ hΔ₁ hN hΛ
    (by simpa only [Real.rpow_one] using hΔcap)
    (by simpa only [Real.rpow_one, one_mul] using hNcap)
    m q₀ w₁ z₁ w₂ c₁ c₂ hq₀ hw₁ hz₁ hwz
    lam lamTilde d₀ l ℓ aPhase Bshift T
    hlam hlamTilde hd₀ hprimitive hw₂ hw₂Tilde E hE
  rcases hReduction with
    ⟨hDmem, hDint, _, hImem, hS₅tsum, _, _, _, _, hKadm, _, _, _, _, _,
      hstar, _, hmaxAttain, hbound⟩
  change (∀ k : ℤ, ∃ r : Fin (J + 1) × (ZMod q₀ × ZMod q₀),
    maxS₆ k = ‖S₆ k r.1.val r.2.1 r.2.2‖₊) at hmaxAttain
  have hXi := hsix x hxsix m q₀ c₁ c₂ w₁ w₂ z₁ gV hm hq₀ hc₁ hc₂ hgV
    hw₁ hw₁sq hz₁ hwz hzm M N R₀ Q Hscale Δ₁ Λ γ
    hM hR₀ hQ hHscale hΔ₁ hΛ hNγ hγlo hγhi hMNlo hMNhi hNR hRQ
    hHdef hΔlower hΔupper hmupper hwupper hΛupper
    lam lamTilde l aPhase Bshift d₀ hd₀nonneg hlam hlamTilde hw₂ hw₂Tilde
    hprimitive hA
  rcases hXi with
    ⟨_, _, hKlam, hT, hΔstar, _, _, _, _, _, hξ, hξsum, _, hPointwise⟩
  change 0 < Klam at hKlam
  change 0 < T at hT
  change 0 < Δstar at hΔstar
  change (∀ k : ℤ, 0 ≤ ξ k) at hξ
  change (∑ k ∈ S, ξ k) ≤ Cweight at hξsum
  have hR : 0 ≤ R := by positivity
  have hKsub : Kadm ⊆ S := by
    intro k hk
    obtain ⟨hkabs, hkw, hkgcd⟩ := (hKadm k).mp hk
    have hbig : |(k : ℝ)| ≤ max 1 CK * Klam :=
      hkabs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hKlam.le)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (abs_le.mp hbig).1,
        Int.le_floor.mpr (abs_le.mp hbig).2⟩, hkw, hkgcd⟩
  have hmass : (∑ k ∈ Kadm, ξ k) ≤ Cweight :=
    (Finset.sum_le_sum_of_subset_of_nonneg hKsub (fun k _ _ => hξ k)).trans hξsum
  have hStarBound (k : ℤ) (hk : k ∈ Kadm) (j : ℕ) (hj : j ≤ J)
      (dstar nstar : ZMod q₀) :
      ‖S₆ k j dstar nstar‖ ≤ C₆ * ξ k * R := by
    obtain ⟨hnSmooth, hdSmooth, hnSupport, hdSupport, hderiv⟩ := hstar k hk j hj
    have hComplete := hPointwise (dStar j k) (nStar j k)
      hdSmooth hnSmooth hdSupport hnSupport
      (fun r u => (hderiv r u).2) (fun r u => (hderiv r u).1)
      k (dstar.val : ℤ) (nstar.val : ℤ)
    let HInt : ℤ × ℤ → ℂ := fun z =>
      let nt : ℤ := (lamTilde * z.2 + (s : ℤ) * k * z.1) / lam
      if Int.ModEq (q₀ : ℤ) z.1 (dstar.val : ℤ) ∧
          Int.ModEq (q₀ : ℤ) z.2 (nstar.val : ℤ) ∧
          Int.gcd z.1 ((m : ℤ) * lam * lamTilde) = 1 ∧
          lam ∣ lamTilde * z.2 + (s : ℤ) * k * z.1 ∧
          Int.gcd (z.2 * nt) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
          Int.gcd ((z.2 + l * z.1) * (nt + l * z.1)) (c₂ : ℤ) = 1 then
        dStar j k (((z₁ : ℝ) * (z.1 : ℝ) - (d₀ : ℝ)) / Δ₁) *
          nStar j k ((z.2 : ℝ) / N) *
          reciprocalUnitPhase m ((aPhase : ZMod m) * (Jk k : ZMod m))
            (((z.2 + Bshift * z.1 : ℤ) : ZMod m) *
              ((nt + Bshift * z.1 : ℤ) : ZMod m))
      else 0
    let BD : Finset ℤ :=
      Finset.Icc ⌈((d₀ : ℝ) + cD * Δ₁) / (z₁ : ℝ)⌉
        ⌊((d₀ : ℝ) + CD * Δ₁) / (z₁ : ℝ)⌋
    let BN : Finset ℤ := Finset.Icc ⌈cN * N⌉ ⌊CN * N⌋
    let total : ℂ := ∑ d ∈ BD, ∑ n ∈ BN, HInt (d, n)
    rcases hComplete with ⟨hCompleteSum, _, hCompleteNorm⟩
    change HasSum HInt total at hCompleteSum
    change ‖total‖ ≤ C₆ * ξ k * R at hCompleteNorm
    let F : ℕ × ℤ → ℂ := fun z => term₆ k j dstar nstar z.1 z.2
    have hFzero (z : ℕ × ℤ) (hz : z ∉ D ×ˢ I) : F z = 0 := by
      by_cases hd : z.1 ∈ D
      · have hn : z.2 ∉ I := fun hn => hz (Finset.mem_product.mpr ⟨hd, hn⟩)
        have hzero : ψ ((z.2 : ℝ) / N) = 0 := (hImem z.2).not_left.mp hn
        simp [F, term₆, nStar, hzero]
      · have hzero : φ (τ z.1) = 0 := (hDmem z.1).not_left.mp hd
        simp [F, term₆, dStar, dRaw, hzero]
    have hNatSum : HasSum F (S₆ k j dstar nstar) := by
      simpa only [Finset.sum_product, F, S₆] using
        (hasSum_sum_of_ne_finset_zero hFzero)
    let f : ℕ × ℤ → ℤ × ℤ := fun z => ((z.1 : ℤ), z.2)
    have hf : Function.Injective f :=
      (Nat.cast_injective : Function.Injective (fun d : ℕ => (d : ℤ))).prodMap
        Function.injective_id
    have hrep (z : ℤ) (r : ZMod q₀) :
        Int.ModEq (q₀ : ℤ) z (r.val : ℤ) ↔ (z : ZMod q₀) = r := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    have heq (z : ℕ × ℤ) : HInt (f z) = F z := by
      simp only [HInt, f, F, term₆, nk, τ, hrep, Int.cast_natCast]
    have hOutside (z : ℤ × ℤ) (hz : z ∉ Set.range f) : HInt z = 0 := by
      have hdneg : z.1 < 0 := by
        by_contra hnot
        have hd : 0 ≤ z.1 := le_of_not_gt hnot
        apply hz
        refine ⟨(z.1.toNat, z.2), ?_⟩
        exact Prod.ext (Int.toNat_of_nonneg hd) rfl
      have hzero : φ (((z₁ : ℝ) * (z.1 : ℝ) - (d₀ : ℝ)) / Δ₁) = 0 := by
        by_contra hne
        exact (not_lt_of_ge hdneg.le) (hDint z.1 hne)
      simp [HInt, dStar, dRaw, hzero]
    have hOldSum : HasSum HInt (S₆ k j dstar nstar) :=
      (hf.hasSum_iff hOutside).mp (hNatSum.congr_fun heq)
    have htotal : S₆ k j dstar nstar = total := hOldSum.unique hCompleteSum
    rw [htotal]
    exact hCompleteNorm
  have hmaxBound (k : ℤ) (hk : k ∈ Kadm) :
      (maxS₆ k : ℝ) ≤ C₆ * ξ k * R := by
    obtain ⟨r, hr⟩ := hmaxAttain k
    rw [hr]
    exact hStarBound k hk r.1.val (Nat.le_of_lt_succ r.1.isLt) r.2.1 r.2.2
  have hsumBound : (∑ k ∈ Kadm, (maxS₆ k : ℝ)) ≤ C₆ * Cweight * R := by
    calc
      _ ≤ ∑ k ∈ Kadm, C₆ * ξ k * R := Finset.sum_le_sum hmaxBound
      _ = C₆ * (∑ k ∈ Kadm, ξ k) * R := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C₆ * Cweight * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC₆.le) hR
  refine ⟨hS₅tsum, hbound.trans ?_⟩
  calc
    _ ≤ ((q₀ * g₀ : ℕ) : ℝ) * (C₆ * Cweight * R) + x ^ (-Berr) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hsumBound (Nat.cast_nonneg (q₀ * g₀))) le_rfl
    _ = (C₆ * Cweight) * ((q₀ * g₀ : ℕ) : ℝ) * R + x ^ (-Berr) := by ring

end

end PrimeGap186

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
section
open scoped ContDiff
open Classical in
theorem stad_sourceTerminalSigma5_retreated_bound_of_deligne
    (hDeligne :
      (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
        c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
        A ≠ 0 → B ≠ 0 →
          ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
            unnormalizedKloosterman2 p (A / t) *
              unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
            8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    (sieveOmega δ ε cD CD cN CN c₀ : ℝ)
    (hω : 0 < sieveOmega) (hδ : 0 < δ) (hε : 0 < ε)
    (hcD : 0 < cD) (hCD : cD ≤ CD) (hcN : 0 < cN) (hCN : cN ≤ CN)
    (hc₀ : 0 < c₀)
    (CX CR CQ CΔlo CΔhi Cm CΛ Cw Cκ cₘ : ℝ)
    (hCX : 1 ≤ CX) (hCR : 1 ≤ CR) (hCQ : 1 ≤ CQ)
    (hCΔlo : 1 ≤ CΔlo) (hCΔhi : 1 ≤ CΔhi) (hCm : 1 ≤ Cm)
    (hCΛ : 1 ≤ CΛ) (hCw : 1 ≤ Cw) (hCκ : 1 ≤ Cκ) (hcₘ : 0 < cₘ) (hcₘone : cₘ ≤ 1)
    (Cφ Eφ Cψ Eψ : ℕ → ℝ)
    (hCφ : ∀ r : ℕ, 0 ≤ Cφ r) (hCψ : ∀ r : ℕ, 0 ≤ Cψ r) :
    ∃ Csum X₀ : ℝ, 0 < Csum ∧ Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (m q₀ c₁ c₂ w₁ w₂ z₁ gV : ℕ) (hm : Squarefree m),
      q₀ ∣ m → c₁ ∣ m → c₂ ∣ m → 0 < gV →
      0 < w₁ → Squarefree w₁ → 0 < z₁ → w₁ ∣ z₁ → Nat.Coprime z₁ m →
      ∀ (M N R₀ Q Hscale Δ₁ Λ κ γ : ℝ),
      0 < M → 0 < R₀ → 0 < Q → 1 ≤ Hscale → 0 < Δ₁ → Λ ≠ 0 → 1 ≤ κ →
      N = x ^ γ →
      max ((1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ + 100 * ε)
        (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
      γ ≤ (1 / 2 : ℝ) - 4 * sieveOmega - 2 * δ - 50 * ε →
      x / CX ≤ M * N → M * N ≤ CX * x →
      N ≤ CR * x ^ (δ + 4 * ε) * R₀ →
      R₀ * Q ≤ CQ * x ^ ((1 / 2 : ℝ) + 2 * sieveOmega + ε) →
      Hscale = x ^ ε * R₀ * Q ^ 2 / M →
      κ ≤ Cκ →
      N ≤ CΔlo * x ^ (δ + 55 * ε) * Hscale ^ 2 * Δ₁ →
      Δ₁ ≤ CΔhi * N / (x ^ (55 * ε) * Hscale ^ 2) →
      cₘ * (R₀ * Q ^ 2 * Hscale) /
        ((gV : ℝ) * κ * Δ₁) ≤ (q₀ : ℝ)^2 * (m : ℝ) →
      (m : ℝ) ≤ Cm * x ^ δ * R₀ * Q ^ 2 * Hscale /
        ((gV : ℝ) * Δ₁) →
      (w₁ : ℝ) ≤ Cw * x ^ (5 * ε) * Δ₁ →
      |Λ| ≤ CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2 / ((w₁ : ℝ) * (gV : ℝ)) →
      ∀ (lam lamTilde l ℓ aPhase Bshift d₀ : ℤ),
      c₀ * x ^ (5 * ε) * Δ₁ ≤ (d₀ : ℝ) →
      (1 ≤ (lam : ℝ) / Λ ∧ (lam : ℝ) / Λ < 2) →
      (1 ≤ (lamTilde : ℝ) / Λ ∧ (lamTilde : ℝ) / Λ < 2) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lam.natAbs.factorization p) →
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lamTilde.natAbs.factorization p) →
      Int.gcd (((z₁ / w₁ : ℕ) : ℤ)) ((m : ℤ) * lam * lamTilde) = 1 →
      IsUnit (aPhase : ZMod m) →
      ∀ (E : ZMod q₀ → Finset (ZMod q₀)),
      (∀ r, (E r).card ≤ Int.gcd (q₀ : ℤ) ℓ) →
      ∀ (φ ψ : ℝ → ℂ), ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
      Function.support φ ⊆ Set.Icc cD CD →
      Function.support ψ ⊆ Set.Icc cN CN →
      (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r φ t‖ ≤ Cφ r * (Real.log x) ^ Eφ r) →
      (∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r ψ t‖ ≤ Cψ r * (Real.log x) ^ Eψ r) →
      letI : NeZero m := ⟨hm.ne_zero⟩
      let s : ℕ := z₁ / w₁
      let s₂ : ℕ := Nat.gcd w₂ m
      let g₀ : ℕ := Int.gcd (q₀ : ℤ) ℓ
      let T : ℝ := max ((s₂ : ℝ)⁻¹) Hscale⁻¹ *
        (x ^ (δ + 100 * ε) * Hscale ^ 2 * N / ((gV : ℝ) * Δ₁))
      let τ : ℕ → ℝ := fun d => ((z₁ : ℝ) * (d : ℝ) - (d₀ : ℝ)) / Δ₁
      let D : Finset ℕ :=
        (Finset.Icc 1 ⌊((d₀ : ℝ) + CD * Δ₁) / (z₁ : ℝ)⌋₊).filter
          fun d : ℕ => φ (τ d) ≠ 0
      let I : Finset ℤ := (Finset.Icc ⌈cN * N⌉ ⌊CN * N⌋).filter
        fun n : ℤ => ψ ((n : ℝ) / N) ≠ 0
      let C : ℕ → ℤ → ℂ := fun d n =>
        if (n : ZMod q₀) ∈ E (d : ZMod q₀) then 1 else 0
      let Jn : ℕ → ℤ → ℤ → ℤ := fun d n nt =>
        (lam * (nt + Bshift * (d : ℤ)) -
          lamTilde * (n + Bshift * (d : ℤ))) / (d : ℤ)
      let U₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
        if Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1 ∧
            Int.gcd (n * nt) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
            Int.gcd ((n + l * (d : ℤ)) * (nt + l * (d : ℤ))) (c₂ : ℤ) = 1 ∧
            (Int.gcd (Jn d n nt) (m : ℤ) : ℝ) ≤ T then
          C d n * C d nt *
            reciprocalUnitPhase m ((aPhase : ZMod m) * (Jn d n nt : ZMod m))
              (((n + Bshift * (d : ℤ) : ℤ) : ZMod m) *
                ((nt + Bshift * (d : ℤ) : ℤ) : ZMod m))
        else 0
      let term₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
        if Int.ModEq ((s * d : ℕ) : ℤ) (lam * nt) (lamTilde * n) then
          U₅ d n nt * φ (τ d) * ψ ((n : ℝ) / N) * ψ ((nt : ℝ) / N)
        else 0
      let S₅ : ℂ := ∑ d ∈ D, ∑ n ∈ I, ∑ nt ∈ I, term₅ d n nt
      let Rtarget : ℝ := max (x ^ (δ + 10 * ε) * Hscale ^ 3) (Hscale ^ 4)
      S₅ = (∑' d : ℕ, ∑' n : ℤ, ∑' nt : ℤ, term₅ d n nt) ∧
        ‖S₅‖ ≤ Csum *
          ((s₂ : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) ^ 2 * N ^ 2 /
            (κ ^ 2 * x ^ (27 * ε) * Rtarget)) := by
  let CH : ℝ := CX * CR * CQ ^ 2
  let cDelta : ℝ := 1 / CΔlo
  let cStar : ℝ := min (1 / CΔlo) (1 / CΛ)
  let lowerM : ℝ := cₘ / CΔhi
  let B0 : ℝ := 16 * sieveOmega + 5 * δ + 65 * ε
  have hCH : 0 < CH := by dsimp [CH]; positivity
  have hcDelta : 0 < cDelta := by dsimp [cDelta]; positivity
  have hcStar : 0 < cStar := by dsimp [cStar]; positivity
  have hlowerM : 0 < lowerM := by dsimp [lowerM]; positivity
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  let CA : ℝ := CX * Cκ ^ 3 * max CH (CH ^ 2) / lowerM
  let CB : ℝ := Cκ ^ 2 * max (CH ^ 7) (CH ^ 8) / cStar
  let CC : ℝ := CX * Cm * Cκ ^ 2 * max (CH ^ 11) (CH ^ 12) /
    (cDelta * cStar)
  obtain ⟨hCA, hCB, hCC, hresources⟩ :=
    source_terminal_three_ratios_of_resources sieveOmega δ ε Cκ CH CX cDelta cStar lowerM Cm
      hω hδ hε (by positivity) (by positivity) (by positivity)
      hcDelta hcStar hlowerM (by positivity)
  change 0 < CA at hCA
  change 0 < CB at hCB
  change 0 < CC at hCC
  obtain ⟨C5, X5, hC5, hX5, hfive⟩ :=
    stad_sourceTerminalSigma5_uniform_bound_of_deligne hDeligne sieveOmega δ ε B0 cD CD cN CN c₀
      hω hδ hε hB0 hcD hCD hcN hCN hc₀ CX CR CQ CΔlo CΔhi Cm CΛ Cw
      hCX hCR hCQ hCΔlo hCΔhi hCm hCΛ hCw Cφ Eφ Cψ Eψ hCφ hCψ
  obtain ⟨_, Xgcd, _, _, hgcd⟩ :=
    stad_sourceTerminal_gcd_weight_application sieveOmega δ ε 1 CΛ CX CR CQ CΔlo Cm
      hω hδ hε le_rfl hCΛ hCX hCR hCQ hCΔlo hCm
  let Csum : ℝ := C5 * (CA + 2 * CB + CC) + Cκ ^ 2 * CH ^ 4
  let X₀ : ℝ := max X5 (max Xgcd (CΔhi ^ ((55 * ε)⁻¹)))
  refine ⟨Csum, X₀, by dsimp [Csum]; positivity,
    hX5.trans (le_max_left _ _), ?_⟩
  intro x hx m q₀ c₁ c₂ w₁ w₂ z₁ gV hm hq₀ hc₁ hc₂ hgV
    hw₁ hw₁sq hz₁ hwz hzm M N R₀ Q Hscale Δ₁ Λ κ γ
    hM hR₀ hQ hHscale hΔ₁ hΛ hκ hNγ hγlo hγhi hMNlo hMNhi hNR hRQ
    hHdef hκbound hΔlower hΔupper hmlower hmupper hwupper hΛupper
    lam lamTilde l ℓ aPhase Bshift d₀ hd₀ hlam hlamTilde hw₂ hw₂Tilde
    hprimitive hA E hE φ ψ hφ hψ hsφ hsψ hbφ hbψ
    s s₂ g₀ T τ D I C Jn U₅ term₅ S₅ Rtarget
  have hx5 : X5 ≤ x := (le_max_left _ _).trans hx
  have hxgcd : Xgcd ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxcap : CΔhi ^ ((55 * ε)⁻¹) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 ≤ x :=
    (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans (hX5.trans hx5)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hpow (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hγfirst : (1 / 4 : ℝ) + 12 * sieveOmega + 4 * δ + 100 * ε ≤ γ :=
    (le_max_left _ _).trans hγlo
  have hγpos : 0 < γ := by linarith only [hγfirst, hω, hδ, hε]
  have hγone : γ ≤ 1 := by linarith only [hγhi, hω, hδ, hε]
  have hN : 0 < N := hNγ.symm ▸ hpow γ
  have hNone : 1 ≤ N := hNγ.symm ▸ Real.one_le_rpow hx1 hγpos.le
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hqpos : 0 < q₀ := Nat.pos_of_dvd_of_pos hq₀ hmpos
  have hqone : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hqpos
  have hqreal : 0 < (q₀ : ℝ) := by positivity
  have hgone : (1 : ℝ) ≤ (gV : ℝ) := by exact_mod_cast hgV
  have hgreal : 0 < (gV : ℝ) := by positivity
  have hwone : (1 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast hw₁
  have hw₂pos : 0 < w₂ := by
    rw [hw₂]
    exact Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hs₂pos : 0 < s₂ := Nat.gcd_pos_of_pos_right w₂ hmpos
  have hs₂one : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂pos
  have hs₂real : 0 < (s₂ : ℝ) := by positivity
  have hg₀pos : 0 < g₀ :=
    Int.gcd_pos_of_ne_zero_left ℓ (by exact_mod_cast hqpos.ne')
  have hg₀one : (1 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast hg₀pos
  have hg₀real : 0 < (g₀ : ℝ) := by positivity
  have hHpos : 0 < Hscale := zero_lt_one.trans_le hHscale
  have hκpos : 0 < κ := zero_lt_one.trans_le hκ
  have hΛpos : 0 < |Λ| := abs_pos.mpr hΛ
  let Δstar : ℝ := min (N / (|Λ| * x ^ (5 * ε))) Δ₁
  have hΔstar : 0 < Δstar := by dsimp [Δstar]; positivity
  have hHbound : Hscale ≤ CH * x ^ (4 * sieveOmega + δ + 7 * ε) :=
    (hgcd x hxgcd m q₀ gV w₁ w₂ z₁
      hm hq₀ hgV hw₁sq hw₂pos hz₁ hwz hzm M N R₀ Q Hscale Δ₁ Λ γ
      hM hR₀ hQ hHscale hΔ₁ hΛ hNγ hγfirst hMNlo hMNhi hNR hRQ
      hHdef hΔlower hmupper hΛupper lam lamTilde Bshift).2.1
  have hTnonneg : 0 ≤ T := by dsimp [T]; positivity
  have hTupper : T ≤ x ^ (δ + 100 * ε) * Hscale ^ 2 * N /
      ((gV : ℝ) * Δ₁) := by
    change max ((s₂ : ℝ)⁻¹) Hscale⁻¹ * _ ≤ _
    exact mul_le_of_le_one_left (by positivity)
      (max_le (inv_le_one_of_one_le₀ hs₂one) (inv_le_one_of_one_le₀ hHscale))
  have hCΔcap : CΔhi ≤ x ^ (55 * ε) :=
    (Real.rpow_inv_le_iff_of_pos (by positivity) hx0.le (by positivity)).mp hxcap
  have hdenCap : CΔhi ≤ x ^ (55 * ε) * Hscale ^ 2 :=
    hCΔcap.trans (le_mul_of_one_le_right (hpow _).le (one_le_pow₀ hHscale))
  have hΔN : Δ₁ ≤ N := hΔupper.trans <|
    (div_le_iff₀ (by positivity)).mpr (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hdenCap hN.le)
  have hΔstarN : Δstar ≤ N := (min_le_right _ _).trans hΔN
  let P : ℝ := x ^ (δ + 55 * ε) * Hscale ^ 2
  have hP : 0 < P := by dsimp [P]; positivity
  have hDeltaLower : cDelta * N / P ≤ Δ₁ := by
    calc
      cDelta * N / P = N / (CΔlo * P) := by dsimp [cDelta]; ring
      _ ≤ Δ₁ := (div_le_iff₀ (by positivity)).mpr (by
        simpa only [P, mul_assoc, mul_comm, mul_left_comm] using hΔlower)
  have hΛsimple : |Λ| ≤ CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2 :=
    hΛupper.trans (div_le_self (by positivity)
      (one_le_mul_of_one_le_of_one_le hwone hgone))
  have hΛscale : |Λ| * x ^ (5 * ε) ≤ CΛ * P := by
    calc
      |Λ| * x ^ (5 * ε) ≤
          (CΛ * x ^ (δ + 5 * ε) * Hscale ^ 2) * x ^ (5 * ε) := by gcongr
      _ = CΛ * (x ^ (δ + 10 * ε) * Hscale ^ 2) := by
        rw [show δ + 10 * ε = (δ + 5 * ε) + 5 * ε by ring,
          Real.rpow_add hx0 (δ + 5 * ε) (5 * ε)]
        ring
      _ ≤ CΛ * P := by
        dsimp [P]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (sq_nonneg Hscale))
          (by positivity)
  have hStarLower : cStar * N / P ≤ Δstar := by
    apply le_min
    · calc
        cStar * N / P ≤ (1 / CΛ) * N / P := by
          gcongr
          exact min_le_right _ _
        _ = N / (CΛ * P) := by ring
        _ ≤ N / (|Λ| * x ^ (5 * ε)) :=
          div_le_div_of_nonneg_left hN.le (by positivity) hΛscale
    · calc
        cStar * N / P ≤ cDelta * N / P := by
          gcongr
          exact min_le_left _ _
        _ ≤ Δ₁ := hDeltaLower
  let U : ℝ := Cm * x ^ δ * R₀ * Q ^ 2 * Hscale / ((gV : ℝ) * Δ₁)
  let L : ℝ := cₘ * (R₀ * Q ^ 2 * Hscale) / ((gV : ℝ) * κ * Δ₁)
  let m' : ℝ := min ((q₀:ℝ)^2 * m) U
  have hm'm : (m:ℝ) ≤ m' := le_min
     (le_mul_of_one_le_left hmreal.le (one_le_pow₀ hqone)) hmupper
  have hm'q : m' ≤ (q₀:ℝ)^2 * m := min_le_left _ _
  have hm' : 0 < m' := hmreal.trans_le hm'm
  have hL : L ≤ m' := by
    apply le_min hmlower
    dsimp only [U,L]
    rw [show (gV:ℝ) * κ * Δ₁ = (gV:ℝ) * Δ₁ * κ by ring, ← div_div]
    apply le_trans (div_le_self (by positivity) hκ)
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← mul_assoc, ← mul_assoc]
    gcongr
    exact hcₘone.trans (one_le_mul_of_one_le_of_one_le hCm (Real.one_le_rpow hx1 hδ.le))
  obtain ⟨_, hmresourceLower, hmresourceUpper⟩ :=
    source_terminal_modulus_resource_transport δ ε cₘ Cm CΔhi
      hδ hε hcₘ (by positivity) (by positivity)
      x M N R₀ Q Hscale κ 1 (gV : ℝ) Δ₁ m'
      hx1 hM hN hR₀ hQ hHscale hκ le_rfl hgone hΔ₁ hm'
      (by simpa only [one_mul] using hHdef) hΔupper (by simpa only [one_mul] using hL)
      (by simpa only [one_mul] using (show m' ≤ U from min_le_right _ _))

  let W : ℝ := max (x ^ (δ + 10 * ε) * Hscale ^ 5) (Hscale ^ 6)
  let ratioA : ℝ := κ ^ 2 * x ^ (δ + 131 * ε) * W /
    ((gV : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) * (m : ℝ))
  let ratioB : ℝ := κ ^ 2 * x ^ (δ + 131 * ε) * W /
    ((gV : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) * Δstar)
  let ratioC : ℝ := κ ^ 2 * x ^ (δ + 131 * ε) * (m : ℝ) * W /
    ((gV : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) * N * Δstar)
  obtain ⟨_, hratioA, hratioB, hratioC⟩ :=
    hresources x γ M N Hscale κ 1 (gV : ℝ) (g₀ : ℝ) Δ₁ Δstar m'
      hx1 hM hN hHscale hκ le_rfl hgone hg₀one hΔ₁ hΔstar hm' hNγ
      hMNlo hMNhi (by simpa only [mul_one] using hκbound)
      (by simpa only [div_one] using hHbound) hDeltaLower hStarLower hmresourceLower hmresourceUpper
  simp only [one_pow, mul_one] at hratioA hratioB hratioC

  obtain ⟨hpowerA, hpowerB, hpowerC⟩ :=
    source_terminal_three_power_bounds x sieveOmega δ ε γ hx1 hω hδ hε hγlo hγhi
  have hnegative : x ^ (-δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr hδ.le)
  have hratioA' : ratioA ≤ CA := by
    apply le_trans _ (hratioA.trans (mul_le_of_le_one_right hCA.le (hpowerA.trans hnegative)))
    dsimp only [ratioA,W]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [show (gV:ℝ) * (q₀:ℝ)^2 * (g₀:ℝ) * m = (gV:ℝ) * (g₀:ℝ) * ((q₀:ℝ)^2 * m) by ring]
    gcongr
  have hratioB' : ratioB ≤ CB := by
    apply le_trans _ (hratioB.trans (mul_le_of_le_one_right hCB.le hpowerB))
    dsimp only [ratioB,W]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    exact le_mul_of_one_le_right hgreal.le (one_le_pow₀ hqone)
  have hratioC' : ratioC ≤ CC := by
    apply le_trans _ (hratioC.trans (mul_le_of_le_one_right hCC.le hpowerC))
    dsimp only [ratioC,W]
    gcongr
    exact le_mul_of_one_le_right hgreal.le (one_le_pow₀ hqone)

  let target : ℝ := (s₂ : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) ^ 2 * N ^ 2 /
    (κ ^ 2 * x ^ (27 * ε) * Rtarget)
  have hRtarget : 0 < Rtarget := lt_max_of_lt_right (by positivity)
  have htarget : 0 < target := by dsimp [target]; positivity
  let R : ℝ := (x ^ (4 * ε) * (s₂ : ℝ) * T / (q₀ : ℝ)) * (Δ₁ / Δstar) *
    (N / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ)) *
    (Δstar / Real.sqrt (m : ℝ) + Real.sqrt (m : ℝ))
  have hgeometry := source_terminal_sigma5_ratio_comparison
    x δ ε N Hscale κ (q₀ : ℝ) (gV : ℝ) (g₀ : ℝ) (s₂ : ℝ) Δ₁ Δstar (m : ℝ) T
    hx0 hN hHpos hκpos hqreal hgreal hg₀real hs₂real hΔ₁ hΔstar hmreal
    hTnonneg hΔstarN hTupper
  change ((q₀ : ℝ) * (g₀ : ℝ)) * R ≤ target * (ratioA + 2 * ratioB + ratioC)
    at hgeometry
  have hmainGeometry : ((q₀ : ℝ) * (g₀ : ℝ)) * R ≤ target * (CA + 2 * CB + CC) :=
    hgeometry.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hratioA', hratioB', hratioC']) htarget.le)
  have hHsimple : Hscale ≤ CH * x ^ (4 * sieveOmega + δ + 7 * ε) :=
    hHbound
  have hRsimple : Rtarget ≤ x ^ (δ + 10 * ε) * Hscale ^ 4 := by
    apply max_le
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hHscale (by norm_num : 3 ≤ 4)) (hpow _).le
    · exact le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow hx1 (by positivity))
  have hRcap : Rtarget ≤ CH ^ 4 * x ^ (B0 - 27 * ε) := by
    calc
      Rtarget ≤ x ^ (δ + 10 * ε) * Hscale ^ 4 := hRsimple
      _ ≤ x ^ (δ + 10 * ε) * (CH * x ^ (4 * sieveOmega + δ + 7 * ε)) ^ 4 := by gcongr
      _ = CH ^ 4 * x ^ (B0 - 27 * ε) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        rw [show B0 - 27 * ε = (δ + 10 * ε) + (4 * sieveOmega + δ + 7 * ε) * 4 by
          dsimp [B0]; ring,
          Real.rpow_add hx0 (δ + 10 * ε) ((4 * sieveOmega + δ + 7 * ε) * 4)]
        ring_nf
  have hκ2 : κ ^ 2 ≤ Cκ ^ 2 * (q₀ : ℝ) ^ 2 := by
    exact (pow_le_pow_left₀ hκpos.le hκbound 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hqone))
  have herror : x ^ (-B0) ≤ Cκ ^ 2 * CH ^ 4 * target := by
    dsimp only [target]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      x ^ (-B0) * (κ ^ 2 * x ^ (27 * ε) * Rtarget) ≤
          x ^ (-B0) * ((Cκ ^ 2 * (q₀ : ℝ) ^ 2) * x ^ (27 * ε) *
            (CH ^ 4 * x ^ (B0 - 27 * ε))) := by gcongr
      _ = Cκ ^ 2 * CH ^ 4 * (q₀ : ℝ) ^ 2 := by
        rw [Real.rpow_sub hx0, Real.rpow_neg hx0.le]
        field_simp (disch := positivity)
      _ = Cκ ^ 2 * CH ^ 4 * (1 * (q₀ : ℝ) ^ 2 * 1 * 1) := by ring
      _ ≤ Cκ ^ 2 * CH ^ 4 * ((s₂ : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) ^ 2 * N ^ 2) := by
        gcongr
        · exact one_le_pow₀ hg₀one
        · exact one_le_pow₀ hNone
  have hfiveResult := hfive x hx5 m q₀ c₁ c₂ w₁ w₂ z₁ gV hm hq₀ hc₁ hc₂ hgV
    hw₁ hw₁sq hz₁ hwz hzm M N R₀ Q Hscale Δ₁ Λ γ
    hM hR₀ hQ hHscale hΔ₁ hΛ hNγ hγfirst hγone hMNlo hMNhi hNR hRQ
    hHdef hΔlower hΔupper hmupper hwupper hΛupper
    lam lamTilde l ℓ aPhase Bshift d₀ hd₀ hlam hlamTilde hw₂ hw₂Tilde
    hprimitive hA E hE φ ψ hφ hψ hsφ hsψ hbφ hbψ
  change S₅ = (∑' d : ℕ, ∑' n : ℤ, ∑' nt : ℤ, term₅ d n nt) ∧
    ‖S₅‖ ≤ C5 * ((q₀ * g₀ : ℕ) : ℝ) * R + x ^ (-B0) at hfiveResult
  refine ⟨hfiveResult.1, ?_⟩
  change ‖S₅‖ ≤ Csum * target
  calc
    ‖S₅‖ ≤ C5 * (((q₀ : ℝ) * (g₀ : ℝ)) * R) + x ^ (-B0) := by
      simpa only [Nat.cast_mul, mul_assoc] using hfiveResult.2
    _ ≤ C5 * (target * (CA + 2 * CB + CC)) + Cκ ^ 2 * CH ^ 4 * target :=
      (add_le_add) (mul_le_mul_of_nonneg_left hmainGeometry hC5.le) herror
    _ = Csum * target := by dsimp [Csum]; ring

end

end PrimeGap186

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
section

open Classical in
theorem stad_dict_scales
    (ω δ ε C cN TN cD TD : ℝ)
    (hω : 0 < ω) (hδ : 0 < δ) (hε : 0 < ε) (hC : 1 ≤ C)
    (hcN : 0 < cN) (hNT : cN ≤ TN) (hcD : 0 < cD) (hDT : cD ≤ TD) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (m r₁ q₀ u₁ v₁ v₂ q₂ : ℕ) [NeZero m] [NeZero q₀],
      m = r₁ * q₀ * u₁ * Nat.lcm v₁ v₂ * q₂ →
      ∀ (M N R₀ Q H Δ d₀ γ : ℝ),
      0 < M → 0 < N → 0 < R₀ → 0 < Q → 0 < Δ →
      x / C ≤ M * N → N = x ^ γ →
      1 / 4 + 12 * ω + 4 * δ + 100 * ε ≤ γ →
      N ≤ C * x ^ (δ + 4 * ε) * R₀ →
      R₀ * Q ≤ C * x ^ (1 / 2 + 2 * ω + ε) →
      H = x ^ ε * R₀ * Q ^ 2 / M →
      N ≤ C * x ^ (δ + 50 * ε) * H ^ 2 * Δ →
      Δ / C ≤ d₀ →
      let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
      let dInt : ℤ := ⌊d₀⌋
      let shift : ℝ := ((dInt : ℝ) - d₀) / Δ₁
      1 ≤ Δ₁ ∧
        (1 / (2 * C)) * x ^ (5 * ε) * Δ₁ ≤ (dInt : ℝ) ∧
        -1 ≤ shift ∧ shift ≤ 0  := by
  let X₀ : ℝ := max (Real.exp 1) (max (C ^ 36) ((2 * C) ^ ((5 * ε)⁻¹)))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro x hx m r₁ q₀ u₁ v₁ v₂ q₂ _ _ hm M N R₀ Q H Δ d₀ γ
    hM hN hR₀ hQ hΔ hMNlo hNdef hγ hNR hRQ hHdef hΔscale hd₀
  let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
  let dInt : ℤ := ⌊d₀⌋
  let shift : ℝ := ((dInt : ℝ) - d₀) / Δ₁
  change 1 ≤ Δ₁ ∧
    (1 / (2 * C)) * x ^ (5 * ε) * Δ₁ ≤ (dInt : ℝ) ∧
    -1 ≤ shift ∧ shift ≤ 0
  have hxexp : Real.exp 1 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hxexp
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hpow (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hqnat : 0 < q₀ := Nat.pos_of_ne_zero (NeZero.ne q₀)
  have hqpos : 0 < (q₀ : ℝ) := by exact_mod_cast hqnat
  have hqone : (1 : ℝ) ≤ q₀ := by exact_mod_cast hqnat
  have hHpos : 0 < H := by rw [hHdef]; positivity
  have hΔ₁pos : 0 < Δ₁ := mul_pos (hpow _) hΔ
  have hC36 : C ^ 36 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hlarge : 2 * C ≤ x ^ (5 * ε) := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) hx0.le (by positivity)).mp
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hC9 : C ^ 9 ≤ x ^ (1 / 4 : ℝ) := by
    have hfour : (C ^ 9) ^ (4 : ℝ) ≤ x := by
      simpa only [Real.rpow_ofNat, ← pow_mul] using hC36
    have h := (Real.le_rpow_inv_iff_of_pos (pow_nonneg hCpos.le 9)
      hx0.le (by norm_num : (0 : ℝ) < 4)).mpr hfour
    simpa only [one_div] using h
  let E : ℝ := 4 * ω + δ + 7 * ε
  let Dexp : ℝ := 8 * ω + 3 * δ + 69 * ε
  have hHproduct : H * M = x ^ ε * R₀ * Q ^ 2 :=
    (eq_div_iff (hM.ne')).mp hHdef
  have hRQsq : (R₀ * Q) ^ 2 ≤
      (C * x ^ ((1 / 2 : ℝ) + 2 * ω + ε)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hR₀.le hQ.le) hRQ 2
  have hHX : H * x ≤ C ^ 4 * x ^ E * x := by
    calc
      H * x ≤ H * (C * (M * N)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀' hCpos).mp hMNlo) (by positivity)
      _ = C * x ^ ε * (R₀ * Q ^ 2) * N := by
        calc
          _ = C * (H * M) * N := by ring
          _ = _ := by rw [hHproduct]; ring
      _ ≤ C * x ^ ε * (R₀ * Q ^ 2) *
          (C * x ^ (δ + 4 * ε) * R₀) :=
        mul_le_mul_of_nonneg_left hNR (by positivity)
      _ = C ^ 2 * x ^ ε * x ^ (δ + 4 * ε) * (R₀ * Q) ^ 2 := by ring
      _ ≤ C ^ 2 * x ^ ε * x ^ (δ + 4 * ε) *
          (C * x ^ ((1 / 2 : ℝ) + 2 * ω + ε)) ^ 2 :=
        mul_le_mul_of_nonneg_left hRQsq (by positivity)
      _ = C ^ 4 * (x ^ ε * x ^ (δ + 4 * ε) *
          x ^ (((1 / 2 : ℝ) + 2 * ω + ε) * 2)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        ring_nf
      _ = C ^ 4 * x ^ (ε + (δ + 4 * ε) +
          ((1 / 2 : ℝ) + 2 * ω + ε) * 2) := by
        rw [← Real.rpow_add hx0 ε (δ + 4 * ε),
          ← Real.rpow_add hx0 (ε + (δ + 4 * ε))
            (((1 / 2 : ℝ) + 2 * ω + ε) * 2)]
      _ = C ^ 4 * x ^ (E + 1) := by
        congr 2
        dsimp only [E]
        ring
      _ = C ^ 4 * x ^ E * x := by
        rw [Real.rpow_add_one hx0.ne' E, mul_assoc]
  have hHbound : H ≤ C ^ 4 * x ^ E := by

    exact (mul_le_mul_iff_left₀ hx0).mp hHX
  have hHsimple : H ≤ C ^ 4 * x ^ E :=
    hHbound
  have hΔeq : Δ = x ^ (5 * ε) * Δ₁ := by
    dsimp only [Δ₁]
    rw [← mul_assoc, ← Real.rpow_add hx0,
      show 5 * ε + -5 * ε = 0 by ring, Real.rpow_zero, one_mul]
  have hHsq : H ^ 2 ≤ (C ^ 4 * x ^ E) ^ 2 :=
    pow_le_pow_left₀ hHpos.le hHsimple 2
  have hNupper : N ≤ C ^ 9 * x ^ Dexp * Δ₁ := by
    calc
      N ≤ C * x ^ (δ + 50 * ε) * H ^ 2 * Δ := hΔscale
      _ ≤ C * x ^ (δ + 50 * ε) * (C ^ 4 * x ^ E) ^ 2 * Δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHsq (by positivity)) hΔ.le
      _ = C ^ 9 * (x ^ (δ + 50 * ε) * x ^ (E * 2) * x ^ (5 * ε)) * Δ₁ := by
        rw [hΔeq, mul_pow, ← Real.rpow_mul_natCast hx0.le]
        ring_nf
      _ = C ^ 9 * x ^ Dexp * Δ₁ := by
        rw [← Real.rpow_add hx0 (δ + 50 * ε) (E * 2),
          ← Real.rpow_add hx0 (δ + 50 * ε + E * 2) (5 * ε),
          show δ + 50 * ε + E * 2 + 5 * ε = Dexp by
            dsimp only [E, Dexp]
            ring]
  have hscaleN : C ^ 9 * x ^ Dexp ≤ N := by
    calc
      C ^ 9 * x ^ Dexp ≤ x ^ (1 / 4 : ℝ) * x ^ Dexp :=
        mul_le_mul_of_nonneg_right hC9 (hpow _).le
      _ = x ^ ((1 / 4 : ℝ) + Dexp) := (Real.rpow_add hx0 _ _).symm
      _ ≤ x ^ γ := Real.rpow_le_rpow_of_exponent_le hx1 (by
        dsimp only [Dexp]
        linarith only [hγ, hω, hδ, hε])
      _ = N := hNdef.symm
  have hΔ₁one : 1 ≤ Δ₁ := by
    apply (mul_le_mul_iff_right₀ (show 0 < C ^ 9 * x ^ Dexp by positivity)).mp
    simpa only [mul_one] using hscaleN.trans hNupper
  have hΔlarge : 2 * C ≤ Δ := by
    calc
      2 * C ≤ x ^ (5 * ε) := hlarge
      _ ≤ x ^ (5 * ε) * Δ₁ :=
        le_mul_of_one_le_right (hpow _).le hΔ₁one
      _ = Δ := hΔeq.symm
  have hd₀two : 2 ≤ d₀ := by
    have h := hΔlarge.trans ((div_le_iff₀ hCpos).mp hd₀)
    exact (mul_le_mul_iff_left₀ hCpos).mp h
  have hfloorlow : d₀ - 1 < (dInt : ℝ) := Int.sub_one_lt_floor d₀
  have hfloorhigh : (dInt : ℝ) ≤ d₀ := Int.floor_le d₀
  have hfloorhalf : d₀ / 2 ≤ (dInt : ℝ) := by
    linarith only [hfloorlow, hd₀two]
  have hdIntlower :
      (1 / (2 * C)) * x ^ (5 * ε) * Δ₁ ≤ (dInt : ℝ) := by
    calc
      (1 / (2 * C)) * x ^ (5 * ε) * Δ₁ =
          (x ^ (5 * ε) * Δ₁) / C / 2 := by ring
      _ = (Δ / C) / 2 := by rw [← hΔeq]
      _ ≤ d₀ / 2 := div_le_div_of_nonneg_right hd₀ (by norm_num)
      _ ≤ (dInt : ℝ) := hfloorhalf
  have hshiftlo : -1 ≤ shift := by
    apply (le_div_iff₀ hΔ₁pos).mpr
    linarith only [hfloorlow, hΔ₁one]
  have hshifthi : shift ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfloorhigh) hΔ₁pos.le
  exact ⟨hΔ₁one, hdIntlower, hshiftlo, hshifthi⟩
private theorem derivs {cN TN cD TD shift : ℝ} (ψD ψN : ℝ → ℝ) (j : ℕ)
    (hψN : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψN)
    (hψD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψD)
    (hsuppD : Function.support ψD ⊆ Set.Icc cD TD)
    (hsuppN : Function.support ψN ⊆ Set.Icc cN TN)
    (hshiftlo : -1 ≤ shift) (hshifthi : shift ≤ 0) :
    let χ := fun u : ℝ => ψD u * u^j
    let φ := fun u : ℝ => (χ (u + shift) : ℂ)
    let ψ := fun u : ℝ => (ψN u : ℂ)
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
    Function.support χ ⊆ Set.Icc cD TD ∧ Function.support φ ⊆ Set.Icc cD (TD + 1) ∧
    Function.support ψ ⊆ Set.Icc cN TN ∧
    ∀ (r : ℕ) (u : ℝ), iteratedDeriv r φ u = ((iteratedDeriv r χ (u + shift) : ℝ) : ℂ) ∧
      iteratedDeriv r ψ u = ((iteratedDeriv r ψN u : ℝ) : ℂ) := by
  intro χ φ ψ
  have hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hψD.mul (contDiff_id.pow j)
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ => (χ (u + shift) : ℂ))
    exact Complex.ofRealCLM.contDiff.comp (hχ.comp
      (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u : ℝ => u + shift) from contDiff_id.add contDiff_const))
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := Complex.ofRealCLM.contDiff.comp hψN
  have hχsupport : Function.support χ ⊆ Set.Icc cD TD :=
    (Function.support_mul_subset_left ψD (fun u => u ^ j)).trans hsuppD
  have hφsupport : Function.support φ ⊆ Set.Icc cD (TD + 1) := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := hχsupport (Complex.ofReal_ne_zero.mp hu)
    constructor <;> linarith only [hlo, hhi, hshiftlo, hshifthi]
  have hψsupport : Function.support ψ ⊆ Set.Icc cN TN :=
    (Function.support_comp_subset Complex.ofReal_zero ψN).trans hsuppN
  have hcastDeriv (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (r : ℕ) (u : ℝ) :
      iteratedDeriv r (fun v => (f v : ℂ)) u = ((iteratedDeriv r f u : ℝ) : ℂ) := by
    simpa only [Complex.real_smul, mul_one] using
      iteratedDeriv_smul_const ((contDiff_infty.mp hf r).contDiffAt) (1 : ℂ)
  have hderiv (r : ℕ) (u : ℝ) :
      iteratedDeriv r φ u = ((iteratedDeriv r χ (u + shift) : ℝ) : ℂ) ∧
      iteratedDeriv r ψ u = ((iteratedDeriv r ψN u : ℝ) : ℂ) := by
    constructor
    · change iteratedDeriv r (fun v : ℝ => (χ (v + shift) : ℂ)) u = _
      rw [iteratedDeriv_comp_add_const r (fun v : ℝ => (χ v : ℂ)) shift]
      exact hcastDeriv χ hχ r (u + shift)
    · exact hcastDeriv ψN hψN r u
  exact ⟨hφ,hψ,hχsupport,hφsupport,hψsupport,hderiv⟩

open Classical in
private theorem rotateK (a b c d e f : ℂ) : f * (a*b*c*d*e) = a*b*e*f*c*d := by ring

open Classical in
private theorem pairSumK5 (m : ℕ) [NeZero m] (w₁ c₁ c₂ s z₁ : ℕ) (l lam lamTilde An Bn : ℤ)
    (Tcut N : ℝ) (I : Finset ℤ) (D : Finset ℕ) (Cn : ℕ → ℤ → ℂ)
    (Co : ℤ → ℕ → ℂ) (ψ φ : ℝ → ℂ) (τ : ℕ → ℝ) (WD : ℤ → ℂ)
    (hWD : ∀ d : ℕ, WD ((z₁ * d : ℕ) : ℤ) = φ (τ d))
    (hCo : ∀ d : ℕ, ∀ n : ℤ, Co n (z₁ * d) = Cn d n) :
  let P := I ×ˢ I
  let Jn : ℕ → ℤ → ℤ → ℤ := fun d n nt =>
          (lam * (nt + Bn * (d : ℤ)) - lamTilde * (n + Bn * (d : ℤ))) / (d : ℤ)
  let U₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
          if Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1 ∧
              Int.gcd (n * nt) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
              Int.gcd ((n + l * (d : ℤ)) * (nt + l * (d : ℤ))) (c₂ : ℤ) = 1 ∧
              (Int.gcd (Jn d n nt) (m : ℤ) : ℝ) ≤ Tcut then
            Cn d n * Cn d nt *
              reciprocalUnitPhase m ((An : ZMod m) * (Jn d n nt : ZMod m))
                (((n + Bn * (d : ℤ) : ℤ) : ZMod m) *
                  ((nt + Bn * (d : ℤ) : ℤ) : ZMod m))
          else 0
  let term₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
          if Int.ModEq ((s * d : ℕ) : ℤ) (lam * nt) (lamTilde * n) then
            U₅ d n nt * φ (τ d) * ψ ((n : ℝ) / N) * ψ ((nt : ℝ) / N)
          else 0
  let S₅ : ℂ := ∑ d ∈ D, ∑ n ∈ I, ∑ nt ∈ I, term₅ d n nt
  let Pn : ℕ → ℤ × ℤ → Prop := fun d p =>
    Int.ModEq ((s * d : ℕ) : ℤ) (lam * p.2) (lamTilde * p.1) ∧
      Int.gcd (p.1 * p.2) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
      Int.gcd ((p.1 + l * (d : ℤ)) * (p.2 + l * (d : ℤ))) (c₂ : ℤ) = 1 ∧
      (Int.gcd (Jn d p.1 p.2) (m : ℤ) : ℝ) ≤ Tcut
  let Wn : ℕ → ℤ × ℤ → ℂ := fun d p =>
    Co p.1 (z₁ * d) * Co p.2 (z₁ * d) * ψ ((p.1 : ℝ) / N) * ψ ((p.2 : ℝ) / N) *
      reciprocalUnitPhase m ((An : ZMod m) * (Jn d p.1 p.2 : ZMod m))
        (((p.1 + Bn * (d : ℤ) : ℤ) : ZMod m) *
          ((p.2 + Bn * (d : ℤ) : ℤ) : ZMod m))
  let K5 : ℂ :=
    ∑ d ∈ D.filter (fun d : ℕ => Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1),
      WD ((z₁ * d : ℕ) : ℤ) * ∑ p ∈ P.filter (Pn d), Wn d p
  K5 = S₅ := by
    intro P Jn U₅ term₅ S₅ Pn Wn K5
    dsimp only [K5, S₅]
    rw [Finset.sum_filter (s := D)
      (fun d : ℕ => Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1)
      (fun d : ℕ => WD ((z₁ * d : ℕ) : ℤ) * ∑ p ∈ P.filter (Pn d), Wn d p)]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hdg : Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1
    · rw [ite_eq_left hdg, hWD, Finset.sum_filter (s := P) (Pn d) (Wn d)]
      dsimp only [P]
      rw [Finset.sum_product, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro nt hnt
      simp only [Pn, Wn, term₅, U₅, hCo, hdg, ite_true, ite_and,
        mul_ite, ite_mul, mul_zero, zero_mul]
      rw [rotateK]

    · simp only [term₅, U₅, hdg, false_and, ite_false,
        zero_mul, ite_self, Finset.sum_const_zero]
theorem stad_sourceSigmaFour_terminal_dictionary
    (ω δ ε C cN TN cD TD : ℝ)
    (hω : 0 < ω) (hδ : 0 < δ) (hε : 0 < ε) (hC : 1 ≤ C)
    (hcN : 0 < cN) (hNT : cN ≤ TN) (hcD : 0 < cD) (hDT : cD ≤ TD) :
    ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (m r₁ q₀ u₁ v₁ v₂ q₂ : ℕ) [NeZero m] [NeZero q₀],
      m = r₁ * q₀ * u₁ * Nat.lcm v₁ v₂ * q₂ →
      ∀ (M N R₀ Q H Δ d₀ γ : ℝ),
      0 < M → 0 < N → 0 < R₀ → 0 < Q → 0 < Δ →
      x / C ≤ M * N → N = x ^ γ →
      1 / 4 + 12 * ω + 4 * δ + 100 * ε ≤ γ →
      N ≤ C * x ^ (δ + 4 * ε) * R₀ →
      R₀ * Q ≤ C * x ^ (1 / 2 + 2 * ω + ε) →
      H = x ^ ε * R₀ * Q ^ 2 / M →
      N ≤ C * x ^ (δ + 50 * ε) * H ^ 2 * Δ →
      Δ / C ≤ d₀ →
      let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
      let dInt : ℤ := ⌊d₀⌋
      let shift : ℝ := ((dInt : ℝ) - d₀) / Δ₁
      1 ≤ Δ₁ ∧
        (1 / (2 * C)) * x ^ (5 * ε) * Δ₁ ≤ (dInt : ℝ) ∧
        -1 ≤ shift ∧ shift ≤ 0 ∧
        ∀ (w₀ w₁ w₂ : ℕ), 0 < w₁ → w₀ ∣ w₁ → Nat.Coprime w₁ m →
        ∀ (y y' : ℤ) (Y : ℝ),
        (w₁ : ℤ) ∣ y → (w₁ : ℤ) ∣ y' →
        (1 ≤ (y : ℝ) / Y ∧ (y : ℝ) / Y < 2) →
        (1 ≤ (y' : ℝ) / Y ∧ (y' : ℝ) / Y < 2) →
        w₂ = (∏ p ∈ m.primeFactors, p ^ (y.natAbs.factorization p)) →
        w₂ = (∏ p ∈ m.primeFactors, p ^ (y'.natAbs.factorization p)) →
        ∀ (Ao Bo ℓ : ℤ) (Tcut : ℝ),
        ∀ (E : ZMod q₀ → Finset (ZMod q₀)),
        (∀ r, (E r).card ≤ Int.gcd (q₀ : ℤ) ℓ) →
        ∀ (ψN ψD : ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψN → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψD →
        Function.support ψN ⊆ Set.Icc cN TN →
        Function.support ψD ⊆ Set.Icc cD TD →
        ∀ j : ℕ,
        let z₁ : ℕ := w₀ * w₁
        let s : ℕ := z₁ / w₁
        let lam : ℤ := y / (w₁ : ℤ)
        let lamTilde : ℤ := y' / (w₁ : ℤ)
        let Λ : ℝ := Y / (w₁ : ℝ)
        let c₁ : ℕ := r₁ * q₀ * u₁ * Nat.lcm v₁ v₂
        let c₂ : ℕ := q₀ * q₂
        let l : ℤ := ℓ * (z₁ : ℤ) * (r₁ : ℤ)
        let An : ℤ := (((Ao : ZMod m) * (w₁ : ZMod m) * (z₁ : ZMod m)⁻¹).val : ℤ)
        let Bn : ℤ := (((Bo : ZMod m) * (z₁ : ZMod m)).val : ℤ)
        let En : ZMod q₀ → Finset (ZMod q₀) := fun r => E ((z₁ : ZMod q₀) * r)
        let χ : ℝ → ℝ := fun u => ψD u * u ^ j
        let φ : ℝ → ℂ := fun u => (χ (u + shift) : ℂ)
        let ψ : ℝ → ℂ := fun u => (ψN u : ℂ)
        let τ : ℕ → ℝ := fun d => ((z₁ : ℝ) * (d : ℝ) - (dInt : ℝ)) / Δ₁
        let Dold : Finset ℕ := (Finset.Icc 1 ⌊d₀ + TD * Δ₁⌋₊).filter
          fun d => χ (((d : ℝ) - d₀) / Δ₁) ≠ 0
        let D : Finset ℕ :=
          (Finset.Icc 1 ⌊((dInt : ℝ) + (TD + 1) * Δ₁) / (z₁ : ℝ)⌋₊).filter
            fun d => φ (τ d) ≠ 0
        let I : Finset ℤ := (Finset.Icc ⌈cN * N⌉ ⌊TN * N⌋).filter
          fun n => ψ ((n : ℝ) / N) ≠ 0
        let Cn : ℕ → ℤ → ℂ := fun d n =>
          if (n : ZMod q₀) ∈ En (d : ZMod q₀) then 1 else 0
        let Jn : ℕ → ℤ → ℤ → ℤ := fun d n nt =>
          (lam * (nt + Bn * (d : ℤ)) - lamTilde * (n + Bn * (d : ℤ))) / (d : ℤ)
        let U₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
          if Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1 ∧
              Int.gcd (n * nt) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
              Int.gcd ((n + l * (d : ℤ)) * (nt + l * (d : ℤ))) (c₂ : ℤ) = 1 ∧
              (Int.gcd (Jn d n nt) (m : ℤ) : ℝ) ≤ Tcut then
            Cn d n * Cn d nt *
              reciprocalUnitPhase m ((An : ZMod m) * (Jn d n nt : ZMod m))
                (((n + Bn * (d : ℤ) : ℤ) : ZMod m) *
                  ((nt + Bn * (d : ℤ) : ℤ) : ZMod m))
          else 0
        let term₅ : ℕ → ℤ → ℤ → ℂ := fun d n nt =>
          if Int.ModEq ((s * d : ℕ) : ℤ) (lam * nt) (lamTilde * n) then
            U₅ d n nt * φ (τ d) * ψ ((n : ℝ) / N) * ψ ((nt : ℝ) / N)
          else 0
        let S₅ : ℂ := ∑ d ∈ D, ∑ n ∈ I, ∑ nt ∈ I, term₅ d n nt
        let F₄ : ℕ → ℂ := sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
          Ao Bo ℓ E ψN ψD N Δ₁ d₀ j y y' (Tcut : WithTop ℝ)
        0 < z₁ ∧ w₁ ∣ z₁ ∧ s = w₀ ∧ Nat.Coprime z₁ m ∧
          q₀ ∣ m ∧ c₁ ∣ m ∧ c₂ ∣ m ∧
          y = (w₁ : ℤ) * lam ∧ y' = (w₁ : ℤ) * lamTilde ∧
          lam ≠ 0 ∧ lamTilde ≠ 0 ∧ Λ ≠ 0 ∧
          (1 ≤ (lam : ℝ) / Λ ∧ (lam : ℝ) / Λ < 2) ∧
          (1 ≤ (lamTilde : ℝ) / Λ ∧ (lamTilde : ℝ) / Λ < 2) ∧
          w₂ = (∏ p ∈ m.primeFactors, p ^ (lam.natAbs.factorization p)) ∧
          w₂ = (∏ p ∈ m.primeFactors, p ^ (lamTilde.natAbs.factorization p)) ∧
          0 ≤ An ∧ An < (m : ℤ) ∧ 0 ≤ Bn ∧ Bn < (m : ℤ) ∧
          (An : ZMod m) = (Ao : ZMod m) * (w₁ : ZMod m) * (z₁ : ZMod m)⁻¹ ∧
          (IsUnit (An : ZMod m) ↔ IsUnit (Ao : ZMod m)) ∧
          Int.ModEq (m : ℤ) Bn (Bo * (z₁ : ℤ)) ∧
          (∀ r, (En r).card ≤ Int.gcd (q₀ : ℤ) ℓ) ∧
          (∀ (d : ℕ) (n : ℤ), Cn d n =
            if (n : ZMod q₀) ∈ E ((z₁ * d : ℕ) : ZMod q₀) then 1 else 0) ∧
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧
          Function.support φ ⊆ Set.Icc cD (TD + 1) ∧
          Function.support ψ ⊆ Set.Icc cN TN ∧
          (∀ (r : ℕ) (u : ℝ),
            iteratedDeriv r φ u = ((iteratedDeriv r χ (u + shift) : ℝ) : ℂ) ∧
            iteratedDeriv r ψ u = ((iteratedDeriv r ψN u : ℝ) : ℂ)) ∧

          HasSum F₄ (if Int.gcd (s : ℤ) ((m : ℤ) * lam * lamTilde) = 1 then S₅ else 0)  := by

  obtain ⟨X₀,hX₀,hscale⟩ := stad_dict_scales ω δ ε C cN TN cD TD hω hδ hε hC hcN hNT hcD hDT
  refine ⟨X₀,hX₀,?_⟩
  intro x hx m r₁ q₀ u₁ v₁ v₂ q₂ _ _ hm M N R₀ Q H Δ d₀ γ
    hM hN hR₀ hQ hΔ hMNlo hNdef hγ hNR hRQ hHdef hΔscale hd₀
  let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
  let dInt : ℤ := ⌊d₀⌋
  let shift : ℝ := ((dInt : ℝ) - d₀) / Δ₁
  change 1 ≤ Δ₁ ∧
    (1 / (2 * C)) * x ^ (5 * ε) * Δ₁ ≤ (dInt : ℝ) ∧
    -1 ≤ shift ∧ shift ≤ 0 ∧ _
  obtain ⟨hΔ₁one,hdIntlower,hshiftlo,hshifthi⟩ := hscale x hx m r₁ q₀ u₁ v₁ v₂ q₂ hm M N R₀ Q H Δ d₀ γ
    hM hN hR₀ hQ hΔ hMNlo hNdef hγ hNR hRQ hHdef hΔscale hd₀
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le (hX₀.trans hx)
  have hΔ₁pos : 0 < Δ₁ := zero_lt_one.trans_le hΔ₁one
  refine ⟨hΔ₁one, hdIntlower, hshiftlo, hshifthi, ?_⟩
  intro w₀ w₁ w₂ hw₁ hw₀ hw₁m y y' Y hydiv hy'div hyband hy'band hw₂ hw₂'
    Ao Bo ℓ Tcut E hE ψN ψD hψN hψD hsuppN hsuppD j
    z₁ s lam lamTilde Λ c₁ c₂ l An Bn En χ φ ψ τ Dold D I Cn Jn U₅ term₅ S₅ F₄
  have hw₀pos : 0 < w₀ := Nat.pos_of_dvd_of_pos hw₀ hw₁
  have hzpos : 0 < z₁ := Nat.mul_pos hw₀pos hw₁
  have hwz : w₁ ∣ z₁ := Nat.dvd_mul_left w₁ w₀
  have hs : s = w₀ := by dsimp only [s, z₁]; exact Nat.mul_div_cancel _ hw₁
  have hzm : Nat.Coprime z₁ m :=
    Nat.coprime_mul_iff_left.mpr ⟨hw₁m.of_dvd_left hw₀, hw₁m⟩
  let : NeZero w₁ := ⟨hw₁.ne'⟩
  let : NeZero z₁ := ⟨hzpos.ne'⟩
  have hwR : (w₁ : ℝ) ≠ 0 := by exact_mod_cast hw₁.ne'
  have hzR : 0 < (z₁ : ℝ) := by exact_mod_cast hzpos
  have hqdiv : q₀ ∣ m := by
    refine ⟨r₁ * u₁ * Nat.lcm v₁ v₂ * q₂, ?_⟩
    rw [hm]
    ring
  have hc₁div : c₁ ∣ m := by
    refine ⟨q₂, ?_⟩
    exact hm
  have hc₂div : c₂ ∣ m := by
    refine ⟨r₁ * u₁ * Nat.lcm v₁ v₂, ?_⟩
    dsimp only [c₂]
    rw [hm]
    ring
  have hy : y = (w₁ : ℤ) * lam := (Int.mul_ediv_cancel' hydiv).symm
  have hy' : y' = (w₁ : ℤ) * lamTilde := (Int.mul_ediv_cancel' hy'div).symm
  obtain ⟨hyReal, hY⟩ := div_ne_zero_iff.mp (zero_lt_one.trans_le hyband.1).ne'
  have hyne : y ≠ 0 := by exact_mod_cast hyReal
  have hy'ne : y' ≠ 0 := by
    exact_mod_cast (div_ne_zero_iff.mp (zero_lt_one.trans_le hy'band.1).ne').1
  have hlam : lam ≠ 0 := by intro h; exact hyne (by simpa only [h, mul_zero] using hy)
  have hlamTilde : lamTilde ≠ 0 := by
    intro h
    exact hy'ne (by simpa only [h, mul_zero] using hy')
  have hΛ : Λ ≠ 0 := div_ne_zero hY hwR
  have hlamRatio : (lam : ℝ) / Λ = (y : ℝ) / Y := by
    rw [hy]
    dsimp only [Λ]
    push_cast
    field_simp [hY, hwR]
  have hlamTildeRatio : (lamTilde : ℝ) / Λ = (y' : ℝ) / Y := by
    rw [hy']
    dsimp only [Λ]
    push_cast
    field_simp [hY, hwR]
  have hlamBand : 1 ≤ (lam : ℝ) / Λ ∧ (lam : ℝ) / Λ < 2 :=
    hlamRatio.symm ▸ hyband
  have hlamTildeBand : 1 ≤ (lamTilde : ℝ) / Λ ∧ (lamTilde : ℝ) / Λ < 2 :=
    hlamTildeRatio.symm ▸ hy'band
  have hw₂lam : w₂ = ∏ p ∈ m.primeFactors, p ^ (lam.natAbs.factorization p) := by
    rw [hw₂, hy, Int.natAbs_mul, Int.natAbs_natCast]
    exact (primeFactors_prod_pow_factorization_dvd_and_coprime_div m lam.natAbs (NeZero.ne m)
      (Int.natAbs_ne_zero.mpr hlam)).2.2.2.2 w₁ hw₁.ne' hw₁m
  have hw₂lamTilde :
      w₂ = ∏ p ∈ m.primeFactors, p ^ (lamTilde.natAbs.factorization p) := by
    rw [hw₂', hy', Int.natAbs_mul, Int.natAbs_natCast]
    exact (primeFactors_prod_pow_factorization_dvd_and_coprime_div m lamTilde.natAbs (NeZero.ne m)
      (Int.natAbs_ne_zero.mpr hlamTilde)).2.2.2.2 w₁ hw₁.ne' hw₁m
  have hAnonneg : 0 ≤ An := Int.natCast_nonneg _
  have hAnlt : An < (m : ℤ) := by
    dsimp only [An]
    exact_mod_cast (ZMod.val_lt ((Ao : ZMod m) * (w₁ : ZMod m) * (z₁ : ZMod m)⁻¹))
  have hBnnonneg : 0 ≤ Bn := Int.natCast_nonneg _
  have hBnlt : Bn < (m : ℤ) := by
    dsimp only [Bn]
    exact_mod_cast (ZMod.val_lt ((Bo : ZMod m) * (z₁ : ZMod m)))
  have hA : (An : ZMod m) =
      (Ao : ZMod m) * (w₁ : ZMod m) * (z₁ : ZMod m)⁻¹ := by
    dsimp only [An]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hBcast : (Bn : ZMod m) = (Bo : ZMod m) * (z₁ : ZMod m) := by
    dsimp only [Bn]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hB : Int.ModEq (m : ℤ) Bn (Bo * (z₁ : ℤ)) :=
    (ZMod.intCast_eq_intCast_iff _ _ m).mp (by
      simpa only [Int.cast_mul, Int.cast_natCast] using hBcast)
  have hwunit : IsUnit (w₁ : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hw₁m
  have hzunit : IsUnit (z₁ : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hzm
  have hzinv : IsUnit (z₁ : ZMod m)⁻¹ := by
    simpa only [Int.cast_natCast] using
      ZMod.isUnit_inv (n := (z₁ : ℤ)) (by simpa only [Int.cast_natCast] using hzunit)
  have hAunit : IsUnit (An : ZMod m) ↔ IsUnit (Ao : ZMod m) := by
    rw [hA, hzinv.mul_right_iff, hwunit.mul_right_iff]
  have hEn (r : ZMod q₀) : (En r).card ≤ Int.gcd (q₀ : ℤ) ℓ := hE _
  have hCn (d : ℕ) (n : ℤ) : Cn d n =
      if (n : ZMod q₀) ∈ E ((z₁ * d : ℕ) : ZMod q₀) then 1 else 0 := by
    simp only [Cn, En, Nat.cast_mul]
  obtain ⟨hφ,hψ,hχsupport,hφsupport,hψsupport,hderiv⟩ :=
    derivs ψD ψN j hψN hψD hsuppD hsuppN hshiftlo hshifthi

  have hφeval (d : ℕ) :
      φ (τ d) = (χ ((((z₁ * d : ℕ) : ℝ) - d₀) / Δ₁) : ℂ) := by
    change (χ (((z₁ : ℝ) * (d : ℝ) - (dInt : ℝ)) / Δ₁ + shift) : ℂ) = _
    congr 2
    change ((z₁ : ℝ) * (d : ℝ) - (dInt : ℝ)) / Δ₁ +
      ((dInt : ℝ) - d₀) / Δ₁ = (((z₁ * d : ℕ) : ℝ) - d₀) / Δ₁
    push_cast
    ring
  have hd₀pos : 0 < d₀ := (div_pos hΔ hCpos).trans_le hd₀
  have hdIntpos : 0 < (dInt : ℝ) := by
    exact (show 0 < (1 / (2 * C)) * x ^ (5 * ε) * Δ₁ by positivity).trans_le hdIntlower
  have hDold (d : ℕ) : d ∈ Dold ↔ χ (((d : ℝ) - d₀) / Δ₁) ≠ 0 := by
    constructor
    · exact fun hd => (Finset.mem_filter.mp hd).2
    · intro hd
      obtain ⟨hlo, hhi⟩ := hχsupport hd
      have hlow : d₀ + cD * Δ₁ ≤ (d : ℝ) := by
        have := (le_div_iff₀ hΔ₁pos).mp hlo
        linarith only [this]
      have hupp : (d : ℝ) ≤ d₀ + TD * Δ₁ := by
        have := (div_le_iff₀ hΔ₁pos).mp hhi
        linarith only [this]
      have hpos : 0 < d := by
        exact_mod_cast (add_pos hd₀pos (mul_pos hcD hΔ₁pos)).trans_le hlow
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpos, Nat.le_floor hupp⟩, hd⟩
  have hD (d : ℕ) : d ∈ D ↔ φ (τ d) ≠ 0 := by
    constructor
    · exact fun hd => (Finset.mem_filter.mp hd).2
    · intro hd
      obtain ⟨hlo, hhi⟩ := hφsupport hd
      have hlow : (dInt : ℝ) + cD * Δ₁ ≤ (z₁ : ℝ) * (d : ℝ) := by
        have := (le_div_iff₀ hΔ₁pos).mp hlo
        linarith only [this]
      have hupp : (d : ℝ) ≤ ((dInt : ℝ) + (TD + 1) * Δ₁) / (z₁ : ℝ) := by
        apply (le_div_iff₀ hzR).mpr
        have := (div_le_iff₀ hΔ₁pos).mp hhi
        nlinarith only [this]
      have hpos : 0 < d := by
        have hprod : 0 < (z₁ : ℝ) * (d : ℝ) :=
          (add_pos hdIntpos (mul_pos hcD hΔ₁pos)).trans_le hlow
        exact_mod_cast (mul_pos_iff_of_pos_left hzR).mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hupp⟩, hd⟩
  have hI (n : ℤ) : n ∈ I ↔ ψ ((n : ℝ) / N) ≠ 0 := by
    constructor
    · exact fun hn => (Finset.mem_filter.mp hn).2
    · intro hn
      obtain ⟨hlo, hhi⟩ := hψsupport hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Int.ceil_le.mpr ((le_div_iff₀ hN).mp hlo),
          Int.le_floor.mpr ((div_le_iff₀ hN).mp hhi)⟩, hn⟩
  have hDimage : D = (Dold.filter fun d => z₁ ∣ d).image (fun d => d / z₁) := by
    ext d
    constructor
    · intro hd
      have hn : χ ((((z₁ * d : ℕ) : ℝ) - d₀) / Δ₁) ≠ 0 := by
        intro hz
        exact (hD d).mp hd (by rw [hφeval, hz, Complex.ofReal_zero])
      refine Finset.mem_image.mpr ⟨z₁ * d,
        Finset.mem_filter.mpr ⟨(hDold _).mpr hn, dvd_mul_right _ _⟩, ?_⟩
      exact Nat.mul_div_cancel_left d hzpos
    · intro hd
      obtain ⟨dOld, hdo, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hdo, hzdiv⟩ := Finset.mem_filter.mp hdo
      apply (hD _).mpr
      rw [hφeval, Nat.mul_div_cancel' hzdiv]
      exact_mod_cast (hDold _).mp hdo
  have hDn : ((Dold.filter fun d => 0 < d ∧ z₁ ∣ d).image fun d => d / z₁) = D := by
    rw [hDimage]
    congr 1
    apply Finset.filter_congr
    intro d hd
    have hp : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    simp only [hp, true_and]
  have hψzero (n : ℤ) (hn : n ∉ I) : ψN ((n : ℝ) / N) = 0 :=
    Complex.ofReal_eq_zero.mp (not_ne_iff.mp (fun h => hn ((hI n).mpr h)))

  have hFzero (d : ℕ) (hd : d ∉ Dold) : F₄ d = 0 := by
    have hzero : χ (((d : ℝ) - d₀) / Δ₁) = 0 :=
      not_ne_iff.mp (fun h => hd ((hDold d).mpr h))
    change sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
      Ao Bo ℓ E ψN ψD N Δ₁ d₀ j y y' (Tcut : WithTop ℝ) d = 0
    unfold sourceSecondaryDTerm
    change (if _ then (χ (((d : ℝ) - d₀) / Δ₁) : ℂ) * _ else 0) = 0
    simp only [hzero, Complex.ofReal_zero, zero_mul, ite_self]
  let P : Finset (ℤ × ℤ) := I ×ˢ I
  let WD : ℤ → ℂ := fun k => (χ (((k : ℝ) - d₀) / Δ₁) : ℂ)
  let Co : ℤ → ℕ → ℂ := fun n d =>
    if (n : ZMod q₀) ∈ E (d : ZMod q₀) then 1 else 0
  let Jo : ℕ → ℤ × ℤ → ℤ := fun d p =>
    (((w₁ : ℤ) * lam) * (p.2 + Bo * (d : ℤ)) -
      ((w₁ : ℤ) * lamTilde) * (p.1 + Bo * (d : ℤ))) / (d : ℤ)
  let goodO : ℕ → Prop := fun d => 0 < d ∧ z₁ ∣ d ∧
    Int.gcd ((d / w₁ : ℕ) : ℤ)
      (((m : ℤ) * ((w₁ : ℤ) * lam) * ((w₁ : ℤ) * lamTilde)) / (w₁ : ℤ) ^ 2) = 1
  let Po : ℕ → ℤ × ℤ → Prop := fun d p =>
    Int.ModEq (d : ℤ) (((w₁ : ℤ) * lam) * p.2) (((w₁ : ℤ) * lamTilde) * p.1) ∧
      Int.gcd (p.1 * p.2) ((w₁ * r₁ * q₀ * u₁ * v₁ * v₂ : ℕ) : ℤ) = 1 ∧
      Int.gcd ((p.1 + ℓ * (d : ℤ) * (r₁ : ℤ)) *
        (p.2 + ℓ * (d : ℤ) * (r₁ : ℤ))) ((q₀ * q₂ : ℕ) : ℤ) = 1 ∧
      (Int.gcd (Jo d p) (m : ℤ) : ℝ) ≤ Tcut
  let Wo : ℕ → ℤ × ℤ → ℂ := fun d p =>
    Co p.1 d * Co p.2 d * ψ ((p.1 : ℝ) / N) * ψ ((p.2 : ℝ) / N) *
      reciprocalUnitPhase m ((Ao : ZMod m) * (Jo d p : ZMod m))
        (((p.1 + Bo * (d : ℤ) : ℤ) : ZMod m) *
          ((p.2 + Bo * (d : ℤ) : ℤ) : ZMod m))
  let Pn : ℕ → ℤ × ℤ → Prop := fun d p =>
    Int.ModEq ((s * d : ℕ) : ℤ) (lam * p.2) (lamTilde * p.1) ∧
      Int.gcd (p.1 * p.2) ((w₁ * c₁ : ℕ) : ℤ) = 1 ∧
      Int.gcd ((p.1 + l * (d : ℤ)) * (p.2 + l * (d : ℤ))) (c₂ : ℤ) = 1 ∧
      (Int.gcd (Jn d p.1 p.2) (m : ℤ) : ℝ) ≤ Tcut
  let Wn : ℕ → ℤ × ℤ → ℂ := fun d p =>
    Co p.1 (z₁ * d) * Co p.2 (z₁ * d) * ψ ((p.1 : ℝ) / N) * ψ ((p.2 : ℝ) / N) *
      reciprocalUnitPhase m ((An : ZMod m) * (Jn d p.1 p.2 : ZMod m))
        (((p.1 + Bn * (d : ℤ) : ℤ) : ZMod m) *
          ((p.2 + Bn * (d : ℤ) : ℤ) : ZMod m))
  let K4 : ℂ := ∑ d ∈ Dold.filter goodO, WD (d : ℤ) * ∑ p ∈ P.filter (Po d), Wo d p
  let K5 : ℂ :=
    ∑ d ∈ D.filter (fun d : ℕ => Int.gcd (d : ℤ) ((m : ℤ) * lam * lamTilde) = 1),
      WD ((z₁ * d : ℕ) : ℤ) * ∑ p ∈ P.filter (Pn d), Wn d p
  have hkernel :
      K4 = if Int.gcd (s : ℤ) ((m : ℤ) * lam * lamTilde) = 1 then K5 else 0 := by
    have h := (sourceTerminalDictionary_finite_kernel w₁ z₁ m hwz hzm
      r₁ q₀ u₁ v₁ v₂ q₂ ℓ Ao Bo An Bn lam lamTilde 0 hA hB
      Dold P Tcut WD (fun n => ψ ((n : ℝ) / N)) Co).1
    dsimp only at h
    simp only [sub_zero] at h
    rw [hDn] at h
    exact h
  have hpairZero (d : ℕ) (n nt : ℤ) (hn : n ∉ I ∨ nt ∉ I) :
      sourceSecondaryPairTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₁ Ao Bo ℓ E ψN N
        y y' (Tcut : WithTop ℝ) d n nt = 0 := by
    rcases hn with hn | hnt
    · simp [sourceSecondaryPairTerm, hψzero n hn]
    · simp [sourceSecondaryPairTerm, hψzero nt hnt]
  have hpairFinite (d : ℕ) :
      (∑' n : ℤ, ∑' nt : ℤ,
        sourceSecondaryPairTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₁ Ao Bo ℓ E ψN N
          y y' (Tcut : WithTop ℝ) d n nt) =
      ∑ n ∈ I, ∑ nt ∈ I,
        sourceSecondaryPairTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₁ Ao Bo ℓ E ψN N
          y y' (Tcut : WithTop ℝ) d n nt := by
    rw [tsum_eq_sum (s := I) (by
      intro n hn
      simp only [hpairZero d n _ (Or.inl hn), tsum_zero])]
    apply Finset.sum_congr rfl
    intro n hn
    exact tsum_eq_sum (fun nt hnt => hpairZero d n nt (Or.inr hnt))
  have hFpoint (d : ℕ) :
      F₄ d = if goodO d then WD (d : ℤ) * ∑ p ∈ P.filter (Po d), Wo d p else 0 := by
    dsimp only [F₄, sourceSecondaryDTerm]
    rw [hpairFinite d, hy, hy']
    change (if goodO d then WD (d : ℤ) *
      (∑ n ∈ I, ∑ nt ∈ I,
        sourceSecondaryPairTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₁ Ao Bo ℓ E ψN N
          ((w₁ : ℤ) * lam) ((w₁ : ℤ) * lamTilde) (Tcut : WithTop ℝ) d n nt)
      else 0) = _
    by_cases hg : goodO d
    · simp only [ite_eq_left hg]
      congr 1
      rw [← Finset.sum_product I I (fun p : ℤ × ℤ =>
        sourceSecondaryPairTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₁ Ao Bo ℓ E ψN N
          ((w₁ : ℤ) * lam) ((w₁ : ℤ) * lamTilde) (Tcut : WithTop ℝ) d p.1 p.2)]
      change (∑ p ∈ P, _) = _
      rw [Finset.sum_filter (s := P) (Po d) (Wo d)]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [sourceSecondaryPairTerm, dite_eq_right (NeZero.ne m),
        WithTop.coe_le_coe, Po, Wo, Jo, Co, ψ]
    · simp only [ite_eq_right hg]
  have hFK4 : (∑' d : ℕ, F₄ d) = K4 := by
    rw [tsum_eq_sum hFzero]
    dsimp only [K4]
    rw [Finset.sum_filter (s := Dold) goodO
      (fun d : ℕ => WD (d : ℤ) * ∑ p ∈ P.filter (Po d), Wo d p)]
    exact Finset.sum_congr rfl (fun d _ => hFpoint d)
  have hWD (d : ℕ) : WD ((z₁ * d : ℕ) : ℤ) = φ (τ d) := by
    simpa only [WD, Int.cast_natCast] using (hφeval d).symm
  have hCo (d : ℕ) (n : ℤ) : Co n (z₁ * d) = Cn d n := (hCn d n).symm
  have hK5 : K5 = S₅ := pairSumK5 m w₁ c₁ c₂ s z₁ l lam lamTilde An Bn Tcut N I D Cn Co ψ φ τ WD hWD hCo

  have hFsum : (∑' d : ℕ, F₄ d) =
      if Int.gcd (s : ℤ) ((m : ℤ) * lam * lamTilde) = 1 then S₅ else 0 := by
    rw [hFK4, hkernel, hK5]
  have hFhas : HasSum F₄
      (if Int.gcd (s : ℤ) ((m : ℤ) * lam * lamTilde) = 1 then S₅ else 0) := by
    rw [← hFsum]
    exact (summable_of_ne_finset_zero hFzero).hasSum

  exact ⟨hzpos, hwz, hs, hzm, hqdiv, hc₁div, hc₂div, hy, hy', hlam, hlamTilde,
    hΛ, hlamBand, hlamTildeBand, hw₂lam, hw₂lamTilde, hAnonneg, hAnlt,
    hBnnonneg, hBnlt, hA, hAunit, hB, hEn, hCn, hφ, hψ, hφsupport,
    hψsupport, hderiv, hFhas⟩

end

end PrimeGap186

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186
section
open scoped ContDiff

theorem stad_sourceSigmaOne_sigmaFour_bound
  (hDeligne :
    (∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
      c ≠ 0 → ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p),
      A ≠ 0 → B ≠ 0 →
        ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then
          unnormalizedKloosterman2 p (A / t) *
            unnormalizedKloosterman2 p (B / (t + 1)) else 0‖ ≤
          8 * (p : ℝ) * Real.sqrt (p : ℝ)))
    :
    ∀ (sieveOmega δ ε C cN TN cD TD : ℝ),
    0 < sieveOmega → 0 < δ → 0 < ε → 1 ≤ C →
    0 < cN → cN ≤ TN → 0 < cD → cD ≤ TD →
    ∀ (Cφ Eφ CN EN : ℕ → ℝ),
    (∀ r, 0 ≤ Cφ r) → (∀ r, 0 ≤ CN r) →
    ∃ K X₀ : ℝ, 0 < K ∧ Real.exp 1 ≤ X₀ ∧
      ∀ (x : ℝ), X₀ ≤ x →
      ∀ (m r₁ q₀ u₁ v₁ v₂ q₂ g : ℕ),
      Squarefree m → m = r₁ * q₀ * u₁ * Nat.lcm v₁ v₂ * q₂ →
      0 < q₀ → 0 < g →
      ∀ (M N R₀ Q H Δ d₀ κ γ : ℝ),
      0 < M → 0 < N → 0 < R₀ → 0 < Q → 0 < Δ → 1 ≤ H → 1 ≤ κ →
      N = x ^ γ →
      max (1 / 4 + 12 * sieveOmega + 4 * δ + 100 * ε)
        (32 * sieveOmega + 10 * δ + 400 * ε) ≤ γ →
      γ ≤ 1 / 2 - 4 * sieveOmega - 2 * δ - 50 * ε →
      x / C ≤ M * N → M * N ≤ C * x →
      N ≤ C * x ^ (δ + 4 * ε) * R₀ →
      R₀ * Q ≤ C * x ^ (1 / 2 + 2 * sieveOmega + ε) →
      H = x ^ ε * R₀ * Q ^ 2 / M →
      N ≤ C * x ^ (δ + 50 * ε) * H ^ 2 * Δ →
      Δ ≤ C * N / (x ^ (50 * ε) * H ^ 2) → Δ / C ≤ d₀ →
      let Δ₁ : ℝ := x ^ (-5 * ε) * Δ
      κ ≤ C →
      (1 / C ^ 6) * (R₀ * Q ^ 2 * H) /
        ((g : ℝ) * κ * Δ₁) ≤ (q₀ : ℝ)^2 * (m : ℝ) →
      (m : ℝ) ≤ C ^ 7 * x ^ δ * R₀ * Q ^ 2 * H /
        ((g : ℝ) * Δ₁) →
      ∀ (w₀ w₁ w₂ : ℕ),
      0 < w₁ → w₀ ∣ w₁ → Squarefree w₁ → Nat.Coprime w₁ m →
      (w₁ : ℝ) ≤ (C + TD) * x ^ (5 * ε) * Δ₁ →
      ∀ (y y' : ℤ) (Y : ℝ),
      (w₁ : ℤ) ∣ y → (w₁ : ℤ) ∣ y' →
      (1 ≤ (y : ℝ) / Y ∧ (y : ℝ) / Y < 2) →
      (1 ≤ (y' : ℝ) / Y ∧ (y' : ℝ) / Y < 2) →
      w₂ = (∏ p ∈ m.primeFactors, p ^ (y.natAbs.factorization p)) →
      w₂ = (∏ p ∈ m.primeFactors, p ^ (y'.natAbs.factorization p)) →
      |Y / (w₁ : ℝ)| ≤ 4 * C ^ 3 * x ^ (δ + 5 * ε) * H ^ 2 /
        ((w₁ : ℝ) * (g : ℝ)) →
      ∀ (Ao Bo ℓ : ℤ) (E : ZMod q₀ → Finset (ZMod q₀)),
      (∀ r, (E r).card ≤ Int.gcd (q₀ : ℤ) ℓ) → IsUnit (Ao : ZMod m) →
      ∀ (ψN ψD : ℝ → ℝ), ContDiff ℝ ∞ ψN → ContDiff ℝ ∞ ψD →
      Function.support ψN ⊆ Set.Icc cN TN →
      Function.support ψD ⊆ Set.Icc cD TD →
      ∀ j : ℕ,
      let χ : ℝ → ℝ := fun u => ψD u * u ^ j
      (∀ (r : ℕ) (u : ℝ), |iteratedDeriv r χ u| ≤ Cφ r * (Real.log x) ^ Eφ r) →
      (∀ (r : ℕ) (u : ℝ), |iteratedDeriv r ψN u| ≤ CN r * (Real.log x) ^ EN r) →
      let s₂ : ℕ := Nat.gcd w₂ m
      let g₀ : ℕ := Int.gcd (q₀ : ℤ) ℓ
      let Tcut : ℝ := max ((s₂ : ℝ)⁻¹) H⁻¹ *
        (x ^ (δ + 100 * ε) * H ^ 2 * N / ((g : ℝ) * Δ₁))
      let Rtarget : ℝ := max (x ^ (δ + 10 * ε) * H ^ 3) (H ^ 4)
      ‖∑' d : ℕ, sourceSecondaryDTerm m r₁ q₀ u₁ v₁ v₂ q₂ w₀ w₁
        Ao Bo ℓ E ψN ψD N Δ₁ d₀ j y y' (Tcut : WithTop ℝ) d‖ ≤
        K * (s₂ : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) ^ 2 * N ^ 2 /
          (κ ^ 2 * x ^ (27 * ε) * Rtarget) := by
  intro sieveOmega δ ε C cN TN cD TD hω hδ hε hC hcN hNT hcD hDT
    Cφ Eφ CN EN hCφ hCN
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hTD : 0 < TD := hcD.trans_le hDT
  have hDT' : cD ≤ TD + 1 := hDT.trans (le_add_of_nonneg_right zero_le_one)
  have hC₇ : 1 ≤ C ^ 7 := one_le_pow₀ hC
  have hCΛ : 1 ≤ 4 * C ^ 3 := by
    have hC₃ : 1 ≤ C ^ 3 := one_le_pow₀ hC
    linarith only [hC₃]
  have hCw : 1 ≤ C + TD := by linarith only [hC, hTD]
  obtain ⟨Xdict, hXdict, hDictionary⟩ :=
    stad_sourceSigmaFour_terminal_dictionary sieveOmega δ ε C cN TN cD TD
      hω hδ hε hC hcN hNT hcD hDT
  obtain ⟨K, Xterm, hK, _, hTerminal⟩ :=
    stad_sourceTerminalSigma5_retreated_bound_of_deligne hDeligne
      sieveOmega δ ε cD (TD + 1) cN TN (1 / (2 * C))
      hω hδ hε hcD hDT' hcN hNT (by positivity)
      C C C C C (C ^ 7) (4 * C ^ 3) (C + TD) C (1 / C ^ 6)
      hC hC hC hC hC hC₇ hCΛ hCw hC (by positivity) (div_le_self (by norm_num) (one_le_pow₀ hC))
      Cφ Eφ CN EN hCφ hCN
  refine ⟨K, max Xdict Xterm, hK, hXdict.trans (le_max_left _ _), ?_⟩
  intro x hx m r₁ q₀ u₁ v₁ v₂ q₂ g hm hmeq hq₀Nat hg
    M N R₀ Q H Δ d₀ κ γ hM hN hR₀ hQ hΔ hH hκ
    hNγ hγlo hγhi hMNlo hMNhi hNR hRQ hHdef hΔlo hΔhi hd₀
    Δ₁ hκupper hmlower hmupper w₀ w₁ w₂ hw₁ hw₀ hw₁sq hw₁cop hwupper
    y y' Y hydiv hy'div hyband hy'band hw₂y hw₂y' hΛupper
    Ao Bo ℓ E hE hAo ψN ψD hψN hψD hsN hsD j χ hχ hψNderiv
    s₂ g₀ Tcut Rtarget
  let : NeZero m := ⟨hm.ne_zero⟩
  let : NeZero q₀ := ⟨hq₀Nat.ne'⟩
  have hxDict : Xdict ≤ x := (le_max_left _ _).trans hx
  have hxTerm : Xterm ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le (hXdict.trans hxDict)
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hpow (a : ℝ) : 0 < x ^ a := Real.rpow_pos_of_pos hxpos a
  let dInt : ℤ := ⌊d₀⌋
  let shift : ℝ := ((dInt : ℝ) - d₀) / Δ₁
  let z₁ : ℕ := w₀ * w₁
  let s : ℕ := z₁ / w₁
  let lam : ℤ := y / (w₁ : ℤ)
  let lamTilde : ℤ := y' / (w₁ : ℤ)
  let Λ : ℝ := Y / (w₁ : ℝ)
  let c₁ : ℕ := r₁ * q₀ * u₁ * Nat.lcm v₁ v₂
  let c₂ : ℕ := q₀ * q₂
  let l : ℤ := ℓ * (z₁ : ℤ) * (r₁ : ℤ)
  let An : ℤ := (((Ao : ZMod m) * (w₁ : ZMod m) * (z₁ : ZMod m)⁻¹).val : ℤ)
  let Bn : ℤ := (((Bo : ZMod m) * (z₁ : ZMod m)).val : ℤ)
  let En : ZMod q₀ → Finset (ZMod q₀) := fun r => E ((z₁ : ZMod q₀) * r)
  let φ : ℝ → ℂ := fun u => (χ (u + shift) : ℂ)
  let ψ : ℝ → ℂ := fun u => (ψN u : ℂ)
  obtain ⟨hΔ₁one, hdInt, _, _, hDictionaryAt⟩ :=
    hDictionary x hxDict m r₁ q₀ u₁ v₁ v₂ q₂ hmeq
      M N R₀ Q H Δ d₀ γ hM hN hR₀ hQ hΔ hMNlo hNγ
      ((le_max_left _ _).trans hγlo) hNR hRQ hHdef hΔlo hd₀
  obtain ⟨hz₁, hwz, _, hzm, hqm, hc₁m, hc₂m, _, _,
      _, _, hΛ, hlam, hlamTilde, hw₂lam, hw₂lamTilde,
      _, _, _, _, _, hAnunit, _, hEn, _, hφ, hψ,
      hsφ, hsψ, hderiv, hsum⟩ :=
    hDictionaryAt w₀ w₁ w₂ hw₁ hw₀ hw₁cop y y' Y hydiv hy'div
      hyband hy'band hw₂y hw₂y' Ao Bo ℓ Tcut E hE
      ψN ψD hψN hψD hsN hsD j
  have hΔ₁ : 0 < Δ₁ := zero_lt_one.trans_le hΔ₁one
  have hscale : x ^ (5 * ε) * Δ₁ = Δ := by
    dsimp only [Δ₁]
    rw [← mul_assoc, ← Real.rpow_add hxpos,
      show 5 * ε + -5 * ε = 0 by ring, Real.rpow_zero, one_mul]
  have hΔlower : N ≤ C * x ^ (δ + 55 * ε) * H ^ 2 * Δ₁ := by
    calc
      N ≤ C * x ^ (δ + 50 * ε) * H ^ 2 * Δ := hΔlo
      _ = C * x ^ (δ + 55 * ε) * H ^ 2 * Δ₁ := by
        rw [← hscale,
          show δ + 55 * ε = (δ + 50 * ε) + 5 * ε by ring,
          Real.rpow_add hxpos (δ + 50 * ε) (5 * ε)]
        ring
  have hΔupper : Δ₁ ≤ C * N / (x ^ (55 * ε) * H ^ 2) := by
    apply (le_div_iff₀ (mul_pos (hpow (55 * ε)) (pow_pos hHpos 2))).2
    calc
      Δ₁ * (x ^ (55 * ε) * H ^ 2) = Δ * (x ^ (50 * ε) * H ^ 2) := by
        rw [← hscale, show 55 * ε = 5 * ε + 50 * ε by ring,
          Real.rpow_add hxpos (5 * ε) (50 * ε)]
        ring
      _ ≤ C * N :=
        (le_div_iff₀ (mul_pos (hpow (50 * ε)) (pow_pos hHpos 2))).1 hΔhi
  have hbφ (r : ℕ) (t : ℝ) :
      ‖iteratedDeriv r φ t‖ ≤ Cφ r * (Real.log x) ^ Eφ r := by
    rw [(hderiv r t).1, Complex.norm_real, Real.norm_eq_abs]
    exact hχ r (t + shift)
  have hbψ (r : ℕ) (t : ℝ) :
      ‖iteratedDeriv r ψ t‖ ≤ CN r * (Real.log x) ^ EN r := by
    rw [(hderiv r t).2, Complex.norm_real, Real.norm_eq_abs]
    exact hψNderiv r t
  by_cases hprimitive : Int.gcd (s : ℤ) ((m : ℤ) * lam * lamTilde) = 1
  · have hmain :=
      hTerminal x hxTerm m q₀ c₁ c₂ w₁ w₂ z₁ g hm hqm hc₁m hc₂m hg
        hw₁ hw₁sq hz₁ hwz hzm M N R₀ Q H Δ₁ Λ κ γ
        hM hR₀ hQ hH hΔ₁ hΛ hκ hNγ hγlo hγhi hMNlo hMNhi hNR hRQ
        hHdef hκupper hΔlower hΔupper hmlower hmupper hwupper hΛupper
        lam lamTilde l ℓ An Bn dInt hdInt hlam hlamTilde hw₂lam hw₂lamTilde
        hprimitive (hAnunit.2 hAo) En hEn φ ψ hφ hψ hsφ hsψ hbφ hbψ
    rw [hsum.tsum_eq, ite_eq_left hprimitive]
    exact hmain.2.trans_eq (by
      change
        K * ((s₂ : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) ^ 2 * N ^ 2 /
          (κ ^ 2 * x ^ (27 * ε) * Rtarget)) =
        K * (s₂ : ℝ) * (q₀ : ℝ) ^ 2 * (g₀ : ℝ) ^ 2 * N ^ 2 /
          (κ ^ 2 * x ^ (27 * ε) * Rtarget)
      ring)
  · rw [hsum.tsum_eq, ite_eq_right hprimitive, norm_zero]
    dsimp only [s₂, g₀, Rtarget]
    positivity

end

end PrimeGap186

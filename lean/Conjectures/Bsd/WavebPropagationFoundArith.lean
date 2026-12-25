import Mathlib
import Conjectures.Bsd.ClosureLowerAccelV1

theorem Conjectures.Bsd.WavebPropagationFoundArith : (Conjectures.Bsd.LowerAccelV1.WaveBSplit.PropagationFoundArith) := by
  classical
  have hgen : ∀ (δQ : ℚ) (rp : ℝ),
      0 < δQ → δQ ≤ 1 / 100 → rp ≤ (δQ : ℝ) ^ 2 / 10 →
      (∀ {b : ℝ} {N : ℕ}, Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketBase b (δQ : ℝ) ≤ N →
        100000 ≤ N ∧ 0 < (N : ℚ) ∧ b ≤ (δQ : ℝ) * (N : ℝ)) ∧
      (∀ {e : ℚ} {η : ℝ}, 1 ≤ e → η ≤ rp * (e : ℝ) →
        (e : ℝ) / 5 ≤ (1 - (δQ : ℝ)) * (e : ℝ) - 2 * η) ∧
      (∀ {e d w z : ℚ}, 0 < e → 2 * e < d → d < w → d < z →
        0 < w - d ∧ 0 < z - d ∧ (2 * e) / ((w - (w - d)) + (z - (z - d))) < 1) ∧
      (∀ {b : ℚ}, 0 < b →
        let tick : ℚ := δQ * b
        let step : ℚ := (1 + 5 * δQ) * tick
        0 < tick ∧ 10 * tick < b ∧ 0 < step ∧ step < b ∧
        0 < 1 - 10 * (δQ : ℝ) ∧
        6 * rp + (1 - 10 * (δQ : ℝ)) * ((1 + 5 * (δQ : ℝ)) * (δQ : ℝ)) ≤
          (1 - (δQ : ℝ)) * (δQ : ℝ)) := by
    intro δQ rp hδQ_pos hδQ_le hrp_le_δsq
    have hδ_pos : (0 : ℝ) < (δQ : ℝ) := by exact_mod_cast hδQ_pos
    have hδ_le : (δQ : ℝ) ≤ 1 / 100 := by
      have h : ((δQ : ℚ) : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr hδQ_le
      push_cast at h; exact h
    have hrp_le : rp ≤ 1 / 10 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b N hN
      unfold Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketBase at hN
      have h100 : 100000 ≤ N := le_trans (le_max_left _ _) hN
      have hceil : ⌈b / (δQ : ℝ)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
      have hNpos : 0 < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
      have hdiv : b / (δQ : ℝ) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      exact ⟨h100, hNpos, by have := (div_le_iff₀ hδ_pos).mp hdiv; linarith⟩
    · intro e η he hη
      have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
      have hη' : η ≤ (1 / 10 : ℝ) * (e : ℝ) :=
        hη.trans (mul_le_mul_of_nonneg_right hrp_le (by linarith))
      nlinarith
    · intro e d w z he h2e hdw hdz
      have hwd : 0 < w - d := sub_pos.mpr hdw
      have hzd : 0 < z - d := sub_pos.mpr hdz
      have hden : (w - (w - d)) + (z - (z - d)) = 2 * d := by ring
      rw [hden]
      exact ⟨hwd, hzd, (div_lt_one (by linarith)).mpr (by linarith)⟩
    · intro b hb
      dsimp only
      have h1 : 0 < δQ * b := mul_pos hδQ_pos hb
      refine ⟨h1, by nlinarith, mul_pos (by linarith) h1, by nlinarith, by linarith, by nlinarith⟩
  have hδ_eq : (Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta : ℝ) = ((10 : ℝ) ^ 130)⁻¹ := by
    unfold Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta
    push_cast; simp
  have hrp_eq : Conjectures.Bsd.MegaC14C15.Mix.returnPrecision = ((10 : ℝ) ^ 300)⁻¹ := by
    unfold Conjectures.Bsd.MegaC14C15.Mix.returnPrecision
    simp
  have hδQ_pos : (0 : ℚ) < Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta := by
    unfold Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta; positivity
  have hδQ_le : Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta ≤ 1 / 100 := by
    unfold Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (100 : ℚ) = (10 : ℚ) ^ 2).trans_le
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have hrp_le_δsq : Conjectures.Bsd.MegaC14C15.Mix.returnPrecision ≤
      (Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta : ℝ) ^ 2 / 10 := by
    rw [hrp_eq, hδ_eq]
    have hpow : (10 : ℝ) ^ 260 * 10 ≤ (10 : ℝ) ^ 300 := by
      have h261 : (10 : ℝ) ^ 261 ≤ (10 : ℝ) ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      rwa [pow_succ] at h261
    have hsq : (((10 : ℝ) ^ 130)⁻¹) ^ 2 / 10 = ((10 : ℝ) ^ 260 * 10)⁻¹ := by
      rw [inv_pow, ← pow_mul, show (130 : ℕ) * 2 = 260 by norm_num, div_eq_mul_inv, ← mul_inv]
    rw [hsq]
    exact inv_anti₀ (by positivity) hpow
  exact hgen Conjectures.Bsd.LowerAccelV1.WaveBSplit.marketDelta
    Conjectures.Bsd.MegaC14C15.Mix.returnPrecision hδQ_pos hδQ_le hrp_le_δsq

import Mathlib

theorem Conjectures.Goldbach.PacketDeepLevelBinSeparation : (∀ n j k : ℕ, ∀ F G : ℝ,
  2 ≤ n → j < k →
  (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) < F →
  F ≤ 2 * ((2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)) →
  (2 : ℝ) ^ k * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) < G →
  G ≤ 2 * ((2 : ℝ) ^ k * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)) →
  0 < (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 ∧
  F < G ∧ F ≠ G ∧
  F ≤ (2 : ℝ) ^ k * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) ∧
  (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) < G ∧
  ¬ ((2 : ℝ) ^ k * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) < F) ∧
  ¬ (G ≤ 2 * ((2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4))) ∧
  0 < F ∧ 0 < G) := by
  intro n j k F G hn hjk hF1 hF2 hG1 hG2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hT : 0 < (n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4 := by positivity
  have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have heq : 2 * ((2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4))
      = (2 : ℝ) ^ (j + 1) * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) := by
    rw [pow_succ]; ring
  have hFle : F ≤ (2 : ℝ) ^ k * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) := by
    refine le_trans hF2 ?_
    rw [heq]
    exact mul_le_mul_of_nonneg_right hpow hT.le
  have hFG : F < G := lt_of_le_of_lt hFle hG1
  have hGgt : 2 * ((2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4)) < G := by
    rw [heq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow hT.le) hG1
  have hjG : (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) < G :=
    lt_trans hF1 hFG
  have hFpos : 0 < F := by
    have h1 : 0 < (2 : ℝ) ^ j * ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ 4) := by positivity
    linarith
  have hGpos : 0 < G := lt_trans hFpos hFG
  refine ⟨hT, hFG, ne_of_lt hFG, hFle, hjG, ?_, ?_, hFpos, hGpos⟩
  · intro h; linarith
  · intro h; linarith

import Mathlib

theorem Conjectures.Goldbach.LiLiuMissBumpSupportPacking : (∀ (l i j : ℕ) (u : ℝ),
  1 ≤ l → i < 2 * l → j < 2 * l → i < j →
  0 < 1 / (16 * (l : ℝ)) ∧ 1 / (16 * (l : ℝ)) ≤ 1 / 16 ∧
  3 / 8 ≤ 3 / 8 + (i : ℝ) / (16 * (l : ℝ)) ∧
  3 / 8 + (i : ℝ) / (16 * (l : ℝ)) + 1 / (16 * (l : ℝ)) ≤
    3 / 8 + (j : ℝ) / (16 * (l : ℝ)) ∧
  3 / 8 + (j : ℝ) / (16 * (l : ℝ)) + 1 / (16 * (l : ℝ)) ≤ 1 / 2 ∧
  1 / 2 ≤ 1 - (3 / 8 + (j : ℝ) / (16 * (l : ℝ)) + 1 / (16 * (l : ℝ))) ∧
  1 - (3 / 8 + (i : ℝ) / (16 * (l : ℝ))) ≤ 5 / 8 ∧
  3 / 8 + (i : ℝ) / (16 * (l : ℝ)) < 1 / 2 ∧
  1 / 2 < 1 - (3 / 8 + (i : ℝ) / (16 * (l : ℝ))) ∧
  (3 / 8 + (i : ℝ) / (16 * (l : ℝ)) < u →
    u < 3 / 8 + (i : ℝ) / (16 * (l : ℝ)) + 1 / (16 * (l : ℝ)) →
    0 < (u - (3 / 8 + (i : ℝ) / (16 * (l : ℝ)))) / (1 / (16 * (l : ℝ))) ∧
    (u - (3 / 8 + (i : ℝ) / (16 * (l : ℝ)))) / (1 / (16 * (l : ℝ))) < 1) ∧
  (1 - (3 / 8 + (i : ℝ) / (16 * (l : ℝ))) - 1 / (16 * (l : ℝ)) < u →
    u < 1 - (3 / 8 + (i : ℝ) / (16 * (l : ℝ))) →
    0 < (1 - u - (3 / 8 + (i : ℝ) / (16 * (l : ℝ)))) / (1 / (16 * (l : ℝ))) ∧
    (1 - u - (3 / 8 + (i : ℝ) / (16 * (l : ℝ)))) / (1 / (16 * (l : ℝ))) < 1)) := by
  intro l i j u hl hi hj hij
  have hlR : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hlpos : (0 : ℝ) < (l : ℝ) := by linarith
  set w : ℝ := 1 / (16 * (l : ℝ)) with hw_def
  have hw : 0 < w := by
    rw [hw_def]
    positivity
  have hlw : (l : ℝ) * w = 1 / 16 := by
    rw [hw_def]
    field_simp
  have hw_le : w ≤ 1 / 16 := by
    have h : (1 : ℝ) * w ≤ (l : ℝ) * w :=
      mul_le_mul_of_nonneg_right hlR hw.le
    linarith
  have hi_eq : (i : ℝ) / (16 * (l : ℝ)) = (i : ℝ) * w := by
    rw [hw_def, mul_one_div]
  have hj_eq : (j : ℝ) / (16 * (l : ℝ)) = (j : ℝ) * w := by
    rw [hw_def, mul_one_div]
  rw [hi_eq, hj_eq]
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by
    have h : i + 1 ≤ j := hij
    exact_mod_cast h
  have hjR : (j : ℝ) + 1 ≤ 2 * (l : ℝ) := by
    have h : j + 1 ≤ 2 * l := hj
    exact_mod_cast h
  have hi_nonneg : 0 ≤ (i : ℝ) * w :=
    mul_nonneg (by positivity) hw.le
  have hj_nonneg : 0 ≤ (j : ℝ) * w :=
    mul_nonneg (by positivity) hw.le
  have h_pack : (i : ℝ) * w + w ≤ (j : ℝ) * w := by
    have h := mul_le_mul_of_nonneg_right hijR hw.le
    linarith [h]
  have h_top : (j : ℝ) * w + w ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_right hjR hw.le
    nlinarith [h, hlw]
  refine ⟨hw, hw_le, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_⟩
  · intro h1 h2
    constructor
    · apply div_pos _ hw
      linarith
    · rw [div_lt_one hw]
      linarith
  · intro h1 h2
    constructor
    · apply div_pos _ hw
      linarith
    · rw [div_lt_one hw]
      linarith

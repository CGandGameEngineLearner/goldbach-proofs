import Mathlib

theorem Conjectures.MolsTen.GanDiscriminatorOptimalityCertificate : ∀ (n : ℕ) (p q d : Fin n → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, 0 < d i) → (∀ i, d i < 1) → ∑ i, (p i * Real.log (d i) + q i * Real.log (1 - d i)) ≤ ∑ i, (p i * Real.log (p i / (p i + q i)) + q i * Real.log (q i / (p i + q i))) := by
  intro n p q d hp hq hd hd1
  have hterm : ∀ i, p i * Real.log (d i) + q i * Real.log (1 - d i)
      ≤ p i * Real.log (p i / (p i + q i)) + q i * Real.log (q i / (p i + q i)) := by
    intro i
    have hsum_pos : 0 < p i + q i := add_pos (hp i) (hq i)
    have h1 : p i * Real.log (d i)
        ≤ p i * Real.log (p i / (p i + q i)) + (d i * (p i + q i) - p i) := by
      have hlog := Real.log_le_sub_one_of_pos
        (show (0:ℝ) < d i * (p i + q i) / p i from
          div_pos (mul_pos (hd i) hsum_pos) (hp i))
      have heq : Real.log (d i * (p i + q i) / p i)
          = Real.log (d i) - Real.log (p i / (p i + q i)) := by
        rw [Real.log_div (mul_pos (hd i) hsum_pos).ne' (hp i).ne',
          Real.log_mul (hd i).ne' hsum_pos.ne',
          Real.log_div (hp i).ne' hsum_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (hp i).le
      have hfield : p i * (d i * (p i + q i) / p i - 1)
          = d i * (p i + q i) - p i := by
        field_simp [(hp i).ne']
      rw [heq, hfield] at hmul
      have hexpand : p i * (Real.log (d i) - Real.log (p i / (p i + q i)))
          = p i * Real.log (d i) - p i * Real.log (p i / (p i + q i)) := by ring
      rw [hexpand] at hmul
      linarith
    have h2 : q i * Real.log (1 - d i)
        ≤ q i * Real.log (q i / (p i + q i)) + ((1 - d i) * (p i + q i) - q i) := by
      have h1d : 0 < 1 - d i := by linarith [hd1 i]
      have hlog := Real.log_le_sub_one_of_pos
        (show (0:ℝ) < (1 - d i) * (p i + q i) / q i from
          div_pos (mul_pos h1d hsum_pos) (hq i))
      have heq : Real.log ((1 - d i) * (p i + q i) / q i)
          = Real.log (1 - d i) - Real.log (q i / (p i + q i)) := by
        rw [Real.log_div (mul_pos h1d hsum_pos).ne' (hq i).ne',
          Real.log_mul h1d.ne' hsum_pos.ne',
          Real.log_div (hq i).ne' hsum_pos.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left hlog (hq i).le
      have hfield : q i * ((1 - d i) * (p i + q i) / q i - 1)
          = (1 - d i) * (p i + q i) - q i := by
        field_simp [(hq i).ne']
      rw [heq, hfield] at hmul
      have hexpand : q i * (Real.log (1 - d i) - Real.log (q i / (p i + q i)))
          = q i * Real.log (1 - d i) - q i * Real.log (q i / (p i + q i)) := by ring
      rw [hexpand] at hmul
      linarith
    have hcancel : (d i * (p i + q i) - p i) + ((1 - d i) * (p i + q i) - q i) = 0 := by ring
    linarith
  exact Finset.sum_le_sum fun i _ => hterm i

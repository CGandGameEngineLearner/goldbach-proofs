import Mathlib

theorem Conjectures.MolsTen.GibbsRelativeEntropyNonnegative : ∀ (ι : Type) [Fintype ι] (p q : ι → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → 0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  intro ι _ p q hp hq hp1 hq1
  have hterm : ∀ i, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have heq : Real.log (p i / q i) = -Real.log (q i / p i) := by
      rw [Real.log_div (ne_of_gt (hp i)) (ne_of_gt (hq i)),
        Real.log_div (ne_of_gt (hq i)) (ne_of_gt (hp i))]
      ring
    have hmul : p i * Real.log (q i / p i) ≤ q i - p i := by
      have h := mul_le_mul_of_nonneg_left hlog (hp i).le
      have hcancel : p i * (q i / p i - 1) = q i - p i := by
        field_simp [ne_of_gt (hp i)]
      linarith [hcancel ▸ h]
    rw [heq]
    linarith
  have hsum : ∑ i, (p i - q i) ≤ ∑ i, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, hp1, hq1] at hsum
  linarith

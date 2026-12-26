import Mathlib

theorem Conjectures.MolsTen.ProphetThresholdCertificate : ∀ (n : ℕ) (p x : Fin n → ℝ) (t : ℝ), 0 ≤ t → (∀ i, 0 ≤ p i) → ∑ i, p i ≤ 1 → ∑ i, p i * x i ≤ t + ∑ i, p i * max (x i - t) 0 := by
  intro n p x t ht hp hpsum
  have hterm : ∀ i, p i * x i ≤ p i * t + p i * max (x i - t) 0 := by
    intro i
    have hx : x i ≤ t + max (x i - t) 0 := by
      have h := le_max_left (x i - t) (0 : ℝ)
      linarith
    have h := mul_le_mul_of_nonneg_left hx (hp i)
    have heq : p i * (t + max (x i - t) 0) = p i * t + p i * max (x i - t) 0 := by ring
    rwa [heq] at h
  calc ∑ i, p i * x i
      ≤ ∑ i, (p i * t + p i * max (x i - t) 0) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i, p i) * t + ∑ i, p i * max (x i - t) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ t + ∑ i, p i * max (x i - t) 0 := by
        have h : (∑ i, p i) * t ≤ 1 * t :=
          mul_le_mul_of_nonneg_right hpsum ht
        linarith

import Mathlib

theorem Conjectures.MolsTen.MirrorDescentRegretCertificate : ∀ (T : ℕ) (x g : ℕ → ℝ) (u eta : ℝ) (D : ℝ → ℝ → ℝ), 0 < eta → (∀ t, 0 ≤ D u (x t)) → (∀ t, eta * (g t * (x (t + 1) - u)) ≤ D u (x t) - D u (x (t + 1)) - D (x (t + 1)) (x t)) → (∀ t, g t * (x t - x (t + 1)) ≤ (eta / 2) * (g t) ^ 2 + (1 / eta) * D (x (t + 1)) (x t)) → ∑ t ∈ Finset.range T, g t * (x t - u) ≤ D u (x 0) / eta + (eta / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2 := by
  intro T x g u eta D heta hD hthree hstab
  have hstep : ∀ t, eta * (g t * (x t - u))
      ≤ (D u (x t) - D u (x (t + 1))) + (eta ^ 2 / 2) * (g t) ^ 2 := by
    intro t
    have h1 := hthree t
    have h2 := mul_le_mul_of_nonneg_left (hstab t) heta.le
    have heq1 : eta * (g t * (x t - u))
        = eta * (g t * (x (t + 1) - u)) + eta * (g t * (x t - x (t + 1))) := by ring
    have heq2 : eta * ((eta / 2) * (g t) ^ 2 + (1 / eta) * D (x (t + 1)) (x t))
        = (eta ^ 2 / 2) * (g t) ^ 2 + D (x (t + 1)) (x t) := by
      field_simp [(ne_of_gt heta)]
    rw [heq2] at h2
    rw [heq1]
    linarith
  have hsum : ∑ t ∈ Finset.range T, eta * (g t * (x t - u))
      ≤ ∑ t ∈ Finset.range T, ((D u (x t) - D u (x (t + 1))) + (eta ^ 2 / 2) * (g t) ^ 2) :=
    Finset.sum_le_sum fun t _ => hstep t
  have htele : ∑ t ∈ Finset.range T, (D u (x t) - D u (x (t + 1)))
      = D u (x 0) - D u (x T) := by
    have h := Finset.sum_range_sub (fun t => D u (x t)) T
    have heq : ∑ t ∈ Finset.range T, (D u (x t) - D u (x (t + 1)))
        = ∑ t ∈ Finset.range T, -(D u (x (t + 1)) - D u (x t)) := by
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [heq, Finset.sum_neg_distrib, h]
    ring
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htele, ← Finset.mul_sum] at hsum
  have hDT : 0 ≤ D u (x T) := hD T
  have hdiv : eta * (∑ t ∈ Finset.range T, g t * (x t - u))
      ≤ D u (x 0) + (eta ^ 2 / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2 := by
    linarith [hsum, hDT]
  refine le_of_mul_le_mul_right ?_ heta
  calc (∑ t ∈ Finset.range T, g t * (x t - u)) * eta
      = eta * (∑ t ∈ Finset.range T, g t * (x t - u)) := by ring
    _ ≤ D u (x 0) + (eta ^ 2 / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2 := hdiv
    _ = (D u (x 0) / eta + (eta / 2) * ∑ t ∈ Finset.range T, (g t) ^ 2) * eta := by
        field_simp [(ne_of_gt heta)]

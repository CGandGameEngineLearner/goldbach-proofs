import Mathlib

theorem Conjectures.Cuts.Task968eb0bd4bb8c76ea9869840 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → x5 = (8 : ℕ) * x4 → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) + x3 := by
  intro x1 _
  refine ⟨Real.log (((8 : ℕ) ^ (2 : ℕ) : ℕ) : ℝ) - (1 + x1) *
    Real.log ((((1 : ℕ) * 8 * (8 - 1) * (8 + 1)).primeFactors.prod id : ℕ) : ℝ), ?_⟩
  intro x4 x5 _ _ hcop _ hx5 _
  have h4 : x4 = 1 := by
    have h := hcop
    rw [hx5] at h
    exact Nat.eq_one_of_dvd_coprimes h (dvd_rfl) (dvd_mul_left x4 8)
  have hsq : x5 ^ (2 : ℕ) = (8 : ℕ) ^ (2 : ℕ) := by rw [hx5, h4]
  have hr : x4 * x5 * (x5 - x4) * (x5 + x4) = (1 : ℕ) * 8 * (8 - 1) * (8 + 1) := by
    rw [hx5, h4]
  rw [hsq, hr]
  push_cast
  linarith

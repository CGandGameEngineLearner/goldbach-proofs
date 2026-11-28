import Mathlib

theorem Conjectures.Cuts.Task18d9ea011a927b1d1f1a29f5 : (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (x2 + x3) ^ (8 : ℕ) ≤ (x2 * x3 * (x2 + x3)).primeFactors.prod id ^ (15 : ℕ) → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) := by
  refine ⟨0, fun a b ha hb hcop h1 h2 h3 => ?_⟩
  have hR : (((a + b : ℕ)) : ℝ) ^ (8:ℕ) ≤ (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) ^ (15:ℕ) := by
    exact_mod_cast h3
  have hposab : (0:ℝ) < ((a + b : ℕ) : ℝ) := by
    have h : 0 < a + b := by omega
    exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hcast : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; ring
  rw [hcast] at hlog
  push_cast at hlog
  linarith

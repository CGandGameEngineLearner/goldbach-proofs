import Mathlib

theorem Conjectures.Cuts.Task4acf1aaf070a72b15deb99bd : (∀ᶠ (x1 : ℕ) in Filter.atTop, (1 / 4 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) := by
  rw [Filter.eventually_atTop]
  refine ⟨16, ?_⟩
  intro n hn
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hterm : ∀ k ∈ Finset.Icc (n / 4 + 1) (n / 2),
      (2 : ℝ) ^ n / 4 ≤ (if (3 : ℕ) ∣ (2 : ℕ) ^ n - (2 : ℕ) ^ k then (4 : ℝ) * ↑((2 : ℕ) ^ n - (2 : ℕ) ^ k) / (3 : ℝ) else ↑((2 : ℕ) ^ n - (2 : ℕ) ^ k) / (2 : ℝ)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hkn : k ≤ n := by omega
    have hk1n : k + 1 ≤ n := by omega
    have hle : (2 : ℕ) ^ k ≤ (2 : ℕ) ^ n := pow_le_pow_right₀ (by norm_num) hkn
    have hcast : ((↑((2 : ℕ) ^ n - (2 : ℕ) ^ k)) : ℝ) = (2 : ℝ) ^ n - (2 : ℝ) ^ k := by
      rw [Nat.cast_sub hle]; push_cast; ring
    have hkeq : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
    have hkp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hk1n
    have hbound : (2 : ℝ) ^ n / 2 ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ k := by nlinarith [hkp, hkeq]
    rw [hcast]
    by_cases h3 : (3 : ℕ) ∣ (2 : ℕ) ^ n - (2 : ℕ) ^ k
    · rw [ite_eq_left h3]
      nlinarith [hbound, h2n]
    · rw [ite_eq_right h3]
      linarith
  calc (1 / 4 : ℝ) * ↑((Finset.Icc (n / 4 + 1) (n / 2))).card * (2 : ℝ) ^ n
      = ∑ k ∈ Finset.Icc (n / 4 + 1) (n / 2), ((2 : ℝ) ^ n / 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ k ∈ Finset.Icc (n / 4 + 1) (n / 2), (if (3 : ℕ) ∣ (2 : ℕ) ^ n - (2 : ℕ) ^ k then (4 : ℝ) * ↑((2 : ℕ) ^ n - (2 : ℕ) ^ k) / (3 : ℝ) else ↑((2 : ℕ) ^ n - (2 : ℕ) ^ k) / (2 : ℝ)) :=
        Finset.sum_le_sum hterm

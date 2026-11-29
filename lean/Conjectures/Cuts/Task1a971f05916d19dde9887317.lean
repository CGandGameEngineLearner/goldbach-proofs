import Mathlib

theorem Conjectures.Cuts.Task1a971f05916d19dde9887317 : (∃ (x1 : ℝ) (x2 : ℝ), (1 : ℝ) < x1 ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → x3 ≤ x4 + x5 → x4 + x5 ≤ (1000000 : ℕ) → x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id < x4 + x5 → ↑x4 + ↑x5 ≤ x2 * ↑(x4.primeFactors.prod id * x5.primeFactors.prod id * (x4 + x5).primeFactors.prod id) ^ x1) := by
  refine ⟨2, 1000000, by norm_num, by norm_num, 0, fun a b ha hb hcop hN hbound hrad => ?_⟩
  have p1 : 0 < a.primeFactors.prod id := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have p2 : 0 < b.primeFactors.prod id := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have p3 : 0 < (a + b).primeFactors.prod id := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR1 : (1:ℝ) ≤ ↑(a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id) := by
    have h : 1 ≤ a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id := by
      have := Nat.mul_pos (Nat.mul_pos p1 p2) p3
      omega
    exact_mod_cast h
  have hRpow : (1:ℝ) ≤ (↑(a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id)) ^ (2:ℝ) :=
    Real.one_le_rpow hR1 (by norm_num)
  have hab : (a:ℝ) + (b:ℝ) ≤ 1000000 := by exact_mod_cast hbound
  calc (a:ℝ) + (b:ℝ) ≤ 1000000 := hab
    _ = 1000000 * 1 := by norm_num
    _ ≤ 1000000 * (↑(a.primeFactors.prod id * b.primeFactors.prod id * (a + b).primeFactors.prod id)) ^ (2:ℝ) :=
        mul_le_mul_of_nonneg_left hRpow (by norm_num)

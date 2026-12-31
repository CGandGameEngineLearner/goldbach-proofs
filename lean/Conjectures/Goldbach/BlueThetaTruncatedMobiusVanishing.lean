import Mathlib

theorem Conjectures.Goldbach.BlueThetaTruncatedMobiusVanishing : (∀ D m : ℕ, m ≤ D →
  (∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ)) =
    if m = 1 then 1 else 0) := by
  intro D m hm
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have hfilter : m.divisors.filter (fun d => d ≤ D) = m.divisors := by
    apply Finset.filter_true_of_mem
    intro d hd
    exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
      (Nat.mem_divisors.mp hd).1) hm
  rw [hfilter]
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · rw [if_neg hm1]
    have h1 : 1 < m := by omega
    have hsum : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
      have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
        ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.one_apply, hm1] at h
      exact h
    have hcast : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
        ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hsum]
    simp

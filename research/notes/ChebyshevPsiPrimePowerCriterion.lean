import Mathlib

/-!
# Checking upper bounds for Chebyshev's ψ at prime powers

On a closed interval with natural endpoints, ψ is constant between consecutive
prime powers. For nonnegative `c`, the function `x ↦ x + c * √x` is monotone.
It therefore suffices to check the left endpoint and each prime power in the interval.
-/

namespace GoldbachPsiUpper

private def upperAt (c : ℝ) (x : ℝ) : Prop :=
  Chebyshev.psi x ≤ x + c * Real.sqrt x

private theorem sqrtLineMono {c x y : ℝ} (hc : 0 ≤ c) (h : x ≤ y) :
    x + c * Real.sqrt x ≤ y + c * Real.sqrt y :=
  add_le_add h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hc)

private theorem psiSucc (n : ℕ) : Chebyshev.psi ((n + 1 : ℕ) : ℝ) =
    Chebyshev.psi (n : ℝ) + ArithmeticFunction.vonMangoldt (n + 1) := by
  simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]

/-- Since psi increases only at prime powers, the upper bound can equivalently
be certified at the left endpoint and the jumps inside the closed interval. -/
theorem primePowerCriterion (L U : ℕ) (hLU : L ≤ U) (c : ℝ) (hc : 0 ≤ c) :
    (∀ x : ℝ, (L : ℝ) ≤ x → x ≤ (U : ℝ) →
      Chebyshev.psi x ≤ x + c * Real.sqrt x) ↔
    Chebyshev.psi (L : ℝ) ≤ (L : ℝ) + c * Real.sqrt L ∧
    ∀ n : ℕ, L < n → n ≤ U → IsPrimePow n →
      Chebyshev.psi (n : ℝ) ≤ (n : ℝ) + c * Real.sqrt n := by
  constructor
  · intro h
    exact ⟨h L le_rfl (by exact_mod_cast hLU),
      fun n hlo hhi _ => h n (by exact_mod_cast hlo.le) (by exact_mod_cast hhi)⟩
  · rintro ⟨left, jumps⟩
    have atNat : ∀ n : ℕ, L ≤ n → n ≤ U → upperAt c n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => left
      | succ n hn ih =>
        intro hU
        by_cases hp : IsPrimePow (n + 1)
        · exact jumps _ (by omega) hU hp
        · have h := ih (by omega)
          unfold upperAt at h ⊢
          rw [psiSucc, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp, add_zero]
          exact h.trans (sqrtLineMono hc (by exact_mod_cast Nat.le_succ n))
    intro x hx hU
    have hx0 : 0 ≤ x := (Nat.cast_nonneg L).trans hx
    have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have h := atNat ⌊x⌋₊ (Nat.le_floor hx) (by exact_mod_cast hf.trans hU)
    rw [Chebyshev.psi_eq_psi_coe_floor x]
    exact h.trans (sqrtLineMono hc hf)

end GoldbachPsiUpper

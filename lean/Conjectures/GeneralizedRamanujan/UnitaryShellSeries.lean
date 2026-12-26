import Mathlib

/-!
# Volume 2, Gamma4 — finite truncation of the unitary shell series

Manuscript: `papers/function-field-ramanujan-and-reciprocity`,
`02-local-parameters/paper.md#L837`.

Shell coefficients `a : ℕ → ℚ` with `a 0 = 1`, `a 1 = (Q-1)/Q^2`, `a 2 = 1 - 1/Q^3`
and the two-step recurrence `a (n+2) = a n` for `n ≥ 1` satisfy, for every `m ≥ 2`,

  (1 - X^2) * ∑_{n ≤ m} a n X^n
    = (1 - X/Q^2)(1 + X/Q) - a (m-1) X^{m+1} - a m X^{m+2}.

This is the explicit truncation error of the shell series: the product with
`1 - X^2` only leaves the two factored linear terms `(1 - X/Q^2)(1 + X/Q)`
and the two boundary corrections of degrees `m+1`, `m+2`.

Proof: induction on `m` from the truncation degree `2` (`Nat.le_induction`),
using `Finset.sum_range_succ` for the step and the recurrence
`a (m+1) = a (m-1)` (legitimate since `m - 1 ≥ 1`) to cancel the interior term.
-/

theorem Conjectures.GeneralizedRamanujan.UnitaryShellSeries : (by
  classical
  exact ∀ (Q X : ℚ) (a : ℕ → ℚ), 1 < Q → a 0=1 → a 1=(Q-1)/Q^2 → a 2=1-1/Q^3 → (∀ n : ℕ, 0 < n → a (n+2)=a n) → ∀ m : ℕ, 2 ≤ m → (1-X^2)*(∑ n ∈ Finset.range (m+1), a n*X^n)=(1-X/Q^2)*(1+X/Q)-a (m-1)*X^(m+1)-a m*X^(m+2)) := by
  classical
  intro Q X a hQ h0 h1 h2 hrec m hm
  have key : ∀ m : ℕ, 2 ≤ m →
      (1 - X^2) * (∑ n ∈ Finset.range (m+1), a n * X^n)
        = (1 - X/Q^2)*(1 + X/Q) - a (m-1)*X^(m+1) - a m*X^(m+2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hsum : (∑ n ∈ Finset.range (2+1), a n * X^n)
          = 1 + ((Q-1)/Q^2)*X + (1 - 1/Q^3)*X^2 := by
        simp [Finset.sum_range_succ, h0, h1, h2]
      rw [hsum, h1, h2]
      have hQne : Q ≠ 0 := by linarith
      field_simp
      ring
    | succ k hk ih =>
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hstep : a (k + 1) = a (k - 1) := by
        have hpos : 0 < k - 1 := by omega
        have h := hrec (k - 1) hpos
        rwa [show k - 1 + 2 = k + 1 by omega] at h
      have hx2 : X ^ (k + 2) = X ^ (k + 1) * X := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_add, pow_one]
      have hx3 : X ^ (k + 3) = X ^ (k + 1) * X ^ 2 := by
        rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
      rw [Finset.sum_range_succ, mul_add, ih, hk1, hstep, hx2, hx3]
      have hQne : Q ≠ 0 := by linarith
      field_simp
      ring
  exact key m hm

import Mathlib
import Conjectures.Oeis.A153330Goal3.Complete

-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.Oeis.A153330Goal3 : (by
  classical
  exact
    let collatzStep (n : ℕ) : ℕ :=
      if n % 2 = 0 then n / 2 else 3 * n + 1
    let collatzSteps (n : ℕ) : Option ℕ :=
      if n = 0 then none
      else if ∃ k : ℕ, (collatzStep^[k]) n = 1 then
        some (sInf {k : ℕ | (collatzStep^[k]) n = 1})
      else
        none
    let a (n : ℕ) : Option ℤ :=
      if n = 0 then none
      else
        match collatzSteps (n + 1), collatzSteps n with
        | some s2, some s1 => some (s2 - s1)
        | _, _ => none
    ∀ n : ℕ, ∀ v : ℤ, 0 < n → a n = some v → (v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 6) → ∃ x y : ℕ, v.natAbs = 5*x+8*y) := by
  exact A153330Goal3Proof.Strata.goal_three A153330Goal3Proof.established

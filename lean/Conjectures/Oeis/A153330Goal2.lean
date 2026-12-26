import Mathlib
import Conjectures.Oeis.A153330Goal3

-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.Oeis.A153330Goal2 : (by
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
    let indices (v : ℤ) : Set ℕ :=
      {n : ℕ | 0 < n ∧ a n = some v}
    indices 1 = {1} ∧
        indices 6 = {2} ∧
        indices 16 = {8} ∧
        indices 3 = {4, 5}) := by
  exact A153330Goal3Proof.Strata.goal_two A153330Goal3Proof.established

import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.Finish

/- Adapted from Ali Uyar's formal proof of the universal lonely runner gap
   https://github.com/aliuyar1234/verified-math-bounds/tree/main/161-lonely-runner-gap/lean
   Source tree c53dbcf6812b0d10a062a5762307545ba11b6c23.
   Adapted to Mathlib 4.36, with split certificate tables.
   The final logarithmic bound follows by comparison with the universal gap.

MIT License

Copyright (c) 2026 Ali Uyar

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

theorem Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n,
          1 / (2 * (n : ℝ)) +
            c * Real.log (n : ℝ) / ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2) ≤
          ρ ((w j : ℝ) * t)) := by
  exact LonelyRunner.finishTao LonelyRunner.lonely_runner_universal_gap

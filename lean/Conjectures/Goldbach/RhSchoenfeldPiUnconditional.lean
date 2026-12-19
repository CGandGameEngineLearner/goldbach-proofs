import Main
import Conjectures.Goldbach.RhSchoenfeldPiAssembly

/-!
# Explicit prime counting bound without a GRH hypothesis

`Conjectures.Goldbach.RhSchoenfeldPiAssembly` proves, **assuming** the half-plane form of the
Generalized Riemann Hypothesis, the explicit bound
`|pi x - (li x + li2)| <= sqrt x * log x / (8 pi)` for `x >= 2657`. The repository proves the
half-plane form unconditionally in `Main` (`LFunction_ne_zero_of_half_lt_re`), so the
hypothesis is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- **Explicit prime counting bound without a GRH hypothesis.** -/
theorem Conjectures.Goldbach.RhSchoenfeldPiUnconditional :
    let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2)
      + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
    ∀ x : ℝ, 2657 ≤ x →
      |(((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ)
          - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + li2)|
        ≤ Real.sqrt x * Real.log x / (8 * Real.pi) :=
  Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re

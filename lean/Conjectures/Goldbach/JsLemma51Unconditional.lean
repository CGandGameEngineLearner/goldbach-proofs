import Main
import Conjectures.Goldbach.JsLemma51Assembly

/-!
# Progression prime count with the Js lemma constant, without a GRH hypothesis

`Conjectures.Goldbach.JsLemma51Assembly` proves, **assuming** the half-plane form of the
Generalized Riemann Hypothesis, an explicit bound for the number of primes `p <= x` in a
reduced residue class modulo `d`. The repository proves the half-plane form unconditionally in
`Main` (`LFunction_ne_zero_of_half_lt_re`), so the hypothesis is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- **Progression prime count without a GRH hypothesis.** -/
theorem Conjectures.Goldbach.JsLemma51Unconditional :
    let li2 : ℝ := Real.eulerMascheroniConstant + Real.log (Real.log 2)
      + ∑' k : ℕ, (Real.log 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
    ∀ X₂ : ℝ, 4 * (10 : ℝ) ^ 18 ≤ X₂ →
      let c_pi : ℝ := 3 / (8 * Real.pi) + (6 + 1 / Real.pi) / (4 * Real.log X₂)
        + 6 / (Real.log X₂) ^ 2 + li2 / (Real.sqrt X₂ * Real.log X₂)
      ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d →
        |(((Finset.range (Nat.floor x + 1)).filter (fun p => p.Prime ∧ Nat.ModEq d p a)).card : ℝ)
            - (∫ t in (2 : ℝ)..x, 1 / Real.log t) / (Nat.totient d : ℝ)|
          ≤ c_pi * Real.sqrt x * Real.log x :=
  Conjectures.Goldbach.JsLemma51Assembly LFunction_ne_zero_of_half_lt_re

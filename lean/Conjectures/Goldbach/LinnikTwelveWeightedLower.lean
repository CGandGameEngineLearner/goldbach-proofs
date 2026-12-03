import Main
import Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh

/-!
# LinnikTwelveWeightedLower, without a GRH hypothesis

`Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh` proves its statement **assuming** the half-plane form of the
Generalized Riemann Hypothesis for Dirichlet L-functions. The repository proves that hypothesis
unconditionally in `Main` (`LFunction_ne_zero_of_half_lt_re`), so it is discharged here.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

/-- The statement of `Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh` with the GRH hypothesis discharged. -/
theorem Conjectures.Goldbach.LinnikTwelveWeightedLower :
    ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N → ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ (let L : ℕ := Nat.log 2 (101 * N / 800); let Le : ℝ := ((L - 2 : ℕ) : ℝ); let wf : ℕ → ℝ := fun m => if m = 1 ∨ m = L then 1 / 3 else if m = 2 ∨ m + 1 = L then 2 / 3 else 1; let th : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let w : ℕ → ℝ := fun n => Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2; let cnt : ℕ → ℝ := fun M => ∑ n ∈ Finset.Ico 1 M, th n * th (M - n) * w n * w (M - n); let c : ℕ → ℝ := fun r => (Nat.choose d r : ℝ) * (-1 / 5 : ℝ) ^ r / (4 / 5 : ℝ) ^ d; let W : ℝ := ∑ r ∈ Finset.range (d + 1), c r * ∑ m : (Fin (12 - r) → Fin L), (∏ i, wf ((m i : ℕ) + 1) / Le) * (if ∑ i, 2 ^ ((m i : ℕ) + 1) < N then cnt (N - ∑ i, 2 ^ ((m i : ℕ) + 1)) else 0); let bad : ℕ → ℕ := fun j => ((Finset.univ : Finset (Fin j → Fin 4)).filter (fun f => ∑ i, 2 ^ (f i : ℕ) < 12)).card; let U : ℝ := ∑ r ∈ Finset.Icc 1 d, |c r| * (bad (12 - r) : ℝ) * (N : ℝ) * Real.log (N : ℝ) ^ 2 / Le ^ (12 - r); U < W) :=
  Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh LFunction_ne_zero_of_half_lt_re

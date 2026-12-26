import Conjectures.TriangleLogSaving.Dy14.Defs
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-!
Prime cutoffs in logarithmic coordinates. The prime set and its membership
criterion come from Goldbach.BinaryShiftShortMixedEnergy, using Sushaan
Kandukoori's erdos-straus-lean at f6c99eaa (Apache-2.0).
-/

namespace TriangleDensity

open Finset ErdosStraus.PrimeEstimates.Mertens

noncomputable def tp (N p : ℕ) : ℝ := Real.log (p : ℝ) / lg N

noncomputable def upto (N : ℕ) (b : ℝ) : Finset ℕ :=
  ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊(N : ℝ) ^ b⌋₊

theorem mem_upto {N p : ℕ} {b : ℝ} :
    p ∈ upto N b ↔ p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ b := by
  rw [upto, mem_primesUpTo, Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) b)]

end TriangleDensity

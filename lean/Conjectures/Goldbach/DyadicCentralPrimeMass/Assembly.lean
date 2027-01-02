import Conjectures.Goldbach.DyadicCellParentAssembly
import Conjectures.Goldbach.DyadicCellShortPrimeFloor
import Conjectures.Goldbach.DyadicCellWindowTransfer
import Conjectures.Goldbach.DyadicCentralPrimeMass.WindowMass

open scoped BigOperators

/-!
# Assembling the central prime mass target

This module closes the reduction chain of L-goldbach-dyadic-central-prime-mass
on top of the two verified modules
`Conjectures.Goldbach.DyadicCellShortPrimeFloor` and
`Conjectures.Goldbach.DyadicCellWindowTransfer` and the bridge
`Conjectures.Goldbach.DyadicCellParentAssembly`.

The only remaining input is the pair of analytic estimates isolated in
`Conjectures.Goldbach.DyadicCentralPrimeMass.WindowMass`: a positive weighted
prime pair mass on the window of length `n / 8` around `n / 2`, and an upper
bound for the marginal prime weights of each cell of length `n^(3/4)`.
-/

namespace Conjectures.Goldbach.DyadicCentralPrimeMass

/-- The prime weight used by the frozen statements of the dyadic tasks. -/
noncomputable abbrev primeWeight (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- The frozen target of L-goldbach-dyadic-central-prime-mass. -/
abbrev DyadicCentralPrimeMassTarget : Prop :=
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0;
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, let n : ℕ := 2^k;
    c*(n : ℝ) ≤ ∑ p ∈ (Finset.range (n+1)).filter (fun p => n ≤ 3*p ∧ 3*p ≤ 2*n), w p * w (n-p)

/-- The target follows from the two analytic estimates isolated in
`WindowMass`. The bridge `DyadicCellParentAssembly` supplies the constant
`1/64` for the target on its own; the window mass constant `c` enters only
through the reflected cancellation estimate, via `τ / 8 - 1 / 64 ≤ c`. -/
theorem dyadicCentralPrimeMass_of_cell_data
    (τ c : ℝ) (hc : τ / 8 - 1 / 64 ≤ c)
    (h_mass : ∃ K : ℕ, ∀ k ≥ K, c * ((2 ^ k : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range (2 ^ (k / 4 - 3)), ∑ s ∈ Finset.range (2 ^ (k - k / 4)),
        primeWeight (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s) *
          primeWeight (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)))
    (h_cell : ∃ K : ℕ, ∀ k ≥ K, ∀ j ∈ Finset.range (2 ^ (k / 4 - 3)),
      (∑ s ∈ Finset.range (2 ^ (k - k / 4)), primeWeight (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)) *
        (∑ s ∈ Finset.range (2 ^ (k - k / 4)),
          primeWeight (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s))) ≤
        τ * ((2 ^ (k - k / 4) : ℕ) : ℝ) ^ 2) :
    DyadicCentralPrimeMassTarget :=
  Conjectures.Goldbach.DyadicCellParentAssembly
    Conjectures.Goldbach.DyadicCellShortPrimeFloor
    Conjectures.Goldbach.DyadicCellWindowTransfer
    (reflectedCancellation_of_cell_data primeWeight τ c hc h_mass h_cell)

/-- The same reduction with the mass hypothesis written as a plain window sum of
length `B * H`, which equals `n / 8` for the dyadic parameters. -/
theorem dyadicCentralPrimeMass_of_window_mass
    (τ c : ℝ) (hc : τ / 8 - 1 / 64 ≤ c)
    (h_mass : ∃ K : ℕ, ∀ k ≥ K, c * ((2 ^ k : ℕ) : ℝ) ≤
      ∑ x ∈ Finset.range (2 ^ (k / 4 - 3) * 2 ^ (k - k / 4)),
        primeWeight (2 ^ k / 2 + x) * primeWeight (2 ^ k - (2 ^ k / 2 + x)))
    (h_cell : ∃ K : ℕ, ∀ k ≥ K, ∀ j ∈ Finset.range (2 ^ (k / 4 - 3)),
      (∑ s ∈ Finset.range (2 ^ (k - k / 4)), primeWeight (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s)) *
        (∑ s ∈ Finset.range (2 ^ (k - k / 4)),
          primeWeight (2 ^ k - (2 ^ k / 2 + j * 2 ^ (k - k / 4) + s))) ≤
        τ * ((2 ^ (k - k / 4) : ℕ) : ℝ) ^ 2) :
    DyadicCentralPrimeMassTarget := by
  refine dyadicCentralPrimeMass_of_cell_data τ c hc ?_ h_cell
  obtain ⟨K, hK⟩ := h_mass
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  have hw := window_mass_eq_cell_mass (2 ^ k) (2 ^ (k - k / 4)) (2 ^ (k / 4 - 3)) primeWeight
  rw [← hw] at h
  exact h

end Conjectures.Goldbach.DyadicCentralPrimeMass

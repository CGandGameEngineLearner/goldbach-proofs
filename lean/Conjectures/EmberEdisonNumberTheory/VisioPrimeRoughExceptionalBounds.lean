import Mathlib
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughExceptionalBounds.Chebyshev
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughExceptionalBounds.Mertens
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughExceptionalBounds.MertensBounds
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughExceptionalBounds.AsymptoticThresholds
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughExceptionalBounds.BrunAffineSieve
import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughExceptionalBounds.PrimeRoughExceptionalSieve

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of Visio-Vanitas.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/PrimeRoughExceptionalSieve.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughExceptionalBounds :
    (by
      classical
      exact ∀ (ε : ℝ) (k : ℕ),
          0 < ε → ε < 1 → 1 ≤ k →
          ((∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
              let L := Real.log (H : ℝ)
              let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
              let z := Real.exp (L ^ ((3 : ℝ) / 4))
              let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
              let hit := fun j n : ℕ =>
                ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
                  Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
                  (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
                  p ∣ n
              let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
              ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
                ((((Finset.Ioc M₂ (2 * M₂)).filter Nat.Prime ×ˢ
                    (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).filter
                      (fun pm => pm.2 * pm.1 < H ∧ ¬ typ (H - pm.2 * pm.1))).card : ℝ) ≤
                  C * (H : ℝ) / L ^ (9 / 4 - ε)) ∧
           (∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
              let L := Real.log (H : ℝ)
              let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
              let z := Real.exp (L ^ ((3 : ℝ) / 4))
              let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
              let hit := fun j n : ℕ =>
                ∃ p : ℕ, p.Prime ∧ ¬ p ∣ H ∧
                  Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
                  (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8))) ∧
                  p ∣ n
              let typ := fun n : ℕ => 3 * k ≤ ((Finset.range B).filter (fun j => hit j n)).card
              ∀ M₂ : ℕ, W ^ 2 ≤ M₂ → 4 * M₂ * W ^ 2 ≤ H →
                ((((Finset.Ioc M₂ (2 * M₂)).filter (fun r => r = 1 ∨ z < (r.minFac : ℝ)) ×ˢ
                    (Finset.Ioo (W ^ 2) H).filter (fun m => m = 1 ∨ z < (m.minFac : ℝ))).filter
                      (fun rm => rm.2 * rm.1 < H ∧ ¬ typ (H - rm.2 * rm.1))).card : ℝ) ≤
                  C * (H : ℝ) / L ^ (2 - ε)))) := by
  classical
  intro ε k hε0 hε1 hk
  refine ⟨?_, ?_⟩
  · exact ZArith.prime_rough_exceptional_bound ε hε0 hε1 k hk
  · exact ZArith.rough_rough_exceptional_bound ε hε0 hε1 k hk

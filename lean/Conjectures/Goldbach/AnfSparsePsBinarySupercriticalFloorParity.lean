import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AnfSparsePsBinarySupercriticalFloorParity : (∀ c : ℝ, ∀ N₀ n m₁ m₂ : ℕ,
  2 ≤ N₀ → N₀ ≤ n → 1 ≤ m₁ → 1 ≤ m₂ → (⌊(m₁ : ℝ) ^ c⌋₊).Prime → (⌊(m₂ : ℝ) ^ c⌋₊).Prime → 2 * n = ⌊(m₁ : ℝ) ^ c⌋₊ + ⌊(m₂ : ℝ) ^ c⌋₊ →
  (⌊(m₁ : ℝ) ^ c⌋₊) % 2 = (⌊(m₂ : ℝ) ^ c⌋₊) % 2 ∧ ⌊(m₁ : ℝ) ^ c⌋₊ + 2 ≤ 2 * n ∧ ⌊(m₂ : ℝ) ^ c⌋₊ + 2 ≤ 2 * n ∧ 4 ≤ 2 * n) := by
  intro c N n a b hN hn ha hb hp hq h
  have := hp.two_le
  have := hq.two_le
  omega

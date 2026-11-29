import Mathlib

/-!
# Zero log-power case of the exceptions cut

The bound to prove is `#E ≤ x4 * H / (1 + log X)^0`.  Since `(1 + log X)^0 = 1`, the
right-hand side is `x4 * H`, and the exceptional set `E` is a subset of the window
`[X - H, X]`, which has `H + 1` elements.  The only obstruction is `H = 0`, which is
excluded by the hypothesis `X^{7/120 + x1} ≤ H` together with `1 ≤ X`: it forces `H ≥ 1`.
Hence `x4 = 2` and `x5 = 1` work, with no analytic input at all.
-/

namespace Conjectures.Cuts

theorem Task967834d418336feb4201f025 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑x7 : ℝ) ≤ (↑x6 : ℝ) ^ (2 / 3 : ℝ) → (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ) := by
  intro x1 hx1 _
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x6 x7 hx6 _ hpow _ _
  have hx6r : (1 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6
  have hexp : (0 : ℝ) ≤ (7 / 120 : ℝ) + x1 := by linarith
  have hlow : (1 : ℝ) ≤ (x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) := Real.one_le_rpow hx6r hexp
  have hx7r : (1 : ℝ) ≤ (x7 : ℝ) := le_trans hlow hpow
  have hx7 : 1 ≤ x7 := by exact_mod_cast hx7r
  have hcard : (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ ((x7 + 1 : ℕ) : ℝ) := by
    have hsub := Finset.card_le_card (Finset.filter_subset
      (fun x13 => Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card)
      (Finset.Icc (x6 - x7) x6))
    have hnat : (Finset.Icc (x6 - x7) x6).card = x7 + 1 := by
      rw [Nat.card_Icc]; omega
    calc (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ)
        ≤ ((Finset.Icc (x6 - x7) x6).card : ℝ) := by exact_mod_cast hsub
      _ = ((x7 + 1 : ℕ) : ℝ) := by rw [hnat]
  rw [pow_zero, div_one]
  calc (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ)
      ≤ ((x7 + 1 : ℕ) : ℝ) := hcard
    _ ≤ 2 * (x7 : ℝ) := by push_cast; linarith

end Conjectures.Cuts

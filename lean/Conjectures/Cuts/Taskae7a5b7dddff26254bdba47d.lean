import Mathlib

/-!
# `Conjectures.Cuts.Taskae7a5b7dddff26254bdba47d`

Premise 1/2 of the cut of `L-goldbach-cut-1b3436f019d83e4616916c27`.

The bound is purely combinatorial: `x7` is pinned to `3` by `2 ≤ x7`, `x7 < 4`,
`2 + 1 ≤ x7`, so `x11 ⊆ Finset.Icc 1 x7` has at most `3` elements.  The filtered
finset of the statement is a subset of `x13 ×ˢ x13`, where
`x13 = Fintype.piFinset (fun _ : Fin 3 => x11)` has `x11.card ^ 3` elements, so the
filtered set has at most `x11.card ^ 6 ≤ 27 * x11.card ^ 3` elements; since
`(x7 : ℝ) ^ x4 ≥ 1` for `x4 > 0`, the constant `x6 = 729` absorbs the factor `27`
and the bound holds.  The premises on the polynomial `x1` are not needed.
-/

namespace Conjectures.Cuts.Taskae7a5b7dddff26254bdba47d_aux

/-- The box of triples over a finset of natural numbers has `card ^ 3` elements. -/
private theorem card_pi3 (x11 : Finset ℕ) :
    (Fintype.piFinset fun _ : Fin 3 => x11).card = x11.card ^ 3 := by
  rw [Fintype.card_piFinset]
  simp [Finset.prod_const, Fintype.card_fin]

/-- Any filtered subset of the square of that box has at most `card ^ 6` elements. -/
private theorem filter_product_card_le (x11 : Finset ℕ)
    (P : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → Prop) [DecidablePred P] :
    (((Fintype.piFinset fun _ : Fin 3 => x11).product
        (Fintype.piFinset fun _ : Fin 3 => x11)).filter P).card ≤ x11.card ^ 6 := by
  calc (((Fintype.piFinset fun _ : Fin 3 => x11).product
          (Fintype.piFinset fun _ : Fin 3 => x11)).filter P).card
      ≤ ((Fintype.piFinset fun _ : Fin 3 => x11).product
          (Fintype.piFinset fun _ : Fin 3 => x11)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = x11.card ^ 6 := by
        rw [Finset.product_eq_sprod, Finset.card_product, card_pi3]; ring

end Conjectures.Cuts.Taskae7a5b7dddff26254bdba47d_aux

theorem Conjectures.Cuts.Taskae7a5b7dddff26254bdba47d :
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   x7 < (4 : ℕ) →                     (2 : ℕ) + (1 : ℕ) ≤ x7 →                       ∀ x11 ⊆ Finset.Icc (1 : ℕ) x7,                         have x13 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x11;                         have x14 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x14 : Fin (3 : ℕ) → ℕ) => ∑ x15 : Fin (3 : ℕ), Polynomial.eval (↑(x14 x15)) x1;                         ↑{x15 ∈ x13.product x13 | x14 x15.1 = x14 x15.2 ∧ ∀ (x16 : Equiv.Perm (Fin (3 : ℕ))), x15.2 ≠ x15.1 ∘ ⇑x16}.card ≤ x6 * ↑x7 ^ x4 * ↑x11.card ^ (3 : ℕ) := by
  intro x1 _ _ x4 hx4
  refine ⟨729, by norm_num, ?_⟩
  intro x7 hx7a hx7b _ x11 hsub
  have hcard11 : x11.card ≤ 3 := by
    calc x11.card ≤ (Finset.Icc 1 x7).card := Finset.card_le_card hsub
      _ = x7 := by rw [Nat.card_Icc]; omega
      _ ≤ 3 := by omega
  have h6 : x11.card ^ 6 ≤ 27 * x11.card ^ 3 := by
    have h3 : x11.card ^ 3 ≤ 27 := by
      calc x11.card ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hcard11 3
        _ = 27 := by norm_num
    have h6' : x11.card ^ 6 = x11.card ^ 3 * x11.card ^ 3 := by ring
    rw [h6', mul_comm 27]
    exact Nat.mul_le_mul_left _ h3
  have hp : (1 : ℝ) ≤ (x7 : ℝ) ^ x4 :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x7)) hx4.le
  have hc3 : (0 : ℝ) ≤ (x11.card : ℝ) ^ 3 := by positivity
  have h27 : (27 : ℝ) ≤ 729 * (x7 : ℝ) ^ x4 := by nlinarith
  have hbound : ∀ (P : ((Fin 3 → ℕ) × (Fin 3 → ℕ)) → Prop) [DecidablePred P],
      (↑(((Fintype.piFinset fun _ : Fin 3 => x11).product
          (Fintype.piFinset fun _ : Fin 3 => x11)).filter P).card : ℝ) ≤
        729 * (x7 : ℝ) ^ x4 * (x11.card : ℝ) ^ 3 := by
    intro P _
    have hS : ((↑(((Fintype.piFinset fun _ : Fin 3 => x11).product
        (Fintype.piFinset fun _ : Fin 3 => x11)).filter P).card : ℕ) : ℝ) ≤
        27 * (x11.card : ℝ) ^ 3 := by
      exact_mod_cast
        (le_trans (Conjectures.Cuts.Taskae7a5b7dddff26254bdba47d_aux.filter_product_card_le x11 P) h6)
    calc ((↑(((Fintype.piFinset fun _ : Fin 3 => x11).product
          (Fintype.piFinset fun _ : Fin 3 => x11)).filter P).card : ℕ) : ℝ)
        ≤ 27 * (x11.card : ℝ) ^ 3 := hS
      _ ≤ 729 * (x7 : ℝ) ^ x4 * (x11.card : ℝ) ^ 3 := by
          have hmul := mul_le_mul_of_nonneg_right h27 hc3
          linarith
  exact hbound _

import Mathlib

theorem Conjectures.Cuts.Task1898a9d6dce8e70325f5e151 : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   x7 ≤ (2 : ℕ) →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) := by
  intro x1 hdeg hdeg_ne x4 hx4
  refine ⟨8, by norm_num, ?_⟩
  intro x7 hx7lo hx7hi x10 hx10
  have hx7 : x7 = 2 := by omega
  subst x7
  dsimp only
  let x12 : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => x10
  let x13 : (Fin 3 → ℕ) → ℤ := fun f => ∑ i : Fin 3, Polynomial.eval (f i) x1
  have hx10card : x10.card ≤ 2 := by
    calc
      x10.card ≤ (Finset.Icc 1 2).card := Finset.card_le_card hx10
      _ = 2 := by norm_num
  have hx12card : x12.card = x10.card ^ 3 := by
    dsimp [x12]
    rw [Fintype.card_piFinset_const]
  have hfilter : {x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin 3)), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ (x12.product x12).card := by
    exact Finset.card_filter_le _ _
  have hprod : (x12.product x12).card = (x10.card ^ 3) ^ 2 := by
    change (x12 ×ˢ x12).card = (x10.card ^ 3) ^ 2
    rw [Finset.card_product, hx12card]
    ring
  have hleft_nat : {x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin 3)), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ (x10.card ^ 3) ^ 2 := by
    omega
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ x4 := by
    exact Real.one_le_rpow (by norm_num) (le_of_lt hx4)
  have hc_pow : (x10.card : ℝ) ^ 6 ≤ 8 * (x10.card : ℝ) ^ 3 := by
    have hc : (x10.card : ℝ) ≤ 2 := by exact_mod_cast hx10card
    have hc0 : (0 : ℝ) ≤ x10.card := by exact_mod_cast (Nat.zero_le x10.card)
    have hc3 : (x10.card : ℝ) ^ 3 ≤ 8 := by
      nlinarith [pow_le_pow_left₀ hc0 hc 3]
    have hc3nonneg : 0 ≤ (x10.card : ℝ) ^ 3 := pow_nonneg hc0 3
    rw [show (x10.card : ℝ) ^ 6 = (x10.card : ℝ) ^ 3 * (x10.card : ℝ) ^ 3 by ring]
    nlinarith
  have hleft_real : ({x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin 3)), x14.2 ≠ x14.1 ∘ ⇑x15}.card : ℝ) ≤ (x10.card : ℝ) ^ 6 := by
    have htmp : ({x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin 3)), x14.2 ≠ x14.1 ∘ ⇑x15}.card : ℝ) ≤ (((x10.card ^ 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hleft_nat
    have hpow : (((x10.card ^ 3) ^ 2 : ℕ) : ℝ) = (x10.card : ℝ) ^ 6 := by
      norm_num [Nat.cast_pow]
      ring
    rwa [hpow] at htmp
  calc
    ({x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin 3)), x14.2 ≠ x14.1 ∘ ⇑x15}.card : ℝ) ≤ (x10.card : ℝ) ^ 6 := hleft_real
    _ ≤ 8 * (x10.card : ℝ) ^ 3 := hc_pow
    _ ≤ 8 * (2 : ℝ) ^ x4 * (x10.card : ℝ) ^ 3 := by
      have hc3nonneg : 0 ≤ (x10.card : ℝ) ^ 3 := by positivity
      nlinarith


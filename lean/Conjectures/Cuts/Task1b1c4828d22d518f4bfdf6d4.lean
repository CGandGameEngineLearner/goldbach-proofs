import Mathlib

/-!
# Cut `L-goldbach-cut-1b1c4828d22d518f4bfdf6d4`

Premise 1/2 of `L-goldbach-cut-8791ded72aedc67a18d18b4f`: an energy bound for equal-value
collisions of four-term sums of a polynomial, on both sides injective and not related by a
permutation of the four coordinates.

The inner range is empty of substance: the two hypotheses `(2 : ℕ) ≤ x6` and
`x6 ≤ (2 : ℕ)` force `x6 = 2`, so `x9 ⊆ Finset.Icc 1 2` has at most two elements.  Every
element of the counted set `x14` has an injective first coordinate `Fin 4 → ℕ` whose four
values all lie in `x9` (membership in `x11 = Fintype.piFinset fun _ => x9`), which needs
`4 ≤ x9.card`.  Hence `x14 = ∅` and its cardinality is `0`, while the right-hand side
`1 * (2 : ℝ) ^ x3 * (x9.card : ℝ) ^ n` is nonnegative for the witness `x5 = 1`.
The polynomial, the equal-value condition and the permutation condition are never used.

Self-contained: Mathlib only.
-/

theorem Conjectures.Cuts.Task1b1c4828d22d518f4bfdf6d4 :
∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (4 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14};                     have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ {x14 ∈ x13 | Function.Injective x14.1} | Function.Injective x14.2};                     ↑x14.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro x1 _hx1 x3 _hx3
  refine ⟨1, by norm_num, ?_⟩
  intro x6 h6a h6b
  have h6 : x6 = 2 := by omega
  subst h6
  intro x9 hx9 x11 x12 x13 x14
  have hcard9 : x9.card ≤ 2 := by
    calc x9.card ≤ (Finset.Icc (1 : ℕ) 2).card := Finset.card_le_card hx9
      _ = 2 := by rw [Nat.card_Icc]
  have hempty : x14 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hp2 := Finset.mem_filter.mp hp
    have hp1 := Finset.mem_filter.mp hp2.1
    have hp13 := Finset.mem_filter.mp hp1.1
    have hprod := Finset.mem_product.mp hp13.1
    have hpi : ∀ i : Fin 4, p.1 i ∈ x9 := Fintype.mem_piFinset.mp hprod.1
    have h4 : 4 ≤ x9.card := by
      have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 4))) (t := x9)
        p.1 (fun i _ => hpi i) (fun i _ j _ h => hp1.2 h)
      simpa using h
    omega
  rw [hempty, Finset.card_empty]
  positivity

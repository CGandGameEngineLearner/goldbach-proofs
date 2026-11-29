import Mathlib

/-!
Cut `L-goldbach-cut-5a8bb75bff7acd6f3d8b6d08` (route `exceptions`).

Method.  The statement quantifies over `x6` with `2 ≤ x6` and `x6 ≤ 2`, which forces `x6 = 2`.
Then `x9 ⊆ Finset.Icc 1 2 = {1, 2}`, and for an element `x12` of the filtered finset both
`x12.1` and `x12.2` map `Fin 4` into `x9`, so the union of their images is contained in `x9`
and has cardinality at most `(Finset.Icc 1 2).card = 2 < 6`.  This contradicts the
requirement `6 ≤ (image x12.1 ∪ image x12.2).card` in the filter predicate, so the filtered
finset is empty, its cardinality is `0`, and `0 ≤ x5 * x6 ^ x3 * x9.card ^ 4` holds for the
constant `x5 = 1 > 0`.  The hypothesis `4 ≤ x1.natDegree` and the evaluation conditions are
never needed.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task5a8bb75bff7acd6f3d8b6d08_aux

/-- For `x9 ⊆ Finset.Icc 1 2`, two tuples into `x9` cannot have images of union cardinality `≥ 6`. -/
lemma union_image_card_lt_six {x9 : Finset ℕ} (hx9 : x9 ⊆ Finset.Icc (1 : ℕ) 2)
    (f g : Fin (4 : ℕ) → ℕ) (hf : ∀ i, f i ∈ x9) (hg : ∀ i, g i ∈ x9) :
    (Finset.image f Finset.univ ∪ Finset.image g Finset.univ).card < 6 := by
  have hsub : Finset.image f Finset.univ ∪ Finset.image g Finset.univ ⊆ x9 := by
    refine Finset.union_subset ?_ ?_
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact hf i
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact hg i
  have h1 : (Finset.image f Finset.univ ∪ Finset.image g Finset.univ).card ≤ x9.card :=
    Finset.card_le_card hsub
  have h2 : x9.card ≤ (Finset.Icc (1 : ℕ) 2).card := Finset.card_le_card hx9
  have h3 : (Finset.Icc (1 : ℕ) 2).card = 2 := by decide
  omega

end Conjectures.Cuts.Task5a8bb75bff7acd6f3d8b6d08_aux

theorem Conjectures.Cuts.Task5a8bb75bff7acd6f3d8b6d08 :
    ∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 x6 ≤ (2 : ℕ) →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     (↑{x12 ∈ x11.product x11 | ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.1 x13) : ℤ) x1 = ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.2 x13) : ℤ) x1 ∧ (∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ (6 : ℕ) ≤ (Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ).card ∧ ∀ (x13 x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 ≠ x13.2 → x14.1 ≠ x14.2 → x12.1 x13.1 + x12.1 x13.2 ≠ x12.2 x14.1 + x12.2 x14.2 ∧ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) ≠ x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 ≠ Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1 ∧ (x1.natDegree = (4 : ℕ) → ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ)) ∧ x12.1 x13.1 * x12.1 x13.2 ≠ x12.2 x14.1 * x12.2 x14.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x9.card : ℝ) ^ (4 : ℕ) := by
  intro x1 _ x3 _
  refine ⟨1, one_pos, ?_⟩
  intro x6 h6a h6b
  have hx6 : x6 = 2 := by omega
  subst hx6
  intro x9 hx9
  dsimp only
  have hS : {x12 ∈ (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9).product (Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9) | ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.1 x13) : ℤ) x1 = ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12.2 x13) : ℤ) x1 ∧ (∀ (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 x13.1 ≠ x12.2 x13.2) ∧ (6 : ℕ) ≤ (Finset.image x12.1 Finset.univ ∪ Finset.image x12.2 Finset.univ).card ∧ ∀ (x13 x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 ≠ x13.2 → x14.1 ≠ x14.2 → x12.1 x13.1 + x12.1 x13.2 ≠ x12.2 x14.1 + x12.2 x14.2 ∧ x12.1 x13.1 ^ (2 : ℕ) + x12.1 x13.2 ^ (2 : ℕ) ≠ x12.2 x14.1 ^ (2 : ℕ) + x12.2 x14.2 ^ (2 : ℕ) ∧ Polynomial.eval (↑(x12.1 x13.1) : ℤ) x1 + Polynomial.eval (↑(x12.1 x13.2) : ℤ) x1 ≠ Polynomial.eval (↑(x12.2 x14.1) : ℤ) x1 + Polynomial.eval (↑(x12.2 x14.2) : ℤ) x1 ∧ (x1.natDegree = (4 : ℕ) → ((↑(x12.1 x13.1) : ℤ) - (↑(x12.1 x13.2) : ℤ)) ^ (2 : ℕ) ≠ ((↑(x12.2 x14.1) : ℤ) - (↑(x12.2 x14.2) : ℤ)) ^ (2 : ℕ)) ∧ x12.1 x13.1 * x12.1 x13.2 ≠ x12.2 x14.1 * x12.2 x14.2} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x12 hx12
    rcases Finset.mem_filter.mp hx12 with ⟨hp, _hsum, _hne, hcard, _hlast⟩
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.not_le.mpr
      (Conjectures.Cuts.Task5a8bb75bff7acd6f3d8b6d08_aux.union_image_card_lt_six hx9 x12.1 x12.2
        (Fintype.mem_piFinset.mp h1) (Fintype.mem_piFinset.mp h2)) hcard
  rw [hS, Finset.card_empty]
  simp only [Nat.cast_zero]
  positivity

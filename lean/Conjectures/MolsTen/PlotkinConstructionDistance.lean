import Mathlib

theorem Conjectures.MolsTen.PlotkinConstructionDistance : ∀ (α : Type) [Fintype α] [DecidableEq α] (u u' v v' : α → Bool) (d1 d2 : ℕ), (u ≠ u' → d1 ≤ (Finset.univ.filter (fun i => u i ≠ u' i)).card) → (v ≠ v' → d2 ≤ (Finset.univ.filter (fun i => v i ≠ v' i)).card) → u ≠ u' ∨ v ≠ v' → min (2 * d1) d2 ≤ (Finset.univ.filter (fun i : α ⊕ α => Sum.elim u (fun j => u j != v j) i ≠ Sum.elim u' (fun j => u' j != v' j) i)).card := by
  intro α _ _ u u' v v' d1 d2 hd1 hd2 hne
  classical
  -- distance as indicator sum, split over the two halves
  have hsplit : (Finset.univ.filter (fun i : α ⊕ α =>
        Sum.elim u (fun j => u j != v j) i ≠
        Sum.elim u' (fun j => u' j != v' j) i)).card
      = (Finset.univ.filter (fun i => u i ≠ u' i)).card +
        (Finset.univ.filter (fun i => (u i != v i) ≠ (u' i != v' i))).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Fintype.sum_sum_type]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> rfl
  rw [hsplit]
  by_cases hvv : v = v'
  · -- second half distance equals first half distance
    have huu : u ≠ u' := by
      rcases hne with h | h
      · exact h
      · exact absurd hvv h
    have hsecond : (Finset.univ.filter (fun i => (u i != v i) ≠ (u' i != v' i))).card
        = (Finset.univ.filter (fun i => u i ≠ u' i)).card := by
      subst hvv
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hu : u i <;> cases hu' : u' i <;> cases hv : v i <;> simp_all
    rw [hsecond]
    have h := hd1 huu
    omega
  · -- pointwise: v i ≠ v' i forces a difference in one of the halves
    have hpoint : ∀ i : α, (if v i ≠ v' i then 1 else 0) ≤
        (if u i ≠ u' i then 1 else 0) +
        (if (u i != v i) ≠ (u' i != v' i) then 1 else 0) := by
      intro i
      cases hu : u i <;> cases hu' : u' i <;> cases hv : v i <;>
        cases hv' : v' i <;> simp_all
    have hsum : (Finset.univ.filter (fun i => v i ≠ v' i)).card ≤
        (Finset.univ.filter (fun i => u i ≠ u' i)).card +
        (Finset.univ.filter (fun i => (u i != v i) ≠ (u' i != v' i))).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => hpoint i)
    have h := hd2 hvv
    omega

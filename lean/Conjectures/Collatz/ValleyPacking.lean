import Mathlib



theorem Conjectures.Collatz.ValleyPacking : (by
  classical
  exact (
    let close : ℕ → ℕ → Finset ℕ → Prop := fun m s A =>
      A ⊆ Finset.range m ∧ ∀ i ∈ A, ∀ j ∈ A, i < j →
        j - i ≤ s ∨ m - (j - i) ≤ s
    
    ∀ m s : ℕ, 2 * (s + 1) ≤ m →
    (∀ A : Finset ℕ, close m s A → A.card ≤ s + 1) ∧
    (∃ A : Finset ℕ, close m s A ∧ A.card = s + 1))) := by
  intro close m s hm
  constructor
  · rintro A ⟨sub,c⟩
    by_cases h : A.Nonempty
    · let a := A.min' h
      have pos (x) (hx : x ∈ A) : a ≤ x ∧ x < m ∧ (x-a ≤ s ∨ m-(x-a) ≤ s) := by
        have low : a ≤ x := Finset.min'_le A x hx
        refine ⟨low,Finset.mem_range.mp (sub hx),?_⟩
        rcases low.eq_or_lt with e|e
        · left; omega
        exact c a (A.min'_mem h) x hx e
      let f := fun x => if x-a ≤ s then x-a else x-a-(m-(s+1))
      suffices A.card ≤ (Finset.range (s+1)).card by simpa using this
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        have := pos x hx
        apply Finset.mem_range.mpr
        dsimp [f]
        split <;> omega
      · intro x hx y hy e
        have ux := pos x hx
        have uy := pos y hy
        have xy := c x hx y hy
        have yx := c y hy x hx
        dsimp [f] at e
        split_ifs at e <;> omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · refine ⟨Finset.range (s+1),⟨Finset.range_mono (by omega),?_⟩,Finset.card_range _⟩
    intro i _ j hj _
    have := Finset.mem_range.mp hj
    left
    omega

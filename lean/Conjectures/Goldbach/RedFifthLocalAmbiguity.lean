import Mathlib

theorem Conjectures.Goldbach.RedFifthLocalAmbiguity : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  exact ∀ k : ℕ, 0 < k → ∃ a b : Fin (4*k) → ℕ,
    (∀ i, 2 ≤ a i ∧ a i ≤ 4 ∧ 1 ≤ b i ∧ b i ≤ 4 ∧ a i % 2 = b i % 2) ∧
    (∑ i, a i) = (∑ i, b i) ∧ (Finset.univ.filter fun i => b i = 1).card = k ∧
    (Finset.univ.filter fun i => a i = 3).card = 2*k) := by
  intro _Ev k _hk
  let a : Fin (4 * k) → ℕ := fun i => if i.1 < 2 * k then 3 else 2
  let b : Fin (4 * k) → ℕ := fun i =>
    if i.1 < k then 1 else if i.1 < 2 * k then 3 else if i.1 < 3 * k then 2 else 4
  have hcard : ∀ m ≤ 4 * k, (Finset.univ.filter fun i : Fin (4 * k) => i.1 < m).card = m := by
    intro m hm
    calc (Finset.univ.filter fun i : Fin (4 * k) => i.1 < m).card
        = (Finset.range m).card := by
          apply Finset.card_bij (fun i _ => i.1)
          · intro i hi; simp at hi ⊢; exact hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj; simp at hj
            exact ⟨⟨j, lt_of_lt_of_le hj hm⟩, by simp [hj], rfl⟩
      _ = m := Finset.card_range m
  have hcard_tail : (Finset.univ.filter fun i : Fin (4 * k) => 3 * k ≤ i.1).card = k := by
    have hcomp : (Finset.univ.filter fun i : Fin (4 * k) => i.1 < 3 * k).card +
        (Finset.univ.filter fun i : Fin (4 * k) => 3 * k ≤ i.1).card =
        (Finset.univ : Finset (Fin (4 * k))).card := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (4 * k))))
        (p := fun i : Fin (4 * k) => i.1 < 3 * k)
      simpa [not_lt] using this
    rw [hcard (3 * k) (by omega), Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp [a, b]; split_ifs <;> omega
  · have hpt : ∀ i : Fin (4 * k),
        b i + (if i.1 < k then 2 else 0) = a i + (if 3 * k ≤ i.1 then 2 else 0) := by
      intro i; dsimp [a, b]; split_ifs <;> omega
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (4 * k)))) rfl (fun i _ => hpt i)
    simp [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero] at hsum
    rw [hcard k (by omega), hcard_tail] at hsum
    omega
  · have : (Finset.univ.filter fun i : Fin (4 * k) => b i = 1) =
        (Finset.univ.filter fun i : Fin (4 * k) => i.1 < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]; split_ifs <;> omega
    rw [this, hcard k (by omega)]
  · have : (Finset.univ.filter fun i : Fin (4 * k) => a i = 3) =
        (Finset.univ.filter fun i : Fin (4 * k) => i.1 < 2 * k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a]; split_ifs <;> omega
    rw [this, hcard (2 * k) (by omega)]

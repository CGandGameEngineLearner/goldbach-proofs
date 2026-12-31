import Mathlib

theorem Conjectures.SteinerFourFiveTwentyOne.LinkTriangleBudget : (by
    classical
    exact
      ∀ X : Finset (Fin 21), X.card = 16 → ∀ H R : Finset (Finset (Fin 21)), H ⊆ X.powersetCard 2 →
      R ⊆ X.powersetCard 3 → (∀ e ∈ X.powersetCard 2,
        (R.filter (fun T => e ⊆ T)).card = if e ∈ H then 0 else 1) →
      H.card = 24 → R.card = 32) := by
  classical
  intro X hx H R hs hr h hH
  let E := X.powersetCard 2
  have hc : E.card = 120 := by unfold E; rw [Finset.card_powersetCard,hx]; decide
  have he (T : Finset (Fin 21)) (ht : T ∈ R) : (E.filter fun e => e ⊆ T).card = 3 := by
    obtain ⟨htx,hct⟩ := Finset.mem_powersetCard.mp (hr ht)
    have heq : (E.filter fun e => e ⊆ T) = T.powersetCard 2 := by
      ext e
      simp only [E,Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans htx,h.2⟩,h.1⟩⟩
    rw [heq,Finset.card_powersetCard,hct]
    decide
  have hc' : (∑ e ∈ E, ∑ T ∈ R, if e ⊆ T then 1 else 0) = R.card * 3 := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_boole,Nat.cast_id]
    rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul]
  have hh : (∑ e ∈ E, ∑ T ∈ R, if e ⊆ T then 1 else 0) + H.card = E.card := by
    have heq : E.filter (fun e => e ∈ H) = H := Finset.filter_mem_eq_of_subset hs
    have hh' : H.card = ∑ e ∈ E, if e ∈ H then 1 else 0 := by simp only [Finset.sum_boole,Nat.cast_id,heq]
    rw [hh',← Finset.sum_add_distrib]
    apply Eq.trans (b := ∑ _e ∈ E, 1)
    · apply Finset.sum_congr rfl
      intro e hm
      simp only [Finset.sum_boole,Nat.cast_id,h e hm]
      split <;> rfl
    simp
  omega


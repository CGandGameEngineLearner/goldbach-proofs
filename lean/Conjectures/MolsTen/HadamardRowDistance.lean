import Mathlib

theorem Conjectures.MolsTen.HadamardRowDistance : ∀ (n : ℕ) (u v : Fin n → ℤ), (∀ i, u i = 1 ∨ u i = -1) → (∀ i, v i = 1 ∨ v i = -1) → ∑ i, u i * v i = 0 → 2 * (Finset.univ.filter (fun i => u i ≠ v i)).card = n := by
  intro n u v hu hv hsum
  classical
  set D := Finset.univ.filter (fun i => u i ≠ v i) with hD
  set E := Finset.univ.filter (fun i => u i = v i) with hE
  have htermD : ∀ i ∈ D, u i * v i = -1 := by
    intro i hi
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;>
      rw [h1, h2] at hi ⊢ <;> first
        | (exfalso; exact hi rfl)
        | norm_num
  have htermE : ∀ i ∈ E, u i * v i = 1 := by
    intro i hi
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hu i with h1 | h1 <;> rw [h1] at hi ⊢ <;> rw [← hi] <;> norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => u i = v i) (fun i => u i * v i)
  have hD' : Finset.univ.filter (fun i => ¬u i = v i) = D := rfl
  rw [hD'] at hsplit
  have hsumE : ∑ i ∈ E, u i * v i = E.card := by
    rw [Finset.sum_congr rfl htermE]
    simp
  have hsumD : ∑ i ∈ D, u i * v i = -(D.card : ℤ) := by
    rw [Finset.sum_congr rfl htermD]
    simp
  have hcard : E.card + D.card = n := by
    have h : (Finset.univ.filter (fun i => u i = v i)).card
        + (Finset.univ.filter (fun i => ¬u i = v i)).card
        = Finset.univ.card :=
      Finset.card_filter_add_card_filter_not _
    rw [hD', Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hsum' : (E.card : ℤ) - D.card = 0 := by
    have := hsplit
    rw [hsum] at this
    rw [hsumE, hsumD] at this
    linarith
  have hDcard : (D.card : ℤ) * 2 = n := by
    have hc : (E.card : ℤ) + D.card = n := by exact_mod_cast hcard
    linarith
  have : D.card * 2 = n := by exact_mod_cast hDcard
  omega

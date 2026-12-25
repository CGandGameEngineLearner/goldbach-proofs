import Mathlib

theorem Conjectures.MolsTen.SingletonCodeBound : ∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) (s : Finset (Fin n)) (C : Finset (Fin n → α)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → n - s.card < (Finset.univ.filter (fun i => x i ≠ y i)).card) → C.card ≤ Fintype.card α ^ s.card := by
  intro α _ _ n s C hC
  classical
  set proj : (Fin n → α) → (s → α) := fun x i => x i.val with hproj
  have hinj : Set.InjOn proj C := by
    intro x hx y hy hxy
    by_contra hne
    have hdist := hC x hx y hy hne
    have hsub : Finset.univ.filter (fun i => x i ≠ y i) ⊆ sᶜ := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_compl]
      intro his
      exact hi (by
        have h := congrFun hxy ⟨i, his⟩
        simpa [hproj] using h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_compl, Fintype.card_fin] at hcard
    omega
  have h1 : C.card = (C.image proj).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h2 : (C.image proj).card ≤ Fintype.card (s → α) := by
    calc (C.image proj).card ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card (s → α) := Finset.card_univ
  have h3 : Fintype.card (s → α) = Fintype.card α ^ s.card := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_coe]
  omega

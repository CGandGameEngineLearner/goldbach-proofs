import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayDerivedStrength : ∀ (ι α : Type) [DecidableEq ι] [DecidableEq α] (C : Finset (ι → α)) (t m : ℕ), (∀ S : Finset ι, S.card = t → ∀ p : ι → α, (C.filter (fun x => ∀ i ∈ S, x i = p i)).card = m) → ∀ (c₀ : ι) (a : α) (T : Finset ι), c₀ ∉ T → T.card + 1 = t → ∀ p : ι → α, (C.filter (fun x => x c₀ = a ∧ ∀ i ∈ T, x i = p i)).card = m := by
  intro ι α _ _ C t m h c₀ a T hc₀ hT p
  have hcard : (insert c₀ T).card = t := by
    rw [Finset.card_insert_of_notMem hc₀]
    omega
  have hmain := h (insert c₀ T) hcard (Function.update p c₀ a)
  have hfilter : C.filter (fun x => ∀ i ∈ insert c₀ T,
        x i = Function.update p c₀ a i)
      = C.filter (fun x => x c₀ = a ∧ ∀ i ∈ T, x i = p i) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro hx
      constructor
      · have := hx c₀ (Finset.mem_insert_self c₀ T)
        rwa [Function.update_self] at this
      · intro i hi
        have hne : i ≠ c₀ := fun he => hc₀ (he ▸ hi)
        have := hx i (Finset.mem_insert_of_mem hi)
        rwa [Function.update_of_ne hne] at this
    · intro hx i hi
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · rw [Function.update_self]
        exact hx.1
      · have hne : i ≠ c₀ := fun he => hc₀ (he ▸ hiT)
        rw [Function.update_of_ne hne]
        exact hx.2 i hiT
  rw [hfilter] at hmain
  exact hmain

import Mathlib

theorem Conjectures.MolsTen.LatinSymbolCount : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → ∀ s : ι, (Finset.univ.filter (fun p : ι × ι => X p.1 p.2 = s)).card = Fintype.card ι := by
  intro ι _ _ X hXr hXc s
  have hex : ∀ r : ι, ∃ c : ι, X r c = s := by
    intro r
    exact Finite.injective_iff_surjective.mp (fun c₁ c₂ h => hXr r c₁ c₂ h) s
  choose colOf hcol using hex
  have hset : Finset.univ.filter (fun p : ι × ι => X p.1 p.2 = s)
      = Finset.univ.image (fun r : ι => (r, colOf r)) := by
    ext ⟨r, c'⟩
    constructor
    · intro h
      have hX : X r c' = s := (Finset.mem_filter.mp h).2
      apply Finset.mem_image.mpr
      refine ⟨r, Finset.mem_univ r, ?_⟩
      have hcc : colOf r = c' := hXr r (colOf r) c' (by rw [hcol r, hX])
      exact Prod.ext rfl hcc
    · intro h
      obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : r' = r := congrArg Prod.fst hr'
      have h2 : colOf r' = c' := congrArg Prod.snd hr'
      rw [← h2, ← h1]
      exact hcol r'
  rw [hset, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro a b h
    exact congrArg Prod.fst h

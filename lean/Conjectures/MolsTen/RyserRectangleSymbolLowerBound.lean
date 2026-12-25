import Mathlib



theorem Conjectures.MolsTen.RyserRectangleSymbolLowerBound : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R C : Finset ι) (s : ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → R.card + C.card ≤ ((R ×ˢ C).filter (fun p => X p.1 p.2 = s)).card + Fintype.card ι) := by
  intro ι _ _ X R C s hrow hcol
  have hex (r : ι) : ∃ c, X r c = s :=
    (Finite.injective_iff_surjective.mp (show Function.Injective (X r) from
      fun _ _ h => hrow r _ _ h)) s
  choose f hf using hex
  have hi : Function.Injective f := fun a b hab =>
    hcol a b (f b) ((congrArg (X a) hab.symm).trans ((hf a).trans (hf b).symm))
  have h₁ : ((R.image f) ∪ C).card ≤ Fintype.card ι := Finset.card_le_univ _
  have h₂ : ((R.image f) ∩ C).card ≤ ((R ×ˢ C).filter (fun p => X p.1 p.2 = s)).card := by
    apply Finset.card_le_card_of_surjOn Prod.snd
    intro c hc
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(r, f r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr, hb⟩, hf r⟩, rfl⟩
  have h := Finset.card_union_add_card_inter (R.image f) C
  rw [Finset.card_image_of_injective _ hi] at h
  omega

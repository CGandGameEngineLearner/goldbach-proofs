import Mathlib



theorem Conjectures.MolsTen.CommonSubsquareOrthogonalRestriction : (∀ (ι : Type) [DecidableEq ι] (X Y : ι → ι → ι) (A : Finset ι), (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → (∀ r ∈ A, ∀ c ∈ A, X r c ∈ A) → (∀ r ∈ A, ∀ c ∈ A, Y r c ∈ A) → ∀ a ∈ A, ∀ b ∈ A, ∃ r ∈ A, ∃ c ∈ A, X r c = a ∧ Y r c = b) := by
  intro ι _ X Y A h x y a ha b hb
  let g (p : A × A) : A × A :=
    (⟨X p.1 p.2,x _ p.1.2 _ p.2.2⟩, ⟨Y p.1 p.2,y _ p.1.2 _ p.2.2⟩)
  have inj : Function.Injective g := by
    intro p q he
    obtain ⟨r,c⟩ := h _ _ _ _ (congrArg (fun z : A × A => z.1.val) he)
      (congrArg (fun z : A × A => z.2.val) he)
    exact Prod.ext (Subtype.ext r) (Subtype.ext c)
  obtain ⟨p,hp⟩ := Finite.surjective_of_injective inj (⟨a,ha⟩,⟨b,hb⟩)
  exact ⟨p.1,p.1.2,p.2,p.2.2,congrArg (fun z : A × A => z.1.val) hp,
    congrArg (fun z : A × A => z.2.val) hp⟩

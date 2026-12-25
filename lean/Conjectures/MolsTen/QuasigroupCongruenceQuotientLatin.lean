import Mathlib

theorem Conjectures.MolsTen.QuasigroupCongruenceQuotientLatin : ∀ (ι : Type) [Fintype ι] (X : ι → ι → ι) (s : Setoid ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ a a' b b' : ι, s.r a a' → s.r b b' → s.r (X a b) (X a' b')) → ∃ Y : Quotient s → Quotient s → Quotient s, (∀ a b : ι, Y (Quotient.mk s a) (Quotient.mk s b) = Quotient.mk s (X a b)) ∧ (∀ r c₁ c₂ : Quotient s, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : Quotient s, Y r₁ c = Y r₂ c → r₁ = r₂) := by
  intro ι _ X s hXr hXc hcong
  letI : Setoid ι := s
  haveI : Finite (Quotient s) :=
    Finite.of_surjective (fun a : ι => (⟦a⟧ : Quotient s)) (fun q => Quotient.exists_rep q)
  set Y : Quotient s → Quotient s → Quotient s :=
    Quotient.lift₂ (fun a b => (⟦X a b⟧ : Quotient s)) (by
      intro a b a' b' ha hb
      apply Quotient.sound
      exact hcong a a' b b' ha hb) with hYdef
  have hYeq : ∀ a b : ι, Y ⟦a⟧ ⟦b⟧ = ⟦X a b⟧ := fun a b => rfl
  have hrow_surj : ∀ q : Quotient s, Function.Surjective (Y q) := by
    intro q z
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨t, rfl⟩ := Quotient.exists_rep z
    obtain ⟨b, hb⟩ : ∃ b : ι, X a b = t :=
      Finite.injective_iff_surjective.mp (fun c₁ c₂ h => hXr a c₁ c₂ h) t
    exact ⟨⟦b⟧, by rw [hYeq a b, hb]⟩
  have hcol_surj : ∀ q : Quotient s, Function.Surjective (fun r => Y r q) := by
    intro q z
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    obtain ⟨t, rfl⟩ := Quotient.exists_rep z
    obtain ⟨b, hb⟩ : ∃ b : ι, X b a = t :=
      Finite.injective_iff_surjective.mp (fun r₁ r₂ h => hXc r₁ r₂ a h) t
    exact ⟨⟦b⟧, by show Y ⟦b⟧ ⟦a⟧ = ⟦t⟧; rw [hYeq b a, hb]⟩
  refine ⟨Y, hYeq, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact Finite.injective_iff_surjective.mpr (hrow_surj r) h
  · intro r₁ r₂ c h
    exact Finite.injective_iff_surjective.mpr (hcol_surj c) h

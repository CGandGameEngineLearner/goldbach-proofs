import Mathlib

theorem Conjectures.MolsTen.ParatopyConjugatePair : ∀ (ι : Type) [Fintype ι] (X Y : ι → ι → ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) → (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → ∃ R Z : ι → ι → ι, (∀ s c : ι, X (R s c) c = s) ∧ (∀ s c : ι, Z s c = Y (R s c) c) ∧ (∀ s c₁ c₂ : ι, R s c₁ = R s c₂ → c₁ = c₂) ∧ (∀ s₁ s₂ c : ι, R s₁ c = R s₂ c → s₁ = s₂) ∧ (∀ s c₁ c₂ : ι, Z s c₁ = Z s c₂ → c₁ = c₂) ∧ (∀ s₁ s₂ c : ι, Z s₁ c = Z s₂ c → s₁ = s₂) ∧ (∀ s₁ c₁ s₂ c₂ : ι, R s₁ c₁ = R s₂ c₂ → Z s₁ c₁ = Z s₂ c₂ → s₁ = s₂ ∧ c₁ = c₂) := by
  intro ι _ X Y hXr hXc hYr hYc hO
  have hex : ∀ s c : ι, ∃ r : ι, X r c = s := by
    intro s c
    have hsurj : Function.Surjective (fun r => X r c) :=
      Finite.injective_iff_surjective.mp (fun r₁ r₂ h => hXc r₁ r₂ c h)
    exact hsurj s
  choose R hR using hex
  refine ⟨R, fun s c => Y (R s c) c, hR, fun s c => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro s c₁ c₂ h
    apply hXr (R s c₁) c₁ c₂
    rw [hR s c₁, h, hR s c₂]
  · intro s₁ s₂ c h
    have h₁ := hR s₁ c
    rw [h, hR s₂ c] at h₁
    exact h₁.symm
  · intro s c₁ c₂ h
    exact (hO (R s c₁) c₁ (R s c₂) c₂ (by rw [hR s c₁, hR s c₂]) h).2
  · intro s₁ s₂ c h
    have hr : R s₁ c = R s₂ c := hYc (R s₁ c) (R s₂ c) c h
    have h₁ := hR s₁ c
    rw [hr, hR s₂ c] at h₁
    exact h₁.symm
  · intro s₁ c₁ s₂ c₂ hR' hZ'
    change Y (R s₁ c₁) c₁ = Y (R s₂ c₂) c₂ at hZ'
    rw [← hR'] at hZ'
    have hc : c₁ = c₂ := hYr (R s₁ c₁) c₁ c₂ hZ'
    have h₁ := hR s₁ c₁
    rw [hR', hc, hR s₂ c₂] at h₁
    exact ⟨h₁.symm, hc⟩

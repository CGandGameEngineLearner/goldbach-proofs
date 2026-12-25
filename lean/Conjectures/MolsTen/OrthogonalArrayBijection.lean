import Mathlib

theorem Conjectures.MolsTen.OrthogonalArrayBijection : ∀ (ι : Type) [Fintype ι] (X Y : ι → ι → ι), ((∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) ↔ (Function.Bijective (fun p : ι × ι => (p.1, p.2)) ∧ Function.Bijective (fun p : ι × ι => (p.1, X p.1 p.2)) ∧ Function.Bijective (fun p : ι × ι => (p.1, Y p.1 p.2)) ∧ Function.Bijective (fun p : ι × ι => (p.2, X p.1 p.2)) ∧ Function.Bijective (fun p : ι × ι => (p.2, Y p.1 p.2)) ∧ Function.Bijective (fun p : ι × ι => (X p.1 p.2, Y p.1 p.2))) := by
  intro ι _ X Y
  constructor
  · rintro ⟨hXr, hXc, hYr, hYc, hO⟩
    have key : ∀ f : ι × ι → ι × ι, Function.Injective f → Function.Bijective f :=
      fun f hf => Finite.injective_iff_bijective.mp hf
    refine ⟨key _ ?_, key _ ?_, key _ ?_, key _ ?_, key _ ?_, key _ ?_⟩
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (hXr r₂ c₁ c₂ (by rw [h.1] at h; exact h.2))
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (hYr r₂ c₁ c₂ (by rw [h.1] at h; exact h.2))
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hXc r₁ r₂ c₂ (by rw [h.1] at h; exact h.2)) h.1
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hYc r₁ r₂ c₂ (by rw [h.1] at h; exact h.2)) h.1
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hr, hc⟩ := hO r₁ c₁ r₂ c₂ h.1 h.2
      exact Prod.ext hr hc
  · rintro ⟨-, hrX, hrY, hcX, hcY, hXY⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r c₁ c₂ h
      have := hrX.injective (a₁ := (r, c₁)) (a₂ := (r, c₂)) (Prod.ext rfl h)
      exact congrArg Prod.snd this
    · intro r₁ r₂ c h
      have := hcX.injective (a₁ := (r₁, c)) (a₂ := (r₂, c)) (Prod.ext rfl h)
      exact congrArg Prod.fst this
    · intro r c₁ c₂ h
      have := hrY.injective (a₁ := (r, c₁)) (a₂ := (r, c₂)) (Prod.ext rfl h)
      exact congrArg Prod.snd this
    · intro r₁ r₂ c h
      have := hcY.injective (a₁ := (r₁, c)) (a₂ := (r₂, c)) (Prod.ext rfl h)
      exact congrArg Prod.fst this
    · intro r₁ c₁ r₂ c₂ h₁ h₂
      have := hXY.injective (a₁ := (r₁, c₁)) (a₂ := (r₂, c₂)) (Prod.ext h₁ h₂)
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

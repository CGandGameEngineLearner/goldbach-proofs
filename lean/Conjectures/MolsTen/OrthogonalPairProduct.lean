import Mathlib

theorem Conjectures.MolsTen.OrthogonalPairProduct : (∀ m n : ℕ, (∃ X Y : Fin m → Fin m → Fin m, (∀ r c₁ c₂, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) → (∃ U V : Fin n → Fin n → Fin n, (∀ r c₁ c₂, U r c₁ = U r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, U r₁ c = U r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, V r c₁ = V r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, V r₁ c = V r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, U r₁ c₁ = U r₂ c₂ → V r₁ c₁ = V r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) → (∃ P Q : (Fin m × Fin n) → (Fin m × Fin n) → (Fin m × Fin n), (∀ r c₁ c₂, P r c₁ = P r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, P r₁ c = P r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Q r c₁ = Q r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Q r₁ c = Q r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, P r₁ c₁ = P r₂ c₂ → Q r₁ c₁ = Q r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂))) := by
  intro m n h₁ h₂
  obtain ⟨X, Y, hXr, hXc, hYr, hYc, hXY⟩ := h₁
  obtain ⟨U, V, hUr, hUc, hVr, hVc, hUV⟩ := h₂
  refine ⟨fun r c => (X r.1 c.1, U r.2 c.2), fun r c => (Y r.1 c.1, V r.2 c.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact Prod.ext_iff.mpr ⟨hXr r.1 c₁.1 c₂.1 (congrArg Prod.fst h), hUr r.2 c₁.2 c₂.2 (congrArg Prod.snd h)⟩
  · intro r₁ r₂ c h
    exact Prod.ext_iff.mpr ⟨hXc r₁.1 r₂.1 c.1 (congrArg Prod.fst h), hUc r₁.2 r₂.2 c.2 (congrArg Prod.snd h)⟩
  · intro r c₁ c₂ h
    exact Prod.ext_iff.mpr ⟨hYr r.1 c₁.1 c₂.1 (congrArg Prod.fst h), hVr r.2 c₁.2 c₂.2 (congrArg Prod.snd h)⟩
  · intro r₁ r₂ c h
    exact Prod.ext_iff.mpr ⟨hYc r₁.1 r₂.1 c.1 (congrArg Prod.fst h), hVc r₁.2 r₂.2 c.2 (congrArg Prod.snd h)⟩
  · intro r₁ c₁ r₂ c₂ hP hQ
    obtain ⟨hr₁, hc₁⟩ := hXY r₁.1 c₁.1 r₂.1 c₂.1 (congrArg Prod.fst hP) (congrArg Prod.fst hQ)
    obtain ⟨hr₂, hc₂⟩ := hUV r₁.2 c₁.2 r₂.2 c₂.2 (congrArg Prod.snd hP) (congrArg Prod.snd hQ)
    exact ⟨Prod.ext_iff.mpr ⟨hr₁, hr₂⟩, Prod.ext_iff.mpr ⟨hc₁, hc₂⟩⟩

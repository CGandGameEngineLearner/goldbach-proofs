import Mathlib

theorem Conjectures.MolsTen.LatinReducedNormalization : ∀ (ι : Type) [Fintype ι] (X : ι → ι → ι) (e : ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → ∃ ρ κ : ι → ι, (∀ a b : ι, ρ a = ρ b → a = b) ∧ (∀ a b : ι, κ a = κ b → a = b) ∧ (∀ j : ι, X (ρ e) (κ j) = j) ∧ (∀ i : ι, X (ρ i) (κ e) = i) := by
  intro ι _ X e hXr hXc
  have hκex : ∀ j : ι, ∃ c : ι, X e c = j := by
    intro j
    exact Finite.injective_iff_surjective.mp (fun c₁ c₂ h => hXr e c₁ c₂ h) j
  choose κ hκ using hκex
  have hρex : ∀ i : ι, ∃ r : ι, X r (κ e) = i := by
    intro i
    exact Finite.injective_iff_surjective.mp (fun r₁ r₂ h => hXc r₁ r₂ (κ e) h) i
  choose ρ hρ using hρex
  have hρe : ρ e = e := by
    apply hXc (ρ e) e (κ e)
    rw [hρ e, hκ e]
  refine ⟨ρ, κ, ?_, ?_, ?_, hρ⟩
  · intro a b h
    have h2 : X (ρ a) (κ e) = X (ρ b) (κ e) := by rw [h]
    rw [hρ a, hρ b] at h2
    exact h2
  · intro a b h
    have h2 : X e (κ a) = X e (κ b) := by rw [h]
    rw [hκ a, hκ b] at h2
    exact h2
  · intro j
    rw [hρe]
    exact hκ j

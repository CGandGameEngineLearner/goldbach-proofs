import Mathlib

theorem Conjectures.MolsTen.SteinerQuasigroupLatin : ∀ (ι : Type) [Fintype ι] (X : ι → ι → ι), (∀ x : ι, X x x = x) → (∀ x y : ι, X x y = X y x) → (∀ x y : ι, X x (X x y) = y) → (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ x y : ι, x ≠ y → X x y ≠ x ∧ X x y ≠ y ∧ X (X x y) x = y ∧ X (X x y) y = x) := by
  intro ι _ X hidem hcomm hS
  have hrow_inj : ∀ r : ι, Function.Injective (X r) := by
    intro r c₁ c₂ h
    have h2 : X r (X r c₁) = X r (X r c₂) := by rw [h]
    rw [hS r c₁, hS r c₂] at h2
    exact h2
  have hcol_inj : ∀ c : ι, Function.Injective (fun r => X r c) := by
    intro c r₁ r₂ h
    apply hrow_inj c
    show X c r₁ = X c r₂
    rw [hcomm c r₁, hcomm c r₂]
    exact h
  refine ⟨fun r c₁ c₂ h => hrow_inj r h, fun r₁ r₂ c h => hcol_inj c h, ?_⟩
  intro x y hxy
  have hclosure₁ : X (X x y) x = y := by
    rw [hcomm (X x y) x]
    exact hS x y
  have hclosure₂ : X (X x y) y = x := by
    rw [hcomm (X x y) y, hcomm x y]
    exact hS y x
  refine ⟨?_, ?_, hclosure₁, hclosure₂⟩
  · intro h
    rw [h, hidem x] at hclosure₁
    exact hxy hclosure₁
  · intro h
    rw [h, hidem y] at hclosure₂
    exact hxy hclosure₂.symm

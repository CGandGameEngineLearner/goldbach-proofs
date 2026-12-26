import Mathlib

/-- Volume 3 (joint-spectrum), step J4: two lifts `a`, `b` of the same conjugation
action on the image `ρ '' G` agree iff `b⁻¹ * a` centralizes every `ρ g`.
Manuscript: papers/function-field-ramanujan-and-reciprocity/03-joint-spectrum/paper.md (fixed rev 9eae387). -/
theorem Conjectures.Langlands.ExtensionDefect : (by
  classical
  exact ∀ (G H : Type) [Group G] [Group H] (ρ : G →* H) (a b : H), ((∀ g, a*ρ g*a⁻¹=b*ρ g*b⁻¹) ↔ ∀ g, Commute (b⁻¹*a) (ρ g))) := by
  classical
  intro G H _ _ ρ a b
  constructor
  · intro h g
    have hg : a * ρ g * a⁻¹ = b * ρ g * b⁻¹ := h g
    rw [Commute]
    have key : (b⁻¹ * a) * ρ g * (b⁻¹ * a)⁻¹ = ρ g := by
      have h2 : (b⁻¹ * a) * ρ g * (b⁻¹ * a)⁻¹ = b⁻¹ * (a * ρ g * a⁻¹) * b := by
        group
      rw [h2, hg]
      group
    calc (b⁻¹ * a) * ρ g = ((b⁻¹ * a) * ρ g * (b⁻¹ * a)⁻¹) * (b⁻¹ * a) := by group
      _ = ρ g * (b⁻¹ * a) := by rw [key]
  · intro h g
    have hg : (b⁻¹ * a) * ρ g = ρ g * (b⁻¹ * a) := (h g).eq
    have key : b⁻¹ * (a * ρ g * a⁻¹) * b = ρ g := by
      have h2 : b⁻¹ * (a * ρ g * a⁻¹) * b = (b⁻¹ * a) * ρ g * (b⁻¹ * a)⁻¹ := by
        group
      rw [h2]
      calc (b⁻¹ * a) * ρ g * (b⁻¹ * a)⁻¹ = (ρ g * (b⁻¹ * a)) * (b⁻¹ * a)⁻¹ := by rw [hg]
        _ = ρ g := by group
    calc a * ρ g * a⁻¹ = b * (b⁻¹ * (a * ρ g * a⁻¹) * b) * b⁻¹ := by group
      _ = b * ρ g * b⁻¹ := by rw [key]

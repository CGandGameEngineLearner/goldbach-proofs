import Mathlib

theorem Conjectures.GeneralizedRamanujan.CentralTestFunction : (by
  classical
  exact ∀ (G : Type) [Group G] (C J : Subgroup G) (ω : C →* ℂˣ) (η : J →* ℂˣ), (∀ c : C, ∀ j : J, c.val=j.val → ω c=η j) → ∃ f : G → ℂ, f 1=1 ∧ (∀ x, (f x ≠ 0 ↔ ∃ c : C, ∃ j : J, x=c.val*j.val)) ∧ ∀ (c : C) (x : G) (j : J), f (c.val*x*j.val)=(ω c:ℂ)*f x*(η j:ℂ)) := by
  classical
  intro G _ C J ω η hcompat
  let P (x : G) : Prop := ∃ c : C, ∃ j : J, x = c.val * j.val
  let f (x : G) : ℂ := if h : P x then (ω h.choose : ℂ) * (η h.choose_spec.choose : ℂ) else 0
  have hwd : ∀ (c₁ c₂ : C) (j₁ j₂ : J), c₁.val * j₁.val = c₂.val * j₂.val →
      (ω c₁ : ℂ) * (η j₁ : ℂ) = (ω c₂ : ℂ) * (η j₂ : ℂ) := by
    intro c₁ c₂ j₁ j₂ heq
    have hval : (c₂⁻¹ * c₁).val = (j₂ * j₁⁻¹).val := by
      change c₂.val⁻¹ * c₁.val = j₂.val * j₁.val⁻¹
      have h1 : c₁.val = c₂.val * j₂.val * j₁.val⁻¹ := eq_mul_inv_of_mul_eq heq
      rw [h1]
      group
    have hωη : ω (c₂⁻¹ * c₁) = η (j₂ * j₁⁻¹) := hcompat (c₂⁻¹ * c₁) (j₂ * j₁⁻¹) hval
    have hunit : ω c₁ * η j₁ = ω c₂ * η j₂ := by
      rw [map_mul, map_inv, map_mul, map_inv] at hωη
      calc ω c₁ * η j₁
          = ω c₂ * ((ω c₂)⁻¹ * ω c₁) * η j₁ := by group
        _ = ω c₂ * (η j₂ * (η j₁)⁻¹) * η j₁ := by rw [hωη]
        _ = ω c₂ * η j₂ := by group
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) hunit
    simpa [Units.val_mul] using h
  have hfeq : ∀ (x : G) (c : C) (j : J), x = c.val * j.val → f x = (ω c : ℂ) * (η j : ℂ) := by
    intro x c j hx
    have hP : P x := ⟨c, j, hx⟩
    dsimp [f]
    rw [dif_pos hP]
    exact hwd hP.choose c hP.choose_spec.choose j (by rw [← hP.choose_spec.choose_spec, hx])
  refine ⟨f, ?_, ?_, ?_⟩
  · have h1 := hfeq 1 1 1 (by simp)
    simpa using h1
  · intro x
    constructor
    · intro hne
      by_contra hnot
      have : f x = 0 := by
        dsimp [f]
        exact dif_neg hnot
      exact hne this
    · rintro ⟨c, j, hx⟩
      rw [hfeq x c j hx]
      exact mul_ne_zero (Units.ne_zero (ω c)) (Units.ne_zero (η j))
  · intro c x j
    by_cases hP : P x
    · rcases hP with ⟨c₀, j₀, hx⟩
      have hcxj : c.val * x * j.val = (c * c₀).val * (j₀ * j).val := by
        rw [hx]
        change c.val * (c₀.val * j₀.val) * j.val = (c.val * c₀.val) * (j₀.val * j.val)
        group
      rw [hfeq (c.val * x * j.val) (c * c₀) (j₀ * j) hcxj, hfeq x c₀ j₀ hx]
      simp only [map_mul, Units.val_mul]
      ring
    · have hnot : ¬ P (c.val * x * j.val) := by
        rintro ⟨c₁, j₁, heq⟩
        apply hP
        refine ⟨c⁻¹ * c₁, j₁ * j⁻¹, ?_⟩
        change x = (c.val⁻¹ * c₁.val) * (j₁.val * j.val⁻¹)
        have : x = c.val⁻¹ * (c.val * x * j.val) * j.val⁻¹ := by group
        rw [this, heq]
        group
      have hf1 : f x = 0 := by dsimp [f]; exact dif_neg hP
      have hf2 : f (c.val * x * j.val) = 0 := by dsimp [f]; exact dif_neg hnot
      rw [hf1, hf2]
      ring

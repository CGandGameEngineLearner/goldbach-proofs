import Mathlib

theorem Conjectures.MolsTen.PrimeAffinePlane : ∀ (p : ℕ) [NeZero p], Nat.Prime p → ∀ a b u v : ZMod p, a ≠ b → (∃! x : ZMod p, a * x + u = b * x + v) ∧ (u ≠ v → ∀ x : ZMod p, a * x + u ≠ a * x + v) ∧ (∀ x y : ZMod p, ∃! w : ZMod p, y = a * x + w) := by
  intro p _ hp a b u v hab
  haveI : Fact p.Prime := ⟨hp⟩
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(a - b)⁻¹ * (v - u), ?_, ?_⟩
    · have hmul : (a - b) * ((a - b)⁻¹ * (v - u)) = v - u := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      linear_combination hmul
    · intro y hy
      have hmul : (a - b) * y = v - u := by linear_combination hy
      have hmul2 : (a - b) * y = (a - b) * ((a - b)⁻¹ * (v - u)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        exact hmul
      exact mul_left_cancel₀ hne hmul2
  · intro huv x hx
    exact huv (add_left_cancel hx)
  · intro x y
    refine ⟨y - a * x, by ring, ?_⟩
    intro w hw
    linear_combination -hw

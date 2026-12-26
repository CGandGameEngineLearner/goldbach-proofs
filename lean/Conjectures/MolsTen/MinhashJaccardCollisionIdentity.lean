import Mathlib

theorem Conjectures.MolsTen.MinhashJaccardCollisionIdentity : (∀ (a b : ℝ), 0 ≤ a → a ≤ b → 0 < b → 0 ≤ a / b ∧ a / b ≤ 1 ∧ a / b + (b - a) / b = 1) := by
  intro a b h k p
  refine ⟨div_nonneg h p.le, (div_le_one p).mpr k, ?_⟩
  rw [← add_div, show a + (b - a) = b by ring, div_self p.ne']

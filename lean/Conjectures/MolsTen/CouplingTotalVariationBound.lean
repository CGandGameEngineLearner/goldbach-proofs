import Mathlib

theorem Conjectures.MolsTen.CouplingTotalVariationBound : ∀ (n : ℕ) (π : Fin n → Fin n → ℝ) (p q : Fin n → ℝ), (∀ x y, 0 ≤ π x y) → (∀ x, ∑ y, π x y = p x) → (∀ y, ∑ x, π x y = q y) → ∑ x, |p x - q x| ≤ 2 * ∑ x, ∑ y, (if x = y then 0 else π x y) := by
  intro n π p q hπ hp hq
  have hpoint : ∀ x, |p x - q x|
      ≤ ∑ y, ((if x = y then 0 else π x y) + (if y = x then 0 else π y x)) := by
    intro x
    have heq : p x - q x = ∑ y, (π x y - π y x) := by
      rw [← hp x, ← hq x, Finset.sum_sub_distrib]
    rw [heq]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : ¬ y = x := fun h => hxy h.symm
      rw [if_neg hxy, if_neg hyx]
      exact abs_le.mpr ⟨by linarith [hπ x y, hπ y x],
        by linarith [hπ x y, hπ y x]⟩
  calc ∑ x, |p x - q x|
      ≤ ∑ x, ∑ y, ((if x = y then 0 else π x y) + (if y = x then 0 else π y x)) :=
        Finset.sum_le_sum fun x _ => hpoint x
    _ = 2 * ∑ x, ∑ y, (if x = y then 0 else π x y) := by
        simp only [Finset.sum_add_distrib]
        have hswap : ∑ x, ∑ y, (if y = x then 0 else π y x)
            = ∑ x, ∑ y, (if x = y then 0 else π x y) := Finset.sum_comm
        rw [hswap]
        ring


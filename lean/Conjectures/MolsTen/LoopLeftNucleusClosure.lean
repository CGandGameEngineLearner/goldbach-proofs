import Mathlib

theorem Conjectures.MolsTen.LoopLeftNucleusClosure : ∀ (α : Type) (op : α → α → α) (e : α), (∀ x : α, op e x = x) → (∀ x y : α, op (op e x) y = op e (op x y)) ∧ (∀ a b : α, (∀ x y : α, op (op a x) y = op a (op x y)) → (∀ x y : α, op (op b x) y = op b (op x y)) → ∀ x y : α, op (op (op a b) x) y = op (op a b) (op x y)) := by
  intro α op e he
  constructor
  · intro x y
    rw [he x, he (op x y)]
  · intro a b ha hb x y
    calc op (op (op a b) x) y = op (op a (op b x)) y := by rw [ha b x]
      _ = op a (op (op b x) y) := ha (op b x) y
      _ = op a (op b (op x y)) := by rw [hb x y]
      _ = op (op a b) (op x y) := (ha b (op x y)).symm

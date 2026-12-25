import Mathlib



theorem Conjectures.MolsTen.LoopLeftNucleusInverse : (∀ (α : Type) (op : α → α → α) (e : α), (∀ x : α, op e x = x) → (∀ x : α, op x e = x) → (∀ a : α, Function.Bijective (op a)) → (∀ a : α, Function.Bijective (fun x => op x a)) → ∀ a a' : α, (∀ x y : α, op (op a x) y = op a (op x y)) → op a' a = e → ∀ x y : α, op (op a' x) y = op a' (op x y)) := by
  intro α op e left right col row a b h hb x y
  have ab : op a b = e := (row a).injective (by
    change op (op a b) a = op e a
    rw [h, hb, right, left])
  apply (col a).injective
  rw [← h, ← h, ab, left, ← h, ab, left]

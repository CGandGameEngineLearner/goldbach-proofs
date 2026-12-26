import Mathlib

theorem Conjectures.MolsTen.DistanceRegularShellEquation : (∀ (m n b c : ℕ) (adj : Fin m → Fin n → Bool), (∀ x : Fin m, (Finset.univ.filter (fun y => adj x y = true)).card = b) → (∀ y : Fin n, (Finset.univ.filter (fun x => adj x y = true)).card = c) → m * b = n * c) := by
  intro m n b c a h k
  have e := Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n))) (f := fun x y => if a x y then (1:ℕ) else 0)
  simpa only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, h, k, Finset.card_univ, Fintype.card_fin] using e

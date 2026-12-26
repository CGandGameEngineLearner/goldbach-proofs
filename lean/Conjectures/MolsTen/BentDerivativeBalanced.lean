import Mathlib

theorem Conjectures.MolsTen.BentDerivativeBalanced : ∀ (n : ℕ) (f : (Fin n → Bool) → ℤ) (a : Fin n → Bool), (∀ x : Fin n → Bool, f x = 1 ∨ f x = -1) → a ≠ (fun _ => false) → (∑ x : Fin n → Bool, f x * f (fun i => Bool.xor (x i) (a i))) = 0 → 2 * (Finset.univ.filter (fun x : Fin n → Bool => f (fun i => Bool.xor (x i) (a i)) = f x)).card = 2 ^ n := by
  intro n f a hf _ha hsum
  classical
  have hterm : ∀ x : Fin n → Bool,
      f x * f (fun i => Bool.xor (x i) (a i))
        = 2 * (if f (fun i => Bool.xor (x i) (a i)) = f x then (1 : ℤ) else 0)
          - 1 := by
    intro x
    rcases hf x with hx | hx <;> rcases hf (fun i => Bool.xor (x i) (a i)) with hy | hy <;>
      simp [hx, hy]
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_boole] at hsum
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hconst : ∑ _x : Fin n → Bool, (1 : ℤ) = 2 ^ n := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    norm_num
  rw [hconst] at hsum
  have h2 : (2 : ℤ) * (Finset.univ.filter
        (fun x : Fin n → Bool =>
          f (fun i => Bool.xor (x i) (a i)) = f x)).card = 2 ^ n := by
    linarith [hsum]
  exact_mod_cast h2

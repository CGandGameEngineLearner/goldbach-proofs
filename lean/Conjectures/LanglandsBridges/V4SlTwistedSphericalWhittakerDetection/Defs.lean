import Mathlib
namespace TW
abbrev G (F : Type) [Field F] (n : ℕ) := (Matrix (Fin n) (Fin n) F)ˣ
variable {F : Type} [Field F] {n : ℕ}
def K (O : ValuationSubring F) (k : G F n) : Prop :=
  ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O
def N (u : G F n) : Prop := (∀ i j, j < i → u.val i j = 0) ∧ ∀ i, u.val i i = 1
noncomputable def θ (ψ : F → ℂˣ) (u : G F n) : ℂˣ := ψ (∑ i : Fin n, ∑ j : Fin n,
  if i.val + 1 = j.val then u.val i j else 0)
noncomputable def D (ϖ : Fˣ) (a : Fin n → ℤ) : G F n :=
  ⟨Matrix.diagonal (fun i => (↑(ϖ ^ a i) : F)), Matrix.diagonal (fun i => (↑((ϖ ^ a i)⁻¹) : F)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact (ϖ ^ a i).val_inv,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact (ϖ ^ a i).inv_val⟩
def tail (a : Fin n → ℤ) (r : ℕ) : ℤ :=
  ∑ i : Fin n, if n ≤ i.val + r then a i else 0
end TW

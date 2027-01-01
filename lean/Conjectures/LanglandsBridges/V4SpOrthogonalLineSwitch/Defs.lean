import Mathlib
namespace OL
variable {k Γ L J : Type} [Field k] [Group Γ]
def orth [Fintype L] (B : Matrix L L k) (r : Γ → Matrix L L k) :=
  {A : Matrix L L k | A.transpose * B * A = B ∧ ∀ g, Commute A (r g)}
def fixed [Fintype L] (r : Γ → Matrix L L k) (x : L → k) := ∀ g, (r g).mulVec x = x
def ss [Fintype L] (r : Γ → Matrix L L k) :=
  let stable := fun U : Submodule k (L → k) => ∀ g, ∀ x ∈ U, (r g).mulVec x ∈ U
  ∀ U, stable U → ∃ W, stable W ∧ IsCompl U W
def add (A : Matrix L L k) := Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) k)
abbrev Rep (k Γ L : Type) [Field k] [Group Γ] [Fintype L] [DecidableEq L] :=
  Γ →* (Matrix L L k)ˣ
variable [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
abbrev mat (ρ : Rep k Γ L) := fun g => (ρ g).val
def preserve (B : Matrix L L k) (r : Γ → Matrix L L k) :=
  ∀ g, (r g).transpose * B * r g = B ∧ (r g).det = 1
def plus (B : Matrix L L k) (r : Γ → Matrix L L k) (D : Matrix J J k) (s : Γ → Matrix J J k) :=
      ∃ (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k),
        T * U = 1 ∧ U * T = 1 ∧ T.transpose * D * T = add B ∧
        (∀ g, s g * T = T * add (r g)) ∧
        (∀ x, fixed r x → x = 0) ∧
        (∀ x, fixed s x ↔ ∃ c : k, x = c • T.col (Sum.inr 0)) ∧
        (orth D s).ncard = 2 * (orth B r).ncard ∧
        ∀ g, (s g).charpoly = (r g).charpoly * (Polynomial.X - 1)
end OL

import Mathlib

namespace SFrame

abbrev I (m : ℕ) := Fin m
abbrev J (m : ℕ) := Fin m ⊕ Fin m
abbrev H (F : Type) [Field F] (m : ℕ) := (Matrix (J m) (J m) F)ˣ
abbrev L (F : Type) [Field F] (m : ℕ) := (Matrix (Fin m) (Fin m) F)ˣ
abbrev X (F : Type) (m : ℕ) := Matrix (J m) (Fin m) F
variable {F : Type} [Field F] {m : ℕ}
def Q (x : J m → F) := ∑ i : Fin m, x (Sum.inl i) * x (Sum.inr i)
def Iso (g : H F m) := ∀ x : J m → F, Q (g.val.mulVec x) = Q x
def C (g : H F m) := Matrix.of fun i j : Fin m => g.val (Sum.inr i) (Sum.inl j)
def special (g : H F m) := Iso g ∧ Even (C g).rank
def upper (a : Matrix (Fin m) (Fin m) F) :=
  (∀ i, a i i = 1) ∧ ∀ i j, j < i → a i j = 0
def flag (g : H F m) :=
  (∀ i j : Fin m, g.val (Sum.inr i) (Sum.inl j) = 0) ∧
  upper (Matrix.of fun i j : Fin m => g.val (Sum.inl i) (Sum.inl j))
def Z (last : Fin m) (c : F) : X F m := Matrix.of fun a j => Sum.elim
  (fun i => if i = j then 1 else 0)
  (fun i => if i = last ∧ j = last then c else 0) a
def frames (last : Fin m) (c : F) := {M : X F m |
  LinearIndependent F (fun i : Fin m => fun a : J m => M a i) ∧
  ∀ v : Fin m → F, Q (M.mulVec v) = c * (v last)^2}

end SFrame

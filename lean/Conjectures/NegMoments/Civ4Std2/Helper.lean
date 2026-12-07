import Mathlib

lemma civ4_helper_comm (a b : Nat) : a + b = b + a ∧ a * b = b * a :=
  ⟨Nat.add_comm a b, Nat.mul_comm a b⟩

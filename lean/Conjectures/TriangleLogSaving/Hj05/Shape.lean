import Mathlib.Data.Nat.Basic
namespace H5

def trio (a b c : ℕ) : Prop :=
  a < 127 ∧ ((b = 127 ∧ c = 127) ∨ (b < a ∧ (c = 127 ∨ c < b)))

def pair (a b : ℕ) : Prop := a < 127 ∧ (b < a ∨ b = 127)

def joint (col : ℕ → ℕ) (a b c : ℕ) := (col a ^^^ col b) ^^^ col c

end H5

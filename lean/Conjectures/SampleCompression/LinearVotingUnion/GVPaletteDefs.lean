import Mathlib

namespace GV.High

abbrev len (k : ℕ) := 128*k + 2*k
abbrev big (k : ℕ) := 2*len k + 2*k
abbrev Key (k n : ℕ) := {J : Finset (Fin n) // J.card ≤ k}
abbrev Col (k n : ℕ) := Bool × Key k n
abbrev Trace (k n : ℕ) := Col k n → Fin n → Bool
abbrev Event (k : ℕ) := Trace k (big k) × Col k (len k) × Key k (big k)

end GV.High

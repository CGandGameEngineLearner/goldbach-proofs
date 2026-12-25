import Mathlib

/-! Data for the fixed quintic encoding. Variable X of Z[X]; T = 17 X.
J = 10 + T^d, G = 12 + T^d, F_i = 1 + 2 T^(3^i) J, with d = 3^k + 1. -/

open Polynomial

namespace QFE
noncomputable section

def dd (k : ℕ) : ℕ := 3 ^ k + 1

def TT : ℤ[X] := C 17 * X

def JJ (k : ℕ) : ℤ[X] := C 10 + TT ^ dd k

def GG (k : ℕ) : ℤ[X] := C 12 + TT ^ dd k

def FF (k i : ℕ) : ℤ[X] := 1 + C 2 * TT ^ (3 ^ i) * JJ k

def FA (k : ℕ) : ℤ[X] := GG k * ∏ i : Fin k, FF k i

theorem GG_eq (k : ℕ) : GG k = C 2 + JJ k := by
  simp only [GG, JJ]
  rw [show (12 : ℤ) = 2 + 10 by norm_num, C_add]; ring

theorem TT_pow (n : ℕ) : TT ^ n = C (17 ^ n) * X ^ n := by
  simp [TT, mul_pow]

theorem dd_pos (k : ℕ) : 0 < dd k := by unfold dd; positivity

end
end QFE

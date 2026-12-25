import Mathlib

/-! Data for the complete quintic family. Variable X of Z[X]; T = 17 X, Z = T^d, d = 3^k + 1.
Two branches: J = 1 + Z (value two, ramified) and JL = 1 + 2 Z (value one).
G = 3 + 12 Z + 21 Z^2 + 10 Z^3 = 10 J^3 - 9 J^2 + 2, F_i = 1 + 3 T^(3^i) JL J^3. -/

open Polynomial

namespace QCF
noncomputable section

def dd (k : ℕ) : ℕ := 3 ^ k + 1

def TT : ℤ[X] := C 17 * X

def ZZ (k : ℕ) : ℤ[X] := TT ^ dd k

def JJ (k : ℕ) : ℤ[X] := 1 + ZZ k

def JL (k : ℕ) : ℤ[X] := 1 + C 2 * ZZ k

def GG (k : ℕ) : ℤ[X] := C 3 + C 12 * ZZ k + C 21 * ZZ k ^ 2 + C 10 * ZZ k ^ 3

def FF (k i : ℕ) : ℤ[X] := 1 + C 3 * TT ^ (3 ^ i) * JL k * JJ k ^ 3

def FA (k : ℕ) : ℤ[X] := GG k * ∏ i : Fin k, FF k i

theorem GG_eq (k : ℕ) : GG k = C 10 * JJ k ^ 3 - C 9 * JJ k ^ 2 + C 2 := by
  simp only [GG, JJ, map_ofNat]; ring

theorem TT_pow (n : ℕ) : TT ^ n = C (17 ^ n) * X ^ n := by
  simp [TT, mul_pow]

theorem ZZ_eq (k : ℕ) : ZZ k = C (17 ^ dd k) * X ^ dd k := TT_pow _

theorem dd_pos (k : ℕ) : 0 < dd k := by unfold dd; positivity

end
end QCF

import Mathlib

/-! Data for the cusp equation encoding (Taoyu Zhu, Thm 2.1, K = Q).
Variable S = X of Z[X]; T = 219 S. -/

open Polynomial

namespace CDB
noncomputable section

/-- the degree d = 3^(m+2) -/
def dd (m : ℕ) : ℕ := 3 ^ (m + 2)

def TT : ℤ[X] := C 219 * X

def JJ (m : ℕ) : ℤ[X] := C 149 + TT ^ dd m

def gg (m : ℕ) : ℤ[X] := C 151 + TT ^ dd m

def eps (k : ℕ) : ℤ := if k = 0 then 3 ^ 12 else 1

def rr (k : ℕ) : ℤ := if k = 0 then 73 else 0

def QQ (m k : ℕ) : ℤ[X] :=
  C (eps k) * TT ^ (3 ^ k) * JJ m + JJ m ^ 3 * (C (rr k) + TT ^ (2 * k + 2))

def ff (m k : ℕ) : ℤ[X] :=
  C (eps k) * (1 + 2 * TT ^ (3 ^ k) * JJ m) + 2 * JJ m ^ 3 * (C (rr k) + TT ^ (2 * k + 2))

def FF (m : ℕ) : ℤ[X] := gg m * ∏ i : Fin (m + 1), ff m i.val

theorem ff_eq (m k : ℕ) : ff m k = C (eps k) + C 2 * QQ m k := by
  simp only [ff, QQ, C_ofNat]; ring

theorem gg_eq (m : ℕ) : gg m = C 2 + JJ m := by
  simp only [gg, JJ]
  rw [show (151 : ℤ) = 2 + 149 by norm_num, C_add]; ring

theorem TT_pow (n : ℕ) : TT ^ n = C (219 ^ n) * X ^ n := by
  simp [TT, mul_pow]

theorem dd_pos (m : ℕ) : 0 < dd m := by unfold dd; positivity

theorem eps_odd (k : ℕ) : Odd (eps k) := by
  unfold eps; split_ifs <;> decide

end
end CDB

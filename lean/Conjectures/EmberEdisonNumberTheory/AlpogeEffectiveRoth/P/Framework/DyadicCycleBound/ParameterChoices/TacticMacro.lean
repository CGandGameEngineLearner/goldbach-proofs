module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LogImpl

def mvPolynomialInProof_6 (x n : ℕ) : Prop := x ≤ 2 ^ n
def idealMvPolynomial_2 (x n : ℕ) : Prop := 2 ^ n ≤ x
def LogCondition_8 (x n : ℕ) : Prop := x = 2 ^ n

variable {x y n m : ℕ}

theorem LogCondition_8.up (h : LogCondition_8 x n) : mvPolynomialInProof_6 x n := le_of_eq h
theorem LogCondition_8.lo (h : LogCondition_8 x n) : idealMvPolynomial_2 x n := ge_of_eq h

theorem xLeY (hx : mvPolynomialInProof_6 x n) (hy : idealMvPolynomial_2 y m) (h : n ≤ m) : x ≤ y :=
  (hx.trans (Nat.pow_le_pow_right two_pos h)).trans hy
theorem valuationLtOne_13 (hx : mvPolynomialInProof_6 x n) (hy : idealMvPolynomial_2 y m) (h : n < m) : x < y :=
  (Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right one_lt_two h)).trans_le hy
theorem mvPolynomialInProof_6.mono (hx : mvPolynomialInProof_6 x n) (h : n ≤ m) : mvPolynomialInProof_6 x m := hx.trans (Nat.pow_le_pow_right two_pos h)
theorem idealMvPolynomial_2.mono (hx : idealMvPolynomial_2 x n) (h : m ≤ n) : idealMvPolynomial_2 x m := (Nat.pow_le_pow_right two_pos h).trans hx
theorem mvPolynomialInProof_6.lamInProof_2 (hy : mvPolynomialInProof_6 y n) (h : x ≤ y) : mvPolynomialInProof_6 x n := h.trans hy
theorem idealMvPolynomial_2.lamInProof_2 (hx : idealMvPolynomial_2 x n) (h : x ≤ y) : idealMvPolynomial_2 y n := hx.trans h

theorem mvPolynomialInProof_6.aevalIff : mvPolynomialInProof_6 0 0 := Nat.zero_le _
theorem mvPolynomialInProof_6.ackMembership : mvPolynomialInProof_6 1 0 := le_rfl
theorem mvPolynomialInProof_6.starIdentity : mvPolynomialInProof_6 2 1 := le_rfl
theorem mvPolynomialInProof_6.mvPolynomialOfNat (n : ℕ) : mvPolynomialInProof_6 (OfNat.ofNat n) (OfNat.ofNat n) := Nat.lt_two_pow_self.le
theorem mvPolynomialInProof_6.powLeExp_3 (n : ℕ) : mvPolynomialInProof_6 (2 ^ n) n := le_rfl
theorem mvPolynomialInProof_6.add (hx : mvPolynomialInProof_6 x n) (hy : mvPolynomialInProof_6 y m) : mvPolynomialInProof_6 (x + y) (max n m + 1) := by
  have := hx.mono (le_max_left n m)
  have := hy.mono (le_max_right n m)
  unfold mvPolynomialInProof_6 at *
  omega
theorem mvPolynomialInProof_6.mul (hx : mvPolynomialInProof_6 x n) (hy : mvPolynomialInProof_6 y m) : mvPolynomialInProof_6 (x * y) (n + m) := (Nat.mul_le_mul hx hy).trans_eq (pow_add ..).symm
theorem mvPolynomialInProof_6.pow (hx : mvPolynomialInProof_6 x n) (k : ℕ) : mvPolynomialInProof_6 (x ^ k) (k * n) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul' ..).symm
theorem mvPolynomialInProof_6.evalLePow (hx : mvPolynomialInProof_6 x n) (hy : idealMvPolynomial_2 y m) : mvPolynomialInProof_6 (x / y) (n - m) := by
  refine Nat.div_le_of_le_mul (hx.trans ?_)
  calc 2 ^ n ≤ 2 ^ (m + (n - m)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ y * 2 ^ (n - m) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hy
theorem mvPolynomialInProof_6.logBound_7 (hx : mvPolynomialInProof_6 x n) : Nat.log 2 x ≤ n := (Nat.log_mono_right hx).trans_eq (Nat.log_pow one_lt_two n)
theorem mvPolynomialInProof_6.logLeNatAbs (hx : mvPolynomialInProof_6 x n) (hn : mvPolynomialInProof_6 (n + 1) m) : mvPolynomialInProof_6 (logLeNatAbs x) (3 * m) :=
  (hn.lamInProof_2 (Nat.succ_le_succ hx.logBound_7)).pow 3

theorem idealMvPolynomial_2.aIdentityTwoPowPos (h : 1 ≤ x) : idealMvPolynomial_2 x 0 := h
theorem idealMvPolynomial_2.aIdentity (h : idealMvPolynomial_2 x n) : 1 ≤ x := (Nat.two_pow_pos n).trans_le h
theorem idealMvPolynomial_2.powLeExp_3 (n : ℕ) : idealMvPolynomial_2 (2 ^ n) n := le_rfl
theorem idealMvPolynomial_2.mul (hx : idealMvPolynomial_2 x n) (hy : idealMvPolynomial_2 y m) : idealMvPolynomial_2 (x * y) (n + m) := (pow_add ..).trans_le (Nat.mul_le_mul hx hy)
theorem idealMvPolynomial_2.pow (hx : idealMvPolynomial_2 x n) (k : ℕ) : idealMvPolynomial_2 (x ^ k) (k * n) :=
  (pow_mul' ..).trans_le (Nat.pow_le_pow_left hx k)
theorem idealMvPolynomial_2.evalLePow (hx : idealMvPolynomial_2 x n) (hy : mvPolynomialInProof_6 y m) (h0 : 0 < y) (h : m ≤ n) : idealMvPolynomial_2 (x / y) (n - m) := by
  refine (Nat.le_div_iff_mul_le h0).2 (le_trans ?_ hx)
  calc 2 ^ (n - m) * y ≤ 2 ^ (n - m) * 2 ^ m := Nat.mul_le_mul_left _ hy
    _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel h]
theorem idealMvPolynomial_2.logLeNatAbs (x : ℕ) : idealMvPolynomial_2 (logLeNatAbs x) 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)

theorem maxIdentity_28 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
theorem maxIdentity_27 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
theorem maxIdentity_29 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm

macro "macroTactic" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply LogCondition_8.up; assumption) | exact mvPolynomialInProof_6.aevalIff | exact mvPolynomialInProof_6.ackMembership | exact mvPolynomialInProof_6.starIdentity | exact mvPolynomialInProof_6.mvPolynomialOfNat _
  | apply mvPolynomialInProof_6.add | apply mvPolynomialInProof_6.mul | exact mvPolynomialInProof_6.powLeExp_3 _ | apply mvPolynomialInProof_6.pow | (apply mvPolynomialInProof_6.evalLePow; on_goal 2 => assumption))
macro "macroTactic_2" : tactic => `(tactic| repeat' with_reducible first
  | assumption | (apply LogCondition_8.lo; assumption) | apply idealMvPolynomial_2.mul | exact idealMvPolynomial_2.powLeExp_3 _ | apply idealMvPolynomial_2.pow)

end ArithmeticProofFramework.DyadicCycleBound.LogImpl

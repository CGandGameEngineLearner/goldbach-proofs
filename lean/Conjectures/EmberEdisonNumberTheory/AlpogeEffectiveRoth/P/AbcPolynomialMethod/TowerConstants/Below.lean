import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.Tower
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas

namespace Arithmetic.E
open modularFormCard AbcStatement

namespace LamIdentityAbcStatementCondition

theorem towerBoundInProof_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith

theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundInProof_2 h y c)

theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundInProof_2 h 0 y)

def BelowInProof (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)

variable {h y c c' a b : ℕ}

theorem BelowInProof.mono (ha : BelowInProof h y c a) (hc : c ≤ c') : BelowInProof h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
theorem BelowInProof.lamInProof_2 (ha : BelowInProof h y c a) (hb : b ≤ a) : BelowInProof h y c b := hb.trans ha
theorem belowInProof (ha : a ≤ 2 ^ (y + c)) : BelowInProof h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowInProof h y 0 a :=
  belowInProof (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem BelowInProof.pow (ha : BelowInProof h y c a) (e : ℕ) : BelowInProof h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (towerBoundInProof_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem BelowInProof.mul (ha : BelowInProof h y c a) (hb : BelowInProof h y c' b) : BelowInProof h y (max c c' + 2) (a * b) :=
  (BelowInProof.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lamInProof_2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem BelowInProof.add (ha : BelowInProof h y c a) (hb : BelowInProof h y c' b) : BelowInProof h y (max c c' + 2) (a + b) := by
  refine (BelowInProof.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lamInProof_2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem BelowInProof.exp (ha : BelowInProof h y c a) : BelowInProof (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem BelowInProof.up (ha : BelowInProof h y c a) : BelowInProof (h + 1) y c a := ha.exp.lamInProof_2 Nat.lt_two_pow_self.le
theorem BelowInProof.belowMax (ha : BelowInProof (h + 1) y c a) (hb : BelowInProof h y c' b) : BelowInProof (h + 1) y (max c c' + 2) (a ^ b) :=
  (BelowInProof.mul (a := 2 ^ 2 ^ tower h (y + c)) le_rfl hb).exp.lamInProof_2
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem BelowInProof.isTranscendenceBasisInProof (ha : BelowInProof h y c a) : BelowInProof h (y + c) 0 a := ha
theorem BelowInProof.belowInProof_5 (ha : BelowInProof h (y + c) c' a) : BelowInProof h y (c + c') a := by
  rwa [BelowInProof, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowInProof h y 0 k)
include hy hk

omit hy hk

theorem monicConditionLePow (S N : ℕ) : MonicCondition.inlInProof_14 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [MonicCondition.inlInProof_14]
  | succ S ih =>
    rw [MonicCondition.inlInProof_14, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [MonicCondition.inlInProof_2, MonicCondition.inlInProof_14]
    nlinarith

end LamIdentityAbcStatementCondition
open LamIdentityAbcStatementCondition

end Arithmetic.E

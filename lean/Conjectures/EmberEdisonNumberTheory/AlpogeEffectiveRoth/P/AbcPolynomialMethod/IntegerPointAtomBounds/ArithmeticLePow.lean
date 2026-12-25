import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomialPrimeCondition

section

namespace ExplicitBounds.DepZMODTheory

private theorem arithmeticBound_32 {l M M' : ℕ} (hM : M ≤ M') :
    Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l M ≤ Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem monotoneGtArithmetic (M : ℕ) : Monotone fun l => Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l M :=
  monotone_nat_of_le_succ fun l =>
    (arithmeticBound_32 (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem arithmeticBound_15 {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l M ≤ Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l' M' :=
  (arithmeticBound_32 hM).trans (monotoneGtArithmetic M' hl)

theorem arithmeticLePow_2 (l M : ℕ) : Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc Arithmetic.ConstantTuple.arithmeticConstantTuple_4 (l + 1) M = 2 * M + Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end ExplicitBounds.DepZMODTheory

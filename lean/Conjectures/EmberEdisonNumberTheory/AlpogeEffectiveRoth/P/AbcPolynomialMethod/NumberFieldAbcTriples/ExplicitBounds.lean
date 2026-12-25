import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.Below
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.NumberFieldHouses.IdealNormBounds.CardCondition

namespace ExplicitBounds
open Arithmetic Arithmetic.E

def explicitBounds_48 (k : ℕ) : ℕ := 2 ^ (k + 2) ^ 80

theorem arithmeticBound_37 {s n k : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    AbcPolynomialMethod.towerConstantsSize AbcPolynomialMethod.arithmeticInProof_7 k s n k ≤ explicitBounds_48 k := by
  have expIdentity : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have prod : k + 2 ≤ (k + 2) * n := Nat.le_mul_of_pos_right _ hn
  refine (AbcPolynomialMethod.arithmeticLePow (P := k + 2) (by omega) (by omega) (by omega) hn
    (le_trans (by omega) Nat.lt_two_pow_self.le) (le_trans (by omega) Nat.lt_two_pow_self.le)).trans
    (Nat.pow_le_pow_right two_pos ?_)
  have h₁ : n ≤ k + 2 := by omega
  have h₂ : 2 ^ 85 ≤ (k + 2) ^ 70 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 3 ≤ k + 2 by omega) 70)
  generalize k + 2 = x at h₁ h₂
  exact (Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
      h₁)).trans_eq (by ring)

theorem cardCondition_19 : CardCondition_5 explicitBounds_48 :=
  fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  (AbcPolynomialMethod.cardConditionArithmetic_2 ι κ φ n s k k hι hκ hφ (hn.trans_le hnk) le_rfl hn hnk hs).mono
    (arithmeticBound_37 hn hnk hs) (arithmeticBound_37 hn hnk hs)

theorem submoduleMatrixCore_2 : WittVectorMethod.Core.CardCondition_11 := fun ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs =>
  ⟨_, _, cardCondition_19 ι κ φ n s k hι hκ hφ hn hnk hs⟩

theorem monotoneInProof_84 : Monotone explicitBounds_48 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _)

theorem primrecInProof_4 : Primrec explicitBounds_48 :=
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (.const 2) (pow.comp (Primrec.nat_add.comp .id (.const 2)) (.const 80))

theorem belowInProof_54 {h y k : ℕ} (hy : 20 ≤ y) (hk : LamIdentityAbcStatementCondition.BelowInProof h y 0 k) :
    LamIdentityAbcStatementCondition.BelowInProof (h + 1) y 130 (explicitBounds_48 k) :=
  ((hk.add (LamIdentityAbcStatementCondition.belowBelow hy 2)).pow 80).exp.mono (by decide)

theorem belowInProof_36 {h y k : ℕ} (hy : 20 ≤ y) (hk : LamIdentityAbcStatementCondition.BelowInProof h y 0 k) :
    LamIdentityAbcStatementCondition.BelowInProof (h + 6) y 130 (explicitBounds_48 k) :=
  (belowInProof_54 hy hk).up.up.up.up.up

end ExplicitBounds

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.AbcStatementTowerCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.Arithmetic2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.ArithmeticBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.Arithmetic

namespace Arithmetic.AbcPolynomialMethod
open ChartVanishingPolynomial

def blockSizeLamIdentity_2 (d t : ℕ) : ℕ := (17 + 3 * modularFormCard.lamIdentityMatrix d t ^ 2) * d
def blockSizeLamIdentity (d t : ℕ) : ℕ := ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 (lamIdentityBlockSize 4 sizeDepthFactorial factorialSizeDepth d t)
def lamIdentity_19 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (blockSizeLamIdentity_2 d t) (d + 1) (sizeDepthFactorial (modularFormCard.lamIdentity 4 d t) + 1) (blockSizeLamIdentity d t)
def lamIdentity_6 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  modularFormCard.matrixInProof_63 ExplicitBounds.AbsNormFinrankPosTheory.arithmeticInProof_8 d t (lamIdentity_19 B d t) ((lamIdentity_19 B d t + 1) * blockSizeLamIdentity d t)

def LamIdentityAbcStatementCondition_2 : Prop := ∀ d t : ℕ, lamIdentity_6 (towerConstantsSize arithmeticInProof_7) d t ≤ AbcStatement.tower 2 (2500 * 2 ^ d * (t + 2))

theorem abcStatementRelativeInequalityAt (hc : MvPolynomialMonicCondition 4 sizeDepthFactorial factorialSizeDepth) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion B)
    (d t : ℕ) : AbcStatement.RelativeInequalityAt d (1 / (t + 1)) (lamIdentity_6 B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPolynomialEqZero_2 _ _
  refine modularFormCard.linearIndependentIdentity ExplicitBounds.AbsNormFinrankPosTheory.arithmeticInProof_8 ExplicitBounds.AbsNormFinrankPosTheory.arithmeticInProof_249 ExplicitBounds.DepRelTheory.arithmeticInProof_39 4 _ _ d t _ _ hd (hc (modularFormCard.lamIdentity 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 4 (modularFormCard.lamIdentity 4 d t) (sizeDepthFactorial (modularFormCard.lamIdentity 4 d t)) (factorialSizeDepth (modularFormCard.lamIdentity 4 d t)) hd (unfoldLe d t)
  have hcard : Fintype.card (modularFormCard.LtImpl (modularFormCard.lamIdentityMatrix d t)) = 17 + 3 * modularFormCard.lamIdentityMatrix d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ blockSizeLamIdentity_2 d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ blockSizeLamIdentity_2 d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold lamIdentity_19 blockSizeLamIdentity lamIdentityBlockSize
  generalize modularFormCard.powEqMul d (modularFormCard.lamIdentityMatrix d t) 4 (modularFormCard.lamIdentity 4 d t) (sizeDepthFactorial (modularFormCard.lamIdentity 4 d t)) (factorialSizeDepth (modularFormCard.lamIdentity 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.arithmeticInProof_72.1 k
  have hkkImpl : k ≤ ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k := le_trans (by nlinarith) hs
  have hle : blockSizeLamIdentity_2 d t ≤ ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k := by
    unfold blockSizeLamIdentity_2
    rw [← hcard]
    calc Fintype.card (modularFormCard.LtImpl (modularFormCard.lamIdentityMatrix d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k := hs
  exact ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.arithmeticInProof_72.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (blockSizeLamIdentity_2 d t) (ExplicitBounds.DiscrNeZeroZsmulEqMulTheory.explicitBounds_14 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans hkkImpl) (h3.trans hkkImpl))

end Arithmetic.AbcPolynomialMethod

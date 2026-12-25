import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable [CardNatAbsCondition]

theorem logBound_167 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : ExpVectorCondition ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ CardNatAbsCondition.sz k ∧ 2 / (CardNatAbsCondition.sz k : ℝ) ≤ DepZMODTheory.explicitBounds_16 k / k ∧ DepZMODTheory.explicitBounds_16 k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((DepZMODTheory.arithmeticExplicitInequalities (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ DepZMODTheory.explicitBounds_16 k / k * CardNatAbsCondition.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : DepZMODTheory.explicitBounds_16 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold DepZMODTheory.explicitBounds_16; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ CardNatAbsCondition.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end ExplicitBounds.AtomDepTheory_2

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DegBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Row

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem optionEquivLeftEqZero (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : StepLogCondition_2 g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.rationalMapDegreeDefect S' t' ≤ d.rationalMapDegreeDefect S t + FiniteMassSubmoduleSystem.rank (M := A.M) (S.map t) * Real.log N +
      3 * lamBinEntropy (Fintype.card ι + Fintype.card ι') :=
  FromColsCardSumTheory.optionEquivLeftEqZero d hS hS' hN hg h₁ h₂ h₃
theorem triImpl (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.rationalMapDegreeDefect S t₁ + d.rationalMapDegreeDefect S' t₂ - lamBinEntropy (Fintype.card ι + Fintype.card ι') ≤
      d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  FromColsCardSumTheory.triImpl d hS hS' t₃ h₁ h₂

theorem matrixIdentity_171 [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromCols t (x • t')) +
        d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.rationalMapDegreeDefect (directSumSubspace S S') (Matrix.fromCols t t') +
        d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        FiniteMassSubmoduleSystem.rank (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  FromColsCardSumTheory.matrixIdentity_171 d hS hS' t t' hx
theorem matrixLeCard [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsStepGenerated X) :
    d.rationalMapDegreeDefect X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ lamBinEntropy (Fintype.card ι + Fintype.card ι') :=
  FromColsCardSumTheory.matrixLeCard d hX

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem botEqZero_2 (h₀ : A.IsStepGenerated S₀) : d.supportGtLog S₀ t ⊥ = 0 :=
  d.valueEqZero_62 (FromColsCardSumTheory.submoduleSystemSub_6 h₀ t) (le_bot_iff.1 (SubmoduleSystem.Sub.comapSubmoduleIff_3.2 inf_le_right))
theorem topIdentity_25 : d.supportGtLog S₀ t ⊤ = d.rationalMapDegreeDefect S₀ t := by
  rw [supportGtLog, SubmoduleSystem.Sub.subEqTop_2, inf_top_eq]
theorem matrixLeCard_2 (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.IsStepGenerated U) {q : ℚ} (hq : 0 < q)
    (hn : StepLogCondition_2 t q) : |d.supportGtLog S₀ t U - (d.rationalMapDegreeDefect S₀ t - d.rationalMapDegreeDefect (directSumSubspace S₀ U) (Matrix.fromCols t (q • 1)) +
      FiniteMassSubmoduleSystem.rank U * Real.log q)| ≤ 3 * lamBinEntropy (2 * Fintype.card ι + 1) :=
  FromColsCardSumTheory.matrixLeCard_2 d h₀ ht hU hq hn
theorem addBound_92 (h₀ : A.IsStepGenerated S₀) (hS' : A.IsStepGenerated S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : StepLogCondition_2 g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ SubmoduleSystem.Sub.comap (t' - q • (t * g)) ⊥) :
    d.rationalMapDegreeDefect S' t' ≤ d.supportGtLog S₀ t (S'.map t') + FiniteMassSubmoduleSystem.rank (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * lamBinEntropy (Fintype.card ι + Fintype.card ι') :=
  FromColsCardSumTheory.addBound_92 d h₀ hS' hq hg h₁ h₂
theorem degBoundInProof_3 (h₀ : A.IsStepGenerated S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.IsStepGenerated U) (hU' : A.IsStepGenerated U') :
    (d.supportGtLog S₀ t U + d.deg U) + (d.supportGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.supportGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.supportGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  FromColsCardSumTheory.degBoundInProof_3 d h₀ ht hU hU'
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.rootSub {z : A.M.F} (hz : A.IsFiniteStepGenerated z) (R : ℕ) : A.IsStepGenerated (subInProof_37 z R) :=
  submoduleSystem fun _ => hz.2 _
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.subEqTop_13 {z : A.M.F} {R : ℕ} (hz : BinaryForms.IsIntegerStepWithin z R) {x : ℚ} (hx : x ≠ 0) :
    ((subInProof_37 z R).map (matrixInProof_110 x R) : A.M.Sub Unit) = ⊤ :=
  FromColsCardSumTheory.subEqTop_13 hz hx
theorem oneLeLog_4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFiniteStepGenerated z → BinaryForms.IsIntegerStepWithin z R → 1 ≤ |x| →
    d.rationalMapDegreeDefect (subInProof_37 z R) (matrixInProof_110 x R) ≤ z.firstMoment * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => FromColsCardSumTheory.oneLeLog_4 d hfin hz hx⟩

end ArakelovDegree
end ArithmeticProofFramework

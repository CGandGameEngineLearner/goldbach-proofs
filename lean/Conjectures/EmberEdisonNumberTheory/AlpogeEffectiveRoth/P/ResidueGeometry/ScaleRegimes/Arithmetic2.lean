import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AntiLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.AdjoinIdentity3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.HbaseHr

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
set_option linter.unusedSectionVars false in
theorem _root_.Arithmetic.ScaleRegime.arithmeticInProof_30 (C₁ : ℝ) (a : ℕ) : Arithmetic.ScaleRegime.SubIffFamCondition_4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.evalEqDep 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcardCondition.filterCondition (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valueEqZero_21 E hE.1, LamDenseIsDenseLamData.valueEqZero_31]
  exact ((resIdentity_2 p.1 0).2.trans valueEqZero_8).trans_le (pos a).le
end ArithmeticProofFramework.ResidueGeometry

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.ENNRealLeMetric
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.EqvOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.Below

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}
theorem massSubgroupZMod (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) : Nonempty (LiftingModel D η l G) := by
  obtain ⟨T⟩ := subgroupMulAction W.mass (stableGLAction W j) (coordBoxSum G) fun g => (subgroupZModEqRangeRenaming h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (SupportedEqSpanSingleSupportSingleTheory.spanGtFinsuppSingle T h hG).measurableSetEqIoc T.mass
  exact ⟨T, Z, hF, hH⟩

end ArithmeticProofFramework.ResidueGeometry

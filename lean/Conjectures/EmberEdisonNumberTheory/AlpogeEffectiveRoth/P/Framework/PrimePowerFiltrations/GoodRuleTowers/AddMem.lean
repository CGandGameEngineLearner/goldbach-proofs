module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HGToNNReal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.ToFunInvFun
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SLeStep

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l η' l' : ℝ} [W.IsDense]

theorem add_memInProof (h : ResidueGeometry.IsAdmissibleWindow p η l) (h' : ResidueGeometry.IsAdmissibleWindow p η' l') (sub : window η' l' ⊆ window η l) (L : GoodRuleTower D η l)
    (L' : GoodRuleTower D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact AddEquivToEquivTheory.sLeStep h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end ArithmeticProofFramework.PrimePowerModules

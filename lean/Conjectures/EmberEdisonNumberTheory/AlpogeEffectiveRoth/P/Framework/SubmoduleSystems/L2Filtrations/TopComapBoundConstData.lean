module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.DistIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
theorem iccHaveI : IsCompleteCAT0 (L2Filtration L) := IntegralMapAemeasurableTheory.iccHaveI
instance : IsCompleteCAT0 (L2Filtration L) := iccHaveI
theorem evalIffEqX (x : L2Filtration L) : dilate 1 x = x := by ext a; simp [zModEqCone]
theorem evalIffIdentity_2 (s t : ℝ≥0) (x : L2Filtration L) : dilate (s * t) x = dilate s (dilate t x) := IntegralMapAemeasurableTheory.evalIffIdentity_2 s t x
theorem evalIffEqConst (x : L2Filtration L) : dilate 0 x = const 0 := by ext a; simp [zModEqCone]
theorem distIdentity_72 (t : ℝ≥0) (x y : L2Filtration L) : dist (dilate t x) (dilate t y) = t * dist x y := IntegralMapAemeasurableTheory.distIdentity_72 t x y
theorem distIdentity_77 (s t : ℝ≥0) (x : L2Filtration L) :
    dist (dilate s x) (dilate t x) = |(s:ℝ) - t| * dist x (const 0) := IntegralMapAemeasurableTheory.distIdentity_77 s t x
instance : RadialMetricAction (L2Filtration L) where
  zero := const 0
  smul := dilate
  one_smul := evalIffEqX
  mul_smul := evalIffIdentity_2
  zero_smul' := evalIffEqConst
  dist_smul_eq_mul := distIdentity_72
  dist_smul_smul_eq_abs_sub := distIdentity_77
theorem constIdentity_2 : (0 : L2Filtration L) = const 0 := rfl
theorem arithmeticActionLeftMulMatrix (t : ℝ≥0) (x : L2Filtration L) : t • x = dilate t x := rfl
theorem stepEqBot (a : ℝ) : (0 : L2Filtration L).step a = if a ≤ 0 then ⊤ else ⊥ := rfl
theorem stepBoundInProof {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (a : ℝ) : (t • x).step a = x.step (a / t) := ite_eq_right ht
open RadialMetricAction
def IsOpposite (x x' : L2Filtration L) : Prop := x ⊞₂ x' = 0
def PairingsCancelAt (x x' : L2Filtration L) (S : L) : Prop := conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement S) x' = 0
def PairingsCancelOnSteps (x x' z : L2Filtration L) : Prop := ∀ a, PairingsCancelAt x x' (z.step a)
structure TopComapBoundConstData {J : Type} (x x' : J → L2Filtration L) : Prop where
  topInProof : ∀ j, IsOpposite (x j) (x' j)
  comapBound : ∀ i j, PairingsCancelOnSteps (x i) (x' i) (x j) ∧ PairingsCancelOnSteps (x i) (x' i) (x' j)
end L2Filtration

end ArithmeticProofFramework

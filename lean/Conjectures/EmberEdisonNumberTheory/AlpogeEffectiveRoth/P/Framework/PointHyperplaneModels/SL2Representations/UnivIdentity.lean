module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.Isomorphic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AevalDistinct
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.OnePointIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem SpecialLinearGroupSubalgebraEndOne.univIdentity_5 (S : SpecialLinearGroupSubalgebraEndOne M) {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) {k : ℕ} (D D' : Data M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = toZeroMatrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.DerivationIntermediateFieldCondition ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (hbest : ∀ f' g', IsCoprime f' g' → stepBoundOnePoint (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      stepBoundOnePoint (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.saturatedFiltration.fiber (s, 1) = ((stepBoundOnePoint (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.isWeightedHomogeneousIffFilter (onePoint_4 f g s) ⊞₂ D.saturatedFiltration.fiber (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    RatFuncOnePointTheory.injectiveInProof_23 hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sumIdentity_46 n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @RatFuncOnePointTheory.onePointIdentity_19 _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have completionIdentity := mulBoundInProof_33 hb hG h h' hd hfg
  by_cases hparImpl : f * y = g * x
  · rw [completionIdentity.1 hparImpl, split hfg hparImpl s]
    congr 3
  ·
    obtain ⟨f', g', hc, hTopEqBox⟩ := RatFuncOnePointTheory.natDegreeEqAlgebraMap (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, RatFuncOnePointTheory.univEqMul_2, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (RatFuncOnePointTheory.valueNeZero_62 b n) (RatFuncOnePointTheory.valueNeZero_62 b n) hd.symm
    have powMemO := hbest f' g' hc
    rw [(mulBoundInProof_33 hb hG h h' hd hc).1 hTopEqBox] at powMemO
    have low := completionIdentity.2 hparImpl
    obtain rfl : G = 0 := by omega
    rw [split hc hTopEqBox s, Int.toNat_eq_zero.2 (by omega)]
    simp
end ArithmeticProofFramework.ResidueGeometry

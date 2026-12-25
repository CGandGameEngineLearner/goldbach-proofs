module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {a₂ : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInfiniteTheory

theorem finsuppLapplyEqZero {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    coordFunctional p 2 ((valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)).1 (pointVector s)) = 0 := by
  have h₀ : (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)).1 (e p 0) = e p 0 := subgroupZModRangeEq succSuccInjective _ zeroNotMemRange
  have h₁ : (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := zModIdentity_22 succSuccInjective (subgroupZMod_5 p 0 n) (e p 0)
    simpa using this
  have h₂ : coordFunctional p 2 (e p (n + 1)) = 0 := by
    rw [finsuppLapplyIdentity_2, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [pointVector, h₀, h₁, h₂]

theorem finsuppLapplyIdentity_12 {v : FpSpace p} (hvImpl : v ≠ 0) (h : coordFunctional p 2 v = 0) :
    ∃ j, coordFunctional p 2 (e p j) = 0 ∧ finsuppLinearCombination v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hvImpl
  refine ⟨j, ?_, ?_⟩
  · rw [finsuppLapplyIdentity_2, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [zModFlipEq, finsuppLapplyIdentity_3]

theorem matrixIdentity_268 (X : PointHyperplaneModel a) {A : M.Sub Unit}
    (hA : ∀ v ψ, coordFunctional p 2 v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (X.F v) (X.H ψ) A) {v : FpSpace p}
    (hvImpl : v ≠ 0) (h : coordFunctional p 2 v = 0) : conePairing (L2Filtration.ofLatticeElement A) (X.F v) = 0 ∧ conePairing (L2Filtration.ofLatticeElement A) (X.H (finsuppLinearCombination v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := isHomogeneousIffClosure hvImpl
  obtain ⟨j, hj, h₂⟩ := finsuppLapplyIdentity_12 hvImpl h
  exact ⟨(X.matrixIdentity_184 (.inr (eventuallyGtAtTopMono 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.matrixIdentity_184 (.inr (eventuallyGtAtTopMono 2)) hA hj (injectiveMono hvImpl) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : PointHyperplaneModel a₂} (Φ : ZModTailDistSigData X 0)
variable {i : SubAppZModLeComapData a a₂} (hΦ : Φ.ValuationCondition i) {z : M.F} (h₀ : conePairing (i.linearMapIff z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordFunctional p 2 v = 0 → conePairing (i.linearMapIff z) (X.F v) = 0)
include hΦ h₀ hz
theorem matrixNonneg_19 {n : ℕ} (hn : n ≠ 1) : 0 ≤ conePairing (i.linearMapIff z) (Φ.H (e p n)) := by
  set g := valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n) with hg
  have back : a₂.smul g (i.linearMapIff (a.smul g⁻¹ z)) = i.linearMapIff z := by
    rw [← i.zModEq, ← Action.mulIdentity_47, mul_inv_cancel, Action.xIdentity_9]
  have move : ∀ x, conePairing x (i.linearMapIff (a.smul g⁻¹ z)) = conePairing (i.linearMapIff z) (a₂.smul g x) := fun x => by
    rw [← matrixIdentity_104 a₂ g, back, matrixIdentity]
  have h := hΦ.1 (a.smul g⁻¹ z) (((eqOrNeElim X 0).sEqStep _).2 ?_)
  · rw [move, Φ.hToLinearMapIdentity _ _ (valueNeZero_3 0), equivIdentity_5, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.smul_F _ _ (valueNeZero_5 s)]
      exact hz _ (by simpa using valueNeZero_5 s) (finsuppLapplyEqZero hn s)
  · rw [matrixIdentity, move, matrixIdentity _ (X.h 0), move, subgroupZModEq, zModEq_2, h₀, hz _ (valueNeZero_3 0) (by simp), add_zero]
theorem matrixNonneg_16 : 0 ≤ conePairing (i.linearMapIff z) Φ.fromBlocksIdentity := by
  have hb : 0 ≤ conePairing Φ.b (i.linearMapIff z) := Φ.elimNeZero.tLeMatrix <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (matrixNonneg_19 Φ hΦ h₀ hz hn).trans_eq (matrixIdentity _ _)
  refine le_trans ?_ (matrixBound _ _ _)
  rwa [matrixIdentity_2, h₀, mul_zero, add_zero, matrixIdentity]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory

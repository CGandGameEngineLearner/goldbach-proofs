module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Const
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.PerfectRingEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {a₂ : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel
def polynomialMvPolynomial_2 (x x' z : M.F) : ℝ := -(conePairing z x + conePairing z x')
structure ZModTailDistSigData (X : PointHyperplaneModel a) (ε : ℝ) where
  H : FpSpace p → M.F
  hToLinearMapIdentity : ∀ (g : eventuallyFixingGL p) j, j ≠ 0 → a.smul (valuationEqOne_7 p succSuccInjective g) (H j) = H (g.1 j)
  smulTopEq : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).truncate A) ≤ dist X.onePointInfty_3 (X.onePointInfty_3.truncate A) + ε
  norm : |radius (H (e p 0)) - radius X.onePointInfty_3| ≤ ε
  mean : |(H (e p 0)).firstMoment| ≤ ε
  comapBoundZeroLeOneLe : ∀ i ≤ 2, polynomialMvPolynomial_2 (X.f i) (X.h i) (H (e p 0)) ≤ ε
  hMatrixBound_5 : |conePairing (H (e p 0)) (X.f 0) + conePairing (H (e p 0)) (X.f 1) - (p + 1) * radius (X.f 0) ^ 2| ≤ ε
  finsuppEqAdd : (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
    matrixInProof_54 (fun s => H (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace ZModTailDistSigData
variable {X : PointHyperplaneModel a} {ε : ℝ} (Φ : ZModTailDistSigData X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := trdegEqCardinal fun n => Φ.H (e p n)
def fromBlocksIdentity : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := conePairing Φ.H₀ (X.f 0) - (p + 1) * radius (X.f 0) ^ 2 / 2
def AtTopCondition_3 (G : PointHyperplaneModel a) (η : ℝ) : Prop := ∀ i ≤ 2, polynomialMvPolynomial_2 (G.f i) (G.h i) Φ.H₀ ≤ η
def ElimInrCondition_2 (η : ℝ) (Z : M.F) : Prop :=
  X.IsBalancedAt 0 Z → ∑ s, conePairing (X.F (pointVector s)) Z - η * radius Z ≤ conePairing Φ.H₀ Z
def elimInr (η : ℝ) (Y : PointHyperplaneModel a) : Prop :=
  X.IsBalancedAt 0 (Y.f 0) → Y.aevalIdentity_4 ≤ X.aevalIdentity_4 + 2 * (p + 1) * conePairing Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * radius (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + radius (Y.f 0 ⊞₂ X.h 0)) ^ 2
def DerivationIntermediateFieldCondition (η : ℝ) : Prop :=
  ∀ (N : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) (n n' : N.F), L2Filtration.IsOpposite n n' →
    (∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x)) →
    ∑ s, conePairing (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) (X.F (pointVector s))) n - η * radius n ≤ conePairing (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) Φ.H₀) n
theorem elimNeZero : IsometryEquivCondition fun n => Φ.H (e p n) := fun i j =>
  ⟨a.smul (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p i j)), PerfectRingInfiniteTheory.isometryInProof_6 a _, PerfectRingInfiniteTheory.actIdentity a _, fun n => by
    rw [Φ.hToLinearMapIdentity _ _ (valueNeZero_3 n), PerfectRingInfiniteTheory.equivIdentity_5]⟩
theorem filterUpwardsIsAlgClosedEq (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) Φ.b = Φ.b := by
  refine Φ.elimNeZero.isometryEquivEq (PerfectRingInfiniteTheory.isometryInProof_6 a _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.hToLinearMapIdentity _ _ (valueNeZero_3 n), hn]
theorem isAlgClosedUnusedSectionVarsEq (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) Φ.fromBlocksIdentity = Φ.fromBlocksIdentity := by
  rw [fromBlocksIdentity, PerfectRingInfiniteTheory.coneIdentityActIdentityEq, PerfectRingInfiniteTheory.actIdentity, Φ.filterUpwardsIsAlgClosedEq, PerfectRingInfiniteTheory.zModEq_2]
variable [IsAlgClosed K] (hM : M.mass = 1)
open IsometryPerfectRingTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
include hM in
theorem injectiveEqIsPushout (i : SubAppZModLeComapData a a₂) : ∃ Φ' : ZModTailDistSigData (X.topNullCondition i) ε, ∀ j, Φ'.H j = i.linearMapIff (Φ.H j) := by
  refine ⟨{
    H j := i.linearMapIff (Φ.H j)
    hToLinearMapIdentity g j hj := by rw [← i.zModEq, Φ.hToLinearMapIdentity g j hj]
    smulTopEq c j hc := by rw [Φ.smulTopEq c j hc]
    tail A := by
      rw [aevalIdentityInfiniteEq, distIdentity_56, distIdentity_56]
      exact Φ.tail A
    norm := by
      rw [aevalIdentityInfiniteEq, coneIdentityDistEqEq_2, coneIdentityDistEqEq_2]
      exact Φ.norm
    mean := by
      rw [distEq_2]
      exact Φ.mean
    comapBoundZeroLeOneLe n hn := by simpa only [polynomialMvPolynomial_2, nullConditionEq_3, nullConditionEq_2, matrixIdentity_146] using Φ.comapBoundZeroLeOneLe n hn
    hMatrixBound_5 := by simpa only [nullConditionEq_3, matrixIdentity_146, coneIdentityDistEqEq_2] using Φ.hMatrixBound_5
    finsuppEqAdd := ?_ }, fun _ => rfl⟩
  simpa only [aevalIdentityIdentity_25, nullConditionEq_3, nullConditionEq_2, coneIdentityDistEqEq_2, ← mvPolynomialIdentity_2, ← coneIdentityDistEqEq, appMatrix] using Φ.finsuppEqAdd
def map (i : SubAppZModLeComapData a a₂) : ZModTailDistSigData (X.topNullCondition i) ε := (Φ.injectiveEqIsPushout hM i).choose
theorem sigEqIsometryEq (i : SubAppZModLeComapData a a₂) (j) : (Φ.map hM i).H j = i.linearMapIff (Φ.H j) := (Φ.injectiveEqIsPushout hM i).choose_spec j
theorem sigEq (i : SubAppZModLeComapData a a₂) : (Φ.map hM i).b = i.linearMapIff Φ.b := by
  rw [b, b, Φ.elimNeZero.limTendstoEq (isometryInProof_5 i)]
  exact congrArg trdegEqCardinal (funext fun n => Φ.sigEqIsometryEq hM i _)
theorem sigEqSigEq (i : SubAppZModLeComapData a a₂) : (Φ.map hM i).fromBlocksIdentity = i.linearMapIff Φ.fromBlocksIdentity := by
  rw [fromBlocksIdentity, fromBlocksIdentity, sigEq, coneIdentityDistEqEq, mvPolynomialIdentity_2]
  rfl
theorem sigIdentity (i : SubAppZModLeComapData a a₂) : (Φ.map hM i).sig = i.linearMapIff Φ.sig := by
  rw [sig, sig, H₀, sigEqIsometryEq, coneIdentityDistEqEq, mvPolynomialIdentity_2, perfectRingEq]
theorem valuationConditionElimInr (i : SubAppZModLeComapData a a₂) {G η} (h : Φ.AtTopCondition_3 G η) : (Φ.map hM i).AtTopCondition_3 (G.topNullCondition i) η := fun n hn => by
  simpa only [polynomialMvPolynomial_2, sigEqIsometryEq, nullConditionEq_3, nullConditionEq_2, matrixIdentity_146] using h n hn
end ZModTailDistSigData
def ZModTailDistSigData.ValuationCondition {X : PointHyperplaneModel a₂} (Φ : ZModTailDistSigData X 0) (i : SubAppZModLeComapData a a₂) : Prop :=
  (∀ Z, Φ.ElimInrCondition_2 0 (i.linearMapIff Z)) ∧ ∀ Y : PointHyperplaneModel a, Φ.elimInr 0 (Y.topNullCondition i)

end ArithmeticProofFramework.ResidueGeometry

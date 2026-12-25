module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.AppGtGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ClosedAppSubAppDataTriv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory
open RadialMetricAction IsCompleteCAT0

section Action
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {Γ : Type} [Group Γ]
def toF (a : Action Γ M) : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ M := ⟨a.toAction, a.rank_hom_app⟩
def heightConjectureArithmetic (a : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ M) : Action Γ M := ⟨a.toAction, a.logLeNatAbs⟩
end Action

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sumMemUniv (f : M.F → ℝ) :
    ∑ v ∈ C.map (onePointEmbedding (K := PrimeFieldClosure p) p), f (z (Function.invFun (onePointEmbedding p) v)) = ∑ v ∈ C, f (z v) := by
  simp only [Finset.sum_map, Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective _]

theorem transEqMatrixGt {I : Type} {𝒰 : Ultrafilter I} (D : I → M.SubAntiAntitoneCastSuccLeSuccData) {N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
    (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (D i).grImpl) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : conePairing V (fibZMod p C z s) ≤ ∑ v ∈ C, conePairing V (z v)) :
    (U.valueNonnegPolynomialLe fun i => (D i).valueNonnegPolynomialLe).mapFiltration (fibZMod p C z s) =
      fibZMod p C (fun v => (U.valueNonnegPolynomialLe fun i => (D i).valueNonnegPolynomialLe).mapFiltration (z v)) s :=
  appGtGt p _ _ _ D U hD (h.trans_eq (sumMemUniv C z (conePairing V)).symm)

theorem appGtInvFunGt {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}
    (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 P N) (d : ∀ i, FiniteMassSubmoduleSystem.LaxHom M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => (d i).mapFiltration (z v)) s) :
    (U.valueNonnegPolynomialLe d).mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => (U.valueNonnegPolynomialLe d).mapFiltration (z v)) s := by
  simp only [U.appGt]
  refine ((U.subInProof_35 Unit).limsupCongrMonoEq h).trans (ultraUltrafilterGt p _ _ U (fun i => (d i).eNNRealLeMetric.le)
    (fun v i => (d i).mapFiltration (z (Function.invFun (onePointEmbedding p) v))) fun v _ => FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt _ _).symm

end ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory

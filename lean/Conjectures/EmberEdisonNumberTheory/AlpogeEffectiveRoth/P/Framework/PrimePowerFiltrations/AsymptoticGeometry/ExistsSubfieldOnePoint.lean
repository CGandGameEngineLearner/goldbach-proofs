module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.UltrafilterOnePoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

theorem existsSubfieldSub (a : Action Γ M) (V : M.F) (h : ∀ g, a.smul g V = V) :
    ∃ (N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (d : FiniteMassSubmoduleSystem.LaxHom M N) (V' : N.F) (b : Action Γ N), FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d V V' ∧
      (∀ g, b.smul g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.app ι S) = d.app ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        conePairing V (fibZMod p C z s) ≤ ∑ v ∈ C, conePairing V (z v) → d.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => d.mapFiltration (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, grImpl, zMod_5, fix, -⟩ := M.ultrafilterLeAtTop V (IntegralMonoUltrafilterTheory.toF a) h
  exact ⟨N, _, V', IntegralMonoUltrafilterTheory.heightConjectureArithmetic b, grImpl, fix, fun g ι _ S => (zMod_5 g ι S).symm, fun C z s hz =>
    IntegralMonoUltrafilterTheory.transEqMatrixGt C z s D U hD hz⟩
theorem existsSubfieldOnePoint (V : M.F) :
    ∃ (N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (d : FiniteMassSubmoduleSystem.LaxHom M N) (V' : N.F), FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        conePairing V (fibZMod p C z s) ≤ ∑ v ∈ C, conePairing V (z v) → d.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => d.mapFiltration (z v)) s := by
  obtain ⟨N, d, V', -, grImpl, -, -, bot⟩ := existsSubfieldSub (IntegralMonoUltrafilterTheory.heightConjectureArithmetic (FiniteMassSubmoduleSystem.ClosedAppSubAppData.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', grImpl, bot⟩

end ArithmeticProofFramework.ResidueGeometry

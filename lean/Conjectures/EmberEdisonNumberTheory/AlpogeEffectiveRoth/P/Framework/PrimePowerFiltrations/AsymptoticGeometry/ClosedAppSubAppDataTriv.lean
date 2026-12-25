module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.SubmoduleSystemSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DistIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.UltrafilterLeAtTop

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
open RadialMetricAction
theorem ultrafilterLeAtTop (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (C : ℕ → M.SubAntiAntitoneCastSuccLeSuccData) (𝒰 : Ultrafilter ℕ) (N : FiniteMassSubmoduleSystem.{u} R)
      (U : UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) N) (V' : N.F) (b : ClosedAppSubAppData G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      TopComapBoundLowIdentityCastSuccLe (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe) V V' ∧ (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).SubAppCondition_2 a b ∧
      (∀ g, b.linearMapIff g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subInProof_49 ι ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration V)) (subInProof_49 ι V')
        ((U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).app ι S) := ultrafilterLeAtTop_2 M V a hV
theorem UltrafilterSubmoduleSystemProduct.matrixIdentity_124 {M N : FiniteMassSubmoduleSystem.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{u} R}
    (U : UltrafilterSubmoduleSystemProduct 𝒰 P N) (d : ∀ i, LaxHom M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), L2Filtration.IsOpposite ((d i).mapFiltration n) ((d i).mapFiltration n')) :
    L2Filtration.IsOpposite ((U.valueNonnegPolynomialLe d).mapFiltration n) ((U.valueNonnegPolynomialLe d).mapFiltration n') := by
  rw [L2Filtration.IsOpposite, U.appGt, U.appGt, ← ((U.subInProof_35 Unit).limIdentity (UltrafilterSubmoduleSystemProduct.ofForallGt d n) (UltrafilterSubmoduleSystemProduct.ofForallGt d n')).2,
    (U.subInProof_35 Unit).limsupCongrMonoEq (y := fun _ => L2Filtration.const 0) h, ((U.subInProof_35 Unit).constIdentity_4 0).2, L2Filtration.constIdentity_2]
theorem existsSub (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) {G : Type} [Group G] (a : ClosedAppSubAppData G M)
    (hV : ∀ g, a.linearMapIff g V = V) : ∃ (N : FiniteMassSubmoduleSystem.{u} R) (d : LaxHom M N) (V' : N.F) (b : ClosedAppSubAppData G N),
      TopComapBoundLowIdentityCastSuccLe d V V' ∧ d.SubAppCondition_2 a b ∧ (∀ g, b.linearMapIff g V' = V') ∧
      (∀ n n' : M.F, L2Filtration.IsOpposite n n' → L2Filtration.PairingsCancelOnSteps n n' V → L2Filtration.IsOpposite (d.mapFiltration n) (d.mapFiltration n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), L2Filtration.PairingsCancelAt (subInProof_49 ι (d.mapFiltration V)) (subInProof_49 ι V') (d.app ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := ultrafilterLeAtTop M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.matrixIdentity_124 _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).stepCondition_8 h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.supClosedInclusion.2.1, h.supClosedInclusion.1, hk t]
def ClosedAppSubAppData.triv (G : Type) [Group G] (M : FiniteMassSubmoduleSystem.{u} R) : ClosedAppSubAppData G M :=
  ⟨⟨fun _ => SubmoduleSystem.Hom.idImpl _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem existsExistsSubTriv (M : FiniteMassSubmoduleSystem.{u} R) (V : M.F) :
    ∃ (N : FiniteMassSubmoduleSystem.{u} R) (d : LaxHom M N) (V' : N.F), TopComapBoundLowIdentityCastSuccLe d V V' :=
  let ⟨N, d, V', _, h, _⟩ := existsSub M V (ClosedAppSubAppData.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace TopComapBoundLowIdentityCastSuccLe
variable {M N : FiniteMassSubmoduleSystem.{u} R} {d : LaxHom M N} {V : M.F} {V' : N.F} (h : TopComapBoundLowIdentityCastSuccLe d V V')
include h
theorem matrixIdentityLowIdentityEq (x : M.F) (t : ℝ≥0) : d.mapFiltration (x ⊞₂ t • V) = d.mapFiltration x ⊞₂ t • d.mapFiltration V := by
  rw [d.continuousContinuousEq, d.continuousContinuousEq_2]
  rw [d.continuousContinuousEq_2, matrixIdentity_2, matrixIdentity_2, h.lowIdentity]
theorem distIdentity_59 (x y : M.F) : dist (d.mapFiltration x) (d.mapFiltration y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendstoGeDist_3 V x y)
theorem distIdentity_6 {x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) : dist (d.mapFiltration x) (d.mapFiltration y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    distIdentity_54 (by simp only [matrixIdentity_4, e, mul_add])
  simp only [h.distIdentity_59, flat, ciInf_const]
end TopComapBoundLowIdentityCastSuccLe
theorem SubAntiAntitoneCastSuccLeSuccData.distIdentity_6 {M : FiniteMassSubmoduleSystem.{u} R} (C : M.SubAntiAntitoneCastSuccLeSuccData) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
    conePairing (C.stepCondition_4 x) (C.stepCondition_4 y) = conePairing x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    distIdentity_54 (by simp only [matrixIdentity_4, e, mul_add])
  have ge := C.distGe hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.valueNonnegPolynomialLe.mapFiltration x) (C.valueNonnegPolynomialLe.mapFiltration y) = dist x y :=
    le_antisymm (by simpa using C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul x y) ge
  rw [← C.appGt, ← C.appGt, conePairing, conePairing, eq, C.valueNonnegPolynomialLe.matrixIdentityEq_3, C.valueNonnegPolynomialLe.matrixIdentityEq_3]
theorem distIdentity_62 {M : FiniteMassSubmoduleSystem.{u} R} {V x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  distIdentity_54 (by simp only [matrixIdentity_4, e, mul_add])
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework

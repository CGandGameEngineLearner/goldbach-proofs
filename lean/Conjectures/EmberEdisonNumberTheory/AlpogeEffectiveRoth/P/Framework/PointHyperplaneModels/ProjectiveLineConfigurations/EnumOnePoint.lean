module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.DataImage

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : submonoidEnd Λ M}
theorem matrixBound_57 (ξ η : submonoidEnd Λ M) : matrixInProof_16 (ξ ⊞₂ η) ≤ ξ.matrixInProof_16 + η.matrixInProof_16 := by
  by_cases h : ξ.matrixInProof_16 + η.matrixInProof_16 = ∞
  · exact h ▸ le_top
  obtain ⟨hξ, hη⟩ := ENNReal.add_ne_top.1 h
  obtain ⟨fin, le⟩ := OfLeAddMulInfiniteTheory.addBound_18 ∅ (fun _ => 0) hξ hη
  simp only [TotalDegreeTopCondition, ringHomEqSupport, Finset.sum_empty, zero_sub] at le
  rw [← ENNReal.toReal_le_toReal fin h, ENNReal.toReal_add hξ hη]
  linarith
theorem MatrixSubmonoidEndCondition.box (h : ξ.MatrixSubmonoidEndCondition) (h' : η.MatrixSubmonoidEndCondition) : MatrixSubmonoidEndCondition (ξ ⊞₂ η) :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (matrixBound_57 ξ η)
theorem MatrixSubmonoidEndCondition.smul (h : ξ.MatrixSubmonoidEndCondition) (a : ℝ≥0) : MatrixSubmonoidEndCondition (a • ξ) :=
  (matrixIdentity_64 ξ a).trans_ne (ENNReal.mul_ne_top ENNReal.coe_ne_top h)
theorem addBound_18 (h : ξ.MatrixSubmonoidEndCondition) (h' : η.MatrixSubmonoidEndCondition) : TotalDegreeTopCondition N z ξ + TotalDegreeTopCondition N z η ≤ TotalDegreeTopCondition N z (ξ ⊞₂ η) :=
  (OfLeAddMulInfiniteTheory.addBound_18 N z h h').2
theorem mulIdentity_38 (a : ℝ≥0) (ξ : submonoidEnd Λ M) : TotalDegreeTopCondition N z (a • ξ) = a * TotalDegreeTopCondition N z ξ := by
  simp only [TotalDegreeTopCondition, ringHomEqSupport, mulIdentity_37, matrixIdentity_64, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_sub, Finset.mul_sum]
theorem matrixIdentity_49 (y : M.F) : TotalDegreeTopCondition N z (coeffEqSupport Λ y) = ∑ v ∈ N, conePairing (z v) y := by
  simp only [TotalDegreeTopCondition, ringHomEqSupport, matrixIdentity_50, matrixEqZero_9, ENNReal.toReal_zero, sub_zero]
theorem lowLimLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (h : ξ.MatrixSubmonoidEndCondition) :
    (ξ.valueNonnegPolynomialLe d).MatrixSubmonoidEndCondition ∧ TotalDegreeTopCondition N z ξ ≤ TotalDegreeTopCondition N (fun v => d.mapFiltration (z v)) (ξ.valueNonnegPolynomialLe d) := OfLeAddMulInfiniteTheory.lowLimLe N z d h
structure DegMatrixCondition (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (h : submonoidEnd Λ M) : Prop where
  fin : h.MatrixSubmonoidEndCondition
  le : ∀ ξ : submonoidEnd Λ M, ξ.MatrixSubmonoidEndCondition → TotalDegreeTopCondition N z ξ ≤ conePairing ξ h
  eq : TotalDegreeTopCondition N z h = radius h ^ 2
variable {N z} {h h' : submonoidEnd Λ M}
theorem DegMatrixCondition.powLeDist (H : DegMatrixCondition N z h) (hξ : ξ.MatrixSubmonoidEndCondition) : 2 * TotalDegreeTopCondition N z ξ - radius ξ ^ 2 ≤ radius h ^ 2 - dist ξ h ^ 2 := by
  linarith [H.le ξ hξ, integrableOnEqIoi ξ h]
theorem DegMatrixCondition.sIdentity_3 (H : DegMatrixCondition N z h) (hξ : ξ.MatrixSubmonoidEndCondition) (h₁ : radius h ^ 2 ≤ 2 * TotalDegreeTopCondition N z ξ - radius ξ ^ 2) : ξ = h :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [H.powLeDist hξ]) (sq_nonneg _)))
theorem DegMatrixCondition.submonoidEndLeMatrix_3 (H : DegMatrixCondition N z h) {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) :
    ∑ v ∈ N, submonoidEnd_2.isIntegralToSubring v (z v) x - x.ringHomEqSupport.toReal ≤ conePairing (L2Filtration.ofLatticeElement x) h :=
  (OfLeAddMulInfiniteTheory.simpleEq N z hx).ge.trans (H.le _ (OfLeAddMulInfiniteTheory.finToFinite hx).transNeENNReal)
private theorem subLeDist_34 (N : Finset (OnePoint K)) (z z' : OnePoint K → M.F) (ξ η : submonoidEnd Λ M) :
    (TotalDegreeTopCondition N z ξ - TotalDegreeTopCondition N z' ξ) - (TotalDegreeTopCondition N z η - TotalDegreeTopCondition N z' η) ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist ξ η := by
  have := Finset.sum_le_sum fun v (_ : v ∈ N) => subLeDist_7 ξ η v (z v) (z' v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  simp only [TotalDegreeTopCondition]
  linarith
theorem DegMatrixCondition.filterLeDist {z' : OnePoint K → M.F} (H : DegMatrixCondition N z h) (H' : DegMatrixCondition N z' h') :
    dist h h' ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have sq : dist h h' * dist h h' ≤ (∑ v ∈ N, dist (z v) (z' v)) * dist h h' := by
    linarith [subLeDist_34 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, H'.le h H.fin, integrableOnEqIoi h h', matrixIdentity h h']
  rcases (dist_nonneg (x := h) (y := h')).eq_or_lt with e | pos
  · exact e ▸ Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact le_of_mul_le_mul_right sq pos
theorem DegMatrixCondition.powLeDist_2 {z' : OnePoint K → M.F} (H : DegMatrixCondition N z h) (H' : DegMatrixCondition N z' h') :
    0 ≤ radius h' ^ 2 - radius h ^ 2 - 2 * (TotalDegreeTopCondition N z' h - TotalDegreeTopCondition N z h) ∧
      radius h' ^ 2 - radius h ^ 2 - 2 * (TotalDegreeTopCondition N z' h - TotalDegreeTopCondition N z h) ≤ 2 * (∑ v ∈ N, dist (z v) (z' v)) ^ 2 := by
  refine ⟨by linarith [H'.powLeDist H.fin, H.eq, sq_nonneg (dist h h')], ?_⟩
  linarith [subLeDist_34 N z z' h h', H.eq, H'.eq, H.le h' H'.fin, integrableOnEqIoi h h', matrixIdentity h h',
    sq_nonneg (∑ v ∈ N, dist (z v) (z' v) - dist h h'), sq_nonneg (∑ v ∈ N, dist (z v) (z' v))]
end submonoidEnd
theorem Data.eRealSubmonoidEnd {k : ℕ} (D : Data M k) (Λ : Frobenius K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) : submonoidEnd.DegMatrixCondition N z (D.saturatedFiltration.submonoidEnd_3 Λ 0) := by
  have enum : OfLeAddMulInfiniteTheory.OnePointInjInjectiveData N nd := ⟨OfLeAddMulInfiniteTheory.injectiveInProof_27 D hg, hN⟩
  have fin : (D.saturatedFiltration.submonoidEnd_3 Λ 0).MatrixSubmonoidEndCondition := (D.saturatedFiltration.matrixENNRealLe 0).1
  exact ⟨fin, fun _ => OfLeAddMulInfiniteTheory.matrixBound_85 D Λ hg enum hz,
    ((OfLeAddMulInfiniteTheory.matrixBound_85 D Λ hg enum hz fin).trans_eq (matrixEqPow _)).antisymm (OfLeAddMulInfiniteTheory.powBoundInProof_308 D Λ hg enum hz)⟩
end BinaryForms
end ArithmeticProofFramework

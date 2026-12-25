module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.ContinuousGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd
variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F)
theorem matrixIdentity_50 : isIntegralToSubring s z (coeffEqSupport Λ z') = conePairing z z' := by
  rw [isIntegralToSubring, coeffEqSupport, L2Filtration.ioiDegIdentity, matrixIdentity, L2Filtration.degIdentityTopIdentityGt]
  exact congrArg (L2Filtration.integratedDegree · z') (funext fun S => submonoidEnd_2.matrixIdentity_50 s z S)
theorem valueEqZero_29 : isIntegralToSubring s (0 : M.F) ξ = 0 := OfLeAddMulLipschitzWithTheory.valueEqZero_29 ξ s
theorem valueEqZero_801 : isIntegralToSubring s z (0 : submonoidEnd Λ M) = 0 := L2Filtration.ioiDegEqZero (OfLeAddMulLipschitzWithTheory.submonoidEndEqZero s z)
theorem mulIdentity_37 (a : ℝ≥0) : isIntegralToSubring s z (a • ξ) = a * isIntegralToSubring s z ξ := OfLeAddMulLipschitzWithTheory.mulIdentity_37 s z a ξ
theorem matrixIdentity_64 (a : ℝ≥0) : matrixInProof_16 (a • ξ) = a * ξ.matrixInProof_16 :=
  L2Filtration.stepIdentity_48 (submonoidEnd_2.subEqBot_7 (Λ := Λ) (M := M) ▸ submonoidEnd_2.valueEqZero_43 ⊥) (submonoidEnd_2.subEqTop_4 (Λ := Λ) (M := M) ▸ submonoidEnd_2.valueEqZero_43 ⊤) a ξ
theorem subLeDist_5 : isIntegralToSubring s z ξ - isIntegralToSubring s z η ≤ radius z * dist ξ η := OfLeAddMulLipschitzWithTheory.subLeDist_5 ξ η s z
theorem addBound_8 : isIntegralToSubring s z ξ + conePairing (coeffEqSupport Λ z') ξ ≤ isIntegralToSubring s (z ⊞₂ z') ξ :=
  OfLeAddMulLipschitzWithTheory.continuousFstLe (F := fun ξ => isIntegralToSubring s z ξ + conePairing (coeffEqSupport Λ z') ξ) (by unfold conePairing radius; fun_prop) (by fun_prop)
    (fun f c => OfLeAddMulLipschitzWithTheory.piFiniteIccLe c f s z z') ξ
theorem matrixBound_3 : isIntegralToSubring s z ξ ≤ conePairing z (ξ.ringHomBound s) :=
  OfLeAddMulLipschitzWithTheory.continuousFstLe (by fun_prop) (continuousGtMatrix.comp (continuous_const.prodMk (OfLeAddMulLipschitzWithTheory.continuousGt_7 s)))
    (fun f c => OfLeAddMulLipschitzWithTheory.matrixBound_46 c f s z) ξ
theorem subLeDist_7 : (isIntegralToSubring s z ξ - isIntegralToSubring s z' ξ) - (isIntegralToSubring s z η - isIntegralToSubring s z' η) ≤ dist z z' * dist ξ η :=
  OfLeAddMulLipschitzWithTheory.isClosedLeClosureSubsetLe_2 (F := fun ξ η => (isIntegralToSubring s z ξ - isIntegralToSubring s z' ξ) - (isIntegralToSubring s z η - isIntegralToSubring s z' η))
    (G := fun ξ η => dist z z' * dist ξ η) (by fun_prop) (by fun_prop) (fun f c c' => OfLeAddMulLipschitzWithTheory.subLeDist_14 c c' f s z z') ξ η
theorem subLeDist : isIntegralToSubring s z ξ - isIntegralToSubring s z' ξ ≤ dist z z' * radius ξ := by
  simpa only [valueEqZero_801, sub_zero, radius] using subLeDist_7 ξ 0 s z z'
theorem leOfTendstoOfTendstoConstMul : IsGeodesicallyConcave fun z => isIntegralToSubring s z ξ := fun z z' t ht =>
  OfLeAddMulLipschitzWithTheory.continuousFstLe (F := fun ξ => (1 - t) * isIntegralToSubring s z ξ + t * isIntegralToSubring s z' ξ) (by fun_prop) (by fun_prop)
    (fun f c => OfLeAddMulLipschitzWithTheory.subIdentityMulLeftCommGt c f s z z' t ht) ξ
theorem matrixLeSub : conePairing ξ η - √(dist z z' ^ 2 + radius ξ ^ 2 - 2 * (isIntegralToSubring s z' ξ - isIntegralToSubring s z ξ)) * radius η ≤
    isIntegralToSubring s z' η - isIntegralToSubring s z η :=
  OfLeAddMulLipschitzWithTheory.isClosedLeClosureSubsetLe_2
    (F := fun ξ η => conePairing ξ η - √(dist z z' ^ 2 + radius ξ ^ 2 - 2 * (isIntegralToSubring s z' ξ - isIntegralToSubring s z ξ)) * radius η)
    (G := fun _ η => isIntegralToSubring s z' η - isIntegralToSubring s z η) (by unfold conePairing radius; fun_prop) (by fun_prop)
    (fun f c c' => OfLeAddMulLipschitzWithTheory.matrixLeSub_3 c c' f s z z') ξ η
theorem matrixLeGam (h : dist z z' * radius ξ ≤ isIntegralToSubring s z' ξ - isIntegralToSubring s z ξ) :
    dist z z' * conePairing ξ η ≤ radius ξ * (isIntegralToSubring s z' η - isIntegralToSubring s z η) := by
  rcases (valueNonneg ξ).eq_or_lt with h₀ | pos
  · rw [← h₀, iffDistEqZeroDistIdentity.1 h₀.symm, matrixEqZero_2, mul_zero, zero_mul]
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, dist z z' = a * radius ξ :=
    ⟨⟨dist z z' / radius ξ, div_nonneg dist_nonneg pos.le⟩, (div_mul_cancel₀ _ pos.ne').symm⟩
  have err := matrixLeSub (a • ξ) η s z z'
  rw [mulIdentity_37, mulIdentity_37, valuationIdentity_3, matrixIdentity_4, ← ha, Real.sqrt_eq_zero_of_nonpos, zero_mul, sub_zero] at err
  · rw [ha, mul_comm (a : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left err pos.le
  · have := mul_le_mul_of_nonneg_left h a.coe_nonneg
    rw [mul_left_comm, ← ha] at this
    linarith
section
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
theorem appIdentity_5 : (ξ.hom φ hφ).ringHomBound s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (ξ.ringHomBound s) := rfl
theorem monotoneZeroLeOneEq : isIntegralToSubring s (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) (ξ.hom φ hφ) = isIntegralToSubring s z ξ := by
  rw [isIntegralToSubring, hom, L2Filtration.ioiDegIdentity, funext (submonoidEnd_2.monotoneZeroLeOneEq φ hφ s z), isIntegralToSubring]
end
theorem algebraMapEqAdd [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.algebraMapInProof_7 γ).ringHomBound s = ξ.ringHomBound (γ • s) := rfl
theorem matrixIdentity_137 [DecidableEq K] (γ : GL (Fin 2) K) : conePairing (ξ.algebraMapInProof_7 γ) (η.algebraMapInProof_7 γ) = conePairing ξ η ∧ (ξ.algebraMapInProof_7 γ).matrixInProof_16 = ξ.matrixInProof_16 ∧
    isIntegralToSubring s z (ξ.algebraMapInProof_7 γ) = isIntegralToSubring (γ • s) z ξ :=
  ⟨L2Filtration.matrixIdentity_92 _ _ _ (submonoidEnd_2.algebraMapInProof_7 γ).map_inf ξ η, lintegral_congr fun a => submonoidEnd_2.algebraMapIdentity_103 γ (ξ.step a),
    (L2Filtration.ioiDegIdentity ..).trans (congrArg (L2Filtration.integratedDegree · ξ) (funext (submonoidEnd_2.algebraMapIdentity_34 γ s z)))⟩
theorem valuationBoundIdentity_15 : ξ.valuationBound_3.ringHomBound s = ξ.ringHomBound (Λ.up 1 s) := rfl
theorem matrixIdentity_252 : conePairing ξ.valuationBound_3 η.valuationBound_3 = conePairing ξ η ∧ ξ.valuationBound_3.matrixInProof_16 = Λ.q * ξ.matrixInProof_16 ∧
    isIntegralToSubring s ((Λ.q : ℝ≥0) • z) ξ.valuationBound_3 = Λ.q * isIntegralToSubring (Λ.up 1 s) z ξ :=
  ⟨L2Filtration.matrixIdentity_92 _ _ _ (submonoidEnd_2.valuationBound_3 (Λ := Λ) (M := M)).map_inf ξ η,
    (lintegral_congr fun a => submonoidEnd_2.valuationBoundEqMul_2 (ξ.step a)).trans (lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)),
    (L2Filtration.ioiDegIdentity ..).trans ((congrArg (L2Filtration.integratedDegree · ξ) (funext (submonoidEnd_2.valuationBoundEqMul s z))).trans
      (L2Filtration.mulIdentity_135 ..))⟩
theorem matrixIdentity_322 {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) :
    conePairing ξ η ≤ conePairing (ξ.valueNonnegPolynomialLe d) (η.valueNonnegPolynomialLe d) ∧ radius (ξ.valueNonnegPolynomialLe d) = radius ξ := L2Filtration.matrixIdentity_18 _ _ _ ξ η
end submonoidEnd
end BinaryForms
end ArithmeticProofFramework

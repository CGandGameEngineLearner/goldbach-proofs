module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.DistBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] [Infinite K] {M N : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem distGe_4 (hM : M.mass = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : L2Filtration.IsOpposite α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : BinaryForms.TopIntSmulSubData M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, L2Filtration.PairingsCancelOnSteps e.z e.z' (z v)) → L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' →
      SupportMonomialComapBoundStepStep e c (fun m => supportMonomial_3 p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((submoduleInProof_34 p T z).subInProof_12 j' (0 : K) (supportMonomial_3 p h j' 0 ϱ))
          ((supportMonomial_3 p h j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration ((submoduleInProof_34 p T z).subInProof_12 j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendstoGtValuationBound p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 (OpensIsAffineOpenCondition.distBound_151 hM h ϱ f (frobeniusData (Frobenius.ofPerfectRing K p) T z f).saturatedFiltration
    (inv_ne_zero ((Frobenius.ofPerfectRing K p).starPos f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hMulLeAdd j hj e c τ hτ
    (fun u hu => OpensIsAffineOpenCondition.valuationBoundBound_4 T z f u fun v hvImpl a => hu _ (hz v hvImpl a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((submonoidEnd.distBound_68 ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((L2Filtration.lipschitzWithInProof _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (submonoidEnd.distBound_68 ..).trans hf.le
theorem icoGe_2 (hM : M.mass = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (hz : ∀ v ∈ T, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ realInProof_75 : ℕ) : ∃ ϱ ≥ realInProof_75, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((submoduleInProof_34 p T z).subInProof_12 j' (0 : K) (supportMonomial_3 p H.hValueEqZero_2 j' 0 ϱ))
        ((supportMonomial_3 p H.hValueEqZero_2 j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration ((submoduleInProof_34 p T z).subInProof_12 j (0 : K) (supportMonomial_3 p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨hMulLeMulIdentity, hStepComapBound⟩ := matrixNonposMatrixIdentity H.stepInProof_3 H.hValueEqZero_2 H.comapBound.1 H.comapBound.2
  obtain ⟨hDistLeMulOfLe, hNeSubmodule⟩ := matrixIdentityHnEq H.stepInProof_3 H.hValueEqZero_2 (H.stepInProof_3.iffStepAddComm.1 hMulLeMulIdentity) (H.stepInProof_3.iffStepAddComm.1 hStepComapBound)
  have hDistLeMulOfLe : L2Filtration.IsOpposite (α ⊞₂ β) (α' ⊞₂ β') := hDistLeMulOfLe
  have hDistLeMulOfLe_2 {x} (h₁ : L2Filtration.PairingsCancelOnSteps α α' x) (h₂ : L2Filtration.PairingsCancelOnSteps β β' x) : L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') x :=
    hDistLeMulOfLe.iffStepAddComm.2 (hNeSubmodule x (H.stepInProof_3.iffStepAddComm.1 h₂) (H.hValueEqZero_2.iffStepAddComm.1 h₁))
  have fib (t) : L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') ((submoduleInProof_34 p T z).ringHomBound t) := submoduleIdentity_2 p T z t ▸ onePointLab p T z t hDistLeMulOfLe hz
  obtain ⟨hFibre, J, hJImpl, isOpenMemTarget⟩ := zIdentityLeMul hM H hβ (submoduleInProof_34 p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := distGe_4 (p := p) hM T z H.hValueEqZero_2 (max realInProof_75 hFibre) (half_pos hε)
  obtain ⟨e, c, comapBound, -, normLeBoundedContinuousFunction, sum⟩ := isOpenMemTarget (max realInProof_75 hFibre) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, hJImpl⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, valuationBound_2⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v hvImpl t => comapBound _ (hz v hvImpl t))
    (fun t => comapBound _ (hDistLeMulOfLe_2 H.hValueEqZero_2.constSmul hMulLeMulIdentity t)) (fun t => comapBound _ (hDistLeMulOfLe_2 H.hValueEqZero_2.constSmulConst hStepComapBound t)) (normLeBoundedContinuousFunction i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 hJImpl
  refine ⟨max realInProof_75 hFibre, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (lipschitzWithInProof_3 (supportMonomial_3 p H.hValueEqZero_2 (max j₀ j₂) 0 (max realInProof_75 hFibre)).valueNonnegPolynomialLe).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (valuationBound_2 _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end ArithmeticProofFramework.ResidueGeometry

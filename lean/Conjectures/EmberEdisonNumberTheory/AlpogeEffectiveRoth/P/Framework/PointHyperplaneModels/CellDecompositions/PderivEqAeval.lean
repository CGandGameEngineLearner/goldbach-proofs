module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.OnePointZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.ElimOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.ComputableSizedCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInftyTheory
variable [IsAlgClosed K] (hM : M.mass = 1) (X : PointHyperplaneModel a)
include hM
theorem icoEqTop {ε : ℝ} (hε : 0 < ε) : ∃ j₀ realInProof_75, ∀ j ≥ j₀, ∀ ϱ ≥ realInProof_75, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : ZModTailDistSigData X ε, Φ.H = X.topInProof_22 j θ ϱ ∧ (∀ Z, Φ.ElimInrCondition_2 0 Z) ∧ (∀ Y, Φ.elimInr ε Y) ∧ Φ.DerivationIntermediateFieldCondition 0 := by
  have hS := valueNonneg X.onePointInfty_3
  obtain ⟨η, hMulLeMulOfNonnegRightIdentity_4, hMulLeMulOfNonnegRightIdentity_3, hη⟩ := ((toSubmoduleBound_3 (E := fun η => 4 * (p + 1) * η * radius X.onePointInfty_3)
    (by fun_prop) (by simp) hε).and ((toSubmoduleBound_3 (E := fun η =>
      (p + 1) * (2 * η * radius X.onePointInfty_3) + p * (2 * η * radius (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have hMulEqMulNonneg_7 : 2 * η * radius X.onePointInfty_3 ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have cellInProof : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 (cellInProof.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨realInProof_75, hEventuallyAtTop⟩ :=
    eventually_atTop.1 ((L2Filtration.tendstoGtDist_2 (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, realInProof_75, fun j hj ϱ hLamBound_3 θ hθ => ?_⟩
  have valuationBound_2 := supportMonomialTop hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).truncate ϱ) + 2 / p ^ j ≤ η := by linarith [hMulLeAdd j hj, hEventuallyAtTop ϱ hLamBound_3]
  have h : AtTopMeasureCondition X j (supportMonomial_3 p X.antipodal j θ ϱ) η := ⟨valuationBound_2.inv, valuationBound_2.comapBound, valuationBound_2.isOpenMemTarget.trans le, valuationBound_2.valuationIff_2.trans le⟩
  refine ⟨{ H := arithmeticAllDegreesForm_2 X j (supportMonomial_3 p X.antipodal j θ ϱ)
            hToLinearMapIdentity := fun g _ => h.appHzAIdentityEq g
            smulTopEq := fun _ v hr => mulZeroEq X j _ hr v
            tail := fun A => by rw [distIdentity_79]; linarith
            norm := by rw [matrixIdentitySumIdentityEq, sub_self, abs_zero]; exact hε.le
            mean := by rw [valueEqZero_307, abs_zero]; exact hε.le
            comapBoundZeroLeOneLe := fun i hi => (h.comapBoundZeroLeOneLe i hi).trans hMulEqMulNonneg_7
            hMatrixBound_5 := h.powLeMul_7.trans hMulEqMulNonneg_7
            finsuppEqAdd := h.finsuppEqAdd.trans (add_le_add le_rfl hMulLeMulOfNonnegRightIdentity_3) }, rfl, fun Z hZImpl => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.aIdentity hZImpl
  · refine (h.existsArithmeticAbelianHeights hY).trans (add_le_add le_rfl (hMulLeMulOfNonnegRightIdentity_4.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (valueNonneg _)))
  · simpa using appCone_5 X j θ ϱ φ (hφ Unit) hn hk
theorem topEqSetoid (j θ ϱ) : X.topInProof_22 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (univInvFun_2 X.pointFiltration).subInProof_12 j (0 : K) (supportMonomial_3 p X.antipodal j θ ϱ) := by
  have keep := addIdentity_261 j (0 : K) X.zeroNeOneSub (fun s => (X.topConstSmul.setoidInProof_5 s).1)
    (supportMonomial_5 (p := p) X.antipodal j θ ϱ (topBox_2 X)) (supportMonomial_5 X.antipodal j θ ϱ (topBox X)) (1 / 2)
  simp only [(X.setoidIdentity_2 _).1, mul_one_div] at keep
  rw [topInProof_22, repIdentityZModEq, keep]
theorem subgroupZModEqSetoid (h : L2Filtration.IsOpposite (X.h 1) (X.f 1)) (j θ ϱ) :
    a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.topInProof_22 j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.evalIdentity_3.V') =
      (univInvFun_2 X.pointFiltration).subInProof_12 j (0 : K) (supportMonomial_3 p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := onePointIdentity_14 (p := p) (neg_ne_zero.2 one_ne_zero)
  have topInProof := (coneInProof_5 (a.hom (subgroupZMod_5 p 0 1)) (a.rank_hom_app _ Unit)).2 X.evalIdentity_3.antipodal
  have cells := appSupportMonomial (p := p) X.evalIdentity_3.antipodal j θ ϱ _ _ topInProof
  have hf : a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.f 0) = X.h 1 := by rw [evalIdentityIdentity, equivIdentity_3, Equiv.swap_apply_left]
  have hh : a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.h 0) = X.f 1 := by rw [evalIdentityIdentity_3, equivIdentity_2, Equiv.swap_apply_left]
  rw [supportMonomialIdentity_3 (p := p) topInProof h hf hh] at cells
  have setoidMembership : (fun s => FiniteMassSubmoduleSystem.mapFiltration (a.hom (subgroupZMod_5 p 0 1)) (a.rank_hom_app _ Unit) (X.evalIdentity_3.pointFiltration s)) = fun s => X.pointFiltration (γ • s) :=
    funext (evalIdentityEqSetoid_2 X h₁ h₂)
  rw [topEqSetoid hM, Action.smul, appHz_2 _ _ _ _ _ _ _ cells.1 cells.2, setoidMembership, ← zModEqOnePoint (p := p), subAppGt,
    h₂, mul_zero]
theorem ZModTailDistSigData.pderivEqAeval {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : ZModTailDistSigData X η) (c : BinaryForms.TopIntSmulSubData M),
    (∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) c.z = c.z ∧ a.smul (valuationEqOne_7 p succSuccInjective g) c.z' = c.z') →
    (∀ i ≤ 1, L2Filtration.PairingsCancelOnSteps c.z c.z' (X.f i) ∧ L2Filtration.PairingsCancelOnSteps c.z c.z' (X.h i)) →
    ∃ Φ' : ZModTailDistSigData X ε, (∀ v, Φ'.H v = c.valueNonnegPolynomialLe.mapFiltration (Φ.H v)) ∧ ∀ δ, Φ.DerivationIntermediateFieldCondition δ → Φ'.DerivationIntermediateFieldCondition δ := by
  obtain ⟨η, hMulLeMulOfNonnegRightIdentity_4, hMulLeMulOfNonnegRightIdentity_3, hη⟩ := ((toSubmoduleBound_3 (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((toSubmoduleBound_3 (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (radius X.onePointInfty_3 + η + radius (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv comapBound => ?_⟩
  have h : ComputableSizedCondition X c := ⟨inv, comapBound⟩
  have tail (A : ℝ≥0) : dist (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) ((c.valueNonnegPolynomialLe.mapFiltration Φ.H₀).truncate A) = dist Φ.H₀ (Φ.H₀.truncate A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, L2Filtration.distEqMax, L2Filtration.distEqMax, matrixAntisymmEq_2]
  refine ⟨{ H := fun v => c.valueNonnegPolynomialLe.mapFiltration (Φ.H v)
            hToLinearMapIdentity := fun g v hvImpl => by rw [h.infiniteCharPEq, Φ.hToLinearMapIdentity g v hvImpl]
            smulTopEq := fun r v hr => by rw [Φ.smulTopEq r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [matrixIdentityLipschitzWithEq]; exact Φ.norm.trans le
            mean := by rw [matrixAntisymmEq]; exact Φ.mean.trans le
            comapBoundZeroLeOneLe := fun i hi => (h.comapBoundZeroLeOneLe Φ i hi).trans le
            hMatrixBound_5 := (h.powLeMul_7 Φ).trans hMulLeMulOfNonnegRightIdentity_4
            finsuppEqAdd := (h.finsuppEqAdd Φ hM).trans (add_le_add le_rfl hMulLeMulOfNonnegRightIdentity_3) }, fun _ => rfl,
    fun δ intermediateFieldAlgebraicNumbers N φ hφ n n' hn hk => ?_⟩
  exact (intermediateFieldAlgebraicNumbers N φ hφ n n' hn hk).trans (appHz_3 c φ (hφ Unit) hn hk _)

end ArithmeticProofFramework.ResidueGeometry

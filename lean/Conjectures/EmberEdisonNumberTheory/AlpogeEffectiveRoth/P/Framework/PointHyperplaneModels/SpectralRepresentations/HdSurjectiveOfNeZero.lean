module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOne
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X Y Z : PointHyperplaneModel a}

theorem setoidGe (h : Compatible Z X) (s) : IdealIndRenameBindData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.pointFiltration s) :=
  (X.zeroNeOneSub.iffStepAddComm.1 (h.setoidInProof_5 s).1).stepCondition _
theorem zModOnePointGe (h : Compatible Z X) : IdealIndRenameBindData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    IdealIndRenameBindData ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.setoidInProof_5 (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.setoidInProof_5 OnePoint.infty
  rw [zModIdentity_16] at f₀
  rw [zModIdentity_59] at h₁
  exact ⟨((X.zeroNeOneSub.iffStepAddComm.1 (X.zeroNeOneSub.stepInProof f₀ f₁)).stepCondition _).smul _,
    ((X.zeroNeOneSub.iffStepAddComm.1 (X.zeroNeOneSub.stepInProof h₀ h₁)).stepCondition _).smul _⟩

def hdInProof_3 (Z X : PointHyperplaneModel a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem setoidIdentity_26 (h : Compatible Z X) (s t) :
    Z.F (pointVector s) ⊞₂ X.H (pointCovector t) = (Z.pointFiltration s ⊞₂ X.pointFiltration t) ⊞₂ hdInProof_3 Z X := by
  rw [← (Z.setoidIdentity_2 s).1, ← (X.setoidIdentity_2 t).2]
  exact IdealIndRenameBindData.elimBoxEq_2 (Z.zeroNeOneSub.smul _) (X.zeroNeOneSub.smul _).symm (setoidGe Z.topConstSmul s) (setoidGe h.symm t)
    (setoidGe h s).symm (setoidGe X.topConstSmul t).symm (zModOnePointGe h).1.symm

theorem topParEq_2 (h : Compatible Z X) {s t} (hst : s ≠ t) :
    (Z.F (pointVector s) ⊞₂ X.H (pointCovector t)) ⊞₂ (Z.F (pointVector t) ⊞₂ X.H (pointCovector s)) = hdInProof_3 Z X ⊞₂ hdInProof_3 Z X := by
  obtain ⟨topInProof, par⟩ := matrixIdentityHnEq (X.zeroNeOneSub.smul (1 / 2)).symm (Z.zeroNeOneSub.smul (1 / 2)) (zModOnePointGe h).1.symm
    (zModOnePointGe h).2.symm
  have comapBoundZeroLeOneLe := fun s t => IdealIndRenameBindData.box topInProof (par _ (setoidGe h s).symm (setoidGe Z.topConstSmul s))
    (par _ (setoidGe X.topConstSmul t).symm (setoidGe h.symm t))
  have zero := (matrixIdentityHnEq (X.setoidInProof_4 hst.symm) (Z.setoidInProof_4 hst) (setoidInProof_6 h hst).symm (setoidInProof_6 h hst.symm)).1
  rw [setoidIdentity_26 h, setoidIdentity_26 h, hdInProof_3,
    IdealIndRenameBindData.elimBoxEq_2 topInProof topInProof (comapBoundZeroLeOneLe s t) (comapBoundZeroLeOneLe t s) (comapBoundZeroLeOneLe s t) (comapBoundZeroLeOneLe t s) (matrixIdentitySmul topInProof), zero, xIdentity]

theorem SetoidCondition_3.finsuppEqAdd (hf : SetoidCondition_3 Z X) (h : Compatible Z X) {s t u} (hst : s ≠ t) (hsuImpl : s ≠ u) :
    Z.F (pointVector s) ⊞₂ X.H (pointCovector t) = Z.F (pointVector s) ⊞₂ X.H (pointCovector u) := by
  rw [setoidIdentity_26 h, setoidIdentity_26 h, hf s t u hst hsuImpl]

theorem subIdentity_127 {d : FpSpace p} {φ φ' : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hφ' : IsNonzeroFinitelySupported p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = d ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ ∧ toLinearMapOnePoint g (coordFunctional p 0 - coordFunctional p 1) = φ' := by
  have hψ : IsNonzeroFinitelySupported p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, hvImpl⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using hvImpl)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [toLinearMapOnePoint, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem SetoidCondition_3.natDegreeIdentity (hf : SetoidCondition_3 Z X) (h : Compatible Z X) {d : FpSpace p} {φ φ' : FpDual p} (hφ : IsNonzeroFinitelySupported p φ)
    (hφ' : IsNonzeroFinitelySupported p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.H_smul _ φ (inv_ne_zero hd), ← X.H_smul _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := subIdentity_127 (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.smul g) (hf.finsuppEqAdd h zModNeOnePoint zero_ne_one')
  rw [continuousContinuousEq, continuousContinuousEq, Z.smul_F g _ (valueNeZero_5 _), X.smul_H g _ (linearMapZeroApply _), X.smul_H g _ (linearMapZeroApply _),
    zModIdentity_16, zModEqSub, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def epsilonEpsilonSpec_3 (d : FpSpace p) : FpDual p := Classical.epsilon fun φ => IsNonzeroFinitelySupported p φ ∧ φ d ≠ 0
theorem valueNeZero_220 {d : FpSpace p} (hd : d ≠ 0) : IsNonzeroFinitelySupported p (epsilonEpsilonSpec_3 d) ∧ epsilonEpsilonSpec_3 d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := ringHomEqLamSubmodule ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => IsNonzeroFinitelySupported p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def hdInProof_4 (Z X : PointHyperplaneModel a) (d : FpSpace p) : M.F := Z.F d ⊞₂ X.H (epsilonEpsilonSpec_3 d)

section ThetaNullHeight
variable (hf : SetoidCondition_3 Z X) (h : Compatible Z X)
include hf h
theorem SetoidCondition_3.hdMapZeroEq {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    hdInProof_4 Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := valueNeZero_220 (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.natDegreeIdentity h hd'.1 hφ hd'.2 hd
theorem SetoidCondition_3.setoidConditionSubgroupZModEq (i : ℕ) : hdInProof_4 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.hdMapZeroEq h (eventuallyGtAtTopMono i) (by simp)
theorem SetoidCondition_3.zModEqOrNeEq (g : eventuallyFixingGL p) (d) (hd : d ≠ 0) : a.smul g (hdInProof_4 Z X d) = hdInProof_4 Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := valueNeZero_220 hd
  rw [hf.hdMapZeroEq h (d := g.1 d) (hφ.toLinearMapOnePoint g) (by simpa using h₁), hdInProof_4, continuousContinuousEq, Z.smul_F g d hd, X.smul_H g _ hφ]
theorem SetoidCondition_3.eqOrNeRootEq (c : ZMod p) (d) (hc : c ≠ 0) : hdInProof_4 Z X (c • d) = hdInProof_4 Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := valueNeZero_220 hd
  rw [hf.hdMapZeroEq h hφ (by simp [hc, h₁]), Z.F_smul c d hc, hdInProof_4]
theorem SetoidCondition_3.addIdentity_584 : hdInProof_4 Z X (e p 0 + e p 1) ⊞₂ hdInProof_4 Z X (e p 1) =
    hdInProof_4 Z X (e p 0) ⊞₂ hdInProof_4 Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → hdInProof_4 Z X (pointVector s) ⊞₂ hdInProof_4 Z X (pointVector t) = hdInProof_3 Z X ⊞₂ hdInProof_3 Z X := fun hst => by
    rw [hf.hdMapZeroEq h (linearMapZeroApply _) (mt iffSubgroupZModAtTop.1 hst.symm),
      hf.hdMapZeroEq h (linearMapZeroApply _) (mt iffSubgroupZModAtTop.1 hst), topParEq_2 h hst]
  have := (key onePointNeZMod.symm).trans (key zModNeOnePoint).symm
  rwa [zModIdentity_16, zModEqAdd_3] at this
end ThetaNullHeight

theorem eqOrNeElim (X : PointHyperplaneModel a) (i : ℕ) : L2Filtration.IsOpposite (X.f i) (X.h i) := X.valueEqZero_32 (eventuallyGtAtTopMono i) (by simp)
theorem onePoint_20 (h : Compatible Z X) (i j : ℕ) : IdealIndRenameBindData (X.f i) (X.h i) (Z.f j) :=
  (eqOrNeElim X i).iffStepAddComm.1 (h.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem eqOrNeElim_4 (h : Compatible Z X) (i j : ℕ) : IdealIndRenameBindData (X.f i) (X.h i) (Z.h j) :=
  (eqOrNeElim X i).iffStepAddComm.1 (h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem matrixEqZero_53 (h : Compatible Z X) {i j : ℕ} (ne : j ≠ i) : conePairing (Z.f i) (X.h j) = 0 := by
  rw [h.matrixEqIntegral_2 (eventuallyGtAtTopMono j) (valueNeZero_3 i), ite_eq_left (by simp [ne])]
theorem matrixEqZero_116 (h : Compatible Z X) : conePairing (Z.f 0) (X.f 1) = 0 := by
  have := onePoint_20 h 1 0
  rwa [IdealIndRenameBindData, matrixEqZero_53 h one_ne_zero, add_zero] at this
theorem matrixEqZero_112 (h : Compatible Z X) : conePairing (Z.h 0) (X.h 1) = 0 := by
  have := eqOrNeElim_4 h 1 0
  rwa [IdealIndRenameBindData, matrixIdentity, matrixEqZero_53 h.symm zero_ne_one, zero_add] at this

def SetoidCondition_3.mulMemOfReal (hf : SetoidCondition_3 Z X) (h : Compatible Z X) : SubDegLowFlagData a where
  F := hdInProof_4 Z X
  subgroupZMod_4 := hf.zModEqOrNeEq h
  smulEq := hf.eqOrNeRootEq h
  mean := by rw [hf.setoidConditionSubgroupZModEq h, L2Filtration.addIdentity, Z.mean, X.valueEqZero_89 (eventuallyGtAtTopMono 0), add_zero]
  hMatrixEqZero := by
    rw [hf.setoidConditionSubgroupZModEq h, hf.setoidConditionSubgroupZModEq h, IdealIndRenameBindData.matrixBound_24 (eqOrNeElim X 0).symm (eqOrNeElim X 1).symm (onePoint_20 h 0 0).symm
      (onePoint_20 h 0 1).symm (eqOrNeElim_4 X.topConstSmul 0 1).symm (onePoint_20 h 1 0).symm (onePoint_20 h 1 1).symm
      (eqOrNeElim_4 X.topConstSmul 1 0).symm, Z.conePairing_F_F_eq_zero, X.conePairing_H_H_eq_zero, matrixIdentity, matrixEqZero_53 h zero_ne_one, matrixEqZero_53 h one_ne_zero]
    ring
  addIdentity_9 := hf.addIdentity_584 h

theorem SetoidCondition_3.le (hf : SetoidCondition_3 Z X) (h : Compatible Z X) : Le X Z := by
  have iooCarrier : ∀ i, (hf.mulMemOfReal h).F (e p i) = Z.f i ⊞₂ X.h i := hf.setoidConditionSubgroupZModEq h
  have logInProof_5 : ∀ i, (hf.evalIdentity_3.mulMemOfReal h.evalIdentity_3).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.evalIdentity_3.setoidConditionSubgroupZModEq h.evalIdentity_3 i).trans (by rw [evalIdentityIdentity, evalIdentityIdentity_3])
  refine (existsIteEqLeft (hf.mulMemOfReal h) (hf.evalIdentity_3.mulMemOfReal h.evalIdentity_3) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have depGtSubring : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (iooCarrier i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← logInProof_5, PointHyperplaneModel.h, hH _ (eventuallyGtAtTopMono i), injectiveMonoIdentity]
    have kf : ∀ i, X.IsBalancedAt 0 (Y.f i) := fun i => X.antipodal.iffStepAddComm.2 <|
      depGtSubring i ▸ IdealIndRenameBindData.box X.antipodal (onePoint_20 h 0 i) (eqOrNeElim_4 X.topConstSmul 0 i)
    have hMap : ∀ i, X.IsBalancedAt 0 (Y.h i) := fun i => X.antipodal.iffStepAddComm.2 <|
      yh i ▸ IdealIndRenameBindData.box X.antipodal (eqOrNeElim_4 h 0 i) (onePoint_20 X.topConstSmul 0 i)
    refine ⟨Y, Compatible.symm ⟨kf 0, hMap 0, kf 1, hMap 1⟩, ?_, ?_⟩
    · rw [depGtSubring, boxMidIdentityEq, IdealIndRenameBindData.equivEqZero X.antipodal.symm (onePoint_20 h 0 0).symm]
    · rw [yh, boxMidIdentityEq, IdealIndRenameBindData.equivEqZero X.antipodal (eqOrNeElim_4 h 0 0)]
  · rw [iooCarrier, logInProof_5]
    exact (matrixIdentityHnEq X.antipodal.symm Z.antipodal (onePoint_20 h 0 0).symm (eqOrNeElim_4 h 0 0).symm).1
  · rw [iooCarrier, logInProof_5, IdealIndRenameBindData.matrixBound_24 (eqOrNeElim X 0).symm (eqOrNeElim X 1) (onePoint_20 h 0 0).symm (eqOrNeElim_4 h 0 1).symm
      (onePoint_20 X.topConstSmul 0 1).symm (onePoint_20 h 1 0) (eqOrNeElim_4 h 1 1) (eqOrNeElim_4 X.topConstSmul 1 0), Z.conePairing_F_H_eq_zero,
      matrixEqZero_112 h.symm, matrixEqZero_116 h, matrixIdentity, matrixEqZero_53 X.topConstSmul zero_ne_one]
    ring

end ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.PointHyperplaneModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.TendstoGeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ContTwoTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : FiniteMassSubmoduleSystem.{0} K}
variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} {c : Action (eventuallyFixingGL p) P}
structure IsPointHyperplaneModel (a : Action (eventuallyFixingGL p) M) (F : FpSpace p → M.F) (H : FpDual p → M.F) : Prop where
  smul_F : ∀ (g : eventuallyFixingGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smul_H : ∀ (g : eventuallyFixingGL p) φ, IsNonzeroFinitelySupported p φ → a.smul g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).firstMoment = 0
  antipodal : L2Filtration.IsOpposite (F (e p 0)) (H (coordFunctional p 0))
  conePairing_F_F_eq_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  conePairing_F_H_eq_zero : conePairing (F (e p 0)) (H (coordFunctional p 1)) = 0
  conePairing_H_H_eq_zero : conePairing (H (coordFunctional p 0)) (H (coordFunctional p 1)) = 0
  box_F_add_self_left : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  box_H_add_self_left : H (coordFunctional p 0 + coordFunctional p 1) ⊞₂ H (coordFunctional p 1) = H (coordFunctional p 0) ⊞₂ H (coordFunctional p 1)
def IsPointHyperplaneModel.toModel {F H} (h : IsPointHyperplaneModel a F H) : PointHyperplaneModel a := { h with F := F, H := H }
def ZModSubAppLeComapData.DifferentiableOnIccCondition (d : ZModSubAppLeComapData a b) (X : PointHyperplaneModel a) : Prop := L2Filtration.IsOpposite (d.linearMapIff (X.f 0)) (d.linearMapIff (X.h 0))
def ZModSubAppLeComapData.NullCondition (d : ZModSubAppLeComapData a b) (X : PointHyperplaneModel a) (Y : PointHyperplaneModel b) : Prop :=
  Y.f 0 = d.linearMapIff (X.f 0) ∧ Y.h 0 = d.linearMapIff (X.h 0)
namespace PointHyperplaneModel
variable {X Y Z : PointHyperplaneModel a}
private theorem xEqY_53 (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem meanMulZeroGt (t : ℝ≥0) (X : PointHyperplaneModel a) : IsPointHyperplaneModel a (fun d => t • X.F d) fun φ => t • X.H φ where
  smul_F g d hd := by rw [continuousContinuousEq_2, X.smul_F g d hd]
  smul_H g φ hφ := by rw [continuousContinuousEq_2, X.smul_H g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc]
  mean := by rw [L2Filtration.mulIdentity_2, X.mean, mul_zero]
  antipodal := X.antipodal.smul t
  conePairing_F_F_eq_zero := by rw [matrixIdentity_9, X.conePairing_F_F_eq_zero, mul_zero]
  conePairing_F_H_eq_zero := by rw [matrixIdentity_9, X.conePairing_F_H_eq_zero, mul_zero]
  conePairing_H_H_eq_zero := by rw [matrixIdentity_9, X.conePairing_H_H_eq_zero, mul_zero]
  box_F_add_self_left := by rw [← boxIdentity, ← boxIdentity, X.box_F_add_self_left]
  box_H_add_self_left := by rw [← boxIdentity, ← boxIdentity, X.box_H_add_self_left]
def smul (t : ℝ≥0) (X : PointHyperplaneModel a) : PointHyperplaneModel a := (meanMulZeroGt t X).toModel
instance : SMul ℝ≥0 (PointHyperplaneModel a) := ⟨smul⟩
@[simp] theorem nullConditionEq (t : ℝ≥0) (X : PointHyperplaneModel a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smulEqEq (t : ℝ≥0) (X : PointHyperplaneModel a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem meanAddZeroGt (h : Compatible X Y) : IsPointHyperplaneModel a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  smul_F g d hd := by rw [continuousContinuousEq, X.smul_F g d hd, Y.smul_F g d hd]
  smul_H g φ hφ := by rw [continuousContinuousEq, X.smul_H g φ hφ, Y.smul_H g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc, Y.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc, Y.H_smul c φ hc]
  mean := by rw [L2Filtration.addIdentity, X.mean, Y.mean, add_zero]
  antipodal := Y.antipodal.box X.antipodal h.1 h.2.1
  conePairing_F_F_eq_zero := valueEqZero_237 X.antipodal Y.antipodal h.1 (eqOrNeElim_2 X.topConstSmul 0 1) (eqOrNeElim_2 h.symm 0 1) (eqOrNeElim_2 h 0 1)
    (eqOrNeElim_2 Y.topConstSmul 0 1) X.conePairing_F_F_eq_zero (valueEqZero_155 h zero_ne_one) (valueEqZero_155 h.symm zero_ne_one) Y.conePairing_F_F_eq_zero
  conePairing_F_H_eq_zero := valueEqZero_237 X.antipodal Y.antipodal h.1 (eqOrNeElim_3 X.topConstSmul 0 1) (eqOrNeElim_3 h.symm 0 1) (eqOrNeElim_3 h 0 1)
    (eqOrNeElim_3 Y.topConstSmul 0 1) X.conePairing_F_H_eq_zero (valueEqZero_255 h zero_ne_one) (valueEqZero_255 h.symm zero_ne_one) Y.conePairing_F_H_eq_zero
  conePairing_H_H_eq_zero := valueEqZero_237 X.antipodal.symm Y.antipodal.symm h.2.1.symm (eqOrNeElim_3 X.topConstSmul 0 1).symm
    (eqOrNeElim_3 h.symm 0 1).symm (eqOrNeElim_3 h 0 1).symm (eqOrNeElim_3 Y.topConstSmul 0 1).symm X.conePairing_H_H_eq_zero
    (valueEqZero_297 h zero_ne_one) (valueEqZero_297 h.symm zero_ne_one) Y.conePairing_H_H_eq_zero
  box_F_add_self_left := by
    rw [inrOneSmulEq h (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 1) (by simp),
      inrOneSmulEq h (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 1) (by simp), X.box_F_add_self_left, Y.box_F_add_self_left]
  box_H_add_self_left := by
    rw [inrOneSmulEq_2 h (u := e p 0) addIdentityZMod (by simp) (eventuallyGtAtTopMono 1) (by simp),
      inrOneSmulEq_2 h (u := e p 0) (eventuallyGtAtTopMono 0) (by simp) (eventuallyGtAtTopMono 1) (by simp), X.box_H_add_self_left, Y.box_H_add_self_left]
def box (X Y : PointHyperplaneModel a) (h : Compatible X Y) : PointHyperplaneModel a := (meanAddZeroGt h).toModel
@[simp] theorem boxIdentity_6 (h : Compatible X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem boxIdentity_8 (h : Compatible X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def IsBoxSum (X Y Z : PointHyperplaneModel a) : Prop := Compatible X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def Le (X Z : PointHyperplaneModel a) : Prop := ∃ Y, IsBoxSum X Y Z
theorem boxConditionBox (h : Compatible X Y) : IsBoxSum X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem iteEqLeftGt_2 (X : PointHyperplaneModel a) :
    IsPointHyperplaneModel (a.comp (rankLeMinpoly p)) (fun d => X.H (finsuppLinearCombination d))
      fun φ => open Classical in if IsNonzeroFinitelySupported p φ then X.F (injectiveMono_2 φ) else 0 where
  smul_F g d hd := by rw [Action.subAppEq, X.smul_H _ _ (injectiveMono hd), ← eventuallyForallGeAtTopEq]
  smul_H g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.toLinearMapOnePoint g), Action.subAppEq, X.smul_F _ _ (injectiveMonoNeZero hφ), injectiveMonoIdentity_2 g hφ]
  F_smul c d hc := by rw [finsuppLapplyIfCongrEq, X.H_smul c _ hc]
  H_smul c φ hc := by
    by_cases hφ : IsNonzeroFinitelySupported p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), convLhsSmulNeZeroEq hc hφ, X.F_smul c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (iffSmulSmulInvMulCancel hc).1 hφ)]
  mean := by rw [finsuppLapplyIdentity_3, X.valueEqZero_89 (eventuallyGtAtTopMono 0)]
  antipodal := by simpa only [finsuppLapplyIdentity_3, ite_eq_left (eventuallyGtAtTopMono _), injectiveMonoIdentity] using X.antipodal.symm
  conePairing_F_F_eq_zero := by simpa only [finsuppLapplyIdentity_3] using X.conePairing_H_H_eq_zero
  conePairing_F_H_eq_zero := by
    simpa only [finsuppLapplyIdentity_3, ite_eq_left (eventuallyGtAtTopMono _), injectiveMonoIdentity] using valueEqZero_199 X.topConstSmul zero_ne_one
  conePairing_H_H_eq_zero := by simpa only [ite_eq_left (eventuallyGtAtTopMono _), injectiveMonoIdentity] using X.conePairing_F_F_eq_zero
  box_F_add_self_left := by simpa only [addIdentity_239, finsuppLapplyIdentity_3] using X.box_H_add_self_left
  box_H_add_self_left := by
    simpa only [ite_eq_left (eventuallyGtAtTopMono _), ite_eq_left addIdentityZMod, injectiveMonoIdentity, addIdentity_188] using X.box_F_add_self_left
def evalIdentity_3 (X : PointHyperplaneModel a) : PointHyperplaneModel (a.comp (rankLeMinpoly p)) := (iteEqLeftGt_2 X).toModel
theorem evalIdentityIdentity_12 (X : PointHyperplaneModel a) (d) : X.evalIdentity_3.F d = X.H (finsuppLinearCombination d) := rfl
theorem evalIdentityIdentity_20 (X : PointHyperplaneModel a) {φ} (h : IsNonzeroFinitelySupported p φ) : X.evalIdentity_3.H φ = X.F (injectiveMono_2 φ) := ite_eq_left h
@[simp] theorem evalIdentityIdentity (X : PointHyperplaneModel a) (i) : X.evalIdentity_3.f i = X.h i := by
  rw [f, evalIdentityIdentity_12 X, finsuppLapplyIdentity_3]
@[simp] theorem evalIdentityIdentity_3 (X : PointHyperplaneModel a) (i) : X.evalIdentity_3.h i = X.f i := by
  rw [h, evalIdentityIdentity_20 X (eventuallyGtAtTopMono i), injectiveMonoIdentity]
theorem zModGt_40 (X : PointHyperplaneModel a) (ι : ℕ ↪ ℕ) :
    IsPointHyperplaneModel (a.comp (valuationEqOne_7 p ι)) (fun d => X.F (zMod_14 ι d)) fun φ => X.H (finsuppLcomapDomain ι φ) := by
  obtain ⟨g, hvImpl, hφ⟩ := iciBound (p := p) ι
  have f₀ : X.F (zMod_14 ι (e p 0)) = a.smul g (X.f 0) := by rw [X.smul_F g _ (valueNeZero_3 0), hvImpl _ (by simp)]
  have f₁ : X.F (zMod_14 ι (e p 1)) = a.smul g (X.f 1) := by rw [X.smul_F g _ (valueNeZero_3 1), hvImpl _ (by simp)]
  have f₂ : X.F (zMod_14 ι (e p 0 + e p 1)) = a.smul g (X.F (e p 0 + e p 1)) := by
    rw [X.smul_F g _ addNeZero_3, hvImpl _ (by simp)]
  have h₀ : X.H (finsuppLcomapDomain ι (coordFunctional p 0)) = a.smul g (X.h 0) := by rw [X.smul_H g _ (eventuallyGtAtTopMono 0), ← hφ _ (by simp)]
  have h₁ : X.H (finsuppLcomapDomain ι (coordFunctional p 1)) = a.smul g (X.h 1) := by rw [X.smul_H g _ (eventuallyGtAtTopMono 1), ← hφ _ (by simp)]
  have h₂ : X.H (finsuppLcomapDomain ι (coordFunctional p 0 + coordFunctional p 1)) = a.smul g (X.H (coordFunctional p 0 + coordFunctional p 1)) := by
    rw [X.smul_H g _ addIdentityZMod, ← hφ _ (by simp)]
  exact {
    smul_F g d hd := by
      rw [Action.subAppEq, X.smul_F _ _ ((map_ne_zero_iff _ (injectiveInProof_8 ι)).2 hd), zModIdentity_22]
    smul_H g φ hφ := by rw [Action.subAppEq, X.smul_H _ _ (hφ.finsuppLcomapDomain ι), ← rangeLinearEquivEq]
    F_smul c d hc := by rw [LinearMap.map_smul, X.F_smul c _ hc]
    H_smul c φ hc := by rw [smulSomeEqIteEq, X.H_smul c _ hc]
    mean := by rw [zModIdentity_10, X.normIdentity (valueNeZero_3 _)]
    antipodal := by rw [f₀, h₀]; exact (coneInProof_5 _ _).2 X.antipodal
    conePairing_F_F_eq_zero := by rw [f₀, f₁]; exact (matrixIdentity_20 _ _ _ _).trans X.conePairing_F_F_eq_zero
    conePairing_F_H_eq_zero := by rw [f₀, h₁]; exact (matrixIdentity_20 _ _ _ _).trans X.conePairing_F_H_eq_zero
    conePairing_H_H_eq_zero := by rw [h₀, h₁]; exact (matrixIdentity_20 _ _ _ _).trans X.conePairing_H_H_eq_zero
    box_F_add_self_left := by rw [f₀, f₁, f₂, ← continuousContinuousEq, ← continuousContinuousEq, X.box_F_add_self_left]
    box_H_add_self_left := by rw [h₀, h₁, h₂, ← continuousContinuousEq, ← continuousContinuousEq, X.box_H_add_self_left] }
def finrankBound (X : PointHyperplaneModel a) (ι : ℕ ↪ ℕ) : PointHyperplaneModel (a.comp (valuationEqOne_7 p ι)) := (zModGt_40 X ι).toModel
@[simp] theorem coeffIdentity_10 (X : PointHyperplaneModel a) (ι i) : (X.finrankBound ι).f i = X.f (ι i) := congrArg X.F (zModIdentity_10 ι i)
@[simp] theorem finrankBoundIdentity_2 (X : PointHyperplaneModel a) (ι i) : (X.finrankBound ι).h i = X.h (ι i) := congrArg X.H (finsuppLapplyIdentity ι i)
theorem smulEqGt (d : ZModSubAppLeComapData a b) (h : d.DifferentiableOnIccCondition X) :
    IsPointHyperplaneModel b (fun v => d.linearMapIff (X.F v)) fun φ => d.linearMapIff (X.H φ) := by
  have kf := eqOrNeElim_2 X.topConstSmul 0 1
  have hMap := eqOrNeElim_3 X.topConstSmul 0 1
  have s₀ := eventuallyGtAtTopMono (p := p) 0
  have s₁ := eventuallyGtAtTopMono (p := p) 1
  have s₂ := addIdentityZMod (p := p)
  exact {
    smul_F g v hvImpl := by rw [← d.zModEq, X.smul_F g v hvImpl]
    smul_H g φ hφ := by rw [← d.zModEq, X.smul_H g φ hφ]
    F_smul c v hc := by rw [X.F_smul c v hc]
    H_smul c φ hc := by rw [X.H_smul c φ hc]
    mean := (matrixAntisymmEq _ _).trans X.mean
    antipodal := h
    conePairing_F_F_eq_zero := (matrixIdentity _ _).trans ((matrixIdentity_36 _ h kf).2.1.trans ((matrixIdentity _ _).trans X.conePairing_F_F_eq_zero))
    conePairing_F_H_eq_zero := (matrixIdentity _ _).trans ((matrixIdentity_36 _ h hMap).2.1.trans ((matrixIdentity _ _).trans X.conePairing_F_H_eq_zero))
    conePairing_H_H_eq_zero := (matrixIdentity _ _).trans ((matrixIdentity_36 _ h hMap).2.2.trans ((matrixIdentity _ _).trans X.conePairing_H_H_eq_zero))
    box_F_add_self_left := by
      have k : L2Filtration.PairingsCancelOnSteps (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.topConstSmul.impTopSmulEq s₀ (by simp) (valueNeZero_3 1) (.inl (by simp))
      rw [boxMidIdentityEq, ← matrixIdentityConeEq d h s₀ (by simp) k, boxMidIdentityEq, X.box_F_add_self_left, boxMidIdentityEq,
        matrixIdentityConeEq d h s₀ (by simp) kf, boxMidIdentityEq]
    box_H_add_self_left := by
      have k : L2Filtration.PairingsCancelOnSteps (X.f 0) (X.H (coordFunctional p 0 + coordFunctional p 1)) (X.h 1) :=
        X.topConstSmul.impTopLeftNeZeroOfSmul s₂ (by simp) s₁ (.inl (by simp))
      rw [boxMidIdentityEq, ← matrixIdentityConeEq_2 d h s₂ (by simp) k, boxMidIdentityEq, X.box_H_add_self_left, boxMidIdentityEq,
        matrixIdentityConeEq_2 d h s₀ (by simp) hMap, boxMidIdentityEq] }
def map (X : PointHyperplaneModel a) (d : ZModSubAppLeComapData a b) (h : d.DifferentiableOnIccCondition X) : PointHyperplaneModel b := (smulEqGt d h).toModel
theorem topInProof_37 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : i.valueNonnegPolynomialLe.DifferentiableOnIccCondition X := (coneInProof_5 _ _).2 X.antipodal
def topNullCondition (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) : PointHyperplaneModel b := X.map i.valueNonnegPolynomialLe (topInProof_37 i X)
@[simp] theorem nullConditionEq_3 (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) (v) : (X.topNullCondition i).F v = i.linearMapIff (X.F v) := rfl
@[simp] theorem nullConditionEq_2 (X : PointHyperplaneModel a) (i : SubAppZModLeComapData a b) (φ) : (X.topNullCondition i).H φ = i.linearMapIff (X.H φ) := rfl
theorem nullCondition_6 (d : ZModSubAppLeComapData a b) (h : d.DifferentiableOnIccCondition X) : d.NullCondition X (X.map d h) := ⟨rfl, rfl⟩
theorem nullCondition_7 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : i.valueNonnegPolynomialLe.NullCondition X (X.topNullCondition i) := ⟨rfl, rfl⟩
theorem evalIdentityFinrankBoundEq_2 (i : SubAppZModLeComapData a b) (t : ℝ≥0) (X : PointHyperplaneModel a) : (t • X).topNullCondition i = t • X.topNullCondition i :=
  xEqY_53 (fun _ => coneIdentity_2 i.hom (i.logLeNatAbs Unit) t _) fun _ => coneIdentity_2 i.hom (i.logLeNatAbs Unit) t _
theorem evalIdentityIdentity_18 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) : X.evalIdentity_3.topNullCondition (i.finrankBound (rankLeMinpoly p)) = (X.topNullCondition i).evalIdentity_3 :=
  xEqY_53 (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.linearMapIff (IsNonzeroFinitelySupported p φ) _ _).trans (if_congr Iff.rfl rfl (coneEqZero i.hom (i.logLeNatAbs Unit)))
theorem evalIdentityIdentity_6 (t : ℝ≥0) (X : PointHyperplaneModel a) : (t • X).evalIdentity_3 = t • X.evalIdentity_3 :=
  xEqY_53 (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (IsNonzeroFinitelySupported p φ) _ _).trans (if_congr Iff.rfl rfl (RadialMetricAction.valueEqZero_10 t))).symm
theorem finrankBoundIdentity_4 (t : ℝ≥0) (X : PointHyperplaneModel a) (ι) : (t • X).finrankBound ι = t • X.finrankBound ι := rfl

theorem Compatible.smul (h : Compatible X Y) (s t : ℝ≥0) : Compatible (s • X) (t • Y) :=
  have k : ∀ {z}, Y.IsBalancedAt 0 z → (t • Y).IsBalancedAt 0 (s • z) := fun hz => Y.antipodal.smulStepCondition (Y.antipodal.smulStep hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem IsBoxSum.comapAlgebraMap_2 (h : IsBoxSum X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem IsBoxSum.eventuallyAllEventuallyAllFiniteGt (h : IsBoxSum X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.comapAlgebraMap_2.F (valueNeZero_3 i)
private theorem IsBoxSum.boxConditionTheoreEq (h : IsBoxSum X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.comapAlgebraMap_2.H (eventuallyGtAtTopMono i)
private theorem IsBoxSum.boxConditionEq (h : IsBoxSum X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.eventuallyAllEventuallyAllFiniteGt, h.boxConditionTheoreEq, boxMidIdentityEq (X.f i), boxMidIdentityEq (X.h i), (eqOrNeElim X i).xIdentity_4 (eqOrNeElim_2 h.1.symm i i),
    (eqOrNeElim X i).symm.xIdentity_4 (eqOrNeElim_3 h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem IsBoxSum.topBoxCondition {W} (h : IsBoxSum X Y Z) (hX : Compatible X W) (hY : Compatible Y W) : Compatible Z W := by
  rw [Compatible, h.eventuallyAllEventuallyAllFiniteGt, h.boxConditionTheoreEq, h.eventuallyAllEventuallyAllFiniteGt, h.boxConditionTheoreEq]
  exact ⟨W.antipodal.stepInProof hX.1 hY.1, W.antipodal.stepInProof hX.2.1 hY.2.1, W.antipodal.stepInProof hX.2.2.1 hY.2.2.1,
    W.antipodal.stepInProof hX.2.2.2 hY.2.2.2⟩
theorem IsBoxSum.topBoxCondition_2 {W} (h : IsBoxSum X Y Z) (hX : Compatible X W) (hZImpl : Compatible Z W) : Compatible Y W := by
  rw [Compatible, (h.boxConditionEq 0).1, (h.boxConditionEq 0).2, (h.boxConditionEq 1).1, (h.boxConditionEq 1).2]
  exact ⟨W.antipodal.stepInProof hZImpl.1 hX.2.1, W.antipodal.stepInProof hZImpl.2.1 hX.1, W.antipodal.stepInProof hZImpl.2.2.1 hX.2.2.2,
    W.antipodal.stepInProof hZImpl.2.2.2 hX.2.2.1⟩
theorem IsBoxSum.symm (h : IsBoxSum X Y Z) : IsBoxSum Y X Z :=
  ⟨h.1.symm, h.2.1.trans (boxMidIdentityEq _ _), h.2.2.trans (boxMidIdentityEq _ _)⟩
theorem IsBoxSum.F (h : IsBoxSum X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.comapAlgebraMap_2.F hd
theorem IsBoxSum.H (h : IsBoxSum X Y Z) {φ} (hφ : IsNonzeroFinitelySupported p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.comapAlgebraMap_2.H hφ
theorem IsBoxSum.setoidInProof (h : IsBoxSum X Y Z) (s) : Z.pointFiltration s = X.pointFiltration s ⊞₂ Y.pointFiltration s := by
  rw [PointHyperplaneModel.pointFiltration, h.F (valueNeZero_5 s), h.H (linearMapZeroApply s),
    inrOneSmulEq_3 h.1 (valueNeZero_5 s) (linearMapZeroApply s) (iffSubgroupZModAtTop.2 rfl), boxIdentity]
  rfl
theorem IsBoxSum.tendstoGtAtTop_4 {W} (h : IsBoxSum X Y Z) (hX : Compatible X W) (hY : Compatible Y W) :
    pairing Z W = pairing X W + pairing Y W := by
  rw [PointHyperplaneModel.pairing, h.2.1, matrixIdentity, W.antipodal.matrixIdentity_15 hX.1 hY.1, matrixIdentity (W.f 0), matrixIdentity (W.f 0)]
theorem IsBoxSum.differentiableGtEval (h : IsBoxSum X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.boxConditionEq 0
theorem IsBoxSum.smul (h : IsBoxSum X Y Z) (t : ℝ≥0) : IsBoxSum (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (boxIdentity _ _ _), (congrArg (t • ·) h.2.2).trans (boxIdentity _ _ _)⟩
theorem boxCondition_3 (X : PointHyperplaneModel a) (s t : ℝ≥0) : IsBoxSum (s • X) (t • X) ((s + t) • X) :=
  ⟨X.topConstSmul.smul s t, (addIdentity_5 _ _ _).symm, (addIdentity_5 _ _ _).symm⟩
theorem smulEqSetoid (t : ℝ≥0) (X : PointHyperplaneModel a) (s) : (t • X).pointFiltration s = t • X.pointFiltration s := by
  rw [pointFiltration, pointFiltration, nullConditionEq, smulEqEq, ← boxIdentity, ← mul_smul, ← mul_smul, mul_comm]
theorem mulIdentity_29 (s t : ℝ≥0) (X : PointHyperplaneModel a) : s • t • X = (s * t) • X :=
  xEqY_53 (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem xIdentity_5 (X : PointHyperplaneModel a) : (1 : ℝ≥0) • X = X :=
  xEqY_53 (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem Le.topBoxCondition (h : Le X Y) : Compatible X Y :=
  have ⟨_, hs⟩ := h
  (hs.topBoxCondition X.topConstSmul hs.1.symm).symm
theorem Le.reflImpl (X : PointHyperplaneModel a) : Le X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, xIdentity_5] using boxCondition_3 X 1 0⟩
theorem Le.trans (h : Le X Y) (h' : Le Y Z) (hc : Compatible X Z) : Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : Compatible X E := (hE.topBoxCondition_2 (Le.topBoxCondition ⟨D, hD⟩).symm hc.symm).symm
  have hDE : Compatible D E := hD.topBoxCondition_2 hXE hE.1
  refine ⟨D.box E hDE, ((boxConditionBox hDE).topBoxCondition hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.antipodal.elimShiftEq hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.antipodal.symm.elimShiftEq hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem Le.smul (h : Le X Y) (t : ℝ≥0) : Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem Le.congr {X' Y'} (h : Le X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem actSmul (X : PointHyperplaneModel a) {s t : ℝ≥0} (h : s ≤ t) : Le (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using boxCondition_3 X s (t - s)⟩
theorem Compatible.evalIdentity_3 (h : Compatible X Y) : Compatible X.evalIdentity_3 Y.evalIdentity_3 := by
  simp only [Compatible, IsBalancedAt, evalIdentityIdentity, evalIdentityIdentity_3]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem Compatible.finrankBound (h : Compatible X Y) (ι) : Compatible (X.finrankBound ι) (Y.finrankBound ι) := by
  simp only [Compatible, IsBalancedAt, coeffIdentity_10, finrankBoundIdentity_2]
  exact ⟨eqOrNeElim_2 h _ _, eqOrNeElim_3 h _ _, eqOrNeElim_2 h _ _, eqOrNeElim_3 h _ _⟩
theorem Le.evalIdentity_3 (h : Le X Y) : Le X.evalIdentity_3 Y.evalIdentity_3 :=
  h.elim fun D hD => ⟨D.evalIdentity_3, hD.1.evalIdentity_3, by simpa only [evalIdentityIdentity] using hD.2.2, by simpa only [evalIdentityIdentity_3] using hD.2.1⟩
private theorem iffAndCongrElim (i : SubAppZModLeComapData a b) : Compatible (X.topNullCondition i) (Y.topNullCondition i) ↔ Compatible X Y :=
  have k : ∀ {z}, (Y.topNullCondition i).IsBalancedAt 0 (i.linearMapIff z) ↔ Y.IsBalancedAt 0 z := coneInProof_4 i.hom (i.logLeNatAbs Unit)
  and_congr k (and_congr k (and_congr k k))
theorem Le.topNullCondition (h : Le X Y) (i : SubAppZModLeComapData a b) : Le (X.topNullCondition i) (Y.topNullCondition i) :=
  h.elim fun D hD => ⟨D.topNullCondition i, (iffAndCongrElim i).2 hD.1,
    (congrArg i.linearMapIff hD.2.1).trans (coneIdentity i.hom (i.logLeNatAbs Unit) _ _),
    (congrArg i.linearMapIff hD.2.2).trans (coneIdentity i.hom (i.logLeNatAbs Unit) _ _)⟩
theorem iffSetoidMatrix (i : SubAppZModLeComapData a b) : Compatible (X.topNullCondition i) (Y.topNullCondition i) ↔ Compatible X Y := iffAndCongrElim i
theorem setoidIdentity_5 (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a) (s) : (X.topNullCondition i).pointFiltration s = i.linearMapIff (X.pointFiltration s) :=
  ((coneIdentity_2 i.hom (i.logLeNatAbs Unit) _ _).trans (congrArg _ (coneIdentity i.hom (i.logLeNatAbs Unit) _ _))).symm
theorem evalIdentityEqSetoid : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) s, X.evalIdentity_3.pointFiltration s = X.pointFiltration (γ • s) := by
  refine ⟨ContTwoTheory.matrixGeneralLinearGroup p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, polynomialEqMvPolynomial⟩, c', hc', ec'⟩ := zModDistinct_2 s
  rw [pointFiltration, pointFiltration, evalIdentityIdentity_12, evalIdentityIdentity_20 X (linearMapZeroApply s), polynomialEqMvPolynomial, ec', injectiveMonoEqU (smul_ne_zero hc' (valueNeZero_5 _)),
    X.F_smul c' _ hc', X.H_smul c _ hc, boxMidIdentityEq]
private theorem limUnderGt (X : ℕ → PointHyperplaneModel a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    IsPointHyperplaneModel a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have tFImpl : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun hvImpl => tendsto_nhds_limUnder ((yIdentity_21 hx hvImpl).imp fun _ h => h.1)
  have logInProof_18 : ∀ {φ}, IsNonzeroFinitelySupported p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((yIdentity_22 hx' hφ).imp fun _ h => h.1)
  have f₀ := tFImpl (valueNeZero_3 0)
  have f₁ := tFImpl (valueNeZero_3 1)
  have h₀ := logInProof_18 (eventuallyGtAtTopMono 0)
  have h₁ := logInProof_18 (eventuallyGtAtTopMono 1)
  exact {
    smul_F g v hvImpl := by
      have := ((continuousInProof_19 a g).tendsto _).comp (tFImpl hvImpl)
      simp only [Function.comp_def, PointHyperplaneModel.smul_F _ g v hvImpl] at this
      exact this.limUnder_eq.symm
    smul_H g φ hφ := by
      have := ((continuousInProof_19 a g).tendsto _).comp (logInProof_18 hφ)
      simp only [Function.comp_def, PointHyperplaneModel.smul_H _ g φ hφ] at this
      exact this.limUnder_eq.symm
    F_smul c v hc := by simp only [PointHyperplaneModel.F_smul _ c v hc]
    H_smul c φ hc := by simp only [PointHyperplaneModel.H_smul _ c φ hc]
    mean := by
      rw [← L2Filtration.topIdentity_3]
      exact valueEqZero_286 tendsto_const_nhds f₀ fun n => (L2Filtration.topIdentity_3 _).trans (X n).mean
    antipodal := tendsto_nhds_unique (tendstoGeDist f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).antipodal)
    conePairing_F_F_eq_zero := valueEqZero_286 f₀ f₁ fun n => (X n).conePairing_F_F_eq_zero
    conePairing_F_H_eq_zero := valueEqZero_286 f₀ h₁ fun n => (X n).conePairing_F_H_eq_zero
    conePairing_H_H_eq_zero := valueEqZero_286 h₀ h₁ fun n => (X n).conePairing_H_H_eq_zero
    box_F_add_self_left := tendsto_nhds_unique (tendstoGeDist (tFImpl addNeZero_3) f₁)
      ((tendstoGeDist f₀ f₁).congr fun n => (X n).box_F_add_self_left.symm)
    box_H_add_self_left := tendsto_nhds_unique (tendstoGeDist (logInProof_18 addIdentityZMod) h₁)
      ((tendstoGeDist h₀ h₁).congr fun n => (X n).box_H_add_self_left.symm) }
theorem existsLimSig (X : ℕ → PointHyperplaneModel a) (hc : ∀ m n, Compatible (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : PointHyperplaneModel a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, Compatible (X n) W) → Compatible Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, distIdentity_48 (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(limUnderGt X hf hh).toModel, hf, hh, fun W hW => yIdentityTop hf hh hW⟩
theorem Le.ecInProof {X Y : ℕ → PointHyperplaneModel a} {X' Y' : PointHyperplaneModel a} (h : ∀ n, Le (X n) (Y n))
    (ecInProof_2 : ∀ m n, Compatible (X m) (X n)) (hXY : ∀ m n, Compatible (X m) (Y n)) (ecInProof_3 : ∀ m n, Compatible (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, Compatible (D m) (X n) := fun m n => (hD m).topBoxCondition_2 (ecInProof_2 m n) (hXY n m).symm
  have hPowEqLtTwoPowSelf_2 : ∀ m n, Compatible (D m) (Y n) := fun m n => (hD m).topBoxCondition_2 (hXY m n) (ecInProof_3 m n)
  have hDD : ∀ m n, Compatible (D m) (D n) := fun m n => (hD m).topBoxCondition_2 (hDX n m).symm (hPowEqLtTwoPowSelf_2 n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (tendstoGeDist hY.1 hX.2).congr fun n => (hD n).differentiableGtEval.1.symm
  obtain ⟨D', hf, hh, hW⟩ := existsLimSig D hDD conv.cauchySeq
  exact ⟨D', (hW X' fun n => (yIdentityTop hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendstoGeDist hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendstoGeDist hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem existsIteEqLeft (Q : SubDegLowFlagData a) (Q' : SubDegLowFlagData (a.comp (rankLeMinpoly p))) (h : L2Filtration.IsOpposite (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : conePairing (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : PointHyperplaneModel a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, IsNonzeroFinitelySupported p φ → X.H φ = Q'.F (injectiveMono_2 φ) := by
  classical
  have hm : IsPointHyperplaneModel a Q.F fun φ => if IsNonzeroFinitelySupported p φ then Q'.F (injectiveMono_2 φ) else 0 := {
    smul_F := Q.subgroupZMod_4
    smul_H g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.toLinearMapOnePoint g), ← injectiveMonoIdentity_2 g hφ, ← Q'.subgroupZMod_4 _ _ (injectiveMonoNeZero hφ),
        Action.subAppEq, starEqV]
    F_smul := Q.smulEq
    H_smul c φ hc := by
      by_cases hφ : IsNonzeroFinitelySupported p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), convLhsSmulNeZeroEq hc hφ, Q'.smulEq c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (iffSmulSmulInvMulCancel hc).1 hφ)]
    mean := Q.mean
    antipodal := by simpa only [ite_eq_left (eventuallyGtAtTopMono _), injectiveMonoIdentity] using h
    conePairing_F_F_eq_zero := Q.hMatrixEqZero
    conePairing_F_H_eq_zero := by simpa only [ite_eq_left (eventuallyGtAtTopMono _), injectiveMonoIdentity] using h'
    conePairing_H_H_eq_zero := by simpa only [ite_eq_left (eventuallyGtAtTopMono _), injectiveMonoIdentity] using Q'.hMatrixEqZero
    box_F_add_self_left := Q.addIdentity_9
    box_H_add_self_left := by
      simpa only [ite_eq_left (eventuallyGtAtTopMono _), ite_eq_left addIdentityZMod, injectiveMonoIdentity, addIdentity_188]
        using Q'.addIdentity_9 }
  exact ⟨hm.toModel, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end PointHyperplaneModel
namespace ZModSubAppLeComapData.NullCondition
open PointHyperplaneModel
variable {d : ZModSubAppLeComapData a b} {X Y Z : PointHyperplaneModel a} {X' Y' Z' : PointHyperplaneModel b}
theorem comapBound (h : d.NullCondition X X') : d.DifferentiableOnIccCondition X := by rw [ZModSubAppLeComapData.DifferentiableOnIccCondition, ← h.1, ← h.2]; exact X'.antipodal
theorem F (h : d.NullCondition X X') {v} (hvImpl : v ≠ 0) : X'.F v = d.linearMapIff (X.F v) :=
  Eqv.F (Y := X.map d h.comapBound) h hvImpl
theorem H (h : d.NullCondition X X') {φ} (hφ : IsNonzeroFinitelySupported p φ) : X'.H φ = d.linearMapIff (X.H φ) :=
  Eqv.H (Y := X.map d h.comapBound) h hφ
theorem setoidInProof (h : d.NullCondition X X') (s) : X'.pointFiltration s = d.linearMapIff (X.pointFiltration s) := by
  obtain ⟨i, hi⟩ := valueNeZero_90 (valueNeZero_5 s)
  have k := X.topConstSmul.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) hi (linearMapZeroApply s) (.inl (iffSubgroupZModAtTop.2 rfl))
  rw [PointHyperplaneModel.pointFiltration, h.F (valueNeZero_5 s), h.H (linearMapZeroApply s), boxMidIdentityEq,
    ← matrixIdentityConeEq d h.comapBound (eventuallyGtAtTopMono i) hi k, boxMidIdentityEq]
  exact (matrixEq d.toLaxHom _ _).symm
theorem trans {d' : ZModSubAppLeComapData b c} {X'' : PointHyperplaneModel c} (h : d.NullCondition X X') (h' : d'.NullCondition X' X'') :
    (d.trans d').NullCondition X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.NullCondition X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.NullCondition Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem topBoxCondition (h : d.NullCondition X X') (h' : d.NullCondition Y Y') (hc : Compatible X Y) :
    Compatible X' Y' ∧ pairing X' Y' = pairing X Y := by
  have k : ∀ {z}, Y.IsBalancedAt 0 z → _ := fun hz => matrixIdentity_36 d.toLaxHom h'.comapBound hz
  have f₁ : X'.f 1 = d.linearMapIff (X.f 1) := h.F (valueNeZero_3 1)
  have h₁ : X'.h 1 = d.linearMapIff (X.h 1) := h.H (eventuallyGtAtTopMono 1)
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt, pairing, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.NullCondition X X') (t : ℝ≥0) : d.NullCondition (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (matrixEq d.toLaxHom t _).symm,
    (congrArg (t • ·) h.2).trans (matrixEq d.toLaxHom t _).symm⟩
theorem mprInProof (h : d.NullCondition X X') (h' : d.NullCondition Y Y') (hs : IsBoxSum X Y Z) (hs' : IsBoxSum X' Y' Z') :
    d.NullCondition Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, matrixIdentityConeEq d h'.comapBound (eventuallyGtAtTopMono 0) (valueNeZero_137 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, matrixIdentityConeEq_2 d h'.comapBound (eventuallyGtAtTopMono 0) (valueNeZero_137 0) hs.1.2.1]⟩
theorem differentiableGtEval (h : d.NullCondition X X') (h' : d.NullCondition Z Z') (hs : IsBoxSum X Y Z) (hs' : IsBoxSum X' Y' Z') :
    d.NullCondition Y Y' :=
  have hc : Compatible Z X := (Le.topBoxCondition ⟨Y, hs⟩).symm
  ⟨by rw [hs'.differentiableGtEval.1, hs.differentiableGtEval.1, h.2, h'.1, matrixIdentityConeEq_2 d h.comapBound (eventuallyGtAtTopMono 0) (valueNeZero_137 0) hc.1],
    by rw [hs'.differentiableGtEval.2, hs.differentiableGtEval.2, h.1, h'.2, matrixIdentityConeEq d h.comapBound (eventuallyGtAtTopMono 0) (valueNeZero_137 0) hc.2.1]⟩
theorem evalIdentity_3 (h : d.NullCondition X X') : (d.finrankBound (rankLeMinpoly p)).NullCondition X.evalIdentity_3 X'.evalIdentity_3 :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem finrankBound (h : d.NullCondition X X') (ι) : (d.finrankBound (valuationEqOne_7 p ι)).NullCondition (X.finrankBound ι) (X'.finrankBound ι) :=
  ⟨by simpa using h.F (valueNeZero_3 _), by simpa using h.H (eventuallyGtAtTopMono _)⟩
end ZModSubAppLeComapData.NullCondition
def SubDegLowFlagData.AtTopCondition_3 (Q : SubDegLowFlagData a) (G : PointHyperplaneModel a) : Prop := G.IsBalancedAt 0 (Q.F (e p 0)) ∧ G.IsBalancedAt 0 (Q.F (e p 1))
def SubDegLowFlagData.AtTopHQCondition (Q : SubDegLowFlagData a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.smul (subgroupZMod_5 p 0 n) ξ = ξ) → conePairing (Q.F (e p 0)) ξ ≤ 0
theorem PointHyperplaneModel.hQInProof {X G : PointHyperplaneModel a} {Q : SubDegLowFlagData a} {Q' : SubDegLowFlagData (a.comp (rankLeMinpoly p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.AtTopCondition_3 G) (hQ' : Q'.AtTopCondition_3 G.evalIdentity_3) :
    X.Compatible G := by
  simp only [SubDegLowFlagData.AtTopCondition_3, PointHyperplaneModel.IsBalancedAt, PointHyperplaneModel.evalIdentityIdentity, PointHyperplaneModel.evalIdentityIdentity_3] at hQ'
  rw [PointHyperplaneModel.Compatible, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end ArithmeticProofFramework.ResidueGeometry

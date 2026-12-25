module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.SuccAddIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.Indep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.TendstoGtAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K}
structure PointHyperplaneModel (a : Action (eventuallyFixingGL p) M) where
  F : FpSpace p → M.F
  H : FpDual p → M.F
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
structure SubDegLowFlagData (a : Action (eventuallyFixingGL p) M) where
  F : FpSpace p → M.F
  subgroupZMod_4 : ∀ (g : eventuallyFixingGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smulEq : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).firstMoment = 0
  hMatrixEqZero : conePairing (F (e p 0)) (F (e p 1)) = 0
  addIdentity_9 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace PointHyperplaneModel
abbrev f (X : PointHyperplaneModel a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : PointHyperplaneModel a) (i : ℕ) : M.F := X.H (coordFunctional p i)
abbrev IsBalancedAt (X : PointHyperplaneModel a) (i : ℕ) (z : M.F) : Prop := L2Filtration.PairingsCancelOnSteps (X.f i) (X.h i) z
def Eqv (X Y : PointHyperplaneModel a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def Compatible (X Y : PointHyperplaneModel a) : Prop :=
  Y.IsBalancedAt 0 (X.f 0) ∧ Y.IsBalancedAt 0 (X.h 0) ∧ Y.IsBalancedAt 0 (X.f 1) ∧ Y.IsBalancedAt 0 (X.h 1)
def pointFiltration (X : PointHyperplaneModel a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (pointVector s) ⊞₂ X.H (pointCovector s))
abbrev pairing (X Y : PointHyperplaneModel a) : ℝ := conePairing (X.f 0) (Y.f 0)
def V (X : PointHyperplaneModel a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : PointHyperplaneModel a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : PointHyperplaneModel a}

section PhaseMapZeroEvenPhaseData
open PairSmulSmulIffPairAddSmulAddSmulTheory
variable {u v : FpSpace p} {φ ψ : FpDual p}
private theorem subgroupZModFinsuppLapplyEq (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) (i : ℕ) : a.smul g (X.f i) = X.F (g.1 (e p i)) :=
  X.smul_F g _ (valueNeZero_3 i)
private theorem finsuppLapplyIdentity_11 (X : PointHyperplaneModel a) (g : eventuallyFixingGL p) (i : ℕ) : a.smul g (X.h i) = X.H (toLinearMapOnePoint g (coordFunctional p i)) :=
  X.smul_H g _ (eventuallyGtAtTopMono i)
private structure MatrixAlgCondition (a : Action (eventuallyFixingGL p) M) (g : eventuallyFixingGL p) (u v : FpSpace p) (φ ψ : FpDual p) : Prop where
  f₀ : ∀ X : PointHyperplaneModel a, X.F u = a.smul g (X.f 0)
  f₁ : ∀ X : PointHyperplaneModel a, X.F v = a.smul g (X.f 1)
  h₀ : ∀ X : PointHyperplaneModel a, X.H φ = a.smul g (X.h 0)
  h₁ : ∀ X : PointHyperplaneModel a, X.H ψ = a.smul g (X.h 1)
private theorem relativeInequalityAtGtInl (a : Action (eventuallyFixingGL p) M) (h : frameInProof u v φ ψ) : ∃ g, MatrixAlgCondition a g u v φ ψ := by
  have normed : frameInProof u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.hIntegrableOnGtRel_2.smul (inv_ne_zero h.hValueNeZero_3), h.hIntegrableOnGtRel.smul (inv_ne_zero h.hValueNeZero_6), by simp [h.hValueNeZero_3], by simp [h.hValueNeZero_6],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.existsDerivationIdentityForallFinTwo (by simp [h.hValueNeZero_3]) (by simp [h.hValueNeZero_6])
  exact ⟨g, fun X => by rw [subgroupZModFinsuppLapplyEq, e₀], fun X => by rw [subgroupZModFinsuppLapplyEq, e₁],
    fun X => by rw [finsuppLapplyIdentity_11, s₀, X.H_smul _ _ (inv_ne_zero h.hValueNeZero_3)],
    fun X => by rw [finsuppLapplyIdentity_11, s₁, X.H_smul _ _ (inv_ne_zero h.hValueNeZero_6)]⟩
private theorem matrixIdentity_145 (g : eventuallyFixingGL p) (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y := matrixIdentity_20 _ _ x y
private theorem impInProof_21 (g : eventuallyFixingGL p) {x y z : M.F} (h : L2Filtration.PairingsCancelOnSteps x y z) :
    L2Filtration.PairingsCancelOnSteps (a.smul g x) (a.smul g y) (a.smul g z) := (coneInProof_4 _ _).2 h
private theorem existsImp_3 (a : Action (eventuallyFixingGL p) M) (hu : u ≠ 0) : ∃ g, ∀ X : PointHyperplaneModel a, X.F u = a.smul g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := existsFrame_7 hu
  exact (relativeInequalityAtGtInl a fr).imp fun _ m => m.f₀
private theorem existsImp_4 (a : Action (eventuallyFixingGL p) M) (hφ : IsNonzeroFinitelySupported p φ) :
    ∃ g, ∀ X : PointHyperplaneModel a, X.H φ = a.smul g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := existsFrame_8 hφ
  exact (relativeInequalityAtGtInl a fr).imp fun _ m => m.h₀
private theorem existsImp_5 (a : Action (eventuallyFixingGL p) M) (hφ : IsNonzeroFinitelySupported p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : PointHyperplaneModel a, X.F u = a.smul g (X.f 0) ∧ X.H φ = a.smul g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := existsFrame_4 hφ h
  exact (relativeInequalityAtGtInl a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end PhaseMapZeroEvenPhaseData
open PairSmulSmulIffPairAddSmulAddSmulTheory

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := existsImp_3 a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : IsNonzeroFinitelySupported p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := existsImp_4 a hφ
  rw [m, m, h.2]
theorem valueEqZero_32 (X : PointHyperplaneModel a) {d φ} (hφ : IsNonzeroFinitelySupported p φ) (h : φ d ≠ 0) : L2Filtration.IsOpposite (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := existsImp_5 a hφ h
  rw [(m X).1, (m X).2]
  exact (coneInProof_5 _ _).2 X.antipodal
theorem normIdentity (X : PointHyperplaneModel a) {d} (hd : d ≠ 0) : (X.F d).firstMoment = 0 := by
  obtain ⟨g, m⟩ := existsImp_3 a hd
  rw [m]
  exact (coneIdentity_5 _ _ _).trans X.mean
theorem valueEqZero_89 (X : PointHyperplaneModel a) {φ} (hφ : IsNonzeroFinitelySupported p φ) : (X.H φ).firstMoment = 0 := by
  obtain ⟨d, hd⟩ := valueNeZero_163 hφ
  rw [(X.valueEqZero_32 hφ hd).eNNRealLeBall, X.normIdentity fun e => hd (by simp [e]), neg_zero]
theorem powIdentity_12 (X : PointHyperplaneModel a) {d} (hd : d ≠ 0) : radius (X.F d) = radius (X.f 0) := by
  obtain ⟨g, m⟩ := existsImp_3 a hd
  rw [m]
  exact coneIdentity_4 _ _ _
theorem matrixEqMatrixEq (X : PointHyperplaneModel a) {φ} (hφ : IsNonzeroFinitelySupported p φ) : radius (X.H φ) = radius (X.f 0) := by
  obtain ⟨d, hd⟩ := valueNeZero_163 hφ
  rw [(X.valueEqZero_32 hφ hd).addMonoidAlgebraEqSupport, X.powIdentity_12 fun e => hd (by simp [e])]

private theorem existsOneNeZeroMatrix (a : Action (eventuallyFixingGL p) M) : ∃ g, MatrixAlgCondition a g (e p 1) (e p 0) (coordFunctional p 1) (coordFunctional p 0) :=
  relativeInequalityAtGtInl a (frameInProof_53 one_ne_zero)
private theorem matrixEqZero_96 (X : PointHyperplaneModel a) : conePairing (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := existsOneNeZeroMatrix a
  rw [f, h, m.f₀, m.h₁, matrixIdentity_145, X.conePairing_F_H_eq_zero]
theorem topConstSmul (X : PointHyperplaneModel a) : Compatible X X :=
  ⟨X.antipodal.constSmul, X.antipodal.constSmulConst,
    (X.antipodal.sEqStep _).2 (by rw [matrixIdentity _ (X.F _), X.conePairing_F_F_eq_zero, X.matrixEqZero_96, add_zero]),
    (X.antipodal.sEqStep _).2 (by rw [matrixIdentity _ (X.F _), X.conePairing_F_H_eq_zero, matrixIdentity, X.conePairing_H_H_eq_zero, add_zero])⟩
private theorem Compatible.impTop (h : Compatible X Y) {u v φ ψ} (fr : frameInProof u v φ ψ) :
    L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.F u) ∧ L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.H φ) ∧
      L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.F v) ∧ L2Filtration.PairingsCancelOnSteps (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := relativeInequalityAtGtInl a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨impInProof_21 g h.1, impInProof_21 g h.2.1, impInProof_21 g h.2.2.1, impInProof_21 g h.2.2.2⟩
theorem Compatible.symm (h : Compatible X Y) : Compatible Y X := by
  have isOpenMemTarget := matrixNonposMatrixIdentity X.antipodal Y.antipodal h.1 h.2.1
  have mvPolynomialInProof_342 := h.impTop (frameInProof_53 one_ne_zero)
  have signIdentity := matrixNonposMatrixIdentity X.antipodal (Y.valueEqZero_32 (eventuallyGtAtTopMono 1) (by simp)) mvPolynomialInProof_342.2.2.1 mvPolynomialInProof_342.2.2.2
  exact ⟨isOpenMemTarget.1, isOpenMemTarget.2, signIdentity.1, signIdentity.2⟩
theorem Compatible.congr {X' Y'} (h : Compatible X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Compatible X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (valueNeZero_3 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (eventuallyGtAtTopMono 1)
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem Compatible.impTopSmulEq (h : Compatible X Y) {d φ v} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) (hvImpl : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : L2Filtration.PairingsCancelOnSteps (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := existsFrame_3 hφ hd hvImpl hf
    exact (h.impTop fr).2.2.1
  · obtain ⟨_, _, fr⟩ := existsFrame_4 hφ hd
    rw [X.F_smul c d (left_ne_zero_of_smul hvImpl)]
    exact (h.impTop fr).1
theorem Compatible.impTopLeftNeZeroOfSmul (h : Compatible X Y) {d φ ψ} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : L2Filtration.PairingsCancelOnSteps (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := existsFrame_5 hφ hd hψ hf
    exact (h.impTop fr).2.2.2
  · obtain ⟨_, _, fr⟩ := existsFrame_4 hφ hd
    rw [X.H_smul c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.impTop fr).2.1
theorem powIdentity_44 (X : PointHyperplaneModel a) (ι : ℕ ↪ ℕ) (n) :
    radius (succAddIdentity (fun i => X.f (ι i)) n) ^ 2 = radius (X.f 0) ^ 2 * n ∧
      radius (succAddIdentity (fun i => X.h (ι i)) n) ^ 2 = radius (X.f 0) ^ 2 * n := by
  have topInProof : ∀ i, L2Filtration.IsOpposite (X.f (ι i)) (X.h (ι i)) := fun i => X.valueEqZero_32 (eventuallyGtAtTopMono _) (by simp)
  have fr : ∀ {i k}, i < k → frameInProof (e p (ι k)) (e p (ι i)) (coordFunctional p (ι k)) (coordFunctional p (ι i)) :=
    fun hik => frameInProof_53 (ι.injective.ne hik.ne')
  refine ⟨powIdentity_134 topInProof (fun i => X.powIdentity_12 (valueNeZero_3 _)) (fun i k hik => ?_) n,
    powIdentity_134 (fun i => (topInProof i).symm) (fun i => X.matrixEqMatrixEq (eventuallyGtAtTopMono _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := relativeInequalityAtGtInl a (fr hik)
    exact ⟨(topInProof k).evalIffAeval (X.topConstSmul.impTop (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, matrixIdentity_145, X.conePairing_F_F_eq_zero]⟩
  · obtain ⟨g, m⟩ := relativeInequalityAtGtInl a (fr hik)
    exact ⟨((topInProof k).evalIffAeval (X.topConstSmul.impTop (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, matrixIdentity_145, X.conePairing_H_H_eq_zero]⟩

private theorem matrixBound_210 (X Y : PointHyperplaneModel a) : (conePairing (X.f 1) (Y.f 0) ≤ 0 ∧ conePairing (X.f 1) (Y.h 0) ≤ 0) ∧
    conePairing (X.h 1) (Y.f 0) ≤ 0 ∧ conePairing (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => relativeInequalityAtGtInl a (frameInProof_53 (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.powIdentity_44 succSuccInjective n).1.le
  have hyps := fun n => (X.powIdentity_44 succSuccInjective n).2.le
  refine ⟨⟨tNonpos (ξ := Y.f 0) lines fun i => ?_, tNonpos (ξ := Y.h 0) lines fun i => ?_⟩,
    tNonpos (ξ := Y.f 0) hyps fun i => ?_, tNonpos (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← matrixIdentity_145 (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← matrixIdentity_145 (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← matrixIdentity_145 (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← matrixIdentity_145 (g i), ← (m i).h₁, ← (m i).h₀]; rfl
private structure MatrixAddRightEmbeddingData (X Y : PointHyperplaneModel a) (u v : FpSpace p) (φ ψ : FpDual p) : Prop where
  hcoordEachInl : conePairing (X.F u) (Y.F u) = pairing X Y
  DifferentiableCondition : conePairing (X.F u) (Y.H φ) = -pairing X Y
  HF : conePairing (X.H φ) (Y.F u) = -pairing X Y
  HH : conePairing (X.H φ) (Y.H φ) = pairing X Y
  hMatrixEqZero_6 : conePairing (X.F v) (Y.F u) = 0
  hMatrixEqZero_7 : conePairing (X.F v) (Y.H φ) = 0
  hMatrixEqZero_4 : conePairing (X.H ψ) (Y.F u) = 0
  hMatrixEqZero_5 : conePairing (X.H ψ) (Y.H φ) = 0
private theorem Compatible.mvPolynomialEqAeval_3 (h : Compatible X Y) {u v φ ψ} (fr : frameInProof u v φ ψ) : MatrixAddRightEmbeddingData X Y u v φ ψ := by
  obtain ⟨g, m⟩ := relativeInequalityAtGtInl a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := matrixBound_210 X Y
  have k₁ := (Y.antipodal.sEqStep _).1 h.1
  have k₂ := (Y.antipodal.sEqStep _).1 h.2.1
  have k₃ := (Y.antipodal.sEqStep _).1 h.2.2.1
  have k₄ := (Y.antipodal.sEqStep _).1 h.2.2.2
  have hCBound_3 := (X.antipodal.sEqStep _).1 h.symm.1
  rw [matrixIdentity _ (X.F _), matrixIdentity _ (X.H _)] at hCBound_3
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, matrixIdentity_145] <;> linarith
theorem Compatible.matrixEqIntegral (h : Compatible X Y) {d} (hd : d ≠ 0) : conePairing (X.F d) (Y.F d) = pairing X Y := by
  obtain ⟨_, _, _, fr⟩ := existsFrame_7 hd
  exact (h.mvPolynomialEqAeval_3 fr).hcoordEachInl
theorem Compatible.matrixEqIntegral_3 (h : Compatible X Y) {φ} (hφ : IsNonzeroFinitelySupported p φ) : conePairing (X.H φ) (Y.H φ) = pairing X Y := by
  obtain ⟨_, _, _, fr⟩ := existsFrame_8 hφ
  exact (h.mvPolynomialEqAeval_3 fr).HH
theorem Compatible.matrixEqIntegral_2 (h : Compatible X Y) {d φ} (hφ : IsNonzeroFinitelySupported p φ) (hd : d ≠ 0) :
    conePairing (X.F d) (Y.H φ) = if φ d = 0 then 0 else -pairing X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := existsFrame_6 hφ hd h₀
    exact (h.mvPolynomialEqAeval_3 fr).hMatrixEqZero_7
  · obtain ⟨_, _, fr⟩ := existsFrame_4 hφ h₀
    exact (h.mvPolynomialEqAeval_3 fr).DifferentiableCondition
theorem Compatible.matrixEqZero_26 (h : Compatible X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    conePairing (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := frameIdentity_3 huv
  exact (h.mvPolynomialEqAeval_3 fr.symm).hMatrixEqZero_6
theorem Compatible.matrixEqZero_29 (h : Compatible X Y) {φ ψ} (hφ : IsNonzeroFinitelySupported p φ) (hψ : IsNonzeroFinitelySupported p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : conePairing (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := frameIdentity hφ hψ huv
  exact (h.mvPolynomialEqAeval_3 fr.symm).hMatrixEqZero_5
private theorem continuousContinuousEq (g : eventuallyFixingGL p) (x y : M.F) : a.smul g (x ⊞₂ y) = a.smul g x ⊞₂ a.smul g y := coneIdentity _ _ x y
theorem smulEqCongEq (X : PointHyperplaneModel a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine spanIdentity_32 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => boxMidIdentityEq _ _)
    (fun c u v hc => by rw [X.F_smul c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := frameIdentity_3 huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.existsDerivationIdentityForallFinTwo h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (coordFunctional p 0) e
  rw [← map_add, ← X.smul_F g _ ne, ← subgroupZModFinsuppLapplyEq, ← subgroupZModFinsuppLapplyEq, ← continuousContinuousEq, ← continuousContinuousEq, X.box_F_add_self_left]
theorem neZeroEq (X : PointHyperplaneModel a) {u v u' v'} (hu : IsNonzeroFinitelySupported p u) (hvImpl : IsNonzeroFinitelySupported p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine spanIdentity_32 (P := submoduleZMod_84 p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => boxMidIdentityEq _ _)
    (fun c u v hc => by rw [X.H_smul c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 hvImpl.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := frameIdentity ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.existsDerivationIdentityForallFinTwo h₁ h₂
  have fin : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (ResidueGeometry.e p 0),
    (submoduleZMod_84 p).add_mem (eventuallyGtAtTopMono 0).2 (eventuallyGtAtTopMono 1).2⟩
  rw [← LinearMap.add_comp, ← X.smul_H g _ fin, ← finsuppLapplyIdentity_11, ← finsuppLapplyIdentity_11, ← continuousContinuousEq, ← continuousContinuousEq, X.box_H_add_self_left]
private theorem impTopBoxMap (X : PointHyperplaneModel a) {u v φ ψ} (fr : frameInProof u v φ ψ) :
    L2Filtration.IsOpposite (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, L2Filtration.PairingsCancelOnSteps (X.F u) (X.H φ) z → L2Filtration.PairingsCancelOnSteps (X.F v) (X.H ψ) z →
      L2Filtration.PairingsCancelOnSteps (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have o₂ := X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  obtain ⟨k₁, k₂⟩ := (X.topConstSmul.impTop fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.boxHz o₁ k₁ k₂ h₂ h₁⟩
theorem zeroNeOneSub (X : PointHyperplaneModel a) : L2Filtration.IsOpposite X.V X.V' := (X.impTopBoxMap (frameInProof_53 zero_ne_one)).1
theorem matrixIdentity_184 (X : PointHyperplaneModel a) {χ : FpDual p} (hχ : χ = 0 ∨ IsNonzeroFinitelySupported p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (X.F v) (X.H ψ) S) {v ψ} (hvImpl : χ v = 0)
    (hψ : IsNonzeroFinitelySupported p ψ) (h' : ψ v ≠ 0) : conePairing (L2Filtration.ofLatticeElement S) (X.F v) = 0 ∧ conePairing (L2Filtration.ofLatticeElement S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := atTopIdentity hχ hψ h'
  have signIdentity : ∀ i, conePairing (L2Filtration.ofLatticeElement S) (X.f (i + N)) = conePairing (L2Filtration.ofLatticeElement S) (X.F v) ∧
      conePairing (L2Filtration.ofLatticeElement S) (X.h (i + N)) = -conePairing (L2Filtration.ofLatticeElement S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' hvImpl fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (eventuallyGtAtTopMono (i + N)) (by simp)
    constructor <;> linarith
  have le := tNonpos (ξ := L2Filtration.ofLatticeElement S) (fun n => (X.powIdentity_44 (addRightEmbedding N) n).1.le)
    fun i => ((matrixIdentity _ _).trans (signIdentity i).1).ge
  have ge := tNonpos (ξ := L2Filtration.ofLatticeElement S) (fun n => (X.powIdentity_44 (addRightEmbedding N) n).2.le)
    fun i => ((matrixIdentity _ _).trans (signIdentity i).2).ge
  have k : _ + _ = _ := h v ψ hvImpl hψ h'
  constructor <;> linarith

theorem setoidInProof_4 (X : PointHyperplaneModel a) {s t} (h : s ≠ t) : L2Filtration.IsOpposite (X.pointFiltration s) (X.pointFiltration t) := by
  have fr := frameInProof_56 h
  obtain ⟨k₁, k₂⟩ := (X.topConstSmul.impTop fr.symm).2.2
  have := (X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6).symm.box (X.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3) k₁.symm k₂.symm
  rw [boxMidIdentityEq (X.H _)] at this
  exact this.smul _
private theorem Compatible.matrixIdentity_569 (h : Compatible X Y) {u v φ ψ} (fr : frameInProof u v φ ψ) :
    conePairing (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * pairing X Y ∧ conePairing (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * pairing X Y) := by
  have hImageMonoIdentity := X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  have hAddRightEmbedding_2 := Y.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have hAddRightEmbedding := Y.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  have hImpTopIdentity := (hImageMonoIdentity.evalIffAeval (X.topConstSmul.impTop fr.symm).2.2.1).symm
  obtain ⟨hImpTop_4, hImpTop_2, hImpTop_3, hImpTop⟩ := h.symm.impTop fr.symm
  have t := h.mvPolynomialEqAeval_3 fr
  have t' := h.mvPolynomialEqAeval_3 fr.symm
  constructor
  · rw [IdealIndRenameBindData.matrixBound_24 hImageMonoIdentity.symm hAddRightEmbedding.symm hImpTopIdentity (hImageMonoIdentity.evalIffAeval hImpTop_3).symm (hImageMonoIdentity.evalIffAeval hImpTop_2).symm
      (hAddRightEmbedding.evalIffAeval (h.impTop fr.symm).2.2.1).symm (hAddRightEmbedding.evalIffAeval (Y.topConstSmul.impTop fr.symm).2.2.1).symm
      (hAddRightEmbedding.evalIffAeval (h.impTop fr.symm).2.1).symm, t.hcoordEachInl, t.hMatrixEqZero_4, t'.hMatrixEqZero_7, t'.HH]
    ring
  · rw [IdealIndRenameBindData.matrixBound_24 hImageMonoIdentity.symm hAddRightEmbedding_2.symm hImpTopIdentity (hImageMonoIdentity.evalIffAeval hImpTop_4).symm (hImageMonoIdentity.evalIffAeval hImpTop).symm
      (hAddRightEmbedding_2.evalIffAeval (h.impTop fr).1).symm (hAddRightEmbedding_2.evalIffAeval (Y.topConstSmul.impTop fr).2.2.1).symm
      (hAddRightEmbedding_2.evalIffAeval (h.impTop fr).2.2.2).symm, t'.hMatrixEqZero_6, t'.HF, t.DifferentiableCondition, t.hMatrixEqZero_5]
    ring
private theorem yIdentity_4 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : PointHyperplaneModel a,
    X.V = X.F (pointVector s) ⊞₂ X.F (pointVector t) ∧ X.V' = X.H (pointCovector t) ⊞₂ X.H (pointCovector s) := by
  have fr : frameInProof (e p 0) (e p 1) (coordFunctional p 0) (coordFunctional p 1) := frameInProof_53 zero_ne_one
  have fin : ∀ (c : ZMod p) (X : PointHyperplaneModel a), X.V = X.F (pointVector c) ⊞₂ X.F (pointVector OnePoint.infty) ∧
      X.V' = X.H (pointCovector OnePoint.infty) ⊞₂ X.H (pointCovector c) := fun c X =>
    ⟨X.smulEqCongEq fr.pEqZero (submoduleIdentity_67 c), X.neZeroEq fr.hIntegrableOnGtRel_2 fr.hIntegrableOnGtRel fr.indep' (submoduleIdentity_60 c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (boxMidIdentityEq _ _), (fin 0 X).2.trans (boxMidIdentityEq _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem Compatible.matrixIdentity_87 (h : Compatible X Y) (s t) [Decidable (s = t)] :
    conePairing (X.pointFiltration s) (Y.pointFiltration t) = if s = t then pairing X Y / 2 else -pairing X Y / 2 := by
  rw [pointFiltration, pointFiltration, matrixIdentity_9]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := yIdentity_4 (a := a) s
    rw [← hst, (h.matrixIdentity_569 (frameInProof_56 ht')).1]
    push_cast
    ring
  · rw [(h.matrixIdentity_569 (frameInProof_56 hst)).2]
    push_cast
    ring
theorem Compatible.setoidInProof_9 (h : Compatible X Y) {s t} (hst : s ≠ t) :
    L2Filtration.PairingsCancelOnSteps (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration s) ∧ L2Filtration.PairingsCancelOnSteps (Y.pointFiltration s) (Y.pointFiltration t) (X.pointFiltration t) := by
  classical
  simp only [(Y.setoidInProof_4 hst).sEqStep, h.matrixIdentity_87, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem Compatible.setoidInProof_5 (h : Compatible X Y) (s) : L2Filtration.PairingsCancelOnSteps Y.V Y.V' (X.pointFiltration s) ∧
    L2Filtration.PairingsCancelOnSteps Y.V Y.V' (X.F (pointVector s)) ∧ L2Filtration.PairingsCancelOnSteps Y.V Y.V' (X.H (pointCovector s)) := by
  obtain ⟨t, hst, hV⟩ := yIdentity_4 (a := a) s
  have fr := frameInProof_56 hst
  have instFintypeInProof := (Y.impTopBoxMap fr).2 _ (h.impTop fr).1 (h.impTop fr.symm).2.2.1
  have traceEqMul := (Y.impTopBoxMap fr).2 _ (h.impTop fr).2.2.2 (h.impTop fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at instFintypeInProof traceEqMul
  exact ⟨Y.zeroNeOneSub.smulStep (Y.zeroNeOneSub.stepInProof instFintypeInProof traceEqMul) _, instFintypeInProof, traceEqMul⟩
private theorem xIdentity_53 (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [boxIdentity, addIdentity_5, add_halves, one_smul]
theorem setoidIdentity_2 (X : PointHyperplaneModel a) (s) : X.pointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (pointVector s) ∧
    X.pointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (pointCovector s) := by
  obtain ⟨t, hst, hV⟩ := yIdentity_4 (a := a) s
  have fr := frameInProof_56 hst
  have o₁ := X.valueEqZero_32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have o₂ := X.valueEqZero_32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  have k₁ := o₁.evalIffAeval (X.topConstSmul.impTop fr).2.2.2
  have k₂ := (o₂.evalIffAeval (X.topConstSmul.impTop fr.symm).2.2.1).symm
  constructor
  · rw [pointFiltration, ← boxIdentity, (hV X).1, IdealIndRenameBindData.hnEq o₂.symm k₂ k₂, xIdentity_53]
  · rw [pointFiltration, ← boxIdentity, (hV X).2, boxMidIdentityEq (X.F _), boxMidIdentityEq (X.H (pointCovector t)), IdealIndRenameBindData.hnEq o₁ k₁ k₁,
      xIdentity_53]
theorem Eqv.setoidInProof (h : Eqv X Y) (s) : X.pointFiltration s = Y.pointFiltration s := by
  rw [PointHyperplaneModel.pointFiltration, PointHyperplaneModel.pointFiltration, h.F (valueNeZero_5 s), h.H (linearMapZeroApply s)]
private theorem continuousContinuousEq_2 (g : eventuallyFixingGL p) (t : ℝ≥0) (x : M.F) : a.smul g (t • x) = t • a.smul g x := coneIdentity_2 _ _ t x
private theorem setoidIdentity_28 (X : PointHyperplaneModel a) {m : ℕ} (hm : m ≠ 0) :
    a.smul (subgroupZMod_5 p 1 m) (X.pointFiltration (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.smul (subgroupZMod_5 p 1 m) (X.pointFiltration OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.pointFiltration (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • coordFunctional p 0 - coordFunctional p 1)) = _
    rw [boxMidIdentityEq, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.H_smul _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.pointFiltration OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, continuousContinuousEq_2, continuousContinuousEq, subgroupZModFinsuppLapplyEq, finsuppLapplyIdentity_11, subgroupZMod_5, subgroupZMod_9, subgroupZMod_10, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem tendstoGtSetoid (X : PointHyperplaneModel a) (n : ℕ) :
    Tendsto (distLimUnder fun l => a.smul (subgroupZMod_5 p 1 (l + n + 1)) (X.pointFiltration (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (distLimUnder fun l => a.smul (subgroupZMod_5 p 1 (l + n + 1)) (X.pointFiltration OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have comapBoundZeroLeOneLe := fun l => (X.topConstSmul.impTop (frameInProof_53 (l + n).succ_ne_zero.symm)).2.2
  have sumsImpl := X.powIdentity_44 (addRightEmbedding (n + 1))
  simp only [fun l => (X.setoidIdentity_28 (l + n).succ_ne_zero).1, fun l => (X.setoidIdentity_28 (l + n).succ_ne_zero).2]
  exact ⟨tendstoGtAtTop_52 X.antipodal (fun l => X.antipodal.evalIffAeval (comapBoundZeroLeOneLe l).2) (fun k => (sumsImpl k).2) _,
    tendstoGtAtTop_52 X.antipodal.symm (fun l => (X.antipodal.evalIffAeval (comapBoundZeroLeOneLe l).1).symm) (fun k => (sumsImpl k).1) _⟩
end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry

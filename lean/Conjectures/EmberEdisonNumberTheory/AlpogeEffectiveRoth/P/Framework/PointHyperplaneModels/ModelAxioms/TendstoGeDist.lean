module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.PointHyperplaneModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.MatrixGeneralLinearGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ContTwoTheory
open RadialMetricAction PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K}
variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N} {X Y : PointHyperplaneModel a}

theorem continuousContinuousEq_2 {G : Type} [Group G] (a : Action G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.smul g (t • x) = t • a.smul g x := coneIdentity_2 _ _ t x
theorem continuousContinuousEq {G : Type} [Group G] (a : Action G M) (g : G) (x y : M.F) :
    a.smul g (x ⊞₂ y) = a.smul g x ⊞₂ a.smul g y := coneIdentity _ _ x y
theorem continuousInProof_19 {G : Type} [Group G] (a : Action G M) (g : G) : Continuous (a.smul g) :=
  (isometryCone_2 _ _).continuous

theorem filterEqLim {v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (h : φ v ≠ 0) :
    ∃ g : eventuallyFixingGL p, ∀ X : PointHyperplaneModel a, X.F v = a.smul g (X.f 0) ∧ X.H φ = a.smul g (X.h 0) := by
  obtain ⟨g, hvImpl, hg⟩ := algebraMapMemCardIdentity hφ h
  refine ⟨g, fun X => ⟨by rw [X.smul_F g _ (valueNeZero_3 0), hvImpl], ?_⟩⟩
  rw [X.smul_H g _ (eventuallyGtAtTopMono 0), ← X.H_smul _ φ (inv_ne_zero h), ← hg]

theorem valueNeZero_137 (i : ℕ) : coordFunctional p i (e p i) ≠ 0 := by simp
theorem eqOrNeElim (X : PointHyperplaneModel a) (i : ℕ) : L2Filtration.IsOpposite (X.f i) (X.h i) := X.valueEqZero_32 (eventuallyGtAtTopMono i) (valueNeZero_137 i)
theorem eqOrNeElim_2 (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.f j) :=
  h.impTopSmulEq (eventuallyGtAtTopMono i) (valueNeZero_137 i) (valueNeZero_3 j) <|
    (eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem eqOrNeElim_3 (h : Compatible X Y) (i j : ℕ) : Y.IsBalancedAt i (X.h j) :=
  h.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (valueNeZero_137 i) (eventuallyGtAtTopMono j) <|
    (eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem valueEqZero_255 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.f i) (Y.h j) = 0 := by
  rw [h.matrixEqIntegral_2 (eventuallyGtAtTopMono j) (valueNeZero_3 i), ite_eq_left (by simp [hij.symm])]
theorem valueEqZero_199 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.h i) (Y.f j) = 0 := by
  rw [matrixIdentity, valueEqZero_255 h.symm hij.symm]
theorem valueEqZero_155 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.f i) (Y.f j) = 0 := by
  have := (eqOrNeElim Y j).matrixIdentity_61 (eqOrNeElim_2 h j i)
  rw [valueEqZero_255 h hij] at this
  exact neg_eq_zero.1 this.symm
theorem valueEqZero_297 (h : Compatible X Y) {i j : ℕ} (hij : i ≠ j) : conePairing (X.h i) (Y.h j) = 0 := by
  rw [(eqOrNeElim Y j).matrixIdentity_61 (eqOrNeElim_3 h j i), valueEqZero_199 h hij, neg_zero]

section Two
variable {L : Type*} [CompleteRankLattice L] {n n' m m' x y : L2Filtration L} (hn : L2Filtration.IsOpposite n n') (hm : L2Filtration.IsOpposite m m')
  (aevalEqZero : L2Filtration.PairingsCancelOnSteps m m' n) (casesZero : L2Filtration.PairingsCancelOnSteps n n' x) (ny : L2Filtration.PairingsCancelOnSteps n n' y) (valuationBound : L2Filtration.PairingsCancelOnSteps m m' x)
  (my : L2Filtration.PairingsCancelOnSteps m m' y)
include hn hm aevalEqZero casesZero ny valuationBound my
theorem valuationBoundEq : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [boxMidIdentityEq n x, boxMidIdentityEq m y, boxMidIdentityEq (n ⊞₂ m),
    IdealIndRenameBindData.elimBoxEq_2 hn hm (hn.evalIffAeval casesZero) (hn.evalIffAeval ny) (hm.evalIffAeval valuationBound) (hm.evalIffAeval my) (hm.evalIffAeval aevalEqZero)]
theorem valueEqZero_237 (h₁ : conePairing n x = 0) (h₂ : conePairing n y = 0) (h₃ : conePairing m x = 0) (h₄ : conePairing m y = 0) :
    conePairing (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [matrixIdentity, hm.matrixBound aevalEqZero (hm.stepInProof valuationBound my), matrixIdentity _ n, matrixIdentity _ m, hn.matrixIdentity_15 casesZero ny,
    hm.matrixIdentity_15 valuationBound my, h₁, h₂, h₃, h₄]
  simp
end Two

theorem inrOneSmulEq (h : Compatible X Y) {u v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0) (hvImpl : v ≠ 0)
    (h₀ : φ v = 0) : (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) :=
  valuationBoundEq (X.valueEqZero_32 hφ hu) (Y.valueEqZero_32 hφ hu)
    (h.impTopSmulEq hφ hu (fun e => hu (by simp [e])) (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.topConstSmul.impTopSmulEq hφ hu hvImpl (.inl h₀)) (h.symm.impTopSmulEq hφ hu hvImpl (.inl h₀)) (h.impTopSmulEq hφ hu hvImpl (.inl h₀))
    (Y.topConstSmul.impTopSmulEq hφ hu hvImpl (.inl h₀))
theorem inrOneSmulEq_2 (h : Compatible X Y) {u : FpSpace p} {φ ψ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hu : φ u ≠ 0)
    (hψ : IsNonzeroFinitelySupported p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) :=
  valuationBoundEq (X.valueEqZero_32 hφ hu).symm (Y.valueEqZero_32 hφ hu).symm
    (h.impTopLeftNeZeroOfSmul hφ hu hφ (.inr ⟨1, (one_smul _ _).symm⟩)).symm
    (X.topConstSmul.impTopLeftNeZeroOfSmul hφ hu hψ (.inl h₀)).symm (h.symm.impTopLeftNeZeroOfSmul hφ hu hψ (.inl h₀)).symm
    (h.impTopLeftNeZeroOfSmul hφ hu hψ (.inl h₀)).symm (Y.topConstSmul.impTopLeftNeZeroOfSmul hφ hu hψ (.inl h₀)).symm
theorem inrOneSmulEq_3 (h : Compatible X Y) {u : FpSpace p} {ψ : FpDual p} (hu : u ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := valueNeZero_90 hu
  have hφ := eventuallyGtAtTopMono (p := p) i
  exact valuationBoundEq (X.valueEqZero_32 hφ hi) (Y.valueEqZero_32 hφ hi) (h.impTopSmulEq hφ hi hu (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.topConstSmul.impTopLeftNeZeroOfSmul hφ hi hψ (.inl h₀)) (h.symm.impTopLeftNeZeroOfSmul hφ hi hψ (.inl h₀)) (h.impTopLeftNeZeroOfSmul hφ hi hψ (.inl h₀))
    (Y.topConstSmul.impTopLeftNeZeroOfSmul hφ hi hψ (.inl h₀))

theorem distIdentity_48 (h : Compatible X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.antipodal.distIdentity_11 Y.antipodal (eqOrNeElim_3 h 0 0) (eqOrNeElim_2 h.symm 0 0)

section LaxHom
variable (d : ZModSubAppLeComapData a b) (hX : L2Filtration.IsOpposite (d.linearMapIff (X.f 0)) (d.linearMapIff (X.h 0)))
include hX
theorem coneInProof_37 {v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (h : φ v ≠ 0) :
    L2Filtration.IsOpposite (d.linearMapIff (X.F v)) (d.linearMapIff (X.H φ)) := by
  obtain ⟨g, hg⟩ := filterEqLim (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.zModEq, d.zModEq]
  exact (coneInProof_5 _ _).2 hX
theorem matrixIdentityConeEq {v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : L2Filtration.PairingsCancelOnSteps (X.F v) (X.H φ) z) : d.linearMapIff (z ⊞₂ X.F v) = d.linearMapIff z ⊞₂ d.linearMapIff (X.F v) :=
  antisymmMatrixBoundEq d.toLaxHom (matrixIdentity_36 d.toLaxHom (coneInProof_37 d hX hφ h) hz).2.1.le
theorem matrixIdentityConeEq_2 {v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : L2Filtration.PairingsCancelOnSteps (X.F v) (X.H φ) z) : d.linearMapIff (z ⊞₂ X.H φ) = d.linearMapIff z ⊞₂ d.linearMapIff (X.H φ) :=
  antisymmMatrixBoundEq d.toLaxHom (matrixIdentity_36 d.toLaxHom (coneInProof_37 d hX hφ h) hz).2.2.le
end LaxHom

section subfieldInProof_3
variable {S : ℕ → PointHyperplaneModel a}
theorem yIdentity_21 {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : FpSpace p} (hvImpl : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : PointHyperplaneModel a, X.f 0 = x → X.F v = y := by
  obtain ⟨i, hi⟩ := valueNeZero_90 hvImpl
  obtain ⟨g, hg⟩ := filterEqLim (a := a) (eventuallyGtAtTopMono i) hi
  refine ⟨a.smul g x, ?_, fun X e => by rw [(hg X).1, e]⟩
  simpa only [(hg _).1, Function.comp_def] using ((continuousInProof_19 a g).tendsto x).comp h
theorem yIdentity_22 {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : PointHyperplaneModel a, X.h 0 = x → X.H φ = y := by
  obtain ⟨v, hvImpl⟩ := valueNeZero_148 hφ
  obtain ⟨g, hg⟩ := filterEqLim (a := a) hφ hvImpl
  refine ⟨a.smul g x, ?_, fun X e => by rw [(hg X).2, e]⟩
  simpa only [(hg _).2, Function.comp_def] using ((continuousInProof_19 a g).tendsto x).comp h
theorem yIdentityTop (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, Compatible (S n) Y) : Compatible X Y := by
  obtain ⟨y, hy, eyImpl⟩ := yIdentity_21 hf (valueNeZero_3 1)
  obtain ⟨z, hz, ez⟩ := yIdentity_22 hh (eventuallyGtAtTopMono 1)
  rw [← eyImpl X rfl] at hy
  rw [← ez X rfl] at hz
  have cl := Y.antipodal.smulStepCondition_2.closed
  exact ⟨cl.mem_of_tendsto hf (.of_forall fun n => (h n).1), cl.mem_of_tendsto hh (.of_forall fun n => (h n).2.1),
    cl.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1), cl.mem_of_tendsto hz (.of_forall fun n => (h n).2.2.2)⟩
end subfieldInProof_3
section Cont
variable {E : Type*} [MetricSpace E] [RadialMetricAction E] {x y : ℕ → E} {x' y' : E}
theorem tendstoGtLim (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => conePairing (x n) (y n)) atTop (𝓝 (conePairing x' y')) := by
  simpa only [Function.comp_def] using (continuousGtMatrix.tendsto (x', y')).comp (hx.prodMk_nhds hy)
theorem valueEqZero_286 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) (h : ∀ n, conePairing (x n) (y n) = 0) :
    conePairing x' y' = 0 := tendsto_nhds_unique (tendstoGtLim hx hy) (by simpa only [h] using tendsto_const_nhds)
theorem tendstoGeDist [IsCompleteCAT0 E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuousGt.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cont

end ArithmeticProofFramework.ResidueGeometry.ContTwoTheory

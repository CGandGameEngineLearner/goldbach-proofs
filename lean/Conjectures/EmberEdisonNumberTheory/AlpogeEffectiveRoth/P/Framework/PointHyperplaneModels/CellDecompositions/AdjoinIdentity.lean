module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.OnePointZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory

def adjoinIdentity (u w : FpSpace p) (s : OnePoint (ZMod p)) : FpSpace p := s.elim w fun t => u + t • w
theorem adjoinIdentityIdentity_6 (v : FpSpace p) : onePointZMod_17 v = adjoinIdentity (e p 0) (zMod_14 succSuccInjective v) := funext fun s => by cases s <;> rfl
theorem repIdentity_8 : pointVector = adjoinIdentity (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem repIdentityZModEq : onePointZMod_17 (e p 0) = pointVector := by rw [adjoinIdentityIdentity_6, repIdentity_8, zModIdentity_10, addIdentity_72]
theorem zModIdentity_16 : pointVector ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [pointVector]
theorem adjoinIdentityIdentity_3 (g : eventuallyFixingGL p) (u w : FpSpace p) (s) : g.1 (adjoinIdentity u w s) = adjoinIdentity (g.1 u) (g.1 w) s := by
  cases s <;> simp [adjoinIdentity]
theorem zModEqZero_8 (v : FpSpace p) : coordFunctional p 0 (zMod_14 succSuccInjective v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem valueNeZero_146 {v : FpSpace p} (hvImpl : v ≠ 0) (s) : onePointZMod_17 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => hvImpl (injectiveInProof_8 succSuccInjective (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [onePointZMod_17, zModEqZero_8] using congrArg (coordFunctional p 0) h
theorem uIdentity_9 {u : FpSpace p} {i : ℕ} (h : coordFunctional p i u = 1) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![u] ![coordFunctional p i] (by simp [eventuallyGtAtTopMono]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem existsInftyUIdentity (s : OnePoint (ZMod p)) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = pointVector s := by
  cases s with
  | infty => exact uIdentity_9 (i := 1) (by simp [pointVector])
  | coe s => exact uIdentity_9 (i := 0) (by simp [pointVector])
theorem existsDerivationIdentity {u w : FpSpace p} {i k : ℕ} (h₁ : coordFunctional p i u = 1) (h₂ : coordFunctional p i w = 0) (h₃ : coordFunctional p k u = 0)
    (h₄ : coordFunctional p k w = 1) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![u, w] ![coordFunctional p i, coordFunctional p k] (by simp [eventuallyGtAtTopMono])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem inftyEq_2 (g : eventuallyFixingGL p) (v : FpSpace p) (s) : (valuationEqOne_7 p succSuccInjective g).1 (onePointZMod_17 v s) = onePointZMod_17 (g.1 v) s := by
  rw [adjoinIdentityIdentity_6, adjoinIdentityIdentity_6, adjoinIdentityIdentity_3, zModIdentity_22, subgroupZModRangeEq succSuccInjective g (by simp)]

theorem sDistinct_6 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem onePointIdentity_14 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem onePointEqZMod_3 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem zModIdentity_3 (s : OnePoint (ZMod p)) : ∃ (g : eventuallyFixingGL p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : PointHyperplaneModel a) c, a.smul g (Y.F (pointVector c)) = Y.F (pointVector (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sDistinct_6 ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := sDistinct_6 s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := eventuallyFixingGL.finsuppLapplyIdentity_6 h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.smul_F g _ (valueNeZero_5 c), eq, Y.F_smul r _ hr, hπ]

variable (X : PointHyperplaneModel a)
theorem equivSwapEq (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) (X.f 0) = X.f 0 := by
  rw [f, X.smul_F _ _ (valueNeZero_3 0), subgroupZModRangeEq succSuccInjective g (by simp)]
theorem equivSwapEq_2 (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) (X.h 0) = X.h 0 :=
  (X.smul_H _ _ (eventuallyGtAtTopMono 0)).trans (congrArg X.H (finsuppLapplyIdentity_5 succSuccInjective g (by simp)))
theorem equivIdentity_2 (i k n : ℕ) : a.smul (subgroupZMod_5 p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.smul_F _ _ (valueNeZero_3 n), subgroupZMod_5, subgroupZMod_9]
theorem equivIdentity_3 (i k n : ℕ) : a.smul (subgroupZMod_5 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.smul_H _ _ (eventuallyGtAtTopMono n)).trans (congrArg X.H (subgroupZMod_10 _ _ n))
theorem inftyRootEq {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : FpSpace p) (s) :
    X.F (onePointZMod_17 (r • v) s) = X.F (onePointZMod_17 v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, onePointZMod_17, _root_.map_smul, X.F_smul r _ hr]
  | coe s => simp only [h₂, onePointZMod_17, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem evalIdentityEqSetoid_2 {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.smul (subgroupZMod_5 p 0 1) (X.evalIdentity_3.pointFiltration s) = X.pointFiltration (γ • s) := by
  have form := injectiveMono (valueNeZero_5 s)
  have vec := injectiveMonoNeZero (linearMapZeroApply s)
  rw [pointFiltration, pointFiltration, evalIdentityIdentity_12, evalIdentityIdentity_20 X (linearMapZeroApply s), Action.smul, coneIdentity_2, coneIdentity, boxMidIdentityEq]
  change _ • (a.smul _ _ ⊞₂ a.smul _ _) = _
  rw [X.smul_F _ _ vec, X.smul_H _ _ form]
  have he (n) : (subgroupZMod_5 p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := subgroupZMod_9 _ _ n
  have hs (n) : coordFunctional p n ∘ₗ (subgroupZMod_5 p 0 1).1.symm.toLinearMap = coordFunctional p (Equiv.swap 0 1 n) := subgroupZMod_10 _ _ n
  cases s with
  | infty => simp [h₁, pointVector, pointCovector, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 1) h
    have vec : injectiveMono_2 (pointCovector (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← injectiveMonoEqU ne, addIdentity_67, finsuppLapplyIfCongrEq, finsuppLapplyIfCongrEq, finsuppLapplyIdentity_3, finsuppLapplyIdentity_3, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.F_smul (-1) (pointVector _) neg, ← X.H_smul (-1) (pointCovector _) neg]
    simp [pointVector, pointCovector, he, hs, addIdentity_67, finsuppLapplyIfCongrEq, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem eqOrNeInr_2 (i : ℕ) : X.IsBalancedAt 0 (X.f i) := by
  refine X.topConstSmul.impTopSmulEq (eventuallyGtAtTopMono 0) (by simp) (valueNeZero_3 i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem eqOrNeInr (i : ℕ) : X.IsBalancedAt 0 (X.h i) := by
  refine X.topConstSmul.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono 0) (by simp) (eventuallyGtAtTopMono i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem topBox_3 (i : ℕ) : IdealIndRenameBindData (X.f 0) (X.h 0) (X.f i) := (X.antipodal.sEqStep _).1 (eqOrNeInr_2 X i)
theorem topBox_4 (i : ℕ) : IdealIndRenameBindData (X.f 0) (X.h 0) (X.h i) := (X.antipodal.sEqStep _).1 (eqOrNeInr X i)
theorem topBox_2 : X.IsBalancedAt 0 X.V := (X.antipodal.sEqStep _).2 (IdealIndRenameBindData.box X.antipodal (topBox_3 X 0) (topBox_3 X 1))
theorem topBox : X.IsBalancedAt 0 X.V' := (X.antipodal.sEqStep _).2 (IdealIndRenameBindData.box X.antipodal (topBox_4 X 0) (topBox_4 X 1))
theorem zModOnePoint_3 (s) : L2Filtration.PairingsCancelOnSteps X.V X.V' (X.F (pointVector s)) := (X.topConstSmul.setoidInProof_5 s).2.1
theorem zModOnePoint_4 : IdealIndRenameBindData X.V X.V' (X.f 0) := by
  have := zModOnePoint_3 X (0 : ZMod p)
  rw [zModIdentity_16] at this
  exact (X.zeroNeOneSub.sEqStep _).1 this
theorem onePointInfty_8 : IdealIndRenameBindData X.V X.V' (X.h 0) := (X.zeroNeOneSub.sEqStep _).1 (X.topConstSmul.setoidInProof_5 OnePoint.infty).2.2
theorem topTopBoxEq : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [boxMidIdentityEq, V, boxMidIdentityEq (X.f 0), IdealIndRenameBindData.equivEqZero X.antipodal (topBox_3 X 1)]
theorem topTopBoxEq_2 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [boxMidIdentityEq, V', boxMidIdentityEq (X.h 0), IdealIndRenameBindData.equivEqZero ((boxMidIdentityEq _ _).trans X.antipodal) (topBox_4 X 1).symm]
theorem matrixEqZero_111 (s) : conePairing X.V (X.pointFiltration s) = 0 := by
  have par (s) : IdealIndRenameBindData X.V X.V' (X.pointFiltration s) := (X.zeroNeOneSub.sEqStep _).1 (X.topConstSmul.setoidInProof_5 s).1
  have pair {s t} (h : s ≠ t) : conePairing X.V (X.pointFiltration s) + conePairing X.V (X.pointFiltration t) = 0 := by
    rw [← IdealIndRenameBindData.matrixIdentity_15 X.zeroNeOneSub (par s) (par t), show X.pointFiltration s ⊞₂ X.pointFiltration t = 0 from X.setoidInProof_4 h, matrixEqZero]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := sDistinct_6 s
  linarith [pair h₁, pair h₂, pair h₃]
theorem matrixEqPow_10 (s) : conePairing (X.F (pointVector s)) X.V = radius (X.f 0) ^ 2 := by
  have par : IdealIndRenameBindData X.V X.V' (X.pointFiltration s) := (X.zeroNeOneSub.sEqStep _).1 (X.topConstSmul.setoidInProof_5 s).1
  have hPowIdentity_455 : radius X.V ^ 2 = 2 * radius (X.f 0) ^ 2 := by
    rw [V, powEqMatrix, X.conePairing_F_F_eq_zero, X.powIdentity_12 (valueNeZero_3 1)]; ring
  rw [← (X.setoidIdentity_2 s).1, matrixIdentity, IdealIndRenameBindData.matrixIdentity_15 X.zeroNeOneSub par ((matrixIdentitySmul X.zeroNeOneSub).smul _), matrixEqZero_111,
    matrixIdentity_2, matrixEqPow, hPowIdentity_455]
  push_cast; ring
theorem matrixEqZero_61 (s) : conePairing (X.F (pointVector s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = pointVector s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact existsDerivationIdentity (i := 1) (k := 2) (by simp [pointVector]) (by simp) (by simp [pointVector]) (by simp)
    | coe s => exact existsDerivationIdentity (i := 0) (k := 2) (by simp [pointVector]) (by simp) (by simp [pointVector]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.smul_F _ _ (valueNeZero_3 0), ← X.smul_F _ _ (valueNeZero_3 1), Action.smul, Action.smul, matrixIdentity_20, X.conePairing_F_F_eq_zero]
theorem matrixEqZero_49 (s) : conePairing (X.F (pointVector s)) (X.h 2) = 0 := by
  classical
  rw [h, X.topConstSmul.matrixEqIntegral_2 (eventuallyGtAtTopMono 2) (valueNeZero_5 s), ite_eq_left (by cases s <;> simp [pointVector])]

end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry

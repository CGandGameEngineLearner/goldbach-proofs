module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.IsPointHyperplaneModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.HzBox

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : Action Γ M) (g : Γ)
theorem isometryInProof_6 : Isometry (a.smul g) := isometryCone_2 _ _
theorem matrixIdentity_104 (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y := matrixIdentity_20 _ _ x y
theorem coneIdentityActIdentityEq_2 (x : M.F) : radius (a.smul g x) = radius x := coneIdentity_4 _ _ x
theorem coneIdentityActIdentityEq (x y : M.F) : a.smul g (x ⊞₂ y) = a.smul g x ⊞₂ a.smul g y := coneIdentity _ _ x y
theorem actIdentity (t : ℝ≥0) (x : M.F) : a.smul g (t • x) = t • a.smul g x := coneIdentity_2 _ _ t x
theorem actionEq_4 (x : M.F) : (a.smul g x).firstMoment = x.firstMoment := coneIdentity_5 _ _ x
theorem actionInProof_3 {x y z : M.F} (h : L2Filtration.PairingsCancelOnSteps x y z) : L2Filtration.PairingsCancelOnSteps (a.smul g x) (a.smul g y) (a.smul g z) :=
  (coneInProof_4 _ _).2 h
end Action

theorem existsDerivationIdentity_2 {v : FpSpace p} {ψ : FpDual p} (hψ : IsNonzeroFinitelySupported p ψ) (h : ψ v = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v ∧ toLinearMapOnePoint g (coordFunctional p 0) = ψ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![v] ![ψ] (by simpa using hψ) (by simpa using h)
  exact ⟨g, hg 0⟩
theorem isHomogeneousIffClosure {v : FpSpace p} (hvImpl : v ≠ 0) : ∃ ψ : FpDual p, IsNonzeroFinitelySupported p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := ringHomEqLamSubmodule ![v] (by simpa using hvImpl)
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem zModIdentity_3 {v : FpSpace p} (hvImpl : v ≠ 0) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := isHomogeneousIffClosure hvImpl
  exact (existsDerivationIdentity_2 hψ h).imp fun _ hg => hg.1
theorem algebraMapEqMatrixDependent {u v : FpSpace p} {φ ψ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hψ : IsNonzeroFinitelySupported p ψ) (h₁ : φ u = 1)
    (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ toLinearMapOnePoint g (coordFunctional p 1) = ψ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![u, v] ![φ, ψ] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 1).2⟩
theorem existsFilterUpwardsOnePoint {j v : FpSpace p} {ψ : FpDual p} (hj : j ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ) (h0 : ψ j = 0) (h : ψ v = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ toLinearMapOnePoint g (coordFunctional p 1) = ψ := by
  obtain ⟨φ, hφ, h₁⟩ := isHomogeneousIffClosure hj
  have h₂ : (φ - φ v • ψ) j = 1 := by simp [h₁, h0]
  refine algebraMapEqMatrixDependent (φ := φ - φ v • ψ) ⟨fun h₃ => by simp [h₃] at h₂, ?_⟩ hψ h₂ (by simp [h]) h0 h
  filter_upwards [hφ.2, hψ.2] with n h₄ h₅
  simp [h₄, h₅]
theorem existsSmulInvNeZero {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = pointVector s ∧ g.1 (e p 1) = pointVector t := by
  have h₁ : pointCovector t (pointVector s) ≠ 0 := fun h₀ => h (iffSubgroupZModAtTop.1 h₀).symm
  have h₂ : pointCovector s (pointVector t) ≠ 0 := fun h₀ => h (iffSubgroupZModAtTop.1 h₀)
  obtain ⟨g, hg₀, hg₁, -⟩ := algebraMapEqMatrixDependent (u := pointVector s) (v := pointVector t)
    ((linearMapZeroApply t).smul (inv_ne_zero h₁)) ((linearMapZeroApply s).smul (inv_ne_zero h₂))
    (by simp [h₁]) (by simp [iffSubgroupZModAtTop]) (by simp [iffSubgroupZModAtTop]) (by simp [h₂])
  exact ⟨g, hg₀, hg₁⟩
theorem zModNeZero_5 (ι : ℕ ↪ ℕ) {v : FpSpace p} (hvImpl : v ≠ 0) : zMod_14 ι v ≠ 0 :=
  fun h => hvImpl (injectiveInProof_8 ι (h.trans (map_zero _).symm))
theorem vNeZero_2 {v : FpSpace p} {ψ : FpDual p} (h : ψ v ≠ 0) : v ≠ 0 := fun h₀ => h (by rw [h₀, map_zero])
theorem zeroNotMemRange : 0 ∉ Set.range succSuccInjective := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn
@[simp] theorem equivIdentity_5 (i j n : ℕ) : (subgroupZMod_5 p i j).1 (e p n) = e p (Equiv.swap i j n) := subgroupZMod_9 _ _ n
@[simp] theorem equivIdentity_15 (i j n : ℕ) : toLinearMapOnePoint (subgroupZMod_5 p i j) (coordFunctional p n) = coordFunctional p (Equiv.swap i j n) :=
  subgroupZMod_10 _ _ n

variable {a : Action (eventuallyFixingGL p) M} (G : PointHyperplaneModel a)
theorem zModIdentity_171 (g : eventuallyFixingGL p) {v} (hvImpl : v ≠ 0) : a.smul (valuationEqOne_7 p succSuccInjective g) (G.F (zMod_14 succSuccInjective v)) = G.F (zMod_14 succSuccInjective (g.1 v)) := by
  rw [G.smul_F _ _ (zModNeZero_5 succSuccInjective hvImpl), zModIdentity_22]
theorem zModEq_5 (g : eventuallyFixingGL p) {ψ} (hψ : IsNonzeroFinitelySupported p ψ) :
    a.smul (valuationEqOne_7 p succSuccInjective g) (G.H (finsuppLcomapDomain succSuccInjective ψ)) = G.H (finsuppLcomapDomain succSuccInjective (toLinearMapOnePoint g ψ)) := by
  rw [G.smul_H _ _ (hψ.finsuppLcomapDomain succSuccInjective), ← rangeLinearEquivEq]
theorem addEqZMod_2 (g : eventuallyFixingGL p) (i : ℕ) : a.smul (valuationEqOne_7 p succSuccInjective g) (G.f (i + 1)) = G.F (zMod_14 succSuccInjective (g.1 (e p i))) := by
  rw [← zModIdentity_171 G g (valueNeZero_3 i), zModIdentity_10, addIdentity_72]
theorem addEqFinsuppLapply (g : eventuallyFixingGL p) (i : ℕ) : a.smul (valuationEqOne_7 p succSuccInjective g) (G.h (i + 1)) = G.H (finsuppLcomapDomain succSuccInjective (toLinearMapOnePoint g (coordFunctional p i))) := by
  rw [← zModEq_5 G g (eventuallyGtAtTopMono i), finsuppLapplyIdentity, addIdentity_72]
theorem subgroupZModEq (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) (G.f 0) = G.f 0 := by
  rw [G.smul_F _ _ (valueNeZero_3 0), subgroupZModRangeEq succSuccInjective g zeroNotMemRange]
theorem zModEq_2 (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) (G.h 0) = G.h 0 :=
  (G.smul_H _ _ (eventuallyGtAtTopMono 0)).trans (congrArg G.H (finsuppLapplyIdentity_5 succSuccInjective g zeroNotMemRange))
theorem eqOrNeElim (i : ℕ) : L2Filtration.IsOpposite (G.f i) (G.h i) := G.valueEqZero_32 (eventuallyGtAtTopMono i) (by simp)
theorem zMod_83 {v : FpSpace p} {ψ : FpDual p} (hψ : IsNonzeroFinitelySupported p ψ) (h : ψ v ≠ 0) :
    L2Filtration.IsOpposite (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) := G.valueEqZero_32 (hψ.finsuppLcomapDomain succSuccInjective) (by rwa [zModIdentity_18])
theorem zModIdentity_72 {v : FpSpace p} {ψ : FpDual p} (h : ψ v ≠ 0) : G.F (zMod_14 succSuccInjective ((ψ v)⁻¹ • v)) = G.F (zMod_14 succSuccInjective v) := by
  rw [_root_.map_smul, G.F_smul _ _ (inv_ne_zero h)]
theorem inlRoot {i j : ℕ} (h : i ≠ j) : G.IsBalancedAt i (G.f j) :=
  G.topConstSmul.impTopSmulEq (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 j) (.inl (by simp [h]))
theorem _root_.ArithmeticProofFramework.ResidueGeometry.PointHyperplaneModel.Compatible.inlInProof_21 {X : PointHyperplaneModel a} (hc : X.Compatible G) {i j : ℕ} (h : j ≠ i) :
    G.IsBalancedAt i (X.h j) := hc.impTopLeftNeZeroOfSmul (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono j) (.inl (by simp [h]))

theorem tEqZero_3 (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.IsBalancedAt (ι i) ξ)
    (ht : ∀ i, conePairing ξ (G.h (ι i)) = t) : t = 0 := by
  have h₁ : t ≤ 0 := tNonpos (ξ := ξ) (fun n => (G.powIdentity_44 ι n).2.le) fun i => by
    rw [matrixIdentity, ht]
  have h₂ : -t ≤ 0 := tNonpos (ξ := ξ) (fun n => (G.powIdentity_44 ι n).1.le) fun i => by
    rw [matrixIdentity, ← ht i, (eqOrNeElim G (ι i)).matrixIdentity_61 (hk i), neg_neg]
  linarith

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory

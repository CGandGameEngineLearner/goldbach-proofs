module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInfiniteTheory

theorem matrixNonneg_11 {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} (hx : x.firstMoment = 0)
    (h : ∀ t, 0 ≤ conePairing (L2Filtration.ofLatticeElement (y.step t)) x) : 0 ≤ conePairing y x := by
  rw [L2Filtration.integrableEqStep]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t

theorem existsSmulEqMean (Q : SubDegLowFlagData a) (i : SubAppZModLeComapData a b) : ∃ Q' : SubDegLowFlagData b, ∀ v, Q'.F v = i.linearMapIff (Q.F v) :=
  ⟨{ F v := i.linearMapIff (Q.F v)
     subgroupZMod_4 g d hd := by rw [← i.zModEq, Q.subgroupZMod_4 g d hd]
     smulEq c d hc := by rw [Q.smulEq c d hc]
     mean := (coneIdentity_5 _ _ _).trans Q.mean
     hMatrixEqZero := (matrixIdentity_20 _ _ _ _).trans Q.hMatrixEqZero
     addIdentity_9 := by simp only [SubAppZModLeComapData.linearMapIff, ← coneIdentity, Q.addIdentity_9] }, fun _ => rfl⟩

theorem existsDerivationIdentityForallFinTwo_2 {v : FpSpace p} {ψ : FpDual p} (hvImpl : coordFunctional p 1 v = 0) (hψ : IsNonzeroFinitelySupported p ψ) (h : ψ v = 1) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v ∧ toLinearMapOnePoint g (coordFunctional p 0) = ψ ∧ toLinearMapOnePoint g (coordFunctional p 1) = coordFunctional p 1 := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![v, e p 1 - ψ (e p 1) • v] ![ψ, coordFunctional p 1]
    (by simp [Fin.forall_fin_two, hψ, eventuallyGtAtTopMono]) (by simp [Fin.forall_fin_two, h, hvImpl])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩

theorem actionSmulEq (X : PointHyperplaneModel a) {z : M.F} (hz : ∀ g, toLinearMapOnePoint g (coordFunctional p 1) = coordFunctional p 1 → a.smul g z = z)
    (h : X.IsBalancedAt 0 z) {v ψ} (hvImpl : coordFunctional p 1 v = 0) (hψ : IsNonzeroFinitelySupported p ψ) (h' : ψ v ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := existsDerivationIdentityForallFinTwo_2 (v := (ψ v)⁻¹ • v) (by simp [hvImpl]) hψ (by simp [h'])
  have := actionInProof_3 a g h
  rwa [hz g h₂, X.smul_F g _ (valueNeZero_3 0), X.smul_H g _ (eventuallyGtAtTopMono 0), h₀, X.F_smul _ _ (inv_ne_zero h'),
    show coordFunctional p 0 ∘ₗ _ = ψ from h₁] at this

theorem subgroupZModEq_2 (Q : SubDegLowFlagData a) (g : eventuallyFixingGL p) (hg : toLinearMapOnePoint g (coordFunctional p 1) = coordFunctional p 1) :
    (a.comp (rankLeMinpoly p)).smul g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [Action.subAppEq, Q.subgroupZMod_4 _ _ (valueNeZero_3 1), ← injectiveMonoIdentity, injectiveMonoIdentity_2 g (eventuallyGtAtTopMono 1), hg]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory

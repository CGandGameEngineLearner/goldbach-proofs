module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SigTail

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action G M}

theorem Action.matrixIdentity_111 (a : Action G M) (g : G) (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y := matrixIdentity_20 _ _ x y

theorem Action.matrixIdentity_807 {u : M.F} (hu : ∀ g, a.smul g u = u) (g : G) (x : M.F) : conePairing (a.smul g x) u = conePairing x u := by
  rw [← a.matrixIdentity_111 g x u, hu]

theorem SublatticeMemMemIsComplData.lamEqFinrankIdentity (hc : SublatticeMemMemIsComplData a) {u : M.F} (hu : ∀ g, a.smul g u = u) :
    ∃ (N : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := N) (φ.app ι A) = FiniteMassSubmoduleSystem.rank A) (n n' : N.F),
      L2Filtration.IsOpposite n n' ∧ radius n = radius u ∧ (∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x)) ∧
        ∀ x, conePairing (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x) n = -conePairing x u := by
  obtain ⟨N, φ, h, u', topInProof, comapBound⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (boxMidIdentityEq _ _).trans topInProof, ?_, fun x t => (add_comm _ _).trans (comapBound x t), fun x => ?_⟩
  · rw [(matrixIdentity_21 topInProof).1, coneIdentity_4]
  · have := (topInProof.sEqStep _).1 (comapBound x)
    rw [matrixIdentity_20] at this
    linarith

theorem SublatticeMemMemIsComplData.matrixBound_140 (hc : SublatticeMemMemIsComplData a) {u : M.F} (hu : ∀ g, a.smul g u = u) (x y : M.F) :
    conePairing (x ⊞₂ y) u ≤ conePairing x u + conePairing y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.lamEqFinrankIdentity hu
  have := matrixBound n (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) x) (FiniteMassSubmoduleSystem.mapFiltration φ (h Unit) y)
  simp only [← coneIdentity, matrixIdentity n, e] at this
  linarith

theorem SublatticeMemMemIsComplData.matrixBound_211 (hc : SublatticeMemMemIsComplData a) {u : M.F} (hu : ∀ g, a.smul g u = u) {t : ℝ} (ht : 0 ≤ t) :
    IsClosedConvexNonempty {x | conePairing x u ≤ t} := by
  refine ⟨isClosed_le (continuousGtMatrix.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.matrixBound_140 hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← toNNRealIdentity_2 x y hs, matrixIdentity_4, matrixIdentity_4, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show conePairing x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show conePairing y u ≤ t from hy) hs.1
  change conePairing (geodesicPoint x y s) u ≤ t
  linarith
end Central

section IntermediateFieldAlgebraicClosure
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem equivSwapApplyLeftEq_3 (i j : ℕ) : (subgroupZMod_5 p i j).1 (e p i) = e p j := by
  rw [subgroupZMod_5, subgroupZMod_9, Equiv.swap_apply_left]

theorem equivSwapApplyLeftEq_4 (i j : ℕ) : toLinearMapOnePoint (subgroupZMod_5 p i j) (coordFunctional p i) = coordFunctional p j := by
  rw [subgroupZMod_5, subgroupZMod_10, Equiv.swap_apply_left]

theorem PointHyperplaneModel.equivIdentity_2 (X : PointHyperplaneModel a) (n : ℕ) : a.smul (subgroupZMod_5 p 0 n) (X.f 0) = X.f n := by
  rw [X.smul_F _ _ (valueNeZero_3 0), equivSwapApplyLeftEq_3]

theorem PointHyperplaneModel.equivIdentity_3 (X : PointHyperplaneModel a) (n : ℕ) : a.smul (subgroupZMod_5 p 0 n) (X.h 0) = X.h n := by
  rw [X.smul_H _ _ (eventuallyGtAtTopMono 0)]
  exact congrArg X.H (equivSwapApplyLeftEq_4 0 n)

theorem eventuallyFixingGL.uIdentity_9 {v : FpSpace p} (hvImpl : v ≠ 0) : ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := ringHomEqLamSubmodule (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 hvImpl)
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem PointHyperplaneModel.matrixNonpos_7 (X : PointHyperplaneModel a) {u : M.F} (hu : ∀ g, a.smul g u = u) :
    (∀ v ≠ 0, conePairing (X.F v) u ≤ 0) ∧ conePairing (X.h 0) u ≤ 0 := by
  have norm := fun n => X.powIdentity_44 (Function.Embedding.refl ℕ) n
  refine ⟨fun v hvImpl => ?_, tNonpos (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := eventuallyFixingGL.uIdentity_9 hvImpl
    rw [← X.smul_F g _ (valueNeZero_3 0), Action.matrixIdentity_807 hu]
    refine tNonpos (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.equivIdentity_2 n, Action.matrixIdentity_807 hu]
  · rw [← X.equivIdentity_3 n, Action.matrixIdentity_807 hu]

variable {w : M.F} (hw : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) w = w)
include hw

theorem symmApplyEqLinearMapEq {g : eventuallyFixingGL p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : toLinearMapOnePoint g (coordFunctional p 0) = coordFunctional p n) :
    a.smul g w = a.smul (subgroupZMod_5 p 0 n) w := by
  obtain ⟨g', e⟩ := gIdentity_12 ((subgroupZMod_5 p 0 n)⁻¹ * g)
    ((subgroupZMod_5 p 0 n).1.symm_apply_eq.2 (h.trans (equivSwapApplyLeftEq_3 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((subgroupZMod_5 p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (equivSwapApplyLeftEq_4 0 n) ((subgroupZMod_5 p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (subgroupZMod_5 p 0 n) g, Action.mulIdentity_47, ← e, hw]

theorem subgroupZModIdentity_5 {g : eventuallyFixingGL p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : toLinearMapOnePoint g (coordFunctional p m) = coordFunctional p n) :
    a.smul g (a.smul (subgroupZMod_5 p 0 m) w) = a.smul (subgroupZMod_5 p 0 n) w := by
  rw [← Action.mulIdentity_47]
  exact symmApplyEqLinearMapEq hw ((congrArg g.1 (equivSwapApplyLeftEq_3 0 m)).trans h)
    ((congrArg (toLinearMapOnePoint g) (equivSwapApplyLeftEq_4 0 m)).trans h')

theorem subgroupZModGt : IsometryEquivCondition fun n => a.smul (subgroupZMod_5 p 0 n) w := fun i j =>
  ⟨a.smul (subgroupZMod_5 p i j), isometryCone_2 _ _, coneIdentity_2 _ _, fun n =>
    subgroupZModIdentity_5 hw (subgroupZMod_9 _ _ n) (subgroupZMod_10 _ _ n)⟩

theorem filterUpwardsGt (g : eventuallyFixingGL p) :
    a.smul g (trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) w) = trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) w := by
  refine (subgroupZModGt hw).isometryEquivEq (isometryCone_2 _ _) ?_
  filter_upwards [g.2, eventuallyFixingGL.finsuppLapplyIdentity_4 g] with n h h' using subgroupZModIdentity_5 hw h h'

theorem matrixBound_99 {z : M.F} (hz : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) z = z) :
    conePairing z (a.smul (subgroupZMod_5 p 0 1) w) ≤ conePairing z (trdegEqCardinal fun n => a.smul (subgroupZMod_5 p 0 n) w) := by
  rw [matrixIdentity z (trdegEqCardinal _)]
  refine (subgroupZModGt hw).tLeMatrix ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n) = subgroupZMod_5 p 1 (n + 1) := subgroupZModIdentity succSuccInjective 0 n
  rw [← a.matrixIdentity_111 (subgroupZMod_5 p 1 (n + 1)), subgroupZModIdentity_5 hw (equivSwapApplyLeftEq_3 1 _) (equivSwapApplyLeftEq_4 1 _), ← e, hz, matrixIdentity]
end IntermediateFieldAlgebraicClosure

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {ε : ℝ} (Φ : ZModTailDistSigData X ε)

theorem ZModTailDistSigData.matrixLeMul_6 (hc : SublatticeMemMemIsComplData a) (hΦ : Φ.DerivationIntermediateFieldCondition ε) {u : M.F} (hu : ∀ g, a.smul g u = u) :
    conePairing Φ.fromBlocksIdentity u ≤ ε * radius u := by
  obtain ⟨hF, hH⟩ := X.matrixNonpos_7 hu
  have h₀ : conePairing Φ.H₀ u ≤ ε * radius u := by
    obtain ⟨N, φ, h, n, n', topInProof, norm, comapBound, e⟩ := hc.lamEqFinrankIdentity hu
    have pos := hΦ N φ h n n' topInProof comapBound
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -conePairing (X.F (pointVector s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (valueNeZero_5 s))
    linarith
  have hb : conePairing Φ.b u ≤ ε * radius u := by
    refine Φ.elimNeZero.cMembership_2 (hc.matrixBound_211 hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (valueNonneg u)))
      (.of_forall fun n => ?_)
    have e : a.smul (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.hToLinearMapIdentity _ _ (valueNeZero_3 0), equivSwapApplyLeftEq_3]
    rwa [Set.mem_ofPred_eq, ← e, Action.matrixIdentity_807 hu]
  have := hc.matrixBound_140 hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [matrixIdentity_4] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem ZModTailDistSigData.rangeEqEq {ε' : ℝ} (Ψ : ZModTailDistSigData X.evalIdentity_3 ε') (g : eventuallyFixingGL p) : a.smul (valuationEqOne_7 p succSuccInjective g) Ψ.fromBlocksIdentity = Ψ.fromBlocksIdentity := by
  have := Ψ.isAlgClosedUnusedSectionVarsEq (rankLeMinpoly p g)
  rwa [Action.subAppEq, rangeEq, starEqV] at this

end ArithmeticProofFramework.ResidueGeometry

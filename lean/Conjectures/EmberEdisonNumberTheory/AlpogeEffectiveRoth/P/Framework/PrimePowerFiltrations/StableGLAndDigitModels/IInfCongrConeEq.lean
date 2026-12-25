module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Chart

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type}

theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := by simp [boxSum]
theorem spanIdentity {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smulBox {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem elimBoxEq_2 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.elimInProof ha hb (h.box _ hc _ hd), h.elimInProof ha hc (h.box _ hb _ hd), ← h.elimInProof hb hc hd, ← h.elimInProof hc hb hd,
    boxMidIdentityEq b c]
theorem spanIdentity_5 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) : boxSum s u ⊞₂ boxSum s v = boxSum s fun i => u i ⊞₂ v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spanEqZero]
  | insert a s ha ih =>
    have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' : ∀ i ∈ s, v i ∈ 𝒦 := fun i hi => hvImpl i (Finset.mem_insert_of_mem hi)
    rw [spanIdentity_4 h ha hu, spanIdentity_4 h ha hvImpl, spanIdentity_4 h ha fun i hi => h.box _ (hu i hi) _ (hvImpl i hi),
      ← ih hu' hv']
    exact elimBoxEq_2 h (hu a (Finset.mem_insert_self a s)) ((smulBox h).spanInProof hu')
      (hvImpl a (Finset.mem_insert_self a s)) ((smulBox h).spanInProof hv')
theorem unfoldFderivEqEq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : grpOver u N = grpOver v N := by
  refine dist_le_zero.1 (((grpOverMembership u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range_succ_iff.1 hi), dist_self], zero_div]
theorem xEqY {x y : X} (h : radius x ≤ radius y) (h' : radius y ^ 2 ≤ conePairing x y) : x = y := by
  simpa using wIdentity (w := x) (x := y) (y := 0) (by simpa using h) (by simpa using h')
end Cone

section filterPadicAlgCl
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
theorem spanIdentity_14 {σ : Type} [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → M.F) :
    boxSum {a, b} u = u a ⊞₂ u b := by
  have flat := smulBoxIdentityGe (u a) (u b)
  have ha : u a ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨1, 0, by simp⟩
  have hb : u b ∈ {y | ∃ s t : ℝ≥0, y = s • u a ⊞₂ t • u b} := ⟨0, 1, by simp⟩
  rw [spanIdentity_4 flat (by simpa using h) (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    using ⟨ha, hb⟩)]
  simp [boxSum]
theorem spanIdentity_6 (u : Fin 2 → M.F) : boxSum Finset.univ u = u 0 ⊞₂ u 1 :=
  spanIdentity_14 (a := 0) (b := 1) (by decide) u
theorem matrixIdentity_121 (x y : M.F) (c : ℝ≥0) : conePairing x (c • x ⊞₂ y) = c * radius x ^ 2 + conePairing x y := by
  rw [(smulBoxIdentityGe x y).add _ ⟨c, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _ ⟨1, 0, by simp⟩, matrixIdentity_2, matrixEqPow]

theorem powBoundInProof_89 {Ξ : M.F} {x y : ℕ → M.F} {x₀ y₀ : M.F} (hx : Tendsto (grpOver x) atTop (𝓝 x₀))
    (hy : Tendsto (grpOver y) atTop (𝓝 y₀))
    (h : ∀ N, ∃ fixInProof_5 finiteSet_5, L2Filtration.IsOpposite fixInProof_5 finiteSet_5 ∧ (∀ i ≤ N, L2Filtration.PairingsCancelOnSteps fixInProof_5 finiteSet_5 (y i) ∧ IsAsymptotic fixInProof_5 (x i) (y i)) ∧
      asymptoticDist Ξ x₀ y₀ ≤ asymptoticDist fixInProof_5 x₀ y₀) : radius x₀ ^ 2 + asymptoticDist Ξ x₀ y₀ ^ 2 ≤ radius y₀ ^ 2 := by
  have disjointBiUnionLeftEq : Continuous (radius : M.F → ℝ) := by unfold radius; fun_prop
  have step : ∀ N, radius (grpOver x N) ^ 2 + (max (asymptoticDist Ξ x₀ y₀ - dist x₀ (grpOver x N) - dist (grpOver y N) y₀) 0) ^ 2 ≤
      radius (grpOver y N) ^ 2 := fun N => by
    obtain ⟨fixInProof_5, finiteSet_5, topInProof, isOpenMemTarget, le⟩ := h N
    have d3 := grpOverBound_2 topInProof (x := fun i => x (min i N)) (y := fun i => y (min i N))
      (fun i => (isOpenMemTarget _ (min_le_right i N)).1) (fun i => (isOpenMemTarget _ (min_le_right i N)).2) N
    have cut : ∀ z : ℕ → M.F, grpOver (fun i => z (min i N)) N = grpOver z N := fun z =>
      unfoldFderivEqEq fun i hi => by rw [min_eq_left hi]
    rw [cut, cut] at d3
    have t₁ := distMeasureBound fixInProof_5 x₀ (grpOver x N) y₀
    have t₂ := distMeasureBound fixInProof_5 (grpOver x N) (grpOver y N) y₀
    have l₁ := distMeasureLeDist fixInProof_5 x₀ (grpOver x N)
    have l₂ := distMeasureLeDist fixInProof_5 (grpOver y N) y₀
    refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)) d3
    · linarith
    · exact distMeasureNonneg _ _ _
  have lim := le_of_tendsto_of_tendsto' ((((disjointBiUnionLeftEq.tendsto _).comp hx).pow 2).add
    ((((tendsto_const_nhds.sub (tendsto_const_nhds.dist hx)).sub (hy.dist tendsto_const_nhds)).max
      tendsto_const_nhds).pow 2)) (((disjointBiUnionLeftEq.tendsto _).comp hy).pow 2) step
  rwa [dist_self, dist_self, sub_zero, sub_zero, max_eq_left (distMeasureNonneg _ _ _)] at lim
end filterPadicAlgCl

section Vars
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem algebraicNumbersEqConj {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
theorem submoduleIndep {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (e : Γ ≃ Δ) : IsUniformLocal (e ∘ E) := h.comp (uniqueApplySymmApply e)
theorem indepInProof_6 {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : Indep E E' := (indepIff.1 h).2.2
theorem submoduleSubmoduleHA {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E := (indepIff.1 h).1
theorem submoduleHASubmodule {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E' := (indepIff.1 h).2.1
theorem submoduleHA {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal (pairVariables E' E) :=
  submoduleIndep h (Equiv.prodComm _ _)
theorem addGt_2 [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables E fun ω => E ω + E' ω) := submoduleIndep h (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
theorem addGt_12 [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables E' fun ω => E ω + E' ω) := by
  simpa only [add_comm] using addGt_2 (submoduleHA h)
theorem indepGt_2 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → Γ} (h : IsUniformLocal fun ω α => E α ω) (a : σ) :
    Indep (E a) fun ω (β : {β // β ≠ a}) => E β ω :=
  indepInProof_6 (submoduleIndep h (Equiv.funSplitAt a Γ))
end Vars

section Model
variable {K : Type} [Field K] {W : GaussianGeometry K}
theorem smulCommRootEq (g : mixedRenamingGroup) (Ξ x y : W.M.F) : asymptoticDist (g • Ξ) (g • x) (g • y) = asymptoticDist Ξ x y := by
  simp only [asymptoticDist, ← smul_comm g, ← isometrySmulLipschitzWithEq, _root_.dist_smul]
variable [W.IsDense] {Γ Δ : Type}
theorem matrixIdentity_167 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) (hu : IsFixedByStabilizer Z' u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  simpa using (distIdentity_2 h hN (x' := 0) (fun p _ => (matrixEqZero_2 p).le) (by simpa using hN) hx
    (submoduleMatrixIsClosed Z).1.zero hy hu).2.1
theorem iInfCongrConeEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z' Z) {Ξ hyInProof_2 x y : W.M.F} (hN : IsPolarToInvariants hyInProof_2) (submoduleMatrix_218 : IsFixedByStabilizer Z' hyInProof_2)
    (powerSeriesCoeff_13 : IsFixedByStabilizer Z Ξ) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : asymptoticDist (Ξ ⊞₂ hyInProof_2) x y = asymptoticDist Ξ x y := by
  refine iInf_congr fun t => ?_
  have cone := (submoduleMatrixIsClosed (X := W.M.F) Z).1
  have hN' := hN.smul t
  have fix' := (submoduleMatrixIsClosed (X := W.M.F) Z').1.smul t _ submoduleMatrix_218
  have assoc : ∀ z, IsFixedByStabilizer Z z → z ⊞₂ t • (Ξ ⊞₂ hyInProof_2) = t • hyInProof_2 ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [boxIdentity, boxMidIdentityEq z (t • Ξ), (distIdentity_3 h hN' fix' (cone.smul t _ powerSeriesCoeff_13) hz).2, boxMidIdentityEq z,
      boxMidIdentityEq (t • Ξ)]
  rw [assoc x hx, assoc y hy]
  exact (distIdentity_3 h hN' fix' (cone.box _ hx _ (cone.smul t _ powerSeriesCoeff_13)) (cone.box _ hy _ (cone.smul t _ powerSeriesCoeff_13))).1
end Model

end ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2

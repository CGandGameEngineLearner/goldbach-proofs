module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.OnePointZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K}
namespace PerfectRingInftyTheory

section CoprimeCardCondition
omit [Infinite K] [CharP K p] [PerfectRing K p]
theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [this, Fintype.card_option, ZMod.card]
theorem onePointEqAdd (t : ℝ) : ∑ _s : OnePoint (ZMod p), t = (p + 1) * t := by
  rw [Finset.sum_const, Finset.card_univ, onePointIdentity, nsmul_eq_mul]; push_cast; rfl
theorem leftInverseInvFunInjective (z : OnePoint (ZMod p) → M.F) (s) : onePoint_6 p z (onePointEmbedding (K := K) p s) = z s :=
  congrArg z (Function.leftInverse_invFun (onePointEmbedding p).injective s)
theorem sumIdentity_77 {A : Type*} [AddCommMonoid A] (F : OnePoint K → A) :
    ∑ v ∈ onePoint_7 p K, F v = ∑ s, F (onePointEmbedding p s) := Finset.sum_map _ _ _
theorem memMapZModMem {P : OnePoint K → Prop} (h : ∀ s, P (onePointEmbedding p s)) : ∀ v ∈ onePoint_7 p K, P v := fun v hvImpl => by
  obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hvImpl
  exact h s
theorem zModEqOnePoint : onePointEmbedding p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : K) : OnePoint K) := by
  simp [onePointEmbedding]
theorem onePointIdentity_4 : onePointEmbedding p OnePoint.infty = (OnePoint.infty : OnePoint K) := rfl
theorem rationalPointSmul [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) (s : OnePoint (ZMod p)) :
    onePointEmbedding (K := K) p (γ • s) = γ.map (algebraMap (ZMod p) K) • onePointEmbedding (K := K) p s := OnePoint.map_smul _ γ s
end CoprimeCardCondition

variable (z z' : OnePoint (ZMod p) → M.F)
theorem onePointMatrixEq : univInvFun_2 z = submoduleInProof_34 p (onePoint_7 p K) (onePoint_6 p z) := rfl
theorem matrixEq_4 (t : OnePoint K) : (univInvFun_2 z).ringHomBound t = frobeniusLimitFp z t := submoduleIdentity_2 ..
theorem matrixSumIdentity : submonoidEnd.DegMatrixCondition (onePoint_7 p K) (onePoint_6 p z) (univInvFun_2 z) := submoduleInProof_52 ..
theorem matrixIdentity_188 : radius (univInvFun_2 z) = matrixInProof_54 z := submoduleIdentity_7 ..
theorem sumIdentity_228 (ξ : MonotoneCharZeroCondition p M) :
    submonoidEnd.TotalDegreeTopCondition (onePoint_7 p K) (onePoint_6 p z) ξ = ∑ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (z s) ξ - ξ.ringHomEqSupport := by
  simp only [submonoidEnd.TotalDegreeTopCondition, sumIdentity_77, leftInverseInvFunInjective]
theorem distBound_118 : dist (univInvFun_2 z) (univInvFun_2 z') ≤ ∑ s, dist (z s) (z' s) := by
  simpa only [sumIdentity_77, leftInverseInvFunInjective] using (matrixSumIdentity z).filterLeDist (matrixSumIdentity z')
theorem matrixLeSum_2 : matrixInProof_54 z ≤ ∑ s, radius (z s) := by
  simpa only [sumIdentity_77, leftInverseInvFunInjective] using! sumBound_5 p (onePoint_7 p K) (onePoint_6 p z) OnePoint.infty
theorem matrixBound_36 : matrixInProof_54 z ≤ matrixInProof_54 z' + ∑ s, dist (z s) (z' s) := by
  rw [← matrixIdentity_188, ← matrixIdentity_188]
  unfold radius
  linarith [distBound_118 z z', dist_triangle (univInvFun_2 z) (univInvFun_2 z') 0]
theorem sumIdentity_174 (t : OnePoint K) : (frobeniusLimitFp z t).firstMoment = ∑ s, (z s).firstMoment := by
  simpa only [sumIdentity_77, leftInverseInvFunInjective] using! sumIdentity_12 p (onePoint_7 p K) (onePoint_6 p z) t
theorem matrixBound_125 (y : M.F) : ∑ s, conePairing (z s) y ≤ conePairing (univInvFun_2 z) (submonoidEnd.coeffEqSupport _ y) := by
  have fin : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) y).MatrixSubmonoidEndCondition := by rw [submonoidEnd.MatrixSubmonoidEndCondition, submonoidEnd.matrixEqZero_9]; exact ENNReal.zero_ne_top
  simpa only [submonoidEnd.matrixIdentity_49, sumIdentity_77, leftInverseInvFunInjective, matrixIdentity (submonoidEnd.coeffEqSupport _ y)] using (matrixSumIdentity z).le _ fin
theorem appZMod (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    univInvFun_2 (fun s => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z s)) = (univInvFun_2 z).hom φ hφ := appSubmodule p (onePoint_7 p K) (onePoint_6 p z) φ hφ
theorem algebraMapIdentity_101 [DecidableEq K] (γ : GL (Fin 2) (ZMod p)) :
    univInvFun_2 (fun s => z (γ • s)) = (univInvFun_2 z).algebraMapInProof_7 (γ.map (algebraMap (ZMod p) K)) := by
  classical
  set γ' := γ.map (algebraMap (ZMod p) K)
  have image : (onePoint_7 p K).image (γ' • ·) = onePoint_7 p K := by
    refine Finset.eq_of_subset_of_card_le (fun v hvImpl => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hvImpl
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hw
      exact Finset.mem_map.2 ⟨γ • s, Finset.mem_univ _, rationalPointSmul γ s⟩
    · rw [Finset.card_image_of_injective _ (MulAction.injective γ')]
  refine submonoidEnd.submonoidEndStepEq _ _ fun t => ?_
  rw [submonoidEnd.algebraMapEqAdd, onePointMatrixEq, onePointMatrixEq, submoduleIdentity_2, submoduleIdentity_2, ← imageIdentity p _ _ t γ', image]
  refine rangeConditionOnePointEq p _ _ _ _ (memMapZModMem fun s => ?_)
  have : γ'⁻¹ • onePointEmbedding (K := K) p s = onePointEmbedding p (γ⁻¹ • s) := by rw [rationalPointSmul, map_inv]
  rw [this, leftInverseInvFunInjective, leftInverseInvFunInjective, smul_inv_smul]
theorem addIdentity_513 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (t : ℝ≥0) :
    univInvFun_2 (fun s => z s ⊞₂ t • n) = univInvFun_2 z ⊞₂ submonoidEnd.coeffEqSupport _ (((p + 1) * t) • n) := by
  have := submoduleIdentity_28 p (onePoint_7 p K) (onePoint_6 p z) hn (memMapZModMem fun s => by rw [leftInverseInvFunInjective]; exact hk s) fun _ => t
  rw [sumIdentity_77, Finset.sum_const, Finset.card_univ, onePointIdentity, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem addIdentity_201 {n n' : M.F} (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (t : ℝ≥0) (v : OnePoint K) :
    frobeniusLimitFp (fun s => z s ⊞₂ t • n) v = frobeniusLimitFp z v ⊞₂ ((p + 1) * t) • n := by
  have := sumIdentity_6 p (onePoint_7 p K) (onePoint_6 p z) v hn (memMapZModMem fun s => by rw [leftInverseInvFunInjective]; exact hk s) fun _ => t
  rw [sumIdentity_77, Finset.sum_const, Finset.card_univ, onePointIdentity, nsmul_eq_mul, Nat.cast_succ] at this
  exact this
theorem matrixIdentity_216 (γ : GL (Fin 2) (ZMod p)) : matrixInProof_54 (fun s => z (γ • s)) = matrixInProof_54 z := by
  classical
  have h := ((univInvFun_2 z).matrixIdentity_137 (univInvFun_2 z) OnePoint.infty 0 (γ.map (algebraMap (ZMod p) K))).1
  rw [matrixEqPow, matrixEqPow, ← algebraMapIdentity_101, matrixIdentity_188, matrixIdentity_188] at h
  exact (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 h
theorem appMatrix (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    matrixInProof_54 (fun s => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z s)) = matrixInProof_54 z := by
  rw [matrixInProof_54, ← matrixEq_4, appZMod, submonoidEnd.appIdentity_5, coneIdentity_4, matrixEq_4, matrixInProof_54]

omit [Infinite K] in
theorem yIdentity_11 (c : TopIntSmulSubData M) {y : M.F} (h : L2Filtration.PairingsCancelOnSteps c.z c.z' y) : c.valueNonnegPolynomialLe.mapFiltration y = y :=
  L2Filtration.ext (funext fun t => c.sIdentity_8 (h t))
omit [Infinite K] in
theorem appTopInProof (c : TopIntSmulSubData M) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    ∃ c' : TopIntSmulSubData N, c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z ∧ c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z' := by
  refine ⟨⟨_, _, c.R, (coneInProof_5 φ hφ).2 c.topInProof, fun t => ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact congrArg (φ.app Unit) (c.int.1 t)
  · exact (congrArg (φ.app Unit) c.int.2.1).trans (φ.app Unit).map_top'
  · exact (congrArg (φ.app Unit) c.int.2.2).trans (φ.app Unit).map_bot'
theorem appHz_4 (c : TopIntSmulSubData M) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (c' : TopIntSmulSubData N)
    (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') (y : M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ (c.valueNonnegPolynomialLe.mapFiltration y) = c'.valueNonnegPolynomialLe.mapFiltration (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) := by
  have coeffEqSupport : (submonoidEnd.coeffEqSupport (Frobenius.ackMembership K) y).hom φ hφ = submonoidEnd.coeffEqSupport _ (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) :=
    submonoidEnd.submonoidEndStepEq _ _ fun s => by rw [submonoidEnd.appIdentity_5, submonoidEnd.zIdentity_3, submonoidEnd.zIdentity_3]
  rw [← submonoidEnd.submonoidEndComapBoundEq_2 (Λ := Frobenius.ackMembership K) 0 OnePoint.infty c, ← submonoidEnd.submonoidEndComapBoundEq_2 (Λ := Frobenius.ackMembership K) 0 OnePoint.infty c',
    ← coeffEqSupport, submonoidEnd.appHz _ _ _ c φ hφ c' hz hz']

variable (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M)
theorem subAppGt (γ : GL (Fin 2) (ZMod p)) (u : OnePoint (ZMod p)) :
    (univInvFun_2 fun s => z (γ • s)).subInProof_12 j (onePointEmbedding p u) c = (univInvFun_2 z).subInProof_12 j (onePointEmbedding p (γ • u)) c := by
  classical
  rw [algebraMapIdentity_101, submonoidEnd.algebraMapIdentity_29, rationalPointSmul]
theorem appHz_2 (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (c' : TopIntSmulSubData N) (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ ((univInvFun_2 z).subInProof_12 j s c) = (univInvFun_2 fun s => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z s)).subInProof_12 j s c' := by
  rw [appZMod, submonoidEnd.appHz _ _ _ c φ hφ c' hz hz']
theorem onePointIdentity_16 : ((univInvFun_2 z).subInProof_12 j s c).rankMeasure = (frobeniusLimitFp z OnePoint.infty).rankMeasure := by
  rw [submonoidEnd.matrixIdentityMatrixEq_2, ← matrixEq_4, submonoidEnd.arithmeticActionDistinct_2]
theorem matrixIdentity_211 : radius ((univInvFun_2 z).subInProof_12 j s c) = matrixInProof_54 z := by rw [submonoidEnd.matrixIdentityMatrixEq_3, matrixIdentity_188]
variable {c}
omit [Algebra (ZMod p) K] in
theorem matrixBound_150 (ξ : MonotoneCharZeroCondition p M) {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps c.z c.z' y) :
    conePairing ξ (submonoidEnd.coeffEqSupport _ y) ≤ conePairing (ξ.subInProof_12 j s c) y := by
  have := ξ.matrixBound_60 (submonoidEnd.coeffEqSupport _ y) j s c
  rwa [submonoidEnd.submonoidEndComapBoundEq_2, yIdentity_11 c hy] at this
theorem matrixBound_81 {y : M.F} (hy : L2Filtration.PairingsCancelOnSteps c.z c.z' y) : ∑ s, conePairing (z s) y ≤ conePairing ((univInvFun_2 z).subInProof_12 j s c) y :=
  (matrixBound_125 z y).trans (matrixBound_150 j s _ hy)
variable {z} {n n' : M.F}
theorem matrixIdentity_323 (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (h₁ : L2Filtration.PairingsCancelOnSteps c.z c.z' n)
    (h₂ : L2Filtration.PairingsCancelOnSteps c.z c.z' n') : conePairing ((univInvFun_2 z).subInProof_12 j s c) n = ∑ s, conePairing (z s) n ∧
      conePairing (univInvFun_2 z) (submonoidEnd.coeffEqSupport _ n) = ∑ s, conePairing (z s) n ∧ IdealIndRenameBindData n n' ((univInvFun_2 z).subInProof_12 j s c) := by
  have sum : ∑ s, conePairing (z s) n + ∑ s, conePairing (z s) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.sEqStep _).1 (hk s)
  have := hn.matrixNonpos ((univInvFun_2 z).subInProof_12 j s c)
  have := matrixBound_125 z n
  have := matrixBound_150 j s (univInvFun_2 z) h₁
  have := matrixBound_81 z j s h₂
  refine ⟨by linarith, by linarith, ?_⟩
  rw [IdealIndRenameBindData]; linarith
theorem addIdentity_261 (hn : L2Filtration.IsOpposite n n') (hk : ∀ s, L2Filtration.PairingsCancelOnSteps n n' (z s)) (h₁ : L2Filtration.PairingsCancelOnSteps c.z c.z' n)
    (h₂ : L2Filtration.PairingsCancelOnSteps c.z c.z' n') (t : ℝ≥0) :
    (univInvFun_2 fun s => z s ⊞₂ t • n).subInProof_12 j s c ⊞₂ ((p + 1) * t) • n' = (univInvFun_2 z).subInProof_12 j s c := by
  obtain ⟨e₁, e₂, par⟩ := matrixIdentity_323 j s hn hk h₁ h₂
  set r : ℝ≥0 := (p + 1) * t
  have comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps c.z c.z' (r • n) := (c.topInProof.sEqStep _).2 (IdealIndRenameBindData.smul ((c.topInProof.sEqStep _).1 h₁) r)
  have coeffEqSupport : (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) (r • n)).subInProof_12 j s c = r • n := by rw [submonoidEnd.submonoidEndComapBoundEq_2, yIdentity_11 c comapBoundZeroLeOneLe]
  have box : submonoidEnd.subInProof_12 (univInvFun_2 z ⊞₂ submonoidEnd.coeffEqSupport _ (r • n)) j s c =
      (univInvFun_2 z).subInProof_12 j s c ⊞₂ (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) (r • n)).subInProof_12 j s c := by
    refine L2Filtration.distIdentityEq _ _ _ _ _ ?_
    change conePairing ((univInvFun_2 z).subInProof_12 j s c) ((submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing K p) (r • n)).subInProof_12 j s c) = _
    rw [coeffEqSupport, submonoidEnd.matrixLintegralCongrEq, matrixIdentity_2, matrixIdentity_2, e₁, e₂]
  rw [addIdentity_513 z hn hk, box, coeffEqSupport]
  exact IdealIndRenameBindData.equivEqZero (valueEqZero_12 hn r) (par.stepCondition r)

end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry

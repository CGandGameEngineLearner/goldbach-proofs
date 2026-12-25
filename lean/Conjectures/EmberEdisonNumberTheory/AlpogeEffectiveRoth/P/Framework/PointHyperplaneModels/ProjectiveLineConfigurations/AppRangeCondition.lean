module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.CardOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms PerfectRingInfiniteTheory_2
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
theorem rangeConditionSubsetRflGt {k : ℕ} (D : Data M k) (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : onePointData N z R s = D.saturatedFiltration.fiber (homogeneousCoords s) := by
  rw [RangeCondition_3.rangeConditionSubsetRflGt (nd := ⟨nd, injectiveInProof_27 D hg⟩) hN]
  exact (reflElimEq _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).zIdentity.symm.trans (congrArg (roundedTruncation R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M) (s : OnePoint K)
omit [Infinite K] in
theorem inftyMapPow [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    pNeNatDegree p e (onePointEmbedding (K := K) p v) = onePointEmbedding p v ∧ (Frobenius.ofPerfectRing K p).up e (onePointEmbedding (K := K) p v) = onePointEmbedding p v := by
  have up : (Frobenius.ofPerfectRing K p).up e (onePointEmbedding (K := K) p v) = onePointEmbedding p v := by
    cases v with
    | infty => rfl
    | coe a => exact (valuationBoundEqOnePoint p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, pNeNatDegree, Frobenius.sIdentity_7, up], up⟩
theorem tendstoAtTop_5 : Tendsto (frobeniusFiber (Frobenius.ofPerfectRing K p) N z s) atTop (𝓝 (frobeniusLimit p N z s)) := by
  rw [(rangeCondition N).onePointEmbeddingGt, (rangeCondition N).rangeConditionGt]
  exact tendstoAtTop_7 ..
theorem rangeConditionDataEq {R : ℕ} (hz : ∀ v ∈ N, IsIntegerStepWithin (z v) R) : frobeniusLimit p N z s = onePointData N z R s := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).rangeConditionSubsetRflGt]
  exact powIdentityPowZeroEq _ _ _ _ fun v => hz _ ((rangeCondition N).zModIff v)
theorem singleLeSumZeroLeEq {k : ℕ} (D : Data M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.natDegreeNeEval v (homogeneousCoords (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : frobeniusLimit p N z s = D.saturatedFiltration.fiber (homogeneousCoords s) := by
  have hR : ∀ v, D.R v ≤ D.sumR := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [rangeConditionDataEq p N z s (R := D.sumR) fun v hvImpl => ?_, rangeConditionSubsetRflGt D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 hvImpl
  exact hz i ▸ (D.int i).mono (hR i)
theorem rangeConditionOnePointEq (h : ∀ v ∈ N, z v = z' v) : frobeniusLimit p N z s = frobeniusLimit p N z' s := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).rangeConditionGt]
  exact congrArg (haveILimUnder_2 p _ · s) (funext fun v => h _ ((rangeCondition N).zModIff v))
theorem offRangeConditionEq {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    frobeniusLimit p N' z s = frobeniusLimit p N z s := by
  obtain ⟨e, he, off⟩ := (rangeCondition N).strictMonoEqValuation (rangeCondition N') h
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N').rangeConditionGt]
  exact levelEq _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((rangeCondition N').zModIff w) (off w hw)
theorem distBound_8 : dist (frobeniusLimit p N z s) (frobeniusLimit p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).rangeConditionGt, (rangeCondition N).supportEqHeight]
  exact distBound_157 ..
theorem valueEqZero_45 : frobeniusLimit p N (fun _ => (0 : OneCoordFiltration M)) s = 0 := by
  rw [(rangeCondition N).rangeConditionGt, levelEq p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, valueEqZero_315]
theorem sumBound_5 : radius (frobeniusLimit p N z s) ≤ ∑ v ∈ N, radius (z v) := by
  simpa only [valueEqZero_45, radius] using distBound_8 p N z (fun _ => 0) s
theorem matrixBound_6 (u : OneCoordFiltration M) : ∑ v ∈ N, conePairing (z v) u ≤ conePairing (frobeniusLimit p N z s) u := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).supportEqHeight]
  exact matrixBound_92 ..
theorem sumIdentity_12 : (frobeniusLimit p N z s).firstMoment = ∑ v ∈ N, (z v).firstMoment := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).supportEqHeight, sumIdentity_157]
theorem rangeConditionOnePointEq_2 (s' : OnePoint K) : (frobeniusLimit p N z s).rankMeasure = (frobeniusLimit p N z s').rankMeasure := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).rangeConditionGt]
  exact stepBoundInvNeZeroEq ..
theorem sqEqSqValueNonnegEq (s' : OnePoint K) : radius (frobeniusLimit p N z s) = radius (frobeniusLimit p N z s') :=
  (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, rangeConditionOnePointEq_2 p N z s s'])
theorem stepBoundInProof_9 (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (frobeniusLimit p N z s).step a ≤ (frobeniusLimit p N z' s).step a := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).rangeConditionGt]
  exact memOfTendstoProdMkNhdsLe _ _ _ _ _ (fun v => h _ ((rangeCondition N).zModIff v)) a
theorem natAbsIdentity_7 (c : OnePoint K → ℝ) :
    frobeniusLimit p N (fun v => (z v).shift (c v)) s = (frobeniusLimit p N z s).shift (∑ v ∈ N, c v) := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).rangeConditionGt, (rangeCondition N).supportEqHeight, natAbsIdentity_17]
theorem injInjectiveEq [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : frobeniusLimit p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [RangeCondition_3.rangeConditionGt (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], tendstoNhdsUniqueContinuousGtEq]
  rfl
theorem rangeConditionInjectiveOfEq (a : OnePoint K) : frobeniusLimit p {a} z s = z a := by
  rw [RangeCondition_3.rangeConditionGt (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    tendstoNhdsUniqueLabEq]
  rfl
theorem imageEqPow [DecidableEq (OnePoint K)] (e : ℕ) :
    frobeniusLimit p (N.image (pNeNatDegree p e)) (fun v => (p : ℝ≥0) ^ e • z ((Frobenius.ofPerfectRing K p).up e v)) (pNeNatDegree p e s) =
      (p : ℝ≥0) ^ e • frobeniusLimit p N z s := by
  rw [(rangeCondition N).rangeConditionGt, RangeCondition_3.rangeConditionGt (N := N.image (pNeNatDegree p e)) ((rangeCondition N).rangeConditionImage (onePoint_14 _ e)),
    ← powIdentity_74 (K := K), ← onePointIdentity_27]
  simp only [Function.Embedding.trans_apply, onePoint_14, Function.Embedding.coeFn_mk, Frobenius.sIdentity_5]
theorem powIdentity_16 [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => (p : ℝ≥0) ^ e • z v) (pNeNatDegree p e s) =
      (p : ℝ≥0) ^ e • frobeniusLimit p (C.map (onePointEmbedding p)) z s := by
  classical
  have fixed : (C.map (onePointEmbedding p)).image (pNeNatDegree p e) = C.map (onePointEmbedding (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (inftyMapPow p e v).1
  rw [← imageEqPow, fixed]
  refine rangeConditionOnePointEq _ _ _ _ _ fun v hvImpl => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [(inftyMapPow p e c).2]
theorem imageIdentity [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    frobeniusLimit p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = frobeniusLimit p N z s := by
  rw [(rangeCondition N).rangeConditionGt,
    RangeCondition_3.rangeConditionGt (N := N.image (γ • ·)) ((rangeCondition N).rangeConditionImage (MulAction.toPerm γ).toEmbedding),
    levelRootEq p (cardOnePoint_2 N) _ s γ fun _ => rfl]
  simp
theorem appRangeCondition {M' : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    frobeniusLimit p N (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z v)) s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (frobeniusLimit p N z s) := by
  rw [(rangeCondition N).rangeConditionGt, (rangeCondition N).rangeConditionGt, appCone_3]
end ArithmeticProofFramework.ResidueGeometry

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.PerfectRingEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.LeCoeToNNRealMeasurableFst

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open PointHyperplaneModel
def UltrafilterExtSrcClsData.finrankBound {G G' : Type} [Group G] [Group G'] {S T : MetricSpaceCountablePolynomialDep K G} (E : UltrafilterExtSrcClsData 𝒰 S T) (ρ : G' →* G) :
    UltrafilterExtSrcClsData 𝒰 (S.finrankBound ρ) (T.finrankBound ρ) :=
  { toExt := E.toExt.finrankBound ρ, U := E.U, U' := E.U', hAppEqCls := E.hAppEqCls, hAppEqCls_2 := E.hAppEqCls_2, grImpl := E.grImpl
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem valuationPrimes.inlConditionLeDist {N : I → FiniteMassSubmoduleSystem.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) : valuationPrimes 𝒰 fun i => (x i).truncate A :=
  AemeasurableMeasurableFstTheory.FilterDistCondition.lowLeRfl (.of_forall fun i => L2Filtration.lowIteEqLeft (x i) A)
theorem LieFinrankCondition.tendstoGtLam {N : I → FiniteMassSubmoduleSystem.{0} K} {Ω} (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1) {x} (hx : valuationPrimes 𝒰 x) :
    Tendsto (fun i => radius (x i)) 𝒰 (𝓝 (radius (U.lim x))) := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  rw [← lim x hx]
  exact (V.subInProof_35 Unit).tendstoGtLam hx
namespace UltrafilterExtSrcClsData
variable {G : Type} [Group G] {S T : MetricSpaceCountablePolynomialDep K G} (E : UltrafilterExtSrcClsData 𝒰 S T) {x : I → S.src.M.F} (hx : valuationPrimes 𝒰 x)
include hx
theorem tendstoGtMatrix_17 (y : S.src.M.F) : Tendsto (fun n => conePairing (x n) y) 𝒰 (𝓝 (conePairing (E.U.lim x) (E.i.linearMapIff y))) :=
  E.limIdentity_6 y ▸ E.U.tendstoGtLim (fun _ => S.src.one) hx (valuationPrimes.const y)
theorem valuationPrimesEqLim_3 (y : S.src.M.F) :
    valuationPrimes 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.linearMapIff y :=
  ⟨hx.box (fun _ => S.src.one) (valuationPrimes.const y), E.limIdentity_6 y ▸ E.U.limIdentity (fun _ => S.src.one) hx (valuationPrimes.const y)⟩
theorem tendstoGtLim_3 (y y' : S.src.M.F) :
    Tendsto (fun n => polynomialMvPolynomial_2 y y' (x n)) 𝒰 (𝓝 (polynomialMvPolynomial_2 (E.i.linearMapIff y) (E.i.linearMapIff y') (E.U.lim x))) :=
  ((E.tendstoGtMatrix_17 hx y).add (E.tendstoGtMatrix_17 hx y')).neg
theorem tendstoGtDist_3 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).truncate A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).truncate A))) :=
  E.U.limIdentity_7 (fun _ => S.src.one) A hx ▸ E.U.tendstoGtDist (fun _ => S.src.one) hx (valuationPrimes.inlConditionLeDist x A)
end UltrafilterExtSrcClsData
end Ultra
variable [IsAlgClosed K]
set_option linter.unusedSectionVars false
theorem tendstoGtMatrix_25 {N : I → FiniteMassSubmoduleSystem.{0} K} {Ω} (U : LieFinrankCondition 𝒰 N Ω) (h : ∀ i, (N i).mass = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, valuationPrimes 𝒰 (z s)) :
    Tendsto (fun i => matrixInProof_54 fun s => z s i) 𝒰 (𝓝 (matrixInProof_54 fun s => U.lim (z s))) := by
  obtain ⟨V, -, lim⟩ := U.limIdentity_8 h
  have lamGt : ∀ v ∈ Finset.univ.map (onePointEmbedding (K := K) p), L2Filtration.FilterDistCondition 𝒰 (z (Function.invFun (onePointEmbedding p) v)) := fun _ _ => hz _
  simp only [← fun s => lim (z s) (hz s), matrixInProof_54, frobeniusLimitFp]
  rw [ultraUltrafilterGt p _ _ V (fun i => (h i).le) _ lamGt]
  exact (V.subInProof_35 Unit).tendstoGtLam (filterBoundCardGt p _ _ (fun i => (h i).le) _ lamGt)
variable {S T : MetricSpaceCountablePolynomialDep K (eventuallyFixingGL p)} (E : UltrafilterExtSrcClsData 𝒰 S T) {X : PointHyperplaneModel S.src.a} {ε : I → ℝ}
open IsometryPerfectRingTheory
omit [IsAlgClosed K] in
private theorem ZModTailDistSigData.isAlgClosedTendstoEq {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {η : ℝ} (Φ : ZModTailDistSigData X η) {j} (hj : j ≠ 0) :
    (Φ.H j).rankMeasure = Φ.H₀.rankMeasure := by
  obtain ⟨g, rfl⟩ := PerfectRingInfiniteTheory.zModIdentity_3 hj
  rw [← Φ.hToLinearMapIdentity g _ (valueNeZero_3 0)]
  exact FiniteMassSubmoduleSystem.coneIdentity_3 _ _ _
omit [IsAlgClosed K] in
private theorem valuationPrimesGt (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) {j} (hj : j ≠ 0) :
    valuationPrimes 𝒰 fun n => (Φ n).H j := by
  refine valuationPrimes.valuationToNNRealCoe (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => (Φ n).isAlgClosedTendstoEq hj
  obtain ⟨A, hA⟩ := valuationPrimes.const (𝒰 := 𝒰) X.onePointInfty_3 (δ / 2) (half_pos hδ)
  refine ⟨A, ?_⟩
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem ZModTailDistSigData.limIdentity_14 (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) :
    ∃ Φ' : ZModTailDistSigData (X.topNullCondition E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.mass = 1 := fun _ => S.src.one
  have h₀ := valuationPrimesGt hε Φ (valueNeZero_3 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    hToLinearMapIdentity g j hj := by simp only [E.srcEqLim _ (valuationPrimesGt hε Φ hj), fun n => (Φ n).hToLinearMapIdentity g j hj]
    smulTopEq c j hc := by simp only [fun n => (Φ n).smulTopEq c j hc]
    tail A := by
      rw [aevalIdentityInfiniteEq, distIdentity_56]
      exact le_of_tendsto_of_tendsto' (E.tendstoGtDist_3 h₀ A) (hε.const_add _) fun n => (Φ n).tail A
    norm := by
      rw [aevalIdentityInfiniteEq, coneIdentityDistEqEq_2]
      exact le_of_tendsto_of_tendsto' ((E.U.tendstoGtLam one h₀).sub_const _).abs hε fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendstoGtLim_2 one h₀).abs hε fun n => (Φ n).mean
    comapBoundZeroLeOneLe i hi := le_of_tendsto_of_tendsto' (E.tendstoGtLim_3 h₀ _ _) hε fun n => (Φ n).comapBoundZeroLeOneLe i hi
    hMatrixBound_5 := by
      simp only [nullConditionEq_3, coneIdentityDistEqEq_2]
      exact le_of_tendsto_of_tendsto' (((E.tendstoGtMatrix_17 h₀ _).add (E.tendstoGtMatrix_17 h₀ _)).sub_const _).abs hε
        fun n => (Φ n).hMatrixBound_5
    finsuppEqAdd := ?_ }, fun _ => rfl⟩
  have label := fun s => E.valuationPrimesEqLim_3 (valuationPrimesGt hε Φ (valueNeZero_5 s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  have lim := tendstoGtMatrix_25 E.U one _ fun s => (label s).1
  simp only [fun s => (label s).2, mvPolynomialIdentity_2] at lim
  simp only [aevalIdentityIdentity_25, nullConditionEq_3, coneIdentityDistEqEq_2]
  exact ge_of_tendsto' ((lim.pow 2).add hε) fun n => (Φ n).finsuppEqAdd
theorem ZModTailDistSigData.existsLimSig (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, ZModTailDistSigData X (ε n)) :
    ∃ Φ' : ZModTailDistSigData (X.topNullCondition E.i) 0,
      (valuationPrimes 𝒰 (fun n => (Φ n).fromBlocksIdentity) ∧ Φ'.fromBlocksIdentity = E.U.lim fun n => (Φ n).fromBlocksIdentity) ∧
      (valuationPrimes 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).AtTopCondition_3 G (ε n)) → Φ'.AtTopCondition_3 (G.topNullCondition E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).ElimInrCondition_2 (ε n) Z) → Φ'.ElimInrCondition_2 0 (E.i.linearMapIff Z)) ∧
      ∀ Y, (∀ n, (Φ n).elimInr (ε n) Y) → Φ'.elimInr 0 (Y.topNullCondition E.i) := by
  obtain ⟨Φ', hH⟩ := ZModTailDistSigData.limIdentity_14 E hε Φ
  have h₀ := valuationPrimesGt hε Φ (valueNeZero_3 0)
  have elimNeZero : IsometryEquivCondition fun k => E.U.lim fun n => (Φ n).H (e p k) := by simpa only [hH] using Φ'.elimNeZero
  obtain ⟨hIsTranscendenceBasisEqIsAlgebraic, hSrc_5⟩ := E.U.valuationPrimesEqLim (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) h₀ (fun n => (Φ n).elimNeZero)
    (fun k n => (Φ n).isAlgClosedTendstoEq (valueNeZero_3 k)) elimNeZero
  have hb : Φ'.b = E.U.lim fun n => (Φ n).b := by simpa only [ZModTailDistSigData.b, hH] using hSrc_5.symm
  obtain ⟨hSrc_10, hSrc_6⟩ := E.valuationPrimesEqLim_3 hIsTranscendenceBasisEqIsAlgebraic ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  obtain ⟨hSrc_9, hSrc_7⟩ := E.valuationPrimesEqLim_3 h₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hSrc_10, ?_⟩, ⟨hSrc_9, ?_⟩, fun G hG i hi => ?_, fun Z hZImpl hk => ?_, fun Y hY hk => ?_⟩
  · rw [ZModTailDistSigData.fromBlocksIdentity, hb, PointHyperplaneModel.h, nullConditionEq_2, ← mvPolynomialIdentity_2]
    exact hSrc_6.symm
  · rw [ZModTailDistSigData.sig, ZModTailDistSigData.H₀, hH, perfectRingEq, ← mvPolynomialIdentity_2]
    exact hSrc_7.symm
  · rw [ZModTailDistSigData.H₀, hH]
    exact le_of_tendsto_of_tendsto' (E.tendstoGtLim_3 h₀ _ _) hε fun n => hG n i hi
  · simp only [hH, nullConditionEq_3, matrixIdentity_146, coneIdentityDistEqEq_2]
    exact le_of_tendsto_of_tendsto' ((hε.mul_const _).const_sub _) (E.tendstoGtMatrix_17 h₀ Z)
      fun n => hZImpl n ((iffDistDistIdentity E.i).1 hk)
  · simp only [hH, aevalIdentityIdentity_25, nullConditionEq_3, nullConditionEq_2, ← coneIdentityDistEqEq, coneIdentityDistEqEq_2]
    exact ge_of_tendsto' (((((E.tendstoGtMatrix_17 h₀ _).const_mul _).const_add _).add_const _).add (hε.mul_const _))
      fun n => hY n ((iffDistDistIdentity E.i).1 hk)

end ArithmeticProofFramework.ResidueGeometry

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.TendstoGtAtTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.YIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralLeReal

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SkelGaussSumVertexParData
open RadialMetricAction
universe u

theorem measureEqGaussianReal (p q r : ℝ) : (measureInProof_5 p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [measureInProof_5, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem maxIdentity_56 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} (hm : M.mass = 1) (y : M.F) {y' : M.F}
    (h0 : y'.firstMoment = 0) (ϑ : ℝ) :
    jd (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure y y' := by
  have snd := L2Filtration.integrableGtMeasure_2 y y'
  have univSup_9 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (L2Filtration.jointRankMeasure y y') := snd.add (integrable_const ϑ)
  have integralIdentityCoeffIdentity : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (L2Filtration.jointRankMeasure y y') :=
    IntegrableConstIsFiniteMeasureTheory.integrableGtVolume ((L2Filtration.integrableGt_2 y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [maxIdentity_9 hm, split]
  rw [integral_add univSup_9 integralIdentityCoeffIdentity, integral_add snd (integrable_const ϑ), ← L2Filtration.measureIdentity_6, h0, integral_const,
    L2Filtration.measureIdentity_5, FiniteMassSubmoduleSystem.matrixEqRange, hm, one_smul, zero_add]

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {Q : PartitionPath N → Prop}
  {F : PartitionPath N → M.F} (h : HasGaussianChainLaw Q F) {I : Finset N} {x x' : PartitionPath N}
include h

theorem measureIdentity_37 (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    ∃ q r, L2Filtration.jointRankMeasure (F x) (F x') = measureInProof_5 x.norm q r ∧ PartitionPath.entropyProfileDist I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := PartitionPath.valuationBoundBound_3 hc.1 hc.2.1
  rw [← hc.1.normEqValuationBound, ← hc.2.1.normEqValuationBound] at cs
  obtain ⟨-, h₂, h₃⟩ := CongrDistLimUnderTheory.powIdentity_56 (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.normNonneg] at h₂ h₃
  refine ⟨_, _, L2Filtration.measureIdentity _ _ fun a b => (realIdentity_2 _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.normEqValuationBound h₂ (h₃.trans hc.2.1.normEqValuationBound) a b).symm, ?_⟩
  rw [PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1, ← hc.1.normEqValuationBound, ← hc.2.1.normEqValuationBound]
  linear_combination 2 * h₂ - h₃

theorem distIdentity_11 (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    dist (F x) (F x') = PartitionPath.entropyProfileDist I x x' := by
  obtain ⟨q, r, law, sq⟩ := measureIdentity_37 h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [L2Filtration.dist_sq_eq_integral_sq_sub, law, integralEqPow, ← sq, PartitionPath.entropyProfileDist]

theorem gaussianRealIdentity_7 (hx : Q x) (hI : x.IsFiltrationOn I) : (F x).rankMeasure = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.evalIff_13 one_pos one_pos
  rw [PartitionPath.evalIffEqX] at self
  obtain ⟨q, r, law, -⟩ := measureIdentity_37 h hx hx self
  rw [L2Filtration.rankMeasure, law, measureEqGaussianReal]

theorem addEqRange (hx : Q x) (hI : x.IsFiltrationOn I) : (F x).firstMoment = 0 := by
  rw [L2Filtration.firstMoment, gaussianRealIdentity_7 h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem addMonoidAlgebraEqSupport (hx : Q x) (hI : x.IsFiltrationOn I) : radius (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (valueNonneg _) x.normNonneg).1 ?_
  rw [L2Filtration.powEqIntegral, gaussianRealIdentity_7 h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem stepEqNorm (hx : Q x) (hI : x.IsFiltrationOn I) (b : ℝ) : FiniteMassSubmoduleSystem.rank ((F x).step b) = gaussianRealReal x.norm b := by
  rw [← FiniteMassSubmoduleSystem.subCardEq, ← L2Filtration.rankMeasure_Ici_eq_val_step, gaussianRealIdentity_7 h hx hI, SubmoduleZModCondition_7.gaussianRealIdentity_3]

theorem valueEqZero_25 (h₀ : Q PartitionPath.zero) : F PartitionPath.zero = 0 :=
  iffDistEqZeroDistIdentity.1 ((addMonoidAlgebraEqSupport h h₀ (PartitionPath.aevalIff_6 (I := ∅))).trans PartitionPath.aevalIffEqZero)

theorem lowIdentity (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') : conePairing (F x) (F x') = PartitionPath.entropyProfilePairing I x x' := by
  rw [conePairing, addMonoidAlgebraEqSupport h hx hc.1, addMonoidAlgebraEqSupport h hx' hc.2.1, distIdentity_11 h hx hx' hc, PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1, hc.1.normEqValuationBound,
    hc.2.1.normEqValuationBound]
  ring

theorem evalIffEqScaleRoots (hQ : PlusAevalIffScaleMoveAddData Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.dilate ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.evalIff_13 pos one_pos
  have matrixInProof_15 := hI.valuationBoundEqNorm_2 pos one_pos
  rw [PartitionPath.evalIffEqX] at chain matrixInProof_15
  refine SubmoduleZModCondition_7.yIdentity_17 ?_ ?_
  · rw [addMonoidAlgebraEqSupport h (hQ.scale hx pos) (hI.evalIff pos), addMonoidAlgebraEqSupport h hx hI, (hQ.plus hx).evalIffEqNorm pos]
  · rw [distIdentity_11 h (hQ.scale hx pos) hx chain, matrixInProof_15, addMonoidAlgebraEqSupport h hx hI]

theorem valuationBoundIdentity_22 (hm : M.mass = 1) (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') (ϑ : ℝ) :
    integratedColumnRank F (FilteredColumnSystem.twoColumnTest x x' ϑ) = ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := measureIdentity_37 h hx hx' hc
  rw [← maxIdentity_6 sq, ← law, ← maxIdentity_56 hm _ (addEqRange h hx' hc.2.1), diteEqLeftOfFintypeGt]
  simp only [FilteredColumnSystem.twoColumnTest, apply_ite F]

theorem boxValuationBoundEq {w y z : PartitionPath N} (hw : Q w) (hy : Q y) (hz : Q z) (wyImpl : PartitionPath.OnCommonChain I w y)
    (wz : PartitionPath.OnCommonChain I w z) (yz : PartitionPath.OnCommonChain I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.IsFiltrationOn I → PartitionPath.entropyProfilePairing I w u = ϱ * PartitionPath.entropyProfilePairing I z u + PartitionPath.entropyProfilePairing I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w wyImpl.1
  have eyImpl := add y wyImpl.2.1
  have ez := add z wz.2.1
  rw [PartitionPath.valuationBoundIdentity_4 I z w, PartitionPath.valuationBoundIdentity_4 I y w] at ww
  rw [PartitionPath.valuationBoundIdentity_4 I y z] at ez
  have box : radius ((ϱ • F z) ⊞₂ F y) ^ 2 = PartitionPath.entropyProfilePairing I w w := by
    rw [powEqMatrix, valuationIdentity_3, mul_pow, matrixIdentity_4, addMonoidAlgebraEqSupport h hz yz.2.1, addMonoidAlgebraEqSupport h hy yz.1, lowIdentity h hz hy yz.symm,
      yz.1.normEqValuationBound, yz.2.1.normEqValuationBound, ww, eyImpl, ez]
    ring
  refine wIdentity (le_of_eq ((sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 ?_)) (le_of_eq ?_)
  · rw [box, addMonoidAlgebraEqSupport h hw wyImpl.1, wyImpl.1.normEqValuationBound]
  · rw [box, matrixIdentity_2, lowIdentity h hw hz wz, lowIdentity h hw hy wyImpl, ww]

end ArithmeticProofFramework.SkelGaussSumVertexParData

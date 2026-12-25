module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.DownActSmul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Shift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.TsubEqZeroOfLeCoeSubDef
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.FinrankBoundEqSetoid

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace SpectralRepresentation
open PointHyperplaneModel CompatPerfectRingTheory
variable [IsAlgClosed K] (hM : M.mass = 1) {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
include hM
private theorem indicatorIdentityEqv (γ : BoundedWeight) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.idealInclusion n) :
    (B.ofWeight (γ.on hA)).IsStarExtremal := by
  have indicatorIdentity := (B.isStarExtremal_indicator A (BoundedWeight.idImpl.on hA) fun _ => rfl).powGe_2 hM n
  refine indicatorIdentity.congr hM (eqvInProof (B.eqvInProof_26 fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem unionHA (γ : BoundedWeight) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.ofWeight (γ.on hA)).IsStarExtremal) (h₂ : (B.ofWeight (γ.on hA')).IsStarExtremal) :
    (B.ofWeight (γ.on (hA.union hA'))).IsStarExtremal := by
  refine IsStarExtremal.mprInProof hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.pairing_ofWeight_eq_integral]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem measurableSetBiUnionGt (γ : BoundedWeight) (s : Finset ℤ) :
    (B.ofWeight (γ.on (s.measurableSet_biUnion fun n _ => γ.measurableSetIdealInclusion n))).IsStarExtremal := by
  induction s using Finset.induction_on with
  | empty => exact B.indicatorIdentityEqv hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.measurableSetIdealInclusion n
    have h := B.unionHA hM γ hs ((γ.measurableSetIdealInclusion n).diff hs) Set.disjoint_sdiff_right ih
      (B.indicatorIdentityEqv hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem limTendstoGt (γ : BoundedWeight) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    subfieldInProof_3 (fun n => B.ofWeight (γ.on (hA n))) (B.ofWeight γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.integrableGtGaussianReal γ γ)
      (fun n => .of_forall fun μ => ?_) (B.aevalMemAdjoin_2.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [BoundedWeight.on, hμ, mul_self_nonneg]
      · simp [BoundedWeight.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [BoundedWeight.on, hn, h]
      · exact h.mono fun n hn => by simp [BoundedWeight.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.distEqSubmodule _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.distEqSubmodule _ _).2, Real.sqrt_sq dist_nonneg]
theorem limIcc (γ : BoundedWeight) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.ofWeight γ).IsStarExtremal := by
  have lim := B.limTendstoGt γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.measurableSetIdealInclusion n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact IsStarExtremal.ecInProof hM (fun N => B.measurableSetBiUnionGt hM γ _) lim.1 lim.2
theorem limIccStar (γ : BoundedWeight) : (B.ofWeight γ.primeLogbPrime).IsStarExtremal := B.limIcc hM _ fun _ => γ.powIdentity_121
theorem starEqSmul (γ : BoundedWeight) (s) :
    (B.ofWeight γ).star 1 (onePointEmbedding p s) = (B.ofWeight ((γ.logbPrimeSmul.add γ.smulLogbPrime).smul 2)).pointFiltration s := by
  have smul := fun c (δ : BoundedWeight (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : BoundedWeight (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.ofWeight δ) (c • B.ofWeight δ') := fun h => (B.logbPrimeBoxCondition (γ' := .smul _ _) h).congr (eqvInProof_2 _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.logbPrimeSmul.smul 2) (.add _ _) fun _ => rfl
  have hW' : IsBoxSum (B.ofWeight (γ.primeLogbPrime.smul 2)) (B.ofWeight (γ.smulLogbPrime.smul 2)) _ :=
    B.boxCondition_5 (bsInProof_2 := (γ.smul (p + 1)).add (γ.logbPrimeSmul.smul 2)) fun _ => γ.evalEqUniv_2
  have supportIdentity : pairing (B.ofWeight (γ.smulLogbPrime.smul 2)) (B.ofWeight (γ.logbPrimeSmul.smul 2)) = 0 := by
    rw [B.pairing_ofWeight_eq_integral]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.smulLogbPrime.1 μ : ℝ≥0) * (2 * γ.logbPrimeSmul.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.mulEqZero_15, mul_zero, NNReal.coe_zero]
  rw [starEqSetoid hM (B.limIccStar hM γ) (B.logbPrimeBoxCondition fun _ => γ.nNRealCoeLeCoeLe) (le fun _ => γ.lamBound_12)
    (le fun _ => γ.mulLeAdd_12) (le fun μ _ => γ.mulLeAdd_20 μ) (B.topBoxCondition _ _) supportIdentity
    (boxCondition_2 hW (smul _ _) (eqvInProof_2 _) (eqvInProof_2 _)) (boxCondition_2 hW' (smul _ _) (eqvInProof_2 _) (eqvInProof_2 _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).setoidInProof s).symm
theorem powIdentity_49 (γ : BoundedWeight) : (B.ofWeight γ).S ^ 2 = γ.measureLogbPrime B.m := by
  rw [← PointHyperplaneModel.xIdentity_5 (B.ofWeight γ), ← starIdentity_11 hM _ 1 (onePointEmbedding p OnePoint.infty), B.starEqSmul hM, setoidEqPow,
    ← tendstoGtAtTop_9, B.pairing_ofWeight_eq_integral, ← integral_div]
  refine B.integralIdentity_9 fun μ hμ => ?_
  rw [← γ.powEqLogbPrime_2 hμ]
  change ((2 * (γ.logbPrimeSmul.1 μ + γ.smulLogbPrime.1 μ) : ℝ≥0) * (2 * (γ.logbPrimeSmul.1 μ + γ.smulLogbPrime.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem sqEqSqValueNonneg_2 {γ δ : BoundedWeight} (hδ : (B.ofWeight δ).IsStarExtremal) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - BoundedWeight.logbPrime_2 p (γ.1 μ) μ) ^ 2) :
    ExpSymCondition (B.ofWeight γ) (B.ofWeight δ) := by
  refine ⟨B.topBoxCondition γ δ, hδ, (sq_eq_sq₀ (valueNonneg _) dist_nonneg).1 ?_⟩
  change (B.ofWeight γ).S ^ 2 = completionIdentity _ _ ^ 2
  have e : γ.measureLogbPrime B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integralIdentity_9 fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.powIdentity_49 hM, completionIdentityEqPow (B.topBoxCondition γ δ), e, constMul, tendstoGtAtTop_9, tendstoGtAtTop_9]
  ring
theorem unusedSectionVarsSubMembership (γ : BoundedWeight) : ExpSymCondition (B.ofWeight γ) (B.ofWeight γ.primeLogbPrime) :=
  B.sqEqSqValueNonneg_2 hM (B.limIccStar hM γ) fun _ hμ => by rw [γ.logbPrimeIdentity_3 hμ]
set_option linter.unusedSectionVars false in
theorem subMembershipIdentity_10 (γ : BoundedWeight) (i) : radius (B.subMembership γ.logbPrimeSmul γ.smulLogbPrime i) ^ 2 = γ.measureLogbPrime B.m / 2 := by
  rw [subMembershipEqIntegral, BoundedWeight.measureLogbPrime, ← integral_div]
  exact B.integralIdentity_9 fun μ hμ => by rw [← γ.subEqLogbPrime hμ]; ring
theorem constInProof_7 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    ExpSymCondition (B.ofWeight (BoundedWeight.const l).primeLogbPrime) (B.ofWeight (BoundedWeight.const l').primeLogbPrime) := by
  refine B.sqEqSqValueNonneg_2 hM (B.limIccStar hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [BoundedWeight.logbPrimeIdentity_3 _ hμ, BoundedWeight.logbPrimeIdentity_3 _ hμ]
  simp only [BoundedWeight.const]
  rw [BoundedWeight.logbPrimeIdentity_4 (t := l) h0 hμ0]
  rcases BoundedWeight.logbPrimeIdentity_5 (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem starEqLogb (l : ℝ≥0) (hl : 0 < l) : radius (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [starIdentity_11 hM, ← (B.constEqv l).S hM, B.powIdentity_49 hM]
  simp only [BoundedWeight.measureLogbPrime, BoundedWeight.const, BoundedWeight.logbPrime_2, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end SpectralRepresentation

end ArithmeticProofFramework.ResidueGeometry

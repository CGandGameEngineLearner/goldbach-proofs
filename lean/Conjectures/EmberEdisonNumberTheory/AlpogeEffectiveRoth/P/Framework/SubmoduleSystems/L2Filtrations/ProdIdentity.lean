module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.StepEqIndicator
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.FramePre
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

def prodIdentity_2 (x y : L2Filtration L) : ℝ := ∫ p, p.1 * p.2 ∂jointRankMeasure x y

private theorem integrableGt_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable one_le_two

private theorem integrableGtGaussianReal (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable_mul (memLpGtMeasure_2 x y)

theorem prodIdentityEqIndicator (z x : L2Filtration L) {U : Set ℝ} (hU : IsUpperSet U) :
    prodIdentity_2 z (ofLatticeElement (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂jointRankMeasure z x := by
  have law := measureIdentity_10 _ _ monotoneId (indicatorInProof_4 hU) z x
  rw [monotoneIdEqX] at law
  have measurableGtENNReal : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((indicatorInProof_4 hU).mono.measurable.comp measurable_snd)
  rw [prodIdentity_2, stepEqIndicator x hU, law, integral_map measurableGtENNReal.aemeasurable (by fun_prop)]
  rfl

theorem prodIdentityEqIntegral (z x : L2Filtration L) (a : ℝ) :
    prodIdentity_2 z (ofLatticeElement (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂jointRankMeasure z x := by
  rw [← iciEqStep_2, prodIdentityEqIndicator z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem prodIdentityEqIntegral_2 (z x : L2Filtration L) : prodIdentity_2 z (ofLatticeElement ⊤) = ∫ p, p.1 ∂jointRankMeasure z x := by
  simpa [x.top] using prodIdentityEqIndicator z x isUpperSet_univ

theorem prodIdentityIdentity_4 (z x : L2Filtration L) : prodIdentity_2 z x = integratedDegree (fun S => prodIdentity_2 z (ofLatticeElement S)) x := by
  simp only [integratedDegree, prodIdentityEqIntegral, prodIdentityEqIntegral_2 z x]
  rw [ioiEqIntegral (integrableGtStep_2 measurable_snd measurable_fst (integrableGt_2 z x) (integrableGtGaussianReal z x)),
    integralIdentity_16 measurable_snd measurable_fst (integrableGt_2 z x) (integrableGtGaussianReal z x), prodIdentity_2]

private theorem integralEqStep_2 (z : L2Filtration L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂jointRankMeasure z (ofLatticeElement S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂jointRankMeasure z (ofLatticeElement S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (ofLatticeElement S).step 1 = S := stepEqS S one_pos le_rfl
  congr 1
  · rw [← one, ← jointRankMeasure_Ici_prod_Ici, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← measureEqStep_3 z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem integrableEqStep_5 (z : L2Filtration L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      prodIdentity_2 z (ofLatticeElement S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have measurableGtENNReal : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (jointRankMeasure z (ofLatticeElement S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have isIntegralIff : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (jointRankMeasure z (ofLatticeElement S)) :=
    ((integrableGt_2 z (ofLatticeElement S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← integralEqStep_2]
  refine ⟨integrableGtStep_2 measurable_fst measurableGtENNReal int isIntegralIff, ?_⟩
  rw [integralIdentity_16 measurable_fst measurableGtENNReal int isIntegralIff]
  simpa only [stepEqS S one_pos le_rfl, mul_comm] using prodIdentityEqIntegral z (ofLatticeElement S) 1

theorem prodIdentityEqZero (z : L2Filtration L) : prodIdentity_2 z (ofLatticeElement ⊥) = 0 := by
  simp [(integrableEqStep_5 z ⊥).2, CompleteRankLattice.val_bot]

theorem prodIdentityBound_2 (z : L2Filtration L) (S T : L) :
    prodIdentity_2 z (ofLatticeElement S) + prodIdentity_2 z (ofLatticeElement T) ≤ prodIdentity_2 z (ofLatticeElement (S ⊔ T)) + prodIdentity_2 z (ofLatticeElement (S ⊓ T)) := by
  simp only [(integrableEqStep_5 z _).2]
  rw [← integral_add (integrableEqStep_5 z _).1 (integrableEqStep_5 z _).1,
    ← integral_add (integrableEqStep_5 z _).1 (integrableEqStep_5 z _).1]
  refine integral_mono ((integrableEqStep_5 z _).1.add (integrableEqStep_5 z _).1)
    ((integrableEqStep_5 z _).1.add (integrableEqStep_5 z _).1) fun a => ?_
  have h₁ := RealValuedLattice.addBound_41 (z.step a) S T
  have h₂ := RealValuedLattice.val_sup_add_val_inf S T
  dsimp only
  split_ifs <;> linarith

theorem prodIdentityBound (z : L2Filtration L) {x y : L2Filtration L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    prodIdentity_2 z x + prodIdentity_2 z y ≤ prodIdentity_2 z (convolution x y) := by
  rw [prodIdentityIdentity_4 z x, prodIdentityIdentity_4 z y, prodIdentityIdentity_4 z (convolution x y)]
  exact degBoundInProof_2 _ ⊤ (prodIdentityEqZero z) (fun S _ T _ => prodIdentityBound_2 z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory

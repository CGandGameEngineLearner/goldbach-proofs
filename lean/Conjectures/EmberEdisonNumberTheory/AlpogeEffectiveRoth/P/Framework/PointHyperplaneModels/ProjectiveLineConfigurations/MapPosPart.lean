module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L] {x x' n n' y : L2Filtration L} {S T : L}

theorem IsOpposite.matrixNonposMatrixIdentity_2 (hx : IsOpposite x x') (hn : IsOpposite n n') (h : PairingsCancelOnSteps n n' x) (h' : PairingsCancelOnSteps n n' x') :
    PairingsCancelOnSteps x x' n ∧ PairingsCancelOnSteps x x' n' := by
  rw [hn.sEqStep, matrixIdentity x, matrixIdentity x] at h
  rw [hn.sEqStep, matrixIdentity x', matrixIdentity x'] at h'
  rw [hx.sEqStep, hx.sEqStep]
  constructor <;> linarith [hx.matrixNonpos n, hx.matrixNonpos n']

theorem IsOpposite.unfoldMatrixNonpos (h : IsOpposite x x') (hS : PairingsCancelAt x x' S) (hT : PairingsCancelAt x x' T) :
    PairingsCancelAt x x' (S ⊔ T) ∧ PairingsCancelAt x x' (S ⊓ T) := by
  unfold PairingsCancelAt at *
  constructor <;> linarith [h.matrixNonpos (ofLatticeElement (S ⊔ T)), h.matrixNonpos (ofLatticeElement (S ⊓ T)), matrixBound_20 x S T,
    matrixBound_20 x' S T]

theorem mapInProof_2 (x x' : L2Filtration L) : PairingsCancelAt x x' ⊥ := by simp [PairingsCancelAt, botEqZero]

theorem IsOpposite.addEqZero_3 (h : IsOpposite x x') : x.firstMoment + x'.firstMoment = 0 := by rw [← addIdentity, h, valueEqZero_6]

theorem IsOpposite.mapInProof (h : IsOpposite x x') : PairingsCancelAt x x' ⊤ := by
  simpa [PairingsCancelAt, topEqConst, matrixEqMul] using h.addEqZero_3

theorem IsOpposite.supInProof (h : IsOpposite x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, PairingsCancelAt x x' (A j)) : PairingsCancelAt x x' (s.sup A) :=
  Finset.sup_induction (mapInProof_2 x x') (fun _ a _ b => (h.unfoldMatrixNonpos a b).1) hA

theorem PairingsCancelAt.smul (h : PairingsCancelAt x x' S) (c : ℝ≥0) : PairingsCancelAt (c • x) (c • x') S := by
  rw [PairingsCancelAt, matrixIdentity_2, matrixIdentity_2, ← mul_add, h, mul_zero]

theorem IsOpposite.yIdentity_14 (h : IsOpposite x x') (h' : IsOpposite x y) (hy : PairingsCancelOnSteps x x' y) : y = x' :=
  h.equivEqZero hy h.constSmulConst (Eq.trans h'.symm (Eq.symm h.symm))

theorem IsOpposite.stepIdentity_11 (h : IsOpposite x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := stepBoundInProof_3 x x' a b
  rwa [h, constIdentity_2, constEqBot_3 hab, le_bot_iff] at this

theorem leOrGtConstIdentity (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.firstMoment + x'.firstMoment) : IsOpposite x x' := by
  refine zIdentity_6 (fun a b => ?_) (by rwa [valueEqZero_6])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [constIdentity_2, constEqTop_2 hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem IsOpposite.natAbsInProof (h : IsOpposite x x') (c : ℝ) : IsOpposite (x.shift c) (x'.shift (-c)) :=
  leOrGtConstIdentity (fun a b hab => h.stepIdentity_11 (by linarith))
    (by rw [natAbsEqAdd, natAbsEqAdd]; linarith [h.addEqZero_3])

theorem IsOpposite.distIdentity_11 (hx : IsOpposite x x') (hn : IsOpposite n n') (h : PairingsCancelOnSteps n n' x') (h' : PairingsCancelOnSteps x x' n) :
    dist x' n' = dist x n := by
  rw [hn.sEqStep] at h
  rw [hx.sEqStep, matrixIdentity n, matrixIdentity n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, integrableOnEqIoi, integrableOnEqIoi, (matrixIdentity_21 hx).1, (matrixIdentity_21 hn).1]
  linarith

theorem mulIdentity_66 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : L2Filtration L) : (c • x).truncate (c * A) = c • x.truncate A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [stepIdentity, stepBoundInProof hc, stepBoundInProof hc, stepIdentity]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem distLeMul_82 {R η : ℝ} (hR : 0 ≤ R) (hx : LowStepFtopData x R) (hy : LowStepFtopData y R)
    (h : ∀ a, rankDistance (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (valueNonneg_8 _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointRankMeasure x y) := (integrableGt_2 x y).sub (integrableGtMeasure_2 x y)
  have isIntegralIff : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (jointRankMeasure x y) := (integrableGtMeasure_2 x y).sub (integrableGt_2 x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂jointRankMeasure x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← maxEqRel, measureIdentity_8 x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂jointRankMeasure x y = ∫ a, rankDistance (x.step a) (y.step a) := by
    simp only [relIdentity_2]
    rw [integral_add (integrableGtRel_2 x y) (integrableGtRel_2 y x), ← swap, ← maxEqRel,
      ← integral_add int.pos_part isIntegralIff.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, rankDistance (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => valueNonneg_8 _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), valueEqZero_30]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), valueEqZero_30]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((distLeMeasure hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem distBound_77 {η : ℝ} (h : ∀ a, rankDistance (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.truncate A) + dist y (y.truncate A) + 2 * A * √η := by
  have isOpenMemTarget : dist (x.truncate A) (y.truncate A) ≤ 2 * A * √η :=
    distLeMul_82 A.2 (lowIteEqLeft x A) (lowIteEqLeft y A) fun a => by
      rw [stepIdentity, stepIdentity]
      split_ifs
      exacts [(valueEqZero_30 _).trans_le ((valueNonneg_8 _ _).trans (h a)), h a,
        (valueEqZero_30 _).trans_le ((valueNonneg_8 _ _).trans (h a))]
  linarith [dist_triangle4 x (x.truncate A) (y.truncate A) y, dist_comm y (y.truncate A)]

theorem distIdentity_58 {L' : Type*} [CompleteRankLattice L'] {y : L2Filtration L'} (h : x.rankMeasure = y.rankMeasure) (A : ℝ≥0) :
    dist x (x.truncate A) = dist y (y.truncate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqMax, distEqMax, h]

section Map
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem matrixIdentity_630 {V : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht V) (mapRankPreserving f hvImpl ht y) ≤ conePairing V y) (a : ℝ) :
    conePairing (ofLatticeElement (f (V.step a))) (mapRankPreserving f hvImpl ht y) = conePairing (ofLatticeElement (V.step a)) y := by
  rw [← stepIdentity_2 f hvImpl ht, matrixEqMeasure_2, matrixEqMeasure_2, distEq f hvImpl ht h]

theorem matrixIdentity_311 {V : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht V) (mapRankPreserving f hvImpl ht y) ≤ conePairing V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = conePairing x y := by
  rw [integrableEqStep, integrableEqStep x y, measurableSndEq]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [stepIdentity_2, e]
  · rw [ht, topEqConst, topEqConst, matrixEqMul, matrixEqMul, measurableSndEq]
  · rw [botIdentity_2 f hvImpl, botEqZero, botEqZero, matrixEqZero_2, matrixEqZero_2]
  · exact matrixIdentity_630 f hvImpl ht h b
end Map

end L2Filtration
end ArithmeticProofFramework

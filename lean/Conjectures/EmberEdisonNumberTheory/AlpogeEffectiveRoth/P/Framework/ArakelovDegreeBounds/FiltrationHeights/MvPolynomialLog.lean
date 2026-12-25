module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.GaussianReal
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integrableGtDeg (h : A.IsFiniteStepGenerated y) : Integrable fun a => d.deg (y.step a) :=
  L2Filtration.integrableGtStep_3 h.1 d.deg d.degEqZero d.degEqZero_2
theorem valueNonneg_4 (h : A.IsFiniteStepGenerated y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem depEqOne : d.D 0 = 0 := by
  simp only [D, L2Filtration.stepEqBot, apply_ite d.deg, d.degEqZero_2, d.degEqZero, ite_self, integral_zero, neg_zero]
theorem degIdentity {S : A.M.Sub Unit} : d.D (L2Filtration.ofLatticeElement S) = -d.deg S := by
  have e : (fun a => d.deg ((L2Filtration.ofLatticeElement S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · have ha : a ∉ Set.Ioc (0 : ℝ) 1 := fun h => (Set.mem_Ioc.mp h).1.not_ge h₀
      rw [L2Filtration.stepEqTop S h₀, d.degEqZero_2, Set.indicator_of_notMem ha]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2Filtration.stepEqS S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · have ha : a ∉ Set.Ioc (0 : ℝ) 1 := fun h => (Set.mem_Ioc.mp h).2.not_gt h₁
      rw [L2Filtration.stepEqBot_3 S h₁, d.degEqZero, Set.indicator_of_notMem ha]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem actNatAbsEq (g : renamingGroup MixedAlphabetIndex) (h : A.IsFiniteStepGenerated y) : d.D (A.toGaussianGeometry.actFiltration g y) = d.D y := by
  simp only [D, GaussianGeometry.stepEqAct, d.act g _ (h.2 _)]
theorem natAbsEqMul_2 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).shift c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).shift c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.zero_smul', d.depEqOne, NNReal.coe_zero, zero_mul]
  · simp only [D, L2Filtration.stepBoundInProof hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem mulIdentity_24 (h : A.IsFiniteStepGenerated y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.discretize δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using L2Filtration.inlBoundLeStep h.1 hδ (fun S => -d.deg S) (by rw [d.degEqZero, neg_zero])
    (by rw [d.degEqZero_2, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem negLeNegIntegralMonoLe (h : A.IsFiniteStepGenerated y) (a : ℝ≥0) : d.D (y.truncate a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.integrableGtDeg h) (d.integrableGtDeg (h.inlConditionLeDist a)) fun b => ?_)
  simp only [L2Filtration.stepIdentity]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degEqZero_2.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.degEqZero.symm
theorem atTopInProof_17 : ∀ᶠ C in atTop, d.InlBoundCondition C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gaussianRealInProof) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.IsFiniteStepGenerated (((A.F x).discretize δ θ hδ).truncate a) := by
    refine ⟨L2Filtration.rangeInlBound _ θ hδ a, fun b => ?_⟩
    rw [L2Filtration.stepIdentity]
    split_ifs
    exacts [subInProof_24, submoduleSystemGen ⟨x, _, hx, rfl⟩, subInProof_21]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.normNonneg hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate a).step b) ≤
      (3 + 4 * √gaussianRealInProof) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [L2Filtration.stepIdentity]
    split_ifs
    · rw [d.degEqZero_2, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toGaussianGeometry.stepEqNorm hx]
      refine binEntropyLeGaussianReal x.normNonneg hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.degEqZero, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrableGtDeg fin).neg ((integrableGtPow hs).const_mul _) bound
  rw [integral_const_mul, integralEqMul hs] at le
  rw [D, ← integral_neg, (A.toGaussianGeometry.normIdentity hx).2]
  exact le.trans (by nlinarith)
theorem measureInProof_4 : ∀ᶠ C in atTop, d.LogPrimesLogCondition C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR xEqZero subringInProof_8 hy hz
  have h := d.stepBoundInProof_10 hδ hR xEqZero subringInProof_8 hy hz d.deg d.degEqZero d.degEqZero_2 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degBoundInProof hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [primesLog, D]
  linarith

include d in
theorem scalarColumnImageBound_3 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).integralIdentity n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.scalarColumnImage ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.stepBoundInProof_10 hδ (le_max_right R δ) xEqZero subringInProof_8 (hy.lowNegLeNeg (le_max_left R δ))
    (hz.lowNegLeNeg (le_max_left R δ)) (fun S => A.grpOverPrimes ℓ S n) (subEqZero_5 ℓ n) (subEqZero_4 ℓ hn)
    (fun hMap_8 => if hMap_8 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun hMap_8 => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [stepIdentity_5 ℓ xEqZero.1 hn, stepIdentity_5 ℓ subringInProof_8.1 hn, stepIdentity_5 ℓ (xEqZero.box subringInProof_8).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [addBound_86 ℓ d hS hS' n]
include d in
theorem distLeScalarColumnImage (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) (P : Nat.Primes) :
    dist (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ^ 2 ≤ 8 * R * A.scalarColumnImage P y z ∧
      conePairing (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ conePairing y z + 4 * R * A.scalarColumnImage P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg FiniteMassSubmoduleSystem.rank (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [FiniteMassSubmoduleSystem.rank_bot, ← FiniteMassSubmoduleSystem.mass, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := L2Filtration.distLeMeasure (resInProof_11 P (hy.box hδ hz)).existsComputableEffectiveCase
    ((resInProof_11 P hy).box hδ (resInProof_11 P hz)).existsComputableEffectiveCase
  have h₃ := mul_le_mul_of_nonneg_left (d.measureLeScalarColumnImage hδ xEqZero subringInProof_8 hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [resIdentity_3, powEqMatrix, powEqMatrix, resIdentity_3, resIdentity_3] at h₂
  constructor <;> linarith

variable (ν : CharZeroInjectiveCondition A) {S : A.M.Sub ι}
include d in
theorem valueNonneg_180 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.IsStepGenerated S) (n : A.X ℓ) :
    0 ≤ A.evalDistinctSupp ℓ t S n := by
  have pure := (A.isPure_and_localRank_eq_rank ℓ (restrictedKernel t S)).1
  rw [submoduleSystemIdentity_4] at pure
  have h := ClosedSubmoduleSystem.submoduleSystemBound_2 t (A.isPure_and_localRank_eq_rank ℓ S).1 pure (A.isPure_and_localRank_eq_rank ℓ (ArithmeticGaussianGeometry.rationalImage t S)).1 (A.map_realize_le ℓ t S)
    (matrixDistinct ℓ (d.summable t S hS)) n.pt.2
  simp only [evalDistinctSupp, localImageDefect, grpOverPrimes, submoduleSystemIdentity_4]
  linarith
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.valueEqZero_742 [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.evalDistinctSupp ℓ t S n = 0 := by
  rw [evalDistinctSupp, toRealIdentity, localImageDefectENNReal_eq_zero_of_leftInverse ℓ h, botIdentity_19 h, subEqZero_5, evalDistinctIdentity_6 ℓ h]
  simp
theorem integralIdentityEqEvalDistinct (t : Matrix κ ι ℤ) (hS : A.IsStepGenerated S) :
    d.integralMapDegreeDefect S t = d.degSupp ν S - d.degSupp ν (restrictedKernel t S) - d.degSupp ν (ArithmeticGaussianGeometry.rationalImage t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.evalDistinctSupp ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.localImageDefect ℓ.1 t S) := by
  rw [integralMapDegreeDefect, ArithmeticGaussianGeometry.globalImageDefect, ← (summableGtLog (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [degSupp, evalDistinctSupp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem evalDistinctLeIntegralIdentity (t : Matrix κ ι ℤ) (hS : A.IsStepGenerated S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.degSupp ν S - d.degSupp ν (restrictedKernel t S) - d.degSupp ν (ArithmeticGaussianGeometry.rationalImage t S) + ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ t S ≤
      d.integralMapDegreeDefect S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.localImageDefect ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.localImageDefect ℓ t S ≤ A.globalImageDefect t S := by
    rw [← Finset.sum_union hs]
    exact (summableGtLog (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have mapDomainEqDegree : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.evalDistinctSupp ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.valueNonneg_180 ℓ t hS _)
  simp only [evalDistinctSupp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at mapDomainEqDegree
  simp only [integralMapDegreeDefect, degSupp]
  linarith
theorem trivEqDeg (S : A.M.Sub ι) : d.degSupp (CharZeroInjectiveCondition.triv A) S = d.deg S := by simp [degSupp, CharZeroInjectiveCondition.triv]
theorem trivIdentity (y : A.M.F) : d.suppLog (CharZeroInjectiveCondition.triv A) y = d.D y := by simp [suppLog, CharZeroInjectiveCondition.triv]
theorem subEqZero_9 : d.degSupp ν (⊥ : A.M.Sub ι) = 0 := by simp [degSupp, d.degEqZero, subEqZero_5]
theorem subEqZero_11 : d.degSupp ν (⊤ : A.M.Sub ι) = 0 := by simp [degSupp, d.degEqZero_2, subEqZero_4 _ (ν.integralIdentity _)]
theorem integralIdentityEqDeg [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.IsStepGenerated S) :
    d.integralMapDegreeDefect S t = d.degSupp ν S - d.degSupp ν (ArithmeticGaussianGeometry.rationalImage t S) := by
  rw [d.integralIdentityEqEvalDistinct ν t hS, botIdentity_19 h, d.subEqZero_9]
  simp [valueEqZero_742 _ h, toRealIdentity, localImageDefectENNReal_eq_zero_of_leftInverse _ h]
theorem addIdentity_140 {S' : A.M.Sub κ} (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.degSupp ν (directSumSubspace S S') = d.degSupp ν S + d.degSupp ν S' := by
  simp only [degSupp, d.directSum S S' hS hS', addIdentity_266, mul_add, Finset.sum_add_distrib]
  ring
theorem supportMonomialEqSum_2 {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) :
    d.degSupp ν (BinaryForms.piSubspace U) = ∑ j, d.degSupp ν (U j) := by
  simp only [degSupp, d.degIdentity_3 h, sumIdentity_69, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem stepIdentity_41 (h : A.IsFiniteStepGenerated y) : d.suppLog ν y = -∫ a, d.degSupp ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.grpOverPrimes ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (L2Filtration.integrableGtStep_3 h.1 (fun S => A.grpOverPrimes ℓ S (ν.n ℓ)) (subEqZero_5 ℓ _) (subEqZero_4 ℓ (ν.integralIdentity ℓ))).const_mul _
  simp only [suppLog, D, degSupp, stepIdentity_5 _ h.1 (ν.integralIdentity _)]
  rw [integral_add (d.integrableGtDeg h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem iocIdentity_2 (h : A.IsFiniteStepGenerated y) {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) :
    d.suppLog ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.degSupp ν (y.step i) := by
  rw [d.stepIdentity_41 ν h, (supportMonomialIff.2 hy).stepEqIoc one_pos (d.degSupp ν) (d.subEqZero_9 ν)
    (d.subEqZero_11 ν) (mul_one _).ge]
  simp
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.iocIdentity_3 (ℓ : Nat.Primes) {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).integralIdentity n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.grpOverPrimes ℓ (y.step i) n := by
  have hy' := supportMonomialIff.2 hy
  rw [stepIdentity_5 ℓ (hy'.finiteDimensionalFieldRange one_pos) hn,
    hy'.stepEqIoc one_pos (fun S => A.grpOverPrimes ℓ S n) (subEqZero_5 ℓ n) (subEqZero_4 ℓ hn) (mul_one _).ge]
  simp
theorem logBound_30 {C : ℝ} (hC : d.LogPrimesLogCondition C) (hδ : 0 < δ) (hR : δ ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z)
    (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) :
    d.suppLog ν (y ⊞₂ z) ≤ d.suppLog ν y + d.suppLog ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR xEqZero subringInProof_8 hy hz
  have part := (d.summableGtLog_2 hδ xEqZero subringInProof_8 hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (scalarColumnImageNonneg ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.scalarColumnImageBound_3 hδ xEqZero subringInProof_8 hy hz ℓ (ν.n ℓ) (ν.integralIdentity ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [primesLog] at box
  simp only [suppLog]
  linarith
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.mvPolynomialEqSum_2 {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.mvPolynomialInProof_4 u y z = ∑ ℓ ∈ s, A.logPadicValInt ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.logPadicValInt ℓ u y z = 0
  rw [logPadicValInt, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).integralIdentityIdentity z z).2.2.2.1, GeometryPlace.valueEqZero_16, mul_zero]
theorem _root_.ArithmeticProofFramework.ArithmeticGaussianGeometry.mvPolynomialLog {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.mvPolynomialInProof_4 u y z| ≤ Real.log |(u : ℝ)| * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.logPadicValInt ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := fun ℓ => by
    obtain ⟨-, -, mvPolynomialEqLam, base, -⟩ := (A.pl ℓ).integralIdentityIdentity z z
    have h := (A.pl ℓ).distBound_13 y ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, mvPolynomialEqLam (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [logPadicValInt, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [mvPolynomialEqSum_2 hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (valueNonneg _) (valueNonneg _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (hasSum_log_mul_padicValInt u)

end ArakelovDegree
end ArithmeticProofFramework

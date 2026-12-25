module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Shift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.PadicValIntPureTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem ClosedImpl BinaryForms ArithmeticGaussianGeometry RadialMetricAction

section PlaceImpl
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {z : L2Filtration 𝔏}

theorem stepBoundInProof_42 (z : L2Filtration 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [RadialMetricAction.zero_smul', NNReal.coe_zero, zero_mul, L2Filtration.stepEqBot, ite_eq_left le_rfl]
    exact le_top
  · rw [L2Filtration.stepBoundInProof hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem grpOverLeMul (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.scale (i * q) (v.realize (z.step (R - i))) ≤ v.T.scale (R * q) (v.realizeFiltration (q • z)).pt.1 := by
  have mem : ∀ S, v.realize S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.isLUB_realizeFiltration _ (L2Filtration.rangeStep_3 hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, singleEqMul _ _ (mem _),
    monotoneInProof _ (v.T.scale_mem_C _ _ (mem _)) (v.T.L_le_C _ (v.realizeFiltration (q • z)).pt.2)]
  exact ((monotoneInProof _ (mem _) (mem _)).2 (v.realize.mono (stepBoundInProof_42 z q _))).trans h

theorem relBound_21 {S : v.T.Sub Unit} (hS : v.T.IsPure S) (z : L2Filtration 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.firstMoment) * q * v.T.localRank S - (v.T.rel S (v.T.scale (R * q) (v.realizeFiltration (q • z)).pt.1)).toReal ≤
      v.T.limUnderAtTop_2 S (v.isUnitIffEval (q • z)).pt.1 := by
  have hL := (v.realizeFiltration (q • z)).pt.2
  have hRingHomIdentity_2 := hSTendstoMem (R * q) hL
  have h := comapDistinctBound hS hRingHomIdentity_2 (φ := 0) (X := S ⊓ v.T.scale (R * q) (v.realizeFiltration (q • z)).pt.1)
    (inf_le_right.trans_eq (ClosedSubmoduleSystem.nIdentity _).symm) (by rw [neg_zero, sIdentity hS.1]; exact inf_le_left)
    (by rw [v.T.rel_inf]; exact ZeroNeTopSupMemTheory.relDistinct hS.1 hRingHomIdentity_2)
  rw [ZeroNeTopSupMemTheory.comapDistinctEqRel_2 inf_le_left, v.T.rel_inf] at h
  rw [v.negNegPreStepEq, L2Filtration.mulIdentity_2, show q * z.firstMoment = -((R - z.firstMoment) * q) + R * q by ring, singleEqMul _ _ (v.T.L_le_C _ hL),
    addIdentity_30 hS hRingHomIdentity_2]
  linarith
end PlaceImpl

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem truncBound_2 (e n : ℕ) : rationalImage (trunc ℤ n e) (E.sections e) ≤ (E.saturatedHull e).supportMemIdeal 1 n := by
  refine le_iSup_of_le e ?_
  rw [matrixEqOne_3, comapIffValuation_4, rationalImage, truncIdentity_2]
  exact monoIdentity _ (E.leRflMonotoneLe le_rfl)

theorem matrixZModIdentity_5 (h : E.subalgebraMvPolynomial (u, 1)) (e : ℕ) : FiniteMassSubmoduleSystem.rank (rationalImage (ev u e) (E.sections e)) = E.matrixZMod e := by
  rw [rationalImage, matrixIdentity_116]
  exact E.matrixZModIdentity_5 h e

include d in
theorem padicValIntLeEvalDistinct (h₀ : E.subalgebraMvPolynomial (0, 1)) (hu : u ≠ 0) (hoff : E.subalgebraMvPolynomial (u, 1)) (fin : A.IsFiniteStepGenerated z) (hz : IsIntegerStepWithin z R)
    (e : ℕ) : padicValInt ℓ u * ((E.saturatedHull e).matrixLimUnder 1 z R - z.firstMoment * E.matrixZMod e) -
      2 * R * A.localImageDefect ℓ (ev 0 e) (E.sections e) ≤
      A.grpOverPrimes ℓ (rationalImage (ev u e) (E.sections e)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := relGrpOver_7 ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.scale (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).realizeFiltration ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.realize_eq_pl]; exact grpOverLeMul (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.sections e) (by rw [matrixZModIdentity_5 E hoff, matrixZModIdentity_5 E (by exact_mod_cast h₀)]) (truncBound_2 E e _)
    (by rw [rationalImage, shiftIdentity_3]; exact (E.saturatedHull e).chartMatrixLe det _ _)
  have hMatrixDistinctIdentity := matrixDistinct ℓ (d.summable (ev 0 e) _ (finInProof E.toData E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * FiniteMassSubmoduleSystem.rank S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  have gramInProof_3 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) hMatrixDistinctIdentity,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * FiniteMassSubmoduleSystem.rank ((E.saturatedHull e).supportMemIdeal 1 (2 * R)))⟩
  have keyImpl := ENNReal.toReal_mono gramInProof_3 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top gramInProof_3 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 gramInProof_3).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← toRealIdentity, SaturatedFamily.mulIdentity_17 _ det,
    E.isSaturatedEqMatrixZMod] at keyImpl
  have low := relBound_21 (A.pl ℓ) (A.isPure_and_localRank_eq_rank ℓ (rationalImage (ev u e) (E.sections e))).1 z (padicValInt ℓ u) R
  rw [(A.isPure_and_localRank_eq_rank ℓ _).2, matrixZModIdentity_5 E hoff] at low
  rw [SaturatedFamily.matrixLimUnder, mulEqPrime, E.isSaturatedEqMatrixZMod, grpOverPrimes]
  push_cast at keyImpl low
  linarith

theorem iocEqRange_3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionCoeffCountAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR - i).toNat) (fun e => E.sumR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionCoeffCountAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem rangeEqSum_2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matrixZMod (e + 1) = E.sumR + ∑ v, (E.z v).firstMoment := by
  have largeImpl := E.addEqSum_2 0
  have zero : FiniteMassSubmoduleSystem.rank (E.sections 0) = 0 := by rw [sIdentity_2 (E.sections 0) ⊥, FiniteMassSubmoduleSystem.rank_bot]
  rw [zero_add (2 * E.sumR)] at largeImpl
  refine (Finset.sum_range_sub (fun e => FiniteMassSubmoduleSystem.rank (E.sections e)) _).trans ?_
  rw [zero, largeImpl, A.mass, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]

theorem valueEqZero_243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matrixLimUnder 1 z R = 0 := by
  have e : E.saturatedHull 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext (funext fun e' => (E.botIdentity_3 e').trans (SaturatedFamily.constEqBot_2 e').symm)
  rw [e, SaturatedFamily.matrixLimUnder, SaturatedFamily.constIdentity _ (by simp), SaturatedFamily.constIdentity_3, subEqBot_6, bot_inf_eq, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot,
    mul_zero, sub_zero]

theorem topConstEq (hz : IsIntegerStepWithin z R) {e : ℕ} (he : 2 * E.sumR < e) : (E.saturatedHull e).matrixLimUnder 1 z R = z.firstMoment := by
  have top : E.saturatedHull e = SaturatedFamily.const ⊤ := SaturatedFamily.ext (funext fun e' => (E.topIdentity_5 he e').trans (SaturatedFamily.constEqTop e').symm)
  rw [top, SaturatedFamily.matrixLimUnder, SaturatedFamily.constIdentity _ (by simp), SaturatedFamily.constIdentity_3, subEqTop, top_inf_eq, mulEqPrime, sumIdentity_7,
    Fin.sum_univ_eq_sum_range fun i => FiniteMassSubmoduleSystem.rank (z.step (R - i)), ← hz.addEqRange, FiniteMassSubmoduleSystem.mass, add_sub_cancel_right]

theorem massEqRange (hz : IsIntegerStepWithin z R) : (E.h A.mass).matrixLimUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matrixLimUnder 1 z R - E.sumR * z.firstMoment := by
  have ae : (fun a : ℝ => (E.saturatedHull (E.sectionCoeffCountAt a)).matrixLimUnder 1 z R - if a < 0 then z.firstMoment else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionCoeffCountAt a)).matrixLimUnder 1 z R - if a ≤ 0 then z.firstMoment else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (if (i : ℝ) ≤ 0 then z.firstMoment else 0) = E.sumR * z.firstMoment := by
    have : (Finset.Ioc (-(E.sumR : ℤ)) E.sumR).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integralEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange_3 E fun e => (E.saturatedHull e).matrixLimUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionCoeffCountAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq E hz (by rw [Data.sectionCoeffCountAt]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionCoeffCountAt a = 0 by rw [Data.sectionCoeffCountAt]; omega, valueEqZero_243,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem padicValIntBound_2 (h₀ : E.subalgebraMvPolynomial (0, 1)) (hu : u ≠ 0) (hoff : E.subalgebraMvPolynomial (u, 1)) (fin : A.IsFiniteStepGenerated z) (hz : IsIntegerStepWithin z R) :
    padicValInt ℓ u * ((E.h A.mass).matrixLimUnder 1 z R - z.firstMoment * ∑ v, (E.z v).firstMoment) -
      2 * R * ∑ e ∈ Finset.range (2 * E.sumR), A.localImageDefect ℓ (ev 0 (e + 1)) (E.sections (e + 1)) ≤
      (A.pl ℓ).b (E.ringHomBound (u, 1)) ((A.pl ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have lab := E.onePointInfty hoff.1
  rw [E.stepIdentityUnusedVariablesEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.sumR)) =>
    padicValIntLeEvalDistinct d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [iocIdentity_3 ℓ lab _ ((A.pl ℓ).integralIdentityIdentity _ 0).2.1]
  simp only [E.stepEqComapDistinct hoff, ← matrixIdentity_116]
  rw [iocEqRange_3 E fun e => A.grpOverPrimes ℓ (rationalImage (ev u e) (E.sections e)) _, massEqRange E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, rangeEqSum_2]
  ring

end ArithmeticProofFramework.PadicValIntPureTheory

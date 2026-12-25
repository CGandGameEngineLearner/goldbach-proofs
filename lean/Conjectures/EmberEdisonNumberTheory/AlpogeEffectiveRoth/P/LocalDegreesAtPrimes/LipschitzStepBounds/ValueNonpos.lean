module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.FinBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.RelLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DataAt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem relLeDist_4 {y y' : L2Filtration 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.realize (y.step a)) (v.T.subInProof (g * q) (v.realize (y'.step (a - g))))).toReal ≤
      dist (v.realizeFiltration (q • y)) (v.realizeFiltration (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := InfSupAssocOfLeSupMemTheory.relLeDist_4 v (L2Filtration.rangeStep_3 hy q) (L2Filtration.rangeStep_3 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [L2Filtration.stepBoundInProof hq, L2Filtration.stepBoundInProof hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end ArithmeticProofFramework.GeometryPlace

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}

private theorem logBound_173 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : valueEqZero_7 m, OfDistEqIsIsometricSMulTheory.submoduleInProof_112 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : valueEqZero_7 m, OfDistEqIsIsometricSMulTheory.submoduleInProof_112 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : valueEqZero_7 m, OfDistEqIsIsometricSMulTheory.submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (OfDistEqIsIsometricSMulTheory.submodulePos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (OfDistEqIsIsometricSMulTheory.submodulePos_2 ℓ) (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(OfDistEqIsIsometricSMulTheory.factorizationStrictBound ℓ).ne']
  rw [OfDistEqIsIsometricSMulTheory.submoduleEqOne hm, one_mul, Finset.sum_coe_sort (valueEqZero_7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.submoduleInProof_112 m ℓ * d ℓ,
    Finset.sum_coe_sort (valueEqZero_7 m) fun ℓ => OfDistEqIsIsometricSMulTheory.submoduleInProof_112 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [OfDistEqIsIsometricSMulTheory.submoduleInProof_112, div_mul_eq_mul_div]
  · rw [OfDistEqIsIsometricSMulTheory.submoduleInProof_112]
    ring

private theorem logRelLeLog (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logRel m φ (w.shiftByNegFirstMoment.step a) (w'.shiftByNegFirstMoment.step (a - φ)) ≤ ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ *
      dist ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (OfDistEqIsIsometricSMulTheory.factorizationStrictBound ⟨ℓ, hℓ⟩).ne'
  rw [GeometryPlace.isUnitIffEval, GeometryPlace.isUnitIffEval, L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, S.A.realize_eq_pl, S.A.realize_eq_pl]
  exact (S.A.pl ℓ).relLeDist_4 (L2Filtration.rangeNatAbs hw _) (L2Filtration.rangeNatAbs hw' _) hq a hφ

private theorem InlCondition.stepNonpos {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valuationLePow_3.ν (.fin u) x = S.valuationLePow_3.ν (.fin u) x') (h : S.InlCondition y x.1) (h' : S.InlCondition y' x'.1) (b : ℝ) :
    S.lengthInProof u g (fun i => (y i).shiftByNegFirstMoment.step (b * S.lam i)) (fun i => (y' i).shiftByNegFirstMoment.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨valuationLePow, pt⟩ := (S.finInProof_3 hu).inlCondition_2 x y h
  obtain ⟨sumGtNorm, pt'⟩ := (S.finInProof_3 hu).inlCondition_2 x' y' h'
  have small := (S.finInProof_3 hu).distEqPow _ _ valuationLePow sumGtNorm
  rw [← pt, ← pt', show (S.surjectiveIffValuation (.fin u)).ν x = (S.surjectiveIffValuation (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.filterGtLog.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendstoGtLam_21 hu hg _ _) lim ?_
  filter_upwards [hu.1, TransIsBigOCeilLtAddOneTheory.lamBound_3 S, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hm hl hJImpl
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (logRelLeLog (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (logBound_173 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [logFactorization, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem InlCondition.tendstoGtLam_6 (h : S.InlCondition y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).firstMoment) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((TransIsBigOCeilLtAddOneTheory.lamBound_3 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem valueNonpos_5 {u : ℕ → ℕ} (hu : (valuationSubringInProof.fin u).SubringLamCondition R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valuationLePow_3.ν (.fin u) x = S.valuationLePow_3.ν (.fin u) x') (h : S.idealInclusion T ≤ (S.supIdentity x).step β)
    (h' : (S.supIdentity x').step (β - g) ≤ S.idealInclusion T') : S.lengthInProof u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.lengthInProof u g T T' ≤
      (valuationSubringInProof.fin u).depth R * g * (val ((S.supIdentity x').step b) - val ((S.supIdentity x').step (β - g))) := fun b hb => by
    have rep := S.inlConditionRep x
    have coeffEqAeval := S.inlConditionRep x'
    have mid := rep.stepNonpos hu hg e coeffEqAeval (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.subalgebraInProof_3 := fun i => (S.rep x i).shiftByNegFirstMoment.step ((b + g) * S.lam i)
    set U' : S.subalgebraInProof_3 := fun i => (S.rep x' i).shiftByNegFirstMoment.step (b * S.lam i)
    have low : S.idealInclusion T ≤ S.idealInclusion U := h.trans (rep.supIdentityLeIdealInclusion (rep.tendstoGtLam_6 (b + g)) (by linarith))
    have high : S.idealInclusion U' ≤ (S.supIdentity x').step b := coeffEqAeval.idealInclusionLeCls (coeffEqAeval.tendstoGtLam_6 b) le_rfl
    have first := finBound hu hg T U
    rw [relEqZero low, mul_zero] at first
    have tail : rel (S.idealInclusion U') (S.idealInclusion T') ≤ val ((S.supIdentity x').step b) - val ((S.supIdentity x').step (β - g)) := by
      refine ((relBound_3 high _).trans (relBound _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.supIdentity x').anti hb.le)]
    have last := (finBound hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.filterGtLog.2 hg))
    linarith [tBound_2 hu hg T U T', tBound_2 hu hg U U' T']
  have lim := ((L2Filtration.tendstoGtStep (S.supIdentity x') (β - g)).sub_const (val ((S.supIdentity x').step (β - g)))).const_mul
    ((valuationSubringInProof.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end IndepCondition
end ArithmeticProofFramework.Ultralimits

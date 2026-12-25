module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ValuationLePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ItemPrime
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.UpdateCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Factorization

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {f : ℕ → ℝ}

theorem powBoundInProof_252 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop C, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem sqrtBound_4 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have factorialBound := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R))).eventually_ge_atTop C
  filter_upwards [hC, factorialBound, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem lamLePow_3 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.lamLeExp, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hJImpl
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hJImpl (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem logEqFilter {y} (h : S.IntegralIdentityLogCondition y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [lamLePow_3 S, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hJImpl
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendstoGtLam_19 (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_2 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendstoGtLam_9 (hP : (valuationSubringInProof.fin P).SubringLamCondition R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlCondition y x.1) {n}
    (hn : S.IntegralIdentityFilterCondition P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.surjectiveIffValuation (.fin P)).limUnderAtTop x (S.mvPolynomialEqAeval P n))) := by
  refine ((S.finInProof_3 hP).hTendstoGt x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, IndepCondition.primeFactorsMemSingletonEq, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem tendstoGtLam_22 (hP : (valuationSubringInProof.fin P).SubringLamCondition R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.InlCondition y x.1)
    (hy' : S.InlCondition y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).isUnitIffEval (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.surjectiveIffValuation (.fin P)).limUnderAtTop x ((S.surjectiveIffValuation (.fin P)).ν z))) := by
  obtain ⟨valuationLePow, e⟩ := (S.finInProof_3 hP).inlCondition_2 z y' hy'
  rw [e]
  refine (tendstoGtLam_9 hP hℓ hy valuationLePow).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem filterConditionGtFin_3 (x z : S.X) : R.FilterCondition fun P => S.valuationLePow_3.HZCondition (.fin P) x z := by
  have hy := S.inlConditionRep x
  have hy' := S.inlConditionRep z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', isIntegralIff, hLamBound_4⟩ := hy'.1.range
  have both : ∀ i, BinaryForms.IsIntegerStepWithin (S.rep x i) (ρ i + ρ' i + 1) ∧ BinaryForms.IsIntegerStepWithin (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (isIntegralIff i).mono (by omega)⟩
  have small := IndepCondition.scalarColumnImageLeDist (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [sqrtBound_4 ((hρ.add hLamBound_4).add (TransIsBigOCeilLtAddOneTheory.filterIdentity_5 R 1)), powBoundInProof_252 (logEqFilter hy.1),
      powBoundInProof_252 (logEqFilter hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((UltrafilterFilterAtTopUniformOnData.primesIdentity small).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.finInProof_3 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendstoGtLam_9 hP eq hy hn).add (tendstoGtLam_9 hP eq hy' hn)).sub (tendstoGtLam_19 S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendstoGtLam_9 (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, TransIsBigOCeilLtAddOneTheory.oneBound_6 R] with i hi hJImpl
  have col := S.d.scalarColumnImageBound_3 one_pos (hy.1.fin i) (hy'.1.fin i) (supportMonomialIff.2 (both i).1)
    (supportMonomialIff.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hJImpl) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem filterConditionGtFin_2 {σ : Type} [Fintype σ] {Z : σ → submoduleProjectiveVarieties} (hZImpl : ConeActMulActionDepthData.FamImpl R Z) :
    R.FilterCondition fun P => S.valuationLePow_3.ScalarColumnImageDepCondition (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have rangeBiUnion := UltrafilterFilterAtTopUniformOnData.FilterCondition.tailGt count fun a _ => UltrafilterFilterAtTopUniformOnData.FilterCondition.tailGt count fun b _ =>
    filterConditionGtFin_3 (S.K Z a) (S.K Z b)
  exact (rangeBiUnion.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨h, hP⟩ =>
    S.valuationLePow_3.rangeInProof_36 hP hZImpl (S.valuationLePow_3.continuousContinuousId hP hZImpl dense h)

end DivAtTopTendstoConstNhdsTheory
end ArithmeticProofFramework.Ultralimits

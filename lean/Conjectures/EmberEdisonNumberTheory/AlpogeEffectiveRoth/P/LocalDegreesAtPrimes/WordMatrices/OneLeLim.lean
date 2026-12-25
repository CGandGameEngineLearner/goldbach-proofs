module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.LimAddPowLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData}

theorem expLog_9 {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def matrixInProof_626 (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem matrixExp_2 {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    StepLogCondition_2 (matrixInProof_626 x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [matrixInProof_626, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, expLog_9 (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem nullConditionMatrix_4 {z : A.M.F} {r : ℕ} (hz : BinaryForms.IsIntegerStepWithin z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    NullCondition (matrixInProof_626 x r a N) S (N • 1) (subInProof_37 z r) (matrixInProof_110 x r) := fun w hw => by
  have col : ∀ i, arithmeticAction A.M.W (matrixInProof_626 x r a N) w i = matrixInProof_626 x r a N i () • w () := fun i => by simp [arithmeticActionEqSum]
  constructor
  · refine AnalyticOnNhdBallMapsToKroneckerData.iffEquivIdentity.2 fun i => ?_
    rw [col, matrixInProof_626, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [actIdentity, arithmeticActionEqEval, arithmeticActionEqSum, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, matrixInProof_626,
        Matrix.of_apply, ite_eq_left hj, matrixInProof_110, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, matrixInProof_626, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [AnalyticOnNhdBallMapsToKroneckerData.subIff_3.1 ((hz.existsComputableEffectiveCase.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem filterConditionGtAdd (hl : σ.FilterCondition_3 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.FilterCondition_3 fun J => 2 * r J + 1 :=
  (((hl.algebraMapInProof_6 c).mono hr).algebraMapInProof_6 2).add σ.filterConditionGtOne

theorem existsFilterExp_2 (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (matrixInProof_110 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.atTopInProof] with J hJImpl hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [matrixInProof_110, expLog_9 (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at hJImpl
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJImpl c.cast_nonneg

structure LamFilterConditionFinOneLeData (σ : UltrafilterFilterAtTopExpNonnegData) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  crossProductInProof : σ.FilterCondition_3 lam
  fin : ∀ J, A.IsFiniteStepGenerated (z J)
  int : ∀ J, BinaryForms.IsIntegerStepWithin (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace LamFilterConditionFinOneLeData
variable (h : LamFilterConditionFinOneLeData σ lam c z r x ξ)
def subInProof_69 : SubMatrixWordWordData A σ :=
  ⟨fun J => 2 * r J + 1, fun J => subInProof_37 (z J) (r J), fun J => matrixInProof_110 (x J) (r J),
    fun J => rootSub (h.fin J) _, filterConditionGtAdd h.crossProductInProof h.range, existsFilterExp_2 h.range h.one_le h.lim⟩

theorem mulBoundInProof_81 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.IsStepGenerated (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvPolynomialPolynomial_2 (ξ * b) (intermediateFieldGt S hS) ≤ h.subInProof_69 := by
  refine belowIff_8.2 ⟨fun J => matrixInProof_626 (x J) (r J) (b * lam J) (expInProof_19 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => nullConditionMatrix_4 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendstoGtLog_10 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.atTopInProof] with J hJImpl hu k i
  refine (matrixExp_2 (h.one_le J) _ _ (valuePos_42 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at hJImpl

theorem mulBoundInProof_185 : mvPolynomialPolynomial_2 (ξ * -c) o ≤ h.subInProof_69 :=
  h.mulBoundInProof_81 (-c) _ fun J => ((h.int J).existsComputableEffectiveCase.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem mulNegMulBound : h.subInProof_69.WordCondition := ⟨ξ * c, by simpa only [mul_neg] using h.mulBoundInProof_185⟩

theorem integralIdentityLeEvalDistinct {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).firstMoment * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toLatticeSystem.logIndex (R.U h.subInProof_69) ≤ μ := by
  obtain ⟨C, hC, sectionsInProof_2⟩ := d.oneLeLog_4
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.crossProductInProof.algebraMapInProof_6 c).mono h.range).tendstoGt_6 (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * lamBinEntropy (r J)) by rw [lamBinEntropy]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (valueNonneg_22 _)))
  refine le_of_tendsto_of_tendsto (h.mulNegMulBound.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.atTopInProof] with J hu
  rw [← add_div]
  gcongr
  exact sectionsInProof_2 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end LamFilterConditionFinOneLeData

end SubMatrixWordWordData
end ArithmeticProofFramework

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.GoodLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
section Exact
variable {L : Type*} [CompleteRankLattice L]
private theorem powLeExp_6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.Arithmetic.ScaleRegime.distBound_23 (c : ℕ)
    (hAddLeArithmetic : 4 * c + 1 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a : ℝ≥0), IntegrableDoubleFactorialCondition x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) * radius x ≤ a → dist x (x.truncate a) ≤ s.tiImpl c := by
  filter_upwards [Arithmetic.ScaleRegime.logLeArithmetic,
    Arithmetic.ScaleRegime.lamBound_2,
    Arithmetic.ScaleRegime.lamBound 1 (4 * c) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.antitoneStrictBound] with s hLogIdentity_9 ⟨ht, hl, hJImpl⟩ hJcImpl ⟨_, _, tiImpl, _⟩ L _ x a hx ha hσ
  clear hAddLeArithmetic
  have hAlgebraMapNeZero : 0 < s.lam := by linarith
  have hJ0Impl : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(Arithmetic.ScaleRegime.sumIffAeval s) := by positivity
    have zero : x = 0 := iffDistEqZeroDistIdentity.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (valueNonneg x))
    have range : StepCondition x (0 : ℝ≥0) := zero ▸ ⟨L2Filtration.constEqTop_2 (by simp), fun _ => L2Filtration.constEqBot_3⟩
    rw [range.lamIdentity_2, dist_self]
    exact (tiImpl c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiImpl c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈(Arithmetic.ScaleRegime.sumIffAeval s)⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈(Arithmetic.ScaleRegime.sumIffAeval s)⌉₊ :=
        hx.distIdentity_15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(Arithmetic.ScaleRegime.sumIffAeval s)) := by
        gcongr
        exact powLeExp_6 ht pos (valueNonneg x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ hJ0Impl ((Real.log_le_iff_le_exp hJ0Impl).1 hLogIdentity_9)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcImpl
    _ = s.tiImpl c ^ 2 := by rw [Sc.tiImpl, inv_pow]; field
end Exact
end ArithmeticProofFramework.ResidueGeometry

import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Peres.Dyadic

/- Only the finiteness of a single moment is needed. -/
def fourth : ℝ := ∫ x : ℝ, ‖x‖ ^ 4 ∂gaussianReal 0 1

lemma fourth_nonneg : 0 ≤ fourth :=
  integral_nonneg fun _ => by positivity

lemma gaussian_fourth (v : ℝ≥0) :
    ∫ x : ℝ, ‖x‖ ^ 4 ∂gaussianReal 0 v = (v : ℝ) ^ 2 * fourth := by
  let a := Real.sqrt (v : ℝ)
  have ha : a ^ 2 = (v : ℝ) := Real.sq_sqrt v.2
  have hv : (gaussianReal 0 1).map (fun x => a * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq ha
  rw [← hv, integral_map (by fun_prop) (by fun_prop)]
  have h (x : ℝ) : ‖a * x‖ ^ 4 = (v : ℝ) ^ 2 * ‖x‖ ^ 4 := by
    rw [norm_mul, mul_pow, Real.norm_of_nonneg (show 0 ≤ a from Real.sqrt_nonneg _)]
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
  simp_rw [h]
  rw [integral_const_mul, fourth]


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ}

lemma tail (hX : IsPreBrownianReal X P) (s t : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ dist (X s ω) (X t ω)} ≤ dist s t ^ 2 * fourth / u ^ 4 := by
  let v := nndist (s : ℝ) (t : ℝ)
  have hl := (hX.hasLaw_sub s t).measureReal_eq
    (p := fun x : ℝ => u ≤ ‖x‖) (measurableSet_le measurable_const (by fun_prop))
  have hv : (v : ℝ) = dist s t := by
    rw [NNReal.dist_eq]
    exact coe_nndist (s : ℝ) (t : ℝ)
  have hi : Integrable (fun x : ℝ => ‖x‖ ^ 4) (gaussianReal 0 v) :=
    MemLp.integrable_norm_pow' (IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top 4))
  have htail := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => by dsimp; positivity) hi (u ^ 4)
  rw [gaussian_fourth, hv] at htail
  simp only [Real.dist_eq, Real.norm_eq_abs, Pi.sub_apply] at hl ⊢
  rw [hl, le_div_iff₀ (by positivity), mul_comm]
  apply le_trans _ htail
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
  exact fun x hx => pow_le_pow_left₀ hu.le hx 4

def rate : ℝ := 9 / 10
lemma rate_pos : 0 < rate := by norm_num [rate]
lemma rate_lt : rate < 1 := by norm_num [rate]

def ratio : ℝ := 1 / (2 * rate ^ 4)
lemma summable_ratio : Summable (fun n : ℕ => ratio ^ n) :=
  summable_geometric_of_lt_one (by norm_num [ratio, rate]) (by norm_num [ratio, rate])

def step (n : ℕ) : ℝ := 1 / 2 ^ n

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

lemma small_tail (hX : IsPreBrownianReal X P) (n : ℕ) {s t : ℝ≥0}
    (h : dist s t ≤ step n) :
    P.real {ω | rate ^ n ≤ dist (X s ω) (X t ω)} ≤ fourth * ratio ^ n / 2 ^ n := by
  refine (tail hX s t (pow_pos rate_pos n)).trans ?_
  calc
    _ ≤ step n ^ 2 * fourth / (rate ^ n) ^ 4 := by
      have := fourth_nonneg
      gcongr
    _ = _ := by
      unfold step ratio
      rw [div_pow 1 (2 * rate ^ 4), mul_pow, one_pow, ← pow_mul rate 4, Nat.mul_comm 4 n, pow_mul]
      ring

lemma ae_few [IsProbabilityMeasure P] (E : ℕ → Set Ω) (C : ℝ)
    (h : ∀ n, P.real (E n) ≤ C * ratio ^ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  have hs := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) h (summable_ratio.mul_left C)
  have hts := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  have he : (fun n => ENNReal.ofReal (P.real (E n))) = (fun n => P (E n)) :=
    funext fun _ => ofReal_measureReal
  rw [he] at hts
  exact ae_eventually_notMem (hts.symm.trans_ne ENNReal.ofReal_ne_top)

end Peres.Dyadic
end

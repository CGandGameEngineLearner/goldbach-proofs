import Conjectures.EdgePublic.FerroTwoRootClustering.WardLadder

noncomputable section
namespace FTOD.Root.Ward
open Finset Equiv Matrix NormedSpace Press Axis
open scoped Classical

variable {l : ℕ} {β t : ℝ}

def transv (β t : ℝ) (x : X l) :=
  mean l β t (plus 0 * minus x) + mean l β t (minus 0 * plus x)

lemma mean_product_nonneg (hb : 0 < β) (t : ℝ) {P Q : SpinOp (X l)}
    (hp : ∀ u v, 0 ≤ P u v) (hq : ∀ u v, 0 ≤ Q u v) :
    0 ≤ mean l β t (P * Q) := by
  have he := (Lee.Heat.ordinary l hb.le).forward _ Lee.good_one
  rw [mul_one] at he
  refine div_nonneg (sum_nonneg fun u _ => ?_) (part_pos l hb t).le
  rw [diag_apply,Matrix.mul_apply]
  refine sum_nonneg fun v _ => mul_nonneg ?_ ?_
  · rw [Matrix.mul_apply]
    exact sum_nonneg fun w _ => mul_nonneg (hp u w) (hq w v)
  · rw [tilted_factor,spin_exp_diag,diagonal_mul]
    exact mul_nonneg (Real.exp_pos _).le (he.nn _ _)

lemma transv_nonneg (hb : 0 < β) (t : ℝ) (x : X l) : 0 ≤ transv β t x :=
  (add_nonneg (mean_product_nonneg hb t (plus_nn _) (minus_nn _))
    (mean_product_nonneg hb t (minus_nn _) (plus_nn _)))

lemma mean_sum {ι : Type} [Fintype ι] (β t : ℝ) (F : ι → SpinOp (X l)) :
    (∑ i, mean l β t (F i)) = mean l β t (∑ i, F i) := by
  simp only [mean,sum_mul,trace_sum,sum_div]

lemma first_sum (l : ℕ) (β t : ℝ) :
    (∑ x : X l, mean l β t (plus 0 * minus x)) =
      mean l β t (raise (X l) * minus 0) := by
  have he (x : X l) : mean l β t (plus 0 * minus x) = mean l β t (plus x * minus 0) := by
    rw [← mean_T β t (plus 0 * minus x),transpose_mul,minus_T,plus_T]
  rw [raise_sum,sum_mul,← mean_sum]
  exact sum_congr rfl fun _ _ => he _

lemma transv_sum (l : ℕ) (β t : ℝ) :
    (∑ x : X l, transv β t x) =
       mean l β t (raise (X l) * minus 0) + mean l β t (minus 0 * raise (X l)) := by
  unfold transv
  rw [sum_add_distrib, first_sum]
  congr 1
  rw [mean_sum,← mul_sum,← raise_sum]

lemma transfer (l : ℕ) (β t : ℝ) :
    mean l β t (raise (X l) * minus 0) =
      Real.exp t * mean l β t (minus 0 * raise (X l)) := by
  rw [mean,mean,trace_mul_cycle,raise_tilt,Matrix.smul_mul,trace_smul,smul_eq_mul,
    trace_mul_cycle (raise (X l)) (tilted l β t) (minus 0),mul_div_assoc]

def thermalCap (t : ℝ) := (Real.exp t + 1) / (Real.exp t - 1)

theorem transv_bound (l : ℕ) (hb : 0 < β) (ht : 0 < t) :
    (∑ x : X l, transv β t x) ≤ thermalCap t := by
  have h0 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hc := congrArg (mean l β t) (raise_minus (0 : X l))
  rw [mean_sub,mean_smul, transfer] at hc
  have hm := (le_abs_self _).trans (Disc.magnet l hb t)
  rw [thermalCap,le_div_iff₀ h0,transv_sum,transfer]
  have hle : (Real.exp t - 1) * mean l β t (minus 0 * raise (X l)) ≤ 1 := by
    linarith only [hm,hc]
  linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ Real.exp t + 1 by positivity)]

lemma transv_square (l : ℕ) (hb : 0 < β) (ht : 0 < t) :
    (∑ x : X l, (transv β t x)^2) ≤ (thermalCap t)^2 := by
  have h (i : X l) (_ : i ∈ univ) := transv_nonneg hb t i
  exact (sum_sq_le_sq_sum_of_nonneg h).trans
    (pow_le_pow_left₀ (sum_nonneg h) (transv_bound l hb ht) _)

end FTOD.Root.Ward

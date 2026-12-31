import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace GD05
open Polynomial
open scoped Classical

def support (t : ℝ) : Prop := t = 0 ∨ (1/4 ≤ t ∧ t ≤ 1/2) ∨ t = 1

def gaps (k : ℕ) : Set ℝ := {g : ℝ |
  ∃ (m : ℕ) (x a b : Fin m → ℝ),
    (∀ i, support (x i) ∧ 0 ≤ a i ∧ 0 ≤ b i) ∧
    (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧
    (∀ j : ℕ, j ≤ k → (∑ i, a i * (x i)^j) = ∑ i, b i * (x i)^j) ∧
    g = |∑ i, if x i = 0 then a i - b i else 0|}

def gap (k : ℕ) : ℝ := sSup (gaps k)

def a : ℝ := 5 - Real.sqrt 24
def R : ℝ := 3 + Real.sqrt 8
def C₀ : ℝ := (2 - Real.sqrt 3)/2

def P : ℕ → Polynomial ℝ
  | 0 => C (-a)
  | k+1 => C a * P k + Chebyshev.T ℝ k - C a * Chebyshev.T ℝ (↑(k+1 : ℕ))

lemma a_pos : 0 < a := by
  unfold a
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 24 by norm_num)]

lemma a_tiny : a < 1/2 := by
  unfold a
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 24 by norm_num), Real.sqrt_nonneg 24]

lemma a_lt : a < 1 := by linarith [a_tiny]

lemma one_lt_R : 1 < R := by unfold R; linarith [Real.sqrt_nonneg 8]

lemma C₀_pos : 0 < C₀ := by
  unfold C₀
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma eval_succ (k : ℕ) (x : ℝ) :
    (P (k+1)).eval x = a * (P k).eval x + (Chebyshev.T ℝ k).eval x -
      a * (Chebyshev.T ℝ (↑(k+1 : ℕ))).eval x := by
  rw [P, eval_sub, eval_add, eval_mul, eval_C, eval_mul, eval_C]

lemma deg_P (k : ℕ) : (P k).natDegree ≤ k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P]
    refine natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
    · refine natDegree_add_le _ _ |>.trans (max_le ?_ ?_)
      · exact le_trans (natDegree_mul_le) (by simpa using Nat.le_succ_of_le ih)
      · simp [Chebyshev.natDegree_T]
    · exact le_trans natDegree_mul_le (by simp only [natDegree_C, zero_add, Chebyshev.natDegree_T, Int.natAbs_natCast]; exact le_rfl)

end GD05
end

noncomputable section
namespace GD05
open Real Polynomial

private def theta (t : ℝ) : ℝ := arctan (a * sin t / (1 - a * cos t))

private def phase (k : ℕ) (t : ℝ) : ℝ := ((k : ℝ) - 1) * t - 2 * theta t

private lemma den_pos (t : ℝ) : 0 < 1 - a * cos t := by
  linarith [mul_le_mul_of_nonneg_left (cos_le_one t) a_pos.le, a_lt]

private lemma theta_identity (t : ℝ) :
    (1 - a * cos t) * sin (theta t) = a * sin t * cos (theta t) := by
  have h : tan (theta t) = a * sin t / (1 - a * cos t) := tan_arctan _
  rw [tan_eq_sin_div_cos, div_eq_div_iff (show cos (theta t) ≠ 0 from (cos_arctan_pos _).ne') (den_pos t).ne'] at h
  exact (mul_comm _ _).trans h

private lemma cos_recurrence (u t w : ℝ) (hw : (1-a*cos t)*sin w = a*sin t*cos w) :
    cos (u-w) - a*cos (u-w-t) = cos (u+w) - a*cos (u+w+t) := by
  simp only [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  linear_combination 2 * sin u * hw

private lemma phase_recurrence (k : ℕ) (t : ℝ) :
    cos (phase (k+1) t) - a * cos (phase k t) =
      cos ((k : ℝ)*t) - a * cos (((k+1 : ℕ) : ℝ)*t) := by
  have h := cos_recurrence ((k : ℝ)*t - theta t) t (theta t) (theta_identity t)
  rw [sub_add_cancel, show (k : ℝ)*t - theta t - theta t = phase (k+1) t by
      unfold phase; push_cast; ring,
    show phase (k+1) t - t = phase k t by unfold phase; push_cast; ring,
    show (k : ℝ)*t + t = ((k+1 : ℕ) : ℝ)*t by push_cast; ring] at h
  exact h

private lemma approx (k : ℕ) (t : ℝ) :
    |(P k).eval (cos t) - cos (phase k t)| ≤ 2*a^k := by
  induction k with
  | zero =>
    rw [P, eval_C, pow_zero, mul_one]
    apply abs_le.mpr
    constructor <;> linarith [a_pos, a_lt, cos_le_one (phase 0 t), neg_one_le_cos (phase 0 t)]
  | succ k ih =>
    have h : (P (k+1)).eval (cos t) - cos (phase (k+1) t) =
        a * ((P k).eval (cos t) - cos (phase k t)) := by
      rw [eval_succ, Chebyshev.T_real_cos, Chebyshev.T_real_cos,
          Int.cast_natCast, Int.cast_natCast]
      linear_combination -(phase_recurrence k t)
    rw [h, abs_mul, abs_of_pos a_pos, pow_succ]
    exact (mul_le_mul_of_nonneg_left ih a_pos.le).trans_eq (by ring)

theorem interval (k : ℕ) (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 1) :
    |(P k).eval x| ≤ 1 + 2*a^k := by
  have h := approx k (arccos x)
  rw [cos_arccos hl hr] at h
  linarith [abs_sub_abs_le_abs_sub ((P k).eval x) (cos (phase k (arccos x))),
    abs_cos_le_one (phase k (arccos x))]

private lemma phase_continuous (k : ℕ) : Continuous (phase k) := by
  have h : Continuous theta := continuous_arctan.comp
    ((continuous_const.mul continuous_sin).div
      (continuous_const.sub (continuous_const.mul continuous_cos)) (fun t => (den_pos t).ne'))
  exact (continuous_const.mul continuous_id').sub (continuous_const.mul h)

private lemma phase_solution (k : ℕ) (i : Fin k) :
    ∃ t ∈ Set.Icc (0 : ℝ) π, phase k t = (i.val : ℝ) * π := by
  apply intermediate_value_Icc pi_pos.le (phase_continuous k).continuousOn
  have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  constructor
  · simpa [phase, theta] using mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le
  · simpa [phase, theta] using
      mul_le_mul_of_nonneg_right (show (i.val : ℝ) ≤ k - 1 by linarith) pi_pos.le

theorem nodes (k : ℕ) (hk : 2 ≤ k) :
    ∃ x : Fin k → ℝ, StrictAnti x ∧ (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
    ∀ i, |(P k).eval (x i) - (-1:ℝ)^i.val| ≤ 2*a^k := by
  choose t ht he using phase_solution k
  refine ⟨fun i => cos (t i), ?_, fun i => ⟨neg_one_le_cos _, cos_le_one _⟩, ?_⟩
  · intro i j hij
    apply strictAntiOn_cos (ht i) (ht j)
    have hpos : 0 < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    apply (mul_lt_mul_iff_right₀ hpos).mp
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hθi : theta (t i) < π/2 := arctan_lt_pi_div_two _
    have hθj : 0 ≤ theta (t j) := arctan_nonneg.mpr
      (div_nonneg (mul_nonneg a_pos.le (sin_nonneg_of_nonneg_of_le_pi (ht j).1 (ht j).2))
        (den_pos _).le)
    unfold phase at he
    linarith only [he i, he j, hθi, hθj, mul_le_mul_of_nonneg_right hij' pi_pos.le]
  · intro i
    have h := approx k (t i)
    rw [he i, cos_nat_mul_pi] at h
    exact h

end GD05
end

namespace GD05

open Polynomial Filter

private theorem exterior_cheb (x u v : ℝ) (h₁ : u+v = 2*x) (h₂ : u*v = 1)
    (k : ℕ) : (Chebyshev.T ℝ (k:ℤ)).eval x = (u^k + v^k)/2 := by
  induction k using Nat.twoStepInduction
  · norm_num
  · simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
    linarith
  · rename_i k h₀ h
    have hs : (Chebyshev.T ℝ ((k+2 : ℕ):ℤ)).eval x =
        2*x*(Chebyshev.T ℝ ((k+1 : ℕ):ℤ)).eval x -
        (Chebyshev.T ℝ (k:ℤ)).eval x := by
      push_cast
      rw [Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
    rw [hs, h, h₀, ← h₁, pow_succ u (k+1), pow_succ v (k+1), pow_succ u k,
      pow_succ v k]
    linear_combination ((u^k + v^k)/2) * h₂

private theorem exterior_five (k : ℕ) :
    a * (P k).eval 5 = -a^2 * a^k + ((1-a^2)/2) * ((k:ℝ)*a^k) := by
  let v := 5 + Real.sqrt 24
  have h1 : a + v = 2 * 5 := by unfold a v; ring
  have h2 : a * v = 1 := by
    unfold a v
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 24 by norm_num)]
  induction k with
  | zero => rw [P, eval_C]; norm_num; ring
  | succ k ih =>
    rw [eval_succ, exterior_cheb 5 a v h1 h2 k, exterior_cheb 5 a v h1 h2 (k+1),
      Nat.cast_succ, pow_succ a k, pow_succ v k]
    linear_combination a * ih - (a*v^k/2) * h2

theorem eval_five : Filter.Tendsto (fun k => (P k).eval 5) Filter.atTop (nhds 0) := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one a_pos.le a_lt
  have h₂ := tendsto_self_mul_const_pow_of_lt_one a_pos.le a_lt
  have h := ((h₁.const_mul (-a^2)).add (h₂.const_mul ((1-a^2)/2))).div_const a
  simp only [mul_zero, add_zero, zero_div] at h
  apply h.congr'
  filter_upwards with k
  exact (div_eq_iff a_pos.ne').mpr ((exterior_five k).symm.trans (mul_comm _ _))

private theorem exterior_neg (k : ℕ) : (P k).eval (-3) =
    (-C₀)*(-R)^k + (C₀-2)*(-3 + Real.sqrt 8)^k + (2-a)*a^k := by
  have h1 : -R + (-3 + Real.sqrt 8) = 2*(-3) := by unfold R; ring
  have h2 : -R * (-3 + Real.sqrt 8) = 1 := by
    unfold R
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)]
  have hs : Real.sqrt 24 = Real.sqrt 8 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 8)]
    norm_num
  have h8 := Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hA : 2*(-R-a)*(-C₀) = 1-a*(-R) := by
    unfold R a C₀
    rw [hs]
    linear_combination Real.sqrt 3 * h8 + Real.sqrt 8 * h3
  have hB : 2*((-3+Real.sqrt 8)-a)*(C₀-2) = 1-a*(-3+Real.sqrt 8) := by
    unfold a C₀
    rw [hs]
    linear_combination -Real.sqrt 3 * h8 - Real.sqrt 8 * h3
  induction k with
  | zero => rw [P, eval_C]; ring
  | succ k ih =>
    rw [eval_succ, exterior_cheb _ _ _ h1 h2 k, exterior_cheb _ _ _ h1 h2 (k+1),
      pow_succ (-R) k, pow_succ (-3+Real.sqrt 8) k, pow_succ a k]
    linear_combination a * ih - ((-R)^k/2) * hA - ((-3+Real.sqrt 8)^k/2) * hB

theorem eval_neg :
    Filter.Tendsto (fun k => |(P k).eval (-3)| / R^k) Filter.atTop (nhds C₀) := by
  have hr : 0 < R := lt_trans zero_lt_one one_lt_R
  have hv : |(-3 + Real.sqrt 8)/(-R)| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hr, div_lt_one hr, abs_lt]
    unfold R
    have h₈ := Real.sqrt_pos.mpr (show (0:ℝ) < 8 by norm_num)
    constructor <;> linarith
  have ha : |a/(-R)| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hr, abs_of_pos a_pos, div_lt_one hr]
    exact lt_trans a_lt one_lt_R
  have h₁ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(-3 + Real.sqrt 8)/(-R)‖ < 1 by rw [Real.norm_eq_abs]; exact hv)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖a/(-R)‖ < 1 by rw [Real.norm_eq_abs]; exact ha)
  have h := ((tendsto_const_nhds (x := -C₀)).add
      (h₁.const_mul (C₀-2))).add (h₂.const_mul (2-a))
  have habs := h.abs
  simp only [mul_zero, add_zero, abs_neg, abs_of_pos C₀_pos] at habs
  apply habs.congr'
  filter_upwards with k
  have hn : (-R)^k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hr.ne')
  calc
    _ = |(P k).eval (-3) / (-R)^k| := by
      conv_rhs =>
        rw [exterior_neg, add_div, add_div, mul_div_cancel_right₀ _ hn,
          mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow]
    _ = _ := by rw [abs_div, abs_pow, abs_neg, abs_of_pos hr]

end GD05

noncomputable section
namespace GD05
open Polynomial Finset
variable {k : ℕ}

def coeffL (y : Fin (k+1) → ℝ) (i : Fin (k+1)) : ℝ :=
  (Lagrange.basis univ y i).eval (-3)

lemma sampleL (y : Fin (k+1) → ℝ) (hy : StrictAnti y)
    (p : ℝ[X]) (hp : p.natDegree ≤ k) :
    p.eval (-3) = ∑ i, coeffL y i * p.eval (y i) := by
  have hd : p.degree < ((univ : Finset (Fin (k+1))).card : WithBot ℕ) := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
  have he := congrArg (eval (-3)) (Lagrange.eq_interpolate hy.injective.injOn hd)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at he
  exact he.trans (sum_congr rfl (fun i _ => by rw [eval_mul, eval_C, mul_comm]; rfl))

lemma coeffL_prod (y : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    coeffL y i = ∏ j ∈ univ.erase i, (-3-y j)/(y i-y j) := by
  rw [coeffL, Lagrange.basis, eval_prod]
  exact prod_congr rfl (fun j _ => by
    rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
      div_eq_mul_inv, mul_comm])

lemma coeffL_sign (y : Fin (k+1) → ℝ) (hy : StrictAnti y) (hl : ∀ j, -3 < y j)
    (i : Fin (k+1)) : coeffL y i = (-1:ℝ)^(k-i.val) * |coeffL y i| := by
  let F := fun j => (-3-y j)/(y i-y j)
  have hcard : ((univ.erase i).filter (fun j => i < j)).card = k-i.val := by
    have he : (univ.erase i).filter (fun j => i < j) = Ioi i := by
      ext j
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Ioi]
      exact ⟨And.right, fun h => ⟨h.ne',h⟩⟩
    rw [he, Fin.card_Ioi, Nat.add_sub_cancel]
  have hF : ∀ j ∈ univ.erase i, F j = (if i < j then (-1:ℝ) else 1) * |F j| := by
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
    · have hp : 0 < F j := div_pos_of_neg_of_neg (sub_neg.mpr (hl j)) (sub_neg.mpr (hy h))
      rw [ite_eq_right (not_lt.mpr h.le), one_mul, abs_of_pos hp]
    · have hn : F j < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (hl j)) (sub_pos.mpr (hy h))
      rw [ite_eq_left h, abs_of_neg hn, neg_one_mul, neg_neg]
  rw [coeffL_prod, Finset.abs_prod]
  calc
    _ = ∏ j ∈ univ.erase i, (if i < j then (-1:ℝ) else 1) * |F j| :=
      prod_congr rfl hF
    _ = _ := by
      rw [prod_mul_distrib, ← prod_filter (fun j => i < j) (fun _ => (-1:ℝ)),
        prod_const, hcard]

lemma coeffL_zero_le (y : Fin (k+1) → ℝ) (hy : y 0 = 5)
    (hb : ∀ i : Fin k, -1 ≤ y i.succ ∧ y i.succ ≤ 1) : |coeffL y 0| ≤ 1 := by
  rw [coeffL_prod, Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro j hj
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (mem_erase.mp hj).1
  obtain ⟨hl,hr⟩ := hb j
  rw [hy, abs_div, abs_of_neg (show -3-y j.succ < 0 by linarith),
    abs_of_pos (show 0 < 5-y j.succ by linarith)]
  exact (div_le_one (by linarith)).mpr (by linarith)

end GD05
end

noncomputable section
namespace GD05
open Polynomial Finset
open scoped Classical
variable {k : ℕ}

lemma match_gap {n : ℕ} (t d : Fin n → ℝ) (ht : ∀ i, support (t i))
    (hs : 0 < ∑ i, |d i|) (hz : ∑ i, d i = 0)
    (hm : ∀ j : ℕ, j ≤ k → ∑ i, d i * t i ^ j = 0)
    (h₀ : ∑ i, (if t i = 0 then d i else 0) = 1) :
    2 / (∑ i, |d i|) ∈ gaps k := by
  let S := ∑ i, |d i|
  have hS : 0 < S := hs
  let A := fun i => (|d i| + d i) / S
  let B := fun i => (|d i| - d i) / S
  have hd (i : Fin n) : A i - B i = 2/S * d i := by
    unfold A B
    ring
  refine ⟨n,t,A,B,?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨ht i, div_nonneg (by linarith [neg_le_abs (d i)]) hS.le,
      div_nonneg (sub_nonneg.mpr (le_abs_self _)) hS.le⟩
  · unfold A
    rw [← sum_div, sum_add_distrib, hz, add_zero, div_self hs.ne']
  · unfold B
    rw [← sum_div, sum_sub_distrib, hz, sub_zero, div_self hs.ne']
  · intro j hj
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp_rw [← sub_mul, hd, mul_assoc]
    rw [← mul_sum,hm j hj,mul_zero]
  · simp_rw [hd]
    have he : ∀ i, (if t i = 0 then 2 / S * d i else 0) =
        2/S * (if t i = 0 then d i else 0) := by
      intro i
      by_cases h : t i = 0 <;> simp [h]
    simp_rw [he]
    rw [← mul_sum, h₀, mul_one, abs_of_pos (div_pos (by norm_num) hS)]

lemma node_moments (y : Fin (k+1) → ℝ) (hy : StrictAnti y)
    (j : ℕ) (hj : j ≤ k) :
    (0:ℝ)^j = ∑ i, coeffL y i * ((y i + 3)/8)^j := by
  let q : ℝ[X] := (X + C 3) * C ((8:ℝ)⁻¹)
  have hq : q.natDegree ≤ 1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, add_zero]
    exact (natDegree_add_le _ _).trans (by simp)
  have hdeg : (q ^ j).natDegree ≤ k := by
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left _ hq).trans (by simpa using hj)
  simpa only [q, eval_pow, eval_mul, eval_add, eval_X, eval_C, neg_add_cancel,
    zero_mul, div_eq_mul_inv] using (sampleL y hy _ hdeg)

lemma witness (y : Fin (k+1) → ℝ) (hy : StrictAnti y)
    (h0 : y 0 = 5) (hb : ∀ i : Fin k, -1 ≤ y i.succ ∧ y i.succ ≤ 1) :
    2 / (1 + ∑ i, |coeffL y i|) ∈ gaps k := by
  let t : Fin (k+1+1) → ℝ := Fin.cons 0 (fun i => (y i + 3)/8)
  let d : Fin (k+1+1) → ℝ := Fin.cons 1 (fun i => -coeffL y i)
  have ht : ∀ i, support (t i) := by
    intro i
    refine Fin.cases (Or.inl rfl) ?_ i
    intro j
    rw [show t j.succ = (y j+3)/8 by simp [t]]
    refine Fin.cases ?_ ?_ j
    · right; right
      rw [h0]
      norm_num
    · intro l
      obtain ⟨hl, hr⟩ := hb l
      right; left
      constructor <;> linarith
  have hp : ∀ i : Fin (k+1), t i.succ ≠ 0 := by
    intro i
    simp only [t, Fin.cons_succ]
    refine Fin.cases ?_ ?_ i
    · rw [h0]
      norm_num
    · intro l
      linarith [(hb l).1]
  have hnorm : ∑ i, |d i| = 1 + ∑ i, |coeffL y i| := by
    rw [Fin.sum_univ_succ]
    simp [d]
  have hm : ∀ j : ℕ, j ≤ k → ∑ i, d i * t i ^ j = 0 := by
    intro j hj
    rw [Fin.sum_univ_succ]
    simp only [t, d, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, sum_neg_distrib]
    rw [node_moments y hy j hj, add_neg_cancel]
  rw [← hnorm]
  refine match_gap t d ht ?_ ?_ hm ?_
  · rw [hnorm]
    positivity
  · simpa using hm 0 (Nat.zero_le _)
  · rw [Fin.sum_univ_succ, sum_ite_of_false (fun i _ => hp i)]
    simp [d,t]

end GD05
end

noncomputable section
namespace GD05
open Finset

theorem mass {k : ℕ} (y : Fin (k+1) → ℝ) (hy : StrictAnti y) (h0 : y 0 = 5)
    (hb : ∀ i : Fin k, -1 ≤ y i.succ ∧ y i.succ ≤ 1)
    (he : ∀ i : Fin k, |(P k).eval (y i.succ) - (-1:ℝ)^i.val| ≤ 2*a^k) :
    (1-2*a^k)*(∑ i : Fin k, |coeffL y i.succ|) ≤ |(P k).eval (-3)| + |(P k).eval 5| := by
  have hl : ∀ j, -3 < y j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [h0]; norm_num
    · linarith [(hb i).1]
  let u (i : Fin k) := coeffL y i.succ * (P k).eval (y i.succ)
  let v (i : Fin k) := coeffL y i.succ * (-1:ℝ)^i.val
  let M := ∑ i : Fin k, |coeffL y i.succ|
  have hv : |∑ i, v i| = M := by
    have h : ∑ i, v i = (-1:ℝ)^(k-1) * M := by
      unfold M
      rw [mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      unfold v
      nth_rw 1 [coeffL_sign y hy hl i.succ]
      rw [mul_right_comm, ← pow_add, Fin.val_succ,
        show k - (i.val + 1) + i.val = k - 1 by omega]
    rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg]
    exact sum_nonneg (fun i _ => abs_nonneg _)
  have hu : |∑ i, u i| ≤ |(P k).eval (-3)| + |(P k).eval 5| := by
    have h := sampleL y hy (P k) (deg_P k)
    rw [Fin.sum_univ_succ, h0] at h
    have h' : ∑ i, u i = (P k).eval (-3) - coeffL y 0 * (P k).eval 5 := by
      rw [h, add_sub_cancel_left]
    rw [h']
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (coeffL_zero_le y h0 hb)
  have hd : |(∑ i, v i) - ∑ i, u i| ≤ 2*a^k*M := by
    unfold M
    rw [abs_sub_comm, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
    unfold u v
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)
  have h := (abs_sub_abs_le_abs_sub (∑ i, v i) (∑ i, u i)).trans hd
  rw [hv] at h
  change (1 - 2*a^k) * M ≤ _
  linarith only [h, hu]

end GD05
end

namespace GD05
open Finset

theorem lower (k : ℕ) (hk : 2 ≤ k) :
    ∃ g ∈ gaps k, 2*(1-2*a^k) ≤ g * (2*(1-2*a^k) + |(P k).eval (-3)| + |(P k).eval 5|) := by
  obtain ⟨x, hx, hb, he⟩ := nodes k hk
  let y : Fin (k+1) → ℝ := Fin.cons 5 x
  have h0 : y 0 = 5 := rfl
  have hb' : ∀ i : Fin k, -1 ≤ y i.succ ∧ y i.succ ≤ 1 := by simpa [y] using hb
  have he' : ∀ i : Fin k, |(P k).eval (y i.succ) - (-1:ℝ)^i.val| ≤ 2*a^k := by
    simpa [y] using he
  have hy : StrictAnti y := by
    intro i j hij
    obtain ⟨q, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij))
    by_cases hi : i = 0
    · rw [hi, h0]
      linarith [(hb' q).2]
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    simpa [y] using hx (Fin.succ_lt_succ_iff.mp hij)
  have hm := mass y hy h0 hb' he'
  have hu := coeffL_zero_le y h0 hb'
  refine ⟨_,witness y hy h0 hb',?_⟩
  have hS : 0 < 1 + ∑ i, |coeffL y i| := by positivity
  have heps : 0 ≤ 1 - 2*a^k := by
    have ha := pow_le_pow_of_le_one a_pos.le a_lt.le (show 1 ≤ k by omega)
    rw [pow_one] at ha
    linarith [a_tiny]
  rw [div_mul_eq_mul_div, le_div_iff₀ hS, Fin.sum_univ_succ]
  linarith only [hm, mul_le_mul_of_nonneg_left hu heps]

end GD05

namespace GD05
open Polynomial Finset

lemma weighted_eval {k m : ℕ} (x a b : Fin m → ℝ)
    (h : ∀ j : ℕ, j ≤ k → (∑ i, a i * (x i)^j) = ∑ i, b i * (x i)^j)
    (P : ℝ[X]) (hd : P.natDegree ≤ k) :
    (∑ i, (a i - b i) * P.eval (x i)) = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range' (show P.natDegree < k+1 by omega), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have t := h j (by have := Finset.mem_range.mp hj; omega)
  have z : ∑ i, (a i-b i)*(x i)^j = 0 := by simp only [sub_mul, Finset.sum_sub_distrib,t, sub_self]
  calc
    _ = P.coeff j * ∑ i, (a i-b i)*(x i)^j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [z,mul_zero]

end GD05

noncomputable section
namespace GD05
open scoped Classical
open Polynomial Finset

private lemma bounded_average {m : ℕ} (u v w : Fin m → ℝ) (U : ℝ)
    (hn : ∀ i, 0 ≤ u i ∧ 0 ≤ v i) (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1)
    (hw : ∀ i, |w i| ≤ U) : |∑ i, (u i - v i) * w i| ≤ 2 * U := by
  calc
    _ ≤ ∑ i, |(u i - v i) * w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (u i + v i) * U := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (abs_sub_le_iff.mpr (by constructor <;> linarith [(hn i).1,(hn i).2]))
        (hw i) (abs_nonneg _) (add_nonneg (hn i).1 (hn i).2)
    _ = _ := by rw [← sum_mul, sum_add_distrib, hu, hv]; ring

lemma gaps_bdd (k : ℕ) : BddAbove (gaps k) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨m, x, u, v, hx, hu, hv, -, rfl⟩
  have h := bounded_average u v (fun i => if x i = 0 then 1 else 0) 1
    (fun i => (hx i).2) hu hv (fun _ => by split <;> norm_num)
  simpa only [mul_ite, mul_one, mul_zero] using h

lemma gaps_nonempty (k : ℕ) : (gaps k).Nonempty := by
  refine ⟨0, 1, fun _ => 0, fun _ => 1, fun _ => 1, ?_⟩
  simp [support]

lemma upper (k : ℕ)
    (hP : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |(P k).eval x| ≤ 1 + 2*a^k)
    {g : ℝ} (hg : g ∈ gaps k) :
    g * |(P k).eval (-3)| ≤ 2 * (1 + 2*a^k + |(P k).eval 5|) := by
  obtain ⟨m,x,u,v,hx,hu,hv,hm,rfl⟩ := hg
  have hd : ((P k).comp (C 8 * X - C 3)).natDegree ≤ k := by
    rw [natDegree_comp]
    have he : (C (8:ℝ) * X - C 3).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
        (le_of_eq natDegree_X)) (by simp))
    simpa only [mul_one] using Nat.mul_le_mul (deg_P k) he
  have hz := weighted_eval x u v hm _ hd
  simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X] at hz
  let w := fun i => (if x i = 0 then (P k).eval (-3) else 0) - (P k).eval (8*x i - 3)
  have hw : ∀ i, |w i| ≤ 1 + 2*a^k + |(P k).eval 5| := by
    intro i
    dsimp [w]
    have h₀ := a_pos
    split
    · rename_i hi
      rw [hi, mul_zero, zero_sub, sub_self, abs_zero]
      positivity
    · rename_i hi
      rw [zero_sub, abs_neg]
      rcases (hx i).1 with h | h | h
      · exact (hi h).elim
      · exact le_trans (hP _ (by linarith [h.1]) (by linarith [h.2]))
          (le_add_of_nonneg_right (abs_nonneg _))
      · rw [h, show (8:ℝ)*1 - 3 = 5 by norm_num]
        exact le_add_of_nonneg_left (by positivity)
  have h := bounded_average u v w _ (fun i => (hx i).2) hu hv hw
  dsimp [w] at h
  simp only [mul_sub (u _ - v _) (ite _ _ _), sum_sub_distrib, hz, sub_zero] at h
  rw [← abs_mul, Finset.sum_mul]
  simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using h

end GD05
end


noncomputable section
namespace GD05
open Filter

private lemma div_C₀ : 2 / C₀ = 8 + 4 * Real.sqrt 3 := by
  apply (div_eq_iff C₀_pos.ne').mpr
  unfold C₀
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem conclusion
    (hlower : ∀ (k : ℕ), 2 ≤ k → ∃ g ∈ gaps k,
      2*(1-2*a^k) ≤ g * (2*(1-2*a^k) + |(P k).eval (-3)| + |(P k).eval 5|)) :
    Tendsto (fun k : ℕ => R^k * gap k) atTop (nhds (8 + 4 * Real.sqrt 3)) := by
  have hr : 0 < R := zero_lt_one.trans one_lt_R
  have hpow : Tendsto (fun k : ℕ => (R^k)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_R)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one a_pos.le a_lt).const_mul 2
  have h₁ : Tendsto (fun k : ℕ => 2 * (1 - 2*a^k)) atTop (nhds 2) := by
    simpa only [mul_zero, sub_zero, mul_one] using (he.const_sub 1).const_mul 2
  have h₂ : Tendsto (fun k : ℕ => 2 * (1 + 2*a^k + |(P k).eval 5|)) atTop (nhds 2) := by
    simpa only [abs_zero, mul_zero, add_zero, mul_one] using
      ((he.const_add 1).add eval_five.abs).const_mul 2
  have hD : Tendsto (fun k : ℕ =>
      (2 * (1 - 2*a^k) + |(P k).eval 5|)*(R^k)⁻¹ + |(P k).eval (-3)| / R^k)
      atTop (nhds C₀) := by
    simpa only [mul_zero, zero_add] using ((h₁.add eval_five.abs).mul hpow).add eval_neg
  rw [← div_C₀]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h₁.div hD C₀_pos.ne')
    (h₂.div eval_neg C₀_pos.ne')
  · filter_upwards [hD.eventually_const_lt C₀_pos, eventually_ge_atTop 2] with k hd hk
    obtain ⟨g, hg, hgl⟩ := hlower k hk
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_csSup (gaps_bdd k) hg) (pow_pos hr k).le)
    apply (div_le_iff₀ hd).mpr
    refine hgl.trans_eq ?_
    have hn := (pow_pos hr k).ne'
    field_simp
    ring
  · filter_upwards [eval_neg.eventually_const_lt C₀_pos] with k hd
    apply (le_div_iff₀' (pow_pos hr k)).mp
    apply csSup_le (gaps_nonempty k)
    intro g hg
    apply (le_div_iff₀' (pow_pos hr k)).mpr
    apply (le_div_iff₀ hd).mpr
    have hn := (pow_pos hr k).ne'
    refine le_trans (le_of_eq ?_) (upper k (interval k) hg)
    field_simp

end GD05
end


theorem Conjectures.TriangleLogSaving.Gd05 : (open scoped Classical in
let support := fun t : ℝ => t = 0 ∨ (1/4 ≤ t ∧ t ≤ 1/2) ∨ t = 1
let gap := fun k : ℕ => sSup {g : ℝ |
  ∃ (m : ℕ) (x a b : Fin m → ℝ),
    (∀ i, support (x i) ∧ 0 ≤ a i ∧ 0 ≤ b i) ∧
    (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧
    (∀ j : ℕ, j ≤ k → (∑ i, a i * (x i)^j) = ∑ i, b i * (x i)^j) ∧
    g = |∑ i, if x i = 0 then a i - b i else 0|}
Filter.Tendsto (fun k : ℕ => (3 + Real.sqrt 8)^k * gap k)
  Filter.atTop (nhds (8 + 4 * Real.sqrt 3))) := by
  exact GD05.conclusion GD05.lower

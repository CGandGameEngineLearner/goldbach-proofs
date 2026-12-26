import Conjectures.Collatz.InverseSublinearBias.Savings
import Conjectures.Collatz.InverseSublinearBias.Trials

noncomputable section
open Finset
namespace SubBias

/-- 例外位置选择的统一多项式上界，省去六个自由参数。 -/
def minor (r h : ℕ) := if h < r then (0:ℝ) else (h:ℝ)^(r-7)
def price (r : ℕ) : ℝ := (r:ℝ)^(r-7) * (r-7).factorial
def dust (p : ℝ) (r h : ℕ) := wt p r h * minor r h

variable {r h n : ℕ} {p : ℝ}

lemma minor_nonneg (r h : ℕ) : 0 ≤ minor r h := by unfold minor; split <;> positivity

lemma dust_nonneg (hp : 0 ≤ p) (hq : p ≤ 1) (r h : ℕ) : 0 ≤ dust p r h :=
  mul_nonneg (wt_nonneg hp hq ..) (minor_nonneg ..)

lemma price_nonneg (r : ℕ) : 0 ≤ price r := by unfold price; positivity

lemma minor_le (hr : 7 ≤ r) (hh : r ≤ h) :
    minor r h ≤ price r * ways (r-6) (h-6) := by
  rw [minor,ite_eq_right (by omega),ways,ite_eq_right (by omega),price,← Nat.sub_add_eq,
    ← Nat.sub_add_eq,mul_assoc]
  have e := Nat.pow_succ_le_ascFactorial (h-r+1) (r-7)
  rw [Nat.ascFactorial_eq_factorial_mul_choose,show h-r+(r-7) = h-7 by omega] at e
  have h1 : h ≤ r*(h-r+1) := by
    have ht := Nat.le_mul_of_pos_left (h-r) (show 0 < r by omega)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h2 := Nat.pow_le_pow_left h1 (r-7)
  rw [mul_pow] at h2
  exact_mod_cast h2.trans (Nat.mul_le_mul_left _ e)

lemma dust_le (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 7 ≤ r) (j : ℕ) :
    dust p r (6+j) ≤ price r * p^6 * prob p (r-6) j := by
  by_cases hh : r ≤ 6+j
  · have e : wt p r (6+j) = p^6 * wt p (r-6) j := by
      unfold wt
      rw [← mul_assoc,← pow_add,show 6+(r-6) = r by omega,show 6+j-r = j-(r-6) by omega]
    have v := minor_le hr hh
    rw [Nat.add_sub_cancel_left] at v
    rw [dust,e,prob]
    refine (mul_le_mul_of_nonneg_left v
      (mul_nonneg (by positivity) (wt_nonneg hp hq ..))).trans_eq ?_
    ring
  · rw [dust,minor,ite_eq_left (by omega),mul_zero]
    exact mul_nonneg (mul_nonneg (price_nonneg _) (by positivity)) (prob_nonneg hp hq ..)

lemma dust_sum (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 7 ≤ r) (n : ℕ) :
    ∑ h ∈ range (n+1), dust p r h ≤ price r * p^6 := by
  have hv : ∑ h ∈ range 6, dust p r h = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [dust,minor,ite_eq_left (by omega),mul_zero]
  refine le_trans (b:=∑ h ∈ range (6+(n+1)), dust p r h)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => dust_nonneg hp hq ..)) ?_
  rw [sum_range_add,hv,zero_add]
  refine (sum_le_sum fun j _ => dust_le hp hq hr j).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (price_nonneg _) (by positivity))
    (prob_le hp hq (by omega) n)

def budget (r : ℕ) := 100 + 2*(r:ℝ)*(r+1)

lemma budget_nonneg (r : ℕ) : 0 ≤ budget r := by unfold budget; positivity

lemma prob_moment (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 < r) (n : ℕ) :
    ∑ h ∈ range (n+1), prob p r h*(7+p*h)^2 ≤ budget r := by
  have e (h : ℕ) : prob p r h*(7+p*h)^2 ≤
      100*prob p r h + 2*((p*h)^2*prob p r h) := by
    have u := prob_nonneg hp hq r h
    linarith only [mul_nonneg (sq_nonneg (7-p*h)) u,u]
  refine (sum_le_sum (fun i _ => e i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold budget
  rw [mul_assoc 2]
  exact add_le_add (mul_le_of_le_one_right (by norm_num) (prob_le hp hq hr _))
    (mul_le_mul_of_nonneg_left (prob_second hp hq hr n) (by norm_num))

lemma dust_moment (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 7 ≤ r) (n : ℕ) :
    ∑ h ∈ range (n+1), dust p r h*(1+p*h)^2 ≤ price r * p^6 * budget r := by
  have hv : ∑ h ∈ range 6, dust p r h*(1+p*h)^2 = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [dust,minor,ite_eq_left (by omega),mul_zero,zero_mul]
  refine le_trans (b:=∑ h ∈ range (6+(n+1)), dust p r h*(1+p*h)^2)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ =>
      mul_nonneg (dust_nonneg hp hq ..) (sq_nonneg _))) ?_
  rw [sum_range_add,hv,zero_add]
  have v : budget (r-6) ≤ budget r := by
    unfold budget
    gcongr <;> omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((prob_moment hp hq (by omega : 0 < r-6) n).trans v)
    (mul_nonneg (price_nonneg _) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul (dust_le hp hq hr i) ?_ (sq_nonneg _)
    (mul_nonneg (mul_nonneg (price_nonneg _) (by positivity)) (prob_nonneg hp hq ..))
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith

end SubBias

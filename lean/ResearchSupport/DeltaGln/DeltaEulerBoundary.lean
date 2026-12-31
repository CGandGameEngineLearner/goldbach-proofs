import ResearchSupport.DeltaGln.DeltaEuler
import Mathlib.Tactic.FieldSimp

/-! Explicit lower and upper bounds on the line Re(s)=2. Splitting off n=2
keeps the elementary bound for the tail strictly below 1. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.DeltaEuler
open Finset Filter LSeries
open scoped Topology

variable (f : ℕ →*₀ ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}

include hf in
theorem one_term_two (hs : s.re = 2) {n : ℕ} (hn : 0 < n) :
    ‖term f s n‖ ≤ 1 / (n:ℝ)^2 := by
  rw [norm_term_eq, ite_eq_right hn.ne', hs, Real.rpow_two]
  exact div_le_div_of_nonneg_right (hf _) (by positivity)

include hf in
theorem one_tail_range_two (hs : s.re = 2) (N : ℕ) :
    ‖(∑ i ∈ range (N+3), term f s i) - 1‖ ≤ 3/4 - 1/((N:ℝ)+2) := by
  induction N with
  | zero =>
    have ht := one_term_two f hf hs (show 0 < 2 by decide)
    have h1 : term f s 1 = 1 := by simp
    rw [sum_range_succ, sum_range_succ, sum_range_one, term_zero, h1, zero_add,
        add_sub_cancel_left]
    norm_num at ht ⊢
    exact ht
  | succ n ih =>
    have ht : ‖term f s (n+3)‖ ≤ 1/((n:ℝ)+3)^2 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        one_term_two f hf hs (show 0 < n+3 by omega)
    have hu : 1 / ((n:ℝ)+3)^2 ≤ 1 / ((n:ℝ)+2) - 1 / ((n:ℝ)+3) := by
      field_simp
      linarith
    rw [show n.succ + 3 = (n+3)+1 by omega, sum_range_succ, add_sub_right_comm,
      Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [show (n:ℝ)+1+2 = (n:ℝ)+3 by ring]
    linarith

include hf in
theorem one_tail_two (hs : s.re = 2) : ‖LSeries f s - 1‖ ≤ 3/4 := by
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hf n) (by rw [hs]; norm_num)
  have hlim : Tendsto (fun N => ∑ i ∈ range (N+3), term f s i) atTop (𝓝 (LSeries f s)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
  apply le_of_tendsto (hlim.sub_const 1).norm
  exact Eventually.of_forall fun n =>
    (one_tail_range_two f hf hs n).trans (sub_le_self _ (by positivity))

include hf in
theorem one_bounds_two (hs : s.re = 2) :
    Real.exp (-2) ≤ ‖LSeries f s‖ ∧ ‖LSeries f s‖ ≤ Real.exp 2 := by
  have h := (abs_norm_sub_norm_le (LSeries f s) 1).trans (one_tail_two f hf hs)
  rw [norm_one, abs_le] at h
  have he : 4 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]
  constructor
  · rw [Real.exp_neg, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) he).trans (by linarith)
  · linarith

variable (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h) {F : ℂ → ℂ}

theorem euler_lower_two (hF : EulerOn θ m χ F) (hs : s.re = 2) :
    Real.exp (-2 * ((m:ℝ)+1)) ≤ ‖F s‖ := by
  rw [eq_eulerSeries θ m χ hF (show 1 < s.re by rw [hs]; norm_num), eulerSeries, norm_prod]
  calc
    _ = ∏ _j ∈ range (m+1), Real.exp (-2) := by
      rw [prod_const, card_range, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun j _ => (one_bounds_two _ (rankOne_norm θ m χ j) hs).1)

theorem euler_upper_two (hF : EulerOn θ m χ F) (hs : s.re = 2) :
    ‖F s‖ ≤ Real.exp (2 * ((m:ℝ)+1)) := by
  rw [eq_eulerSeries θ m χ hF (show 1 < s.re by rw [hs]; norm_num), eulerSeries, norm_prod]
  calc
    _ ≤ ∏ _j ∈ range (m+1), Real.exp 2 := prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (one_bounds_two _ (rankOne_norm θ m χ j) hs).2)
    _ = _ := by
      rw [prod_const, card_range, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm]

end GoldbachGL.DeltaEuler

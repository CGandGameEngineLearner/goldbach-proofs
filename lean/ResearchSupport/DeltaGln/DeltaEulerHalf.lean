import ResearchSupport.DeltaGln.DeltaEuler
import Mathlib.Tactic.FieldSimp

/-! A uniform elementary Euler-product bound throughout Re(s) ≥ 3/2. -/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.DeltaEuler

open Finset Filter LSeries
open scoped Topology

theorem three_halves_step {x : ℝ} (hx : 0 < x) :
    1 / (x+1)^(3/2:ℝ) ≤ 2 / Real.sqrt x - 2 / Real.sqrt (x+1) := by
  have hy : 0 < x+1 := by positivity
  have hx' := Real.sqrt_pos.mpr hx
  have hy' := Real.sqrt_pos.mpr hy
  have hdiff : (Real.sqrt (x+1) - Real.sqrt x) *
      (Real.sqrt x + Real.sqrt (x+1)) = 1 := by
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  have hlin : Real.sqrt x ≤ 2*(x+1)*(Real.sqrt (x+1)-Real.sqrt x) := by
    apply le_of_mul_le_mul_right _ (add_pos hx' hy')
    rw [mul_assoc (2*(x+1)), hdiff, mul_one]
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le,
      sq_nonneg (Real.sqrt x - Real.sqrt (x+1))]
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hy, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  field_simp
  linarith

variable (f : ℕ →*₀ ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) {s : ℂ}

include hf in
theorem one_three_halves_term (hs : 3/2 ≤ s.re) (n : ℕ) :
    ‖term f s (n+2)‖ ≤ 2 / Real.sqrt ((n:ℝ)+1) - 2 / Real.sqrt ((n:ℝ)+2) := by
  rw [norm_term_eq, ite_eq_right (by omega : n+2 ≠ 0), Nat.cast_add, Nat.cast_ofNat]
  have hx : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 < (n:ℝ)+2 := by positivity
  refine (div_le_div_of_nonneg_right (hf _) (by positivity)).trans ?_
  refine (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp _)
    (Real.rpow_le_rpow_of_exponent_le hx hs)).trans ?_
  simpa only [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] using
    three_halves_step (by positivity : 0 < (n:ℝ)+1)

include hf in
theorem one_three_halves_range (hs : 3/2 ≤ s.re) (N : ℕ) :
    ‖∑ i ∈ range (N+2), term f s i‖ ≤ 3 - 2 / Real.sqrt ((N:ℝ)+1) := by
  induction N with
  | zero =>
    have h1 : term f s 1 = 1 := by simp
    rw [sum_range_succ, sum_range_one, term_zero, h1]
    norm_num
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by omega, sum_range_succ, Nat.cast_succ,
      show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    exact (norm_add_le _ _).trans (by linarith [one_three_halves_term f hf hs n])

include hf in
theorem one_upper_three_halves (hs : 3/2 ≤ s.re) : ‖LSeries f s‖ ≤ 3 := by
  have hsum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hf n) (by linarith)
  have hlim : Tendsto (fun N => ∑ i ∈ range (N+2), term f s i) atTop (𝓝 (LSeries f s)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
  apply le_of_tendsto hlim.norm
  exact Eventually.of_forall fun n =>
    (one_three_halves_range f hf hs n).trans (sub_le_self _ (by positivity))

variable (θ : ℕ → ℝ) (m : ℕ) {h : ℕ} (χ : DirichletCharacter ℂ h) {F : ℂ → ℂ}

theorem euler_upper_three_halves (hF : EulerOn θ m χ F) (hs : 3/2 ≤ s.re) :
    ‖F s‖ ≤ Real.exp (8 * ((m:ℝ)+1)) := by
  rw [eq_eulerSeries θ m χ hF (show 1 < s.re by linarith), eulerSeries, norm_prod]
  have hu : 3 ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
  calc
    _ ≤ ∏ _j ∈ range (m+1), Real.exp 8 := prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun j _ => (one_upper_three_halves _ (rankOne_norm θ m χ j) hs).trans hu)
    _ = _ := by
      rw [prod_const, card_range, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm]

end GoldbachGL.DeltaEuler

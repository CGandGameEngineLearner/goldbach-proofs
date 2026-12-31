import Mathlib.NumberTheory.LSeries.WeakPNT

/-! The second logarithmic moment of the primes, using just the ordinary PNT.
The lower bound is the tangent line to x² at log n, summed over p ≤ n. -/
set_option autoImplicit false
open Finset Filter Asymptotics
open scoped Topology
noncomputable section
namespace GoldbachGL.Variance

def primeSquares (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, (Real.log p)^2

theorem primeSquares_bounds (n : ℕ) :
    (Chebyshev.theta n - ((n.primeCounting : ℝ) * Real.log n - Chebyshev.theta n))
        * Real.log n ≤ primeSquares n ∧
    primeSquares n ≤ Chebyshev.theta n * Real.log n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting]
  unfold primeSquares
  constructor
  · rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
    exact sum_le_sum fun p _ => by nlinarith [sq_nonneg (Real.log p - Real.log n)]
  · rw [sum_mul]
    apply sum_le_sum
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hle))
      (Real.log_natCast_nonneg p)

theorem primeSquares_ratio :
    Tendsto (fun n : ℕ => primeSquares n / ((n : ℝ) * Real.log n)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hθ : Tendsto (fun n : ℕ => Chebyshev.theta n / n) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp ht
  have hr : Tendsto (fun n : ℕ =>
      ((n.primeCounting : ℝ) * Real.log n - Chebyshev.theta n) / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.div_apply, id_eq, Nat.floor_natCast] using
      (Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.comp ht)
  have hlo := hθ.sub hr
  rw [sub_zero] at hlo
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact Real.log_pos (by exact_mod_cast hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hθ ?_ ?_
  · filter_upwards [hpos] with n hn
    rw [← sub_div, ← mul_div_mul_right _ _ hn.ne']
    exact div_le_div_of_nonneg_right (primeSquares_bounds n).1 (by positivity)
  · filter_upwards [hpos] with n hn
    rw [← mul_div_mul_right (Chebyshev.theta n) (n:ℝ) hn.ne']
    exact div_le_div_of_nonneg_right (primeSquares_bounds n).2 (by positivity)

theorem primeSquares_asymptotic :
    primeSquares ~[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr primeSquares_ratio
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  have h := Nat.zero_lt_of_lt hn
  positivity

end GoldbachGL.Variance

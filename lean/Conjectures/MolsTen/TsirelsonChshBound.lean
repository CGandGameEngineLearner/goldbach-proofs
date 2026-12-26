import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

theorem Conjectures.MolsTen.TsirelsonChshBound : (∀ (n : ℕ) (a0 a1 b0 b1 : Fin n → ℝ), (∑ t : Fin n, a0 t ^ 2 = 1) → (∑ t : Fin n, a1 t ^ 2 = 1) → (∑ t : Fin n, b0 t ^ 2 = 1) → (∑ t : Fin n, b1 t ^ 2 = 1) → |∑ t : Fin n, (a0 t * b0 t + a0 t * b1 t + a1 t * b0 t - a1 t * b1 t)| ≤ 2 * Real.sqrt 2) := by
  intro n a b x y ha hb hx hy
  let r := Real.sqrt 2
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have h (z : ℝ) (hz : z^2 = 2) :
      z * (∑ i, (a i * x i + a i * y i + b i * x i - b i * y i)) ≤ 4 := by
    have hu (i : Fin n) : z * (a i * x i + a i * y i + b i * x i - b i * y i)
        ≤ a i ^ 2 + b i ^ 2 + x i ^ 2 + y i ^ 2 := by
      have hh := add_nonneg (sq_nonneg (z * a i - x i - y i))
        (sq_nonneg (z * b i - x i + y i))
      nlinarith only [hh,congrArg (fun t => t * (a i^2+b i^2)) hz]
    rw [mul_sum]
    have hh := sum_le_sum (s := univ) (fun i _ => hu i)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,ha,hb,hx,hy] at hh
    exact hh.trans (by norm_num)
  change abs _ ≤ 2 * r
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [h (-r) (by rwa [neg_sq]),hr]
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [h r hr,hr]

import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

theorem Conjectures.Cuts.Task5970c127cc358310ef9d66fd :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (200 : ℝ) → |Chebyshev.psi x1 - x1| < 245299e-17 * x1 := by
  intro x hx100 hx200
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hxlarge : (2 : ℝ)^100 ≤ x := by
    calc
      (2 : ℝ)^100 ≤ (Real.exp 1)^100 := by gcongr
      _ = Real.exp 100 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ x := hx100
  have hxsmall : 30000 ≤ x := le_trans (by norm_num : (30000 : ℝ) ≤ 2^100) hxlarge
  have hxpos : 0 < x := by linarith
  have hs : (2 : ℝ)^50 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    calc
      ((2 : ℝ)^50)^2 = 2^100 := by norm_num
      _ ≤ x := hxlarge
  have hlog : Real.log x ≤ 200 := by
    simpa only [Real.log_exp] using Real.log_le_log hxpos hx200
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hp : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hcoeff : Real.log x ^ 2 < 245299e-17 * Real.sqrt x * (8 * Real.pi) := by
    calc
      Real.log x ^ 2 ≤ (200 : ℝ)^2 := by gcongr
      _ < 245299e-17 * (2 : ℝ)^50 * (8 * 3) := by norm_num
      _ ≤ 245299e-17 * Real.sqrt x * (8 * Real.pi) := by gcongr
  calc
    |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) :=
      SchoenfeldRH.schoenfeld_large_of_RH riemannHypothesis x hxsmall
    _ < 245299e-17 * x := by
      apply (div_lt_iff₀ (by positivity : 0 < 8 * Real.pi)).2
      calc
        Real.sqrt x * Real.log x ^ 2
            < Real.sqrt x * (245299e-17 * Real.sqrt x * (8 * Real.pi)) :=
          mul_lt_mul_of_pos_left hcoeff (Real.sqrt_pos.2 hxpos)
        _ = 245299e-17 * (Real.sqrt x)^2 * (8 * Real.pi) := by ring
        _ = 245299e-17 * x * (8 * Real.pi) := by rw [Real.sq_sqrt hxpos.le]

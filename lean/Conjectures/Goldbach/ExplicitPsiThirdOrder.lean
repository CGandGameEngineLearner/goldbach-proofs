import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Third-order correction `ψ - θ - θ(√x)`

BKLNW (Broadbent–Kadiri–Lumley–Ng–Wilk, *Sharper bounds for the Chebyshev
function θ(x)*, Math. Comp. 90 (2021), Corollary 3.1) record that
`ψ(x) - θ(x) - θ(x^{1/2})` is of size `x^{1/3}` rather than `√x log x`. The
input is an explicit bound `θ(y) <= (1 + α) y`, and the work is the summation
over `n >= 3` together with the geometric decay of `x^{1/n}`.

This module isolates exactly that elementary step. It is the reduction that
turns an explicit `θ` bound into the `x^{1/3}` correction, so that a proof file
only has to supply the arithmetic input from the paper's tables.

The constant produced here is `(1 + α) / (1 - 2^{-1/3})`, numerically about
`4.847 (1 + α)`. It is weaker than the constant in the paper, which optimises
the dyadic summation; the exponent is the point.
-/

namespace Conjectures.Goldbach.ExplicitPsiThirdOrder_aux

open Finset

/-- Finite geometric sum on the index block `3, ..., N`. -/
theorem geom_Icc (q : ℝ) (hq : q ≠ 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 3 N, q ^ (n - 3) = (1 - q ^ (N - 2)) / (1 - q) := by
  have hIcc : Finset.Icc 3 N = Finset.Ico 3 (N + 1) := by
    rw [show N + 1 = Order.succ N from (Order.succ_eq_add_one N).symm,
      Finset.Ico_succ_right_eq_Icc]
  rw [hIcc, Finset.sum_Ico_eq_sum_range (fun k => q ^ (k - 3)) 3 (N + 1)]
  simp only [Nat.add_sub_cancel_left]
  have hsub : (N + 1) - 3 = N - 2 := by omega
  rw [hsub, geom_sum_eq hq]
  rw [div_eq_div_iff (sub_ne_zero.mpr hq) (sub_ne_zero.mpr hq.symm)]
  ring

/-- `2 ^ (-1/3) < 1`, so `1 - 2 ^ (-1/3) > 0`. -/
theorem one_sub_rpow_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
  have := Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num)
    (by norm_num : (-(1 / 3) : ℝ) < 0)
  linarith

theorem bound {α x : ℝ} (hα : 0 ≤ α) (hx : 2 ≤ x)
    (hθ : ∀ y : ℝ, 2 ≤ y → y ≤ x ^ ((1 : ℝ) / 3) → Chebyshev.theta y ≤ (1 + α) * y) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + α) * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊ with hNdef
  have hNle : (N : ℝ) ≤ Real.log x / Real.log 2 := by
    rw [hNdef]
    exact Nat.floor_le (by positivity)
  have hpsi : Chebyshev.psi x =
      Chebyshev.theta x + ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [hNdef]
    exact Chebyshev.psi_eq_theta_add_sum_theta hx
  by_cases hN2 : 2 ≤ N
  · have hsplit : ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))
        = Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
          ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
      have h := Finset.add_sum_Ioc_eq_sum_Icc
        (f := fun n : ℕ => Chebyshev.theta (x ^ ((1 : ℝ) / n))) hN2
      rw [← Finset.Icc_succ_left_eq_Ioc] at h
      exact h.symm
    have hdiff : Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x)
        = ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
      rw [hpsi, hsplit, Real.sqrt_eq_rpow]
      ring
    set q : ℝ := x ^ (-(1 / (3 * (N : ℝ)))) with hqdef
    have hq0 : 0 ≤ q := Real.rpow_nonneg hx0.le _
    have hq1 : q < 1 := by
      rw [hqdef]
      refine Real.rpow_lt_one_of_one_lt_of_neg hx1 ?_
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have : (0 : ℝ) < 3 * (N : ℝ) := by linarith
      simpa using neg_neg_of_pos (one_div_pos.mpr this)
    have hterm : ∀ n ∈ Finset.Icc 3 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤
          ((1 + α) * x ^ ((1 : ℝ) / 3)) * q ^ (n - 3) := by
      intro n hn
      obtain ⟨hn3, hnN⟩ := Finset.mem_Icc.mp hn
      have hn0 : 0 < n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hnNr : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      -- the argument of θ is at least 2
      have hy2 : 2 ≤ x ^ ((1 : ℝ) / (n : ℝ)) := by
        have hdiv : Real.log 2 ≤ Real.log x / (n : ℝ) := by
          have h1 : (n : ℝ) ≤ Real.log x / Real.log 2 := le_trans hnNr hNle
          rw [le_div_iff₀ hnpos]
          calc Real.log 2 * (n : ℝ) = (n : ℝ) * Real.log 2 := by ring
            _ ≤ (Real.log x / Real.log 2) * Real.log 2 :=
                mul_le_mul_of_nonneg_right h1 hlog2.le
            _ = Real.log x := by field_simp
        rw [Real.rpow_def_of_pos hx0]
        have h' : Real.exp (Real.log 2) ≤ Real.exp (Real.log x * (1 / (n : ℝ))) := by
          apply Real.exp_le_exp.mpr
          simpa [div_eq_mul_inv, mul_comm] using hdiv
        simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h'
      -- and at most x ^ (1/3)
      have hy3 : x ^ ((1 : ℝ) / (n : ℝ)) ≤ x ^ ((1 : ℝ) / 3) := by
        apply Real.rpow_le_rpow_of_exponent_le hx1.le
        exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hn3r
      -- geometric comparison with ratio q
      have hstep : x ^ ((1 : ℝ) / (n : ℝ)) ≤ x ^ ((1 : ℝ) / 3) * q ^ (n - 3) := by
        have hsum : (1 : ℝ) / (n : ℝ) = 1 / 3 + ((1 : ℝ) / (n : ℝ) - 1 / 3) := by ring
        rw [hsum, Real.rpow_add hx0]
        have hexp_le : (1 : ℝ) / (n : ℝ) - 1 / 3 ≤ -(((n : ℝ) - 3) / (3 * (N : ℝ))) := by
          have hden : 3 * (n : ℝ) ≤ 3 * (N : ℝ) := by linarith
          have hnum : 0 ≤ (n : ℝ) - 3 := by linarith
          have hposn : 0 < 3 * (n : ℝ) := by linarith
          have hratio : ((n : ℝ) - 3) / (3 * (N : ℝ)) ≤ ((n : ℝ) - 3) / (3 * (n : ℝ)) :=
            div_le_div_of_nonneg_left hnum hposn hden
          have heq : (1 : ℝ) / (n : ℝ) - 1 / 3 = -(((n : ℝ) - 3) / (3 * (n : ℝ))) := by
            field_simp
            ring
          rw [heq]
          linarith
        have hrpow : x ^ ((1 : ℝ) / (n : ℝ) - 1 / 3) ≤
            x ^ (-(((n : ℝ) - 3) / (3 * (N : ℝ)))) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le hexp_le
        have hqpow : x ^ (-(((n : ℝ) - 3) / (3 * (N : ℝ)))) = q ^ (n - 3) := by
          have hexp : -(((n : ℝ) - 3) / (3 * (N : ℝ))) =
              (-(1 / (3 * (N : ℝ)))) * ((n : ℝ) - 3) := by ring
          have hcast : ((n : ℝ) - 3) = ((n - 3 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hn3]
            norm_num
          rw [hexp, Real.rpow_mul hx0.le, ← hqdef, hcast, ← Real.rpow_natCast]
        calc x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / (n : ℝ) - 1 / 3)
            ≤ x ^ ((1 : ℝ) / 3) * x ^ (-(((n : ℝ) - 3) / (3 * (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hx0.le _)
          _ = x ^ ((1 : ℝ) / 3) * q ^ (n - 3) := by rw [hqpow]
      calc Chebyshev.theta (x ^ ((1 : ℝ) / n))
          ≤ (1 + α) * x ^ ((1 : ℝ) / n) := hθ _ hy2 hy3
        _ ≤ (1 + α) * (x ^ ((1 : ℝ) / 3) * q ^ (n - 3)) :=
            mul_le_mul_of_nonneg_left hstep (by linarith)
        _ = ((1 + α) * x ^ ((1 : ℝ) / 3)) * q ^ (n - 3) := by ring
    have hsum : ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))
        ≤ ((1 + α) * x ^ ((1 : ℝ) / 3)) * ∑ n ∈ Finset.Icc 3 N, q ^ (n - 3) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hgeom : ∑ n ∈ Finset.Icc 3 N, q ^ (n - 3) ≤ 1 / (1 - q) := by
      rw [geom_Icc q (ne_of_lt hq1) N]
      rw [div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - q)]
      have hqpow : 0 ≤ q ^ (N - 2) := pow_nonneg hq0 _
      linarith
    have hqle : q ≤ (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have h3N : (0 : ℝ) < 3 * (N : ℝ) := by linarith
      have h3L : (0 : ℝ) < 3 * Real.log x := by linarith
      have hkey : Real.log 2 / (3 * Real.log x) ≤ 1 / (3 * (N : ℝ)) := by
        rw [div_le_div_iff₀ h3L h3N]
        have h1 : (N : ℝ) * Real.log 2 ≤ Real.log x := by
          have h2 := hNle
          rw [le_div_iff₀ hlog2] at h2
          exact h2
        nlinarith [h1]
      calc q = Real.exp (Real.log x * (-(1 / (3 * (N : ℝ))))) := by
              rw [hqdef, Real.rpow_def_of_pos hx0]
          _ ≤ Real.exp (Real.log x * (-(Real.log 2 / (3 * Real.log x)))) := by
              apply Real.exp_le_exp.mpr
              have hneg : -(1 / (3 * (N : ℝ))) ≤ -(Real.log 2 / (3 * Real.log x)) := by
                linarith
              exact mul_le_mul_of_nonneg_left hneg hlogx.le
          _ = (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              congr 1
              field_simp
    have hbase : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(1 / 3) : ℝ) := one_sub_rpow_pos
    calc Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x)
        = ∑ n ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := hdiff
      _ ≤ ((1 + α) * x ^ ((1 : ℝ) / 3)) * ∑ n ∈ Finset.Icc 3 N, q ^ (n - 3) := hsum
      _ ≤ ((1 + α) * x ^ ((1 : ℝ) / 3)) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ ((1 + α) * x ^ ((1 : ℝ) / 3)) * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_div_le_one_div_of_le hbase (by linarith)
      _ = (1 + α) * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) := by ring
  · -- `N < 2`：求和块为空，左端不是正的
    have hdiff : Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤ 0 := by
      rw [hpsi]
      have hsum0 : ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) = 0 := by
        rw [Finset.Icc_eq_empty (by omega)]
        simp
      rw [hsum0]
      have := Chebyshev.theta_nonneg (Real.sqrt x)
      linarith
    have hbase : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(1 / 3) : ℝ) := one_sub_rpow_pos
    have hnonneg : 0 ≤ (1 + α) * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) := by
      have h1 : (0 : ℝ) ≤ 1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ)) := by positivity
      have h2 : (0 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
      have h3 : (0 : ℝ) ≤ 1 + α := by linarith
      exact mul_nonneg (mul_nonneg h3 h1) h2
    linarith

end Conjectures.Goldbach.ExplicitPsiThirdOrder_aux

/-- The third-order correction is `x^{1/3}` as soon as the prime-counting sum
`θ` obeys an explicit linear bound on `[2, x^{1/3}]`. This is the summation step
of BKLNW Corollary 3.1 with an explicit constant `(1 + α)/(1 - 2^{-1/3})`. -/
theorem Conjectures.Goldbach.ExplicitPsiThirdOrder {α x : ℝ} (hα : 0 ≤ α) (hx : 2 ≤ x)
    (hθ : ∀ y : ℝ, 2 ≤ y → y ≤ x ^ ((1 : ℝ) / 3) → Chebyshev.theta y ≤ (1 + α) * y) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + α) * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) :=
  Conjectures.Goldbach.ExplicitPsiThirdOrder_aux.bound hα hx hθ

/-- Unconditional form: Chebyshev's `θ y <= log 4 * y` supplies the input, at the
price of a larger constant. This already removes the `√x log x` term from
`Conjectures.Goldbach.ExplicitPsiSubTheta`, and it needs no table from the literature. -/
theorem Conjectures.Goldbach.ExplicitPsiThirdOrderUnconditional {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      Real.log 4 * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) := by
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
    have h := Real.log_lt_log (Real.exp_pos 1) he4
    simpa [Real.log_exp] using h
  have hbound := Conjectures.Goldbach.ExplicitPsiThirdOrder
    (α := Real.log 4 - 1) (x := x) (by linarith) hx
    (fun y hy _ => by
      have h := Chebyshev.theta_le_log4_mul_x (le_trans (by norm_num) hy)
      calc Chebyshev.theta y ≤ Real.log 4 * y := h
        _ = (1 + (Real.log 4 - 1)) * y := by ring)
  calc Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x)
      ≤ (1 + (Real.log 4 - 1)) * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) :=
        hbound
    _ = Real.log 4 * (1 / (1 - (2 : ℝ) ^ (-(1 / 3) : ℝ))) * x ^ ((1 : ℝ) / 3) := by ring

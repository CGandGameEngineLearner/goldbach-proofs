import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.PsiThirdOrderSum
import Conjectures.Goldbach.PsiThirdOrderDyadic
import Conjectures.Goldbach.ExplicitThetaInput

/-!
# Proposition 3 of BKLNW, assembled

`PsiThirdOrderSum` defines `f`, `PsiThirdOrderDyadic` proves that `u_n` decreases
from `n = 9`. This module connects the two and derives the paper's conclusion

`f x <= max (f x0) (f (2^(floor (log x0 / log 2) + 1)))`   for `x >= x0 >= 2^9`,

which is exactly Proposition 3 of Broadbent–Kadiri–Lumley–Ng–Wilk (2021).
-/

namespace Conjectures.Goldbach.PsiThirdOrderProp3_aux

open Finset

/-- `f (2^n) = 1 + u_n`: the `k = 3` term is `1` and the rest is `u_n`. -/
theorem psiThirdOrderSum_two_pow (n : ℕ) (hn : 3 ≤ n) :
    Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum ((2 : ℝ) ^ n) =
      1 + Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u n := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfloor : ⌊Real.log ((2 : ℝ) ^ n) / Real.log 2⌋₊ = n := by
    rw [Real.log_pow]
    have hdiv : ((n : ℝ) * Real.log 2) / Real.log 2 = (n : ℝ) := by field_simp
    rw [hdiv]
    simp
  rw [Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum, hfloor]
  have hterm : ∀ k ∈ Finset.Icc (3 : ℕ) n,
      ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) =
        (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3) := by
    intro k _
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul h2pos.le]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ k ∈ Finset.Icc (3 : ℕ) n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3)
      = (2 : ℝ) ^ ((n : ℝ) / 3 - (n : ℝ) / 3) +
        ∑ k ∈ Finset.Icc (4 : ℕ) n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3) := by
    have h := Finset.add_sum_Ioc_eq_sum_Icc
      (f := fun k : ℕ => (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3)) hn
    rw [← Finset.Icc_succ_left_eq_Ioc] at h
    exact h.symm
  rw [hsplit, show (n : ℝ) / 3 - (n : ℝ) / 3 = 0 by ring, Real.rpow_zero]
  rw [Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u]

end Conjectures.Goldbach.PsiThirdOrderProp3_aux

namespace Conjectures.Goldbach.PsiThirdOrderProp3_aux

/-- `u` is antitone from `9` on (one step is `u_strictAnti`). -/
theorem u_antitone {m n : ℕ} (hm : 9 ≤ m) (hmn : m ≤ n) :
    Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u n ≤
      Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
      have hk9 : 9 ≤ k := le_trans hm hk
      exact le_trans (le_of_lt (Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u_strictAnti hk9)) ih

/-- Within a dyadic block (`2^n <= a <= b < 2^(n+1)`) the function `f` decreases. -/
theorem psiThirdOrderSum_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hidx : ⌊Real.log b / Real.log 2⌋₊ = ⌊Real.log a / Real.log 2⌋₊) :
    Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum b ≤
      Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum a := by
  have ha0 : (0 : ℝ) < a := by linarith
  rw [Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum,
    Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum, hidx]
  refine Finset.sum_le_sum ?_
  intro k hk
  have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hexp : (1 : ℝ) / (k : ℝ) - 1 / 3 ≤ 0 := by
    have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3r
    linarith
  exact Real.rpow_le_rpow_of_nonpos ha0 hab hexp

/-- `f (2^n)` decreases in `n` for `n >= 9`. -/
theorem psiThirdOrderSum_two_pow_antitone {m n : ℕ} (hm : 9 ≤ m) (hmn : m ≤ n) :
    Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum ((2 : ℝ) ^ n) ≤
      Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum ((2 : ℝ) ^ m) := by
  have hn3 : 3 ≤ n := by omega
  have hm3 : 3 ≤ m := by omega
  rw [psiThirdOrderSum_two_pow n hn3, psiThirdOrderSum_two_pow m hm3]
  have := u_antitone hm hmn
  linarith

end Conjectures.Goldbach.PsiThirdOrderProp3_aux

namespace Conjectures.Goldbach.PsiThirdOrderProp3_aux

/-- Proposition 3 of BKLNW: `f` is bounded by its values at `x0` and at the next
power of two. -/
theorem psiThirdOrderSum_le_max {x0 x : ℝ} (hx0 : 2 ^ 9 ≤ x0) (hx : x0 ≤ x) :
    Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x ≤
      max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
        (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
          ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1))) := by
  set n0 : ℕ := ⌊Real.log x0 / Real.log 2⌋₊ with hn0
  have hx1 : (1 : ℝ) < x0 := lt_of_lt_of_le (by norm_num) hx0
  have hx0pos : (0 : ℝ) < x0 := by linarith
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le hx0pos hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquot0 : (0 : ℝ) ≤ Real.log x0 / Real.log 2 :=
    div_nonneg (Real.log_pos hx1).le hlog2.le
  have hn0_9 : 9 ≤ n0 := by
    rw [hn0]
    apply Nat.le_floor
    push_cast
    rw [le_div_iff₀ hlog2]
    have h9 : Real.log ((2 : ℝ) ^ 9) ≤ Real.log x0 := Real.log_le_log (by positivity) hx0
    rw [Real.log_pow] at h9
    push_cast at h9
    linarith
  have hle1 : ((n0 : ℝ)) ≤ Real.log x0 / Real.log 2 := by
    rw [hn0]
    exact Nat.floor_le hquot0
  have hlt1 : Real.log x0 / Real.log 2 < (n0 : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Real.log x0 / Real.log 2)
    rw [← hn0] at h
    exact h
  have hpow_le : (2 : ℝ) ^ n0 ≤ x0 := by
    rw [← Real.rpow_natCast (2 : ℝ) n0]
    calc (2 : ℝ) ^ ((n0 : ℝ)) ≤ (2 : ℝ) ^ (Real.log x0 / Real.log 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
      _ = x0 := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [show Real.log 2 * (Real.log x0 / Real.log 2) = Real.log x0 by field_simp]
          exact Real.exp_log hx0pos
  have hpow_lt : x0 < (2 : ℝ) ^ (n0 + 1) := by
    have h2 : x0 = (2 : ℝ) ^ (Real.log x0 / Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [show Real.log 2 * (Real.log x0 / Real.log 2) = Real.log x0 by field_simp]
      exact (Real.exp_log hx0pos).symm
    rw [h2, ← Real.rpow_natCast (2 : ℝ) (n0 + 1)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    linarith
  rcases lt_or_ge x ((2 : ℝ) ^ (n0 + 1)) with hlt | hge
  · have hidx : ⌊Real.log x / Real.log 2⌋₊ = n0 := by
      rw [Nat.floor_eq_iff (by apply div_nonneg (Real.log_pos (by linarith : (1 : ℝ) < x)).le hlog2.le)]
      constructor
      · rw [le_div_iff₀ hlog2]
        have h1 : Real.log ((2 : ℝ) ^ n0) ≤ Real.log x :=
          Real.log_le_log (by positivity) (le_trans hpow_le hx)
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith
      · rw [div_lt_iff₀ hlog2]
        have h1 : Real.log x < Real.log ((2 : ℝ) ^ (n0 + 1)) := Real.log_lt_log hxpos hlt
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith
    have hmono := psiThirdOrderSum_antitone (le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ 9) hx0) hx
      (by rw [hidx, hn0])
    exact le_trans hmono (le_max_left _ _)
  · set n : ℕ := ⌊Real.log x / Real.log 2⌋₊ with hn
    have hn_ge : n0 + 1 ≤ n := by
      rw [hn]
      apply Nat.le_floor
      push_cast
      rw [le_div_iff₀ hlog2]
      have h1 : Real.log ((2 : ℝ) ^ (n0 + 1)) ≤ Real.log x :=
        Real.log_le_log (by positivity) hge
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have hquot : (0 : ℝ) ≤ Real.log x / Real.log 2 := div_nonneg (Real.log_pos (by linarith)).le hlog2.le
    have hnn : (2 : ℝ) ^ n ≤ x := by
      have h1 : ((n : ℝ)) ≤ Real.log x / Real.log 2 := by
        rw [hn]
        exact Nat.floor_le hquot
      rw [← Real.rpow_natCast (2 : ℝ) n]
      calc (2 : ℝ) ^ ((n : ℝ)) ≤ (2 : ℝ) ^ (Real.log x / Real.log 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        _ = x := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [show Real.log 2 * (Real.log x / Real.log 2) = Real.log x by field_simp]
            exact Real.exp_log hxpos
    have hidx2 : ⌊Real.log ((2 : ℝ) ^ n) / Real.log 2⌋₊ = ⌊Real.log x / Real.log 2⌋₊ := by
      have hfl : ⌊Real.log ((2 : ℝ) ^ n) / Real.log 2⌋₊ = n := by
        rw [Real.log_pow, show ((n : ℝ) * Real.log 2) / Real.log 2 = (n : ℝ) by field_simp]
        simp
      rw [hfl, hn]
    have hstep1 : Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x ≤
        Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum ((2 : ℝ) ^ n) :=
      psiThirdOrderSum_antitone (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hnn hidx2.symm
    have hstep2 : Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum ((2 : ℝ) ^ n) ≤
        Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum ((2 : ℝ) ^ (n0 + 1)) :=
      psiThirdOrderSum_two_pow_antitone (by omega) hn_ge
    exact le_trans hstep1 (le_trans hstep2 (le_max_right _ _))

end Conjectures.Goldbach.PsiThirdOrderProp3_aux

namespace Conjectures.Goldbach.PsiThirdOrderProp3_aux

/-- Proposition 3 in its final form: the third-order correction is bounded by
`(1 + α) * max (f x0) (f (2^(floor (log x0 / log 2) + 1))) * x^(1/3)`. -/
theorem thirdOrder_le_max {α x0 x : ℝ} (hα : 0 ≤ α) (hx0 : 2 ^ 9 ≤ x0) (hx : x0 ≤ x)
    (hθ : ∀ y : ℝ, 2 ≤ y → y ≤ x ^ ((1 : ℝ) / 3) → Chebyshev.theta y ≤ (1 + α) * y) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + α) * max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
        (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
          ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1))) * x ^ ((1 : ℝ) / 3) := by
  have hx4 : 4 ≤ x := le_trans (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 9) hx0) hx
  have hx0pos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) hx4
  have h1 := Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrder_le_mul_sum hα hx4 hθ
  have h2 := psiThirdOrderSum_le_max hx0 hx
  have hfac : 0 ≤ (1 + α) * x ^ ((1 : ℝ) / 3) := by
    have := Real.rpow_nonneg hx0pos.le ((1 : ℝ) / 3)
    have : (0 : ℝ) ≤ 1 + α := by linarith
    exact mul_nonneg this (Real.rpow_nonneg hx0pos.le _)
  have h3 : (1 + α) * Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x *
        x ^ ((1 : ℝ) / 3) ≤
      (1 + α) * max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
        (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
          ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1))) * x ^ ((1 : ℝ) / 3) := by
    have hle : (1 + α) * Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x ≤
        (1 + α) * max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
          (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
            ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1))) := by
      have h1' : (0 : ℝ) ≤ 1 + α := by linarith
      exact mul_le_mul_of_nonneg_left h2 h1'
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx0pos.le _)
  linarith [h1, h3]

end Conjectures.Goldbach.PsiThirdOrderProp3_aux

namespace Conjectures.Goldbach.PsiThirdOrderProp3_aux

/-- BKLNW Corollary 3.1, in the form used by the desk: for `x >= x0 >= 2^9`,

`ψ x - θ x - θ(√x) <= (1 + α) * max (f x0) (f (2^(⌊log x0 / log 2⌋ + 1))) * x^(1/3)`

with `α = 1.93378e-8` from their Corollary 2.1 (stated here through the named
proposition `ThetaLinearFrom bklAlpha 0`). -/
theorem corThreeOne {x0 x : ℝ} (hx0 : 2 ^ 9 ≤ x0) (hx : x0 ≤ x)
    (hlinear : Conjectures.Goldbach.ExplicitThetaInput_aux.ThetaLinearFrom
      Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha 0) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha) *
        max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
          (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
            ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1))) * x ^ ((1 : ℝ) / 3) := by
  refine thirdOrder_le_max Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha_nonneg hx0 hx ?_
  intro y hy _
  exact hlinear y (by linarith)

/-- Corollary 3.1 with the constant written as a single `η`. -/
theorem corThreeOne_eta {x0 x : ℝ} (hx0 : 2 ^ 9 ≤ x0) (hx : x0 ≤ x)
    (hlinear : Conjectures.Goldbach.ExplicitThetaInput_aux.ThetaLinearFrom
      Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha 0) :
    let η : ℝ := (1 + Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha) *
      max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
        (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
          ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1)));
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤ η * x ^ ((1 : ℝ) / 3) :=
  corThreeOne hx0 hx hlinear

end Conjectures.Goldbach.PsiThirdOrderProp3_aux

namespace Conjectures.Goldbach.PsiThirdOrderProp3_aux

/-- Corollary 3.1 without the two-point maximum: the same bound with `f` replaced
by the closed-form estimate of `PsiThirdOrderSum`,

`f x <= sum_{k=3}^{8} exp (-(b * (1/3 - 1/k))) + (N - 8) * exp (-(2b/9))`,
`N = floor (log x / log 2)`,

which needs no evaluation of `f`. Every input is explicit in `b` and `N`. -/
theorem corThreeOne_explicit {b x : ℝ} (hb : 2 ≤ b) (hx : Real.exp b ≤ x)
    (hN : 9 ≤ ⌊Real.log x / Real.log 2⌋₊)
    (hlinear : Conjectures.Goldbach.ExplicitThetaInput_aux.ThetaLinearFrom
      Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha 0) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      (1 + Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha) *
        ((∑ k ∈ Finset.Icc (3 : ℕ) 8,
            Real.exp (-(b * (1 / 3 - 1 / (k : ℝ))))) +
          (((⌊Real.log x / Real.log 2⌋₊ : ℕ) : ℝ) - 8) * Real.exp (-(2 * b / 9))) *
        x ^ ((1 : ℝ) / 3) := by
  have hb4 : (4 : ℝ) ≤ Real.exp b := by
    have h2 : Real.exp 2 ≤ Real.exp b := Real.exp_le_exp.mpr hb
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have hgt := Real.exp_one_gt_two
      have hpos := Real.exp_pos (1 : ℝ)
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hx4 : 4 ≤ x := le_trans hb4 hx
  refine Conjectures.Goldbach.PsiThirdOrderSum_aux.thirdOrder_le_of_sum_bound
    Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha_nonneg (by linarith) hx4 hx hN ?_
  intro y hy _
  exact hlinear y (by linarith)

end Conjectures.Goldbach.PsiThirdOrderProp3_aux

/-- Entry point: Proposition 3 (the two-point maximum) together with the assembled
Corollary 3.1 that feeds it the published `θ` constant. -/
theorem Conjectures.Goldbach.PsiThirdOrderProp3 :
    (∀ (x0 x : ℝ), 2 ^ 9 ≤ x0 → x0 ≤ x →
        Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x ≤
          max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
            (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
              ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1)))) ∧
      (∀ (x0 x : ℝ), 2 ^ 9 ≤ x0 → x0 ≤ x →
        Conjectures.Goldbach.ExplicitThetaInput_aux.ThetaLinearFrom
            Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha 0 →
        Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
          (1 + Conjectures.Goldbach.ExplicitThetaInput_aux.bklAlpha) *
            max (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum x0)
              (Conjectures.Goldbach.PsiThirdOrderSum_aux.psiThirdOrderSum
                ((2 : ℝ) ^ (⌊Real.log x0 / Real.log 2⌋₊ + 1))) * x ^ ((1 : ℝ) / 3)) :=
  ⟨fun _ _ hx0 hx => Conjectures.Goldbach.PsiThirdOrderProp3_aux.psiThirdOrderSum_le_max hx0 hx,
    fun _ _ hx0 hx h => Conjectures.Goldbach.PsiThirdOrderProp3_aux.corThreeOne hx0 hx h⟩

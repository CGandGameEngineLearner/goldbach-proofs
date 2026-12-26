import Mathlib
import Conjectures.Bsd.ClosureHwImagePolyzDdepend

/- Logarithmic order of the image count and the
relative rate of poly_Z.  The exponential image
sandwich gives log |image| / d tending to 1.
The normalized kernel error is at most
A (1 + d) ^ n / exp (d / 2), which tends to zero
and is eventually at most exp (-d / 4), with
A (1 + d) ^ n eventually at most exp (d / 4):
the poly_Z error vanishes exponentially fast
relative to the main term.  poly_Z itself remains
a genuine input and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real Filter
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwImageLogPolyzRateAux

lemma tendsto_poly_exp (A : ℝ) (n : ℕ) (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun d : ℝ => A * (1 + d) ^ n *
      Real.exp (-(c * d))) Filter.atTop (nhds 0) := by
  have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hu : Filter.Tendsto (fun d : ℝ => c * d + c)
      Filter.atTop Filter.atTop := by
    have h := (tendsto_id.const_mul_atTop hc).atTop_add
      (tendsto_const_nhds (x := c))
    exact h
  have hcomp := hbase.comp hu
  have hconst := hcomp.const_mul (A * Real.exp c / c ^ n)
  rw [mul_zero] at hconst
  refine hconst.congr fun d => ?_
  have hcn : (c : ℝ) ^ n ≠ 0 := pow_ne_zero n hc.ne'
  have h1 : c * d + c = c * (1 + d) := by ring
  have h2 : Real.exp (-(c * d + c)) =
      Real.exp (-(c * d)) / Real.exp c := by
    rw [show -(c * d + c) = -(c * d) - c by ring, Real.exp_sub]
  show A * Real.exp c / c ^ n *
      ((c * d + c) ^ n * Real.exp (-(c * d + c))) =
    A * (1 + d) ^ n * Real.exp (-(c * d))
  have hpow : (c * d + c) ^ n = c ^ n * (1 + d) ^ n := by
    rw [h1, mul_pow]
  rw [hpow, h2]
  field_simp

lemma tendsto_log_div_add (a : ℝ) :
    Filter.Tendsto (fun d : ℝ => Real.log (a * (d + 1)) / d)
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto
      (fun d : ℝ => Real.log (d + 1) / (d + 1))
      Filter.atTop (nhds 0) := by
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Real.tendsto_log_atTop.comp
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    simp only [Function.comp_apply, id_eq]
    show Real.log (d + 1) ^ 1 * Real.exp (-Real.log (d + 1)) =
      Real.log (d + 1) / (d + 1)
    rw [pow_one, Real.exp_neg, Real.exp_log (by linarith only [hd])]
    exact (div_eq_mul_inv _ _).symm
  have hratio : Filter.Tendsto (fun d : ℝ => (d + 1) / d)
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun d : ℝ => (1 : ℝ) / d)
        Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun d : ℝ => d⁻¹) Filter.atTop
          (nhds 0) := tendsto_inv_atTop_zero
      refine h.congr fun d => ?_
      rw [one_div]
    have h2 := tendsto_const_nhds (x := (1 : ℝ)) |>.add h1
    rw [show (1:ℝ) + 0 = 1 by norm_num] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
    field_simp
  have hprod := hlog.mul hratio
  rw [zero_mul] at hprod
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, Real.log_zero, zero_div]
    exact tendsto_const_nhds
  · have hsplit : ∀ᶠ d : ℝ in Filter.atTop,
        Real.log (a * (d + 1)) / d =
          Real.log a / d + Real.log (d + 1) / d := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      rw [Real.log_mul ha (by positivity : d + 1 ≠ 0)]
      ring
    have hconst : Filter.Tendsto (fun d : ℝ => Real.log a / d)
        Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (Real.log a)
      rw [mul_zero] at h
      refine h.congr fun d => ?_
      rw [div_eq_mul_inv]
    have hmain : Filter.Tendsto
        (fun d : ℝ => Real.log (d + 1) / d)
        Filter.atTop (nhds 0) := by
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      field_simp
    have hsum := hconst.add hmain
    rw [show (0:ℝ) + 0 = 0 by norm_num] at hsum
    exact hsum.congr' (hsplit.mono fun d hd => hd.symm)

end ClosureHwImageLogPolyzRateAux

open ClosureHwImageLogPolyzRateAux in
theorem Conjectures.Bsd.ClosureHwImageLogPolyzRate :
    (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C D A : ℝ, ∃ n : ℕ, 0 < C ∧ 2 ≤ D ∧ 0 < A ∧ (∀ d : ℝ, 0 ≤ d → |Conjectures.Bsd.SeedTests.Window.Z S d| ≤ A * (1 + d) ^ n) ∧ Filter.Tendsto (fun d : ℝ => Real.log ((((Conjectures.Bsd.SeedTests.Window.patch S d).image Prod.fst).card : ℝ)) / d) Filter.atTop (nhds 1) ∧ Filter.Tendsto (fun d : ℝ => (Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d / Real.exp (d / 2) - Conjectures.Bsd.SeedTests.Window.tentMoment * (1 + Real.exp (-d)))) Filter.atTop (nhds 0) ∧ (∀ᶠ d : ℝ in Filter.atTop, |(Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) d / Real.exp (d / 2) - Conjectures.Bsd.SeedTests.Window.tentMoment * (1 + Real.exp (-d)))| ≤ Real.exp (-d / 4)) ∧ ∀ᶠ d : ℝ in Filter.atTop, A * (1 + d) ^ n ≤ Real.exp (d / 4)) := by
  intro S hKF
  obtain ⟨C, D, A, n, hC, hD2, hA, hbound, hD⟩ :=
    (Conjectures.Bsd.ClosureHwImagePolyzDdepend.1 S hKF)
  refine ⟨C, D, A, n, hC, hD2, hA, hbound, ?_, ?_, ?_, ?_⟩
  · have hlo : Filter.Tendsto
        (fun d : ℝ => (d - 1 / 2 - Real.log (80 * (d + 1))) / d)
        Filter.atTop (nhds 1) := by
      have hlog := tendsto_log_div_add 80
      have hconst : Filter.Tendsto (fun d : ℝ => (1 / 2 : ℝ) / d)
          Filter.atTop (nhds 0) := by
        have h := tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
        rw [mul_zero] at h
        refine h.congr fun d => ?_
        exact (div_eq_mul_inv _ _).symm
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hconst
        |>.sub hlog
      simp only [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      field_simp
    have hhi : Filter.Tendsto
        (fun d : ℝ => (Real.log (C / Real.log 2) + d + 1 / 2) / d)
        Filter.atTop (nhds 1) := by
      have hconst : Filter.Tendsto
          (fun d : ℝ => (Real.log (C / Real.log 2) + 1 / 2) / d)
          Filter.atTop (nhds 0) := by
        have h := tendsto_inv_atTop_zero.const_mul
          (Real.log (C / Real.log 2) + 1 / 2)
        rw [mul_zero] at h
        refine h.congr fun d => ?_
        exact (div_eq_mul_inv _ _).symm
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hconst
      rw [show (1:ℝ) + 0 = 1 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with d hd
      field_simp
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (max D 1)] with d hd
      have hdD : D ≤ d := le_trans (le_max_left D 1) hd
      have hd1 : (1 : ℝ) ≤ d := le_trans (le_max_right D 1) hd
      have hdpos : (0 : ℝ) < d := by linarith only [hd1]
      obtain ⟨hlower, -, -, -, -, -, -⟩ := hD d hdD
      have hlower_pos : (0 : ℝ) <
          Real.exp (d - 1 / 2) / (80 * (d + 1)) := by
        apply div_pos (Real.exp_pos _)
        linarith only [hd1]
      have hlog := Real.log_le_log hlower_pos hlower
      rw [Real.log_div (Real.exp_pos _).ne'
        (by linarith only [hd1] : (80 : ℝ) * (d + 1) ≠ 0),
        Real.log_exp] at hlog
      exact div_le_div_of_nonneg_right hlog hdpos.le
    · filter_upwards [eventually_ge_atTop (max D 1)] with d hd
      have hdD : D ≤ d := le_trans (le_max_left D 1) hd
      have hd1 : (1 : ℝ) ≤ d := le_trans (le_max_right D 1) hd
      have hdpos : (0 : ℝ) < d := by linarith only [hd1]
      obtain ⟨hlower, hupper, -, -, -, -, -⟩ := hD d hdD
      have hcard_pos : (0 : ℝ) <
          (((patch S d).image Prod.fst).card : ℝ) := by
        have hlower_pos : (0 : ℝ) <
            Real.exp (d - 1 / 2) / (80 * (d + 1)) := by
          apply div_pos (Real.exp_pos _)
          linarith only [hd1]
        linarith only [hlower_pos, hlower]
      have hlog := Real.log_le_log hcard_pos hupper
      have hCdiv : C / Real.log 2 ≠ 0 := by
        apply div_ne_zero hC.ne'
        exact (Real.log_pos (by norm_num)).ne'
      rw [Real.log_mul hCdiv (Real.exp_pos _).ne',
        Real.log_exp] at hlog
      have heq : Real.log (C / Real.log 2) + (d + 1 / 2) =
          Real.log (C / Real.log 2) + d + 1 / 2 := by ring
      rw [heq] at hlog
      exact div_le_div_of_nonneg_right hlog hdpos.le
  · have hbound_tendsto : Filter.Tendsto
        (fun d : ℝ => A * (1 + d) ^ n / Real.exp (d / 2))
        Filter.atTop (nhds 0) := by
      have h := tendsto_poly_exp A n (1 / 2) (by norm_num)
      refine h.congr fun d => ?_
      show A * (1 + d) ^ n * Real.exp (-(1 / 2 * d)) =
        A * (1 + d) ^ n * (Real.exp (d / 2))⁻¹
      rw [← Real.exp_neg]
      congr 2
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hbound_tendsto.neg hbound_tendsto ?_ ?_
    · filter_upwards [eventually_ge_atTop D] with d hd
      obtain ⟨-, -, -, -, -, herr, -⟩ := hD d hd
      have h := (abs_le.mp herr).1
      simpa using h
    · filter_upwards [eventually_ge_atTop D] with d hd
      obtain ⟨-, -, -, -, -, herr, -⟩ := hD d hd
      exact (abs_le.mp herr).2
  · have hpoly : ∀ᶠ d : ℝ in Filter.atTop,
        A * (1 + d) ^ n ≤ Real.exp (d / 4) := by
      have h := tendsto_poly_exp A n (1 / 4) (by norm_num)
      have hev : ∀ᶠ d : ℝ in Filter.atTop,
          A * (1 + d) ^ n * Real.exp (-(1 / 4 * d)) < 1 :=
        h.eventually (Iio_mem_nhds one_pos)
      filter_upwards [hev] with d hd
      have hmul := mul_lt_mul_of_pos_right hd
        (Real.exp_pos (d / 4))
      have heq : A * (1 + d) ^ n * Real.exp (-(1 / 4 * d)) *
            Real.exp (d / 4) = A * (1 + d) ^ n := by
        rw [show A * (1 + d) ^ n * Real.exp (-(1 / 4 * d)) *
              Real.exp (d / 4) =
            A * (1 + d) ^ n *
              (Real.exp (-(1 / 4 * d)) * Real.exp (d / 4)) by ring,
          ← Real.exp_add,
          show -(1 / 4 * d) + d / 4 = (0 : ℝ) by ring, Real.exp_zero]
        ring
      rw [heq] at hmul
      have heq2 : (1 : ℝ) * Real.exp (d / 4) = Real.exp (d / 4) := by
        ring
      linarith only [hmul, heq2]
    filter_upwards [eventually_ge_atTop D, hpoly] with d hd hdpoly
    obtain ⟨-, -, -, -, -, herr, -⟩ := hD d hd
    have hdiv : A * (1 + d) ^ n / Real.exp (d / 2) ≤
        Real.exp (d / 4) / Real.exp (d / 2) :=
      div_le_div_of_nonneg_right hdpoly (Real.exp_pos (d / 2)).le
    have heq : Real.exp (d / 4) / Real.exp (d / 2) =
        Real.exp (-d / 4) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    linarith only [herr, hdiv, heq]
  · have h := tendsto_poly_exp A n (1 / 4) (by norm_num)
    have hev : ∀ᶠ d : ℝ in Filter.atTop,
        A * (1 + d) ^ n * Real.exp (-(1 / 4 * d)) < 1 :=
      h.eventually (Iio_mem_nhds one_pos)
    filter_upwards [hev] with d hd
    have hmul := mul_lt_mul_of_pos_right hd
      (Real.exp_pos (d / 4))
    have heq : A * (1 + d) ^ n * Real.exp (-(1 / 4 * d)) *
          Real.exp (d / 4) = A * (1 + d) ^ n := by
      rw [show A * (1 + d) ^ n * Real.exp (-(1 / 4 * d)) *
            Real.exp (d / 4) =
          A * (1 + d) ^ n *
            (Real.exp (-(1 / 4 * d)) * Real.exp (d / 4)) by ring,
        ← Real.exp_add,
        show -(1 / 4 * d) + d / 4 = (0 : ℝ) by ring, Real.exp_zero]
      ring
    rw [heq] at hmul
    have heq2 : (1 : ℝ) * Real.exp (d / 4) = Real.exp (d / 4) := by
      ring
    linarith only [hmul, heq2]

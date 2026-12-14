import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
Unconditional explicit Riemann-von Mangoldt zero-count bound for N(T) when T >= 3.
High-height (100 <= T) argument adapted from Garald1/RSBounds (commit 82d7a55f, Apache-2.0)
via senamakel/schoenfeld-rh (commit 0d24a0c5) and PR 5097 (Taskf355ec8ae439e1460fa4ce50),
combined with the main-term and critical-strip assembly from PR 4914 (Cutd13e05c9a1ea668b77ce8945),
and extended down to 3 <= T < 100 via a 5-piece circle-majorant bound from norm_zetaF_le.
-/
/-
Source acknowledgements

Authors: OpenAI
Authors: Terence Tao
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Copyright (c) 2026 Gershon Bialer. All rights reserved.
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Copyright (c) 2026. All rights reserved.

Adapted from Garald1/RSBounds at commit 82d7a55f02e52cd071cd8ed800cc889a23ad3e61, through the vendored copy in senamakel/schoenfeld-rh at 0d24a0c5eac14301655ed2c65163404560e07892.
The Euler constant estimate in the high-height argument uses a trapezoidal harmonic bound at sixteen.
RSBounds and the indicated Apache-licensed sources are distributed under Apache License 2.0. See the repository LICENSE.

Ternary Goldbach project
Copyright 2026 Charlie Reams

A formalization of H. A. Helfgott's proof of the ternary Goldbach conjecture
(H. A. Helfgott, “The ternary Goldbach problem”, arXiv:1501.05438).
Canonical repository: https://github.com/calr3/ternary-goldbach

TernaryGoldbach/Prelim/PNTMertens.lean is derived from the PrimeNumberTheoremAnd
project (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), licensed under
the Apache License 2.0.

MIT License

Copyright (c) 2026 Charlie Reams and Harald Helfgott

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

The original MIT and Apache-2.0 legal notices and full adaptation history can also be read at
https://github.com/senamakel/schoenfeld-rh/tree/0d24a0c5eac14301655ed2c65163404560e07892/Vendor/Rosser/licenses
-/

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCircleMajorantDef
section
namespace TernaryGoldbach.RSBounds.BacklundCircleMajorant

noncomputable def radius : ℝ := 33 / 25

noncomputable def scalar (H L V σ : ℝ) : ℝ :=
  if 5 / 4 ≤ σ then Real.log ‖riemannZeta (σ : ℂ)‖
  else H + L / 2 * (max (1 - σ) 0 + max (-σ) 0) +
    if 0 ≤ σ ∧ σ < 1 then V else 0

noncomputable def heightLog (T : ℝ) : ℝ := Real.log (Real.log (T + radius))
noncomputable def powerLog (T : ℝ) : ℝ := Real.log ((T + radius) / (2 * Real.pi))
noncomputable def stripLog (T : ℝ) : ℝ :=
  Real.log ((T - radius) ^ 2 / ((T - radius) ^ 2 - 4))

noncomputable def majorant (T : ℝ) (z : ℂ) : ℝ :=
  scalar (heightLog T) (powerLog T) (stripLog T) z.re

end TernaryGoldbach.RSBounds.BacklundCircleMajorant
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- TernaryGoldbach.Prelim.PNTMertens
section
section EulerMaclaurin

open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring

end EulerMaclaurin

section Issue1584
open MeasureTheory Set Filter Topology

end Issue1584

namespace TernaryGoldbach.PNTMertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]

noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · have hd : Measurable (fun n : ℕ => ∑ d ∈ Ioc 0 n, (Λ d) / (d : ℝ)) := measurable_from_top
    have hn : Measurable (fun x : ℝ => ⌊x⌋₊) := by fun_prop
    have he : Measurable E₁Λ := (hd.comp hn).sub Real.measurable_log
    exact (he.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind

theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs

  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS

  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf

  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz

  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)

  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring

  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _

  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]

  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]

  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm

  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)

  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1

  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm

  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring

  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF

  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]

  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm

  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp

section
open MeasureTheory Set

namespace LogZetaInteg

private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

end LogZetaInteg
end

section
open MeasureTheory Set

end

end TernaryGoldbach.PNTMertens
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCenter
section
open Complex Filter
open scoped Topology

namespace TernaryGoldbach.RSBounds

private theorem center_factor_le {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    {z : ℂ} (hz : ‖z‖ = a) :
    ‖(1 - (a : ℂ) ^ 2)⁻¹‖ ≤
      ‖(1 - (a : ℂ))⁻¹‖ * ‖(1 - z)⁻¹‖ := by
  have h1 : 0 < 1 - a := sub_pos.mpr ha1
  have h2 : 0 < 1 - a ^ 2 := by nlinarith
  have hz1 : 0 < ‖(1 : ℂ) - z‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he : z = 1 := (sub_eq_zero.mp h).symm
    have : a = 1 := by simpa [he] using hz.symm
    linarith
  have htri : ‖(1 : ℂ) - z‖ ≤ 1 + a := by
    simpa only [norm_one, hz] using norm_sub_le (1 : ℂ) z
  have hreal1 : ‖(1 : ℂ) - (a : ℂ)‖ = 1 - a := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg h1.le]
  have hreal2 : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg h2.le]
  rw [norm_inv, norm_inv, norm_inv, hreal1, hreal2, ← mul_inv]
  apply (inv_le_inv₀ h2 (mul_pos h1 hz1)).mpr
  nlinarith [mul_le_mul_of_nonneg_left htri h1.le]

theorem zeta_norm_lower_euler_ratio {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ / ‖riemannZeta (s.re : ℂ)‖ ≤
      ‖riemannZeta s‖ := by
  have hσ : 1 < ((s.re : ℂ)).re := by simpa using hs
  have h2σ : 1 < (((2 * s.re : ℝ) : ℂ)).re := by simpa using (show 1 < 2 * s.re by linarith)
  have hprod := (riemannZeta_eulerProduct_hasProd hσ).norm.mul
    (riemannZeta_eulerProduct_hasProd hs).norm
  have hprod2 := (riemannZeta_eulerProduct_hasProd h2σ).norm
  have hfactor (p : Nat.Primes) :
      ‖(1 - (p : ℂ) ^ (-((2 * s.re : ℝ) : ℂ)))⁻¹‖ ≤
        ‖(1 - (p : ℂ) ^ (-(s.re : ℂ)))⁻¹‖ *
          ‖(1 - (p : ℂ) ^ (-s))⁻¹‖ := by
    have hp : 1 < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hp0 : 0 < (p : ℝ) := by linarith
    let a : ℝ := (p : ℝ) ^ (-s.re)
    have ha : 0 ≤ a := Real.rpow_nonneg hp0.le _
    have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
    have hpow : (p : ℂ) ^ (-(s.re : ℂ)) = (a : ℂ) := by
      simpa only [a, Complex.ofReal_neg, Complex.ofReal_natCast] using
        (Complex.ofReal_cpow hp0.le (-s.re)).symm
    have hpow2 : (p : ℂ) ^ (-((2 * s.re : ℝ) : ℂ)) = (a : ℂ) ^ 2 := by
      rw [show -((2 * s.re : ℝ) : ℂ) = -(s.re : ℂ) * (2 : ℕ) by push_cast; ring,
        Complex.cpow_mul_nat, hpow]
    have hz : ‖(p : ℂ) ^ (-s)‖ = a := by
      simpa only [a, Complex.neg_re, Complex.ofReal_natCast] using
        Complex.norm_cpow_eq_rpow_re_of_pos hp0 (-s)
    rw [hpow, hpow2]
    exact center_factor_le ha ha1 hz
  have hlim : ‖riemannZeta ((2 * s.re : ℝ) : ℂ)‖ ≤
      ‖riemannZeta (s.re : ℂ)‖ * ‖riemannZeta s‖ := by
    apply le_of_tendsto_of_tendsto' hprod2 hprod
    intro S
    exact Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hfactor p)
  have hζ : 0 < ‖riemannZeta (s.re : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ)
  exact (div_le_iff₀ hζ).mpr (by simpa only [mul_comm] using hlim)

theorem zeta_norm_lower_five_fourths_ratio (T : ℝ) :
    ‖riemannZeta ((5 / 2 : ℝ) : ℂ)‖ / ‖riemannZeta ((5 / 4 : ℝ) : ℂ)‖ ≤
      ‖riemannZeta (((5 / 4 : ℝ) : ℂ) + T * Complex.I)‖ := by
  have h := zeta_norm_lower_euler_ratio
    (s := ((5 / 4 : ℝ) : ℂ) + T * Complex.I) (by simp; norm_num)
  norm_num at h ⊢
  exact h

end TernaryGoldbach.RSBounds
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundCenterNumericsBase
section
open scoped BigOperators
open Finset MeasureTheory

namespace TernaryGoldbach.RSBounds.CenterNumerics

theorem norm_zeta_eq_tsum_rpow {σ : ℝ} (hσ : 1 < σ) :
    ‖riemannZeta (σ : ℂ)‖ = ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
  have hc : riemannZeta (σ : ℂ) =
      Complex.ofReal (∑' n : ℕ, (n : ℝ) ^ (-σ)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hσ), Complex.ofReal_tsum]
    congr 1
    funext n
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg,
      Complex.ofReal_natCast, Complex.cpow_neg, one_div]
  rw [hc, Complex.norm_of_nonneg (tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _))]

noncomputable def rpowSum (σ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (n : ℝ) ^ (-σ) + rpowSum σ (n + 1) m

theorem rpowSum_eq (σ : ℝ) (n m : ℕ) :
    rpowSum σ n m = ∑ j ∈ Finset.range m, ((j + n : ℕ) : ℝ) ^ (-σ) := by
  induction m generalizing n with
  | zero => simp [rpowSum]
  | succ m ih =>
    simp [rpowSum, Finset.sum_range_succ', ih, Nat.add_assoc, add_comm, add_left_comm]

theorem zeta_tail_upper {σ : ℝ} (hσ : 1 < σ) {N : ℕ} (hN : 0 < N) :
    ‖riemannZeta (σ : ℂ)‖ ≤
      rpowSum σ 1 N + (N : ℝ) ^ (1 - σ) / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have anti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Set.Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN'.trans_le hx) hxy (by linarith)
  have ht := anti.tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) hN')
    (fun t ht => Real.rpow_nonneg (le_of_lt (hN'.trans ht)) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hN'] at ht
  have htail : (∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-σ)) ≤
      (N : ℝ) ^ (1 - σ) / (σ - 1) := by
    convert ht using 1
    rw [show -σ + 1 = 1 - σ by ring, show σ - 1 = -(1 - σ) by ring,
      div_neg, neg_div]
  rw [norm_zeta_eq_tsum_rpow hσ, hsum.tsum_eq_zero_add]
  rw [Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add]
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := hsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + 1))
  rw [← hs1.sum_add_tsum_nat_add N, rpowSum_eq]
  exact add_le_add le_rfl htail

theorem zeta_partial_lower {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    rpowSum σ 1 N ≤ ‖riemannZeta (σ : ℂ)‖ := by
  rw [norm_zeta_eq_tsum_rpow hσ]
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := hsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + 1))
  rw [hsum.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add, rpowSum_eq]
  exact hs1.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem zeta_tail_lower {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    rpowSum σ 1 N + ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) ≤
      ‖riemannZeta (σ : ℂ)‖ := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hN' : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have anti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Set.Ici ((N + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN'.trans_le hx) hxy (by linarith)
  have ht := anti.integral_le_tsum_comp_add (N + 1) hsum
    (fun t ht => Real.rpow_nonneg (le_of_lt (hN'.trans ht)) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hN'] at ht
  have htail : ((N + 1 : ℕ) : ℝ) ^ (1 - σ) / (σ - 1) ≤
      ∑' n : ℕ, ((n + (N + 1) : ℕ) : ℝ) ^ (-σ) := by
    convert ht using 1
    rw [show -σ + 1 = 1 - σ by ring, show σ - 1 = -(1 - σ) by ring,
      div_neg, neg_div]
  rw [norm_zeta_eq_tsum_rpow hσ, hsum.tsum_eq_zero_add]
  rw [Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add]
  have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := hsum.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective (fun n : ℕ => n + 1))
  rw [← hs1.sum_add_tsum_nat_add N, rpowSum_eq]
  apply add_le_add le_rfl
  simpa only [Nat.add_assoc] using htail

theorem rpow_root_identity {n p k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ((n : ℝ) ^ (-(p : ℝ) / k)) ^ k = ((n : ℝ) ^ p)⁻¹ := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_mul_cancel₀ _ hk', Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast]

theorem root_lower {n p k D b : ℕ} (hn : 0 < n) (hk : 0 < k) (hD : 0 < D)
    (hb : b ^ k * n ^ p ≤ D ^ k) :
    (b : ℝ) / D ≤ (n : ℝ) ^ (-(p : ℝ) / k) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hk.ne').mp
  rw [div_pow, rpow_root_identity hn hk]
  have hn' : 0 < (n : ℝ) ^ p := pow_pos (by exact_mod_cast hn) _
  have hD' : 0 < (D : ℝ) ^ k := pow_pos (by exact_mod_cast hD) _
  rw [div_le_iff₀ hD', le_inv_mul_iff₀ hn']
  exact_mod_cast (by simpa [mul_comm] using hb : n ^ p * b ^ k ≤ D ^ k)

theorem root_upper {n p k D b : ℕ} (hn : 0 < n) (hk : 0 < k) (hD : 0 < D)
    (hb : D ^ k ≤ b ^ k * n ^ p) :
    (n : ℝ) ^ (-(p : ℝ) / k) ≤ (b : ℝ) / D := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity) hk.ne').mp
  rw [div_pow, rpow_root_identity hn hk]
  have hn' : 0 < (n : ℝ) ^ p := pow_pos (by exact_mod_cast hn) _
  have hD' : 0 < (D : ℝ) ^ k := pow_pos (by exact_mod_cast hD) _
  rw [le_div_iff₀ hD', inv_mul_le_iff₀ hn']
  exact_mod_cast (by simpa [mul_comm] using hb : D ^ k ≤ n ^ p * b ^ k)

def rootCheck (p k D n : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => decide (b ^ k * n ^ p ≤ D ^ k ∧ D ^ k ≤ (b + 1) ^ k * n ^ p) &&
      rootCheck p k D (n + 1) bs

theorem rootCheck_sound {p k D n : ℕ} (hn : 0 < n) (hk : 0 < k) (hD : 0 < D)
    {bs : List ℕ} (hc : rootCheck p k D n bs = true) :
    (bs.sum : ℝ) / D ≤ rpowSum ((p : ℝ) / k) n bs.length ∧
    rpowSum ((p : ℝ) / k) n bs.length ≤ ((bs.sum + bs.length : ℕ) : ℝ) / D := by
  induction bs generalizing n with
  | nil => simp [rpowSum]
  | cons b bs ih =>
    simp only [rootCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hl, hu⟩ := ih (by omega) hc.2
    have hbl := root_lower hn hk hD hc.1.1
    have hbu := root_upper hn hk hD hc.1.2
    simp only [List.sum_cons, List.length_cons, rpowSum, Nat.cast_add, Nat.cast_one]
    rw [neg_div] at hbl hbu
    simp only [Nat.cast_add, Nat.cast_one, add_div] at hbu hu ⊢
    constructor <;> linarith

end TernaryGoldbach.RSBounds.CenterNumerics
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundRightArc
section
open Real Complex Set Filter MeasureTheory Finset ArithmeticFunction
open scoped Topology BigOperators

namespace TernaryGoldbach.RSBounds.BacklundRightArc

noncomputable def logZeta (σ : ℝ) : ℝ := Real.log ‖riemannZeta (σ : ℂ)‖
noncomputable def logCoeff (n : ℕ) : ℝ := Λ n / Real.log n

lemma logCoeff_nonneg (n : ℕ) : 0 ≤ logCoeff n :=
  div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)

lemma logCoeff_le_one (n : ℕ) : logCoeff n ≤ 1 := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> norm_num [logCoeff]
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact (div_le_one hl).mpr vonMangoldt_le_log

lemma summable_logCoeff {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => logCoeff n * (n : ℝ) ^ (-σ)) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (logCoeff_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => ?_) (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith))
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (logCoeff_le_one n)

lemma logZeta_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    logZeta σ = ∑' n : ℕ, logCoeff n * (n : ℝ) ^ (-σ) := by
  have he : riemannZeta (σ : ℂ) = ((riemannZeta (σ : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [riemannZeta_im_eq_zero_of_one_lt hσ]
  unfold logZeta
  rw [he, Complex.norm_of_nonneg (riemannZeta_re_pos_of_one_lt hσ).le,
    TernaryGoldbach.PNTMertens.log_zeta_eq_sum σ hσ]
  apply tsum_congr
  intro n
  rw [logCoeff, Real.rpow_neg (Nat.cast_nonneg n)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma logZeta_nonneg {σ : ℝ} (hσ : 1 < σ) : 0 ≤ logZeta σ := by
  rw [logZeta_eq_tsum hσ]
  exact tsum_nonneg (fun n => mul_nonneg (logCoeff_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

lemma convexOn_logZeta : ConvexOn ℝ (Ioi 1) logZeta := by
  refine ⟨convex_Ioi 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 1 < a • x + b • y := (convex_Ioi 1) hx hy ha hb hab
  rw [logZeta_eq_tsum hx, logZeta_eq_tsum hy, logZeta_eq_tsum hz]
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((summable_logCoeff hx).mul_left a) ((summable_logCoeff hy).mul_left b)]
  apply (summable_logCoeff hz).tsum_le_tsum _
    (((summable_logCoeff hx).mul_left a).add ((summable_logCoeff hy).mul_left b))
  intro n
  by_cases hn : n = 0
  · simp [hn, logCoeff]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh := convexOn_exp.2 (mem_univ (-x * Real.log n))
    (mem_univ (-y * Real.log n)) ha hb hab
  simp only [smul_eq_mul] at hh ⊢
  rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
  have he : Real.log (n : ℝ) * -(a * x + b * y) =
      a * (-x * Real.log n) + b * (-y * Real.log n) := by ring
  rw [he, show Real.log (n : ℝ) * -x = -x * Real.log n by ring,
    show Real.log (n : ℝ) * -y = -y * Real.log n by ring]
  have hm := mul_le_mul_of_nonneg_left hh (logCoeff_nonneg n)
  nlinarith [hm]

lemma antitoneOn_logZeta : AntitoneOn logZeta (Ioi 1) := by
  intro x hx y hy hxy
  rw [logZeta_eq_tsum hx, logZeta_eq_tsum hy]
  apply (summable_logCoeff hy).tsum_le_tsum _ (summable_logCoeff hx)
  intro n
  by_cases hn : n = 0
  · simp [hn, logCoeff]
  apply mul_le_mul_of_nonneg_left _ (logCoeff_nonneg n)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) (by linarith)

lemma continuousOn_logZeta : ContinuousOn logZeta (Ioi 1) := by
  intro σ hσ
  change 1 < σ at hσ
  unfold logZeta
  apply ContinuousWithinAt.log
  · apply ContinuousWithinAt.norm
    exact ((differentiableAt_riemannZeta (by
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.ofReal_re, Complex.one_re] at hh
      linarith [hσ])).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · exact norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))

noncomputable def arcFunction (θ : ℝ) : ℝ := logZeta (5 / 4 + (33 / 25) * Real.cos θ)

lemma arc_sigma_gt_one {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    1 < 5 / 4 + (33 / 25) * Real.cos θ := by
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  linarith

lemma convexOn_arcFunction : ConvexOn ℝ (Icc 0 (Real.pi / 2)) arcFunction := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Icc 0 (Real.pi / 2) := (convex_Icc _ _) hx hy ha hb hab
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith [hx.1, hx.2, Real.pi_pos])
    (show y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith [hy.1, hy.2, Real.pi_pos])
    ha hb hab
  have hsx := arc_sigma_gt_one hx
  have hsy := arc_sigma_gt_one hy
  have hsz := arc_sigma_gt_one hz
  have hsmix : 1 < a * (5 / 4 + (33 / 25) * Real.cos x) +
      b * (5 / 4 + (33 / 25) * Real.cos y) := by
    exact (convex_Ioi (1 : ℝ)) hsx hsy ha hb hab
  have hsm : a * (5 / 4 + (33 / 25) * Real.cos x) +
      b * (5 / 4 + (33 / 25) * Real.cos y) ≤
      5 / 4 + (33 / 25) * Real.cos (a • x + b • y) := by
    simp only [smul_eq_mul] at hc ⊢
    nlinarith
  have ha1 := antitoneOn_logZeta hsmix hsz hsm
  have ha2 := convexOn_logZeta.2 hsx hsy ha hb hab
  exact ha1.trans ha2

lemma continuousOn_arcFunction : ContinuousOn arcFunction (Icc 0 (Real.pi / 2)) :=
  continuousOn_logZeta.comp (by fun_prop) (fun _ hx => arc_sigma_gt_one hx)

lemma integral_unit_le_trapezoid {f : ℝ → ℝ} {a : ℝ}
    (hf : ConvexOn ℝ (Icc a (a + 1)) f) (hc : ContinuousOn f (Icc a (a + 1))) :
    (∫ x in a..a + 1, f x) ≤ (f a + f (a + 1)) / 2 := by
  let L : ℝ → ℝ := fun x => (a + 1 - x) * f a + (x - a) * f (a + 1)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hpoint : ∀ x ∈ Icc a (a + 1), f x ≤ L x := by
    intro x hx
    have hh := hf.2 (show a ∈ Icc a (a + 1) by constructor <;> linarith)
      (show a + 1 ∈ Icc a (a + 1) by constructor <;> linarith)
      (show 0 ≤ a + 1 - x by linarith [hx.2]) (show 0 ≤ x - a by linarith [hx.1])
      (show (a + 1 - x) + (x - a) = 1 by ring)
    simpa only [smul_eq_mul, show (a + 1 - x) * a + (x - a) * (a + 1) = x by ring] using hh
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
    (hc.intervalIntegrable_of_Icc (by linarith)) (hL.intervalIntegrable a (a + 1)) hpoint
  have he : (∫ x in a..a + 1, L x) = (f a + f (a + 1)) / 2 := by
    dsimp [L]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      integral_id]
    simp only [smul_eq_mul]
    ring
  exact hi.trans_eq he

lemma integral_nat_le_trapezoids {f : ℝ → ℝ} {N : ℕ}
    (hf : ConvexOn ℝ (Icc 0 (N : ℝ)) f) (hc : ContinuousOn f (Icc 0 (N : ℝ))) :
    (∫ x in (0 : ℝ)..N, f x) ≤
      ∑ i ∈ Finset.range N, (f i + f ((i : ℝ) + 1)) / 2 := by
  have hi (i : ℕ) (hi : i < N) : Icc (i : ℝ) (i + 1) ⊆ Icc 0 (N : ℝ) := by
    apply Set.Icc_subset_Icc (Nat.cast_nonneg i)
    exact_mod_cast (show i + 1 ≤ N by omega)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun i : ℕ => (i : ℝ)) (n := N) (fun i hi' =>
      (hc.mono (by simpa only [Nat.cast_add, Nat.cast_one] using hi i hi')).intervalIntegrable_of_Icc
        (by exact_mod_cast Nat.le_succ i))
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i hi'
  simpa only [Nat.cast_add, Nat.cast_one] using integral_unit_le_trapezoid
    (hf.subset (hi i (Finset.mem_range.mp hi')) (convex_Icc _ _))
    (hc.mono (hi i (Finset.mem_range.mp hi')))

lemma right_arc_le_samples :
    (∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi) ≤
      (∑ i ∈ Finset.range 16,
        (arcFunction (Real.pi / 32 * i) + arcFunction (Real.pi / 32 * ((i : ℝ) + 1))) / 2) / 64 := by
  let F : ℝ → ℝ := fun x => arcFunction (Real.pi / 32 * x)
  have hmem {x : ℝ} (hx : x ∈ Icc 0 (16 : ℝ)) : Real.pi / 32 * x ∈ Icc 0 (Real.pi / 2) := by
    rcases hx with ⟨hx0, hx16⟩
    constructor
    · exact mul_nonneg (by positivity) hx0
    · nlinarith [mul_le_mul_of_nonneg_left hx16 Real.pi_pos.le]
  have hF : ConvexOn ℝ (Icc 0 (16 : ℝ)) F := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hh := convexOn_arcFunction.2 (hmem hx) (hmem hy) ha hb hab
    simpa only [F, smul_eq_mul, mul_add, mul_assoc, mul_left_comm] using hh
  have hc : ContinuousOn F (Icc 0 (16 : ℝ)) :=
    continuousOn_arcFunction.comp (by fun_prop) (fun _ hx => hmem hx)
  have hi := integral_nat_le_trapezoids (N := 16) hF hc
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 16) arcFunction (Real.pi / 32)
  norm_num only [smul_eq_mul, mul_zero, show Real.pi / 32 * 16 = Real.pi / 2 by ring] at he
  rw [← he]
  have hh := div_le_div_of_nonneg_right hi (show (0 : ℝ) ≤ 64 by norm_num)
  convert hh using 1 <;> dsimp [F] <;> field_simp [Real.pi_ne_zero] <;> ring

end TernaryGoldbach.RSBounds.BacklundRightArc
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaBaseline
section
open Complex Real
open scoped ComplexConjugate

namespace TernaryGoldbach.RSBounds.BacklundGammaBaseline

theorem norm_Gamma_one_sub_mul_I (t : ℝ) :
    ‖Complex.Gamma (1 - (t : ℂ) * I)‖ = ‖Complex.Gamma (1 + (t : ℂ) * I)‖ := by
  have he : 1 - (t : ℂ) * I = conj (1 + (t : ℂ) * I) := by simp [sub_eq_add_neg]
  rw [he, Complex.Gamma_conj, norm_conj]

theorem norm_Gamma_one_add_mul_I_sq {t : ℝ} (ht : 0 < t) :
    ‖Complex.Gamma (1 + (t : ℂ) * I)‖ ^ 2 =
      Real.pi * t / Real.sinh (Real.pi * t) := by
  have htC : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') I_ne_zero
  have hs : 0 < Real.sinh (Real.pi * t) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * I))‖ = Real.sinh (Real.pi * t) := by
    have he : (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [he, Complex.sin_mul_I, ← Complex.ofReal_sinh (Real.pi * t), norm_mul,
      norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hr := congrArg norm (Complex.Gamma_mul_Gamma_one_sub ((t : ℂ) * I))
  rw [norm_mul, norm_div, norm_Gamma_one_sub_mul_I, hsin] at hr
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [Real.pi_pos.le]
  rw [hpi] at hr
  have hc := congrArg norm (Complex.Gamma_add_one ((t : ℂ) * I) htC)
  rw [norm_mul, norm_mul] at hc
  have harg : (t : ℂ) * I + 1 = 1 + (t : ℂ) * I := add_comm _ _
  rw [harg] at hc
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_I, mul_one] at hc
  calc
    _ = t * (‖Complex.Gamma ((t : ℂ) * I)‖ * ‖Complex.Gamma (1 + (t : ℂ) * I)‖) := by
      rw [pow_two, hc]
      ring
    _ = t * (Real.pi / Real.sinh (Real.pi * t)) := by rw [hr]
    _ = _ := by ring

end TernaryGoldbach.RSBounds.BacklundGammaBaseline
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundFunctionalMultiplier
section
open Complex Real
open scoped ComplexConjugate

namespace TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier

noncomputable def multiplier (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
    Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)

theorem functional_equation {s : ℂ} (hs : s.im ≠ 0) :
    riemannZeta s = multiplier s * riemannZeta (1 - s) := by
  have hn : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
    intro n he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im, Complex.one_im, Complex.neg_im, Complex.natCast_im,
      neg_zero, zero_sub] at hh
    exact hs (neg_eq_zero.mp hh)
  have hone : 1 - s ≠ 1 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.sub_im, Complex.one_im, zero_sub] at hh
    exact hs (neg_eq_zero.mp hh)
  have hh := riemannZeta_one_sub hn hone
  simpa [multiplier, sub_sub_cancel] using hh

end TernaryGoldbach.RSBounds.BacklundFunctionalMultiplier
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundHyperbolicFactor
section
open Real

namespace TernaryGoldbach.RSBounds.BacklundHyperbolicFactor

theorem exp_neg_pi_mul_le {t : ℝ} (ht : 50 ≤ t) :
    Real.exp (-Real.pi * t) ≤ 1 / (8 * t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hp := Real.pow_div_factorial_le_exp (Real.pi * t) (by positivity : 0 ≤ Real.pi * t) 3
  norm_num at hp
  have hcub : (3 * t) ^ 3 ≤ (Real.pi * t) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (Real.pi_gt_three).le ht0.le
  have hbig : 8 * t ^ 2 ≤ (Real.pi * t) ^ 3 / 6 := by
    have hh := mul_nonneg (by linarith : 0 ≤ t - 2) (sq_nonneg t)
    nlinarith
  have hexp : 8 * t ^ 2 ≤ Real.exp (Real.pi * t) := hbig.trans hp
  have he : -Real.pi * t = -(Real.pi * t) := by ring
  rw [he, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hexp

theorem sqrt_ratio_le_exp {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.sqrt ((1 + q) / (1 - q)) ≤ Real.exp (2 * q) := by
  have hd : 0 < 1 - q := by linarith
  have hr : (1 + q) / (1 - q) ≤ 1 + 4 * q := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg hq0 (by linarith : 0 ≤ 1 / 2 - q)]
  have he : 1 + 4 * q ≤ Real.exp (4 * q) := by
    linarith [Real.add_one_le_exp (4 * q)]
  have heq : Real.exp (4 * q) = Real.exp (2 * q) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hs : Real.sqrt ((1 + q) / (1 - q)) ^ 2 = (1 + q) / (1 - q) :=
    Real.sq_sqrt (by positivity)
  rw [heq] at he
  nlinarith [Real.sqrt_nonneg ((1 + q) / (1 - q)), Real.exp_pos (2 * q)]

theorem sqrt_exp_ratio_le {t : ℝ} (ht : 50 ≤ t) :
    Real.sqrt ((1 + Real.exp (-Real.pi * t)) / (1 - Real.exp (-Real.pi * t))) ≤
      Real.exp (1 / (4 * t ^ 2)) := by
  have ht0 : 0 < t := by linarith
  have hq := exp_neg_pi_mul_le ht
  have hu : 1 / (8 * t ^ 2) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb := sqrt_ratio_le_exp (Real.exp_pos _).le (hq.trans hu)
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  calc
    2 * Real.exp (-Real.pi * t) ≤ 2 * (1 / (8 * t ^ 2)) := by gcongr
    _ = 1 / (4 * t ^ 2) := by ring

end TernaryGoldbach.RSBounds.BacklundHyperbolicFactor
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.GaussSeries
section
namespace GammaSolution

open Complex

noncomputable def gaussTerm (s : ℂ) (k : ℕ) : ℂ := ((k : ℂ) + 1)⁻¹ - ((k : ℂ) + s)⁻¹

theorem gaussTerm_eq {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (k : ℕ) :
    gaussTerm s k = (s - 1) / (((k : ℂ) + 1) * ((k : ℂ) + s)) := by
  have h1 : ((k : ℂ) + 1) ≠ 0 := by
    intro h
    have : ((k : ℝ) + 1) = 0 := by exact_mod_cast congrArg Complex.re h
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have h2 : ((k : ℂ) + s) ≠ 0 := fun h ↦ hs k (by linear_combination h)
  simp only [gaussTerm]
  field_simp
  ring

theorem summable_gaussTerm {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) : Summable (gaussTerm s) := by

  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖s‖)
  have hcomp : Summable (fun k : ℕ ↦ 2 * ‖s - 1‖ / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * ‖s - 1‖)
  refine Summable.of_norm_bounded_eventually_nat hcomp ?_
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with k hk
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hk
  have hks : 2 * ‖s‖ < (k : ℝ) := lt_of_lt_of_le hN hkN

  have hlow : (k : ℝ) / 2 ≤ ‖(k : ℂ) + s‖ := by
    have h := norm_sub_norm_le ((k : ℂ)) (-s)
    simp only [norm_neg, sub_neg_eq_add] at h
    have hkabs : ‖((k : ℕ) : ℂ)‖ = (k : ℝ) := by
      simp
    rw [hkabs] at h
    linarith
  have hpos : (0 : ℝ) < (k : ℝ) := by linarith
  rw [gaussTerm_eq hs k, norm_div, norm_mul]
  have hk1n : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hk1n]
  have hs1 : (0 : ℝ) ≤ ‖s - 1‖ := norm_nonneg _
  have hnormpos : (0 : ℝ) < ‖(k : ℂ) + s‖ := by linarith
  have hden1 : (0 : ℝ) < ((k : ℝ) + 1) * ‖(k : ℂ) + s‖ :=
    mul_pos (by linarith) hnormpos
  have hden2 : (0 : ℝ) < (k : ℝ) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]

  have hmul : ((k : ℝ) + 1) * ((k : ℝ) / 2) ≤ ((k : ℝ) + 1) * ‖(k : ℂ) + s‖ :=
    mul_le_mul_of_nonneg_left hlow (by linarith)
  nlinarith [hmul, hs1, hk1, hpos]

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.Recurrence
section
namespace GammaSolution

open Complex

noncomputable def gaussSum (s : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' k, gaussTerm s k

theorem hasSum_sub_succ {F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {f : ℕ → F}
    (hsum : Summable fun k ↦ f k - f (k + 1))
    (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    HasSum (fun k ↦ f k - f (k + 1)) (f 0) := by
  have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, (f i - f (i + 1)) = f 0 - f n :=
    fun n ↦ Finset.sum_range_sub' f n
  have h1 := hsum.hasSum.tendsto_sum_nat
  simp only [hpart] at h1
  have h2 : Filter.Tendsto (fun n : ℕ ↦ f 0 - f n) Filter.atTop (nhds (f 0)) := by
    simpa using tendsto_const_nhds.sub hlim
  rw [← tendsto_nhds_unique h1 h2]
  exact hsum.hasSum

theorem tendsto_inv_natCast_add (s : ℂ) :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℂ) + s)⁻¹) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  refine Filter.Tendsto.inv_tendsto_atTop ?_
  refine Filter.tendsto_atTop_mono (fun k ↦ ?_)
    (Filter.tendsto_atTop_add_const_right _ (-‖s‖) tendsto_natCast_atTop_atTop)
  have h := norm_sub_norm_le ((k : ℂ)) (-s)
  simp only [norm_neg, sub_neg_eq_add] at h
  rw [Complex.norm_natCast] at h
  exact (by linarith : (k : ℝ) + -‖s‖ ≤ ‖(k : ℂ) + s‖)

theorem gaussSum_add_one {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    gaussSum (s + 1) = gaussSum s + s⁻¹ := by
  have hs' : ∀ n : ℕ, s + 1 ≠ -n := fun n h ↦
    hs (n + 1) (by push_cast at h ⊢; linear_combination h)
  set f : ℕ → ℂ := fun k ↦ ((k : ℂ) + s)⁻¹ with hf
  have hdiff : ∀ k : ℕ, gaussTerm (s + 1) k - gaussTerm s k = f k - f (k + 1) := by
    intro k
    simp only [gaussTerm, hf]
    push_cast
    ring
  have hsub : Summable (fun k ↦ f k - f (k + 1)) := by
    have h := (summable_gaussTerm hs').sub (summable_gaussTerm hs)
    simpa only [hdiff] using h
  have htel := hasSum_sub_succ hsub (tendsto_inv_natCast_add s)
  have hHS : HasSum (fun k ↦ gaussTerm (s + 1) k - gaussTerm s k)
      ((∑' k, gaussTerm (s + 1) k) - ∑' k, gaussTerm s k) :=
    (summable_gaussTerm hs').hasSum.sub (summable_gaussTerm hs).hasSum
  have hHS' : HasSum (fun k ↦ gaussTerm (s + 1) k - gaussTerm s k) (f 0) := by
    simpa only [hdiff] using htel
  have hkey := hHS.unique hHS'
  have hf0 : f 0 = s⁻¹ := by simp [hf]
  rw [hf0] at hkey
  simp only [gaussSum]
  linear_combination hkey

@[simp]
theorem gaussTerm_one (k : ℕ) : gaussTerm 1 k = 0 := by simp [gaussTerm]

theorem gaussSum_one : gaussSum 1 = -(Real.eulerMascheroniConstant : ℂ) := by
  simp [gaussSum]

theorem gaussSum_nat_add_one (n : ℕ) :
    gaussSum ((n : ℂ) + 1)
      = -(Real.eulerMascheroniConstant : ℂ) + ((harmonic n : ℚ) : ℂ) := by
  induction n with
  | zero => simpa using gaussSum_one
  | succ n ih =>
    have hne : ∀ m : ℕ, ((n : ℂ) + 1) ≠ -(m : ℂ) := by
      intro m h
      have hre : (n : ℝ) + 1 = -(m : ℝ) := by exact_mod_cast congrArg Complex.re h
      have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hstep : gaussSum (((n : ℂ) + 1) + 1) = gaussSum ((n : ℂ) + 1) + ((n : ℂ) + 1)⁻¹ :=
      gaussSum_add_one hne
    have hcast : (((n : ℕ) + 1 : ℕ) : ℂ) + 1 = ((n : ℂ) + 1) + 1 := by push_cast; ring
    rw [hcast, hstep, ih, harmonic_succ]
    push_cast
    ring

theorem digamma_eq_gaussSum_nat_add_one (n : ℕ) :
    Complex.digamma ((n : ℂ) + 1) = gaussSum ((n : ℂ) + 1) := by
  rw [Complex.digamma_nat_add_one n, gaussSum_nat_add_one n]
  ring

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.RealAsymptotic
section
namespace GammaSolution

open Real Set

theorem differentiableAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (fun t ↦ Real.log (Real.Gamma t)) x := by
  have hΓ : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma (fun m ↦ by
      intro hcon
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [hcon] at hx
      linarith)
  exact (Real.differentiableAt_log (Real.Gamma_pos_of_pos hx).ne').comp x hΓ

theorem log_Gamma_add_one_sub {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) = Real.log x := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

theorem deriv_log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1)
      = deriv (fun t ↦ Real.log (Real.Gamma t)) x + 1 / x := by
  have hpos : {t : ℝ | 0 < t} ∈ nhds x :=
    (isOpen_lt continuous_const continuous_id).mem_nhds hx
  have hEq : (fun t : ℝ ↦ Real.log t + Real.log (Real.Gamma t))
      =ᶠ[nhds x] (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1))) := by
    filter_upwards [hpos] with t ht
    rw [Real.Gamma_add_one (ne_of_gt ht), Real.log_mul (ne_of_gt ht)
      (Real.Gamma_pos_of_pos ht).ne']

  have hL : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1)))
      (deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1)) x := by
    have hshift : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hout := (differentiableAt_log_Gamma (by linarith : (0:ℝ) < x + 1)).hasDerivAt
    simpa [Function.comp_def] using hout.comp x hshift

  have hR : HasDerivAt (fun t : ℝ ↦ Real.log t + Real.log (Real.Gamma t))
      (x⁻¹ + deriv (fun t ↦ Real.log (Real.Gamma t)) x) x :=
    (Real.hasDerivAt_log hx.ne').add (differentiableAt_log_Gamma hx).hasDerivAt
  have hLR : HasDerivAt (fun t : ℝ ↦ Real.log t + Real.log (Real.Gamma t))
      (deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1)) x := hL.congr_of_eventuallyEq hEq
  have := hLR.unique hR
  rw [this, one_div]
  ring

theorem monotoneOn_deriv_log_Gamma :
    MonotoneOn (deriv (fun t ↦ Real.log (Real.Gamma t))) (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv (fun _ hx ↦ differentiableAt_log_Gamma hx)

theorem deriv_log_Gamma_le_log_le {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ Real.log (Real.Gamma t)) x ≤ Real.log x ∧
      Real.log x ≤ deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1) := by
  have hsub : Icc x (x + 1) ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hx ht.1
  have hcont : ContinuousOn (fun t ↦ Real.log (Real.Gamma t)) (Icc x (x + 1)) := fun t ht ↦
    (differentiableAt_log_Gamma (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcs⟩ :=
    exists_deriv_eq_slope (fun t ↦ Real.log (Real.Gamma t)) (by linarith) hcont
      (fun t ht ↦ (differentiableAt_log_Gamma (lt_trans hx ht.1)).differentiableWithinAt)
  have hslope : (Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x)) / (x + 1 - x)
      = Real.log x := by
    rw [add_sub_cancel_left, div_one, log_Gamma_add_one_sub hx]
  rw [hslope] at hcs
  have hcpos : (0 : ℝ) < c := lt_trans hx hc.1
  have h1 : deriv (fun t ↦ Real.log (Real.Gamma t)) x ≤ Real.log x := by
    rw [← hcs]
    exact monotoneOn_deriv_log_Gamma (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hcpos) hc.1.le
  have h2 : Real.log x ≤ deriv (fun t ↦ Real.log (Real.Gamma t)) (x + 1) := by
    rw [← hcs]
    exact monotoneOn_deriv_log_Gamma (Set.mem_Ioi.mpr hcpos)
      (Set.mem_Ioi.mpr (by linarith)) hc.2.le
  exact ⟨h1, h2⟩

theorem abs_deriv_log_Gamma_sub_log_le {x : ℝ} (hx : 0 < x) :
    |deriv (fun t ↦ Real.log (Real.Gamma t)) x - Real.log x| ≤ 1 / x := by
  obtain ⟨hle, hge⟩ := deriv_log_Gamma_le_log_le hx
  rw [deriv_log_Gamma_add_one hx] at hge
  rw [abs_le]
  constructor <;> linarith

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.IEANTNGamma.ComplexToReal
section
namespace GammaSolution

open Complex

theorem hasDerivAt_complex_of_real {f : ℂ → ℂ} {g : ℝ → ℝ} {g' s : ℝ}
    (hf : DifferentiableAt ℂ f s) (hg : HasDerivAt g g' s) (hfg : ∀ s : ℝ, f ↑s = ↑(g s)) :
    HasDerivAt f ↑g' s := by
  refine HasDerivAt.congr_deriv hf.hasDerivAt ?_
  rw [← (funext hfg ▸ hf.hasDerivAt.comp_ofReal.deriv :)]
  exact hg.ofReal_comp.deriv

theorem ofReal_ne_neg_natCast {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
  intro h
  have hx' : x = -(m : ℝ) := by exact_mod_cast h
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

theorem differentiableAt_real_Gamma {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma (fun m ↦ by
    intro hcon
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [hcon] at hx
    linarith)

theorem hasDerivAt_Gamma_ofReal {x : ℝ} (hx : 0 < x) :
    HasDerivAt Complex.Gamma ((deriv Real.Gamma x : ℝ) : ℂ) (x : ℂ) :=
  hasDerivAt_complex_of_real
    (Complex.differentiableAt_Gamma _ (ofReal_ne_neg_natCast hx))
    (differentiableAt_real_Gamma hx).hasDerivAt
    Complex.Gamma_ofReal

theorem deriv_log_Gamma_eq {x : ℝ} (hx : 0 < x) :
    deriv (fun t ↦ Real.log (Real.Gamma t)) x = deriv Real.Gamma x / Real.Gamma x := by
  have hpos := Real.Gamma_pos_of_pos hx
  have h := (Real.hasDerivAt_log hpos.ne').comp x (differentiableAt_real_Gamma hx).hasDerivAt
  simp only [Function.comp_def] at h
  rw [h.deriv]
  ring

theorem digamma_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv (fun t ↦ Real.log (Real.Gamma t)) x : ℝ) : ℂ) := by
  have hpos := Real.Gamma_pos_of_pos hx
  rw [Complex.digamma_def, logDeriv_apply, (hasDerivAt_Gamma_ofReal hx).deriv,
    Complex.Gamma_ofReal, deriv_log_Gamma_eq hx]
  push_cast
  ring

end GammaSolution
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

import Mathlib
import Conjectures.Bsd.ClosureHwPairBoolBtSplit
import Conjectures.Bsd.ClosureHwSqrtpQuarterInterface
import Conjectures.Bsd.ClosureHwMomentQuarterSpan

/- Source decomposition of the sqrt p factor in the
reward coefficient.  The gap is 2 k logp, so
exp (gap / 4) is (sqrt p) ^ k, exp (gap / 2) is
p ^ k, logp is gap / (2 k) and sqrt p itself is
exp (gap / (4 k)): the factor is half the span
exponent.  Numeric bounds on log 2 sandwich the
coefficient between constant multiples of C sqrt p,
the true-slot decay is inverse to (sqrt p) ^ (2 k),
and false-slot half-span ratios lie between
1 / sqrt p and sqrt p.  The sqrt p coefficient
remains and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwSqrtpSourceGap :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ C : ℝ, 0 < C → Real.exp (L.ret.gap / 4) = Real.sqrt (L.ret.p.val : ℝ) ^ L.ret.k ∧ Real.exp (L.ret.gap / 2) = (L.ret.p.val : ℝ) ^ L.ret.k ∧ Conjectures.Bsd.SeedTests.Window.logp L.ret.p = L.ret.gap / (2 * (L.ret.k : ℝ)) ∧ Real.sqrt (L.ret.p.val : ℝ) = Real.exp (L.ret.gap / (4 * (L.ret.k : ℝ))) ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) = 2 * C + 4 * C * Real.exp (L.ret.gap / (4 * (L.ret.k : ℝ))) / Real.log 2 ∧ ((2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) - 2 * C) * Real.log 2 = 4 * C * Real.sqrt (L.ret.p.val : ℝ) ∧ 69 / 100 < Real.log 2 ∧ Real.log 2 < 7 / 10 ∧ 40 / 7 * (C * Real.sqrt (L.ret.p.val : ℝ)) ≤ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) ≤ 538 / 69 * (C * Real.sqrt (L.ret.p.val : ℝ)) ∧ Real.exp (-L.ret.gap / 2) * Real.sqrt (L.ret.p.val : ℝ) ^ (2 * L.ret.k) = 1 ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (3 * Real.sqrt (2 * L.cover)) ∧ ∀ i j : I, Real.exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2) ≤ Real.sqrt (L.ret.p.val : ℝ) ∧ 1 / Real.sqrt (L.ret.p.val : ℝ) ≤ Real.exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2)) := by
  intro I E _ _ S L hL C hC
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hgap_eq : L.ret.gap = 2 * (L.ret.k : ℝ) * logp L.ret.p := rfl
  have hk1 : (1 : ℝ) ≤ (L.ret.k : ℝ) := by
    exact_mod_cast L.ret.hk
  have hk_pos : (0 : ℝ) < (L.ret.k : ℝ) := by
    linarith only [hk1]
  have hp2 : (2 : ℝ) ≤ (L.ret.p.val : ℝ) := by
    have h := L.ret.p.2.two_le
    exact_mod_cast h
  have hp_pos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
    linarith only [hp2]
  have hexp_logp : Real.exp (logp L.ret.p) =
      (L.ret.p.val : ℝ) := by
    unfold logp
    rw [Real.exp_log hp_pos]
  have hexp_half : Real.exp (logp L.ret.p / 2) =
      Real.sqrt (L.ret.p.val : ℝ) := by
    have hsq : Real.exp (logp L.ret.p / 2) ^ 2 =
        (L.ret.p.val : ℝ) := by
      rw [← Real.exp_nat_mul]
      have heq : (2 : ℕ) * (logp L.ret.p / 2) = logp L.ret.p := by
        simp
        ring
      rw [heq, hexp_logp]
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (L.ret.p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (L.ret.p.val : ℝ) := by
    rw [Real.one_le_sqrt]
    linarith only [hp2]
  have hexp_gap4 : Real.exp (L.ret.gap / 4) =
      Real.sqrt (L.ret.p.val : ℝ) ^ L.ret.k := by
    have heq : L.ret.gap / 4 =
        (L.ret.k : ℕ) * (logp L.ret.p / 2) := by
      rw [hgap_eq]
      push_cast
      ring
    rw [heq, Real.exp_nat_mul, hexp_half]
  have hexp_gap2 : Real.exp (L.ret.gap / 2) =
      (L.ret.p.val : ℝ) ^ L.ret.k := by
    have heq : L.ret.gap / 2 =
        (L.ret.k : ℕ) * logp L.ret.p := by
      rw [hgap_eq]
      push_cast
      ring
    rw [heq, Real.exp_nat_mul, hexp_logp]
  have hlogp_gap : logp L.ret.p =
      L.ret.gap / (2 * (L.ret.k : ℝ)) := by
    rw [hgap_eq]
    field_simp [hk_pos.ne']
  have hsqrt_gap : Real.sqrt (L.ret.p.val : ℝ) =
      Real.exp (L.ret.gap / (4 * (L.ret.k : ℝ))) := by
    have heq : L.ret.gap / (4 * (L.ret.k : ℝ)) =
        logp L.ret.p / 2 := by
      rw [hgap_eq]
      field_simp [hk_pos.ne']
      ring
    rw [heq, hexp_half]
  have hcoef_eq : (2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) =
      2 * C + 4 * C *
        Real.exp (L.ret.gap / (4 * (L.ret.k : ℝ))) /
        Real.log 2 := by
    rw [hsqrt_gap]
  have hlog2_pos : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hcoef_sub : ((2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) - 2 * C) *
        Real.log 2 = 4 * C * Real.sqrt (L.ret.p.val : ℝ) := by
    field_simp [hlog2_pos.ne']
    ring
  have hlog2_lo : 69 / 100 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith only [h]
  have hlog2_hi : Real.log 2 < 7 / 10 := by
    have h := Real.log_two_lt_d9
    linarith only [h]
  have hcoef_lo : 40 / 7 * (C * Real.sqrt (L.ret.p.val : ℝ)) ≤
      2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
    have hCsq : (0 : ℝ) < C * Real.sqrt (L.ret.p.val : ℝ) :=
      mul_pos hC hsqrt_pos
    have hmain : 40 / 7 * (C * Real.sqrt (L.ret.p.val : ℝ)) ≤
        4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have h := mul_le_mul_of_nonneg_left hlog2_hi.le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40 / 7) hCsq.le)
      have heq : 40 / 7 * (C * Real.sqrt (L.ret.p.val : ℝ)) *
            (7 / 10) = 4 * C * Real.sqrt (L.ret.p.val : ℝ) := by
        ring
      linarith only [h, heq]
    linarith only [hmain, hC]
  have hcoef_hi : (2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) ≤
      538 / 69 * (C * Real.sqrt (L.ret.p.val : ℝ)) := by
    have hCsq : (0 : ℝ) < C * Real.sqrt (L.ret.p.val : ℝ) :=
      mul_pos hC hsqrt_pos
    have hmain : 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log 2 ≤
        400 / 69 * (C * Real.sqrt (L.ret.p.val : ℝ)) := by
      rw [div_le_iff₀ hlog2_pos]
      have h := mul_le_mul_of_nonneg_left hlog2_lo.le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400 / 69) hCsq.le)
      have heq : 400 / 69 * (C * Real.sqrt (L.ret.p.val : ℝ)) *
            (69 / 100) = 4 * C * Real.sqrt (L.ret.p.val : ℝ) := by
        ring
      linarith only [h, heq]
    have h2C : 2 * C ≤ 2 * (C * Real.sqrt (L.ret.p.val : ℝ)) := by
      nlinarith only [hC, hsqrt_ge1,
        mul_le_mul_of_nonneg_left hsqrt_ge1 hC.le]
    have heq : (538 / 69 : ℝ) *
          (C * Real.sqrt (L.ret.p.val : ℝ)) =
        2 * (C * Real.sqrt (L.ret.p.val : ℝ)) +
          400 / 69 * (C * Real.sqrt (L.ret.p.val : ℝ)) := by
      ring
    linarith only [hmain, h2C, heq]
  have hinv : Real.exp (-L.ret.gap / 2) *
        Real.sqrt (L.ret.p.val : ℝ) ^ (2 * L.ret.k) = 1 := by
    have hpow : Real.sqrt (L.ret.p.val : ℝ) ^ (2 * L.ret.k) =
        (L.ret.p.val : ℝ) ^ L.ret.k := by
      rw [pow_mul, Real.sq_sqrt hp_pos.le]
    have hdecay : Real.exp (-L.ret.gap / 2) =
        ((L.ret.p.val : ℝ) ^ L.ret.k)⁻¹ := by
      have heq : -L.ret.gap / 2 = -(L.ret.gap / 2) := by ring
      rw [heq, Real.exp_neg, hexp_gap2]
    rw [hpow, hdecay]
    field_simp [pow_ne_zero _ hp_pos.ne']
  have hcoef_sum : (2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) *
        (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤
      (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
        Real.log 2) * (3 * Real.sqrt (2 * L.cover)) := by
    have hsum_le := (Conjectures.Bsd.ClosureHwSqrtpQuarterInterface.1
      L).2.2.1
    have hcoef_nonneg : (0 : ℝ) ≤ 2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
      have h1 : (0 : ℝ) ≤ 4 * C *
          Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
          hsqrt_pos.le) hlog2_pos.le
      linarith only [hC, h1]
    exact mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
  refine ⟨hexp_gap4, hexp_gap2, hlogp_gap, hsqrt_gap, hcoef_eq,
    hcoef_sub, hlog2_lo, hlog2_hi, hcoef_lo, hcoef_hi, hinv,
    hcoef_sum, fun i j => ?_⟩
  have hquarter : ∀ a b : I,
      Real.exp (((L.slot (a, false)).x -
        (L.slot (b, false)).x) / 4) ≤
      Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) :=
    fun a b => (Conjectures.Bsd.ClosureHwMomentQuarterSpan.2
      L hL a b).2.1
  have hhalf : ∀ a b : I,
      Real.exp (((L.slot (a, false)).x -
        (L.slot (b, false)).x) / 2) ≤
      Real.sqrt (L.ret.p.val : ℝ) := by
    intro a b
    have hsq : Real.exp (((L.slot (a, false)).x -
          (L.slot (b, false)).x) / 2) =
        Real.exp (((L.slot (a, false)).x -
          (L.slot (b, false)).x) / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      simp
      ring
    rw [hsq]
    have h := pow_le_pow_left₀ (Real.exp_pos _).le
      (hquarter a b) 2
    rwa [Real.sq_sqrt hsqrt_pos.le] at h
  constructor
  · exact hhalf i j
  · have hswap := hhalf j i
    have hprod : Real.exp (((L.slot (i, false)).x -
          (L.slot (j, false)).x) / 2) *
        Real.exp (((L.slot (j, false)).x -
          (L.slot (i, false)).x) / 2) = 1 := by
      rw [← Real.exp_add]
      have heq : ((L.slot (i, false)).x -
            (L.slot (j, false)).x) / 2 +
          ((L.slot (j, false)).x -
            (L.slot (i, false)).x) / 2 = 0 := by ring
      rw [heq, Real.exp_zero]
    rw [div_le_iff₀ hsqrt_pos]
    have hpos : (0 : ℝ) < Real.exp (((L.slot (i, false)).x -
        (L.slot (j, false)).x) / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hswap hpos.le
    linarith only [hprod, hmul]

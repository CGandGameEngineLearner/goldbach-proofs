import Mathlib
import Conjectures.Goldbach.LinnikThreeUnconditional.Basic01
import Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment.Reduction
import Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment.ScaleUniformity

/-!
# The obstruction of the short prime first moment

The frozen target of
`L-goldbach-linnik-three-carry-short-prime-first-moment` asks for the three-power
first moment at the exponent scale `Nat.log 2 N / 4`.

The verified chain `Conjectures.Goldbach.LinnikThreeUnconditional` works at the
scale `R124.Paper.cutoff N = floor (logb 2 (N / (16 * logb 2 N)))`.  This module
records two facts about that situation.

1. The two scales are separated: eventually
   `2 * (Nat.log 2 N / 4) <= cutoff N`.  Hence a statement proved at the scale
   `cutoff N` is not a statement about the scale of the frozen target, and the
   three-power first moment has to be established afresh at the smaller scale.

2. The first moment at an arbitrary scale `L` is equivalent to the five analytic
   estimates `EstimatesAt L` defined below.  The equivalence is the content of
   `ScaleUniformity`; this module packages it into the single statement
   `target_of_estimates_at`, and isolates the remaining hypothesis.

The five estimates are not proved anywhere in the repository, not even at the
scale `cutoff N`.  The repository proves `R124.Paper.three_powers`, which gives
`Existence`: for every sufficiently large even `N` there is a single three-power
shift `h` with `N = p + q + h` for two distinct primes `p`, `q`.  The
quantitative statement `R124.Paper.Claim`, which is `Quantitative N (cutoff N)`
for all sufficiently large even `N`, is only derived in the repository from the
hypotheses `Arithmetic Subtable.large`, `PairUpper` and `SideMoment`, and none of
these three is instantiated.  The row table `Rough.Cube.full_table` covers the
47 rows selected by `Subtable.small`; the 144 rows selected by `Subtable.large`
are not verified.

Consequently the gap of the task consists of the analytic input of the circle
method at the small scale, and not of a rearrangement of the existing chain.
-/

namespace Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment

open Finset Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
open R124.Paper

noncomputable section

/-! ## The two exponent scales are separated -/

/-- The logarithm of the logarithm is eventually below a quarter of its
argument. -/
theorem logb_le_quarter {x : ℝ} (hx : 256 ≤ x) :
    Real.logb 2 x ≤ x / 4 := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hpos2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_rpow_div (x := x) (ε := (1 : ℝ) / 2) hx0.le (by norm_num)
    have hrw : x ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * x ^ ((1 : ℝ) / 2) := by ring
    rw [Real.sqrt_eq_rpow]
    linarith
  have hsqrt : 2 * Real.sqrt x ≤ x / 8 := by
    have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsq : (16 : ℝ) ≤ Real.sqrt x := by
      have h1 : (16 : ℝ) ^ 2 ≤ x := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by norm_num)] at h2
    have hxx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
    nlinarith
  have hlogx8 : Real.log x ≤ x / 8 := by linarith
  have hb : Real.logb 2 x = Real.log x / Real.log 2 := rfl
  rw [hb]
  calc Real.log x / Real.log 2
      ≤ (x / 8) / Real.log 2 := div_le_div_of_nonneg_right hlogx8 hpos2.le
    _ ≤ (x / 8) / ((1 : ℝ) / 2) := by
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2
    _ = x / 4 := by ring

/-- The two exponent scales of the problem are separated: the scale of the
verified chain is eventually at least twice the scale of the frozen target. -/
theorem two_mul_Lscale_le_cutoff : ∀ᶠ N : ℕ in atTop,
    2 * Lscale N ≤ R124.Paper.cutoff N := by
  have hbig : ∀ᶠ N : ℕ in atTop, 2 ^ 256 ≤ N := eventually_ge_atTop (2 ^ 256)
  filter_upwards [hbig] with N hN
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 2 ^ 256) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hlogN : 256 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 256) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hN)
    have h2 : Real.log ((2 : ℝ) ^ 256) = 256 * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hpos2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog256 : 256 ≤ Real.logb 2 (N : ℝ) := by
    have hb : Real.logb 2 (N : ℝ) = Real.log (N : ℝ) / Real.log 2 := rfl
    rw [hb, le_div_iff₀ hpos2]
    linarith
  have hlogbpos : 0 < Real.logb 2 (N : ℝ) := by linarith
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hxne : Real.logb 2 (N : ℝ) ≠ 0 := hlogbpos.ne'
  have h16ne : (16 : ℝ) * Real.logb 2 (N : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hxne
  have hsplit : Real.logb 2 ((N : ℝ) / (16 * Real.logb 2 (N : ℝ)))
      = Real.logb 2 (N : ℝ) - Real.logb 2 (16 * Real.logb 2 (N : ℝ)) :=
    Real.logb_div hNne h16ne
  have h16 : Real.logb 2 (16 * Real.logb 2 (N : ℝ))
      = 4 + Real.logb 2 (Real.logb 2 (N : ℝ)) := by
    rw [Real.logb_mul (by norm_num) hxne]
    have h4 : Real.logb 2 (16 : ℝ) = 4 := by
      have h16eq : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [h16eq, Real.logb_pow]
      have hone : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
      rw [hone]
      norm_num
    rw [h4]
  have hquarter := logb_le_quarter hlog256
  have hcut : (3 : ℝ) / 4 * Real.logb 2 (N : ℝ) - 4
      ≤ Real.logb 2 ((N : ℝ) / (16 * Real.logb 2 (N : ℝ))) := by
    rw [hsplit, h16]
    linarith
  have hnat : ((2 * Lscale N : ℕ) : ℝ) ≤ (3 : ℝ) / 4 * Real.logb 2 (N : ℝ) - 4 := by
    have hlogle : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      have h1 : (Nat.log 2 N : ℝ) = (⌊Real.logb 2 (N : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast (Real.natFloor_logb_natCast 2 N).symm
      rw [h1]
      exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hN1))
    have hl : 2 * Lscale N * 2 ≤ Nat.log 2 N := by
      unfold Lscale
      omega
    have hlR : ((2 * Lscale N : ℕ) : ℝ) * 2 ≤ (Nat.log 2 N : ℝ) := by
      exact_mod_cast hl
    linarith
  unfold R124.Paper.cutoff
  exact Nat.le_floor (by linarith)

/-! ## The first moment at an arbitrary scale -/

/-- The three-power first moment at the exponent scale `L`. -/
def ClaimAt (L : ℕ → ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → R124.Paper.Quantitative N (L N)

/-- The five analytic estimates at the exponent scale `L`. -/
def EstimatesAt (w : ℕ → ℝ) (L : ℕ → ℕ) : Prop :=
  Upper (M₂' w L) (1 + 0.00934) ∧
    Upper (fun N => -M₃' w L N) (-(1 - 0.00934)) ∧
    RowBounds (U' w L) 0 R124.bands ∧
    PairUpper' L ∧
    SideMoment' L

/-- The frozen target follows from the first moment at its own scale. -/
theorem target_of_claim_at (h : ClaimAt Lscale) : Target :=
  target_of_first_moment h

/-- The first moment at an arbitrary scale follows from the five analytic
estimates at that scale. -/
theorem claim_of_estimates_at {w : ℕ → ℝ} {L : ℕ → ℕ} (hw : ValidWeight w)
    (hbig : ∀ᶠ N in EvenLarge, 10 ^ 20 ≤ L N) (h : EstimatesAt w L) :
    ClaimAt L := by
  have hQ := quantitative_of_scale hw hbig h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have hA := eventually_inf_principal.1 hQ
  filter_upwards [hA] with N hN he
  exact hN (Nat.even_iff.mp he)

/-- The frozen target follows from the five analytic estimates at the scale
`Nat.log 2 N / 4`. -/
theorem target_of_estimates_at {w : ℕ → ℝ} (hw : ValidWeight w)
    (h : EstimatesAt w Lscale) : Target :=
  target_of_scale_estimates hw h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end

end Conjectures.Goldbach.LinnikThreeCarryShortPrimeFirstMoment

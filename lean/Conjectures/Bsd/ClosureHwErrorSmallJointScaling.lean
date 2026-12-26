import Mathlib
import Conjectures.Bsd.ClosureHwBadPairBandSqrtp
import Conjectures.Bsd.ClosureHwPairDiagCostReward
import Conjectures.Bsd.ClosureHwCoverCostRatioP
import Conjectures.Bsd.ClosureHwRetErrorSignCases
import Conjectures.Bsd.ClosureHwCardFeeCostTradeoff
import Conjectures.Bsd.ClosureHwSpanRecipeFactor
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Joint small-error scaling assembly with the Bool-band
coefficient: `reward <= 4C cover + (2C + 4C sqrt p/log 2) *
pairFactor * (cost/N)`, and cover itself is at most
`(2 logp sqrt p/(N log 200)) cost`, so
`reward <= K (cost + layoutError)` with
`K = 8C logp sqrt p/(N log 200) +
(2C + 4C sqrt p/log 2) pairFactor/N`, uniformly over the angle,
the error and eta.  Sharper dichotomy at any threshold `e0`:
either `error >= e0` and cover is absorbed by
`layoutError/e0`, or `error < e0` and `layoutError <= e0 cover`.
For `zeta = -1`, `error >= eta`, `rank = false`, `fee = 1`,
`N = 1`, `card <= cost`; for `rank = true`, `zeta = 1`,
`fee = eta^2` and some angle makes error and layoutError
exactly zero, so eta-absorption is unavailable exactly in the
fee-escape regime.  `K` still depends on `p`, card and `N`;
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwErrorSmallJointScaling :
    (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * ((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ))) ∧ L.reward R χ ≤ (8 * C * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200) + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) / (L.d.N : ℝ)) * L.cost ∧ (∀ e0 : ℝ, 0 < e0 → (e0 ≤ L.ret.error L.d θ ∧ L.reward R χ ≤ (4 * C / e0) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * ((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ)))) ∨ (L.ret.error L.d θ < e0 ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ≤ e0 * L.cover ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * ((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ))))) ∧ (L.ret.ζ = -1 → L.d.η ≤ L.ret.error L.d θ ∧ L.reward R χ ≤ (4 * C / L.d.η) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * ((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ))) ∧ L.d.rank = false ∧ L.d.fee = 1 ∧ L.d.N = 1 ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ L.cost) ∧ (L.d.rank = true → L.ret.ζ = 1 ∧ L.d.fee = L.d.η ^ 2 ∧ ∃ θ' : Nat.Primes → ℝ, L.ret.error L.d θ' = 0 ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ' = 0) ∧ L.reward R χ ≤ (8 * C * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200) + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) / (L.d.N : ℝ)) * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwBadPairBandSqrtp S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ
  obtain ⟨-, hreward_diag, -, -, -, -⟩ := hlay L hL χ
  obtain ⟨-, hdiagSq, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwPairDiagCostReward.1 L hL
  set PF : ℝ := ((Finset.univ : Finset I).card : ℝ) *
    ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
      (1 + Real.exp (-L.ret.gap))) with hPFdef
  set COEF : ℝ := 2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
    Real.log 2 with hCOEFdef
  have hN_pos : (0 : ℝ) < L.d.N :=
    lt_of_lt_of_le zero_lt_one L.d.casts
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog200 : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  have hlogp_pos : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hN_ne : (L.d.N : ℝ) ≠ 0 := hN_pos.ne'
  have hlog200_ne : Real.log 200 ≠ 0 := hlog200.ne'
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
  have hs_pos : (0 : ℝ) < Real.sqrt (L.ret.p.val : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast L.ret.p.property.pos
  have hCOEF_nonneg : (0 : ℝ) ≤ COEF := by
    rw [hCOEFdef]
    have h1 : (0 : ℝ) ≤ 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
        Real.log 2 :=
      div_nonneg (by positivity) hlog2.le
    linarith only [hC, h1]
  have hPF_nonneg : (0 : ℝ) ≤ PF := by
    rw [hPFdef]
    apply mul_nonneg (Nat.cast_nonneg _)
    apply div_nonneg (sq_nonneg _)
    have h := Real.exp_pos (-L.ret.gap)
    linarith only [h]
  have hcost_nonneg : (0 : ℝ) ≤ L.cost := by
    have h := (Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L).1
    have hfee_pos : (0 : ℝ) < L.d.fee :=
      (Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L).2.1
    have hcard_nonneg : (0 : ℝ) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
      Nat.cast_nonneg _
    nlinarith only [h, hfee_pos, hcard_nonneg,
      mul_nonneg hcard_nonneg hfee_pos.le]
  have hreward_pair : L.reward R χ ≤ 4 * C * L.cover +
      COEF * (PF * (L.cost / (L.d.N : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hdiagSq hCOEF_nonneg
    have heq : COEF * (PF * (L.cost / (L.d.N : ℝ))) =
        COEF * ((((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
          (L.cost / (L.d.N : ℝ))) := rfl
    linarith only [hreward_diag, hmul, heq]
  have hcover_le : L.cover ≤
      (2 * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) /
        ((L.d.N : ℝ) * Real.log 200)) * L.cost :=
    (Conjectures.Bsd.ClosureHwCoverCostRatioP L S hL).2.2.2.2.1
  set K : ℝ := 8 * C * logp L.ret.p *
      Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200) +
    COEF * PF / (L.d.N : ℝ) with hKdef
  have hK_nonneg : (0 : ℝ) ≤ K := by
    rw [hKdef]
    apply add_nonneg
    · apply div_nonneg _ (mul_nonneg hN_pos.le hlog200.le)
      positivity
    · exact div_nonneg (mul_nonneg hCOEF_nonneg hPF_nonneg)
        hN_pos.le
  have hreward_Kcost : L.reward R χ ≤ K * L.cost := by
    have hcover_term : 4 * C * L.cover ≤
        (8 * C * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) /
          ((L.d.N : ℝ) * Real.log 200)) * L.cost := by
      have h := mul_le_mul_of_nonneg_left hcover_le
        (show (0 : ℝ) ≤ 4 * C by linarith only [hC])
      have heq : 4 * C * ((2 * logp L.ret.p *
            Real.sqrt (L.ret.p.val : ℝ) /
            ((L.d.N : ℝ) * Real.log 200)) * L.cost) =
          (8 * C * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) /
            ((L.d.N : ℝ) * Real.log 200)) * L.cost := by
        field_simp
        ring
      linarith only [h, heq]
    have hdiag_term : COEF * (PF * (L.cost / (L.d.N : ℝ))) =
        (COEF * PF / (L.d.N : ℝ)) * L.cost := by
      field_simp
    have hK_eq : K * L.cost =
        (8 * C * logp L.ret.p * Real.sqrt (L.ret.p.val : ℝ) /
          ((L.d.N : ℝ) * Real.log 200)) * L.cost +
        (COEF * PF / (L.d.N : ℝ)) * L.cost := by
      rw [hKdef]
      ring
    linarith only [hreward_pair, hcover_term, hdiag_term, hK_eq]
  have herr := Conjectures.Bsd.ClosureHwRetErrorSignCases L θ
  have hcover_nonneg : (0 : ℝ) ≤ L.cover :=
    (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1
  have hlayout_eq : layoutError L θ =
      L.ret.error L.d θ * L.cover := herr.2.2.2.2.2.2.2.1
  have hlayout_nonneg : (0 : ℝ) ≤ layoutError L θ :=
    herr.2.2.2.2.2.2.2.2.1
  refine ⟨hreward_pair, hreward_Kcost, ?_, ?_, ?_, ?_⟩
  · -- e0 dichotomy
    intro e0 he0
    by_cases hcase : e0 ≤ L.ret.error L.d θ
    · left
      refine ⟨hcase, ?_⟩
      have hcover_abs : L.cover ≤ layoutError L θ / e0 := by
        rw [hlayout_eq, le_div_iff₀ he0]
        nlinarith only [hcase, hcover_nonneg,
          mul_nonneg (sub_nonneg.mpr hcase) hcover_nonneg]
      have h := mul_le_mul_of_nonneg_left hcover_abs
        (show (0 : ℝ) ≤ 4 * C by linarith only [hC])
      have heq : 4 * C * (layoutError L θ / e0) =
          (4 * C / e0) * layoutError L θ := by ring
      linarith only [hreward_pair, h, heq]
    · right
      push_neg at hcase
      refine ⟨hcase, ?_, hreward_pair⟩
      rw [hlayout_eq]
      nlinarith only [hcase, hcover_nonneg,
        mul_nonneg (sub_nonneg.mpr hcase.le) hcover_nonneg]
  · -- zeta = -1
    intro hζ
    obtain ⟨-, hη_le_err, -⟩ := herr.2.2.2.2.1 hζ
    have hrank_false : L.d.rank = false := by
      by_contra hne
      have hrank_true : L.d.rank = true := by
        cases hr : L.d.rank with
        | false => exact absurd hr hne
        | true => rfl
      have hζ1 := (herr.2.2.2.2.2.2.2.2.2.2 S hL hrank_true).1
      rw [hζ] at hζ1
      norm_num at hζ1
    obtain ⟨-, -, -, -, -, -, -, hrank0, -⟩ :=
      Conjectures.Bsd.ClosureHwSpanRecipeFactor.2.1 L.d
    obtain ⟨hN1, hfee1⟩ := hrank0 hrank_false
    have hcard_le_cost :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ L.cost :=
      (Conjectures.Bsd.ClosureHwCardFeeCostTradeoff.1 L).2.2.2.1
        hrank_false
    refine ⟨hη_le_err, ?_, hrank_false, hfee1, hN1, hcard_le_cost⟩
    have hη_pos : (0 : ℝ) < L.d.η := L.d.jitter
    have hcover_abs : L.cover ≤ layoutError L θ / L.d.η := by
      rw [hlayout_eq, le_div_iff₀ hη_pos]
      nlinarith only [hη_le_err, hcover_nonneg,
        mul_nonneg (sub_nonneg.mpr hη_le_err) hcover_nonneg]
    have h := mul_le_mul_of_nonneg_left hcover_abs
      (show (0 : ℝ) ≤ 4 * C by linarith only [hC])
    have heq : 4 * C * (layoutError L θ / L.d.η) =
        (4 * C / L.d.η) * layoutError L θ := by ring
    linarith only [hreward_pair, h, heq]
  · -- rank = true
    intro hrank_true
    have hζ1 := (herr.2.2.2.2.2.2.2.2.2.2 S hL hrank_true).1
    obtain ⟨-, -, -, -, -, -, -, -, hrank1⟩ :=
      Conjectures.Bsd.ClosureHwSpanRecipeFactor.2.1 L.d
    have hfee := (hrank1 hrank_true).1
    refine ⟨hζ1, hfee, fun _ => Real.pi / (2 * (L.ret.k : ℝ)), ?_,
      ?_⟩
    · have hk_pos : (0 : ℝ) < L.ret.k := by
        exact_mod_cast L.ret.hk
      have hθ' := Conjectures.Bsd.ClosureHwRetErrorSignCases L
        (fun _ => Real.pi / (2 * (L.ret.k : ℝ)))
      have hcos : Real.cos (2 * (L.ret.k : ℝ) *
          (fun _ => Real.pi / (2 * (L.ret.k : ℝ))) L.ret.p) = -1 := by
        show Real.cos (2 * (L.ret.k : ℝ) *
          (Real.pi / (2 * (L.ret.k : ℝ)))) = -1
        have heq : 2 * (L.ret.k : ℝ) *
            (Real.pi / (2 * (L.ret.k : ℝ))) = Real.pi := by
          field_simp
        rw [heq, Real.cos_pi]
      exact hθ'.2.2.2.2.2.2.1 hζ1 hcos
    · have hθ' := Conjectures.Bsd.ClosureHwRetErrorSignCases L
        (fun _ => Real.pi / (2 * (L.ret.k : ℝ)))
      have hk_pos : (0 : ℝ) < L.ret.k := by
        exact_mod_cast L.ret.hk
      have hcos : Real.cos (2 * (L.ret.k : ℝ) *
          (fun _ => Real.pi / (2 * (L.ret.k : ℝ))) L.ret.p) = -1 := by
        show Real.cos (2 * (L.ret.k : ℝ) *
          (Real.pi / (2 * (L.ret.k : ℝ)))) = -1
        have heq : 2 * (L.ret.k : ℝ) *
            (Real.pi / (2 * (L.ret.k : ℝ))) = Real.pi := by
          field_simp
        rw [heq, Real.cos_pi]
      have herr0 : L.ret.error L.d
          (fun _ => Real.pi / (2 * (L.ret.k : ℝ))) = 0 :=
        hθ'.2.2.2.2.2.2.1 hζ1 hcos
      have hlay_eq : layoutError L
          (fun _ => Real.pi / (2 * (L.ret.k : ℝ))) =
          L.ret.error L.d (fun _ => Real.pi / (2 * (L.ret.k : ℝ))) *
            L.cover := hθ'.2.2.2.2.2.2.2.1
      rw [hlay_eq, herr0]
      norm_num
  · -- K * (cost + layoutError)
    calc L.reward R χ ≤ K * L.cost := hreward_Kcost
      _ ≤ K * (L.cost + layoutError L θ) :=
          mul_le_mul_of_nonneg_left
            (by linarith only [hlayout_nonneg]) hK_nonneg

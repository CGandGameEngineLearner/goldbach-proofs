import Mathlib
import Conjectures.Bsd.ClosureHwBadPairBandSqrtp
import Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp
import Conjectures.Bsd.ClosureHwTaxlogTruncation

/- Truncated reward assembly.  With the Bool-band
coefficient the reward is at most `4 C cover` plus
`(2 C + 4 C sqrt p / log 2)` times the diag sum, and the
delta-truncated split bounds the diag sum by twice
`(2 logp / delta) (cost / N)` plus
`delta (log (2 / delta) + log (N / eta))` times the square
of the small-slot `b m` sum: the large-ell part is card-free
and the small-ell part carries the vanishing truncation
factor.  The sharp cover bound replaces the cover term by
`(8 C exp (1/20) sqrt p / (N log 200)) cost`, and
`delta = 1 / 10` gives the explicit form.  The small-slot
`b m` sum and the `sqrt p` factor remain; uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwTruncatedRewardAssembly :
    (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) + (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2)) ∧ L.reward R χ ≤ (8 * C * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) / ((L.d.N : ℝ) * Real.log 200)) * L.cost + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) + (δ * (Real.log (2 / δ) + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2))) ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ)) + ((1 / 10) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m) ^ 2))) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwBadPairBandSqrtp S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ
  obtain ⟨-, hreward_diag, -, -, -, -⟩ := hlay L hL χ
  have hcover_sharp : L.cover ≤
      (2 * Real.exp (1 / 20) * Real.sqrt (L.ret.p.val : ℝ) /
        ((L.d.N : ℝ) * Real.log 200)) * L.cost :=
    (Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp L S hL).2.1
  set COEF : ℝ := 2 * C + 4 * C *
    Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 with hCOEFdef
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hCOEF_nonneg : (0 : ℝ) ≤ COEF := by
    rw [hCOEFdef]
    have h1 : (0 : ℝ) ≤ 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
      div_nonneg (by positivity) hlog2.le
    linarith only [hC, h1]
  have hdiag_trunc : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        2 * ((2 * logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) +
          (δ * (Real.log (2 / δ) +
            Real.log ((L.d.N : ℝ) / L.d.η))) *
          (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < δ),
            (L.slot j).b * (L.slot j).m) ^ 2) := by
    intro δ hδpos hδ
    exact (Conjectures.Bsd.ClosureHwTaxlogTruncation.2
      L hL δ hδpos hδ).2.2
  have hreward_trunc : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      L.reward R χ ≤ 4 * C * L.cover + COEF *
        (2 * ((2 * logp L.ret.p / δ) * (L.cost / (L.d.N : ℝ)) +
          (δ * (Real.log (2 / δ) +
            Real.log ((L.d.N : ℝ) / L.d.η))) *
          (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < δ),
            (L.slot j).b * (L.slot j).m) ^ 2)) := by
    intro δ hδpos hδ
    have h := mul_le_mul_of_nonneg_left
      (hdiag_trunc δ hδpos hδ) hCOEF_nonneg
    calc L.reward R χ
        ≤ 4 * C * L.cover + COEF *
            (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 :=
          hreward_diag
      _ ≤ 4 * C * L.cover + COEF *
            (2 * ((2 * logp L.ret.p / δ) *
              (L.cost / (L.d.N : ℝ)) +
              (δ * (Real.log (2 / δ) +
                Real.log ((L.d.N : ℝ) / L.d.η))) *
              (∑ j ∈ Finset.univ.filter
                (fun j => (L.slot j).ℓ < δ),
                (L.slot j).b * (L.slot j).m) ^ 2)) := by
          linarith only [h]
  refine ⟨fun δ hδpos hδ => ⟨hreward_trunc δ hδpos hδ, ?_⟩, ?_⟩
  · have hcover_term : 4 * C * L.cover ≤
        (8 * C * Real.exp (1 / 20) *
          Real.sqrt (L.ret.p.val : ℝ) /
          ((L.d.N : ℝ) * Real.log 200)) * L.cost := by
      have h := mul_le_mul_of_nonneg_left hcover_sharp
        (by linarith only [hC] : (0 : ℝ) ≤ 4 * C)
      refine h.trans_eq ?_
      ring
    have h := hreward_trunc δ hδpos hδ
    linarith only [h, hcover_term]
  · have h := hreward_trunc (1 / 10) (by norm_num) (by norm_num)
    have hlog_eq : Real.log (2 / (1 / 10 : ℝ)) = Real.log 20 := by
      norm_num
    rw [hlog_eq] at h
    refine h.trans_eq ?_
    ring

import Mathlib
import Conjectures.Bsd.ClosureHwPairCoeffThresholds

/- Large-`K` absorption of the cover and layoutBlemish coefficient
conditions in the absorbed scalar bound behind `ClutchGameSupply`
when `ret.error > 0`: taking `K` large satisfies both coefficient
conditions for any fixed `C` and `delta`, so the LedgerCert
aggregation holds at some `K >= 1` under only the debit condition. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwLargeKCoeffAbsorption : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 2 → (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2 → 0 < L.ret.error L.d θ → ∃ K : ℝ, 1 ≤ K ∧ 4 * C / δ + 2 * ε ≤ 1 + K * L.ret.error L.d θ ∧ (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ K * (1 + (L.d.N : ℝ) / 4) ∧ (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) = ((Finset.univ : Finset (I × Bool)).card : ℝ) * G.charge * 16 * L.d.fee ∧ K * (1 + (L.d.N : ℝ) / 4) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2)) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwPairCoeffThresholds S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, fun {I E} _ _ _ L _ hL {r} G χ hr ε hε hε2
    δ hδ hδ2 hdebit_cond herr => ?_⟩
  set Q : ℝ := (2 * C + (2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ))) *
      (((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap)))) *
      ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
        (32 * Real.log 20)) with hQdef
  set K : ℝ := max 1 (max ((4 * C / δ + 2 * ε - 1) /
      L.ret.error L.d θ) (Q / (1 + (L.d.N : ℝ) / 4))) with hKdef
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hK0 : (0 : ℝ) ≤ K := by linarith only [hK1]
  have hKcover_arg : (4 * C / δ + 2 * ε - 1) /
      L.ret.error L.d θ ≤ K :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hKlb_arg : Q / (1 + (L.d.N : ℝ) / 4) ≤ K :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hcover_cond : 4 * C / δ + 2 * ε ≤
      1 + K * L.ret.error L.d θ := by
    have h := (div_le_iff₀ herr).mp hKcover_arg
    linarith only [h]
  have hden_pos : (0 : ℝ) < 1 + (L.d.N : ℝ) / 4 := by
    have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
    linarith only [hN]
  have hlb_cond : Q ≤ K * (1 + (L.d.N : ℝ) / 4) :=
    (div_le_iff₀ hden_pos).mp hKlb_arg
  refine ⟨K, hK1, hcover_cond, hlb_cond, ?_⟩
  exact hlay L hL G K χ hr hK0 ε hε hε2 δ hδ hδ2 hcover_cond
    hlb_cond hdebit_cond

import Mathlib
import Conjectures.Bsd.ClosureHwPairCoeffThresholds

/- The cover frontier when `ret.error = 0` in the absorbed scalar
bound behind `ClutchGameSupply`: the cover coefficient condition is
then independent of `K`, and it is satisfiable for some
`delta in (0, 2)` exactly when `2 * C < 1 - 2 * eps`; in that case
`delta` close to `2` and `K` large give the LedgerCert aggregation. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwErrorZeroCoverFrontier : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2 → L.ret.error L.d θ = 0 → ((∃ δ : ℝ, 0 < δ ∧ δ < 2 ∧ 4 * C / δ + 2 * ε ≤ 1) → 2 * C < 1 - 2 * ε) ∧ (1 - 2 * ε ≤ 2 * C → ∀ δ : ℝ, 0 < δ → δ < 2 → ∀ K : ℝ, ¬ (4 * C / δ + 2 * ε ≤ 1 + K * L.ret.error L.d θ)) ∧ (2 * C < 1 - 2 * ε → ∃ δ : ℝ, ∃ K : ℝ, 0 < δ ∧ δ < 2 ∧ 1 ≤ K ∧ 4 * C / δ + 2 * ε ≤ 1 + K * L.ret.error L.d θ ∧ (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ K * (1 + (L.d.N : ℝ) / 4) ∧ (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) = ((Finset.univ : Finset (I × Bool)).card : ℝ) * G.charge * 16 * L.d.fee ∧ K * (1 + (L.d.N : ℝ) / 4) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2))) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwPairCoeffThresholds S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, fun {I E} _ _ _ L _ hL {r} G χ hr ε hε hε2
    hdebit_cond herr0 => ?_⟩
  have hcover_gt : ∀ δ : ℝ, 0 < δ → δ < 2 → 2 * C < 4 * C / δ := by
    intro δ hδ hδ2
    rw [lt_div_iff₀ hδ]
    nlinarith only [hC, hδ2]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨δ, hδ, hδ2, hle⟩
    have h := hcover_gt δ hδ hδ2
    linarith only [h, hle]
  · intro hle δ hδ hδ2 K hcover_cond
    rw [herr0] at hcover_cond
    have h := hcover_gt δ hδ hδ2
    simp only [mul_zero, add_zero] at hcover_cond
    linarith only [h, hcover_cond, hle]
  · intro hC2
    have hden_pos : (0 : ℝ) < 1 - 2 * ε := by linarith only [hC, hC2]
    set a : ℝ := 4 * C / (1 - 2 * ε) with hadef
    have ha_pos : (0 : ℝ) < a :=
      div_pos (by linarith only [hC]) hden_pos
    have ha_lt2 : a < 2 := by
      rw [hadef, div_lt_iff₀ hden_pos]
      linarith only [hC2]
    set δ : ℝ := (a + 2) / 2 with hδdef
    have hδpos : (0 : ℝ) < δ := by linarith only [ha_pos, hδdef]
    have hδlt2 : δ < 2 := by linarith only [ha_lt2, hδdef]
    have ha_lt_δ : a < δ := by linarith only [ha_lt2, hδdef]
    set Q : ℝ := (2 * C + (2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
            Real.log (2 / δ))) *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) with hQdef
    set K : ℝ := max 1 (Q / (1 + (L.d.N : ℝ) / 4)) with hKdef
    have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
    have hK0 : (0 : ℝ) ≤ K := by linarith only [hK1]
    have hNden_pos : (0 : ℝ) < 1 + (L.d.N : ℝ) / 4 := by
      have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
      linarith only [hN]
    have hlb_cond : Q ≤ K * (1 + (L.d.N : ℝ) / 4) :=
      (div_le_iff₀ hNden_pos).mp (le_max_right _ _)
    have hcover_cond : 4 * C / δ + 2 * ε ≤
        1 + K * L.ret.error L.d θ := by
      rw [herr0]
      simp only [mul_zero, add_zero]
      have ha_eq : a * (1 - 2 * ε) = 4 * C := by
        rw [hadef]
        field_simp
      have hprod : a * (1 - 2 * ε) < δ * (1 - 2 * ε) :=
        mul_lt_mul_of_pos_right ha_lt_δ hden_pos
      have hle : 4 * C / δ ≤ 1 - 2 * ε := by
        rw [div_le_iff₀ hδpos]
        rw [ha_eq] at hprod
        have heq : (1 - 2 * ε) * δ = δ * (1 - 2 * ε) := by ring
        linarith only [hprod, heq]
      linarith only [hle]
    refine ⟨δ, K, hδpos, hδlt2, hK1, hcover_cond, hlb_cond, ?_⟩
    exact hlay L hL G K χ hr hK0 ε hε hε2 δ hδpos hδlt2 hcover_cond
      hlb_cond hdebit_cond

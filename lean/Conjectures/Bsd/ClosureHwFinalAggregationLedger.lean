import Mathlib
import Conjectures.Bsd.ClosureHwTourSlackAllocation
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwBandSplitRewardGap
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Final aggregation for the two-color scalar bound behind
`ClutchGameSupply`.  The band-split reward bound, the cover/debit
aggregate bound, and the tour-slack allocation are combined: the
wind-weighted left side is at most the band-split reward bound minus
half the cover, debit is at most half the cover plus `g^2 / 500000`,
and the tour slack is at least `charge / 2`.  Hence one explicit
scalar comparison between the `sqrt(ret.p)`/polynomial reward factor
plus the debit constant and the charge-rush, `K * layoutBlemish`,
buy-loss, and tour-margin budgets yields scores satisfying
`LedgerCert`.  The remaining obstruction to the full scalar bound is
exactly that comparison, uniformly in the return data. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwFinalAggregationLedgerAux

lemma gap_nonneg (e : Return) : 0 ≤ e.gap := by
  unfold Return.gap
  have h := (logp_pos e.p).le
  positivity

lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L := by
  unfold layoutBlemish
  refine Finset.sum_nonneg fun i _ => ?_
  exact (Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d).1

lemma alloc_sum {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    {r : ℝ} (G : Gear r) (K : ℝ) :
    (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (∑ i : I × Bool, G.charge * rush L.d none) + K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) -
        ∑ i, recipeEdge L.d G * (L.slot i).mass := by
  have h1 : (∑ i : I × Bool, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) =
      (∑ i : I × Bool, G.charge * rush L.d none) +
        (∑ i : I × Bool, K * (blemish (L.slot i) +
          2 * buy (L.slot i) * loss (L.slot i) L.d)) -
        ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
    calc (∑ i : I × Bool, (G.charge * rush L.d none +
            K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d) -
            recipeEdge L.d G * (L.slot i).mass))
        = (∑ i : I × Bool, (G.charge * rush L.d none +
            K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d))) -
            ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass :=
          Finset.sum_sub_distrib (s := (Finset.univ : Finset (I × Bool))) _ _
      _ = (∑ i : I × Bool, G.charge * rush L.d none) +
            (∑ i : I × Bool, K * (blemish (L.slot i) +
              2 * buy (L.slot i) * loss (L.slot i) L.d)) -
            ∑ i : I × Bool, recipeEdge L.d G * (L.slot i).mass := by
          rw [Finset.sum_add_distrib]
  have h2 : (∑ i : I × Bool, K * (blemish (L.slot i) +
        2 * buy (L.slot i) * loss (L.slot i) L.d)) =
      K * layoutBlemish L +
        2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
    calc (∑ i : I × Bool, K * (blemish (L.slot i) +
            2 * buy (L.slot i) * loss (L.slot i) L.d))
        = ∑ i : I × Bool, (K * blemish (L.slot i) +
            2 * K * (buy (L.slot i) * loss (L.slot i) L.d)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i : I × Bool, K * blemish (L.slot i)) +
            ∑ i : I × Bool, 2 * K * (buy (L.slot i) * loss (L.slot i) L.d) :=
          Finset.sum_add_distrib (s := (Finset.univ : Finset (I × Bool)))
      _ = K * layoutBlemish L +
            2 * K * ∑ i : I × Bool, buy (L.slot i) * loss (L.slot i) L.d := by
          unfold layoutBlemish
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, h2]
  ring

end ClosureHwFinalAggregationLedgerAux

open ClosureHwFinalAggregationLedgerAux in
theorem Conjectures.Bsd.ClosureHwFinalAggregationLedger : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 ≤ K → C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) + G.g ^ 2 / 500000 ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ L.cover / 2 + G.g ^ 2 / 500000 ∧ G.charge / 2 ≤ (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ L.reward R χ ≤ C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ), (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) = (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ∧ 1 / 2 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d ≤ 1 ∧ 0 ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) := by
  constructor
  · intro S hKF
    obtain ⟨C, hC, hrew⟩ :=
      Conjectures.Bsd.ClosureHwBandSplitRewardGap.2.2 S hKF
    refine ⟨C, hC, ?_⟩
    intro θ R hR I E _ _ L _ hL r G K χ hr hK hcmp
    have hreward := hrew θ R hR L hL χ
    have hLB0 := layoutBlemish_nonneg L
    have hlogp := (logp_pos L.ret.p).le
    have hgap := gap_nonneg L.ret
    have hRB0 : 0 ≤ C * (logp L.ret.p + L.ret.gap + 2) *
        exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) :=
      mul_nonneg (mul_nonneg (mul_nonneg hC.le (by linarith only [hlogp, hgap]))
        (exp_pos _).le) (div_nonneg hLB0 (by norm_num))
    obtain ⟨hcover, herr, -, -⟩ :=
      Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ
    have hKerr : 0 ≤ K * layoutError L θ := mul_nonneg hK herr
    obtain ⟨-, -, hpeak, -, hwind_lo, hwind_hi⟩ :=
      Conjectures.Bsd.ClosureHwTourSlackAllocation.1 L.d
    have hcharge : 0 ≤ G.charge := G.charge_nonneg hr
    have hslack : G.charge / 2 ≤
        G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
          K * layoutBlemish L / 4 := by
      have h1 : G.charge / 2 ≤
          G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) := by
        have h2 := mul_le_mul_of_nonneg_left hpeak hcharge
        have h3 : G.charge * (1 / 2) ≤ G.charge * wind L.d :=
          mul_le_mul_of_nonneg_left hwind_lo hcharge
        linarith only [h2, h3]
      have h4 : 0 ≤ K * layoutBlemish L / 4 :=
        div_nonneg (mul_nonneg hK hLB0) (by norm_num)
      linarith only [h1, h4]
    have hdebit : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
        L.cover / 2 + G.g ^ 2 / 500000 :=
      (Conjectures.Bsd.ClosureHwCoverDebitAggregate.2.1 L S hL G).2.2
    have hwind_le : wind L.d *
        (L.reward R χ - L.cover - K * layoutError L θ) ≤
        C * (logp L.ret.p + L.ret.gap + 2) *
          exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) -
          L.cover / 2 := by
      by_cases hb : 0 ≤ L.reward R χ - L.cover - K * layoutError L θ
      · have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            L.reward R χ - L.cover - K * layoutError L θ :=
          mul_le_of_le_one_left hb hwind_hi
        linarith only [h1, hreward, hcover, hKerr]
      · push_neg at hb
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            (1 / 2) * (L.reward R χ - L.cover - K * layoutError L θ) :=
          mul_le_mul_of_nonpos_right hwind_lo hb.le
        linarith only [h1, hreward, hRB0, hKerr]
    have hscalar : wind L.d *
        (L.reward R χ - L.cover - K * layoutError L θ) ≤
        (∑ i, (G.charge * rush L.d none +
          K * (blemish (L.slot i) +
            2 * buy (L.slot i) * loss (L.slot i) L.d) -
          recipeEdge L.d G * (L.slot i).mass)) +
        (G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
          K * layoutBlemish L / 4) := by
      rw [alloc_sum L G K]
      linarith only [hwind_le, hcmp, hdebit, hslack]
    obtain ⟨hcert, -⟩ :=
      Conjectures.Bsd.ClosureHwTourSlackAllocation.2.2 L G R χ K hr hK hscalar
    exact ⟨hcert, hscalar, hdebit, hslack, hreward⟩
  · intro I E _ _ L r G K
    obtain ⟨-, -, -, -, hwind_lo, hwind_hi⟩ :=
      Conjectures.Bsd.ClosureHwTourSlackAllocation.1 L.d
    exact ⟨alloc_sum L G K, hwind_lo, hwind_hi, layoutBlemish_nonneg L⟩

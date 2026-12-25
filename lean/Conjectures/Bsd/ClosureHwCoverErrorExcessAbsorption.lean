import Mathlib
import Conjectures.Bsd.ClosureHwTourSlackAllocation
import Conjectures.Bsd.ClosureHwCoverDebitAggregate
import Conjectures.Bsd.ClosureHwBandSplitRewardGap
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Cover and `layoutError` excess absorption for the two-color scalar
bound behind `ClutchGameSupply`: the epsilon final aggregation.
Debit is at most `eps * cover + g^2 / (1000000 * eps)` for every
`eps > 0`, and the wind-weighted left side keeps a full `cover` and
`K * layoutError` when it is nonnegative and half of each when it is
negative.  Hence the band-split reward bound plus the epsilon debit
constant only has to fit the charge-rush, `K * layoutBlemish`,
buy-loss, and tour-margin budgets augmented by the remaining
`(1 - eps)` share of cover and the `layoutError` term, together with
the halved comparison.  The excess over a layout-independent `K` can
thus be absorbed uniformly by cover and `layoutError`; whether the
epsilon comparison holds uniformly remains the obstruction. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCoverErrorExcessAbsorptionAux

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

/-- Epsilon-Young debit bound: debit `<= eps * cover + g^2/(1000000 eps)`. -/
lemma epsilon_debit {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)
    (S : Set Nat.Primes) (hL : L.Legal S) {r : ℝ} (G : Gear r)
    (θ : Nat.Primes → ℝ) (ε : ℝ) (hε : 0 < ε) :
    (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
  obtain ⟨hA2, hmass_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.1 L S hL
  obtain ⟨hedge0, hedge_le, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverDebitAggregate.2.1 L S hL G
  have hmass_nonneg : 0 ≤ ∑ j, (L.slot j).mass := by
    have h := (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.2.1
    unfold Layout.mass at h
    exact h
  set A : ℝ := ∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
    (L.slot (i, false)).ℓ with hAdef
  have hdebit_eq : (∑ i, recipeEdge L.d G * (L.slot i).mass) =
      recipeEdge L.d G * (∑ j, (L.slot j).mass) := by
    rw [Finset.mul_sum]
  have hdebit_gA : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      G.g * A / 500 := by
    rw [hdebit_eq]
    have h := mul_le_mul hedge_le hmass_le hmass_nonneg G.hg.le
    linarith only [h]
  have hyoung : G.g * A / 500 ≤ ε * L.cover + G.g ^ 2 / (1000000 * ε) := by
    have hsq : 0 ≤ ε * (A - G.g / (1000 * ε)) ^ 2 :=
      mul_nonneg hε.le (sq_nonneg _)
    have heq : ε * (A - G.g / (1000 * ε)) ^ 2 =
        ε * A ^ 2 - G.g * A / 500 + G.g ^ 2 / (1000000 * ε) := by
      field_simp
      ring
    have hεA : ε * A ^ 2 ≤ ε * L.cover :=
      mul_le_mul_of_nonneg_left hA2 hε.le
    linarith only [hsq, heq, hεA]
  linarith only [hdebit_gA, hyoung]

end ClosureHwCoverErrorExcessAbsorptionAux

open ClosureHwCoverErrorExcessAbsorptionAux in
theorem Conjectures.Bsd.ClosureHwCoverErrorExcessAbsorption : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) + G.g ^ 2 / (1000000 * ε) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ → C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) / 2 + G.g ^ 2 / (1000000 * ε) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 / 2 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / 2 → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ L.reward R χ ≤ C * (Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap + 2) * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + 2) / 2) * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 16) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + G.g ^ 2 / (1000000 * ε)) := by
  intro S hKF
  obtain ⟨C, hC, hrew⟩ :=
    Conjectures.Bsd.ClosureHwBandSplitRewardGap.2.2 S hKF
  refine ⟨C, hC, ?_⟩
  intro θ R hR I E _ _ L _ hL r G K χ hr hK ε hε hεhalf hcmp1 hcmp2
  have hreward := hrew θ R hR L hL χ
  have hLB0 := layoutBlemish_nonneg L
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
  have hdebit := epsilon_debit L S hL G θ ε hε
  have hscalar : wind L.d *
      (L.reward R χ - L.cover - K * layoutError L θ) ≤
      (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) +
      (G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4) := by
    rw [alloc_sum L G K]
    by_cases hb : 0 ≤ L.reward R χ - L.cover - K * layoutError L θ
    · have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          C * (logp L.ret.p + L.ret.gap + 2) *
            exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) -
            L.cover - K * layoutError L θ := by
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            L.reward R χ - L.cover - K * layoutError L θ :=
          mul_le_of_le_one_left hb hwind_hi
        linarith only [h1, hreward]
      linarith only [hwind_le, hcmp1, hdebit, hslack]
    · push_neg at hb
      have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          (C * (logp L.ret.p + L.ret.gap + 2) *
            exp ((logp L.ret.p + 2) / 2) * (layoutBlemish L / 16) -
            L.cover - K * layoutError L θ) / 2 := by
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            (1 / 2) * (L.reward R χ - L.cover - K * layoutError L θ) :=
          mul_le_mul_of_nonpos_right hwind_lo hb.le
        linarith only [h1, hreward]
      linarith only [hwind_le, hcmp2, hdebit, hslack]
  obtain ⟨hcert, -⟩ :=
    Conjectures.Bsd.ClosureHwTourSlackAllocation.2.2 L G R χ K hr hK hscalar
  exact ⟨hcert, hscalar, hreward, hdebit⟩

import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDiagAbsorption
import Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor
import Conjectures.Bsd.ClosureHwBadPairLedgerCert
import Conjectures.Bsd.ClosureHwTourSlackAllocation
import Conjectures.Bsd.ClosureHwGearGainBracketUpper
import Conjectures.Bsd.ClosureHwBlemishBuylossAbsorption
import Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge
import Conjectures.Bsd.UpperAbLedgerClutchBudget
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- The `g <= r` version of the `r ^ 2` debit thresholds in the
scalar bound behind `ClutchGameSupply`: with the debit constant in
its true `g ^ 2` form, the chosen-gear regime `g <= r` (with `m`
arbitrary, including `m > r`) makes the debit condition
unconditional at `eps = 1 / 2`, `r <= 500000`, and large `K` then
gives `LedgerCert` and downstream `Layout.Bound` at `1024 * K`.
`K` depends on the layout; uniformity is not claimed. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwGDebitThresholdsBoundAux

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d := by
  unfold Strip.diag
  have htax : (0 : ℝ) ≤ q.taxLog d := by
    have h1 := (Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor.1 q d).1
    have h2 := (Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor.1 q d).2.1
    rw [h1]
    have hlog : (0 : ℝ) ≤ Real.log (2 / q.ℓ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ q.pos]
      linarith only [q.short]
    linarith only [hlog, h2]
  exact mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _)) htax

lemma gap_pos {I E : Type} (L : Layout I E) : 0 < L.ret.gap := by
  unfold Return.gap
  have hk : (0 : ℝ) < L.ret.k := by exact_mod_cast L.ret.hk
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  positivity

lemma diag_true {I E : Type} {S : Set Nat.Primes} (L : Layout I E)
    (hL : L.Legal S) (i : I) :
    (L.slot (i, true)).diag L.d =
      Real.exp (-L.ret.gap) * (L.slot (i, false)).diag L.d := by
  have hp := hL.pairs i
  unfold Strip.diag Strip.taxLog
  rw [hp.ℓ, hp.b, hp.m]
  have hexp : (Real.exp (-L.ret.gap / 2)) ^ 2 = Real.exp (-L.ret.gap) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have heq : ((L.slot (i, false)).b *
        ((L.slot (i, false)).m * Real.exp (-L.ret.gap / 2))) ^ 2 =
      ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 *
        Real.exp (-L.ret.gap) := by
    rw [mul_pow, mul_pow, hexp]
    ring
  rw [heq]
  ring

lemma sqrt_diag_true {I E : Type} {S : Set Nat.Primes} (L : Layout I E)
    (hL : L.Legal S) (i : I) :
    Real.sqrt ((L.slot (i, true)).diag L.d) =
      Real.exp (-L.ret.gap / 2) *
        Real.sqrt ((L.slot (i, false)).diag L.d) := by
  rw [diag_true L hL i, Real.sqrt_mul (Real.exp_nonneg _)]
  congr 1
  have heq : Real.exp (-L.ret.gap) =
      (Real.exp (-L.ret.gap / 2)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq, Real.sqrt_sq (Real.exp_pos _).le]

lemma sum_sqrt_eq {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ∑ i, Real.sqrt ((L.slot (i, false)).diag L.d) := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : I,
      (∑ b : Bool, Real.sqrt ((L.slot (i, b)).diag L.d)) =
        (1 + Real.exp (-L.ret.gap / 2)) *
          Real.sqrt ((L.slot (i, false)).diag L.d) := by
    intro i
    rw [Fintype.sum_bool, sqrt_diag_true L hL i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]

lemma sum_diag_eq {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, (L.slot j).diag L.d) =
      (1 + Real.exp (-L.ret.gap)) *
        ∑ i, (L.slot (i, false)).diag L.d := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : I,
      (∑ b : Bool, (L.slot (i, b)).diag L.d) =
        (1 + Real.exp (-L.ret.gap)) * (L.slot (i, false)).diag L.d := by
    intro i
    rw [Fintype.sum_bool, diag_true L hL i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]

lemma cauchy_false {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    (∑ i, Real.sqrt ((L.slot (i, false)).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset I).card : ℝ) *
        ∑ i, (L.slot (i, false)).diag L.d := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun _ => (1 : ℝ))
    (fun i => Real.sqrt ((L.slot (i, false)).diag L.d))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (diag_nonneg _ _)]

lemma diagSq_le_pair {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      (((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap)))) *
        (((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L) := by
  set t : ℝ := Real.exp (-L.ret.gap / 2) with htdef
  have ht : (0 : ℝ) < t := Real.exp_pos _
  have ht2 : t ^ 2 = Real.exp (-L.ret.gap) := by
    rw [htdef, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsum_diag_nonneg : (0 : ℝ) ≤
      ∑ i, (L.slot (i, false)).diag L.d :=
    Finset.sum_nonneg fun i _ => diag_nonneg _ _
  have hstep1 : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset I).card : ℝ) * (1 + t) ^ 2 *
        ∑ i, (L.slot (i, false)).diag L.d := by
    rw [sum_sqrt_eq L hL, mul_pow]
    have h := cauchy_false L
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (1 + t))
    calc (1 + t) ^ 2 *
          (∑ i, Real.sqrt ((L.slot (i, false)).diag L.d)) ^ 2
        ≤ (1 + t) ^ 2 * (((Finset.univ : Finset I).card : ℝ) *
            ∑ i, (L.slot (i, false)).diag L.d) := hmul
      _ = ((Finset.univ : Finset I).card : ℝ) * (1 + t) ^ 2 *
            ∑ i, (L.slot (i, false)).diag L.d := by ring
  have hpair_eq : (((Finset.univ : Finset I).card : ℝ) *
        ((1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)))) *
        (∑ j, (L.slot j).diag L.d) =
      ((Finset.univ : Finset I).card : ℝ) * (1 + t) ^ 2 *
        ∑ i, (L.slot (i, false)).diag L.d := by
    rw [sum_diag_eq L hL]
    have hden : (1 : ℝ) + Real.exp (-L.ret.gap) ≠ 0 := by
      have h := Real.exp_pos (-L.ret.gap)
      positivity
    field_simp
  have hpair_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset I).card : ℝ) *
        ((1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap))) := by
    apply mul_nonneg (by positivity)
    apply div_nonneg (sq_nonneg _)
    have h := Real.exp_pos (-L.ret.gap)
    linarith only [h]
  have hsum_le := (Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor.2 L).1
  have hmul := mul_le_mul_of_nonneg_left hsum_le hpair_nonneg
  calc (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2
      ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + t) ^ 2 *
          ∑ i, (L.slot (i, false)).diag L.d := hstep1
    _ = (((Finset.univ : Finset I).card : ℝ) *
          ((1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)))) *
          (∑ j, (L.slot j).diag L.d) := hpair_eq.symm
    _ ≤ (((Finset.univ : Finset I).card : ℝ) *
          ((1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)))) *
          (((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
            (32 * Real.log 20)) * layoutBlemish L) := hmul

lemma pair_factor_bounds {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤
        ((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap))) ∧
      ((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap))) ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧
      ((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap))) ≤
        ((Finset.univ : Finset I).card : ℝ) *
          (1 + 2 * Real.exp (-L.ret.gap / 2)) := by
  set t : ℝ := Real.exp (-L.ret.gap / 2) with htdef
  have ht : (0 : ℝ) < t := Real.exp_pos _
  have ht2 : t ^ 2 = Real.exp (-L.ret.gap) := by
    rw [htdef, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hcard : ((Finset.univ : Finset (I × Bool)).card : ℝ) =
      2 * ((Finset.univ : Finset I).card : ℝ) := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod]
    simp
    ring
  have hcardI : (0 : ℝ) ≤ ((Finset.univ : Finset I).card : ℝ) := by
    positivity
  have hden : (0 : ℝ) < 1 + Real.exp (-L.ret.gap) := by
    have h := Real.exp_pos (-L.ret.gap)
    linarith only [h]
  have hfrac_lo : (1 : ℝ) ≤ (1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)) := by
    rw [le_div_iff₀ hden, ← ht2]
    nlinarith only [ht]
  have hfrac_hi : (1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)) ≤ 2 := by
    rw [div_le_iff₀ hden, ← ht2]
    nlinarith only [sq_nonneg (1 - t)]
  have hfrac_t : (1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)) ≤
      1 + 2 * t := by
    rw [div_le_iff₀ hden, ← ht2]
    nlinarith only [ht, sq_nonneg t,
      mul_nonneg ht.le (sq_nonneg t)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcard]
    have h := mul_le_mul_of_nonneg_left hfrac_lo hcardI
    linarith only [h]
  · rw [hcard]
    have h := mul_le_mul_of_nonneg_left hfrac_hi hcardI
    linarith only [h]
  · exact mul_le_mul_of_nonneg_left hfrac_t hcardI


lemma fee_pos (d : Recipe) : 0 < d.fee := by
  unfold Recipe.fee
  split
  · exact pow_pos d.jitter 2
  · norm_num

lemma slot_cost_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.cost d := by
  unfold Strip.cost
  have h := Conjectures.Bsd.ClosureHwClutchScalarKmono.1 q d
  have hN : (0 : ℝ) ≤ d.N := Nat.cast_nonneg _
  have hdiag : (0 : ℝ) ≤ (d.N : ℝ) * q.diag d :=
    mul_nonneg hN h.2.2.2.2.1
  linarith only [hdiag, h.2.2.2.2.2, (fee_pos d).le]

lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L := by
  unfold layoutBlemish
  refine Finset.sum_nonneg fun i _ => ?_
  exact (Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d).1

lemma bound_mono {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) {r : ℝ} {S : Set Nat.Primes}
    {θ : Nat.Primes → ℝ} (G : Gear r) (R : Tracks S θ) (χ : Color)
    {K K' : ℝ} (hKK : K ≤ K') (h : L.Bound G R χ K) :
    L.Bound G R χ K' := by
  unfold Layout.Bound at h ⊢
  have hcost : (0 : ℝ) ≤ L.cost := by
    unfold Layout.cost
    exact Finset.sum_nonneg fun i _ => slot_cost_nonneg (L.slot i) L.d
  have herr := (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).2.1
  have hcoeff : (0 : ℝ) ≤ L.cost + L.ret.error L.d θ * L.cover := by
    have heq : L.ret.error L.d θ * L.cover = layoutError L θ := rfl
    rw [heq]
    linarith only [hcost, herr]
  have hmul := mul_le_mul_of_nonneg_right hKK hcoeff
  linarith only [h, hmul]

lemma pair_cauchy_g : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 2 → ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) + (G.g ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ → ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) / 2 + (G.g ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) + G.charge / 2 + (1 / 2 - ε) * L.cover + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / 2 → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (G.g ^ 2 / (1000000 * ε)) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2)) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwBadPairDiagAbsorption S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, fun {I E} _ _ _ L _ hL {r} G K χ hr hK ε hε hε2
    δ hδ hδ2 hcmp1 hcmp2 => ?_⟩
  have hreward_diag : L.reward R χ ≤ (4 * C / δ) * L.cover +
      (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
        Real.log (2 / δ)) *
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 :=
    ((hlay L hL χ).1 δ hδ hδ2).2
  have hlogδ : (0 : ℝ) < Real.log (2 / δ) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ]
    linarith only [hδ2]
  have hA_nonneg : (0 : ℝ) ≤
      2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
        Real.log (2 / δ) := by
    have h1 : (0 : ℝ) ≤
        2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ) :=
      div_nonneg (by positivity) hlogδ.le
    linarith only [hC, h1]
  have hpair := diagSq_le_pair L hL
  have hmul := mul_le_mul_of_nonneg_left hpair hA_nonneg
  have hreward : L.reward R χ ≤ (4 * C / δ) * L.cover +
      (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
        Real.log (2 / δ)) *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L := by
    have heq : (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
            Real.log (2 / δ)) *
          ((((Finset.univ : Finset I).card : ℝ) *
            ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
              (1 + Real.exp (-L.ret.gap)))) *
            (((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
              (32 * Real.log 20)) * layoutBlemish L)) =
        (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
            Real.log (2 / δ)) *
          (((Finset.univ : Finset I).card : ℝ) *
            ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
              (1 + Real.exp (-L.ret.gap)))) *
          ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
            (32 * Real.log 20)) * layoutBlemish L := by ring
    linarith only [hreward_diag, hmul, heq]
  have hgear := Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr
  have hg_bound : G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) :=
    hgear.2.2.1
  have hcharge_lo : 2 * r ≤ G.charge := hgear.2.2.2.1
  have hcharge_hi : G.charge ≤ 15 * r := hgear.2.2.2.2.1
  have hdebit_eps :=
    ClosureHwBadPairLedgerCertAux.epsilon_debit L S hL G ε hε
  have hdebit := hdebit_eps
  have hLB0 := ClosureHwBadPairLedgerCertAux.layoutBlemish_nonneg L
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
  have hscalar : wind L.d *
      (L.reward R χ - L.cover - K * layoutError L θ) ≤
      (∑ i, (G.charge * rush L.d none +
        K * (blemish (L.slot i) + 2 * buy (L.slot i) * loss (L.slot i) L.d) -
        recipeEdge L.d G * (L.slot i).mass)) +
      (G.charge * (∑ j : Run L.d, peak L.d j ^ 2 / tag L.d j) +
        K * layoutBlemish L / 4) := by
    rw [ClosureHwBadPairLedgerCertAux.alloc_sum L G K]
    by_cases hb : 0 ≤ L.reward R χ - L.cover - K * layoutError L θ
    · have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          L.reward R χ - L.cover - K * layoutError L θ :=
        mul_le_of_le_one_left hb hwind_hi
      linarith only [hwind_le, hreward, hcmp1, hdebit, hslack]
    · push_neg at hb
      have hwind_le : wind L.d *
          (L.reward R χ - L.cover - K * layoutError L θ) ≤
          (L.reward R χ - L.cover - K * layoutError L θ) / 2 := by
        have h1 : wind L.d *
            (L.reward R χ - L.cover - K * layoutError L θ) ≤
            (1 / 2) * (L.reward R χ - L.cover - K * layoutError L θ) :=
          mul_le_mul_of_nonpos_right hwind_lo hb.le
        linarith only [h1]
      linarith only [hwind_le, hreward, hcmp2, hdebit, hslack]
  obtain ⟨hcert, -⟩ :=
    Conjectures.Bsd.ClosureHwTourSlackAllocation.2.2 L G R χ K hr hK
      hscalar
  obtain ⟨hb1, hb2, hb3⟩ := pair_factor_bounds L
  exact ⟨hcert, hscalar, hdebit, hg_bound, hcharge_lo, hcharge_hi,
    hreward, hb1, hb2, hb3⟩

end ClosureHwGDebitThresholdsBoundAux

open ClosureHwGDebitThresholdsBoundAux in
theorem Conjectures.Bsd.ClosureHwGDebitThresholdsBound : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → G.g ≤ r → r ≤ 500000 → ∀ δ : ℝ, 0 < δ → δ < 2 → (∀ ε : ℝ, 0 < ε → G.g ^ 2 / (1000000 * ε) ≤ r ^ 2 / (1000000 * ε) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + r ^ 2 / (1000000 * ε) ∧ (r ≤ 1000000 * ε → r ^ 2 / (1000000 * ε) ≤ G.charge / 2)) ∧ r ^ 2 / 500000 ≤ G.charge / 2 ∧ G.g ^ 2 / 500000 ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2 ∧ (0 < L.ret.error L.d θ → ∃ K : ℝ, 1 ≤ K ∧ G.charge ≤ K ∧ 4 * C / δ + 2 * (1 / 2 : ℝ) ≤ 1 + K * L.ret.error L.d θ ∧ (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ K * (1 + (L.d.N : ℝ) / 4) ∧ (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ (1 / 2 : ℝ) * L.cover + G.g ^ 2 / 500000 ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ (1 / 2 : ℝ) * L.cover + r ^ 2 / 500000 ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) = ((Finset.univ : Finset (I × Bool)).card : ℝ) * G.charge * 16 * L.d.fee ∧ K * (1 + (L.d.N : ℝ) / 4) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2)) ∧ L.Bound G R χ (1024 * K) ∧ (∀ K' : ℝ, 1024 * K ≤ K' → L.Bound G R χ K')) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ := pair_cauchy_g S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, fun {I E} _ _ _ L _ hL {r} G χ hr hg_le_r hr_le
    δ hδ hδ2 => ?_⟩
  have hcharge_ge : 2 * r ≤ G.charge :=
    (Conjectures.Bsd.ClosureHwGearGainBracketUpper.2 G hr).2.2.2.1
  have hg_sq_le : G.g ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ G.hg.le hg_le_r 2
  have hgeneral : ∀ ε : ℝ, 0 < ε →
      G.g ^ 2 / (1000000 * ε) ≤ r ^ 2 / (1000000 * ε) ∧
      (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
        ε * L.cover + r ^ 2 / (1000000 * ε) ∧
      (r ≤ 1000000 * ε → r ^ 2 / (1000000 * ε) ≤ G.charge / 2) := by
    intro ε hε
    have hdiv : G.g ^ 2 / (1000000 * ε) ≤
        r ^ 2 / (1000000 * ε) :=
      div_le_div_of_nonneg_right hg_sq_le (by positivity)
    have hdebit_eps :=
      ClosureHwBadPairLedgerCertAux.epsilon_debit L S hL G ε hε
    refine ⟨hdiv, by linarith only [hdebit_eps, hdiv], fun hεr => ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1000000 * ε)]
    have h1 : r ^ 2 ≤ (1000000 * ε) * r := by
      calc r ^ 2 = r * r := by ring
        _ ≤ (1000000 * ε) * r :=
          mul_le_mul_of_nonneg_right hεr hr.le
    have h2 : (0 : ℝ) ≤ (G.charge / 2 - r) * (1000000 * ε) :=
      mul_nonneg (by linarith only [hcharge_ge]) (by positivity)
    nlinarith only [h1, h2]
  have hr2_le : r ^ 2 / 500000 ≤ G.charge / 2 := by
    have hsq : r ^ 2 ≤ 500000 * r := by
      calc r ^ 2 = r * r := by ring
        _ ≤ 500000 * r := mul_le_mul_of_nonneg_right hr_le hr.le
    linarith only [hsq, hcharge_ge]
  have hrush_nonneg : (0 : ℝ) ≤
      ∑ i : I × Bool, G.charge * rush L.d none := by
    apply Finset.sum_nonneg
    intro i _
    have hcharge : (0 : ℝ) ≤ G.charge := G.charge_nonneg hr
    have hrush : (0 : ℝ) ≤ rush L.d none := by
      unfold rush
      have hfee := (fee_pos L.d).le
      linarith only [hfee]
    exact mul_nonneg hcharge hrush
  have hdebit_cond : G.g ^ 2 / 500000 ≤
      (∑ i : I × Bool, G.charge * rush L.d none) + G.charge / 2 := by
    have h1 : G.g ^ 2 / 500000 ≤ r ^ 2 / 500000 :=
      div_le_div_of_nonneg_right hg_sq_le (by norm_num)
    linarith only [h1, hr2_le, hrush_nonneg]
  refine ⟨hgeneral, hr2_le, hdebit_cond, fun herr => ?_⟩
  set Q : ℝ := (2 * C + (2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log (2 / δ))) *
      (((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap)))) *
      ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
        (32 * Real.log 20)) with hQdef
  set K : ℝ := max 1 (max G.charge (max
      ((4 * C / δ + 2 * (1 / 2 : ℝ) - 1) / L.ret.error L.d θ)
      (Q / (1 + (L.d.N : ℝ) / 4)))) with hKdef
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hK0 : (0 : ℝ) ≤ K := by linarith only [hK1]
  have hKcharge : G.charge ≤ K :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hKcover_arg : (4 * C / δ + 2 * (1 / 2 : ℝ) - 1) /
        L.ret.error L.d θ ≤ K :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hKlb_arg : Q / (1 + (L.d.N : ℝ) / 4) ≤ K :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcover_cond : 4 * C / δ + 2 * (1 / 2 : ℝ) ≤
      1 + K * L.ret.error L.d θ := by
    have h := (div_le_iff₀ herr).mp hKcover_arg
    linarith only [h]
  have hden_pos : (0 : ℝ) < 1 + (L.d.N : ℝ) / 4 := by
    have hN : (1 : ℝ) ≤ L.d.N := L.d.casts
    linarith only [hN]
  have hlb_cond : Q ≤ K * (1 + (L.d.N : ℝ) / 4) :=
    (div_le_iff₀ hden_pos).mp hKlb_arg
  -- coefficient thresholds at eps = 1 / 2 with the g^2 debit constant
  set Acoef : ℝ := 2 * C + 2 * C *
    Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ)
    with hAdef
  have hQ_eq : Q = Acoef *
      (((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap)))) *
      ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
        (32 * Real.log 20)) := rfl
  have hLB0 : (0 : ℝ) ≤ layoutBlemish L := layoutBlemish_nonneg L
  have hcover0 : (0 : ℝ) ≤ L.cover :=
    (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1
  have hbuyloss := Conjectures.Bsd.ClosureHwBlemishBuylossAbsorption.2.1 L
  have hNpos : (0 : ℝ) < L.d.N :=
    lt_of_lt_of_le zero_lt_one L.d.casts
  have hbuyloss_ge : (L.d.N : ℝ) * layoutBlemish L / 8 ≤
      ∑ i, buy (L.slot i) * loss (L.slot i) L.d := by
    have h := hbuyloss.1
    rw [le_div_iff₀ hNpos] at h
    linarith only [h]
  have hKbudget : K * (1 + (L.d.N : ℝ) / 4) * layoutBlemish L ≤
      K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) := by
    have h1 : K * ((L.d.N : ℝ) * layoutBlemish L / 4) ≤
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) := by
      have h2 := mul_le_mul_of_nonneg_left hbuyloss_ge hK0
      linarith only [h2]
    have heq : K * (1 + (L.d.N : ℝ) / 4) * layoutBlemish L =
        K * layoutBlemish L + K * ((L.d.N : ℝ) * layoutBlemish L / 4) := by
      ring
    rw [heq]
    linarith only [h1]
  have hQ_LB : Q * layoutBlemish L ≤
      K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) := by
    have h1 : Q * layoutBlemish L ≤
        (K * (1 + (L.d.N : ℝ) / 4)) * layoutBlemish L :=
      mul_le_mul_of_nonneg_right hlb_cond hLB0
    have heq : (K * (1 + (L.d.N : ℝ) / 4)) * layoutBlemish L =
        K * (1 + (L.d.N : ℝ) / 4) * layoutBlemish L := by ring
    linarith only [h1, heq, hKbudget]
  have hQ_nonneg : (0 : ℝ) ≤ Q * layoutBlemish L := by
    have hlogδ : (0 : ℝ) < Real.log (2 / δ) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hδ]
      linarith only [hδ2]
    have hA_nonneg : (0 : ℝ) ≤ Acoef := by
      rw [hAdef]
      have h1 : (0 : ℝ) ≤ 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
            Real.log (2 / δ) :=
        div_nonneg (by positivity) hlogδ.le
      linarith only [hC, h1]
    have hF_nonneg : (0 : ℝ) ≤
        (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20) := by
      apply div_nonneg _ (by positivity)
      have hlog20 : (0 : ℝ) < Real.log 20 := Real.log_pos (by norm_num)
      have hlogN : (0 : ℝ) ≤ Real.log ((L.d.N : ℝ) / L.d.η) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ L.d.jitter]
        have h1 := L.d.casts
        have h2 := L.d.small
        linarith only [h1, h2]
      linarith only [hlog20, hlogN]
    rw [hQ_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA_nonneg (by positivity))
      hF_nonneg) hLB0
  have hcover_piece : (4 * C / δ) * L.cover ≤
      (1 - 2 * (1 / 2 : ℝ)) * L.cover + K * layoutError L θ := by
    have h1 := mul_le_mul_of_nonneg_right hcover_cond hcover0
    have heq : (1 + K * L.ret.error L.d θ) * L.cover =
        L.cover + K * layoutError L θ := by
      unfold layoutError
      ring
    have heq2 : (4 * C / δ + 2 * (1 / 2 : ℝ)) * L.cover =
        (4 * C / δ) * L.cover + 2 * (1 / 2 : ℝ) * L.cover := by ring
    linarith only [h1, heq, heq2]
  have hPabs_eq : (4 * C / δ) * L.cover + Acoef *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L =
      (4 * C / δ) * L.cover + Q * layoutBlemish L := by
    rw [hQ_eq]
  have hdebit_half : G.g ^ 2 / (1000000 * (1 / 2 : ℝ)) ≤
      (∑ i : I × Bool, G.charge * rush L.d none) + G.charge / 2 := by
    have heq : G.g ^ 2 / (1000000 * (1 / 2 : ℝ)) =
        G.g ^ 2 / 500000 := by norm_num
    rw [heq]
    exact hdebit_cond
  have hcmp1 : (4 * C / δ) * L.cover + Acoef *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L +
        G.g ^ 2 / (1000000 * (1 / 2 : ℝ)) ≤
      (∑ i : I × Bool, G.charge * rush L.d none) +
        K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) +
        G.charge / 2 + (1 - (1 / 2 : ℝ)) * L.cover +
        K * layoutError L θ := by
    rw [hPabs_eq]
    have hεcover : (0 : ℝ) ≤ (1 / 2 : ℝ) * L.cover := by
      linarith only [hcover0]
    linarith only [hcover_piece, hQ_LB, hdebit_half, hεcover]
  have hcmp2 : ((4 * C / δ) * L.cover + Acoef *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L) / 2 +
        G.g ^ 2 / (1000000 * (1 / 2 : ℝ)) ≤
      (∑ i : I × Bool, G.charge * rush L.d none) +
        K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) +
        G.charge / 2 + (1 / 2 - (1 / 2 : ℝ)) * L.cover +
        K * layoutError L θ / 2 := by
    rw [hPabs_eq]
    linarith only [hcover_piece, hQ_LB, hQ_nonneg, hdebit_half]
  obtain ⟨hcert, hwind, hdebit, hg, hcharge_lo, hcharge_hi, hreward,
      hpf_lo, hpf_hi, hpf_gap⟩ :=
    hlay L hL G K χ hr hK0 (1 / 2) (by norm_num) (by norm_num)
      δ hδ hδ2 hcmp1 hcmp2
  have hrush : (∑ i : I × Bool, G.charge * rush L.d none) =
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * G.charge * 16 *
        L.d.fee := by
    have h := (Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge.2
      L G hr).1
    rw [Finset.card_univ]
    exact h
  obtain ⟨scores, hscores⟩ := hcert
  have hbound : L.Bound G R χ (1024 * K) :=
    Conjectures.Bsd.UpperAbLedgerClutchBudget.2.2 L G R χ K scores
      hr hKcharge hscores
  have hdebit_g : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      (1 / 2 : ℝ) * L.cover + G.g ^ 2 / 500000 := by
    have heq : G.g ^ 2 / (1000000 * (1 / 2 : ℝ)) =
        G.g ^ 2 / 500000 := by norm_num
    linarith only [hdebit, heq]
  have hdebit_r : (∑ i, recipeEdge L.d G * (L.slot i).mass) ≤
      (1 / 2 : ℝ) * L.cover + r ^ 2 / 500000 := by
    have h1 : G.g ^ 2 / 500000 ≤ r ^ 2 / 500000 :=
      div_le_div_of_nonneg_right hg_sq_le (by norm_num)
    linarith only [hdebit_g, h1]
  exact ⟨K, hK1, hKcharge, hcover_cond, hlb_cond,
    ⟨scores, hscores⟩, hwind, hdebit_g, hdebit_r, hg, hcharge_lo,
    hcharge_hi, hreward, hrush, hKbudget, hpf_lo, hpf_hi, hpf_gap,
    hbound, fun K' hK' => bound_mono L G R χ hK' hbound⟩

import Mathlib
import Conjectures.Bsd.ClosureHwPairCauchyAbsorbedLedger
import Conjectures.Bsd.ClosureHwBlemishBuylossAbsorption
import Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- Pair-factor coefficient thresholds against `K`, rush and charge
scalar bound behind `ClutchGameSupply`: the comparison hypotheses of
the absorbed LedgerCert aggregation follow from a cover coefficient
condition, a layoutBlemish coefficient condition against `K (1 + N/4)`
(the buy-loss budget contributes the `K N/4` share), and a debit
constant condition against the rush sum plus `charge / 2`. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPairCoeffThresholdsAux

lemma layoutBlemish_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ layoutBlemish L := by
  unfold layoutBlemish
  refine Finset.sum_nonneg fun i _ => ?_
  exact (Conjectures.Bsd.ClosureHwClutchScalarKmono.1 (L.slot i) L.d).1

lemma debitconst_le_of_log {r m ε : ℝ} (hr : 0 < r) (hm : 1 ≤ m)
    (hε : 0 < ε) (hlog : Real.log (1 + m / r) ≤ r / m) :
    ((r + m) * Real.exp (-(r / m))) ^ 2 / (1000000 * ε) ≤
      r ^ 2 / (1000000 * ε) := by
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm
  have hbase_nonneg : (0 : ℝ) ≤ (r + m) * Real.exp (-(r / m)) := by
    positivity
  have hbase_le : (r + m) * Real.exp (-(r / m)) ≤ r := by
    have h1 : Real.exp (-(r / m)) ≤ (1 + m / r)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_log (by positivity :
        (0 : ℝ) < 1 + m / r)]
      apply inv_anti₀ (Real.exp_pos _)
      exact Real.exp_le_exp.mpr hlog
    have h2 : (r + m) * (1 + m / r)⁻¹ = r := by
      have hr' : r ≠ 0 := hr.ne'
      have hrm : (1 : ℝ) + m / r ≠ 0 := by positivity
      field_simp
    calc (r + m) * Real.exp (-(r / m))
        ≤ (r + m) * (1 + m / r)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by linarith only [hr, hmpos])
      _ = r := h2
  have hsq : ((r + m) * Real.exp (-(r / m))) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ hbase_nonneg hbase_le 2
  calc ((r + m) * Real.exp (-(r / m))) ^ 2 / (1000000 * ε)
      = ((r + m) * Real.exp (-(r / m))) ^ 2 * (1000000 * ε)⁻¹ :=
        div_eq_mul_inv _ _
    _ ≤ r ^ 2 * (1000000 * ε)⁻¹ :=
        mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (by positivity))
    _ = r ^ 2 / (1000000 * ε) := (div_eq_mul_inv _ _).symm

end ClosureHwPairCoeffThresholdsAux

open ClosureHwPairCoeffThresholdsAux in
theorem Conjectures.Bsd.ClosureHwPairCoeffThresholds : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (K : ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → 0 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 2 → 4 * C / δ + 2 * ε ≤ 1 + K * L.ret.error L.d θ → (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ K * (1 + (L.d.N : ℝ) / 4) → (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2 → (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) = ((Finset.univ : Finset (I × Bool)).card : ℝ) * G.charge * 16 * L.d.fee ∧ K * (1 + (L.d.N : ℝ) / 4) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2)) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwPairCauchyAbsorbedLedger S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, fun {I E} _ _ _ L _ hL {r} G K χ hr hK ε hε hε2
    δ hδ hδ2 hcover_cond hlb_cond hdebit_cond => ?_⟩
  -- Abbreviations for the three budget pieces.
  set Acoef : ℝ := 2 * C + 2 * C *
    Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ) with hAdef
  set Q : ℝ := Acoef * (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
    ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
      (32 * Real.log 20)) with hQdef
  have hLB0 : (0 : ℝ) ≤ layoutBlemish L := layoutBlemish_nonneg L
  have hcover0 : (0 : ℝ) ≤ L.cover := by
    have h := (Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge.1
      L S hL G hr).2.1
    nlinarith only [h, sq_nonneg
      (∑ i, (L.slot (i, false)).m * (L.slot (i, false)).b *
        (L.slot (i, false)).ℓ)]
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
      have h2 := mul_le_mul_of_nonneg_left hbuyloss_ge hK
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
    rw [hQdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA_nonneg (by positivity))
      hF_nonneg) hLB0
  have hcover_piece : (4 * C / δ) * L.cover ≤
      (1 - 2 * ε) * L.cover + K * layoutError L θ := by
    have h1 := mul_le_mul_of_nonneg_right hcover_cond hcover0
    have heq : (1 + K * L.ret.error L.d θ) * L.cover =
        L.cover + K * layoutError L θ := by
      unfold layoutError
      ring
    have heq2 : (4 * C / δ + 2 * ε) * L.cover =
        (4 * C / δ) * L.cover + 2 * ε * L.cover := by ring
    linarith only [h1, heq, heq2]
  have hPabs_eq : (4 * C / δ) * L.cover + Acoef *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L =
      (4 * C / δ) * L.cover + Q * layoutBlemish L := by
    rw [hQdef]
  have hcmp1 : (4 * C / δ) * L.cover + Acoef *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L +
        ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) ≤
      (∑ i : I × Bool, G.charge * rush L.d none) +
        K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) +
        G.charge / 2 + (1 - ε) * L.cover + K * layoutError L θ := by
    rw [hPabs_eq]
    have hεcover : (0 : ℝ) ≤ ε * L.cover :=
      mul_nonneg hε.le hcover0
    linarith only [hcover_piece, hQ_LB, hdebit_cond, hεcover]
  have hcmp2 : ((4 * C / δ) * L.cover + Acoef *
        (((Finset.univ : Finset I).card : ℝ) *
          ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
            (1 + Real.exp (-L.ret.gap)))) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L) / 2 +
        ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε) ≤
      (∑ i : I × Bool, G.charge * rush L.d none) +
        K * layoutBlemish L +
        2 * K * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) +
        G.charge / 2 + (1 / 2 - ε) * L.cover +
        K * layoutError L θ / 2 := by
    rw [hPabs_eq]
    linarith only [hcover_piece, hQ_LB, hQ_nonneg, hdebit_cond]
  obtain ⟨hcert, hwind, hdebit, hg, hcharge_lo, hcharge_hi, hreward,
      hpf_lo, hpf_hi, hpf_gap⟩ :=
    hlay L hL G K χ hr hK ε hε hε2 δ hδ hδ2 hcmp1 hcmp2
  have hrush : (∑ i : I × Bool, G.charge * rush L.d none) =
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * G.charge * 16 *
        L.d.fee := by
    have h := (Conjectures.Bsd.ClosureHwEpsilonDebitRushCharge.2
      L G hr).1
    rw [Finset.card_univ]
    exact h
  exact ⟨hcert, hwind, hdebit, hg, hcharge_lo, hcharge_hi, hreward,
    hrush, hKbudget, hpf_lo, hpf_hi, hpf_gap⟩

import Mathlib
import Conjectures.Bsd.ClosureHwPairCoeffThresholds
import Conjectures.Bsd.UpperAbLedgerClutchBudget
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- The debit condition unconditional in the regime `m <= r`,
`r <= 500000` at `eps = 1 / 2` in the absorbed scalar bound behind
`ClutchGameSupply`: the debit constant is then at most
`r ^ 2 / 500000 <= charge / 2`, independent of fee, slot count and
rank.  With `ret.error > 0`, large `K` satisfies the cover and
layoutBlemish coefficient conditions and the resulting `LedgerCert`
gives `Layout.Bound` at `1024 * K`.  `K` depends on the layout. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDebitRegimeBoundAux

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

end ClosureHwDebitRegimeBoundAux

open ClosureHwDebitRegimeBoundAux in
theorem Conjectures.Bsd.ClosureHwDebitRegimeBound : ∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → G.m ≤ r → r ≤ 500000 → ∀ δ : ℝ, 0 < δ → δ < 2 → (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * (1 / 2 : ℝ))) ≤ r ^ 2 / 500000 ∧ r ^ 2 / 500000 ≤ G.charge / 2 ∧ (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * (1 / 2 : ℝ))) ≤ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) + G.charge / 2 ∧ (0 < L.ret.error L.d θ → ∃ K : ℝ, 1 ≤ K ∧ G.charge ≤ K ∧ 4 * C / δ + 2 * (1 / 2 : ℝ) ≤ 1 + K * L.ret.error L.d θ ∧ (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) ≤ K * (1 + (L.d.N : ℝ) / 4) ∧ (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ (1 / 2 : ℝ) * L.cover + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * (1 / 2 : ℝ))) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ (∑ i : I × Bool, G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none) = ((Finset.univ : Finset (I × Bool)).card : ℝ) * G.charge * 16 * L.d.fee ∧ K * (1 + (L.d.N : ℝ) / 4) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * K * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2)) ∧ L.Bound G R χ (1024 * K) ∧ (∀ K' : ℝ, 1024 * K ≤ K' → L.Bound G R χ K')) := by
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwPairCoeffThresholds S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, fun {I E} _ _ _ L _ hL {r} G χ hr hm_le_r hr_le
    δ hδ hδ2 => ?_⟩
  have hmpos : (0 : ℝ) < G.m := lt_of_lt_of_le zero_lt_one G.hm
  have hcharge_ge : 2 * r ≤ G.charge := by
    unfold Gear.charge
    have hexp : 2 / G.m ≤ Real.exp (2 / G.m) - 1 := by
      have h := Real.add_one_le_exp (2 / G.m)
      linarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hexp
      (mul_nonneg hmpos.le hr.le)
    have heq : G.m * r * (2 / G.m) = 2 * r := by
      field_simp
    linarith only [hmul, heq]
  have hbase : (r + G.m) * Real.exp (-(r / G.m)) ≤ r := by
    have hratio : (1 : ℝ) ≤ r / G.m := by
      rw [le_div_iff₀ hmpos]
      linarith only [hm_le_r]
    have hexp_le : Real.exp (-(r / G.m)) ≤ 1 / 2 := by
      have h1 : Real.exp (-(r / G.m)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith only [hratio])
      have h2 : Real.exp (1 : ℝ) ≥ 2 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        linarith only [h]
      have h3 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
        norm_num at h ⊢
        exact h
      linarith only [h1, h3]
    calc (r + G.m) * Real.exp (-(r / G.m))
        ≤ (2 * r) * (1 / 2) :=
          mul_le_mul (by linarith only [hm_le_r]) hexp_le
            (exp_pos _).le (by linarith only [hr])
      _ = r := by ring
  have hdebit_le : ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
        (1000000 * (1 / 2 : ℝ)) ≤ r ^ 2 / 500000 := by
    have hsq : ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbase 2
    have heq : (1000000 : ℝ) * (1 / 2) = 500000 := by norm_num
    rw [heq]
    exact div_le_div_of_nonneg_right hsq (by norm_num)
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
      have := (fee_pos L.d).le
      linarith only [this]
    exact mul_nonneg hcharge hrush
  have hdebit_cond : ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 /
        (1000000 * (1 / 2 : ℝ)) ≤
      (∑ i : I × Bool, G.charge * rush L.d none) + G.charge / 2 := by
    linarith only [hdebit_le, hr2_le, hrush_nonneg]
  refine ⟨hdebit_le, hr2_le, hdebit_cond, fun herr => ?_⟩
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
  obtain ⟨hcert, hwind, hdebit, hg, hcharge_lo, hcharge_hi, hreward,
      hrush, hKbudget, hpf_lo, hpf_hi, hpf_gap⟩ :=
    hlay L hL G K χ hr hK0 (1 / 2) (by norm_num) (by norm_num)
      δ hδ hδ2 hcover_cond hlb_cond hdebit_cond
  obtain ⟨scores, hscores⟩ := hcert
  have hbound : L.Bound G R χ (1024 * K) :=
    Conjectures.Bsd.UpperAbLedgerClutchBudget.2.2 L G R χ K scores
      hr hKcharge hscores
  exact ⟨K, hK1, hKcharge, hcover_cond, hlb_cond,
    ⟨scores, hscores⟩, hwind, hdebit, hg, hcharge_lo, hcharge_hi,
    hreward, hrush, hKbudget, hpf_lo, hpf_hi, hpf_gap, hbound,
    fun K' hK' => bound_mono L G R χ hK' hbound⟩

import Mathlib
import Conjectures.Bsd.ClosureHwPairCauchyAbsorbedLedger
import Conjectures.Bsd.UpperAbLedgerClutchBudget
import Conjectures.Bsd.ClosureHwClutchScalarKmono

open Conjectures.Bsd Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open OAI.NumberTheory.RankCircuits.Assembly
open ClosureHwClutchScalarKmonoAux
open Filter



theorem Conjectures.Bsd.ClosureHwJointLargeKBound : (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ δ : ℝ, 0 < δ → δ < 2 → ∃ K : ℝ, 1 ≤ K ∧ G.charge ≤ K ∧ 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ∧ (∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.wind L.d * (L.reward R χ - L.cover - K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) ≤ (∑ i, (G.charge * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.rush L.d none + K * (Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish (L.slot i) + 2 * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) - Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass)) + (G.charge * (∑ j : Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Run L.d, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.peak L.d j ^ 2 / Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.tag L.d j) + K * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L / 4) ∧ (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.recipeEdge L.d G * (L.slot i).mass) ≤ ε * L.cover + (((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)) ∧ G.g ≤ (r + G.m) * Real.exp (-(r / G.m)) ∧ 2 * r ≤ G.charge ∧ G.charge ≤ 15 * r ∧ L.reward R χ ≤ ((4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) * (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2)) ∧ L.Bound G R χ (1024 * K) ∧ (∀ K' : ℝ, 1024 * K ≤ K' → L.Bound G R χ K')) := by
  intro S hS
  obtain ⟨C, hC, h⟩ := ClosureHwPairCauchyAbsorbedLedger S hS
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hR, hh⟩ := h θ
  refine ⟨R, hR, ?_⟩
  intro I E _ _ _ L _ hl r G χ hr ε he he' δ hd hd'
  have hb : 0 < layoutBlemish L := by
    unfold layoutBlemish
    apply Finset.sum_pos
    · intro i _
      let q := L.slot i
      rw [ClosureHwBlemishExactCostCoverAux.blemish_exact]
      have hq := q.weight
      have hq' := ClosureHwBlemishExactCostCoverAux.strip_b_pos q
      have hx : 0 < 1 - Real.exp (-q.ℓ) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos q.pos))
      have hy : 0 < Real.log (2 / q.ℓ) :=
        Real.log_pos ((lt_div_iff₀ q.pos).mpr (by linarith [q.short]))
      exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos (mul_pos hq hq') _)) hx) hy
    · exact Finset.univ_nonempty
  have ht : 0 ≤ ∑ i, buy (L.slot i) * loss (L.slot i) L.d :=
    Finset.sum_nonneg fun i _ => mul_nonneg (buy_pos _).le (loss_nonneg _ _)
  have herr := layoutError_nonneg L θ
  let A := (4 * C / δ) * L.cover + (2 * C + (2 * C * Real.exp
    ((SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log (2 / δ))) *
    (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
    (1 + Real.exp (-L.ret.gap)))) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
    (32 * Real.log 20)) * layoutBlemish L
  let B := ((r + G.m) * Real.exp (-(r / G.m))) ^ 2 / (1000000 * ε)
  let D := ∑ _i : I × Bool, G.charge * rush L.d none
  let K := max (max 1 G.charge) (max ((A + B - D - G.charge / 2 - (1 - ε) * L.cover) /
    layoutBlemish L) ((A / 2 + B - D - G.charge / 2 - (1 / 2 - ε) * L.cover) / layoutBlemish L))
  have h1 : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hg : G.charge ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk : 0 ≤ K := zero_le_one.trans h1
  have hleft := (div_le_iff₀ hb).mp ((le_max_left _ _).trans (le_max_right _ _) :
    (A + B - D - G.charge / 2 - (1 - ε) * L.cover) / layoutBlemish L ≤ K)
  have hright := (div_le_iff₀ hb).mp ((le_max_right _ _).trans (le_max_right _ _) :
    (A / 2 + B - D - G.charge / 2 - (1 / 2 - ε) * L.cover) / layoutBlemish L ≤ K)
  dsimp only [A, B, D] at hleft hright
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk) ht
  have hq := mul_nonneg hk herr
  obtain ⟨cert, scalar, debit, gain, lo, hi, reward, half, upper, upper'⟩ :=
    hh L hl G K χ hr hk ε he he' δ hd hd'
      (by linarith only [hleft, hp, hq]) (by linarith only [hright, hp, hq])
  refine ⟨K, h1, hg, hb, cert, scalar, debit, gain, lo, hi, reward, half, upper, upper', ?_⟩
  obtain ⟨scores, hs⟩ := cert
  have hbound := UpperAbLedgerClutchBudget.2.2 L G R χ K scores hr hg hs
  refine ⟨hbound, fun K' hK' => ?_⟩
  have hc : 0 ≤ L.cost := by
    unfold Layout.cost
    exact Finset.sum_nonneg fun i _ => (diag_nonneg _ _).trans
      (ClosureHwBlemishExactCostCoverAux.diag_le_cost _ _)
  exact le_trans hbound (add_le_add le_rfl (mul_le_mul_of_nonneg_right hK' (add_nonneg hc herr)))

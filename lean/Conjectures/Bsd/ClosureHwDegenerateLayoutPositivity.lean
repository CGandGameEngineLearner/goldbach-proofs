import Mathlib
import Conjectures.Bsd.ClosureHwSqrtCoverUniformK
import Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound
import Conjectures.Bsd.ClosureHwStripMomentMass

/- Degenerate layout treatment for the two-color scalar bound behind
`ClutchGameSupply`.  Every slot has strictly positive blemish and
buy-loss, so for a nonempty layout `layoutBlemish`, the buy-loss sum,
and `cover` are all strictly positive: the degenerate case
`layoutBlemish + 2 * buy-loss sum = 0` cannot occur.  Hence the
per-layout choice of `K >= 3200` giving `LedgerCert` needs no
positivity hypothesis.  The return-data dependence of `K` remains
isolated in the band-split bound; uniformity is unchanged. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDegenerateLayoutPositivityAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by linarith [q.bank, q.clip]

lemma slot_pos (q : Strip) (d : Recipe) :
    0 < blemish q ∧ 0 < buy q * loss q d ∧
    32 * (q.m * q.b) ^ 2 * q.ℓ ≤ blemish q ∧
    8 * (q.m * q.b) ^ 2 * q.ℓ ≤ buy q * loss q d := by
  obtain ⟨h1, h2⟩ :=
    Conjectures.Bsd.ClosureHwGaussianRewardBlemishBound.2.1 q d
  have hpos : 0 < (q.m * q.b) ^ 2 * q.ℓ :=
    mul_pos (pow_pos (mul_pos q.weight (strip_b_pos q)) 2) q.pos
  exact ⟨by linarith only [h1, hpos], by linarith only [h2, hpos], h1, h2⟩

lemma layout_pos {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) [Nonempty I] :
    0 < layoutBlemish L ∧
    0 < ∑ i, buy (L.slot i) * loss (L.slot i) L.d ∧
    0 < layoutBlemish L +
      2 * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) ∧
    layoutBlemish L +
      2 * (∑ i, buy (L.slot i) * loss (L.slot i) L.d) ≠ 0 ∧
    0 < L.cover := by
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hLB : 0 < layoutBlemish L := by
    unfold layoutBlemish
    refine Finset.sum_pos (fun i _ => (slot_pos (L.slot i) L.d).1) ?_
    exact ⟨(i0, false), Finset.mem_univ _⟩
  have hbuy : 0 < ∑ i, buy (L.slot i) * loss (L.slot i) L.d := by
    refine Finset.sum_pos (fun i _ => (slot_pos (L.slot i) L.d).2.1) ?_
    exact ⟨(i0, false), Finset.mem_univ _⟩
  have hcover : 0 < L.cover := by
    set q := L.slot (i0, false) with hqdef
    have hle := Conjectures.Bsd.ClosureHwStripMomentMass.2 L (i0, false)
    have hexp : Real.exp (-q.ℓ) < 1 := by
      have h := Real.exp_lt_exp.mpr (show -q.ℓ < 0 by linarith only [q.pos])
      rwa [Real.exp_zero] at h
    have hpos : 0 < (q.m * q.b) ^ 2 * q.ℓ * (1 - Real.exp (-q.ℓ)) :=
      mul_pos (mul_pos (pow_pos (mul_pos q.weight (strip_b_pos q)) 2) q.pos)
        (by linarith only [hexp])
    linarith only [hle, hpos]
  exact ⟨hLB, hbuy, by linarith only [hLB, hbuy],
    ne_of_gt (by linarith only [hLB, hbuy]), hcover⟩

end ClosureHwDegenerateLayoutPositivityAux

open ClosureHwDegenerateLayoutPositivityAux in
theorem Conjectures.Bsd.ClosureHwDegenerateLayoutPositivity : (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ∧ 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d ∧ 32 * (q.m * q.b) ^ 2 * q.ℓ ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ∧ 8 * (q.m * q.b) ^ 2 * q.ℓ ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy q * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss q d) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ∧ 0 < (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ 0 < Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L + 2 * (∑ i, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.buy (L.slot i) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.loss (L.slot i) L.d) ≠ 0 ∧ 0 < L.cover) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ), (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) [Nonempty I], L.Legal S → ∀ {r : ℝ} (G : OAI.NumberTheory.RankCircuits.Assembly.Gear r) (χ : Conjectures.Bsd.SeedTests.Window.Color), 0 < r → ∃ K : ℝ, 3200 ≤ K ∧ ∃ scores : I × Bool → Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.Reg L.d → ℝ, Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.LedgerCert L G R χ K scores) := by
  refine ⟨fun q d => slot_pos q d, fun {I E : Type} [Fintype I] [Fintype E] (L : Layout I E) [Nonempty I] =>
      layout_pos L, ?_⟩
  intro S hKF
  obtain ⟨C, hC, hK⟩ :=
    Conjectures.Bsd.ClosureHwSqrtCoverUniformK.2.1 S hKF
  refine ⟨C, hC, ?_⟩
  intro θ R hR I E _ _ L _ hL r G χ hr
  exact hK θ R hR L hL G χ hr (layout_pos L).2.2.1

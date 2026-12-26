import Mathlib
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwDeltaBalanceReward
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwSmallBmCauchyCross

/- Substituting the b m prices into the balanced core.
With A = 2 logp (cost / N), K = log 20 + log (N / eta)
and B the b m sum over slots with ell < 1 / 10, the
balanced core is 20 A + 2 B sqrt (A K) + B ^ 2 / 5.
The linear B term is at most B ^ 2 / 5 + 5 A K, so the
core is at most 20 A + 5 A K + (2 / 5) B ^ 2, and B ^ 2
is priced both by sqrt (2 cover) times the sum of
b m / ell and by (cost / N) times the sum of
1 / (ell taxLog) over the same slots.  Hence the diag
square sum, and under KernelFacts the reward, are
bounded with B eliminated entirely.  The remaining
1 / ell prices still blow up as ell -> 0; the small-slot
sum is quantified, not absorbed, and uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBCorePriceAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwBCorePriceAux

open ClosureHwBCorePriceAux in
theorem Conjectures.Bsd.ClosureHwBCorePrice :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 5 * ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (Real.sqrt (2 * L.cover) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ))) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 5 * ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * ((L.cost / (L.d.N : ℝ)) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), 1 / ((L.slot j).ℓ * (L.slot j).taxLog L.d)))) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 5 * ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (Real.sqrt (2 * L.cover) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ)))))) := by
  intro I E _ _ S L hL
  have hN : (0 : ℝ) < L.d.N := by linarith only [L.d.casts]
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η) with hKdef
  set B : ℝ := ∑ j ∈ Finset.univ.filter
    (fun j => (L.slot j).ℓ < 1 / 10), (L.slot j).b * (L.slot j).m
    with hBdef
  have hcost_pos : (0 : ℝ) ≤ L.cost := by
    have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
    rw [hcost_sum]
    exact Finset.sum_nonneg
      (fun j _ => (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1
        (L.slot j) L.d).2.2.2.2.2.1.le)
  have hA : (0 : ℝ) ≤ A := by
    rw [hAdef]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (logp_pos L.ret.p).le)
      (div_nonneg hcost_pos hN.le)
  have hM : Real.log 10 ≤ Real.log ((L.d.N : ℝ) / L.d.η) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ L.d.jitter]
    have hN1 : (1 : ℝ) ≤ L.d.N := L.d.casts
    nlinarith only [L.d.small, hN1, L.d.jitter]
  have hK : (0 : ℝ) < K := by
    rw [hKdef]
    have h1 : (0 : ℝ) < Real.log 20 := Real.log_pos (by norm_num)
    have h2 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
    linarith only [h1, h2, hM]
  have hB : (0 : ℝ) ≤ B := by
    rw [hBdef]
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  obtain ⟨δ, hδpos, hδ, hdiag, hrew⟩ :=
    Conjectures.Bsd.ClosureHwDeltaBalanceReward L hL
  rw [← hAdef, ← hKdef, ← hBdef] at hdiag hrew
  have hBprice_cover : B ^ 2 ≤ Real.sqrt (2 * L.cover) *
      (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10),
        (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) := by
    have h := ((Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.2
      (1 / 10) (by norm_num) (le_refl _)).2.1
    rw [hBdef]
    exact h
  have hBprice_cost : B ^ 2 ≤ (L.cost / (L.d.N : ℝ)) *
      (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10),
        1 / ((L.slot j).ℓ * (L.slot j).taxLog L.d)) := by
    have h := (Conjectures.Bsd.ClosureHwSmallBmCauchyCross L
      (1 / 10) (by norm_num) (le_refl _)).1
    rw [hBdef]
    exact h
  have hamgm : 2 * B * Real.sqrt (A * K) ≤ B ^ 2 / 5 + 5 * (A * K) := by
    have hs2 : Real.sqrt (A * K) ^ 2 = A * K :=
      Real.sq_sqrt (mul_nonneg hA hK.le)
    nlinarith only [sq_nonneg (B - 5 * Real.sqrt (A * K)), hs2]
  have hcore_cover : 20 * A + 2 * B * Real.sqrt (A * K) + B ^ 2 / 5 ≤
      20 * A + 5 * (A * K) + (2 / 5) * (Real.sqrt (2 * L.cover) *
        (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10),
          (L.slot j).b * (L.slot j).m / (L.slot j).ℓ)) := by
    nlinarith only [hamgm, hBprice_cover]
  have hcore_cost : 20 * A + 2 * B * Real.sqrt (A * K) + B ^ 2 / 5 ≤
      20 * A + 5 * (A * K) + (2 / 5) * ((L.cost / (L.d.N : ℝ)) *
        (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10),
          1 / ((L.slot j).ℓ * (L.slot j).taxLog L.d))) := by
    nlinarith only [hamgm, hBprice_cost]
  refine ⟨δ, hδpos, hδ, ?_, ?_, ?_⟩
  · nlinarith only [hdiag, hcore_cover]
  · nlinarith only [hdiag, hcore_cost]
  · intro hKF
    obtain ⟨C, hC, hθ⟩ := hrew hKF
    refine ⟨C, hC, fun θ => ?_⟩
    obtain ⟨R, hgauss, hr⟩ := hθ θ
    refine ⟨R, hgauss, fun χ => ?_⟩
    have hcoef : (0 : ℝ) ≤
        2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (0 : ℝ) ≤
          4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
          (Real.sqrt_nonneg _)) hlog2.le
      linarith only [hC, h1]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcore_cover
        (by norm_num : (0 : ℝ) ≤ 2)) hcoef
    nlinarith only [hr χ, hmul]

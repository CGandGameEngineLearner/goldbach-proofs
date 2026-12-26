import Mathlib
import Conjectures.Bsd.ClosureHwBalanceCountJoint
import Conjectures.Bsd.ClosureHwBtfalseDyadicBand
import Conjectures.Bsd.ClosureHwPairBoolBtSplit

/- Substituting the half-scale recursion into the
balanced core.  At the explicit balanced threshold
t with 1 / t at most 11 + sqrt (A K), the dyadic
band bound gives B_t^false at most
(66 + 6 sqrt (A K)) sqrt (2 cover) + B_{t / 2}^false
and B_t at most 3 / 2 times that quantity, so the
diag and reward cores rewrite with this quantity
in place of B_t.  One more dyadic step prices
B_{t / 2}^false by (12 / t) sqrt (2 cover) plus
B_{t / 4}^false.  The half-scale false sum remains
unabsorbed and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBalanceHalfRecurseAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwBalanceHalfRecurseAux

open ClosureHwBalanceHalfRecurseAux in
theorem Conjectures.Bsd.ClosureHwBalanceHalfRecurse :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ t δ : ℝ, t = min (1 / 10) (Real.sqrt (2 * L.cover + 1) / (1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))))) ∧ 0 < t ∧ t ≤ 1 / 10 ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ Real.sqrt (2 * L.cover) / t ≤ (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + Real.sqrt (2 * L.cover) / t ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * ((66 + 6 * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m)) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * ((66 + 6 * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m)) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * ((66 + 6 * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m)) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * ((66 + 6 * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m)) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2))) ∧ 1 / t ≤ 11 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (6 / t) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ ((66 + 6 * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (3 / 2) * ((66 + 6 * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m)) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (12 / t) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 4)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (198 + 18 * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 4)), (L.slot (i, false)).b * (L.slot (i, false)).m)) := by
  intro I E _ _ S L hL
  obtain ⟨t, δ, ht_eq, ht_pos, ht10, hδpos, hδ, hu_le, hB_le,
    hdiag, hrew, hinv, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwBalanceCountJoint L hL
  set UF : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t) with hUF
  set UFH : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t / 2) with hUFH
  set UFQ : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t / 4) with hUFQ
  set ULTRA : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < t) with hULTRA
  set Bf : ℝ := ∑ i ∈ UF, (L.slot (i, false)).b *
    (L.slot (i, false)).m with hBfdef
  set Bfh : ℝ := ∑ i ∈ UFH, (L.slot (i, false)).b *
    (L.slot (i, false)).m with hBfhdef
  set Bfq : ℝ := ∑ i ∈ UFQ, (L.slot (i, false)).b *
    (L.slot (i, false)).m with hBfqdef
  set Bt : ℝ := ∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m with hBtdef
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)
    with hKdef
  set s : ℝ := Real.sqrt (A * K) with hsdef
  set U : ℝ := 10 * Real.sqrt (2 * L.cover + 1) + 1 + s with hUdef
  set Q : ℝ := (66 + 6 * s) * Real.sqrt (2 * L.cover) + Bfh
    with hQdef
  have hs_nonneg : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (2 * L.cover) :=
    Real.sqrt_nonneg _
  have hBf_nonneg : (0 : ℝ) ≤ Bf := by
    rw [hBfdef]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (strip_b_pos _).le (L.slot (i, false)).weight.le
  have hBfh_nonneg : (0 : ℝ) ≤ Bfh := by
    rw [hBfhdef]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (strip_b_pos _).le (L.slot (i, false)).weight.le
  have hBt_nonneg : (0 : ℝ) ≤ Bt := by
    rw [hBtdef]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  have hQ_nonneg : (0 : ℝ) ≤ Q := by
    rw [hQdef]
    have h1 : (0 : ℝ) ≤ (66 + 6 * s) * Real.sqrt (2 * L.cover) :=
      mul_nonneg (by linarith only [hs_nonneg]) hsqrt_nonneg
    linarith only [h1, hBfh_nonneg]
  have hpair := Conjectures.Bsd.ClosureHwPairBoolBtSplit
    L hL t ht_pos
  rw [← hUF, ← hULTRA, ← hBfdef, ← hBtdef] at hpair
  obtain ⟨-, -, -, -, -, -, -, -, -, hBt_le, -, -, -, -⟩ := hpair
  have hband : Bf ≤ (6 / t) * Real.sqrt (2 * L.cover) + Bfh := by
    have h := Conjectures.Bsd.ClosureHwBtfalseDyadicBand
      L hL t ht_pos
    rw [← hUF, ← hUFH, ← hBfdef, ← hBfhdef] at h
    linarith only [h.1, h.2.2.1]
  have h6t : (6 / t) * Real.sqrt (2 * L.cover) ≤
      (66 + 6 * s) * Real.sqrt (2 * L.cover) := by
    have h1 : 6 / t ≤ 66 + 6 * s := by
      have heq : (6 : ℝ) / t = 6 * (1 / t) := by ring
      rw [heq]
      nlinarith only [hinv]
    exact mul_le_mul_of_nonneg_right h1 hsqrt_nonneg
  have hBf_Q : Bf ≤ Q := by
    rw [hQdef]
    linarith only [hband, h6t]
  have hBt_Q : Bt ≤ (3 / 2) * Q := by
    have h := mul_le_mul_of_nonneg_left hBf_Q
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith only [hBt_le, h]
  have hband_half : Bfh ≤ (12 / t) * Real.sqrt (2 * L.cover) +
      Bfq := by
    have ht2 : (0 : ℝ) < t / 2 := by linarith only [ht_pos]
    have h := Conjectures.Bsd.ClosureHwBtfalseDyadicBand
      L hL (t / 2) ht2
    have hscale : t / 2 / 2 = t / 4 := by ring
    rw [hscale, ← hUFH, ← hUFQ, ← hBfhdef, ← hBfqdef] at h
    have heq : (6 : ℝ) / (t / 2) = 12 / t := by
      field_simp
      ring
    linarith only [h.1, h.2.2.1, heq]
  have hBf_quarter : Bf ≤ (198 + 18 * s) *
      Real.sqrt (2 * L.cover) + Bfq := by
    have h12t : (12 / t) * Real.sqrt (2 * L.cover) ≤
        (132 + 12 * s) * Real.sqrt (2 * L.cover) := by
      have h1 : 12 / t ≤ 132 + 12 * s := by
        have heq : (12 : ℝ) / t = 12 * (1 / t) := by ring
        rw [heq]
        nlinarith only [hinv]
      exact mul_le_mul_of_nonneg_right h1 hsqrt_nonneg
    have heq : (66 + 6 * s) * Real.sqrt (2 * L.cover) +
          (132 + 12 * s) * Real.sqrt (2 * L.cover) =
        (198 + 18 * s) * Real.sqrt (2 * L.cover) := by ring
    rw [hQdef] at hBf_Q
    linarith only [hBf_Q, hband_half, h12t, heq]
  have hcore_mono : 20 * A + 2 * Bt * s + (2 / 5) * Bt ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2 ≤
      20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2 := by
    have hlin : 2 * Bt * s ≤ 3 * Q * s := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBt_Q
          (by norm_num : (0 : ℝ) ≤ 2)) hs_nonneg
      have heq : 2 * ((3 / 2) * Q) * s = 3 * Q * s := by ring
      rw [heq] at h
      exact h
    have hsq : Bt ^ 2 ≤ ((3 / 2) * Q) ^ 2 :=
      pow_le_pow_left₀ hBt_nonneg hBt_Q 2
    nlinarith only [hlin, hsq]
  have hdiag_goal : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      2 * (20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2) := by
    nlinarith only [hdiag, hcore_mono]
  have hrew_goal : KernelFacts S → ∃ C : ℝ, 0 < C ∧
      ∀ (θ : Nat.Primes → ℝ), ∃ R : Tracks S θ,
        (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
          MeasureTheory.volume.prod (gauss.prod gauss)) ∧
        ∀ (χ : Color), L.reward R χ ≤ 4 * C * L.cover +
          (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
            Real.log 2) *
            (2 * (20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 +
              2 * U * s + (2 / 5) * U ^ 2)) := by
    intro hKF
    obtain ⟨C, hC, hθ⟩ := hrew hKF
    refine ⟨C, hC, fun θ => ?_⟩
    obtain ⟨R, hgauss, hr⟩ := hθ θ
    refine ⟨R, hgauss, fun χ => ?_⟩
    have hcoef : (0 : ℝ) ≤
        2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log 2 := by
      have hlog2 : (0 : ℝ) < Real.log 2 :=
        Real.log_pos (by norm_num)
      have h1 : (0 : ℝ) ≤
          4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
          (Real.sqrt_nonneg _)) hlog2.le
      linarith only [hC, h1]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcore_mono
        (by norm_num : (0 : ℝ) ≤ 2)) hcoef
    nlinarith only [hr χ, hmul]
  exact ⟨t, δ, ht_eq, ht_pos, ht10, hδpos, hδ, hu_le, hB_le,
    hdiag_goal, hrew_goal, hinv, hband, hBf_Q, hBt_Q,
    hband_half, hBf_quarter⟩

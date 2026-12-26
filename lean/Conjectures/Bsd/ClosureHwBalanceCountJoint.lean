import Mathlib
import Conjectures.Bsd.ClosureHwUltraBCore
import Conjectures.Bsd.ClosureHwMomentEllBmCover
import Conjectures.Bsd.ClosureHwUltraSpacingCount

/- The balanced ultra-small threshold with its count
bounds.  With A = 2 logp (cost / N) and
K = log 20 + log (N / eta), the explicit threshold
t = min (1 / 10) (sqrt (2 cover + 1) / (1 + sqrt (A K)))
satisfies 1 / t at most 11 + sqrt (A K) and makes the
cover price sqrt (2 cover) / t at most
U = 10 sqrt (2 cover + 1) + 1 + sqrt (A K).  The diag
and reward cores then contain only B_t at this t plus
U terms, while at the same t the ultra-small count,
the large-ell count, the ultra-small ell sum and the
fraction sum are bounded through 1 / t.  B_t at the
balanced threshold is not absorbed, the ultra-small
count is unbounded and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

theorem Conjectures.Bsd.ClosureHwBalanceCountJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ t δ : ℝ, t = min (1 / 10) (Real.sqrt (2 * L.cover + 1) / (1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))))) ∧ 0 < t ∧ t ≤ 1 / 10 ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ Real.sqrt (2 * L.cover) / t ≤ (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + Real.sqrt (2 * L.cover) / t ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 2 * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 2 * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2))) ∧ 1 / t ≤ 11 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) ∧ ((Finset.univ.filter (fun j => (L.slot j).ℓ < t)).card : ℝ) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), 1 / (L.slot j).ℓ) ∧ ((Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)).card : ℝ) ^ 2 ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), 1 / (L.slot (i, false)).ℓ) ∧ ((Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)).card : ℝ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (11 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) ∧ (∑ j, (L.slot j).ℓ / ((L.slot j).ℓ + t)) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (11 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))))) := by
  intro I E _ _ S L hL
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)
    with hKdef
  set s : ℝ := Real.sqrt (A * K) with hsdef
  set w : ℝ := Real.sqrt (2 * L.cover + 1) with hwdef
  set U : ℝ := 10 * w + 1 + s with hUdef
  set t : ℝ := min (1 / 10) (w / (1 + s)) with htdef
  have hs_nonneg : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hw_pos : (0 : ℝ) < w := by
    rw [hwdef]
    apply Real.sqrt_pos.mpr
    have hcover : (0 : ℝ) ≤ L.cover := by
      have h := (Conjectures.Bsd.ClosureHwMomentEllBmCover.2
        L).2.2.1
      nlinarith only [h, sq_nonneg
        (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
    linarith only [hcover]
  have ht_pos : (0 : ℝ) < t := by
    rw [htdef]
    apply lt_min (by norm_num)
    exact div_pos hw_pos (by linarith only [hs_nonneg])
  have ht10 : t ≤ 1 / 10 := min_le_left _ _
  have hU_nonneg : (0 : ℝ) ≤ U := by
    rw [hUdef]
    linarith only [hw_pos, hs_nonneg]
  have hu_le : Real.sqrt (2 * L.cover) / t ≤ U := by
    have hsqrt_le : Real.sqrt (2 * L.cover) ≤ w := by
      rw [hwdef]
      apply Real.sqrt_le_sqrt
      linarith
    rcases le_total (1 / 10 : ℝ) (w / (1 + s)) with hcase | hcase
    · have ht_eq : t = 1 / 10 := min_eq_left hcase
      rw [ht_eq]
      have h1 : Real.sqrt (2 * L.cover) / (1 / 10 : ℝ) =
          10 * Real.sqrt (2 * L.cover) := by ring
      rw [h1, hUdef]
      nlinarith only [hsqrt_le, hs_nonneg]
    · have ht_eq : t = w / (1 + s) := min_eq_right hcase
      rw [ht_eq]
      have hdiv : Real.sqrt (2 * L.cover) / (w / (1 + s)) =
          (Real.sqrt (2 * L.cover) / w) * (1 + s) := by
        field_simp [hw_pos.ne',
          show (1 : ℝ) + s ≠ 0 by linarith only [hs_nonneg]]
      rw [hdiv]
      have hratio : Real.sqrt (2 * L.cover) / w ≤ 1 := by
        rw [div_le_one hw_pos]
        exact hsqrt_le
      have hratio_nonneg : (0 : ℝ) ≤
          Real.sqrt (2 * L.cover) / w :=
        div_nonneg (Real.sqrt_nonneg _) hw_pos.le
      have hmul := mul_le_mul_of_nonneg_right hratio
        (by linarith only [hs_nonneg] : (0 : ℝ) ≤ 1 + s)
      rw [hUdef]
      nlinarith only [hmul, hw_pos]
  obtain ⟨δ, hδpos, hδ, hB_le, hdiag, hrew⟩ :=
    Conjectures.Bsd.ClosureHwUltraBCore L hL t ht_pos ht10
  rw [← hAdef, ← hKdef, ← hsdef] at hdiag hrew
  set Bt : ℝ := ∑ j ∈ Finset.univ.filter
    (fun j => (L.slot j).ℓ < t), (L.slot j).b * (L.slot j).m
    with hBtdef
  set u : ℝ := Real.sqrt (2 * L.cover) / t with hudef
  have hu_nonneg : (0 : ℝ) ≤ u :=
    div_nonneg (Real.sqrt_nonneg _) ht_pos.le
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    have h := (Conjectures.Bsd.ClosureHwMomentEllBmCover.2
      L).2.2.1
    nlinarith only [h, sq_nonneg
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
  have hu2 : u ^ 2 = 2 * L.cover / t ^ 2 := by
    rw [hudef, div_pow,
      Real.sq_sqrt (by linarith only [hcover_nonneg])]
  have hcore : 20 * A + 2 * Bt * s + 2 * u * s +
        (2 / 5) * Bt ^ 2 + 4 * L.cover / (5 * t ^ 2) ≤
      20 * A + 2 * Bt * s + (2 / 5) * Bt ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2 := by
    have hlin : 2 * u * s ≤ 2 * U * s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu_le (by norm_num))
        hs_nonneg
    have hsq : u ^ 2 ≤ U ^ 2 :=
      pow_le_pow_left₀ hu_nonneg hu_le 2
    have hcover_eq : 4 * L.cover / (5 * t ^ 2) =
        (2 / 5) * u ^ 2 := by
      rw [hu2]
      field_simp [ht_pos.ne']
      ring
    nlinarith only [hlin, hsq, hcover_eq]

  have hcover0 : (0 : ℝ) ≤ L.cover := by
    have h := (Conjectures.Bsd.ClosureHwMomentEllBmCover.2
      L).2.2.1
    nlinarith only [h, sq_nonneg
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
  have hw_ge1 : (1 : ℝ) ≤ w := by
    rw [hwdef, Real.one_le_sqrt]
    linarith only [hcover0]
  have hinv : 1 / t ≤ 11 + s := by
    rcases le_total (1 / 10 : ℝ) (w / (1 + s)) with hcase | hcase
    · have ht_eq : t = 1 / 10 := min_eq_left hcase
      rw [ht_eq]
      norm_num
      linarith only [hs_nonneg]
    · have ht_eq : t = w / (1 + s) := min_eq_right hcase
      rw [ht_eq, one_div_div]
      have h1 : (1 + s) / w ≤ 1 + s := by
        rw [div_le_iff₀ hw_pos]
        nlinarith only [hs_nonneg, hw_ge1]
      linarith only [h1]
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hsp := Conjectures.Bsd.ClosureHwUltraSpacingCount
    L hL t ht_pos
  have hcount := hsp.2.2.1
  have hcountf := hsp.2.2.2.1
  have hultraell := hsp.2.2.2.2.1
  have hge : ((Finset.univ.filter
        (fun j => t ≤ (L.slot j).ℓ)).card : ℝ) ≤
      2 * logp L.ret.p * (11 + s) := by
    have h := hsp.2.2.2.2.2.2.1
    have heq : 2 * logp L.ret.p / t =
        2 * logp L.ret.p * (1 / t) := by ring
    rw [heq] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hinv
      (by linarith only [hlogp]))
  have hbt2 := hsp.2.2.2.2.2.2.2.2
  have hfrac : (∑ j, (L.slot j).ℓ / ((L.slot j).ℓ + t)) ≤
      2 * logp L.ret.p * (11 + s) := by
    have h := hsp.2.2.2.2.2.2.2.1
    have heq : 2 * logp L.ret.p / t =
        2 * logp L.ret.p * (1 / t) := by ring
    rw [heq] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hinv
      (by linarith only [hlogp]))
  refine ⟨t, δ, htdef, ht_pos, ht10, hδpos, hδ, ?_, hB_le,
    ?_, ?_, hinv, hcount, hcountf, hge, hultraell, hbt2, hfrac⟩
  · rw [hUdef, hwdef, hsdef, hAdef, hKdef] at hu_le
    exact hu_le
  · have hgoal : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        2 * (20 * A + 2 * Bt * s + (2 / 5) * Bt ^ 2 +
          2 * U * s + (2 / 5) * U ^ 2) := by
      nlinarith only [hdiag, hcore]
    rw [hBtdef, hUdef, hwdef, hsdef, hAdef, hKdef] at hgoal
    exact hgoal
  · intro hKF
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
      (mul_le_mul_of_nonneg_left hcore
        (by norm_num : (0 : ℝ) ≤ 2)) hcoef
    have hgoal : L.reward R χ ≤ 4 * C * L.cover +
        (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log 2) *
          (2 * (20 * A + 2 * Bt * s + (2 / 5) * Bt ^ 2 +
            2 * U * s + (2 / 5) * U ^ 2)) := by
      nlinarith only [hr χ, hmul]
    rw [hBtdef, hUdef, hwdef, hsdef, hAdef, hKdef] at hgoal
    exact hgoal

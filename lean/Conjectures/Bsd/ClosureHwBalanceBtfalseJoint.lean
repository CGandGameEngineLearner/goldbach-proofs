import Mathlib
import Conjectures.Bsd.ClosureHwBalanceCountJoint
import Conjectures.Bsd.ClosureHwPairBoolBtSplit
import Conjectures.Bsd.ClosureHwSqrtpQuarterInterface

/- The balanced threshold with the false-slot sum.
At the explicit balanced t the diag and reward
cores contain B_t, and the pair split
B_t = (1 + exp (-gap / 2)) B_t^false with
B_t <= (3 / 2) B_t^false rewrites both cores with
only B_t^false, at coefficients 3 and 9 / 10.
The false count, ell sum, large-ell count and
Cauchy price are recorded at the same t.
B_t^false at the balanced threshold is not
absorbed, the count is unbounded and uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBalanceBtfalseJointAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwBalanceBtfalseJointAux

open ClosureHwBalanceBtfalseJointAux in
theorem Conjectures.Bsd.ClosureHwBalanceBtfalseJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ t δ : ℝ, t = min (1 / 10) (Real.sqrt (2 * L.cover + 1) / (1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))))) ∧ 0 < t ∧ t ≤ 1 / 10 ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ Real.sqrt (2 * L.cover) / t ≤ (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + Real.sqrt (2 * L.cover) / t ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2))) ∧ 1 / t ≤ 11 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) = (1 + Real.exp (-L.ret.gap / 2)) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (3 / 2) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ ((Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)).card : ℝ) ^ 2 ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), 1 / (L.slot (i, false)).ℓ) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ((Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)).card : ℝ) = 2 * ((Finset.univ.filter (fun i => t ≤ (L.slot (i, false)).ℓ)).card : ℝ) ∧ ((Finset.univ.filter (fun i => t ≤ (L.slot (i, false)).ℓ)).card : ℝ) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (11 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 ≤ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m / (L.slot (i, false)).ℓ) ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 ≤ (3 * Real.sqrt (2 * L.cover)) * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m / (L.slot (i, false)).ℓ)) := by
  intro I E _ _ S L hL
  obtain ⟨t, δ, ht_eq, ht_pos, ht10, hδpos, hδ, hu_le, hB_le,
    hdiag, hrew, hinv, -, hcountf, hge, hultraell, hbt2, -⟩ :=
    Conjectures.Bsd.ClosureHwBalanceCountJoint L hL
  set e : ℝ := Real.exp (-L.ret.gap / 2) with hedef
  set UF : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t) with hUF
  set ULTRA : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < t) with hULTRA
  set GEF : Finset I := Finset.univ.filter
    (fun i => t ≤ (L.slot (i, false)).ℓ) with hGEF
  set GE : Finset (I × Bool) := Finset.univ.filter
    (fun j => t ≤ (L.slot j).ℓ) with hGE
  set Bf : ℝ := ∑ i ∈ UF, (L.slot (i, false)).b *
    (L.slot (i, false)).m with hBfdef
  set Bt : ℝ := ∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m with hBtdef
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)
    with hKdef
  set s : ℝ := Real.sqrt (A * K) with hsdef
  set U : ℝ := 10 * Real.sqrt (2 * L.cover + 1) + 1 + s with hUdef
  have hs_nonneg : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hpair := Conjectures.Bsd.ClosureHwPairBoolBtSplit L hL t ht_pos
  rw [← hUF, ← hULTRA, ← hedef, ← hBfdef, ← hBtdef] at hpair
  obtain ⟨-, -, -, -, -, hBt_eq, hEllBm_eq, hBmEll_eq, hBf_le,
    hBt_le, -, -, hell_eq, -⟩ := hpair
  have hBf_nonneg : (0 : ℝ) ≤ Bf := by
    rw [hBfdef]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (strip_b_pos _).le (L.slot (i, false)).weight.le
  have hBt_nonneg : (0 : ℝ) ≤ Bt := by
    rw [hBtdef]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  have hcore_mono : 20 * A + 2 * Bt * s + (2 / 5) * Bt ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2 ≤
      20 * A + 3 * Bf * s + (9 / 10) * Bf ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2 := by
    have hlin : 2 * Bt * s ≤ 3 * Bf * s := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBt_le
          (by norm_num : (0 : ℝ) ≤ 2)) hs_nonneg
      have heq : 2 * ((3 / 2) * Bf) * s = 3 * Bf * s := by ring
      rw [heq] at h
      exact h
    have hsq : Bt ^ 2 ≤ ((3 / 2) * Bf) ^ 2 :=
      pow_le_pow_left₀ hBt_nonneg hBt_le 2
    nlinarith only [hlin, hsq]
  have hdiag_goal : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      2 * (20 * A + 3 * Bf * s + (9 / 10) * Bf ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2) := by
    nlinarith only [hdiag, hcore_mono]
  have hrew_goal : KernelFacts S → ∃ C : ℝ, 0 < C ∧
      ∀ (θ : Nat.Primes → ℝ), ∃ R : Tracks S θ,
        (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
          MeasureTheory.volume.prod (gauss.prod gauss)) ∧
        ∀ (χ : Color), L.reward R χ ≤ 4 * C * L.cover +
          (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
            Real.log 2) *
            (2 * (20 * A + 3 * Bf * s + (9 / 10) * Bf ^ 2 +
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
  have hellf : (∑ i ∈ UF, (L.slot (i, false)).ℓ) ≤
      logp L.ret.p := by
    linarith only [hell_eq, hultraell]
  have hℓ : ∀ i : I, (L.slot (i, true)).ℓ =
      (L.slot (i, false)).ℓ := fun i => (hL.pairs i).ℓ
  have hprod_ge : GE = GEF ×ˢ Finset.univ := by
    ext ⟨i, b⟩
    simp only [hGE, hGEF, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_product, true_and, and_true]
    cases b with
    | false => simp
    | true => rw [hℓ i]
  have hcard_ge : (GE.card : ℝ) = 2 * (GEF.card : ℝ) := by
    rw [hprod_ge, Finset.card_product]
    simp
    ring
  have hgef : (GEF.card : ℝ) ≤ logp L.ret.p * (11 + s) := by
    nlinarith only [hge, hcard_ge]
  have hcauchy_f : Bf ^ 2 ≤
      (∑ i ∈ UF, (L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m) *
        ∑ i ∈ UF, (L.slot (i, false)).b *
          (L.slot (i, false)).m / (L.slot (i, false)).ℓ := by
    rw [hBt_eq, hEllBm_eq, hBmEll_eq] at hbt2
    have he_pos : (0 : ℝ) < e := by
      rw [hedef]
      exact Real.exp_pos _
    have ha : (0 : ℝ) < (1 + e) ^ 2 := by positivity
    have hform : (1 + e) ^ 2 * (Bf ^ 2) ≤
        (1 + e) ^ 2 *
          ((∑ i ∈ UF, (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m) *
            ∑ i ∈ UF, (L.slot (i, false)).b *
              (L.slot (i, false)).m / (L.slot (i, false)).ℓ) := by
      have heq1 : ((1 + e) * Bf) ^ 2 = (1 + e) ^ 2 * (Bf ^ 2) := by
        ring
      have heq2 : ((1 + e) * ∑ i ∈ UF, (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m) *
            ((1 + e) * ∑ i ∈ UF, (L.slot (i, false)).b *
              (L.slot (i, false)).m / (L.slot (i, false)).ℓ) =
          (1 + e) ^ 2 *
            ((∑ i ∈ UF, (L.slot (i, false)).ℓ *
                (L.slot (i, false)).b * (L.slot (i, false)).m) *
              ∑ i ∈ UF, (L.slot (i, false)).b *
                (L.slot (i, false)).m /
                (L.slot (i, false)).ℓ) := by ring
      rw [heq1, heq2] at hbt2
      exact hbt2
    exact le_of_mul_le_mul_left hform ha
  have hellbmf_le : (∑ i ∈ UF, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
      3 * Real.sqrt (2 * L.cover) := by
    have hsum_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ≤ 3 * Real.sqrt (2 * L.cover) :=
      (Conjectures.Bsd.ClosureHwSqrtpQuarterInterface.1 L).2.2.1
    have hsub : (∑ j ∈ ULTRA, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun j _ _ => mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le
    rw [hEllBm_eq] at hsub
    have he_pos : (0 : ℝ) < e := by
      rw [hedef]
      exact Real.exp_pos _
    have hnonneg : (0 : ℝ) ≤ ∑ i ∈ UF, (L.slot (i, false)).ℓ *
        (L.slot (i, false)).b * (L.slot (i, false)).m :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (L.slot (i, false)).pos.le
          (strip_b_pos _).le) (L.slot (i, false)).weight.le
    nlinarith only [hsub, hsum_le, hnonneg, he_pos]
  have hbmell_nonneg : (0 : ℝ) ≤ ∑ i ∈ UF,
      (L.slot (i, false)).b * (L.slot (i, false)).m /
        (L.slot (i, false)).ℓ :=
    Finset.sum_nonneg fun i _ =>
      div_nonneg (mul_nonneg (strip_b_pos _).le
        (L.slot (i, false)).weight.le) (L.slot (i, false)).pos.le
  have hcauchy_cover : Bf ^ 2 ≤
      (3 * Real.sqrt (2 * L.cover)) *
        ∑ i ∈ UF, (L.slot (i, false)).b *
          (L.slot (i, false)).m / (L.slot (i, false)).ℓ := by
    have h := mul_le_mul_of_nonneg_right hellbmf_le hbmell_nonneg
    linarith only [hcauchy_f, h]
  exact ⟨t, δ, ht_eq, ht_pos, ht10, hδpos, hδ, hu_le, hB_le,
    hdiag_goal, hrew_goal, hinv, hBt_eq, hBf_le, hBt_le, hcountf,
    hellf, hcard_ge, hgef, hcauchy_f, hcauchy_cover⟩

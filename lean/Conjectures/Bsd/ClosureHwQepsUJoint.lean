import Mathlib
import Conjectures.Bsd.ClosureHwBalanceTerminateQprice
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- The joint price of Q_eps against U at the
balanced t.  Since sqrt (2 cover) is at most
U / 10, eps Q_eps is at most (6 / 5) U and
Q_eps is at most (6 / (5 eps)) U, and the diag
and reward cores substitute with that bound.
Q_eps is at most U exactly when eps reaches
12 sqrt (2 cover) / U, and then the core reduces
to 20 A + 5 U s + (13 / 10) U ^ 2.  Below the
threshold Q_eps still blows up like 1 / eps and
uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwQepsUJointAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwQepsUJointAux

open ClosureHwQepsUJointAux in
theorem Conjectures.Bsd.ClosureHwQepsUJoint :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ t A s U : ℝ, 0 < t ∧ t ≤ 1 / 10 ∧ A = (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) ∧ s = Real.sqrt (A * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) ∧ 0 ≤ s ∧ U = 10 * Real.sqrt (2 * L.cover + 1) + 1 + s ∧ 0 < U ∧ Real.sqrt (2 * L.cover) ≤ U / 10 ∧ 12 * Real.sqrt (2 * L.cover) ≤ (6 / 5) * U ∧ ∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ∃ Q : ℝ, Q = ((12 / ε) * Real.sqrt (2 * L.cover)) ∧ 0 ≤ Q ∧ ε * Q = 12 * Real.sqrt (2 * L.cover) ∧ Q ≤ ((6 / (5 * ε)) * U) ∧ (Q ≤ U ↔ 12 * Real.sqrt (2 * L.cover) / U ≤ ε) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * A + 3 * ((6 / (5 * ε)) * U) * s + (9 / 10) * ((6 / (5 * ε)) * U) ^ 2 + 2 * U * s + (2 / 5) * U ^ 2) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * A + 3 * ((6 / (5 * ε)) * U) * s + (9 / 10) * ((6 / (5 * ε)) * U) ^ 2 + 2 * U * s + (2 / 5) * U ^ 2))) ∧ (12 * Real.sqrt (2 * L.cover) / U ≤ ε → Q ≤ U ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * A + 5 * U * s + (13 / 10) * U ^ 2) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * A + 5 * U * s + (13 / 10) * U ^ 2))))) := by
  intro I E _ _ S L hL
  obtain ⟨t, δ, ht_eq, ht_pos, ht10, hδpos, hδ, hu_le, hB_le,
    hcond, hexists⟩ :=
    Conjectures.Bsd.ClosureHwBalanceTerminateQprice L hL
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)
    with hKdef
  set s : ℝ := Real.sqrt (A * K) with hsdef
  set U : ℝ := 10 * Real.sqrt (2 * L.cover + 1) + 1 + s with hUdef
  have hs_nonneg : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (2 * L.cover) :=
    Real.sqrt_nonneg _
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    have hneg : (0 : ℝ) ≤ L.moment (-1 / 2) := by
      rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.1]
      refine Finset.sum_nonneg fun j _ => ?_
      have h1 : (0 : ℝ) ≤ 1 - Real.exp (-(L.slot j).ℓ) := by
        have h : Real.exp (-(L.slot j).ℓ) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by linarith only [(L.slot j).pos])
        rw [Real.exp_zero] at h
        linarith only [h]
      exact mul_nonneg (mul_nonneg (mul_nonneg (strip_b_pos _).le
        (L.slot j).weight.le) (Real.exp_pos _).le) h1
    have hhalf : (0 : ℝ) ≤ L.moment (1 / 2) := by
      rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le)
          (Real.exp_pos _).le
    unfold Layout.cover
    exact mul_nonneg hneg hhalf
  have hsqrt_le : Real.sqrt (2 * L.cover) ≤
      Real.sqrt (2 * L.cover + 1) :=
    Real.sqrt_le_sqrt (by linarith only [hcover_nonneg])
  have hU_pos : (0 : ℝ) < U := by
    rw [hUdef]
    have h1 : (0 : ℝ) ≤ Real.sqrt (2 * L.cover + 1) :=
      Real.sqrt_nonneg _
    linarith only [h1, hs_nonneg]
  have hsqrt_U : Real.sqrt (2 * L.cover) ≤ U / 10 := by
    rw [hUdef]
    nlinarith only [hsqrt_le, hs_nonneg,
      Real.sqrt_nonneg (2 * L.cover + 1)]
  have h12 : 12 * Real.sqrt (2 * L.cover) ≤ (6 / 5) * U := by
    nlinarith only [hsqrt_U, hU_pos]
  refine ⟨t, A, s, U, ht_pos, ht10, rfl, rfl, hs_nonneg, rfl,
    hU_pos, hsqrt_U, h12, fun ε hε hge => ?_⟩
  obtain ⟨n, hn_lt, hpow, hbf, hbt, hdiag, hrew⟩ := hcond ε hε hge
  set Q : ℝ := (12 / ε) * Real.sqrt (2 * L.cover) with hQdef
  have hQ_nonneg : (0 : ℝ) ≤ Q :=
    mul_nonneg (by positivity) hsqrt_nonneg
  have hεQ : ε * Q = 12 * Real.sqrt (2 * L.cover) := by
    rw [hQdef]
    field_simp
  have hQ_ub : Q ≤ (6 / (5 * ε)) * U := by
    rw [hQdef, div_mul_eq_mul_div, div_le_iff₀ hε]
    have heq : (6 / (5 * ε)) * U * ε = (6 / 5) * U := by
      field_simp
    have h1 : 12 * Real.sqrt (2 * L.cover) ≤ (6 / 5) * U := h12
    nlinarith only [h1, heq, hε]
  have hiff : Q ≤ U ↔ 12 * Real.sqrt (2 * L.cover) / U ≤ ε := by
    constructor
    · intro h
      rw [div_le_iff₀ hU_pos]
      have h1 := mul_le_mul_of_nonneg_left h hε.le
      rw [hεQ] at h1
      have heq : ε * U = U * ε := by ring
      linarith only [h1, heq]
    · intro h
      rw [div_le_iff₀ hU_pos] at h
      have h1 : ε * Q ≤ ε * U := by
        rw [hεQ]
        have heq : ε * U = U * ε := by ring
        linarith only [h, heq]
      exact le_of_mul_le_mul_left h1 hε
  have hcore_mono : ∀ Q' : ℝ, Q ≤ Q' → 0 ≤ Q' →
      20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 + 2 * U * s +
          (2 / 5) * U ^ 2 ≤
        20 * A + 3 * Q' * s + (9 / 10) * Q' ^ 2 + 2 * U * s +
          (2 / 5) * U ^ 2 := by
    intro Q' hQQ' hQ'
    have hlin : 3 * Q * s ≤ 3 * Q' * s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQQ' (by norm_num)) hs_nonneg
    have hsq : Q ^ 2 ≤ Q' ^ 2 :=
      pow_le_pow_left₀ hQ_nonneg hQQ' 2
    nlinarith only [hlin, hsq]
  have hdiag_ub : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      2 * (20 * A + 3 * ((6 / (5 * ε)) * U) * s +
        (9 / 10) * ((6 / (5 * ε)) * U) ^ 2 + 2 * U * s +
        (2 / 5) * U ^ 2) := by
    have h := hcore_mono _ hQ_ub
      (mul_nonneg (by positivity) hU_pos.le)
    nlinarith only [hdiag, h]
  have hrew_ub : KernelFacts S → ∃ C : ℝ, 0 < C ∧
      ∀ (θ : Nat.Primes → ℝ), ∃ R : Tracks S θ,
        (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
          MeasureTheory.volume.prod (gauss.prod gauss)) ∧
        ∀ (χ : Color), L.reward R χ ≤ 4 * C * L.cover +
          (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
            Real.log 2) *
            (2 * (20 * A + 3 * ((6 / (5 * ε)) * U) * s +
              (9 / 10) * ((6 / (5 * ε)) * U) ^ 2 + 2 * U * s +
              (2 / 5) * U ^ 2)) := by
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
    have h := hcore_mono _ hQ_ub
      (mul_nonneg (by positivity) hU_pos.le)
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
      hcoef
    nlinarith only [hr χ, hmul]
  refine ⟨Q, rfl, hQ_nonneg, hεQ, hQ_ub, hiff, hdiag_ub, hrew_ub,
    fun hthresh => ?_⟩
  have hQU : Q ≤ U := hiff.mpr hthresh
  have hcore_U : 20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 +
        2 * U * s + (2 / 5) * U ^ 2 ≤
      20 * A + 5 * U * s + (13 / 10) * U ^ 2 := by
    have h := hcore_mono U hQU hU_pos.le
    nlinarith only [h]
  refine ⟨hQU, by nlinarith only [hdiag, hcore_U], fun hKF => ?_⟩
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
    (mul_le_mul_of_nonneg_left hcore_U
      (by norm_num : (0 : ℝ) ≤ 2)) hcoef
  nlinarith only [hr χ, hmul]

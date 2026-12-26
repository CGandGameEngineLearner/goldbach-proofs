import Mathlib
import Conjectures.Bsd.ClosureHwBalanceCountJoint
import Conjectures.Bsd.ClosureHwDyadicIterateTerminate
import Conjectures.Bsd.ClosureHwPairBoolBtSplit

/- The Q price of iterating at the balanced t
all the way to termination.  If every false ell
is at least eps, the termination layer count
gives B_t^false at most (12 / eps) sqrt (2 cover)
and B_t at most 3 / 2 times that, so the diag
and reward cores substitute completely with no
unabsorbed smaller-scale false sum.  The price
blows up as eps tends to zero, eps depends on
the layout, and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwBalanceTerminateQpriceAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwBalanceTerminateQpriceAux

open ClosureHwBalanceTerminateQpriceAux in
theorem Conjectures.Bsd.ClosureHwBalanceTerminateQprice :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∃ t δ : ℝ, t = min (1 / 10) (Real.sqrt (2 * L.cover + 1) / (1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))))) ∧ 0 < t ∧ t ≤ 1 / 10 ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ Real.sqrt (2 * L.cover) / t ≤ (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + Real.sqrt (2 * L.cover) / t ∧ (∀ ε : ℝ, 0 < ε → (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) → ∃ n : ℕ, t / 2 ^ n < ε ∧ (2 : ℝ) ^ n ≤ 1 + 2 * t / ε ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ ((12 / ε) * Real.sqrt (2 * L.cover)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (3 / 2) * ((12 / ε) * Real.sqrt (2 * L.cover)) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * ((12 / ε) * Real.sqrt (2 * L.cover)) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * ((12 / ε) * Real.sqrt (2 * L.cover)) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * ((12 / ε) * Real.sqrt (2 * L.cover)) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * ((12 / ε) * Real.sqrt (2 * L.cover)) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2)))) ∧ (∃ ε : ℝ, ∃ n : ℕ, 0 < ε ∧ (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) ∧ t / 2 ^ n < ε ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover)) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (3 / 2) * ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover)) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover)) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover)) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 3 * ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover)) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (9 / 10) * ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover)) ^ 2 + 2 * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (10 * Real.sqrt (2 * L.cover + 1) + 1 + Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)))) ^ 2))))) := by
  intro I E _ _ S L hL
  obtain ⟨t, δ, ht_eq, ht_pos, ht10, hδpos, hδ, hu_le, hB_le,
    hdiag, hrew, hinv, -, -, -, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwBalanceCountJoint L hL
  set UF : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t) with hUF
  set ULTRA : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < t) with hULTRA
  set Bf : ℝ := ∑ i ∈ UF, (L.slot (i, false)).b *
    (L.slot (i, false)).m with hBfdef
  set Bt : ℝ := ∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m with hBtdef
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)
    with hKdef
  set s : ℝ := Real.sqrt (A * K) with hsdef
  set U : ℝ := 10 * Real.sqrt (2 * L.cover + 1) + 1 + s with hUdef
  have hs_nonneg : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (2 * L.cover) :=
    Real.sqrt_nonneg _
  have hBt_nonneg : (0 : ℝ) ≤ Bt := by
    rw [hBtdef]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  have hpair := Conjectures.Bsd.ClosureHwPairBoolBtSplit
    L hL t ht_pos
  rw [← hUF, ← hULTRA, ← hBfdef, ← hBtdef] at hpair
  obtain ⟨-, -, -, -, -, -, -, -, -, hBt_le, -, -, -, -⟩ := hpair
  have hiter := (Conjectures.Bsd.ClosureHwDyadicIterateTerminate
    L hL t ht_pos)
  have hcore_of : ∀ Q : ℝ, 0 ≤ Q → Bt ≤ (3 / 2) * Q →
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        2 * (20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 +
          2 * U * s + (2 / 5) * U ^ 2) ∧
      (KernelFacts S → ∃ C : ℝ, 0 < C ∧
        ∀ (θ : Nat.Primes → ℝ), ∃ R : Tracks S θ,
          (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
            MeasureTheory.volume.prod (gauss.prod gauss)) ∧
          ∀ (χ : Color), L.reward R χ ≤ 4 * C * L.cover +
            (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
              Real.log 2) *
              (2 * (20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 +
                2 * U * s + (2 / 5) * U ^ 2))) := by
    intro Q hQ hBtQ
    have hcore_mono : 20 * A + 2 * Bt * s + (2 / 5) * Bt ^ 2 +
          2 * U * s + (2 / 5) * U ^ 2 ≤
        20 * A + 3 * Q * s + (9 / 10) * Q ^ 2 +
          2 * U * s + (2 / 5) * U ^ 2 := by
      have hlin : 2 * Bt * s ≤ 3 * Q * s := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBtQ
            (by norm_num : (0 : ℝ) ≤ 2)) hs_nonneg
        have heq : 2 * ((3 / 2) * Q) * s = 3 * Q * s := by ring
        rw [heq] at h
        exact h
      have hsq : Bt ^ 2 ≤ ((3 / 2) * Q) ^ 2 :=
        pow_le_pow_left₀ hBt_nonneg hBtQ 2
      nlinarith only [hlin, hsq]
    constructor
    · nlinarith only [hdiag, hcore_mono]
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
        (mul_le_mul_of_nonneg_left hcore_mono
          (by norm_num : (0 : ℝ) ≤ 2)) hcoef
      nlinarith only [hr χ, hmul]
  have hcond : ∀ ε : ℝ, 0 < ε →
      (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) →
      ∃ n : ℕ, t / 2 ^ n < ε ∧ (2 : ℝ) ^ n ≤ 1 + 2 * t / ε ∧
        Bf ≤ (12 / ε) * Real.sqrt (2 * L.cover) ∧
        Bt ≤ (3 / 2) * ((12 / ε) * Real.sqrt (2 * L.cover)) ∧
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
          2 * (20 * A +
            3 * ((12 / ε) * Real.sqrt (2 * L.cover)) * s +
            (9 / 10) * ((12 / ε) * Real.sqrt (2 * L.cover)) ^ 2 +
            2 * U * s + (2 / 5) * U ^ 2) ∧
        (KernelFacts S → ∃ C : ℝ, 0 < C ∧
          ∀ (θ : Nat.Primes → ℝ), ∃ R : Tracks S θ,
            (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ =
              MeasureTheory.volume.prod (gauss.prod gauss)) ∧
            ∀ (χ : Color), L.reward R χ ≤ 4 * C * L.cover +
              (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
                Real.log 2) *
                (2 * (20 * A +
                  3 * ((12 / ε) * Real.sqrt (2 * L.cover)) * s +
                  (9 / 10) *
                    ((12 / ε) * Real.sqrt (2 * L.cover)) ^ 2 +
                  2 * U * s + (2 / 5) * U ^ 2))) := by
    intro ε hε hge
    have hexists : ∃ n : ℕ, t / 2 ^ n < ε := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
        (show (0 : ℝ) < ε / t by positivity)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      have h1 : t * (1 / 2 : ℝ) ^ n < ε := by
        have h := mul_lt_mul_of_pos_left hn ht_pos
        have heq : t * (ε / t) = ε := by
          field_simp
        linarith only [h, heq]
      have heq : t / 2 ^ n = t * (1 / 2 : ℝ) ^ n := by
        rw [div_pow, one_pow]
        ring
      linarith only [h1, heq]
    set n : ℕ := Nat.find hexists with hndef
    have hn_lt : t / 2 ^ n < ε := Nat.find_spec hexists
    have hn_cases : n = 0 ∨ ε ≤ t / 2 ^ (n - 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact Or.inl h0
      · right
        have hmin : ¬ t / 2 ^ (n - 1) < ε :=
          Nat.find_min hexists (Nat.sub_lt hpos one_pos)
        linarith only [hmin]
    have hprev' : n = 0 ∨ ε * (2 : ℝ) ^ n ≤ 2 * t := by
      cases hn_cases with
      | inl h0 => exact Or.inl h0
      | inr hprev =>
        right
        have hn_pos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · rw [h0] at hn_lt hprev
            simp only [pow_zero, Nat.zero_sub, div_one] at hn_lt hprev
            linarith only [hn_lt, hprev, ht_pos]
          · exact hpos
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.pos_iff_ne_zero.mp hn_pos)
        rw [hm] at hprev ⊢
        simp only [Nat.succ_sub_one, pow_succ] at hprev ⊢
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h1 : ε * (2 : ℝ) ^ m ≤ t := by
          have h := mul_le_mul_of_nonneg_right hprev h2m.le
          have heq : (t / 2 ^ m) * (2 : ℝ) ^ m = t := by
            field_simp
          linarith only [h, heq]
        nlinarith only [h1]
    have hpow_le : (2 : ℝ) ^ n ≤ 1 + 2 * t / ε := by
      cases hprev' with
      | inl h0 =>
        rw [h0]
        simp only [pow_zero]
        have h1 : (0 : ℝ) ≤ 2 * t / ε := by positivity
        linarith only [h1]
      | inr h3 =>
        have h4 : (2 : ℝ) ^ n ≤ 2 * t / ε := by
          rw [le_div_iff₀ hε]
          linarith only [h3]
        linarith only [h4]
    have hprice : (6 / t) * ((2 : ℝ) ^ n - 1) ≤ 12 / ε := by
      cases hprev' with
      | inl h0 =>
        rw [h0]
        simp only [pow_zero]
        have h1 : (0 : ℝ) ≤ 12 / ε := by positivity
        linarith only [h1]
      | inr h3 =>
        have h4 : (2 : ℝ) ^ n - 1 ≤ 2 * t / ε := by
          have h5 : (2 : ℝ) ^ n ≤ 2 * t / ε := by
            rw [le_div_iff₀ hε]
            linarith only [h3]
          linarith only [h5]
        rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos]
        have heq : 12 / ε * t = 6 * (2 * t / ε) := by ring
        nlinarith only [h4, heq, ht_pos, hε]
    have hzero :
        (∑ i ∈ Finset.univ.filter
            (fun i => (L.slot (i, false)).ℓ < t / 2 ^ n),
            (L.slot (i, false)).b * (L.slot (i, false)).m) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      linarith only [hi, hn_lt, hge i]
    have hBf_le : Bf ≤ (12 / ε) * Real.sqrt (2 * L.cover) := by
      have h := hiter.1 n
      rw [← hUF, ← hBfdef] at h
      have hmul := mul_le_mul_of_nonneg_right hprice
        hsqrt_nonneg
      linarith only [h, hzero, hmul]
    have hQ_nonneg : (0 : ℝ) ≤
        (12 / ε) * Real.sqrt (2 * L.cover) :=
      mul_nonneg (by positivity) hsqrt_nonneg
    have hBtQ : Bt ≤
        (3 / 2) * ((12 / ε) * Real.sqrt (2 * L.cover)) := by
      have h := mul_le_mul_of_nonneg_left hBf_le
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith only [hBt_le, h]
    obtain ⟨hdiagQ, hrewQ⟩ := hcore_of _ hQ_nonneg hBtQ
    exact ⟨n, hn_lt, hpow_le, hBf_le, hBtQ, hdiagQ, hrewQ⟩
  obtain ⟨ε, n, hε, hε_le, hn_lt, hzero, hBf_price, -⟩ :=
    hiter.2.2.2
  have hBf_le : Bf ≤
      (6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover) := by
    rw [hBfdef, hUF]
    exact hBf_price
  have hQ_nonneg : (0 : ℝ) ≤
      (6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) ≤ (6 / t) * ((2 : ℝ) ^ n - 1) :=
      mul_nonneg (by positivity) (by linarith only [h1])
    exact mul_nonneg h2 hsqrt_nonneg
  have hBtQ : Bt ≤ (3 / 2) *
      ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover)) := by
    have h := mul_le_mul_of_nonneg_left hBf_le
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith only [hBt_le, h]
  obtain ⟨hdiagQ, hrewQ⟩ := hcore_of _ hQ_nonneg hBtQ
  refine ⟨t, δ, ht_eq, ht_pos, ht10, hδpos, hδ, hu_le, hB_le,
    hcond, ε, n, hε, hε_le, hn_lt, ?_, ?_, hdiagQ, hrewQ⟩
  · exact hBf_le
  · exact hBtQ

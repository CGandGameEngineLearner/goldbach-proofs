import Mathlib
import Conjectures.Bsd.ClosureHwDyadicIterateTerminate
import Conjectures.Bsd.ClosureHwPairBoolBtSplit

/- Termination layers and the smallest-ell input.
If every false ell is at least delta, the least
layer count n with t / 2 ^ n < delta satisfies
2 ^ n at most 1 + 2 t / delta, so the dyadic band
price (6 / t) (2 ^ n - 1) is at most 12 / delta
and B_t^false is at most (12 / delta) sqrt
(2 cover): the termination price depends only on
the smallest-ell lower bound delta.  That uniform
lower bound is itself the missing input, the
ultra-small count is unbounded, and uniform
Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwTerminateLayersMinellAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwTerminateLayersMinellAux

open ClosureHwTerminateLayersMinellAux in
theorem Conjectures.Bsd.ClosureHwTerminateLayersMinell :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → ((∀ i : I, t ≤ (L.slot (i, false)).ℓ) → (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) = 0) ∧ ∀ δ : ℝ, 0 < δ → (∀ i : I, δ ≤ (L.slot (i, false)).ℓ) → ∃ n : ℕ, t / 2 ^ n < δ ∧ (n = 0 ∨ δ ≤ t / 2 ^ (n - 1)) ∧ (2 : ℝ) ^ n ≤ 1 + 2 * t / δ ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2 ^ n)), (L.slot (i, false)).b * (L.slot (i, false)).m) = 0 ∧ (6 / t) * ((2 : ℝ) ^ n - 1) ≤ 12 / δ ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (12 / δ) * Real.sqrt (2 * L.cover) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((12 / δ) * Real.sqrt (2 * L.cover))) := by
  intro I E _ _ S L hL t ht
  set e : ℝ := Real.exp (-L.ret.gap / 2) with hedef
  have he_pos : (0 : ℝ) < e := by
    rw [hedef]
    exact Real.exp_pos _
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (2 * L.cover) :=
    Real.sqrt_nonneg _
  have hiter := (Conjectures.Bsd.ClosureHwDyadicIterateTerminate
    L hL t ht).1
  constructor
  · intro hge
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    linarith only [hi, hge i]
  · intro δ hδ hge
    have hexists : ∃ n : ℕ, t / 2 ^ n < δ := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
        (show (0 : ℝ) < δ / t by positivity)
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      have h1 : t * (1 / 2 : ℝ) ^ n < δ := by
        have h := mul_lt_mul_of_pos_left hn ht
        have heq : t * (δ / t) = δ := by
          field_simp
        linarith only [h, heq]
      have heq : t / 2 ^ n = t * (1 / 2 : ℝ) ^ n := by
        rw [div_pow, one_pow]
        ring
      linarith only [h1, heq]
    set n : ℕ := Nat.find hexists with hndef
    have hn_lt : t / 2 ^ n < δ := Nat.find_spec hexists
    have hn_cases : n = 0 ∨ δ ≤ t / 2 ^ (n - 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact Or.inl h0
      · right
        have hmin : ¬ t / 2 ^ (n - 1) < δ :=
          Nat.find_min hexists (Nat.sub_lt hpos one_pos)
        linarith only [hmin]
    have hkey : n = 0 ∨ δ * (2 : ℝ) ^ n ≤ 2 * t := by
      cases hn_cases with
      | inl h0 => exact Or.inl h0
      | inr hprev =>
        right
        have hn_pos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · rw [h0] at hn_lt hprev
            simp only [pow_zero, Nat.zero_sub, div_one] at hn_lt hprev
            linarith only [hn_lt, hprev, ht]
          · exact hpos
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.pos_iff_ne_zero.mp hn_pos)
        rw [hm] at hprev ⊢
        simp only [Nat.succ_sub_one, pow_succ] at hprev ⊢
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have h1 : δ * (2 : ℝ) ^ m ≤ t := by
          have h := mul_le_mul_of_nonneg_right hprev h2m.le
          have heq : (t / 2 ^ m) * (2 : ℝ) ^ m = t := by
            field_simp
          linarith only [h, heq]
        nlinarith only [h1]
    have hpow_le : (2 : ℝ) ^ n ≤ 1 + 2 * t / δ := by
      cases hkey with
      | inl h0 =>
        rw [h0]
        simp only [pow_zero]
        have h1 : (0 : ℝ) ≤ 2 * t / δ := by positivity
        linarith only [h1]
      | inr h3 =>
        have h4 : (2 : ℝ) ^ n ≤ 2 * t / δ := by
          rw [le_div_iff₀ hδ]
          linarith only [h3]
        linarith only [h4]
    have hzero :
        (∑ i ∈ Finset.univ.filter
            (fun i => (L.slot (i, false)).ℓ < t / 2 ^ n),
            (L.slot (i, false)).b * (L.slot (i, false)).m) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      linarith only [hi, hn_lt, hge i]
    have hprice : (6 / t) * ((2 : ℝ) ^ n - 1) ≤ 12 / δ := by
      cases hkey with
      | inl h0 =>
        rw [h0]
        simp only [pow_zero]
        have h1 : (0 : ℝ) ≤ 12 / δ := by positivity
        linarith only [h1]
      | inr h3 =>
        have h4 : (2 : ℝ) ^ n - 1 ≤ 2 * t / δ := by
          have h5 : (2 : ℝ) ^ n ≤ 2 * t / δ := by
            rw [le_div_iff₀ hδ]
            linarith only [h3]
          linarith only [h5]
        rw [div_mul_eq_mul_div, div_le_iff₀ ht]
        have heq : 12 / δ * t = 6 * (2 * t / δ) := by ring
        nlinarith only [h4, heq, ht, hδ]
    have hbf_le :
        (∑ i ∈ Finset.univ.filter
            (fun i => (L.slot (i, false)).ℓ < t),
            (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
          (12 / δ) * Real.sqrt (2 * L.cover) := by
      have h := hiter n
      have hmul := mul_le_mul_of_nonneg_right hprice
        hsqrt_nonneg
      linarith only [h, hzero, hmul]
    have hbt_le :
        (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < t),
            (L.slot j).b * (L.slot j).m) ≤
          (1 + e) * ((12 / δ) * Real.sqrt (2 * L.cover)) := by
      have hpair := Conjectures.Bsd.ClosureHwPairBoolBtSplit
        L hL t ht
      rw [← hedef] at hpair
      have hbt_eq := hpair.2.2.2.2.2.1
      have h1e : (0 : ℝ) ≤ 1 + e := by linarith only [he_pos]
      rw [hbt_eq]
      exact mul_le_mul_of_nonneg_left hbf_le h1e
    exact ⟨n, hn_lt, hn_cases, hpow_le, hzero, hprice,
      hbf_le, hbt_le⟩

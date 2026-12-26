import Mathlib
import Conjectures.Bsd.ClosureHwBtfalseDyadicBand
import Conjectures.Bsd.ClosureHwPairBoolBtSplit

/- Iteration and termination of the dyadic band
absorption for the false-slot ultra-small sum.
Iterating the band bound at scales t, t / 2, ...
gives B_t^false at most (6 / t) (2 ^ n - 1)
sqrt (2 cover) plus the smaller scale
B_{t / 2 ^ n}^false, with the band price doubling
at each scale and summing geometrically.  The
slot set is finite, so a positive eps bounds every
false ell from below and the iteration terminates
once t / 2 ^ n < eps.  The number of scales and
eps depend on the layout, the price grows
geometrically, and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDyadicIterateTerminateAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwDyadicIterateTerminateAux

open ClosureHwDyadicIterateTerminateAux in
theorem Conjectures.Bsd.ClosureHwDyadicIterateTerminate :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → (∀ n : ℕ, (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover) + (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2 ^ n)), (L.slot (i, false)).b * (L.slot (i, false)).m)) ∧ (∀ n : ℕ, (∑ j ∈ Finset.range n, 6 / (t / 2 ^ j)) = (6 / t) * ((2 : ℝ) ^ n - 1)) ∧ (∀ j : ℕ, 6 / (t / 2 ^ (j + 1)) = 2 * (6 / (t / 2 ^ j))) ∧ ∃ ε : ℝ, ∃ n : ℕ, 0 < ε ∧ (∀ i : I, ε ≤ (L.slot (i, false)).ℓ) ∧ t / 2 ^ n < ε ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t / 2 ^ n)), (L.slot (i, false)).b * (L.slot (i, false)).m) = 0 ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ (6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ≤ (1 + Real.exp (-L.ret.gap / 2)) * ((6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover))) := by
  intro I E _ _ S L hL t ht
  set e : ℝ := Real.exp (-L.ret.gap / 2) with hedef
  have he_pos : (0 : ℝ) < e := by
    rw [hedef]
    exact Real.exp_pos _
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (2 * L.cover) :=
    Real.sqrt_nonneg _
  have hstep : ∀ s : ℝ, 0 < s →
      (∑ i ∈ Finset.univ.filter
          (fun i => (L.slot (i, false)).ℓ < s),
          (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
        (6 / s) * Real.sqrt (2 * L.cover) +
          ∑ i ∈ Finset.univ.filter
            (fun i => (L.slot (i, false)).ℓ < s / 2),
            (L.slot (i, false)).b * (L.slot (i, false)).m := by
    intro s hs
    have h := Conjectures.Bsd.ClosureHwBtfalseDyadicBand
      L hL s hs
    linarith only [h.1, h.2.2.1]
  have hiter : ∀ n : ℕ,
      (∑ i ∈ Finset.univ.filter
          (fun i => (L.slot (i, false)).ℓ < t),
          (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
        (6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover) +
          ∑ i ∈ Finset.univ.filter
            (fun i => (L.slot (i, false)).ℓ < t / 2 ^ n),
            (L.slot (i, false)).b * (L.slot (i, false)).m := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hs_pos : (0 : ℝ) < t / 2 ^ n := by positivity
      have h := hstep (t / 2 ^ n) hs_pos
      have hscale : t / 2 ^ n / 2 = t / 2 ^ (n + 1) := by
        rw [pow_succ]
        field_simp
      rw [hscale] at h
      have hprice : (6 / (t / 2 ^ n)) * Real.sqrt (2 * L.cover) =
          (6 / t) * (2 : ℝ) ^ n * Real.sqrt (2 * L.cover) := by
        field_simp
      have heq : (6 / t) * ((2 : ℝ) ^ (n + 1) - 1) *
            Real.sqrt (2 * L.cover) =
          (6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover) +
            (6 / t) * (2 : ℝ) ^ n * Real.sqrt (2 * L.cover) := by
        rw [pow_succ]
        ring
      linarith only [ih, h, hprice, heq]
  have hgeom : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, 6 / (t / 2 ^ j)) =
        (6 / t) * ((2 : ℝ) ^ n - 1) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (6 : ℝ) / (t / 2 ^ n) = (6 / t) * 2 ^ n := by
        field_simp
      rw [hterm, pow_succ]
      ring
  have hdouble : ∀ j : ℕ,
      (6 : ℝ) / (t / 2 ^ (j + 1)) = 2 * (6 / (t / 2 ^ j)) := by
    intro j
    rw [pow_succ]
    field_simp
  obtain ⟨ε, hε_pos, hε_le⟩ :
      ∃ ε : ℝ, 0 < ε ∧
        ∀ i : I, ε ≤ (L.slot (i, false)).ℓ := by
    by_cases hI : Nonempty I
    · obtain ⟨i0⟩ := hI
      refine ⟨Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩
        (fun i => (L.slot (i, false)).ℓ), ?_, fun i => ?_⟩
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
          ⟨i0, Finset.mem_univ i0⟩
          (fun i => (L.slot (i, false)).ℓ)
        rw [hj]
        exact (L.slot (j, false)).pos
      · exact Finset.inf'_le _ (Finset.mem_univ i)
    · refine ⟨1, one_pos, fun i => ?_⟩
      exact absurd ⟨i⟩ hI
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ε / t by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hn_lt : t / 2 ^ n < ε := by
    have h1 : t * (1 / 2 : ℝ) ^ n < ε := by
      have h := mul_lt_mul_of_pos_left hn ht
      have heq : t * (ε / t) = ε := by
        field_simp
      linarith only [h, heq]
    have heq : t / 2 ^ n = t * (1 / 2 : ℝ) ^ n := by
      rw [div_pow, one_pow]
      ring
    linarith only [h1, heq]
  have hzero :
      (∑ i ∈ Finset.univ.filter
          (fun i => (L.slot (i, false)).ℓ < t / 2 ^ n),
          (L.slot (i, false)).b * (L.slot (i, false)).m) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ,
      true_and] at hi
    linarith only [hi, hn_lt, hε_le i]
  have hbf_le :
      (∑ i ∈ Finset.univ.filter
          (fun i => (L.slot (i, false)).ℓ < t),
          (L.slot (i, false)).b * (L.slot (i, false)).m) ≤
        (6 / t) * ((2 : ℝ) ^ n - 1) * Real.sqrt (2 * L.cover) := by
    have h := hiter n
    linarith only [h, hzero]
  have hbt_le :
      (∑ j ∈ Finset.univ.filter (fun j => (L.slot j).ℓ < t),
          (L.slot j).b * (L.slot j).m) ≤
        (1 + e) * ((6 / t) * ((2 : ℝ) ^ n - 1) *
          Real.sqrt (2 * L.cover)) := by
    have hpair := Conjectures.Bsd.ClosureHwPairBoolBtSplit
      L hL t ht
    rw [← hedef] at hpair
    have hbt_eq := hpair.2.2.2.2.2.1
    have h1e : (0 : ℝ) ≤ 1 + e := by linarith only [he_pos]
    rw [hbt_eq]
    exact mul_le_mul_of_nonneg_left hbf_le h1e
  exact ⟨hiter, hgeom, hdouble, ε, n, hε_pos, hε_le, hn_lt,
    hzero, hbf_le, hbt_le⟩

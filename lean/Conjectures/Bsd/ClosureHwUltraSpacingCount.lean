import Mathlib
import Conjectures.Bsd.ClosureHwEllBandwidthDiag

/- Ultra-small spacing and count for a legal layout.
Disjoint bands give the order separation between any
two slots.  The ell bandwidth bounds the truncated ell
sum, the ultra-small ell sum and the number of slots
with ell at least t.  Cauchy with weights ell then
bounds the square of the ultra-small count by the
bandwidth times the sum of 1 / ell over ultra-small
slots, so that price blows up at least quadratically
in the count, and the ultra-small b m sum squared is
at most the ell-weighted sum times the b m / ell sum.
The ultra-small count itself is unbounded and the
ultra-small sum is not absorbed; uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwUltraSpacingCountAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

lemma cauchy_price {ι : Type} (s : Finset ι)
    (a w p : ι → ℝ) (hw : ∀ j ∈ s, 0 < w j)
    (hp : ∀ j ∈ s, a j ^ 2 / w j ≤ p j) :
    (∑ j ∈ s, a j) ^ 2 ≤
      (∑ j ∈ s, w j) * (∑ j ∈ s, p j) := by
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun j => Real.sqrt (w j))
    (fun j => a j / Real.sqrt (w j))
  have hfg : (∑ j ∈ s, Real.sqrt (w j) *
        (a j / Real.sqrt (w j))) = ∑ j ∈ s, a j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_div_cancel₀]
    exact Real.sqrt_ne_zero'.mpr (hw j hj)
  have hf : (∑ j ∈ s, Real.sqrt (w j) ^ 2) =
      ∑ j ∈ s, w j :=
    Finset.sum_congr rfl fun j hj =>
      Real.sq_sqrt (hw j hj).le
  have hg : (∑ j ∈ s, (a j / Real.sqrt (w j)) ^ 2) ≤
      ∑ j ∈ s, p j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have heq : (a j / Real.sqrt (w j)) ^ 2 =
        a j ^ 2 / w j := by
      rw [div_pow, Real.sq_sqrt (hw j hj).le]
    rw [heq]
    exact hp j hj
  rw [hfg, hf] at hcauchy
  have hw_nonneg : (0 : ℝ) ≤ ∑ j ∈ s, w j :=
    Finset.sum_nonneg fun j hj => (hw j hj).le
  exact le_trans hcauchy
    (mul_le_mul_of_nonneg_left hg hw_nonneg)

end ClosureHwUltraSpacingCountAux

open ClosureHwUltraSpacingCountAux in
theorem Conjectures.Bsd.ClosureHwUltraSpacingCount :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → (∀ j j' : I × Bool, j ≠ j' → (L.slot j).x + (L.slot j).ℓ ≤ (L.slot j').x ∨ (L.slot j').x + (L.slot j').ℓ ≤ (L.slot j).x) ∧ (∑ j, min (L.slot j).ℓ t) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ((Finset.univ.filter (fun j => (L.slot j).ℓ < t)).card : ℝ) ^ 2 ≤ (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), 1 / (L.slot j).ℓ) ∧ ((Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)).card : ℝ) ^ 2 ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), 1 / (L.slot (i, false)).ℓ) ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (∑ i ∈ (Finset.univ.filter (fun i => (L.slot (i, false)).ℓ < t)), (L.slot (i, false)).ℓ) ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ ((Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ)).card : ℝ) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t ∧ (∑ j, (L.slot j).ℓ / ((L.slot j).ℓ + t)) ≤ 2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ)) := by
  intro I E _ _ S L hL t ht
  have hbw := Conjectures.Bsd.ClosureHwEllBandwidthDiag L hL
  have hfalse_ell : (∑ i, (L.slot (i, false)).ℓ) ≤
      logp L.ret.p := hbw.1
  have hall_ell : (∑ j, (L.slot j).ℓ) ≤
      2 * logp L.ret.p := hbw.2.1
  have hcard_ge : ((Finset.univ.filter
        (fun j => t ≤ (L.slot j).ℓ)).card : ℝ) ≤
      2 * logp L.ret.p / t := (hbw.2.2.1 t ht).2.1
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  set ULTRA : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < t) with hULTRA
  set ULTRAF : Finset I := Finset.univ.filter
    (fun i => (L.slot (i, false)).ℓ < t) with hULTRAF
  have hspacing : ∀ j j' : I × Bool, j ≠ j' →
      (L.slot j).x + (L.slot j).ℓ ≤ (L.slot j').x ∨
      (L.slot j').x + (L.slot j').ℓ ≤ (L.slot j).x := by
    intro j j' hjj
    by_contra hcon
    push Not at hcon
    set y : ℝ := min ((L.slot j).x + (L.slot j).ℓ)
      ((L.slot j').x + (L.slot j').ℓ) with hydef
    have hy1 : y ∈ (L.slot j).band := by
      unfold Strip.band
      rw [Set.mem_Ioc]
      constructor
      · rw [hydef]
        have h1 : (L.slot j).x <
            (L.slot j).x + (L.slot j).ℓ := by
          linarith only [(L.slot j).pos]
        have h2 : (L.slot j).x <
            (L.slot j').x + (L.slot j').ℓ := hcon.2
        exact lt_min h1 h2
      · exact min_le_left _ _
    have hy2 : y ∈ (L.slot j').band := by
      unfold Strip.band
      rw [Set.mem_Ioc]
      constructor
      · rw [hydef]
        have h1 : (L.slot j').x <
            (L.slot j).x + (L.slot j).ℓ := hcon.1
        have h2 : (L.slot j').x <
            (L.slot j').x + (L.slot j').ℓ := by
          linarith only [(L.slot j').pos]
        exact lt_min h1 h2
      · exact min_le_right _ _
    exact hjj (hL.separate j j' y hy1 hy2)
  have hmin_sum : (∑ j, min (L.slot j).ℓ t) ≤
      2 * logp L.ret.p := by
    refine le_trans (Finset.sum_le_sum fun j _ =>
      min_le_left _ _) hall_ell
  have hultra_ell : (∑ j ∈ ULTRA, (L.slot j).ℓ) ≤
      2 * logp L.ret.p := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ULTRA) (fun j _ _ =>
        (L.slot j).pos.le)) hall_ell
  have hultraf_ell : (∑ i ∈ ULTRAF,
        (L.slot (i, false)).ℓ) ≤ logp L.ret.p := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ULTRAF) (fun i _ _ =>
        (L.slot (i, false)).pos.le)) hfalse_ell
  have hcount_all : (ULTRA.card : ℝ) ^ 2 ≤
      (2 * logp L.ret.p) *
        (∑ j ∈ ULTRA, 1 / (L.slot j).ℓ) := by
    have h := cauchy_price ULTRA (fun _ => 1)
      (fun j => (L.slot j).ℓ) (fun j => 1 / (L.slot j).ℓ)
      (fun j _ => (L.slot j).pos)
      (fun j _ => by
        rw [div_le_iff₀ (L.slot j).pos]
        have heq : 1 / (L.slot j).ℓ * (L.slot j).ℓ = 1 := by
          field_simp [(L.slot j).pos.ne']
        linarith only [heq])
    have hcard : (∑ _j ∈ ULTRA, (1 : ℝ)) =
        (ULTRA.card : ℝ) := by simp
    rw [hcard] at h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_right hultra_ell
    exact Finset.sum_nonneg fun j _ =>
      div_nonneg (by norm_num) (L.slot j).pos.le
  have hcount_false : (ULTRAF.card : ℝ) ^ 2 ≤
      logp L.ret.p *
        (∑ i ∈ ULTRAF, 1 / (L.slot (i, false)).ℓ) := by
    have h := cauchy_price ULTRAF (fun _ => 1)
      (fun i => (L.slot (i, false)).ℓ)
      (fun i => 1 / (L.slot (i, false)).ℓ)
      (fun i _ => (L.slot (i, false)).pos)
      (fun i _ => by
        rw [div_le_iff₀ (L.slot (i, false)).pos]
        have heq : 1 / (L.slot (i, false)).ℓ *
            (L.slot (i, false)).ℓ = 1 := by
          field_simp [(L.slot (i, false)).pos.ne']
        linarith only [heq])
    have hcard : (∑ _i ∈ ULTRAF, (1 : ℝ)) =
        (ULTRAF.card : ℝ) := by simp
    rw [hcard] at h
    refine le_trans h ?_
    apply mul_le_mul_of_nonneg_right hultraf_ell
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (by norm_num) (L.slot (i, false)).pos.le
  have hfrac : (∑ j, (L.slot j).ℓ / ((L.slot j).ℓ + t)) ≤
      2 * logp L.ret.p / t := by
    rw [le_div_iff₀ ht]
    have hterm : ∀ j : I × Bool,
        (L.slot j).ℓ / ((L.slot j).ℓ + t) * t ≤ (L.slot j).ℓ := by
      intro j
      have hden : (0 : ℝ) < (L.slot j).ℓ + t := by
        linarith only [(L.slot j).pos, ht]
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith only [(L.slot j).pos, ht,
        mul_pos (L.slot j).pos ht]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [← Finset.sum_mul] at hsum
    linarith only [hsum, hall_ell]
  have hbt : (∑ j ∈ ULTRA, (L.slot j).b * (L.slot j).m) ^ 2 ≤
      (∑ j ∈ ULTRA,
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) *
      (∑ j ∈ ULTRA,
        (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) := by
    refine cauchy_price ULTRA
      (fun j => (L.slot j).b * (L.slot j).m)
      (fun j => (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)
      (fun j => (L.slot j).b * (L.slot j).m / (L.slot j).ℓ)
      (fun j _ => mul_pos (mul_pos (L.slot j).pos
        (strip_b_pos _)) (L.slot j).weight)
      (fun j _ => by
        have hpos : (0 : ℝ) < (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m :=
          mul_pos (mul_pos (L.slot j).pos
            (strip_b_pos _)) (L.slot j).weight
        rw [div_le_iff₀ hpos]
        have heq : (L.slot j).b * (L.slot j).m / (L.slot j).ℓ *
              ((L.slot j).ℓ * (L.slot j).b * (L.slot j).m) =
            ((L.slot j).b * (L.slot j).m) ^ 2 := by
          field_simp [(L.slot j).pos.ne'] <;> ring
        linarith only [heq])
  exact ⟨hspacing, hmin_sum, hcount_all, hcount_false,
    hultra_ell, hultraf_ell, hcard_ge, hfrac, hbt⟩

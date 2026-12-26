import Mathlib
import Conjectures.Bsd.ClosureHwXNormalizeSource
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- Translating every x by a constant c keeps a
Legal layout Legal: the Pair x difference, band
separation by translation, and span with c on
both sides all persist.  Moment a scales by
exp (c / 2) at a = 1 / 2 and exp (-c / 2) at
a = -1 / 2, while cover, B_t and the squared diag
sum are invariant.  Hence Legal layouts with the
same cover have all false x arbitrarily large or
arbitrarily small: no absolute x normalization
comes from Legal, ret or d, and uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwXTranslateLegalAux

def shiftStrip (c : ℝ) (q : Strip) : Strip where
  x := q.x + c
  ℓ := q.ℓ
  m := q.m
  C := q.C
  b := q.b
  σ := q.σ
  pos := q.pos
  short := q.short
  weight := q.weight
  clip := q.clip
  bank := q.bank
  sign := q.sign

def shiftLayout {I E : Type} (c : ℝ) (L : Layout I E) :
    Layout I E where
  d := L.d
  ret := L.ret
  slot := fun j => shiftStrip c (L.slot j)
  step := L.step

lemma legal_shift {I E : Type} {S : Set Nat.Primes}
    (L : Layout I E) (hL : L.Legal S) (c : ℝ) :
    (shiftLayout c L).Legal S := by
  refine ⟨hL.prime, fun i => ?_, fun hrank => ?_,
    fun j j' y hy hy' => ?_, fun i j => ?_, hL.edges,
    hL.injective, hL.route⟩
  · have hp := hL.pairs i
    refine ⟨?_, hp.ℓ, hp.m, hp.C, hp.b, hp.σ⟩
    show (L.slot (i, true)).x + c =
      (L.slot (i, false)).x + c - L.ret.gap
    linarith only [hp.x]
  · obtain ⟨hζ, hσ⟩ := hL.rank hrank
    exact ⟨hζ, fun j => hσ j⟩
  · apply hL.separate j j' (y - c)
    · have h1 : (L.slot j).x + c < y := hy.1
      have h2 : y ≤ (L.slot j).x + c + (L.slot j).ℓ := hy.2
      constructor <;> linarith only [h1, h2]
    · have h1 : (L.slot j').x + c < y := hy'.1
      have h2 : y ≤ (L.slot j').x + c + (L.slot j').ℓ := hy'.2
      constructor <;> linarith only [h1, h2]
  · have h := hL.span i j
    show (L.slot (i, false)).x + c + (L.slot (i, false)).ℓ <
      (L.slot (j, false)).x + c + logp L.ret.p
    linarith only [h]

lemma moment_half_shift {I E : Type} [Fintype I] [Fintype E]
    (c : ℝ) (L : Layout I E) :
    (shiftLayout c L).moment (1 / 2) =
      Real.exp (c / 2) * L.moment (1 / 2) := by
  rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2
      (shiftLayout c L)).1,
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
      Real.exp (((L.slot j).x + c) / 2) =
    Real.exp (c / 2) * ((L.slot j).ℓ * (L.slot j).b *
      (L.slot j).m * Real.exp ((L.slot j).x / 2))
  rw [show ((L.slot j).x + c) / 2 = c / 2 + (L.slot j).x / 2 by ring,
    Real.exp_add]
  ring

lemma moment_neg_shift {I E : Type} [Fintype I] [Fintype E]
    (c : ℝ) (L : Layout I E) :
    (shiftLayout c L).moment (-1 / 2) =
      Real.exp (-c / 2) * L.moment (-1 / 2) := by
  rw [(Conjectures.Bsd.ClosureHwMomentEllBmCover.2
      (shiftLayout c L)).2.1,
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (L.slot j).b * (L.slot j).m *
      Real.exp (-((L.slot j).x + c) / 2) *
      (1 - Real.exp (-(L.slot j).ℓ)) =
    Real.exp (-c / 2) * ((L.slot j).b * (L.slot j).m *
      Real.exp (-(L.slot j).x / 2) *
      (1 - Real.exp (-(L.slot j).ℓ)))
  rw [show -((L.slot j).x + c) / 2 = -c / 2 + (-(L.slot j).x / 2) by
      ring, Real.exp_add]
  ring

lemma cover_shift {I E : Type} [Fintype I] [Fintype E] (c : ℝ)
    (L : Layout I E) : (shiftLayout c L).cover = L.cover := by
  unfold Layout.cover
  rw [moment_neg_shift, moment_half_shift]
  have heq : Real.exp (-c / 2) * L.moment (-1 / 2) *
        (Real.exp (c / 2) * L.moment (1 / 2)) =
      (Real.exp (-c / 2) * Real.exp (c / 2)) *
        (L.moment (-1 / 2) * L.moment (1 / 2)) := by ring
  rw [heq, ← Real.exp_add,
    show -c / 2 + c / 2 = (0 : ℝ) by ring, Real.exp_zero]
  ring

end ClosureHwXTranslateLegalAux

open ClosureHwXTranslateLegalAux in
theorem Conjectures.Bsd.ClosureHwXTranslateLegal :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ c : ℝ, ∃ L' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L'.Legal S ∧ L'.d = L.d ∧ L'.ret = L.ret ∧ (∀ j : I × Bool, (L'.slot j).x = (L.slot j).x + c ∧ (L'.slot j).ℓ = (L.slot j).ℓ ∧ (L'.slot j).m = (L.slot j).m ∧ (L'.slot j).C = (L.slot j).C ∧ (L'.slot j).b = (L.slot j).b ∧ (L'.slot j).σ = (L.slot j).σ) ∧ L'.moment (1 / 2) = Real.exp (c / 2) * L.moment (1 / 2) ∧ L'.moment (-1 / 2) = Real.exp (-c / 2) * L.moment (-1 / 2) ∧ L'.cover = L.cover ∧ (∀ t : ℝ, (∑ j ∈ (Finset.univ.filter (fun j => (L'.slot j).ℓ < t)), (L'.slot j).b * (L'.slot j).m) = (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m)) ∧ (∑ j, Real.sqrt ((L'.slot j).diag L'.d)) ^ 2 = (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ∧ (∀ j : I, (L'.slot (j, false)).x ≤ -Conjectures.Bsd.SeedTests.Window.logp L.ret.p → (∑ j, (L'.slot j).ℓ * (L'.slot j).b * (L'.slot j).m * Real.exp ((L'.slot j).x / 2)) ≤ ((1 + Real.exp (-L.ret.gap)) / 2) * (∑ j, (L'.slot j).ℓ * (L'.slot j).b * (L'.slot j).m * Real.exp (-(L'.slot j).x / 2))) ∧ (∀ M : ℝ, ∃ L'' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L''.Legal S ∧ L''.cover = L.cover ∧ ∀ i : I, M < (L''.slot (i, false)).x) ∧ ∀ M : ℝ, ∃ L'' : OAI.NumberTheory.RankCircuits.Assembly.Layout I E, L''.Legal S ∧ L''.cover = L.cover ∧ ∀ i : I, (L''.slot (i, false)).x < M) := by
  intro I E _ _ S L hL c
  set L' := shiftLayout c L with hL'def
  have hlegal : L'.Legal S := legal_shift L hL c
  refine ⟨L', hlegal, rfl, rfl, fun j => ⟨rfl, rfl, rfl, rfl, rfl,
    rfl⟩, moment_half_shift c L, moment_neg_shift c L, cover_shift c L,
    fun t => rfl, rfl, fun j hj => ?_, fun M => ?_, fun M => ?_⟩
  · have h := (Conjectures.Bsd.ClosureHwXNormalizeSource
      L' hlegal 1 one_pos).2.2.2.2.2.1
    exact h j hj
  · by_cases hI : Nonempty I
    · obtain ⟨i0⟩ := hI
      set c' : ℝ := M + 1 + |(L.slot (i0, false)).x| +
        ∑ i, |(L.slot (i, false)).x| with hc'def
      refine ⟨shiftLayout c' L, legal_shift L hL c',
        cover_shift c' L, fun i => ?_⟩
      show M < (L.slot (i, false)).x + c'
      have h1 : |(L.slot (i, false)).x| ≤
          ∑ i', |(L.slot (i', false)).x| :=
        Finset.single_le_sum (f := fun i' => |(L.slot (i', false)).x|) (fun i' _ => abs_nonneg _)
          (Finset.mem_univ i)
      have h2 : -|(L.slot (i, false)).x| ≤ (L.slot (i, false)).x :=
        neg_abs_le _
      have h3 : (0 : ℝ) ≤ |(L.slot (i0, false)).x| := abs_nonneg _
      rw [hc'def]
      linarith only [h1, h2, h3]
    · refine ⟨L, hL, rfl, fun i => ?_⟩
      exact absurd ⟨i⟩ hI
  · by_cases hI : Nonempty I
    · obtain ⟨i0⟩ := hI
      set c' : ℝ := M - 1 - |(L.slot (i0, false)).x| -
        ∑ i, |(L.slot (i, false)).x| with hc'def
      refine ⟨shiftLayout c' L, legal_shift L hL c',
        cover_shift c' L, fun i => ?_⟩
      show (L.slot (i, false)).x + c' < M
      have h1 : |(L.slot (i, false)).x| ≤
          ∑ i', |(L.slot (i', false)).x| :=
        Finset.single_le_sum (f := fun i' => |(L.slot (i', false)).x|) (fun i' _ => abs_nonneg _)
          (Finset.mem_univ i)
      have h2 : (L.slot (i, false)).x ≤ |(L.slot (i, false)).x| :=
        le_abs_self _
      have h3 : (0 : ℝ) ≤ |(L.slot (i0, false)).x| := abs_nonneg _
      rw [hc'def]
      linarith only [h1, h2, h3]
    · refine ⟨L, hL, rfl, fun i => ?_⟩
      exact absurd ⟨i⟩ hI

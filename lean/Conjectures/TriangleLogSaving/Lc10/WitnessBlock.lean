import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Witness

namespace LCTen

open Finset

/-- A block supplies all singletons once the two bulk coprimality tests hold. -/
def roster (lo hi n M L : ℕ) : Prop :=
  ∃ P : Finset ℕ, P ⊆ Ico lo hi ∧ P.card = n ∧
    (Nat.Coprime M low → Nat.Coprime L (cover 18 0) → ∀ p ∈ P, {p} ∈ B)

theorem roster_join {a b c m n M L M' L' : ℕ}
    (h : roster a b m M L) (h' : roster b c n M' L')
    (hb : a ≤ b) (hc : b ≤ c) :
    roster a c (m+n) (M*M') (L*L') := by
  obtain ⟨P, hp, hnp, hs⟩ := h
  obtain ⟨Q, hq, hnq, ht⟩ := h'
  have hd : Disjoint P Q := by
    apply disjoint_left.mpr
    intro p hpp hpq
    exact not_lt_of_ge (mem_Ico.mp (hq hpq)).1 (mem_Ico.mp (hp hpp)).2
  refine ⟨P ∪ Q, ?_, by rw [card_union_of_disjoint hd, hnp, hnq], ?_⟩
  · intro p h
    apply mem_Ico.mpr
    rcases mem_union.mp h with h | h
    · have := mem_Ico.mp (hp h)
      omega
    · have := mem_Ico.mp (hq h)
      omega
  · intro hx hy p h
    obtain ⟨hxa, hxb⟩ := Nat.coprime_mul_iff_left.mp hx
    obtain ⟨hya, hyb⟩ := Nat.coprime_mul_iff_left.mp hy
    rcases mem_union.mp h with h | h
    · exact hs hxa hya p h
    · exact ht hxb hyb p h

def wp (w : ℕ) := w % 2^20
def wt (w : ℕ) := w / 2^20 % 2^34
def wu (w : ℕ) := w / 2^54

def blockRadix (k : ℕ) := (1 : ℕ) <<< (88 * 2^k)

def wprod (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, w => f (wt w / 3) * f (wu w / 3)
  | k+1, w =>
    let d := blockRadix k
    wprod f k (w % d) * wprod f k (w / d)

def wok : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, w => decide (a ≤ wp w ∧ wp w < b) && witOK (wp w) (wt w) (wu w)
  | k+1, a, b, w =>
    let d := blockRadix k
    let m := wp (w / d)
    decide (a ≤ m ∧ m ≤ b) && wok k a m (w % d) && wok k m b (w / d)

theorem roster_block {k a b w : ℕ} (h : wok k a b w = true) :
    roster a b (2^k) (wprod prodX k w) (wprod prodY k w) := by
  induction k generalizing a b w with
  | zero =>
    simp only [wok, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [wprod, wprod, pow_zero]
    refine ⟨{wp w}, singleton_subset_iff.mpr (mem_Ico.mpr h.1), card_singleton _, ?_⟩
    intro hx hy p hp
    rw [mem_singleton.mp hp]
    exact singleton_of_ok h.2 (dvd_refl _) (dvd_refl _) hx hy
  | succ k ih =>
    simp only [wok, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [wprod, wprod, pow_succ, mul_two]
    exact roster_join (ih h.1.2) (ih h.2) h.1.1.1 h.1.1.2

theorem roster_done {M L : ℕ} (h : roster 2 (D+1) 9000 M L)
    (hm : Nat.Coprime M low) (hl : Nat.Coprime L (cover 18 0)) :
    ∃ P : Finset ℕ, P ⊆ Icc 2 D ∧ 9000 ≤ P.card ∧ ∀ p ∈ P, {p} ∈ B := by
  obtain ⟨P, hp, hn, hs⟩ := h
  refine ⟨P, ?_, hn.ge, hs hm hl⟩
  intro p h
  have := mem_Ico.mp (hp h)
  exact mem_Icc.mpr ⟨this.1, Nat.le_of_lt_succ this.2⟩

end LCTen

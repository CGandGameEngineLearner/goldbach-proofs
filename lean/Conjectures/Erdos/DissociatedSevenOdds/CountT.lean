import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.ChooseCommon
import Conjectures.Erdos.DissociatedSevenOdds.CoreLower

/-! The number of T-targets shared by all balanced-free fives.
The two bounds for exceptional W-targets are explicit inputs. -/

namespace SevenOdd

open Finset
open scoped Pointwise

def f (n : ℕ) : ℕ :=
  if n = 9 then 7 else if n = 10 then 6 else if n = 11 then 2 else 0

variable {S L : ZS}

/-- A six-point set has no triple sum common to all balanced-free fours. -/
theorem commonTriple_empty (hs : 6 ≤ S.card) (h : Common 4 (sums 3) S L) :
    L.card = 0 := by
  by_contra! hn
  obtain ⟨t, ht⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨Q, hQ, nq, bq, no, _⟩ := selectA S hs t 0
  exact no (h Q hQ nq bq ht)

namespace CountT

/-- On a five-point majority side, the distinct pair sums offset the
number of common triple sums. -/
private lemma five {v a b k : ℕ} (hn : 9 ≤ 5+v) (hv : v ≤ 5)
    (hak : a+k ≤ 10) (ha : a ≤ 3) (hb : b = 0 ∨ b+v ≤ k+1) :
    a+b ≤ f (5+v) := by
  unfold f
  split_ifs <;> omega

private lemma large {u v b : ℕ} (hn : 9 ≤ u+v) (hu : 6 ≤ u) (hv : 0 < v)
    (hv' : v ≤ 5) (hb : b+v ≤ (if u = 6 then 6 else if u = 7 then 3 else
      if u = 8 then 1 else 0) + 1) : b ≤ f (u+v) := by
  unfold f
  split_ifs at * <;> omega

end CountT

section Bounds

variable
  (boundH : ∀ {S L : ZS}, 6 ≤ S.card → (∀ w ∈ L, ∃ h : ℤ, Bad S w h) →
    L.card ≤ (if S.card = 6 then 6 else if S.card = 7 then 3 else
      if S.card = 8 then 1 else 0))
  (boundFive : ∀ {S L : ZS} {p : ℤ}, S.card = 5 → residue S p 2 →
    (∀ w ∈ L, ∃ t x : ℤ, 2 ∣ t-(p+1) ∧ 2 ∣ x-(p+1) ∧
        w = t-x ∧ Bad S w (t+x)) → L.card ≤ (sums 2 S).card)

include boundH boundFive in
/-- Split by parity after affine normalization. Same-parity targets are
common triples. Subtracting the minority side from the other targets
produces exceptional W-values on the majority side. -/
theorem commonT_of_H (hn : 9 ≤ S.card) (h : Common 5 T S L) :
    L.card ≤ f S.card := by
  obtain ⟨s, _⟩ := split_exists S (by omega)
  obtain ⟨P, hP, hc, hb, _⟩ := selectB S (by omega) 0
  obtain ⟨M, _, hM, hm⟩ := h.normalize_T s ⟨P, hP, hc, hb⟩
  obtain ⟨A, ha, B, hB, _, nc, ra, rb⟩ := partition_targets M s.p
  have hsize := s.card
  have hle := s.large
  have hpos := s.small
  obtain ⟨x, hx⟩ := s.E_nonempty
  have atr := hm.triples subset_union_left s.left (mem_union_right _ hx) (s.right _ hx) ha ra
  have bads := hm.bad_differences subset_union_left s.left subset_union_right s.right hB rb
  rw [← hM, nc, hsize]
  by_cases hu : s.U.card = 5
  · obtain ⟨hak, hsmall⟩ := commonTripleFive hu atr
    rw [hu]
    refine CountT.five (by omega) (by omega) hak hsmall ?_
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl card_empty
    · have hdiff := card_sub_lower hne s.E_nonempty
      have hex := boundFive hu s.left bads
      right
      omega
  have hu' : 6 ≤ s.U.card := by omega
  rw [commonTriple_empty hu' atr, zero_add]
  by_cases hv : 6 ≤ s.E.card
  · obtain ⟨y, hy⟩ := s.U_nonempty
    have btr := hm.triples subset_union_right s.right (mem_union_left _ hy)
      (s.left.add_two _ hy) hB rb
    rw [commonTriple_empty hv btr]
    exact Nat.zero_le _
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact Nat.zero_le _
  have hdiff := card_sub_lower hne s.E_nonempty
  have hex : (B-s.E).card ≤ (if s.U.card = 6 then 6 else if s.U.card = 7 then 3 else
      if s.U.card = 8 then 1 else 0) := by
    refine boundH hu' fun w hw => ?_
    obtain ⟨t, y, _, _, _, hbad⟩ := bads w hw
    exact ⟨t+y, hbad⟩
  exact CountT.large (by omega) hu' hpos (by omega) (hdiff.trans (Nat.add_le_add_right hex 1))

include boundH boundFive in
/-- The coarser form used in the pure case of the six-point argument. -/
theorem commonT_limits (hn : 9 ≤ S.card) (hne : L.Nonempty) (h : Common 5 T S L) :
    S.card ≤ 11 ∧ S.card + L.card ≤ 16 := by
  have hbound := commonT_of_H boundH boundFive hn h
  have hpos := card_pos.mpr hne
  unfold f at hbound
  split_ifs at hbound <;> omega

end Bounds

end SevenOdd

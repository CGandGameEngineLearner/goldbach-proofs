import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CorePure
import Conjectures.Erdos.DissociatedSevenOdds.ChooseLarge

/-! The fourteen-target obstruction. On five points, all T-values of parity
opposite to the total are complements of pairs of opposite parity. -/

namespace SevenOdd

open Finset

variable {S L P : ZS}

private lemma product_le_six {a b : ℕ} (h : a+b = 5) : a*b ≤ 6 := by
  have ha : a ≤ 5 := by omega
  interval_cases a <;> omega

/-- A T-target of parity opposite to the total can only be an ordinary triple.
Its complementary pair has one point of each parity. -/
theorem T_opposite_bound (hp : P.card = 5) (hl : L ⊆ T P)
    (hr : residue L (P.sum id + 1) 2) : L.card ≤ 6 := by
  obtain ⟨A, _, B, _, hab, hc, ha, hb⟩ := partition_targets P 0
  have hsub : L ⊆ (A ×ˢ B).image (fun q => P.sum id - q.1 - q.2) := by
    intro y hy
    have ho := hr y hy
    rcases mem_T.mp (hl hy) with ht | ht
    · obtain ⟨Q, hq, hQ, he⟩ := mem_sums.mp ht
      have hdiff : (P \ Q).card = 2 := by rw [card_sdiff_of_subset hq, hp, hQ]
      obtain ⟨x, z, hxz, hd⟩ := card_eq_two.mp hdiff
      have hs : (P \ Q).sum id + Q.sum id = P.sum id := sum_sdiff hq
      rw [hd, sum_pair hxz, id_eq, id_eq, he] at hs
      have hx : x ∈ P := sdiff_subset (s := P) (t := Q) (by simp [hd])
      have hz : z ∈ P := sdiff_subset (s := P) (t := Q) (by simp [hd])
      rw [hab, mem_union] at hx hz
      rcases hx with hx | hx <;> rcases hz with hz | hz
      · have hx' := ha x hx
        have hz' := ha z hz
        omega
      · exact mem_image.mpr ⟨(x, z), mem_product.mpr ⟨hx, hz⟩, by dsimp; omega⟩
      · exact mem_image.mpr ⟨(z, x), mem_product.mpr ⟨hz, hx⟩, by dsimp; omega⟩
      · have hx' := hb x hx
        have hz' := hb z hz
        omega
    · rw [minusTwice_of_card hp] at ht
      obtain ⟨x, _, he⟩ := mem_image.mp ht
      omega
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_product] at hle
  exact hle.trans (product_le_six (hc.symm.trans hp))

/-- A set with eight points cannot have fourteen common T-targets subject to
the forward congruence rule. Seven of one parity and six of the other suffice
as upper bounds. -/
theorem Common.five_bound_thirteen (hl : Common 5 T S L) (hs : 8 ≤ S.card)
    (h8 : ∀ R ⊆ L, ∀ m : ℤ, 0 < m → 8 ≤ R.card → OneClass R m → OneClass S m) :
    L.card ≤ 13 := by
  obtain ⟨s, _⟩ := split_exists S (by omega)
  obtain ⟨P, hp, hc, hb, _⟩ := selectB S hs 0
  obtain ⟨M, he, hm, hM⟩ := hl.normalize_T s ⟨P, hp, hc, hb⟩
  obtain ⟨Q, hq, hQ, hf, _⟩ := exists_preimage_BF s.pos.ne' (hp.trans s.eq.subset) hc hb
  obtain ⟨A, ha, B, hB, _, hcard, hra, hrb⟩ := partition_targets M (Q.sum id)
  have ha' := s.bound_targets he h8 ha hra
  have hb' := T_opposite_bound hQ (hB.trans (hM Q hq hQ hf)) hrb
  omega

end SevenOdd

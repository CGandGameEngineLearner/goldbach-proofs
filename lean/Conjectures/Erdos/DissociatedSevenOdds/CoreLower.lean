import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreTransport

/-! Restricting common targets by the parity of one outsider. -/

namespace SevenOdd

open Finset
open scoped Pointwise

variable {S U E L M : ZS} {t p x : ℤ} {n : ℕ}

/-- Cardinality lower bound for sets of differences, also stated without natural subtraction. -/
theorem card_sub_lower (hs : S.Nonempty) (hu : U.Nonempty) :
    S.card + U.card ≤ (S-U).card + 1 := by
  have h : S + (-U) ⊆ S-U := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
    obtain ⟨c, hcu, rfl⟩ := mem_neg.mp hb
    exact mem_sub.mpr ⟨a, ha, c, hcu, sub_eq_add_neg _ _⟩
  have hh := (cauchy_davenport_of_isAddTorsionFree hs hu.neg).trans (card_le_card h)
  rw [card_neg] at hh
  omega

theorem card_add_lower (hs : S.Nonempty) (hu : U.Nonempty) :
    S.card + U.card ≤ (S+U).card + 1 := by
  have := cauchy_davenport_of_isAddTorsionFree hs hu
  omega

theorem residue.add_two (hp : residue S p 2) : residue S (p+1+1) 2 := by
  intro y hy
  have := hp y hy
  omega

/-- Partition a target list into the two classes, allowing either to be empty. -/
theorem partition_targets (L : ZS) (p : ℤ) :
    ∃ A ⊆ L, ∃ B ⊆ L, L = A ∪ B ∧ L.card = A.card + B.card ∧
      residue A p 2 ∧ residue B (p+1) 2 := by
  let A := L.filter fun t => 2 ∣ t-p
  let B := L.filter fun t => ¬2 ∣ t-p
  have hA : residue A p 2 := fun _ hx => (mem_filter.mp hx).2
  have hB : residue B (p+1) 2 := by
    intro t ht
    have := (mem_filter.mp ht).2
    omega
  refine ⟨A, filter_subset _ _, B, filter_subset _ _, ?_,
    (card_filter_add_card_filter_not _).symm, hA, hB⟩
  ext z
  simp only [A, B, mem_union, mem_filter]
  tauto

theorem Common.mono {K : ZS → ZS} (h : Common n K S L)
    (hU : U ⊆ S) (hM : M ⊆ L) : Common n K U M :=
  fun Q hQ hc hb => hM.trans (h Q (hQ.trans hU) hc hb)

/-- Appending an outsider forces targets of matching parity to stay on the old points. -/
theorem Common.T_same (h : Common (n+1) T S L) (hU : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hx' : 2 ∣ x-(p+1)) (hM : M ⊆ L) (hM' : residue M p 2) :
    Common n T U M := by
  intro Q hq hc hb t ht
  have hq' := hp.mono hq
  have hn : x ∉ Q := hq'.notMem (by omega)
  have hf := BF_insert hb hq' hx'
  have hcard : (insert x Q).card = n+1 := by rw [card_insert_of_notMem hn, hc]
  exact (mem_T_insert_same hq' hx' (hM' _ ht)).mp
    (h _ (insert_subset hx (hq.trans hU)) hcard hf (hM ht))

/-- For the opposite parity the coefficient of the outsider is either plus or minus one. -/
theorem Common.T_other (h : Common (n+1) T S L) (hU : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hx' : 2 ∣ x-(p+1)) (ht : t ∈ L) (ht' : 2 ∣ t-(p+1)) :
    ∀ Q ⊆ U, Q.card = n → BF Q → t-x ∈ W Q ∨ t+x ∈ V Q := by
  intro Q hq hc hb
  have hq' := hp.mono hq
  have hn : x ∉ Q := hq'.notMem (by omega)
  have hf := BF_insert hb hq' hx'
  have hcard : (insert x Q).card = n+1 := by rw [card_insert_of_notMem hn, hc]
  exact (mem_T_insert_other hq' hx' ht').mp
    (h _ (insert_subset hx (hq.trans hU)) hcard hf ht)

theorem Common.triples (h : Common 5 T S L) (hU : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hx' : 2 ∣ x-(p+1)) (hM : M ⊆ L) (hM' : residue M p 2) :
    Common 4 (sums 3) U M := by
  intro Q hq hc hb
  rw [← T_four hc]
  exact h.T_same hU hp hx hx' hM hM' Q hq hc hb

theorem Common.bad (h : Common 5 T S L) (hU : U ⊆ S) (hp : residue U p 2)
    (hx : x ∈ S) (hx' : 2 ∣ x-(p+1)) (ht : t ∈ L) (ht' : 2 ∣ t-(p+1)) :
    Bad U (t-x) (t+x) := by
  intro Q hq hc hb
  have hi := h.T_other hU hp hx hx' ht ht' Q hq hc hb
  rwa [V_four hc, mem_singleton, eq_comm] at hi

theorem Common.bad_differences (h : Common 5 T S L) (hU : U ⊆ S) (hp : residue U p 2)
    (hE : E ⊆ S) (hE' : residue E (p+1) 2) (hM : M ⊆ L) (hM' : residue M (p+1) 2) :
    ∀ w ∈ M-E, ∃ t x : ℤ, 2 ∣ t-(p+1) ∧ 2 ∣ x-(p+1) ∧
      w = t-x ∧ Bad U w (t+x) := by
  intro w hw
  obtain ⟨t, ht, x, hx, rfl⟩ := mem_sub.mp hw
  exact ⟨t, x, hM' _ ht, hE' _ hx, rfl,
    h.bad hU hp (hE hx) (hE' _ hx) (hM ht) (hM' _ ht)⟩

theorem Common.WV_differences (h : Common 6 T S L) (hU : U ⊆ S) (hp : residue U p 2)
    (hE : E ⊆ S) (hE' : residue E (p+1) 2) (hM : M ⊆ L) (hM' : residue M (p+1) 2) :
    ∀ w ∈ M-E, ∃ b : ℤ, ∀ P ⊆ U, P.card = 5 → BF P → w ∈ W P ∨ b ∈ V P := by
  intro w hw
  obtain ⟨t, ht, x, hx, rfl⟩ := mem_sub.mp hw
  exact ⟨t+x, h.T_other hU hp (hE hx) (hE' _ hx) (hM ht) (hM' _ ht)⟩

end SevenOdd

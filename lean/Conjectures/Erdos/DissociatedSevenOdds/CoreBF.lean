import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.Core

/-! Balanced independence on small sets and adjoining a point from another residue class. -/

namespace SevenOdd

open Finset

variable {S P : ZS} {x p m : ℤ} {k : ℕ}

/-- A subset sum of fixed size determines the subset in a balanced-free set. -/
theorem BF.sums_inj (h : BF S) (k : ℕ) :
    Set.InjOn (fun A : ZS => A.sum id) ↑(S.powersetCard k) := by
  intro A ha B hb he
  obtain ⟨ha, hca⟩ := mem_powersetCard.mp ha
  obtain ⟨hb, hcb⟩ := mem_powersetCard.mp hb
  exact h A ha B hb (hca.trans hcb.symm) he

theorem BF.card_sums (h : BF S) (k : ℕ) :
    (sums k S).card = S.card.choose k := by
  rw [sums, card_image_of_injOn (h.sums_inj k), card_powersetCard]

/-- After cancellation a collision on at most five points uses two disjoint pairs. -/
theorem not_bf_iff_disjoint_pairs (hn : S.card ≤ 5) :
    ¬ BF S ↔ ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ A.card = 2 ∧ B.card = 2 ∧
      A.sum id = B.sum id := by
  constructor
  · intro h
    unfold BF at h
    push Not at h
    obtain ⟨A, ha, B, hb, hc, he, hne⟩ := h
    have hc' : (A \ B).card = (B \ A).card := by
      have h₁ := card_sdiff_add_card_inter A B
      have h₂ := card_sdiff_add_card_inter B A
      rw [inter_comm B A] at h₂
      omega
    have he' : (A \ B).sum id = (B \ A).sum id :=
      sub_eq_zero.mp (sum_sdiff_sub_sum_sdiff.trans (sub_eq_zero.mpr he))
    have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have hu : ((A \ B) ∪ (B \ A)).card ≤ S.card :=
      card_le_card (union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hb))
    rw [card_union_of_disjoint hd] at hu
    have h₂ : (A \ B).card = 2 := by
      by_contra h
      have : (A \ B).card = 0 ∨ (A \ B).card = 1 := by omega
      rcases this with hz | ho
      · exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz))
          (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (hc'.symm.trans hz))))
      · obtain ⟨a, hA⟩ := card_eq_one.mp ho
        obtain ⟨b, hB⟩ := card_eq_one.mp (hc'.symm.trans ho)
        rw [hA, hB, sum_singleton, sum_singleton, id_eq, id_eq] at he'
        exact disjoint_iff_ne.mp hd a (by simp [hA]) b (by simp [hB]) he'
    exact ⟨_, sdiff_subset.trans ha, _, sdiff_subset.trans hb, hd, h₂, hc'.symm.trans h₂, he'⟩
  · rintro ⟨A, ha, B, hb, hd, hA, hB, he⟩ h
    have hAB := h A ha B hb (hA.trans hB.symm) he
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < A.card by omega)
    exact disjoint_left.mp hd hz (hAB ▸ hz)

theorem bf_of_card_le_three (hn : S.card ≤ 3) : BF S := by
  by_contra h
  obtain ⟨A, ha, B, hb, hd, hA, hB, _⟩ := (not_bf_iff_disjoint_pairs (by omega)).mp h
  have hu := card_le_card (union_subset ha hb)
  rw [card_union_of_disjoint hd] at hu
  omega

theorem bf_iff_pair_inj (hn : S.card ≤ 5) :
    BF S ↔ Set.InjOn (fun A : ZS => A.sum id) ↑(S.powersetCard 2) := by
  refine ⟨fun h => h.sums_inj 2, ?_⟩
  intro h
  by_contra h'
  obtain ⟨A, ha, B, hb, hd, hA, hB, he⟩ := (not_bf_iff_disjoint_pairs hn).mp h'
  have hAB : A = B :=
    h (mem_powersetCard.mpr ⟨ha, hA⟩) (mem_powersetCard.mpr ⟨hb, hB⟩) he
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < A.card by omega)
  exact disjoint_left.mp hd hz (hAB ▸ hz)

theorem card_two_ordered (h : P.card = 2) :
    ∃ a b : ℤ, a < b ∧ P = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, pair_comm a b⟩

theorem mem_sums_two {y : ℤ} :
    y ∈ sums 2 S ↔ ∃ a ∈ S, ∃ b ∈ S, a < b ∧ a + b = y := by
  rw [mem_sums]
  constructor
  · rintro ⟨A, ha, hc, he⟩
    obtain ⟨a, b, hab, rfl⟩ := card_two_ordered hc
    rw [sum_pair hab.ne, id_eq, id_eq] at he
    exact ⟨a, ha (by simp), b, ha (by simp), hab, he⟩
  · rintro ⟨a, ha, b, hb, hab, he⟩
    exact ⟨{a, b}, insert_subset ha (singleton_subset_iff.mpr hb), card_pair hab.ne, (sum_pair hab.ne).trans he⟩

theorem BF.ordered_pair (h : BF S) :
    ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ c ∈ S, ∀ d ∈ S, c < d →
      a + b = c + d → a = c ∧ b = d := by
  intro a ha b hb hab c hc d hd hcd he
  have hp : ({a, b} : ZS) = {c, d} := by
    apply h _ (insert_subset ha (singleton_subset_iff.mpr hb)) _
      (insert_subset hc (singleton_subset_iff.mpr hd))
    · rw [card_pair hab.ne, card_pair hcd.ne]
    · rw [sum_pair hab.ne, sum_pair hcd.ne]
      exact he
  have ha' : a ∈ ({c, d} : ZS) := hp ▸ mem_insert_self a _
  have hb' : b ∈ ({c, d} : ZS) := hp ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at ha' hb'
  omega

theorem bf_iff_pairs (hn : S.card ≤ 5) :
    BF S ↔ ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ c ∈ S, ∀ d ∈ S, c < d →
      a + b = c + d → a = c ∧ b = d := by
  refine ⟨BF.ordered_pair, fun h => (bf_iff_pair_inj hn).mpr ?_⟩
  intro A ha B hb he
  obtain ⟨ha, hA⟩ := mem_powersetCard.mp ha
  obtain ⟨hb, hB⟩ := mem_powersetCard.mp hb
  obtain ⟨a, b, hab, rfl⟩ := card_two_ordered hA
  obtain ⟨c, d, hcd, rfl⟩ := card_two_ordered hB
  change ({a, b} : ZS).sum id = ({c, d} : ZS).sum id at he
  rw [sum_pair hab.ne, sum_pair hcd.ne] at he
  obtain ⟨rfl, rfl⟩ := h a (ha (by simp)) b (ha (by simp)) hab c (hb (by simp))
    d (hb (by simp)) hcd he
  rfl

/-- Congruence of a whole sum from congruence of the entries. -/
theorem residue.sum (h : residue S p m) :
    m ∣ S.sum id - (S.card : ℤ) * p := by
  have hg : m ∣ ∑ z ∈ S, (id z - p) := dvd_sum (fun z hz => h z hz)
  simpa only [sum_sub_distrib, sum_const, nsmul_eq_mul] using hg

theorem residue.sums (h : residue S p m) (k : ℕ) :
    residue (SevenOdd.sums k S) ((k : ℤ) * p) m := by
  intro y hy
  obtain ⟨Q, hQ, rfl, rfl⟩ := mem_sums.mp hy
  exact (h.mono hQ).sum

theorem residue.minusTwice (h : residue S p m) (k : ℕ) :
    residue (SevenOdd.minusTwice k S) (((k : ℤ) - 2) * p) m := by
  intro y hy
  obtain ⟨Q, hQ, rfl, z, hz, rfl⟩ := mem_minusTwice.mp hy
  have hh := dvd_sub (h.mono hQ).sum (dvd_mul_of_dvd_right (h _ (hQ hz)) 2)
  convert hh using 1
  ring

theorem residue.W (h : residue S p m) : residue (SevenOdd.W S) (2*p) m := by
  intro y hy
  rcases mem_W.mp hy with hy | hy
  · exact h.sums 2 _ hy
  · have hs := h.minusTwice 4 _ hy
    norm_num at hs
    exact hs

theorem residue.T (h : residue S p m) : residue (SevenOdd.T S) (3*p) m := by
  intro y hy
  rcases mem_T.mp hy with hy | hy
  · exact h.sums 3 _ hy
  · have hs := h.minusTwice 5 _ hy
    norm_num at hs
    exact hs

theorem residue.V (h : residue S p m) : residue (SevenOdd.V S) (4*p) m :=
  h.sums 4

theorem residue.notMem (h : residue S p m) (hx : ¬m ∣ x-p) : x ∉ S :=
  fun hm => hx (h _ hm)

theorem residue.disjoint (hS : residue S p m) {q : ℤ} (hP : residue P q m)
    (hne : ¬m ∣ p-q) : Disjoint S P := by
  refine disjoint_left.mpr fun a ha hb => hne ?_
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (hP a hb) (hS a ha)

/-- In a fixed-size subset, the sum detects the sole point outside the residue class. -/
theorem BF.insert_of_residue (hb : BF S) (hp : residue S p m) (hx : ¬m ∣ x-p) :
    BF (insert x S) := by
  have key (A : ZS) (hA : A ⊆ insert x S) :
      x ∉ A ↔ m ∣ A.sum id - (A.card : ℤ) * p := by
    constructor
    · intro hxA
      exact (hp.mono ((subset_insert_iff_of_notMem hxA).mp hA)).sum
    · intro hd hxA
      have he := (hp.mono (subset_insert_iff.mp hA)).sum
      apply hx
      have hz := dvd_sub hd he
      have hdiff : (A.sum id - (A.card : ℤ) * p) -
          ((A.erase x).sum id - ((A.erase x).card : ℤ) * p) = x-p := by
        rw [← add_sum_erase A id hxA, ← card_erase_add_one hxA, Nat.cast_add,
          Nat.cast_one, id_eq]
        ring
      rwa [hdiff] at hz
  intro A hA B hB hc he
  have hm : x ∉ A ↔ x ∉ B := by rw [key A hA, key B hB, hc, he]
  by_cases ha : x ∉ A
  · exact hb _ ((subset_insert_iff_of_notMem ha).mp hA) _
      ((subset_insert_iff_of_notMem (hm.mp ha)).mp hB) hc he
  · have ha' : x ∈ A := not_not.mp ha
    have hb' : x ∈ B := not_not.mp (mt hm.mpr ha)
    rw [← add_sum_erase A id ha', ← add_sum_erase B id hb'] at he
    have hc' : (A.erase x).card = (B.erase x).card := by
      rw [card_erase_of_mem ha', card_erase_of_mem hb', hc]
    have h := hb _ (subset_insert_iff.mp hA) _ (subset_insert_iff.mp hB) hc' (add_left_cancel he)
    exact (insert_erase ha').symm.trans ((congrArg (insert x) h).trans (insert_erase hb'))

theorem BF_insert (hb : BF S) (hp : residue S p 2) (hx : 2 ∣ x-(p+1)) :
    BF (insert x S) :=
  hb.insert_of_residue hp (by omega)

end SevenOdd

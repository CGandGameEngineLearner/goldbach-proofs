import Conjectures.TriangleLogSaving.Ra01.Fiber

/-! Inclusion and exclusion of prescribed labels in a uniformly
chosen center set. Ordered pairs conflict when a label is required
to be both inside and outside. -/

namespace RAOne
open Finset
open scoped Classical

variable {n k : ℕ}

lemma pattern_card (S T : Finset (Fin n)) (hd : Disjoint S T) (hk : S.card ≤ k) :
    ((parts n k).filter fun C => S ⊆ C ∧ Disjoint C T).card =
      (n - (S.card + T.card)).choose (k - S.card) := by
  let R := (univ : Finset (Fin n)) \ (S ∪ T)
  have hr : R.card = n - (S.card + T.card) := by
    rw [show R = _ from rfl, card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hd,
      card_univ, Fintype.card_fin]
  rw [← hr, ← card_powersetCard]
  symm
  have hs (U : Finset (Fin n)) (hu : U ⊆ R) : Disjoint S U ∧ Disjoint U T := by
    constructor
    · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hj)).2 (mem_union_left _ hi)
    · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hu hi)).2 (mem_union_right _ hj)
  refine card_bij (fun U _ => S ∪ U) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hu, huc⟩ := mem_powersetCard.mp hU
    refine mem_filter.mpr ⟨mem_parts.mpr ?_, subset_union_left, disjoint_union_left.mpr
      ⟨hd,(hs U hu).2⟩⟩
    rw [card_union_of_disjoint (hs U hu).1, huc]
    omega
  · intro U hU V hV heq
    have hu := (hs U (mem_powersetCard.mp hU).1).1
    have hv := (hs V (mem_powersetCard.mp hV).1).1
    ext x
    by_cases hx : x ∈ S
    · simp [disjoint_left.mp hu hx, disjoint_left.mp hv hx]
    · simpa [hx] using (Finset.ext_iff.mp heq x)
  · intro C hC
    obtain ⟨hc,hs,hdt⟩ := mem_filter.mp hC
    refine ⟨C \ S, mem_powersetCard.mpr ⟨?_,?_⟩, union_sdiff_of_subset hs⟩
    · intro x hx
      obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
        (mem_union.mp h).elim hx2 (disjoint_left.mp hdt hx1)⟩
    · rw [card_sdiff_of_subset hs, mem_parts.mp hc]

def hit (C : Finset (Fin n)) (x y : Fin n) : ℤ :=
  if x ∈ C ∧ y ∉ C then 1 else 0

def samePt (x y : Fin n) : ℤ := if x = y then 1 else 0

def w2 (n k : ℕ) : ℤ := (n - 2).choose (k - 1)
def wL (n k : ℕ) : ℤ := (n - 3).choose (k - 1)
def wR (n k : ℕ) : ℤ := (n - 3).choose (k - 2)
def w4 (n k : ℕ) : ℤ := (n - 4).choose (k - 2)

lemma sum_hit (hk : 1 ≤ k) {i j : Fin n} (hij : i ≠ j) :
    ∑ C ∈ parts n k, hit C i j = w2 n k := by
  have h := pattern_card (k:=k) {i} {j} (by simp [hij]) (by simpa)
  simp only [card_singleton, singleton_subset_iff, disjoint_singleton_right] at h
  rw [w2, ← h, ← sum_boole]
  rfl

lemma sum_hit_pair (hk : 2 ≤ k) {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    ∑ C ∈ parts n k, hit C i j * hit C a b =
      w4 n k + (wL n k - w4 n k) * samePt i a + (wR n k - w4 n k) * samePt j b -
      w4 n k * samePt i b - w4 n k * samePt j a +
      (w2 n k - wL n k - wR n k + w4 n k) * samePt i a * samePt j b +
      w4 n k * samePt i b * samePt j a := by
  by_cases hib : i = b
  · subst b
    rw [sum_eq_zero (fun C _ => by unfold hit; split_ifs <;> first | rfl | (exfalso; tauto))]
    simp [samePt, hij.symm, hab.symm]
  by_cases hja : j = a
  · subst a
    rw [sum_eq_zero (fun C _ => by unfold hit; split_ifs <;> first | rfl | (exfalso; tauto))]
    simp [samePt, hij, hab, hib]
  have hd : Disjoint ({i,a} : Finset (Fin n)) {j,b} := by
    simp [hij.symm, hja, Ne.symm hib, hab.symm]
  have hs : ({i,a} : Finset (Fin n)).card ≤ k := by
    by_cases hia : i = a
    · simp [hia]; omega
    · rwa [card_pair hia]
  have hh : (∑ C ∈ parts n k, hit C i j * hit C a b) =
      (((parts n k).filter fun C => {i,a} ⊆ C ∧ Disjoint C {j,b}).card : ℤ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun C _ => ?_
    simp only [hit, insert_subset_iff, singleton_subset_iff, disjoint_insert_right,
      disjoint_singleton_right]
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [hh, pattern_card _ _ hd hs]
  by_cases hia : i = a <;> by_cases hjb : j = b
  · simp [samePt, hia, hjb, w2, wL, wR, w4, hab, hab.symm]
    ring
  · rw [card_pair hjb]
    simp [samePt, hja, hia, hjb, wL, wR, w4, hab]
  · rw [card_pair hia]
    simp [samePt, hib, hia, hjb, wL, wR, w4, hab.symm]
  · rw [card_pair hia, card_pair hjb]
    simp [samePt, hib, hja, hia, hjb, w4]

end RAOne

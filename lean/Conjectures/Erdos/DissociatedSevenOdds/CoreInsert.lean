import Mathlib
import Conjectures.Erdos.DissociatedSevenOdds.CoreSplit

/-! Identities for prescribed sums when one point is inserted or omitted. -/

namespace SevenOdd

open Finset

variable {S R : ZS} {x y p : ℤ} {k : ℕ}

theorem sums_mono (k : ℕ) (h : R ⊆ S) : sums k R ⊆ sums k S := by
  intro z hz
  obtain ⟨A, ha, hc, he⟩ := mem_sums.mp hz
  exact mem_sums.mpr ⟨A, ha.trans h, hc, he⟩

theorem minusTwice_mono (k : ℕ) (h : R ⊆ S) : minusTwice k R ⊆ minusTwice k S := by
  intro z hz
  obtain ⟨A, ha, hc, he⟩ := mem_minusTwice.mp hz
  exact mem_minusTwice.mpr ⟨A, ha.trans h, hc, he⟩

theorem W_mono (h : R ⊆ S) : W R ⊆ W S :=
  union_subset_union (sums_mono 2 h) (minusTwice_mono 4 h)

theorem T_mono (h : R ⊆ S) : T R ⊆ T S :=
  union_subset_union (sums_mono 3 h) (minusTwice_mono 5 h)

theorem V_mono (h : R ⊆ S) : V R ⊆ V S := sums_mono 4 h

theorem mem_sums_one : y ∈ sums 1 S ↔ y ∈ S := by
  rw [mem_sums]
  constructor
  · rintro ⟨A, ha, hc, rfl⟩
    obtain ⟨a, rfl⟩ := card_eq_one.mp hc
    simpa only [sum_singleton, id_eq] using singleton_subset_iff.mp ha
  · intro hy
    exact ⟨{y}, singleton_subset_iff.mpr hy, card_singleton _, sum_singleton id _⟩

theorem mem_sums_of_card (hc : S.card = k) :
    y ∈ sums k S ↔ S.sum id = y := by
  rw [mem_sums]
  constructor
  · rintro ⟨A, ha, hA, he⟩
    rwa [eq_of_subset_of_card_le ha (hc.trans hA.symm).le] at he
  · exact fun he => ⟨S, Subset.rfl, hc, he⟩

theorem sums_of_card (hc : S.card = k) : sums k S = {S.sum id} := by
  ext
  rw [mem_sums_of_card hc, mem_singleton, eq_comm]

theorem minusTwice_of_card (hc : S.card = k) :
    minusTwice k S = S.image (fun x => S.sum id - 2*x) := by
  ext y
  rw [mem_minusTwice, mem_image]
  constructor
  · rintro ⟨A, ha, hA, he⟩
    rwa [eq_of_subset_of_card_le ha (hc.trans hA.symm).le] at he
  · exact fun he => ⟨S, Subset.rfl, hc, he⟩

theorem minusTwice_eq_empty (h : S.card < k) : minusTwice k S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨A, ha, hA, _⟩ := mem_minusTwice.mp hy
  exact h.not_ge (hA ▸ card_le_card ha)

theorem T_four (h : S.card = 4) : T S = sums 3 S := by
  rw [T, minusTwice_eq_empty (show S.card < 5 by omega), union_empty]

theorem V_four (h : S.card = 4) : V S = {S.sum id} := sums_of_card h

/-- Choosing all but one point amounts to reflecting the set in half its total. -/
theorem sums_pred (h : S.card = k+1) :
    sums k S = S.image (fun x => S.sum id - x) := by
  ext y
  rw [mem_sums, mem_image]
  constructor
  · rintro ⟨A, ha, hc, rfl⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (show (S \ A).card = 1 by
      rw [card_sdiff_of_subset ha, h, hc]
      omega)
    have hxS : x ∈ S := sdiff_subset (s := S) (t := A) (by simp [hx])
    have he := sum_sdiff (f := id) ha
    rw [hx, sum_singleton, id_eq] at he
    exact ⟨x, hxS, sub_eq_of_eq_add' he.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, erase_subset x S, by rw [card_erase_of_mem hx, h, Nat.add_sub_cancel],
      sum_erase_eq_sub hx⟩

theorem card_sums_pred (h : S.card = k+1) : (sums k S).card = S.card := by
  rw [sums_pred h, card_image_of_injective _ sub_right_injective]

theorem sum_sums_pred (h : S.card = k+1) :
    (sums k S).sum id = (k : ℤ) * S.sum id := by
  rw [sums_pred h, sum_image sub_right_injective.injOn]
  change (∑ z ∈ S, (S.sum id - id z)) = _
  rw [sum_sub_distrib (fun _ => S.sum id) id, sum_const, nsmul_eq_mul, h, Nat.cast_add,
    Nat.cast_one]
  ring

theorem eq_of_sums_pred_eq (hk : 0 < k) (hS : S.card = k+1) (hR : R.card = k+1)
    (h : sums k S = sums k R) : S = R := by
  have he : S.sum id = R.sum id := by
    have hs := sum_sums_pred hS
    rw [h, sum_sums_pred hR] at hs
    exact (mul_left_cancel₀ (by positivity : (k : ℤ) ≠ 0) hs).symm
  rw [sums_pred hS, sums_pred hR, he] at h
  exact image_injective sub_right_injective h

theorem V_five (h : S.card = 5) :
    V S = S.image (fun z => S.sum id - z) := sums_pred h

theorem card_V_five (h : S.card = 5) : (V S).card = 5 :=
  (card_sums_pred (k := 4) h).trans h

theorem eq_of_V_five (hS : S.card = 5) (hR : R.card = 5) (h : V S = V R) : S = R :=
  eq_of_sums_pred_eq (k := 4) (by decide) hS hR h

theorem mem_sums_insert (hx : x ∉ S) (n : ℕ) :
    y ∈ sums (n+1) (insert x S) ↔ y ∈ sums (n+1) S ∨ y-x ∈ sums n S := by
  constructor
  · intro hy
    obtain ⟨A, ha, hc, rfl⟩ := mem_sums.mp hy
    by_cases h : x ∈ A
    · right
      exact mem_sums.mpr ⟨A.erase x, subset_insert_iff.mp ha,
        Nat.add_right_cancel ((card_erase_add_one h).trans hc), sum_erase_eq_sub h⟩
    · exact Or.inl (mem_sums.mpr ⟨A, (subset_insert_iff_of_notMem h).mp ha, hc, rfl⟩)
  · rintro (hy | hy)
    · exact sums_mono _ (subset_insert x S) hy
    obtain ⟨A, ha, hc, he⟩ := mem_sums.mp hy
    have hn : x ∉ A := fun h => hx (ha h)
    refine mem_sums.mpr ⟨insert x A, insert_subset_insert _ ha,
      by rw [card_insert_of_notMem hn, hc], ?_⟩
    rw [sum_insert hn, id_eq, he]
    ring

theorem mem_minusTwice_insert (hx : x ∉ S) (n : ℕ) :
    y ∈ minusTwice (n+1) (insert x S) ↔
      y ∈ minusTwice (n+1) S ∨ y-x ∈ minusTwice n S ∨ y+x ∈ sums n S := by
  constructor
  · intro hy
    obtain ⟨A, ha, hc, z, hz, rfl⟩ := mem_minusTwice.mp hy
    by_cases h : x ∈ A
    · have hA := subset_insert_iff.mp ha
      have hc' : (A.erase x).card = n := Nat.add_right_cancel ((card_erase_add_one h).trans hc)
      by_cases e : z = x
      · subst z
        refine Or.inr (Or.inr (mem_sums.mpr ⟨_, hA, hc', ?_⟩))
        rw [sum_erase_eq_sub h, id_eq]
        ring
      · refine Or.inr (Or.inl (mem_minusTwice.mpr ⟨_, hA, hc', z, mem_erase.mpr ⟨e, hz⟩, ?_⟩))
        rw [sum_erase_eq_sub h, id_eq]
        ring
    · exact Or.inl (mem_minusTwice.mpr
        ⟨A, (subset_insert_iff_of_notMem h).mp ha, hc, z, hz, rfl⟩)
  · rintro (hy | hy | hy)
    · exact minusTwice_mono _ (subset_insert x S) hy
    · obtain ⟨A, ha, hc, z, hz, he⟩ := mem_minusTwice.mp hy
      have hn : x ∉ A := fun h => hx (ha h)
      refine mem_minusTwice.mpr ⟨insert x A, insert_subset_insert _ ha,
        by rw [card_insert_of_notMem hn, hc], z, mem_insert_of_mem hz, ?_⟩
      rw [sum_insert hn, id_eq]
      calc
        _ = x + (A.sum id - 2*z) := by ring
        _ = y := by rw [he]; ring
    · obtain ⟨A, ha, hc, he⟩ := mem_sums.mp hy
      have hn : x ∉ A := fun h => hx (ha h)
      refine mem_minusTwice.mpr ⟨insert x A, insert_subset_insert _ ha,
        by rw [card_insert_of_notMem hn, hc], x, mem_insert_self _ _, ?_⟩
      rw [sum_insert hn, id_eq, he]
      ring

theorem mem_W_insert (hx : x ∉ S) :
    y ∈ W (insert x S) ↔ y ∈ W S ∨ y-x ∈ S ∨ y-x ∈ minusTwice 3 S ∨ y+x ∈ sums 3 S := by
  rw [mem_W, mem_W, mem_sums_insert hx 1, mem_minusTwice_insert hx 3, mem_sums_one]
  tauto

theorem mem_T_insert (hx : x ∉ S) :
    y ∈ T (insert x S) ↔ y ∈ T S ∨ y-x ∈ W S ∨ y+x ∈ V S := by
  rw [mem_T, mem_T, mem_W, mem_V, mem_sums_insert hx 2, mem_minusTwice_insert hx 4]
  tauto

theorem mem_V_insert (hx : x ∉ S) :
    y ∈ V (insert x S) ↔ y ∈ V S ∨ y-x ∈ sums 3 S :=
  mem_sums_insert hx 3

section Parity

variable (hp : residue S p 2) (hx : 2 ∣ x-(p+1))

include hp hx

theorem mem_W_insert_even (hy : 2 ∣ y) :
    y ∈ W (insert x S) ↔ y ∈ W S := by
  rw [mem_W_insert (hp.notMem (by omega : ¬2 ∣ x-p))]
  refine ⟨?_, Or.inl⟩
  rintro (h | h | h | h)
  · exact h
  · have := hp _ h
    omega
  · have := hp.minusTwice 3 _ h
    norm_num at this
    omega
  · have := hp.sums 3 _ h
    norm_num at this
    omega

theorem mem_T_insert_same (hy : 2 ∣ y-p) :
    y ∈ T (insert x S) ↔ y ∈ T S := by
  rw [mem_T_insert (hp.notMem (by omega : ¬2 ∣ x-p))]
  refine ⟨?_, Or.inl⟩
  rintro (h | h | h)
  · exact h
  · have := hp.W _ h
    omega
  · have := hp.V _ h
    omega

theorem mem_T_insert_other (hy : 2 ∣ y-(p+1)) :
    y ∈ T (insert x S) ↔ y-x ∈ W S ∨ y+x ∈ V S := by
  rw [mem_T_insert (hp.notMem (by omega : ¬2 ∣ x-p))]
  exact or_iff_right (hp.T.notMem (by omega))

theorem mem_V_insert_even (hy : 2 ∣ y) :
    y ∈ V (insert x S) ↔ y ∈ V S := by
  rw [mem_V_insert (hp.notMem (by omega : ¬2 ∣ x-p))]
  refine or_iff_left ((hp.sums 3).notMem ?_)
  norm_num
  omega

theorem mem_V_insert_odd (hy : ¬2 ∣ y) :
    y ∈ V (insert x S) ↔ y-x ∈ sums 3 S := by
  rw [mem_V_insert (hp.notMem (by omega : ¬2 ∣ x-p))]
  exact or_iff_right (hp.V.notMem (by omega))

end Parity

end SevenOdd

import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Bound
import Conjectures.TriangleLogSaving.Ow05.Core
import Conjectures.TriangleLogSaving.Ow05.Join
import Conjectures.TriangleLogSaving.Ow05.Label

namespace F
open Finset
open scoped Classical

theorem r_valid {V : Finset ℕ} (hv : V ∈ E) (hp : V.Nonempty) : Cert.Valid V := by
  obtain ⟨_,hs,hok,hq⟩ := mem_filter.mp hv
  obtain ⟨hD,ha,hc⟩ := hs
  have hh := flip_card hD
  refine ⟨hD,hok,ha,?_,(free_iff ⟨hD,ha,hc⟩).mp hq,hp,card_pos.mp (by omega)⟩
  intro he
  obtain ⟨i,hi,hi'⟩ := mem_image.mp he
  have ht := flip_bound i (List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1))
  rw [← lawWt_eq] at ht
  change (r i).card ≤ 85 at ht
  rw [hi'] at ht
  omega

theorem listed (V : Finset ℕ) (hv : V ∈ E) : ∃ i, Axis V i := by
  by_cases hp : V.Nonempty
  · rcases Cert.complete (r_valid hv hp) with h|h
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      exact ⟨i,Nat.lt_succ_of_lt (mem_range.mp hi),Or.inl he.symm⟩
    · obtain ⟨i,hi,he⟩ := mem_image.mp h
      refine ⟨i,Nat.lt_succ_of_lt (mem_range.mp hi),Or.inr ?_⟩
      rw [he,flip_twice (mem_powerset.mp (mem_filter.mp hv).1)]
  have he : extra 4776 = 0 := by decide +kernel
  exact ⟨4776,by decide,Or.inl (by simp [he,not_nonempty_iff_eq_empty.mp hp,paint])⟩

theorem coded {C : Finset ℕ} (hc : C ∈ fixes) : ∃ i, Axis C i := by
  obtain ⟨hd,hs,ho,_,hf,_⟩ := mem_filter.mp hc
  apply listed C
  refine mem_filter.mpr ⟨hd,hs,ho,?_⟩
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro S he
  apply eq_empty_iff_forall_notMem.mp hf S
  obtain ⟨hh,hm⟩ := mem_filter.mp he
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hh
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans
    (insert_subset_insert C subset_union_left),hc⟩,hm⟩
end F

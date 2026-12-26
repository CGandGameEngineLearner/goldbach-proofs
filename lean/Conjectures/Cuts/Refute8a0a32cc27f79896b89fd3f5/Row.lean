import Conjectures.Cuts.Refute8a0a32cc27f79896b89fd3f5.Base

/- Outside the six erased rows, the OK01 augmentation leaves the given tape
   unchanged. We recover its 171-bit codes and apply the OL04 parity test
   to the 82 positions selected by mask. -/

namespace OT03
open Finset
open scoped Classical

lemma row_eq {i : ℕ} (hi : i ∈ I \ L) : r i = K.R false i := by
  obtain ⟨ei,li⟩ := mem_sdiff.mp hi
  have h : i < 175 := mem_range.mp ei
  have he : i ∉ K.extra := fun a => (mem_insert.mp a).elim h.ne li
  have hn : i ∈ K.N := mem_range.mpr (Nat.lt_succ_of_lt h)
  simpa only [K.row,K.src,ite_eq_right h.ne,ite_eq_right he,union_empty] using K.rowEq false hn

lemma mark_row {i : ℕ} (hi : i ∈ I \ L) : mark (r i) = K.code false i := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [mem_mark,row_eq hi,K.R,mem_filter]
  by_cases hx : x < 171
  · exact and_iff_right (mem_range.mpr hx)
  · rw [K.code,Nat.testBit_mod_two_pow]
    simp [K.D,hx]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma distinct_codes : ((List.range 175).map (K.code false)).Nodup := by
  decide +kernel

lemma row_inj {i j : ℕ} (hi : i ∈ I \ L) (hj : j ∈ I \ L) (h : r i = r j) : i = j := by
  have a := List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hi).1)
  have b := List.mem_range.mpr (mem_range.mp (mem_sdiff.mp hj).1)
  apply List.inj_on_of_nodup_map distinct_codes a b
  rw [← mark_row hi,← mark_row hj,h]

private def mask : ℕ := 0x27033597b40360eae7c2d832d17fd1c030d7c993c15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
private lemma check_rows : ∀ i ∈ I \ L, OL.Law.dot (K.code false i) mask = false := by
  decide +kernel

private lemma admitted_mask : OL.Law.view mask ∈ laws := by
  have sub : OL.Law.view mask ⊆ OL.D := filter_subset _ _
  have even : Even (OL.Law.view mask).card := by
    have h := (OL.Law.dot_spec sub OL.Law.full_eq (OL.Law.view_eq mask)).mp
      (by decide +kernel : OL.Law.dot OL.Law.full mask = false)
    rwa [inter_eq_right.mpr sub] at h
  refine mem_filter.mpr ⟨mem_powerset.mpr sub,even,?_⟩
  intro U hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  apply (OL.Law.dot_spec sub (fun x _ => mem_mark (r i) x) (OL.Law.view_eq mask)).mp
  rw [mark_row hi]
  exact check_rows i hi

lemma law {C : Finset ℕ} (hc : C ∈ E) :
    OL.Law.dot (mark C) 0x27033597b40360eae7c2d832d17fd1c030d7c993c15 = false := by
  have sub : OL.Law.view mask ⊆ OL.D := filter_subset _ _
  exact (OL.Law.dot_spec sub (fun x _ => mem_mark C x) (OL.Law.view_eq mask)).mpr
    ((mem_filter.mp hc).2.2.1 _ admitted_mask)

end OT03

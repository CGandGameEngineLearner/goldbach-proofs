import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Identify
import Conjectures.TriangleLogSaving.Oi02.Other
import Conjectures.TriangleLogSaving.Oi02.Partition
import Conjectures.TriangleLogSaving.Oi02.Sort
import Conjectures.TriangleLogSaving.Oi02.Wide

namespace Orchard.Seeds
open Finset Book
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
private theorem data : (insert 0 (keep.image rowCode)).card = 170 ∧
    (∀ u ∈ insert 0 (keep.image rowCode), u < 2^171) ∧
    exceptional.length = 358 ∧ ascending exceptional = true ∧
    exceptional.all (fun u => decide (u < 2^171)) = true := by decide +kernel

theorem barred_size : barred.card = 170 := by
  have eq : barred = (insert 0 (keep.image rowCode)).image cells := by
    rw [image_insert,zero_c,barred,B,image_image]
    apply congrArg (insert (∅ : Finset ℕ))
    apply image_congr
    intro i hi
    exact actual i (mem_sdiff.mp hi).1
  rw [eq,card_image_of_injOn]
  · exact data.1
  · intro u hu v hv e
    have a := (same u v).mp e
    rw [Nat.mod_eq_of_lt (data.2.1 _ hu),Nat.mod_eq_of_lt (data.2.1 _ hv)] at a
    exact a

theorem approved_size : E.card = 4776 := by
  have nm : normal.card = 4781 :=
    (bundle_count localCodes roll.2 (fun _ h => (in_parent actual h).1)).trans roll.1
  have c := congrArg Finset.card partition
  rw [card_union_of_disjoint noOverlap,card_union_of_disjoint dis,barred_size,nm,Book.total] at c
  omega

theorem exception_set : tinted = excess := by
  rw [tinted,bundle_sorted,exactSet]
  rfl

theorem red_size : tinted.card = 358 := by
  have h : ∀ u ∈ redCodes, u < 2^171 := by
    intro u hu
    have v := (mem_arrange redCodes u).mpr hu
    rw [exactSet] at v
    exact of_decide_eq_true (List.all_eq_true.mp data.2.2.2.2 _ v)
  unfold tinted
  rw [bundle_count _ _ h,exactSet,data.2.2.1]
  rw [exactSet]
  exact data.2.2.2.1

theorem inert {U : Finset ℕ} (h : U ∈ barred ∪ family) : spanTest keep U := by
  rcases mem_union.mp h with f|f
  · rcases mem_insert.mp f with rfl|g
    · intro w hw
      have z := Span.total_zero actual w (fun _ hp => hw _ (kept hp))
      rw [Span.signed _ (empty_subset _) w,z,sum_empty,mul_zero,sub_zero]
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp g
      exact fun _ hw => hw _ hi
  · exact fun w hw => Span.family_span actual U f w (fun _ hp => hw _ (kept hp))

theorem remaining : A = tinted := by
  ext U
  constructor
  · intro hu
    obtain ⟨e,m⟩ := mem_filter.mp hu
    have n := (mem_union.mp (lookup e)).resolve_right (fun f => m (inert (mem_union_right _ f)))
    obtain ⟨u,hm,rfl⟩ := mem_bundle.mp n
    obtain ⟨h,hp,v⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,mf,hg⟩ := List.mem_flatMap.mp v
    obtain ⟨mb,q⟩ := List.mem_filter.mp mf
    have ph : h ∈ P := mem_range.mpr (List.mem_range.mp hp)
    have tag := (marks ph mb q actual).mp (mt (invariants actual ph mb hg).2.mpr m)
    exact mem_bundle.mpr ⟨u,List.mem_flatMap.mpr ⟨h,hp,List.mem_flatMap.mpr
      ⟨b,List.mem_filter.mpr ⟨mb,tag⟩,hg⟩⟩,rfl⟩
  · intro hu
    obtain ⟨u,hm,rfl⟩ := mem_bundle.mp hu
    obtain ⟨h,hp,v⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,mf,hg⟩ := List.mem_flatMap.mp v
    obtain ⟨mb,q⟩ := List.mem_filter.mp mf
    have ph : h ∈ P := mem_range.mpr (List.mem_range.mp hp)
    have c := mt (invariants actual ph mb hg).2.mp (red_no actual b.1 q)
    have n : cells u ∈ normal :=
      mem_bundle.mpr ⟨u,List.mem_flatMap.mpr ⟨h,hp,List.mem_flatMap.mpr
        ⟨b,List.mem_filter.mpr ⟨mb,admitted q⟩,hg⟩⟩,rfl⟩
    have ab : cells u ∈ E ∪ barred := by rw [partition]; exact mem_union_left _ n
    exact mem_filter.mpr ⟨(mem_union.mp ab).resolve_right (fun f => c (inert (mem_union_left _ f))),c⟩

end Orchard.Seeds

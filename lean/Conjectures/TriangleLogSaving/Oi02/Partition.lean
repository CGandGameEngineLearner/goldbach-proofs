import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Grow
import Conjectures.TriangleLogSaving.Oi02.Laws
import Conjectures.TriangleLogSaving.Oi02.Ledger
import Conjectures.TriangleLogSaving.Oi02.Local
import Conjectures.TriangleLogSaving.Oi02.Lower
import Conjectures.TriangleLogSaving.Oi02.Tree
import Conjectures.TriangleLogSaving.Oi02.Upper

namespace Orchard.Seeds
open Finset Book
open scoped Classical

theorem law (u : ℕ) : permitted u = true ↔ allowed (cells u) :=
  perm_iff (all_laws actual) u

theorem recognizes {U : Finset ℕ} {h : ℕ} (hp : h ∈ P)
    (hu : nested h U) (a : allowed U) : U ∈ normal := by
  obtain ⟨b,hb,u,mu,rfl⟩ := decompose actual hp hu
  have i := (invariants actual hp hb mu).1.mp a
  exact mem_bundle.mpr ⟨u,List.mem_flatMap.mpr ⟨h,List.mem_range.mpr (mem_range.mp hp),
    List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,(law _).mpr i⟩,mu⟩⟩,rfl⟩

theorem accepts {U : Finset ℕ} (hu : U ∈ normal) : allowed U := by
  obtain ⟨u,hm,rfl⟩ := mem_bundle.mp hu
  obtain ⟨h,hp,v⟩ := List.mem_flatMap.mp hm
  obtain ⟨b,hb,hg⟩ := List.mem_flatMap.mp v
  obtain ⟨m,q⟩ := List.mem_filter.mp hb
  exact (invariants actual (mem_range.mpr (List.mem_range.mp hp)) m hg).1.mpr ((law _).mp q)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 90000000 in
theorem ordinary : (∀ i ∈ keep, (List.range 26).any (fun h => fitsHere h (rowCode i)) = true) ∧
    candidates.all permitted = true ∧
    2801127931249501565207138688332314796916282524200554 ∈ lawCodes := by
  decide +kernel

def barred : Finset (Finset ℕ) := insert ∅ B

theorem eliminated : barred ⊆ normal := by
  intro U hu
  rcases mem_insert.mp hu with rfl|hu
  · apply recognizes (h := 0) (by decide)
    · exact ⟨empty_subset _,fun _ _ => .inl (empty_subset _)⟩
    · intro W _
      simp
  · have a : allowed U := fun _ h => (mem_filter.mp h).2.2 U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨h,hp,v⟩ := List.any_eq_true.mp (ordinary.1 i hi)
    have pp : h ∈ P := mem_range.mpr (List.mem_range.mp hp)
    apply recognizes pp _ a
    rw [actual _ (mem_sdiff.mp hi).1]
    exact (decode_fit actual _ pp _ v).2

theorem lookup {U : Finset ℕ} (e : U ∈ E) : U ∈ normal ∪ family := by
  obtain ⟨hu,ok⟩ := mem_filter.mp e
  by_cases large : ∀ i ∈ P, ¬ U ⊆ r i
  · exact mem_union_right _ (wide_family actual (family_wide actual) (mem_filter.mpr ⟨hu,large⟩))
  push Not at large
  obtain ⟨h,hp,sub⟩ := large
  have chk := ok _ (show cells 2801127931249501565207138688332314796916282524200554 ∈ laws by
    rw [all_laws actual]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,ordinary.2.2,rfl⟩))
  exact mem_union_left _ (recognizes hp (only_nested actual hu chk h hp sub) ok)

theorem dis : Disjoint normal family := by
  apply disjoint_left.mpr
  intro U hu hf
  obtain ⟨u,h,rfl⟩ := mem_bundle.mp hu
  obtain ⟨i,hi,k⟩ := (in_parent actual h).2
  exact (mem_filter.mp (family_wide actual hf)).2 i hi k.1

theorem noOverlap : Disjoint E barred := by
  apply disjoint_left.mpr
  intro U hu hb
  obtain ⟨_,ne,_,absent,_⟩ := mem_filter.mp (mem_filter.mp hu).1
  rcases mem_insert.mp hb with h|h
  · exact ne.ne_empty h
  · exact absent h

theorem partition : E ∪ barred = normal ∪ family := by
  apply Subset.antisymm
  · exact union_subset (fun _ he => lookup he) (fun _ hb => mem_union_left _ (eliminated hb))
  intro U hu
  rcases mem_union.mp hu with h|h
  · by_cases z : U ∈ barred
    · exact mem_union_right _ z
    have a := accepts h
    obtain ⟨u,hm,rfl⟩ := mem_bundle.mp h
    obtain ⟨i,hi,m⟩ := (in_parent actual hm).2
    have ne : (cells u).Nonempty :=
      nonempty_iff_ne_empty.mpr (fun e => z (mem_insert.mpr (.inl e)))
    have nb : cells u ∉ B := fun f => z (mem_insert.mpr (.inr f))
    exact mem_union_left _ (mem_filter.mpr ⟨nested_pool actual i hi m ne nb,a⟩)
  · have p := (mem_filter.mp (family_wide actual h)).1
    obtain ⟨u,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact mem_union_left _ (mem_filter.mpr ⟨p,(law _).mp (List.all_eq_true.mp ordinary.2.1 _ hm)⟩)
end Orchard.Seeds

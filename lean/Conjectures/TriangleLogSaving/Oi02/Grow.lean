import Mathlib
import Conjectures.TriangleLogSaving.Oi02.Blocks
import Conjectures.TriangleLogSaving.Oi02.Wide

namespace Orchard.Seeds
open Finset Book

theorem kept : P ⊆ keep := by decide +kernel

def separate (l : List ℕ) : Bool :=
  decide (l.Pairwise fun i j => apart (rowCode i) (rowCode j) = true) &&
    l.all (fun i => decide (i ∈ keep))
def geometric (b : Block) : Bool :=
  separate b.2 && b.2.all (fun j => apart b.1 (rowCode j))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 200000000 in
private theorem shape : ∀ h ∈ P, (blocks h).all geometric = true := by decide +kernel

theorem permitted_add {U V : Finset ℕ} (hv : V ∈ B) (dis : Disjoint U V) :
    allowed (U ∪ V) ↔ allowed U := by
  unfold allowed
  refine forall_congr' fun W => forall_congr' fun hw => ?_
  have ev := (mem_filter.mp hw).2.2 V hv
  have dj : Disjoint (U ∩ W) (V ∩ W) := dis.mono inter_subset_left inter_subset_left
  rw [union_inter_distrib_right,card_union_of_disjoint dj]
  simp only [Nat.even_iff] at ev ⊢
  rw [Nat.add_mod,ev,add_zero,Nat.mod_mod]

theorem controlled_add (rows : ∀ i ∈ I, r i = cells (rowCode i))
    {U V : Finset ℕ} (hs : U ⊆ D) (hv : V ∈ B) (dis : Disjoint U V) :
    spanTest keep (U ∪ V) ↔ spanTest keep U := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  unfold spanTest
  refine forall_congr' fun w => forall_congr' fun hw => ?_
  have z := Span.total_zero rows w (fun j hj => hw _ (kept hj))
  have e := hw _ hi
  rw [Span.signed _ (row_sub i) w,z] at e
  have v : ∑ x ∈ r i, w x = 0 := by linarith only [e]
  rw [Span.signed _ (union_subset hs (row_sub i)) w,Span.signed _ hs w,
    sum_union dis,v,add_zero]

theorem expansion (rows : ∀ i ∈ I, r i = cells (rowCode i))
    (l : List ℕ) (sep : separate l)
    (a : ℕ) (free : ∀ i ∈ l, Disjoint (cells a) (cells (rowCode i)))
    (u : ℕ) (hu : u ∈ sums (l.map rowCode)) :
    (allowed (cells (a ||| u)) ↔ allowed (cells a)) ∧
    (spanTest keep (cells (a ||| u)) ↔ spanTest keep (cells a)) := by
  induction l generalizing a u with
  | nil =>
    simp only [List.map_nil,sums,List.mem_singleton] at hu
    rw [hu,cells_or,zero_c,union_empty]
    exact ⟨Iff.rfl,Iff.rfl⟩
  | cons j l ih =>
    simp only [separate,Bool.and_eq_true,decide_eq_true_eq,
      List.pairwise_cons,List.all_cons] at sep
    have sp : separate l := by
      simp only [separate,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨sep.1.2,sep.2.2⟩
    have fl : ∀ i ∈ l, Disjoint (cells a) (cells (rowCode i)) :=
      fun i hi => free i (List.mem_cons_of_mem j hi)
    rw [List.map_cons,sums] at hu
    rcases List.mem_append.mp hu with hv|hv
    · exact ih sp a fl u hv
    obtain ⟨v,hrest,rfl⟩ := List.mem_map.mp hv
    have fj := free j (List.mem_cons_self ..)
    have mem : cells (rowCode j) ∈ B :=
      mem_image.mpr ⟨j,sep.2.1,rows j (mem_sdiff.mp sep.2.1).1⟩
    have f : ∀ i ∈ l, Disjoint (cells (a ||| rowCode j)) (cells (rowCode i)) := by
      intro i hi
      rw [cells_or,disjoint_union_left]
      exact ⟨fl i hi,(apart_iff _ _).mp (sep.1.1 i hi)⟩
    have hyp := ih sp (a ||| rowCode j) f v hrest
    rw [← Nat.or_assoc]
    rw [hyp.1,hyp.2,cells_or,permitted_add mem fj,controlled_add rows (small _) mem fj]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem invariants (rows : ∀ i ∈ I, r i = cells (rowCode i)) {h : ℕ} (hp : h ∈ P)
    {b : Block} (hb : b ∈ blocks h) {u : ℕ} (hu : u ∈ grow b) :
    (allowed (cells u) ↔ allowed (cells b.1)) ∧
    (spanTest keep (cells u) ↔ spanTest keep (cells b.1)) := by
  have c := List.all_eq_true.mp (shape h hp) b hb
  simp only [geometric,Bool.and_eq_true,List.all_eq_true,apart_iff] at c
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact expansion rows _ c.1 _ c.2 v hv

end Orchard.Seeds

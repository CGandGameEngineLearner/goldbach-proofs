import Conjectures.TriangleLogSaving.Oe03.HiFlags
import Conjectures.TriangleLogSaving.Oe03.HiLineCheck

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}



lemma linked_swap {i j : ℕ} (hl : linked i j = true) : linked j i = true := by
  rwa [linked,Bool.or_comm]

lemma linked_properties {i j : ℕ} (hl : linked i j = true) :
    5 ≤ count i + count j ∧ ∀ k, linked i k = true → k = j := by
  simp [linked,edges] at hl
  rcases hl with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    constructor
  all_goals first | decide +kernel | simp [linked,edges]

set_option maxRecDepth 30000 in
lemma tiny_all : ∀ b ∈ ss, tiny b.y = true := by decide +kernel

lemma gate_swap {b c : Atom} (hg : gate b c = true) : gate c b = true := by
  simp only [gate,Bool.or_eq_true] at hg ⊢
  rw [Nat.and_comm]
  tauto

lemma pool_mem (h : Model U Y S) {a : Atom} (ha : a ∈ nearZ)
    {i : ℕ} (hi : i ∈ few Y 3) (hp : pick a (obj U Y i) = true) :
    obj U Y i ∈ pool a := by
  obtain ⟨l,hl,hm,_⟩ := triple_mem h hi
  have hl' : l ∈ table.map Prod.fst := by simpa [table] using hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl'
  have ht := List.all_eq_true.mp flags_ok _ hq
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht _ hm) _ ha
  rw [hp] at hh
  exact List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨hq,hh⟩,List.mem_filter.mpr ⟨hm,hp⟩⟩

lemma read_link (h : Model U Y S) (m : Moves U M) {a b c : ℕ}
    (ha : obj U Y a ∈ nearZ) (hb : obj U Y b ∈ pool (obj U Y a))
    (hc : obj U Y c ∈ pool (obj U Y a)) (ha1 : a < 16) (hb1 : b < 16) (hc1 : c < 16)
    (hne : Y b ≠ Y c) (hlt : b < c) (hg : gate (obj U Y b) (obj U Y c) = true) :
    linked (Y b) (Y c) = true := by
  have ht := List.all_eq_true.mp line_ok _ ha
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht _ hb) _ hc
  rw [valid,close_obj m hb1 hc1,agrees_obj h hb1 hc1,neighbor_obj h ha1 hb1 hc1,hg] at hh
  simpa [obj,hne,hlt] using hh

lemma force_link (h : Model U Y S) (m : Moves U M) (hz : (Z Y).card = 2)
    {i j : ℕ} (hi : i ∈ few Y 3) (hj : j ∈ few Y 3) (hne : Y i ≠ Y j)
    (hw : i ∈ few Y 2 ∨ ¬Disjoint (support (Y i)) (support (Y j))) :
    linked (Y i) (Y j) = true := by
  obtain ⟨a,ha,ha0⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset ℕ).card < (Z Y).card by rw [hz]; decide)
  simp only [mem_singleton] at ha0
  have ha1 := mem_range.mp (mem_filter.mp ha).1
  have hza : obj U Y a ∈ nearZ := List.mem_filter.mpr ⟨zs_mem h ha ha0,near_obj m ha1⟩
  have choose_rep (x : ℕ) (hx : x ∈ few Y 3) :
      ∃ b < 16, Y b = Y x ∧ obj U Y b ∈ pool (obj U Y a) := by
    obtain ⟨b,hb,eb,hlt⟩ := rep h ha ha0 hx
    have hb1 := (few_elem h hb).1
    refine ⟨b,hb1,eb,pool_mem h hza hb ?_⟩
    rw [pick,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨decide_eq_true hlt,agrees_obj h ha1 hb1⟩,close_obj m ha1 hb1⟩
  obtain ⟨b,hb1,eb,hb⟩ := choose_rep i hi
  obtain ⟨c,hc1,ec,hc⟩ := choose_rep j hj
  have hbc : Y b ≠ Y c := by rwa [eb,ec]
  have hg : gate (obj U Y b) (obj U Y c) = true := by
    simp only [gate,obj,eb,ec,Bool.or_eq_true]
    rcases hw with ht|hd
    · exact Or.inl (Or.inr (tiny_all (obj U Y i) (ss_mem h ht)))
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hd
    refine Or.inl (Or.inl (bne_iff_ne.mpr ?_))
    intro hq
    have hh := congrArg (fun t : ℕ => t.testBit x) hq
    simp [(mem_filter.mp hx).2,(mem_filter.mp hx').2] at hh
  rw [← eb,← ec]
  rcases lt_or_gt_of_ne (show b ≠ c by rintro rfl; contradiction) with ht|ht
  · exact read_link h m hza hb hc ha1 hb1 hc1 hbc ht hg
  · exact linked_swap (read_link h m hza hc hb ha1 hc1 hb1 hbc.symm ht (gate_swap hg))

end O3.Hi

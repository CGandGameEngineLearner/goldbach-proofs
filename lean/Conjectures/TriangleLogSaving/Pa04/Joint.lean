import Conjectures.TriangleLogSaving.Pa04.Catalogue
import Conjectures.TriangleLogSaving.Pa04.Cancel
import Conjectures.TriangleLogSaving.Pa04.Modes
import Conjectures.TriangleLogSaving.Ow02.Singular

namespace PA4
open Finset PairErasure OV03 ModeAux
open scoped Classical

private lemma joint_mem {b : ℕ} (hb : b ∈ range 42) : fixed b ≤ joint := by
  exact fun d hd => Submodule.subset_span ⟨OU02.winner b,fix_mem hb,hd⟩

-- On each core triple, the directions for repairs zero and one are independent.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
private lemma cross_core {s : Finset ℕ} (hs : s ∈ cores) :
    ∃ d ∈ joint, exactOn s d ∧ rd (OU02.winner 1) d ≠ 0 := by
  have hb : 0 ∈ range 42 := by decide
  have he : 1 ∈ range 42 := by decide
  have hh : s ∈ parts 0 := List.mem_append.mpr (Or.inl hs)
  obtain ⟨F,hf,hl⟩ := part_mode hb hh
  obtain ⟨hp,x,y,hx,hy,ne,eq,chg⟩ := mem_filter.mp hf
  have no := hl.extra.mpr hs
  have flipped : ∀ U, U ∈ F ↔ U ∈ M ∧ obs U x ≠ obs U y := by
    intro U
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := (chg U).mp h
      exact ⟨(mem_insert.mp hm).resolve_left fun e => no (e ▸ h),hn⟩
    · exact fun h => (chg U).mpr ⟨mem_insert_of_mem h.1,h.2⟩
  refine ⟨dv x y, joint_mem hb (Submodule.subset_span ⟨x,y,hx,hy,eq,fun _ => rfl⟩),?_,?_⟩
  · intro i hi
    unfold ev
    have hm : row i ∈ M := mem_image_of_mem row hi
    rw [read_dv,ne_eq,sub_eq_zero,← hl.rows i hi,flipped,and_iff_right hm]
  · rw [read_dv,ne_eq,sub_eq_zero]
    intro e
    apply separate
    apply OW02.sing_of_three (fix_mem hb) (fix_mem he) hx hy ne _ flipped (mem_powersetCard.mp hp).2
    intro U hu
    rcases mem_union.mp hu with h | h
    · exact eq U (mem_insert_of_mem h)
    rcases mem_insert.mp h with rfl | h
    · exact eq _ (mem_insert_self _ _)
    · rw [mem_singleton] at h
      rw [h,e]

private lemma slice_core {a b c : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hs : ({a,b,c} : Finset ℕ) ∈ cores) : has joint {a,c} := by
  have one : 1 ∈ range 42 := by decide
  obtain ⟨x,hx,ex,nx⟩ := cross_core hs
  obtain ⟨y,hy,ey,zy⟩ := core_has one hs
  exact cancel_at ha hb hc (s := {a,b,c}) (Subset.refl _) (by simp)
    hx (joint_mem one hy) ex ey nx zy

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
private lemma realize_edge : ∀ s ∈ edges, has joint s := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨⟨i,j,k⟩,ht,hp⟩ := List.mem_flatMap.mp h
    rw [OW02.short_eq] at ht
    obtain ⟨hi,hj,hk,_⟩ := OV01.mem3.mp (mem_t.mp (List.mem_filter.mp ht).1)
    have mem : ({i,j,k} : Finset ℕ) ∈ cores := List.mem_map.mpr ⟨(i,j,k),ht,rfl⟩
    simp only [pairings,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · apply slice_core hi hk hj
      rwa [show ({i,k,j} : Finset ℕ) = {i,j,k} by ext; simp only [mem_insert,mem_singleton]; tauto]
    · exact slice_core hi hj hk mem
    · apply slice_core hj hi hk
      rwa [insert_comm]
  · obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp h
    have mem : b ∈ range 42 := mem_range.mpr (List.mem_range.mp hb)
    have hpart : s ∈ parts b := by
      rw [parts_eq mem]
      exact List.mem_append.mpr (Or.inr hp)
    obtain ⟨d,hd,he⟩ := parts_has mem hpart
    exact ⟨d,joint_mem mem hd,he⟩

private lemma joint_cover {i : ℕ} (hi : i ∈ I) (hn : i ∉ seen) :
    joint ≤ LinearMap.ker (ev i) := by
  apply Submodule.span_le.mpr
  rintro d ⟨C,hc,h⟩
  rw [fix_eq] at hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  have cover : ∀ s ∈ parts b, s ⊆ seen := by rw [parts_eq hb]; exact seen_all b hb
  exact LinearMap.mem_ker.mpr (parts_cover hb cover d h i hi hn)

theorem joint_dim : Module.finrank ℝ joint = 71 := by
  apply le_antisymm
  · have card : (seen.erase 27).card = 71 := by decide +kernel
    rw [← card]
    apply upper
    intro d hd hz
    apply alone (show 27 ∈ I by decide)
    intro i hi ne
    by_cases hs : i ∈ seen
    · exact hz i (mem_erase.mpr ⟨ne,hs⟩)
    exact LinearMap.mem_ker.mp (joint_cover hi hs hd)
  · rw [← joint_certificate.2]
    exact lower realize_edge joint_certificate.1

end PA4

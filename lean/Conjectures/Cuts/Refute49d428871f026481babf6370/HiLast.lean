import Conjectures.Cuts.Refute49d428871f026481babf6370.HiSpan
import Conjectures.TriangleLogSaving.Oe02.HiPlane

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}


lemma fold_code (l : List ℕ) (hl : ∀ i ∈ l, i ∈ I) :
    fold O3.Hi.code l = fold ep l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change O3.Hi.code i ^^^ fold O3.Hi.code l = ep i ^^^ fold ep l
    rw [O3.Hi.code_eq i (hl i (by simp)),ih (fun j hj => hl j (by simp [hj]))]

lemma support_or (u v : ℕ) : support (u ||| v) = support u ∪ support v := by
  ext i
  simp only [support,mem_filter,Nat.testBit_or,Bool.or_eq_true,mem_union]
  tauto

lemma final_row (h : O3.Model U Y S) {u d : ℕ}
    (hu : support u ⊆ S) (hd : d ∈ few Y 3) :
    ∃ l ∈ fewRows u, obj U Y d ∈ cells l := by
  obtain ⟨hd1,hd0,_,_⟩ := O3.Hi.few_elem h hd
  rw [fewRows]
  split
  next hc =>
    have he : support u = S := eq_of_subset_of_card_le hu (h.small.trans hc.ge)
    let l := (slots u).filter fun i => (Y d).testBit i
    have hl : l.Sublist (slots u) := List.filter_sublist
    have hn : l.Nodup := (List.nodup_range.filter _).filter _
    have hs : l.toFinset = support (Y d) := by
      ext i
      simp only [l,slots,List.mem_toFinset,List.mem_filter,List.mem_range,support,I,mem_filter,mem_range]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h' =>
        ⟨⟨h'.1,(mem_filter.mp (show i ∈ support u by
          rw [he]; exact h.sub _ hd1 (mem_filter.mpr ⟨mem_range.mpr h'.1,h'.2⟩))).2⟩,h'.2⟩⟩
    have hi (i : ℕ) (hm : i ∈ l) : i ∈ I :=
      mem_range.mpr (List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hm).1).1)
    have hf := (h.lift _ hd1 l hn hs).2
    refine ⟨l,List.mem_filter.mpr ⟨List.mem_sublists.mpr hl,?_⟩,O3.Hi.cell_mem h hd1 hd0 hn hs⟩
    rw [fold_code l hi,beq_iff_eq]
    exact hf
  next _ =>
    obtain ⟨l,hl,hm,_⟩ := O3.Hi.triple_mem h hd
    refine ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true ?_⟩,hm⟩
    rw [mask_cell hm,pop_eq,wt]
    have hs : support (u ||| Y d) ⊆ S := by
      rw [support_or];exact union_subset hu (h.sub _ hd1)
    apply le_trans _ h.small
    apply card_le_card
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact hs (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans (by decide : 171 < 175)),hb⟩)

lemma no_rank_four (h : O3.Model U Y S) (ok : ss.all fourthOK = true)
    (hz : (Z Y).card = 1) : False := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc,hcx⟩ := three h hz
  obtain ⟨ha1,ha0,_,_⟩ := O3.Hi.few_elem h ha
  obtain ⟨hb1,_,_,_⟩ := O3.Hi.few_elem h hb
  obtain ⟨hc1,_,_,_⟩ := O3.Hi.few_elem h hc
  obtain ⟨hcl,hsize⟩ := span_facts ha1 hb1 hc1 ha0 hab hbc hcx
  obtain ⟨d,hd,hout⟩ := fourth h hz hcl hsize
  have make (i : ℕ) (hi : i ∈ few Y 2) (hai : a < i) :
      obj U Y i ∈ ss.filter (clique (obj U Y a)) := by
    have hi1 := (O3.Hi.few_elem h hi).1
    refine List.mem_filter.mpr ⟨O3.Hi.ss_mem h hi,?_⟩
    simp only [clique,Bool.and_eq_true]
    exact ⟨⟨decide_eq_true hai,bne_iff_ne.mpr
      (fun he => hai.ne (O3.Hi.injective h hz ha1 hi1 he))⟩,O3.Hi.agrees_obj h ha1 hi1⟩
  have hcy : Y a ^^^ Y b ≠ Y c := by
    rw [← h.yxor _ ha1 _ hb1]
    exact fun he => hcx (O3.Hi.injective h hz (lim ha1 hb1) hc1 he).symm
  have hm : edge (obj U Y a) (obj U Y b) (obj U Y c) = true := by
    simp only [edge,Bool.and_eq_true]
    exact ⟨⟨⟨⟨decide_eq_true hbc,bne_iff_ne.mpr
      (fun he => hbc.ne (O3.Hi.injective h hz hb1 hc1 he))⟩,
        bne_iff_ne.mpr hcy⟩,O3.Hi.agrees_obj h hb1 hc1⟩,O3.Hi.neighbor_obj h ha1 hb1 hc1⟩
  have ht := List.all_eq_true.mp ok _ (O3.Hi.ss_mem h ha)
  have he := List.all_eq_true.mp (List.all_eq_true.mp ht _ (make b hb hab)) _ (make c hc (hab.trans hbc))
  simp only [hm,Bool.not_true,Bool.false_or] at he
  have hu : support (Y a ||| Y b ||| Y c) ⊆ S := by
    rw [support_or,support_or]
    exact union_subset (union_subset (h.sub _ ha1) (h.sub _ hb1)) (h.sub _ hc1)
  obtain ⟨l,hl,hld⟩ := final_row h hu hd
  have hh := List.all_eq_true.mp (List.all_eq_true.mp he l hl) _ hld
  rw [O3.Hi.enters_obj h ha1 hb1 hc1 (O3.Hi.few_elem h hd).1,Bool.not_true,
    Bool.false_or,decide_eq_true_eq] at hh
  exact hout hh

end RH.Hi


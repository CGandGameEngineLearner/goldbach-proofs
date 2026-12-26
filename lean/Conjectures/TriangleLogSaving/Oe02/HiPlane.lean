import Conjectures.TriangleLogSaving.Oe02.HiPlaneCheck
import Conjectures.TriangleLogSaving.Oe02.HiPlaneExt
import Conjectures.TriangleLogSaving.Oe02.HiPlaneNorm

namespace OE.Hi
open Finset
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

lemma in_patterns {a b e : Atom} (hbase : (a,b) ∈ bases) (hp : pref a b e.t = true)
    (hf : fits a b e = true) {l : List ℕ} (hl : l ∈ triples 0) (hc : e ∈ cells l) :
    l ∈ patterns := by
  have hb := List.all_eq_true.mp patterns_ok l hl
  rw [listed, Bool.or_eq_true] at hb
  rcases hb with he|hknown
  · have hmem : (a,b) ∈ basesAt e.t := List.mem_filter.mpr ⟨hbase,hp⟩
    have hd := List.all_eq_true.mp (List.all_eq_true.mp he e hc) _ hmem
    change (!fits a b e) = true at hd
    rw [hf] at hd
    contradiction
  · simpa using hknown

lemma not_both (h : Model U Y S) {a b e d : ℕ} (ha : a < 16) (hb : b < 16)
    (he : e < 16) (hd : d < 16) (hy : Y b = 0) (hn : Y d ≠ 0)
    (hne : Y d ≠ Y e) (hbase : (obj U Y a,obj U Y b) ∈ bases)
    (heq : obj U Y e ∈ third (obj U Y a) (obj U Y b))
    (hdq : obj U Y d ∈ third (obj U Y a) (obj U Y b)) : False := by
  have ht := List.all_eq_true.mp small_extensions _ hbase
  have hp := List.all_eq_true.mp (List.all_eq_true.mp ht _ heq) _ hdq
  change (spills (obj U Y b) (obj U Y e) (Y d) ||
    !enters (obj U Y a) (obj U Y b) (obj U Y e) (obj U Y d)) = true at hp
  have hc : pop (Y b ||| Y e ||| Y d) ≤ 5 := by
    rw [pop_eq,wt]
    apply le_trans _ h.small
    apply card_le_card
    intro x hx
    obtain ⟨hx, hg⟩ := mem_filter.mp hx
    have hi : x ∈ I := mem_range.mpr ((mem_range.mp hx).trans (by decide : 171 < 175))
    rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at hg
    rcases hg with (hg|hg)|hg
    · exact h.sub b hb (mem_filter.mpr ⟨hi,hg⟩)
    · exact h.sub e he (mem_filter.mpr ⟨hi,hg⟩)
    · exact h.sub d hd (mem_filter.mpr ⟨hi,hg⟩)
  have hdb : Y d ≠ Y b := by rwa [hy]
  have hdbe : Y d ≠ Y b ^^^ Y e := by rwa [hy,Nat.zero_xor]
  rw [enters_obj h ha hb he hd] at hp
  simp [spills,obj,hdb,hne,hdbe,not_lt.mpr hc] at hp


lemma mask_cell {e : ℕ} {l : List ℕ} (hm : obj U Y e ∈ cells l) : mask l = Y e := by
  unfold cells atomsAt at hm
  obtain ⟨i,_,ht⟩ := List.mem_flatMap.mp hm
  obtain ⟨t,_,he⟩ := List.mem_map.mp ht
  exact congrArg Atom.y he

lemma meet_pair (h : Model U Y S) {e d : ℕ} (he : e < 16) (hd : d < 16)
    (hc : count (Y d) = 4) (hm : obj U Y e ∈ cells [27,116]) :
    ∃ i ∈ support (Y d), i = 27 ∨ i = 116 := by
  have hp : support (Y e) = {27,116} := by
    rw [← mask_cell hm]
    ext x
    simp [support, I, mask_bit]
    omega
  have he2 : (support (Y e)).card = 2 := by rw [hp]; decide
  have hmeet : ¬Disjoint (support (Y d)) (support (Y e)) := by
    intro hdis
    have hh := (card_le_card (union_subset (h.sub d hd) (h.sub e he))).trans h.small
    rw [card_union_of_disjoint hdis,he2,← count,hc] at hh
    contradiction
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hmeet
  exact ⟨i,hi,by simpa [hp] using hi'⟩

lemma split_four (h : Model U Y S) {i d : ℕ} (hd : d < 16) (hd0 : d ≠ 0)
    (hc : count (Y d) = 4) (hi : i ∈ support (Y d)) :
    ∃ l ∈ triples (ep i), l.length = 3 ∧ obj U Y d ∈ cells (i :: l) := by
  let l := ((support (Y d)).erase i).sort (· ≤ ·)
  have hp : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hl : l.length = 3 := by
    unfold count at hc
    simp [l,card_erase_of_mem hi,hc]
  have hnd : (i :: l).Nodup := List.nodup_cons.mpr
    ⟨by simp [l],hp.imp (fun h => ne_of_lt h)⟩
  have he : (i :: l).toFinset = support (Y d) := by simp [l,insert_erase hi]
  have hf := (h.lift d hd _ hnd he).2
  change ep i ^^^ fold ep l = 0 at hf
  refine ⟨l,mem_triples _ _ hp ?_ (by omega) (by omega)
    (Nat.xor_eq_zero_iff.mp hf).symm,hl,cell_mem h hd hd0 hnd he⟩
  intro j hj
  have hmem := List.mem_toFinset.mpr (List.mem_cons_of_mem i hj)
  rw [he] at hmem
  exact mem_range.mp (h.ssub (h.sub d hd hmem))

lemma not_fourth (h : Model U Y S) {a b e d : ℕ} (ha : a < 16) (hb : b < 16)
    (he : e < 16) (hd : d ∈ few Y 4) (hc : count (Y d) = 4)
    (hy : Y b = 0) (hne : Y d ≠ Y e) (hbase : (obj U Y a,obj U Y b) ∈ bases)
    (heq : obj U Y e ∈ cells [27,116]) (hp : pref (obj U Y a) (obj U Y b) e = true)
    (hf : fits (obj U Y a) (obj U Y b) (obj U Y e) = true) : False := by
  obtain ⟨hd,hd0,hny,_⟩ := few_elem h hd
  obtain ⟨i,hi,hi'⟩ := meet_pair h he hd hc heq
  obtain ⟨l,hl,hl3,hml⟩ := split_four h hd hd0 hc hi
  have hkey : ep i = ep 27 := by rcases hi' with rfl|rfl <;> decide +kernel
  rw [hkey] at hl
  have ht := List.all_eq_true.mp fourth_extensions _ hl
  have hm : ((obj U Y a,obj U Y b),obj U Y e) ∈ quadBases := by
    exact List.mem_flatMap.mpr ⟨_,hbase,List.mem_map.mpr ⟨obj U Y e,
      List.mem_filter.mpr ⟨heq,Bool.and_eq_true_iff.mpr ⟨hp,hf⟩⟩,rfl⟩⟩
  simp only [quad,hl3,beq_self_eq_true,Bool.not_true,Bool.false_or] at ht
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht _ hm)
  apply not_final h ha hb he hd (by rwa [hy]) hne (by rwa [hy,Nat.zero_xor]) hml
  rcases hi' with rfl|rfl
  · exact hh.1
  · exact hh.2

lemma third_mem {a b e : Atom} {l : List ℕ} (hl : l ∈ patterns)
    (hm : e ∈ cells l) (hp : pref a b e.t = true) (hf : fits a b e = true) :
    e ∈ third a b := List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨l,hl,hm⟩,
      Bool.and_eq_true_iff.mpr ⟨hp,hf⟩⟩

lemma no_plane (h : Model U Y S) (hz : 3 ≤ (Z Y).card) : ¬ HasPlane Y := by
  rintro ⟨_,_,c,d,_,_,_,_,_,hc,hd,hcd,hc4⟩
  obtain ⟨a,b,ha,hb,ha0,hb0,hab,hbase⟩ := anchors h hz
  have hal := mem_range.mp (mem_filter.mp ha).1
  have hbl := mem_range.mp (mem_filter.mp hb).1
  have hyb := (mem_filter.mp hb).2
  obtain ⟨e,he,ee,hepref,hefit⟩ := preferred h ha hb ha0 hb0 hab hc
  have hel := (few_elem h he).1
  obtain ⟨l,hl,hml,hlen⟩ := triple_mem h he
  have hlp := in_patterns hbase hepref hefit hl hml
  by_cases he4 : count (Y d) = 4
  · have hs : l.length ≤ 2 := by rw [hlen,ee]; exact hc4 he4
    have heq := unique_short l hlp hs
    subst l
    exact not_fourth h hal hbl hel hd he4 hyb (by rwa [ee,ne_comm]) hbase hml hepref hefit
  have hd3 : d ∈ few Y 3 := by
    obtain ⟨hdL,hdn,hd4⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hdL,hdn,by omega⟩
  obtain ⟨f,hf,ef,hfpref,hffit⟩ := preferred h ha hb ha0 hb0 hab hd3
  obtain ⟨m,hm,hmm,_⟩ := triple_mem h hf
  have hmp := in_patterns hbase hfpref hffit hm hmm
  exact not_both h hal hbl hel (few_elem h hf).1 hyb (few_elem h hf).2.2.1
    (by rwa [ef,ee,ne_comm]) hbase (third_mem hlp hml hepref hefit)
    (third_mem hmp hmm hfpref hffit)

end OE.Hi

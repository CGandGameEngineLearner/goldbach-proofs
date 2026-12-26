import Conjectures.Cuts.Refute49d428871f026481babf6370.HiScore
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiTiny

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}


def TinyReady := ∀ i : ℕ, testBlock (markers.idxOf i) = true

lemma split_four (h : O3.Model U Y S) {i d : ℕ} (hd : d < 16) (hd0 : d ≠ 0)
    (hc : count (Y d) = 4) (hi : i ∈ support (Y d)) :
    ∃ l ∈ triples (ep i), l.length = 3 ∧ i ∉ l ∧ obj U Y d ∈ cells (i :: l) := by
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
    (Nat.xor_eq_zero_iff.mp hf).symm,hl,by simp [l],O3.Hi.cell_mem h hd hd0 hnd he⟩
  intro j hj
  have hmem := List.mem_toFinset.mpr (List.mem_cons_of_mem i hj)
  rw [he] at hmem
  exact mem_range.mp (h.ssub (h.sub d hd hmem))

lemma combined (h : O3.Model U Y S) {b c : ℕ} (hb : b ∈ few Y 2) (hc : c ∈ few Y 2)
    (hne : Y b ≠ Y c) :
    5 ≤ count (Y b) + count (Y c) + count (Y b ^^^ Y c) := by
  obtain ⟨hb1,_,hbn,_⟩ := O3.Hi.few_elem h hb
  obtain ⟨hc1,_,hcn,_⟩ := O3.Hi.few_elem h hc
  have hx := lim hb1 hc1
  have he := h.yxor _ hb1 _ hc1
  have hxp := O3.Hi.count_pos h hx (by
    rw [he]; exact fun e => hne (Nat.xor_eq_zero_iff.mp e))
  have hbp := O3.Hi.count_pos h hb1 hbn
  have hcp := O3.Hi.count_pos h hc1 hcn
  have hne' : Y (b ^^^ c) ≠ Y b := by
    intro hh
    rw [he] at hh
    exact hcn (by simpa using congrArg (fun n => Y b ^^^ n) hh)
  have hne'' : Y (b ^^^ c) ≠ Y c := by
    intro hh
    rw [he] at hh
    exact hbn (by simpa using congrArg (fun n => n ^^^ Y c) hh)
  have h1 := O3.Hi.singleton h _ hb1
  have h2 := O3.Hi.singleton h _ hc1
  have h3 := O3.Hi.singleton h _ hx
  have g1 : count (Y b) = 1 → count (Y c) ≠ 1 :=
    fun ha hd => hne ((h1 ha).trans (h2 hd).symm)
  have g2 : count (Y b) = 1 → count (Y (b ^^^ c)) ≠ 1 :=
    fun ha hd => hne' ((h3 hd).trans (h1 ha).symm)
  have g3 : count (Y c) = 1 → count (Y (b ^^^ c)) ≠ 1 :=
    fun ha hd => hne'' ((h3 hd).trans (h2 ha).symm)
  rw [←he];omega

lemma find_four (h : O3.Model U Y S) (ok : Checked) (hz : (Z Y).card = 2)
    {b c : ℕ} (hb : b ∈ few Y 2) (hc : c ∈ few Y 2) (hne : Y b ≠ Y c) :
    ∃ d < 16, Outside (Y b) (Y c) (Y d) ∧ count (Y d) = 4 := by
  have hmass := combined h hb hc hne
  have hb' := (mem_filter.mp hb).2.2
  have hc' := (mem_filter.mp hc).2.2
  have hh := count_xor (Y b) (Y c)
  by_contra! hn
  have lower (i : ℕ) (hi : i ∈ L) (ho : Outside (Y b) (Y c) (Y i)) :
      5 ≤ count (Y i) := by
    have ht := hn i (mem_range.mp hi) ho
    by_contra! hlow
    have hs := no_third h ok hz (few_mono Y (by decide : 2 ≤ 3) hb)
      (few_mono Y (by decide : 2 ≤ 3) hc) hne (Or.inl hb') i
      (mem_filter.mpr ⟨hi,ho.1,by omega⟩)
    exact hs.elim ho.2.2.1 (fun he => he.elim ho.2.1 ho.2.2.2)
  have le : (∑ _i ∈ L,(5:ℕ)) ≤ ∑ i ∈ L, charge Y 5 (Y b) (Y c) i :=
    sum_le_sum (fun i hi => charge_min (lower i hi))
  have hl : (∑ _i ∈ L,(5:ℕ)) = 80 := by simp [L]
  have hu := charge_max h hz 5 (Y b) (Y c)
  omega

lemma use_tiny (h : O3.Model U Y S) (ok : Checked) (hz : (Z Y).card = 2)
    (all : TinyReady) {a b c : ℕ} (ha : a ∈ Z Y) (ha0 : a ≠ 0)
    (hb : b ∈ few Y 2) (hc : c ∈ few Y 2) (hne : Y b ≠ Y c)
    (hb' : b < a ^^^ b) (hc' : c < a ^^^ c) (hbc : b < c) : False := by
  have ha1 := mem_range.mp (mem_filter.mp ha).1
  have hb1 := (O3.Hi.few_elem h hb).1
  have hc1 := (O3.Hi.few_elem h hc).1
  have hu : 3 ≤ (support (Y b) ∪ support (Y c)).card := by
    have hv := combined h hb hc hne
    have hh := count_xor (Y b) (Y c)
    have hs := card_union_add_card_inter (support (Y b)) (support (Y c))
    unfold count at hv hh
    omega
  obtain ⟨d,hd,ho,h4⟩ := find_four h ok hz hb hc hne
  have hd0 : d ≠ 0 := by rintro rfl; exact ho.1 (O3.Hi.yi0 h)
  have hmeet : ¬ Disjoint (support (Y d)) (support (Y b) ∪ support (Y c)) := by
    intro hh
    have hle := (card_le_card (union_subset (h.sub _ hd)
      (union_subset (h.sub _ hb1) (h.sub _ hc1)))).trans h.small
    rw [card_union_of_disjoint hh,←count,h4] at hle
    omega
  obtain ⟨i,hi,hm⟩ := not_disjoint_iff.mp hmeet
  have hi1 := mem_range.mp (mem_filter.mp hi).1
  have hbit : (Y b ||| Y c).testBit i = true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases mem_union.mp hm with hh|hh
    · exact .inl (mem_filter.mp hh).2
    · exact .inr (mem_filter.mp hh).2
  obtain ⟨l,hl,hl3,hnot,hm'⟩ := split_four h hd hd0 h4 hi
  have ht := List.all_eq_true.mp (all i) _ (O3.Hi.zs_mem h ha ha0)
  have hmb : obj U Y b ∈ ss.filter (pick (obj U Y a)) :=
    List.mem_filter.mpr ⟨O3.Hi.ss_mem h hb,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hb',O3.Hi.agrees_obj h ha1 hb1⟩⟩
  have hmc : obj U Y c ∈ ss.filter (pick (obj U Y a)) :=
    List.mem_filter.mpr ⟨O3.Hi.ss_mem h hc,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hc',O3.Hi.agrees_obj h ha1 hc1⟩⟩
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht _ hmb) _ hmc
  have hbc' : (obj U Y b).t < (obj U Y c).t := hbc
  simp only [hbc',decide_true,link_obj h ha1 hb1 hc1 hne,Bool.not_true,Bool.or_false,
    Bool.false_or] at hh
  have hj := List.all_eq_true.mp hh i (List.mem_range.mpr hi1)
  have hbit' : ((obj U Y b).y ||| (obj U Y c).y).testBit i = true := hbit
  simp only [hbit',bne_self_eq_false,Bool.not_true,Bool.or_false,Bool.false_or] at hj
  have hk := List.all_eq_true.mp hj l hl
  have hd' : l.contains i = false := by simpa using hnot
  simp only [hl3,bne_self_eq_false,hd',Bool.or_false,Bool.false_or] at hk
  have hf := clear_obj h ha1 hb1 hc1 hd (List.all_eq_true.mp hk _ hm')
  exact hf.elim ho.2.2.1 (fun he => he.elim ho.2.1 ho.2.2.2)

lemma no_rank_three (h : O3.Model U Y S) (ok : Checked) (all : TinyReady)
    (hz : (Z Y).card = 2) : False := by
  obtain ⟨i,hi,j,hj,hne⟩ := two_small h ok hz
  obtain ⟨a,ha,ha0⟩ := anchor h hz
  obtain ⟨b,hb,eb,ht⟩ := O3.Hi.rep h ha ha0 hi
  obtain ⟨c,hc,ec,hu⟩ := O3.Hi.rep h ha ha0 hj
  have hn : Y b ≠ Y c := by rwa [eb,ec]
  rcases lt_or_gt_of_ne (show b ≠ c by rintro rfl;contradiction) with hl|hl
  · exact use_tiny h ok hz all ha ha0 hb hc hn ht hu hl
  · exact use_tiny h ok hz all ha ha0 hc hb hn.symm hu ht hl

end RH.Hi


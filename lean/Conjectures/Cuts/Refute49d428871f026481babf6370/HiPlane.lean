import Conjectures.Cuts.Refute49d428871f026481babf6370.HiProjectionProof
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiDecision
import Conjectures.Cuts.Refute49d428871f026481babf6370.HiRowsProof
import Conjectures.TriangleLogSaving.Oe02.HiPlane
import Conjectures.TriangleLogSaving.Oe03.HiSphere

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}


lemma many_fours (h : O3.Model U Y S) (hs : ¬(few Y 2).Nonempty)
    (hz : (Z Y).card ≤ 4) : (Z Y).card < (few Y 4).card := by
  have hc : (∑ _i ∈ L,(5:ℕ)) ≤ (∑ i ∈ L,count (Y i)) + 5*(Z Y).card + 2*(few Y 4).card := by
    simp only [Z,few,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hp : Y i ≠ 0 → 2 < count (Y i) :=
      fun hn => lt_of_not_ge (fun hh => hs ⟨i,mem_filter.mpr ⟨hi,hn,hh⟩⟩)
    split_ifs <;> omega
  have hl : (∑ _i ∈ L,(5:ℕ)) = 80 := by simp [L]
  have ht := O3.Hi.total_le h
  omega

lemma many_fives (h : O3.Model U Y S) (hz : (Z Y).card ≤ 4) :
    (Z Y).card < (few Y 5).card := by
  have hc : (∑ _i ∈ L,(6:ℕ)) ≤ (∑ i ∈ L,count (Y i)) + 6*(Z Y).card + 5*(few Y 5).card := by
    simp only [Z,few,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hp := O3.Hi.count_pos h (mem_range.mp hi)
    split_ifs <;> omega
  have hl : (∑ _i ∈ L,(6:ℕ)) = 96 := by simp [L]
  have ht := O3.Hi.total_le h
  omega

lemma scope (h : O3.Model U Y S) {a b e : ℕ} (done : Cover)
    (ha : a < 16) (hb : b < 16)
    (hbase : (obj U Y a,obj U Y b) ∈ bases)
    (he1 : e < 16) (he0 : e ≠ 0)
    (hp : pref (obj U Y a) (obj U Y b) e = true)
    {v : Bool} {l : List ℕ} (hpw : l.Pairwise (· < ·))
    (hnd : (prefRows v ++ l).Nodup) (hset : (prefRows v ++ l).toFinset = support (Y e))
    (hlen : l.length = 4) :
    obj U Y e ∈ (searchRows v).flatMap cells := by
  have hr (i : ℕ) (hi : i ∈ prefRows v ++ l) : i < 175 := by
    have hl := List.mem_toFinset.mpr hi
    rw [hset] at hl
    exact mem_range.mp (h.ssub (h.sub _ he1 hl))
  obtain ⟨⟨q,hq,hz⟩,hk⟩ := h.lift e he1 _ hnd hset
  have hact : active (fold g (prefRows v ++ l)) = true := by
    apply active_label h ha hb he1 he0 hq _ hbase hp
    rw [g_fold _ hr,c_spec _ (mem_range.mpr hq),hz]
  exact List.mem_flatMap.mpr ⟨_,mem_rows done hpw
    (fun i hi => hr i (List.mem_append_right _ hi)) hlen hk hact,
    O3.Hi.cell_mem h he1 he0 hnd hset⟩

lemma eligible (h : O3.Model U Y S) (done : Cover) {a b e : ℕ}
    (ha : a < 16) (hb : b < 16)
    (hbase : (obj U Y a,obj U Y b) ∈ bases)
    (he : e ∈ few Y 4) (hp : pref (obj U Y a) (obj U Y b) e = true)
    (hf : fits (obj U Y a) (obj U Y b) (obj U Y e) = true) :
    obj U Y e ∈ candidates (obj U Y a,obj U Y b) := by
  obtain ⟨he1,he0,hn,hc⟩ := O3.Hi.few_elem h he
  have hpr : proper (obj U Y a,obj U Y b) (obj U Y e) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr he0,hp⟩,hf⟩
  refine List.mem_filter.mpr ⟨?_,hpr⟩
  rw [choices,List.flatMap_append,List.mem_append]
  by_cases h4 : count (Y e) = 4
  · let l := (support (Y e)).sort (· ≤ ·)
    have hpw : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    have hnd : l.Nodup := hpw.imp (fun h => ne_of_lt h)
    have hlen : l.length = 4 := by simpa [l,count] using h4
    have hset : l.toFinset = support (Y e) := by simp [l]
    exact .inr (scope h done ha hb hbase he1 he0 hp hpw hnd hset hlen)
  · have h3 : e ∈ few Y 3 := mem_filter.mpr ⟨mem_range.mpr he1,hn,by omega⟩
    obtain ⟨l,hl,hm,_⟩ := O3.Hi.triple_mem h h3
    exact .inl (List.mem_flatMap.mpr ⟨l,in_patterns hbase hp hf hl hm,hm⟩)

lemma conflict (h : O3.Model U Y S) {a b e d : ℕ}
    (ha : a < 16) (hb : b < 16) (he : e < 16) (hd : d < 16)
    (hne : Y e ≠ Y d)
    (hc : incompatible (obj U Y a,obj U Y b) (obj U Y e) (obj U Y d) = true) : False := by
  have hl : pop (Y e ||| Y d) ≤ 6 := by
    rw [pop_eq,wt]
    exact (card_le_card (O3.Hi.together (O3.Hi.row_cover h he) (O3.Hi.row_cover h hd))).trans h.small
  have he' : (obj U Y e).y ≠ (obj U Y d).y := hne
  have hl' : pop ((obj U Y e).y ||| (obj U Y d).y) ≤ 6 := hl
  simp only [incompatible,he',beq_eq_false_iff_ne.mpr he',not_lt.mpr hl',decide_false,
    O3.Hi.enters_obj h ha hb he hd,Bool.not_true,Bool.or_false,Bool.false_eq_true] at hc

lemma two_fours (h : O3.Model U Y S) (done : Cover) (hz : 3 ≤ (Z Y).card)
    (i j : ℕ) (hi : i ∈ few Y 4) (hj : j ∈ few Y 4) (hne : Y i ≠ Y j) : False := by
  obtain ⟨a,b,ha,hb,ha0,hb0,hab,hbase⟩ := O3.Hi.anchors h hz
  have hal := mem_range.mp (mem_filter.mp ha).1
  have hbl := mem_range.mp (mem_filter.mp hb).1
  obtain ⟨e,he,ee,pe,fe⟩ := O3.Hi.preferred h ha hb ha0 hb0 hab hi
  obtain ⟨f,hf,ef,pf,ff⟩ := O3.Hi.preferred h ha hb ha0 hb0 hab hj
  have me := eligible h done hal hbl hbase he pe fe
  have mf := eligible h done hal hbl hbase hf pf ff
  have ht := List.all_eq_true.mp separate_ok _ hbase
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht _ me) _ mf
  exact conflict h hal hbl (O3.Hi.few_elem h he).1 (O3.Hi.few_elem h hf).1
    (by rw [ee,ef];exact hne) hh

lemma adjust (h : O3.Model U Y S) {e d : ℕ} (he : e ∈ few Y 2) (hd : d ∈ few Y 5)
    (hm : Y e = mask [27,116]) (hne : Y d ≠ Y e) :
    ∃ i ∈ few Y 5, Y i ≠ Y e ∧ (count (Y i) = 5 → 27 ∈ support (Y i)) := by
  by_cases hs : count (Y d) = 5 → 27 ∈ support (Y d)
  · exact ⟨d,hd,hne,hs⟩
  push Not at hs
  have he' : support (Y e) = {27,116} := by
    rw [hm]
    ext x
    simp [support,I,mask_bit]
    omega
  have he2 : (support (Y e)).card = 2 := by rw [he']; decide
  have he1 := (O3.Hi.few_elem h he).1
  obtain ⟨hd1,_,hn,_⟩ := O3.Hi.few_elem h hd
  have hmeet : ¬Disjoint (support (Y d)) (support (Y e)) := by
    intro hdis
    have hh := (card_le_card (union_subset (h.sub d hd1) (h.sub e he1))).trans h.small
    rw [card_union_of_disjoint hdis,he2,← count,hs.1] at hh
    contradiction
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp hmeet
  have hcnt := count_xor (Y d) (Y e)
  have hpos : 0 < (support (Y d) ∩ support (Y e)).card :=
    card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,hp'⟩⟩
  rw [hs.1,show count (Y e) = 2 from he2] at hcnt
  refine ⟨d ^^^ e,mem_filter.mpr ⟨mem_range.mpr (lim hd1 he1),?_⟩,?_,?_⟩
  · rw [h.yxor _ hd1 _ he1]
    exact ⟨fun h => hne (Nat.xor_eq_zero_iff.mp h),by omega⟩
  · rw [h.yxor _ hd1 _ he1]
    intro hh
    have hh' := congrArg (fun z => z ^^^ Y e) hh
    exact hn (by simpa using hh')
  · intro _
    rw [h.yxor _ hd1 _ he1,O3.Hi.xor_diff]
    simp [Finset.mem_symmDiff,he',hs.2]

lemma no_rank_two (h : O3.Model U Y S) (done : Cover) (hz : 3 ≤ (Z Y).card)
    (hz' : (Z Y).card ≤ 4) : False := by
  by_cases hs : (few Y 2).Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨a,b,ha,hb,ha0,hb0,hab,hbase⟩ := O3.Hi.anchors h hz
    have hal := mem_range.mp (mem_filter.mp ha).1
    have hbl := mem_range.mp (mem_filter.mp hb).1
    obtain ⟨e,he,_,pe,fe⟩ := O3.Hi.preferred h ha hb ha0 hb0 hab hi
    obtain ⟨he1,he0,_,_⟩ := O3.Hi.few_elem h he
    have hpr : proper (obj U Y a,obj U Y b) (obj U Y e) = true :=
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr he0,pe⟩,fe⟩
    have ht := List.all_eq_true.mp extra_ok _ hbase
    have hx := List.all_eq_true.mp ht _ (O3.Hi.ss_mem h he)
    rw [hpr] at hx
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hx
    obtain ⟨d,hd,hne⟩ := O3.Hi.out_of h (few Y 5) (filter_subset _ _) (many_fives h hz') (Y e)
    obtain ⟨t,ht,hnte,h27⟩ := adjust h he hd hx.1 hne
    obtain ⟨r,hr,er,pr,fr⟩ := O3.Hi.preferred h ha hb ha0 hb0 hab ht
    obtain ⟨hr1,hr0,hrn,hrc⟩ := O3.Hi.few_elem h hr
    by_cases h5 : count (Y r) = 5
    · have h27r : 27 ∈ support (Y r) := by rw [er];exact h27 (by rwa [←er])
      let l := ((support (Y r)).erase 27).sort (· ≤ ·)
      have hpw : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
      have hlen : l.length = 4 := by
        unfold count at h5
        simp [l,card_erase_of_mem h27r,h5]
      have hnd : (27 :: l).Nodup := List.nodup_cons.mpr
        ⟨by simp [l],hpw.imp (fun h => ne_of_lt h)⟩
      have heq : (27 :: l).toFinset = support (Y r) := by simp [l,insert_erase h27r]
      have hm := scope h done hal hbl hbase hr1 hr0 pr (v:=true) hpw hnd heq hlen
      have hpr' : proper (obj U Y a,obj U Y b) (obj U Y r) = true :=
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hr0,pr⟩,fr⟩
      have hh := List.all_eq_true.mp hx.2 _ (List.mem_filter.mpr ⟨hm,hpr'⟩)
      exact conflict h hal hbl he1 hr1 (by rw [er];exact hnte.symm) hh
    · exact two_fours h done hz r e
        (mem_filter.mpr ⟨mem_range.mpr hr1,hrn,by omega⟩)
        (few_mono Y (by decide : 2 ≤ 4) he) (by rw [er];exact hnte)
  · have hmany := many_fours h hs hz'
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hmany)
    obtain ⟨j,hj,hne⟩ := O3.Hi.out_of h (few Y 4) (filter_subset _ _) hmany (Y i)
    exact two_fours h done hz i j hi hj hne.symm

end RH.Hi


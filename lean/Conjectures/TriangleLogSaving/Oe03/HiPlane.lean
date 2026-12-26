import Conjectures.TriangleLogSaving.Oe02.HiPlane
import Conjectures.TriangleLogSaving.Oe03.HiPlaneCheck
import Conjectures.TriangleLogSaving.Oe03.HiProjectProof
import Conjectures.TriangleLogSaving.Oe03.HiQuadProof

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}



lemma suitable (m : Moves U M) {a b e : ℕ}
    (ha : a < 16) (hb : b < 16) (he : e < 16) (he0 : e ≠ 0)
    (hp : pref (obj U Y a) (obj U Y b) e = true)
    (hf : fits (obj U Y a) (obj U Y b) (obj U Y e) = true) :
    proper (obj U Y a,obj U Y b) (obj U Y e) = true := by
  simp only [proper,usable,Bool.and_eq_true]
  exact ⟨⟨⟨⟨bne_iff_ne.mpr he0,close_obj m ha hb⟩,hp⟩,hf⟩,near_obj m he⟩

lemma no_short (h : Model U Y S) (m : Moves U M) (hz : 3 ≤ (Z Y).card) :
    ¬(few Y 2).Nonempty := by
  rintro ⟨i,hi⟩
  obtain ⟨a,b,ha,hb,ha0,hb0,hab,hbase⟩ := anchors h hz
  obtain ⟨e,he,_,hp,hf⟩ := preferred h ha hb ha0 hb0 hab hi
  have ht := List.all_eq_true.mp absent_ok _ hbase
  have hh := List.all_eq_true.mp ht _ (ss_mem h he)
  rw [suitable m (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
    (few_elem h he).1 (few_elem h he).2.1 hp hf] at hh
  contradiction

lemma many_fours (h : Model U Y S) (m : Moves U M) (hz : 3 ≤ (Z Y).card)
    (hz' : (Z Y).card ≤ 4) : (Z Y).card < (few Y 4).card := by
  have hs := no_short h m hz
  have hc : (∑ _i ∈ L,(5:ℕ)) ≤ (∑ i ∈ L,count (Y i)) + 5*(Z Y).card + 2*(few Y 4).card := by
    simp only [Z,few,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hp : Y i ≠ 0 → 2 < count (Y i) :=
      fun hn => lt_of_not_ge (fun hh => hs ⟨i,mem_filter.mpr ⟨hi,hn,hh⟩⟩)
    split_ifs <;> omega
  have hl : (∑ _i ∈ L,(5:ℕ)) = 80 := by simp [L]
  have ht := total_le h
  omega

lemma eligible (h : Model U Y S) (m : Moves U M) {a b e : ℕ}
    (ha : a < 16) (hb : b < 16)
    (hbase : (obj U Y a,obj U Y b) ∈ bases)
    (he : e ∈ few Y 4) (hp : pref (obj U Y a) (obj U Y b) e = true)
    (hf : fits (obj U Y a) (obj U Y b) (obj U Y e) = true) :
    obj U Y e ∈ pool4 (obj U Y a,obj U Y b) := by
  obtain ⟨he1,he0,hn,hc⟩ := few_elem h he
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ?_,suitable m ha hb he1 he0 hp hf⟩
  by_cases h4 : count (Y e) = 4
  · let l := (support (Y e)).sort (· ≤ ·)
    have hpw : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    have hnd : l.Nodup := hpw.imp (fun h => ne_of_lt h)
    have hlen : l.length = 4 := by simpa [l,count] using h4
    have hset : l.toFinset = support (Y e) := by simp [l]
    have hr (i : ℕ) (hi : i ∈ l) : i < 175 := by
      have hl := List.mem_toFinset.mpr hi
      rw [hset] at hl
      exact mem_range.mp (h.ssub (h.sub _ he1 hl))
    obtain ⟨⟨q,hq,hz⟩,hk⟩ := h.lift e he1 l hnd hset
    have hact : active (fold g l) = true := by
      apply active_label h m ha hb he1 he0 hq _ hbase hp
      rw [g_fold l hr,c_spec _ (mem_range.mpr hq),hz]
    exact ⟨l,List.mem_append_right _ (mem_fours hpw hr hlen hk hact),cell_mem h he1 he0 hnd hset⟩
  · have h3 : e ∈ few Y 3 := mem_filter.mpr ⟨mem_range.mpr he1,hn,by omega⟩
    obtain ⟨l,hl,hm,_⟩ := triple_mem h h3
    exact ⟨l,List.mem_append_left _ (in_patterns hbase hp hf hl hm),hm⟩

lemma no_rank_two (h : Model U Y S) (m : Moves U M) (hz : 3 ≤ (Z Y).card)
    (hz' : (Z Y).card ≤ 4) : False := by
  have hmany := many_fours h m hz hz'
  obtain ⟨a,b,ha,hb,ha0,hb0,hab,hbase⟩ := anchors h hz
  have hal := mem_range.mp (mem_filter.mp ha).1
  have hbl := mem_range.mp (mem_filter.mp hb).1
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hmany)
  obtain ⟨j,hj,hne⟩ := out_of h (few Y 4) (filter_subset _ _) hmany (Y i)
  obtain ⟨e,he,ee,pe,fe⟩ := preferred h ha hb ha0 hb0 hab hi
  obtain ⟨f,hf,ef,pf,ff⟩ := preferred h ha hb ha0 hb0 hab hj
  have me := eligible h m hal hbl hbase he pe fe
  have mf := eligible h m hal hbl hbase hf pf ff
  have ht := List.all_eq_true.mp separate_ok _ hbase
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ht _ me) _ mf
  rw [joined_obj h m (few_elem h he).1 (few_elem h hf).1] at hh
  simp [obj,ee,ef,hne.symm] at hh

end O3.Hi

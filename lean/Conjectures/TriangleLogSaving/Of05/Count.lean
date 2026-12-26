import Conjectures.TriangleLogSaving.Of05.Failures
import Conjectures.TriangleLogSaving.Of05.Sieve

namespace OF05
open Finset OA07Frame OF02Frame
open scoped Classical
noncomputable section

lemma protected_pair {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (ht : allPass a b = true) : bad {a,b} = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨he,w,v,hw,hv,hn,hs,hc⟩ := mem_bad.mp he
  obtain ⟨p,hp,_,hs',hf⟩ := match_pattern he hw hv hn hs
  exact rules_out hp ha hb hab (List.all_eq_true.mp ht _ hp) hw hv hn hs' hf hc

lemma specific : bad {134,135} = ∅ ∧ bad {134,150} = {118} := by
  have ha : 134 ∈ D := mem_range.mpr (by decide)
  have hb : 150 ∈ D := mem_range.mpr (by decide)
  refine ⟨protected_pair ha (mem_range.mpr (by decide)) (by decide) test135, ?_⟩
  ext e
  rw [mem_singleton]
  constructor
  · intro he
    obtain ⟨he,w,v,hw,hv,hn,hs,hc⟩ := mem_bad.mp he
    obtain ⟨p,hp,hr,hs',hf⟩ := match_pattern he hw hv hn hs
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test150 p hp) with h | h
    · have : p.er = 118 := beq_iff_eq.mp h
      omega
    exact (rules_out hp ha hb (by decide) h hw hv hn hs' hf hc).elim
  · rintro rfl
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp miss150
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact zero_bad hp ha hb (by decide) h.2 (mem_range.mpr (by decide)) (Or.inl h.1)

lemma eligible_iff {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) :
    eligible a b = true ↔ a < b ∧ ({a,b} : Finset ℕ) ∈ cutsS := by
  change (decide (a < b) && (maskA.testBit a == maskA.testBit b) &&
    (maskB.testBit a == maskB.testBit b) && !oldPair a b) = true ↔ _
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun h => ?_
  have hab := ne_of_lt h
  have hpow : ({a,b} : Finset ℕ) ∈ D.powersetCard 2 :=
    mem_powersetCard.mpr ⟨pair_sub ha hb, card_pair hab⟩
  rw [cutsS, mem_filter, and_iff_right hpow, encS, enc_pair_iff ha hb hab,
    oldS, ← oldPair_iff ha, Bool.not_eq_true, and_assoc]

lemma win_iff {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) (hlt : a < b) :
    (a,b) ∈ winners ↔ ({a,b} : Finset ℕ) ∈ cutsS ∧ bad {a,b} = ∅ := by
  rw [winners_mem]
  constructor
  · rintro ⟨_,_,hel,hpass⟩
    exact ⟨((eligible_iff ha hb).mp hel).2,protected_pair ha hb hlt.ne hpass⟩
  · rintro ⟨hc,he⟩
    have hel := (eligible_iff ha hb).mpr ⟨hlt,hc⟩
    refine ⟨ha,hb,hel,(either_pass_or_fail ha hb hel).resolve_left fun h => ?_⟩
    exact (failure ha hb hlt.ne h).ne_empty he

def pairSet (p : ℕ × ℕ) : Finset ℕ := {p.1,p.2}

lemma ordered {a b : ℕ} (h : (a,b) ∈ winners.toFinset) : a ∈ D ∧ b ∈ D ∧ a < b := by
  obtain ⟨ha,hb,hel,_⟩ := (winners_mem a b).mp (List.mem_toFinset.mp h)
  exact ⟨ha,hb,((eligible_iff ha hb).mp hel).1⟩

lemma count : (cutsS.filter fun C => bad C = ∅).card = 399 := by
  have him : winners.toFinset.image pairSet = cutsS.filter fun C => bad C = ∅ := by
    ext C
    rw [mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      obtain ⟨ha,hb,hlt⟩ := ordered h
      exact (win_iff ha hb hlt).mp (List.mem_toFinset.mp h)
    · rintro ⟨hc,he⟩
      obtain ⟨hD,hsize⟩ := mem_powersetCard.mp (mem_filter.mp hc).1
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hsize
      have ha : a ∈ D := hD (by simp)
      have hb : b ∈ D := hD (by simp)
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a,b), List.mem_toFinset.mpr ((win_iff ha hb h).mpr ⟨hc,he⟩),rfl⟩
      · rw [pair_comm] at hc he
        exact ⟨(b,a), List.mem_toFinset.mpr ((win_iff hb ha h).mpr ⟨hc,he⟩),pair_comm b a⟩
  have hi : Set.InjOn pairSet (winners.toFinset : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
    have h := (ordered hab).2.2
    have h' := (ordered hcd).2.2
    change ({a,b} : Finset ℕ) = {c,d} at heq
    have ha : a ∈ ({c,d} : Finset ℕ) := by rw [← heq]; simp
    have hb : b ∈ ({c,d} : Finset ℕ) := by rw [← heq]; simp
    simp only [mem_insert,mem_singleton] at ha hb
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [← him, card_image_of_injOn hi, List.toFinset_card_of_nodup win_nodup, count_ok]
end
end OF05

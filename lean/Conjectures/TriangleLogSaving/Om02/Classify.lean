import Mathlib
import Conjectures.TriangleLogSaving.Om02.Geo
import Conjectures.TriangleLogSaving.Om02.Witness

namespace OMZero
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def tag (H : Finset (Finset ℕ)) (E Z : Finset ℕ) :=
  (E = R 118 ∧ ∃ C ∈ arms, H ∩ arms = {C} ∧ Z = R 105 \ C) ∨
  (E = R 177 ∧ Z = {49})

def result (H : Finset (Finset ℕ)) (E : Finset ℕ) (w v : ℕ → ℝ) :=
  ∃ Z, tag H E Z ∧ (∀ x ∈ Z, w x = 0 ∧ v x = 0) ∧
    ∃ a b, col H E a b ∧ positiveOff Z a b

lemma unique {H E Z T} (h : tag H E Z) (k : tag H E T) : Z = T := by
  have diff : R 118 ≠ R 177 := fun he =>
    (show (118 : ℕ) ≠ 177 by decide)
      (OA07Frame.distinct (by change 118 ∈ I; decide) (by change 177 ∈ I; decide) he)
  rcases h with ⟨h,a,_,ha,rfl⟩|⟨h,rfl⟩ <;>
    rcases k with ⟨k,b,_,hb,rfl⟩|⟨k,rfl⟩
  · rw [singleton_inj.mp (ha.symm.trans hb)]
  · exact (diff (h.symm.trans k)).elim
  · exact (diff (k.symm.trans h)).elim
  · rfl

set_option maxRecDepth 8192 in
lemma baseZero : zeros (88,92) = {49} := by decide +kernel

lemma fromRows {c d : Edge} {w v : ℕ → ℝ} {e : ℕ}
    (hw : goodS w) (hv : goodS v) (hn : ¬ eqDS w v) (hs : RowsAgree e w v)
    (ec : equalSq w v (pairSet c)) (ed : equalSq w v (pairSet d)) :
    col {pairSet c,pairSet d} (R e) w v := by
  refine ⟨hw,hv,hn,?_⟩
  intro C hC
  obtain ⟨hne,hm⟩ := mem_erase.mp hC
  rcases mem_union.mp hm with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [equalSq,linS,linS,readout,readout]
    exact hs i (mem_erase.mpr ⟨fun eq => hne (congrArg R eq),hi⟩)
  · simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ec
    · exact ed

lemma dataFor {p : Pattern} {c : Edge} (hp : p ∈ patterns) (he : p.er ≠ 179)
    (hc : c ∈ candidates true) (h : weak p c = true) : checkEdge p c = true := by
  have a := List.all_eq_true.mp audit p hp
  have b := (Bool.or_eq_true_iff.mp a).resolve_left fun e => he (beq_iff_eq.mp e)
  simpa [h] using List.all_eq_true.mp b c hc

lemma someMass {p : Pattern} {c d : Edge} (h : checkEdge p c = true)
    (hd : d ∈ candidates true) (hu : usable p c d = true) :
    ∃ z, strong p c z = true ∧ (flat p d = true ∨ tied z c d = true) := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  have allz := List.all_eq_true.mp (Bool.and_eq_true_iff.mp left).2
  have e := List.all_eq_true.mp right d hd
  simp only [hu,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true] at e
  rcases e with hflat|⟨z,hz,ht⟩
  · have hex : ∃ z, z ∈ masses c := by unfold masses; split_ifs <;> simp
    obtain ⟨z,hz⟩ := hex
    exact ⟨z,allz z hz,Or.inl hflat⟩
  · exact ⟨z,allz z hz,Or.inr ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma oriented {p : Pattern} {c d : Edge} {w v : ℕ → ℝ} (s : Seen p w v)
    (he : p.er ≠ 179) (hc : c ∈ candidates true) (hd : d ∈ candidates true)
    (hne : pairSet c ≠ pairSet d) (hl : ¬ works false {pairSet c,pairSet d})
    (ec : equalSq w v (pairSet c)) (ed : equalSq w v (pairSet d)) (h : weak p c = true) :
    result {pairSet c,pairSet d} (R p.er) w v := by
  have check := dataFor s.hp he hc h
  have sep := separate hne hl
  have hi : src c ∈ I := by unfold src; split <;> decide
  have hh := check
  simp only [checkEdge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
    Bool.not_eq_true',bit hi] at hh
  obtain ⟨⟨⟨⟨⟨⟨kind,hflip⟩,h1⟩,h2⟩,nf⟩,_⟩,_⟩ := hh
  have hnf : flat p c ≠ true := by simp [nf]
  have us : usable p c d = true := by
    have t : flat p d = true ∨ apart c d = false := by
      by_cases ha : apart c d = true
      · exact Or.inl ((s.link (basic hc) (basic hd) ec ed ha).resolve_left hnf)
      · exact Or.inr (Bool.eq_false_iff.mpr ha)
    have hne' : c ≠ d := fun e => hne (congrArg pairSet e)
    simp only [usable,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne]
    exact ⟨⟨⟨s.misses (basic hd) ed,t⟩,sep⟩,hne'⟩
  refine ⟨zeros c,?_,?_,?_⟩
  · rcases kind with ⟨er,rfl⟩|⟨er,arm⟩
    · exact Or.inr ⟨congrArg R er,baseZero⟩
    · have a := (asArm (basic hc)).mp arm
      have b : pairSet d ∉ arms := fun h' => by
        rw [arm,(asArm (basic hd)).mpr h'] at sep
        exact Bool.false_ne_true sep.symm
      have hn : c ≠ (88,92) := by
        intro eq; subst c; revert arm; decide
      refine Or.inl ⟨congrArg R er,pairSet c,a,?_,?_⟩
      · ext x
        simp only [mem_inter,mem_insert,mem_singleton]
        grind
      · simp [zeros,src,hn]
  · have scene := OF01Proof.make_scene s.hw.1 s.hv.1 s.hw.2 s.hs
    have hs := scene.bal (src c) (by rw [active_eq s.hf,List.mem_toFinset]; exact hflip)
    have ht := s.balance (basic hc) ec hnf
    have sub : pairSet c ⊆ R (src c) := insert_subset h1 (singleton_subset_iff.mpr h2)
    intro x hx
    obtain ⟨hxR,hxC⟩ := mem_sdiff.mp hx
    have hxD := inside _ hxR
    have hz : ¬ 0 < w x + v x := by
      intro hpos
      exact hxC (OF01Proof.vanish scene sub (inside _)
        (by unfold OF01Proof.Half at hs ht; linarith only [hs,ht]) (mem_filter.mpr ⟨hxD,hpos⟩) hxR)
    constructor <;> linarith only [hz,s.hw.1 x hxD,s.hv.1 x hxD]
  · obtain ⟨z,hz,hfit⟩ := someMass check hd us
    obtain ⟨a,b,ha,hb,hn,hs,hpos,hc',hd'⟩ := realize s.hp (basic hc) hz
    exact ⟨a,b,fromRows ha hb hn hs hc' (hd' d (basic hd) hfit),hpos⟩

end
end OMZero

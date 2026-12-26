import Mathlib
import Conjectures.TriangleLogSaving.Om02.Cert

namespace OMZero
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

lemma asArm {c : Edge} (hc : Basic c) : isArm c = true ↔ pairSet c ∈ arms := by
  have eqp (d : Edge) (hd : Basic d) : pairSet c = pairSet d ↔ c = d :=
    ⟨edge_inj hc hd, fun h => congrArg pairSet h⟩
  change _ ↔ pairSet c ∈ ({pairSet (139,141),pairSet (141,142),pairSet (141,151)} : Finset (Finset ℕ))
  simp only [isArm,Bool.or_eq_true,beq_iff_eq,mem_insert,mem_singleton,
    eqp (139,141) (by unfold Basic D; decide), eqp (141,142) (by unfold Basic D; decide),
    eqp (141,151) (by unfold Basic D; decide),or_assoc]

lemma separate {c d : Edge} (hne : pairSet c ≠ pairSet d)
    (hl : ¬ works false {pairSet c,pairSet d}) : (isArm c && isArm d) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have br {u : Edge} (hu : isArm u = true) : u ∈ branches := by
    simpa [branches,isArm,or_assoc] using hu
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have sel := List.all_eq_true.mp branchAudit
  obtain ⟨ac,bc⟩ := Bool.and_eq_true_iff.mp (sel c (br h1))
  have ad := (Bool.and_eq_true_iff.mp (sel d (br h2))).1
  have testOK := Bool.or_eq_true_iff.mp (List.all_eq_true.mp bc d (br h2))
  apply hl
  exact sufficient (List.contains_iff_mem.mp ac) (List.contains_iff_mem.mp ad) hne
    (testOK.resolve_left fun h => hne (congrArg pairSet (beq_iff_eq.mp h)))

structure Seen (p : Pattern) (w v : ℕ → ℝ) : Prop where
  hp : p ∈ patterns
  hw : goodS w
  hv : goodS v
  hn : ¬ eqDS w v
  hs : RowsAgree p.er w v
  hf : Flipped p.er w v = p.flips.toFinset

variable {p : Pattern} {w v : ℕ → ℝ} {c d : Edge}

lemma Seen.misses (s : Seen p w v) (hc : Basic c) (he : equalSq w v (pairSet c)) :
    miss false p c = true := by
  by_cases h : flat p c = true
  · simp [miss,h]
  have b : blocks p c.1 c.2 ≠ true := by
    intro hb
    apply rules_out s.hp hc.1 hc.2.1 hc.2.2.ne _ s.hw s.hv s.hn s.hs s.hf he
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr fun e => h (beq_iff_eq.mpr e),hb⟩
  simp [miss,b]

lemma Seen.balance (s : Seen p w v) (hc : Basic c) (he : equalSq w v (pairSet c))
    (hnf : flat p c ≠ true) : OF01Proof.Half (w+v) (pairSet c) := by
  obtain ⟨r,hr,hdir⟩ := scaled s.hp s.hn s.hf
  have hne : linS (pairSet c) w ≠ linS (pairSet c) v := by
    apply sub_ne_zero.mp
    rw [pairSet,pair_delta (verified_mem s.hp) hc.1 hc.2.1 hc.2.2.ne hdir]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr)
      (Int.cast_ne_zero.mpr fun hz => hnf (beq_iff_eq.mpr hz))
  have h := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left hne
  have sub : pairSet c ⊆ D := pair_sub hc.1 hc.2.1
  rw [linS,linS,lin_eq_score_gen _ sub,lin_eq_score_gen _ sub] at h
  simp only [OF01Proof.Half,Pi.add_apply,sum_add_distrib]
  linarith only [h]

lemma Seen.link (s : Seen p w v) (hc : Basic c) (hd : Basic d)
    (ec : equalSq w v (pairSet c)) (ed : equalSq w v (pairSet d))
    (hs : apart c d = true) : flat p c = true ∨ flat p d = true := by
  by_contra! hn
  have scene := OF01Proof.make_scene s.hw.1 s.hv.1 s.hw.2 s.hs
  have cover := OF01Proof.full scene (pair_sub hc.1 hc.2.1) (pair_sub hd.1 hd.2.1)
    (s.balance hc ec hn.1) (s.balance hd ed hn.2) (sep_iff.mp hs)
  obtain ⟨r,hr,hdir⟩ := scaled s.hp s.hn s.hf
  have size := of_decide_eq_true (List.all_eq_true.mp enough _ s.hp)
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)] at size
  have sub : ((List.range 171).filter fun x => p.d x != 0).toFinset ⊆ pairSet c ∪ pairSet d := by
    intro x hx
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,bne_iff_ne] at hx
    have hxD : x ∈ D := mem_range.mpr hx.1
    exact cover (scene.incl (mem_filter.mpr ⟨hxD, by
      rw [hdir _ hxD]
      exact mul_ne_zero hr (Int.cast_ne_zero.mpr hx.2)⟩))
  have h := size.trans ((card_le_card sub).trans (card_union_le _ _))
  rw [pairSet,pairSet,card_pair hc.2.2.ne,card_pair hd.2.2.ne] at h
  omega

lemma Seen.oneWeak (s : Seen p w v) (hc : c ∈ candidates true) (hd : d ∈ candidates true)
    (hne : pairSet c ≠ pairSet d) (hw : works true {pairSet c,pairSet d})
    (ec : equalSq w v (pairSet c)) (ed : equalSq w v (pairSet d)) :
    weak p c = true ∨ weak p d = true := by
  by_contra! h
  have risked {u : Edge} (hu : weak p u ≠ true) (hm : miss false p u = true) :
      risk true false p u = true := by
    simpa [weak,hm] using hu
  have rc := risked h.1 (s.misses (basic hc) ec)
  have rd := risked h.2 (s.misses (basic hd) ed)
  have mc : miss true p c = true := (Bool.and_eq_true_iff.mp rc).1
  have md : miss true p d = true := (Bool.and_eq_true_iff.mp rd).1
  by_cases ha : apart c d = true
  · rcases s.link (basic hc) (basic hd) ec ed ha with fc|fd
    · exact must_pass hc hd hne hw p s.hp (by simpa [risk,ha] using fc) md
    · have ha' := sep_iff.mpr (sep_iff.mp ha).symm
      exact must_pass hd hc hne.symm (by rwa [pair_comm]) p s.hp
        (by simpa [risk,ha'] using fd) mc
  · exact must_pass hc hd hne hw p s.hp (by rwa [Bool.eq_false_iff.mpr ha]) md

end
end OMZero

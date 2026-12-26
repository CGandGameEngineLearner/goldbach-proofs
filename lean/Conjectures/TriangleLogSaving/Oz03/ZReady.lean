import Conjectures.TriangleLogSaving.Oz03.ZBase

/- Reuse of the erasure proof by bfvx, goldbach-proofs
   98656dae187e2d16de2b341f10edbd4aa48af92e (Apache-2.0).
   Its required lemmas are bundled under separate names so this
   proof checks independently of the new registry entries. -/

/- Adapted from wcwishson's Ow03/Count.lean and Ow03/Finish.lean at
   goldbach-proofs ea354c2b5c8d923aef9c336037aead2ca7a4f9f4, Apache-2.0.
   We retain the mixed triples with three recovering pairs and compare
   them to the three explicit pools of the OZ04 construction. -/
namespace OZ03Ext
open Finset OV03 OW02 OW03
open scoped Classical

private def roster : List Trio :=
  (List.range 42).flatMap fun d =>
    (List.range d).flatMap fun c => (List.range c).map fun b => (b,c,d)

private def pick (t : Trio) : Rows := stock t.1 t.2.1 t.2.2
private lemma roster_mem {b c d : ℕ} : (b,c,d) ∈ roster ↔ b < c ∧ c < d ∧ d < 42 := by
  constructor
  · intro h
    obtain ⟨l,hl,t⟩ := List.mem_flatMap.mp h
    obtain ⟨k,hk,u⟩ := List.mem_flatMap.mp t
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp u
    cases eq
    exact ⟨List.mem_range.mp hj,List.mem_range.mp hk,List.mem_range.mp hl⟩
  · rintro ⟨bc,cd,hd⟩
    exact List.mem_flatMap.mpr ⟨d,List.mem_range.mpr hd,List.mem_flatMap.mpr
      ⟨c,List.mem_range.mpr cd,List.mem_map.mpr ⟨b,List.mem_range.mpr bc,rfl⟩⟩⟩

private lemma listed {b c d : ℕ} (hb : b < 42) (hc : c < 42) (hd : d < 42)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : stock b c d ∈ roster.map pick := by
  apply List.mem_map.mpr
  rcases lt_or_gt_of_ne bc with x|x
  · rcases lt_or_gt_of_ne cd with y|y
    · exact ⟨(b,c,d),roster_mem.mpr ⟨x,y,hd⟩,rfl⟩
    rcases lt_or_gt_of_ne bd with z|z
    · exact ⟨(b,d,c),roster_mem.mpr ⟨z,y,hc⟩,by simp only [pick,stock,pair_comm (w d) (w c)]⟩
    · refine ⟨(d,b,c),roster_mem.mpr ⟨z,x,hc⟩,?_⟩
      simp only [pick,stock,insert_comm (w d) (w b),pair_comm (w d) (w c)]
  · rcases lt_or_gt_of_ne bd with y|y
    · exact ⟨(c,b,d),roster_mem.mpr ⟨x,y,hd⟩,by simp only [pick,stock,insert_comm (w c) (w b)]⟩
    rcases lt_or_gt_of_ne cd with z|z
    · refine ⟨(c,d,b),roster_mem.mpr ⟨z,y,hb⟩,?_⟩
      simp only [pick,stock,pair_comm (w d) (w b),insert_comm (w c) (w b)]
    · refine ⟨(d,c,b),roster_mem.mpr ⟨z,x,hb⟩,?_⟩
      simp only [pick,stock,pair_comm (w c) (w b),insert_comm (w d) (w b),pair_comm (w d) (w c)]

private lemma span : OU02.fixes.powersetCard 3 ⊆ (roster.map pick).toFinset := by
  intro H h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  obtain ⟨B,C,D,bc,bd,cd,rfl⟩ := card_eq_three.mp sz
  rw [fix_eq] at sub
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (sub (mem_insert_self B {C,D}))
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (sub (mem_insert_of_mem (mem_insert_self C {D})))
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self D))))
  exact List.mem_toFinset.mpr (listed (mem_range.mp hb) (mem_range.mp hc) (mem_range.mp hd)
    (fun h => bc (congrArg w h)) (fun h => bd (congrArg w h)) (fun h => cd (congrArg w h)))

private lemma pair_condition {b c : ℕ} (bc : b < c) (hc : c < 42) :
    OW02.unique {w b,w c} ↔ survives b c = true := by
  have mem : (b,c) ∈ OW02.indices := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (bc.trans hc),mem_range.mpr hc⟩,bc⟩
  exact OW02.recovery (b,c) mem

private lemma pair_rule {a b c : Finset ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∀ P ∈ ({a,b,c} : Rows).powersetCard 2, OW02.unique P) ↔
    OW02.unique {a,b} ∧ OW02.unique {a,c} ∧ OW02.unique {b,c} := by
  constructor
  · intro h
    refine ⟨h _ (mem_powersetCard.mpr ⟨?_, card_pair ab⟩),
      h _ (mem_powersetCard.mpr ⟨?_, card_pair ac⟩),
      h _ (mem_powersetCard.mpr ⟨?_, card_pair bc⟩)⟩ <;> simp
  · rintro ⟨h₁,h₂,h₃⟩ P hp
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hp
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton] at sub
    rcases sub with ⟨rfl|rfl|rfl,rfl|rfl|rfl⟩
    · exact (ne rfl).elim
    · exact h₁
    · exact h₂
    · rw [pair_comm]; exact h₁
    · exact (ne rfl).elim
    · exact h₃
    · rw [pair_comm]; exact h₂
    · rw [pair_comm]; exact h₃
    · exact (ne rfl).elim

private def passes (t : Trio) : Bool :=
  let b := t.1
  let c := t.2.1
  let d := t.2.2
  (quadBit b c || quadBit b d || quadBit c d) &&
    survives b c && survives b d && survives c d

set_option maxRecDepth 8192 in
private lemma test_iff {b c d : ℕ} (bc : b < c) (cd : c < d) (hd : d < 42) :
    stock b c d ∈ ready3 ↔ passes (b,c,d) = true := by
  have hb := mem_range.mpr (bc.trans (cd.trans hd))
  have hc := mem_range.mpr (cd.trans hd)
  have he := mem_range.mpr hd
  have nbc : w b ≠ w c := fun h => bc.ne (win_inj hb hc h)
  have nbd : w b ≠ w d := fun h => (bc.trans cd).ne (win_inj hb he h)
  have ncd : w c ≠ w d := fun h => cd.ne (win_inj hc he h)
  have mem : stock b c d ∈ OU02.fixes.powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨?_,card_triple_eq_three_iff.mpr ⟨nbc,nbd,ncd⟩⟩
    exact insert_subset_iff.mpr ⟨fix_mem hb,insert_subset_iff.mpr
      ⟨fix_mem hc,singleton_subset_iff.mpr (fix_mem he)⟩⟩
  rw [ready3,mem_filter,mixed,mem_filter,and_iff_right mem,stock,
    safe_three bc cd hd,pair_rule nbc nbd ncd,
    pair_condition bc (cd.trans hd),pair_condition (bc.trans cd) hd,pair_condition cd hd]
  have logical : ∀ i j k x y z : Bool,
      (¬ (i = false ∧ j = false ∧ k = false)) ∧ x = true ∧ y = true ∧ z = true ↔
        ((i || j || k) && x && y && z) = true := by decide
  exact logical _ _ _ _ _ _

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem enumerated : ((roster.filter passes).map pick).toFinset = combos := by
  decide +kernel

theorem ready_eq : ready3 = combos := by
  rw [← enumerated]
  ext H
  constructor
  · intro h
    have h0 := List.mem_toFinset.mp (span (mem_filter.mp (mem_filter.mp h).1).1)
    obtain ⟨⟨b,c,d⟩,ht,rfl⟩ := List.mem_map.mp h0
    obtain ⟨bc,cd,hd⟩ := roster_mem.mp ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(b,c,d),
      List.mem_filter.mpr ⟨ht,(test_iff bc cd hd).mp h⟩,rfl⟩)
  · intro h
    obtain ⟨⟨b,c,d⟩,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨hm,hp⟩ := List.mem_filter.mp ht
    obtain ⟨bc,cd,hd⟩ := roster_mem.mp hm
    exact (test_iff bc cd hd).mpr hp

end OZ03Ext

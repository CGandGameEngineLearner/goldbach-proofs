import Conjectures.TriangleLogSaving.Ow03.Goal

namespace OW03
open Finset OV03 OW02
open scoped Classical

private def roster : List Trio :=
  (List.range 42).flatMap fun d =>
    (List.range d).flatMap fun c => (List.range c).map fun b => (b,c,d)

private def pick (t : Trio) : Rows := stock t.1 t.2.1 t.2.2
private def passed (t : Trio) : Bool := good t.1 t.2.1 t.2.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem total : roster.length = 11480 ∧ roster.countP passed = 9248 := by
  decide +kernel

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

private lemma nodup_from_size (l : List Rows) (eq : l.toFinset.card = l.length) : l.Nodup :=
  (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset Rows))).mp eq

/- Coverage and the exact length force uniqueness of all representatives. -/
private lemma counted : OU02.fixes.powersetCard 3 = (roster.map pick).toFinset ∧
    (roster.map pick).Nodup := by
  have eq : (OU02.fixes.powersetCard 3).card = (roster.map pick).length := by
    rw [card_powersetCard,fix_eq,OU02.census.1,List.length_map,total.1]
    decide
  have cover := eq_of_subset_of_card_le span ((List.toFinset_card_le _).trans_eq eq.symm)
  rw [cover] at eq
  exact ⟨cover,nodup_from_size _ eq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1300000 in
theorem count (rule : ∀ b c d : ℕ, b < c → c < d → d < 42 →
    (OW02.safe (stock b c d) ∧ Robust (stock b c d) ↔ good b c d = true)) :
    (((OU02.fixes.powersetCard 3).filter OW02.safe).filter Robust).card = 9248 := by
  rw [counted.1,filter_filter,counted.2.card_eq_countP,List.countP_map]
  refine Eq.trans (List.countP_congr ?_) total.2
  rintro ⟨b,c,d⟩ h
  obtain ⟨bc,cd,hd⟩ := roster_mem.mp h
  rw [Function.comp_apply,decide_eq_true_eq]
  exact rule b c d bc cd hd

end OW03

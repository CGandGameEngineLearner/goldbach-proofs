import Conjectures.TriangleLogSaving.On01.Single
import Conjectures.TriangleLogSaving.On01.Light

namespace ON01
open OA07Frame OF02Frame OF05 OF04 Finset
open scoped Classical

abbrev Family := Finset (Finset ℕ)

def LocalFailure (H : Family) : Prop := ∃ e ∈ I, ∀ C ∈ H, e ∈ bad C

def SameFailure (H : Family) : Prop :=
  ∃ e ∈ I, ∃ G ∈ I.powerset, ∀ C ∈ H, Single e G C

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma candidates_of_solution {H : Family} (h : H ∈ solutions false) :
    ∃ x ∈ candidates false, ∃ y ∈ candidates false, x ≠ y ∧ H = {pairSet x,pairSet y} := by
  obtain ⟨size,hw⟩ := mem_filter.mp h
  obtain ⟨sub,h2⟩ := mem_powersetCard.mp size
  obtain ⟨C,E,ne,rfl⟩ := card_eq_two.mp h2
  have c := sub (mem_insert_self C {E})
  have d := sub (mem_insert_of_mem (mem_singleton_self E))
  obtain ⟨x,hx,rfl⟩ := from_cut (must_one c d ne hw)
  obtain ⟨y,hy,rfl⟩ := from_cut (must_one d c ne.symm ((congrArg (works false) (pair_comm (pairSet x) E)).mp hw))
  exact ⟨x,hx,y,hy,fun he => ne (congrArg pairSet he),rfl⟩

/- The pattern for no deletion never survives a singleton candidate. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
private lemma original : (patterns.all fun p =>
    decide (p.er < 179) || (candidates false).all fun x => !miss false p x) = true := by
  decide +kernel

private lemma erasure {p : Pattern} (hp : p ∈ patterns) {x : Edge}
    (hx : x ∈ candidates false) (hm : miss false p x = true) : p.er ∈ I := by
  have h := List.all_eq_true.mp original p hp
  apply mem_range.mpr
  rcases Bool.or_eq_true_iff.mp h with ht|ht
  · exact of_decide_eq_true ht
  · have e := List.all_eq_true.mp ht x hx
    simp [hm] at e

private lemma local_iff {x : Edge} (hx : x ∈ candidates false) {e : ℕ} (he : e ∈ I) :
    e ∈ bad (pairSet x) ↔ ∃ p ∈ patterns, p.er = e ∧ miss false p x = true := by
  constructor
  · intro h
    obtain ⟨_,w,v,hw,hv,hn,hr,hc⟩ := mem_bad.mp h
    have s : Single e (Flipped e w v) (pairSet x) :=
      ⟨w,v,hw,hv,hn,hr,hc,rfl,Or.inr (erased_diff hx hw hv hn hr hc)⟩
    obtain ⟨p,hp,hk,hm⟩ := (single_iff hx he _).mp s
    exact ⟨p,hp,congrArg Prod.fst hk,hm⟩
  · rintro ⟨p,hp,rfl,hm⟩
    obtain ⟨w,v,hw,hv,hn,hr,hc,_⟩ :=
      (single_iff hx he p.flips.toFinset).mpr ⟨p,hp,rfl,hm⟩
    exact mem_bad.mpr ⟨he,w,v,hw,hv,hn,hr,hc⟩

theorem local_common {H : Family} (h : H ∈ solutions false) :
    LocalFailure H ↔ Common false H := by
  constructor
  · obtain ⟨x,hx,y,hy,ne,rfl⟩ := candidates_of_solution h
    rintro ⟨e,he,hb⟩
    obtain ⟨p,hp,px,mx⟩ := (local_iff hx he).mp (hb _ (mem_insert_self ..))
    obtain ⟨q,hq,qy,my⟩ := (local_iff hy he).mp (hb _ (mem_insert_of_mem (mem_singleton_self _)))
    exact ⟨x,hx,y,hy,ne,rfl,p,hp,q,hq,px.trans qy.symm,mx,my⟩
  · rintro ⟨x,hx,y,hy,_,rfl,p,hp,q,hq,e,mx,my⟩
    have he := erasure hp hx mx
    change p.er = q.er at e
    refine ⟨p.er,he,?_⟩
    intro C hc
    rcases mem_insert.mp hc with rfl|hc
    · exact (local_iff hx he).mpr ⟨p,hp,rfl,mx⟩
    rw [mem_singleton.mp hc]
    exact (local_iff hy he).mpr ⟨q,hq,e.symm,my⟩

theorem same_common {H : Family} (h : H ∈ solutions false) :
    SameFailure H ↔ Common true H := by
  constructor
  · obtain ⟨x,hx,y,hy,ne,rfl⟩ := candidates_of_solution h
    rintro ⟨e,he,G,_,hs⟩
    obtain ⟨p,hp,px,mx⟩ := (single_iff hx he G).mp (hs _ (mem_insert_self ..))
    obtain ⟨q,hq,qy,my⟩ := (single_iff hy he G).mp
      (hs _ (mem_insert_of_mem (mem_singleton_self _)))
    exact ⟨x,hx,y,hy,ne,rfl,p,hp,q,hq,px.trans qy.symm,mx,my⟩
  · rintro ⟨x,hx,y,hy,_,rfl,p,hp,q,hq,e,mx,my⟩
    have he := erasure hp hx mx
    change key p = key q at e
    refine ⟨p.er,he,p.flips.toFinset,mem_powerset.mpr ?_,?_⟩
    · exact fun i hi => mem_range.mpr ((verified_mem hp).2.1 i (List.mem_toFinset.mp hi))
    intro C hc
    rcases mem_insert.mp hc with rfl|hc
    · exact (single_iff hx he _).mpr ⟨p,hp,rfl,mx⟩
    rw [mem_singleton.mp hc]
    exact (single_iff hy he _).mpr ⟨q,hq,e.symm,my⟩

end ON01

import Mathlib
import Conjectures.SampleCompression.RadiusThreePairs.Orientation
import Conjectures.SampleCompression.RadiusThreePairs.Requests

namespace PairBall

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] {H : Set (Finset X)} {D : Plan H}
  {x y z a b u v : X}

omit [DecidableEq X] in
lemma Behind.rev (h : Behind H z x y) : Behind H z y x :=
  fun R hR hZ => (h R hR hZ).symm

/-- Fixing a request, every disjoint request must be met by a row
witnessing the first. This row has at most one spare positive. -/
lemma Request.meet (e : Request D z x y) (hs : Thin H) (hv : Miss H) :
    ∃ w : X, ∀ u v, Request D z u v →
      u ≠ x → u ≠ y → v ≠ x → v ≠ y → u = w ∨ v = w := by
  obtain ⟨R,hR,hz,hx,hy⟩ := e.witness
  have extra : ∃ w : X, ∀ u ∈ R, u ≠ x → u ≠ y → u = w := by
    by_cases h : ∃ w ∈ R, w ≠ x ∧ w ≠ y
    · obtain ⟨w,hw,hxw,hyw⟩ := h
      refine ⟨w,fun u hu hux huy => ?_⟩
      rw [hs.full hR e.xy hxw.symm hyw.symm hx hy hw] at hu
      simpa [hux,huy] using hu
    · exact ⟨x,fun u hu ux uy => (h ⟨u,hu,ux,uy⟩).elim⟩
  obtain ⟨w, hw⟩ := extra
  refine ⟨w,fun u v f ux uy vx vy => ?_⟩
  rcases f.split hs hv with c | h
  · exact (c R hR hz).imp (fun i => hw u i ux uy) (fun i => hw v i vx vy)
  · rcases h.meets e.toEdge f.xz f.yz with t | t | t | t
    · contradiction
    · contradiction
    · contradiction
    · contradiction

/-- A request can never have two protected endpoints. -/
lemma Request.not_both (e : Request D z x y) (hs : Thin H)
    (hp : Protected D z x) : ¬ Protected D z y := by
  obtain ⟨a,ha,fa⟩ := hp
  rintro ⟨b,hb,fb⟩
  obtain ⟨R,hR,hz,hx,hy⟩ := e.witness
  have ay : a ≠ y := by rintro rfl; exact e.free fa
  have bx : b ≠ x := by rintro rfl; exact e.other fb
  have he := hs.full hR e.xy ha.xy ay.symm hx hy (fa R hR hz hx)
  have hbR := fb R hR hz hy
  rw [he] at hbR
  have ba : b = a := by simpa [bx, hb.xy.symm] using hbR
  subst b
  exact no_triangle e.toEdge ha hb (he ▸ hR)

private lemma unique_same (hs : Thin H) (e : Request D z x y)
    (hp : Protected D z x) (hi : Behind H z x y)
    (f : Request D z x v) (hf : Behind H z x v) : v = y := by
  obtain ⟨a,ha,fa⟩ := hp
  have ay : a ≠ y := by rintro rfl; exact e.free fa
  have av : a ≠ v := by rintro rfl; exact f.free fa
  obtain ⟨R,hR,haR,hz,hx⟩ := ha.rev.side hs
  have hy := (hi R hR hz).resolve_left hx
  have hvr := (hf R hR hz).resolve_left hx
  rw [hs.full hR ha.yz ay e.yz.symm haR hz hy] at hvr
  simpa [av.symm,f.yz] using hvr

private lemma unique_other (hs : Thin H) (e : Request D z x y)
    (hp : Protected D z x) (f : Request D z y v) (hf : Behind H z y v) : v = x := by
  by_contra vx
  obtain ⟨a,ha,fa⟩ := hp
  have ay : a ≠ y := by rintro rfl; exact e.free fa
  obtain ⟨R,hR,hz,hx,hy⟩ := e.witness
  have va := (((hf.meets ha f.xz f.yz).resolve_left e.xy.symm).resolve_left ay.symm).resolve_left vx
  subst v
  exact no_triangle e.toEdge ha f.toEdge
    (hs.full hR e.xy ha.xy ay.symm hx hy (fa R hR hz hx) ▸ hR)

/-- All constraints on endpoints refer to the same directed edge. -/
lemma pin_unique (hs : Thin H) (e : Request D z x y)
    (hp : Protected D z x) (hi : Behind H z x y) (f : Request D z u v)
    (hu : Protected D z u) (hf : Behind H z u v) : u = x ∧ v = y := by
  rcases hi.meets f.toEdge e.xz e.yz with h | h | h | h
  · subst u
    exact ⟨rfl, unique_same hs e hp hi f hf⟩
  · subst v
    exact (f.not_both hs hu hp).elim
  · subst u
    exact (e.not_both hs hp hu).elim
  · subst v
    exact ⟨unique_other hs e hp f.rev hf.rev, rfl⟩

/-- A fixed endpoint rule for every mixed message at z. -/
theorem make_repairs (D : Plan H) (hs : Thin H) (hv : Miss H) (z : X) :
    ∃ M : X → X → Prop, Repairs D z M := by
  have sym : ∀ x y, Request D z x y → Request D z y x := fun _ _ e => e.rev
  have irr : ∀ x, ¬ Request D z x x := fun _ e => e.xy rfl
  by_cases h : ∃ x y, Request D z x y ∧ Protected D z x ∧ ¬ Cover H z x y
  · obtain ⟨x,y,e,hp,hn⟩ := h
    have hi := (e.split hs hv).resolve_left hn
    obtain ⟨M, hm, covered, uniq, avoid⟩ := orient_pinned (Request D z)
      sym irr (no_square hs hv) x y e (fun _ _ f => hi.meets f.toEdge e.xz e.yz)
    refine ⟨M,hm,covered,uniq,?_⟩
    intro u v huv hu
    by_contra hno
    have f := hm _ _ huv
    obtain ⟨rfl,rfl⟩ := pin_unique hs e hp hi f hu ((f.split hs hv).resolve_left hno)
    exact avoid huv
  · obtain ⟨M,hm,covered,uniq⟩ := orient (Request D z) sym irr (no_square hs hv)
      (fun _ _ e => e.meet hs hv)
    refine ⟨M,hm,covered,uniq,?_⟩
    intro x y me hp
    by_contra hno
    exact h ⟨x,y,hm x y me,hp,hno⟩

end PairBall

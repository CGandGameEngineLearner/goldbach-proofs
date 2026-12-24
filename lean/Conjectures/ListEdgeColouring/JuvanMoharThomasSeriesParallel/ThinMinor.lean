import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinBag

/-!
K4-minor exclusion descends through arbitrary disjoint connected
representatives, which may be empty on isolated vertices. This makes
edge contraction usable without a type change.
-/

open Finset
namespace ThinGraph

variable {V W : Type} [DecidableEq V]
    {R : V → V → Prop} {Q : W → W → Prop} {B : W → Finset V} {A C : Finset W}

structure Represents (R : V → V → Prop) (Q : W → W → Prop) (B : W → Finset V) : Prop where
  sep : ∀ x y, x ≠ y → Disjoint (B x) (B y)
  lift : ∀ x y, Q x y → Chunk R (B x) ∧ Chunk R (B y) ∧ Across R (B x) (B y)

theorem Represents.apart (p : Represents R Q B) (h : Disjoint A C) :
    Disjoint (A.biUnion B) (C.biUnion B) := by
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨a,ma,ha⟩ := mem_biUnion.mp hx
  obtain ⟨c,mc,hc⟩ := mem_biUnion.mp hx'
  have ne : a ≠ c := fun eq => disjoint_left.mp h (eq ▸ ma) mc
  exact disjoint_left.mp (p.sep _ _ ne) ha hc

theorem Represents.cross (p : Represents R Q B) (e : Across Q A C) :
    Across R (A.biUnion B) (C.biUnion B) := by
  obtain ⟨x,mx,y,my,r⟩ := e
  obtain ⟨a,ma,c,mc,s⟩ := (p.lift x y r).2.2
  exact ⟨a,mem_biUnion.mpr ⟨x,mx,ma⟩,c,mem_biUnion.mpr ⟨y,my,mc⟩,s⟩

variable [DecidableEq W]

theorem Represents.connected (p : Represents R Q B) (u : Chunk Q A)
    (attached : ∃ x ∈ A, Chunk R (B x)) : Chunk R (A.biUnion B) := by
  induction u with
  | atom a =>
    obtain ⟨x,hx,ok⟩ := attached
    obtain rfl := mem_singleton.mp hx
    simpa using ok
  | @join a c _ _ e ia ic =>
    have r := p.cross e
    obtain ⟨x,mx,y,my,q⟩ := e
    obtain ⟨hx,hy,_⟩ := p.lift x y q
    rw [union_biUnion]
    exact Chunk.join (ia ⟨x,mx,hx⟩) (ic ⟨y,my,hy⟩) r

theorem Safe.project (h : Safe R) (p : Represents R Q B) : Safe Q := by
  intro s u full
  by_contra! bad
  have ok (a) (ma : a ∈ s) : Chunk R (a.biUnion B) := by
    obtain ⟨b,mb,ne⟩ := exists_mem_ne (show 1 < #s by omega) a
    obtain ⟨x,mx,y,_,r⟩ := full a ma b mb ne.symm
    exact p.connected (u.ok _ ma) ⟨x,mx,(p.lift x y r).1⟩
  let f := fun a : Finset W => a.biUnion B
  have inj : Set.InjOn f ↑s := by
    intro a ma c mc eq
    by_contra ne
    exact nonempty_ne (ok a ma).nonempty (p.apart (u.sep _ ma _ mc ne)) eq
  have pack : Pack R (s.image f) := by
    constructor
    · intro d md
      obtain ⟨a,ma,rfl⟩ := mem_image.mp md
      exact ok a ma
    intro d md t mt ne
    obtain ⟨a,ma,rfl⟩ := mem_image.mp md
    obtain ⟨c,mc,rfl⟩ := mem_image.mp mt
    exact p.apart (u.sep _ ma _ mc (fun e => ne (congrArg f e)))
  have complete : Full R (s.image f) := by
    intro d md t mt ne
    obtain ⟨a,ma,rfl⟩ := mem_image.mp md
    obtain ⟨c,mc,rfl⟩ := mem_image.mp mt
    exact p.cross (full _ ma _ mc (fun e => ne (congrArg f e)))
  exact bad.not_ge ((card_image_of_injOn inj).ge.trans (h _ pack complete))

def squash (w u x : V) := if x = u then w else x

theorem Safe.squeeze {w u : V} (h : Safe R) (edge : R w u)
    {F : V → V → Prop}
    (pre : ∀ x y, F x y → ∃ a b, R a b ∧ squash w u a = x ∧ squash w u b = y) :
    Safe F := by
  let B := fun x => ({x,u} : Finset V).filter fun a => squash w u a = x
  have mem (x a) : a ∈ B x ↔ squash w u a = x := by
    refine ⟨fun ha => (mem_filter.mp ha).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
    by_cases au : a = u
    · simp [au]
    simp only [squash,ite_eq_right au] at e
    exact mem_insert.mpr (.inl e)
  have join : Chunk R (B w) := by
    have eq : B w = {w} ∪ {u} := by
      ext x
      by_cases xu : x = u <;> simp [mem,squash,xu]
    rw [eq]
    exact Chunk.join (.atom w) (.atom u)
      ⟨w,mem_singleton_self _,u,mem_singleton_self _,edge⟩
  have connected (a) : Chunk R (B (squash w u a)) := by
    by_cases au : a = u
    · simpa [squash,au] using join
    by_cases aw : a = w
    · rw [squash,ite_eq_right au,aw]
      exact join
    have eq : B (squash w u a) = {a} := by
      ext x
      by_cases xu : x = u
      · simp [mem,squash,au,xu,Ne.symm aw,Ne.symm au]
      simp [mem,squash,au,xu]
    rw [eq]
    exact .atom a
  refine h.project (B := B) ⟨?_,?_⟩
  · intro x y ne
    exact disjoint_left.mpr fun a ha hb => ne (((mem x a).mp ha).symm.trans ((mem y a).mp hb))
  intro x y xy
  obtain ⟨a,b,ab,rfl,rfl⟩ := pre x y xy
  exact ⟨connected a,connected b,a,(mem _ _).mpr rfl,b,(mem _ _).mpr rfl,ab⟩

end ThinGraph

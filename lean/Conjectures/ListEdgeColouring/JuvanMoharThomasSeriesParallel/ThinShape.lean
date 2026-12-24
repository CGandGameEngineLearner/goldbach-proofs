import Mathlib
import Conjectures.ListEdgeColouring.JuvanMoharThomasSeriesParallel.ThinBag

/-!
The reducible configurations of Juvan, Mohar and Thomas (1999), Lemma 2.1.
We pack all vertices of degree at least three simultaneously, assigning
each two-valent neighbor to one of its two ends. At a low-degree bag the
projection of the original neighbors has a collision, hence a triangle.
-/

open Finset
namespace ThinGraph

variable {V : Type} {R : V → V → Prop} {s : Finset V} {a b c u v w x y z : V}

structure Graph (R : V → V → Prop) (s : Finset V) : Prop where
  rev : ∀ ⦃x y⦄, R x y → R y x
  loop : ∀ x, ¬ R x x
  src : ∀ ⦃x y⦄, R x y → x ∈ s
  incident : ∀ x ∈ s, ∃ y, R x y

theorem Graph.ne (h : Graph R s) (r : R x y) : x ≠ y := fun e => h.loop x (e.symm ▸ r)
theorem Graph.tgt (h : Graph R s) (r : R x y) : y ∈ s := h.src (h.rev r)

def Only (R : V → V → Prop) (x : V) (d : Finset V) :=
  ∀ y, R x y ↔ y ∈ d

structure Two (R : V → V → Prop) (x a b : V) : Prop where
  ne : a ≠ b
  left : R x a
  right : R x b
  covers : ∀ y, R x y → y = a ∨ y = b

theorem Two.flip (h : Two R x a b) : Two R x b a :=
  ⟨h.ne.symm,h.right,h.left,fun y hy => (h.covers y hy).symm⟩

theorem Two.low (h : Two R x a b) (s : Finset V) : ¬ Wide R s x := by
  intro hx
  obtain ⟨y,_,e,na,nb⟩ := hx a b
  exact (h.covers y e).elim na nb

theorem Two.only [DecidableEq V] (h : Two R x a b) : Only R x {a,b} := by
  intro y
  simp only [mem_insert,mem_singleton]
  exact ⟨h.covers _,fun e => e.elim (fun q => q.symm ▸ h.left) (fun q => q.symm ▸ h.right)⟩

variable [DecidableEq V]

inductive Shape (R : V → V → Prop) (s : Finset V) : Prop where
  | leaf (x y : V) : Only R x {y} → Shape R s
  | bond (x y : V) : R x y → ¬ Wide R s x → ¬ Wide R s y → Shape R s
  | twins (x y a b : V) : x ≠ y → Two R x a b → Two R y a b → Shape R s
  | ear (w u v z : V) : Two R v w u → R w u → z ≠ v → z ≠ u →
      Only R w {v,u,z} → Shape R s
  | bow (w u v a b : V) : Two R v w u → Two R b w a → R w u → R w a →
      u ≠ a → u ≠ b → v ≠ a → v ≠ b → Only R w {u,v,a,b} → Shape R s

theorem Graph.two (h : Graph R s) (no : ¬ Shape R s) (e : R x y) (lo : ¬ Wide R s x) :
    ∃ z, Two R x y z := by
  have second : ∃ z, R x z ∧ z ≠ y := by
    by_contra! bad
    apply no
    refine .leaf x y (fun a => ?_)
    simp only [mem_singleton]
    exact ⟨bad a,fun eq => eq.symm ▸ e⟩
  obtain ⟨z,hz,zy⟩ := second
  refine ⟨z,zy.symm,e,hz,fun a ha => ?_⟩
  by_contra! ne
  exact lo (wide_three (h.tgt e) (h.tgt hz) (h.tgt ha) e hz ha zy.symm ne.1.symm ne.2.symm)

theorem Graph.high (h : Graph R s) (no : ¬ Shape R s) (e : R x y)
    (lo : ¬ Wide R s x) : Wide R s y :=
  Classical.byContradiction fun ny => no (.bond y x (h.rev e) ny lo)

def Arm (R : V → V → Prop) (s : Finset V) (w a y : V) :=
  Wide R s y ∧ y ≠ w ∧ (a = y ∨ Two R a w y)

theorem Graph.arm (h : Graph R s) (no : ¬ Shape R s) (e : R w a) :
    ∃ y, Arm R s w a y := by
  by_cases hi : Wide R s a
  · exact ⟨a,hi,(h.ne e).symm,Or.inl rfl⟩
  obtain ⟨y,hy⟩ := h.two no (h.rev e) hi
  exact ⟨y,h.high no hy.right hi,hy.ne.symm,Or.inr hy⟩

theorem Chunk.star (w : V) {d : Finset V} (hd : ∀ x ∈ d, R w x) :
    Chunk R (insert w d) := by
  induction d using Finset.induction_on with
  | empty => simpa using (Chunk.atom (R := R) w)
  | @insert x d _ ih =>
    have cx := ih (fun y my => hd y (mem_insert_of_mem my))
    rw [insert_comm,← union_singleton]
    exact cx.join (.atom x) ⟨w,mem_insert_self ..,x,mem_singleton_self _,hd _ (mem_insert_self ..)⟩

/-- Retain a high label as the representative of each bag. -/
structure Partition (R : V → V → Prop) (s : Finset V) (f : V → V) : Prop where
  keep : ∀ x, Wide R s x → f x = x
  move : ∀ x ∈ s, ¬ Wide R s x → R x (f x)
  big : ∀ x ∈ s, Wide R s (f x)

variable {f : V → V}

theorem Graph.owners (h : Graph R s) (no : ¬ Shape R s) : ∃ f, Partition R s f := by
  classical
  let g := fun x => if h : ∃ y, R x y then h.choose else x
  have near (x) (mx : x ∈ s) : R x (g x) := by
    have ex := h.incident x mx
    simp only [g,dite_eq_left ex]
    exact ex.choose_spec
  let f := fun x => if Wide R s x then x else g x
  refine ⟨f,fun x hi => ite_eq_left hi,fun x mx lo => ?_,fun x mx => ?_⟩
  · simpa only [f,ite_eq_right lo] using near x mx
  by_cases hi : Wide R s x
  · simpa only [f,ite_eq_left hi] using hi
  simpa only [f,ite_eq_right hi] using h.high no (near x mx) hi

def bag (s : Finset V) (f : V → V) (x : V) := s.filter fun y => f y = x

noncomputable def large (R : V → V → Prop) (s : Finset V) : Finset V := by
  classical
  exact s.filter (Wide R s)

omit [DecidableEq V] in
theorem in_large : x ∈ large R s ↔ x ∈ s ∧ Wide R s x := by
  classical
  exact mem_filter

theorem Partition.bag_mem (p : Partition R s f) (hx : x ∈ large R s) :
    x ∈ bag s f x := by
  obtain ⟨mx,bx⟩ := in_large.mp hx
  exact mem_filter.mpr ⟨mx,p.keep x bx⟩

theorem bags_ne (hx : x ∈ large R s) (p : Partition R s f) (ne : x ≠ y) :
    bag s f x ≠ bag s f y := by
  intro e
  have mx := p.bag_mem hx
  have my : x ∈ bag s f y := e ▸ mx
  exact ne ((mem_filter.mp mx).2.symm.trans (mem_filter.mp my).2)

theorem Partition.chunk (p : Partition R s f) (h : Graph R s) (hx : x ∈ large R s) :
    Chunk R (bag s f x) := by
  have ins := p.bag_mem hx
  have hd (a) (ha : a ∈ (bag s f x).erase x) : R x a := by
    obtain ⟨ax,ma⟩ := mem_erase.mp ha
    obtain ⟨ms,eq⟩ := mem_filter.mp ma
    have lo : ¬ Wide R s a := fun hi => ax ((p.keep a hi).symm.trans eq)
    exact h.rev (eq ▸ p.move a ms lo)
  simpa only [insert_erase ins] using Chunk.star x hd

theorem Partition.pack (p : Partition R s f) (h : Graph R s) :
    Pack R ((large R s).image (bag s f)) := by
  constructor
  · intro a ma
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ma
    exact p.chunk h hx
  intro a ma b mb ab
  obtain ⟨x,_,rfl⟩ := mem_image.mp ma
  obtain ⟨y,_,rfl⟩ := mem_image.mp mb
  exact disjoint_left.mpr fun z hz hz' =>
    ab (congrArg (bag s f) ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2))

def Label (R : V → V → Prop) (s : Finset V) (w y : V) :=
  ∃ a, R w a ∧ Arm R s w a y

def SparseTip (R : V → V → Prop) (s : Finset V) (w : V) :=
  ∀ {x y z}, Label R s w x → Label R s w y → Label R s w z →
    x = y ∨ x = z ∨ y = z

theorem Partition.label_near (p : Partition R s f) (h : Graph R s)
    (hw : w ∈ large R s) (l : Label R s w y) :
    y ∈ large R s ∧ Near R (bag s f w) (bag s f y) := by
  obtain ⟨a,ha,hi,ne,edge⟩ := l
  have my : y ∈ large R s := in_large.mpr ⟨by
    rcases edge with rfl | e
    · exact h.tgt ha
    · exact h.tgt e.right,hi⟩
  refine ⟨my,bags_ne hw p ne.symm,?_⟩
  have mw := p.bag_mem hw
  have mb := p.bag_mem my
  rcases edge with rfl | e
  · exact ⟨w,mw,a,mb,ha⟩
  have ma := h.tgt ha
  rcases e.covers _ (p.move a ma (e.low s)) with eq | eq
  · exact ⟨a,mem_filter.mpr ⟨ma,eq⟩,y,mb,e.right⟩
  exact ⟨w,mw,a,mem_filter.mpr ⟨ma,eq⟩,ha⟩

theorem Graph.tip (h : Graph R s) (no : ¬ Shape R s) (safe : Safe R)
    (ns : s.Nonempty) : ∃ w, Wide R s w ∧ SparseTip R s w := by
  obtain ⟨f,p⟩ := h.owners no
  have nl : (large R s).Nonempty := by
    obtain ⟨a,ma⟩ := ns
    refine ⟨f a,in_large.mpr ⟨?_,p.big a ma⟩⟩
    by_cases ha : Wide R s a
    · rwa [p.keep _ ha]
    exact h.tgt (p.move a ma ha)
  obtain ⟨b,mb,lo⟩ := safe.peel h.rev (p.pack h) (nl.image _)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp mb
  refine ⟨w,(in_large.mp hw).2,?_⟩
  intro x y z lx ly lz
  by_contra! ne
  obtain ⟨mx,ex⟩ := p.label_near h hw lx
  obtain ⟨my,ey⟩ := p.label_near h hw ly
  obtain ⟨mz,ez⟩ := p.label_near h hw lz
  exact lo (wide_three (mem_image_of_mem _ mx) (mem_image_of_mem _ my)
    (mem_image_of_mem _ mz) ex ey ez (bags_ne mx p ne.1) (bags_ne mx p ne.2.1)
    (bags_ne my p ne.2.2))

theorem Arm.of_two (t : Two R v w u) (ha : Arm R s w a u)
    (nu : a ≠ u) (nv : a ≠ v) (no : ¬ Shape R s) : False :=
  no (.twins a v w u nv (ha.2.2.resolve_left nu) t)

theorem collision (no : ¬ Shape R s) (ab : a ≠ b) (ea : R w a) (eb : R w b)
    (ha : Arm R s w a u) (hb : Arm R s w b u) :
    ∃ v, Two R v w u ∧ R w u ∧ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
  rcases ha.2.2 with rfl | ta <;> rcases hb.2.2 with eq | tb
  · exact (ab eq.symm).elim
  · exact ⟨b,tb,ea,Or.inl ⟨rfl,rfl⟩⟩
  · subst b
    exact ⟨a,ta,eb,Or.inr ⟨rfl,rfl⟩⟩
  exact (no (.twins a b w u ab ta tb)).elim

theorem Graph.first_triangle (h : Graph R s) (no : ¬ Shape R s)
    (hi : Wide R s w) (tip : SparseTip R s w) : ∃ u v, Two R v w u ∧ R w u := by
  obtain ⟨a,_,ea,_⟩ := hi w w
  obtain ⟨b,_,eb,ba,_⟩ := hi a a
  obtain ⟨c,_,ec,ca,cb⟩ := hi a b
  obtain ⟨x,hx⟩ := h.arm no ea
  obtain ⟨y,hy⟩ := h.arm no eb
  obtain ⟨z,hz⟩ := h.arm no ec
  rcases tip ⟨a,ea,hx⟩ ⟨b,eb,hy⟩ ⟨c,ec,hz⟩ with e | e | e
  · subst y
    obtain ⟨v,t,r,_⟩ := collision no ba eb ea hy hx
    exact ⟨_,v,t,r⟩
  · subst z
    obtain ⟨v,t,r,_⟩ := collision no ca ec ea hz hx
    exact ⟨_,v,t,r⟩
  subst z
  obtain ⟨v,t,r,_⟩ := collision no cb ec eb hz hy
  exact ⟨_,v,t,r⟩

theorem Graph.complete_tip (h : Graph R s) (no : ¬ Shape R s)
    (tip : SparseTip R s w) (t : Two R v w u) (eu : R w u)
    (ez : R w z) (zu : z ≠ u) (zv : z ≠ v) (ex : R w x)
    (xu : x ≠ u) (xv : x ≠ v) (xz : x ≠ z) :
    ∃ a b, Two R b w a ∧ R w a ∧ ((a = x ∧ b = z) ∨ (a = z ∧ b = x)) := by
  obtain ⟨a,ha⟩ := h.arm no ex
  obtain ⟨b,hb⟩ := h.arm no ez
  have lu : Label R s w u :=
    ⟨u,eu,h.high no t.right (t.low s),t.ne.symm,.inl rfl⟩
  rcases tip ⟨x,ex,ha⟩ ⟨z,ez,hb⟩ lu with e | e | e
  · subst b
    exact ⟨a,collision no xz ex ez ha hb⟩
  · subst a
    exact (Arm.of_two t ha xu xv no).elim
  subst b
  exact (Arm.of_two t hb zu zv no).elim

theorem Graph.shape (h : Graph R s) (safe : Safe R) (ns : s.Nonempty) : Shape R s := by
  by_contra no
  obtain ⟨w,hi,tip⟩ := h.tip no safe ns
  obtain ⟨u,v,t,eu⟩ := h.first_triangle no hi tip
  obtain ⟨z,_,ez,zu,zv⟩ := hi u v
  by_cases four : ∃ x, R w x ∧ x ≠ u ∧ x ≠ v ∧ x ≠ z
  · obtain ⟨x,ex,xu,xv,xz⟩ := four
    obtain ⟨a,b,t',ea,pair⟩ := h.complete_tip no tip t eu ez zu zv ex xu xv xz
    have sep : u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b := by
      rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨xu.symm,zu.symm,xv.symm,zv.symm⟩
      exact ⟨zu.symm,xu.symm,zv.symm,xv.symm⟩
    refine no (.bow w u v a b t t' eu ea sep.1 sep.2.1 sep.2.2.1 sep.2.2.2 ?_)
    intro y
    simp only [mem_insert,mem_singleton]
    constructor
    · intro ey
      by_contra! bad
      obtain ⟨c,hc⟩ := h.arm no ey
      have lu : Label R s w u := ⟨v,h.rev t.left,h.high no t.right (t.low s),t.ne.symm,.inr t⟩
      have la : Label R s w a :=
        ⟨b,h.rev t'.left,h.high no t'.right (t'.low s),t'.ne.symm,.inr t'⟩
      rcases (tip ⟨y,ey,hc⟩ lu la) with eq | eq | eq
      · subst c
        exact Arm.of_two t hc bad.1 bad.2.1 no
      · subst c
        exact Arm.of_two t' hc bad.2.2.1 bad.2.2.2 no
      exact sep.1 eq
    rintro (rfl|rfl|rfl|rfl)
    · exact eu
    · exact h.rev t.left
    · exact ea
    exact h.rev t'.left
  refine no (.ear w u v z t eu zv zu ?_)
  intro y
  simp only [mem_insert,mem_singleton]
  constructor
  · intro ey
    by_contra! bad
    exact four ⟨y,ey,bad.2.1,bad.1,bad.2.2⟩
  rintro (rfl|rfl|rfl)
  · exact h.rev t.left
  · exact eu
  exact ez

end ThinGraph

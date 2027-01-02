import Mathlib

/-!
# Rounding fractional covers with a pair correction

This bound arose in studying one-hit repairs for the first-quartile
two-domination question in Written on the Wall II, conjecture 389a.
It concerns arbitrary indexed families with no restriction on set sizes.
For comparison, Berger and Holzman, arXiv:2606.16921, Theorem 1.2,
give a sharp multiplicative bound for rank three without a pair term.
The result below is a different estimate and does not use that theorem.

The critical partition argument adapts Theorem 6.4 of Stiebitz, Storch
and Toft, Decomposable and indecomposable critical hypergraphs,
J. Combinatorics 7 (2016), 423–451. We use the lemma under vertex
criticality. The subsequent separator and charging arguments give the
rounding bound.
-/

/-!
# Critical partitions of a hereditary system

We count the least number of allowed blocks needed to partition a finite set.
The singleton exchange used below is the partition version of the critical
coloring lemma of Stiebitz, Storch and Toft, J. Combinatorics 7 (2016),
Theorem 6.4. Here vertex criticality suffices.
-/

namespace CoverRound

open Finset
open scoped Classical
noncomputable section

/-- A hereditary family allowing every singleton. -/
structure Family (V : Type*) where
  ok : Finset V → Prop
  single : ∀ v, ok {v}
  down : ∀ {A B}, A ⊆ B → ok B → ok A

namespace Family

variable {V : Type*} {H : Family V}
  {X Y A B S T : Finset V} {P Q : Finset (Finset V)} {x y v : V}

/-- Disjoint nonempty allowed blocks, with specified union. -/
structure Parts (H : Family V) (X : Finset V) (P : Finset (Finset V)) : Prop where
  good : ∀ A ∈ P, A.Nonempty ∧ A ⊆ X ∧ H.ok A
  cover : ∀ x ∈ X, ∃ A ∈ P, x ∈ A
  eq : ∀ A ∈ P, ∀ B ∈ P, ∀ x ∈ A, x ∈ B → A = B

theorem Parts.sub (p : H.Parts X P) (a : A ∈ P) : A ⊆ X := (p.good A a).2.1

theorem Parts.ne (p : H.Parts X P) (a : A ∈ P) : A.Nonempty := (p.good A a).1

theorem Parts.ok (p : H.Parts X P) (a : A ∈ P) : H.ok A := (p.good A a).2.2

theorem one (a : A.Nonempty) (b : H.ok A) : H.Parts A {A} := by
  constructor
  · simpa using And.intro a b
  · exact fun x h => ⟨A, mem_singleton_self _, h⟩
  · simp

theorem Parts.union (p : H.Parts X P) (q : H.Parts Y Q) (d : Disjoint X Y) :
    H.Parts (X ∪ Y) (P ∪ Q) := by
  constructor
  · intro A h
    rcases mem_union.mp h with h | h
    · exact ⟨p.ne h, (p.sub h).trans subset_union_left, p.ok h⟩
    · exact ⟨q.ne h, (q.sub h).trans subset_union_right, q.ok h⟩
  · intro x h
    rcases mem_union.mp h with h | h
    · obtain ⟨A,a,b⟩ := p.cover x h
      exact ⟨A,mem_union_left _ a,b⟩
    · obtain ⟨A,a,b⟩ := q.cover x h
      exact ⟨A,mem_union_right _ a,b⟩
  · intro A a B b x u w
    rcases mem_union.mp a with a | a <;> rcases mem_union.mp b with b | b
    · exact p.eq A a B b x u w
    · exact (disjoint_left.mp d (p.sub a u) (q.sub b w)).elim
    · exact (disjoint_left.mp d (p.sub b w) (q.sub a u)).elim
    · exact q.eq A a B b x u w

theorem Parts.disj (p : H.Parts X P) (q : H.Parts Y Q) (d : Disjoint X Y) :
    Disjoint P Q := by
  refine disjoint_left.mpr ?_
  intro A a b
  obtain ⟨v,h⟩ := p.ne a
  exact disjoint_left.mp d (p.sub a h) (q.sub b h)

theorem all_single (H : Family V) (X : Finset V) :
    H.Parts X (X.image fun v => {v}) := by
  constructor
  · intro A a
    obtain ⟨v,h,rfl⟩ := mem_image.mp a
    exact ⟨singleton_nonempty _,singleton_subset_iff.mpr h,H.single _⟩
  · exact fun x h => ⟨{x},mem_image_of_mem _ h,mem_singleton_self _⟩
  · intro A a B b x u v
    obtain ⟨y,_,rfl⟩ := mem_image.mp a
    obtain ⟨z,_,rfl⟩ := mem_image.mp b
    rw [← mem_singleton.mp u, ← mem_singleton.mp v]

def cost (H : Family V) (X : Finset V) : ℕ :=
  sInf {k | ∃ P, H.Parts X P ∧ P.card = k}

theorem Parts.le (p : H.Parts X P) : H.cost X ≤ P.card :=
  Nat.sInf_le (s := {k | ∃ Q, H.Parts X Q ∧ Q.card = k}) ⟨P,p,rfl⟩

structure Best (H : Family V) (X : Finset V) (P : Finset (Finset V))
    : Prop extends H.Parts X P where
  count : P.card = H.cost X

theorem attain (H : Family V) (X : Finset V) : ∃ P, H.Best X P := by
  have h : {k | ∃ P, H.Parts X P ∧ P.card = k}.Nonempty := ⟨_,_,H.all_single X,rfl⟩
  obtain ⟨P,p,c⟩ := Nat.sInf_mem h
  exact ⟨P,p,c⟩

/-- A set is closed if no block meets both it and its complement. -/
def Closed (P : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ A ∈ P, ∀ x ∈ A, x ∈ S → A ⊆ S

def inside (P : Finset (Finset V)) (S : Finset V) := P.filter (· ⊆ S)

@[simp] theorem mem_inside : A ∈ inside P S ↔ A ∈ P ∧ A ⊆ S := mem_filter

def pins (P : Finset (Finset V)) := P.filter (·.card = 1)

@[simp] theorem pin : {v} ∈ pins P ↔ {v} ∈ P := by simp [pins]

theorem pins_union (P Q : Finset (Finset V)) : pins (P ∪ Q) = pins P ∪ pins Q :=
  filter_union _ _ _

theorem pins_add (h : Disjoint P Q) :
    (pins (P ∪ Q)).card = (pins P).card + (pins Q).card := by
  rw [pins_union,card_union_of_disjoint]
  exact h.mono (filter_subset _ P) (filter_subset _ Q)

theorem Parts.restrict (p : H.Parts X P) (c : Closed P S) (sx : S ⊆ X) :
    H.Parts S (inside P S) := by
  constructor
  · intro A a
    obtain ⟨m,u⟩ := mem_inside.mp a
    exact ⟨p.ne m,u,p.ok m⟩
  · intro t h
    obtain ⟨A,a,b⟩ := p.cover _ (sx h)
    exact ⟨A,mem_inside.mpr ⟨a,c A a t b h⟩,b⟩
  · exact fun A a B b => p.eq A (mem_inside.mp a).1 B (mem_inside.mp b).1

theorem Closed.compl (h : Closed P S) (p : H.Parts X P) : Closed P (X \ S) := by
  intro A a x b t y c
  exact mem_sdiff.mpr ⟨p.sub a c, fun z => (mem_sdiff.mp t).2 (h A a y c z b)⟩

theorem Parts.decomp (p : H.Parts X P) (c : Closed P S) :
    inside P S ∪ inside P (X \ S) = P := by
  ext A
  simp only [mem_union,mem_inside]
  refine ⟨fun h => h.elim And.left And.left, fun a => ?_⟩
  obtain ⟨x,t⟩ := p.ne a
  by_cases h : x ∈ S
  · exact Or.inl ⟨a,c A a x t h⟩
  exact Or.inr ⟨a,(c.compl p) A a x t (mem_sdiff.mpr ⟨p.sub a t,h⟩)⟩

theorem Parts.glue (p : H.Parts S P) (q : H.Parts (X \ S) Q) (sx : S ⊆ X) :
    H.Parts X (P ∪ Q) := by
  have b := p.union q disjoint_sdiff_self_right
  rwa [union_sdiff_of_subset sx] at b

theorem cost_split (H : Family V) (sx : S ⊆ X) :
    H.cost X ≤ H.cost S + H.cost (X \ S) := by
  obtain ⟨P,p⟩ := H.attain S
  obtain ⟨Q,q⟩ := H.attain (X \ S)
  have h := (p.toParts.glue q.toParts sx).le
  rw [card_union_of_disjoint (p.disj q.toParts disjoint_sdiff_self_right),p.count,q.count] at h
  exact h

theorem Best.split (p : H.Best X P) (c : Closed P S) (sx : S ⊆ X) :
    H.Best S (inside P S) ∧ H.Best (X \ S) (inside P (X \ S)) ∧
    H.cost X = H.cost S + H.cost (X \ S) := by
  have r := p.restrict c sx
  have t := p.restrict (c.compl p.toParts) sdiff_subset
  have i := card_union_of_disjoint (r.disj t disjoint_sdiff_self_right)
  rw [p.decomp c,p.count] at i
  have := H.cost_split sx
  have := r.le
  have := t.le
  exact ⟨⟨r,by omega⟩,⟨t,by omega⟩,by omega⟩

theorem Best.splice (p : H.Best X P) (q : H.Best X Q) (c : Closed P S)
    (d : Closed Q S) (sx : S ⊆ X) :
    H.Best X (inside Q S ∪ inside P (X \ S)) := by
  obtain ⟨_,r,e⟩ := p.split c sx
  have t := (q.split d sx).1
  refine ⟨t.glue r.toParts sx, ?_⟩
  rw [card_union_of_disjoint (t.disj r.toParts disjoint_sdiff_self_right),t.count,r.count,e]

theorem closed_pair (p : H.Parts X P) (a : A ∈ P) : Closed P A :=
  fun _ b x u v => (p.eq _ b _ a x u v).subset

theorem Closed.union (p : Closed P S) (q : Closed P T) : Closed P (S ∪ T) := by
  intro A a x u h
  rcases mem_union.mp h with h|h
  · exact (p A a x u h).trans subset_union_left
  exact (q A a x u h).trans subset_union_right

/-- Optimal among partitions required to expose the specified point. -/
structure Extreme (H : Family V) (X : Finset V) (v : V) (P : Finset (Finset V))
    : Prop extends H.Best X P where
  pinned : {v} ∈ P
  least : ∀ Q, H.Best X Q → {v} ∈ Q → (pins P).card ≤ (pins Q).card

theorem Extreme.patch (p : H.Extreme X v P) (c : Closed P S) (sx : S ⊆ X)
    (nv : v ∉ S) (q : H.Parts S Q) (size : Q.card ≤ (inside P S).card)
    (small : (pins Q).card ≤ (pins (inside P S)).card) :
    H.Extreme X v (Q ∪ inside P (X \ S)) ∧ (pins (inside P S)).card ≤ (pins Q).card := by
  obtain ⟨s,r,e⟩ := p.split c sx
  have h := q.glue r.toParts sx
  have d := q.disj r.toParts disjoint_sdiff_self_right
  have ds := s.disj r.toParts disjoint_sdiff_self_right
  have b : H.Best X (Q ∪ inside P (X \ S)) := by
    refine ⟨h, le_antisymm ?_ h.le⟩
    rw [card_union_of_disjoint d,r.count,e,← s.count]
    exact Nat.add_le_add_right size _
  have w : {v} ∈ Q ∪ inside P (X \ S) := by
    have vx := p.sub p.pinned (mem_singleton_self v)
    exact mem_union_right _ (mem_inside.mpr
      ⟨p.pinned,singleton_subset_iff.mpr (mem_sdiff.mpr ⟨vx,nv⟩)⟩)
  have j := p.least _ b w
  have f := pins_add ds
  rw [p.decomp c] at f
  rw [pins_add d] at j
  refine ⟨⟨b,w,?_⟩,by omega⟩
  intro T hT vt
  rw [pins_add d]
  have := p.least T hT vt
  omega

theorem Parts.local_pair (p : H.Parts X P) (u : {x} ∈ P) (a : A ∈ P) :
    Closed P (insert x A) ∧ inside P (insert x A) = {{x},A} := by
  have c : Closed P (insert x A) := by
    rw [← singleton_union]
    exact (closed_pair p u).union (closed_pair p a)
  refine ⟨c, ?_⟩
  ext B
  rw [mem_inside,mem_insert,mem_singleton]
  constructor
  · rintro ⟨b,s⟩
    obtain ⟨t,y⟩ := p.ne b
    rcases mem_insert.mp (s y) with rfl|m
    · exact Or.inl (p.eq B b _ u t y (mem_singleton_self _))
    exact Or.inr (p.eq B b A a t y m)
  · rintro (rfl|rfl)
    · exact ⟨u,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    exact ⟨a,subset_insert _ _⟩

theorem Best.no_pair (p : H.Best X P) (u : {x} ∈ P)
    (w : {y} ∈ P) (xy : x ≠ y) (h : H.ok {x,y}) : False := by
  obtain ⟨c,e⟩ := p.local_pair u w
  have sx : ({x,y} : Finset V) ⊆ X := insert_subset
    (p.sub u (mem_singleton_self _)) (p.sub w)
  have j := (p.split c sx).1.count
  have l := (one (by simp) h).le
  simp [e,xy] at j
  simp [← j] at l

/-- Move an unprotected singleton along any allowed pair. The encountered
block must be a pair, since a larger one would reduce the singleton count. -/
theorem Extreme.move (p : H.Extreme X v P)
    (u : {x} ∈ P) (xv : x ≠ v) (xy : x ≠ y) (h : H.ok {x,y}) (yx : y ∈ X) :
    ∃ z Q, H.Extreme X v Q ∧ {z} ∈ Q ∧ z ≠ v ∧ {y,z} ∈ P ∧
      ∀ B ∈ P, B ≠ {y,z} → B ≠ {x} → B ∈ Q := by
  obtain ⟨A,a,ya⟩ := p.cover y yx
  have xa : x ∉ A := by
    intro m
    have e := p.eq _ a _ u _ m (mem_singleton_self _)
    rw [e,mem_singleton] at ya
    exact xy ya.symm
  have va : v ∉ A := by
    intro m
    have e := p.eq _ a _ p.pinned _ m (mem_singleton_self _)
    rw [e] at a ya
    obtain rfl := mem_singleton.mp ya
    exact p.no_pair u a xy h
  have large : 1 < A.card := by
    by_contra! l
    have f := card_pos.mpr (p.ne a)
    obtain ⟨z,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    obtain rfl := mem_singleton.mp ya
    exact p.no_pair u a xy h
  have t := card_erase_of_mem ya
  have zne : (A.erase y).Nonempty := card_pos.mp (by omega)
  have d : Disjoint ({x,y} : Finset V) (A.erase y) := by
    simp [disjoint_left,xa]
  have q := (one (by simp) h).union (one zne (H.down (erase_subset _ _) (p.ok a))) d
  have eq : ({x,y} : Finset V) ∪ A.erase y = insert x A := by
    rw [insert_union,singleton_union,insert_erase ya]
  rw [eq] at q
  obtain ⟨c,e⟩ := p.local_pair u a
  have sx : insert x A ⊆ X :=
    insert_subset (p.sub u (mem_singleton_self _)) (p.sub a)
  have nz : v ∉ insert x A := by simp [va,Ne.symm xv]
  have neq : ({x} : Finset V) ≠ A := by
    intro e'
    exact xa (e' ▸ mem_singleton_self x)
  have ql : ({x,y} : Finset V).card ≠ 1 := by simp [xy]
  have m1 : (pins (inside P (insert x A))).card = 1 := by
    simp [e,pins,filter_insert,filter_singleton,show A.card ≠ 1 by omega]
  have qa : (pins ({{x,y}} ∪ {A.erase y} : Finset (Finset V))).card ≤ 1 := by
    rw [pins_union]
    simp only [pins,filter_singleton,ite_eq_right ql,empty_union]
    split <;> simp
  obtain ⟨r,k⟩ := p.patch c sx nz q (by
    rw [e,card_insert_of_notMem (by simpa using neq)]
    exact (card_union_le _ _).trans (by simp)) (by rwa [m1])
  have ca : (A.erase y).card = 1 := by
    by_contra l
    rw [m1,pins_union] at k
    simp [pins,filter_singleton,l,ql] at k
  obtain ⟨z,ez⟩ := card_eq_one.mp ca
  have za : z ∈ A := erase_subset _ _ (ez.symm ▸ mem_singleton_self z)
  have zy : ({y,z} : Finset V) = A := by rw [← ez,insert_erase ya]
  refine ⟨z,_,r,mem_union_left _ (mem_union_right _ (mem_singleton.mpr ez.symm)),
    fun e' => va (e' ▸ za),zy.symm ▸ a,?_⟩
  intro B b nA nx
  refine mem_union_right _ (mem_inside.mpr ⟨b,?_⟩)
  intro j l
  refine mem_sdiff.mpr ⟨p.sub b l,?_⟩
  intro jm
  rcases mem_insert.mp jm with rfl|m
  · exact nx (p.eq _ b _ u _ l (mem_singleton_self _))
  exact nA ((p.eq _ b _ a _ l m).trans zy.symm)

/-- Reachability using either of two block families, described by closure. -/
def region (X : Finset V) (P Q : Finset (Finset V)) (v : V) :=
  X.filter fun z => ∀ S, Closed P S → Closed Q S → v ∈ S → z ∈ S

theorem region_closed (p : ∀ A ∈ P, A ⊆ X) (q : ∀ A ∈ Q, A ⊆ X) (vx : v ∈ X) :
    Closed P (region X P Q v) ∧ Closed Q (region X P Q v) ∧
    v ∈ region X P Q v ∧ region X P Q v ⊆ X := by
  refine ⟨?_,?_,mem_filter.mpr ⟨vx,fun _ _ _ h => h⟩,filter_subset _ _⟩
  · intro A a x b m t h
    exact mem_filter.mpr ⟨p _ a h,fun S c d u => c _ a x b ((mem_filter.mp m).2 S c d u) h⟩
  · intro A a x b m t h
    exact mem_filter.mpr ⟨q _ a h,fun S c d u => d _ a x b ((mem_filter.mp m).2 S c d u) h⟩

theorem Closed.trim (c : Closed Q S)
    (h : ∀ B ∈ Q, ∀ t ∈ B, t ∉ A) : Closed Q (S \ A) := by
  intro B b x t m y u
  exact mem_sdiff.mpr ⟨c B b x t (mem_sdiff.mp m).1 u,h B b y u⟩

/-- No second singleton can be reached from the protected one. Strip the
block of the other family containing that singleton, then move it once
if a member of that block is still reachable. -/
theorem Extreme.separate (p : H.Extreme X v P)
    (sub : ∀ A ∈ Q, A ⊆ X) (ok : ∀ A ∈ Q, H.ok A)
    (apart : ∀ A ∈ Q, ∀ B ∈ Q, ∀ z ∈ A, z ∈ B → A = B)
    (u : {x} ∈ P) (xv : x ≠ v) :
    ∃ S, Closed P S ∧ Closed Q S ∧ v ∈ S ∧ x ∉ S := by
  induction Q using Finset.strongInductionOn generalizing P x with
  | _ Q ih =>
    have vx := p.sub p.pinned (mem_singleton_self v)
    by_cases has : ∃ A ∈ Q, x ∈ A
    · obtain ⟨A,a,xa⟩ := has
      have su : ∀ B ∈ Q.erase A, B ⊆ X := fun _ b => sub _ (mem_of_mem_erase b)
      have go : ∀ B ∈ Q.erase A, H.ok B := fun _ b => ok _ (mem_of_mem_erase b)
      have sep : ∀ B ∈ Q.erase A, ∀ C ∈ Q.erase A, ∀ z ∈ B, z ∈ C → B = C :=
        fun _ b _ d => apart _ (mem_of_mem_erase b) _ (mem_of_mem_erase d)
      let R := region X P (Q.erase A) v
      obtain ⟨m,n,w,_⟩ := region_closed (P := P) (fun _ b => p.sub b) su vx
      obtain ⟨S,cs,ds,vs,xs⟩ := ih _ (erase_ssubset a) p su go sep u xv
      have xr : x ∉ R := fun h => xs ((mem_filter.mp h).2 S cs ds vs)
      refine ⟨R,m,?_,w,xr⟩
      intro B b y ya yr
      by_cases e : B = A
      · subst B
        have xy : x ≠ y := by rintro rfl; exact xr yr
        have pair := H.down (insert_subset xa (singleton_subset_iff.mpr ya)) (ok _ a)
        obtain ⟨z,P',p',zp,zv,ab,keep⟩ := p.move u xv xy pair (sub _ a ya)
        obtain ⟨T,ct,dt,vt,zt⟩ := ih _ (erase_ssubset a) p' su go sep zp zv
        have vy : v ≠ y := by
          rintro rfl
          exact p.no_pair u p.pinned xy pair
        have ct' : Closed P (T \ {x,y}) := by
          intro C l j r f k g
          obtain ⟨jt,jn⟩ := mem_sdiff.mp f
          simp only [mem_insert,mem_singleton,not_or] at jn
          have cx : C ≠ {x} := by rintro rfl; exact jn.1 (mem_singleton.mp r)
          have cy : C ≠ {y,z} := by
            rintro rfl
            exact zt ((mem_singleton.mp ((mem_insert.mp r).resolve_left jn.2)) ▸ jt)
          refine mem_sdiff.mpr ⟨ct _ (keep C l cy cx) j r jt g,?_⟩
          intro h
          rcases mem_insert.mp h with rfl|h
          · exact cx (p.eq _ l _ u _ g (mem_singleton_self _))
          rw [mem_singleton.mp h] at g
          exact cy (p.eq _ l _ ab _ g (mem_insert_self _ _))
        have dt' : Closed (Q.erase A) (T \ {x,y}) := by
          refine dt.trim ?_
          intro C l k g h
          have ka := (insert_subset xa (singleton_subset_iff.mpr ya)) h
          exact (mem_erase.mp l).1 (apart _ (mem_of_mem_erase l) _ a k g ka)
        have f := (mem_filter.mp yr).2 _ ct' dt'
          (mem_sdiff.mpr ⟨vt,by simp [Ne.symm xv,vy]⟩)
        exact ((mem_sdiff.mp f).2 (mem_insert_of_mem (mem_singleton_self _))).elim
      exact n B (mem_erase.mpr ⟨e,b⟩) y ya yr
    · have cp := (closed_pair p.toParts u).compl p.toParts
      refine ⟨X \ {x},cp,?_,by simp [vx,Ne.symm xv],by simp⟩
      intro A a _ _ _ z t
      refine mem_sdiff.mpr ⟨sub _ a t,fun hx => has ⟨A,a,?_⟩⟩
      rwa [← mem_singleton.mp hx]

/-- Separation by vertex sets with no crossing allowed pair. -/
def Side (H : Family V) (X S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ X, H.ok {x,y} → y ∈ S

def Linked (H : Family V) (X : Finset V) : Prop :=
  ∀ S ⊆ X, S.Nonempty → H.Side X S → S = X

def Critical (H : Family V) (X : Finset V) : Prop :=
  ∀ v ∈ X, H.cost X = H.cost (X.erase v) + 1

theorem Critical.extreme (crit : H.Critical X) (vx : v ∈ X) :
    ∃ P, H.Extreme X v P := by
  let D := X.powerset.powerset.filter (fun P => H.Best X P ∧ {v} ∈ P)
  have mem (P : Finset (Finset V)) (p : H.Best X P) (vP : {v} ∈ P) : P ∈ D :=
    mem_filter.mpr ⟨mem_powerset.mpr (fun _ a => mem_powerset.mpr (p.sub a)),p,vP⟩
  have hd : D.Nonempty := by
    obtain ⟨Q,q⟩ := H.attain (X.erase v)
    have b := one (singleton_nonempty v) (H.single v)
    have d : Disjoint ({v} : Finset V) (X.erase v) := by simp
    have e := b.union q.toParts d
    rw [singleton_union,insert_erase vx] at e
    exact ⟨_,mem _ ⟨e,by rw [card_union_of_disjoint (b.disj q.toParts d),
      q.count,card_singleton,crit v vx,add_comm]⟩ (mem_union_left _ (mem_singleton_self _))⟩
  obtain ⟨P,h,t⟩ := exists_min_image D (fun Q => (pins Q).card) hd
  obtain ⟨_,p,z⟩ := mem_filter.mp h
  exact ⟨P,p,z,fun Q q vQ => t Q (mem Q q vQ)⟩

theorem region_symm (p : H.Parts X P) (q : H.Parts X Q)
    (vx : v ∈ X) (xr : x ∈ region X P Q v) :
    region X P Q v = region X Q P x := by
  have same {A B : Finset (Finset V)} {u w : V} (a : H.Parts X A) (b : H.Parts X B)
      (ux : u ∈ X) (r : w ∈ region X A B u) :
      region X A B u ⊆ region X B A w := by
    obtain ⟨c,d,ws,_⟩ := region_closed (P := B) (Q := A)
      (fun _ h => b.sub h) (fun _ h => a.sub h) (mem_filter.mp r).1
    have vs : u ∈ region X B A w := by
      by_contra n
      have z := (mem_filter.mp r).2 _ (d.compl a) (c.compl b) (mem_sdiff.mpr ⟨ux,n⟩)
      exact (mem_sdiff.mp z).2 ws
    exact fun _ y => (mem_filter.mp y).2 _ d c vs
  have f := same p q vx xr
  have vr := (region_closed (P := P) (Q := Q)
    (fun _ h => p.sub h) (fun _ h => q.sub h) vx).2.2.1
  exact Subset.antisymm f (same q p (mem_filter.mp xr).1 (f vr))

theorem Extreme.only (p : H.Extreme X v P) (q : H.Parts X Q) :
    pins (inside P (region X P Q v)) = {{v}} := by
  have vr := (region_closed (P := P) (Q := Q)
    (fun _ h => p.sub h) (fun _ h => q.sub h)
    (p.sub p.pinned (mem_singleton_self _))).2.2.1
  ext A
  rw [mem_singleton]
  refine ⟨fun h => ?_,fun e => e.symm ▸ pin.mpr
    (mem_inside.mpr ⟨p.pinned,singleton_subset_iff.mpr vr⟩)⟩
  obtain ⟨x,rfl⟩ := card_eq_one.mp (mem_filter.mp h).2
  obtain ⟨xp,xs⟩ := mem_inside.mp (pin.mp h)
  by_cases xv : x = v
  · rw [xv]
  obtain ⟨S,a,b,c,d⟩ := p.separate (fun _ m => q.sub m) (fun _ m => q.ok m) q.eq xp xv
  exact (d ((mem_filter.mp (singleton_subset_iff.mp xs)).2 S a b c)).elim

theorem Extreme.slide (p : H.Extreme X v P) (q : H.Extreme X x Q)
    (ex : H.ok {v,x}) :
    ∃ R, H.Extreme X x R ∧ ∀ u, {u} ∈ P → u ≠ v → u ≠ x ∧ {u} ∈ R := by
  let S := region X P Q v
  have vx := p.sub p.pinned (mem_singleton_self v)
  have xx := q.sub q.pinned (mem_singleton_self x)
  obtain ⟨c,d,vs,sx⟩ := region_closed (P := P) (Q := Q)
    (fun _ a => p.sub a) (fun _ a => q.sub a) vx
  have xs : x ∈ S := by
    by_contra n
    have e := q.splice p.toBest d c sx
    exact e.no_pair (mem_union_left _ (mem_inside.mpr
      ⟨p.pinned,singleton_subset_iff.mpr vs⟩)) (mem_union_right _ (mem_inside.mpr
      ⟨q.pinned,singleton_subset_iff.mpr (mem_sdiff.mpr ⟨xx,n⟩)⟩))
      (by rintro rfl; exact n vs) ex
  have a := p.only q.toParts
  have b := q.only p.toParts
  rw [← region_symm p.toParts q.toParts vx xs] at b
  have card (R : Finset (Finset V)) (best : H.Best X R)
      (e : Closed R S) (U : Finset (Finset V)) (up : H.Parts S U)
      (eq : (pins (inside R S)).card = (pins U).card) :
      (pins (U ∪ inside R (X \ S))).card = (pins R).card := by
    have t := best.restrict (e.compl best.toParts) sdiff_subset
    have j := pins_add ((best.restrict e sx).disj t disjoint_sdiff_self_right)
    rw [best.decomp e,eq] at j
    rw [pins_add (up.disj t disjoint_sdiff_self_right),j]
  have ma := card P p.toBest c _ (q.restrict d sx) (by unfold S; rw [a,b]; simp)
  have mb := card Q q.toBest d _ (p.restrict c sx) (by unfold S; rw [a,b]; simp)
  have r := p.splice q.toBest c d sx
  have t := q.splice p.toBest d c sx
  have h := p.least _ t (mem_union_left _ (mem_inside.mpr
    ⟨p.pinned,singleton_subset_iff.mpr vs⟩))
  rw [mb] at h
  refine ⟨_,⟨r,mem_union_left _ (mem_inside.mpr ⟨q.pinned,singleton_subset_iff.mpr xs⟩),
    fun U u m => ma.le.trans (h.trans (q.least U u m))⟩,?_⟩
  intro u up uv
  have us : u ∉ S := by
    intro y
    have z := pin.mpr (mem_inside.mpr ⟨up,singleton_subset_iff.mpr y⟩)
    unfold S at z
    rw [a] at z
    exact uv (by simpa using z)
  exact ⟨fun e => us (e.symm ▸ xs),mem_union_right _ (mem_inside.mpr
    ⟨up,singleton_subset_iff.mpr (mem_sdiff.mpr ⟨p.sub up (mem_singleton_self _),us⟩)⟩)⟩

/-- The critical coloring lemma in partition form. -/
theorem Critical.solo (crit : H.Critical X) (conn : H.Linked X) (vx : v ∈ X) :
    ∃ P, H.Best X P ∧ {v} ∈ P ∧ ∀ u, {u} ∈ P → u = v := by
  obtain ⟨P,p⟩ := crit.extreme vx
  refine ⟨P,p.toBest,p.pinned,?_⟩
  intro u up
  by_contra uv
  let S := X.filter fun y => ∃ Q, H.Extreme X y Q ∧ u ≠ y ∧ {u} ∈ Q
  have eq : S = X := by
    refine conn S (filter_subset _ _) ⟨v,mem_filter.mpr ⟨vx,P,p,uv,up⟩⟩ ?_
    intro x m y yx h
    obtain ⟨_,Q,q,ux,uq⟩ := mem_filter.mp m
    obtain ⟨T,t⟩ := crit.extreme yx
    obtain ⟨R,r,l⟩ := q.slide t h
    exact mem_filter.mpr ⟨yx,R,r,l u uq ux⟩
  have z : u ∈ S := eq.symm ▸ p.sub up (mem_singleton_self _)
  obtain ⟨_,_,_,ne,_⟩ := mem_filter.mp z
  exact ne rfl

theorem Parts.total (p : H.Parts X P) : ∑ A ∈ P, A.card = X.card := by
  have e : P.biUnion id = X := by
    ext x
    simp only [mem_biUnion,id_eq]
    exact ⟨by rintro ⟨A,a,xm⟩; exact p.sub a xm,p.cover x⟩
  refine (card_biUnion (s := P) (t := id) ?_).symm.trans (congrArg card e)
  intro A a B b n
  exact disjoint_left.mpr (fun x y z => n (p.eq A a B b x y z))

theorem Critical.bound (crit : H.Critical X) (conn : H.Linked X) (ne : X.Nonempty) :
    2 * H.cost X ≤ X.card + 1 := by
  obtain ⟨v,vx⟩ := ne
  obtain ⟨P,p,w,l⟩ := crit.solo conn vx
  calc
    2 * H.cost X = ∑ _ ∈ P, 2 := by simp [p.count,mul_comm]
    _ ≤ ∑ A ∈ P, (A.card + if A = {v} then 1 else 0) := by
      refine sum_le_sum ?_
      intro A a
      by_cases av : A = {v}
      · simp [av]
      have ne := card_pos.mpr (p.ne a)
      have : A.card ≠ 1 := by
        intro eq
        obtain ⟨u,rfl⟩ := card_eq_one.mp eq
        exact av (by rw [l u a])
      omega
    _ = X.card + 1 := by rw [sum_add_distrib,p.total]; simp [w]

/-- A tight critical component can be paired off after the removal of any point. -/
theorem Critical.pairs (crit : H.Critical X) (conn : H.Linked X)
    (eq : 2 * H.cost X = X.card + 1) (vx : v ∈ X) :
    ∃ Q, H.Parts (X.erase v) Q ∧ ∀ A ∈ Q, A.card = 2 := by
  obtain ⟨P,p,w,l⟩ := crit.solo conn vx
  have e := (p.split (closed_pair p.toParts w) (p.sub w)).2.1
  rw [sdiff_singleton_eq_erase] at e
  have low : ∀ A ∈ inside P (X.erase v), 2 ≤ A.card := by
    intro A a
    have ne := card_pos.mpr (e.ne a)
    by_contra! h
    obtain ⟨u,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    obtain rfl := l u (mem_inside.mp a).1
    exact notMem_erase _ _ (e.sub a (mem_singleton_self _))
  have tot : (∑ _ ∈ inside P (X.erase v), 2) =
      ∑ A ∈ inside P (X.erase v), A.card := by
    rw [e.total,card_erase_of_mem vx,sum_const,smul_eq_mul,e.count]
    have := crit v vx
    omega
  exact ⟨_,e.toParts,fun A a => ((sum_eq_sum_iff_of_le low).mp tot A a).symm⟩

end Family
end
end CoverRound

/-!
# Triple separators in critical partitions

If removing any nonempty set of points saves strictly more than a quarter
of its size, a tight connected system has two separated regions with a very
special incidence pattern at triples. This uses only allowed blocks.
-/

namespace CoverRound.Family
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {H : Family V} {X S Y T U A B C D : Finset V} {x y : V}

theorem Side.closed {P : Finset (Finset V)} (s : H.Side X S) (p : H.Parts X P) :
    Closed P S := by
  intro A a x m f y b
  exact s x f y (p.sub a b) (H.down (insert_subset m (singleton_subset_iff.mpr b)) (p.ok a))

theorem Side.add (s : H.Side X S) (sx : S ⊆ X) :
    H.cost X = H.cost S + H.cost (X \ S) := by
  obtain ⟨P,p⟩ := H.attain X
  exact (p.split (s.closed p.toParts) sx).2.2

theorem Side.sdiff (s : H.Side X S) : H.Side X (X \ S) := by
  intro x xs y yx h
  exact mem_sdiff.mpr ⟨yx,fun sy => (mem_sdiff.mp xs).2
    (s y sy x (mem_sdiff.mp xs).1 (by rwa [pair_comm]))⟩

theorem Side.trans (a : H.Side X S) (b : H.Side S T) (u : T ⊆ S) : H.Side X T :=
  fun x xt y yx h => b x xt y (a x (u xt) y yx h) h

theorem Side.critical (s : H.Side X S) (sx : S ⊆ X) (crit : H.Critical X) :
    H.Critical S := by
  intro v vs
  have ep : H.Side (X.erase v) (S.erase v) := by
    intro x m y n h
    exact mem_erase.mpr ⟨(mem_erase.mp n).1,s x (mem_of_mem_erase m) y (mem_of_mem_erase n) h⟩
  have eq : X.erase v \ S.erase v = X \ S := by
    ext j
    by_cases e : j = v <;> simp [e,vs]
  have a := crit v (sx vs)
  rw [s.add sx,ep.add (erase_subset_erase _ sx),eq] at a
  omega

/-- A whole connected component with excess over half. -/
structure Wing (H : Family V) (X C : Finset V) : Prop where
  sub : C ⊆ X
  nonempty : C.Nonempty
  side : H.Side X C
  conn : H.Linked C
  excess : C.card < 2 * H.cost C

theorem wing_exists (crit : H.Critical X) (heavy : X.card < 2 * H.cost X) :
    ∃ C, H.Wing X C := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have ne : X.Nonempty := by
      by_contra! h
      subst X
      have b := (H.all_single ∅).le
      simp at b
      simp [b] at heavy
    by_cases conn : H.Linked X
    · exact ⟨X,Subset.rfl,ne,fun _ _ _ y _ => y,conn,heavy⟩
    unfold Linked at conn
    push Not at conn
    obtain ⟨U,sub,m,t,e⟩ := conn
    have j := t.add sub
    have k := card_sdiff_of_subset sub
    have := card_le_card sub
    by_cases large : U.card < 2 * H.cost U
    · obtain ⟨C,w⟩ := ih _ ⟨sub,fun u => e (Subset.antisymm sub u)⟩ (t.critical sub crit) large
      exact ⟨C, w.sub.trans sub, w.nonempty, t.trans w.side w.sub,w.conn,w.excess⟩
    have ss : X \ U ⊂ X := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨u,a⟩ := m
      exact fun h => (mem_sdiff.mp (h (sub a))).2 a
    obtain ⟨C,w⟩ := ih _ ss (t.sdiff.critical sdiff_subset crit) (by omega)
    exact ⟨C,w.sub.trans sdiff_subset,w.nonempty,t.sdiff.trans w.side w.sub,w.conn,w.excess⟩

theorem two_wings (crit : H.Critical X) (h : X.card + 2 ≤ 2 * H.cost X) :
    ∃ C D, H.Wing X C ∧ H.Wing X D ∧ Disjoint C D := by
  obtain ⟨C,c⟩ := wing_exists crit (by omega)
  have ca := c.side.add c.sub
  have cb := (c.side.critical c.sub crit).bound c.conn c.nonempty
  have cs := card_sdiff_of_subset c.sub
  have := card_le_card c.sub
  have t := c.side.sdiff
  obtain ⟨D,d⟩ := wing_exists (t.critical sdiff_subset crit) (by omega)
  exact ⟨C,D,c,⟨d.sub.trans sdiff_subset,d.nonempty,t.trans d.side d.sub,d.conn,d.excess⟩,
    disjoint_sdiff_self_right.mono_right d.sub⟩

theorem Linked.absorb (a : H.Linked C) (cs : C ⊆ S) (b : H.Side S T)
    (x : V) (xc : x ∈ C) (xt : x ∈ T) : C ⊆ T := by
  have e : C ∩ T = C := by
    refine a _ inter_subset_left ⟨x,mem_inter.mpr ⟨xc,xt⟩⟩ ?_
    intro i h j v k
    exact mem_inter.mpr ⟨v,b i (mem_inter.mp h).2 j (cs v) k⟩
  exact (inter_eq_left.mp e)

theorem Wing.eq_or_disjoint (a : H.Wing X C) (b : H.Wing X D) :
    C = D ∨ Disjoint C D := by
  by_cases h : Disjoint C D
  · exact Or.inr h
  obtain ⟨v,u,w⟩ := not_disjoint_iff.mp h
  exact Or.inl (Subset.antisymm (a.conn.absorb a.sub b.side _ u w)
    (b.conn.absorb b.sub a.side _ w u))

/-- Each efficient deletion costs more than a quarter of its order. -/
structure Tight (H : Family V) (X : Finset V) : Prop where
  conn : H.Linked X
  eq : 2 * H.cost X = X.card + 1
  drop : ∀ S ⊆ X, S.Nonempty → S.card + 4 * H.cost (X \ S) < 4 * H.cost X

theorem drop_single {Y : Finset V} (v : V) (u : v ∈ Y) :
    H.cost Y ≤ H.cost (Y.erase v) + 1 := by
  have b := H.cost_split (singleton_subset_iff.mpr u)
  have c := (one (singleton_nonempty v) (H.single v)).le
  rw [sdiff_singleton_eq_erase] at b
  rw [card_singleton] at c
  omega

theorem critical_of_drop (d : ∀ S ⊆ X, S.Nonempty →
    S.card + 4 * H.cost (X \ S) < 4 * H.cost X) : H.Critical X := by
  intro v h
  have a := d {v} (singleton_subset_iff.mpr h) (singleton_nonempty _)
  rw [sdiff_singleton_eq_erase] at a
  have := drop_single (H := H) v h
  omega

theorem Tight.critical (h : H.Tight X) : H.Critical X := critical_of_drop h.drop

theorem small_of_drop (d : ∀ R ⊆ X, R.Nonempty →
    R.card + 4 * H.cost (X \ R) < 4 * H.cost X) (s : S ⊆ X) (m : H.ok S) : S.card ≤ 3 := by
  by_cases b : S.Nonempty
  · have a := (one b m).le
    rw [card_singleton] at a
    have := d S s b
    have := H.cost_split s
    omega
  simp [not_nonempty_iff_eq_empty.mp b]

theorem Tight.small (h : H.Tight X) (s : S ⊆ X) (m : H.ok S) : S.card ≤ 3 :=
  small_of_drop h.drop s m

structure Triple (H : Family V) (X T : Finset V) : Prop where
  sub : T ⊆ X
  size : T.card = 3
  ok : H.ok T

theorem Triple.ne (t : H.Triple X T) : T.Nonempty :=
  card_pos.mp (by rw [t.size]; decide)

theorem Triple.critical (t : H.Triple X T) (h : H.Tight X) :
    H.Critical (X \ T) := by
  have b := (one t.ne t.ok).le
  rw [card_singleton] at b
  have j := H.cost_split t.sub
  have n := t.size
  intro v y
  obtain ⟨vx,vt⟩ := mem_sdiff.mp y
  have := h.drop _ (insert_subset vx t.sub) (insert_nonempty _ _)
  rw [card_insert_of_notMem vt,sdiff_insert] at this
  have := drop_single (H := H) v y
  omega

theorem Triple.wings (t : H.Triple X T) (h : H.Tight X) :
    ∃ C D, H.Wing (X \ T) C ∧ H.Wing (X \ T) D ∧ Disjoint C D := by
  have b := (one t.ne t.ok).le
  rw [card_singleton] at b
  have j := H.cost_split t.sub
  have n := t.size
  have e := h.eq
  have r := card_sdiff_of_subset t.sub
  have := card_le_card t.sub
  exact two_wings (t.critical h) (by omega)

/-- A point of the separator paired with a point of the component. -/
def Exit (P : Finset (Finset V)) (C : Finset V) (b : V) :=
  ∃ A ∈ P, b ∈ A ∧ ∃ x ∈ C, x ∈ A

theorem Wing.exit {P : Finset (Finset V)} (c : H.Wing (X \ T) C) (m : x ∈ T)
    (p : H.Parts (X.erase x) P) (pairs : ∀ A ∈ P, A.card = 2) :
    ∃ b ∈ T.erase x, Exit P C b := by
  by_contra! no
  have sx : C ⊆ X.erase x := by
    intro y hy
    obtain ⟨z,w⟩ := mem_sdiff.mp (c.sub hy)
    exact mem_erase.mpr ⟨by rintro rfl; exact w m,z⟩
  have cl : Closed P C := by
    intro A a y ya yc z za
    obtain ⟨zx,zs⟩ := mem_erase.mp (p.sub a za)
    have zt : z ∉ T := fun l => no z (mem_erase.mpr ⟨zx,l⟩) ⟨A,a,za,y,yc,ya⟩
    exact c.side y yc z (mem_sdiff.mpr ⟨zs,zt⟩)
      (H.down (insert_subset ya (singleton_subset_iff.mpr za)) (p.ok a))
  have q := p.restrict cl sx
  have eq := q.total
  rw [sum_congr rfl (g := fun _ => 2) (fun A a => pairs A (mem_inside.mp a).1),
    sum_const,smul_eq_mul] at eq
  have := c.excess
  have := q.le
  omega

theorem exits_separate {P : Finset (Finset V)}
    (a : H.Wing (X \ T) A) (b : H.Wing (X \ T) B) (d : Disjoint A B)
    (p : H.Parts Y P) (pairs : ∀ S ∈ P, S.card = 2)
    (u : x ∈ T) (s : Exit P A x) (r : Exit P B y) : x ≠ y := by
  rintro rfl
  obtain ⟨U,m,xu,i,ia,iu⟩ := s
  obtain ⟨W,n,xw,j,jb,jw⟩ := r
  obtain rfl := p.eq U m W n _ xu xw
  have ne : i ≠ j := fun e => disjoint_left.mp d ia (e.symm ▸ jb)
  have xi : x ≠ i := by rintro rfl; exact (mem_sdiff.mp (a.sub ia)).2 u
  have xj : x ≠ j := by rintro rfl; exact (mem_sdiff.mp (b.sub jb)).2 u
  have h := card_le_card (insert_subset xu (insert_subset iu (singleton_subset_iff.mpr jw)))
  simp [xi,xj,ne,pairs U m] at h

theorem Triple.limit (t : H.Triple X T) (h : H.Tight X)
    (a : H.Wing (X \ T) A) (b : H.Wing (X \ T) B) (c : H.Wing (X \ T) C)
    (ab : Disjoint A B) (ac : Disjoint A C) : B = C := by
  rcases b.eq_or_disjoint c with e|d
  · exact e
  obtain ⟨z,m⟩ := t.ne
  obtain ⟨P,p,g⟩ := h.critical.pairs h.conn h.eq (t.sub m)
  obtain ⟨x,u,v⟩ := a.exit m p g
  obtain ⟨y,i,j⟩ := b.exit m p g
  obtain ⟨w,k,l⟩ := c.exit m p g
  have xy := exits_separate a b ab p g (mem_of_mem_erase u) v j
  have xw := exits_separate a c ac p g (mem_of_mem_erase u) v l
  have yw := exits_separate b c d p g (mem_of_mem_erase i) j l
  have r := card_le_card (insert_subset u (insert_subset i (singleton_subset_iff.mpr k)))
  simp [xy,xw,yw,card_erase_of_mem m,t.size] at r

theorem Wing.neighbor (c : H.Wing (X \ T) C)
    (t : H.Triple X T) (h : H.Tight X) (v : V) (z : v ∈ T) :
    ∃ b ∈ T, b ≠ v ∧ ∃ u ∈ C, H.ok {u,b} := by
  obtain ⟨P,p,g⟩ := h.critical.pairs h.conn h.eq (t.sub z)
  obtain ⟨b,m,A,a,j,u,w,r⟩ := c.exit z p g
  exact ⟨b,mem_of_mem_erase m,(mem_erase.mp m).1,u,w,
    H.down (insert_subset r (singleton_subset_iff.mpr j)) (p.ok a)⟩

/-- A smallest heavy component inside a designated region. The witnessing
triple need not be the one that first separated the region. -/
structure EndPiece (H : Family V) (X C T : Finset V) : Prop where
  triple : H.Triple X T
  wing : H.Wing (X \ T) C
  minimal : ∀ U, H.Triple X U → ∀ A, H.Wing (X \ U) A → A ⊆ C → C ⊆ A

theorem end_inside (t : H.Triple X T) (w : H.Wing (X \ T) A) :
    ∃ C U, H.EndPiece X C U ∧ C ⊆ A := by
  let F := A.powerset.filter fun C => ∃ U, H.Triple X U ∧ H.Wing (X \ U) C
  have b : F.Nonempty := ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,T,t,w⟩⟩
  obtain ⟨C,m,k⟩ := exists_min_image F card b
  obtain ⟨s,U,u,v⟩ := mem_filter.mp m
  have cs := mem_powerset.mp s
  refine ⟨C,U,⟨u,v,?_⟩,cs⟩
  intro R r D d dc
  have l := k D (mem_filter.mpr ⟨mem_powerset.mpr (dc.trans cs),R,r,d⟩)
  exact (eq_of_subset_of_card_le dc l).symm.subset

theorem EndPiece.exterior (e : H.EndPiece X C T)
    (h : H.Tight X) (d : H.Wing (X \ T) D) (cd : Disjoint C D)
    (u : H.Triple X U) (x : V) (xc : x ∈ C) (xu : x ∈ U) :
    H.Wing (X \ U) D ∧ Disjoint D T := by
  obtain ⟨A,B,a,b,dis⟩ := u.wings h
  have find : ∃ W, H.Wing (X \ U) W ∧ Disjoint W T := by
    by_cases m : Disjoint A T
    · exact ⟨A,a,m⟩
    obtain ⟨i,ia,it⟩ := not_disjoint_iff.mp m
    refine ⟨B,b,disjoint_left.mpr ?_⟩
    intro j jb jt
    have ij := H.down (insert_subset it (singleton_subset_iff.mpr jt)) e.triple.ok
    exact disjoint_left.mp dis (a.side i ia j (b.sub jb) ij) jb
  obtain ⟨W,w,wt⟩ := find
  have s : W ⊆ X \ T := fun z zt => mem_sdiff.mpr
    ⟨(mem_sdiff.mp (w.sub zt)).1,disjoint_left.mp wt zt⟩
  have cw : Disjoint C W := by
    refine disjoint_left.mpr ?_
    intro y yc yw
    have z := w.conn.absorb s e.wing.side y yw yc
    exact (mem_sdiff.mp (w.sub (e.minimal U u W w z xc))).2 xu
  have f : H.Wing (X \ T) W := by
    refine ⟨s,w.nonempty,?_,w.conn,w.excess⟩
    intro i iw j jm ij
    have jx := (mem_sdiff.mp jm).1
    have ju : j ∉ U := by
      intro ju
      have xcj := H.down (insert_subset xu (singleton_subset_iff.mpr ju)) u.ok
      have jc := e.wing.side _ xc _ jm xcj
      have ji : H.ok {j,i} := by rwa [pair_comm]
      exact disjoint_left.mp cw (e.wing.side _ jc _ (s iw) ji) iw
    exact w.side i iw j (mem_sdiff.mpr ⟨jx,ju⟩) ij
  obtain rfl := e.triple.limit h e.wing d f cd cw
  exact ⟨w,wt⟩

theorem EndPiece.gateway (e : H.EndPiece X C T) (h : H.Tight X) :
    ∃ b ∈ T, ∀ U, H.Triple X U → (U ∩ C).Nonempty → b ∈ U ∧ (U ∩ C).card = 1 := by
  have other : ∃ D, H.Wing (X \ T) D ∧ Disjoint C D := by
    obtain ⟨A,B,a,b,d⟩ := e.triple.wings h
    rcases e.wing.eq_or_disjoint a with rfl|m
    · exact ⟨B,b,d⟩
    exact ⟨A,a,m⟩
  obtain ⟨D,d,cd⟩ := other
  obtain ⟨v,vt⟩ := e.triple.ne
  obtain ⟨b,bt,_,y,yd,yb⟩ := d.neighbor e.triple h _ vt
  obtain ⟨a,amt,ab,z,zd,za⟩ := d.neighbor e.triple h _ bt
  refine ⟨b,bt,?_⟩
  intro U u m
  obtain ⟨x,j⟩ := m
  obtain ⟨xu,xc⟩ := mem_inter.mp j
  obtain ⟨du,dt⟩ := e.exterior h d cd u x xc xu
  have into {i j : V} (it : i ∈ T) (jd : j ∈ D) (p : H.ok {j,i}) : i ∈ U := by
    by_contra n
    exact disjoint_left.mp dt (du.side j jd i (mem_sdiff.mpr ⟨e.triple.sub it,n⟩) p) it
  have bu := into bt yd yb
  have au := into amt zd za
  have ax : a ≠ x := by rintro rfl; exact (mem_sdiff.mp (e.wing.sub xc)).2 amt
  have bx : b ≠ x := by rintro rfl; exact (mem_sdiff.mp (e.wing.sub xc)).2 bt
  have eq : ({a,b,x} : Finset V) = U := by
    refine eq_of_subset_of_card_le (insert_subset au
      (insert_subset bu (singleton_subset_iff.mpr xu))) ?_
    simp [ab,ax,bx,u.size]
  have ac : a ∉ C := fun r => (mem_sdiff.mp (e.wing.sub r)).2 amt
  have bc : b ∉ C := fun r => (mem_sdiff.mp (e.wing.sub r)).2 bt
  refine ⟨bu,card_eq_one.mpr ⟨x,?_⟩⟩
  rw [← eq]
  ext i
  simp only [mem_inter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨rfl|rfl|rfl,m⟩
    · exact (ac m).elim
    · exact (bc m).elim
    · rfl
  rintro rfl
  exact ⟨Or.inr (Or.inr rfl),xc⟩

/-- Two end regions, with no allowed pair from one to the other. -/
theorem Triple.ends (t : H.Triple X T) (h : H.Tight X) :
    ∃ C D A B, H.EndPiece X C A ∧ H.EndPiece X D B ∧
      ∀ i ∈ C, ∀ j ∈ D, ¬ H.ok {i,j} := by
  obtain ⟨U,W,u,w,d⟩ := t.wings h
  obtain ⟨C,A,c,e⟩ := end_inside t u
  obtain ⟨D,B,f,g⟩ := end_inside t w
  refine ⟨C,D,A,B,c,f,?_⟩
  intro i m j n p
  exact disjoint_left.mp d (u.side _ (e m) _ (w.sub (g n)) p) (g n)

end
end CoverRound.Family

/-!
# Counting fractional cover incidences

The mass on a restriction counts each column meeting it just once.
A pair can split its excess above a third between the two orientations.
-/

namespace CoverRound
open Family Finset
open scoped Classical
noncomputable section

structure Weights (V I : Type*) where
  cols : Finset I
  row : I → Finset V
  val : I → ℝ
  pos : ∀ i ∈ cols, 0 ≤ val i

namespace Weights

variable {V I : Type*} (w : Weights V I)
  {H : Family V} {X C T D S Y : Finset V} {x y : V} {i : I}

/-- The trace of column i on the current set. -/
def face (X : Finset V) (i : I) := X ∩ w.row i

def pay (X : Finset V) (i : I) : ℝ := if (w.face X i).Nonempty then w.val i else 0

def mass (X : Finset V) := ∑ i ∈ w.cols, w.pay X i

def deg (x : V) := ∑ i ∈ w.cols, if x ∈ w.row i then w.val i else 0

def joint (x y : V) :=
  ∑ i ∈ w.cols, if x ∈ w.row i ∧ y ∈ w.row i then w.val i else 0

def fee (x y : V) : ℝ :=
  if x = y then 0 else max 0 (w.joint x y - 1/3) / 2

def extra (X : Finset V) := ∑ x ∈ X, ∑ y ∈ X, w.fee x y

def Hits (H : Family V) := ∀ i ∈ w.cols, H.ok (w.row i)

def Enough (X : Finset V) := ∀ x ∈ X, 1 ≤ w.deg x

theorem face_sub (h : S ⊆ X) (i : I) : w.face S i ⊆ w.face X i :=
  inter_subset_inter h Subset.rfl

theorem enough_sub (e : w.Enough X) (h : S ⊆ X) : w.Enough S :=
  fun _ a => e _ (h a)

theorem fee_nn (x y : V) : 0 ≤ w.fee x y := by
  unfold fee
  split <;> positivity

theorem fee_bound (d : x ≠ y) : w.joint x y ≤ 1/3 + w.fee x y + w.fee y x := by
  have s : w.joint y x = w.joint x y := by simp only [joint,and_comm]
  rw [fee,fee,ite_eq_right d,ite_eq_right d.symm,s]
  linarith [le_max_right (0:ℝ) (w.joint x y-1/3)]

theorem fee_eq_zero (h : w.Hits H) (n : ¬H.ok {x,y}) :
    w.fee x y = 0 := by
  have z : w.joint x y = 0 := by
    refine sum_eq_zero ?_
    intro i m
    split
    · next g => exact (n (H.down (insert_subset g.1 (singleton_subset_iff.mpr g.2))
        (h _ m))).elim
    · rfl
  simp [fee,z]

theorem pay_nn (h : i ∈ w.cols) (X : Finset V) : 0 ≤ w.pay X i := by
  unfold pay
  split
  · exact w.pos i h
  · exact le_rfl

theorem mass_le (s : S ⊆ X) : w.mass S ≤ w.mass X := by
  refine sum_le_sum ?_
  intro i h
  by_cases n : (w.face S i).Nonempty
  · simp [pay,n,n.mono (w.face_sub s i)]
  simpa [pay,n] using w.pay_nn h X

theorem extra_nn (X : Finset V) : 0 ≤ w.extra X :=
  sum_nonneg (fun x _ => sum_nonneg (fun y _ => w.fee_nn x y))

theorem extra_le (s : S ⊆ X) : w.extra S ≤ w.extra X := by
  have l : w.extra S ≤ ∑ x ∈ S, ∑ y ∈ X, w.fee x y :=
    sum_le_sum (fun x _ => sum_le_sum_of_subset_of_nonneg s (fun y _ _ => w.fee_nn x y))
  exact l.trans (sum_le_sum_of_subset_of_nonneg s
    (fun x _ _ => sum_nonneg (fun y _ => w.fee_nn x y)))

theorem extra_split (s : S ⊆ X) :
    w.extra S + w.extra (X \ S) ≤ w.extra X := by
  have f (T : Finset V) (u : T ⊆ X) :
      w.extra T ≤ ∑ x ∈ T, ∑ y ∈ X, w.fee x y :=
    sum_le_sum (fun x _ => sum_le_sum_of_subset_of_nonneg u (fun y _ _ => w.fee_nn x y))
  apply (add_le_add (f _ s) (f _ sdiff_subset)).trans
  rw [← sum_union disjoint_sdiff_self_right,union_sdiff_of_subset s]
  exact le_rfl

theorem face_closed (h : w.Hits H) (c : H.Side X S) (m : i ∈ w.cols)
    (n : (w.face S i).Nonempty) : w.face X i ⊆ S := by
  obtain ⟨v,j⟩ := n
  obtain ⟨vs,vr⟩ := mem_inter.mp j
  intro u g
  obtain ⟨ux,ur⟩ := mem_inter.mp g
  exact c v vs u ux (H.down (insert_subset vr (singleton_subset_iff.mpr ur)) (h i m))

theorem mass_split (h : w.Hits H) (c : H.Side X S) (s : S ⊆ X) :
    w.mass S + w.mass (X \ S) ≤ w.mass X := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro i m
  by_cases n : (w.face S i).Nonempty
  · have nn : ¬ (w.face (X \ S) i).Nonempty := by
      rintro ⟨v,f⟩
      exact (mem_sdiff.mp (mem_inter.mp f).1).2
        (w.face_closed h c m n (w.face_sub sdiff_subset i f))
    simp [pay,n,nn,n.mono (w.face_sub s _)]
  by_cases r : (w.face (X \ S) i).Nonempty
  · simp [pay,n,r,r.mono (w.face_sub sdiff_subset _)]
  simpa [pay,n,r] using w.pay_nn m X

theorem sum_rows (X : Finset V) :
    ∑ x ∈ X, w.deg x = ∑ i ∈ w.cols, ((w.face X i).card : ℝ) * w.val i := by
  unfold deg
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  have h : X.filter (· ∈ w.row i) = w.face X i := by ext; simp [face]
  rw [← sum_filter,h,sum_const,nsmul_eq_mul]

theorem sum_joint (x : V) (S : Finset V) :
    ∑ y ∈ S, w.joint x y =
      ∑ i ∈ w.cols, if x ∈ w.row i then ((w.face S i).card : ℝ) * w.val i else 0 := by
  unfold joint
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  by_cases r : x ∈ w.row i
  · have h : S.filter (· ∈ w.row i) = w.face S i := by ext; simp [face]
    simp only [r,true_and,ite_true]
    rw [← sum_filter,h,sum_const,nsmul_eq_mul]
  simp [r]

theorem double_joint (X : Finset V) :
    ∑ x ∈ X, ∑ y ∈ X, w.joint x y =
      ∑ i ∈ w.cols, ((w.face X i).card : ℝ) ^ 2 * w.val i := by
  simp_rw [w.sum_joint]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  have h : X.filter (· ∈ w.row i) = w.face X i := by ext; simp [face]
  rw [← sum_filter,h,sum_const,nsmul_eq_mul,← mul_assoc,sq]

theorem degree_sum (e : w.Enough X) : (X.card : ℝ) ≤ ∑ x ∈ X, w.deg x := by
  simpa using sum_le_sum (f := fun _ => (1:ℝ)) e

theorem total_bound {k : ℕ} (e : w.Enough X)
    (cap : ∀ i ∈ w.cols, (w.face X i).card ≤ k) :
    (X.card : ℝ) ≤ k * w.mass X := by
  apply (w.degree_sum e).trans
  rw [w.sum_rows,mass,mul_sum]
  refine sum_le_sum ?_
  intro i m
  by_cases n : (w.face X i).Nonempty
  · rw [pay,ite_eq_left n]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap i m) (w.pos i m)
  simp [not_nonempty_iff_eq_empty.mp n,pay]

theorem joint_upper (X : Finset V) :
    (∑ x ∈ X, ∑ y ∈ X, w.joint x y) ≤
    (∑ x ∈ X, w.deg x) + (X.card : ℝ) * (X.card-1:ℝ)/3 + 2*w.extra X := by
  have r (x : V) (m : x ∈ X) :
      (∑ y ∈ X, w.joint x y) ≤
       w.deg x + ((X.card:ℝ)-1)/3 + (∑ y ∈ X, w.fee x y) + (∑ y ∈ X, w.fee y x) := by
    have j : (∑ y ∈ X,w.joint x y) ≤
        ∑ y ∈ X, ((if y = x then w.deg x else 1/3) + w.fee x y + w.fee y x) := by
      refine sum_le_sum ?_
      intro y _
      by_cases l : x = y
      · subst y
        simp [fee,joint,deg]
      simpa [Ne.symm l] using w.fee_bound l
    have g : (∑ y ∈ X,if y = x then w.deg x else (1:ℝ)/3)
        = w.deg x + ((X.card:ℝ)-1)/3 := by
      rw [← add_sum_erase _ _ m]
      simp only [ite_true]
      rw [sum_congr rfl (g := fun _ => (1:ℝ)/3)
        (fun y hy => ite_eq_right (mem_erase.mp hy).1),sum_const,nsmul_eq_mul,
        card_erase_of_mem m,Nat.cast_sub (card_pos.mpr ⟨x,m⟩),Nat.cast_one]
      ring
    rwa [sum_add_distrib,sum_add_distrib,g] at j
  have b := sum_le_sum r
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    sum_comm (s := X) (t := X) (f := fun x y => w.fee y x)] at b
  unfold extra
  linarith

theorem three (e : w.Enough X) (n : X.card = 3)
    (cap : ∀ i ∈ w.cols, (w.face X i).card ≤ 2) :
    5 ≤ 3 * w.mass X + w.extra X := by
  have f := w.degree_sum e
  have r := w.total_bound e cap
  have b := w.joint_upper X
  have c : 3 * (∑ x ∈ X, w.deg x) ≤
      (∑ x ∈ X, ∑ y ∈ X, w.joint x y) + 2 * w.mass X := by
    rw [w.sum_rows,w.double_joint,mass,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum ?_
    intro i m
    have k := cap i m
    have a := w.pos i m
    by_cases b : (w.face X i).Nonempty
    · have t := card_pos.mpr b
      rw [pay,ite_eq_left b]
      rcases (show (w.face X i).card = 1 ∨ (w.face X i).card = 2 by omega) with l|l <;>
        rw [l] <;> push_cast <;> linarith
    simp [pay,not_nonempty_iff_eq_empty.mp b]
  rw [n] at f r b
  push_cast at f r b
  linarith

def loss (X : Finset V) (i : I) :=
  3 * w.pay X i - ((w.face X i).card:ℝ)*w.val i

def surplus (X : Finset V) := ∑ x ∈ X, (w.deg x - 1)

theorem surplus_nn (e : w.Enough X) : 0 ≤ w.surplus X :=
  sum_nonneg fun x m => sub_nonneg.mpr (e x m)

theorem loss_nn (h : w.Hits H) (k : H.Tight X) (m : i ∈ w.cols) :
    0 ≤ w.loss X i := by
  unfold loss
  have l := k.small (S := w.face X i) inter_subset_left (H.down inter_subset_right (h i m))
  by_cases n : (w.face X i).Nonempty
  · rw [pay,ite_eq_left n]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (w.pos _ m))
  simp [not_nonempty_iff_eq_empty.mp n,pay]

theorem account (X : Finset V) :
    (∑ i ∈ w.cols, w.loss X i) + w.surplus X = 3*w.mass X - X.card := by
  unfold loss surplus mass
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,w.sum_rows,sum_const,nsmul_eq_mul]
  ring

def bill (X C : Finset V) (i : I) :=
  if (w.face C i).Nonempty then w.loss X i else 0

def toll (C : Finset V) (x y : V) :=
  if x ∈ C ∨ y ∈ C then w.fee x y else 0

def reserve (X C : Finset V) :=
  (∑ i ∈ w.cols, w.bill X C i) + (∑ x ∈ X, ∑ y ∈ X, w.toll C x y) + w.surplus X/2

theorem toll_nn (C : Finset V) (x y : V) : 0 ≤ w.toll C x y := by
  unfold toll
  split
  · exact w.fee_nn _ _
  · exact le_rfl

theorem reserve_add (h : w.Hits H) (k : H.Tight X)
    (sep : ∀ x ∈ C, ∀ y ∈ D, ¬H.ok {x,y}) :
    w.reserve X C + w.reserve X D ≤ 3*w.mass X - X.card + w.extra X := by
  have a : (∑ i ∈ w.cols, w.bill X C i) + (∑ i ∈ w.cols, w.bill X D i) ≤
      ∑ i ∈ w.cols, w.loss X i := by
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro i m
    have b : ¬ ((w.face C i).Nonempty ∧ (w.face D i).Nonempty) := by
      rintro ⟨⟨x,l⟩,⟨y,r⟩⟩
      obtain ⟨xc,s⟩ := mem_inter.mp l
      obtain ⟨yd,t⟩ := mem_inter.mp r
      exact sep x xc y yd (H.down (insert_subset s (singleton_subset_iff.mpr t)) (h i m))
    have := w.loss_nn h k m
    unfold bill
    split_ifs with u t
    · exact (b ⟨u,t⟩).elim
    all_goals linarith
  have b : (∑ x ∈ X, ∑ y ∈ X, w.toll C x y) +
      (∑ x ∈ X, ∑ y ∈ X, w.toll D x y) ≤ w.extra X := by
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro x _
    rw [← sum_add_distrib]
    refine sum_le_sum ?_
    intro y _
    have both (u : x ∈ C ∨ y ∈ C) (t : x ∈ D ∨ y ∈ D) : w.fee x y = 0 := by
      rcases u with u|u <;> rcases t with t|t
      · exact (sep x u x t (by simpa using H.single x)).elim
      · exact w.fee_eq_zero h (sep _ u _ t)
      · exact w.fee_eq_zero h (fun j => sep _ u _ t (by rwa [pair_comm]))
      · exact (sep y u y t (by simpa using H.single y)).elim
    unfold toll
    have := w.fee_nn x y
    split_ifs with u t
    · simp [both u t]
    all_goals linarith
  unfold reserve
  linarith [w.account X]

theorem star_toll (vx : x ∈ X) (s : T ⊆ X) (xt : x ∉ T) :
    (∑ y ∈ T, w.fee x y) + (∑ y ∈ T, w.fee y x) ≤
    ∑ u ∈ X, ∑ y ∈ X, w.toll {x} u y := by
  rw [← add_sum_erase X _ vx]
  apply add_le_add
  · have f := sum_le_sum_of_subset_of_nonneg s (f := w.fee x) (fun j _ _ => w.fee_nn x j)
    simpa [toll] using f
  have t : T ⊆ X.erase x := by
    intro y m
    exact mem_erase.mpr ⟨by rintro rfl; exact xt m,s m⟩
  apply (sum_le_sum_of_subset_of_nonneg t (f := fun y => w.fee y x)
    (fun j _ _ => w.fee_nn j x)).trans
  refine sum_le_sum ?_
  intro y _
  have f := single_le_sum (f := w.toll {x} y)
    (fun j _ => w.toll_nn {x} y j) vx
  simpa [toll] using f

theorem singleton_charge (h : w.Hits H) (g : H.EndPiece X {x} T) (e : w.Enough X) :
    1 ≤ w.reserve X {x} := by
  obtain ⟨xx,xt⟩ := mem_sdiff.mp (g.wing.sub (mem_singleton_self x))
  have f : (∑ i ∈ w.cols, w.bill X {x} i) + (∑ y ∈ T, w.joint x y) = 2 * w.deg x := by
    rw [w.sum_joint,← sum_add_distrib,deg,mul_sum]
    refine sum_congr rfl ?_
    intro i m
    by_cases u : x ∈ w.row i
    · have sub : w.face X i = insert x (w.face T i) := by
        ext y
        simp only [face,mem_insert,mem_inter]
        constructor
        · rintro ⟨yx,yr⟩
          by_cases yt : y ∈ T
          · exact Or.inr ⟨yt,yr⟩
          exact Or.inl (mem_singleton.mp (g.wing.side _ (mem_singleton_self x) _
            (mem_sdiff.mpr ⟨yx,yt⟩) (H.down (insert_subset u (singleton_subset_iff.mpr yr)) (h i m))))
        · rintro (rfl|⟨l,r⟩)
          · exact ⟨xx,u⟩
          exact ⟨g.triple.sub l,r⟩
      have n : (w.face {x} i).Nonempty := ⟨x,mem_inter.mpr ⟨mem_singleton_self _,u⟩⟩
      have v : x ∉ w.face T i := fun r => xt (mem_inter.mp r).1
      rw [bill,ite_eq_left n,loss,pay,sub,ite_eq_left (insert_nonempty _ _),
        card_insert_of_notMem v,ite_eq_left u,ite_eq_left u]
      push_cast
      ring
    have n : ¬(w.face {x} i).Nonempty := by
      rintro ⟨y,t⟩
      obtain ⟨a,b⟩ := mem_inter.mp t
      obtain rfl := mem_singleton.mp a
      exact u b
    simp [bill,n,u]
  have b : (∑ y ∈ T, w.joint x y) ≤
      (∑ y ∈ T, ((1:ℝ)/3 + w.fee x y + w.fee y x)) := by
    exact sum_le_sum (fun y yt => w.fee_bound (by rintro rfl; exact xt yt))
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,g.triple.size] at b
  push_cast at b
  unfold reserve
  linarith [e x xx,w.surplus_nn e,w.star_toll xx g.triple.sub xt]

theorem piece_charge (h : w.Hits H) (k : H.Tight X)
    (g : H.EndPiece X C T) (e : w.Enough X) (large : 3 ≤ C.card) :
    1 ≤ w.reserve X C := by
  obtain ⟨b,bt,f⟩ := g.gateway k
  have cx : C ⊆ X := g.wing.sub.trans sdiff_subset
  have price : (∑ x ∈ C,w.deg x) ≤
      2 * (∑ i ∈ w.cols, w.bill X C i) + w.deg b := by
    rw [w.sum_rows,deg,mul_sum,← sum_add_distrib]
    refine sum_le_sum ?_
    intro i m
    have u := w.pos i m
    have safe : 0 ≤ if b ∈ w.row i then w.val i else 0 := by split <;> positivity
    by_cases n : (w.face C i).Nonempty
    · have nx := n.mono (w.face_sub cx i)
      have v := H.down (inter_subset_right (s₁ := X)) (h i m)
      have t := k.small inter_subset_left v
      change (w.face X i).card ≤ 3 at t
      rw [bill,ite_eq_left n]
      by_cases j : (w.face X i).card = 3
      · have a : w.face X i ∩ C = w.face C i := by
          ext y
          simp only [face,mem_inter]
          exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨cx z.1,z.2⟩,z.1⟩⟩
        obtain ⟨bi,r⟩ := f (w.face X i) ⟨inter_subset_left,j,v⟩ (a.symm ▸ n)
        rw [a] at r
        rw [r,ite_eq_left (mem_inter.mp bi).2]
        push_cast
        linarith [w.loss_nn h k m]
      have q := card_le_card (w.face_sub cx i)
      have ct : ((w.face X i).card : ℝ) ≤ 2 := by
        exact_mod_cast (show (w.face X i).card ≤ 2 by omega)
      have rt : ((w.face C i).card : ℝ) ≤ 2 := by
        exact_mod_cast (show (w.face C i).card ≤ 2 by omega)
      rw [loss,pay,ite_eq_left nx]
      linarith [mul_le_mul_of_nonneg_right ct u,mul_le_mul_of_nonneg_right rt u]
    rw [bill,ite_eq_right n,not_nonempty_iff_eq_empty.mp n,card_empty,
      Nat.cast_zero,zero_mul,mul_zero,zero_add]
    exact safe
  have q := w.degree_sum (w.enough_sub e cx)
  have bs : w.deg b - 1 ≤ w.surplus X :=
    single_le_sum (f := fun x => w.deg x-1) (fun x m => sub_nonneg.mpr (e x m))
      (g.triple.sub bt)
  have a : (3:ℝ) ≤ C.card := by exact_mod_cast large
  have r : 0 ≤ ∑ x ∈ X, ∑ y ∈ X, w.toll C x y :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => w.toll_nn _ x y
  unfold reserve
  linarith

theorem reserve_one (h : w.Hits H) (k : H.Tight X)
    (g : H.EndPiece X C T) (e : w.Enough X) : 1 ≤ w.reserve X C := by
  have c := g.triple.critical k
  have a := (g.wing.side.critical g.wing.sub c).bound g.wing.conn g.wing.nonempty
  have b := g.wing.excess
  by_cases l : 3 ≤ C.card
  · exact w.piece_charge h k g e l
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show C.card = 1 by omega)
  exact w.singleton_charge h g e

theorem tight_inequality (h : w.Hits H) (k : H.Tight X) (e : w.Enough X) :
    4 * (H.cost X : ℝ) ≤ X.card + 3*w.mass X + w.extra X := by
  have eq : 2 * (H.cost X : ℝ) = X.card + 1 := by exact_mod_cast k.eq
  by_cases u : ∃ T, H.Triple X T
  · obtain ⟨T,t⟩ := u
    obtain ⟨C,D,A,B,c,d,sep⟩ := t.ends k
    linarith [w.reserve_one h k c e,w.reserve_one h k d e,w.reserve_add h k sep]
  have cap : ∀ i ∈ w.cols, (w.face X i).card ≤ 2 := by
    intro i m
    have f : H.ok (w.face X i) := H.down inter_subset_right (h i m)
    have a := k.small (S := w.face X i) inter_subset_left f
    exact Nat.le_of_lt_succ (lt_of_le_of_ne a fun n => u ⟨_,inter_subset_left,n,f⟩)
  have nn := w.extra_nn X
  by_cases n : 4 ≤ X.card
  · have r := w.total_bound e cap
    have v : (4:ℝ) ≤ X.card := by exact_mod_cast n
    push_cast at r
    linarith
  have z := k.eq
  rcases (show X.card = 1 ∨ X.card = 3 by omega) with m|m
  · have a := w.total_bound (k := 1) e (fun i _ =>
      (card_le_card (show w.face X i ⊆ X from inter_subset_left)).trans m.le)
    rw [m] at a eq ⊢
    push_cast at a eq ⊢
    linarith
  have b := w.three e m cap
  rw [m] at eq ⊢
  push_cast at eq ⊢
  linarith

theorem rounding (h : w.Hits H) (e : w.Enough X) :
    4 * (H.cost X : ℝ) ≤ X.card + 3*w.mass X + w.extra X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have a := w.extra_nn X
    have b : 0 ≤ w.mass X := sum_nonneg (fun _ m => w.pay_nn m X)
    by_cases ne : X.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at ne
      subst X
      have z := (H.all_single ∅).le
      simp at z
      rw [z]
      push_cast
      linarith
    by_cases conn : H.Linked X
    swap
    · unfold Linked at conn
      push Not at conn
      obtain ⟨S,s,m,c,l⟩ := conn
      obtain ⟨x,xs⟩ := m
      have y := ih S ⟨s,fun j => l (Subset.antisymm s j)⟩ (w.enough_sub e s)
      have z := ih (X \ S) ⟨sdiff_subset, fun j => (mem_sdiff.mp (j (s xs))).2 xs⟩
        (w.enough_sub e sdiff_subset)
      have cnt : ((X \ S).card:ℝ) + S.card = X.card := by
        exact_mod_cast card_sdiff_add_card_eq_card s
      rw [c.add s,Nat.cast_add]
      linarith [w.mass_split h c s,w.extra_split s]
    by_contra! bad
    have dd : ∀ S ⊆ X, S.Nonempty → S.card + 4 * H.cost (X \ S) < 4 * H.cost X := by
      intro S s m
      obtain ⟨x,xs⟩ := m
      have r := ih (X \ S) ⟨sdiff_subset, fun j => (mem_sdiff.mp (j (s xs))).2 xs⟩
        (w.enough_sub e sdiff_subset)
      have cnt : ((X \ S).card:ℝ) + S.card = X.card := by
        exact_mod_cast card_sdiff_add_card_eq_card s
      have en : (S.card:ℝ) + 4 * H.cost (X \ S) < 4 * H.cost X := by
        linarith [w.mass_le (S := X \ S) sdiff_subset,w.extra_le (S := X \ S) sdiff_subset]
      exact_mod_cast en
    have cap : ∀ i ∈ w.cols, (w.face X i).card ≤ 3 := fun i m =>
      small_of_drop dd inter_subset_left (H.down inter_subset_right (h i m))
    have g := w.total_bound e cap
    push_cast at g
    have gr : (X.card : ℝ) < 2 * H.cost X := by linarith
    have r : X.card < 2 * H.cost X := by exact_mod_cast gr
    have := (critical_of_drop dd).bound conn ne
    exact bad.not_ge (w.tight_inequality h ⟨conn,by omega,dd⟩ e)

/-- Hereditary closure, with singletons allowed outside the ground set as well. -/
def system : Family V where
  ok S := S.card ≤ 1 ∨ ∃ i ∈ w.cols, S ⊆ w.row i
  single x := Or.inl (card_singleton x).le
  down := by
    intro A B s h
    rcases h with h|⟨i,m,l⟩
    · exact Or.inl ((card_le_card s).trans h)
    exact Or.inr ⟨i,m,s.trans l⟩

theorem hits_system : w.Hits w.system :=
  fun i m => Or.inr ⟨i,m,Subset.rfl⟩

theorem available (e : w.Enough X) (m : x ∈ X) : ∃ i ∈ w.cols, x ∈ w.row i := by
  by_contra! bad
  have zero : w.deg x = 0 := sum_eq_zero (fun i n => ite_eq_right (bad i n))
  exact (not_le.mpr (by linarith : w.deg x < 1)) (e x m)

theorem lift_block (e : w.Enough X) (a : S.Nonempty) (s : S ⊆ X)
    (c : w.system.ok S) : ∃ i ∈ w.cols, S ⊆ w.row i := by
  rcases c with r|r
  · obtain ⟨x,u⟩ := a
    obtain ⟨i,m,q⟩ := w.available e (s u)
    have k := card_le_one.mp r
    exact ⟨i,m,fun _ t => (k _ t _ u).symm ▸ q⟩
  exact r

theorem lift_parts (P : Finset (Finset V))
    (l : ∀ A ∈ P, ∃ i ∈ w.cols, A ⊆ w.row i) :
    ∃ D ⊆ w.cols, D.card ≤ P.card ∧ ∀ A ∈ P, ∃ i ∈ D, A ⊆ w.row i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp⟩
  | @insert A P h ih =>
    obtain ⟨D,m,f,g⟩ := ih (fun B b => l B (mem_insert_of_mem b))
    obtain ⟨i,u,r⟩ := l _ (mem_insert_self _ _)
    refine ⟨insert i D,insert_subset u m,?_,?_⟩
    · rw [card_insert_of_notMem h]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right f 1)
    intro B b
    rcases mem_insert.mp b with rfl|a
    · exact ⟨i,mem_insert_self _ _,r⟩
    obtain ⟨j,k,p⟩ := g B a
    exact ⟨j,mem_insert_of_mem k,p⟩

/-- A pair-corrected rounding inequality, with no rank restriction. -/
theorem cover (e : w.Enough X) :
    ∃ D ⊆ w.cols, (∀ x ∈ X, ∃ i ∈ D, x ∈ w.row i) ∧
      4 * (D.card:ℝ) ≤ X.card + 3*(∑ i ∈ w.cols, w.val i) + w.extra X := by
  obtain ⟨P,p⟩ := w.system.attain X
  obtain ⟨D,m,b,g⟩ := w.lift_parts P (fun _ a => w.lift_block e (p.ne a) (p.sub a) (p.ok a))
  refine ⟨D,m,?_,?_⟩
  · intro v vx
    obtain ⟨A,a,t⟩ := p.toParts.cover v vx
    obtain ⟨i,n,u⟩ := g A a
    exact ⟨i,n,u t⟩
  have r : w.mass X ≤ ∑ i ∈ w.cols, w.val i := by
    refine sum_le_sum ?_
    intro i a
    unfold pay
    split
    · exact le_rfl
    exact w.pos i a
  have j : (D.card:ℝ) ≤ w.system.cost X := by exact_mod_cast b.trans p.count.le
  linarith [w.rounding w.hits_system e]

end Weights
end
end CoverRound

theorem Conjectures.PaperProblems.FractionalCoverPairs : (by
  classical
  exact
    ∀ (V I : Type) (X : Finset V) (J : Finset I) (A : I → Finset V) (f : I → ℝ),
      let c := fun x y => ∑ i ∈ J, if x ∈ A i ∧ y ∈ A i then f i else 0
      (∀ i ∈ J, 0 ≤ f i) →
      (∀ x ∈ X, 1 ≤ ∑ i ∈ J, if x ∈ A i then f i else 0) →
      ∃ D ⊆ J, (∀ x ∈ X, ∃ i ∈ D, x ∈ A i) ∧
        4 * (D.card : ℝ) ≤ X.card + 3 * (∑ i ∈ J, f i) +
          ∑ x ∈ X, ∑ y ∈ X, if x = y then 0 else max 0 (c x y - 1/3) / 2) := by
  classical
  intro V I X J A f c pos rows
  exact (CoverRound.Weights.mk J A f pos).cover rows

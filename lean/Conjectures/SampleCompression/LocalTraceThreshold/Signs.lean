import Mathlib
import Conjectures.SampleCompression.LocalTraceThreshold.Descent

namespace PairMarks

open Finset
open scoped Classical

/-!
A literal is represented by the set of rows agreeing with it. For a
fixed pair A,B keep a third literal C if it occurs on A ∩ B and cannot
be refuted by replacing one endpoint with C in a strictly smaller
regular pair. Regular means some row misses both endpoints.
-/

variable {R : Type} {A B C : Set R}

def Test (A B C : Set R) : Prop :=
  (∃ r, r ∉ A ∧ r ∉ C) → A ∩ C ⊆ A ∩ B → A ∩ B ⊆ A ∩ C

def Possible (A B C : Set R) : Prop :=
  (∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C) ∧ Test A B C ∧ Test B A C

theorem Possible.symm (h : Possible A B C) : Possible B A C := by
  obtain ⟨⟨r,a,b,c⟩,x,y⟩ := h
  exact ⟨⟨r,b,a,c⟩,y,x⟩

/-- When both answers survive, either answer has a witness on each
neighbor of the key. This only needs one row opposite the key. -/
theorem flank (opp : ∃ r, r ∉ A ∧ r ∉ B)
    (yes : Possible A B C) (no : Possible A B Cᶜ) :
    ∃ r, r ∈ A ∧ r ∉ B ∧ r ∈ C := by
  by_contra! miss
  have fixed : ∀ r, r ∉ A → r ∈ C := by
    intro r h
    by_contra e
    have sub : A ∩ C ⊆ A ∩ B := by
      intro u hu
      exact ⟨hu.1,Classical.byContradiction fun h' => miss u hu.1 h' hu.2⟩
    obtain ⟨u,ua,ub,uc⟩ := no.1
    exact uc (yes.2.1 ⟨r,h,e⟩ sub ⟨ua,ub⟩).2
  obtain ⟨w,wa,wb⟩ := opp
  have sub : B ∩ Cᶜ ⊆ B ∩ A := by
    intro u hu
    exact ⟨hu.1,Classical.byContradiction fun ha => hu.2 (fixed u ha)⟩
  obtain ⟨u,ua,ub,uc⟩ := yes.1
  exact (no.2.2 ⟨w,wb,fun hn => hn (fixed w wa)⟩ sub ⟨ub,ua⟩).2 uc

/-- Surviving bits give six distinct words. -/
theorem both_flanks (opp : ∃ r, r ∉ A ∧ r ∉ B)
    (yes : Possible A B C) (no : Possible A B Cᶜ) :
    (∃ r, r ∈ A ∧ r ∉ B ∧ r ∈ C) ∧
    (∃ r, r ∈ A ∧ r ∉ B ∧ r ∉ C) ∧
    (∃ r, r ∉ A ∧ r ∈ B ∧ r ∈ C) ∧
    (∃ r, r ∉ A ∧ r ∈ B ∧ r ∉ C) := by
  have opp' : ∃ r, r ∉ B ∧ r ∉ A := by
    obtain ⟨r,ha,hb⟩ := opp
    exact ⟨r,hb,ha⟩
  obtain ⟨r,rb,ra,rc⟩ := flank opp' yes.symm no.symm
  obtain ⟨s,sb,sa,sc⟩ := flank opp' no.symm (by rw [compl_compl]; exact yes.symm)
  exact ⟨flank opp yes no,flank opp no (by rwa [compl_compl]),⟨r,ra,rb,rc⟩,⟨s,sa,sb,sc⟩⟩

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

variable {R : Type} {A B C D : Set R} {M : Set (Set R)}

/-- A literal survives the two substitutions and is not at the
exceptional position in a seven-word triple. -/
def Safe (A B C : Set R) : Prop := Possible A B C ∧ ¬ Seven A B C

theorem Test.up (h : Test A B D) (sub : D ⊆ C) : Test A B C := by
  rintro ⟨r,ha,hc⟩ hsub
  have lift : A ∩ D ⊆ A ∩ C := fun _ hd => ⟨hd.1,sub hd.2⟩
  exact (h ⟨r,ha,fun hd => hc (sub hd)⟩ (lift.trans hsub)).trans lift

/-- Whenever C is implied by a safe literal, it is safe as well.
This avoids having to complete the decoder's output to a row. -/
theorem Safe.up (h : Safe A B D) (sub : D ⊆ C) : Safe A B C := by
  obtain ⟨⟨⟨r,ha,hb,hd⟩,u,v⟩,notSeven⟩ := h
  refine ⟨⟨⟨r,ha,hb,sub hd⟩,u.up sub,v.up sub⟩,?_⟩
  rintro ⟨tr,_,_⟩
  have opp (r : R) (a : r ∉ A) (b : r ∉ B) : r ∉ D :=
    fun d => tr.opposite a b (sub d)
  obtain ⟨w,wa,wb,wc⟩ := tr.row000
  obtain ⟨i,ia,ib,ic⟩ := tr.row010
  obtain ⟨j,ja,jb,jc⟩ := tr.row100
  obtain ⟨t,ta,tb,tc⟩ := tr.row110
  have bad : t ∉ D := fun d => tc (sub d)
  apply notSeven
  have ax : ∃ p, p ∈ A ∧ p ∉ B ∧ p ∈ D := by
    by_contra! miss
    have narrow : A ∩ D ⊆ A ∩ B := fun _ e =>
      ⟨e.1,Classical.byContradiction fun b => miss _ e.1 b e.2⟩
    exact bad (u ⟨w,wa,opp w wa wb⟩ narrow ⟨ta,tb⟩).2
  refine ⟨⟨fun a b => opp _ a b,⟨w,wa,wb,fun d => wc (sub d)⟩,
    ⟨i,ia,ib,fun d => ic (sub d)⟩, ⟨j,ja,jb,fun d => jc (sub d)⟩,
    ⟨t,ta,tb,bad⟩,?_⟩,ax,⟨r,ha,hb,hd⟩⟩
  by_contra! miss
  have narrow : B ∩ D ⊆ B ∩ A := fun _ e =>
    ⟨e.1,Classical.byContradiction fun a => miss _ a e.1 e.2⟩
  exact bad (v ⟨w,wb,opp w wa wb⟩ narrow ⟨tb,ta⟩).2

/-- Full independence of three binary questions. -/
def Cube (A B C : Set R) : Prop :=
  ∀ a b c : Bool, ∃ r, (r ∈ A ↔ a = true) ∧ (r ∈ B ↔ b = true) ∧ (r ∈ C ↔ c = true)

/-- Both labels cannot be safe at a regular key in dimension two. -/
theorem incompatible (opp : ∃ r, r ∉ A ∧ r ∉ B)
    (yes : Safe A B C) (no : Safe A B Cᶜ) : Cube A B C := by
  obtain ⟨h101,h100,h011,h010⟩ := both_flanks opp yes.1 no.1
  have h111 := yes.1.1
  have h110 : ∃ r, r ∈ A ∧ r ∈ B ∧ r ∉ C := no.1.1
  have h001 : ∃ r, r ∉ A ∧ r ∉ B ∧ r ∈ C := by
    by_contra! miss
    obtain ⟨r,a,b⟩ := opp
    exact yes.2 ⟨⟨fun a b => miss _ a b,⟨r,a,b,miss r a b⟩,
      h010,h100,h110,h011⟩,h101,h111⟩
  have h000 : ∃ r, r ∉ A ∧ r ∉ B ∧ r ∉ C := by
    by_contra! miss
    obtain ⟨r,a,b⟩ := opp
    have off (u) (x : u ∉ A) (y : u ∉ B) : u ∉ Cᶜ := fun e => e (miss _ x y)
    apply no.2
    refine ⟨⟨fun x y => off _ x y,⟨r,a,b,off r a b⟩,?_,?_,?_,h010⟩,h100,h110⟩
    · simpa using h011
    · simpa using h101
    · simpa using h111
  intro a b c
  cases a <;> cases b <;> cases c <;> simp <;> assumption

/-- At a candidate, any observed minimal literal passes the two tests. -/
theorem Candidate.possible (h : Candidate M A B) (c : C ∈ M)
    (w : ∃ r, r ∈ A ∧ r ∈ B ∧ r ∈ C) : Possible A B C := by
  obtain ⟨a,b,_,sel⟩ := h
  refine ⟨w,?_,?_⟩
  · intro e sub
    by_cases eq : A = C
    · subst C
      exact fun _ h0 => ⟨h0.1,h0.1⟩
    exact sel _ a _ c ⟨eq,e⟩ sub
  · intro e sub
    by_cases eq : B = C
    · subst C
      exact fun _ h0 => ⟨h0.1,h0.1⟩
    rw [Set.inter_comm B A] at sub ⊢
    exact sel _ b _ c ⟨eq,e⟩ sub

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

variable {R : Type} {A B C : Set R} {M : Set (Set R)}

theorem Seven.swap (h : Seven A B C) : Seven B A C := by
  obtain ⟨t,p101,r,a,b,c⟩ := h
  obtain ⟨i,h1,h2,h3⟩ := t.row000
  obtain ⟨j,j1,j2,j3⟩ := t.row010
  obtain ⟨k,k1,k2,k3⟩ := t.row100
  obtain ⟨l,l1,l2,l3⟩ := t.row110
  obtain ⟨m,m1,m2,m3⟩ := t.row011
  obtain ⟨n,n1,n2,n3⟩ := p101
  exact ⟨⟨fun v u => t.opposite u v,⟨i,h2,h1,h3⟩,⟨k,k2,k1,k3⟩,
    ⟨j,j2,j1,j3⟩,⟨l,l2,l1,l3⟩,⟨n,n2,n1,n3⟩⟩,⟨m,m2,m1,m3⟩,⟨r,b,a,c⟩⟩

theorem Safe.swap (h : Safe A B C) : Safe B A C := ⟨h.1.symm,fun bad => h.2 bad.swap⟩

/-- A table is required to predict only the demanded literals. Comparable
inputs give a one-literal generator. On incomparable inputs without an
opposite row, flipping the first endpoint tells us the other minima. -/
def Demand (A B C : Set R) : Prop :=
  if A ⊆ B then A ⊆ C
  else if B ⊆ A then B ⊆ C
  else if Edge A B then Safe A B C
  else (∃ r, r ∈ A ∧ r ∈ C) ∧ (A ⊆ C ∨ Aᶜ ⊆ C)

theorem exclusive {r : R} (a : r ∈ A) (b : r ∈ B) (nc : ¬ Cube A B C)
    (yes : Demand A B C) (no : Demand A B Cᶜ) : False := by
  unfold Demand at yes no
  by_cases ab : A ⊆ B
  · rw [ite_eq_left ab] at yes no
    exact no a (yes a)
  rw [ite_eq_right ab] at yes no
  by_cases ba : B ⊆ A
  · rw [ite_eq_left ba] at yes no
    exact no b (yes b)
  rw [ite_eq_right ba] at yes no
  by_cases e : Edge A B
  · rw [ite_eq_left e] at yes no
    exact nc (incompatible e.2 yes no)
  rw [ite_eq_right e] at yes no
  obtain ⟨⟨u,ua,uc⟩,left⟩ := yes
  obtain ⟨⟨v,va,vc⟩,right⟩ := no
  rcases left with l | l
  · exact vc (l va)
  rcases right with h | h
  · exact h ua uc
  exact ba fun w _ => Classical.byContradiction fun ha => h ha (l ha)

/-- Both orientations are allowed, so the key is genuinely unordered. -/
def Serves (A B C : Set R) : Prop := Demand A B C ∧ Demand B A C

theorem Serves.least (ab : A ⊆ B) (ac : A ⊆ C) : Serves A B C := by
  unfold Serves Demand
  rw [ite_eq_left ab,ite_eq_left ab]
  by_cases h : B ⊆ A
  · rw [ite_eq_left h]
    exact ⟨ac,h.trans ac⟩
  · rw [ite_eq_right h]
    exact ⟨ac,ac⟩

theorem Serves.regular (ab : ¬ A ⊆ B) (ba : ¬ B ⊆ A) (e : Edge A B) (h : Safe A B C) :
    Serves A B C := by
  have swap : Edge B A := by
    obtain ⟨ne,r,a,b⟩ := e
    exact ⟨ne.symm,r,b,a⟩
  simp only [Serves,Demand,ite_eq_right ab,ite_eq_right ba,ite_eq_left e,ite_eq_left swap]
  exact ⟨h,h.swap⟩

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

variable {X : Type} {H : Set (X → Bool)}

/-- Rows of the class that agree with a signed observation. -/
def supp (H : Set (X → Bool)) (x : X × Bool) : Set H :=
  {r | r.val x.1 = x.2}

theorem supp_compl (H : Set (X → Bool)) (x : X) :
    supp H (x, false) = (supp H (x, true))ᶜ := by
  apply Set.ext
  intro r
  change r.val x = false ↔ ¬ r.val x = true
  cases r.val x <;> decide

def DimensionTwo (H : Set (X → Bool)) : Prop :=
  ∀ U : Finset X, (∀ f : X → Bool, ∃ g ∈ H, ∀ x ∈ U, g x = f x) → U.card ≤ 2

private theorem read_bit :
    ∀ actual sign wanted : Bool, (actual = sign ↔ (wanted == sign) = true) →
      actual = wanted := by decide

/-- The four membership patterns on an incomparable edge with a common row
realize all four assignments of the underlying coordinate labels. -/
theorem shatters_pair {x y : X × Bool} (edge : Edge (supp H x) (supp H y))
    (left : ¬ supp H x ⊆ supp H y) (right : ¬ supp H y ⊆ supp H x)
    (common : ∃ r, r ∈ supp H x ∧ r ∈ supp H y) :
    ∀ a b : Bool, ∃ g ∈ H, g x.1 = a ∧ g y.1 = b := by
  have four (a b : Bool) :
      ∃ r, (r ∈ supp H x ↔ a = true) ∧ (r ∈ supp H y ↔ b = true) := by
    cases a <;> cases b
    · simpa using edge.2
    · obtain ⟨r, hy, hx⟩ := Set.not_subset.mp right
      exact ⟨r, by simp [hx], by simp [hy]⟩
    · simpa using Set.not_subset.mp left
    · simpa using common
  intro a b
  obtain ⟨r, hx, hy⟩ := four (a == x.2) (b == y.2)
  exact ⟨r.val, r.property, read_bit _ x.2 a hx, read_bit _ y.2 b hy⟩

/-- Full independence of three signed questions first forces their sites
to be distinct and then shatters the three-element set of sites. -/
theorem no_cube (vc : DimensionTwo H) (x y z : X × Bool) :
    ¬ Cube (supp H x) (supp H y) (supp H z) := by
  intro cube
  have realize (a b c : Bool) :
      ∃ g ∈ H, g x.1 = a ∧ g y.1 = b ∧ g z.1 = c := by
    obtain ⟨r, hx, hy, hz⟩ := cube (a == x.2) (b == y.2) (c == z.2)
    exact ⟨r.val, r.property, read_bit _ x.2 a hx, read_bit _ y.2 b hy, read_bit _ z.2 c hz⟩
  obtain ⟨g, _, gx, gy, gz⟩ := realize true false false
  obtain ⟨k, _, _, ky, kz⟩ := realize false true false
  have xy : x.1 ≠ y.1 := by
    intro e
    simp [e, gy] at gx
  have xz : x.1 ≠ z.1 := by
    intro e
    simp [e, gz] at gx
  have yz : y.1 ≠ z.1 := by
    intro e
    simp [e, kz] at ky
  have bound := vc {x.1, y.1, z.1} (by
    intro f
    obtain ⟨u, hu, hx, hy, hz⟩ := realize (f x.1) (f y.1) (f z.1)
    refine ⟨u, hu, ?_⟩
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption)
  simp [xy, xz, yz] at bound

end PairMarks

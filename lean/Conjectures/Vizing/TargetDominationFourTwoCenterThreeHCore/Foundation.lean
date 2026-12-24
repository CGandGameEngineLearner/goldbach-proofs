import Mathlib

/-!
# Two disjoint closed neighborhoods and the Vizing bound

For γ(G) = 4, suppose that two disjoint closed neighborhoods leave a set
with domination number two, allowing its dominators anywhere in G.
Every dominating set of the Cartesian product then has size at least 4 γ(H).
The reusable theorem is Vz.two_center. The frozen statement at the end
is a specialization. Neither criticality nor a size cutoff is needed.

The geometric starting point is the stable partition idea in Doublet,
aiXiv 2612.06628, Lemma 2.1. We use a weaker condition and prove the
needed change of centers. The partition domination bound of S. M. Seager
(Congressus Numerantium 132 (1998), 85–91) is proved independently here.

The proof assigns four covers of H to a single budget. Two cover the
centers. Two more come from the remainder. The movements are constrained
by a bipartite matching and an independent set with equality constraints.
The star decomposition handles shared costs before the final count.
-/

section
-- VzBase
/-!
The two disjoint closed neighborhoods problem of the Vizing project.
All covers here are by closed neighborhoods. Ground sets for different
arguments need not coincide with the ambient vertex type.
-/
open Finset
open scoped Classical

namespace Vz

variable {V W : Type}

def Near (H : SimpleGraph W) (x y : W) : Prop := x = y ∨ H.Adj x y

def Sees (H : SimpleGraph W) (S : Finset W) (w : W) : Prop :=
  ∃ u ∈ S, Near H u w

def Cov (H : SimpleGraph W) (S T : Finset W) : Prop :=
  ∀ w ∈ T, Sees H S w

def Indep (H : SimpleGraph W) (S : Finset W) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v

def MinD (H : SimpleGraph W) (T : Finset W) (k : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ Cov H S T} k

noncomputable def Hood [Fintype W] (H : SimpleGraph W) (w : W) : Finset W :=
  univ.filter fun v => Near H v w

@[simp] theorem near_self {H : SimpleGraph W} {w : W} : Near H w w :=
  Or.inl rfl

theorem Near.symm {H : SimpleGraph W} {u w : W} (h : Near H u w) : Near H w u :=
  h.imp Eq.symm SimpleGraph.Adj.symm

@[simp] theorem mem_hood [Fintype W] {H : SimpleGraph W} {u w : W} :
    u ∈ Hood H w ↔ Near H u w := by simp [Hood]

theorem sees_self {H : SimpleGraph W} {w : W} {S : Finset W} (h : w ∈ S) :
    Sees H S w := ⟨_, h, near_self⟩

theorem Sees.mono {H : SimpleGraph W} {w : W} {S T : Finset W} (h : Sees H S w)
    (e : S ⊆ T) : Sees H T w := by
  obtain ⟨v,hv,eq⟩ := h
  exact ⟨_,e hv,eq⟩

theorem MinD.le {H : SimpleGraph W} {S T : Finset W} {k : ℕ}
    (h : MinD H T k) (c : Cov H S T) : k ≤ S.card :=
  h.2 (show S.card ∈ {m : ℕ | ∃ U : Finset W, U.card = m ∧ Cov H U T} from ⟨S,rfl,c⟩)

end Vz
end

section
-- VzStable
/-!
A two-class specialization of the stabilization argument in Félix Doublet,
*Vizing's domination conjecture when both domination numbers are four*,
aiXiv:2612.06628, Lemma 2.1, following Wu and Peng, Proposition 4.2.
The proof maximizes the number of targets which cover their own class.
-/
open Finset
open scoped Classical
noncomputable section

namespace Vz

variable {V : Type} {G : SimpleGraph V} {R : Finset V} {C : Bool → Finset V}

def Spans (G : SimpleGraph V) (v : V) (T : Finset V) : Prop :=
  ∀ t ∈ T, Near G v t

structure Split (G : SimpleGraph V) (R : Finset V) (C : Bool → Finset V) : Prop where
  sub : ∀ i, C i ⊆ R
  all : ∀ x ∈ R, ∃ i, x ∈ C i
  dis : ∀ i, Disjoint (C i) (C (!i))
  fit : ∀ i, ∃ v, Spans G v (C i)

structure Stable (G : SimpleGraph V) (R : Finset V) (C : Bool → Finset V)
    : Prop extends Split G R C where
  miss : ∀ i, ∀ v ∈ C i, ¬ Spans G v (C (!i))

theorem initial_split (h : MinD G R 2) : ∃ C : Bool → Finset V, Split G R C := by
  obtain ⟨s,hs,hcov⟩ := h.1
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp hs
  let C (i : Bool) := R.filter (fun x => decide (Near G u x) = i)
  refine ⟨C,fun i => filter_subset _ _, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨_,mem_filter.mpr ⟨hx,rfl⟩⟩
  · intro i
    apply disjoint_left.mpr
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    cases i <;> simp at eq
  · intro i
    cases i
    · refine ⟨v,?_⟩
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨z,hz,hzx⟩ := hcov x h₁
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · simp [hzx] at h₂
      · exact hzx
    · exact ⟨u,fun x hx => of_decide_eq_true (mem_filter.mp hx).2⟩

private def faithful (G : SimpleGraph V) (R : Finset V) (C : Bool → Finset V) :=
  R.filter (fun x => ∃ i, x ∈ C i ∧ Spans G x (C i))

private def move (C : Bool → Finset V) (i : Bool) (v : V) (j : Bool) : Finset V :=
  if j = i then (C j).erase v else insert v (C j)

private theorem change_split (s : Split G R C) (i : Bool) {v : V} (hv : v ∈ C i)
    (cov : Spans G v (C (!i))) : Split G R (move C i v) := by
  have hR := s.sub i hv
  refine ⟨?_,?_,?_,?_⟩
  · intro j x hx
    rw [move] at hx
    split at hx
    · exact s.sub _ (mem_of_mem_erase hx)
    rcases mem_insert.mp hx with rfl | hx
    · exact hR
    · exact s.sub _ hx
  · intro x hx
    by_cases e : x = v
    · exact ⟨!i, by simp [move,e]⟩
    obtain ⟨j,hj⟩ := s.all _ hx
    exact ⟨j,by unfold move; split <;> simp [e,hj]⟩
  · intro j
    apply disjoint_left.mpr
    intro x hx hy
    by_cases e : x = v
    · subst x
      cases i <;> cases j <;> simp [move] at hx hy
    exact (disjoint_left.mp (s.dis j)) (a := x) (by
      unfold move at hx
      split at hx
      · exact mem_of_mem_erase hx
      · exact (mem_insert.mp hx).resolve_left e) (by
      unfold move at hy
      split at hy
      · exact mem_of_mem_erase hy
      · exact (mem_insert.mp hy).resolve_left e)
  · intro j
    by_cases e : j = i
    · obtain ⟨u,hu⟩ := s.fit j
      exact ⟨u,fun t ht => hu t (mem_of_mem_erase (by simpa only [move,ite_eq_left e] using ht))⟩
    have e' : j = !i := by cases i <;> cases j <;> simp_all
    subst j
    refine ⟨v,fun t ht => ?_⟩
    simp only [move,Bool.not_eq_self,ite_false,mem_insert] at ht
    rcases ht with rfl|ht
    · exact near_self
    · exact cov _ ht

private theorem improve (h : MinD G R 2) (s : Split G R C) (i : Bool)
    {v : V} (hv : v ∈ C i) (cov : Spans G v (C (!i))) :
    faithful G R C ⊂ faithful G R (move C i v) := by
  have bad : v ∉ faithful G R C := by
    intro contra
    obtain ⟨_,j,hj,span⟩ := mem_filter.mp contra
    have ej : j = i := by
      by_contra ne
      have : j = !i := by cases i <;> cases j <;> simp_all
      exact disjoint_left.mp (s.dis i) hv (this ▸ hj)
    subst j
    have co : Cov G {v} R := by
      intro t ht
      obtain ⟨j,hj⟩ := s.all _ ht
      refine ⟨v,mem_singleton_self _,?_⟩
      by_cases eq : j = i
      · exact span t (eq ▸ hj)
      have : j = !i := by cases i <;> cases j <;> simp_all
      exact cov t (this ▸ hj)
    have z := h.le co
    simp at z
  constructor
  · intro t ht
    have e : t ≠ v := by rintro rfl; contradiction
    obtain ⟨mem,j,hj,span⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem,j,?_,?_⟩
    · unfold move
      split <;> simp [e,hj]
    intro u hu
    unfold move at hu
    split at hu
    · exact span _ (mem_of_mem_erase hu)
    next ne =>
      rcases mem_insert.mp hu with eq|hu
      · subst u
        have : j = !i := by cases i <;> cases j <;> simp_all
        exact (cov t (this ▸ hj)).symm
      · exact span _ hu
  · intro sub
    apply bad
    apply sub
    refine mem_filter.mpr ⟨s.sub i hv,!i,by simp [move],?_⟩
    intro x hx
    simp only [move,Bool.not_eq_self,ite_false,mem_insert] at hx
    rcases hx with rfl|hx
    · exact near_self
    · exact cov _ hx

theorem stable_split [Fintype V] (h : MinD G R 2) :
    ∃ C : Bool → Finset V, Stable G R C := by
  obtain ⟨C,hC⟩ := initial_split h
  let S := univ.filter (Split G R)
  obtain ⟨F,hF,best⟩ := S.exists_max_image (fun U => (faithful G R U).card)
    ⟨C,mem_filter.mpr ⟨mem_univ _,hC⟩⟩
  have s := (mem_filter.mp hF).2
  refine ⟨F,s,?_⟩
  intro i v hv cov
  apply (not_le.mpr (card_lt_card (improve h s i hv cov)))
  exact best _ (mem_filter.mpr ⟨mem_univ _,change_split s i hv cov⟩)

end Vz
end
end

section
-- VzFrame
/-!
Column geometry for two disjoint closed neighborhoods. This is the setting
of the two-centre branch of the Vizing project, with no restrictions on
the order, criticality, or auxiliary certificates of either factor.
-/
open Finset
open scoped Classical
noncomputable section

namespace Vz

variable {V W : Type}

def col (D : Finset (V × W)) (w : W) : Finset V :=
  (D.filter fun p => p.2 = w).image Prod.fst

@[simp] theorem mem_col {D : Finset (V × W)} {v : V} {w : W} :
    v ∈ col D w ↔ (v,w) ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp hxy
    change y = w at b
    change x = v at e
    subst x y
    exact a
  · exact fun h => mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

def Grid (G : SimpleGraph V) (H : SimpleGraph W) (X : W → Finset V) : Prop :=
  ∀ v w, Sees G (X w) v ∨ ∃ u, H.Adj u w ∧ v ∈ X u

theorem product_grid [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} (h : Cov (G.boxProd H) D univ) : Grid G H (col D) := by
  intro v w
  obtain ⟨⟨x,u⟩,hx,e⟩ := h (v,w) (mem_univ _)
  rcases e with eq|adj
  · cases eq
    exact .inl (sees_self (mem_col.mpr hx))
  rw [SimpleGraph.boxProd_adj] at adj
  rcases adj with ⟨ha,rfl⟩|⟨ha,rfl⟩
  · exact .inl ⟨x,mem_col.mpr hx,.inr ha⟩
  · exact .inr ⟨u,ha,mem_col.mpr hx⟩

def remnant [Fintype V] (G : SimpleGraph V) (b : Bool → V) : Finset V :=
  univ \ (Hood G (b false) ∪ Hood G (b true))

end Vz
end
end

section
-- VzWeak
/-!
Geometric interface for two disjoint neighborhoods. Ordinary stability
is enough except when a remnant of size three is re-partitioned.
-/
open Finset
open scoped Classical
noncomputable section

namespace Vz

variable {V : Type} [Fintype V] (G : SimpleGraph V) (b : Bool → V) (C : Bool → Finset V)

structure Weak : Prop where
  sub : ∀ i, C i ⊆ remnant G b
  all : ∀ x ∈ remnant G b, ∃ i, x ∈ C i
  dis : ∀ i, Disjoint (C i) (C (!i))
  miss : ∀ i, ∀ v ∈ C i, ¬ Spans G v (C (!i))
  hard : ∀ (i : Bool) (S : Finset V),
    Cov G S (Hood G (b false)) → Cov G S (Hood G (b true)) → Cov G S (C i) → 3 ≤ S.card

def Trouble : Prop :=
  ∃ (c : Bool) (p q a d : V), C c = {p,q} ∧ ¬ Near G p q ∧
    a ∈ Hood G (b false) ∧ d ∈ Hood G (b true) ∧
    Cov G {p,a} (Hood G (b false)) ∧ Cov G {q,d} (Hood G (b true)) ∧
    Cov G {p,a} (C (!c)) ∧ Cov G {q,d} (C (!c))

def Safe : Prop :=
  ∀ (c : Bool) (p q : V), C c = {p,q} → ¬ Near G p q →
    ∀ v, ¬ Spans G v ((remnant G b).erase p)

def Suitable : Prop :=
  Weak G b C ∧ (¬ Trouble G b C ∨ Safe G b C)

end Vz
end
end

section
-- VzRoute
/-!
One original ticket colour at a time. P holds the original tickets,
T the movable ones. Each edge in E has one ticket of its own to spend.
-/
open Finset
open scoped Classical
noncomputable section

namespace Vz

variable {W : Type} (H : SimpleGraph W) (P T : Finset W)
  (E : Finset (W × W)) (side : W → Bool)

structure Route : Prop where
  sub : T ⊆ P
  live : ∀ u ∈ T, ∃ v ∈ P, H.Adj u v
  cross : ∀ u ∈ T, ∀ v ∈ T, H.Adj u v → side u ≠ side v
  edge : ∀ e ∈ E, H.Adj e.1 e.2
  common : ∀ e ∈ E, ∃ u ∈ P, ∃ v ∈ P, Near H u e.1 ∧ Near H v e.2 ∧
    (u ∈ T → v ∈ T → side u = side v)

def Routed (A B : Finset W) : Prop :=
  A.card + B.card ≤ P.card + E.card ∧
  (∀ u ∈ P, u ∉ T → u ∈ A) ∧
  (∀ u ∈ T, Sees H A u ∧ Sees H B u) ∧
  (∀ e ∈ E, Sees H A e.1 ∧ Sees H B e.1 ∧ Sees H A e.2 ∧ Sees H B e.2)

end Vz
end
end

section
-- VzProjection
open Finset
open scoped Classical
namespace Vz
variable {V W : Type}

theorem sum_cols [Fintype W] (D : Finset (V × W)) : ∑ w, (col D w).card = D.card := by
  calc
    _ = ∑ w : W, (D.filter fun x => x.2 = w).card := by
      apply sum_congr rfl
      intro w _
      apply card_image_of_injOn
      rintro ⟨x,y⟩ hx ⟨z,t⟩ hz h
      exact Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
    _ = _ := by simpa using sum_card_fiberwise_eq_card_filter D (univ : Finset W) Prod.snd

end Vz
end

section
-- VzColor
open Finset
open scoped Classical
namespace Vz
variable {V W : Type}

theorem independent_cover (H : SimpleGraph W) (A : Finset W) :
    ∃ I : Finset W, I ⊆ A ∧ Indep H I ∧ Cov H I A := by
  let p := A.powerset.filter (Indep H)
  obtain ⟨I,hI,m⟩ := p.exists_max_image Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Indep]⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp hI
  have sub := mem_powerset.mp a
  refine ⟨_,sub,b,?_⟩
  intro w hw
  by_contra no
  have nw : w ∉ I := fun h => no (sees_self h)
  have g : Indep H (insert w I) := by
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv'
    · exact e.ne rfl
    · exact no ⟨_,hv',.inr e.symm⟩
    · exact no ⟨_,hu',.inr e⟩
    · exact b _ hu' _ hv' e
  have le := m _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hw sub),g⟩)
  rw [card_insert_of_notMem nw] at le
  omega

end Vz
end

section
-- VzBoard
/-!
Two disjoint closed neighborhoods. The proof needs only the weak
partition condition. In particular a color class need not have a center.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz
variable {V W : Type}
structure Board [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) where
  b : Bool → V
  C : Bool → Finset V
  X : W → Finset V
  large : MinD G univ 4
  sep : Disjoint (Hood G (b false)) (Hood G (b true))
  cost : MinD G (remnant G b) 2
  stable : Weak G b C
  grid : Grid G H X

variable [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}

namespace Board

variable (F : Board G H)

def A (i : Bool) := Hood G (F.b i)
def R := remnant G F.b
def block (i : Bool) (w : W) := F.X w ∩ F.A i
def rest (w : W) := F.X w ∩ F.R
def m (i : Bool) (w : W) := (F.block i w).card
def r (w : W) := (F.rest w).card
def charge (i : Bool) (w : W) := F.m i w - if Cov G (F.X w) (F.A i) then 1 else 0
def excess (w : W) := F.charge false w + F.charge true w
def aux (i : Bool) (w : W) : Prop := ∃ x ∈ F.block i w, x ≠ F.b i
def hit (c : Bool) (w : W) : Prop := ∃ x ∈ F.X w, x ∈ F.C c

@[simp] theorem mem_A {v : V} {i : Bool} :
    v ∈ F.A i ↔ Near G v (F.b i) := mem_hood

@[simp] theorem center_mem (i : Bool) : F.b i ∈ F.A i :=
  F.mem_A.mpr near_self

theorem sep' (i : Bool) : Disjoint (F.A i) (F.A (!i)) := by
  cases i
  · exact F.sep
  · exact F.sep.symm

theorem mem_R {x : V} : x ∈ F.R ↔ x ∉ F.A false ∧ x ∉ F.A true := by
  simp [R,remnant,A]

theorem apart {x : V} (hx : x ∈ F.R) (i : Bool) : x ∉ F.A i := by
  cases i
  · exact (F.mem_R.mp hx).1
  · exact (F.mem_R.mp hx).2

theorem out {x : V} (hx : x ∈ F.R) (i : Bool) : ¬ Near G (F.b i) x :=
  fun t => F.apart hx i (F.mem_A.mpr t.symm)

theorem colors (x : V) : x ∈ F.R ↔ x ∈ F.C false ∨ x ∈ F.C true := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := F.stable.all _ hx
    cases i
    · exact .inl hi
    · exact .inr hi
  · exact fun h => h.elim (fun h' => F.stable.sub false h') (fun h' => F.stable.sub true h')

theorem parts (x : V) : x ∈ F.A false ∨ x ∈ F.A true ∨ x ∈ F.R := by
  rw [F.mem_R]
  tauto

theorem col_card (w : W) : (F.X w).card = F.m false w + F.m true w + F.r w := by
  have u : F.block false w ∪ F.block true w ∪ F.rest w = F.X w := by
    ext x
    have hp := F.parts x
    simp only [block,rest,mem_union,mem_inter]
    tauto
  have d : Disjoint (F.block false w) (F.block true w) := by
    exact disjoint_left.mpr fun _ f t =>
      disjoint_left.mp F.sep (mem_inter.mp f).2 (mem_inter.mp t).2
  have e : Disjoint (F.block false w ∪ F.block true w) (F.rest w) := by
    apply disjoint_left.mpr
    intro x hx h
    rcases mem_union.mp hx with f|t
    · exact F.apart (mem_inter.mp h).2 false (mem_inter.mp f).2
    · exact F.apart (mem_inter.mp h).2 true (mem_inter.mp t).2
  rw [← u,card_union_of_disjoint e,card_union_of_disjoint d]
  rfl

theorem occupied {i : Bool} {w : W} (h : Cov G (F.X w) (F.A i)) :
    1 ≤ F.m i w := by
  obtain ⟨x,hx,hb⟩ := h _ (F.center_mem i)
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,F.mem_A.mpr hb⟩⟩

theorem horiz {w : W} {v : V} (h : ¬ Sees G (F.X w) v) :
    ∃ u, H.Adj u w ∧ v ∈ F.X u :=
  (F.grid v w).resolve_left h

theorem gap {i : Bool} {w : W} (h : ¬ Cov G (F.X w) (F.A i)) :
    ∃ u, H.Adj u w ∧ (F.block i u).Nonempty := by
  unfold Cov at h
  push Not at h
  obtain ⟨x,hx,hn⟩ := h
  obtain ⟨u,hu,hxu⟩ := F.horiz hn
  exact ⟨u,hu,x,mem_inter.mpr ⟨hxu,hx⟩⟩

theorem center_covers {i : Bool} {w : W} (hx : F.b i ∈ F.X w) :
    Cov G (F.X w) (F.A i) :=
  fun _ h => ⟨_,hx,(F.mem_A.mp h).symm⟩

theorem empty_near {i : Bool} {w : W} (hm : F.m i w = 0) :
    ∃ u, H.Adj u w ∧ F.b i ∈ F.X u := by
  apply F.horiz
  rintro ⟨x,hx,b⟩
  have h : 0 < F.m i w := card_pos.mpr ⟨_,mem_inter.mpr ⟨hx,F.mem_A.mpr b⟩⟩
  omega

theorem charge_zero {i : Bool} {w : W} (h : F.charge i w = 0)
    (hm : 0 < F.m i w) : F.m i w = 1 ∧ Cov G (F.X w) (F.A i) := by
  unfold charge at h
  split at h
  · exact ⟨by omega,by assumption⟩
  · omega

theorem charge_le (i : Bool) (w : W) : F.charge i w ≤ F.excess w := by
  unfold excess
  cases i <;> omega

private def extra (i : Bool) (w : W) :=
  if Cov G (F.X w) (F.A i) then ∅ else ({F.b i} : Finset V)

private theorem extra_cost (i : Bool) (w : W) :
    F.m i w + (F.extra i w).card = F.charge i w + 1 := by
  unfold extra charge
  split
  next h =>
    have := F.occupied h
    simp only [card_empty]
    omega
  next => simp

private theorem extra_cover (i : Bool) (w : W) (S : Finset V)
    (a : F.X w ⊆ S) (b : F.extra i w ⊆ S) : Cov G S (F.A i) := by
  by_cases co : Cov G (F.X w) (F.A i)
  · exact fun t ht => (co _ ht).mono a
  intro t ht
  refine ⟨F.b i,b ?_,(F.mem_A.mp ht).symm⟩
  simp [extra,co]

theorem pay (w : W) (T : Finset V) (h : Cov G (F.X w ∪ T) F.R) :
    2 ≤ F.excess w + F.r w + T.card := by
  let S := (F.X w ∪ T) ∪ F.extra false w ∪ F.extra true w
  have sub : F.X w ∪ T ⊆ S := fun _ e => mem_union_left _ (mem_union_left _ e)
  have a : F.X w ⊆ S := fun _ e => sub (mem_union_left _ e)
  have co : Cov G S univ := by
    intro t _
    rcases F.parts t with f|b|r
    · exact F.extra_cover false w S a (fun _ e => mem_union_left _ (mem_union_right _ e)) _ f
    · exact F.extra_cover true w S a (fun _ e => mem_union_right _ e) _ b
    · exact (h t r).mono sub
  have h₁ : 4 ≤ S.card := F.large.le co
  have h₂ : S.card ≤ (F.X w).card + T.card +
      (F.extra false w).card + (F.extra true w).card := by
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  rw [F.col_card] at h₂
  have h₃ := F.extra_cost false w
  have := F.extra_cost true w
  unfold excess
  omega

theorem pay_full {w : W} (h : Cov G (F.X w) F.R) : 2 ≤ F.excess w + F.r w := by
  simpa using F.pay w ∅ (by simpa)

theorem pay_class {w : W} {c : Bool} (h : Cov G (F.X w) (F.C c)) :
    1 ≤ F.excess w + F.r w := by
  let S := F.X w ∪ F.extra false w ∪ F.extra true w
  have sub : F.X w ⊆ S := fun _ e => mem_union_left _ (mem_union_left _ e)
  have bot := F.stable.hard c S (F.extra_cover false w S sub
    (fun _ e => mem_union_left _ (mem_union_right _ e)))
    (F.extra_cover true w S sub (fun _ e => mem_union_right _ e))
    (fun _ hv => (h _ hv).mono sub)
  have top : S.card ≤ (F.X w).card + (F.extra false w).card + (F.extra true w).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  rw [F.col_card] at top
  have e1 := F.extra_cost false w
  have e2 := F.extra_cost true w
  unfold excess
  omega

theorem mem_block {i : Bool} {w : W} {x : V} :
    x ∈ F.block i w ↔ x ∈ F.X w ∧ x ∈ F.A i := mem_inter

theorem block_pos {i : Bool} {w : W} :
    0 < F.m i w ↔ (F.block i w).Nonempty := card_pos

theorem block_center {i : Bool} {w : W} (h : F.b i ∈ F.X w) : 0 < F.m i w :=
  F.block_pos.mpr ⟨_,mem_inter.mpr ⟨h,F.center_mem i⟩⟩

theorem aux_pos {i : Bool} {w : W} (h : F.aux i w) : 0 < F.m i w := by
  obtain ⟨x,hx,_⟩ := h
  exact F.block_pos.mpr ⟨_,hx⟩

theorem block_cover [Fintype W] (i : Bool) (D : Finset W)
    (hc : ∀ w, F.b i ∈ F.X w → w ∈ D) (hp : ∀ w, 0 < F.m i w → Sees H D w) :
    Cov H D univ := by
  intro w _
  rcases Nat.eq_zero_or_pos (F.m i w) with h|h
  · obtain ⟨u,a,c⟩ := F.empty_near h
    exact ⟨u,hc u c,.inr a⟩
  · exact hp _ h

variable [Fintype W]

def proj (i : Bool) : Finset W := univ.filter fun w => 0 < F.m i w

@[simp] theorem mem_proj {i : Bool} {w : W} :
    w ∈ F.proj i ↔ 0 < F.m i w := by simp [proj]

theorem proj_cover (i : Bool) : Cov H (F.proj i) univ :=
  F.block_cover i _ (fun _ h => F.mem_proj.mpr (F.block_center h))
    (fun _ h => sees_self (F.mem_proj.mpr h))

def mass (i : Bool) := ∑ w, F.m i w

theorem proj_le (i : Bool) : (F.proj i).card ≤ F.mass i := by
  unfold proj mass
  rw [card_filter]
  exact sum_le_sum fun _ _ => by split <;> omega

theorem mass_le {h : ℕ} (hm : MinD H univ h) (i : Bool) : h ≤ F.mass i :=
  (hm.le (F.proj_cover i)).trans (F.proj_le i)

theorem mass_eq : ∑ w, (F.X w).card = F.mass false + F.mass true + ∑ w, F.r w := by
  simp_rw [F.col_card,sum_add_distrib,mass]


end Board
end Vz
end
end

section
-- VzToken
open Finset
open scoped Classical
noncomputable section

namespace Vz
variable {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
namespace Board
variable (F : Board G H)

def token (c : Bool) (w : W) : Prop := F.hit c w ∨ 2 ≤ F.r w

def reads (c : Bool) (w : W) : Prop := ∃ u, Near H u w ∧ F.token c u

def bad (w : W) : Prop := ∃ c, F.token c w ∧ ¬ F.reads (!c) w

theorem rest_pos {w : W} : 0 < F.r w ↔ (F.rest w).Nonempty := card_pos

theorem token_pos {w : W} {c : Bool} (h : F.token c w) : 0 < F.r w := by
  rcases h with ⟨x,hx,hc⟩|h
  · exact F.rest_pos.mpr ⟨_,mem_inter.mpr ⟨hx,F.stable.sub c hc⟩⟩
  · omega

theorem has_token {w : W} (h : 0 < F.r w) : ∃ c, F.token c w := by
  obtain ⟨x,hx⟩ := F.rest_pos.mp h
  obtain ⟨hx,hr⟩ := mem_inter.mp hx
  obtain ⟨c,hc⟩ := F.stable.all x hr
  exact ⟨c,.inl ⟨x,hx,hc⟩⟩

theorem token_both {w : W} {c : Bool} (h : F.token c w) (h' : F.token (!c) w) :
    2 ≤ F.r w := by
  rcases h with ⟨x,hx,hc⟩|h
  · rcases h' with ⟨y,hy,hd⟩|h'
    · by_contra! small
      have eq := card_le_one.mp (show (F.rest w).card ≤ 1 from Nat.le_of_lt_succ small) x
        (mem_inter.mpr ⟨hx,F.stable.sub c hc⟩) y (mem_inter.mpr ⟨hy,F.stable.sub _ hd⟩)
      subst y
      exact disjoint_left.mp (F.stable.dis c) hc hd
    · exact h'
  · exact h

theorem reads_self {w : W} {c : Bool} (h : F.token c w) : F.reads c w :=
  ⟨_,near_self,h⟩

theorem bad_r {w : W} (h : F.bad w) : F.r w = 1 := by
  obtain ⟨c,hc,no⟩ := h
  have := F.token_pos hc
  by_contra ne
  exact no (F.reads_self (.inr (by omega)))

theorem bad_missing {w : W} {c : Bool} (h : F.bad w) (t : F.token c w) :
    ¬ F.reads (!c) w := by
  obtain ⟨d,_,no⟩ := h
  by_cases cd : c=d
  · exact cd.symm ▸ no
  exact (no (F.reads_self (show F.token (!d) w by
    rwa [show (!d) = c by cases c <;> cases d <;> simp_all]))).elim

theorem needs {w : W} {c : Bool} (no : ¬ F.reads c w) :
    Cov G (F.X w) (F.C c) := by
  intro x hx
  rcases F.grid x w with h|⟨u,a,hu⟩
  · exact h
  · exact (no ⟨u,.inr a,.inl ⟨_,hu,hx⟩⟩).elim

theorem bad_aux {w : W} (h : F.bad w) : ∃ i, F.aux i w := by
  have hs := F.bad_r h
  obtain ⟨c,hc,no⟩ := h
  rcases hc with ⟨x,hx,hc⟩|n
  · by_contra! nh
    apply F.stable.miss c x hc
    intro y hy
    obtain ⟨v,hv,hvy⟩ := F.needs no y hy
    have hvR : v ∈ F.R := by
      have out : ∀ i, v ∉ F.A i := by
        intro i hi
        have eq : v = F.b i := by
          by_contra d
          exact nh i ⟨v,mem_inter.mpr ⟨hv,hi⟩,d⟩
        exact F.out (F.stable.sub _ hy) i (eq ▸ hvy)
      exact F.mem_R.mpr ⟨out _,out _⟩
    have eq := card_le_one.mp (show (F.rest w).card ≤ 1 from hs.le) x
      (mem_inter.mpr ⟨hx,F.stable.sub c hc⟩) v (mem_inter.mpr ⟨hv,hvR⟩)
    exact eq.symm ▸ hvy
  · omega

theorem good_pair {c : Bool} {u w : W} (near : Near H u w)
    (hu : F.token c u) (hw : F.token (!c) w) : ¬ F.bad u :=
  fun f => F.bad_missing f hu ⟨_,near.symm,hw⟩

def mix (u : W) : Board G H where
  b := F.b
  C := F.C
  X := fun w => F.X w ∪ F.X u
  large := F.large
  sep := F.sep
  cost := F.cost
  stable := F.stable
  grid := by
    intro v w
    rcases F.grid v w with t|⟨x,a,b⟩
    · exact .inl (t.mono subset_union_left)
    · exact .inr ⟨x,a,mem_union_left _ b⟩

theorem mix_block (u z : W) (i : Bool) :
    (F.mix u).block i z = F.block i z ∪ F.block i u := by
  change (F.X z ∪ F.X u) ∩ F.A i = _
  ext x
  simp only [block,mem_inter,mem_union]
  tauto

theorem mix_rest (u z : W) (h : F.r z = 0) : (F.mix u).r z = F.r u := by
  have e : (F.mix u).rest z = F.rest z ∪ F.rest u := by
    change (F.X z ∪ F.X u) ∩ F.R = _
    ext x
    simp only [rest,mem_inter,mem_union]
    tauto
  rw [r,e,card_eq_zero.mp (show (F.rest z).card = 0 from h),empty_union]
  rfl

def Lone (i : Bool) (w : W) : Prop :=
  F.aux i w → ∀ v, H.Adj v w → F.m i v = 0

def Quiet (w : W) : Prop := F.excess w = 0 ∧ ∀ i, F.Lone i w

theorem union_charge {u z : W} (i : Bool) (a : H.Adj u z)
    (qu : F.Quiet u) (qz : F.Quiet z) : (F.mix u).charge i z = 0 := by
  have c : ∀ w, F.Quiet w → 0 < F.m i w →
      F.m i w = 1 ∧ Cov G (F.X w) (F.A i) := by
    intro w q p
    exact F.charge_zero (Nat.eq_zero_of_le_zero (q.1 ▸ F.charge_le i w)) p
  have h : (F.mix u).m i z ≤ 1 := by
    rw [m,F.mix_block]
    apply card_le_one.mpr
    have small : ∀ w, F.Quiet w → ∀ x ∈ F.block i w, ∀ y ∈ F.block i w, x=y := by
      intro w q x hx y hy
      exact card_le_one.mp (c w q (F.block_pos.mpr ⟨_,hx⟩)).1.le _ hx _ hy
    have eq : ∀ x ∈ F.block i u, ∀ y ∈ F.block i z, x=y := by
      intro x hx y hy
      have r : x = F.b i := by
        by_contra ne
        exact (F.block_pos.mpr ⟨_,hy⟩).ne' (qu.2 i ⟨_,hx,ne⟩ _ a.symm)
      have s : y = F.b i := by
        by_contra ne
        exact (F.block_pos.mpr ⟨_,hx⟩).ne' (qz.2 i ⟨_,hy,ne⟩ _ a)
      exact r.trans s.symm
    intro x hx y hy
    rcases mem_union.mp hx with h1|h2 <;> rcases mem_union.mp hy with h3|h4
    · exact small z qz _ h1 _ h3
    · exact (eq _ h4 _ h1).symm
    · exact eq _ h2 _ h3
    · exact small u qu _ h2 _ h4
  unfold charge
  rcases Nat.eq_zero_or_pos ((F.mix u).m i z) with z0|p
  · rw [z0,Nat.zero_sub]
  have co : Cov G ((F.mix u).X z) ((F.mix u).A i) := by
    obtain ⟨x,hx⟩ := (F.mix u).block_pos.mp p
    rw [F.mix_block] at hx
    intro y hy
    rcases mem_union.mp hx with f|t
    · exact ((c z qz (F.block_pos.mpr ⟨_,f⟩)).2 y hy).mono subset_union_left
    · exact ((c u qu (F.block_pos.mpr ⟨_,t⟩)).2 y hy).mono subset_union_right
  rw [ite_eq_left co]
  exact Nat.sub_eq_zero_of_le h

theorem second {u z : W} {c : Bool} (hz : F.r z = 0) (a : H.Adj u z) (t : F.token c u)
    (hu : F.bad u) (qu : F.Quiet u) (qz : F.Quiet z) :
    ∃ v, H.Adj v z ∧ v ≠ u ∧ F.token c v := by
  by_contra! nope
  have co : Cov G ((F.mix u).X z) (F.mix u).R := by
    intro y hy
    obtain ⟨j,hj⟩ := F.stable.all y hy
    by_cases eq : j=c
    · subst j
      rcases F.grid y z with h|⟨v,e,hv⟩
      · exact h.mono subset_union_left
      have vu : v=u := by
        by_contra ne
        exact nope v e ne (.inl ⟨_,hv,hj⟩)
      subst v
      exact sees_self (mem_union_right _ hv)
    have opposite : j = (!c) := by cases j <;> cases c <;> simp_all
    exact (F.needs (F.bad_missing hu t) _ (opposite ▸ hj)).mono subset_union_right
  have pay := (F.mix u).pay_full co
  rw [excess,F.union_charge _ a qu qz,F.union_charge _ a qu qz,
    F.mix_rest u z hz,F.bad_r hu] at pay
  omega

structure Changes (T : Finset W) : Prop where
  bad : ∀ u ∈ T, F.bad u
  quiet : ∀ u ∈ T, F.Quiet u
  separate : ∀ (c i : Bool) (u v z : W), u ∈ T → v ∈ T →
    F.token c u → F.token c v → F.aux i u → F.aux i v →
    Near H z u → Near H z v → u=v

theorem first {z : W} {c : Bool} (hz : F.r z = 0) (q : F.Quiet z) :
    ∃ u, H.Adj u z ∧ F.token c u := by
  have r : F.reads c z := by
    by_contra no
    have pay := F.pay_class (F.needs no)
    rw [hz,q.1] at pay
    omega
  obtain ⟨u,n,t⟩ := r
  exact ⟨u,n.resolve_left (fun e => (F.token_pos t).ne' (e ▸ hz)),t⟩

theorem missed {c : Bool} {u : W} (t : F.token c u) (b : F.bad u) (q : F.Quiet u) :
    ¬ Cov G (F.X u) (F.C c) := by
  intro h
  have all : Cov G (F.X u) F.R := by
    intro x hx
    obtain ⟨d,hd⟩ := F.stable.all _ hx
    by_cases e : d=c
    · exact h _ (e ▸ hd)
    have o : d = (!c) := by cases d <;> cases c <;> simp_all
    exact F.needs (F.bad_missing b t) _ (o ▸ hd)
  have p := F.pay_full all
  rw [F.bad_r b,q.1] at p
  omega

variable {F}


end Board
end Vz
end
end

section
-- VzPalette
/-! Accounting for two families of closed-neighborhood covers. -/
open Finset
open scoped Classical
noncomputable section
namespace Vz

abbrev Palette (W : Type) := Bool → Finset W
namespace Palette
variable {W : Type} {H : SimpleGraph W} {A B : Palette W}

def price (X : Palette W) := (X false).card + (X true).card
def double (S : Finset W) : Palette W := fun _ => S
def union (X Y : Palette W) : Palette W := fun c => X c ∪ Y c
def Has (H : SimpleGraph W) (X : Palette W) (w : W) : Prop := ∀ c, Sees H (X c) w
def Any (H : SimpleGraph W) (X : Palette W) (w : W) : Prop := ∃ c, Sees H (X c) w

@[simp] theorem price_double (S : Finset W) : price (double S) = 2 * S.card := by
  simp [price,double,two_mul]

theorem price_union (A B : Palette W) : price (union A B) ≤ price A + price B := by
  have f := card_union_le (A false) (B false)
  have t := card_union_le (A true) (B true)
  unfold price union
  omega

theorem left {w : W} {c : Bool} (h : Sees H (A c) w) : Sees H ((union A B) c) w :=
  h.mono subset_union_left

theorem right {w : W} {c : Bool} (h : Sees H (B c) w) : Sees H ((union A B) c) w :=
  h.mono subset_union_right

theorem Has.left {w : W} (h : Has H A w) : Has H (union A B) w :=
  fun _ => (h _).mono subset_union_left

theorem Has.right {w : W} (h : Has H B w) : Has H (union A B) w :=
  fun _ => (h _).mono subset_union_right

theorem has_iff {w : W} {c : Bool} (t : Sees H (A c) w)
    (u : Sees H (A (!c)) w) : Has H A w := by
  intro b
  cases b <;> cases c <;> first | exact t | exact u

theorem two_cost [Fintype W] {h : ℕ} (base : MinD H univ h)
    (co : ∀ w, Has H A w) : 2*h ≤ price A := by
  have p (i) : h ≤ (A i).card := base.le (fun v _ => co v i)
  rw [price,two_mul]
  exact Nat.add_le_add (p _) (p _)

def byColor {ι : Type} (S : Finset ι) (col : ι → Bool) (f : ι → W) : Palette W :=
  fun c => (S.filter fun i => col i = c).image f

theorem byColor_le {ι : Type} (S : Finset ι) (col : ι → Bool) (f : ι → W) :
    price (byColor S col f) ≤ S.card := by
  unfold price byColor
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  have eq := sum_card_fiberwise_eq_card_filter S (univ : Finset Bool) col
  simpa [Fintype.sum_bool, add_comm] using eq.le

theorem byColor_has {ι : Type} {S : Finset ι} {col : ι → Bool} {f : ι → W}
    {i : ι} (h : i ∈ S) : f i ∈ byColor S col f (col i) :=
  mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem fulfill (H : SimpleGraph W) (X : Palette W) (S : Finset W)
    (some : ∀ w ∈ S, Any H X w) :
    ∃ Y : Palette W, price Y ≤ S.card ∧ ∀ w ∈ S, Has H (union X Y) w := by
  let c (w : W) := decide (Sees H (X false) w)
  refine ⟨byColor S c id,byColor_le ..,?_⟩
  intro w hw
  have own : Sees H ((union X (byColor S c id)) (c w)) w :=
    right (sees_self (byColor_has (col := c) (f := id) hw))
  apply has_iff own
  apply left
  obtain ⟨d,hd⟩ := some _ hw
  by_cases f : Sees H (X false) w
  · simp [c,f]
  · cases d
    · contradiction
    · simpa [c,f]

end Palette
end Vz
end
end

section
-- VzIsland
/-!
Columns with no remnant position within one step can be dealt with
independently. The remaining units of each projection are separated into
retained centers, isolated positions, and a graph of usable positions.
-/
open Finset
open scoped Classical
noncomputable section

namespace Vz
variable {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
namespace Board
variable (F : Board G H)


variable [Fintype W]

structure Island (I : Finset W) : Prop where
  ind : Indep H I
  far : ∀ u ∈ I, ∀ v, Near H v u → F.r v = 0
  reach : ∀ w, ¬ Sees H I w → ∃ v, Near H v w ∧ 0 < F.r v

theorem make_island : ∃ I, F.Island I := by
  let E := univ.filter fun u => ∀ v, Near H v u → F.r v = 0
  obtain ⟨I,sub,ind,mx⟩ := independent_cover H E
  refine ⟨I,ind,fun _ h => (mem_filter.mp (sub h)).2,?_⟩
  intro w no
  by_contra! bad
  exact no (mx w (mem_filter.mpr ⟨mem_univ _,fun v a => Nat.eq_zero_of_le_zero (bad v a)⟩))

def O (H : SimpleGraph W) (I : Finset W) : Finset W := univ.filter fun w => ¬ Sees H I w
@[simp] theorem mem_O {I : Finset W} {w : W} : w ∈ O H I ↔ ¬ Sees H I w := by simp [O]

def hold (I : Finset W) (i : Bool) : Finset W :=
  univ.filter fun w => 0 < F.m i w ∧
    if w ∈ I then Cov G (F.X w) (F.A i) else w ∉ O H I ∨ F.b i ∈ F.X w

def bare (I : Finset W) (i : Bool) : Finset W :=
  (O H I).filter fun w => 0 < F.m i w ∧ F.b i ∉ F.X w ∧
    ∀ v, H.Adj v w → F.m i v = 0

def book (I : Finset W) (i : Bool) : Finset W :=
  (O H I).filter fun w => 0 < F.m i w ∧ F.b i ∉ F.X w ∧
    ∃ v, H.Adj v w ∧ 0 < F.m i v

def need (I : Finset W) (i : Bool) : Finset W :=
  (F.book I i).filter fun w => ¬ Sees H (F.hold I i) w

def spare (I : Finset W) : Finset W :=
  (O H I).filter fun w => ∃ i, 2 ≤ F.m i w

theorem need_sub (I : Finset W) (i : Bool) : F.need I i ⊆ F.book I i := filter_subset _ _

theorem hold_center {I : Finset W} {w : W} {i : Bool} (h : F.b i ∈ F.X w) :
    w ∈ F.hold I i := by
  refine mem_filter.mpr ⟨mem_univ _,F.block_center h,?_⟩
  split
  · exact F.center_covers h
  · exact .inr h

theorem in_book {I : Finset W} {w u : W} {i : Bool} (hw : w ∈ O H I)
    (pos : 0 < F.m i w) (off : F.b i ∉ F.X w) (ad : H.Adj u w) (hu : 0 < F.m i u) :
    w ∈ F.book I i := mem_filter.mpr ⟨hw,pos,off,u,ad,hu⟩

theorem need_neighbor {I : Finset W} {w u : W} {i : Bool} (nw : w ∈ F.need I i)
    (a : H.Adj w u) (pos : 0 < F.m i u) : u ∈ F.book I i := by
  obtain ⟨bw,no⟩ := mem_filter.mp nw
  obtain ⟨ow,p,_⟩ := mem_filter.mp bw
  have off : u ∉ F.hold I i := fun h => no ⟨_,h,.inr a.symm⟩
  have oi : u ∉ I := fun h => mem_O.mp ow ⟨_,h,.inr a.symm⟩
  have ou : u ∈ O H I := by
    by_contra ne
    exact off (mem_filter.mpr ⟨mem_univ _,pos,by rw [ite_eq_right oi]; exact .inl ne⟩)
  exact F.in_book ou pos (fun h => off (F.hold_center h)) a p

theorem need_has (I : Finset W) (i : Bool) :
    ∀ w ∈ F.need I i, ∃ u ∈ F.book I i, H.Adj w u := by
  intro w hw
  obtain ⟨u,a,e⟩ := (mem_filter.mp (F.need_sub _ _ hw)).2.2.2
  exact ⟨u,F.need_neighbor hw a.symm e,a.symm⟩

def Debt (I : Finset W) (w : W) : Prop :=
  w ∈ O H I ∧ w ∉ F.spare I ∧ ∀ i, w ∉ F.book I i

theorem small {I : Finset W} {w : W} (h : w ∈ O H I) (s : w ∉ F.spare I) (i : Bool) :
    F.m i w ≤ 1 := by
  by_contra! bad
  exact s (mem_filter.mpr ⟨h,i,bad⟩)

theorem debt_quiet {I : Finset W} {w : W} (d : F.Debt I w) : F.Quiet w := by
  obtain ⟨o,s,n⟩ := d
  have full (i : Bool) (p : 0 < F.m i w) : Cov G (F.X w) (F.A i) := by
    by_contra no
    obtain ⟨v,ad,hv⟩ := F.gap no
    exact n i (F.in_book o p (fun k => no (F.center_covers k)) ad (F.block_pos.mpr hv))
  have zero (i : Bool) : F.charge i w = 0 := by
    unfold charge
    rcases Nat.eq_zero_or_pos (F.m i w) with e|e
    · rw [e,Nat.zero_sub]
    rw [ite_eq_left (full i e)]
    exact Nat.sub_eq_zero_of_le (F.small o s i)
  refine ⟨by rw [excess,zero,zero],?_⟩
  rintro i ⟨x,hx,ne⟩ v a
  have p := F.block_pos.mpr ⟨x,hx⟩
  have out : F.b i ∉ F.X w := fun h => ne (card_le_one.mp (F.small o s i)
    _ hx _ (mem_inter.mpr ⟨h,F.center_mem i⟩))
  exact Nat.eq_zero_of_not_pos fun hv => n i (F.in_book o p out a hv)

end Board
end Vz
end
end

section
-- VzDanger
open Finset
open scoped Classical
noncomputable section
namespace Vz
variable {W : Type}

structure Delivery (H : SimpleGraph W) (P : Palette W) (T : Finset W)
    (active : Bool → Prop) (X : Palette W) : Prop where
  stay : ∀ c, ∀ u ∈ P c, u ∉ T → u ∈ X c
  serve : ∀ u ∈ T, Palette.Has H X u
  keep : ∀ c, ¬ active c → ∀ u ∈ P c, u ∈ X c ∨ u ∈ X (!c)
  pair : ∀ c, active c → ∀ u ∈ P c, ∀ v ∈ P c, u ≠ v →
    ∀ z, Near H u z → Near H v z → u ∈ X c ∨ v ∈ X c

namespace Board
variable {V : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
variable (F : Board G H)
def P (c : Bool) : Finset W := univ.filter (F.token c)
@[simp] theorem mem_P {u : W} {c : Bool} : u ∈ F.P c ↔ F.token c u := by simp [P]

def active (c : Bool) : Prop :=
  Safe G F.b F.C ∧ ∃ p q, F.C c = {p,q} ∧ ¬ Near G p q

def loose (I : Finset W) := univ.filter fun w => F.bad w ∧ F.Debt I w

def role (w : W) := decide (F.aux true w)

structure Pool (I T : Finset W) : Prop where
  sub : T ⊆ F.loose I
  sep : ∀ i, ∀ u ∈ T, F.aux i u → ∀ v ∈ T, F.aux i v → ∀ z, Near H u z → Near H v z → u=v
end Board
end Vz
end
end

section
-- VzAccount
open Finset
open scoped Classical
noncomputable section

namespace Vz
variable {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
namespace Board
variable (F : Board G H)


variable [Fintype W] {I : Finset W}

private theorem crown_bit {w : W} (i : Bool) :
    (if w ∈ F.hold I i then 1 else 0) +
    (if w ∈ F.book I i then 1 else 0) +
    (if w ∈ F.bare I i then 1 else 0) +
    (if w ∈ I then F.charge i w else if w ∈ O H I ∧ 2 ≤ F.m i w then 1 else 0) ≤ F.m i w := by
  have h : w ∈ I → w ∉ O H I := fun k l => mem_O.mp l (sees_self k)
  by_cases wi : w ∈ I
  · have wo := h wi
    simp only [hold,book,bare,mem_filter,mem_univ,true_and,wi,wo,ite_true,false_and,ite_false,
      Nat.add_zero]
    unfold charge
    by_cases c : Cov G (F.X w) (F.A i)
    · have := F.occupied c
      rw [ite_eq_left c,ite_eq_left (And.intro (show 0 < F.m i w from this) c)]
      omega
    · simp [c]
  by_cases wo : w ∈ O H I
  · have bd : (if w ∈ F.hold I i then 1 else 0) +
        (if w ∈ F.book I i then 1 else 0) +
        (if w ∈ F.bare I i then 1 else 0) ≤ if 0 < F.m i w then 1 else 0 := by
      by_cases po : 0 < F.m i w
      · by_cases cen : F.b i ∈ F.X w
        · simp [bare,hold,book,wi,wo,po,cen]
        · simp only [bare,hold,book,mem_filter,mem_univ,wi,wo,po,cen,ite_false,ite_true,
            true_and,not_true_eq_false,false_or,not_false_eq_true,zero_add]
          split
          · next y =>
              obtain ⟨x,a,b⟩ := y
              rw [ite_eq_right (show ¬ ∀ v, H.Adj v w → F.m i v = 0 from
                fun k => b.ne' (k x a))]
          · split <;> omega
      · simp [bare,hold,book,po]
    rw [ite_eq_right wi]
    apply (Nat.add_le_add_right bd _).trans
    by_cases pb : 2 ≤ F.m i w
    · rw [ite_eq_left (And.intro wo pb)]
      split <;> omega
    · rw [ite_eq_right (show ¬ (w ∈ O H I ∧ 2 ≤ F.m i w) from fun e => pb e.2)]
      split <;> omega
  · simp only [bare,hold,book,mem_filter,mem_univ,wi,wo,false_and,true_and,ite_false,
      not_false_eq_true,true_or,and_true,add_zero]
    split <;> omega

variable {F}
namespace Island
theorem price (g : F.Island I) :
    Palette.price (F.hold I) + Palette.price (F.book I) + Palette.price (F.bare I) +
    (F.spare I).card + 2*I.card ≤ F.mass false + F.mass true := by
  rw [Palette.price,Palette.price,Palette.price,Board.mass,Board.mass]
  have idn (S : Finset W) : S.card = ∑ w, if w ∈ S then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext
    simp
  simp only [idn, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have f := F.crown_bit (I:=I) (w:=w) false
  have t := F.crown_bit (I:=I) (w:=w) true
  by_cases e : w ∈ I
  · have co : Cov G (F.X w) F.R := by
      intro v hv
      rcases F.grid v w with c|⟨u,a,hu⟩
      · exact c
      exact ((F.rest_pos.mpr ⟨_,mem_inter.mpr ⟨hu,hv⟩⟩).ne' (g.far _ e _ (.inr a))).elim
    have p := F.pay_full co
    rw [g.far _ e _ near_self,excess] at p
    have out : w ∉ F.spare I := fun b => mem_O.mp (mem_filter.mp b).1 (sees_self e)
    simp only [e,ite_true,out,ite_false] at *
    omega
  rw [ite_eq_right e] at f t
  rw [ite_eq_right e]
  by_cases s : w ∈ F.spare I
  · rw [ite_eq_left s]
    obtain ⟨o,i,b⟩ := mem_filter.mp s
    cases i
    · rw [ite_eq_left (And.intro o b)] at f
      omega
    · rw [ite_eq_left (And.intro o b)] at t
      omega
  rw [ite_eq_right s]
  omega

theorem held (g : F.Island I) (i : Bool) (u v : W) (uh : u ∈ I) (a : H.Adj v u)
    (hv : 0 < F.m i v) : v ∈ F.hold I i := by
  have ne : v ∉ I := fun e => g.ind _ e _ uh a
  have o : v ∉ O H I := fun e => mem_O.mp e ⟨_,uh,.inr a.symm⟩
  exact mem_filter.mpr ⟨mem_univ _,hv,by rw [ite_eq_right ne]; exact .inl o⟩

theorem total (g : F.Island I) (i : Bool) {A B : Finset W} (a : Cov H A (F.bare I i))
    (b : Cov H B (F.need I i)) :
    Cov H (F.hold I i ∪ A ∪ B) univ := by
  apply F.block_cover i
  · exact fun _ hc => mem_union_left _ (mem_union_left _ (F.hold_center hc))
  intro w p
  by_cases k : Sees H (F.hold I i) w
  · exact k.mono (fun _ h => mem_union_left _ (mem_union_left _ h))
  have notHeld : w ∉ F.hold I i := fun g => k (sees_self g)
  have wi : w ∉ I := by
    intro e
    have nc : ¬ Cov G (F.X w) (F.A i) := fun c =>
      notHeld (mem_filter.mpr ⟨mem_univ _,p,by rwa [ite_eq_left e]⟩)
    obtain ⟨v,adj,hp⟩ := F.gap nc
    exact k ⟨_,g.held i _ _ e adj (F.block_pos.mpr hp),.inr adj⟩
  have wo : w ∈ O H I := by
    by_contra no
    exact notHeld (mem_filter.mpr ⟨mem_univ _,p,by rw [ite_eq_right wi]; exact .inl no⟩)
  have off : F.b i ∉ F.X w := fun h => notHeld (F.hold_center h)
  by_cases h : ∃ v, H.Adj v w ∧ 0 < F.m i v
  · have j : w ∈ F.book I i := mem_filter.mpr ⟨wo,p,off,h⟩
    exact (b _ (mem_filter.mpr ⟨j,k⟩)).mono subset_union_right
  have iso : ∀ v, H.Adj v w → F.m i v = 0 :=
    fun v adj => Nat.eq_zero_of_not_pos fun m => h ⟨v,adj,m⟩
  exact (a _ (mem_filter.mpr ⟨wo,p,off,iso⟩)).mono
    (fun _ e => mem_union_left _ (mem_union_right _ e))

end Island
end Board
end Vz
end
end

section
-- VzTrouble
/-!
The two-block ledger at a zero column. The first reduction is the
project's Frame.Changes.empty argument (VzExpose), now on a Board
and using only the disappearance of all original witnesses.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Board

variable {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W} {F : Board G H}

theorem Changes.empty {T : Finset W} {z : W} {c : Bool} (h : F.Changes T)
    (hz : F.r z = 0) (q : F.Quiet z)
    (gone : ∀ u, Near H u z → F.token c u → u ∈ T) :
    F.X z = ∅ ∧ ∀ i, ∃ u ∈ T, H.Adj u z ∧ F.token c u ∧ F.aux i u := by
  obtain ⟨u,a,t⟩ := F.first (c := c) hz q
  have U := gone u (.inr a) t
  obtain ⟨v,b,ne,s⟩ := F.second hz a t (h.bad _ U) (h.quiet _ U) q
  have V' := gone v (.inr b) s
  obtain ⟨i,hi⟩ := F.bad_aux (h.bad _ U)
  obtain ⟨j,hj⟩ := F.bad_aux (h.bad _ V')
  have dij : i ≠ j := by
    rintro rfl
    exact ne (h.separate c i _ _ z V' U s t hj hi (.inr b.symm) (.inr a.symm))
  have yes : ∀ k, ∃ w ∈ T, H.Adj w z ∧ F.token c w ∧ F.aux k w := by
    intro k
    have cases : k=i ∨ k=j := by cases i <;> cases j <;> cases k <;> simp_all
    rcases cases with rfl|rfl
    · exact ⟨_,U,a,t,hi⟩
    · exact ⟨_,V',b,s,hj⟩
  refine ⟨?_,yes⟩
  have m : ∀ k, F.m k z = 0 := by
    intro k
    obtain ⟨w,hw,adj,_,aug⟩ := yes k
    exact (h.quiet _ hw).2 k aug _ adj.symm
  rw [← card_eq_zero,F.col_card,m,m,hz]

theorem bad_label {c : Bool} {u : W} (t : F.token c u) (bad : F.bad u) :
    ∃ p ∈ F.X u, p ∈ F.C c :=
  t.resolve_right (by have := F.bad_r bad; omega)

theorem bad_unique {c : Bool} {u : W} {p x : V} (bad : F.bad u)
    (pu : p ∈ F.X u) (pc : p ∈ F.C c) (xu : x ∈ F.X u) (xr : x ∈ F.R) : x = p :=
  card_le_one.mp (show (F.rest u).card ≤ 1 from (F.bad_r bad).le)
    x (mem_inter.mpr ⟨xu,xr⟩) p (mem_inter.mpr ⟨pu,F.stable.sub c pc⟩)

theorem single_arm {c i : Bool} {u : W} {p : V}
    (bad : F.bad u) (quiet : F.Quiet u) (pu : p ∈ F.X u) (pc : p ∈ F.C c)
    (aux : F.aux i u) (out : ¬ F.aux (!i) u) :
    ∃ a ∈ F.A i, Cov G {p,a} (F.A i) ∧ Cov G {p,a} (F.C (!c)) := by
  obtain ⟨one,full⟩ := F.charge_zero
    (Nat.eq_zero_of_le_zero (quiet.1 ▸ F.charge_le i u)) (F.aux_pos aux)
  obtain ⟨a,ha,_⟩ := aux
  have restrict (x) (hx : x ∈ F.X u) : x ∈ ({p,a} : Finset V) ∨ x = F.b (!i) := by
    by_cases xr : x ∈ F.R
    · exact .inl (mem_insert.mpr (.inl (bad_unique bad pu pc hx xr)))
    by_cases ix : x ∈ F.A i
    · have xa := card_le_one.mp (show (F.block i u).card ≤ 1 from one.le)
        x (mem_inter.mpr ⟨hx,ix⟩) a ha
      exact .inl (mem_insert_of_mem (mem_singleton.mpr xa))
    have jx : x ∈ F.A (!i) := by
      rcases F.parts x with h|h|h
      · cases i
        · contradiction
        · exact h
      · cases i
        · exact h
        · contradiction
      · contradiction
    exact .inr (by_contra fun ne => out ⟨x,mem_inter.mpr ⟨hx,jx⟩,ne⟩)
  refine ⟨a,(mem_inter.mp ha).2,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,e⟩ := full t ht
    rcases restrict x hx with m|rfl
    · exact ⟨x,m,e⟩
    · exact (disjoint_left.mp (F.sep' i) ht (F.mem_A.mpr e.symm)).elim
  · intro t ht
    have tok : F.token c u := .inl ⟨p,pu,pc⟩
    obtain ⟨x,hx,e⟩ := F.needs (F.bad_missing bad tok) t ht
    rcases restrict x hx with m|rfl
    · exact ⟨x,m,e⟩
    · exact (F.out (F.stable.sub _ ht) _ e).elim

theorem Changes.expose {T : Finset W} {z : W} {c : Bool} (h : F.Changes T)
    (hz : F.r z = 0) (q : F.Quiet z)
    (gone : ∀ u, Near H u z → F.token c u → u ∈ T) :
    Trouble G F.b F.C ∧ ∃ p q, F.C c = {p,q} ∧ ¬ Near G p q := by
  obtain ⟨empty,each⟩ := h.empty hz q gone
  obtain ⟨u,ut,uz,tu,au⟩ := each false
  obtain ⟨v,vt,vz,tv,av⟩ := each true
  have bu := h.bad _ ut
  have bv := h.bad _ vt
  obtain ⟨p,pu,pc⟩ := bad_label tu bu
  obtain ⟨r,rv,rc⟩ := bad_label tv bv
  have pair : F.C c = {p,r} := by
    ext x
    rw [mem_insert,mem_singleton]
    refine ⟨fun xc => ?_,fun m => m.elim (fun e => e.symm ▸ pc) (fun e => e.symm ▸ rc)⟩
    obtain ⟨w,wz,xw⟩ := F.horiz (show ¬ Sees G (F.X z) x by simp [empty,Sees])
    have tw : F.token c w := .inl ⟨x,xw,xc⟩
    have wt := gone w (.inr wz) tw
    obtain ⟨i,ai⟩ := F.bad_aux (h.bad _ wt)
    cases i
    · have wu := h.separate c false _ _ z wt ut tw tu ai au (.inr wz.symm) (.inr uz.symm)
      exact .inl (bad_unique bu pu pc (wu ▸ xw) (F.stable.sub _ xc))
    · have wv := h.separate c true _ _ z wt vt tw tv ai av (.inr wz.symm) (.inr vz.symm)
      exact .inr (bad_unique bv rv rc (wv ▸ xw) (F.stable.sub _ xc))
  have far : ¬Near G p r := by
    intro e
    apply F.missed tu bu (h.quiet u ut)
    intro x hx
    rw [pair,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact sees_self pu
    · exact ⟨p,pu,e⟩
  have ne : u ≠ v := by
    rintro rfl
    exact far (.inl (bad_unique bu pu pc rv (F.stable.sub _ rc)).symm)
  have nu : ¬F.aux true u := fun a =>
    ne (h.separate c true _ _ z ut vt tu tv a av (.inr uz.symm) (.inr vz.symm))
  have nv : ¬F.aux false v := fun a =>
    ne (h.separate c false _ _ z ut vt tu tv au a (.inr uz.symm) (.inr vz.symm))
  obtain ⟨a,ha,la,ca⟩ := single_arm bu (h.quiet u ut) pu pc au nu
  obtain ⟨d,hd,ld,cd⟩ := single_arm bv (h.quiet v vt) rv rc av nv
  exact ⟨⟨c,p,r,a,d,pair,far,ha,hd,la,ld,ca,cd⟩,p,r,pair,far⟩

end Vz.Board
end
end

section
-- VzPaid
/-!
Preservation of both colors under the two-block delivery rule.
At a quiet zero, a missing color would activate the pair constraint
on two distinct old witnesses. At a good positive column both original
witnesses already lie outside the pool.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vz.Board

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {F : Board G H} {I T : Finset W}

theorem Pool.toChanges (h : F.Pool I T) : F.Changes T where
  bad _ hu := (mem_filter.mp (h.sub hu)).2.1
  quiet _ hu := F.debt_quiet (mem_filter.mp (h.sub hu)).2.2
  separate _ i u v z hu hv _ _ au av zu zv :=
    h.sep i u hu au v hv av z zu.symm zv.symm

theorem Pool.paid_zero (h : F.Pool I T) (geo : ¬ Trouble G F.b F.C ∨ Safe G F.b F.C)
    {X : Palette W} (d : Delivery H F.P T F.active X) {w : W}
    (q : F.Quiet w) (hw : F.r w = 0) : Palette.Has H X w := by
  intro c
  by_contra no
  have gone (u : W) (n : Near H u w) (t : F.token c u) : u ∈ T := by
    by_contra out
    exact no ⟨u,d.stay c u (F.mem_P.mpr t) out,n⟩
  have ch := h.toChanges
  obtain ⟨trouble,pair⟩ := ch.expose hw q gone
  have active : F.active c := ⟨geo.resolve_left (not_not.mpr trouble),pair⟩
  obtain ⟨u,a,tu⟩ := F.first (c := c) hw q
  have ut := gone u (.inr a) tu
  obtain ⟨v,b,ne,tv⟩ := F.second hw a tu (ch.bad u ut) (ch.quiet u ut) q
  rcases d.pair c active u (F.mem_P.mpr tu) v (F.mem_P.mpr tv) ne.symm w
      (.inr a) (.inr b) with left|right
  · exact no ⟨u,left,.inr a⟩
  · exact no ⟨v,right,.inr b⟩

theorem Pool.paid_good (h : F.Pool I T) {X : Palette W} (d : Delivery H F.P T F.active X)
    {w : W} (p : 0 < F.r w) (good : ¬ F.bad w) : Palette.Has H X w := by
  obtain ⟨c,t⟩ := F.has_token p
  have r : F.reads (!c) w := by_contra fun no => good ⟨c,t,no⟩
  obtain ⟨v,a,tv⟩ := r
  have gv : ¬ F.bad v := F.good_pair a tv (by simpa using t)
  have ch := h.toChanges
  have keep := d.stay c w (F.mem_P.mpr t) (fun hw => good (ch.bad _ hw))
  have other := d.stay (!c) v (F.mem_P.mpr tv) (fun hv => gv (ch.bad _ hv))
  exact Palette.has_iff (sees_self keep) ⟨v,other,a⟩

end Vz.Board
end
end

section
-- VzWitness
/-!
A movable ticket selects one of its isolated auxiliary blocks. A nonempty
zero column excludes any block it hits. With no spare, a lone active
witness would force a single vertex to dominate all other labels.
-/

open Finset
open scoped Classical
noncomputable section

namespace Vz.Board

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {F : Board G H} {I T : Finset W}

private theorem Pool.witness_aux (h : F.Pool I T) {u : W} (hu : u ∈ T) :
    F.aux (F.role u) u := by
  have bad : F.bad u := (mem_filter.mp (h.sub hu)).2.1
  by_cases ht : F.aux true u
  · simpa only [role, decide_eq_true ht] using ht
  obtain ⟨i,hi⟩ := F.bad_aux bad
  cases i
  · simpa only [role, decide_eq_false ht] using hi
  · exact (ht hi).elim

theorem Pool.pack (h : F.Pool I T) :
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∀ z, Near H u z → Near H v z → F.role u ≠ F.role v := by
  intro u hu v hv ne z nu nv eq
  exact ne (h.sep _ u hu (h.witness_aux hu) v hv (eq.symm ▸ h.witness_aux hv) z nu nv)

private theorem Pool.witness_empty (h : F.Pool I T) {z u : W} (hz : F.r z = 0)
    (hu : u ∈ T) (nu : Near H u z) : F.m (F.role u) z = 0 := by
  obtain ⟨bad,db⟩ := (mem_filter.mp (h.sub hu)).2
  have adj : H.Adj u z := nu.resolve_left (fun e => by
    have one := F.bad_r bad
    rw [e,hz] at one
    contradiction)
  exact (F.debt_quiet db).2 _ (h.witness_aux hu) z adj.symm

theorem Pool.same_role (h : F.Pool I T) {z w u v : W} {i : Bool}
    (pz : 0 < F.m i z) (pw : 0 < F.m i w) (rz : F.r z = 0) (rw : F.r w = 0)
    (hu : u ∈ T) (hv : v ∈ T) (nu : Near H u z) (nv : Near H v w) :
    F.role u = F.role v := by
  have a : F.role u ≠ i := fun e => pz.ne' (e ▸ h.witness_empty rz hu nu)
  have b : F.role v ≠ i := fun e => pw.ne' (e ▸ h.witness_empty rw hv nv)
  revert a b
  cases F.role u <;> cases F.role v <;> cases i <;> decide

theorem Pool.fixed_ticket (h : F.Pool I T) {z : W} {c : Bool} {u : W}
    (hz : F.r z = 0) (sp : z ∉ F.spare I) (o : z ∈ O H I) (non : (F.X z).Nonempty)
    (hu : u ∈ T) (nu : Near H u z) (tu : F.token c u) (act : F.active c) :
    ∃ v, Near H v z ∧ v ∉ T ∧ 0 < F.r v := by
  obtain ⟨safe,p,q,cl,apart⟩ := act
  have ru := F.bad_r (mem_filter.mp (h.sub hu)).2.1
  obtain ⟨t,ht,tc⟩ := tu.resolve_right (by omega)
  have safe_t : ∀ x, ¬ Spans G x (F.R.erase t) := by
    rw [cl] at tc
    rcases mem_insert.mp tc with e|e
    · subst t
      exact safe c p q cl apart
    · have et := mem_singleton.mp e
      subst t
      exact safe c q p (cl.trans (pair_comm p q)) (fun h' => apart h'.symm)
  have empty := h.witness_empty hz hu nu
  have sz := F.col_card z
  have b : (F.X z).card ≤ 1 := by
    have t0 := F.small o sp false
    have t1 := F.small o sp true
    cases e : F.role u <;> rw [e] at empty <;> omega
  have occ : ∃ i, 0 < F.m i z := by
    have := card_pos.mpr non
    by_cases hf : 0 < F.m false z
    · exact ⟨false,hf⟩
    · exact ⟨true,by omega⟩
  obtain ⟨i,hi⟩ := occ
  obtain ⟨x,hx⟩ := non
  have miss := safe_t x
  unfold Spans at miss
  push Not at miss
  obtain ⟨y,hy,no⟩ := miss
  obtain ⟨ne,hr⟩ := mem_erase.mp hy
  have unseen : ¬ Sees G (F.X z) y := by
    rintro ⟨a,ha,adj⟩
    exact no ((card_le_one.mp b a ha x hx) ▸ adj)
  obtain ⟨v,av,yv⟩ := F.horiz unseen
  have yr : y ∈ F.rest v := mem_inter.mpr ⟨yv,hr⟩
  refine ⟨v, .inr av, ?_, F.rest_pos.mpr ⟨y,yr⟩⟩
  intro hv
  have vu : v ≠ u := by
    rintro rfl
    exact ne (card_le_one.mp (show (F.rest v).card ≤ 1 from ru.le) _ yr _
      (mem_inter.mpr ⟨ht,F.stable.sub c tc⟩))
  exact h.pack v hv u hu vu z (.inr av) nu (h.same_role hi hi hz hz hv hu (.inr av) nu)

end Vz.Board

end
end

section
-- VzAlive
open Finset
open scoped Classical
noncomputable section

namespace Vz
variable {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
namespace Board
variable (F : Board G H)


variable [Fintype W]

def openSet (I : Finset W) := (O H I).filter fun w =>
  w ∉ F.spare I ∧ ∃ i, w ∈ F.book I i

theorem P_le : Palette.price F.P ≤ ∑ w, F.r w := by
  unfold Palette.price P
  rw [card_filter,card_filter,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  split
  next a =>
    split
    next b => exact F.token_both a b
    next => have := F.token_pos a; omega
  next =>
    split
    next b => have := F.token_pos b; omega
    next => omega

variable {F} {I T : Finset W} {X : Palette W}

theorem Pool.any_fixed (d : Delivery H F.P T F.active X)
    {v w : W} (n : Near H v w) (out : v ∉ T) (p : 0 < F.r v) :
    Palette.Any H X w := by
  obtain ⟨c,t⟩ := F.has_token p
  exact ⟨c,_,d.stay c v (F.mem_P.mpr t) out,n⟩

theorem Pool.open_alive (h : F.Pool I T) (g : F.Island I)
    (d : Delivery H F.P T F.active X) :
    ∀ w ∈ F.openSet I, Palette.Any H X w := by
  intro w hw
  obtain ⟨o,s,i,bk⟩ := mem_filter.mp hw
  have nt : w ∉ T := fun u => (mem_filter.mp (h.sub u)).2.2.2.2 i bk
  rcases Nat.eq_zero_or_pos (F.r w) with z|p
  · obtain ⟨u,a,p⟩ := g.reach w (mem_O.mp o)
    by_cases e : u ∈ T
    · obtain ⟨c,t⟩ := F.has_token p
      by_cases ac : F.active c
      · obtain ⟨x,xx⟩ := F.block_pos.mp (mem_filter.mp bk).2.1
        obtain ⟨v,n,k,r⟩ := h.fixed_ticket z s o ⟨_,(mem_inter.mp xx).1⟩ e a t ac
        exact Pool.any_fixed d n k r
      rcases d.keep c ac _ (F.mem_P.mpr t) with f|f
      · exact ⟨_,_,f,a⟩
      · exact ⟨_,_,f,a⟩
    exact Pool.any_fixed d a e p
  · exact Pool.any_fixed d near_self nt p

theorem Pool.rest_paid (h : F.Pool I T) (g : F.Island I)
    (geo : ¬ Trouble G F.b F.C ∨ Safe G F.b F.C)
    (d : Delivery H F.P T F.active X)
    {Z : Palette W} {L : Finset W} (s : L ⊆ F.spare I)
    (out : ∀ w ∈ L, ∀ u ∈ T, ¬ Near H u w)
    (free : ∀ w, w ∈ F.loose I ∨ (w ∈ F.spare I ∧ w ∉ L) → Palette.Has H (Palette.union X Z) w) :
    ∃ Y : Palette W, Palette.price Y ≤ L.card + Palette.price Z + 2*I.card ∧
      ∀ w, w ∉ F.openSet I → Palette.Has H (Palette.union X Y) w := by
  have alive : ∀ w ∈ L, Palette.Any H X w := by
    intro w hw
    obtain ⟨v,n,p⟩ := g.reach w (mem_O.mp (mem_filter.mp (s hw)).1)
    exact Pool.any_fixed d n (fun k => out w hw v k n) p
  obtain ⟨A,ap,ac⟩ := Palette.fulfill H X L alive
  let Y := Palette.union (Palette.union A Z) (Palette.double I)
  have yy (i) : A i ⊆ Y i := fun _ a => mem_union_left _ (mem_union_left _ a)
  have zz (i) : Z i ⊆ Y i := fun _ a => mem_union_left _ (mem_union_right _ a)
  have mono {U : Palette W} (sm : ∀ i, U i ⊆ Y i) {w}
      (co : Palette.Has H (Palette.union X U) w) : Palette.Has H (Palette.union X Y) w :=
    fun i => (co i).mono (union_subset_union Subset.rfl (sm i))
  refine ⟨Y,?_,?_⟩
  · have y1 := Palette.price_union A Z
    have y2 := Palette.price_union (Palette.union A Z) (Palette.double I)
    rw [Palette.price_double] at y2
    unfold Y
    omega
  intro w nw
  by_cases o : w ∈ O H I
  · by_cases sw : w ∈ F.spare I
    · by_cases wl : w ∈ L
      · exact mono yy (ac _ wl)
      exact mono zz (free _ (.inr ⟨sw,wl⟩))
    have debt : F.Debt I w :=
      ⟨o,sw,fun i wi => nw (mem_filter.mpr ⟨o,sw,i,wi⟩)⟩
    rcases Nat.eq_zero_or_pos (F.r w) with z|p
    · exact (h.paid_zero geo d (F.debt_quiet debt) z).left
    by_cases bw : F.bad w
    · exact mono zz (free _ (.inl (mem_filter.mpr ⟨mem_univ _,bw,debt⟩)))
    exact (h.paid_good d p bw).left
  · have k : Sees H I w := by_contra fun no => o (mem_O.mpr no)
    exact fun _ => k.mono (fun _ e => mem_union_right _ (mem_union_right _ e))

end Board
end Vz
end
end

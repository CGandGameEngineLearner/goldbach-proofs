import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.EdgeSplit

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.CutData
/-!
# Open root components and the unrooted cut data

A cut record contains one open component and a multiset of closed ones.
The size of the open component is stored minus one. Keeping the new edge
has weight 1-y and dropping it has weight y. All calculations take place
in the same bivariate polynomial ring as the branch encoding.
-/

noncomputable section
open Polynomial
namespace D7.Cuts
open D7.Edges

abbrev Part := Multiset ℕ

structure Record where
  extra : ℕ
  closed : Part

def close (a : Record) : Part := (a.extra + 1) ::ₘ a.closed

def join (a b : Record) : Record :=
  ⟨a.extra + b.extra + 1, a.closed + b.closed⟩

def dropEdge (a b : Record) : Record :=
  ⟨a.extra, a.closed + close b⟩

abbrev Table := List Record

def graft (s t : Table) : Table :=
  s.flatMap fun a => t.flatMap fun b => [join a b, dropEdge a b]

def leaf : Table := [⟨0, 0⟩]

def y' : P := C y
def q : P := 1 - y'

def keepMass (parts : Part) : P := (parts.map (fun k => q^(k-1))).prod
def marks (parts : Part) : P := (parts.map (fun k => (X : P)^k)).sum
def weight (a : Record) : P :=
  q^a.extra * keepMass a.closed * y'^a.closed.card

def rootTerm (a : Record) : P := weight a * X^(a.extra+1)
def otherTerm (a : Record) : P := weight a * marks a.closed

def score (parts : Part) : P :=
  keepMass parts * y'^(parts.card-1) * marks parts

lemma score_close (a : Record) :
    score (close a) = rootTerm a + otherTerm a := by
  simp only [score, close, keepMass, marks, Multiset.map_cons, Multiset.prod_cons,
    Multiset.sum_cons, Multiset.card_cons, Nat.add_sub_cancel, rootTerm, otherTerm,
    weight, mul_add]

lemma weight_join (a b : Record) :
    weight (join a b) = q * weight a * weight b := by
  simp only [weight, join, keepMass, Multiset.map_add, Multiset.prod_add,
    Multiset.card_add, pow_add, pow_one]
  ring

lemma weight_drop (a b : Record) :
    weight (dropEdge a b) = y' * weight a * weight b := by
  simp only [weight, dropEdge, close, keepMass, Multiset.map_add, Multiset.map_cons,
    Multiset.prod_add, Multiset.prod_cons, Multiset.card_add, Multiset.card_cons,
    Nat.add_sub_cancel, pow_add, pow_one]
  ring

lemma weight_step (a b : Record) :
    weight (join a b) + weight (dropEdge a b) = weight a * weight b := by
  rw [weight_join, weight_drop, q]
  ring

lemma root_step (a b : Record) :
    rootTerm (join a b) + rootTerm (dropEdge a b) =
      rootTerm a * (q * rootTerm b + y' * weight b) := by
  rw [rootTerm, rootTerm, weight_join, weight_drop]
  simp only [join, dropEdge, rootTerm, pow_add, pow_one]
  ring

lemma other_step (a b : Record) :
    otherTerm (join a b) + otherTerm (dropEdge a b) =
      otherTerm a * weight b + weight a * (otherTerm b + y' * rootTerm b) := by
  rw [otherTerm, otherTerm, weight_join, weight_drop]
  simp only [join, dropEdge, close, otherTerm, marks, Multiset.map_add, Multiset.sum_add,
    Multiset.map_cons, Multiset.sum_cons, rootTerm, q]
  ring

def total (f : Record → P) (s : Table) : P := (s.map f).sum

lemma flat_total {α : Type} (l : List α) (f : Record → P) (g : α → Table) :
    total f (l.flatMap g) = (l.map fun a => total f (g a)).sum := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    unfold total at *
    rw [List.map_append, List.sum_append, ih]

lemma total_graft (f : Record → P) (s t : Table) :
    total f (graft s t) =
      (s.map (fun a => (t.map fun b => f (join a b) + f (dropEdge a b)).sum)).sum := by
  simp only [graft, flat_total]
  simp [total]

def mass := total weight
def opened := total rootTerm
def outside := total otherTerm

lemma mass_graft (s t : Table) : mass (graft s t) = mass s * mass t := by
  unfold mass
  rw [total_graft]
  simp only [weight_step, List.sum_map_mul_left,
    List.sum_map_mul_right, total]

lemma opened_graft (s t : Table) :
    opened (graft s t) = opened s * (q * opened t + y' * mass t) := by
  simp only [opened, mass]
  rw [total_graft]
  simp only [root_step, List.sum_map_mul_left, List.sum_map_add,
    List.sum_map_mul_right, total]

lemma outside_graft (s t : Table) :
    outside (graft s t) =
      outside s * mass t + mass s * (outside t + y' * opened t) := by
  simp only [outside, mass, opened]
  rw [total_graft]
  simp only [other_step, List.sum_map_add,
    List.sum_map_mul_left, List.sum_map_mul_right, total]

/-- The coefficient table of the ordinary component-size polynomial.
Repeated partitions keep their multiplicities. -/
def data (s : Table) : Multiset Part := ↑(s.map close)

lemma read_data (s : Table) :
    ((data s).map score).sum = opened s + outside s := by
  simp only [data, Multiset.map_coe, List.map_map, Function.comp_def, score_close,
    opened, outside, total, Multiset.sum_coe, List.sum_map_add]

end D7.Cuts
end

-- Original module D7.Allocation
/-!
# Separation from the full cut coefficient table

No root is marked in the input table. The open component only serves
to compute it. Neither the order of the branches in an enumeration
nor the orientation of the distinguished edge is supplied by the input.
-/

noncomputable section
open Polynomial
namespace D7.Cuts
open D7.Edges

def rescale : P →+* P := compRingHom (X * q)

lemma rescale_X : rescale X = X * q := X_comp

lemma rescale_C (c : R) : rescale (C c) = C c := C_comp

lemma rescale_injective : Function.Injective rescale := by
  intro p r h
  have hz : (p-r).comp (X * q) = 0 := by
    change rescale (p-r) = 0
    rw [map_sub, h, sub_self]
  rcases comp_eq_zero_iff.mp hz with h0 | ⟨_,h0⟩
  · exact sub_eq_zero.mp h0
  · exfalso
    have he := congrArg (fun f : P => f.coeff 1) h0
    have hq : (1 : R) - y = 0 := by
      simpa [q, y', coeff_sub] using he
    have ht := congrArg (fun f : R => f.coeff 0) hq
    simp [y] at ht

/-- Make a new root and attach one edge per child. -/
def sprout {α : Type} (branch : α → Table) : List α → Table
  | [] => leaf
  | a :: l => graft (sprout branch l) (branch a)

def rooted : (n : ℕ) → Shape n → Table
  | 0, _ => leaf
  | n+1, s => sprout (rooted n) (Multiset.toList s)

def centre {n : ℕ} (s : Multiset (Shape n)) : Table :=
  sprout (rooted n) s.toList

def Good {n : ℕ} (s : Shape n) : Prop :=
  mass (rooted n s) = 1 ∧
  q * opened (rooted n s) + y' = rescale (code n s) ∧
  q * (outside (rooted n s) + y' * opened (rooted n s)) = rescale (exterior n s)

lemma leaf_values : mass leaf = 1 ∧ opened leaf = X ∧ outside leaf = 0 := by
  simp [mass, opened, outside, total, rootTerm, otherTerm, weight, keepMass, marks, leaf]

lemma sprout_values (n : ℕ) (ih : ∀ s : Shape n, Good s) (l : List (Shape n)) :
    let t := sprout (rooted n) l
    mass t = 1 ∧
    q * opened t = rescale (X * forest (n := n) (↑l)) ∧
    q * outside t = rescale (((↑l : Multiset (Shape n)).map (exterior n)).sum) := by
  obtain ⟨hm,ho,he⟩ := leaf_values
  induction l with
  | nil =>
    simp [sprout, hm, ho, he, forest, rescale_X, mul_comm q]
  | cons a l h =>
    obtain ⟨ma,oa,ea⟩ := ih a
    obtain ⟨ml,ol,el⟩ := h
    dsimp only [sprout]
    have coe : (↑(a :: l) : Multiset (Shape n)) = a ::ₘ (↑l : Multiset (Shape n)) := rfl
    rw [mass_graft, ma, ml, mul_one, opened_graft, outside_graft, ma, ml, mul_one,
      mul_one, one_mul, oa, coe]
    unfold forest at *
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    refine ⟨rfl, ?_, ?_⟩
    · rw [← mul_assoc, ol, ← map_mul]
      congr 1
      ring
    · rw [mul_add, el, ea, map_add, add_comm]

theorem rooted_values (n : ℕ) (s : Shape n) : Good s := by
  induction n with
  | zero =>
    obtain ⟨a,b,c⟩ := leaf_values
    simp [Good, rooted, a, b, c, Edges.code, exterior, rescale_X, rescale_C, y']
    constructor <;> ring
  | succ n ih =>
    change Multiset (Shape n) at s
    have hs := sprout_values n ih (Multiset.toList s)
    simp only [Multiset.coe_toList] at hs
    obtain ⟨hm, ho, he⟩ := hs
    unfold Good
    simp only [rooted, Edges.code, exterior]
    rw [hm, ho, map_add, rescale_C]
    refine ⟨rfl, rfl, ?_⟩
    rw [mul_add, he, mul_left_comm q, ho, map_add, mul_assoc (C y), map_mul (f := rescale) (C y),
      rescale_C]
    exact add_comm _ _

theorem centre_values {n : ℕ} (s : Multiset (Shape n)) :
    mass (centre s) = 1 ∧
    q * opened (centre s) = rescale (X * forest s) ∧
    q * outside (centre s) = rescale ((s.map (exterior n)).sum) := by
  simpa only [centre, Multiset.coe_toList] using sprout_values n (rooted_values n) s.toList

def cutTable {n : ℕ} (s t : Multiset (Shape n)) : Multiset Part :=
  data (graft (centre s) (centre t))

theorem value_from_cuts {n : ℕ} (s t : Multiset (Shape n)) :
    q * ((cutTable s t).map score).sum = rescale (value s t) := by
  obtain ⟨ms,os,es⟩ := centre_values s
  obtain ⟨mt,ot,et⟩ := centre_values t
  unfold cutTable value
  rw [read_data, opened_graft, outside_graft, ms, mt, mul_one, mul_one, one_mul,
    Multiset.map_add, Multiset.sum_add]
  simp only [map_add, map_mul, map_pow, rescale_C, rescale_X] at *
  rw [← es, ← et]
  unfold y' at *
  linear_combination (q * opened (centre t) + C y) * os +
    (X * q * rescale (forest s) + C y) * ot

/-- The ordinary cut data and the unassigned branch pool recover both sides. -/
theorem allocate {n : ℕ} (s t u v : Multiset (Shape n))
    (pool : s + t = u + v) (invariant : cutTable s t = cutTable u v) :
    s = u ∧ t = v ∨ s = v ∧ t = u := by
  apply separate s t u v pool
  apply rescale_injective
  rw [← value_from_cuts, ← value_from_cuts, invariant]

/-- All rooted branches left by deleting the two centres have height at most two. -/
theorem diameter_seven_allocation (s t u v : Multiset (Shape 2))
    (pool : s + t = u + v) (invariant : cutTable s t = cutTable u v) :
    s = u ∧ t = v ∨ s = v ∧ t = u :=
  allocate s t u v pool invariant

end D7.Cuts
end

-- Original module D7.StateLabels
/-!
# Types after deleting all leaves

The root of a side has a distinguished parent across the middle edge.
Its two labels count, respectively, non-leaf and leaf children. A
nonempty side makes the root a non-leaf in the original tree.
-/

noncomputable section
namespace D7.State
open D7.Edges

def arity : (n : ℕ) → Shape n → ℕ
  | 0, _ => 0
  | n+1, x => (x : Multiset (Shape n)).card

def label {n : ℕ} (s : Multiset (Shape n)) : ℕ × ℕ :=
  ((s.filter fun x => arity n x ≠ 0).card, (s.filter fun x => arity n x = 0).card)

def below : (n : ℕ) → Shape n → Multiset (ℕ × ℕ)
  | 0, _ => 0
  | n+1, x =>
    let s : Multiset (Shape n) := x
    if s.card = 0 then 0 else label s ::ₘ (s.map (below n)).sum

def types {n : ℕ} (s : Multiset (Shape n)) : Multiset (ℕ × ℕ) :=
  label s ::ₘ (s.map (below n)).sum

def leaves {n : ℕ} (s : Multiset (Shape n)) : ℕ :=
  ((types s).map Prod.snd).sum

lemma label_size {n : ℕ} (s : Multiset (Shape n)) :
    (label s).1 + (label s).2 = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [label]
  | cons x s ih =>
    by_cases h : arity n x = 0 <;> simp [label,h] at * <;> omega

lemma labels_sum {n : ℕ} {s : Multiset (Shape n)} {p : ℕ × ℕ}
    (hp : p ∈ (s.map (below n)).sum) : ∃ x ∈ s, p ∈ below n x := by
  induction s using Multiset.induction_on with
  | empty => simp at hp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add] at hp
    rcases hp with h|h
    · exact ⟨x,Multiset.mem_cons_self _ _,h⟩
    obtain ⟨y,hy,hp⟩ := ih h
    exact ⟨y,Multiset.mem_cons_of_mem hy,hp⟩

lemma below_pos (n : ℕ) (x : Shape n) {p : ℕ × ℕ}
    (hp : p ∈ below n x) : 0 < p.1 + p.2 := by
  induction n with
  | zero => simp [below] at hp
  | succ n ih =>
    change Multiset (Shape n) at x
    by_cases h : x.card = 0
    · simp [below,h] at hp
    simp only [below,h,ite_false,Multiset.mem_cons] at hp
    rcases hp with rfl|hp
    · rw [label_size]; exact Nat.pos_of_ne_zero h
    obtain ⟨y,_,hy⟩ := labels_sum hp
    exact ih y hy

lemma types_pos {n : ℕ} {s : Multiset (Shape n)} (hs : s ≠ 0)
    {p : ℕ × ℕ} (hp : p ∈ types s) : 0 < p.1 + p.2 := by
  rw [types,Multiset.mem_cons] at hp
  rcases hp with rfl|hp
  · rw [label_size]; exact Multiset.card_pos.mpr hs
  obtain ⟨y,_,hy⟩ := labels_sum hp
  exact below_pos _ y hy

def leafCost (n : ℕ) (x : Shape n) : ℕ :=
  (if arity n x = 0 then 1 else 0) + ((below n x).map Prod.snd).sum

lemma leafCost_sum {n : ℕ} (s : Multiset (Shape n)) :
    (s.map (leafCost n)).sum = leaves s := by
  simp only [leaves,types,Multiset.map_cons,Multiset.sum_cons]
  induction s using Multiset.induction_on with
  | empty => simp [label]
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      Multiset.map_add,Multiset.sum_add]
    by_cases h : arity n x = 0 <;> simp [leafCost,label,h] <;> omega

lemma leafCost_succ {n : ℕ} {s : Multiset (Shape n)} (hs : s.card ≠ 0) :
    leafCost (n+1) s = leaves s := by
  simp [leafCost,arity,below,hs,leaves,types]

end D7.State
end

-- Original module D7.Gluing
/-!
# A bridge between two finite simple graphs

The spanning subgraphs of the joined graph are in bijection with
two spanning subgraphs and one bit for the bridge. The reachability
formulas hold without any acyclicity hypothesis on the halves.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Graph

variable {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
  (a : A) (b : B) (k : Bool)

/-- Keep the edge from a to b precisely when the bit is set. -/
def glue : SimpleGraph (A ⊕ B) where
  Adj
    | inl x, inl y => G.Adj x y
    | inr x, inr y => H.Adj x y
    | inl x, inr y => k = true ∧ x=a ∧ y=b
    | inr y, inl x => k = true ∧ x=a ∧ y=b
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact H.symm.symm _ _ h
  loopless := by
    constructor
    rintro (x|x)
    · exact G.loopless.irrefl x
    · exact H.loopless.irrefl x

abbrev Span {A : Type} (W : SimpleGraph A) := {S : SimpleGraph A // S ≤ W}

def assemble (i : Span G) (j : Span H) (edge : Bool) : Span (glue G H a b true) :=
  ⟨glue i.1 j.1 a b edge, by
    rintro (x|x) (y|y) h
    · exact i.2 h
    · exact ⟨rfl,h.2⟩
    · exact ⟨rfl,h.2⟩
    · exact j.2 h⟩

def restrictL (F : Span (glue G H a b true)) : Span G :=
  ⟨F.1.comap inl, fun {_ _} h => F.2 h⟩

def restrictR (F : Span (glue G H a b true)) : Span H :=
  ⟨F.1.comap inr, fun {_ _} h => F.2 h⟩

def bridgeBit (F : Span (glue G H a b true)) : Bool :=
  decide (F.1.Adj (inl a) (inr b))

lemma crossing (F : Span (glue G H a b true)) (x : A) (y : B) :
    F.1.Adj (inl x) (inr y) ↔ bridgeBit G H a b F = true ∧ x=a ∧ y=b := by
  rw [bridgeBit,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨_,rfl,rfl⟩ := F.2 h
    exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    exact h

def edgeEquiv : (Span G × Span H × Bool) ≃ Span (glue G H a b true) where
  toFun p := assemble G H a b p.1 p.2.1 p.2.2
  invFun F := (restrictL G H a b F, restrictR G H a b F, bridgeBit G H a b F)
  left_inv := by
    rintro ⟨i,j,e⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext
      exact SimpleGraph.ext rfl
    · apply Subtype.ext
      exact SimpleGraph.ext rfl
    · cases e <;> simp [bridgeBit,assemble,glue]
  right_inv := by
    intro F
    apply Subtype.ext
    apply SimpleGraph.ext
    funext x y
    apply propext
    cases x <;> cases y
    · rfl
    · exact (crossing G H a b F _ _).symm
    · exact (crossing G H a b F _ _).symm.trans (F.1.adj_comm _ _)
    · rfl

def flip : glue G H a b k ≃g glue H G b a k where
  toEquiv := Equiv.sumComm A B
  map_rel_iff' := by
    rintro (x|x) (y|y) <;> simp [glue,and_comm]

lemma travel {V W : Type} {S : SimpleGraph V} {T : SimpleGraph W}
    (f : V → W) (hf : ∀ ⦃u v⦄, S.Adj u v → T.Reachable (f u) (f v))
    {u v} (p : S.Reachable u v) : T.Reachable (f u) (f v) := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact Reachable.rfl
  | tail _ e ih => exact ih.trans (hf e)

lemma left_project {u v : A ⊕ B} (h : (glue G H a b k).Reachable u v) :
    G.Reachable (u.elim id (fun _ => a)) (v.elim id (fun _ => a)) := by
  refine travel (fun x => x.elim id (fun _ => a)) ?_ h
  rintro (x|x) (y|y) adj
  · exact Adj.reachable (G:=G) adj
  · obtain ⟨_,rfl,_⟩ := adj
    exact Reachable.rfl
  · obtain ⟨_,rfl,_⟩ := adj
    exact Reachable.rfl
  · exact Reachable.rfl

lemma right_project {u v : A ⊕ B} (h : (glue G H a b k).Reachable u v) :
    H.Reachable (u.elim (fun _ => b) id) (v.elim (fun _ => b) id) := by
  refine travel (fun x => x.elim (fun _ => b) id) ?_ h
  rintro (x|x) (y|y) adj
  · exact Reachable.rfl
  · obtain ⟨_,_,rfl⟩ := adj
    exact Reachable.rfl
  · obtain ⟨_,_,rfl⟩ := adj
    exact Reachable.rfl
  · exact Adj.reachable (G:=H) adj

lemma left_iff (x y : A) :
    (glue G H a b k).Reachable (inl x) (inl y) ↔ G.Reachable x y :=
  ⟨fun h => left_project G H a b k h, fun h => travel inl (fun {_ _} e => Adj.reachable e) h⟩

lemma right_iff (x y : B) :
    (glue G H a b k).Reachable (inr x) (inr y) ↔ H.Reachable x y :=
  ⟨fun h => right_project G H a b k h, fun h => travel inr (fun {_ _} e => Adj.reachable e) h⟩

lemma same_bank {u v : A ⊕ B} (h : (glue G H a b false).Reachable u v) :
    u.isLeft = v.isLeft := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail x y _ e ih =>
    apply ih.trans
    cases x <;> cases y <;> simp_all [glue]

lemma across_iff (x : A) (y : B) :
    (glue G H a b k).Reachable (inl x) (inr y) ↔
      k=true ∧ G.Reachable x a ∧ H.Reachable b y := by
  constructor
  · intro h
    refine ⟨?_,left_project G H a b k h,right_project G H a b k h⟩
    cases k
    · have h' := same_bank G H a b h
      contradiction
    · rfl
  · rintro ⟨rfl,hx,hy⟩
    have e : (glue G H a b true).Adj (inl a) (inr b) := ⟨rfl,rfl,rfl⟩
    exact ((left_iff G H a b true x a).mpr hx).trans
      (e.reachable.trans ((right_iff G H a b true b y).mpr hy))

end D7.Graph
end

-- Original module D7.Regions
/-!
# Counting components as sets of vertices

Finsets remove the repeated copies of a component reached from its
different vertices. Taking the cardinality only after this step preserves
the multiplicity of distinct components of the same size.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Graph
open D7.Cuts

variable {A B : Type} [Fintype A] [Fintype B]
  (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) (k : Bool)

def region (x : A) : Finset A := Finset.univ.filter (G.Reachable x)

@[simp] theorem mem_region {x y : A} : y ∈ region G x ↔ G.Reachable x y := by
  simp [region]

lemma region_pos (x : A) : 0 < (region G x).card :=
  Finset.card_pos.mpr ⟨x, (mem_region G).mpr Reachable.rfl⟩

lemma region_eq {x y : A} (h : G.Reachable x y) : region G x = region G y := by
  ext z
  simp only [mem_region]
  exact ⟨fun e => h.symm.trans e, fun e => h.trans e⟩

def blocks : Finset (Finset A) := Finset.univ.image (region G)

def rest : Finset (Finset A) :=
  (Finset.univ.filter (fun x => ¬ G.Reachable a x)).image (region G)

lemma mem_blocks {s : Finset A} : s ∈ blocks G ↔ ∃ x, region G x = s := by
  simp [blocks]

lemma mem_rest {s : Finset A} : s ∈ rest G a ↔ ∃ x, ¬ G.Reachable a x ∧ region G x = s := by
  simp [rest]

lemma missing : region G a ∉ rest G a := by
  rw [mem_rest]
  rintro ⟨x,h,e⟩
  apply h
  apply Reachable.symm
  rw [← mem_region,e]
  exact (mem_region G).mpr Reachable.rfl

lemma split_blocks : blocks G = insert (region G a) (rest G a) := by
  ext s
  rw [Finset.mem_insert,mem_blocks,mem_rest]
  constructor
  · rintro ⟨x,rfl⟩
    by_cases h : G.Reachable a x
    · exact Or.inl (region_eq G h).symm
    · exact Or.inr ⟨x,h,rfl⟩
  · rintro (rfl|⟨x,_,rfl⟩)
    · exact ⟨a,rfl⟩
    · exact ⟨x,rfl⟩

def sizes {V : Type} (s : Finset (Finset V)) := s.val.map Finset.card
def profile : Part := sizes (blocks G)
def record : Record := ⟨(region G a).card - 1, sizes (rest G a)⟩

theorem close_record : close (record G a) = profile G := by
  unfold profile
  rw [split_blocks G a]
  simp only [sizes, Finset.insert_val_of_notMem (missing G a), Multiset.map_cons,
    close,record,Nat.sub_add_cancel (region_pos G a)]

def inclL (A B : Type) : Finset A ↪ Finset (A ⊕ B) where
  toFun s := s.disjSum ∅
  inj' _ _ h := (Finset.disjSum_inj.mp h).1

def inclR (A B : Type) : Finset B ↪ Finset (A ⊕ B) where
  toFun t := Finset.disjSum ∅ t
  inj' _ _ h := (Finset.disjSum_inj.mp h).2

lemma origin :
    region (glue G H a b k) (inl a) =
    (region G a).disjSum (if k then region H b else ∅) := by
  ext i
  cases i with
  | inl x => rw [Finset.inl_mem_disjSum,mem_region,mem_region,left_iff]
  | inr y =>
    rw [Finset.inr_mem_disjSum,mem_region,across_iff]
    cases k <;> simp [Reachable.rfl]

lemma detachedL (x : A) (h : ¬ G.Reachable a x) :
    region (glue G H a b k) (inl x) = inclL A B (region G x) := by
  change _ = (region G x).disjSum (∅ : Finset B)
  ext i
  cases i with
  | inl u => rw [Finset.inl_mem_disjSum,mem_region,mem_region,left_iff]
  | inr v =>
    rw [Finset.inr_mem_disjSum,mem_region,across_iff]
    simp [show ¬ G.Reachable x a from mt Reachable.symm h]

lemma detachedR (y : B) (h : ¬(k=true ∧ H.Reachable b y)) :
    region (glue G H a b k) (inr y) = inclR A B (region H y) := by
  change _ = Finset.disjSum (∅ : Finset A) (region H y)
  ext i
  cases i with
  | inl u =>
    rw [Finset.inl_mem_disjSum,mem_region,reachable_comm,across_iff]
    exact iff_of_false (fun e => h ⟨e.1,e.2.2⟩) (Finset.notMem_empty _)
  | inr v => rw [Finset.inr_mem_disjSum, mem_region,mem_region,right_iff]

lemma eligible {s : Finset B} :
    s ∈ (if k then rest H b else blocks H) ↔
      ∃ y, ¬(k=true ∧ H.Reachable b y) ∧ region H y=s := by
  cases k <;> simp [mem_rest,mem_blocks]

lemma remaining :
    rest (glue G H a b k) (inl a) =
    (rest G a).map (inclL A B) ∪
      (if k then rest H b else blocks H).map (inclR A B) := by
  ext s
  rw [mem_rest,Finset.mem_union,Finset.mem_map,Finset.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    cases x with
    | inl u =>
      rw [left_iff] at h
      exact Or.inl ⟨_,(mem_rest G a).mpr ⟨u,h,rfl⟩,(detachedL G H a b k u h).symm⟩
    | inr v =>
      rw [across_iff] at h
      have ht : ¬(k=true ∧ H.Reachable b v) := fun e => h ⟨e.1,Reachable.rfl,e.2⟩
      exact Or.inr ⟨_,(eligible H b k).mpr ⟨v,ht,rfl⟩,(detachedR G H a b k v ht).symm⟩
  · rintro (⟨u,h,rfl⟩|⟨v,h,rfl⟩)
    · obtain ⟨x,hx,rfl⟩ := (mem_rest G a).mp h
      exact ⟨inl x,mt (left_iff G H a b k _ _).mp hx,detachedL G H a b k x hx⟩
    · obtain ⟨y,hy,rfl⟩ := (eligible H b k).mp h
      refine ⟨inr y,?_,detachedR G H a b k y hy⟩
      rw [across_iff]
      exact fun e => hy ⟨e.1,e.2.2⟩

omit [Fintype B] in
lemma lengths (s : Finset (Finset B)) :
    sizes ((rest G a).map (inclL A B) ∪ s.map (inclR A B)) = sizes (rest G a) + sizes s := by
  have hd : Disjoint ((rest G a).map (inclL A B)) (s.map (inclR A B)) := by
    rw [Finset.disjoint_left]
    intro t h₁ h₂
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨v,_,e⟩ := Finset.mem_map.mp h₂
    obtain ⟨x,_,rfl⟩ := (mem_rest G a).mp hu
    have empty : region G x = ∅ := (Finset.disjSum_inj.mp e).1.symm
    have hp := region_pos G x
    simp [empty] at hp
  rw [← Finset.disjUnion_eq_union _ _ hd]
  change Multiset.map Finset.card
    (((rest G a).val.map (inclL A B)) + s.val.map (inclR A B)) = _
  rw [Multiset.map_add,Multiset.map_map,Multiset.map_map]
  have e : Finset.card ∘ (inclL A B) = Finset.card := by
    funext x
    change (x.disjSum (∅ : Finset B)).card = x.card
    simp
  have f : Finset.card ∘ (inclR A B) = Finset.card := by
    funext x
    change (Finset.disjSum (∅ : Finset A) x).card = x.card
    simp
  rw [e,f]
  rfl

theorem keep_record :
    record (glue G H a b true) (inl a) = join (record G a) (record H b) := by
  unfold record join
  rw [origin,remaining,lengths]
  simp only [ite_true,Finset.card_disjSum]
  have := region_pos G a
  have := region_pos H b
  congr 1
  omega

theorem drop_record :
    record (glue G H a b false) (inl a) = dropEdge (record G a) (record H b) := by
  rw [dropEdge,close_record]
  unfold record
  rw [origin,remaining,lengths]
  simp [profile]

end D7.Graph
end

-- Original module D7.GraphData
/-!
# The full component-size invariant of a finite simple graph

The sum ranges over all spanning subgraphs, with one singleton multiset
per spanning subgraph. The resulting multiplicities are ordinary unsigned
power-sum coefficients of a tree. No marked root occurs in this definition.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Graph
open D7.Cuts D7.Edges

abbrev Data := Multiset Part

/-- Use one enumeration regardless of decidable equality on the ambient vertices. -/
noncomputable instance (priority := high) spanFintype {A : Type} [Fintype A]
    (G : SimpleGraph A) : Fintype (Span G) := Fintype.ofFinite _

def invariant {A : Type} [Fintype A] (G : SimpleGraph A) : Data :=
  ∑ i : Span G, {profile i.1}

def response {D : Type} [AddCommMonoid D] {A : Type} [Fintype A] (G : SimpleGraph A) (a : A) (f : Record → D) : D :=
  ∑ i : Span G, f (record i.1 a)

lemma unmark {A : Type} [Fintype A] (G : SimpleGraph A) (a : A) :
    invariant G = response G a (fun r => {close r}) := by
  simp only [invariant,response,close_record]

lemma joined_sum {D : Type} [AddCommMonoid D] {A B : Type} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) (f : Record → D) :
    response (glue G H a b true) (inl a) f =
    response G a (fun u => response H b (fun v => f (join u v) + f (dropEdge u v))) := by
  unfold response
  rw [← Equiv.sum_comp (edgeEquiv G H a b) (fun i => f (record i.1 (inl a)))]
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ (fun i => ?_)
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ (fun j => ?_)
  rw [Fintype.sum_bool]
  change f (record (glue i.1 j.1 a b true) (inl a)) +
    f (record (glue i.1 j.1 a b false) (inl a)) = _
  rw [keep_record,drop_record]

/-- Pointing is used by the construction only. -/
structure Pointed where
  V : Type
  [vertices : Fintype V]
  graph : SimpleGraph V
  root : V

instance (S : Pointed) : Fintype S.V := S.vertices

def one : Pointed where
  V := Unit
  graph := ⊥
  root := ()

def attach (S T : Pointed) : Pointed where
  V := S.V ⊕ T.V
  graph := glue S.graph T.graph S.root T.root true
  root := inl S.root

def Fits (S : Pointed) (t : Table) : Prop :=
  ∀ {D : Type} [AddCommMonoid D], ∀ f : Record → D, response S.graph S.root f = (t.map f).sum

lemma fits_one : Fits one leaf := by
  let e : Span (⊥ : SimpleGraph Unit) := ⟨⊥,le_rfl⟩
  have er : record e.1 () = ⟨0,0⟩ := by
    have hr : region e.1 () = {()} := by
      ext x
      cases x
      simp [Reachable.rfl]
    have he : rest e.1 () = ∅ := by
      ext s
      simp [mem_rest,Reachable.rfl]
    simp [record,hr,he,sizes]
  intro D inst f
  change (∑ i : Span (⊥ : SimpleGraph Unit), f (record i.1 ())) = _
  rw [Fintype.sum_eq_single e]
  · simp [er,leaf]
  · intro i hi
    exact (hi (Subtype.ext (le_bot_iff.mp i.2))).elim

lemma sum_flat {D : Type} [AddCommMonoid D] {α : Type} (l : List α) (f : Record → D) (g : α → Table) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

lemma fits_attach {S T : Pointed} {s t : Table} (hs : Fits S s) (ht : Fits T t) :
    Fits (attach S T) (graft s t) := by
  intro D inst f
  change response (glue S.graph T.graph S.root T.root true) (inl S.root) f = _
  unfold Fits at ht hs
  rw [joined_sum,hs]
  simp only [ht, graft,sum_flat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

lemma fits_data {S : Pointed} {s : Table} (h : Fits S s) :
    invariant S.graph = data s := by
  unfold Fits at h
  rw [unmark _ S.root,h]
  unfold data
  clear h
  induction s with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,Multiset.singleton_add]
    rfl

def build {α : Type} (f : α → Pointed) : List α → Pointed
  | [] => one
  | a :: l => attach (build f l) (f a)

def realize : (n : ℕ) → Shape n → Pointed
  | 0, _ => one
  | n+1, s => build (realize n) (Multiset.toList s)

def half {n : ℕ} (s : Multiset (Shape n)) := build (realize n) s.toList
def whole {n : ℕ} (s t : Multiset (Shape n)) := attach (half s) (half t)

theorem fits_build (n : ℕ) (h : ∀ s : Shape n, Fits (realize n s) (rooted n s))
    (l : List (Shape n)) : Fits (build (realize n) l) (sprout (rooted n) l) := by
  induction l with
  | nil => exact fits_one
  | cons a l ih => exact fits_attach ih (h a)

theorem fits_realize (n : ℕ) (s : Shape n) : Fits (realize n s) (rooted n s) := by
  induction n with
  | zero => exact fits_one
  | succ n ih => exact fits_build n ih (Multiset.toList s)

theorem fits_half {n : ℕ} (s : Multiset (Shape n)) : Fits (half s) (centre s) :=
  fits_build n (fits_realize n) s.toList

/-- Exact equality as multisets of multisets of natural numbers. -/
theorem all_subgraphs {n : ℕ} (s t : Multiset (Shape n)) :
    invariant (whole s t).graph = cutTable s t :=
  fits_data (fits_attach (fits_half s) (fits_half t))

theorem recover_sides {n : ℕ} (s t u v : Multiset (Shape n))
    (pool : s+t=u+v)
    (h : invariant (whole s t).graph = invariant (whole u v).graph) :
    s=u ∧ t=v ∨ s=v ∧ t=u :=
  allocate s t u v pool (by rwa [←all_subgraphs,←all_subgraphs])

theorem recover_graph {n : ℕ} (s t u v : Multiset (Shape n))
    (pool : s+t=u+v)
    (h : invariant (whole s t).graph = invariant (whole u v).graph) :
    Nonempty ((whole s t).graph ≃g (whole u v).graph) := by
  rcases recover_sides s t u v pool h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨RelIso.refl _⟩
  · exact ⟨flip (half s).graph (half t).graph (half s).root (half t).root true⟩

end D7.Graph
end

-- Original module D7.StateWeights
/-!
# Arbitrary finite colour substitutions in the unsigned cut table

For an open component the root's weight is withheld. This permits
zero weights and requires no division or restriction on the palette.
-/

noncomputable section
namespace D7.State
open D7.Cuts D7.Edges

variable {ι K : Type} [Fintype ι] [CommSemiring K] (a r : ι → K)

def partValue (p : Part) : K :=
  (p.map fun d => ∑ i, a i * r i ^ (d-1)).prod

def evaluate (d : Multiset Part) : K := (d.map (partValue a r)).sum

def held (i : ι) (x : Record) : K := r i ^ x.extra * partValue a r x.closed

def entry (s : Table) (i : ι) : K := (s.map (held a r i)).sum

def push (w : ι → K) (i : ι) : K := (∑ j, a j * w j) + r i * w i

lemma part_close (x : Record) :
    partValue a r (close x) = ∑ i, a i * held a r i x := by
  simp only [partValue,close,Multiset.map_cons,Multiset.prod_cons,Nat.add_sub_cancel,
    held,Finset.sum_mul,mul_assoc]

lemma evaluate_data (s : Table) : evaluate a r (data s) = ∑ i, a i * entry a r s i := by
  induction s with
  | nil => simp [evaluate,data,entry]
  | cons x s ih =>
    rw [show data (x::s) = close x ::ₘ data s from rfl, evaluate, Multiset.map_cons,
      Multiset.sum_cons,←evaluate,ih,part_close]
    simp only [entry,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]

lemma held_step (i : ι) (x y : Record) :
    held a r i (join x y) + held a r i (dropEdge x y) =
      held a r i x * (partValue a r (close y) + r i * held a r i y) := by
  simp only [held,join,dropEdge,partValue,Multiset.map_add,Multiset.prod_add,pow_add,pow_one]
  ring

lemma entry_graft (s t : Table) (i : ι) :
    entry a r (graft s t) i = entry a r s i * push a r (entry a r t) i := by
  rw [push,←evaluate_data]
  simp only [graft,entry,Graph.sum_flat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, add_zero,held_step,List.sum_map_mul_left,List.sum_map_add,List.sum_map_mul_right,
    evaluate,data,Multiset.map_coe,List.map_map,Function.comp_def,Multiset.sum_coe]

lemma entry_leaf (i : ι) : entry a r leaf i = 1 := by
  simp [entry,leaf,held,partValue]

lemma entry_sprout {α : Type} (f : α → Table) (l : List α) (i : ι) :
    entry a r (sprout f l) i = (l.map fun x => push a r (entry a r (f x)) i).prod := by
  induction l with
  | nil => simp [sprout,entry_leaf]
  | cons x l ih =>
    rw [sprout,entry_graft,ih,List.map_cons,List.prod_cons,mul_comm]

lemma entry_centre {n : ℕ} (s : Multiset (Shape n)) (i : ι) :
    entry a r (centre s) i =
      (s.map fun x => push a r (entry a r (rooted n x)) i).prod := by
  have h := entry_sprout a r (rooted n) s.toList i
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList] at h
  exact h

theorem evaluate_cutTable {n : ℕ} (s t : Multiset (Shape n)) :
    evaluate a r (cutTable s t) =
      ∑ i, a i * (entry a r (centre s) i * push a r (entry a r (centre t)) i) := by
  simp only [cutTable,evaluate_data,entry_graft]

end D7.State
end

-- Original module D7.StateCore
/-!
# Three states on the pruned tree

The palette is scaled at every original vertex. For
`y * (1+v) + g = z * (1+x+g)`, a single leaf supplies the common
factor `1+x+g` times the vector `(1,z,0)`. The three entries of
`transfer` are the messages sent to a parent in states 0, 1 and *.
All formulas here are polynomial, including at g = 0.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts

abbrev Vector3 (K : Type) := Fin 3 → K

variable {K : Type} [CommRing K] (x v y z g : K)

def vertex (x y g : K) : Vector3 K := ![y,x,g]
def extra (x v y g : K) : Vector3 K := ![1-y,v*y-x,-(y+x+g)]
def tip (z : K) : Vector3 K := ![1,z,0]

def transfer (x v y g : K) (w : Vector3 K) : Vector3 K :=
  ![w 0 + x * w 1 + g * w 2, y * w 0 + v*y * w 1 + g * w 2,
    y * w 0 + x * w 1 - (y+x) * w 2]

def message : (n : ℕ) → Shape n → Vector3 K
  | 0, _ => tip z
  | n+1, a =>
    let s : Multiset (Shape n) := a
    if s.card = 0 then tip z else
      transfer x v y g (fun i => (s.map fun b => message n b i).prod)

def side {n : ℕ} (s : Multiset (Shape n)) : Vector3 K :=
  fun i => (s.map fun b => message x v y z g n b i).prod

/-- The two halves joined across their central edge. The common
factor y is retained to permit polynomial specialization. -/
def joined (x v y g : K) (a b : Vector3 K) : K :=
  ∑ i, vertex x y g i * (a i * transfer x v y g b i)

def scaledCore {n : ℕ} (s t : Multiset (Shape n)) : K :=
  joined x v y g (side x v y z g s) (side x v y z g t)

lemma states (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

lemma push_eq (w : Vector3 K) :
    push (vertex x y g) (extra x v y g) w = transfer x v y g w := by
  funext i
  rcases states i with rfl|rfl|rfl <;>
    simp [push,Fin.sum_univ_three,vertex,extra,transfer] <;> ring

lemma transfer_scale (a : K) (w : Vector3 K) (i : Fin 3) :
    transfer x v y g (fun j => a * w j) i = a * transfer x v y g w i := by
  rcases states i with rfl|rfl|rfl <;> simp [transfer] <;> ring

lemma transfer_leaf (he : y * (1+v) + g = z * (1+x+g)) (i : Fin 3) :
    transfer x v y g (fun _ => 1) i = (1+x+g) * tip z i := by
  rcases states i with rfl|rfl|rfl
  · simp [transfer,tip]
  · simp [transfer,tip]
    linear_combination he
  · simp [transfer,tip]

lemma product_powers {α : Type} (m : Multiset α) (a : K) (f : α → ℕ) :
    (m.map fun i => a ^ f i).prod = a ^ (m.map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i s ih => rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,
      Multiset.sum_cons,pow_add]

def raw (x v y g : K) (s : Table) := entry (vertex x y g) (extra x v y g) s

lemma side_step {n : ℕ}
    (ih : ∀ (b : Shape n) (i : Fin 3), transfer x v y g (raw x v y g (rooted n b)) i =
      (1+x+g) ^ leafCost n b * message x v y z g n b i)
    (s : Multiset (Shape n)) :
    raw x v y g (centre s) = fun i => (1+x+g) ^ leaves s * side x v y z g s i := by
  funext i
  rw [raw,entry_centre]
  unfold raw at ih
  simp only [push_eq,ih,Multiset.prod_map_mul,product_powers,leafCost_sum,side]

lemma raw_leaf : raw x v y g leaf = fun _ => 1 :=
  funext fun i => entry_leaf _ _ i

lemma transmit (he : y * (1+v) + g = z * (1+x+g)) (n : ℕ) (b : Shape n) (i : Fin 3) :
    transfer x v y g (raw x v y g (rooted n b)) i =
      (1+x+g) ^ leafCost n b * message x v y z g n b i := by
  induction n generalizing i with
  | zero =>
    simpa [rooted,raw_leaf,leafCost,below,arity,message] using transfer_leaf x v y z g he i
  | succ n ih =>
    change Multiset (Shape n) at b
    by_cases h : b.card = 0
    · have hb := Multiset.card_eq_zero.mp h
      subst b
      simpa [rooted,sprout,raw_leaf,leafCost,below,arity,message] using
        transfer_leaf x v y z g he i
    change transfer x v y g (raw x v y g (centre b)) i = _
    rw [side_step x v y z g ih,transfer_scale,leafCost_succ h]
    simp only [message,h,ite_false]
    rfl

lemma raw_side (he : y * (1+v) + g = z * (1+x+g)) {n : ℕ} (s : Multiset (Shape n)) :
    raw x v y g (centre s) = fun i => (1+x+g) ^ leaves s * side x v y z g s i :=
  side_step x v y z g (transmit x v y z g he n) s

theorem three_states (he : y * (1+v) + g = z * (1+x+g)) {n : ℕ}
    (s t : Multiset (Shape n)) :
    evaluate (vertex x y g) (extra x v y g) (cutTable s t) =
      (1+x+g) ^ (leaves s + leaves t) * scaledCore x v y z g s t := by
  rw [evaluate_cutTable,pow_add,scaledCore,joined,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_eq,←raw,←raw,raw_side x v y z g he,raw_side x v y z g he,transfer_scale]
  ring

end D7.State
end

-- Original module D7.StateMap
/-!
# Ring homomorphisms and specialization

The transfer rules commute with arbitrary ring homomorphisms. In
particular evaluation at zero can be performed after cancelling a
common original-leaf factor, even when that factor itself vanishes.
-/

noncomputable section
namespace D7.State
open D7.Edges

variable {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (x v y z g : K)

lemma map_tip (i : Fin 3) : f (tip z i) = tip (f z) i := by
  rcases states i with rfl|rfl|rfl <;> simp [tip]

lemma map_transfer (w : Vector3 K) (i : Fin 3) :
    f (transfer x v y g w i) =
      transfer (f x) (f v) (f y) (f g) (fun j => f (w j)) i := by
  rcases states i with rfl|rfl|rfl <;> simp [transfer]

lemma map_message (n : ℕ) (b : Shape n) (i : Fin 3) :
    f (message x v y z g n b i) = message (f x) (f v) (f y) (f z) (f g) n b i := by
  induction n generalizing i with
  | zero => exact map_tip _ _ i
  | succ n ih =>
    change Multiset (Shape n) at b
    by_cases h : b.card = 0
    · simp only [message,h,ite_true,map_tip]
    simp only [message,h,ite_false,map_transfer,map_multiset_prod,Multiset.map_map,
      Function.comp_def,ih]

lemma map_side {n : ℕ} (s : Multiset (Shape n)) (i : Fin 3) :
    f (side x v y z g s i) = side (f x) (f v) (f y) (f z) (f g) s i := by
  simp only [side,map_multiset_prod,Multiset.map_map,Function.comp_def,map_message]

lemma map_vertex (i : Fin 3) : f (vertex x y g i) = vertex (f x) (f y) (f g) i := by
  rcases states i with rfl|rfl|rfl <;> rfl

theorem map_scaledCore {n : ℕ} (s t : Multiset (Shape n)) :
    f (scaledCore x v y z g s t) = scaledCore (f x) (f v) (f y) (f z) (f g) s t := by
  simp only [scaledCore,joined,map_sum,map_mul,map_vertex,map_transfer,map_side]

end D7.State
end

-- Original module D7.StateProjection
/-!
# The collapsed core at x = v = -1 and g = 0

Every non-leaf contributes one factor 1 - y^d z^h. The proof
computes the first two entries of each message. The third entry
cannot affect them at this specialization.
-/

noncomputable section
namespace D7.State
open D7.Edges

variable {K : Type} [CommRing K] (y z : K)

def factors (p : Multiset (ℕ × ℕ)) : K :=
  (p.map fun e => 1 - y ^ e.1 * z ^ e.2).prod

lemma factors_add (p q : Multiset (ℕ × ℕ)) :
    factors y z (p+q) = factors y z p * factors y z q := by
  rw [factors,Multiset.map_add,Multiset.prod_add]
  rfl

lemma factors_types {n : ℕ} (s : Multiset (Shape n)) :
    factors y z (types s) =
      (1-y^(label s).1*z^(label s).2) * factors y z (s.map (below n)).sum := by
  rw [types,factors,Multiset.map_cons,Multiset.prod_cons]
  rfl

def projected (n : ℕ) (b : Shape n) : Prop :=
  let w := message (-1) (-1) y z 0 n b
  w 0 = factors y z (below n b) ∧
  w 1 = (if arity n b = 0 then z else y) * w 0

lemma projection_step {n : ℕ} (ih : ∀ b : Shape n, projected y z n b)
    (s : Multiset (Shape n)) :
    let a := side (-1) (-1) y z 0 s
    a 0 = factors y z (s.map (below n)).sum ∧
    a 1 = y ^ (label s).1 * z ^ (label s).2 * a 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [side,factors,label]
  | cons b s h =>
    obtain ⟨i,j⟩ := ih b
    obtain ⟨k,l⟩ := h
    simp only [side,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,factors_add] at *
    constructor
    · rw [i,k]
    rw [j,l]
    by_cases he : arity n b = 0 <;> simp [label,he,pow_succ] <;> ring

lemma difference {n : ℕ} (ih : ∀ b : Shape n, projected y z n b)
    (s : Multiset (Shape n)) :
    side (-1) (-1) y z 0 s 0 - side (-1) (-1) y z 0 s 1 = factors y z (types s) := by
  obtain ⟨h,k⟩ := projection_step y z ih s
  rw [factors_types,k,h]
  ring

theorem project_message (n : ℕ) (b : Shape n) : projected y z n b := by
  induction n with
  | zero => simp [projected,below,arity,message,tip,factors]
  | succ n ih =>
    change Multiset (Shape n) at b
    by_cases he : b.card = 0
    · simp [projected,below,arity,message,tip,factors,he]
    simp only [projected,below,arity,message,he,ite_false]
    change transfer (-1) (-1) y 0 (side (-1) (-1) y z 0 b) 0 = factors y z (types b) ∧
      transfer (-1) (-1) y 0 (side (-1) (-1) y z 0 b) 1 =
      y * transfer (-1) (-1) y 0 (side (-1) (-1) y z 0 b) 0
    rw [←difference y z ih]
    constructor <;> simp [transfer] <;> ring

theorem project_core {n : ℕ} (s t : Multiset (Shape n)) :
    scaledCore (-1) (-1) y z 0 s t = y * factors y z (types s + types t) := by
  rw [factors_add,←difference y z (project_message y z n),←difference y z (project_message y z n)]
  simp [scaledCore,joined,Fin.sum_univ_three,vertex,transfer]
  ring

end D7.State
end

-- Original module D7.StateCancel
/-!
# Cancelling the original leaves

The perturbation x ↦ x+(1-z)t, g ↦ g+zt preserves the palette
relation and replaces the leaf factor by 1+x+g+t. Starting at the
collapsed point, its exact order recovers the leaf count. We may
then cancel at any point of the parameter space.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts Polynomial

variable {K : Type} [CommRing K] (x v y z g : K)

def fiber {n : ℕ} (s t : Multiset (Shape n)) : Polynomial K :=
  scaledCore (C x + (1-C z)*X) (C v) (C y) (C z) (C g + C z*X) s t

lemma fiber_zero {n : ℕ} (s t : Multiset (Shape n)) :
    eval 0 (fiber x v y z g s t) = scaledCore x v y z g s t := by
  change evalRingHom 0 (fiber x v y z g s t) = _
  rw [fiber,map_scaledCore]
  simp [evalRingHom]

variable {n : ℕ} {s t u w : Multiset (Shape n)}

theorem fiber_identity (h : cutTable s t = cutTable u w)
    (he : y * (1+v) + g = z * (1+x+g)) :
    (C (1+x+g) + X) ^ (leaves s + leaves t) * fiber x v y z g s t =
    (C (1+x+g) + X) ^ (leaves u + leaves w) * fiber x v y z g u w := by
  have hr : 1 + (C x + (1-C z)*X) + (C g + C z*X) = C (1+x+g) + X := by
    simp only [map_add,map_one]
    ring
  have he' : C y * (1 + C v) + (C g + C z*X) =
      C z * (1 + (C x + (1-C z)*X) + (C g + C z*X)) := by
    rw [hr,mul_add (C z),←map_mul,←he]
    simp only [map_add,map_mul,map_one,add_assoc]
  unfold fiber
  rw [←hr,←three_states _ _ _ _ _ he',←three_states _ _ _ _ _ he',h]

lemma exact_order [IsDomain K] {p q : Polynomial K} {m k : ℕ}
    (hp : eval 0 p ≠ 0) (h : X^m * p = X^k * q) : k ≤ m := by
  by_contra! hlt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  rw [hd,pow_add,pow_succ,mul_assoc,mul_assoc] at h
  have e := mul_left_cancel₀ (pow_ne_zero m X_ne_zero) h
  apply hp
  rw [e]
  simp

lemma test_nonzero (hs : s ≠ 0) (ht : t ≠ 0) :
    eval 0 (fiber (-1) (-1) (2 : ℚ) 2 0 s t) ≠ 0 := by
  rw [fiber_zero,project_core]
  refine mul_ne_zero (by norm_num) (Multiset.prod_ne_zero ?_)
  intro h
  obtain ⟨a,ha,he⟩ := Multiset.mem_map.mp h
  have hp : 0 < a.1 + a.2 := by
    rcases Multiset.mem_add.mp ha with h|h
    · exact types_pos hs h
    exact types_pos ht h
  rw [←pow_add,sub_eq_zero] at he
  exact (one_lt_pow₀ (show (1:ℚ)<2 by norm_num) hp.ne').ne he

theorem leaves_eq (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cutTable s t = cutTable u w) : leaves s + leaves t = leaves u + leaves w := by
  have e := fiber_identity (-1) (-1) (2 : ℚ) 2 0 h (by norm_num)
  rw [add_neg_cancel,add_zero,map_zero,zero_add] at e
  exact le_antisymm (exact_order (test_nonzero hu hw) e.symm) (exact_order (test_nonzero hs ht) e)

theorem scaledCore_eq [IsDomain K] (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cutTable s t = cutTable u w) (x v y z g : K)
    (he : y * (1+v) + g = z * (1+x+g)) :
    scaledCore x v y z g s t = scaledCore x v y z g u w := by
  have e := fiber_identity x v y z g h he
  rw [leaves_eq hs ht hu hw h] at e
  have hn : C (1+x+g) + X ≠ 0 := by
    simpa [sub_eq_add_neg,add_comm] using X_sub_C_ne_zero (-(1+x+g))
  have eq := mul_left_cancel₀ (pow_ne_zero _ hn) e
  rw [←fiber_zero,←fiber_zero,eq]

end D7.State
end

-- Original module D7.StatePairProbe
/-!
# Separating endpoint degrees by endpoint comparison

Write each edge as (i,j) in nondecreasing order, subtracting one
from both degrees. Choose a remaining pair (c,d) by minimizing i+j
and then j. At x = T^(-c), y = T the order of its contribution is
d-c. Every other remaining pair has strictly larger order.
-/

noncomputable section
namespace D7.State

abbrev Ends := ℕ × ℕ
abbrev EdgeList := Multiset Ends

def chance (x y : ℚ) (i : ℕ) := x*y^i / (1+x*y^i)
def edgeScore (x y : ℚ) (p : Ends) := chance x y p.1 * chance x y p.2
def edgeSum (x y : ℚ) (s : EdgeList) := (s.map (edgeScore x y)).sum

def before (p q : Ends) : Prop :=
  p.1+p.2 ≤ q.1+q.2 ∧ (p.1+p.2 = q.1+q.2 → p.2 ≤ q.2)

def orderAt (c : ℕ) (q : Ends) := (q.1-c) + (q.2-c)
def bottomAt (c i : ℕ) (t : ℚ) := t^(c-i) + t^(i-c)
def termAt (p q : Ends) (t : ℚ) :=
  t^(orderAt p.1 q - (p.2-p.1)) / (bottomAt p.1 q.1 t * bottomAt p.1 q.2 t)
def sumAt (p : Ends) (s : EdgeList) (t : ℚ) := (s.map fun q => termAt p q t).sum

lemma first_pair {s : EdgeList} (hs : s ≠ 0) : ∃ p ∈ s, ∀ q ∈ s, before p q := by
  obtain ⟨p,hp,hl⟩ := Multiset.exists_min_image (fun p : Ends => p.1+p.2) hs
  let a := s.filter fun q => p.1+p.2 = q.1+q.2
  have ha : a ≠ 0 := by
    have h : p ∈ a := Multiset.mem_filter.mpr ⟨hp,rfl⟩
    exact fun e => Multiset.notMem_zero p (e ▸ h)
  obtain ⟨r,hr,hm⟩ := Multiset.exists_min_image Prod.snd ha
  obtain ⟨h₁,h₂⟩ := Multiset.mem_filter.mp hr
  refine ⟨r,h₁,fun q hq => ⟨h₂.ge.trans (hl q hq),fun e => ?_⟩⟩
  exact hm q (Multiset.mem_filter.mpr ⟨hq,h₂.trans e⟩)

lemma strict_order {p q : Ends} (hp : p.1 ≤ p.2) (h : before p q) :
    p.2-p.1 ≤ orderAt p.1 q ∧ (orderAt p.1 q = p.2-p.1 → q = p) := by
  unfold before at h
  unfold orderAt
  refine ⟨by omega,fun e => Prod.ext (by omega) (by omega)⟩

lemma bottom_pos (c i : ℕ) {t : ℚ} (ht : 0 ≤ t) : 0 < bottomAt c i t := by
  rcases le_total c i with h|h
  · rw [bottomAt,Nat.sub_eq_zero_of_le h,pow_zero]
    positivity
  rw [bottomAt,Nat.sub_eq_zero_of_le h,pow_zero]
  positivity

lemma scaled_chance (c i : ℕ) {t : ℚ} (ht : 0 < t) :
    chance (t^c)⁻¹ t i = t^(i-c) / bottomAt c i t := by
  have hp := (pow_pos ht c).ne'
  have hb := (bottom_pos c i ht.le).ne'
  have hx : 1 + (t^c)⁻¹ * t^i ≠ 0 := by positivity
  rw [chance,div_eq_div_iff hx hb,bottomAt]
  field_simp
  have e : t^i * t^(c-i) = t^(i-c) * t^c := by rw [←pow_add,←pow_add]; congr 1; omega
  linear_combination e

lemma scaled_pair {p q : Ends} (hp : p.1 ≤ p.2) (h : before p q) {t : ℚ} (ht : 0 < t) :
    edgeScore (t^p.1)⁻¹ t q = t^(p.2-p.1) * termAt p q t := by
  rw [edgeScore,scaled_chance _ _ ht,scaled_chance _ _ ht,div_mul_div_comm,←pow_add,
    termAt,←mul_div_assoc,←pow_add,Nat.add_sub_of_le (strict_order hp h).1]
  rfl

lemma scaled_sum {p : Ends} {s : EdgeList} (hp : p.1 ≤ p.2) (h : ∀ q ∈ s, before p q)
    {t : ℚ} (ht : 0 < t) :
    edgeSum (t^p.1)⁻¹ t s = t^(p.2-p.1) * sumAt p s t := by
  rw [edgeSum,sumAt,←Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => scaled_pair hp (h q hq) ht)

lemma constant_sum {p : Ends} {s : EdgeList} (hp : p.1 ≤ p.2) (h : ∀ q ∈ s, before p q) :
    sumAt p s 0 = (s.count p : ℚ) * termAt p p 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [sumAt]
  | cons q s ih =>
    have sub := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    rw [sumAt,Multiset.map_cons,Multiset.sum_cons,←sumAt,sub,Multiset.count_cons]
    by_cases he : p=q
    · subst q
      simp
      ring
    have b := strict_order hp (h q (Multiset.mem_cons_self _ _))
    have hn : orderAt p.1 q - (p.2-p.1) ≠ 0 :=
      (Nat.sub_pos_of_lt (b.1.lt_of_ne (fun e => he (b.2 e.symm).symm))).ne'
    simp [he,termAt,hn]

lemma constant_pair (p : Ends) : termAt p p 0 ≠ 0 := by
  have h : orderAt p.1 p = p.2-p.1 := by simp [orderAt]
  rw [termAt,h,Nat.sub_self,pow_zero]
  exact div_ne_zero one_ne_zero (mul_ne_zero (bottom_pos _ _ le_rfl).ne' (bottom_pos _ _ le_rfl).ne')

end D7.State
end

-- Original module D7.StatePairExtract
/-!
# From the weighted edge sum to the endpoint-degree multiset

All denominators of the rescaled terms are regular at zero. Equality
on the positive rationals therefore gives equality at zero by ordinary
polynomial identity, without any limiting argument.
-/

noncomputable section
namespace D7.State
open Polynomial

def regularAtZero (f : ℚ → ℚ) : Prop :=
  ∃ P Q : ℚ[X], eval 0 Q ≠ 0 ∧ ∀ t : ℚ, 0 ≤ t → eval t P = f t * eval t Q

lemma sum_regular (p : Ends) (s : EdgeList) : regularAtZero (sumAt p s) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,1,by simp,by simp [sumAt]⟩
  | cons q s ih =>
    obtain ⟨P,Q,hQ,h⟩ := ih
    let c := p.1
    let D (i : ℕ) : ℚ[X] := X^(c-i) + X^(i-c)
    let R := D q.1 * D q.2
    let j := orderAt p.1 q - (p.2-p.1)
    have e (t : ℚ) : eval t R = bottomAt p.1 q.1 t * bottomAt p.1 q.2 t := by
      simp [R,D,c,bottomAt,eval_mul,eval_pow]
    have hr (t : ℚ) (ht : 0 ≤ t) : eval t R ≠ 0 := by
      rw [e]
      exact mul_ne_zero (bottom_pos _ _ ht).ne' (bottom_pos _ _ ht).ne'
    refine ⟨X^j * Q + P * R, Q * R, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQ (hr 0 le_rfl)
    intro t ht
    have add : sumAt p (q ::ₘ s) t = termAt p q t + sumAt p s t := by simp [sumAt]
    rw [eval_add,eval_mul,eval_mul (p:=P) (q:=R),eval_mul (p:=Q) (q:=R),
      eval_pow,eval_X,h t ht,add,termAt,←e]
    change t^j * eval t Q + _ = (t^j / eval t R + _) * _
    have hn := hr t ht
    field_simp

lemma regular_extend {f g : ℚ → ℚ} (hf : regularAtZero f) (hg : regularAtZero g)
    (he : ∀ t, 0 < t → f t = g t) : f 0 = g 0 := by
  obtain ⟨P,Q,hQ,h⟩ := hf
  obtain ⟨U,V,hV,k⟩ := hg
  have e : P * V = U * Q := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro t ht
    change 0 < t at ht
    change eval t _ = eval t _
    rw [eval_mul,eval_mul,h t ht.le,k t ht.le,he t ht]
    ring
  have hz := congrArg (eval 0) e
  rw [eval_mul,eval_mul,h 0 le_rfl,k 0 le_rfl,mul_assoc,mul_assoc,mul_comm (eval 0 V)] at hz
  exact mul_right_cancel₀ (mul_ne_zero hQ hV) hz

def ordered (s : EdgeList) : Prop := ∀ p ∈ s, p.1 ≤ p.2

lemma first_count {p : Ends} {s t : EdgeList} (hp : p.1 ≤ p.2)
    (hs : ∀ q ∈ s, before p q) (ht : ∀ q ∈ t, before p q)
    (h : ∀ x y : ℚ, 0 < x → 0 < y → edgeSum x y s = edgeSum x y t) :
    s.count p = t.count p := by
  have e : sumAt p s 0 = sumAt p t 0 := by
    refine regular_extend (sum_regular _ _) (sum_regular _ _) ?_
    intro a ha
    have hv := h (a^p.1)⁻¹ a (by positivity) ha
    rw [scaled_sum hp hs ha,scaled_sum hp ht ha] at hv
    exact mul_left_cancel₀ (pow_pos ha _).ne' hv
  rw [constant_sum hp hs,constant_sum hp ht] at e
  exact Nat.cast_injective (mul_right_cancel₀ (constant_pair _) e)

theorem edgeSum_injective {s t : EdgeList} (hs : ordered s) (ht : ordered t)
    (h : ∀ x y : ℚ, 0 < x → 0 < y → edgeSum x y s = edgeSum x y t) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t = 0
    · have hc := congrArg Multiset.card hn
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨p,hp,hl⟩ := first_pair hn
    have he := first_count (s:=s) (t:=t) (p:=p) ((Multiset.mem_add.mp hp).elim (hs p) (ht p))
      (fun q hq => hl q (Multiset.mem_add.mpr (.inl hq)))
      (fun q hq => hl q (Multiset.mem_add.mpr (.inr hq))) h
    have both : p ∈ s ∧ p ∈ t := by
      rw [←Multiset.count_pos,←Multiset.count_pos,he,and_self]
      rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,he,or_self] at hp
      exact hp
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem both.2
    refine congrArg (p ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi)) ?_)
    intro x y hx hy
    have he' := h x y hx hy
    simp only [edgeSum,Multiset.map_cons,Multiset.sum_cons,add_right_inj] at he'
    exact he'

end D7.State
end

-- Original module D7.StateEdgeData
/-!
# Degree pairs in a tree presented by two halves

Each noncentral vertex has one parent. Every centre has its partner
as parent for the degree calculation. Hence the arity is exactly
the original degree minus one. The central edge is inserted once.
-/

noncomputable section
namespace D7.State
open D7.Edges

def ends (a b : ℕ) : Ends := if a ≤ b then (a,b) else (b,a)

def under : (n : ℕ) → Shape n → EdgeList
  | 0, _ => 0
  | n+1, v =>
    let s : Multiset (Shape n) := v
    (s.map fun w => ends s.card (arity n w) ::ₘ under n w).sum

def within {n : ℕ} (s : Multiset (Shape n)) : EdgeList :=
  (s.map fun w => ends s.card (arity n w) ::ₘ under n w).sum

def degreePairs {n : ℕ} (s t : Multiset (Shape n)) : EdgeList :=
  ends s.card t.card ::ₘ (within s + within t)

lemma ends_le (a b : ℕ) : (ends a b).1 ≤ (ends a b).2 := by
  by_cases e : a ≤ b
  · rw [ends,ite_eq_left e]; exact e
  rw [ends,ite_eq_right e]; exact le_of_not_ge e

lemma within_ordered {n : ℕ} (h : ∀ w, ordered (under n w)) (s : Multiset (Shape n)) :
    ordered (within s) := by
  unfold within
  generalize s.card = d
  induction s using Multiset.induction_on with
  | empty => simp [ordered]
  | cons w s ih =>
    intro p hp
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add,Multiset.mem_cons] at hp
    rcases hp with (rfl|hp)|hp
    · exact ends_le _ _
    · exact h w p hp
    exact ih p hp

lemma under_ordered (n : ℕ) (v : Shape n) : ordered (under n v) := by
  induction n with
  | zero => simp [under,ordered]
  | succ n ih => exact within_ordered ih v

lemma pairs_ordered {n : ℕ} (s t : Multiset (Shape n)) : ordered (degreePairs s t) := by
  intro p hp
  rw [degreePairs,Multiset.mem_cons,Multiset.mem_add] at hp
  rcases hp with rfl|hp|hp
  · exact ends_le _ _
  · exact within_ordered (under_ordered n) s p hp
  exact within_ordered (under_ordered n) t p hp

variable (x y : ℚ)

lemma ends_score (a b : ℕ) : edgeScore x y (ends a b) = chance x y a * chance x y b := by
  by_cases h : a ≤ b <;> simp [edgeScore,ends,h,mul_comm]

lemma edgeSum_cons (a b : ℕ) (s : EdgeList) :
    edgeSum x y (ends a b ::ₘ s) = chance x y a * chance x y b + edgeSum x y s := by
  rw [edgeSum,Multiset.map_cons,Multiset.sum_cons,ends_score]
  rfl

lemma edgeSum_add (s t : EdgeList) :
    edgeSum x y (s+t) = edgeSum x y s + edgeSum x y t := by
  simp [edgeSum]

def childSum {n : ℕ} (s : Multiset (Shape n)) :=
  (s.map fun w => edgeSum x y (under n w)).sum

def childChance {n : ℕ} (s : Multiset (Shape n)) :=
  (s.map fun w => chance x y (arity n w)).sum

lemma within_sum {n : ℕ} (s : Multiset (Shape n)) :
    edgeSum x y (within s) = childSum x y s + chance x y s.card * childChance x y s := by
  unfold within
  generalize s.card = d
  induction s using Multiset.induction_on with
  | empty => simp [childSum,childChance,edgeSum]
  | cons w s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,edgeSum_add,edgeSum_cons,ih]
    simp only [childSum,childChance,Multiset.map_cons,Multiset.sum_cons]
    ring

end D7.State
end

-- Original module D7.StateDual
/-!
# The infinitesimal two-colour palette

The element flow u e means u(1+e ε), where ε² = 0. Thus e is the
linear coefficient divided by the constant. Positive rational values
of x and y make every normalizing factor nonzero.
-/

noncomputable section
namespace D7.State
open D7.Cuts D7.Edges

abbrev Jet := DualNumber ℚ

def flow (u e : ℚ) : Jet := ⟨u,u*e⟩

lemma flow_fst (u e : ℚ) : (flow u e).fst = u := rfl
lemma flow_snd (u e : ℚ) : (flow u e).snd = u*e := rfl

lemma flow_one : flow 1 0 = 1 := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [flow_snd,mul_zero,TrivSqZeroExt.snd_one]

lemma flow_mul (u v e f : ℚ) :
    flow u e * flow v f = flow (u*v) (e+f) := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [DualNumber.snd_mul,flow_fst,flow_fst,flow_snd,flow_snd,flow_snd]
  ring

lemma flow_add (u m e f : ℚ) (h : 1+m ≠ 0) :
    flow u e + flow (m*u) (e+f) = flow ((1+m)*u) (e+m/(1+m)*f) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add,flow_fst,flow_fst,flow_fst]
    ring
  rw [TrivSqZeroExt.snd_add,flow_snd,flow_snd,flow_snd]
  field_simp
  ring

lemma flow_inj {u v e f : ℚ} (hu : 0 < u) (h : flow u e = flow v f) : e = f := by
  have he := congrArg TrivSqZeroExt.fst h
  change u = v at he
  subst v
  exact mul_left_cancel₀ hu.ne' (congrArg TrivSqZeroExt.snd h)

variable (x y : ℚ)

def twoVertex : Fin 2 → Jet := ![flow y 0,flow x 0]
def twoExtra : Fin 2 → Jet := ![1-flow y 0,flow (x*y) 1 - flow x 0]

def twoInput (s : Table) := entry (twoVertex x y) (twoExtra x y) s
def twoOutput (s : Table) := push (twoVertex x y) (twoExtra x y) (twoInput x y s)

lemma output_zero (s : Table) :
    twoOutput x y s 0 = twoInput x y s 0 + flow x 0 * twoInput x y s 1 := by
  simp [twoOutput,push,twoVertex,twoExtra,Fin.sum_univ_two]
  ring

lemma output_one (s : Table) :
    twoOutput x y s 1 = flow y 0 * twoInput x y s 0 + flow (x*y) 1 * twoInput x y s 1 := by
  simp [twoOutput,push,twoVertex,twoExtra,Fin.sum_univ_two]
  ring

def carries (s : Table) (d : ℕ) (e f : ℚ) : Prop :=
  ∃ u : ℚ, 0 < u ∧ twoInput x y s 0 = flow u e ∧ twoInput x y s 1 = flow (y^d*u) (e+f)

def transmits (s : Table) (d : ℕ) (h : ℚ) : Prop :=
  ∃ u : ℚ, 0 < u ∧ twoOutput x y s 0 = flow u h ∧
    twoOutput x y s 1 = flow (y*u) (h+chance x y d)

lemma propagate (hx : 0 < x) (hy : 0 < y) {s : Table} {d : ℕ} {e f : ℚ}
    (h : carries x y s d e f) :
    transmits x y s d (e+chance x y d*f) := by
  obtain ⟨u,hu,h₀,h₁⟩ := h
  have hp : 0 < 1+x*y^d := by positivity
  refine ⟨(1+x*y^d)*u,by positivity,?_,?_⟩
  · rw [output_zero,h₀,h₁,flow_mul,zero_add,←mul_assoc,flow_add _ _ _ _ hp.ne',chance]
  rw [output_one,h₀,h₁,flow_mul,flow_mul,zero_add,
    show x*y*(y^d*u)=x*y^d*(y*u) by ring,
    show (1:ℚ)+(e+f) = e+(f+1) by ring,flow_add _ _ _ _ hp.ne',chance]
  congr 1 <;> ring

lemma closing (hx : 0 < x) (hy : 0 < y) {s t : Table} {d k : ℕ} {e f h : ℚ}
    (hs : carries x y s d e f) (ht : transmits x y t k h) :
    ∃ u : ℚ, 0 < u ∧
      evaluate (twoVertex x y) (twoExtra x y) (data (graft s t)) =
        flow u ((e + chance x y d * f) + h + chance x y d * chance x y k) := by
  obtain ⟨u,hu,s₀,s₁⟩ := hs
  obtain ⟨v,hv,t₀,t₁⟩ := ht
  have hp : 0 < 1+x*y^d := by positivity
  refine ⟨(1+x*y^d)*(y*u*v),by positivity,?_⟩
  rw [evaluate_data,Fin.sum_univ_two,entry_graft,entry_graft]
  change flow y 0 * (twoInput x y s 0 * twoOutput x y t 0) +
    flow x 0 * (twoInput x y s 1 * twoOutput x y t 1) = _
  rw [s₀,s₁,t₀,t₁,flow_mul,flow_mul,flow_mul,flow_mul,zero_add,zero_add,
    show y*(u*v) = y*u*v by ring,
    show x*(y^d*u*(y*v)) = x*y^d*(y*u*v) by ring,
    show e+f+(h+chance x y k) = (e+h)+(f+chance x y k) by ring,
    flow_add _ _ _ _ hp.ne']
  unfold chance
  congr 1
  ring

end D7.State
end

-- Original module D7.StateDegrees
/-!
# The unordered endpoint degrees follow from the cut table

The two entries of the infinitesimal palette track the one-edge
correction at each attachment. The normalized linear coefficient
is the sum of products of the endpoint chances.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts

variable (x y : ℚ) {n : ℕ}

lemma input_empty :
    carries x y leaf 0 0 0 := by
  refine ⟨1,one_pos,?_,?_⟩ <;> simp [twoInput,entry_leaf,flow_one]

lemma input_cons (b : Shape n) (s : Multiset (Shape n)) (i : Fin 2) :
    twoInput x y (centre (b ::ₘ s)) i =
      twoOutput x y (rooted n b) i * twoInput x y (centre s) i := by
  rw [twoInput,entry_centre,Multiset.map_cons,Multiset.prod_cons,twoInput,entry_centre]
  rfl

lemma input_centre (h : ∀ b : Shape n, transmits x y (rooted n b) (arity n b)
    (edgeSum x y (under n b))) (s : Multiset (Shape n)) :
    carries x y (centre s) s.card (childSum x y s) (childChance x y s) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [centre,Multiset.toList_zero,sprout,Multiset.card_zero,childSum,
      childChance,Multiset.map_zero,Multiset.sum_zero]
    exact input_empty _ _
  | cons b s ih =>
    obtain ⟨u,hu,h₀,h₁⟩ := h b
    obtain ⟨v,hv,e₀,e₁⟩ := ih
    refine ⟨u*v,mul_pos hu hv,?_,?_⟩
    · rw [input_cons,h₀,e₀,flow_mul]
      simp only [childSum,Multiset.map_cons,Multiset.sum_cons]
    rw [input_cons,h₁,e₁,flow_mul,Multiset.card_cons,pow_succ]
    simp only [childSum,childChance,Multiset.map_cons,Multiset.sum_cons]
    congr 1 <;> ring

lemma output_rooted (hx : 0 < x) (hy : 0 < y) (n : ℕ) (b : Shape n) :
    transmits x y (rooted n b) (arity n b) (edgeSum x y (under n b)) := by
  induction n with
  | zero =>
    simpa [rooted,arity,under,edgeSum] using propagate x y hx hy (input_empty x y)
  | succ n ih =>
    change Multiset (Shape n) at b
    change transmits x y (centre b) b.card (edgeSum x y (within b))
    rw [within_sum]
    exact propagate x y hx hy (input_centre x y ih b)

theorem degree_linear (hx : 0 < x) (hy : 0 < y) (s t : Multiset (Shape n)) :
    ∃ u : ℚ, 0 < u ∧ evaluate (twoVertex x y) (twoExtra x y) (cutTable s t) =
      flow u (edgeSum x y (degreePairs s t)) := by
  have ih := output_rooted x y hx hy n
  have h := closing x y hx hy (input_centre x y ih s)
    (propagate x y hx hy (input_centre x y ih t))
  rw [cutTable,degreePairs,edgeSum_cons,edgeSum_add,within_sum,within_sum, add_comm (chance x y s.card * chance x y t.card)]
  exact h

theorem degree_pairs_eq {s t u v : Multiset (Shape n)} (h : cutTable s t = cutTable u v) :
    degreePairs s t = degreePairs u v := by
  apply edgeSum_injective (pairs_ordered _ _) (pairs_ordered _ _)
  intro a b ha hb
  obtain ⟨k,hk,e⟩ := degree_linear a b ha hb s t
  obtain ⟨l,_,f⟩ := degree_linear a b ha hb u v
  rw [h,f] at e
  exact flow_inj hk e.symm

end D7.State
end

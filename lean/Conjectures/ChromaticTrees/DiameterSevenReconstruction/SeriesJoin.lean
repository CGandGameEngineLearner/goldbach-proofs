import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.Diameter

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Trunk
/-!
# The two prunings in branch coordinates

A child of a centre in the twice-pruned tree is encoded by its
number of original leaves and the positive leaf labels of its other
children.  Direct neighbours removed at either pruning are kept apart.
-/
noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Trunk
open Edges Graph Geometry Cuts

abbrev Row := Multiset ℕ
abbrev Tag := ℕ × Row
abbrev Star := Multiset Unit
abbrev Limb := Multiset Star
abbrev Side := Multiset Limb

def label (b : Limb) := b.count 0
def row (b : Limb) : Row := (b.filter (· ≠ 0)).map Multiset.card
def tag (b : Limb) : Tag := (label b,row b)
def star (p : ℕ) : Star := Multiset.replicate p ()
def limb (a : Tag) : Limb := Multiset.replicate a.1 0 + a.2.map star

lemma split_null {α : Type} [Zero α] [DecidableEq α] (s : Multiset α) :
    Multiset.replicate (s.count 0) 0 + s.filter (· ≠ 0) = s := by
  rw [←Multiset.filter_eq']
  exact Multiset.filter_add_not _ _

lemma star_card (s : Star) : star s.card=s :=
  (Multiset.eq_replicate_of_mem fun _ _ => Subsingleton.elim _ _).symm

lemma limb_tag (b : Limb) : limb (tag b) = b := by
  change Multiset.replicate (b.count 0) 0 + ((b.filter (· ≠ 0)).map Multiset.card).map star=b
  rw [Multiset.map_map,show (star ∘ Multiset.card : Star → Star)=id from funext star_card,
      Multiset.map_id,split_null]

theorem tag_injective : Function.Injective tag :=
  Function.LeftInverse.injective limb_tag

lemma tag_nil : tag 0=(0,0) := by simp [tag,label,row]

lemma row_pos (b : Limb) (p : ℕ) (h : p ∈ row b) : 0<p := by
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp ht).2

lemma total_size (b : Limb) : label b + (row b).card = b.card := by
  simpa [label,row] using congrArg Multiset.card (split_null b)

def active (s : Side) : Side := s.filter (· ≠ 0)
def leaves (s : Side) : ℕ := s.count 0
def children (s : Side) : Side := s.filter fun b => row b ≠ 0
def direct (s : Side) : Row := ((active s).filter fun b => row b=0).map label
def tips (s : Side) : Row := (s.map row).sum
def terminals (s : Side) : Row := direct s + tips s
def zeroRows (s : Side) : Multiset Row :=
  ((children s).filter fun b => label b=0).map row
def positive (s : Side) : Multiset Tag :=
  ((children s).filter fun b => label b≠0).map tag
def childData (s : Side) := (children s).map tag

lemma nil_row : row 0=0 := by simp [row]

lemma child_active {s : Side} {b : Limb} (h : b ∈ children s) : b ∈ active s := by
  obtain ⟨hb,hne⟩ := Multiset.mem_filter.mp h
  exact Multiset.mem_filter.mpr ⟨hb,by rintro rfl; exact hne nil_row⟩

lemma children_active (s : Side) : children (active s) = children s := by
  unfold children active
  rw [Multiset.filter_filter]
  have p : (fun b : Limb => row b ≠ 0 ∧ b ≠ 0) = (fun b : Limb => row b≠0) := by
    funext b
    exact propext ⟨And.left,fun h => ⟨h,by rintro rfl; exact h nil_row⟩⟩
  simp only [p]

lemma split_active (s : Side) :
    (active s).filter (fun b => row b=0) + children s = active s := by
  have h := Multiset.filter_add_not (fun b : Limb => row b=0) (active s)
  rw [←children_active s]
  exact h

lemma simple_eq {b : Limb} (h : row b=0) : b=Multiset.replicate (label b) 0 := by
  simpa [limb,tag,h] using (limb_tag b).symm

lemma active_decomp (s : Side) :
    (direct s).map (fun k => Multiset.replicate k (0:Star)) + children s = active s := by
  refine Eq.trans ?_ (split_active s)
  apply congrArg (· + children s)
  unfold direct
  rw [Multiset.map_map]
  refine Eq.trans ?_ (Multiset.map_id _)
  exact Multiset.map_congr rfl fun a ha => (simple_eq (Multiset.mem_filter.mp ha).2).symm

lemma split_children (s : Side) :
    (zeroRows s).map (Prod.mk 0) + positive s = childData s := by
  have h := congrArg (Multiset.map tag) (Multiset.filter_add_not (fun b => label b=0) (children s))
  rw [Multiset.map_add] at h
  unfold childData
  refine Eq.trans ?_ h
  apply congrArg (· + positive s)
  rw [zeroRows,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro b hb
  exact Prod.ext (Multiset.mem_filter.mp hb).2.symm rfl

lemma tips_eq (s : Side) : tips s = ((childData s).map Prod.snd).sum := by
  have h := congrArg (fun a : Side => (a.map row).sum) (Multiset.filter_add_not (fun b => row b=0) s)
  rw [Multiset.map_add,Multiset.sum_add] at h
  have z : (((s.filter fun b => row b=0).map row)).sum=0 := by
    apply Multiset.sum_eq_zero
    intro c hc
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
    exact (Multiset.mem_filter.mp hb).2
  rw [z,zero_add] at h
  unfold tips childData
  rw [Multiset.map_map]
  exact h.symm

theorem active_from (s t : Side) (hd : childData s=childData t)
    (he : terminals s=terminals t) : active s=active t := by
  have hc : children s=children t := Multiset.map_injective tag_injective hd
  rw [terminals,terminals,tips_eq,tips_eq,hd] at he
  rw [←active_decomp s,←active_decomp t,hc,add_right_cancel he]

end D7.Trunk
end

-- Original module D7.TypeFormula
/-!
# Recovering the two omitted layers

A type with first coordinate zero is a terminal, provided each side
reaches depth three. Removing those types and the known child types
leaves precisely the two centre types. This avoids assuming that
the centre labels or their orientation have already been recovered.
-/

noncomputable section
open scoped Classical
namespace D7.Trunk
open Edges State

abbrev Kind := ℕ × ℕ
def centreType (s : Side) : Kind := ((active s).card,leaves s)
def childType (a : Tag) : Kind := (a.2.card,a.1)
def tipType (p : ℕ) : Kind := (0,p)

lemma tipType_inj : Function.Injective tipType := fun _ _ h => congrArg Prod.snd h

lemma shape_level (b : Limb) : State.label (n:=1) b=childType (tag b) := by
  change ((b.filter fun t => t.card ≠ 0).card,(b.filter fun t => t.card=0).card) = _
  simp [childType,tag,row,Trunk.label,Multiset.filter_eq']

lemma side_level (s : Side) : State.label (n:=2) s=centreType s := by
  change ((s.filter fun t => t.card ≠ 0).card,(s.filter fun t => t.card=0).card) = _
  simp [centreType,active,Trunk.leaves,Multiset.filter_eq']

lemma bottom (s : Star) :
    below 1 s = if s=0 then 0 else {tipType s.card} := by
  change (if s.card=0 then 0 else State.label (n:=0) s ::ₘ (s.map (below 0)).sum) = _
  have h : (s.map (below 0)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro y hy
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hy
    rfl
  have t : State.label (n:=0) s=(0,s.card) := by
    change ((s.filter fun _ => (0:ℕ)≠0).card,(s.filter fun _ => (0:ℕ)=0).card) = _
    have e : (s.filter fun _ => (0:ℕ)≠0)=0 :=
      Multiset.eq_zero_of_forall_notMem fun _ hh => (Multiset.mem_filter.mp hh).2 rfl
    have g : (s.filter fun _ => (0:ℕ)=0)=s := Multiset.filter_eq_self.mpr (fun _ _ => rfl)
    rw [e,g,Multiset.card_zero]
  simp [h,t,tipType]

lemma row_sum (b : Limb) : (b.map fun a : Star => below 1 a).sum = (row b).map tipType := by
  induction b using Multiset.induction_on with
  | empty => simp [row]
  | cons t b ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,bottom]
    by_cases h : t=0 <;> simp [row,h,Multiset.singleton_add]

lemma branch_level (b : Limb) :
    below 2 b = (if b=0 then 0 else {childType (tag b)}) + (row b).map tipType := by
  change (if b.card=0 then 0 else State.label (n:=1) b ::ₘ (b.map fun a : Star => below 1 a).sum) = _
  by_cases h : b=0
  · subst b; simp [nil_row]
  simp [h,shape_level,row_sum,Multiset.singleton_add]

lemma side_sum (s : Side) : (s.map fun a : Limb => below 2 a).sum =
    (active s).map (childType ∘ tag) + (tips s).map tipType := by
  induction s using Multiset.induction_on with
  | empty => simp [active,tips]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,branch_level,ih]
    by_cases h : b=0 <;> simp [active,tips,h,Multiset.singleton_add,add_assoc,add_left_comm,add_comm]

lemma split_types (s : Side) :
    (active s).map (childType ∘ tag) = (direct s).map tipType + (childData s).map childType := by
  have h := congrArg (Multiset.map (childType ∘ tag)) (split_active s).symm
  rw [Multiset.map_add] at h
  simp only [direct,childData,Multiset.map_map]
  refine h.trans (congrArg (· + (children s).map (childType ∘ tag)) ?_)
  apply Multiset.map_congr rfl
  intro b hb
  simp [childType,tag,tipType,(Multiset.mem_filter.mp hb).2]

theorem type_formula (s : Side) : types (n:=2) s =
    {centreType s} + (childData s).map childType + (terminals s).map tipType := by
  change State.label (n:=2) s ::ₘ (s.map fun a : Limb => below 2 a).sum = _
  rw [side_level,side_sum,split_types,terminals,Multiset.map_add,←Multiset.singleton_add]
  ac_rfl

lemma deep_nonzero {s : Side} (h : children s≠0) : s≠0 ∧ active s≠0 := by
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h
  have h' := child_active hb
  exact ⟨by rintro rfl; simp [children] at h,fun e => by rw [e] at h'; exact Multiset.notMem_zero b h'⟩

lemma centre_positive {s : Side} (h : children s≠0) : 0<(centreType s).1 :=
  Multiset.card_pos.mpr (deep_nonzero h).2

def keepTips (t : Multiset Kind) := t.filter fun a => a.1=0

lemma select_tips {s : Side} (h : children s≠0) :
    keepTips (types (n:=2) s) = (terminals s).map tipType := by
  have h1 : (centreType s).1 ≠ 0 := (centre_positive h).ne'
  have h2 : keepTips ((childData s).map childType) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro t ht
    obtain ⟨hm,hz⟩ := Multiset.mem_filter.mp ht
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hm
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hr
    exact (Multiset.mem_filter.mp hb).2 (Multiset.card_eq_zero.mp hz)
  have h3 : keepTips ((terminals s).map tipType)=(terminals s).map tipType := by
    apply Multiset.filter_eq_self.mpr
    intro t ht
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp ht
    rfl
  rw [type_formula,keepTips,Multiset.filter_add,Multiset.filter_add]
  unfold keepTips at h2 h3
  rw [h2,h3]
  simp [h1]

end D7.Trunk
end

-- Original module D7.ReturnLayers
/-!
# The unassigned list of child tags

Both layers discarded by pruning can be recovered from the vertex types
and this single list. The two centre labels need no prescribed order.
-/
noncomputable section
open scoped Classical
namespace D7.Trunk
open Geometry Edges Graph Cuts State

abbrev Alive (s : Side) := children s ≠ 0
abbrev TypesAgree (s t u v : Side) :=
  types (n:=2) s + types (n:=2) t = types (n:=2) u + types (n:=2) v

def centres (s t : Side) : Multiset Kind := {centreType s} + {centreType t}
def allChildren (s t : Side) := childData s + childData t

lemma all_eq (s t : Side) : allChildren s t = childData (s+t) := by
  simp [allChildren,childData,children]

lemma combined_types (s t : Side) : types (n:=2) s + types (n:=2) t =
    centres s t + (allChildren s t).map childType + (terminals s + terminals t).map tipType := by
  rw [type_formula,type_formula,centres,allChildren,Multiset.map_add,Multiset.map_add]
  ac_rfl

lemma keep_add (x y : Multiset Kind) : keepTips (x+y)=keepTips x + keepTips y :=
  Multiset.filter_add _ _ _

variable {s t u v : Side}

theorem terminals_eq (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) : terminals s + terminals t = terminals u + terminals v := by
  have he := congrArg keepTips h
  rw [keep_add,keep_add,select_tips hs,select_tips ht,select_tips hu,select_tips hv,
      ←Multiset.map_add,←Multiset.map_add] at he
  exact Multiset.map_injective tipType_inj he

theorem residual_eq (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) :
    centres s t + (allChildren s t).map childType =
    centres u v + (allChildren u v).map childType := by
  have he := terminals_eq hs ht hu hv h
  unfold TypesAgree at h
  rw [combined_types,combined_types,he] at h
  exact add_right_cancel h

lemma direct_add (s t : Side) : direct (s+t) = direct s + direct t := by
  simp [direct,active]

lemma terminals_add (s t : Side) : terminals (s+t) = terminals s + terminals t := by
  simp only [terminals,tips,direct_add,Multiset.map_add,Multiset.sum_add]
  ac_rfl

lemma centre_leaves (s t : Side) :
    ((centres s t).map Prod.snd).sum=Trunk.leaves (s+t) := by
  simp [centres,centreType,Trunk.leaves]

lemma rebuild (s : Side) : s=Multiset.replicate (Trunk.leaves s) 0 + active s :=
  (split_null s).symm

theorem pool_iff_children (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) : s+t=u+v ↔ allChildren s t=allChildren u v := by
  constructor
  · intro e
    rw [all_eq,all_eq,e]
  intro e
  have r := residual_eq hs ht hu hv h
  rw [e] at r
  have c : centres s t=centres u v := add_right_cancel r
  have m : Trunk.leaves (s+t)=Trunk.leaves (u+v) := by
    rw [←centre_leaves,←centre_leaves,c]
  have a : active (s+t)=active (u+v) := by
    apply active_from
    · rwa [←all_eq,←all_eq]
    rw [terminals_add,terminals_add]
    exact terminals_eq hs ht hu hv h
  refine (rebuild (s+t)).trans (Eq.trans ?_ (rebuild (u+v)).symm)
  rw [m,a]

theorem combine (hz : zeroRows s + zeroRows t = zeroRows u + zeroRows v)
    (hp : positive s + positive t = positive u + positive v) :
    allChildren s t=allChildren u v := by
  have h (b c : Side) : allChildren b c =
      (zeroRows b + zeroRows c).map (Prod.mk 0) + (positive b + positive c) := by
    rw [allChildren,←split_children,←split_children,Multiset.map_add]
    ac_rfl
  rw [h,h,hz,hp]

theorem split_from_lists (hs : Alive s) (ht : Alive t) (hu : Alive u) (hv : Alive v)
    (h : TypesAgree s t u v) (hc : cutTable (n:=2) s t = cutTable (n:=2) u v)
    (hz : zeroRows s + zeroRows t = zeroRows u + zeroRows v)
    (hp : positive s + positive t = positive u + positive v) :
    s=u ∧ t=v ∨ s=v ∧ t=u :=
  diameter_seven_allocation s t u v ((pool_iff_children hs ht hu hv h).mpr (combine hz hp)) hc

end D7.Trunk
end

-- Original module D7.LiveSides
/-!
# No vacuous sides at diameter seven

If no child survives on one side after the second pruning, every
vertex of that half is within distance two of its centre.  The other
centre would then have eccentricity at most three.
-/
noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Trunk
open Graph Geometry Edges Cuts

lemma at_one (k : ℕ) : Height one k := by
  intro x
  have he : x=one.root := @Subsingleton.elim Unit _ x ()
  rw [he,dist_self]
  omega

lemma on_build {α : Type} (k : ℕ) (f : α → Pointed) (l : List α)
    (hs : ∀ x ∈ l, (f x).graph.Connected → Height (f x) k)
    (hc : (build f l).graph.Connected) : Height (build f l) (k+1) := by
  induction l with
  | nil => exact at_one _
  | cons b l ih =>
    let P := build f l
    let Q := f b
    change (glue P.graph Q.graph P.root Q.root true).Connected at hc
    have left : Height P (k+1) :=
      ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (left_connected hc)
    have right : Height Q k := hs b (List.mem_cons_self ..) (right_connected hc)
    intro v
    change P.V ⊕ Q.V at v
    change (glue P.graph Q.graph P.root Q.root true).dist (inl P.root) v ≤ k+1
    cases v with
    | inl x =>
      rw [left_dist hc]
      exact left x
    | inr y =>
      rw [cross_dist hc,dist_self]
      have := right y
      omega

lemma shape_height (n : ℕ) (v : Shape n) (hc : (realize n v).graph.Connected) :
    Height (realize n v) n := by
  induction n with
  | zero => exact at_one _
  | succ n ih =>
    change Multiset (Shape n) at v
    exact on_build n (realize n) v.toList (fun a _ => ih a) hc

lemma upper (s : Side) (hc : (half (n:=2) s).graph.Connected) : Height (half (n:=2) s) 3 :=
  on_build 2 (realize 2) s.toList (fun b _ => shape_height 2 b) hc

lemma shallow_limb {b : Limb} (h : row b=0) (hc : (realize 2 b).graph.Connected) :
    Height (realize 2 b) 1 := by
  refine on_build 0 (realize 1) b.toList ?_ hc
  intro t ht _
  change Star at t
  have he : t=0 := by
    by_contra hn
    have hmem : t.card ∈ row b :=
      Multiset.mem_map.mpr ⟨t,Multiset.mem_filter.mpr ⟨Multiset.mem_toList.mp ht,hn⟩,rfl⟩
    rw [h] at hmem
    exact Multiset.notMem_zero _ hmem
  subst t
  change Height (build (realize 0) (Multiset.toList (0 : Multiset (Shape 0)))) 0
  rw [Multiset.toList_zero,build]
  exact at_one _

lemma shallow {s : Side} (h : children s=0) (hc : (half (n:=2) s).graph.Connected) :
    Height (half (n:=2) s) 2 := by
  refine on_build 1 (realize 2) s.toList ?_ hc
  intro b hb
  change Limb at b
  apply shallow_limb
  by_contra hn
  have hm : b ∈ children s := Multiset.mem_filter.mpr ⟨Multiset.mem_toList.mp hb,hn⟩
  rw [h] at hm
  exact Multiset.notMem_zero _ hm

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem first_alive {s t : Side} {a b : V} (h : G.IsTree) (hd : G.diam=7)
    (e : AtEdge (n:=2) G a b s t) : Alive s := by
  intro hn
  obtain ⟨f,_,fb⟩ := e
  let P := half (n:=2) s
  let Q := half (n:=2) t
  have hc : (glue P.graph Q.graph P.root Q.root true).Connected := f.connected_iff.mp h.connected
  have l := shallow hn (left_connected hc)
  have r := upper t (right_connected hc)
  have hi : G.eccent b ≤ ↑(3:ℕ) := by
    rw [eccent_le_iff]
    intro x
    rw [←(h.connected.preconnected _ _).coe_dist_eq_edist,ENat.natCast_le_natCast,←f.dist_eq,fb]
    change (glue P.graph Q.graph P.root Q.root true).dist (inr Q.root) (f x) ≤ 3
    generalize f x = z
    change P.V ⊕ Q.V at z
    cases z with
    | inl y =>
      rw [dist_comm,cross_dist hc,dist_comm (u:=y),dist_self,add_zero]
      exact Nat.add_le_add_right (l y) _
    | inr y =>
      rw [right_dist hc]
      exact r y
  have hh := (radius_le_eccent (G:=G) (u:=b)).trans hi
  rw [(diameter_seven h hd).1] at hh
  norm_num at hh

theorem both_alive (h : G.IsTree) (hd : G.diam=7) (p : Presentation G 2) :
    Alive p.s ∧ Alive p.t :=
  ⟨first_alive h hd p.edge,first_alive h hd (reverse_edge p.edge)⟩

lemma cuts_of_presentation (p : Presentation G 2) :
    invariant G=cutTable p.s p.t := by
  obtain ⟨f,_,_⟩ := p.edge
  exact (iso_invariant f).trans (all_subgraphs p.s p.t)

theorem compared_cuts (h : G.IsTree) (h' : H.IsTree) (e : EqualChromatic G H)
    (p : Presentation G 2) (q : Presentation H 2) :
    cutTable p.s p.t=cutTable q.s q.t := by
  rw [←cuts_of_presentation,←cuts_of_presentation]
  exact (Distance.cuts_iff h h').mp e

end D7.Trunk
end

-- Original module D7.StateDecode
/-!
# Decoding the projected type product

Choose a radix larger than every first coordinate and specialize
y = T, z = T^radix. Among products of 1 - T^k for positive k, the
least possible k has coefficient minus its multiplicity. Cancellation
then recovers all exponents, including repeated ones.
-/

noncomputable section
namespace D7.State
open Polynomial

def univariate (s : Multiset ℕ) : Polynomial ℚ :=
  (s.map fun k => 1 - X^k).prod

lemma univariate_cons (k : ℕ) (s : Multiset ℕ) :
    univariate (k ::ₘ s) = (1-X^k) * univariate s := by
  rw [univariate,Multiset.map_cons,Multiset.prod_cons]
  rfl

lemma lowest {k : ℕ} (hk : 0 < k) {s : Multiset ℕ} (hs : ∀ i ∈ s, k ≤ i) :
    (univariate s).coeff 0 = 1 ∧ (univariate s).coeff k = -(s.count k : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [univariate,coeff_one,hk.ne']
  | cons i s ih =>
    obtain ⟨a,b⟩ := ih (fun j hj => hs _ (Multiset.mem_cons_of_mem hj))
    have h := hs i (Multiset.mem_cons_self _ _)
    have hi := (lt_of_lt_of_le hk h).not_ge
    rw [univariate_cons,sub_mul,one_mul,coeff_sub,coeff_sub,coeff_X_pow_mul',
      coeff_X_pow_mul',a,b,ite_eq_right hi,sub_zero,Multiset.count_cons]
    refine ⟨rfl,?_⟩
    rcases h.eq_or_lt with rfl|hlt
    · simp [a]; ring
    simp [hlt.ne,hlt.not_ge]

lemma unit_factor {k : ℕ} (hk : 0 < k) : (1-X^k : Polynomial ℚ) ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp [hk.ne'] at e

theorem univariate_injective {s t : Multiset ℕ}
    (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, 0 < i)
    (he : univariate s = univariate t) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases h : s + t = 0
    · have hc := congrArg Multiset.card h
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨k,hk,hl⟩ := Multiset.exists_min_image id h
    change ∀ i ∈ s + t, k ≤ i at hl
    have hp : 0 < k := (Multiset.mem_add.mp hk).elim (hs k) (ht k)
    have a := (lowest hp (s:=s) (fun i hi => hl i (Multiset.mem_add.mpr (.inl hi)))).2
    have b := (lowest hp (s:=t) (fun i hi => hl i (Multiset.mem_add.mpr (.inr hi)))).2
    rw [he,b,neg_inj,Nat.cast_inj] at a
    have hh : k ∈ s ∧ k ∈ t := by
      rw [←Multiset.count_pos,←Multiset.count_pos,a,and_self]
      rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,a,or_self] at hk
      exact hk
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hh.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem hh.2
    rw [univariate_cons,univariate_cons] at he
    exact congrArg (k ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi))
      (mul_left_cancel₀ (unit_factor hp) he))

def pack (m : ℕ) (p : ℕ × ℕ) := p.1 + m*p.2
def unpack (m k : ℕ) := (k % m, k / m)

lemma unpack_map {m : ℕ} {s : Multiset (ℕ × ℕ)} (h : ∀ p ∈ s, p.1 < m) :
    (s.map (pack m)).map (unpack m) = s := by
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl (g:=id) ?_).trans (Multiset.map_id _)
  intro p hp
  have e := h p hp
  simp [pack,unpack,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _
    _ (Nat.zero_lt_of_lt e),Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]

lemma factors_pack (m : ℕ) (s : Multiset (ℕ × ℕ)) :
    factors (X : Polynomial ℚ) (X^m) s = univariate (s.map (pack m)) := by
  simp only [factors,univariate,Multiset.map_map,Function.comp_def,pack,pow_add,pow_mul]

lemma packed_pos {m : ℕ} (hm : 0 < m) {s : Multiset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, 0 < p.1+p.2) : ∀ k ∈ s.map (pack m), 0 < k := by
  intro k hk
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hk
  have h := hs p hp
  unfold pack
  rcases Nat.eq_zero_or_pos p.2 with hq|hq
  · omega
  exact Nat.add_pos_right _ (Nat.mul_pos hm hq)

theorem factors_injective {s t : Multiset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, 0 < p.1+p.2) (ht : ∀ p ∈ t, 0 < p.1+p.2)
    (he : ∀ m : ℕ, factors (X : Polynomial ℚ) (X^m) s = factors X (X^m) t) : s = t := by
  let m := ((s+t).map Prod.fst).sum + 1
  have hm : 0 < m := Nat.succ_pos _
  have bound (p : ℕ × ℕ) (hp : p ∈ s+t) : p.1 < m :=
    Nat.lt_succ_of_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) p.1
      (Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  have e := he m
  rw [factors_pack,factors_pack] at e
  have e' := univariate_injective (packed_pos hm hs) (packed_pos hm ht) e
  have a := unpack_map (s:=s) (fun p hp => bound p (Multiset.mem_add.mpr (.inl hp)))
  have b := unpack_map (s:=t) (fun p hp => bound p (Multiset.mem_add.mpr (.inr hp)))
  rw [←a,←b,e']

end D7.State
end

-- Original module D7.StateTypes
/-!
# Recovering all vertex types of the first pruning

The input is the unmarked cut table. Neither the leaf count nor any
type data are assumed to be equal. Nonempty sides ensure that the
two endpoints really do survive the pruning.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts Polynomial

variable {n : ℕ} {s t u w : Multiset (Shape n)}

lemma types_add_pos (hs : s ≠ 0) (ht : t ≠ 0) :
    ∀ p ∈ types s + types t, 0 < p.1+p.2 := by
  intro p hp
  exact (Multiset.mem_add.mp hp).elim (types_pos hs) (types_pos ht)

theorem types_eq (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cutTable s t = cutTable u w) : types s + types t = types u + types w := by
  apply factors_injective (types_add_pos hs ht) (types_add_pos hu hw)
  intro m
  have e := scaledCore_eq hs ht hu hw h (-1) (-1) (X : Polynomial ℚ) (X^m) 0 (by simp)
  rw [project_core,project_core] at e
  exact mul_left_cancel₀ X_ne_zero e

end D7.State
end

-- Original module D7.Comparison
/-!
# Comparing two height-three halves on each tree

The finite-graph entry point supplies all structural side conditions
and equates the three-state evaluations, including on singular fibres.
-/
noncomputable section
open SimpleGraph
namespace D7.Trunk
open Geometry Graph Edges Cuts

structure Match (s t u w : Side) : Prop where
  left : Alive s
  right : Alive t
  left' : Alive u
  right' : Alive w
  cuts : cutTable (n:=2) s t=cutTable (n:=2) u w

variable {s t u w : Side} (m : Match s t u w)

theorem Match.symm (m : Match s t u w) : Match u w s t :=
  ⟨m.left',m.right',m.left,m.right,m.cuts.symm⟩

theorem Match.types (m : Match s t u w) : TypesAgree s t u w :=
  State.types_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts

theorem Match.core (m : Match s t u w) {K : Type} [CommRing K] [IsDomain K]
    (x v y z g : K) (he : y * (1+v) + g = z * (1+x+g)) :
    State.scaledCore (n:=2) x v y z g s t = State.scaledCore (n:=2) x v y z g u w :=
  State.scaledCore_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts x v y z g he

def inner (s t : Side) := centres s t + (allChildren s t).map childType

theorem Match.interior (m : Match s t u w) : inner s t=inner u w :=
  residual_eq m.left m.right m.left' m.right' m.types

theorem Match.tips (m : Match s t u w) : terminals s + terminals t = terminals u + terminals w :=
  terminals_eq m.left m.right m.left' m.right' m.types

theorem Match.count (m : Match s t u w) : (allChildren s t).card=(allChildren u w).card := by
  simpa [inner,centres] using congrArg Multiset.card m.interior

theorem Match.pool (m : Match s t u w) : s+t=u+w ↔ allChildren s t=allChildren u w :=
  pool_iff_children m.left m.right m.left' m.right' m.types

theorem Match.alignment (m : Match s t u w)
    (h : allChildren s t=allChildren u w) : s=u ∧ t=w ∨ s=w ∧ t=u :=
  diameter_seven_allocation s t u w (m.pool.mpr h) m.cuts

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

def OrdinaryCSFEq (G : SimpleGraph V) (H : SimpleGraph W) := EqualChromatic G H

theorem observations (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (p : Presentation G 2) (q : Presentation H 2) :
    Match p.s p.t q.s q.t := by
  have dh := (Distance.diameter hg hh e).symm.trans hd
  obtain ⟨s,t⟩ := both_alive hg hd p
  obtain ⟨u,w⟩ := both_alive hh dh q
  exact ⟨s,t,u,w,compared_cuts hg hh e p q⟩

def childPool (G : SimpleGraph V) := childData (Geometry.pool G 2)

theorem childPool_eq (p : Presentation G 2) : childPool G=allChildren p.s p.t := by
  unfold childPool
  rw [pool_eq p]
  exact (all_eq p.s p.t).symm

theorem graph_criterion (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) :
    Nonempty (G ≃g H) ↔ childPool G=childPool H := by
  obtain ⟨dh,_,_,criterion⟩ := Distance.diameter_seven_reduction hg hh hd e
  obtain ⟨p⟩ := (diameter_seven hg hd).2
  obtain ⟨q⟩ := (diameter_seven hh dh).2
  rw [criterion,pool_eq p,pool_eq q,childPool_eq p,childPool_eq q]
  exact (observations hg hh hd e p q).pool

theorem lift (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H)
    (solve : ∀ (p : Presentation G 2) (q : Presentation H 2),
      Match p.s p.t q.s q.t → allChildren p.s p.t=allChildren q.s q.t) :
    Nonempty (G ≃g H) := by
  obtain ⟨p⟩ := (diameter_seven hg hd).2
  obtain ⟨q⟩ := (diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact solve p q (observations hg hh hd e p q)

end D7.Trunk
end

-- Original module D7.PositiveDeck
/-!
# Positive branches via finite subrow counts

Order j lists all j-element selections from each terminal row, with
their own root. This is the divided-power (binomial) basis. It counts
different occurrences of an equal label separately. The transform is
triangular with diagonal one, including the rows of length zero.
-/
noncomputable section
namespace D7.Deck
open Trunk

abbrev Bag := Multiset Tag

def pick (j : ℕ) (a : Tag) := (a.2.powersetCard j).map (Prod.mk a.1)
def slice (j : ℕ) (A : Bag) := A.bind (pick j)
def Below (j : ℕ) (A B : Bag) := ∀ k, k<j → slice k A=slice k B
def First (j : ℕ) (A B : Bag) := Below j A B ∧ slice j A≠slice j B

variable {A B : Bag} {a b : Tag} {j : ℕ}

lemma plus (j : ℕ) (A B : Bag) : slice j (A+B)=slice j A+slice j B := by simp [slice]

lemma one (j : ℕ) (a : Tag) (A : Bag) : slice j (a ::ₘ A)=pick j a+slice j A := by
  simp [slice]

lemma picked (h : a ∈ slice j A) : ∃ b ∈ A, a.1=b.1 ∧ a.2≤b.2 ∧ a.2.card=j := by
  obtain ⟨b,hb,k⟩ := Multiset.mem_bind.mp h
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp k
  exact ⟨b,hb,rfl,Multiset.mem_powersetCard.mp hr⟩

lemma highest (a : Tag) : pick a.2.card a={a} := by simp [pick]

lemma self_mem (h : a ∈ A) : a ∈ slice a.2.card A :=
  Multiset.mem_bind.mpr ⟨a,h,by rw [highest];simp⟩

lemma maximal (A : Bag) (h : A≠0) : ∃ a ∈ A, ∀ b ∈ A, b.2.card≤a.2.card := by
  classical
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨a,ha,top⟩ := Finset.exists_max_image A.toFinset (fun v => v.2.card)
    ⟨b,Multiset.mem_toFinset.mpr hb⟩
  exact ⟨a,Multiset.mem_toFinset.mp ha, fun b hb => top b (Multiset.mem_toFinset.mpr hb)⟩

lemma member (a : Tag) (h : a∈A) (top : ∀ b ∈ A, b.2.card≤a.2.card)
    (e : ∀ j, slice j A=slice j B) : a∈B := by
  have t := self_mem h
  rw [e] at t
  obtain ⟨b,hb,eq,le,_⟩ := picked t
  have u := self_mem hb
  rw [←e] at u
  obtain ⟨c,hc,_,l,_⟩ := picked u
  have q := (Multiset.card_le_card l).trans (top c hc)
  exact (Prod.ext eq (Multiset.eq_of_le_of_card_le le q) : a=b).symm ▸ hb

theorem injective (e : ∀ j, slice j A=slice j B) : A=B := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases h : A=0
    · subst A
      by_contra ne
      obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm ne)
      have k := self_mem hb
      rw [←e] at k
      simp [slice] at k
    obtain ⟨a,ha,ht⟩ := maximal A h
    have hb := member a ha ht e
    obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
    apply congrArg (Multiset.cons a)
    apply ih A' (Multiset.lt_cons_self _ _)
    intro k
    have f := e k
    rw [one,one] at f
    exact add_left_cancel f

theorem first_exists (ne : A≠B) : ∃ k, First k A B := by
  classical
  have ex : ∃ k, slice k A≠slice k B := by
    by_contra! h
    exact ne (injective h)
  exact ⟨Nat.find ex,fun k h => not_ne_iff.mp (Nat.find_min ex h),Nat.find_spec ex⟩

lemma slice_zero (A : Bag) : slice 0 A=A.map (fun a => (a.1,0)) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice]
  | cons a A ih => rw [one,ih]; simp [pick]

lemma one_pick (c : Row) : c.powersetCard 1=c.map (fun i => ({i}:Row)) := by
  induction c using Multiset.induction_on with
  | empty => rw [Multiset.powersetCard_eq_empty 1 (by simp), Multiset.map_zero]
  | cons i c ih =>
    rw [show 1=0+1 from rfl,Multiset.powersetCard_cons,ih]
    simp
    rw [add_comm,Multiset.singleton_add]

lemma slice_one (A : Bag) :
    slice 1 A=A.bind (fun a => a.2.map (fun i => (a.1,{i}))) := by
  induction A using Multiset.induction_on with
  | empty => simp [slice]
  | cons a A ih => rw [one,ih]; simp [pick,one_pick, Multiset.map_map]

end D7.Deck
end

-- Original module D7.ForwardDiff
/-!
# Forward differences in the binomial basis

Every split is counted with the multiplicity of the choices of
positions. No ordering or distinctness of the labels is imposed.
-/
noncomputable section
namespace D7.FD
open Trunk

variable {R : Type} [CommRing R]

def diff (L : Row) (f : Row → R) (c : Row) : R :=
  (L.antidiagonal.map fun p => (-1:R)^p.1.card * f (p.2+c)).sum

lemma empty (f : Row → R) (c : Row) : diff 0 f c=f c := by simp [diff]

lemma step (i : ℕ) (L : Row) (f : Row → R) (c : Row) :
    diff (i ::ₘ L) f c=diff L f (i ::ₘ c)-diff L f c := by
  rw [diff,diff,diff,Multiset.antidiagonal_cons,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,Multiset.map_map,sub_eq_add_neg]
  simp [pow_succ,←Multiset.sum_map_neg]

lemma plus (L : Row) (f g : Row → R) (c : Row) :
    diff L (fun s => f s+g s) c=diff L f c+diff L g c := by
  simp only [diff,mul_add,Multiset.sum_map_add]

lemma minus (L : Row) (f g : Row → R) (c : Row) :
    diff L (fun s => f s-g s) c=diff L f c-diff L g c := by
  simp only [diff,mul_sub,Multiset.sum_map_sub]

lemma scalar (L : Row) (f : Row → R) (r : R) (c : Row) :
    diff L (fun s => r * f s) c=r * diff L f c := by
  induction L using Multiset.induction_on generalizing c with
  | empty => simp [empty]
  | cons i L ih => simp only [step,ih,mul_sub]

lemma shift (i : ℕ) (L : Row) (f : Row → R) (c : Row) :
    diff L (fun s => f (i ::ₘ s)) c=diff L f (i ::ₘ c) := by
  simp only [diff,Multiset.add_cons]

lemma extension (i : ℕ) (L : Row) (f : Row → R) (c : Row) :
    diff (i ::ₘ L) f c=diff L (fun s => f (i ::ₘ s)-f s) c := by
  rw [step,minus,shift]

theorem product (L : Row) (f g : Row → R) (c : Row) :
    diff L (fun s => f s*g s) c =
      (L.antidiagonal.map fun p => diff p.1 f (p.2+c)*diff p.2 g c).sum := by
  induction L using Multiset.induction_on generalizing c with
  | empty => simp [empty]
  | cons i L ih =>
    rw [step,ih,ih,Multiset.antidiagonal_cons,Multiset.map_add,Multiset.sum_add,
      Multiset.map_map,Multiset.map_map,←Multiset.sum_map_sub,←Multiset.sum_map_add]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro p _
    simp [step]
    ring

theorem newton (f : Row → R) (c : Row) (s : Row) :
    (c.powerset.map (fun L => diff L f s)).sum=f (c+s) := by
  induction c using Multiset.induction_on generalizing s with
  | empty => simp [empty]
  | cons i c ih =>
    rw [Multiset.powerset_cons,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
    simp only [Function.comp_apply,step,Multiset.sum_map_sub,ih,Multiset.add_cons,Multiset.cons_add]
    ring

lemma split_size {L : Row} {p : Row × Row} (h : p∈L.antidiagonal) :
    p.1.card+p.2.card=L.card := by rw [←Multiset.card_add,Multiset.mem_antidiagonal.mp h]

lemma split_end (L : Row) :
    L.antidiagonal.filter (fun p => p.1=0)={(0,L)} := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    rw [Multiset.antidiagonal_cons,Multiset.filter_add,Multiset.filter_map,Multiset.filter_map]
    simp [ih]

lemma parts (L : Row) :
    L.antidiagonal=(0,L) ::ₘ L.antidiagonal.filter (fun p => p.1≠0) := by
  have e := Multiset.filter_add_not (fun p : Row × Row => p.1=0) L.antidiagonal
  rw [split_end,Multiset.singleton_add] at e
  exact e.symm

end D7.FD
end

-- Original module D7.SeriesDifference
/-!
# Filtered finite differences

A regular family loses at least one order in the scale at every
terminal difference. The first allowed coefficient has no dependence on
the remaining terminals. Multiplication on these coefficients is subset
convolution, including all multiplicities.
-/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk

variable {R : Type} [CommRing R]

def Regular (f : Row → R⟦X⟧) := ∀ L c : Row, X^L.card ∣ diff L f c
def top (f : Row → R⟦X⟧) (L : Row) : R := coeff L.card (diff L f 0)
def conv (f g : Row → R) (L : Row) : R :=
  (L.antidiagonal.map fun p => f p.1 * g p.2).sum

lemma top_at {f : Row → R⟦X⟧} (h : Regular f) (L c : Row) :
    coeff L.card (diff L f c) = top f L := by
  induction c using Multiset.induction_on with
  | empty => rfl
  | cons i c ih =>
    have a := X_pow_dvd_iff.mp (h (i ::ₘ L) c) L.card (by simp)
    rw [step,map_sub,sub_eq_zero] at a
    exact a.trans ih

lemma start {k l : ℕ} {a b : R⟦X⟧} (ha : X^k ∣ a) (hb : X^l ∣ b) :
    coeff (k+l) (a*b) = coeff k a * coeff l b := by
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  rw [mul_mul_mul_comm,←pow_add,mul_comm (X^(k+l)),mul_comm (X^k),mul_comm (X^l),
    coeff_mul_X_pow',coeff_mul_X_pow',coeff_mul_X_pow']
  simp [coeff_zero_eq_constantCoeff]

lemma divisible {α : Type} {m : ℕ} {A : Multiset α} {f : α → R⟦X⟧}
    (h : ∀ i ∈ A, X^m ∣ f i) : X^m ∣ (A.map f).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons i A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact dvd_add (h _ (Multiset.mem_cons_self ..)) (ih (fun _ a => h _ (Multiset.mem_cons_of_mem a)))

variable {f g b : Row → R⟦X⟧}

lemma Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun s => f s*g s) := by
  intro L c
  rw [product]
  apply divisible
  intro p hp
  rw [←split_size hp,pow_add]
  exact mul_dvd_mul (hf _ _) (hg _ _)

lemma top_mul (hf : Regular f) (hg : Regular g) :
    top (fun s => f s*g s)=conv (top f) (top g) := by
  funext L
  rw [top,product,map_multiset_sum,conv,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p hp
  simp only [Function.comp_apply]
  rw [←split_size hp,start (hf _ _) (hg _ _),top_at hf,top_at hg]

lemma Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun s => f s+g s) := by
  intro L c
  rw [plus]
  exact dvd_add (hf _ _) (hg _ _)

lemma Regular.scale (hf : Regular f) (r : R⟦X⟧) : Regular (fun s => r*f s) := by
  intro L c
  rw [scalar]
  exact dvd_mul_of_dvd_right (hf _ _) _

lemma const_reg (r : R⟦X⟧) : Regular (fun _ => r) := by
  intro L c
  induction L using Multiset.induction_on generalizing c with
  | empty => simp
  | cons i L ih =>
    have e : diff L (fun _ => r) (i ::ₘ c) = diff L (fun _ => r) c := rfl
    rw [step,e,sub_self]
    exact dvd_zero _

lemma reg_of_product (hf : Regular f) (h0 : ∀ c, constantCoeff (f c)=1)
    (e : ∀ c, f c*g c=b c) (hb : Regular b) : Regular g := by
  intro L
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    intro c
    have he := product L f g c
    rw [show (fun s => f s*g s)=b from funext e,parts,Multiset.map_cons,Multiset.sum_cons,
      empty] at he
    have ht : X^L.card ∣ ((L.antidiagonal.filter fun p => p.1≠0).map
        fun p => diff p.1 f (p.2+c)*diff p.2 g c).sum := by
      apply divisible
      intro p hp
      obtain ⟨h,hp⟩ := Multiset.mem_filter.mp hp
      have l : p.2 < L := by
        rw [←Multiset.mem_antidiagonal.mp h]
        exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr hp)
      rw [←split_size h,pow_add]
      exact mul_dvd_mul (hf _ _) (ih _ l _)
    have u := dvd_sub (hb L c) ht
    rw [he,add_sub_cancel_right] at u
    have v := dvd_mul_of_dvd_left u ((f (L+c)).invOfUnit 1)
    rwa [mul_comm _ ((f (L+c)).invOfUnit 1),←mul_assoc,invOfUnit_mul _ _ (h0 _),one_mul] at v

end D7.FD
end

-- Original module D7.DeckTransfer
/-! # Reading the first difference from a sum of regular families -/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk Deck

lemma select_card (s : Row) (k : ℕ) :
    s.powerset.filter (fun L => L.card=k)=s.powersetCard k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [Multiset.powersetCard_zero_right]
  | cons i s ih =>
    rw [Multiset.powerset_cons,Multiset.filter_add,Multiset.filter_map]
    cases k with
    | zero => rw [ih];simp
    | succ k => simp [ih,Multiset.powersetCard_cons]

variable {R : Type} [CommRing R]

lemma select_sum (W : Multiset Row) (f : Row → R) (k : ℕ) :
    ((W.filter fun L => L.card=k).map f).sum =
    (W.map fun L => if L.card=k then f L else 0).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons L W ih =>
    by_cases e : L.card=k <;> simp [e,ih]

lemma power_expand (s : Row) (f : Row → R) (j : ℕ)
    (small : ∀ L : Row, j<L.card → f L=0) :
    (s.powerset.map f).sum =
      ∑ k ∈ Finset.range (j+1), ((s.powersetCard k).map f).sum := by
  simp_rw [←select_card,select_sum,←Multiset.sum_map_sum]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro L _
  by_cases h : L.card≤j
  · simp [Finset.mem_range,Nat.lt_succ_of_le h]
  simp [small _ (not_le.mp h)]

lemma expansion {f : Row → R⟦X⟧} (reg : Regular f) (s : Row) (j : ℕ) :
    coeff j (f s)=∑ k ∈ Finset.range (j+1),
      ((s.powersetCard k).map fun L => coeff j (diff L f 0)).sum := by
  have e := congrArg (coeff j) (newton f s 0)
  rw [add_zero,map_multiset_sum,Multiset.map_map] at e
  exact e.symm.trans (power_expand s _ j fun L h => X_pow_dvd_iff.mp (reg L 0) j h)

def total (A : Bag) (f : ℕ → Row → R) : R := (A.map fun a => f a.1 a.2).sum

lemma total_cons (f : ℕ → Row → R) (a : Tag) (A : Bag) :
    total (a ::ₘ A) f=f a.1 a.2+total A f := by simp [total]

lemma total_add (f : ℕ → Row → R) (A B : Bag) :
    total (A+B) f=total A f+total B f := by simp [total]

variable {F : ℕ → Row → R⟦X⟧} {A B : Bag} {j : ℕ}

lemma total_expansion (reg : ∀ h, Regular (F h)) (A : Bag) (j : ℕ) :
    coeff j (total A F)=∑ k ∈ Finset.range (j+1),
      total (slice k A) (fun h L => coeff j (diff L (F h) 0)) := by
  induction A using Multiset.induction_on with
  | empty => simp [total,slice]
  | cons a A ih =>
    simp only [total_cons,map_add,ih,expansion (reg a.1),one,total_add,Finset.sum_add_distrib]
    simp [total,pick,Multiset.map_map]

lemma total_top (F : ℕ → Row → R⟦X⟧) (A : Bag) (j : ℕ) :
    total (slice j A) (fun h L => coeff j (diff L (F h) 0))=
      total (slice j A) (fun h => top (F h)) := by
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨b,_,_,_,h⟩ := picked ha
  simp only [top,h]

theorem transfer (reg : ∀ h, Regular (F h)) (e : Below j A B) :
    X^j ∣ total A F-total B F ∧
    coeff j (total A F-total B F)=total (slice j A) (fun h => top (F h))-
      total (slice j B) (fun h => top (F h)) := by
  constructor
  · rw [X_pow_dvd_iff]
    intro n hn
    rw [map_sub,sub_eq_zero,total_expansion reg,total_expansion reg]
    exact Finset.sum_congr rfl fun i hi => by rw [e i (lt_of_le_of_lt
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn)]
  rw [map_sub,total_expansion reg,total_expansion reg,Finset.sum_range_succ,
    Finset.sum_range_succ,total_top,total_top]
  rw [add_sub_add_comm,add_eq_right,sub_eq_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [e i (Finset.mem_range.mp hi)]

end D7.FD
end

-- Original module D7.EulerLog
/-!
# Logarithmic comparison without convergence or series logarithms

Use the Euler logarithmic derivative. Its coefficient in order j
is j times the logarithmic coefficient. Every division here is by
a series with constant term one, over an arbitrary commutative ring.
-/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk

variable {R : Type} [CommRing R]

def E (a : R⟦X⟧) := X * derivative a
def inv1 (a : R⟦X⟧) := a.invOfUnit 1
def D (a : R⟦X⟧) := E a * inv1 a
def UnitAt (f : Row → R⟦X⟧) := ∀ c, constantCoeff (f c)=1

lemma E_coeff (a : R⟦X⟧) (n : ℕ) : coeff n (E a)=(n:R)*coeff n a := by
  cases n with
  | zero => simp [E,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [E,mul_comm,←pow_one (X : R⟦X⟧),coeff_mul_X_pow,coeff_derivative,Nat.cast_succ,mul_comm]

lemma E_sub (a b : R⟦X⟧) : E (a-b)=E a-E b := by simp only [E,map_sub,mul_sub]
lemma E_mul (a b : R⟦X⟧) : E (a*b)=E a*b+a*E b := by
  rw [E,E,E,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

variable {a b : R⟦X⟧} {f g : Row → R⟦X⟧}

lemma inv_mul (h : constantCoeff a=1) : inv1 a*a=1 := invOfUnit_mul _ _ h
lemma mul_inv (h : constantCoeff a=1) : a*inv1 a=1 := mul_invOfUnit _ _ h

lemma D_mul_self (ha : constantCoeff a=1) : D a*a=E a := by rw [D,mul_assoc,inv_mul ha,mul_one]

lemma D_const (a : R⟦X⟧) : constantCoeff (D a)=0 := by simp [D,E]

lemma D_mul (ha : constantCoeff a=1) (hb : constantCoeff b=1) :
    D (a*b)=D a+D b := by
  have h : constantCoeff (a*b)=1 := by rw [map_mul,ha,hb,mul_one]
  have e : (D a+D b)*(a*b)=E (a*b) := by
    rw [E_mul,add_mul,←mul_assoc,D_mul_self ha,mul_left_comm (D b),D_mul_self hb]
  rw [D,←e,mul_assoc,mul_inv h,mul_one]

lemma E_diff (f : Row → R⟦X⟧) (L c : Row) :
    diff L (fun s => E (f s)) c=E (diff L f c) := by
  induction L using Multiset.induction_on generalizing c with
  | empty => rw [empty,empty]
  | cons i L ih => rw [step,step,ih,ih,E_sub]

lemma Regular.euler (h : Regular f) : Regular (fun s => E (f s)) := by
  intro L c
  rw [E_diff,X_pow_dvd_iff]
  intro k hk
  rw [E_coeff,X_pow_dvd_iff.mp (h L c) _ hk,mul_zero]

lemma Regular.quot (hf : Regular f) (hg : Regular g) (h : UnitAt f) :
    Regular (fun c => g c*inv1 (f c)) :=
  reg_of_product hf h (fun c => by rw [mul_left_comm,mul_inv (h c),mul_one]) hg

lemma Regular.logarithmic (hf : Regular f) (h : UnitAt f) :
    Regular (fun c => D (f c)) := hf.quot hf.euler h

lemma equation (hf : Regular f) (h : UnitAt f) (L : Row) :
    conv (top f) (top (fun c => D (f c))) L = (L.card : R) * top f L := by
  rw [←top_mul hf (hf.logarithmic h)]
  have k : (fun c => f c*D (f c))=(fun c => E (f c)) := by
    funext c
    rw [mul_comm,D_mul_self (h c)]
  rw [k,top,E_diff,E_coeff,top]

lemma correction (ha : constantCoeff a=1) (hb : constantCoeff b=1) :
    E (a-b)=a*(D a-D b)+(a-b)*D b := by
  rw [E_sub,←D_mul_self ha,←D_mul_self hb]
  ring

lemma D_coeff {n : ℕ} (ha : constantCoeff a=1) (hb : constantCoeff b=1)
    (hd : X^n ∣ a-b) (he : X^n ∣ D a-D b) :
    (n:R)*coeff n (a-b)=coeff n (D a-D b) := by
  have x := start (k:=0) (a:=a) (by simp) he
  have y := start (l:=0) (b:=D b) hd (by simp)
  rw [zero_add,coeff_zero_eq_constantCoeff,ha,one_mul] at x
  rw [add_zero,coeff_zero_eq_constantCoeff,D_const,mul_zero] at y
  rw [←E_coeff,correction ha hb,map_add,x,y,add_zero]

variable [IsDomain R] [CharZero R]

theorem D_low {j : ℕ} (ha : constantCoeff a=1) (hb : constantCoeff b=1)
    (e : X^j ∣ D a-D b) : X^j ∣ a-b := by
  rw [X_pow_dvd_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hj
    by_cases hk : k=0
    · rw [hk,coeff_zero_eq_constantCoeff,map_sub,ha,hb,sub_self]
    have hx := D_coeff ha hb (n:=k) (X_pow_dvd_iff.mpr (fun i hi => ih i hi (hi.trans hj)))
      ((pow_dvd_pow X hj.le).trans e)
    rw [X_pow_dvd_iff.mp e k hj] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hk)

end D7.FD
end

-- Original module D7.SeriesTransfer
/-!
# Two product rules for a first differing selection

The unjoined branch product is read in order j. The additional factor
for the branch joining its parent starts at order j+1.
-/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk Deck

variable {R : Type} [CommRing R]

def pool (A : Bag) (f : ℕ → Row → R⟦X⟧) :=
  (A.map fun a => f a.1 a.2).prod

def delta (A B : Bag) (F : ℕ → Row → R) := total A F-total B F

lemma pool_cons (F : ℕ → Row → R⟦X⟧) (a : Tag) (A : Bag) :
    pool (a ::ₘ A) F=F a.1 a.2*pool A F := by simp [pool]

lemma pool_add (F : ℕ → Row → R⟦X⟧) (A B : Bag) :
    pool (A+B) F=pool A F*pool B F := by simp [pool]

variable {A B : Bag} {F : ℕ → Row → R⟦X⟧} {j : ℕ}

lemma pool_const (h : ∀ i, UnitAt (F i)) (A : Bag) : constantCoeff (pool A F)=1 := by
  induction A using Multiset.induction_on with
  | empty => simp [pool]
  | cons a A ih => rw [pool_cons,map_mul,h _ _,ih,mul_one]

lemma pool_D (h : ∀ i, UnitAt (F i)) (A : Bag) :
    D (pool A F)=total A (fun i s => D (F i s)) := by
  induction A using Multiset.induction_on with
  | empty => simp [pool,total,D,E]
  | cons a A ih => rw [pool_cons,D_mul (h _ _) (pool_const h A),ih,total_cons]

theorem cut_transfer [IsDomain R] [CharZero R]
    (reg : ∀ i, Regular (F i)) (h : ∀ i, UnitAt (F i)) (e : Below j A B) :
    X^j ∣ pool A F-pool B F ∧
    (j:R)*coeff j (pool A F-pool B F) =
      delta (slice j A) (slice j B) (fun i => top fun c => D (F i c)) := by
  have t := transfer (F:=fun i s => D (F i s)) (fun i => (reg i).logarithmic (h i)) e
  rw [←pool_D h,←pool_D h] at t
  have s := D_low (pool_const h A) (pool_const h B) t.1
  exact ⟨s,(D_coeff (pool_const h A) (pool_const h B) s t.1).trans t.2⟩

def join (g : Row → R⟦X⟧) (c : Row) := 1+X*g c
def rate (g : Row → R⟦X⟧) (c : Row) := (g c+E (g c))*inv1 (join g c)

lemma join_unit (g : Row → R⟦X⟧) : UnitAt (join g) := fun _ => by simp [join]

lemma join_D (g : Row → R⟦X⟧) (c : Row) : D (join g c)=X*rate g c := by
  have h : E (join g c)=X*(g c+E (g c)) := by
    simp [join,E,Derivation.leibniz]; ring
  rw [D,h,rate,mul_assoc]

variable {g : Row → R⟦X⟧}

lemma Regular.joined (h : Regular g) : Regular (join g) :=
  (const_reg 1).add (h.scale X)

lemma Regular.rate (h : Regular g) : Regular (rate g) :=
  h.joined.quot (h.add h.euler) (join_unit g)

lemma top_joined (h : Regular g) (L : Row) :
    top (join g) L=if L=0 then 1 else 0 := by
  by_cases z : L=0
  · subst L
    rw [top,empty,Multiset.card_zero,coeff_zero_eq_constantCoeff,join_unit g,ite_eq_left rfl]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero z
  obtain ⟨c,hc⟩ := Multiset.exists_cons_of_mem hi
  rw [ite_eq_right z,top]
  unfold join
  rw [plus,scalar]
  have d : X^(L.card+1) ∣ X*diff L g 0 := by
    rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) (h L 0)
  have t : diff L (fun _ => (1:R⟦X⟧)) 0=0 := by
    rw [hc,step]; exact sub_self _
  rw [t,zero_add,X_pow_dvd_iff.mp d _ (by omega)]

lemma rate_top (h : Regular g) (L : Row) :
    top (rate g) L=(L.card+1:R)*top g L := by
  have e : (fun c => join g c*rate g c)=(fun c => g c+E (g c)) := by
    funext c
    rw [rate,mul_left_comm,mul_inv (join_unit g c),mul_one]
  have t := congrFun (top_mul h.joined h.rate) L
  rw [e,conv,parts,Multiset.map_cons,Multiset.sum_cons] at t
  have z : ((L.antidiagonal.filter (fun p => p.1≠0)).map
      (fun p => top (join g) p.1 * top (rate g) p.2)).sum=0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
    rw [top_joined h,ite_eq_right (Multiset.mem_filter.mp hp).2,zero_mul]
  rw [z,add_zero,top_joined h,ite_eq_left rfl,one_mul] at t
  rw [←t,top,plus,map_add,E_diff,E_coeff,top]
  ring

end D7.FD
end

-- Original module D7.SeriesJoin
/-! # Joined products start one order later, also at order zero -/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk Deck

variable {R : Type} [CommRing R]

lemma total_scale (A : Bag) (F : ℕ → Row → R) (r : R) :
    total A (fun h c => r*F h c)=r*total A F := by
  induction A using Multiset.induction_on with
  | empty => simp [total]
  | cons a A ih => rw [total_cons,total_cons,ih,mul_add]

def openPool (A : Bag) (g : ℕ → Row → R⟦X⟧) := pool A (fun h => join (g h))

lemma open_D (A : Bag) (g : ℕ → Row → R⟦X⟧) :
    D (openPool A g)=X*total A (fun h => rate (g h)) := by
  rw [openPool,pool_D (fun i => join_unit (g i)),←total_scale]
  simp only [join_D]

lemma open_const (A : Bag) (g : ℕ → Row → R⟦X⟧) :
    constantCoeff (openPool A g)=1 := pool_const (fun _ => join_unit _) A

variable {g : ℕ → Row → R⟦X⟧} {A B : Bag} {j : ℕ}

lemma rate_total (reg : ∀ h, Regular (g h)) (j : ℕ) (A : Bag) :
    total (slice j A) (fun h => top (rate (g h)))=
      (j+1:R)*total (slice j A) (fun h => top (g h)) := by
  rw [←total_scale]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨b,_,_,_,h⟩ := picked ha
  simpa only [h] using rate_top (reg a.1) a.2

theorem join_transfer [IsDomain R] [CharZero R] (reg : ∀ i, Regular (g i)) (e : Below j A B) :
    X^(j+1) ∣ openPool A g-openPool B g ∧
    coeff (j+1) (openPool A g-openPool B g) =
      delta (slice j A) (slice j B) (fun i => top (g i)) := by
  have t := transfer (F:=fun i => rate (g i)) (fun i => (reg i).rate) e
  have d : X^(j+1) ∣ D (openPool A g)-D (openPool B g) := by
    rw [pow_succ',open_D,open_D,←mul_sub]
    exact mul_dvd_mul (dvd_refl _) t.1
  have s := D_low (open_const A g) (open_const B g) d
  refine ⟨s,?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) : ((j+1:ℕ):R)≠0)
  rw [D_coeff (open_const A g) (open_const B g) s d,open_D,open_D,←mul_sub,
    mul_comm X,←pow_one (X:R⟦X⟧),coeff_mul_X_pow,t.2,rate_total reg,rate_total reg,
    Nat.cast_succ,delta,mul_sub]

end D7.FD
end

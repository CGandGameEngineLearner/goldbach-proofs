import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroFlipTotals

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroFlipInputs
/-!
# Size classes and split neighbour totals with two or more positive children

The entire zero-row union supplies both moments needed by the symmetric
case of the incidence calculation. The resulting orientation places the
two centres, all child sizes and every type of positive neighbour.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

structure Oriented (s t u v : Trunk.Side) : Prop extends Aligned s t u v where
  rows : zeroRows s + zeroRows t = zeroRows u + zeroRows v
  first : SideData s u
  second : SideData t v

lemma MixedTotals.reverse (e : MixedTotals s t u v) : MixedTotals s t v u :=
  mixed_totals_swap_right e

lemma MixedTotals.combined (e : MixedTotals s t u v) : Combined s t u v := by
  intro p
  rw [e.1]

lemma MixedTotals.squares (e : MixedTotals s t u v) : CombinedSquares s t u v := by
  intro p
  rw [e.1]

lemma MixedTotals.neighbours_eq (e : MixedTotals s t u v) (m : Trunk.Match s t u v)
    (h : Aligned s t u v) : neighbours s + neighbours t = neighbours u + neighbours v := by
  have k := m.positive_types (aligned_centres h)
  rw [neighbours_parts,neighbours_parts,neighbours_parts,neighbours_parts, add_add_add_comm,add_add_add_comm (b:=(positive u).map childType),
    ←Multiset.map_add,←Multiset.map_add,←Multiset.map_add,←Multiset.map_add,e.2,k]

lemma aligned_flip (e : Aligned s t u v) (h : Twin s t) : Aligned s t v u :=
  ⟨e.left,e.right.symm,h.1.trans e.headB,h.1.symm.trans e.headA,
    h.2.trans e.sizesB,h.2.symm.trans e.sizesA⟩

lemma orient_from_totals (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : MixedTotals s t u v) : Oriented s t u v ∨ Oriented s t v u := by
  have k := h.neighbours_eq m e
  by_cases ht : Twin s t
  · rcases split_symmetric m e ht h.combined h.squares k with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨e,h.1,a,b⟩
    exact .inr ⟨aligned_flip e ht,h.reverse.1,a,b⟩
  have hd : DistinctSides s t := by
    unfold Twin at ht
    unfold DistinctSides
    tauto
  obtain ⟨a,b⟩ := split_asymmetric m e hd h.combined k
  exact .inl ⟨e,h.1,a,b⟩

theorem mixed_orientation (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t) :
    Oriented s t u v ∨ Oriented s t v u := by
  have k := mixed_totals m n h
  rcases align_from_double m n with e|e
  · exact orient_from_totals m e k
  exact (orient_from_totals (exchange_right m) e k.reverse).symm

lemma Oriented.bright_types (e : Oriented s t u v) :
    (Deck.bright s + Deck.bright t).map childType = (Deck.bright u + Deck.bright v).map childType := by
  simp only [Multiset.map_add,Deck.bright_types,e.first.1,e.second.1]

end D7.Zero
end

-- Original module D7.ZeroEdgeJet
/-!
# A transverse edge derivative for every surviving core

Use x = -1 + ε y and v = -1 + ε z with g = 0. The first two states
are then closed under all transfers, even at zero centres. At ε = 0
the vertices are independent. After subtraction of the known vertex
term each joined edge contributes the product of the endpoint shares.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z : K)

def edgeInput (r : K) : DualNumber K := -1 + eps * pin r

def logFlow (m d : K) := pin m * increment d

def response (a : K) := a / (a-1)

def regularEdge : Prop := ∀ i j : ℕ, 0 < i+j → y^i*z^j ≠ 1

def edgeWeight (k : Kind) := y^k.1 * z^k.2

def typeShare (k : Kind) := response (edgeWeight y z k)

def shares (l : Multiset Kind) := (l.map (typeShare y z)).sum

def edgeMass (l : Multiset Kind) := (l.map fun k => 1 - edgeWeight y z k).prod

def startMass (a : Row) := (a.map fun i => 1-z^i).prod

def tipShares (a : Row) := (a.map fun i => response (z^i)).sum

lemma share_add (l k : Multiset Kind) : shares y z (l+k) = shares y z l + shares y z k := by
  simp [shares]

lemma mass_multiply (l k : Multiset Kind) : edgeMass y z (l+k) = edgeMass y z l * edgeMass y z k := by
  simp [edgeMass]

lemma log_flow_mul (a b c d : K) : logFlow a b * logFlow c d = logFlow (a*c) (b+d) := by
  rw [logFlow,logFlow,logFlow,increment_add,map_mul]
  ring

lemma log_flow_pin (a : K) : logFlow a 0 = pin a := by simp [logFlow]

lemma log_flow_one : logFlow (1:K) 0 = 1 := by rw [log_flow_pin,map_one]

lemma log_flow_inj {m n a b : K} (h : m ≠ 0) (e : logFlow m a = logFlow n b) : a=b := by
  have k := congrArg TrivSqZeroExt.fst e
  have r := congrArg TrivSqZeroExt.snd e
  simp [logFlow] at k r
  subst n
  exact mul_left_cancel₀ h r

lemma log_join (m d e r w : K) (hw : w ≠ 1) :
    logFlow m d + edgeInput r * pin w * logFlow m (d+e) =
      logFlow ((1-w)*m) (d + response w*(e-r)) := by
  apply TrivSqZeroExt.ext
  · simp [logFlow,edgeInput]
    ring
  simp [logFlow,edgeInput,response]
  field_simp
  ring

lemma log_tip (r w : K) (h : w ≠ 1) :
    1 + edgeInput r * pin w = logFlow (1-w) (-r * response w) := by
  simpa only [log_flow_one,mul_one,zero_add,zero_sub,mul_neg,neg_mul,mul_comm r _]
    using log_join 1 0 0 r w h

lemma log_terminal (h : regularEdge y z) (r : K) (c : Row) (hc : ∀ i ∈ c, 0 < i) :
    State.terminalProd (edgeInput r) (pin z) c = logFlow (startMass z c) (-r * tipShares z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.terminalProd,startMass,tipShares,log_flow_one]
  | cons i c ih =>
    have hi := hc i (Multiset.mem_cons_self ..)
    have hk : z^i ≠ 1 := by simpa using h 0 i (by omega)
    rw [State.terminalProd,Multiset.map_cons,Multiset.prod_cons,←State.terminalProd,
      ←map_pow,log_tip r _ hk,ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj)),log_flow_mul,
      startMass,startMass,Multiset.map_cons,Multiset.prod_cons,tipShares,tipShares,
      Multiset.map_cons,Multiset.sum_cons,mul_add]

def edgeLift (s t : Trunk.Side) : DualNumber K :=
  State.scaledCore (n:=2) (edgeInput y) (edgeInput z) (pin y) (pin z) 0 s t

open Polynomial in
lemma edge_lift_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    edgeLift y z s t = edgeLift y z u v := by
  have h := m.core (-1+X*C y) (-1+X*C z) (C y) (C z) 0 (by ring)
  have k := congrArg (eval₂RingHom pin eps) h
  rw [State.map_scaledCore _ _ _ _ _ _ (n:=2) s t,
    State.map_scaledCore _ _ _ _ _ _ (n:=2) u v] at k
  simp only [map_mul,map_add,map_neg,map_one,map_zero,coe_eval₂RingHom,eval₂_C,eval₂_X] at k
  exact k

end D7.Zero
end

-- Original module D7.ZeroEdgeSide
/-!
# First variation of either half at the two-state point

Each limb gives the same constant in both parent states. The slope
difference is the share of its root times y-z. The formulas include
direct terminals and zero children without any exception.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z : K)

def childShare (b : Limb) := typeShare y z (childType (tag b))

def limbEdge (b : Limb) := childShare y z b * tipShares z (row b)

def subTypes (s : Trunk.Side) := (s.map fun b : Limb => State.below 2 b).sum

def insideEdges (s : Trunk.Side) := ((active s).map (limbEdge y z)).sum

def incidentRoots (s : Trunk.Side) := ((active s).map (childShare y z)).sum

def sideEdges (s : Trunk.Side) :=
  insideEdges y z s + typeShare y z (centreType s) * incidentRoots y z s

def allEdges (s t : Trunk.Side) :=
  sideEdges y z s + sideEdges y z t + typeShare y z (centreType s) * typeShare y z (centreType t)

def halfSlope (s : Trunk.Side) (r : K) :=
  -y * shares y z (subTypes s) + (y-z) * insideEdges y z s + (y-r) * incidentRoots y z s

lemma branch_mass {b : Limb} (hb : b ≠ 0) :
    edgeMass y z (State.below 2 b) = (1-neighbour y z b) * startMass z (row b) := by
  rw [branch_level,ite_eq_right hb,mass_multiply]
  simp [edgeMass,startMass,Multiset.map_map,childType,tag,tipType,edgeWeight,
    neighbour]

lemma branch_shares {b : Limb} (hb : b ≠ 0) :
    shares y z (State.below 2 b) = childShare y z b + tipShares z (row b) := by
  rw [branch_level,ite_eq_right hb,share_add]
  simp [shares,childShare,typeShare,tipShares,edgeWeight,Multiset.map_map,Function.comp_def,tipType]

lemma edge_limb (h : regularEdge y z) (r : K) {b : Limb} (hb : b ≠ 0) :
    State.limbTerm (edgeInput y) (edgeInput z) (pin y) (pin z) (edgeInput r) b =
      logFlow (edgeMass y z (State.below 2 b))
        (-y * shares y z (State.below 2 b) + (y-z) * limbEdge y z b + (y-r) * childShare y z b) := by
  have hp : 0 < (row b).card + label b := by
    rw [add_comm,total_size]
    exact Multiset.card_pos.mpr hb
  have hw : neighbour y z b ≠ 1 := h _ _ hp
  have he : -z * tipShares z (row b) =
      -y * tipShares z (row b) + (y-z)*tipShares z (row b) := by ring
  rw [State.limbTerm,log_terminal y z h _ _ (row_pos b),log_terminal y z h _ _ (row_pos b),
    ←map_pow,←map_pow,mul_assoc (edgeInput r),←map_mul,←neighbour,he,
    log_join _ _ _ _ _ hw,branch_mass y z hb,branch_shares y z hb,limbEdge]
  change _ = logFlow _ (-y * (response (neighbour y z b) + _) +
    (y-z) * (response (neighbour y z b) * _) + (y-r) * response (neighbour y z b))
  congr 1
  ring

lemma sub_types_cons (s : Trunk.Side) (b : Limb) :
    subTypes (b ::ₘ s) = State.below 2 b + subTypes s := by simp [subTypes]

lemma half_slope_cons (s : Trunk.Side) (r : K) {b : Limb} (hb : b ≠ 0) :
    halfSlope y z (b ::ₘ s) r =
      (-y * shares y z (State.below 2 b) + (y-z) * limbEdge y z b + (y-r) * childShare y z b) +
      halfSlope y z s r := by
  simp only [halfSlope,sub_types_cons,share_add,insideEdges,incidentRoots,active,
    Multiset.filter_cons,hb,ne_eq,not_false_eq_true,ite_true,Multiset.singleton_add,Multiset.map_cons,Multiset.sum_cons]
  ring

lemma edge_half (h : regularEdge y z) (r : K) (s : Trunk.Side) :
    State.halfTerm (edgeInput y) (edgeInput z) (pin y) (pin z) (edgeInput r) s =
      logFlow (edgeMass y z (subTypes s)) (halfSlope y z s r) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [State.halfTerm,State.terminalProd,halfSlope,shares,subTypes,edgeMass,insideEdges,
      incidentRoots,active,direct,children,log_flow_one]
  | cons b s ih =>
    by_cases hb : b=0
    · subst b
      rw [State.halfTerm_zero,ih]
      simp [sub_types_cons,branch_level,nil_row,halfSlope,insideEdges,incidentRoots,active]
    rw [State.halfTerm_branch _ _ _ _ _ _ hb,edge_limb y z h _ hb,ih,log_flow_mul,
      sub_types_cons,mass_multiply,half_slope_cons y z _ _ hb]

lemma all_type_mass (s : Trunk.Side) :
    edgeMass y z (State.types (n:=2) s) =
      (1-edgeWeight y z (centreType s))*edgeMass y z (subTypes s) := by
  change edgeMass y z (State.label (n:=2) s ::ₘ subTypes s) = _
  rw [side_level,edgeMass,Multiset.map_cons,Multiset.prod_cons]
  rfl

lemma all_type_shares (s : Trunk.Side) :
    shares y z (State.types (n:=2) s) =
      typeShare y z (centreType s) + shares y z (subTypes s) := by
  change shares y z (State.label (n:=2) s ::ₘ subTypes s) = _
  rw [side_level,shares,Multiset.map_cons,Multiset.sum_cons]
  rfl

end D7.Zero
end

-- Original module D7.ZeroEdgeJoin
/-!
# The typed edge score is determined by the cut table

The edge score is a field identity, so the variables may later be
rational functions. This avoids limiting arguments at exceptional
colours or poles. There is no assumption on the signs of the centres.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z : K)

def ordinaryHalf (s : Trunk.Side) (r : K) :=
  State.halfTerm (edgeInput y) (edgeInput z) (pin y) (pin z) (edgeInput r) s

def sideResponse (s : Trunk.Side) := typeShare y z (centreType s)

def entrySlope (s : Trunk.Side) :=
  -y * shares y z (State.types (n:=2) s) + (y-z) * sideEdges y z s

def rootConstant (s : Trunk.Side) := edgeMass y z (State.types (n:=2) s)

def linkEntry (s : Trunk.Side) (r : K) :=
  ordinaryHalf y z s y +
    edgeInput r * (pin (edgeWeight y z (centreType s)) * ordinaryHalf y z s z)

lemma edge_regular_centre (h : regularEdge y z) {s : Trunk.Side} (hs : Alive s) :
    edgeWeight y z (centreType s) ≠ 1 :=
  h _ _ (Nat.add_pos_left (centre_positive hs) _)

lemma edge_slope_diff (s : Trunk.Side) :
    halfSlope y z s z = halfSlope y z s y + (y-z)*incidentRoots y z s := by
  simp [halfSlope]

lemma link_entry (h : regularEdge y z) {s : Trunk.Side} (hs : Alive s) (r : K) :
    linkEntry y z s r = logFlow (rootConstant y z s)
      (entrySlope y z s + (y-r)*sideResponse y z s) := by
  rw [linkEntry,ordinaryHalf,ordinaryHalf,edge_half y z h,edge_half y z h,edge_slope_diff,
    ←mul_assoc,log_join _ _ _ _ _ (edge_regular_centre y z h hs),
    rootConstant,all_type_mass,entrySlope,all_type_shares,sideEdges,sideResponse,
    halfSlope,typeShare]
  congr 1
  ring

lemma joint_entry (h : regularEdge y z) {s t : Trunk.Side} (hs : Alive s) (ht : Alive t) :
    edgeLift y z s t = logFlow (y * (rootConstant y z s * rootConstant y z t))
      (entrySlope y z s + entrySlope y z t + (y-z)*sideResponse y z s*sideResponse y z t) := by
  have k (r : Trunk.Side) : pin y ^ (active r).card * pin z ^ Trunk.leaves r =
      pin (edgeWeight y z (centreType r)) := by
    rw [←map_pow,←map_pow,←map_mul];rfl
  rw [edgeLift,State.binary_core,State.twoJoin,k,k]
  change pin y * (ordinaryHalf y z s y * linkEntry y z t y +
    edgeInput y * (pin (edgeWeight y z (centreType s)) * ordinaryHalf y z s z) *
      linkEntry y z t z) = _
  rw [link_entry y z h ht,link_entry y z h ht,sub_self,zero_mul,add_zero,
    ordinaryHalf,ordinaryHalf,edge_half y z h,edge_half y z h,edge_slope_diff]
  rw [log_flow_mul,←mul_assoc (edgeInput y),mul_assoc (edgeInput y * _),log_flow_mul]
  rw [show halfSlope y z s y + (y-z)*incidentRoots y z s +
      (entrySlope y z t + (y-z)*sideResponse y z t) =
      (halfSlope y z s y + entrySlope y z t) +
      ((y-z)*incidentRoots y z s+(y-z)*sideResponse y z t) by ring]
  rw [log_join _ _ _ _ _ (edge_regular_centre y z h hs),←log_flow_pin y,log_flow_mul,zero_add]
  have he : rootConstant y z s =
      (1-edgeWeight y z (centreType s))*edgeMass y z (subTypes s) := all_type_mass y z s
  rw [he,mul_assoc (1-edgeWeight y z _)]
  congr 1
  simp only [entrySlope,all_type_shares,halfSlope,sideEdges,sideResponse,typeShare]
  ring

lemma core_log (h : regularEdge y z) {s t : Trunk.Side} (hs : Alive s) (ht : Alive t) :
    edgeLift y z s t = logFlow (y * (rootConstant y z s * rootConstant y z t))
      (-y * shares y z (State.types (n:=2) s + State.types (n:=2) t) + (y-z) * allEdges y z s t) := by
  rw [joint_entry y z h hs ht,share_add,entrySlope,entrySlope,allEdges,sideResponse,sideResponse]
  congr 1
  ring

lemma root_nonzero (h : regularEdge y z) {s : Trunk.Side} (hs : Alive s) : rootConstant y z s ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨k,hk,e⟩ := Multiset.mem_map.mp he
  exact h _ _ (State.types_pos (n:=2) (deep_nonzero hs).1 hk) (sub_eq_zero.mp e).symm

theorem all_edges_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : regularEdge y z) (hy : y ≠ 0) (hd : y ≠ z) :
    allEdges y z s t = allEdges y z u v := by
  have e := edge_lift_eq y z m
  rw [core_log y z h m.left m.right,core_log y z h m.left' m.right',m.types] at e
  have k := log_flow_inj (mul_ne_zero hy (mul_ne_zero (root_nonzero y z h m.left)
    (root_nonzero y z h m.right))) e
  exact mul_left_cancel₀ (sub_ne_zero.mpr hd) (add_left_cancel k)

end D7.Zero
end

-- Original module D7.ZeroEdgeTable
/-!
# Removing centre-to-child edges from the typed derivative

A terminal edge is recorded by the type of its parent and the label
of the terminal. Only the two centre types and the assignment of child
types to distinct centres are needed here. The zero-child rows may
still be unknown. The argument also applies if a centre has no such row.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

abbrev TypedTable := Multiset (Kind × ℕ)

def typedTable (s : Trunk.Side) : TypedTable :=
  (direct s).map (Prod.mk (centreType s)) + Deck.edges (childData s)

def childKinds (s : Trunk.Side) := (childData s).map childType

structure EdgePlacement (s t u v : Trunk.Side) : Prop where
  left : centreType s = centreType u
  right : centreType t = centreType v
  layout : centreType s = centreType t ∨
    (childKinds s = childKinds u ∧ childKinds t = childKinds v)

variable {K : Type} [Field K] (y z : K)

def tableCost (l : TypedTable) :=
  (l.map fun a => typeShare y z a.1 * response (z^a.2)).sum

lemma table_add (l k : TypedTable) :
    tableCost y z (l+k) = tableCost y z l + tableCost y z k := by simp [tableCost]

lemma table_part (t : Kind) (c : Row) :
    tableCost y z (c.map (Prod.mk t)) = typeShare y z t * tipShares z c := by
  rw [tableCost,Multiset.map_map,tipShares,←Multiset.sum_map_mul_left]
  rfl

lemma table_branches (s : Trunk.Side) :
    tableCost y z (Deck.edges (s.map tag)) = (s.map (limbEdge y z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Deck.edges,tableCost]
  | cons b s ih =>
    rw [Multiset.map_cons,←Multiset.singleton_add,Deck.edges_add,table_add,ih,
      Multiset.map_cons,Multiset.sum_cons,show Deck.edges {tag b} =
        (row b).map (Prod.mk (childType (tag b))) by simp [Deck.edges,tag],table_part]
    rfl

lemma inside_table (s : Trunk.Side) :
    insideEdges y z s = tableCost y z (Deck.edges (childData s)) := by
  rw [insideEdges,←split_active s,Multiset.map_add,Multiset.sum_add,childData,table_branches]
  have e : (((active s).filter fun b => row b = 0).map (limbEdge y z)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro w hw
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hw
    simp [limbEdge,tipShares,(Multiset.mem_filter.mp hb).2]
  rw [e,zero_add]

lemma roots_arms (s : Trunk.Side) :
    incidentRoots y z s = tipShares z (direct s) + shares y z (childKinds s) := by
  have e := congrArg (shares y z) (split_types s)
  rw [share_add] at e
  unfold incidentRoots childShare
  simpa only [childKinds,shares,Multiset.map_map,Function.comp_def,
    tipShares,typeShare,edgeWeight,tipType,pow_zero,one_mul] using e

lemma side_table (s : Trunk.Side) :
    sideEdges y z s =
      tableCost y z (typedTable s) + typeShare y z (centreType s) * shares y z (childKinds s) := by
  rw [sideEdges,inside_table,roots_arms,typedTable,table_add,table_part]
  ring

variable {s t u v : Trunk.Side}

lemma placed_arms (m : Trunk.Match s t u v) (e : EdgePlacement s t u v) :
    typeShare y z (centreType s) * shares y z (childKinds s) +
      typeShare y z (centreType t) * shares y z (childKinds t) =
      typeShare y z (centreType u) * shares y z (childKinds u) +
      typeShare y z (centreType v) * shares y z (childKinds v) := by
  rw [←e.left,←e.right]
  rcases e.layout with he|⟨a,b⟩
  · have h := m.child_types (by rw [centres,centres,e.left,e.right])
    rw [allChildren,allChildren,Multiset.map_add,Multiset.map_add] at h
    rw [he,←mul_add,←mul_add,←share_add,←share_add,childKinds,childKinds,childKinds,childKinds,h]
  rw [a,b]

theorem table_cost_eq (m : Trunk.Match s t u v) (e : EdgePlacement s t u v)
    (h : regularEdge y z) (hy : y ≠ 0) (hd : y ≠ z) :
    tableCost y z (typedTable s + typedTable t) = tableCost y z (typedTable u + typedTable v) := by
  have k := all_edges_eq y z m h hy hd
  rw [allEdges,allEdges,side_table,side_table,side_table,side_table,←e.left,←e.right] at k
  have r := placed_arms y z m e
  rw [←e.left,←e.right] at r
  rw [table_add,table_add]
  linear_combination k-r

def ValidTable (T : TypedTable) := ∀ a ∈ T, 0 < a.1.1 ∧ 0 < a.2

lemma valid_table (hs : Alive s) : ValidTable (typedTable s) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with ha|ha
  · obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨centre_positive hs,State.direct_pos _ hi⟩
  obtain ⟨j,hj,h⟩ := Multiset.mem_bind.mp ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hj
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2,row_pos b i hi⟩

lemma valid_joint_table (hs : Alive s) (ht : Alive t) : ValidTable (typedTable s+typedTable t) := by
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (valid_table hs a) (valid_table ht a)

end D7.Zero
end

-- Original module D7.ZeroEdgePole
/-!
# A separating pole for the largest remaining degree

Work over the algebraic closure of the coefficient field. If the
target is (p,h), take t^p = z, a primitive p-th root ξ, and evaluate
at ξ/t^h. The same point works for h = 0. Raising a competing equation
to the p-th power fixes the ratio of exponents; primitivity then forces
equality of degrees. There is no use of analytic continuation.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {F : Type} [Field F] (z : F)

def typePower (k : Kind) : Polynomial F := X^k.1 * C (z^k.2)

def typePole (k : Kind) := typePower z k - 1

lemma type_constant {k : Kind} (hk : 0 < k.1) :
    eval 0 (typePower z k) = 0 := by simp [typePower,zero_pow hk.ne']

lemma type_den_ne {k : Kind} (hk : 0 < k.1) : typePole z k ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  rw [typePole,eval_sub,type_constant z hk,eval_one,eval_zero] at e
  exact neg_ne_zero.mpr one_ne_zero (by simpa only [zero_sub] using e)

lemma edge_weight_form (k : Kind) :
    edgeWeight (varY F) (constY z) k = embedY F (typePower z k) := by
  simp only [edgeWeight,typePower,varY,constY,map_mul,map_pow]

lemma edge_regular_form (h : Function.Injective (fun i : ℕ => z^i)) :
    regularEdge (varY F) (constY z) := by
  intro i j he
  change edgeWeight (varY F) (constY z) (i,j) ≠ 1
  rw [edge_weight_form,←map_one (embedY F)]
  apply (embedY_inj F).ne
  intro f
  by_cases hi : i=0
  · subst i
    have g : z^j = z^0 := by
      have a := congrArg (eval 0) f
      simpa [typePower] using a
    have := h g
    omega
  have a := congrArg (eval 0) f
  rw [type_constant z (by exact Nat.pos_of_ne_zero hi),eval_one] at a
  exact zero_ne_one a

lemma variable_constant_ne : varY F ≠ constY z := by
  apply (embedY_inj F).ne
  intro h
  have e := congrArg natDegree h
  rw [natDegree_X,natDegree_C] at e
  exact one_ne_zero e

lemma independent_powers (F : Type) [Field F] :
    Function.Injective (fun i : ℕ => (varY F)^i) := by
  intro i j h
  simp only [varY,←map_pow] at h
  have e := congrArg natDegree (embedY_inj F h)
  rwa [natDegree_X_pow,natDegree_X_pow] at e

abbrev poleEval (p : AlgebraicClosure F) : Polynomial F →+* AlgebraicClosure F :=
  eval₂RingHom (algebraMap F _) p

lemma pole_power (p : AlgebraicClosure F) (k : Kind) :
    poleEval p (typePower z k) = p^k.1 * algebraMap F _ z ^ k.2 := by
  have h : poleEval p X = p := eval₂_X _ _
  rw [typePower,D7.HomRules.map_mul,D7.HomRules.map_pow,h,
    show poleEval p (C (z^k.2)) = algebraMap F _ (z^k.2) from eval₂_C _ _,D7.HomRules.map_pow]

variable [CharZero F]

lemma separating_pole {k : Kind} (hk : 0 < k.1) (hz : z ≠ 0) :
    ∃ a : AlgebraicClosure F, poleEval a (typePower z k) = 1 ∧
      ∀ j : Kind, 0 < j.1 → j.1 ≤ k.1 →
        (Function.Injective (fun i : ℕ => z^i) ∨ (k.2 = 0 ∧ j.2 = 0)) →
        poleEval a (typePower z j) = 1 → j=k := by
  let : NeZero k.1 := ⟨hk.ne'⟩
  let ι := algebraMap F (AlgebraicClosure F)
  have hι : Function.Injective ι := ι.injective
  have hn : ι z ≠ 0 := by rw [←map_zero ι];exact hι.ne hz
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (ι z) hk
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow hk.ne'] at ht
    exact hn ht.symm
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) k.1
  have coeff (j : Kind) :
      poleEval (ξ/t^k.2) (typePower z j) = 1 ↔
        ξ^j.1 * (ι z)^j.2 = t^(k.2*j.1) := by
    rw [pole_power,div_pow,div_mul_eq_mul_div,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ ht0)),
      ←pow_mul]
  refine ⟨ξ/t^k.2,?_,?_⟩
  · rw [coeff,hξ.pow_eq_one,one_mul,mul_comm k.2,pow_mul,ht]
  intro j hj hle sep he
  rw [coeff] at he
  have same : k.1*j.2=k.2*j.1 := by
    rcases sep with inj|⟨a,b⟩
    · have d := congrArg (fun x => x^k.1) he
      simp only [mul_pow,←pow_mul] at d
      rw [mul_comm j.1,pow_mul,hξ.pow_eq_one,one_pow,one_mul,
        mul_comm j.2,mul_comm (k.2*j.1),pow_mul t,ht,←map_pow,←map_pow] at d
      exact inj (hι d)
    rw [a,b,mul_zero,zero_mul]
  rw [←same,pow_mul,ht] at he
  have h1 := mul_right_cancel₀ (pow_ne_zero _ hn) (he.trans (one_mul _).symm)
  have eq : j.1=k.1 := hle.eq_or_lt.resolve_right (fun h => hξ.pow_ne_one_of_pos_of_lt hj.ne' h h1)
  rw [eq,mul_comm k.2] at same
  exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left hk same)

end D7.Zero
end

-- Original module D7.ZeroEdgeUnique
/-!
# Independence of the endpoint shares

The identity is multiplied by the product of the distinct denominators,
one per type. At the separating pole of a maximal nonzero coefficient
all other terms vanish. The same argument with all second coordinates
zero will recover the terminal labels from their shares.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {F : Type} [Field F] (z : F) (S : Finset Kind) (c : Kind → F)

def typedBase := ∏ k ∈ S, typePole z k

def typedTerm (k : Kind) :=
  typePower z k * C (c k) * typedBase z (S.erase k)

variable {S}

lemma typed_clear {k : Kind} (hk : k ∈ S) (hp : 0 < k.1) :
    typeShare (varY F) (constY z) k * constY (c k) * embedY F (typedBase z S) =
      embedY F (typedTerm z S c k) := by
  have he : typedBase z (S.erase k) * typePole z k = typedBase z S :=
    Finset.prod_erase_mul _ _ hk
  rw [typeShare,response,edge_weight_form,←D7.HomRules.map_one (embedY F),←D7.HomRules.map_sub,
    ←typePole,←he,D7.HomRules.map_mul,typedTerm,D7.HomRules.map_mul,D7.HomRules.map_mul,constY]
  have hn := embedY_ne (type_den_ne z hp)
  field_simp

lemma typed_zero (hp : ∀ k ∈ S, 0 < k.1)
    (he : ∑ k ∈ S, typeShare (varY F) (constY z) k * constY (c k) = 0) :
    ∑ k ∈ S, typedTerm z S c k = 0 := by
  apply embedY_inj F
  rw [map_sum,map_zero]
  have h := congrArg (· * embedY F (typedBase z S)) he
  rw [Finset.sum_mul,zero_mul] at h
  exact (Finset.sum_congr rfl (fun i hi => (typed_clear z c hi (hp i hi)).symm)).trans h

lemma term_else {k j : Kind} (hk : k ∈ S) (hne : j ≠ k)
    {a : AlgebraicClosure F} (ha : poleEval a (typePower z k) = 1) :
    poleEval a (typedTerm z S c j) = 0 := by
  have ht : k ∈ S.erase j := Finset.mem_erase.mpr ⟨Ne.symm hne,hk⟩
  rw [typedTerm,D7.HomRules.map_mul,typedBase,map_prod,Finset.prod_eq_zero ht,mul_zero]
  rw [typePole,D7.HomRules.map_sub,ha,D7.HomRules.map_one,sub_self]

lemma term_chosen {k : Kind} {a : AlgebraicClosure F}
    (ha : poleEval a (typePower z k) = 1) (hc : c k ≠ 0)
    (he : ∀ j ∈ S, poleEval a (typePower z j) = 1 → j=k) :
    poleEval a (typedTerm z S c k) ≠ 0 := by
  rw [typedTerm,D7.HomRules.map_mul,D7.HomRules.map_mul,ha,one_mul,
    show poleEval a (C (c k)) = algebraMap F _ (c k) from eval₂_C _ _,typedBase,map_prod]
  refine mul_ne_zero ((D7.HomRules.map_ne_zero _).mpr hc) (Finset.prod_ne_zero_iff.mpr ?_)
  intro j hj
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
  rw [typePole,D7.HomRules.map_sub,D7.HomRules.map_one,sub_ne_zero]
  exact fun ee => hne (he j hm ee)

theorem type_shares_independent [CharZero F] (hz : z ≠ 0) (hp : ∀ k ∈ S, 0 < k.1)
    (hsep : Function.Injective (fun i : ℕ => z^i) ∨ ∀ k ∈ S, k.2 = 0)
    (he : ∑ k ∈ S, typeShare (varY F) (constY z) k * constY (c k) = 0) :
    ∀ k ∈ S, c k = 0 := by
  classical
  intro i hi
  by_contra h
  let T := S.filter fun k => c k ≠ 0
  have tt (k : Kind) (h : k ∈ T) := Finset.mem_filter.mp h
  have eq : ∑ k ∈ T, typeShare (varY F) (constY z) k * constY (c k) = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) he
    intro k hk hne
    have e : c k=0 := by_contra fun a => hne (Finset.mem_filter.mpr ⟨hk,a⟩)
    simp [e,constY]
  have hn : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨k,hk,large⟩ := Finset.exists_max_image T Prod.fst hn
  have pos : ∀ j ∈ T, 0 < j.1 := fun j hj => hp j (tt j hj).1
  obtain ⟨a,ha,unique⟩ := separating_pole z (pos k hk) hz
  have he' : ∀ j ∈ T, poleEval a (typePower z j) = 1 → j=k := by
    intro j hj
    exact unique j (pos j hj) (large j hj)
      (hsep.imp_right (fun v => ⟨v k (tt k hk).1,v j (tt j hj).1⟩))
  have q := congrArg (poleEval a) (typed_zero z c pos eq)
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem k hk] at q
  · exact term_chosen z c ha (tt k hk).2 he' q
  exact fun j _ he => term_else z c hk he ha

end D7.Zero
end

-- Original module D7.ZeroEdgeLabels
/-!
# Separating all labels within each parent type

First use the share independence theorem over the rationals, with
all second coordinates zero, for a multiset of terminal labels.
Then group terminal edges by the entire pair (degree, label), and
apply the theorem over the field of rational functions in z.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def tipIndex (i : ℕ) : Kind := (i,0)

def tipRow (S : TypedTable) (t : Kind) :=
  (S.filter fun a => a.1 = t).map Prod.snd

variable {F : Type} [Field F]

lemma const_sum (a b : F) : constY (a+b) = constY a + constY b := by
  simp [constY]

lemma const_diff (a b : F) : constY (a-b) = constY a - constY b := by
  simp [constY]

lemma terminal_response (i : ℕ) : typeShare (varY ℚ) (constY 1) (tipIndex i) =
    response ((varY ℚ)^i) := by simp [typeShare,edgeWeight,tipIndex]

lemma terminal_group (a : Row) (S : Finset Kind) (ha : ∀ i ∈ a, tipIndex i ∈ S) :
    tipShares (varY ℚ) a =
      ∑ k ∈ S, typeShare (varY ℚ) (constY 1) k *
        constY ((((a.map tipIndex).count k : ℕ) : ℚ)) := by
  induction a using Multiset.induction_on with
  | empty => simp [tipShares,constY]
  | cons i a ih =>
    have he := ha i (Multiset.mem_cons_self ..)
    have hc (k : Kind) :
        constY ((((i ::ₘ a).map tipIndex).count k : ℕ) : ℚ) =
          (if k=tipIndex i then 1 else 0) + constY (((a.map tipIndex).count k : ℕ) : ℚ) := by
      by_cases h : k=tipIndex i <;> simp [h,constY,add_comm]
    rw [tipShares,Multiset.map_cons,Multiset.sum_cons,←tipShares,
      ih (fun j hj => ha j (Multiset.mem_cons_of_mem hj))]
    simp only [hc,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
      he,ite_true,terminal_response]

lemma tipShares_inj {a b : Row} (ha : ∀ i ∈ a, 0 < i) (hb : ∀ i ∈ b, 0 < i)
    (he : tipShares (varY ℚ) a = tipShares (varY ℚ) b) : a = b := by
  let S := ((a+b).map tipIndex).toFinset
  have mem (k : Kind) : k ∈ S ↔ ∃ i ∈ a+b, tipIndex i=k :=
    Multiset.mem_toFinset.trans Multiset.mem_map
  have h (k : Kind) (hk : k ∈ S) : 0 < k.1 ∧ k.2=0 := by
    obtain ⟨i,hi,rfl⟩ := (mem _).mp hk
    exact ⟨(Multiset.mem_add.mp hi).elim (ha i) (hb i),rfl⟩
  rw [terminal_group a S (fun i hi => (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inl hi),rfl⟩),
    terminal_group b S (fun i hi => (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inr hi),rfl⟩)] at he
  let c := fun k : Kind => (((a.map tipIndex).count k : ℕ) : ℚ) - ((b.map tipIndex).count k : ℕ)
  have e : ∀ k ∈ S, c k = 0 := by
    apply type_shares_independent 1 c one_ne_zero (fun k hk => (h k hk).1)
      (.inr fun k hk => (h k hk).2)
    simp only [c,const_diff,mul_sub,Finset.sum_sub_distrib,he,sub_self]
  apply Multiset.map_injective (show Function.Injective tipIndex from fun _ _ k => congrArg Prod.fst k)
  apply Multiset.ext.mpr
  intro k
  by_cases hk : k ∈ S
  · exact Nat.cast_injective (sub_eq_zero.mp (e k hk))
  have hn : k ∉ a.map tipIndex + b.map tipIndex := by simpa [S] using hk
  rw [Multiset.mem_add,not_or] at hn
  rw [Multiset.count_eq_zero.mpr hn.1,Multiset.count_eq_zero.mpr hn.2]

lemma tip_row_cons (a : Kind × ℕ) (l : TypedTable) (k : Kind) :
    tipRow (a ::ₘ l) k = if k=a.1 then a.2 ::ₘ tipRow l k else tipRow l k := by
  by_cases h : k=a.1
  · simp [h,tipRow]
  simp [h,Ne.symm h,tipRow]

lemma terminal_const (z : F) (i : ℕ) : response (constY z ^ i) = constY (response (z^i)) := by
  let ι := (embedY F).comp C
  change response (ι z ^ i) = ι (response (z^i))
  rw [response,response,map_div₀,map_sub,map_one,map_pow]

lemma typed_group (z : F) (l : TypedTable) (S : Finset Kind) (hl : ∀ a ∈ l, a.1 ∈ S) :
    tableCost (varY F) (constY z) l =
      ∑ k ∈ S, typeShare (varY F) (constY z) k * constY (tipShares z (tipRow l k)) := by
  induction l using Multiset.induction_on with
  | empty => simp [tableCost,constY,tipShares,tipRow]
  | cons a l ih =>
    have he := hl a (Multiset.mem_cons_self ..)
    have hc (k : Kind) : constY (tipShares z (tipRow (a ::ₘ l) k)) =
        (if k=a.1 then response (constY z ^ a.2) else 0) + constY (tipShares z (tipRow l k)) := by
      by_cases h : k=a.1 <;> simp [tip_row_cons,h,tipShares,const_sum,terminal_const]
    rw [tableCost,Multiset.map_cons,Multiset.sum_cons,←tableCost,
      ih (fun j hj => hl j (Multiset.mem_cons_of_mem hj))]
    simp only [hc,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',he,ite_true]

lemma tip_row_positive {l : TypedTable} (h : ValidTable l) (k : Kind) :
    ∀ i ∈ tipRow l k, 0 < i := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hi
  exact (h a (Multiset.mem_filter.mp ha).1).2

end D7.Zero
end

-- Original module D7.ZeroEdgeRecover
/-!
# Recovery of all terminal edges

The first derivative at g = 0 gives the entire edge table after the
centre-to-child edges are accounted for. For zero centres its part
with positive parent labels is exactly the aggregate required by the
positive-branch argument. Direct terminals contribute no such edge.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

theorem table_cost_injective {a b : TypedTable} (ha : ValidTable a) (hb : ValidTable b)
    (he : tableCost formalY labelZ a = tableCost formalY labelZ b) : a=b := by
  let _ := label_char_zero
  let S := ((a+b).map Prod.fst).toFinset
  have mem (k : Kind) : k ∈ S ↔ ∃ i ∈ a+b, i.1=k :=
    Multiset.mem_toFinset.trans Multiset.mem_map
  have hp (k : Kind) (hk : k ∈ S) : 0 < k.1 := by
    obtain ⟨i,hi,rfl⟩ := (mem _).mp hk
    exact ((Multiset.mem_add.mp hi).elim (ha i) (hb i)).1
  have ma (i : Kind × ℕ) (hi : i ∈ a) : i.1 ∈ S :=
    (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inl hi),rfl⟩
  have mb (i : Kind × ℕ) (hi : i ∈ b) : i.1 ∈ S :=
    (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inr hi),rfl⟩
  change tableCost (varY LabelField) (constY formalZ) a =
    tableCost (varY LabelField) (constY formalZ) b at he
  rw [typed_group formalZ a S ma,typed_group formalZ b S mb] at he
  let c := fun k : Kind => tipShares formalZ (tipRow a k) - tipShares formalZ (tipRow b k)
  have e : ∀ k ∈ S, c k = 0 := by
    apply type_shares_independent formalZ c (varY_ne _) hp (.inl (independent_powers _))
    simp only [c,const_diff,mul_sub,Finset.sum_sub_distrib,he,sub_self]
  apply Multiset.ext.mpr
  rintro ⟨k,i⟩
  by_cases hk : k ∈ S
  · have ht := tipShares_inj (tip_row_positive ha k) (tip_row_positive hb k)
      (sub_eq_zero.mp (e k hk))
    rw [←Deck.count_fibre,←Deck.count_fibre]
    exact congrArg (Multiset.count i) ht
  rw [Multiset.count_eq_zero.mpr (fun h => hk (ma (k,i) h)),
    Multiset.count_eq_zero.mpr (fun h => hk (mb (k,i) h))]

variable {s t u v : Trunk.Side}

theorem typed_edges (m : Trunk.Match s t u v) (e : EdgePlacement s t u v) :
    typedTable s + typedTable t = typedTable u + typedTable v :=
  table_cost_injective (valid_joint_table m.left m.right) (valid_joint_table m.left' m.right')
    (table_cost_eq formalY labelZ m e (edge_regular_form formalZ (independent_powers _))
      (varY_ne _) (variable_constant_ne _))

def keepPositive (A : TypedTable) := A.filter fun a => a.1.2 ≠ 0

lemma keep_add (A B : TypedTable) :
    keepPositive (A+B) = keepPositive A + keepPositive B := Multiset.filter_add ..

lemma keep_branches (s : Trunk.Side) :
    keepPositive (Deck.edges (childData s)) = Deck.edges (Deck.bright s) := by
  induction s using Multiset.induction_on with
  | empty => simp [keepPositive,childData,children,Deck.edges,Deck.bright]
  | cons b s ih =>
    by_cases hr : row b=0 <;> by_cases hl : label b=0 <;>
      simp [keepPositive,childData,children,Deck.edges,Deck.bright,hr,hl,
        Multiset.filter_map,childType,tag] at ih ⊢ <;> exact ih

lemma keep_side (hs : leaves s = 0) :
    keepPositive (typedTable s) = Deck.edges (Deck.bright s) := by
  rw [typedTable,keep_add,keep_branches]
  have e : keepPositive ((direct s).map (Prod.mk (centreType s))) = 0 := by
    simp [keepPositive,Multiset.filter_map,centreType,hs]
  rw [e,zero_add]

theorem positive_edges (m : Trunk.Match s t u v) (e : EdgePlacement s t u v)
    (a : BarePair s t) (b : BarePair u v) :
    Deck.edges (Deck.bright s + Deck.bright t) = Deck.edges (Deck.bright u + Deck.bright v) := by
  have k := congrArg keepPositive (typed_edges m e)
  rw [keep_add,keep_add,keep_side a.1,keep_side a.2,keep_side b.1,keep_side b.2] at k
  rw [Deck.edges_add,Deck.edges_add,k]

end D7.Zero
end

-- Original module D7.ZeroEdgeInputs
/-!
# Positive-branch input for two zero centres

Neighbour types separate direct terminals from actual positive children.
Together with the oriented sizes of the zero children this is exactly
the placement information used by the edge derivative. No row assignment
to an individual positive root is needed.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma child_kinds_split (s : Trunk.Side) :
    childKinds s = (widths s).map (fun p => (p,0)) + (positive s).map childType := by
  rw [childKinds,←split_children,Multiset.map_add,widths,Multiset.map_map,Multiset.map_map]
  rfl

lemma actual_neighbours (s : Trunk.Side) :
    (neighbours s).filter (fun k => k.1 ≠ 0) = (positive s).map childType := by
  rw [neighbours_parts,Multiset.filter_add]
  have e : ((direct s).map tipType).filter (fun k => k.1 ≠ 0) = 0 := by
    simp [Multiset.filter_map,tipType]
  rw [e,zero_add]
  apply Multiset.filter_eq_self.mpr
  intro k hk
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hk
  exact (State.positive_size hj).ne'

lemma child_kinds_eq (h : widths s=widths u) (e : neighbours s=neighbours u) :
    childKinds s = childKinds u := by
  rw [child_kinds_split,child_kinds_split,h,←actual_neighbours,←actual_neighbours,e]

lemma Aligned.centres (h : Aligned s t u v) :
    centreType s = centreType u ∧ centreType t = centreType v :=
  ⟨Prod.ext h.headA (h.left.1.trans h.right.1.symm),
    Prod.ext h.headB (h.left.2.trans h.right.2.symm)⟩

lemma Aligned.placement (h : Aligned s t u v)
    (a : neighbours s=neighbours u) (b : neighbours t=neighbours v) :
    EdgePlacement s t u v :=
  ⟨h.centres.1,h.centres.2,.inr ⟨child_kinds_eq h.sizesA a,child_kinds_eq h.sizesB b⟩⟩

def BrightGood (s t u v : Trunk.Side) :=
  Deck.Good (Deck.bright s + Deck.bright t) (Deck.bright u + Deck.bright v)

lemma bright_good_swap (h : BrightGood s t v u) : BrightGood s t u v := by
  rw [BrightGood,add_comm (Deck.bright u)]
  exact h

lemma good_from_neighbours (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (a : neighbours s=neighbours u) (b : neighbours t=neighbours v) :
    BrightGood s t u v := by
  refine ⟨?_,positive_edges m (e.placement a b) e.left e.right⟩
  simp only [Multiset.map_add,Deck.bright_types,a,b]

lemma Oriented.good (h : Oriented s t u v) (m : Trunk.Match s t u v) :
    BrightGood s t u v :=
  good_from_neighbours m h.toAligned h.first.1 h.second.1

theorem mixed_good (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t) :
    BrightGood s t u v := by
  rcases mixed_orientation m n h with e|e
  · exact e.good m
  exact bright_good_swap (e.good (exchange_right m))

lemma real_children (s : Trunk.Side) :
    (Deck.bright s).filter (fun a => a.2 ≠ 0) = positive s := by
  rw [Deck.bright,Multiset.filter_map,Multiset.filter_filter,positive,children,
    Multiset.filter_filter]
  apply congrArg (Multiset.map tag)
  apply Multiset.filter_congr
  intro b _
  exact and_comm

lemma mixed_pool (hz : zeroRows s + zeroRows t = zeroRows u + zeroRows v)
    (he : Deck.bright s + Deck.bright t = Deck.bright u + Deck.bright v) :
    allChildren s t = allChildren u v := by
  apply Trunk.combine hz
  have a := congrArg (Multiset.filter fun p : Tag => p.2 ≠ 0) he
  simpa only [Multiset.filter_add,real_children] using a

theorem mixed_sparse (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (few : Deck.Sparse (Deck.bright s + Deck.bright t)) :
    allChildren s t = allChildren u v :=
  mixed_pool (mixed_totals m n h).1 (Deck.sparse_equal (mixed_good m n h) few)

end D7.Zero
end

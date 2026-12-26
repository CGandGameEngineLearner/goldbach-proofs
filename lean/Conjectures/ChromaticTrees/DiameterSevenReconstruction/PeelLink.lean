import Conjectures.ChromaticTrees.DiameterSevenReconstruction.Matching

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.PeelHalves
/-!
# Detecting the two half sizes

For a largest half, increasing the variable indexed by its order raises
the edge expression by the all-ones value of the opposite deletion.
In a tie the two increases add. In particular neither can cancel.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure Half where
  order : ℕ
  tree : PolyU
  deleted : PolyU

def centreHalf (s : Trunk.Side) : Half :=
  ⟨rootOrder s, withRoot s, withoutRoot s⟩

def pairHalf (s t : Trunk.Side) : Half :=
  ⟨rootOrder s + rootOrder t, withPair s t, withoutRoot s * withRoot t⟩

def tipHalf (p : ℕ) : Half := ⟨1+p, U (childStar p), x₁^p⟩

def firstHalf : Placement → Half
  | .central s _ => centreHalf s
  | .lateral s t _ => pairHalf s t

def secondHalf : Placement → Half
  | .central _ t => centreHalf t
  | .lateral _ _ p => tipHalf p

def upperIndex (e : Placement) := max (firstHalf e).order (secondHalf e).order

structure Readable (a : Half) : Prop where
  big : 1 < a.order
  tree : ∀ k, a.order ≤ k → raised k a.tree = unitU a.tree + if a.order = k then 1 else 0
  deleted : ∀ k, a.order ≤ k → raised k a.deleted = unitU a.deleted
  pos : 0 < unitU a.deleted

lemma centre_readable {s : Trunk.Side} (h : 1 < rootOrder s) : Readable (centreHalf s) where
  big := h
  tree _ hn := raised_table (tree_root s) hn
  deleted _ hn := raised_without s hn
  pos := by
    change 0 < unitU (withoutRoot s)
    rw [unit_without]
    positivity

lemma pair_readable (s t : Trunk.Side) : Readable (pairHalf s t) where
  big := by
    change 1 < rootOrder s + rootOrder t
    have := (tree_root s).pos
    have := (tree_root t).pos
    omega
  tree _ hn := raised_table (tree_graft (tree_root s) (tree_root t)) hn
  deleted k hn := by
    change rootOrder s + rootOrder t ≤ k at hn
    have hs := (tree_root s).pos
    have h₁ : rootOrder s ≤ k := by omega
    have h₂ : rootOrder t < k := by omega
    change raised k (withoutRoot s * U (rootTable t)) = unitU (withoutRoot s * U (rootTable t))
    rw [map_mul,map_mul,raised_without s h₁,raised_table (tree_root t) h₂.le,
      ite_eq_right h₂.ne,add_zero]
  pos := by
    change 0 < unitU (withoutRoot s * U (rootTable t))
    rw [map_mul,unit_without,unit_size (tree_root t)]
    positivity

lemma tip_readable {p : ℕ} (hp : 0 < p) : Readable (tipHalf p) where
  big := by change 1 < 1+p; omega
  tree _ hn := raised_table (tree_child p) hn
  deleted k hn := by
    change 1+p ≤ k at hn
    change raised k (x₁^p) = unitU (x₁^p)
    rw [map_pow,map_pow,raised_x₁ (by omega : 1 < k),unit_x₁]
  pos := by simp [tipHalf]

def shiftU (k : ℕ) (p : PolyU) := raised k p - unitU p

lemma shift_cut {a b : Half} (ha : Readable a) (hb : Readable b)
    {k : ℕ} (ka : a.order ≤ k) (kb : b.order ≤ k) :
    shiftU k (edgeCut a.tree a.deleted b.tree b.deleted) =
      (if a.order=k then unitU b.deleted else 0) +
      (if b.order=k then unitU a.deleted else 0) := by
  simp only [shiftU,edgeCut,map_sub,map_add,map_mul,ha.tree k ka,hb.tree k kb,
    ha.deleted k ka,hb.deleted k kb,raised_x₁ (ha.big.trans_le ka),unit_x₁]
  split_ifs <;> ring

lemma cut_by_halves (e : Placement) :
    coreCut e = edgeCut (firstHalf e).tree (firstHalf e).deleted
      (secondHalf e).tree (secondHalf e).deleted := by
  cases e <;> rfl

lemma shift_upper {e : Placement} (ha : Readable (firstHalf e)) (hb : Readable (secondHalf e)) :
    0 < shiftU (upperIndex e) (coreCut e) := by
  rw [cut_by_halves,upperIndex,shift_cut ha hb (le_max_left _ _) (le_max_right _ _)]
  have p := ha.pos
  have q := hb.pos
  split_ifs <;> omega

lemma shift_above {e : Placement} (ha : Readable (firstHalf e)) (hb : Readable (secondHalf e))
    {k : ℕ} (hk : upperIndex e < k) : shiftU k (coreCut e) = 0 := by
  obtain ⟨ka,kb⟩ := max_lt_iff.mp hk
  rw [cut_by_halves,shift_cut ha hb ka.le kb.le,ite_eq_right ka.ne,ite_eq_right kb.ne,zero_add]

theorem upper_eq {e f : Placement} (ha : Readable (firstHalf e)) (hb : Readable (secondHalf e))
    (hc : Readable (firstHalf f)) (hd : Readable (secondHalf f))
    (eq : coreCut e = coreCut f) : upperIndex e = upperIndex f := by
  rcases lt_trichotomy (upperIndex e) (upperIndex f) with h|h|h
  · have p := shift_upper hc hd
    rw [← eq,shift_above ha hb h] at p
    exact (lt_irrefl _ p).elim
  · exact h
  have p := shift_upper ha hb
  rw [eq,shift_above hc hd h] at p
  exact (lt_irrefl _ p).elim

end D7.Zero
end

-- Original module D7.PeelOrders
/-!
# Half orders and their relation to the observed zero weights

Each surviving positive branch contributes its vertex and its terminals.
The total order of the two halves removes the terminals of the zero
isolates and adds back the two endpoints of the unique edge.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma posStars_cons (b : Limb) (s : Trunk.Side) :
    posStars (b ::ₘ s) = if label b = 0 then posStars s
      else Trunk.star (row b).card ::ₘ posStars s := by
  by_cases h : label b = 0 <;> simp [posStars,h]

lemma active_count (s : Trunk.Side) :
    degree s = (posStars s).card + (widths s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [degree,active,posStars,widths,zeroRows,children]
  | cons b s ih =>
    rw [posStars_cons,widths_cons]
    by_cases hb : b = 0
    · subst b
      simpa [degree,active,label] using ih
    have q : degree (b ::ₘ s) = degree s + 1 := by simp [degree,active,hb]
    by_cases hl : label b = 0 <;> simp [hb,hl,q] <;> omega

lemma cost_by_order (s : Trunk.Side) :
    belowCost s + 1 = rootOrder s + (widths s).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [belowCost,rootOrder,posStars,widths,zeroRows,children]
  | cons b s ih =>
    have e : belowCost (b ::ₘ s) = childCost b + belowCost s := by simp [belowCost]
    rw [e,childCost,rootOrder,posStars_cons,widths_cons]
    rw [rootOrder] at ih
    by_cases hb : b = 0
    · subst b
      simpa [label,row] using ih
    by_cases hl : label b = 0 <;>
      simp [hb,hl,starOrder,Trunk.star] <;> omega

lemma terminal_present {s : Trunk.Side} (hs : Alive s) (hm : widths s = 0) :
    0 < terminalCount s := by
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero hs
  have ne : label b ≠ 0 := by
    intro eq
    have k : (row b).card ∈ widths s := Multiset.mem_map.mpr
      ⟨row b, Multiset.mem_map.mpr ⟨b,Multiset.mem_filter.mpr ⟨hb,eq⟩,rfl⟩,rfl⟩
    rw [hm] at k
    exact Multiset.notMem_zero _ k
  have hpos := Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2
  have mem : Trunk.star (row b).card ∈ posStars s := Multiset.mem_map.mpr
    ⟨b,Multiset.mem_filter.mpr ⟨(Multiset.mem_filter.mp hb).1,ne⟩,rfl⟩
  have hi : (row b).card ∈ (posStars s).map Multiset.card := Multiset.mem_map.mpr
    ⟨_,mem,by simp [Trunk.star]⟩
  exact hpos.trans_le (Multiset.le_sum_of_mem hi)

lemma central_long {s : Trunk.Side} (hs : Alive s) (hm : widths s = 0) :
    degree s + 1 < rootOrder s := by
  have h := terminal_present hs hm
  rw [active_count,hm,Multiset.card_zero,root_order]
  omega

lemma many_deletions {s : Trunk.Side} (hs : Alive s) (hm : widths s = 0) :
    1 < unitU (withoutRoot s) := by
  rw [unit_without]
  exact one_lt_pow₀ (by norm_num) (terminal_present hs hm).ne'

def surplus (s t : Trunk.Side) :=
  terminalCount s + (posStars t).card + terminalCount t

lemma lateral_order {s t : Trunk.Side} {p : ℕ} (hm : widths s = {p}) :
    rootOrder s + rootOrder t = degree s + 1 + surplus s t := by
  rw [root_order,root_order,active_count,hm,Multiset.card_singleton,surplus]
  omega

lemma half_total {s t : Trunk.Side} {e : Placement} (h : OneZeroEdge s t e) :
    (firstHalf e).order + (secondHalf e).order + (isolates e).sum = positiveCount s t + 2 := by
  have a := cost_by_order s
  have b := cost_by_order t
  cases h with
  | central hs ht hm hn =>
    simp [positiveCount,sideCost,hs,ht,firstHalf,secondHalf,centreHalf,isolates]
    rw [hm,Multiset.sum_zero] at a
    rw [hn,Multiset.sum_zero] at b
    omega
  | left hs hm ht =>
    simp [positiveCount,sideCost,hs,ht,firstHalf,secondHalf,pairHalf,tipHalf,isolates]
    rw [hm,Multiset.sum_singleton] at a
    omega
  | right hs hm ht =>
    simp [positiveCount,sideCost,hs,ht,firstHalf,secondHalf,pairHalf,tipHalf,isolates]
    rw [hm,Multiset.sum_singleton] at b
    omega

lemma halves_readable {s t : Trunk.Side} {e : Placement} (hs : Alive s) (ht : Alive t)
    (h : OneZeroEdge s t e) : Readable (firstHalf e) ∧ Readable (secondHalf e) := by
  have hp {v : Trunk.Side} {p : ℕ} (hw : widths v = {p}) : 0 < p :=
    widths_positive v p (by simp [hw])
  cases h with
  | central _ _ hm hn =>
    have l := central_long hs hm
    have r := central_long ht hn
    exact ⟨centre_readable (by omega), centre_readable (by omega)⟩
  | left _ hm _ => exact ⟨pair_readable _ _,tip_readable (hp hm)⟩
  | right _ hm _ => exact ⟨pair_readable _ _,tip_readable (hp hm)⟩

theorem half_orders {s t u v : Trunk.Side} {e f : Placement} (m : Trunk.Match s t u v)
    (h : OneZeroEdge s t e) (h' : OneZeroEdge u v f) (hr : (isolates e).sum = (isolates f).sum) :
    ((firstHalf e).order = (firstHalf f).order ∧ (secondHalf e).order = (secondHalf f).order) ∨
    ((firstHalf e).order = (secondHalf f).order ∧ (secondHalf e).order = (firstHalf f).order) := by
  obtain ⟨a,b⟩ := halves_readable m.left m.right h
  obtain ⟨c,d⟩ := halves_readable m.left' m.right' h'
  have hi := upper_eq a b c d (edge_recover m h h' hr)
  unfold upperIndex at hi
  have e₁ := half_total h
  have e₂ := half_total h'
  have ee := positive_count_eq m
  omega

end D7.Zero
end

-- Original module D7.PeelOrient
/-!
# Deciding which zero edge occurs

For two zero centres both deleted forests contain an edge. Their
all-ones values exceed one. For a lateral edge the deletion at the
child consists of isolated terminals only, so its value is one.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma central_response {s t : Trunk.Side} (hs : Alive s) (ht : Alive t)
    (hm : widths s = 0) (hn : widths t = 0) :
    1 < shiftU (upperIndex (.central s t)) (coreCut (.central s t)) := by
  have a := central_long hs hm
  have b := central_long ht hn
  have ra := centre_readable (s:=s) (by omega)
  have rb := centre_readable (s:=t) (by omega)
  have da : 1 < unitU (centreHalf s).deleted := many_deletions hs hm
  have db : 1 < unitU (centreHalf t).deleted := many_deletions ht hn
  change 1 < shiftU (max (centreHalf s).order (centreHalf t).order)
    (edgeCut (centreHalf s).tree (centreHalf s).deleted (centreHalf t).tree (centreHalf t).deleted)
  rw [shift_cut ra rb (le_max_left _ _) (le_max_right _ _)]
  split_ifs <;> omega

lemma lateral_response (s t : Trunk.Side) {p : ℕ} (hp : 0 < p)
    (h : 1+p < upperIndex (.lateral s t p)) :
    shiftU (upperIndex (.lateral s t p)) (coreCut (.lateral s t p)) = 1 := by
  change (tipHalf p).order < max (pairHalf s t).order (tipHalf p).order at h
  have hl : (tipHalf p).order < (pairHalf s t).order := by omega
  change shiftU (max (pairHalf s t).order (tipHalf p).order)
    (edgeCut (pairHalf s t).tree (pairHalf s t).deleted (tipHalf p).tree (tipHalf p).deleted) = 1
  rw [max_eq_left hl.le, shift_cut (pair_readable s t) (tip_readable hp) le_rfl hl.le,
    ite_eq_left rfl,ite_eq_right hl.ne, add_zero]
  simp [tipHalf]

lemma cross_impossible {s t u v : Trunk.Side} {p : ℕ} (hs : Alive s) (ht : Alive t)
    (hm : widths s = 0) (hn : widths t = 0) (hp : 0 < p)
    (ends : endpoints (.central s t) = endpoints (.lateral u v p))
    (eq : coreCut (.central s t) = coreCut (.lateral u v p)) : False := by
  have a := central_long hs hm
  have b := central_long ht hn
  have hi := upper_eq (e:=.central s t) (f:=.lateral u v p)
    (centre_readable (by omega)) (centre_readable (by omega))
    (pair_readable _ _) (tip_readable hp) eq
  have mem : p ∈ endpoints (.central s t) := by rw [ends]; simp [endpoints]
  simp [endpoints] at mem
  have hl : 1+p < upperIndex (.lateral u v p) := by
    rw [← hi]
    change 1+p < max (rootOrder s) (rootOrder t)
    omega
  have h := central_response hs ht hm hn
  rw [hi,eq,lateral_response u v hp hl] at h
  exact (lt_irrefl _ h)

lemma positive_empty_iff (s : Trunk.Side) : terminalCount s = 0 ↔ positive s = 0 := by
  constructor
  · intro h
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hb,ne⟩ := Multiset.mem_filter.mp hb
    obtain ⟨hs,hk⟩ := Multiset.mem_filter.mp hb
    have hp : Trunk.star (row b).card ∈ posStars s := Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨hs,ne⟩,rfl⟩
    have hi : (row b).card ∈ (posStars s).map Multiset.card := Multiset.mem_map.mpr
      ⟨_,hp,by simp [Trunk.star]⟩
    exact hk (Multiset.card_eq_zero.mp (Multiset.sum_eq_zero_iff.mp h _ hi))
  intro h
  apply Multiset.sum_eq_zero_iff.mpr
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨hb,hl⟩ := Multiset.mem_filter.mp hb
  have h0 : row b = 0 := by
    by_contra ne
    have k : tag b ∈ positive s := Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hb,ne⟩,hl⟩,rfl⟩
    rw [h] at k
    exact Multiset.notMem_zero _ k
  simp [Trunk.star,h0]

lemma no_posStars {s : Trunk.Side} (h : (posStars s).card = 0) :
    positive s = 0 ∧ direct s = 0 := by
  have none : ∀ b ∈ s, label b = 0 := by
    intro b hb
    by_contra ne
    have k : Trunk.star (row b).card ∈ posStars s := Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨hb,ne⟩,rfl⟩
    rw [Multiset.card_eq_zero.mp h] at k
    exact Multiset.notMem_zero _ k
  constructor
  · rw [← positive_empty_iff]
    simp [terminalCount,Multiset.card_eq_zero.mp h]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hb,hr⟩ := Multiset.mem_filter.mp hb
  obtain ⟨hb,hne⟩ := Multiset.mem_filter.mp hb
  apply hne
  rw [simple_eq hr,none b hb,Multiset.replicate_zero]

/-- The exceptional configuration has zero isolates present, no
positive child and no terminal directly adjacent to the positive centre. -/
def exceptional : Placement → Prop
  | .central _ _ => False
  | .lateral s t _ => widths t ≠ 0 ∧ positive s = 0 ∧ positive t = 0 ∧ direct t = 0

lemma surplus_zero {s t : Trunk.Side} (p : ℕ) (ht : Alive t) (hs : surplus s t = 0) :
    exceptional (.lateral s t p) := by
  unfold surplus at hs
  obtain ⟨h,d⟩ := no_posStars (s:=t) (by omega)
  refine ⟨?_,(positive_empty_iff s).mp (by omega),h,d⟩
  intro he
  have := terminal_present ht he
  omega

def central : Placement → Prop
  | .central _ _ => True
  | .lateral _ _ _ => False

def firstWeight : Placement → ℕ
  | .central s _ => degree s
  | .lateral s _ _ => degree s

def supported : Placement → Prop
  | .central s t => Alive s ∧ Alive t ∧ widths s = 0 ∧ widths t = 0
  | .lateral s t p => Alive t ∧ widths s = {p} ∧ 0 < p

lemma placement_supported {s t : Trunk.Side} {e : Placement}
    (hs : Alive s) (ht : Alive t) (h : OneZeroEdge s t e) : supported e := by
  have pos {u : Trunk.Side} {p : ℕ} (hm : widths u = {p}) : 0 < p :=
    widths_positive u p (by simp [hm])
  cases h with
  | central _ _ hm hn => exact ⟨hs,ht,hm,hn⟩
  | left _ hm _ => exact ⟨ht,hm,pos hm⟩
  | right _ hm _ => exact ⟨hs,hm,pos hm⟩

lemma lateral_orient {s t u v : Trunk.Side} {p q : ℕ}
    (a : supported (.lateral s t p)) (b : supported (.lateral u v q))
    (ends : endpoints (.lateral s t p) = endpoints (.lateral u v q))
    (sizes : (rootOrder s + rootOrder t = rootOrder u + rootOrder v ∧ 1+p = 1+q) ∨
      (rootOrder s + rootOrder t = 1+q ∧ 1+p = rootOrder u + rootOrder v)) :
    degree s = degree u ∨ (exceptional (.lateral s t p) ∧ exceptional (.lateral u v q)) := by
  obtain ⟨ht,hm,_⟩ := a
  obtain ⟨hv,hn,_⟩ := b
  have sum : degree s + p = degree u + q := by
    simpa [endpoints] using congrArg Multiset.sum ends
  have mem : degree s ∈ endpoints (.lateral u v q) := by rw [← ends]; simp [endpoints]
  simp [endpoints] at mem
  rw [lateral_order (t:=t) hm,lateral_order (t:=v) hn] at sizes
  by_cases eq : degree s = degree u
  · exact .inl eq
  exact .inr ⟨surplus_zero p ht (by omega),surplus_zero q hv (by omega)⟩

/-- The edge polynomial distinguishes the two placements even when
all four endpoint labels being compared are allowed to repeat. -/
theorem edge_orient {s t u v : Trunk.Side} {e f : Placement} (m : Trunk.Match s t u v)
    (h : OneZeroEdge s t e) (h' : OneZeroEdge u v f)
    (ends : endpoints e = endpoints f) (hr : (isolates e).sum = (isolates f).sum) :
    (central e ↔ central f) ∧
    (¬central e → firstWeight e = firstWeight f ∨ (exceptional e ∧ exceptional f)) := by
  have a := placement_supported m.left m.right h
  have b := placement_supported m.left' m.right' h'
  have eq := edge_recover m h h' hr
  have sizes := half_orders m h h' hr
  cases e with
  | central s t =>
    cases f with
    | central u v => simp [central]
    | lateral u v p =>
      obtain ⟨hs,ht,hm,hn⟩ := a
      exact (cross_impossible hs ht hm hn b.2.2 ends eq).elim
  | lateral s t p =>
    cases f with
    | central u v =>
      obtain ⟨hu,hv,hm,hn⟩ := b
      exact (cross_impossible hu hv hm hn a.2.2 ends.symm eq.symm).elim
    | lateral u v q =>
      exact ⟨Iff.rfl, fun _ => lateral_orient a b ends sizes⟩

end D7.Zero
end

-- Original module D7.PeelSplit
/-!
# Extracting individual positive components

A tree table of order n has its variable xₙ exactly once, with coefficient
one. Subtracting that tree polynomial from xₙ kills its factor, fixes
smaller factors and subtracts the same polynomial from every factor of
order n. Applying this substitution at the maximum order in either
product and cancelling one matched occurrence proves uniqueness.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def removeTop (k : ℕ) (z : PolyU) : PolyU →+* PolyU :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    if i=k then MvPolynomial.X i - z else MvPolynomial.X i

lemma fix_closed {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) (z : PolyU) :
    removeTop k z (Power.term x.closed) = Power.term x.closed := by
  rw [Power.term,map_multiset_prod,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro i hi
  simp [removeTop,(closed_index h hn i hi).ne]

lemma change_record {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) (z : PolyU) :
    removeTop k z (Power.term (close x)) =
      Power.term (close x) + (if n=k then -z else 0) * MvPolynomial.C (fullMark x) := by
  have hc : Power.term (close x) = MvPolynomial.X (x.extra+1) * Power.term x.closed := by
    simp [Power.term,close]
  rw [hc,map_mul,fix_closed h hn]
  have he := h.1
  by_cases hx : x.closed = 0
  · rw [hx,Multiset.sum_zero,add_zero] at he
    by_cases eq : n=k <;> simp [removeTop,fullMark,hx,he,eq,Power.term,sub_eq_add_neg]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hx
  have hi' := h.2 i hi
  have le := Multiset.le_sum_of_mem hi
  have ne : x.extra+1 ≠ k := by omega
  simp [removeTop,fullMark,hx,ne]

lemma sum_table (s : Table) : U s = (s.map fun x => Power.term (close x)).sum := by
  simp [U, Power.encode, data, Function.comp_def]

theorem change_tree {s : Table} {n k : ℕ} (h : TreeSize n s) (hn : n ≤ k) (z : PolyU) :
    removeTop k z (U s) = U s + if n=k then -z else 0 := by
  rw [sum_table,map_list_sum,List.map_map]
  have he : s.map (removeTop k z ∘ fun x => Power.term (close x)) =
      s.map fun x => Power.term (close x) +
        (if n=k then -z else 0) * MvPolynomial.C (fullMark x) :=
    List.map_congr_left fun x hx => change_record (h.fits x hx) hn z
  rw [he,List.sum_map_add,List.sum_map_mul_left]
  have hm : (s.map fun x => (MvPolynomial.C (fullMark x) : PolyU)).sum = 1 := by
    have e := congrArg (MvPolynomial.C : ℤ →+* PolyU) h.full
    rw [map_list_sum,List.map_map,map_one] at e
    exact e
  rw [hm,mul_one]

structure Component where
  order : ℕ
  table : Table
  spec : TreeSize order table

def componentPoly (c : Component) := U c.table
def componentData (c : Component) := (c.order,componentPoly c)
def componentProduct (M : Multiset Component) := (M.map componentPoly).prod

lemma component_ne (c : Component) : componentPoly c ≠ 0 := by
  intro hc
  have u := unit_size c.spec
  rw [componentPoly] at hc
  rw [hc,map_zero] at u
  exact pow_ne_zero _ (by norm_num : (2:ℤ) ≠ 0) u.symm

lemma kill_top (a : Component) : removeTop a.order (componentPoly a) (componentPoly a) = 0 := by
  rw [componentPoly, change_tree a.spec le_rfl, ite_eq_left rfl, add_neg_cancel]

lemma match_top {a : Component} {M N : Multiset Component}
    (hm : ∀ c ∈ N, c.order ≤ a.order)
    (eq : componentProduct (a ::ₘ M) = componentProduct N) :
    ∃ b ∈ N, componentData b = componentData a := by
  have he := congrArg (removeTop a.order (componentPoly a)) eq
  rw [componentProduct,Multiset.map_cons,Multiset.prod_cons,map_mul,kill_top,zero_mul,
    componentProduct,map_multiset_prod,Multiset.map_map] at he
  obtain ⟨b,hb,h⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he.symm)
  change removeTop a.order (componentPoly a) (U b.table) = 0 at h
  rw [change_tree b.spec (hm b hb)] at h
  by_cases hn : b.order = a.order
  · rw [ite_eq_left hn, ← sub_eq_add_neg] at h
    exact ⟨b,hb,Prod.ext hn (sub_eq_zero.mp h)⟩
  rw [ite_eq_right hn,add_zero] at h
  exact (component_ne b h).elim

lemma split_step {n : ℕ} (ih : ∀ M N : Multiset Component, M.card + N.card ≤ n →
    componentProduct M = componentProduct N → M.map componentData = N.map componentData)
    {M N : Multiset Component} {a : Component} (ha : a ∈ M)
    (hm : ∀ b ∈ N, b.order ≤ a.order) (hc : M.card + N.card ≤ n+1)
    (eq : componentProduct M = componentProduct N) : M.map componentData = N.map componentData := by
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨b,hb,e⟩ := match_top hm eq
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem hb
  have hp : componentPoly b = componentPoly a := congrArg Prod.snd e
  rw [componentProduct,componentProduct,Multiset.map_cons,Multiset.map_cons,
    Multiset.prod_cons,Multiset.prod_cons,hp] at eq
  rw [Multiset.card_cons,Multiset.card_cons] at hc
  have hf := ih M N (by omega) (mul_left_cancel₀ (component_ne a) eq)
  rw [Multiset.map_cons,Multiset.map_cons,hf,e]

theorem split_products {M N : Multiset Component}
    (eq : componentProduct M = componentProduct N) : M.map componentData = N.map componentData := by
  suffices h : ∀ n, ∀ S T : Multiset Component, S.card + T.card ≤ n →
      componentProduct S = componentProduct T → S.map componentData = T.map componentData from
    h _ M N le_rfl eq
  intro n
  induction n with
  | zero =>
    intro S T hc _
    have hs : S = 0 := Multiset.card_eq_zero.mp (by omega)
    have ht : T = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hs,ht]
  | succ n ih =>
    intro S T hc h
    by_cases hz : S+T=0
    · have e := congrArg Multiset.card hz
      rw [Multiset.card_add,Multiset.card_zero,Nat.add_eq_zero_iff] at e
      rw [Multiset.card_eq_zero.mp e.1,Multiset.card_eq_zero.mp e.2]
    obtain ⟨a,ha,hm⟩ := Multiset.exists_max_image Component.order hz
    rcases Multiset.mem_add.mp ha with ha|ha
    · exact split_step ih ha (fun b hb => hm b (Multiset.mem_add.mpr (.inr hb))) hc h
    exact (split_step ih ha (fun b hb => hm b (Multiset.mem_add.mpr (.inl hb))) (by omega) h.symm).symm

end D7.Zero
end

-- Original module D7.PeelSplitPositive
/-!
# Components of the induced positive forest

Singleton terminals, the stars detached by deleting a zero centre, and
the remaining centre component are recorded with multiplicity. The
product proof recovers their orders and their complete cut tables.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def singletonPart : Component := ⟨1,leaf,tree_leaf⟩
def starPart (a : Trunk.Star) : Component := ⟨starOrder a,rooted 1 a,tree_rooted_one a⟩
def rootPart (s : Trunk.Side) : Component := ⟨rootOrder s,rootTable s,tree_root s⟩
def pairPart (s t : Trunk.Side) : Component :=
  ⟨rootOrder s + rootOrder t,graft (rootTable s) (rootTable t),tree_graft (tree_root s) (tree_root t)⟩

def singletonParts (s : Trunk.Side) := Multiset.replicate (widths s).sum singletonPart

def apart (s t : Trunk.Side) : Multiset Component :=
  (posStars s).map starPart + (rootPart t ::ₘ singletonParts t)

def positiveParts (s t : Trunk.Side) : Multiset Component :=
  if leaves s = 0 then apart s t
  else if leaves t = 0 then apart t s
  else singletonParts s + singletonParts t + {pairPart s t}

lemma product_add (M N : Multiset Component) :
    componentProduct (M+N) = componentProduct M * componentProduct N := by
  simp [componentProduct]

lemma product_cons (a : Component) (M : Multiset Component) :
    componentProduct (a ::ₘ M) = componentPoly a * componentProduct M := by
  simp [componentProduct]

lemma singleton_poly : componentPoly singletonPart = x₁ := by
  simp [componentPoly,singletonPart,sum_table,leaf,close,Power.term,x₁]

lemma product_singletons (s : Trunk.Side) : componentProduct (singletonParts s) = extras s := by
  rw [componentProduct,singletonParts,Multiset.map_replicate,Multiset.prod_replicate,
    singleton_poly,extras]

lemma product_apart (s t : Trunk.Side) :
    componentProduct (apart s t) = withoutRoot s * (extras t * withRoot t) := by
  rw [apart,product_add,product_cons,product_singletons,mul_comm (componentPoly _)]
  rw [componentProduct,Multiset.map_map]
  rfl

lemma product_positive (s t : Trunk.Side) :
    componentProduct (positiveParts s t) = positiveForest s t := by
  rw [positiveParts,positiveForest]
  split_ifs
  · exact product_apart _ _
  · exact product_apart _ _
  rw [product_add,product_add,product_singletons,product_singletons]
  simp [componentProduct,componentPoly,pairPart,withPair]

theorem recover_components {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : NoZeroEdge s t) (h' : NoZeroEdge u v) :
    (positiveParts s t).map componentData = (positiveParts u v).map componentData := by
  apply split_products
  rw [product_positive,product_positive,positive_recover m h h']

def partCuts (c : Component) := (c.order, data c.table)

lemma encode_part_injective :
    Function.Injective (fun z : ℕ × Graph.Data => (z.1,Power.encode (fun _ => 1) z.2)) := by
  intro a b e
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  exact Prod.ext p (Power.no_loss q)

theorem recover_component_cuts {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : NoZeroEdge s t) (h' : NoZeroEdge u v) :
    (positiveParts s t).map partCuts = (positiveParts u v).map partCuts := by
  apply Multiset.map_injective encode_part_injective
  rw [Multiset.map_map,Multiset.map_map]
  exact recover_components m h h'

def partDiameter (c : Component) : ℕ := (Distance.linear Distance.tally (data c.table)).natDegree

theorem recover_diameters {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (h : NoZeroEdge s t) (h' : NoZeroEdge u v) :
    (positiveParts s t).map partDiameter = (positiveParts u v).map partDiameter := by
  have e := congrArg (Multiset.map (fun z : ℕ × Graph.Data =>
    (Distance.linear Distance.tally z.2).natDegree)) (recover_component_cuts m h h')
  rw [Multiset.map_map,Multiset.map_map] at e
  exact e

/-- For every tree realizing the component cuts this index is its
ordinary graph diameter, including the singleton case. -/
theorem part_diameter_correct {V : Type} [Fintype V] {G : SimpleGraph V}
    (hg : G.IsTree) {c : Component} (e : data c.table = Graph.invariant G) :
    partDiameter c = G.diam := by
  rw [partDiameter,e,← Distance.from_cuts hg]
  apply le_antisymm
  · by_contra! h
    have t := Distance.beyond hg h
    have ne : Distance.ordered G ≠ 0 := by
      intro hz
      have p := Distance.diameter_term hg
      rw [hz,Polynomial.coeff_zero] at p
      exact (lt_irrefl _ p).elim
    exact Polynomial.leadingCoeff_ne_zero.mpr ne t
  exact Polynomial.le_natDegree_of_ne_zero (Distance.diameter_term hg).ne'

end D7.Zero
end

-- Original module D7.PeelLink
/-!
# No extra input for the two peeling cases

An empty zero-edge set on the first tree forces the same on the second.
A single weighted edge is transported, with its isolated vertices, by
the normal-form comparison. Its position and possible orientation are
then read using the layer calculation, without supplying the endpoint
weights or the sum of isolate weights on the second tree.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side} {e f : Placement}

lemma free_iff (s t : Trunk.Side) : NoZeroEdge s t ↔ nu s t = 0 := by
  rw [nu_zero,NoZeroEdge]
  by_cases a : leaves s = 0 <;> by_cases b : leaves t = 0 <;> simp [a,b]

theorem independent_components (m : Trunk.Match s t u v) (h : nu s t = 0) :
    nu u v = 0 ∧
    positiveForest s t = positiveForest u v ∧
    (positiveParts s t).map partCuts = (positiveParts u v).map partCuts ∧
    (positiveParts s t).map partDiameter = (positiveParts u v).map partDiameter := by
  have k := m.nu_eq.symm.trans h
  have a := (free_iff s t).mpr h
  have b := (free_iff u v).mpr k
  exact ⟨k,positive_recover m a b,recover_component_cuts m a b,recover_diameters m a b⟩

lemma edge_config (h : OneZeroEdge s t e) :
    ∃ a p : ℕ, configuration s t = .single (isolates e) a {p} ∧ endpoints e = {a,p} := by
  cases h with
  | central hs ht hm hn =>
    refine ⟨degree t,degree s,?_,?_⟩
    · simp [configuration,twoHeads,hs,ht,hm,hn,isolates]
    exact Multiset.cons_swap _ _ 0
  | left hs hm ht =>
    refine ⟨degree s,_,?_,rfl⟩
    simp [configuration,onlyStar,hs,hm,ht,isolates]
  | right hs hm ht =>
    refine ⟨degree t,_,?_,rfl⟩
    simp [configuration,onlyStar,hs,hm,ht,isolates]

lemma config_edge {a p : ℕ} {I : Weights} (h : configuration s t = .single I a {p}) :
    ∃ e, OneZeroEdge s t e ∧ isolates e = I ∧ endpoints e = {a,p} := by
  unfold configuration twoHeads onlyStar at h
  split_ifs at h with hs ht hm hn hw ht hw
  · have e := Forest.single.inj h
    have hn : widths t = 0 := by
      have hc := congrArg Multiset.card e.2.2
      rw [Multiset.card_cons,Multiset.card_singleton] at hc
      exact Multiset.card_eq_zero.mp (by omega)
    have hp : degree s = p := by
      have k := e.2.2
      rw [hn,Multiset.cons_zero,Multiset.singleton_inj] at k
      exact k
    refine ⟨_, .central hs ht hm hn,e.1,?_⟩
    rw [endpoints,hp,e.2.1]
    exact Multiset.cons_swap _ _ 0
  · have e := Forest.single.inj h
    have hc := congrArg Multiset.card e.2.2
    rw [Multiset.card_cons,Multiset.card_singleton] at hc
    exact (hm (Multiset.card_eq_zero.mp (by omega))).elim
  · obtain ⟨rfl,rfl,eq⟩ := Forest.single.inj h
    exact ⟨_,.left hs eq ht,rfl,rfl⟩
  · obtain ⟨rfl,rfl,eq⟩ := Forest.single.inj h
    exact ⟨_,.right ht eq hs,rfl,rfl⟩

lemma transport_edge (m : Trunk.Match s t u v) (h : OneZeroEdge s t e) :
    ∃ f, OneZeroEdge u v f ∧ isolates f = isolates e ∧ endpoints f = endpoints e := by
  obtain ⟨a,p,eq,ends⟩ := edge_config h
  have hm : nu s t ≠ 2 := by simp [nu,eq,matching]
  have hsame := m.nonpaired hm
  rw [eq] at hsame
  obtain ⟨b,q,k,he⟩ : ∃ b q : ℕ, configuration u v = .single (isolates e) b {q} ∧
      ({b,q} : Weights) = {a,p} := by
    generalize configuration u v = F at hsame ⊢
    cases F with
    | independent => contradiction
    | paired => contradiction
    | single J b N =>
      rcases hsame with ⟨hI,⟨rfl,rfl⟩|⟨h₁,h₂⟩⟩
      · exact ⟨a,p,by rw [hI],rfl⟩
      rw [Multiset.singleton_inj] at h₁
      subst b
      exact ⟨p,a,by rw [hI,h₂],Multiset.cons_swap _ _ 0⟩
  obtain ⟨f,hf,hi,hp⟩ := config_edge k
  exact ⟨f,hf,hi,hp.trans (he.trans ends.symm)⟩

/-- All hypotheses beyond the cut-table comparison concern only the
first tree. The possible exception is stated on both presentations. -/
theorem single_edge_recover (m : Trunk.Match s t u v) (h : OneZeroEdge s t e) :
    ∃ f, OneZeroEdge u v f ∧ isolates f = isolates e ∧ endpoints f = endpoints e ∧
      coreCut e = coreCut f ∧ (central e ↔ central f) ∧
      (¬central e → firstWeight e = firstWeight f ∨ (exceptional e ∧ exceptional f)) := by
  obtain ⟨f,hf,hi,hp⟩ := transport_edge m h
  have hr := congrArg Multiset.sum hi.symm
  exact ⟨f,hf,hi,hp,edge_recover m h hf hr,edge_orient m h hf hp.symm hr⟩

end D7.Zero
end

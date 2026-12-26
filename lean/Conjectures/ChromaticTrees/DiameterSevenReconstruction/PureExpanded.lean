import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PowerColumns
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecAssign
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StarProduct
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroShortCoefficient

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.OrientLabels
/-!
# Orienting the terminal edges

At the largest unresolved size p the symmetric incidence matrix rules
out differences at labels above p. The known padded zero count leaves
at most p positive labels. Evaluation against p reciprocal powers is
then injective, including the constant power.
-/
noncomputable section
namespace D7.Inc
open RowRec

lemma sum_power (c : Row) (k : ℕ) (T : Finset ℕ) (h : c.toFinset ⊆ T) :
    power c k = ∑ i ∈ T, node i ^ k * (c.count i:ℚ) := by
  simp only [power,moment,Multiset.map_map,Function.comp_def,Finset.sum_multiset_map_count,
    nsmul_eq_mul,mul_comm (↑(_ : ℕ):ℚ)]
  apply Finset.sum_subset h
  intro i _ hi
  simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)]

lemma distinguish {a b : Row} {p : ℕ}
    (mom : ∀ k, k<p → power a k=power b k)
    (outside : ∀ i, i=0 ∨ p < i → a.count i=b.count i) : a=b := by
  let T := a.toFinset ∪ b.toFinset
  let d := fun i : ℕ => (a.count i:ℚ) - b.count i
  let S := T.filter fun i => d i ≠ 0
  have hs : S.card≤p := by
    have h : S ⊆ Finset.Icc 1 p := by
      intro i hi
      have hz := (Finset.mem_filter.mp hi).2
      have e : ¬(i=0 ∨ p < i) := fun h => hz (by simp [d,outside i h])
      exact Finset.mem_Icc.mpr (by omega)
    simpa using Finset.card_le_card h
  have he (k : ℕ) (hk : k<p) : ∑ i ∈ S, node i ^ k * d i=0 := by
    have q : S ⊆ T := Finset.filter_subset _ _
    rw [Finset.sum_subset q]
    · simp only [d,mul_sub,Finset.sum_sub_distrib]
      rw [←sum_power a k _ Finset.subset_union_left,
          ←sum_power b k _ Finset.subset_union_right,mom k hk,sub_self]
    intro i hi h
    have hd : d i=0 := by
      by_contra ne
      exact h (Finset.mem_filter.mpr ⟨hi,ne⟩)
    rw [hd,mul_zero]
  let e := S.equivFin.symm
  let z : Fin S.card → ℚ := fun i => node (e i).val
  let w : Fin S.card → ℚ := fun i => d (e i).val
  have inj : Function.Injective z := by
    have hn : Function.Injective node :=
      neg_injective.comp (inv_injective.comp Nat.cast_injective)
    exact hn.comp (Subtype.val_injective.comp e.injective)
  have h0 : w=0 := by
    apply Rank.vandermonde_zero z w inj
    intro i
    rw [←he i.val (i.isLt.trans_le hs),←Finset.sum_attach S]
    exact e.sum_comp (fun k : S => node k.val ^ i.val * d k.val)
  apply Multiset.ext'
  intro i
  by_contra ne
  have hm : i ∈ T := by
    by_contra h
    simp [T] at h
    exact ne ((Multiset.count_eq_zero.mpr h.1).trans (Multiset.count_eq_zero.mpr h.2).symm)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨hm,by simp [d,sub_ne_zero,ne]⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have x := congrFun h0 j
  apply (Finset.mem_filter.mp hi).2
  simpa [w,hj] using x

def freq (A : Side) (p i : ℕ) := (group A p).sum.count i

theorem orient {A B : Side} (e : A.map N=B.map N)
    (hz : ∀ p, freq A p 0=freq B p 0)
    (sym : ∀ p i, 0<p → 0 < i →
      freq A p i + freq A i p = freq B p i + freq B i p) :
    ∀ p, (group A p).sum=(group B p).sum := by
  classical
  let bad := fun i => (group A i).sum≠(group B i).sum
  let S := (profile A).toFinset.filter bad
  have mem {p} (h : bad p) : p ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,h⟩
    by_contra hn
    have zero : (group A p).card=0 := by
      rw [group_card]
      exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hn)
    have z' := (group_card_eq e p).symm.trans zero
    exact h (by rw [Multiset.card_eq_zero.mp zero,Multiset.card_eq_zero.mp z'])
  intro q
  by_contra ne
  obtain ⟨p,hp,top⟩ := S.exists_max_image id ⟨q,mem ne⟩
  apply (Finset.mem_filter.mp hp).2
  have empty (U : Side) : (group U 0).sum=0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    exact Multiset.card_eq_zero.mp (Multiset.mem_filter.mp ha).2.symm
  by_cases k : p=0
  · rw [k,empty,empty]
  apply distinguish (p:=p) (power_union e p)
  intro i hi
  rcases hi with rfl|hi
  · exact hz _
  have hm : (group A i).sum=(group B i).sum := by
    by_contra h
    exact hi.not_ge (top i (mem h))
  have s := sym p i (Nat.pos_of_ne_zero k) (by omega)
  unfold freq at s
  rw [hm] at s
  exact add_right_cancel s

end D7.Inc
end

-- Original module D7.DegreeTable
/-!
# Symmetric incidence from edge degrees

Each terminal contributes its edge to the parent and one edge per
original leaf. The latter disappear against every positive test pair.
-/
noncomputable section
namespace D7.Inc
open D7.State (ends EdgeList)
open RowRec

def leg (d l : ℕ) : EdgeList :=
  if l=0 then 0 else ends d l ::ₘ Multiset.replicate l (ends l 0)

def legs (d : ℕ) (c : Row) := (c.map (leg d)).sum
def table (A : Side) := (A.map fun c => legs c.card c).sum

def both (p i : ℕ) (E : EdgeList) := E.count (p,i) + E.count (i,p)

lemma both_add (p i : ℕ) (E F : EdgeList) : both p i (E+F)=both p i E + both p i F := by
  simp only [both,Multiset.count_add]
  omega

lemma both_one (p i d l : ℕ) : both p i {ends d l} =
    (if d=p ∧ l=i then 1 else 0) + (if d=i ∧ l=p then 1 else 0) := by
  by_cases h : d≤l
  · simp [both,Multiset.count_singleton,ends,h,eq_comm]
  simp [both,Multiset.count_singleton,ends,h,eq_comm,and_comm,add_comm]

lemma both_leg {p i : ℕ} (hp : 0<p) (hi : 0 < i) (d l : ℕ) :
    both p i (leg d l)=
    (if d=p ∧ l=i then 1 else 0) + (if d=i ∧ l=p then 1 else 0) := by
  have hz (n : ℕ) : both p i (Multiset.replicate n (ends l 0))=0 := by
    induction n with
    | zero => simp [both]
    | succ n ih =>
      rw [Multiset.replicate_succ,←Multiset.singleton_add,both_add,ih,both_one]
      simp [hp.ne,hi.ne]
  by_cases h : l=0
  · simp [h,leg,both,hp.ne,hi.ne]
  rw [leg,ite_eq_right h,←Multiset.singleton_add,both_add,hz,add_zero,both_one]

lemma both_legs {p i : ℕ} (hp : 0<p) (hi : 0 < i) (d : ℕ) (c : Row) :
    both p i (legs d c)=(if p=d then c.count i else 0)+(if i=d then c.count p else 0) := by
  induction c using Multiset.induction_on with
  | empty => simp [both,legs]
  | cons l c ih =>
    rw [legs,Multiset.map_cons,Multiset.sum_cons,both_add,both_leg hp hi,←legs,ih,
      Multiset.count_cons,Multiset.count_cons]
    simp only [eq_comm (a:=d),eq_comm (a:=l)]
    split_ifs <;> omega

lemma table_add (A B : Side) : table (A+B)=table A+table B := by
  simp [table]

lemma freq_add (A B : Side) (p i : ℕ) : freq (A+B) p i=freq A p i + freq B p i := by
  simp [freq,group]

lemma both_eq {p i : ℕ} (hp : 0<p) (hi : 0 < i) (A : Side) :
    both p i (table A)=freq A p i + freq A i p := by
  induction A using Multiset.induction_on with
  | empty => simp [both,table,freq,group]
  | cons a A ih =>
    rw [table,Multiset.map_cons,Multiset.sum_cons,both_add,both_legs hp hi,←table,ih]
    by_cases h : p=a.card <;> by_cases k : i=a.card <;>
      simp [freq,group,h,k] <;> omega

theorem from_table {A B : Side} (e : A.map N=B.map N)
    (hz : ∀ p, freq A p 0=freq B p 0) (h : table A=table B) :
    ∀ p, (group A p).sum=(group B p).sum := by
  apply orient e hz
  intro p i hp hi
  rw [←both_eq hp hi,←both_eq hp hi,h]

end D7.Inc
end

-- Original module D7.PureBranches
/-!
# Removing the zero edges from the original degree table

The statements in this file allow arbitrary direct terminals. They
exclude positive children; no bound is imposed on row multiplicity.
-/

noncomputable section
namespace D7.Pure
open Trunk
open State (ends EdgeList under within centralRow rows)
open Inc (leg legs table)

def Bare (s : Side) := leaves s=0 ∧ positive s=0

lemma active_full {s : Side} (h : leaves s=0) : active s=s := by
  simpa [h] using (show Multiset.replicate (leaves s) 0+active s=s from split_null s)

lemma card_full {s : Side} (h : leaves s=0) : degree s=s.card := by
  rw [degree,active_full h]

lemma proper_shape {s : Side} (h : Bare s) {b : Limb} (hb : b ∈ s) :
    b≠0 ∧ (row b≠0 → label b=0) := by
  constructor
  · intro hz
    subst b
    exact Multiset.count_eq_zero.mp h.1 hb
  intro hr
  by_contra hl
  have e : tag b ∈ positive s :=
    Multiset.mem_map.mpr ⟨b,Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hb,hr⟩,hl⟩,rfl⟩
  rw [h.2] at e
  exact Multiset.notMem_zero _ e

lemma child_pool {s : Side} (h : positive s=0) :
    (children s).map row=zeroRows s := by
  have t := split_children s
  rw [h,add_zero] at t
  have q := congrArg (Multiset.map Prod.snd) t.symm
  simp only [childData,Multiset.map_map,Function.comp_def,Multiset.map_id'] at q
  exact q

lemma under_tip (a : Trunk.Star) :
    under 1 a=Multiset.replicate a.card (ends a.card 0) := by
  change (a.map fun _ : Unit => ends a.card 0 ::ₘ (0 : EdgeList)).sum=_
  rw [Multiset.map_const',Multiset.sum_replicate,Multiset.cons_zero,Multiset.nsmul_singleton]

lemma under_child {b : Limb} (hz : label b=0) :
    under 2 b = legs (row b).card (row b) := by
  have he : (row b).card=b.card := by simpa [hz] using total_size b
  have hn : b.filter (· ≠ 0)=b := by
    exact Multiset.filter_eq_self.mpr (by
      intro a ha h
      subst a
      exact Multiset.count_eq_zero.mp hz ha)
  change (b.map fun a : Star => ends b.card a.card ::ₘ under 1 a).sum=_
  rw [he,legs,row,hn,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  have h : a.card≠0 := mt Multiset.card_eq_zero.mp (fun e => by
    subst a
    exact Multiset.count_eq_zero.mp hz ha)
  simp [leg,h,under_tip]

lemma under_direct {b : Limb} (he : row b=0) :
    under 2 b = Multiset.replicate (label b) (ends (label b) 0) := by
  have hc : b.card=label b := by simpa [he] using (total_size b).symm
  change (b.map fun a : Star => ends b.card a.card ::ₘ under 1 a).sum=_
  rw [hc]
  conv_lhs => arg 1; arg 2; rw [simple_eq he]
  simp [under_tip,Multiset.sum_replicate,Multiset.nsmul_singleton]

def off (d : ℕ) (s : Side) : EdgeList :=
  (s.map fun b : Limb => ends d b.card ::ₘ under 2 b).sum

lemma off_add (d : ℕ) (s t : Side) : off d (s+t)=off d s + off d t := by
  simp [off]

lemma half_direct (d : ℕ) (s : Side) :
    off d ((active s).filter (fun b => row b=0))=legs d (direct s) := by
  rw [off,legs,direct,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro b hb
  obtain ⟨ha,h⟩ := Multiset.mem_filter.mp hb
  have pos := Multiset.card_pos.mpr (Multiset.mem_filter.mp ha).2
  have hc : b.card=label b := by simpa [h] using (total_size b).symm
  have hn : label b≠0 := (pos.trans_eq hc).ne'
  simp [hc,leg,hn,under_direct h]

lemma half_children {s : Side} (h : Bare s) (d : ℕ) :
    off d (children s)=(widths s).map (ends d) + table (zeroRows s) := by
  have eq : off d (children s) =
      ((children s).map fun b => ({ends d (row b).card}:EdgeList) + legs (row b).card (row b)).sum := by
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro b hb
    obtain ⟨hm,hr⟩ := Multiset.mem_filter.mp hb
    have he := (proper_shape h hm).2 hr
    have hc : (row b).card=b.card := by simpa [he] using total_size b
    simp [under_child he,hc,Multiset.singleton_add]
  rw [eq,Multiset.sum_map_add,widths,←child_pool h.2,table]
  simp only [Multiset.map_map,Function.comp_def]
  have single (l : Side) : (l.map fun b => ({ends d (row b).card}:EdgeList)).sum=
      l.map (fun b => ends d (row b).card) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih => simp [ih,Multiset.singleton_add]
  rw [single]

lemma padded (s : Side) :
    legs (centralRow s).card (centralRow s) = legs (degree s) (direct s) := by
  rw [State.centre_card,centralRow,legs,Multiset.map_add,Multiset.sum_add]
  have hz : leg (active s).card 0=0 := by simp [leg]
  rw [Multiset.map_replicate,hz,Multiset.sum_replicate,smul_zero,zero_add]
  rfl

theorem within_eq {s : Side} (h : Bare s) :
    within (n:=2) s=(widths s).map (ends (degree s)) + table (rows s) := by
  change off s.card s=_
  have a := congrArg (off (degree s)) (split_active s)
  rw [off_add,half_direct,half_children h,active_full h.1] at a
  rw [←card_full h.1,←a,rows,child_pool h.2,table,table,Multiset.map_cons,Multiset.sum_cons,
      padded]
  ac_rfl

end D7.Pure
end

-- Original module D7.PureTotals
/-!
# Aggregate recovery for a double star with no positive children

The degree table and monic rows are both observations on the original
trees. The visible zero forest pins down how many padding zeros occur
at each degree. The two trees can still have direct terminals.
-/
noncomputable section
namespace D7.Pure
open Trunk
open State (ends degreePairs centralRow rows)
open Inc (freq table)

structure Aligned (s t u v : Side) : Prop extends Match s t u v where
  a : Bare s
  b : Bare t
  c : Bare u
  d : Bare v
  ds : degree s=degree u
  dt : degree t=degree v
  leftW : widths s=widths u
  rightW : widths t=widths v

variable {s t u v : Side}

theorem align (m : Match s t u v) (nu2 : nu s t=2) (hp : positive s + positive t=0) :
    Aligned s t u v ∨ Aligned s t v u := by
  obtain ⟨ha,hb,hc,hd⟩ := m.both_bare nu2
  obtain ⟨pc,pd⟩ : positive u=0 ∧ positive v=0 := by simpa using m.no_positive nu2 hp
  obtain ⟨pa,pb⟩ : positive s=0 ∧ positive t=0 := by simpa using hp
  rcases m.double nu2 with ⟨ds,dt,l,r⟩|⟨ds,dt,l,r⟩
  · exact .inl ⟨m,⟨ha,pa⟩,⟨hb,pb⟩,⟨hc,pc⟩,⟨hd,pd⟩,ds,dt,l,r⟩
  exact .inr ⟨Zero.exchange_right m,⟨ha,pa⟩,⟨hb,pb⟩,⟨hd,pd⟩,⟨hc,pc⟩,ds,dt,l,r⟩

lemma table_eq (m : Aligned s t u v) : table (rows s+rows t)=table (rows u+rows v) := by
  have e := State.degree_pairs_eq (n:=2) m.cuts
  have q {x y : Side} (hx : Bare x) (hy : Bare y) :
      degreePairs (n:=2) x y=ends (degree x) (degree y) ::ₘ
        (((widths x).map (ends (degree x)) + (widths y).map (ends (degree y)))+
          table (rows x+rows y)) := by
    change ends x.card y.card ::ₘ (State.within (n:=2) x+State.within (n:=2) y)=_
    rw [←card_full hx.1,←card_full hy.1,within_eq hx,within_eq hy,Inc.table_add]
    congr 1
    ac_rfl
  rw [q m.a m.b,q m.c m.d,m.ds,m.dt,m.leftW,m.rightW,Multiset.cons_inj_right] at e
  exact add_left_cancel e

lemma count_zero (s : Side) (p : ℕ) :
    freq (rows s) p 0=if p=degree s then (children s).card else 0 := by
  have h : 0 ∉ direct s := fun k => (Nat.lt_irrefl 0 (State.direct_pos s k))
  have hc : (centralRow s).count 0=(children s).card := by
    rw [centralRow,Multiset.count_add,Multiset.count_replicate_self,Multiset.count_eq_zero.mpr h,add_zero]
  have hh : freq ((children s).map row) p 0=0 := by
    apply Multiset.count_eq_zero.mpr
    intro hm
    obtain ⟨b,hb,k⟩ := Lock.mem_sum _ hm
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hb).1
    exact Nat.lt_irrefl 0 (row_pos a 0 k)
  rw [rows,←Multiset.singleton_add,Inc.freq_add,hh,add_zero]
  change freq (centralRow s ::ₘ 0) p 0=_
  have e : (centralRow s).card=degree s := State.centre_card s
  rw [freq,RowRec.group,Multiset.filter_cons,e]
  by_cases hp : p=degree s <;> simp [hp,hc]

lemma side_count {s u : Side} (h : Bare s) (k : Bare u) (e : widths s=widths u) :
    (children s).card=(children u).card := by
  rw [zero_child_count,zero_child_count,e,h.2,k.2]

theorem all_totals (m : Aligned s t u v) : ∀ p,
    (RowRec.group (rows s+rows t) p).sum=(RowRec.group (rows u+rows v) p).sum := by
  apply Inc.from_table (State.monic_rows m.toMatch) _ (table_eq m)
  intro p
  simp only [Inc.freq_add,count_zero,m.ds,m.dt,
    side_count m.a m.c m.leftW,side_count m.b m.d m.rightW]

def Marked (s : Side) := 2 ≤ (children s).card ∨ direct s=0

lemma central_eq {x y : Side} (h : State.matchedSide x y)
    (a : Marked x) (b : Marked y) : centralRow x=centralRow y := by
  rw [centralRow,centralRow,h.1]
  by_cases k : 2≤(children x).card
  · rw [h.2 k]
  rw [a.resolve_left k,b.resolve_left (by rwa [←h.1])]

lemma marked_transfer {x y : Side} (a : Bare x) (b : Bare y) (h : degree x=degree y)
    (p : widths x=widths y) (mark : Marked x) : Marked y := by
  have e := side_count a b p
  rw [degree_eq,degree_eq,e] at h
  rcases mark with k|k
  · exact .inl (k.trans_eq e)
  apply Or.inr
  rw [←Multiset.card_eq_zero,←add_left_cancel h,k,Multiset.card_zero]

lemma centres_known (m : Aligned s t u v) (hs : Marked s) (ht : Marked t) :
    ({centralRow s} + {centralRow t} : Multiset Row)={centralRow u}+{centralRow v} := by
  have hu := marked_transfer m.a m.c m.ds m.leftW hs
  have hv := marked_transfer m.b m.d m.dt m.rightW ht
  rcases State.branching_centres m.toMatch with ⟨a,b⟩|⟨a,b⟩
  · rw [central_eq a hs hu,central_eq b ht hv]
  rw [central_eq a hs hv,central_eq b ht hu,add_comm]

def joint (s t : Side) := zeroRows s + zeroRows t

lemma split_full (a : Bare s) (b : Bare t) :
    rows s+rows t=({centralRow s}+{centralRow t})+joint s t := by
  rw [rows,rows,child_pool a.2,child_pool b.2,joint,
      ←Multiset.singleton_add,←Multiset.singleton_add]
  ac_rfl

theorem N_eq (m : Aligned s t u v) (hs : Marked s) (ht : Marked t) :
    (joint s t).map RowRec.N = (joint u v).map RowRec.N := by
  have he := State.monic_rows m.toMatch
  rw [split_full m.a m.b,split_full m.c m.d,centres_known m hs ht] at he
  simp only [Multiset.map_add] at he
  exact add_left_cancel he

theorem labels_eq (m : Aligned s t u v) (hs : Marked s) (ht : Marked t) (p : ℕ) :
    (RowRec.group (joint s t) p).sum = (RowRec.group (joint u v) p).sum := by
  have he := all_totals m p
  rw [split_full m.a m.b,split_full m.c m.d,centres_known m hs ht] at he
  simp only [RowRec.group,Multiset.filter_add,Multiset.sum_add] at he
  exact add_left_cancel he

end D7.Pure
end

-- Original module D7.PureClasses
/-!
# Complete double-star families with no positive children

Membership in a family below is tested on the first tree alone. The
second tree is arbitrary. These results do not require that a side,
a terminal or its row be specified on the comparison tree.
-/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (group profile N)

lemma zero_row_pos {s : Side} {c : Row} (h : c ∈ zeroRows s) : 0<c.card := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma joint_pos {s t : Side} {c : Row} (h : c ∈ joint s t) : 0<c.card :=
  (Multiset.mem_add.mp h).elim zero_row_pos zero_row_pos

lemma small_group {A B : RowRec.Side} {p : ℕ} (pos : ∀ c ∈ A, 0<c.card)
    (hn : A.map N=B.map N) (sum : (group A p).sum=(group B p).sum)
    (small : (profile A).count p ≤ 2) : group A p = group B p := by
  have he := Inc.group_monic hn p
  have count := Inc.group_card_eq hn p
  rw [←RowRec.group_card] at small
  by_cases h : (group A p).card=0
  · rw [Multiset.card_eq_zero.mp h,Multiset.card_eq_zero.mp (count.symm.trans h)]
  by_cases one : (group A p).card=1
  · obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp one
    obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp (count.symm.trans one)
    rw [hc,hd] at sum ⊢
    simp only [Multiset.sum_singleton] at sum
    rw [sum]
  have two (W : RowRec.Side) (hw : W.card=2) : ∃ c d, W={c,d} := by
    obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero (show W≠0 by intro e; simp [e] at hw)
    obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem hc
    rw [hV,Multiset.card_cons] at hw
    obtain ⟨d,rfl⟩ := Multiset.card_eq_one.mp (show V.card=1 by omega)
    exact ⟨c,d,hV⟩
  obtain ⟨c,d,a⟩ := two (group A p) (by omega)
  obtain ⟨r,s,b⟩ := two (group B p) (by omega)
  have hc := Multiset.mem_filter.mp (show c ∈ group A p by rw [a]; simp)
  have hd := Multiset.mem_filter.mp (show d ∈ group A p by rw [a]; simp)
  rw [a,b] at he sum ⊢
  apply RowRec.two_rows (pos c hc.1) (hc.2.symm.trans hd.2)
  · simpa using sum
  simpa using he

def Thin (s t : Side) := ∀ p, (profile (joint s t)).count p ≤ 2
def MixedEqual (s t : Side) := widths s=widths t ∧ RowRec.nonconstant (zeroRows s)

variable {s t u v : Side}

lemma recover_thin (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : Thin s t) : joint s t=joint u v := by
  apply RowRec.groups_injective
  intro p
  exact small_group (fun _ e => joint_pos e) (N_eq m hs ht) (labels_eq m hs ht p) (h p)

lemma recover_equal (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : MixedEqual s t) : joint s t=joint u v := by
  have a : profile (zeroRows s)=profile (zeroRows t) := h.1
  have b : profile (zeroRows s)=profile (zeroRows u) := m.leftW
  have c : profile (zeroRows s)=profile (zeroRows v) := a.trans m.rightW
  have g := Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1
  have hsing (p : ℕ) (hp : (profile (zeroRows s)).count p=1) :
      group (joint s t) p=group (joint u v) p := by
    apply small_group (fun _ e => joint_pos e) (N_eq m hs ht) (labels_eq m hs ht p)
    rw [joint,RowRec.profile_add,Multiset.count_add,←a,hp]
  have hr := RowRec.equal_nonconstant a b c (widths_positive s) h.2 hsing g
  rcases hr with ⟨l,r⟩|⟨l,r⟩ <;> rw [joint,joint,l,r]
  exact add_comm _ _

lemma apply_joint (m : Aligned s t u v) (h : joint s t=joint u v) :
    allChildren s t=allChildren u v := by
  exact combine h (by rw [m.a.2,m.b.2,m.c.2,m.d.2])

structure Class (s t : Side) : Prop where
  branch : nu s t=2
  pure : positive s + positive t=0
  markA : Marked s
  markB : Marked t
  scope : Thin s t ∨ MixedEqual s t

theorem classified (m : Match s t u v) (h : Class s t) :
    allChildren s t=allChildren u v := by
  have step {x y : Side} (e : Aligned s t x y) : allChildren s t=allChildren x y := by
    apply apply_joint e
    exact h.scope.elim (recover_thin e h.markA h.markB) (recover_equal e h.markA h.markB)
  rcases align m h.branch h.pure with e|e
  · exact step e
  exact (step e).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem reconstruct (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (h : ∃ p : Geometry.Presentation G 2, Class p.s p.t) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact classified (observations hg hh hd e p q) hp

end D7.Pure
end

-- Original module D7.FlatJet
/-!
# Reading a uniform factor without implicit power-series roots

For A B = U V, the product (A−U)(A−V) is divisible by A.
The first nonzero jets inherit this divisibility. A primitive root of
the specialized uniform factor detects each proper jet, so they cannot
both occur.
-/

noncomputable section
open Polynomial
namespace D7.Circle
open RowRec

lemma first_divides {A B U V : Bi} {j l : ℕ} (prod : A*B=U*V)
    (ne : jet 0 A≠0) (u : Before j (A-U)) (v : Before l (A-V)) :
    jet 0 A ∣ jet j (A-U) * jet l (A-V) := by
  let S := (A+B)-(U+V)
  have e : A*S=(A-U)*(A-V) := by
    unfold S
    linear_combination prod
  have low : Before (j+l) S := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      have b : Before i S := fun k hk => ih k hk (hk.trans lt)
      have h := congrArg (jet i) e
      rw [jet_start b,jet_mul_lt u v lt] at h
      exact (mul_eq_zero.mp h).resolve_left ne
  refine ⟨jet (j+l) S,?_⟩
  rw [←jet_mul_eq u v,←e,jet_start low]

def Probe (z : ℕ → ℚ) (A : Side) := trim z (input z A)
def Flat (A : Side) (m p : ℕ) := profile A=Multiset.replicate m p

lemma base_flat {A : Side} {m p : ℕ} (h : Flat A m p) :
    base (profile A)=lin p^m := by
  rw [h,base,Multiset.map_replicate,product,Multiset.map_replicate,Multiset.prod_replicate]
  rfl

lemma flat_card {A : Side} {m p : ℕ} (h : Flat A m p) : A.card=m := by
  rw [←profile_card,h,Multiset.card_replicate]

lemma col_flat {L : Multiset ℕ} {m p k : ℕ} (h : L=Multiset.replicate m p) (hm : 0<m)
    (f : ℕ → ℚ) : column L k f=C (f p)*lin p^(m-k) := by
  have ht : L.toFinset={p} := by
    ext i
    rw [Multiset.mem_toFinset,h,Multiset.mem_replicate,Finset.mem_singleton]
    simp [hm.ne',eq_comm]
  have he : others L p=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    obtain ⟨hl,hne⟩ := Multiset.mem_filter.mp ha
    rw [h,Multiset.mem_replicate] at hl
    exact hne hl.2
  rw [column,ht,Finset.sum_singleton,kernel,he,h,Multiset.count_replicate_self]
  simp [base,product]

lemma eval_eq (p n : ℕ) (v : ℂ) :
    aeval v ((lin p)^n).divX * v=(v+p)^n-(p:ℂ)^n := by
  have h := congrArg (aeval v) (divX_mul_X_add (lin p^n))
  have e : (lin p ^ n).coeff 0=(p:ℚ)^n := by simp [lin,coeff_zero_eq_eval_zero]
  rw [e,D7.HomRules.map_add,D7.HomRules.map_mul,aeval_X,aeval_C,D7.HomRules.map_pow (algebraMap ℚ ℂ),
    map_natCast,D7.HomRules.map_pow (aeval v),lin,D7.HomRules.map_add,aeval_X,aeval_C,map_natCast] at h
  exact eq_sub_of_add_eq h

lemma evaluate_col (p n : ℕ) (a : ℚ) (v : ℂ) :
    aeval v (C a * (lin p)^n).divX * v=(a:ℂ)*((v+p)^n-(p:ℂ)^n) := by
  have h := congrArg (aeval v) (divX_mul_X_add (C a * lin p^n))
  have e : (C a * lin p ^ n).coeff 0=a*(p:ℚ)^n := by simp [lin,coeff_zero_eq_eval_zero]
  have j : algebraMap ℚ ℂ a=(a:ℂ) := by exact_mod_cast map_ratCast (algebraMap ℚ ℂ) a
  rw [e,D7.HomRules.map_add,D7.HomRules.map_mul,aeval_X,aeval_C,D7.HomRules.map_mul,j,
    D7.HomRules.map_pow (algebraMap ℚ ℂ),map_natCast,D7.HomRules.map_mul (aeval v),aeval_C,j,
    D7.HomRules.map_pow (aeval v),lin,D7.HomRules.map_add,aeval_X,aeval_C,map_natCast] at h
  simp only [lin,map_natCast] at h ⊢
  linear_combination h

variable {A B U V : Side} {m p : ℕ} {z : ℕ → ℚ} {ζ : ℂ}

def point (p : ℕ) (ζ : ℂ) : ℂ := (p:ℂ)*(ζ-1)

lemma at_base (ha : Flat A m p) (hm : 2≤m) (hp : 0<p) (hz : IsPrimitiveRoot ζ m)
    (z : ℕ → ℚ) : aeval (point p ζ) (jet 0 (Probe z A))=0 := by
  have h : point p ζ≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (sub_ne_zero.mpr (hz.ne_one hm))
  rw [Probe,trim_base,base_flat ha]
  apply mul_right_cancel₀ h
  rw [eval_eq,show point p ζ+(p:ℂ)=p*ζ by unfold point; ring,mul_pow,hz.pow_eq_one]
  ring

lemma lead_column (ha : Flat A m p) (hm : 2≤m) (hp : 0<p) (hz : IsPrimitiveRoot ζ m)
    (hu : Flat U m p) {k : ℕ} (hk : k<m) (hf : First z A U k) :
    aeval (point p ζ) (jet k (Probe z A - Probe z U))≠0 := by
  have same : profile A=profile U := ha.trans hu.symm
  have he : column (profile A) k (entries z A U k)≠0 := actual_lead_ne same hf
  rw [col_flat ha (by omega)] at he
  have hn : entries z A U k p≠0 := by intro h; simp [h] at he
  rw [Probe,Probe,←trim_sub,trim_first _ (jet_before same hf.2.1),
      normalized_jet same hf.1 hf.2.1,col_flat ha (by omega)]
  intro h
  have e := evaluate_col p (m-k) (entries z A U k p) (point p ζ)
  rw [h,zero_mul,show point p ζ+(p:ℂ)=p*ζ by unfold point; ring,mul_pow,←mul_sub_one] at e
  have hk' := hf.1
  exact mul_ne_zero (Rat.cast_ne_zero.mpr hn) (mul_ne_zero (pow_ne_zero _
    (Nat.cast_ne_zero.mpr hp.ne')) (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt
    (by omega) (by omega)))) e.symm

end D7.Circle
end

-- Original module D7.FlatSelect
/-! # A common line for two differences of the row invariant -/

noncomputable section
open Polynomial
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m n p q : ℕ} {z : ℕ → ℚ} {ζ : ℂ}

lemma bad_index (ne : G labels A ≠ G labels U) :
    ∃ i, (G labels A).coeff i ≠ (G labels U).coeff i := by
  by_contra! e
  apply ne
  ext1
  exact Finsupp.ext e

lemma choose_line (u : G labels A ≠ G labels U) (v : G labels A ≠ G labels V) :
    ∃ x : ℕ → ℚ, G x A≠G x U ∧ G x A≠G x V := by
  obtain ⟨i,hi⟩ := bad_index u
  obtain ⟨k,hk⟩ := bad_index v
  by_contra! all
  apply mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hk)
  apply MvPolynomial.funext
  intro x
  have e : (MvPolynomial.eval x) ∘ labels = x := funext fun _ => MvPolynomial.eval_X _
  rw [D7.HomRules.map_zero,D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_sub,
    ←coeff_map,←coeff_map,←coeff_map,←coeff_map,specialize_G,specialize_G,specialize_G,e]
  by_cases h : G x A=G x U
  · rw [h,sub_self,zero_mul]
  rw [all x h,sub_self,mul_zero]

def shift (x : ℕ → ℚ) (i : ℕ) := x i-1

lemma least_difference {x : ℕ → ℚ} (same : profile A=profile U) (ne : G x A≠G x U) :
    ∃ k, k<A.card ∧ First (shift x) A U k := by
  classical
  have hx : ∃ k, k<A.card ∧ 0<k ∧ ∃ p, change (shift x) A U k p≠0 := by
    by_contra! h
    have low : earlier (shift x) A U A.card := fun k hk hl => h k hl hk
    have he : (evalRingHom (1:ℚ)) ∘ direction (shift x)=x := by
      funext i
      change eval 1 (direction (shift x) i)=_
      simp [direction,displacement,eval_mul,shift]
    have hs := congrArg (Polynomial.map (evalRingHom 1)) (G_from_jets same low)
    rw [specialize_G,specialize_G,he] at hs
    exact ne hs
  obtain ⟨lt,pos,seen⟩ := Nat.find_spec hx
  refine ⟨Nat.find hx,lt,pos,?_,seen⟩
  intro i hi il p
  by_contra hn
  exact Nat.find_min hx il ⟨il.trans lt,hi,p,hn⟩

def Detect (z : ℕ → ℚ) (w : ℂ) (A U : Side) :=
  ∃ k, Before k (Probe z A-Probe z U) ∧ aeval w (jet k (Probe z A-Probe z U))≠0

lemma detection (ha : Flat A m p) (hu : Flat U m p) (hm : 2≤m) (hp : 0<p)
    (hz : IsPrimitiveRoot ζ m) {x : ℕ → ℚ} (ne : G x A≠G x U) :
    Detect (shift x) (point p ζ) A U := by
  have same : profile A=profile U := ha.trans hu.symm
  obtain ⟨k,lt,hk⟩ := least_difference same ne
  rw [flat_card ha] at lt
  refine ⟨k,?_,lead_column ha hm hp hz hu lt hk⟩
  rw [Probe,Probe,←trim_sub]
  exact trim_before _ (jet_before same hk.2.1)

lemma exclusive (ha : Flat A m p) (hm : 2≤m) (hp : 0<p) (hz : IsPrimitiveRoot ζ m)
    (eq : G labels A * G labels B = G labels U * G labels V)
    (u : Detect z (point p ζ) A U) (v : Detect z (point p ζ) A V) : False := by
  obtain ⟨j,u,hu⟩ := u
  obtain ⟨l,v,hv⟩ := v
  have hn : jet 0 (Probe z A)≠0 := by
    rw [Probe,trim_base]
    exact base_trim_ne (by rw [profile_card,flat_card ha]; omega)
  obtain ⟨r,hr⟩ := first_divides (A:=Probe z A) (trim_product z eq) hn u v
  have e := congrArg (aeval (point p ζ)) hr
  rw [D7.HomRules.map_mul,D7.HomRules.map_mul,at_base ha hm hp hz,zero_mul] at e
  exact mul_ne_zero hu hv e

theorem same_factors (ha : Flat A m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A * G labels B = G labels U * G labels V) :
    (G labels A=G labels U ∧ G labels B=G labels V) ∨
    (G labels A=G labels V ∧ G labels B=G labels U) := by
  have hn := G_nonzero (A:=A) (by rw [flat_card ha]; omega)
  by_cases u : G labels A=G labels U
  · rw [←u] at eq
    exact Or.inl ⟨u,mul_left_cancel₀ hn eq⟩
  by_cases v : G labels A=G labels V
  · rw [←v,mul_comm (G labels U)] at eq
    exact Or.inr ⟨v,mul_left_cancel₀ hn eq⟩
  obtain ⟨x,a,b⟩ := choose_line u v
  have hz := Complex.isPrimitiveRoot_exp m (show m≠0 by omega)
  exact False.elim (exclusive ha hm hp hz eq (detection ha hu hm hp hz a)
    (detection ha hv hm hp hz b))

end D7.Circle
end

-- Original module D7.FlatSeparate
/-! # Separating constant profiles of different lengths or radii -/
noncomputable section
open Polynomial Complex
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m n p q : ℕ} {z : ℕ → ℚ} {ζ w : ℂ}

lemma hits_circle (n : ℕ) (hn : 0<n) (h : (w+(q:ℂ))^n=(q:ℂ)^n) :
    normSq (w+(q:ℝ)) = (q:ℝ)^2 := by
  have e := congrArg normSq h
  rw [D7.HomRules.map_pow, D7.HomRules.map_pow, normSq_natCast, ←pow_two] at e
  rw [ofReal_natCast]
  exact (pow_left_inj₀ (normSq_nonneg _) (sq_nonneg _) hn.ne').mp e

lemma different_base (hm : 2≤m) (hp : 0<p) (hn : 0<n) (hq : 0<q)
    (hz : IsPrimitiveRoot ζ m) (hd : p≠q ∨ n<m) :
    (point p ζ+(q:ℂ))^n ≠ (q:ℂ)^n := by
  intro e
  have ee : point p ζ+(p:ℂ) = (p:ℂ)*ζ := by unfold point; ring
  have r : (point p ζ+(p:ℂ))^m=(p:ℂ)^m := by rw [ee,mul_pow,hz.pow_eq_one,mul_one]
  have s := Radii.ratio (by exact_mod_cast hp : 0<(p:ℝ)) (by exact_mod_cast hq : 0<(q:ℝ))
    (hits_circle m (by omega) r)
  rw [hits_circle n hn e,div_self (by positivity)] at s
  have h0 : point p ζ≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (sub_ne_zero.mpr (hz.ne_one hm))
  have he := (mul_eq_zero.mp (add_eq_left.mp s)).resolve_right (normSq_pos.mpr h0).ne'
  have hq' : (p:ℝ)-(q:ℝ)=0 :=
    (div_eq_zero_iff.mp he).resolve_right (by positivity)
  have t : p=q := by exact_mod_cast sub_eq_zero.mp hq'
  have lt := hd.resolve_left (not_ne_iff.mpr t)
  subst q
  rw [ee,mul_pow] at e
  exact hz.pow_ne_one_of_pos_of_lt hn.ne' lt
    (mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne')) (e.trans (mul_one _).symm))

lemma detect_zero (ha : Flat A m p) (hv : Flat V n q)
    (hm : 2≤m) (hp : 0<p) (hn : 0<n) (hq : 0<q)
    (hz : IsPrimitiveRoot ζ m) (hd : p≠q ∨ n<m) :
    Detect z (point p ζ) A V := by
  refine ⟨0,fun _ h => by omega,?_⟩
  rw [jet_sub,D7.HomRules.map_sub,at_base ha hm hp hz,zero_sub,neg_ne_zero,
    Probe,trim_base,base_flat hv]
  intro e
  have h := eval_eq q n (point p ζ)
  rw [e,zero_mul] at h
  exact different_base hm hp hn hq hz hd (sub_eq_zero.mp h.symm)

theorem separate (ha : Flat A m p) (hu : Flat U m p) (hv : Flat V n q)
    (hm : 2≤m) (hp : 0<p) (hn : 0<n) (hq : 0<q) (hd : p≠q ∨ n<m)
    (eq : G labels A * G labels B = G labels U * G labels V) :
    G labels A=G labels U ∧ G labels B=G labels V := by
  have h : G labels A=G labels U := by
    by_contra ne
    obtain ⟨x,a,_⟩ := choose_line ne ne
    have hz := isPrimitiveRoot_exp m (show m≠0 by omega)
    exact exclusive ha hm hp hz eq (detection ha hu hm hp hz a) (detect_zero ha hv hm hp hn hq hz hd)
  rw [←h] at eq
  exact ⟨h,mul_left_cancel₀ (G_nonzero (by rw [flat_card ha]; omega)) eq⟩

end D7.Circle
end

-- Original module D7.FlatRecover
/-! # Assigning deleted-constant rows to the separated factors -/
noncomputable section
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m n p q : ℕ}

lemma width_of {c : Row} (ha : Flat A m p) (hc : c ∈ A) : c.card=p := by
  have h : c.card ∈ profile A := Multiset.mem_map_of_mem _ hc
  rw [ha,Multiset.mem_replicate] at h
  exact h.2

lemma miss (ha : Flat A m p) (hu : Flat U m p) (hm : 2≤m) (hp : 0<p)
    (eq : G labels A=G labels U) (ne : A≠U)
    (hn : (A+B).map N=(U+V).map N) : A.map N≤V.map N := by
  classical
  rw [Multiset.map_add,Multiset.map_add] at hn
  apply Multiset.le_iff_count.mpr
  intro f
  by_cases h : f ∈ A.map N
  · have e : f ∉ U.map N := by
      intro k
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp k
      have b := width_of ha hc
      have r := width_of hu hd
      exact ne (Lock.overlap hc hd (fun _ t => (width_of ha t).trans_le b.ge)
        (fun _ t => (width_of hu t).trans_le r.ge) (b.trans r.symm) (hp.trans_eq b.symm)
        ((flat_card ha).trans (flat_card hu).symm) (hm.trans_eq (flat_card ha).symm) eq he.symm)
    have hi := congrArg (Multiset.count f) hn
    rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr e] at hi
    omega
  rw [Multiset.count_eq_zero.mpr h]
  exact Nat.zero_le _

lemma identifies (ha : Flat A m p) (hu : Flat U m p) (hv : Flat V n q) (hm : 2≤m)
    (hp : 0<p) (hd : p≠q ∨ n<m) (eq : G labels A=G labels U)
    (hn : (A+B).map N=(U+V).map N) : A=U := by
  by_contra neq
  have h := miss ha hu hm hp eq neq hn
  have k := Multiset.card_le_card h
  rw [Multiset.card_map,Multiset.card_map,flat_card ha,flat_card hv] at k
  have e := hd.resolve_right (not_lt.mpr k)
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0<A.card by rw [flat_card ha]; omega))
  obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp
    (Multiset.mem_of_le h (Multiset.mem_map_of_mem N hc))
  have r := congrArg Polynomial.natDegree he
  rw [Inc.monic_size,Inc.monic_size,width_of ha hc,width_of hv hd] at r
  exact e r.symm

lemma fixed_rest (hb : Flat B n q) (hv : Flat V n q) (hn : 0<n) (hq : 0<q)
    (eq : G labels B=G labels V) (hN : B.map N=V.map N) (hs : B.sum=V.sum) : B=V := by
  by_cases l : n=1
  · obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp ((flat_card hb).trans l)
    obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp ((flat_card hv).trans l)
    rw [hc,hd,Multiset.sum_singleton,Multiset.sum_singleton] at hs
    rw [hc,hd,hs]
  apply identifies (B:=0) (V:=0) (n:=0) (q:=q) hb hv _ (by omega) hq (.inr hn) eq
  · simpa
  simp [Flat,profile]

lemma own_group (ha : Flat A m p) : group A p=A := by
  apply Multiset.filter_eq_self.mpr
  exact fun _ h => (width_of ha h).symm

theorem different (ha : Flat A m p) (hb : Flat B n q)
    (hu : Flat U m p) (hv : Flat V n q) (hm : 2≤m) (hp : 0<p)
    (hn : 0<n) (hq : 0<q) (hd : p≠q ∨ n<m)
    (prod : G labels A*G labels B=G labels U*G labels V)
    (hN : (A+B).map N=(U+V).map N) (hs : (group (A+B) q).sum=(group (U+V) q).sum) : A=U ∧ B=V := by
  obtain ⟨a,b⟩ := separate ha hu hv hm hp hn hq hd prod
  have he := identifies ha hu hv hm hp hd a hN
  subst U
  rw [Multiset.map_add,Multiset.map_add] at hN
  rw [group,group,Multiset.filter_add,Multiset.filter_add] at hs
  change (group A q + group B q).sum=(group A q + group V q).sum at hs
  rw [own_group hb,own_group hv,Multiset.sum_add,Multiset.sum_add] at hs
  exact ⟨rfl,fixed_rest hb hv hn hq b (add_left_cancel hN) (add_left_cancel hs)⟩

end D7.Circle
end

-- Original module D7.Separated
/-!
# What an unequal-profile comparison still has to rule out

The full monic data imply the weak moment input. If one factor has
already separated then both actual multisets are recovered. If neither
side is nonconstant, the factor separation itself is automatic.
-/
noncomputable section
namespace D7.Circle
open RowRec

variable {A B U V : Side}

lemma uniform_of (ha : 0<A.card) (pos : ∀ p ∈ profile A, 0<p) (h : ¬nonconstant A) :
    ∃ p, 0<p ∧ Flat A A.card p := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0<(profile A).card by rw [profile_card];exact ha))
  refine ⟨p,pos p hp,Multiset.eq_replicate.mpr ⟨profile_card A,?_⟩⟩
  intro q hq
  by_contra e
  exact h ⟨q,hq,p,hp,e⟩

lemma recover_one (same : profile A=profile U) (ha : 0<A.card)
    (pos : ∀ p ∈ profile A, 0<p) (eq : G labels A=G labels U)
    (agg : ∀ p, (group A p).sum=(group U p).sum) (hn : A.map N=U.map N) : A=U := by
  by_cases h : nonconstant A
  · exact formal_nonconstant same h eq agg
  obtain ⟨p,hp,f⟩ := uniform_of ha pos h
  have g : Flat U A.card p := same.symm.trans f
  exact fixed_rest f g ha hp eq hn (by rw [←own_group f,←own_group g];exact agg p)

lemma both_flat (e : DifferentData A B U V) (a : ¬nonconstant A)
    (b : ¬nonconstant B) (hn : (A+B).map N=(U+V).map N) : A=U ∧ B=V := by
  have lo := e.nonempty
  have le := e.ordered
  have hi := lo.trans_le le
  obtain ⟨p,hp,f⟩ := uniform_of lo e.positiveA a
  obtain ⟨q,hq,g⟩ := uniform_of hi e.positiveB b
  have fu : Flat U A.card p := e.left.symm.trans f
  have gv : Flat V B.card q := e.right.symm.trans g
  by_cases h : 2≤B.card
  · have hd : q≠p ∨ A.card<B.card := by
      by_contra! bad
      have c := le_antisymm le bad.2
      exact e.distinct (f.trans (by rw [c,←bad.1]; exact g.symm))
    have prod := e.productEq
    rw [mul_comm,mul_comm (G labels U)] at prod
    rw [add_comm A,add_comm U] at hn
    have sum : (group (B+A) p).sum=(group (V+U) p).sum := by
      rw [group_add,group_add,Multiset.sum_add,Multiset.sum_add,e.labelsA,e.labelsB]
    exact (different g f gv fu h hq lo hp hd prod hn sum).symm
  have single {W X : Side} {r : ℕ} (w : Flat W 1 r) (x : Flat X 1 r)
      (hs : (group W r).sum=(group X r).sum) : W=X := by
    rw [own_group w,own_group x] at hs
    obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp (flat_card w)
    obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp (flat_card x)
    rw [hc,hd,Multiset.sum_singleton,Multiset.sum_singleton] at hs
    rw [hc,hd,hs]
  rw [show A.card=1 by omega] at f fu
  rw [show B.card=1 by omega] at g gv
  exact ⟨single f fu (e.labelsA p),single g gv (e.labelsB q)⟩

lemma given_factors (e : DifferentData A B U V) (hn : (A+B).map N=(U+V).map N)
    (eq : G labels A=G labels U ∧ G labels B=G labels V) : A=U ∧ B=V := by
  have hh := e.nonempty.trans_le e.ordered
  by_cases a : nonconstant A
  · have step := formal_nonconstant e.left a eq.1 e.labelsA
    rw [Multiset.map_add,Multiset.map_add,step] at hn
    exact ⟨step,recover_one e.right hh e.positiveB eq.2 e.labelsB (add_left_cancel hn)⟩
  by_cases b : nonconstant B
  · have step := formal_nonconstant e.right b eq.2 e.labelsB
    rw [Multiset.map_add,Multiset.map_add,step] at hn
    exact ⟨recover_one e.left e.nonempty e.positiveA eq.1 e.labelsA (add_right_cancel hn),step⟩
  exact both_flat e a b hn

lemma weak_from_N (hn : A.map N=U.map N) : Weak A U := by
  refine ⟨fun p _ => Inc.group_monic hn p,?_⟩
  have test : reciprocal∈tests 2 := by
    simpa [reciprocalPower,show (1:ℕ)<2 by decide, show
      reciprocalPower 1=reciprocal by funext i; simp [reciprocalPower]] using
      (test_power (p:=2) (i:=1) (by decide))
  have r := records_test (p:=2) (fun _ h => (Multiset.mem_filter.mp h).2.symm)
    (fun _ h => (Multiset.mem_filter.mp h).2.symm) (Inc.group_monic hn 2) test
  rw [rowMoment,rowMoment,r]

theorem remaining (e : DifferentData A B U V) (hn : (A+B).map N=(U+V).map N) :
    A=U ∧ B=V ∨ ((nonconstant A ∨ nonconstant B) ∧
      ∃ h, (h=2 ∨ h=3 ∨ h=4) ∧ ChangeOrder A B U V h) := by
  by_cases h : nonconstant A ∨ nonconstant B
  · rcases e.low_alternative (weak_from_N hn) with he|he
    · exact Or.inl (given_factors e hn he)
    exact Or.inr ⟨h,he⟩
  simp only [not_or] at h
  exact Or.inl (both_flat e h.1 h.2 hn)

end D7.Circle
end

-- Original module D7.PureDifferent
/-! # Directly attaching the unequal-profile obstruction to the graph data -/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (profile nonconstant DifferentData ChangeOrder)

variable {s t u v : Side}

lemma to_zero (m : Aligned s t u v) : Zero.Aligned s t u v :=
  ⟨⟨m.a.1,m.b.1⟩,⟨m.c.1,m.d.1⟩,m.ds,m.dt,m.leftW,m.rightW⟩

lemma reverse (m : Aligned s t u v) : Aligned t s v u :=
  ⟨Zero.exchange_left (Zero.exchange_right m.toMatch),m.b,m.a,m.d,m.c,
    m.dt,m.ds,m.rightW,m.leftW⟩

lemma inputs (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (pos : 0<(zeroRows s).card)
    (le : (zeroRows s).card≤(zeroRows t).card) :
    DifferentData (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v) := by
  obtain ⟨_,_,l,r⟩ := Zero.split_no_positive m.toMatch (to_zero m) (.inr h)
    (labels_eq m hs ht) (by rw [m.a.2,m.b.2,zero_add])
  exact ⟨m.leftW,m.rightW,h,widths_positive s,widths_positive t,pos,le,l,r,
    Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1⟩

def Risks (s t : Side) (p : ℕ) :=
  2≤p ∧ (3≤(widths s).count p ∨ (2≤(widths s).count p ∧ 2≤(widths t).count p))

structure Obstruction (s t u v : Side) (h : ℕ) : Prop where
  data : DifferentData (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v)
  unsigned : RowRec.Weak (joint s t) (joint u v)
  irregular : nonconstant (zeroRows s) ∨ nonconstant (zeroRows t)
  order : h=2 ∨ h=3 ∨ h=4
  change : ChangeOrder (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v) h
  risk : ∃ p, Risks s t p

theorem distinct_reduction (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (pos : 0<(zeroRows s).card)
    (le : (zeroRows s).card≤(zeroRows t).card) :
    (zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v) ∨
      ∃ k, Obstruction s t u v k := by
  have e := inputs m hs ht h pos le
  have hn := N_eq m hs ht
  rcases Circle.remaining e hn with done|⟨ir,k,hk,o⟩
  · exact Or.inl done
  have w := Circle.weak_from_N hn
  refine Or.inr ⟨k,e,w,ir,hk,o,?_⟩
  have f := e.family o
  obtain ⟨p,hp⟩ := f.moving_left
  refine ⟨p,(RowRec.activated o.lower e.positiveA o.lowA hp).1,?_⟩
  by_cases b : k≤(widths t).count p
  · exact Or.inr ⟨o.lower.trans (RowRec.moving_cost (fun z => (f.valid z).left) hp),o.lower.trans b⟩
  have same := RowRec.short_group e.right o.lowB (lt_of_not_ge b)
  exact Or.inl (Nat.succ_le_of_lt (o.lower.trans_lt
    (RowRec.isolated o.lower e.positiveA e.left o.lowA w same hp).1))

def Low (s t : Side) :=
  (zeroRows s).card≤2 ∨ (¬nonconstant (zeroRows s) ∧ ¬nonconstant (zeroRows t)) ∨
    (∀ p, ¬Risks s t p)

theorem distinct_low (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (pos : 0<(zeroRows s).card)
    (le : (zeroRows s).card≤(zeroRows t).card) (lo : Low s t) :
    allChildren s t=allChildren u v := by
  rcases distinct_reduction m hs ht h pos le with ⟨a,b⟩|⟨k,r⟩
  · exact apply_joint m (by rw [joint,joint,a,b])
  exfalso
  rcases lo with small|⟨na,nb⟩|low
  · exact r.change.upper.not_ge (small.trans r.change.lower)
  · exact r.irregular.elim na nb
  obtain ⟨p,hp⟩ := r.risk
  exact low p hp

end D7.Pure
end

-- Original module D7.FlatShared
/-! # Constant equal profiles with a common deleted-constant record -/
noncomputable section
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m p : ℕ}

def Shared (A B : Side) := ∃ f, f∈A.map N ∧ f∈B.map N

lemma disjoint (ha : Flat A m p) (hu : Flat U m p) (hm : 2≤m) (hp : 0<p)
    (eq : G labels A=G labels U) (ne : A≠U) : ¬Shared A U := by
  rintro ⟨f,h,k⟩
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp k
  have b := width_of ha hc
  have r := width_of hu hd
  exact ne (Lock.overlap hc hd (fun _ t => (width_of ha t).trans_le b.ge)
    (fun _ t => (width_of hu t).trans_le r.ge) (b.trans r.symm) (hp.trans_eq b.symm)
    ((flat_card ha).trans (flat_card hu).symm) (hm.trans_eq (flat_card ha).symm) eq he.symm)

lemma aligned_flat (ha : Flat A m p) (hb : Flat B m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (hn : (A+B).map N=(U+V).map N) :
    A=U ∧ B=V ∨ (A.map N=V.map N ∧ B.map N=U.map N ∧ ¬Shared A B) := by
  by_cases a : A=U
  · rw [Multiset.map_add,Multiset.map_add,a] at hn
    exact Or.inl ⟨a,fixed_rest hb hv (by omega) hp eq.2 (add_left_cancel hn)
      (Lock.sum_of_G ((flat_card hb).trans (flat_card hv).symm)
        (hm.trans_eq (flat_card hb).symm) eq.2)⟩
  have hv' := Multiset.eq_of_le_of_card_le (miss ha hu hm hp eq.1 a hn)
    (by rw [Multiset.card_map,Multiset.card_map,flat_card ha,flat_card hv])
  rw [Multiset.map_add,Multiset.map_add,hv',add_comm (U.map N)] at hn
  have hu' := add_left_cancel hn
  refine Or.inr ⟨hv',hu',?_⟩
  rintro ⟨f,r,s⟩
  rw [hu'] at s
  exact disjoint ha hu hm hp eq.1 a ⟨f,r,s⟩

theorem shared_flat (ha : Flat A m p) (hb : Flat B m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A*G labels B=G labels U*G labels V)
    (hn : (A+B).map N=(U+V).map N) (sh : Shared A B) : A+B=U+V := by
  rcases same_factors ha hu hv hm hp eq with left|right
  · obtain ⟨l,r⟩ := (aligned_flat ha hb hu hv hm hp left hn).resolve_right (fun x => x.2.2 sh)
    rw [l,r]
  rw [add_comm U V] at hn ⊢
  obtain ⟨l,r⟩ := (aligned_flat ha hb hv hu hm hp right hn).resolve_right (fun x => x.2.2 sh)
  rw [l,r]

end D7.Circle
end

-- Original module D7.PureExpanded
/-! # Larger unbounded families for the finite-graph theorem -/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (profile nonconstant)

def Admissible (s t : Side) :=
  Thin s t ∨
  (widths s=widths t ∧ (nonconstant (zeroRows s) ∨
    Circle.Shared (zeroRows s) (zeroRows t))) ∨
  (widths s≠widths t ∧
    (((zeroRows s).card≤(zeroRows t).card ∧ Low s t) ∨
      ((zeroRows t).card≤(zeroRows s).card ∧ Low t s)))

structure Extended (s t : Side) : Prop where
  branch : nu s t=2
  pure : positive s + positive t=0
  markA : Marked s
  markB : Marked t
  scope : Admissible s t

variable {s t u v : Side}

lemma shared_recovery (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (eq : widths s=widths t) (a : 0<(zeroRows s).card)
    (sh : Circle.Shared (zeroRows s) (zeroRows t)) : joint s t=joint u v := by
  by_cases irr : nonconstant (zeroRows s)
  · exact recover_equal m hs ht ⟨eq,irr⟩
  by_cases h : 2≤(zeroRows s).card
  · obtain ⟨p,hp,f⟩ := Circle.uniform_of a (widths_positive s) irr
    have b : Circle.Flat (zeroRows t) (zeroRows s).card p := eq.symm.trans f
    have c : Circle.Flat (zeroRows u) (zeroRows s).card p := m.leftW.symm.trans f
    have d : Circle.Flat (zeroRows v) (zeroRows s).card p := m.rightW.symm.trans b
    exact Circle.shared_flat f b c d h hp
      (Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1)
      (N_eq m hs ht) sh
  apply recover_thin m hs ht
  intro p
  have le := Multiset.count_le_card p (profile (joint s t))
  have b : (zeroRows s).card=(zeroRows t).card := by
    rw [←RowRec.profile_card,←RowRec.profile_card (zeroRows t)]
    exact congrArg Multiset.card eq
  apply le.trans
  rw [RowRec.profile_card,joint,Multiset.card_add]
  omega

lemma enough (m : Aligned s t u v) (h : Extended s t) : allChildren s t=allChildren u v := by
  have a := (nu_two s t).mp h.branch
  have b : 0<(zeroRows s).card := Multiset.card_pos.mpr (fun e => a.2.2.1 (by simp [widths,e]))
  have c : 0<(zeroRows t).card := Multiset.card_pos.mpr (fun e => a.2.2.2 (by simp [widths,e]))
  rcases h.scope with thin|⟨eq,r|r⟩|⟨ne,⟨le,lo⟩|⟨le,lo⟩⟩
  · exact apply_joint m (recover_thin m h.markA h.markB thin)
  · exact apply_joint m (recover_equal m h.markA h.markB ⟨eq,r⟩)
  · exact apply_joint m (shared_recovery m h.markA h.markB eq b r)
  · exact distinct_low m h.markA h.markB ne b le lo
  have e := distinct_low (reverse m) h.markB h.markA ne.symm c le lo
  exact (add_comm _ _).trans (e.trans (add_comm _ _))

theorem extended_match (m : Match s t u v) (h : Extended s t) :
    allChildren s t=allChildren u v := by
  rcases align m h.branch h.pure with e|e
  · exact enough e h
  exact (enough e h).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem extended (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (h : ∃ p : Geometry.Presentation G 2, Extended p.s p.t) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact extended_match (observations hg hh hd e p q) hp

end D7.Pure
end

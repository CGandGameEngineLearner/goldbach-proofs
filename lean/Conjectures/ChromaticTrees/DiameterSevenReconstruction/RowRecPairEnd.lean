import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecSame

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecFront
/-!
# First Laurent exponent of a marked layer

Read exponents in increasing index order. The additive projection is
used so that a zero proposed coefficient also records a strict bound.
Only translation by a monomial is needed.
-/

noncomputable section
namespace D7.RowRec
open Pole (atVec basis expo)
open scoped Classical

def Front (p : Pole.Laurent) (v : Pole.Vector) (q : ℚ) : Prop :=
  atVec v p=q ∧ ∀ w : Pole.Vector, toLex w<toLex v → atVec w p=0

lemma lex_lt {v w : Pole.Vector} :
    toLex v<toLex w ↔ ∃ i, (∀ j, j < i → v j=w j) ∧ v i<w i := Iff.rfl

lemma at_shift (v w : Pole.Vector) (p : Pole.Laurent) :
    atVec w (Pole.unit v*p)=atVec (w-v) p := by
  induction p using AddMonoidAlgebra.induction_on with
  | of u =>
    change atVec w (Pole.unit v*Pole.unit u)=atVec (w-v) (Pole.unit u)
    rw [Pole.plus,Pole.at_unit,Pole.at_unit,eq_sub_iff_add_eq,add_comm v]
  | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [mul_smul_comm,map_rat_smul,map_rat_smul,ha]

lemma unit_front (v : Pole.Vector) : Front (Pole.unit v) v 1 := by
  refine ⟨by rw [Pole.at_unit,ite_eq_left rfl],?_⟩
  intro w lt
  rw [Pole.at_unit,ite_eq_right (by rintro rfl;exact lt.ne rfl)]

variable {p q : Pole.Laurent} {v w : Pole.Vector} {a b : ℚ}

lemma Front.earlier (h : Front p v a) (lt : toLex w<toLex v) : Front p w 0 :=
  ⟨h.2 _ lt,fun _ e => h.2 _ (e.trans lt)⟩

lemma Front.shift (h : Front p v a) (u : Pole.Vector) :
    Front (Pole.unit u*p) (u+v) a := by
  refine ⟨by rw [at_shift,add_sub_cancel_left,h.1],?_⟩
  intro m lt
  rw [at_shift]
  apply h.2
  rwa [toLex_sub,sub_lt_iff_lt_add,add_comm,←toLex_add]

lemma Front.sub (h : Front p v a) (r : Front q v b) : Front (p-q) v (a-b) := by
  refine ⟨by rw [map_sub,h.1,r.1],?_⟩
  intro m lt
  rw [map_sub,h.2 _ lt,r.2 _ lt,sub_self]

def rootFront (h : ℕ) (L : Row) := -basis h+expo h L L

def firstShift (h d : ℕ) (L : Row) := rootFront h L+basis (h+d)

lemma earlier_raw {h d : ℕ} (hd : 0<d) {L : Row} (hl : Pole.valid L) (ne : L≠0) :
    toLex (firstShift h d L)<toLex (Pole.topExp h d L) := by
  refine lex_lt.mpr ⟨h,?_,?_⟩
  · intro i hi
    simp only [firstShift,rootFront,Pole.topExp,expo,Pole.denom,Pi.add_apply,Pole.shift_count,
      ite_eq_right (not_le.mpr hi),ite_eq_right hi.ne,basis]
    split_ifs <;> omega
  have hp := Multiset.card_pos.mpr ne
  simp only [firstShift,rootFront,Pole.topExp,Pole.denom,Pi.add_apply,Pole.top_root _ _ hl,basis]
  split_ifs <;> omega

lemma earlier_block {h : ℕ} {L : Row} (hl : Pole.valid L) (len : 1<L.card) :
    toLex (expo h L L)<toLex (expo h L {L.sum}) := by
  refine lex_lt.mpr ⟨h,?_,?_⟩
  · intro i hi
    simp only [expo,Pole.shift_count,ite_eq_right (not_le.mpr hi),ite_eq_right hi.ne]
  have hpos := Pole.pos_single hl (by omega)
  rw [Pole.top_root _ _ hl,Pole.top_root _ _ hpos,Multiset.card_singleton]
  omega

def singletonFactor : ℕ → ℚ
  | 0 => 1
  | j+1 => -((j:ℚ)+1)*singletonFactor j

lemma singletonFactor_ne (j : ℕ) : singletonFactor j≠0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih => rw [singletonFactor];exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) ih

end D7.RowRec
end

-- Original module D7.RowRecFrontRec
/-!
# A common convolution argument for one or two marked factors

Every nonsingleton first block has strictly larger exponent. The
singleton choices are counted by positions in the antidiagonal.
-/

noncomputable section
namespace D7.RowRec
open Pole (atVec basis expo)
open scoped Classical

variable {h d : ℕ} {L A B : Row} {u : Pole.Vector} {p : Pole.Laurent} {q : ℚ}

lemma split_front (eq : A+B=L) :
    firstShift h d L+u=expo h A A+(firstShift h d B+u) := by
  subst L
  rw [firstShift,firstShift,rootFront,rootFront,Pole.exp_add]
  abel

lemma block_front (eq : A+B=L) (ne : A≠0) (v : Pole.valid A)
    (first : Front p (firstShift h d B+u) q) :
    Front (Pole.block h A*p) (firstShift h d L+u) (if A.card=1 then q else 0) := by
  rw [split_front eq]
  by_cases a : A.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp a
    rw [ite_eq_left a,Pole.block,Pole.term,Multiset.sum_singleton]
    exact first.shift _
  have lt := earlier_block (h:=h) v (by have := Multiset.card_pos.mpr ne;omega)
  rw [ite_eq_right a,Pole.block,Pole.term]
  apply (first.shift (expo h A {A.sum})).earlier
  simpa only [toLex_add,add_lt_add_iff_right] using lt

lemma parts_front (L : Row) (F : Row × Row → Pole.Laurent) (v : Pole.Vector) (a : ℚ)
    (e : ∀ p∈Pole.only L, Front (F p) v (if p.1.card=1 then a else 0)) :
    Front (((Pole.only L).map F).sum) v (L.card*a) := by
  constructor
  · rw [map_multiset_sum,Multiset.map_map]
    exact Pole.restricted_sum L _ a fun p hp => (e p hp).1
  intro w lt
  rw [map_multiset_sum,Multiset.map_map]
  apply Multiset.sum_eq_zero
  intro c hc
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hc
  exact (e p hp).2 w lt

lemma mark_recursion (f g : Row → Pole.Laurent)
    (rest : ∀ T, f T=g T-((Pole.only T).map fun p => Pole.block h p.1*f p.2).sum)
    (empty : Front (g 0) (firstShift h d 0+u) q)
    (later : ∀ T, Pole.valid T → T≠0 → Front (g T) (firstShift h d T+u) 0)
    (v : Pole.valid L) :
    Front (f L) (firstShift h d L+u) (singletonFactor L.card*q) := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    rw [rest]
    by_cases ne : L=0
    · subst L
      have k : Pole.only 0=0 := by
        apply Multiset.eq_zero_of_forall_notMem
        rintro ⟨a,b⟩ hm
        simp [Pole.only] at hm
        exact hm.2 hm.1.1
      simpa [k,singletonFactor] using empty
    have parts (p : Row × Row) (hp : p∈Pole.only L) :
        Front (Pole.block h p.1*f p.2) (firstShift h d L+u)
          (if p.1.card=1 then singletonFactor (L.card-1)*q else 0) := by
      obtain ⟨hm,nz⟩ := Multiset.mem_filter.mp hp
      have eq := Multiset.mem_antidiagonal.mp hm
      obtain ⟨x,y⟩ := Pole.valid_parts v eq
      have lt : p.2<L := by
        rw [←eq]
        exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr nz)
      have e := block_front eq nz x (ih p.2 lt y)
      split
      next a =>
        have size := FD.split_size hm
        rwa [ite_eq_left a,show p.2.card=L.card-1 by omega] at e
      next a => rwa [ite_eq_right a] at e
    have target := (later L v ne).sub (parts_front L _ _ _ parts)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Multiset.card_pos.mpr ne).ne'
    rw [hj,singletonFactor]
    rw [hj] at target
    convert target using 1
    rw [Nat.succ_sub_one,Nat.cast_succ]
    ring

lemma shift_front (hp : 0<h) (hd : 0<d) (v : Pole.valid L) :
    Front (Symbol.R d h L) (firstShift h d L) (singletonFactor L.card) := by
  have e : Front (Pole.full h d 0) (firstShift h d 0+0) 1 := by
    rw [Pole.top_unit,add_zero,firstShift,rootFront,Pole.topExp,Multiset.sum_zero,Nat.add_zero,
      show Pole.denom 0=expo h 0 0 by funext i;simp [Pole.denom,expo]]
    exact unit_front _
  have later (T : Row) (a : Pole.valid T) (b : T≠0) :
      Front (Pole.full h d T) (firstShift h d T+0) 0 := by
    rw [Pole.top_unit,add_zero]
    exact (unit_front _).earlier (earlier_raw hd a b)
  simpa only [add_zero,mul_one] using mark_recursion _ _ (Arc.R_rest d h hp) e later v

end D7.RowRec
end

-- Original module D7.RowRecPairKernel
/-!
# The actual two-mark response

Unfold the first quotient by its convolution identity and leave the
second intact. The unreduced term then requires only one shifted
response from the second marked layer.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head ask model)
open Pole (basis)

def pairQ (d h g : ℕ) (L M : Row) := ask d (Symbol.B h L*Symbol.B g M)
def pairR (d h g : ℕ) (L M : Row) := (pairQ d h g L M).coeff (L.card+M.card)

def partialQ (d h g : ℕ) (L M : Row) :=
  ask d (Machine.root model h * (L.map (Machine.terminal model)).prod * Symbol.B g M)

def partialR (d h g : ℕ) (L M : Row) :=
  Pole.b h*(L.map Pole.b).prod * Symbol.R (d+h+L.sum) g M

lemma pair_convolution (d h g : ℕ) (hp : 0<h) (M L : Row) :
    FD.conv (Symbol.A h) (fun T => pairQ d h g T M) L=partialQ d h g L M := by
  rw [partialQ,←Symbol.unmark_top h hp,FD.conv,FD.conv,ask,←Multiset.sum_map_mul_right,
    ←Multiset.sum_map_mul_left,map_multiset_sum,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  rw [Function.comp_apply,pairQ,ask,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  ring

lemma partial_empty (d h g : ℕ) (M : Row) :
    partialQ d h g 0 M=C (Pole.b h)*Symbol.responseQ g (d+h) M := by
  rw [partialQ,ask,Multiset.map_zero,Multiset.prod_zero,mul_one,Machine.root,
    Symbol.responseQ,ask,←Hub.scalar,pow_add]
  apply congrArg (Hub.psi model.y)
  change X^d*(C (C (Pole.b h))*X^h*Symbol.B g M)=_
  ring

lemma partial_step (d h g i : ℕ) (L M : Row) :
    partialQ d h g (i ::ₘ L) M=
      C (Pole.b i)*(partialQ (d+i+1) h g L M + X*partialQ (d+i) h g L M) := by
  unfold partialQ ask
  rw [Multiset.map_cons,Multiset.prod_cons]
  have t : Machine.terminal model i=(X+C X)*(C (C (Pole.b i))*X^i) := by
    simp [Machine.terminal,Machine.root,Hub.edgeVar,model]
  rw [t,←Hub.scalar (Hub.psi model.y) X,←map_add,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  rw [pow_succ,pow_add]
  ring

lemma partial_head (d h g : ℕ) (gp : 0<g) (L M : Row) :
    Head (partialQ d h g L M) (L.card+M.card) (partialR d h g L M) := by
  induction L using Multiset.induction_on generalizing d with
  | empty =>
    rw [partial_empty,partialR,Multiset.map_zero,Multiset.prod_zero,mul_one,Multiset.sum_zero,
      Nat.add_zero,Multiset.card_zero,zero_add]
    exact (Symbol.quotient_head _ gp _ _).scale _
  | cons i L ih =>
    have e := ((ih (d+i+1)).next.add (ih (d+i)).shift).scale (Pole.b i)
    rw [partial_step,partialR,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      Multiset.sum_cons,show L.card+1+M.card=L.card+M.card+1 by omega,
      show d+h+(i+L.sum)=d+i+h+L.sum by omega]
    convert e using 1
    unfold partialR
    ring

lemma pair_recurrence (d h g : ℕ) (hp : 0<h) (gp : 0<g) (L M : Row) :
    Head (pairQ d h g L M) (L.card+M.card) (pairR d h g L M) ∧
    pairR d h g L M=partialR d h g L M -
      ((Pole.only L).map fun p => Pole.block h p.1 * pairR d h g p.2 M).sum := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    have z := Symbol.invert (Symbol.A h) (fun T => pairQ d h g T M)
      (fun T => partialQ d h g T M) (Symbol.cut_zero h) (pair_convolution d h g hp M) L
    have x := Symbol.head_sum (L.card+M.card) (S:=Pole.only L)
      (f:=fun p => Symbol.A h p.1*pairQ d h g p.2 M)
      (g:=fun p => Pole.block h p.1*pairR d h g p.2 M) (fun p a => by
        obtain ⟨b,ne⟩ := Multiset.mem_filter.mp a
        have ht : p.2<L := by
          rw [←Multiset.mem_antidiagonal.mp b]
          exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
        rw [←FD.split_size b,Nat.add_assoc]
        exact (Symbol.cut_head h hp _).mul (ih _ ht).1)
    have e := (partial_head d h g gp L M).sub x
    rw [←z] at e
    exact ⟨⟨e.1,rfl⟩,e.2⟩

def jointFront (h g : ℕ) (L M : Row) := firstShift h g L+rootFront g M

lemma partial_front {h g : ℕ} (hp : 0<h) (gp : 0<g) {M : Row} (v : Pole.valid M) (L : Row) :
    Front (partialR 0 h g L M) (Pole.topExp h g L+rootFront g M) (singletonFactor M.card) := by
  rw [partialR,zero_add,Pole.denom_prod,Pole.b,Pole.plus]
  have q := (shift_front (h:=g) (d:=h+L.sum) (by omega) (by omega) v).shift
    (-basis h+Pole.denom L)
  convert q using 1
  rw [Pole.topExp,firstShift,add_comm (h+L.sum) g]
  abel

lemma pair_front {h g : ℕ} (hp : 0<h) (gp : 0<g) {L M : Row}
    (u : Pole.valid L) (v : Pole.valid M) :
    Front (pairR 0 h g L M) (jointFront h g L M) (singletonFactor L.card*singletonFactor M.card) := by
  have initial : Front (partialR 0 h g 0 M) (firstShift h g 0+rootFront g M) (singletonFactor M.card) := by
    have e := partial_front hp gp v 0
    rwa [Pole.topExp,Multiset.sum_zero,Nat.add_zero,
      show Pole.denom 0=Pole.expo h 0 0 by funext i;simp [Pole.denom,Pole.expo]] at e
  have later (T : Row) (a : Pole.valid T) (b : T≠0) :
      Front (partialR 0 h g T M) (firstShift h g T+rootFront g M) 0 := by
    apply (partial_front hp gp v T).earlier
    rw [toLex_add,toLex_add,add_lt_add_iff_right]
    exact earlier_raw gp a b
  exact mark_recursion (fun L => pairR 0 h g L M) (fun L => partialR 0 h g L M)
    (fun T => (pair_recurrence _ _ _ hp gp T M).2) initial later u

end D7.RowRec
end

-- Original module D7.RowRecRank
/-!
# The preferred first row is independent of the second row

At the smaller of two different roots the exponent is already
different. The joint numerator is supported strictly above that
index. At a common root the joint numerator cancels in the comparison.
-/

noncomputable section
namespace D7.RowRec
open Trunk (Tag)
open Deck (Bag)
open Pole (basis Layer)

def ranking (a : Tag) := rootFront a.1 a.2
def jointRank (a b : Tag) := jointFront a.1 b.1 a.2 b.2

variable {j : ℕ} {a b : Tag}

lemma root_fewer (ha : Pole.Regular j a) (hb : Pole.Regular j b) (lt : a.1<b.1) :
    ranking a a.1<ranking b a.1 := by
  have k := Pole.other_root b.2 b.2 lt.ne
  unfold ranking rootFront
  simp only [Pi.add_apply,Pi.neg_apply,basis,ite_true,ite_eq_right lt.ne,
    Pole.top_root _ _ ha.2.1]
  rw [ha.2.2]
  have m := Multiset.count_le_card a.1 b.2
  rw [hb.2.2] at m
  omega

lemma ranking_inj (ha : Pole.Regular j a) (hb : Pole.Regular j b) (e : ranking a=ranking b) :
    a=b := by
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · exact ((root_fewer ha hb h).ne (congrFun e _)).elim
  · unfold ranking rootFront at e
    rw [←h] at e
    exact Prod.ext h (Pole.inject ha.1 (ha.2.2.trans hb.2.2.symm) (add_left_cancel e))
  exact ((root_fewer hb ha h).ne (congrFun e.symm _)).elim

lemma jointRank_swap (a b : Tag) : jointRank a b=jointRank b a := by
  rw [jointRank,jointRank,jointFront,jointFront,firstShift,firstShift,add_comm a.1 b.1]
  abel

lemma ranking_lift (ha : Pole.Regular j a) (hb : Pole.Regular j b) (x : Tag)
    (hx : 0<x.1) (e : toLex (ranking a)<toLex (ranking b)) :
    toLex (jointRank a x)<toLex (jointRank b x) := by
  have eq (c : Tag) : jointRank c x=ranking c+basis (c.1+x.1)+ranking x := rfl
  rw [eq,eq,toLex_add (ranking a + _),toLex_add (ranking b + _),add_lt_add_iff_right]
  by_cases same : a.1=b.1
  · rw [same,toLex_add,toLex_add,add_lt_add_iff_right]
    exact e
  obtain ⟨i,before,lt⟩ := lex_lt.mp e
  have bound : i≤a.1 ∧ i≤b.1 := by
    rcases lt_or_gt_of_ne same with h|h
    · have k : i≤a.1 := le_of_not_gt (fun r => (root_fewer ha hb h).ne (before _ r))
      exact ⟨k,k.trans h.le⟩
    have k : i≤b.1 := le_of_not_gt (fun r => (root_fewer hb ha h).ne (before _ r).symm)
    exact ⟨k.trans h.le,k⟩
  refine lex_lt.mpr ⟨i,?_,?_⟩
  · intro k hk
    simp [Pi.add_apply,before k hk,basis,show k≠a.1+x.1 by omega,show k≠b.1+x.1 by omega]
  simpa [basis,show i≠a.1+x.1 by omega,show i≠b.1+x.1 by omega] using lt

def changing (A B : Bag) : Finset Tag :=
  (A+B).toFinset.filter fun a => A.count a≠B.count a

lemma changing_mem {A B : Bag} {a : Tag} : a∈changing A B ↔ A.count a≠B.count a := by
  rw [changing,Finset.mem_filter,Multiset.mem_toFinset]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_contra ne
  rw [Multiset.mem_add,not_or] at ne
  exact h ((Multiset.count_eq_zero.mpr ne.1).trans (Multiset.count_eq_zero.mpr ne.2).symm)

lemma active_regular {A B : Bag} (l : Layer j A) (r : Layer j B) (h : a∈changing A B) :
    Pole.Regular j a := (Seat.layer_plus l r) a (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1)

lemma first_rank {A B : Bag} (l : Layer j A) (r : Layer j B) (ne : A≠B) :
    ∃ a∈changing A B, ∀ b∈changing A B, b≠a → toLex (ranking a)<toLex (ranking b) := by
  have any : (changing A B).Nonempty := by
    by_contra h
    exact ne (Multiset.ext.mpr fun k => by_contra fun t => h ⟨k,changing_mem.mpr t⟩)
  obtain ⟨a,ha,best⟩ := Finset.exists_min_image _ (fun a => toLex (ranking a)) any
  refine ⟨a,ha,fun b hb diff => lt_of_le_of_ne (best b hb) ?_⟩
  exact fun h => diff (ranking_inj (active_regular l r hb) (active_regular l r ha)
    (toLex_inj.mp h.symm))

end D7.RowRec
end

-- Original module D7.RowRecPairNon
/-!
# Nonvanishing for the product of two actual layer differences

Choose one row independently in each signed support. Every other
pair has strictly larger exponent. The coefficient of the preferred
pair is the product of its two multiplicity differences and the two
signed factorials.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec
open Trunk (Tag)
open Deck (Bag)
open Pole (Layer atVec)

def tagDiff {R : Type} [AddCommGroup R] (A B : Bag) (f : Tag → R) :=
  (A.map f).sum-(B.map f).sum

def pairEntry (a b : Tag) := pairR 0 a.1 b.1 a.2 b.2

def twoMarks (A B U V : Bag) :=
  tagDiff A B (fun a => tagDiff U V (pairEntry a))

variable {A B U V : Bag} {j l : ℕ}

lemma tagDiff_apply {R T : Type} [AddCommGroup R] [AddCommGroup T] (e : R →+ T)
    (A B : Bag) (f : Tag → R) : e (tagDiff A B f)=tagDiff A B (fun a => e (f a)) := by
  rw [tagDiff,map_sub,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  rfl

lemma tagDiff_one (a : Tag) (f : Tag → ℚ)
    (e : ∀ b∈changing A B, b≠a → f b=0) :
    tagDiff A B f = ((A.count a:ℚ)-B.count a)*f a := by
  have eq : tagDiff A B f=tagDiff (A-B) (B-A) f := by
    rw [tagDiff,tagDiff]
    have left : (A.map f).sum=((A-B).map f).sum+((A∩B).map f).sum := by
      rw [←Multiset.sum_add,←Multiset.map_add,Multiset.sub_add_inter]
    have right : (B.map f).sum=((B-A).map f).sum+((A∩B).map f).sum := by
      rw [Multiset.inter_comm A,←Multiset.sum_add,←Multiset.map_add,Multiset.sub_add_inter]
    rw [left,right,add_sub_add_right_eq_sub]
  have l : ((A-B).map f).sum=(A-B).count a • f a := by
    apply Multiset.sum_map_eq_nsmul_single a
    intro b ne hb
    exact e b (changing_mem.mpr (Multiset.mem_sub.mp hb).ne') ne
  have r : ((B-A).map f).sum=(B-A).count a • f a := by
    apply Multiset.sum_map_eq_nsmul_single a
    intro b ne hb
    exact e b (changing_mem.mpr (Multiset.mem_sub.mp hb).ne) ne
  rw [eq,tagDiff,l,r,Multiset.count_sub,Multiset.count_sub,nsmul_eq_mul,nsmul_eq_mul]
  rcases le_total (A.count a) (B.count a) with le|le
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,Nat.cast_sub le]
    ring
  rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero,Nat.cast_sub le]
  ring

lemma joint_first (a b c d : Tag) (x : Pole.Regular j a) (y : Pole.Regular l b)
    (z : Pole.Regular j c) (t : Pole.Regular l d)
    (lc : c≠a → toLex (ranking a)<toLex (ranking c))
    (ld : d≠b → toLex (ranking b)<toLex (ranking d)) (other : c≠a ∨ d≠b) :
    toLex (jointRank a b)<toLex (jointRank c d) := by
  have h₁ (k : c≠a) := ranking_lift x z b y.1 (lc k)
  have h₂ (k : d≠b) : toLex (jointRank c b)<toLex (jointRank c d) := by
    rw [jointRank_swap c b,jointRank_swap c d]
    exact ranking_lift y t c z.1 (ld k)
  by_cases h : c=a
  · rw [←h]
    exact h₂ (other.resolve_left (not_not.mpr h))
  by_cases e : d=b
  · rw [e]
    exact h₁ h
  exact (h₁ h).trans (h₂ e)

theorem twoMarks_ne (a : Layer j A) (b : Layer j B) (u : Layer l U) (v : Layer l V)
    (left : A≠B) (right : U≠V) : twoMarks A B U V≠0 := by
  obtain ⟨x,hx,h⟩ := first_rank a b left
  obtain ⟨y,hy,k⟩ := first_rank u v right
  have ax := active_regular a b hx
  have by' := active_regular u v hy
  let Q := atVec (jointRank x y)
  have other (c d : Tag) (hc : c∈changing A B) (hd : d∈changing U V) (ne : c≠x ∨ d≠y) :
      Q (pairEntry c d)=0 := by
    have ct := active_regular a b hc
    have dt := active_regular u v hd
    exact (pair_front ct.1 dt.1 ct.2.1 dt.2.1).2 _
      (joint_first x y c d ax by' ct dt (h c hc) (k d hd) ne)
  have nz : Q (pairEntry x y)≠0 := by
    exact (pair_front ax.1 by'.1 ax.2.1 by'.2.1).1.trans_ne
      (mul_ne_zero (singletonFactor_ne _) (singletonFactor_ne _))
  have outer (c : Tag) (hc : c∈changing A B) (ne : c≠x) :
      Q (tagDiff U V (pairEntry c))=0 := by
    rw [tagDiff_apply,tagDiff_one y _ (fun d hd _ => other c d hc hd (.inl ne)),
      other c y hc hy (.inl ne),mul_zero]
  intro eq
  have e := congrArg Q eq
  rw [twoMarks,tagDiff_apply,tagDiff_one x _ outer,tagDiff_apply,
    tagDiff_one y _ (fun d hd ne => other x d hx hd (.inr ne)),map_zero] at e
  have xne : (A.count x:ℚ)≠B.count x := Nat.cast_injective.ne (changing_mem.mp hx)
  have yne : (U.count y:ℚ)≠V.count y := Nat.cast_injective.ne (changing_mem.mp hy)
  exact mul_ne_zero (sub_ne_zero.mpr xne) (mul_ne_zero (sub_ne_zero.mpr yne) nz) e

end D7.RowRec
end

-- Original module D7.RowRecPairZero
/-!
# The correction at a second layer of length zero

The extra term is the pairing with a single marked root of label one.
Realize its removal by adding copies of that root to the opposite
multisets. Equality of the enlarged multisets would imply equality of
the original cardinalities and then of the original multisets.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (Tag)
open Deck (Bag)
open Pole (Layer)
open Symbol (model)

variable {A B U V : Bag} {j l : ℕ}

lemma quotient_empty {h : ℕ} (hp : 0<h) : Symbol.B h 0=Machine.root model h := by
  simpa [FD.conv,Symbol.cut_zero] using Symbol.unmark_top h hp 0

lemma unshifted_empty {h : ℕ} (hp : 0<h) : Symbol.R 0 h 0=1 := by
  rw [Symbol.R,Symbol.responseQ,quotient_empty hp,Symbol.ask,pow_zero,one_mul,Machine.root,
    Hub.scalar,Hub.psi,Hub.phi_power _ _ _ hp.ne']
  simp [model,←map_mul,mul_comm (Pole.b h),Pole.yb]

lemma unshifted_total (l : Layer 0 U) : FD.total U (Symbol.R 0)=(U.card:Pole.Laurent) := by
  have e : U.map (fun a => Symbol.R 0 a.1 a.2)=U.map (fun _ => 1) := by
    apply Multiset.map_congr rfl
    intro a ha
    rw [Multiset.card_eq_zero.mp (l a ha).2.2,unshifted_empty (l a ha).1]
  rw [FD.total,e,Multiset.map_const',Multiset.sum_replicate,nsmul_one]

lemma unshifted_positive (l : Layer j U) (pos : 0<j) : FD.total U (Symbol.R 0)=0 := by
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
  have hn := Multiset.card_pos.mp (pos.trans_eq (l a ha).2.2.symm)
  rw [Symbol.R,Symbol.responseQ_zero _ hn,coeff_zero]

def rootOne : Tag := (1,0)

lemma pair_one (a : Tag) : pairEntry a rootOne=Pole.b 1*Symbol.R 1 a.1 a.2 := by
  have h : pairQ 0 a.1 1 a.2 0=C (Pole.b 1)*Symbol.responseQ a.1 1 a.2 := by
    rw [pairQ,quotient_empty (by decide),Machine.root,Symbol.responseQ,Symbol.ask,
      Symbol.ask,pow_zero,one_mul,←Hub.scalar]
    apply congrArg (Hub.psi model.y)
    change Symbol.B a.1 a.2 * (C (C (Pole.b 1))*X^1)=_
    ring
  rw [pairEntry,rootOne,pairR]
  change (pairQ 0 a.1 1 a.2 0).coeff (a.2.card+Multiset.card (0:Row))=_
  rw [h,Multiset.card_zero,add_zero,coeff_C_mul,Symbol.R]

def paddedLayer (m p : ℕ) (U V : Bag) := m • U + ((p+m)*V.card) • ({rootOne}:Bag)

lemma padded_regular (m p : ℕ) (U V : Bag) (h : Layer 0 U) :
    Layer 0 (paddedLayer m p U V) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with left|right
  · exact h a (Multiset.mem_nsmul.mp left).2
  rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp right).2]
  simp [Pole.Regular,rootOne,Pole.valid]

lemma padded_injective {m p : ℕ} (hm : 0<m) (hp : 0<p)
    (eq : paddedLayer m p U V=paddedLayer m p V U) : U=V := by
  have e := congrArg Multiset.card eq
  simp only [paddedLayer,Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,
    mul_one,add_mul] at e
  have c : U.card=V.card := by
    apply Nat.eq_of_mul_eq_mul_left hp
    omega
  rw [paddedLayer,paddedLayer,c] at eq
  have k := add_right_cancel eq
  apply Multiset.ext.mpr
  intro a
  have t := congrArg (Multiset.count a) k
  rw [Multiset.count_nsmul,Multiset.count_nsmul] at t
  exact Nat.eq_of_mul_eq_mul_left hm t

lemma padded_value (m p : ℕ) (U V : Bag) (a : Tag) :
    tagDiff (paddedLayer m p U V) (paddedLayer m p V U) (pairEntry a)=
      m*tagDiff U V (pairEntry a) -
      (p+m:Pole.Laurent)*(U.card-V.card:Pole.Laurent)*Pole.b 1*Symbol.R 1 a.1 a.2 := by
  simp only [tagDiff,paddedLayer,Multiset.map_add,Multiset.map_nsmul,Multiset.sum_add,
    Multiset.sum_nsmul,Multiset.map_singleton,Multiset.sum_singleton,pair_one,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add]
  ring

lemma padded_sum (m p : ℕ) (u : Layer 0 U) (v : Layer 0 V) :
    twoMarks A B (paddedLayer m p U V) (paddedLayer m p V U)=
      m*twoMarks A B U V -
      (p+m:Pole.Laurent)*Seat.responseAt U V 0*Pole.b 1*Seat.responseAt A B 1 := by
  rw [Seat.responseAt,FD.delta,unshifted_total u,unshifted_total v]
  simp only [twoMarks,padded_value]
  simp only [tagDiff,Multiset.sum_map_sub,Multiset.sum_map_mul_left,
    Seat.responseAt,FD.delta,FD.total]
  ring

end D7.RowRec
end

-- Original module D7.RowRecPairPeak
/-!
# The coefficient that detects an allocation change

In the second factor a positive layer has no unshifted response.
For the zeroth layer the extra term is exactly the one removed by
the padded comparison.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head ask model)
open Seat (signal responseAt)
open Trunk (Tag)
open Deck (Bag)
open Pole (Layer)

local instance : CharZero Pole.Laurent := Pole.char0

variable {A B U V : Bag} {j l m p : ℕ}

def secondPeak (m p : ℕ) (A B U V : Bag) :=
  m*Pole.y 1*(p*twoMarks A B U V)-
    (p*responseAt A B 1+m*responseAt A B 1)*(p*responseAt U V 0)

lemma secondPeak_ne (a : Layer j A) (b : Layer j B) (u : Layer l U) (v : Layer l V)
    (left : A≠B) (right : U≠V) (hm : 0<m) (hp : 0<p) :
    secondPeak m p A B U V≠0 := by
  have mne : (m:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have pne : (p:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  rcases eq_zero_or_pos l with rfl|pos
  · have h := twoMarks_ne a b (padded_regular m p U V u) (padded_regular m p V U v) left
      (fun eq => right (padded_injective hm hp eq))
    have k := mul_ne_zero (mul_ne_zero pne (Seat.y_ne 1)) h
    rw [padded_sum m p u v] at k
    intro e
    apply k
    unfold secondPeak at e
    linear_combination e - (p:Pole.Laurent)*(p+m:Pole.Laurent)*responseAt U V 0*
      responseAt A B 1 * Pole.yb 1
  have z : responseAt U V 0=0 := by
    rw [responseAt,FD.delta,unshifted_positive u pos,unshifted_positive v pos,sub_self]
  rw [secondPeak,z,mul_zero,mul_zero,sub_zero]
  exact mul_ne_zero (mul_ne_zero mne (Seat.y_ne 1)) (mul_ne_zero pne (twoMarks_ne a b u v left right))

def picked (a : Tag) := Machine.marked model a.1 a.2

def jointSignal (d : ℕ) (a b : Tag) := ask d (picked a*picked b)

lemma joint_formula (d : ℕ) (a b : Tag) :
    jointSignal d a b=pairQ (d+2) a.1 b.1 a.2 b.2 +
      X*pairQ (d+1) a.1 b.1 a.2 b.2 + X*pairQ (d+1) a.1 b.1 a.2 b.2 +
      X*(X*pairQ d a.1 b.1 a.2 b.2) := by
  simp only [jointSignal,picked,pairQ,Symbol.marked_eq,ask]
  rw [←Hub.scalar,←Hub.scalar,←Hub.scalar,←map_add,←map_add,←map_add]
  apply congrArg (Hub.psi model.y)
  simp only [pow_add,pow_one]
  ring

lemma joint_head (d : ℕ) (a b : Tag) (x : Pole.Regular j a) (y : Pole.Regular l b) :
    Head (jointSignal d a b) (j+1+(l+1)) (pairR d a.1 b.1 a.2 b.2) := by
  have h (k : ℕ) := (pair_recurrence k _ _ x.1 y.1 a.2 b.2).1
  have f := (h (d+1)).shift.next
  rw [joint_formula,←x.2.2,←y.2.2,show a.2.card+1+(b.2.card+1)=a.2.card+b.2.card+1+1 by omega]
  simpa only [zero_add] using ((((h (d+2)).next.next.add f).add f).add (h d).shift.shift)

lemma tag_head {n : ℕ} {f : Tag → Symbol.Poly} {g : Tag → Pole.Laurent}
    (a : Layer j A) (b : Layer j B) (h : ∀ x, Pole.Regular j x → Head (f x) n (g x)) :
    Head (tagDiff A B f) n (tagDiff A B g) :=
  (Symbol.head_sum n (S:=A) (f:=f) (g:=g) (fun x hx => h x (a x hx))).sub
    (Symbol.head_sum n (S:=B) (f:=f) (g:=g) (fun x hx => h x (b x hx)))

lemma ask_distributed (d : ℕ) (A B : Bag) (q : Symbol.Dual) :
    ask d (signal A B*q)=tagDiff A B (fun a => ask d (picked a*q)) := by
  have e : signal A B=tagDiff A B picked := rfl
  rw [e,ask,tagDiff,tagDiff,sub_mul,mul_sub,map_sub,←Multiset.sum_map_mul_right,
    ←Multiset.sum_map_mul_right,←Multiset.sum_map_mul_left,←Multiset.sum_map_mul_left,
    map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  rfl

lemma ask_joint (d : ℕ) (A B U V : Bag) :
    ask d (signal A B*signal U V)=tagDiff A B (fun a => tagDiff U V (jointSignal d a)) := by
  rw [ask_distributed]
  apply congrArg (tagDiff A B)
  funext a
  rw [mul_comm,ask_distributed]
  apply congrArg (tagDiff U V)
  funext b
  rw [mul_comm]
  rfl

lemma signal_heads (a : Layer j A) (b : Layer j B) (u : Layer l U) (v : Layer l V) (d : ℕ) :
    Head (ask d (signal A B*signal U V)) (j+1+(l+1))
      (tagDiff A B fun x => tagDiff U V fun y => pairR d x.1 y.1 x.2 y.2) := by
  rw [ask_joint]
  exact tag_head a b fun x hx => tag_head u v fun y hy => joint_head d x y hx hy

end D7.RowRec
end

-- Original module D7.RowRecPairChange
/-!
# Reading the pair through the common nonempty core

Multiplying by w keeps all degree indices additive. At the final
degree the product of the two separately closed effects contributes
only the zeroth-layer correction included in secondPeak.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (leaves zeroRows)
open Deck (bright slice Bag)
open Symbol (model ask Head)
open Seat (signal act)

variable {k j l : ℕ} {A B U V : Bag} {W : Side} {v : Seat.Stats}
variable {s t u w : Trunk.Side}

lemma marked_row (D : Symbol.Dual) (W : Side) (c : Row) (d : ℕ) :
    ask d (Seat.H (c ::ₘ W)*D) =
    ask (d+1) (Seat.H W*D)+Seat.form c*ask d (Seat.H W*D) := by
  rw [Seat.H_add,ask,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

lemma marked_head (D : Symbol.Dual) (r : ℕ → Pole.Laurent)
    (heads : ∀ d, Head (ask d D) k (r d)) (e : Seat.Data W v) (d : ℕ) :
    Head (ask d (Seat.H W*D)) (W.card+k) (v.P*r d) := by
  induction e generalizing d with
  | nil => rw [Seat.H_empty,one_mul];simpa using heads d
  | @cons W v c e ih =>
    rw [marked_row,Multiset.card_cons,Seat.step,Nat.cast_mul,mul_assoc]
    have f := (Seat.form_head c).mul (ih d)
    rw [show 1+(W.card+k)=W.card+1+k by omega] at f
    have h := (ih (d+1)).next
    rw [show W.card+k+1=W.card+1+k by omega] at h
    simpa only [zero_add] using h.add f

def interaction (s : Trunk.Side) (A B U V : Bag) :=
  Seat.G s*Hub.psi model.y (Seat.start s*(signal A B*signal U V)) - act s A B*act s U V

lemma interaction_head (hs : leaves s=0) (d : Seat.Data (zeroRows s) v)
    (a : Seat.Moment j A B) (b : Pole.Layer l U) (c : Pole.Layer l V) :
    Head (X*interaction s A B U V)
      ((zeroRows s).card+((zeroRows s).card+(j+1+(l+1))))
      (secondPeak v.A v.P A B U V) := by
  have joint := marked_head _ _ (signal_heads a.left a.right b c) d 0
  rw [Seat.ask_zero,←Seat.start_zero hs] at joint
  have right := hit_raw b c d 0
  rw [←Seat.bare_act hs] at right
  have closed := ((bare_act_head hs d a).mul right).shift
  rw [show (zeroRows s).card+j+((zeroRows s).card+l+1)+1 =
    (zeroRows s).card+((zeroRows s).card+(j+1+(l+1))) by omega] at closed
  rw [interaction,mul_sub,←mul_assoc]
  exact ((bare_G_head hs d).mul joint).sub closed

def allocationTerm (j l : ℕ) (s u w : Trunk.Side) :=
  interaction s (slice j (bright s)) (slice j (bright u)) (slice l (bright s)) (slice l (bright w))

lemma allocation_high (hs : leaves s=0) (nz : zeroRows s≠0)
    (a : Deck.First j (bright s) (bright u)) (b : Deck.First l (bright s) (bright w))
    (hj : 0<j) :
    (X*allocationTerm j l s u w).coeff
      ((zeroRows s).card+((zeroRows s).card+(j+1+(l+1)))) ≠ 0 := by
  obtain ⟨v,d⟩ := Seat.data_exists (zeroRows s)
  have x : Seat.Moment j (slice j (bright s)) (slice j (bright u)) :=
    ⟨Pole.slice_layer (Machine.bright_valid _) _,Pole.slice_layer (Machine.bright_valid _) _,hj⟩
  have y := Pole.slice_layer (Machine.bright_valid s) l
  have z := Pole.slice_layer (Machine.bright_valid w) l
  exact (interaction_head hs d x y z).2.trans_ne (secondPeak_ne x.left x.right y z
    a.2 b.2 (d.a_pos (Seat.positive s) nz) (d.p_pos (Seat.positive s)))

lemma allocation_ne (hs : leaves s=0) (nz : zeroRows s≠0)
    (a : Deck.First j (bright s) (bright u)) (b : Deck.First l (bright s) (bright w))
    (hj : 0<j) : allocationTerm j l s u w ≠ 0 := by
  intro eq
  exact allocation_high hs nz a b hj (by rw [eq,mul_zero,coeff_zero])

end D7.RowRec
end

-- Original module D7.RowRecPairEnd
/-!
# Identical nonempty zero-row collections

The first total change would have to occur simultaneously with a
quadratic allocation effect. At that scale the latter has strictly
higher degree. Thus the pooled positive branches coincide.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (leaves zeroRows allChildren)
open Deck (bright slice)
open Seat (coeffFree freePart cross)
open Ordered (At)

variable {s t u v : Trunk.Side} {n k j l : ℕ}

lemma regular_cross (q : Seat.Common s t u v)
    (e : Deck.Below j (bright s) (bright u)) (f : Deck.Below l (bright s) (bright v))
    (d : Deck.Below k (Seat.all s t) (Seat.all u v)) (u₁ : n≤k) (u₂ : n≤j+1+(l+1)) :
    At n (cross s t-cross u v)
      (if n=j+1+(l+1) then allocationTerm j l s u v else 0) := by
  have h := (Seat.together_at d).lower (show n<k+1 by omega)
  rcases lt_or_eq_of_le u₂ with lt|rfl
  · simpa only [add_zero,mul_zero,map_zero,sub_zero,ite_eq_right lt.ne] using
      q.cross_at h ((Seat.split_at e f).lower lt) ((q.impact_at e f).lower lt)
  rw [ite_eq_left rfl]
  have z := q.cross_at h (Seat.split_at e f) (q.impact_at e f)
  rw [zero_add] at z
  exact z

lemma total_lower (g : Deck.Good (Seat.all s t) (Seat.all u v))
    (d : Deck.First k (Seat.all s t) (Seat.all u v)) (q : Seat.Common s t u v)
    (hs : leaves s=0) (nz : zeroRows s≠0) :
    (X*(coeffFree k s t u v*(Seat.G s*Seat.G t))).natDegree <
      (zeroRows s).card+((zeroRows s).card+k) := by
  obtain ⟨_,_,head⟩ := Seat.bare_head hs nz
  have pos : 0<k := Nat.pos_of_ne_zero fun eq => d.2 (g.low k (by omega))
  have bound := (line_head (Seat.free_line d.1 pos g)).1
  have size := Multiset.card_pos.mpr nz
  change (coeffFree k s t u v).natDegree≤k at bound
  rw [←q.right.known]
  exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le
    (natDegree_mul_le.trans (Nat.add_le_add bound
      (natDegree_mul_le.trans (Nat.add_le_add head.1 head.1)))))) (by omega)

lemma regular_impossible (m : Trunk.Match s t u v) (q : Seat.Common s t u v)
    (hs : leaves s=0) (nz : zeroRows s≠0) (g : Deck.Good (Seat.all s t) (Seat.all u v))
    (d : Deck.First k (Seat.all s t) (Seat.all u v))
    (e : Seat.Test k j s u) (f : Seat.Test k l s v) (hj : 0<j) : False := by
  have a := (Seat.free_change d.1).right (cross s t)
  rw [Seat.cross_const] at a
  change At k _ (coeffFree k s t u v*(Seat.G s*Seat.G t)) at a
  rcases lt_or_ge (j+1+(l+1)) k with early|late
  · have b := regular_cross q e.1 f.1 d.1 early.le le_rfl
    rw [ite_eq_left rfl] at b
    have z := ((a.lower early).add (b.left (freePart u v))).vanish (Seat.value_zero m)
    rw [Seat.free_const,one_mul,zero_add] at z
    exact allocation_ne hs nz (e.first (by omega)) (f.first (by omega)) hj z
  have b := regular_cross q e.1 f.1 d.1 le_rfl late
  have z := (a.add (b.left (freePart u v))).vanish (Seat.value_zero m)
  rw [Seat.free_const,one_mul] at z
  rcases lt_or_eq_of_le late with lt|rfl
  · rw [ite_eq_right lt.ne,add_zero,←q.right.known] at z
    have hn := Seat.G_ne (s:=s) (.inr nz)
    have p := (mul_eq_zero.mp z).resolve_right (mul_ne_zero hn hn)
    exact Seat.coeff_ne g d (by rw [p,coeff_zero])
  rw [ite_eq_left rfl] at z
  have h := congrArg (fun p : Symbol.Poly =>
    (X*p).coeff ((zeroRows s).card+((zeroRows s).card+(j+1+(l+1))))) z
  rw [mul_add,coeff_add,coeff_eq_zero_of_natDegree_lt (total_lower g d q hs nz),
    zero_add,mul_zero,coeff_zero] at h
  exact allocation_high hs nz (e.first (by omega)) (f.first (by omega)) hj h

theorem MixedData.same_children (e : MixedData s t u v) (same : zeroRows s=zeroRows t) :
    allChildren s t=allChildren u v := by
  obtain ⟨r,h,heads⟩ := e.common same
  have q : Seat.Common s t u v := ⟨r,e.left,h⟩
  have first : slice 0 (bright s)=slice 0 (bright u) := by
    apply Seat.types_zero
    rw [Deck.bright_types,Deck.bright_types,heads]
  apply Seat.child_eq e.left e.right
  by_contra ne
  obtain ⟨k,d⟩ := Deck.first_exists ne
  obtain ⟨j,a⟩ := Seat.test_exists k s u
  obtain ⟨l,b⟩ := Seat.test_exists k s v
  have pos : 0<j := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact (a.first (by omega)).2 first
  exact regular_impossible e.trees q e.bare.1 e.nonempty.1 e.total d a b pos

end D7.RowRec
end

import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PairCommon
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecPure
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroEdgeInputs

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecOrient
/-!
# Placing zero rows when their union is known

The mixed comparison supplies the actual union. For distinct profiles
this fixes the sides. At equal profiles a simultaneous reversal of the
two zero-row collections can remain, independently of the type lists.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows widths widths_positive nu)
open Circle (Flat flat_card own_group)
open D7.Zero (Oriented)

variable {A B U V : Side}

lemma placed_different (ha : profile A=profile U) (hb : profile B=profile V)
    (posA : ∀ p∈profile A, 0<p) (posB : ∀ p∈profile B, 0<p)
    (ca : 0<A.card) (cb : 0<B.card)
    (la : ∀ p, (group A p).sum=(group U p).sum)
    (lb : ∀ p, (group B p).sum=(group V p).sum)
    (pool : A+B=U+V) (diff : profile A≠profile B)
    (prod : G labels A*G labels B=G labels U*G labels V) : A=U ∧ B=V := by
  rcases le_total A.card B.card with lt|lt
  · have e : DifferentData A B U V := ⟨ha,hb,diff,posA,posB,ca,lt,la,lb,prod⟩
    have recs := congrArg (Multiset.map N) pool
    exact Circle.given_factors e recs (e.separate (Circle.weak_from_N recs))
  rw [add_comm A,add_comm U] at pool
  rw [mul_comm,mul_comm (G labels U)] at prod
  have e : DifferentData B A V U := ⟨hb,ha,diff.symm,posB,posA,cb,lt,lb,la,prod⟩
  have recs := congrArg (Multiset.map N) pool
  exact (Circle.given_factors e recs (e.separate (Circle.weak_from_N recs))).symm

lemma flat_swap {n p : ℕ} (ha : Flat A n p) (hu : Flat U n p) (hv : Flat V n p)
    (hm : 2≤n) (hp : 0<p) (pool : A+B=U+V)
    (eq : G labels A=G labels U) : (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases yes : A=U
  · subst U
    exact .inl ⟨rfl,add_left_cancel pool⟩
  have le : A≤V := by
    apply Multiset.le_iff_count.mpr
    intro c
    by_cases hc : c∈A
    · have miss : c∉U := fun k => Circle.disjoint ha hu hm hp eq yes
        ⟨N c,Multiset.mem_map_of_mem _ hc,Multiset.mem_map_of_mem _ k⟩
      have e := congrArg (Multiset.count c) pool
      rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr miss] at e
      omega
    rw [Multiset.count_eq_zero.mpr hc]
    exact Nat.zero_le _
  have same : A=V := Multiset.eq_of_le_of_card_le le (by rw [flat_card ha,flat_card hv])
  rw [same,add_comm U] at pool
  exact .inr ⟨same,add_left_cancel pool⟩

lemma placed_equal (ha : profile A=profile U) (hb : profile B=profile V)
    (posA : ∀ p∈profile A, 0<p) (ca : 0<A.card)
    (la : ∀ p, (group A p).sum=(group U p).sum)
    (pool : A+B=U+V) (same : profile A=profile B)
    (prod : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases non : nonconstant A
  · exact equal_nonconstant same ha (same.trans hb) posA non (fun _ _ => by rw [pool]) prod
  obtain ⟨p,hp,a⟩ := Circle.uniform_of ca posA non
  have u : Flat U A.card p := ha.symm.trans a
  have v : Flat V A.card p := (same.trans hb).symm.trans a
  by_cases big : 2≤A.card
  · rcases Circle.same_factors a u v big hp prod with left|right
    · exact flat_swap a u v big hp pool left.1
    rw [add_comm U] at pool
    exact (flat_swap a v u big hp pool right.1).symm
  have e : A.card=1 := by omega
  have h := la p
  rw [own_group a,own_group u] at h
  obtain ⟨c,k⟩ := Multiset.card_eq_one.mp e
  obtain ⟨d,l⟩ := Multiset.card_eq_one.mp ((flat_card u).trans e)
  rw [k,l,Multiset.sum_singleton,Multiset.sum_singleton] at h
  have he : A=U := by rw [k,l,h]
  rw [he] at pool
  exact .inl ⟨he,add_left_cancel pool⟩

variable {s t u v : Trunk.Side}

lemma two_nonempty (h : nu s t=2) :
    0<(zeroRows s).card ∧ 0<(zeroRows t).card := by
  obtain ⟨_,_,a,b⟩ := (Trunk.nu_two s t).mp h
  exact ⟨Multiset.card_pos.mpr (fun e => a (by simp [widths,e])),
    Multiset.card_pos.mpr (fun e => b (by simp [widths,e]))⟩

theorem oriented_placement (e : Trunk.Match s t u v) (h : nu s t=2) (o : Oriented s t u v) :
    (zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v) ∨
    (widths s=widths t ∧ zeroRows s=zeroRows v ∧ zeroRows t=zeroRows u) := by
  obtain ⟨ca,cb⟩ := two_nonempty h
  have g := Hub.bare_product labels e o.left.1 o.left.2 o.right.1 o.right.2
  by_cases same : widths s=widths t
  · exact (placed_equal o.sizesA o.sizesB (widths_positive s) ca o.first.2 o.rows same g).imp_right
      (And.intro same)
  exact .inl (placed_different o.sizesA o.sizesB (widths_positive s) (widths_positive t)
    ca cb o.first.2 o.second.2 o.rows same g)

end D7.RowRec
end

-- Original module D7.RowRecPoint
/-!
# Specializing a rational identity at a regular argument

Only rational expressions in one variable need to be evaluated.
The witnesses remember a denominator which stays nonzero at the
chosen point, without making any choice of a preferred fraction.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (RatY constY varY embedY embedY_ne embedY_inj)

variable {K : Type} [Field K] {r c d : K} {f g : RatY K}

def AtValue (r : K) (f : RatY K) (c : K) : Prop :=
  ∃ p q : K[X], eval r q≠0 ∧ f * embedY K q=embedY K p ∧ eval r p=c * eval r q

lemma at_poly (r : K) (p : K[X]) : AtValue r (embedY K p) (eval r p) :=
  ⟨p,1,by simp,by simp,by simp⟩

lemma at_literal (r c : K) : AtValue r (constY c) c := by
  simpa only [eval_C,constY] using at_poly r (C c)

lemma at_var (r : K) : AtValue r (varY K) r := by
  simpa only [eval_X,varY] using at_poly r X

lemma at_zero (r : K) : AtValue r 0 0 := by simpa [constY] using at_literal r 0

lemma at_one (r : K) : AtValue r 1 1 := by simpa [constY] using at_literal r 1

lemma AtValue.unique (a : AtValue r f c) (b : AtValue r f d) : c=d := by
  obtain ⟨p,q,hq,e,u⟩ := a
  obtain ⟨j,k,hk,l,v⟩ := b
  have he : p*k=j*q := by
    apply embedY_inj K
    rw [map_mul,map_mul,←e,←l]
    ring
  have ht := congrArg (eval r) he
  rw [eval_mul,eval_mul,u,v] at ht
  apply mul_right_cancel₀ (mul_ne_zero hq hk)
  linear_combination ht

lemma AtValue.nonzero (a : AtValue r f c) (ne : c≠0) : f≠0 := by
  rintro rfl
  exact ne (a.unique (at_zero r))

lemma AtValue.add (a : AtValue r f c) (b : AtValue r g d) : AtValue r (f+g) (c+d) := by
  obtain ⟨p,q,hq,e,u⟩ := a
  obtain ⟨j,k,hk,l,v⟩ := b
  refine ⟨p*k+j*q,q*k,by rw [eval_mul];exact mul_ne_zero hq hk,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,←e,←l]
    ring
  rw [eval_add,eval_mul,eval_mul,eval_mul,u,v]
  ring

lemma AtValue.neg (a : AtValue r f c) : AtValue r (-f) (-c) := by
  obtain ⟨p,q,hq,e,u⟩ := a
  exact ⟨-p,q,hq,by rw [map_neg,neg_mul,e],by rw [eval_neg,neg_mul,u]⟩

lemma AtValue.sub (a : AtValue r f c) (b : AtValue r g d) : AtValue r (f-g) (c-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact a.add b.neg

lemma AtValue.mul (a : AtValue r f c) (b : AtValue r g d) : AtValue r (f*g) (c*d) := by
  obtain ⟨p,q,hq,e,u⟩ := a
  obtain ⟨j,k,hk,l,v⟩ := b
  refine ⟨p*j,q*k,by rw [eval_mul];exact mul_ne_zero hq hk,?_,?_⟩
  · rw [map_mul,map_mul,←e,←l]
    ring
  rw [eval_mul,eval_mul,u,v]
  ring

lemma AtValue.inv (a : AtValue r f c) (ne : c≠0) : AtValue r f⁻¹ c⁻¹ := by
  have hn := a.nonzero ne
  obtain ⟨p,q,hq,e,u⟩ := a
  exact ⟨q,p,by rw [u]; exact mul_ne_zero ne hq,by rw [←e,inv_mul_cancel_left₀ hn],
    by rw [u,inv_mul_cancel_left₀ ne]⟩

lemma AtValue.div (a : AtValue r f c) (b : AtValue r g d) (ne : d≠0) :
    AtValue r (f/g) (c/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact a.mul (b.inv ne)

lemma AtValue.pow (a : AtValue r f c) (i : ℕ) : AtValue r (f^i) (c^i) := by
  induction i with
  | zero => simpa using at_one r
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul a

lemma at_sum {I : Type} (s : Multiset I) (u : I → RatY K) (v : I → K)
    (h : ∀ i∈s, AtValue r (u i) (v i)) : AtValue r (s.map u).sum (s.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using at_zero r
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self ..)).add (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

end D7.RowRec
end

-- Original module D7.RowRecTrans
/-!
# Transverse variation of a positive neighbour

Keep x fixed and vary v by ε(z-1), g by εy. At a positive root
the terminal variation is a single increment. Its coefficient is
the ordinary share at either ordinary centre state and the shifted
share at the third state.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open D7.Zero (RatY varY constY pin increment increment_add edgeWeight)
open Trunk (Kind Limb tag childType row label)

variable {K : Type} [Field K] (x y z : K)

structure TransRegular : Prop where
  ordinary : ∀ k : Kind, 1+x*edgeWeight y z k≠0
  shifted : ∀ k : Kind, y+x*edgeWeight y z k≠0
  tips : ∀ i : ℕ, 1+x*z^i≠0

lemma trans_regular {y : K} (hy : y≠0) :
    TransRegular (varY K) (constY y) (constY z) := by
  have w (k : Kind) := ((at_literal 0 y).pow k.1).mul ((at_literal 0 z).pow k.2)
  exact ⟨fun k => ((at_one 0).add ((at_var 0).mul (w k))).nonzero (by simp),
    fun k => ((at_literal 0 y).add ((at_var 0).mul (w k))).nonzero (by simp [hy]),
    fun i => ((at_one 0).add ((at_var 0).mul ((at_literal 0 z).pow i))).nonzero (by simp)⟩

def varyingV := pin x + eps * pin (z-1)
def varyingG (a : K) := pin ((1+x)*a) + eps * pin y

def tipSlope (i : ℕ) := (z-1)*z^i/(1+x*z^i)

def parentBase (i : Fin 3) : K := if i=2 then y else 1

def rootSlope (i : Fin 3) (k : Kind) :=
  (x*edgeWeight y z k)/(parentBase y i+x*edgeWeight y z k)

def parentTerm (i : Fin 3) (k : Kind) : DualNumber K :=
  ![1+pin x*pin (edgeWeight y z k),
    pin y*(1+varyingV x z*pin (edgeWeight y z k)),
    pin y+pin x*pin (edgeWeight y z k)] i

lemma tip_increment {i : ℕ} (hn : 1+x*z^i≠0) :
    1+varyingV x z*pin z^i=pin (1+x*z^i) * increment (tipSlope x z i) := by
  rw [←map_pow]
  apply TrivSqZeroExt.ext
  · simp [varyingV]
  simp [varyingV,tipSlope,mul_div_cancel₀ _ hn]

lemma terminal_increment (reg : TransRegular x y z) (c : Row) :
    State.terminalProd (varyingV x z) (pin z) c =
      State.terminalProd (pin x) (pin z) c * increment (form (tipSlope x z) c) := by
  induction c using Multiset.induction_on with
  | empty => simp [State.terminalProd,form]
  | cons i c ih =>
    rw [State.terminalProd,State.terminalProd,Multiset.map_cons,Multiset.map_cons,
      Multiset.prod_cons,Multiset.prod_cons,←State.terminalProd,←State.terminalProd,
      tip_increment x z (reg.tips i),ih,form,form,Multiset.map_cons,Multiset.sum_cons,
      increment_add,
      map_add,map_mul,map_pow,map_one]
    ring

lemma jet_factor (a b : DualNumber K) (d : K) (hn : a.fst+b.fst≠0) :
    a+b*increment d=(a+b)*increment (b.fst/(a.fst+b.fst)*d) := by
  apply TrivSqZeroExt.ext
  · simp
  simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,DualNumber.snd_mul,
    D7.Zero.increment_fst,D7.Zero.increment_snd]
  field_simp
  ring

lemma parent_increment (a : K) (reg : TransRegular x y z) (k : Kind) (d : K) (i : Fin 3) :
    State.transfer (pin x) (varyingV x z) (pin y) (varyingG x y a)
      ![1,pin (edgeWeight y z k)*increment d,0] i =
      parentTerm x y z i k*increment (rootSlope x y z i k*d) := by
  let w := edgeWeight y z k
  have s₀ := jet_factor 1 (pin x * pin w) d (by simpa using reg.ordinary k)
  have s₁ := jet_factor 1 (varyingV x z * pin w) d (by simpa [varyingV] using reg.ordinary k)
  have s₂ := jet_factor (pin y) (pin x * pin w) d (by simpa using reg.shifted k)
  rcases State.states i with rfl|rfl|rfl
  · simpa [State.transfer,parentTerm,rootSlope,parentBase,w,mul_assoc] using s₀
  · simp [varyingV] at s₁
    simp [State.transfer,parentTerm,rootSlope,parentBase,varyingV]
    unfold w at s₁
    linear_combination pin y * s₁
  simpa [State.transfer,parentTerm,rootSlope,parentBase,w,mul_assoc] using s₂

lemma bright_increment (a : K) (reg : TransRegular x y z) {b : Limb} (hl : label b≠0)
    (i : Fin 3) :
    State.message (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) 2 b i =
      State.terminalProd (pin x) (pin z) (row b) * parentTerm x y z i (childType (tag b)) *
        increment (rootSlope x y z i (childType (tag b)) * form (tipSlope x z) (row b)) := by
  have hb : b≠0 := by rintro rfl; exact hl (by simp [label])
  let g := varyingG x y a
  let D := State.terminalProd (pin x) (pin z) (row b)
  have e : State.lowThree (pin x) (varyingV x z) (pin y) (pin z) g b =
      fun j => D * ![1,pin (edgeWeight y z (childType (tag b))) *
        increment (form (tipSlope x z) (row b)),0] j := by
    obtain ⟨h₀,h₁,h₂⟩ := State.three_below (pin x) (varyingV x z) (pin y) (pin z) g b
    funext j
    rcases State.states j with rfl|rfl|rfl
    · simpa [D] using h₀
    · rw [h₁,terminal_increment x y z reg]
      simp [edgeWeight,childType,tag,D]
      ring
    · rw [h₂,zero_pow hl]; simp
  rw [State.three_limb _ _ _ _ _ hb,e,State.transfer_scale,parent_increment x y z a reg,
    ←mul_assoc]

end D7.RowRec
end

-- Original module D7.RowRecSlope
/-!
# The three side increments

After removing the ordinary terminal product, a side is a product
indexed by known zero rows and known positive neighbour types times
one increment indexed by its typed terminal edges.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open D7.Zero (pin increment increment_add neighbours brightLabels TypedTable)
open Trunk (Kind Limb tag childType row label zeroRows leaves children)

variable {K : Type} [Field K] (x y z a : K)

def transit (s : Trunk.Side) :=
  State.upperThree (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) s

def zeroTransit (i : Fin 3) (c : Row) : DualNumber K :=
  State.transfer (pin x) (varyingV x z) (pin y) (varyingG x y a)
    ![State.terminalProd (pin x) (pin z) c,
      pin y^c.card*State.terminalProd (varyingV x z) (pin z) c,
      State.starProd (pin x) (pin y) (pin z) c] i

def edgeSlope (i : Fin 3) (A : TypedTable) :=
  (A.map fun p => rootSlope x y z i p.1 * tipSlope x z p.2).sum

def slant (i : Fin 3) (s : Trunk.Side) :=
  edgeSlope x y z i (Deck.edges (Deck.bright s))

def axis (i : Fin 3) (s : Trunk.Side) :=
  ((neighbours s).map (parentTerm x y z i)).prod *
    ((zeroRows s).map (zeroTransit x y z a i)).prod

def terminalAxis (c : Row) := State.terminalProd (pin x) (pin z) c

lemma dark_increment {b : Limb} (hb : b≠0) (hl : label b=0) (i : Fin 3) :
    State.message (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) 2 b i =
      zeroTransit x y z a i (row b) := by
  obtain ⟨h₀,h₁,h₂⟩ := State.three_below (pin x) (varyingV x z) (pin y)
    (pin z) (varyingG x y a) b
  rw [State.three_limb _ _ _ _ _ hb,zeroTransit]
  rcases State.states i with rfl|rfl|rfl <;> simp [State.transfer,h₀,h₁,h₂,hl]

lemma terminalAxis_add (c d : Row) :
    terminalAxis x z (c+d)=terminalAxis x z c*terminalAxis x z d := by
  simp [terminalAxis,State.terminalProd]

lemma edgeSlope_add (i : Fin 3) (A B : TypedTable) :
    edgeSlope x y z i (A+B)=edgeSlope x y z i A+edgeSlope x y z i B := by simp [edgeSlope]

lemma slant_cons (i : Fin 3) {b : Limb} (hl : label b≠0) (s : Trunk.Side) :
    slant x y z i (b ::ₘ s)=rootSlope x y z i (childType (tag b)) *
      form (tipSlope x z) (row b) + slant x y z i s := by
  have he : Deck.bright (b ::ₘ s)=tag b ::ₘ Deck.bright s := by simp [Deck.bright,hl]
  rw [slant,he,Deck.edges,Multiset.cons_bind,edgeSlope_add]
  congr 1
  rw [edgeSlope,Multiset.map_map,form,←Multiset.sum_map_mul_left]
  rfl

lemma transit_formula (reg : TransRegular x y z) {s : Trunk.Side} (hs : leaves s=0) (i : Fin 3) :
    transit x y z a s i=terminalAxis x z (brightLabels s) *
      axis x y z a i s * increment (slant x y z i s) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [transit,State.upperThree,terminalAxis,State.terminalProd,axis,neighbours,zeroRows,
      children,brightLabels,slant,edgeSlope,Deck.edges,Deck.bright]
  | cons b s ih =>
    have hb : b≠0 := by rintro rfl; simp [leaves] at hs
    have ht : leaves s=0 := by simpa [leaves,hb,Ne.symm hb] using hs
    rw [transit,State.upper_cons,←transit,ih ht]
    by_cases hl : label b=0
    · have hr : row b≠0 := by
        intro he
        exact hb (by rw [Trunk.simple_eq he,hl,Multiset.replicate_zero])
      rw [dark_increment x y z a hb hl]
      simp [brightLabels,axis,neighbours,zeroRows,children,hr,hl,slant,Deck.bright]
      ring
    have e : zeroRows (b ::ₘ s) = zeroRows s := by
      by_cases hr : row b=0 <;> simp [zeroRows,children,hr,hl]
    rw [bright_increment x y z a reg hl,slant_cons x y z i hl,increment_add]
    simp only [axis,e,brightLabels,neighbours,Multiset.filter_cons,hl,ne_eq,not_false_eq_true,
      ite_true,Multiset.singleton_add,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,
      terminalAxis_add,Function.comp_apply]
    unfold terminalAxis
    ring

lemma slant_one (s : Trunk.Side) : slant x y z 1 s=slant x y z 0 s := by
  simp [slant,edgeSlope,rootSlope,parentBase]

lemma slant_total {s t u v : Trunk.Side} (h : D7.Zero.BrightGood s t u v) (i : Fin 3) :
    slant x y z i s+slant x y z i t=slant x y z i u+slant x y z i v := by
  have he := h.2
  rw [Deck.edges_add,Deck.edges_add] at he
  rw [slant,slant,slant,slant,←edgeSlope_add,←edgeSlope_add,he]

end D7.RowRec
end

-- Original module D7.RowRecCrossJet
/-!
# The remaining slope is a single difference of selected weights

All products with both or neither centre selected are fixed. In each
of the two other combinations the change is an increment with opposite
sign. This calculation does not divide by a centre entry.
-/

noncomputable section
open DualNumber Polynomial
namespace D7.RowRec
open D7.Zero (Oriented pin increment increment_add bright_totals firstJet)
open Trunk (zeroRows)

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

def allocation (s u : Trunk.Side) :=
  (slant x y z 2 s-slant x y z 0 s)-(slant x y z 2 u-slant x y z 0 u)

def chosenPart (i : Fin 3) (d : K) := if i=2 then d else 0

lemma aligned_slants (m : Trunk.Match s t u v) (o : Oriented s t u v) (i j : Fin 3) :
    slant x y z i s+slant x y z j t = slant x y z i u+slant x y z j v+
      (chosenPart i (allocation x y z s u)-chosenPart j (allocation x y z s u)) := by
  have h₀ := slant_total x y z (o.good m) 0
  have h₂ := slant_total x y z (o.good m) 2
  rcases State.states i with rfl|rfl|rfl <;> rcases State.states j with rfl|rfl|rfl <;>
    simp [chosenPart,allocation,slant_one] <;> first | exact h₀ | exact h₂ | linear_combination h₀ |
      linear_combination h₂

lemma transit_pair (reg : TransRegular x y z) (m : Trunk.Match s t u v)
    (o : Oriented s t u v) (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v)
    (i j : Fin 3) :
    transit x y z a s i*transit x y z a t j =
    transit x y z a u i*transit x y z a v j*
      increment (chosenPart i (allocation x y z s u)-chosenPart j (allocation x y z s u)) := by
  have sums := bright_totals m o.toAligned (by intro p;rw [o.rows]) (by rw [o.first.1,o.second.1])
  have d₁ : axis x y z a i s=axis x y z a i u := by rw [axis,axis,o.first.1,l]
  have d₂ : axis x y z a j t=axis x y z a j v := by rw [axis,axis,o.second.1,r]
  have mul (b c f g p q : DualNumber K) : b*f*p*(c*g*q)=b*c*(f*g)*(p*q) := by ring
  rw [transit_formula x y z a reg o.left.1,transit_formula x y z a reg o.left.2,
    transit_formula x y z a reg o.right.1,transit_formula x y z a reg o.right.2,
    d₁,d₂,mul,mul (terminalAxis x z (D7.Zero.brightLabels u)),←terminalAxis_add,
    ←terminalAxis_add,sums,←increment_add,←increment_add,aligned_slants x y z m o i j,
    increment_add (slant x y z i u + slant x y z j v)]
  simp only [mul_assoc]

lemma transit_core (m : Trunk.Match s t u v) (h : y+a=z*(1+a)) :
    State.joined (pin x) (varyingV x z) (pin y) (varyingG x y a)
      (transit x y z a s) (transit x y z a t)=
    State.joined (pin x) (varyingV x z) (pin y) (varyingG x y a)
      (transit x y z a u) (transit x y z a v) := by
  have e := m.core (C x) (C x + X*C (z-1)) (C y) (C z) (C ((1+x)*a)+X*C y) (by
    have he := congrArg (C : K →+* K[X]) h
    simp only [map_add,map_mul,map_one,map_sub] at he ⊢
    linear_combination (1+C x)*he)
  have k := congrArg firstJet e
  rw [State.map_scaledCore _ _ _ _ _ _ (n:=2) s t,
    State.map_scaledCore _ _ _ _ _ _ (n:=2) u v] at k
  simp only [map_add firstJet,map_mul firstJet,D7.Zero.firstJet_C,D7.Zero.firstJet_X] at k
  exact k

lemma joined_parts (x v y g : DualNumber K) (A B : State.Vector3 (DualNumber K)) :
    State.joined x v y g A B =
    y*(A 0*B 0 + x*(A 0*B 1+A 1*B 0)+x*v*(A 1*B 1)) - g*(y+x)*(A 2*B 2) +
      g*((y*(A 2*B 0)+x*(A 2*B 1))+(y*(A 0*B 2)+x*(A 1*B 2))) := by
  simp [State.joined,State.transfer,State.vertex,Fin.sum_univ_three]
  ring

def preference {R : Type} [CommRing R] (x y g : R) (A B : Fin 3 → R) :=
  g*(y*(A 2*B 0-A 0*B 2)+x*(A 2*B 1-A 1*B 2))

theorem joined_slant {A B U V : State.Vector3 (DualNumber K)} {x v y g : DualNumber K} {d : K}
    (parts : ∀ i j, A i*B j=U i*V j*increment (chosenPart i d-chosenPart j d))
    (he : State.joined x v y g A B=State.joined x v y g U V) :
    preference x.fst y.fst g.fst (fun i => (U i).fst) (fun i => (V i).fst) * d=0 := by
  rw [joined_parts,joined_parts] at he
  simp only [parts,chosenPart,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,
    ite_false,ite_true,sub_self,zero_sub,sub_zero,D7.Zero.increment_zero,mul_one, add_right_inj] at he
  have h := congrArg TrivSqZeroExt.snd he
  simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_add,DualNumber.snd_mul,
    TrivSqZeroExt.fst_mul,D7.Zero.increment_fst,D7.Zero.increment_snd] at h
  unfold preference
  linear_combination h

end D7.RowRec
end

-- Original module D7.RowRecSelected
/-!
# The selected weights at x=0

Distinct profiles separate the selected-centre events at the ordinary
base point. We may therefore cancel their difference in the rational
function field before specializing the transverse slope to x=-1.
-/

noncomputable section
open DualNumber Polynomial
namespace D7.RowRec
open D7.Zero (pin increment RatY varY constY embedY varY_ne
  formalY formalA formalZ labelZ JointField firstJet_coeff map_state actual_side
  side_expansion statePoly sideJet off_side on_side plain chosen centreW Oriented)
open Trunk (zeroRows widths leaves)

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

def jetBase : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom

lemma jetBase_value (d : DualNumber K) : jetBase d=d.fst := rfl

lemma transit_base (s : Trunk.Side) (i : Fin 3) :
    (transit x y z a s i).fst=State.upperThree x x y z ((1+x)*a) s i := by
  change jetBase (State.side (n:=2) (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) s i)=_
  rw [State.map_side _ _ _ _ _ _ (n:=2) s i]
  simp only [jetBase_value,varyingV,varyingG,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    fst_eps,zero_mul,add_zero,D7.Zero.pin_fst]
  rfl

lemma transit_poly (s : Trunk.Side) (i : Fin 3) :
    (transit (varY K) (constY y) (constY z) (constY a) s i).fst =
      embedY K (statePoly y z a s i) := by
  rw [transit_base]
  change _=embedY K (State.side (n:=2) X X (C y) (C z) ((1+X)*C a) s i)
  rw [State.map_side _ _ _ _ _ _ (n:=2) s i,map_mul,map_add,map_one]
  rfl

lemma transit_at (hy : y≠0) (hs : leaves s=0) (i : Fin 3) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s i).fst
      (sideJet y z a 0 1 s i).fst := by
  have q := side_expansion y z a (D7.Zero.delta y) s i
  have he : eval 0 (statePoly y z a s i)=(sideJet y z a 0 1 s i).fst := by
    rw [←coeff_zero_eq_eval_zero,←(firstJet_coeff _).1,map_state,actual_side y z a hy hs,
      TrivSqZeroExt.fst_mul,D7.Zero.increment_fst,one_mul,q.main,q.constant]
  rw [transit_poly,←he]
  exact at_poly _ _

lemma preference_at {x y g : RatY K} {A B : Fin 3 → RatY K}
    {p q r : K} {f h : Fin 3 → K} (xx : AtValue 0 x p) (yy : AtValue 0 y q)
    (gg : AtValue 0 g r) (u : ∀ i, AtValue 0 (A i) (f i)) (v : ∀ i, AtValue 0 (B i) (h i)) :
    AtValue 0 (preference x y g A B) (preference p q r f h) :=
  gg.mul ((yy.mul (((u 2).mul (v 0)).sub ((u 0).mul (v 2)))).add
    (xx.mul (((u 2).mul (v 1)).sub ((u 1).mul (v 2)))))

lemma chosen_at (reg : D7.Zero.RegularShares y a) (s t : Trunk.Side) :
    preference 0 y a (fun i => (sideJet y z a 0 1 s i).fst)
      (fun i => (sideJet y z a 0 1 t i).fst)=y*(centreW y a s t-centreW y a t s) := by
  rw [preference,D7.Zero.centre_difference]
  simp only [off_side y z a reg,on_side y z a reg,TrivSqZeroExt.fst_mul,D7.Zero.pin_fst,
    D7.Zero.increment_fst]
  ring

def measured (s u : Trunk.Side) :=
  allocation (varY JointField) (constY formalY) (constY labelZ) s u

theorem measured_zero (m : Trunk.Match s t u v) (o : Oriented s t u v)
    (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v)
    (ne : widths s≠widths t) : measured s u=0 := by
  have base : formalY+formalA=labelZ*(1+formalA) := D7.Zero.tilt_condition D7.Zero.formalZ_ne
  have lift : constY formalY+constY formalA=constY labelZ*(1+constY formalA) := by
    simpa only [map_add,map_mul,map_one,RingHom.comp_apply,constY] using congrArg ((embedY JointField).comp C) base
  have hy : formalY≠0 := varY_ne _
  have h := joined_slant (transit_pair _ _ _ _ (trans_regular labelZ hy) m o l r)
    (transit_core (varY JointField) _ _ _ m lift)
  rw [D7.Zero.pin_fst,D7.Zero.pin_fst,varyingG,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    D7.Zero.pin_fst,fst_eps,zero_mul,add_zero] at h
  apply (mul_eq_zero.mp h).resolve_left
  have gg := ((at_one (0:JointField)).add (at_var 0)).mul (at_literal 0 formalA)
  rw [add_zero,one_mul] at gg
  apply (preference_at (at_var 0) (at_literal 0 formalY) gg
    (transit_at _ labelZ formalA hy o.right.1) (transit_at _ labelZ formalA hy o.right.2)).nonzero
  rw [chosen_at formalY labelZ formalA (D7.Zero.formal_shares formalZ)]
  exact mul_ne_zero hy (sub_ne_zero.mpr (D7.Zero.formal_distinct
    (.inr (fun eq => ne (o.sizesA.trans (eq.trans o.sizesB.symm))))))

end D7.RowRec
end

-- Original module D7.RowRecScoreShift
/-!
# Regular evaluation at x=-1

Every terminal edge has positive parent label and positive terminal
label, including when the shifted parent has width zero. Thus the
selected-minus-ordinary response has a regular value at minus one.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY varY_ne formalY formalZ labelZ JointField TypedTable
  edgeWeight regularEdge typeShare tableCost)
open Trunk (Kind)

def lowerEdge (k : Kind × ℕ) : Kind × ℕ := ((k.1.1-1,k.1.2),k.2)

def lowerTable (T : TypedTable) := T.map lowerEdge

def sideTable (s : Trunk.Side) := Deck.edges (Deck.bright s)

lemma side_valid (s : Trunk.Side) : ∀ e∈sideTable s, 0<e.1.1 ∧ 0<e.1.2 ∧ 0<e.2 := by
  intro e he
  obtain ⟨a,ha,h⟩ := Multiset.mem_bind.mp he
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  have k := Machine.bright_valid s a ha
  exact ⟨Multiset.card_pos.mpr (by intro eq; simp [eq] at hi),k.1,k.2 i hi⟩

lemma formal_regular : regularEdge formalY labelZ :=
  D7.Zero.edge_regular_form formalZ (D7.Zero.independent_powers _)

variable {K : Type} [Field K] {y z : K}

lemma tip_end (h : regularEdge y z) {i : ℕ} (hi : 0 < i) :
    AtValue (-1:K) (tipSlope (varY K) (constY z) i)
      ((1-z)*D7.Zero.response (z^i)) := by
  have hz : z^i≠1 := by simpa using h 0 i (by omega)
  have hi' := (at_literal (-1) z).pow i
  have hd : 1+(-1:K)*z^i≠0 := by rw [neg_one_mul,←sub_eq_add_neg]; exact sub_ne_zero.mpr hz.symm
  have hv := ((((at_literal (-1) z).sub (at_one _)).mul hi').div
    ((at_one _).add ((at_var _).mul hi')) hd)
  have eq : (z-1)*z^i/(1+(-1:K)*z^i)=(1-z)*D7.Zero.response (z^i) := by
    rw [D7.Zero.response,neg_one_mul,←sub_eq_add_neg,←neg_sub (z^i) 1,div_neg]
    ring
  rw [eq] at hv
  exact hv

lemma root_end (h : regularEdge y z) (k : Kind) (hp : 0<k.1) :
    AtValue (-1:K) (rootSlope (varY K) (constY y) (constY z) 0 k)
      (typeShare y z k) := by
  have hw : edgeWeight y z k≠1 := h _ _ (by omega)
  have w := (at_var (-1)).mul (((at_literal (-1) y).pow k.1).mul ((at_literal (-1) z).pow k.2))
  have hd : 1+(-1:K)*edgeWeight y z k≠0 := by
    rw [neg_one_mul,←sub_eq_add_neg]; exact sub_ne_zero.mpr hw.symm
  have hv := w.div ((at_one _).add w) hd
  have eq : (-1:K)*edgeWeight y z k/(1+(-1:K)*edgeWeight y z k)=typeShare y z k := by
    rw [typeShare,D7.Zero.response,neg_one_mul,←sub_eq_add_neg,←neg_sub (edgeWeight y z k) 1,
      neg_div_neg_eq]
  rw [←eq]
  exact hv

lemma shifted_end (h : regularEdge y z) (hy : y≠0) (k : Kind) (hp : 0<k.1) (hr : 0<k.2) :
    AtValue (-1:K) (rootSlope (varY K) (constY y) (constY z) 2 k)
      (typeShare y z (k.1-1,k.2)) := by
  let b := edgeWeight y z (k.1-1,k.2)
  have hn : b≠1 := h _ _ (by omega)
  have hw : edgeWeight y z k=y*b := by
    unfold b
    simp only [edgeWeight,←mul_assoc,←pow_succ',Nat.sub_add_cancel hp]
  have w := (at_var (-1)).mul (((at_literal (-1) y).pow k.1).mul ((at_literal (-1) z).pow k.2))
  have hd : y+(-1:K)*edgeWeight y z k≠0 := by
    rw [neg_one_mul,←sub_eq_add_neg,hw,←mul_one_sub]
    exact mul_ne_zero hy (sub_ne_zero.mpr hn.symm)
  have hv := w.div ((at_literal _ _).add w) hd
  have eq : (-1:K)*edgeWeight y z k/(y+(-1:K)*edgeWeight y z k)=typeShare y z (k.1-1,k.2) := by
    change _=b/(b-1)
    rw [neg_one_mul,←sub_eq_add_neg,hw,←mul_one_sub,←neg_sub b 1,mul_neg,neg_div_neg_eq,
      mul_div_mul_left _ _ hy]
  rw [←eq]
  exact hv

def shiftedCost (T : TypedTable) :=
  tableCost formalY labelZ (lowerTable T)-tableCost formalY labelZ T

lemma side_end (s : Trunk.Side) :
    AtValue (-1:JointField)
      (slant (varY JointField) (constY formalY) (constY labelZ) 2 s -
       slant (varY JointField) (constY formalY) (constY labelZ) 0 s)
      ((1-labelZ)*shiftedCost (sideTable s)) := by
  unfold slant edgeSlope shiftedCost tableCost lowerTable
  rw [Multiset.map_map,←Multiset.sum_map_sub,←Multiset.sum_map_sub,←Multiset.sum_map_mul_left]
  apply at_sum
  intro e he
  obtain ⟨hp,hr,ht⟩ := side_valid s e he
  have h := ((shifted_end formal_regular (varY_ne _) e.1 hp hr).mul
    (tip_end formal_regular ht)).sub ((root_end formal_regular e.1 hp).mul (tip_end formal_regular ht))
  simp only [Function.comp_apply,lowerEdge]
  convert h using 1
  ring

lemma side_cost_eq {s u : Trunk.Side} (h : measured s u=0) :
    shiftedCost (sideTable s)=shiftedCost (sideTable u) := by
  have v := (side_end s).sub (side_end u)
  rw [measured,allocation] at h
  rw [h] at v
  have hn : labelZ≠1 := by
    have k := formal_regular 0 1 (by decide)
    simpa using k
  exact mul_left_cancel₀ (sub_ne_zero.mpr hn.symm) (sub_eq_zero.mp (v.unique (at_zero _)))

end D7.RowRec
end

-- Original module D7.RowRecEdgeCut
/-!
# Removing the width-zero part of the shifted score

At Y=0 every term with positive width vanishes. The constant remainder
is therefore known separately. The ordinary edge-table injectivity
theorem applies to the remaining equality of positive-width costs.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY formalY formalZ labelZ LabelField TypedTable
  typeShare tableCost ValidTable table_cost_injective)

def clip (T : TypedTable) := T.filter fun e => 0<e.1.1

lemma clip_cost (T : TypedTable) : ∃ c : LabelField, tableCost formalY labelZ T =
    tableCost formalY labelZ (clip T)+constY c := by
  induction T using Multiset.induction_on with
  | empty => exact ⟨0,by simp [tableCost,clip,constY]⟩
  | cons e T ih =>
    obtain ⟨c,u⟩ := ih
    obtain ⟨⟨p,h⟩,i⟩ := e
    have add (e : Trunk.Kind × ℕ) (T : TypedTable) :
        tableCost formalY labelZ (e ::ₘ T)=
        typeShare formalY labelZ e.1*D7.Zero.response (labelZ^e.2)+tableCost formalY labelZ T := by
      simp [tableCost]
    rcases eq_zero_or_pos p with rfl|hp
    · refine ⟨D7.Zero.response (formalZ^h)*D7.Zero.response (formalZ^i)+c,?_⟩
      rw [add,u]
      have he (l : ℕ) : D7.Zero.response (labelZ^l) =
          constY (D7.Zero.response (formalZ^l)) := D7.Zero.terminal_const formalZ l
      simp only [typeShare,D7.Zero.edgeWeight,pow_zero,one_mul,he,clip,Multiset.filter_cons,
        lt_self_iff_false,ite_false,zero_add]
      simp only [constY,map_add,map_mul]
      ring
    refine ⟨c,?_⟩
    have he : clip (((p,h),i) ::ₘ T)=((p,h),i) ::ₘ clip T := by simp [clip,hp]
    rw [he,add,add,u,add_assoc]

lemma table_zero {T : TypedTable} (valid : ValidTable T) :
    AtValue (0:LabelField) (tableCost formalY labelZ T) 0 := by
  have h : AtValue (0:LabelField) (tableCost formalY labelZ T) (T.map (fun _ => (0:LabelField))).sum := by
    unfold tableCost
    apply at_sum
    intro e he
    have hp := (valid e he).1
    have v := ((at_var (0:LabelField)).pow e.1.1).mul ((at_literal 0 formalZ).pow e.1.2)
    rw [zero_pow hp.ne',zero_mul] at v
    have g := v.div (v.sub (at_one 0)) (by simp)
    have k := g.mul (at_literal 0 (D7.Zero.response (formalZ^e.2)))
    rw [zero_div,zero_mul] at k
    rw [show D7.Zero.response (labelZ^e.2) = constY (D7.Zero.response (formalZ^e.2))
      from D7.Zero.terminal_const _ _]
    exact k
  simpa [Multiset.map_const'] using h

def shortened (T : TypedTable) := clip (lowerTable T)

variable {T U : TypedTable}

lemma short_valid (q : ValidTable T) : ValidTable (shortened T) := by
  intro e he
  obtain ⟨h,k⟩ := Multiset.mem_filter.mp he
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨k,(q a ha).2⟩

lemma cross_valid (q : ValidTable T) (r : ValidTable U) :
    ValidTable (shortened T+U) := by
  intro e he
  exact (Multiset.mem_add.mp he).elim (short_valid q e) (r e)

lemma shifted_relation (q : ValidTable T) (r : ValidTable U) (eq : shiftedCost T=shiftedCost U) :
    shortened T+U=shortened U+T := by
  obtain ⟨c,hc⟩ := clip_cost (lowerTable T)
  obtain ⟨d,hd⟩ := clip_cost (lowerTable U)
  have k : tableCost formalY labelZ (shortened T+U) -
      tableCost formalY labelZ (shortened U+T) = constY (d-c) := by
    rw [shiftedCost,shiftedCost,hc,hd] at eq
    rw [D7.Zero.table_add,D7.Zero.table_add,D7.Zero.const_diff,shortened,shortened]
    linear_combination eq
  have v := (table_zero (cross_valid q r)).sub (table_zero (cross_valid r q))
  rw [k,sub_self] at v
  have e := (at_literal _ _).unique v
  rw [e,show constY (0:LabelField)=0 by simp [constY],sub_eq_zero] at k
  exact table_cost_injective (cross_valid q r) (cross_valid r q) k

end D7.RowRec
end

-- Original module D7.RowRecAllocated
/-!
# Separate terminal aggregates for different profiles

Shortening lowers the positive width by one. A last unequal table
entry therefore survives in the unshifted part, with nothing at the
next width to cancel it. This argument is independent of multiplicity.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (TypedTable ValidTable Oriented)
open Trunk (zeroRows widths)

lemma shortened_count (T : TypedTable) (p h i : ℕ) (hp : 0<p) :
    (shortened T).count ((p,h),i)=T.count ((p+1,h),i) := by
  induction T using Multiset.induction_on with
  | empty => simp [shortened,clip,lowerTable]
  | cons e T ih =>
    obtain ⟨⟨q,j⟩,k⟩ := e
    by_cases hq : 0<q-1
    · have he : shortened (((q,j),k) ::ₘ T)=((q-1,j),k) ::ₘ shortened T := by
        simp [shortened,clip,lowerTable,lowerEdge,hq]
      rw [he,Multiset.count_cons,Multiset.count_cons,ih]
      simp only [Prod.mk.injEq,show p=q-1 ↔ p+1=q by omega]
    have he : shortened (((q,j),k) ::ₘ T)=shortened T := by
      simp [shortened,clip,lowerTable,lowerEdge,hq]
    rw [he,Multiset.count_cons,ih]
    simp [show p+1≠q by omega]

variable {T U : TypedTable}

theorem shifted_injective (q : ValidTable T) (r : ValidTable U)
    (eq : shiftedCost T=shiftedCost U) : T=U := by
  have balance := shifted_relation q r eq
  let F := (T+U).toFinset.filter fun a => T.count a≠U.count a
  have mem (a : Trunk.Kind × ℕ) : a∈F ↔ T.count a≠U.count a := by
    rw [show F=_ from rfl,Finset.mem_filter]
    refine ⟨And.right, fun k => ⟨Multiset.mem_toFinset.mpr ?_,k⟩⟩
    by_contra h
    rw [Multiset.mem_add,not_or] at h
    exact k ((Multiset.count_eq_zero.mpr h.1).trans (Multiset.count_eq_zero.mpr h.2).symm)
  apply Multiset.ext.mpr
  intro a
  by_contra h
  obtain ⟨⟨⟨p,j⟩,k⟩,hF,large⟩ :=
    Finset.exists_max_image F (fun a => a.1.1) ⟨a,(mem a).mpr h⟩
  have bad := (mem _).mp hF
  have he := Multiset.mem_add.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hF).1)
  have hp : 0<p := he.elim (fun t => (q _ t).1) (fun u => (r _ u).1)
  have next : T.count ((p+1,j),k)=U.count ((p+1,j),k) := by
    by_contra hn
    exact Nat.not_succ_le_self p (large _ ((mem _).mpr hn))
  have step := congrArg (Multiset.count ((p,j),k)) balance
  rw [Multiset.count_add,Multiset.count_add,shortened_count T p j k hp,
    shortened_count U p j k hp,next] at step
  exact bad (add_left_cancel step).symm

lemma side_table_valid (s : Trunk.Side) : ValidTable (sideTable s) :=
  fun e he => ⟨(side_valid s e he).1,(side_valid s e he).2.2⟩

variable {s t u v : Trunk.Side}

theorem side_aggregates (m : Trunk.Match s t u v) (o : Oriented s t u v)
    (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v)
    (ne : widths s≠widths t) :
    Deck.Good (Deck.bright s) (Deck.bright u) ∧ Deck.Good (Deck.bright t) (Deck.bright v) := by
  have left := shifted_injective (side_table_valid s) (side_table_valid u)
    (side_cost_eq (measured_zero m o l r ne))
  change Deck.edges (Deck.bright s)=Deck.edges (Deck.bright u) at left
  have both := (o.good m).2
  rw [Deck.edges_add,Deck.edges_add,left] at both
  exact ⟨⟨by rw [Deck.bright_types,Deck.bright_types,o.first.1],left⟩,
    ⟨by rw [Deck.bright_types,Deck.bright_types,o.second.1],add_left_cancel both⟩⟩

end D7.RowRec
end

-- Original module D7.RowRecMixed
/-!
# Inputs to the positive-branch argument for a mixed double star

Align by zero rows. Equal collections permit alignment by positive
types as well. If the reciprocal sums differ, then the two profiles
are different, so every positive aggregate is separately aligned.
No relative orientation of the two type lists is required when the
zero collections differ but their reciprocal sums agree.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows widths nu leaves)
open D7.Zero (Oriented countBright neighbours)
open Deck (bright Good)

structure MixedData (s t u v : Trunk.Side) : Prop where
  trees : Trunk.Match s t u v
  bare : leaves s=0 ∧ leaves t=0
  left : Seat.Fixed s u
  right : Seat.Fixed t v
  nonempty : zeroRows s≠0 ∧ zeroRows t≠0
  total : Good (Seat.all s t) (Seat.all u v)
  types : zeroRows s=zeroRows t → neighbours s=neighbours u ∧ neighbours t=neighbours v
  separated : widths s≠widths t → Good (bright s) (bright u) ∧ Good (bright t) (bright v)

variable {s t u v : Trunk.Side}

lemma MixedData.ready (e : MixedData s t u v) : Seat.Ready s ∧ Seat.Ready t :=
  ⟨.inr e.nonempty.1,.inr e.nonempty.2⟩

lemma MixedData.aggregate (e : MixedData s t u v)
    (hne : weight (profile (zeroRows s))≠weight (profile (zeroRows t))) :
    Good (bright s) (bright u) ∧ Good (bright t) (bright v) :=
  e.separated (fun eq => hne (congrArg weight eq))

lemma MixedData.common (e : MixedData s t u v) (same : zeroRows s=zeroRows t) :
    Seat.Fixed s t ∧ Seat.Fixed s v ∧ neighbours s=neighbours u :=
  ⟨⟨e.bare.1.trans e.bare.2.symm,same⟩,
    ⟨(e.bare.1.trans e.bare.2.symm).trans e.right.1,same.trans e.right.2⟩,(e.types same).1⟩

lemma mixed_direct (m : Trunk.Match s t u v) (n : nu s t=2) (o : Oriented s t u v)
    (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v) : MixedData s t u v := by
  obtain ⟨a,b⟩ := two_nonempty n
  exact ⟨m,o.left,⟨o.left.1.trans o.right.1.symm,l⟩,⟨o.left.2.trans o.right.2.symm,r⟩,
    ⟨Multiset.card_pos.mp a,Multiset.card_pos.mp b⟩,o.good m,fun _ => ⟨o.first.1,o.second.1⟩,
    side_aggregates m o l r⟩

lemma mixed_order (m : Trunk.Match s t u v) (n : nu s t=2) (o : Oriented s t u v) :
    MixedData s t u v ∨ MixedData s t v u := by
  rcases oriented_placement m n o with ⟨l,r⟩|⟨h,l,r⟩
  · exact .inl (mixed_direct m n o l r)
  by_cases eq : zeroRows s=zeroRows t
  · exact .inl (mixed_direct m n o (eq.trans r) (eq.symm.trans l))
  obtain ⟨a,b⟩ := two_nonempty n
  refine .inr ⟨D7.Zero.exchange_right m,o.left,⟨o.left.1.trans o.right.2.symm,l⟩,
    ⟨o.left.2.trans o.right.1.symm,r⟩,⟨Multiset.card_pos.mp a,Multiset.card_pos.mp b⟩,
    ?_,fun k => (eq k).elim,fun k => (k h).elim⟩
  exact D7.Zero.bright_good_swap (o.good m)

theorem mixed_inputs (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2≤countBright s t) :
    MixedData s t u v ∨ MixedData s t v u := by
  rcases D7.Zero.mixed_orientation m n h with o|o
  · exact mixed_order m n o
  exact (mixed_order (D7.Zero.exchange_right m) n o).symm

end D7.RowRec
end

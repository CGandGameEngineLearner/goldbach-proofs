import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecPairEnd
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.SingleAt

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecStarFacts
/-!
# A single bare centre with at least one zero child

The weighted forest already aligns the star except for a one-edge
ambiguity. In that ambiguity the other centre is the only positive
inner vertex and carries all isolates.
-/

noncomputable section
namespace D7.RowRec
open Trunk (leaves widths degree zeroRows positive direct childType centreType)

structure StarData (s t u v : Trunk.Side) : Prop extends Single.One s t u v where
  present : zeroRows s≠0
  radius : degree s=degree u
  spokes : widths s=widths u
  isolates : widths t=widths v

variable {s t u v : Trunk.Side}

lemma marked_inner (e : Single.One s t u v) :
    centreType t ::ₘ ((positive s+positive t).map childType)=
      centreType v ::ₘ ((positive u+positive v).map childType) := by
  have h := congrArg (Multiset.filter fun a : Trunk.Kind => a.2≠0) e.trees.interior
  have tip (a : Trunk.Side) : (centreType a).2=leaves a := rfl
  simpa [Trunk.inner,Trunk.centres,Trunk.allChildren,Trunk.positive_types,tip,
    e.bare,e.bare',e.lit,e.lit'] using h

lemma star_factors (e : Single.One s t u v) :
    G labels (zeroRows s)*F (leaves t) labels (zeroRows t) =
      G labels (zeroRows u)*F (leaves v) labels (zeroRows v) := by
  have c : Hub.bareCount s t=Hub.bareCount u v := by
    simp [Hub.bareCount,Hub.nullity,e.bare,e.bare',e.lit,e.lit']
  simpa [Hub.first,e.bare,e.bare',e.lit,e.lit'] using Hub.leading_product labels e.trees c

lemma star_single_factor (e : Single.One s t u v)
    (hs : (zeroRows s).card=1) (hu : (zeroRows u).card=1) :
    F (leaves t) labels (zeroRows t)=F (leaves v) labels (zeroRows v) := by
  have p := star_factors e
  rw [←D7.Zero.singleton_G hs hu] at p
  exact mul_left_cancel₀ (G_nonzero (by omega)) p

lemma StarData.reversed (e : StarData s t u v) : StarData u v s t := by
  have card := congrArg Multiset.card e.spokes
  rw [Trunk.zero_widths,Trunk.zero_widths] at card
  exact ⟨e.toOne.symm,Multiset.card_pos.mp ((Multiset.card_pos.mpr e.present).trans_eq card),
    e.radius.symm,e.spokes.symm,e.isolates.symm⟩

lemma StarData.count (e : StarData s t u v) : (zeroRows s).card=(zeroRows u).card := by
  simpa only [Trunk.zero_widths] using congrArg Multiset.card e.spokes

lemma StarData.other_count (e : StarData s t u v) : (zeroRows t).card=(zeroRows v).card := by
  simpa only [Trunk.zero_widths] using congrArg Multiset.card e.isolates

structure OppositeTips (s t u v : Trunk.Side) : Prop extends Single.One s t u v where
  star : widths s={degree u}
  otherStar : widths u={degree s}
  unmatched : degree s≠degree u
  heads : centreType t=centreType v
  same : zeroRows t=zeroRows v
  nonempty : widths t≠0
  first : positive s=0
  second : positive t=0
  third : positive u=0
  fourth : positive v=0
  tips : direct t=0
  tips' : direct v=0

lemma star_alternatives (e : Single.One s t u v) (hs : zeroRows s≠0) :
    StarData s t u v ∨ OppositeTips s t u v := by
  have h := e.trees.weighted
  have w : widths s≠0 := by simpa [widths] using hs
  simp only [Trunk.configuration,Trunk.onlyStar,e.bare,e.bare',e.lit,e.lit',w,
    ite_true,ite_false] at h
  by_cases m : widths u=0
  · rw [ite_eq_left m] at h
    change False at h
    exact h.elim
  rw [ite_eq_right m,D7.Zero.same] at h
  obtain ⟨ti,k⟩ := h
  rcases k with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨e,hs,a,b,ti⟩
  by_cases same : degree s=degree u
  · exact .inl ⟨e,hs,same,by rw [a,b,same],ti⟩
  have q : D7.Zero.OneZeroEdge s t (.lateral s t (degree u)) := .left e.bare a e.lit
  have r : D7.Zero.OneZeroEdge u v (.lateral u v (degree s)) := .left e.bare' b e.lit'
  have ex := (D7.Zero.edge_orient e.trees q r (Multiset.cons_swap _ _ 0)
    (congrArg Multiset.sum ti)).2 (by simp [D7.Zero.central])
  obtain ⟨⟨n,p,o,l⟩,_,p',o',l'⟩ := ex.resolve_left same
  have z := marked_inner e
  rw [p,o,p',o',zero_add,Multiset.map_zero,Multiset.cons_zero,Multiset.cons_zero,
    Multiset.singleton_inj] at z
  have cf := star_single_factor e
    (by rw [←Trunk.zero_widths,a,Multiset.card_singleton])
    (by rw [←Trunk.zero_widths,b,Multiset.card_singleton])
  rw [show leaves t=leaves v from congrArg Prod.snd z] at cf
  exact .inr ⟨e,a,b,same,z,formal_known _ cf,n,p,o,p',o',l,l'⟩

end D7.RowRec
end

-- Original module D7.RowRecStarOrient
/-!
# Orienting the exceptional single zero edge by two ordinary evaluations

Swapping two different endpoint weights would make the positive
centre's response independent of y. Test it at y=2 and y=3, with
the terminal variable fixed at 5.
-/

noncomputable section
namespace D7.RowRec
open Trunk (leaves widths degree zeroRows positive direct childType centreType childData)
open D7.Zero (typeShare tipShares regularEdge sideEdges tableCost shares childKinds typedTable)

variable {s t u v : Trunk.Side}

lemma pure_tip_rows {c : Row} (p : positive s=0) (r : zeroRows s={c}) :
    childData s={(0,c)} := by
  rw [←Trunk.split_children,p,r,add_zero,Multiset.map_singleton]

lemma opposite_arm (y z : ℚ) {c : Row} (p : positive s=0) (r : zeroRows s={c}) :
    sideEdges y z s =
      typeShare y z (centreType s)*tipShares z (direct s)+
      typeShare y z (c.card,0)*tipShares z c+
      typeShare y z (centreType s)*typeShare y z (c.card,0) := by
  rw [D7.Zero.side_table,typedTable,D7.Zero.table_add,D7.Zero.table_part,
    childKinds,pure_tip_rows p r,
    show Deck.edges ({(0,c)}:Deck.Bag)=c.map (Prod.mk (c.card,0)) by simp [Deck.edges,childType],
    D7.Zero.table_part]
  simp [shares,childType]

lemma isolate_arm (e : OppositeTips s t u v) (y z : ℚ) : sideEdges y z t=sideEdges y z v := by
  have he : childData t=childData v := by
    rw [←Trunk.split_children,←Trunk.split_children,e.same,e.second,e.fourth]
  rw [D7.Zero.side_table,D7.Zero.side_table,typedTable,typedTable,childKinds,childKinds,
    e.heads,e.tips,e.tips',he]

lemma high_regular (y : ℚ) (hy : 1<y) : regularEdge y 5 := by
  intro i j h
  apply ne_of_gt
  rcases eq_zero_or_pos i with rfl|hi
  · rw [pow_zero,one_mul]
    exact one_lt_pow₀ (by norm_num) (by omega)
  exact one_lt_mul_of_lt_of_le (one_lt_pow₀ hy hi.ne') (one_le_pow₀ (by norm_num))

lemma share_injective {x y : ℚ} (hx : x≠1) (hy : y≠1)
    (he : D7.Zero.response x=D7.Zero.response y) : x=y := by
  rw [D7.Zero.response,D7.Zero.response,div_eq_div_iff (sub_ne_zero.mpr hx)
    (sub_ne_zero.mpr hy)] at he
  linear_combination -he

lemma distinct_heads (e : OppositeTips s t u v) (y : ℚ) (hy : 1<y) :
    typeShare y 5 (centreType s) ≠ typeShare y 5 (centreType u) := by
  intro he
  have p := Trunk.centre_positive e.trees.left
  have q := Trunk.centre_positive e.trees.left'
  change D7.Zero.response (y^degree s*5^leaves s)=D7.Zero.response (y^degree u*5^leaves u) at he
  rw [e.bare,e.bare',pow_zero,mul_one,mul_one] at he
  exact e.unmatched ((pow_right_strictMono₀ hy).injective
    (share_injective (one_lt_pow₀ hy p.ne').ne' (one_lt_pow₀ hy q.ne').ne' he))

lemma opposite_relation (e : OppositeTips s t u v) {c d : Row}
    (a : zeroRows s={c}) (b : zeroRows u={d}) (y : ℚ) (hy : 1<y) (ne : y≠5) :
    typeShare y 5 (centreType t)=tipShares 5 d-tipShares 5 (direct s) := by
  have cs : (c.card,0)=centreType u := by
    have k := e.star
    rw [widths,a,Multiset.map_singleton,Multiset.singleton_inj] at k
    exact Prod.ext k e.bare'.symm
  have du : (d.card,0)=centreType s := by
    have k := e.otherStar
    rw [widths,b,Multiset.map_singleton,Multiset.singleton_inj] at k
    exact Prod.ext k e.bare.symm
  have he := D7.Zero.all_edges_eq y 5 e.trees (high_regular y hy) (by linarith) ne
  rw [D7.Zero.allEdges,D7.Zero.allEdges,isolate_arm e,←e.heads,opposite_arm _ _ e.first a,
    opposite_arm _ _ e.third b,cs,du] at he
  have tot := e.trees.tips
  simp only [Trunk.terminals,State.tip_split,e.first,e.second,e.third,e.fourth,a,b,
    e.same,Multiset.map_zero,Multiset.sum_zero,add_zero,e.tips,e.tips',
    Multiset.sum_singleton,add_left_inj] at tot
  have hsum := congrArg (tipShares (5:ℚ)) tot
  have plus (x y : Row) : tipShares (5:ℚ) (x+y)=tipShares 5 x+tipShares 5 y := by simp [tipShares]
  rw [plus,plus] at hsum
  apply mul_left_cancel₀ (sub_ne_zero.mpr (distinct_heads e y hy))
  linear_combination he - typeShare y 5 (centreType u)*hsum

theorem opposite_excluded (e : OppositeTips s t u v) : False := by
  obtain ⟨c,a⟩ := Multiset.card_eq_one.mp
    (show (zeroRows s).card=1 by rw [←Trunk.zero_widths,e.star,Multiset.card_singleton])
  obtain ⟨d,b⟩ := Multiset.card_eq_one.mp
    (show (zeroRows u).card=1 by rw [←Trunk.zero_widths,e.otherStar,Multiset.card_singleton])
  have h : typeShare (2:ℚ) 5 (centreType t)=typeShare 3 5 (centreType t) :=
    (opposite_relation e a b 2 (by norm_num) (by norm_num)).trans
      (opposite_relation e a b 3 (by norm_num) (by norm_num)).symm
  have hp := Trunk.centre_positive e.trees.right
  change 0<degree t at hp
  have pos : 0<degree t+leaves t := by omega
  have k := share_injective (high_regular 2 (by norm_num) _ _ pos)
    (high_regular 3 (by norm_num) _ _ pos) h
  exact (pow_lt_pow_left₀ (by norm_num : (2:ℚ)<3) (by norm_num) hp.ne').ne
    (mul_right_cancel₀ (by positivity) k)

theorem star_data (e : Single.One s t u v) (h : zeroRows s≠0) : StarData s t u v :=
  (star_alternatives e h).resolve_right opposite_excluded

end D7.RowRec
end

-- Original module D7.RowRecStarJet
/-!
# Removing the known ordinary vertex factors at a single bare centre

The lit side retains its two ordinary entries. The head contributes
only in the selected entry, with its actual label and degree.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows)
open D7.Zero (pin increment sideJet commonSum typeSum centreSum baseSum posMark
  jetCore actual_side)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def rootLoad (t : Trunk.Side) := y^degree t*z^leaves t

lemma lit_profile (ht : leaves t≠0) :
    typeSum y z (State.types (n:=2) t)=rootLoad y z t+commonSum y z t := by
  have e (w : Trunk.Side) :
      typeSum y z (w.map fun b : Trunk.Limb => State.below 2 b).sum=commonSum y z w := by
    induction w using Multiset.induction_on with
    | empty => simp [typeSum,commonSum]
    | cons b w ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,D7.Zero.type_sum_add,D7.Zero.limb_sum,ih]
      simp [commonSum]
  change typeSum y z (State.label (n:=2) t ::ₘ (t.map fun b : Trunk.Limb => State.below 2 b).sum)=_
  rw [Trunk.side_level,←Multiset.singleton_add,D7.Zero.type_sum_add,e]
  simp [typeSum,Trunk.centreType,ht,rootLoad,degree]

lemma star_total (e : Single.One s t u v) :
    commonSum y z s+commonSum y z t+rootLoad y z t=
      commonSum y z u+commonSum y z v+rootLoad y z v := by
  have k := congrArg (typeSum y z) e.trees.types
  rw [D7.Zero.type_sum_add,D7.Zero.type_sum_add,D7.Zero.common_profile y z e.bare,
    D7.Zero.common_profile y z e.bare',lit_profile y z e.lit,lit_profile y z e.lit'] at k
  linear_combination k

lemma nonzero_limbs (s : Trunk.Side) (i : Fin 3) :
    State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s i =
      State.tip (pin z) i ^ leaves s *
        State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) (Trunk.active s) i := by
  have he : Multiset.replicate (leaves s) 0+Trunk.active s=s := Trunk.split_null _
  have hz : State.message eps eps (pin y) (pin z) ((1+eps)*pin a) 2 (0:Trunk.Limb)=
      State.tip (pin z) := rfl
  conv => lhs; rw [←he]
  simp [State.upperThree,hz]

lemma active_common (s : Trunk.Side) : commonSum y z (Trunk.active s)=commonSum y z s := by
  have he : Multiset.replicate (leaves s) 0+Trunk.active s=s := Trunk.split_null _
  conv => rhs; rw [←he]
  simp [commonSum,baseSum,posMark,Trunk.label,Trunk.nil_row,D7.Zero.labelSum]

lemma active_jet (s : Trunk.Side) :
    sideJet y z a eps (D7.Zero.delta y) (Trunk.active s)=sideJet y z a eps (D7.Zero.delta y) s := by
  have he : Multiset.replicate (leaves s) 0+Trunk.active s=s := Trunk.split_null _
  have pc : D7.Zero.posStars (Trunk.active s)=D7.Zero.posStars s := by
    conv => rhs; rw [←he]
    simp [D7.Zero.posStars,Trunk.label,Multiset.mem_replicate]
  have pt : centreSum y z (Trunk.active s)=centreSum y z s := by
    conv => rhs; rw [←he]
    simp [centreSum,posMark,Trunk.label]
  funext i
  simp only [sideJet,zeroRows,Trunk.children_active,pc,pt]

def litInput (t : Trunk.Side) : Fin 3 → DualNumber K :=
  ![sideJet y z a eps (D7.Zero.delta y) t 0,pin (z^leaves t)*sideJet y z a eps (D7.Zero.delta y) t 1,0]

lemma actual_lit (hy : y≠0) (ht : leaves t≠0) (i : Fin 3) :
    State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) t i =
      increment (commonSum y z t) * litInput y z a t i := by
  have no : leaves (Trunk.active t)=0 :=
    Multiset.count_eq_zero.mpr (by simp [Trunk.active])
  rw [nonzero_limbs,actual_side y z a hy no,active_common,active_jet]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [litInput,State.tip,zero_pow ht]
  ring

def starJoin (s t : Trunk.Side) :=
  State.joined eps eps (pin y) ((1+eps)*pin a)
    (sideJet y z a eps (D7.Zero.delta y) s) (litInput y z a t)

lemma actual_star (hy : y≠0) (hs : leaves s=0) (ht : leaves t≠0) :
    jetCore y z a s t = increment (commonSum y z s+commonSum y z t)*starJoin y z a s t := by
  change State.joined eps eps (pin y) ((1+eps)*pin a)
    (State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s)
    (State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) t)=_
  rw [funext (actual_side y z a hy hs),funext (actual_lit y z a hy ht),starJoin,
    State.joined,State.joined,D7.Zero.increment_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [State.transfer_scale]
  ring

lemma star_join_eq (e : Single.One s t u v) (hy : y≠0) (h : y+a=z*(1+a)) :
    increment (-rootLoad y z t)*starJoin y z a s t =
    increment (-rootLoad y z v)*starJoin y z a u v := by
  have he := D7.Zero.jet_core_eq e.trees h
  rw [actual_star _ _ _ hy e.bare e.lit,actual_star _ _ _ hy e.bare' e.lit'] at he
  apply (D7.Zero.increment_unit (commonSum y z s+commonSum y z t+rootLoad y z t)).mul_left_cancel
  conv => rhs; rw [star_total y z e]
  rwa [←mul_assoc,←mul_assoc,←D7.Zero.increment_add,←D7.Zero.increment_add, add_neg_cancel_right,add_neg_cancel_right]

end D7.RowRec
end

-- Original module D7.RowRecStarBase
/-!
# The star component and the selected positive head

The unselected contribution is an ordinary side expansion. Selection
of the lit head already costs one perturbation, so its remaining
factors need only their constant entries.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open Trunk (leaves degree widths zeroRows)
open D7.Zero (pin increment sideJet plain chosen rowWeight phi residualSum Expansion)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def starPiece (x : DualNumber K) (b : K) (s t : Trunk.Side) :=
  (sideJet y z a x b s 0+x*sideJet y z a x b s 1+
    (1+x)*pin a*sideJet y z a x b s 2)*sideJet y z a x b t 0

def starWeight (s : Trunk.Side) := plain y a s+a*chosen y s

def litWeight (t : Trunk.Side) :=
  y^(D7.Zero.posStars t).card * ((widths t).map fun p => y+a*y^p).prod

def starLabels (s : Trunk.Side) :=
  starWeight y a s*rowWeight z (phi y a) s + a*chosen y s*residualSum y z a s

def starTotal (s t : Trunk.Side) :=
  starLabels y z a s*plain y a t + starWeight y a s*plain y a t*rowWeight z (phi y a) t

lemma piece_expansion (b : K) (s t : Trunk.Side) :
    Expansion b (starPiece y z a eps b s t) (starPiece y z a eps 0 s t)
      (starPiece y z a 0 1 s t) := by
  have one := D7.Zero.one_expansion b
  have h := D7.Zero.eps_expansion b
  have f := D7.Zero.side_expansion y z a b s
  exact (((f 0).add (h.mul (f 1))).add
    (((one.add h).mul (D7.Zero.fixed_expansion b a)).mul (f 2))).mul
      (D7.Zero.side_expansion y z a b t 0)

lemma piece_known (e : StarData s t u v) : starPiece y z a eps 0 s t=starPiece y z a eps 0 u v := by
  have he (w : Trunk.Side) : sideJet y z a eps 0 w 0 =
      ((widths w).map fun p => D7.Zero.childJet y a eps p 1 0).prod := by simp [sideJet,widths]
  rw [starPiece,starPiece,D7.Zero.unmarked_side y z a e.radius e.spokes,he t,he v,e.isolates]

lemma piece_slope (h : D7.Zero.RegularShares y a) (s t : Trunk.Side) :
    (starPiece y z a 0 1 s t).fst = starWeight y a s*plain y a t ∧
    (starPiece y z a 0 1 s t).snd = starTotal y z a s t := by
  rw [starPiece,D7.Zero.off_side y z a h,D7.Zero.on_side y z a h,D7.Zero.off_side y z a h]
  simp [starTotal,starLabels,starWeight]
  ring

lemma lit_weight (t : Trunk.Side) : (sideJet y z a 0 1 t 1).fst=litWeight y a t := by
  change jetBase (sideJet y z a 0 1 t 1)=_
  rw [sideJet,map_mul,map_multiset_prod,Multiset.map_map]
  simp [jetBase_value,litWeight,widths,Multiset.map_map,D7.Zero.childJet,State.transfer,
    D7.Zero.selected]

lemma free_weight (h : D7.Zero.RegularShares y a) (s : Trunk.Side) :
    (sideJet y z a eps (D7.Zero.delta y) s 0).fst=plain y a s ∧
    (sideJet y z a eps (D7.Zero.delta y) s 2).fst=chosen y s ∧
    (sideJet y z a eps (D7.Zero.delta y) s 1).fst=litWeight y a s := by
  have eq (i : Fin 3) := D7.Zero.side_expansion y z a (D7.Zero.delta y) s i
  have lift (i : Fin 3) := (eq i).main.trans (eq i).constant
  rw [lift 0,lift 1,lift 2,D7.Zero.off_side y z a h,D7.Zero.on_side y z a h,lit_weight]
  simp

def litSurcharge (s t : Trunk.Side) :=
  (y*plain y a s + a*chosen y s)*z^leaves t*litWeight y a t -
    y*starWeight y a s*plain y a t*rootLoad y z t

def starRead (s t : Trunk.Side) :=
  y*D7.Zero.delta y * starTotal y z a s t + litSurcharge y z a s t

lemma split_star (s t : Trunk.Side) :
    starJoin y z a s t=pin y*starPiece y z a eps (D7.Zero.delta y) s t +
      eps*((pin y*sideJet y z a eps (D7.Zero.delta y) s 0+
        eps*pin y*sideJet y z a eps (D7.Zero.delta y) s 1+
        (1+eps)*pin a*sideJet y z a eps (D7.Zero.delta y) s 2)*
        pin (z^leaves t)*sideJet y z a eps (D7.Zero.delta y) t 1) := by
  simp [starJoin,State.joined,State.vertex,State.transfer,Fin.sum_univ_three,litInput,starPiece]
  ring

lemma read_sum (h : D7.Zero.RegularShares y a) (s t : Trunk.Side) :
    (increment (-rootLoad y z t)*starJoin y z a s t).snd =
      y*(starPiece y z a eps 0 s t).snd + starRead y z a s t := by
  have e := piece_expansion y z a (D7.Zero.delta y) s t
  obtain ⟨fst,snd⟩ := piece_slope y z a h s t
  simp only [split_star,DualNumber.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_one,D7.Zero.pin_fst,D7.Zero.pin_snd,D7.Zero.increment_fst,
    D7.Zero.increment_snd,fst_eps,snd_eps,e.slope,e.main,e.constant,fst,snd,
    (free_weight y z a h s).1,(free_weight y z a h s).2.1,(free_weight y z a h t).2.2,
    starRead,litSurcharge]
  ring

theorem StarData.read (e : StarData s t u v) (hy : y≠0) (h : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) : starRead y z a s t=starRead y z a u v := by
  have k := congrArg TrivSqZeroExt.snd (star_join_eq y z a e.toOne hy h)
  rw [read_sum y z a reg,read_sum y z a reg,piece_known y z a e] at k
  exact add_left_cancel k

end D7.RowRec
end

-- Original module D7.RowRecStarCompare
/-!
# A comparison regular at the terminal base point

The parameter w is the inverse of the third-state weight a. After
clearing one power of w per zero child all three products are regular
at w=0. There is no division by the star component.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows)
open D7.Zero (plain chosen rowWeight phi residualSum posStars)

variable {K : Type} [Field K] (y z a w : K) {s t u v : Trunk.Side}

def isoProduct (t : Trunk.Side) := ((widths t).map fun p => y+a*y^p).prod

def headEntry (t : Trunk.Side) := z^leaves t*y^(posStars t).card

def lowPlate (s : Trunk.Side) := ((widths s).map fun p => w+y^p).prod

def highPlate (s : Trunk.Side) := ((widths s).map fun p => w*y+y^p).prod

def topPlate (s : Trunk.Side) := w^((zeroRows s).card-1)*chosen y s

def summedLabels (s t : Trunk.Side) :=
  rowWeight z (phi y a) s+rowWeight z (phi y a) t

def slotValue (y P C F R : K) (m : ℕ) :=
  (y*P+C)*R-y*(P+C)*F*y^m

lemma raw_read (hy : y≠0) (s t : Trunk.Side) :
    starRead y z a s t =
    (1-y)*plain y a t*((plain y a s+a*chosen y s)*summedLabels y z a s t+
      a*chosen y s*residualSum y z a s) +
    headEntry y z t*slotValue y (plain y a s) (a*chosen y s) (plain y a t)
      (isoProduct y a t) (widths t).card := by
  have d : y*D7.Zero.delta y=1-y := by rw [D7.Zero.delta,mul_sub,mul_inv_cancel₀ hy,mul_one]
  rw [starRead,d,litSurcharge,litWeight,rootLoad,D7.Zero.active_count,pow_add]
  unfold starTotal starLabels starWeight summedLabels headEntry slotValue isoProduct
  ring

lemma raw_comparison (e : StarData s t u v) (hy : y≠0) (h : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) :
    (1-y)*plain y a t*((plain y a s+a*chosen y s)*
      (summedLabels y z a s t-summedLabels y z a u v)+
      a*chosen y s*(residualSum y z a s-residualSum y z a u))+
    (headEntry y z t-headEntry y z v)*slotValue y (plain y a s) (a*chosen y s)
      (plain y a t) (isoProduct y a t) (widths t).card=0 := by
  have k := e.read y z a hy h reg
  rw [raw_read _ _ _ hy,raw_read _ _ _ hy] at k
  have bt : plain y a t=plain y a v := by rw [plain,plain,e.isolates]
  have bs : plain y a s=plain y a u := by rw [plain,plain,e.spokes]
  have cs : chosen y s=chosen y u := by rw [chosen,chosen,e.radius,e.spokes]
  have it : isoProduct y a t=isoProduct y a v := by rw [isoProduct,isoProduct,e.isolates]
  rw [←bt,←bs,←cs,←it,←e.isolates] at k
  linear_combination k

lemma low_plate (ha : w*a=1) (s : Trunk.Side) :
    lowPlate y w s=w^(widths s).card*plain y a s := by
  have e (p : ℕ) : w+y^p=w*D7.Zero.offFactor y a p := by
    rw [D7.Zero.offFactor,mul_add,mul_one,←mul_assoc,ha,one_mul]
  rw [lowPlate,plain,D7.Zero.offWeight,funext e,Multiset.prod_map_mul,Multiset.map_const',
    Multiset.prod_replicate]

lemma high_plate (ha : w*a=1) (s : Trunk.Side) :
    highPlate y w s=w^(widths s).card*isoProduct y a s := by
  have e (p : ℕ) : w*y+y^p=w*(y+a*y^p) := by rw [mul_add,←mul_assoc w a,ha,one_mul]
  rw [highPlate,isoProduct,funext e,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]

lemma top_plate (ha : w*a=1) (ne : zeroRows s≠0) :
    topPlate y w s=w^(widths s).card*(a*chosen y s) := by
  have pos := Multiset.card_pos.mpr ne
  rw [topPlate,Trunk.zero_widths]
  conv => rhs; lhs; rhs; rw [←Nat.sub_add_cancel pos]
  rw [pow_succ,mul_assoc,←mul_assoc w,ha,one_mul]

lemma star_comparison (e : StarData s t u v) (hy : y≠0) (h : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) (ha : w*a=1) :
    (1-y)*lowPlate y w t*((lowPlate y w s+topPlate y w s)*
      (summedLabels y z a s t-summedLabels y z a u v)+
      topPlate y w s*(residualSum y z a s-residualSum y z a u))+
    (headEntry y z t-headEntry y z v)*slotValue y (lowPlate y w s) (topPlate y w s)
      (lowPlate y w t) (highPlate y w t) (widths t).card=0 := by
  have he := raw_comparison y z a e hy h reg
  rw [low_plate y a w ha,low_plate y a w ha,top_plate y a w ha e.present,high_plate y a w ha]
  unfold slotValue at he ⊢
  linear_combination w^(widths s).card*w^(widths t).card * he

end D7.RowRec
end

-- Original module D7.RowRecStarCurve
/-!
# The rational curve through z=1

Put w=1/a and z=1+w(y-1)/(1+w). On this curve each ordinary
child share is regular at w=0, equal to one. First differences of
label powers are computed using finite geometric sums.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY RatY varY_ne labelSum phi chosen rowWeight)
open Trunk (widths zeroRows)

variable {K : Type} [Field K]

lemma at_product {I : Type} (s : Multiset I) (u : I → RatY K) (v : I → K)
    {r : K} (h : ∀ i∈s, AtValue r (u i) (v i)) : AtValue r (s.map u).prod (s.map v).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using at_one r
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma at_fin_sum {I : Type} (s : Finset I) (u : I → RatY K) (v : I → K)
    {r : K} (h : ∀ i∈s, AtValue r (u i) (v i)) :
    AtValue r (∑ i∈s,u i) (∑ i∈s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using at_zero r
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

def geo (z : K) (n : ℕ) := ∑ i∈Finset.range n,z^i

lemma geo_identity (z : K) (n : ℕ) : (z-1)*geo z n=z^n-1 := mul_geom_sum _ _

lemma geo_difference (z : K) (n m : ℕ) : z^n-z^m=(z-1)*(geo z n-geo z m) := by
  rw [mul_sub,geo_identity,geo_identity]
  ring

lemma geo_at {z : RatY K} {r : K} (h : AtValue r z 1) (n : ℕ) :
    AtValue r (geo z n) (n:K) := by
  simpa [geo] using at_fin_sum (Finset.range n) (fun i => z^i) (fun i => (1:K)^i)
    (fun i _ => h.pow i)

def approach (y : K) := (constY y-1)/(1+varY K)
def approaching (y : K) := 1+varY K*approach y

lemma approach_at (y : K) : AtValue 0 (approach y) (y-1) := by
  simpa only [add_zero,div_one,approach] using
    ((at_literal 0 y).sub (at_one _)).div ((at_one _).add (at_var _)) (by simp)

lemma approaching_at (y : K) : AtValue 0 (approaching y) 1 := by
  simpa only [zero_mul,add_zero,approaching] using
    (at_one _).add ((at_var _).mul (approach_at y))

lemma approach_condition (y : K) :
    constY y+(varY K)⁻¹=approaching y*(1+(varY K)⁻¹) := by
  have a : 1+varY K≠0 := ((at_one 0).add (at_var 0)).nonzero (by simp)
  have b := varY_ne K
  unfold approaching approach
  field_simp
  ring

lemma share_at {y : K} (hy : y≠0) (p : ℕ) :
    D7.Zero.offFactor (constY y) (varY K)⁻¹ p≠0 ∧
    AtValue 0 (phi (constY y) (varY K)⁻¹ p) 1 := by
  have a := (at_literal 0 y).pow p
  have d := (at_var _).add a
  have b : 0+y^p≠0 := by rw [zero_add]; exact pow_ne_zero _ hy
  have k := d.nonzero b
  have t : varY K*D7.Zero.offFactor (constY y) (varY K)⁻¹ p=varY K+constY y^p := by
    rw [D7.Zero.offFactor,mul_add,mul_one,mul_inv_cancel_left₀ (varY_ne _)]
  refine ⟨right_ne_zero_of_mul (t.trans_ne k),?_⟩
  rw [phi,←mul_div_mul_left _ _ (varY_ne K),t,mul_inv_cancel_left₀ (varY_ne _)]
  simpa only [zero_add,div_self (pow_ne_zero _ hy)] using a.div d b

lemma approach_regular {y : K} (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) :
    D7.Zero.RegularShares (constY y) (varY K)⁻¹ := by
  intro p hp
  refine ⟨(share_at hy p).1,?_⟩
  exact ((at_one 0).sub ((at_literal 0 y).pow p)).nonzero (sub_ne_zero.mpr (reg p hp).symm)

lemma row_powers (T : Row) (y : K) : (T.map (fun x => y^x)).prod=y^T.sum := by
  simpa only [Multiset.map_id'] using State.product_powers T y (fun i => i)

lemma low_at (y : K) (s : Trunk.Side) :
    AtValue 0 (lowPlate (constY y) (varY K) s) (y^(widths s).sum) := by
  have e := at_product (widths s) (fun p => varY K + constY y^p)
    (fun p => 0+y^p) (fun p _ => (at_var _).add ((at_literal _ _).pow p))
  simpa [lowPlate,row_powers] using e

lemma high_at (y : K) (s : Trunk.Side) :
    AtValue 0 (highPlate (constY y) (varY K) s) (y^(widths s).sum) := by
  have e := at_product (widths s) (fun p => varY K*constY y + constY y^p)
    (fun p => 0*y+y^p) (fun p _ => ((at_var _).mul (at_literal _ _)).add ((at_literal _ _).pow p))
  simpa [highPlate,row_powers] using e

lemma chosen_at_zero (y : K) (s : Trunk.Side) : AtValue 0 (chosen (constY y) s) (chosen y s) := by
  unfold chosen D7.Zero.onWeight D7.Zero.onFactor
  exact ((at_literal _ _).pow _).mul (at_product _ _ _ fun p _ =>
    (at_one _).sub ((at_literal _ _).pow p))

def leadingPick (y : K) (s : Trunk.Side) :=
  (0:K)^((zeroRows s).card-1)*chosen y s

lemma top_at_zero (y : K) (s : Trunk.Side) :
    AtValue 0 (topPlate (constY y) (varY K) s) (leadingPick y s) :=
  ((at_var _).pow _).mul (chosen_at_zero _ _)

end D7.RowRec
end

-- Original module D7.RowRecStarMass
/-!
# The two limits of the terminal aggregates

Equal width multisets remove every constant label count. After division
by z-1 the unselected contribution at the base point is the ordinary
sum of all the labels. The selected residual needs no division.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY RatY varY_ne labelSum phi chosen rowWeight residualSum centreSum)
open Trunk (widths zeroRows)

variable {K : Type} [Field K] (y z : K) {s t u v : Trunk.Side}

def geoLabels (c : Row) := (c.map (geo z)).sum

def geoRows (f : ℕ → K) (s : Trunk.Side) :=
  ((zeroRows s).map fun c => f c.card*geoLabels z c).sum

def widthEval (f : ℕ → K) (s : Trunk.Side) :=
  ((widths s).map fun p => f p*p).sum

def geoChange (s t u v : Trunk.Side) :=
  let f := phi (constY y) (varY K)⁻¹
  geoRows (approaching y) f s + geoRows (approaching y) f t -
    (geoRows (approaching y) f u + geoRows (approaching y) f v)

def rowLoad (s : Trunk.Side) : ℕ := (zeroRows s).sum.sum

def loadGap (K : Type) [Field K] (s t u v : Trunk.Side) : K :=
  (rowLoad s+rowLoad t:K)-(rowLoad u+rowLoad v:K)

lemma geo_label (c : Row) : labelSum z c=c.card+(z-1)*geoLabels z c := by
  induction c using Multiset.induction_on with
  | empty => simp [labelSum,geoLabels]
  | cons i c ih =>
    rw [labelSum,Multiset.map_cons,Multiset.sum_cons,←labelSum,ih,Multiset.card_cons,
      Nat.cast_succ,geoLabels,geoLabels,Multiset.map_cons,Multiset.sum_cons]
    linear_combination -geo_identity z i

lemma geo_row (f : ℕ → K) (s : Trunk.Side) :
    rowWeight z f s=widthEval f s+(z-1)*geoRows z f s := by
  rw [rowWeight,widthEval,widths,Multiset.map_map,geoRows,←Multiset.sum_map_mul_left,
    ←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  rw [geo_label,Function.comp_apply]
  ring

lemma summed_change (e : StarData s t u v) :
    summedLabels (constY y) (approaching y) (varY K)⁻¹ s t-
      summedLabels (constY y) (approaching y) (varY K)⁻¹ u v=
    varY K*approach y*geoChange y s t u v := by
  simp only [summedLabels,geo_row,widthEval,e.spokes,e.isolates,geoChange]
  rw [show approaching y-1=varY K*approach y by unfold approaching;ring]
  ring

lemma geoLabels_at (c : Row) :
    AtValue 0 (geoLabels (approaching y) c) (c.sum:K) := by
  induction c using Multiset.induction_on with
  | empty => simpa [geoLabels] using at_zero (0:K)
  | cons i c ih =>
    rw [geoLabels,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Nat.cast_add]
    exact (geo_at (approaching_at y) i).add ih

lemma geoRows_at (hy : y≠0) (s : Trunk.Side) :
    AtValue 0 (geoRows (approaching y) (phi (constY y) (varY K)⁻¹) s) (rowLoad s:K) := by
  have eq (W : Side) : (W.map fun c => (c.sum:K)).sum=(W.sum.sum:K) := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons c W ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,Multiset.sum_add,Nat.cast_add]
  rw [rowLoad,←eq]
  apply at_sum
  intro c _
  simpa only [one_mul] using (share_at hy c.card).2.mul (geoLabels_at y c)

lemma geoChange_at (hy : y≠0) (s t u v : Trunk.Side) :
    AtValue 0 (geoChange y s t u v) (loadGap K s t u v) :=
  ((geoRows_at y hy s).add (geoRows_at y hy t)).sub ((geoRows_at y hy u).add (geoRows_at y hy v))

lemma type_at (s : Trunk.Side) :
    AtValue 0 (centreSum (constY y) (approaching y) s) (centreSum y 1 s) := by
  rw [D7.Zero.centre_value,D7.Zero.centre_value]
  exact at_sum _ _ _ fun i _ =>
    ((at_literal _ _).pow i.1).mul ((approaching_at y).pow i.2)

lemma path_label (c : Row) : AtValue 0 (labelSum (approaching y) c) (c.card:K) := by
  have h := at_sum c (fun i => approaching y^i) (fun i => (1:K)^i)
    (fun i _ => (approaching_at _).pow i)
  simpa [labelSum,Multiset.map_const'] using h

lemma gap_limit (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) (s : Trunk.Side) :
    AtValue 0 (rowWeight (approaching y) (D7.Zero.gap (constY y) (varY K)⁻¹) s)
      (widthEval (fun p => 1-D7.Zero.psi y p) s) := by
  rw [widthEval,widths,Multiset.map_map]
  apply at_sum
  intro c hc
  have k := (at_literal 0 y).pow c.card
  have d := k.neg.div ((at_one _).sub k)
    (sub_ne_zero.mpr (reg _ (D7.Zero.zero_row_positive hc)).symm)
  exact ((share_at hy c.card).2.sub d).mul (path_label y c)

lemma residual_at (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) (e : StarData s t u v) :
    AtValue 0 (residualSum (constY y) (approaching y) (varY K)⁻¹ s -
      residualSum (constY y) (approaching y) (varY K)⁻¹ u) (centreSum y 1 s-centreSum y 1 u) := by
  have h := ((type_at y s).sub (gap_limit y hy reg s)).sub
    ((type_at y u).sub (gap_limit y hy reg u))
  rw [widthEval,widthEval,e.spokes,sub_sub_sub_cancel_right] at h
  exact h

end D7.RowRec
end

-- Original module D7.RowRecStarPath
/-!
# The value and first difference along the curve

At zero the slot splits into finite geometric sums. The possible
correction in the degree test occurs only for a single spoke. The one
in the label test occurs only for two spokes.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows)
open D7.Zero (varY constY RatY varY_ne chosen posStars centreSum residualSum)

variable {K : Type} [Field K] (y : K) {s t u v : Trunk.Side}

def slotBase (y P C : K) (r : ℕ) := y*P*geo y r+C*geo y (r+1)

lemma slot_reduced (P C F : K) (r : ℕ) :
    slotValue y P C F F r=(1-y)*F*slotBase y P C r := by
  rw [slotValue,slotBase,geo,geo]
  have q := mul_neg_geom_sum y (r+1)
  rw [pow_succ] at q
  linear_combination -F*y*P*mul_neg_geom_sum y r-F*C*q

lemma slot_at (s t : Trunk.Side) :
    AtValue 0 (slotValue (constY y) (lowPlate (constY y) (varY K) s)
      (topPlate (constY y) (varY K) s) (lowPlate (constY y) (varY K) t)
      (highPlate (constY y) (varY K) t) (widths t).card)
    ((1-y)*y^(widths t).sum*slotBase y (y^(widths s).sum) (leadingPick y s) (widths t).card) := by
  rw [←slot_reduced]
  let h := at_literal 0 y
  let p := low_at y s
  let c := top_at_zero y s
  exact (((h.mul p).add c).mul (high_at y t)).sub
    (((h.mul (p.add c)).mul (low_at y t)).mul (h.pow _))

lemma path_head (t : Trunk.Side) :
    AtValue 0 (headEntry (constY y) (approaching y) t) (y^(posStars t).card) := by
  simpa only [one_pow,one_mul,headEntry] using
    ((approaching_at y).pow (leaves t)).mul ((at_literal _ y).pow (posStars t).card)

lemma constY_ne {y : K} (ne : y≠0) : constY y≠0 := (at_literal 0 y).nonzero ne

lemma label_path (e : StarData s t u v) (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) :
    (1-constY y)*lowPlate (constY y) (varY K) t*
      ((lowPlate (constY y) (varY K) s+topPlate (constY y) (varY K) s)*
        (varY K*approach y*geoChange y s t u v)+
      topPlate (constY y) (varY K) s*(residualSum (constY y) (approaching y) (varY K)⁻¹ s-
        residualSum (constY y) (approaching y) (varY K)⁻¹ u))+
    (headEntry (constY y) (approaching y) t-headEntry (constY y) (approaching y) v)*
      slotValue (constY y) (lowPlate (constY y) (varY K) s)
      (topPlate (constY y) (varY K) s) (lowPlate (constY y) (varY K) t)
      (highPlate (constY y) (varY K) t) (widths t).card=0 := by
  rw [←summed_change y e]
  exact star_comparison _ _ _ _ e (constY_ne hy) (approach_condition y) (approach_regular hy reg)
    (mul_inv_cancel₀ (varY_ne _))

lemma base_cancel {y : K} (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) (m : ℕ) :
    (1-y)*y^m≠0 := by
  have k := reg 1 (by decide)
  rw [pow_one] at k
  exact mul_ne_zero (sub_ne_zero.mpr k.symm) (pow_ne_zero _ hy)

theorem degree_test (e : StarData s t u v) (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) :
    leadingPick y s*(centreSum y 1 s-centreSum y 1 u)+
    (y^(posStars t).card-y^(posStars v).card)*
      slotBase y (y^(widths s).sum) (leadingPick y s) (widths t).card=0 := by
  have f := ((at_one _).sub (at_literal 0 y)).mul (low_at y t)
  have g := ((low_at y s).add (top_at_zero y s)).mul
    (((at_var _).mul (approach_at y)).mul (geoChange_at y hy s t u v))
  have k := (f.mul (g.add ((top_at_zero y s).mul (residual_at y hy reg e)))).add
    (((path_head y t).sub (path_head y v)).mul (slot_at y s t))
  rw [label_path y e hy reg] at k
  have h := k.unique (at_zero _)
  apply mul_left_cancel₀ (base_cancel hy reg (widths t).sum)
  linear_combination h

def secondPick (y : K) (s : Trunk.Side) :=
  (0:K)^((zeroRows s).card-2)*chosen y s

def nextPick (y : K) (s : Trunk.Side) :=
  (varY K)^((zeroRows s).card-2)*chosen (constY y) s

lemma next_at (s : Trunk.Side) : AtValue 0 (nextPick y s) (secondPick y s) :=
  ((at_var _).pow _).mul (chosen_at_zero _ _)

lemma let_head (eq : (posStars t).card=(posStars v).card) :
    headEntry (constY y) (approaching y) t-headEntry (constY y) (approaching y) v=
      varY K*(approach y*(geo (approaching y) (leaves t)-geo (approaching y) (leaves v))*
        constY y^(posStars t).card) := by
  rw [headEntry,headEntry,←eq,←sub_mul,geo_difference,
    show approaching y-1=varY K*approach y by unfold approaching;ring]
  ring

theorem label_test (e : StarData s t u v) (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1)
    (big : 2≤(zeroRows s).card) (eq : (posStars t).card=(posStars v).card) :
    (y-1)*y^(widths s).sum*(loadGap K s t u v +
      (leaves t-leaves v:K)*y^((posStars t).card+1)*geo y (widths t).card)+
    secondPick y s*(centreSum y 1 s-centreSum y 1 u)=0 := by
  have f := ((at_one _).sub (at_literal 0 y)).mul (low_at y t)
  have g := ((low_at y s).add (top_at_zero y s)).mul
    ((approach_at y).mul (geoChange_at y hy s t u v))
  have q := ((approach_at y).mul
    ((geo_at (approaching_at y) (leaves t)).sub (geo_at (approaching_at y) (leaves v)))).mul
      ((at_literal 0 y).pow (posStars t).card)
  have k := (f.mul (g.add ((next_at y s).mul (residual_at y hy reg e)))).add
    (q.mul (slot_at y s t))
  have h := label_path y e hy reg
  have he : topPlate (constY y) (varY K) s=varY K*nextPick y s := by
    rw [topPlate,nextPick,←mul_assoc,←pow_succ',show (zeroRows s).card-2+1=
      (zeroRows s).card-1 by omega]
  rw [let_head y eq] at h
  suffices g₀ : ∀ {Q : RatY K} {r : K}, AtValue 0 Q r → varY K*Q=0 → r=0 by
    have b := g₀ k (by rw [he] at h ⊢; linear_combination h)
    rw [show leadingPick y s=0 by
      rw [leadingPick,zero_pow (by omega : (zeroRows s).card-1≠0),zero_mul],slotBase] at b
    apply mul_left_cancel₀ (base_cancel hy reg (widths t).sum)
    rw [pow_succ]
    linear_combination b
  intro Q r he hz
  rw [(mul_eq_zero.mp hz).resolve_left (varY_ne _)] at he
  exact he.unique (at_zero _)

end D7.RowRec
end

-- Original module D7.RowRecStarValue
/-!
# Separating the degree of the positive head

At y=1 the coordinate of a selected zero star has a zero for every
spoke. Factoring one of them suffices for the degree test. The terms
attached to the bare centre agree there by the known star degree.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (formalZ varY RatY constY posStars chosen onFactor centreSum)
open Trunk (zeroRows widths degree leaves)

abbrev HeadField := D7.Zero.LabelField

lemma formal_powers (p : ℕ) (hp : 0<p) : formalZ^p≠1 :=
  fun e => hp.ne' ((D7.Zero.independent_powers ℚ) (e.trans (pow_zero _).symm))

lemma degree_base : AtValue (1:ℚ) formalZ 1 := at_var 1

lemma at_natural (n : ℕ) : AtValue (1:ℚ) (n:HeadField) n := by
  simpa [constY] using at_literal (1:ℚ) n

lemma at_geo (p : ℕ) : AtValue (1:ℚ) (geo formalZ p) p := geo_at degree_base p

lemma head_total (s : Trunk.Side) : AtValue (1:ℚ) (centreSum formalZ 1 s)
    ((D7.Zero.neighbours s).card:ℚ) := by
  rw [D7.Zero.centre_value]
  have h := at_sum (D7.Zero.neighbours s)
    (fun a => formalZ^a.1) (fun a => (1:ℚ)^a.1) (fun a _ => degree_base.pow a.1)
  simpa [D7.Zero.typeValue,Multiset.map_const'] using h

variable {s t u v : Trunk.Side}

lemma head_difference (e : StarData s t u v) :
    AtValue (1:ℚ) (centreSum formalZ 1 s-centreSum formalZ 1 u) 0 := by
  have h := (head_total s).sub (head_total u)
  rwa [D7.Zero.neighbours_card,D7.Zero.neighbours_card,e.radius,e.spokes,sub_self] at h

lemma chosen_split (s : Trunk.Side) :
    ∃ f : HeadField, ∃ a : ℚ, chosen formalZ s=(formalZ-1)^(widths s).card*f ∧ AtValue 1 f a := by
  let T := widths s
  refine ⟨formalZ^degree s*(T.map (fun p => -geo formalZ p)).prod,
    1^degree s*(T.map (fun p : ℕ => -(p:ℚ))).prod,?_,
    (degree_base.pow _).mul (at_product _ _ _ fun p _ => (at_geo p).neg)⟩
  have h (p : ℕ) : onFactor formalZ p=(formalZ-1)*(-geo formalZ p) := by
    rw [onFactor,mul_neg,geo_identity]
    ring
  unfold chosen D7.Zero.onWeight T
  rw [funext h,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  ring

lemma pick_div (s : Trunk.Side) (k i : ℕ) (bound : i≤(zeroRows s).card) :
    ∃ f : HeadField, ∃ a : ℚ, (0:HeadField)^k*chosen formalZ s=(formalZ-1)^i*f ∧ AtValue 1 f a := by
  obtain ⟨f,a,h,e⟩ := chosen_split s
  let m := (zeroRows s).card-i
  refine ⟨0^k*(formalZ-1)^m*f,0^k*(1-1)^m*a,?_,
    (((at_zero 1).pow k).mul ((degree_base.sub (at_one 1)).pow m)).mul e⟩
  rw [h,Trunk.zero_widths]
  conv => lhs; rhs; lhs; rhs; rw [←Nat.add_sub_of_le bound]
  rw [pow_add]
  unfold m
  ring

lemma leading_vanish (hs : zeroRows s≠0) :
    AtValue (1:ℚ) (leadingPick formalZ s) 0 := by
  obtain ⟨f,a,h,e⟩ := pick_div s ((zeroRows s).card-1) 1 (Multiset.card_pos.mpr hs)
  rw [leadingPick,h,pow_one]
  simpa only [sub_self,zero_mul] using (degree_base.sub (at_one 1)).mul e

lemma slot_base_value (hs : zeroRows s≠0) (t : Trunk.Side) :
    AtValue (1:ℚ) (slotBase formalZ (formalZ^(widths s).sum) (leadingPick formalZ s)
      (widths t).card) (widths t).card := by
  have h := ((degree_base.mul (degree_base.pow (widths s).sum)).mul (at_geo (widths t).card)).add
    ((leading_vanish hs).mul (at_geo ((widths t).card+1)))
  simpa only [slotBase,one_pow,one_mul,zero_mul,add_zero] using h

theorem StarData.head_count (e : StarData s t u v) (ht : zeroRows t≠0) :
    (posStars t).card=(posStars v).card := by
  have h := degree_test formalZ e (D7.Zero.varY_ne _) formal_powers
  obtain ⟨f,a,hf,hv⟩ := pick_div s ((zeroRows s).card-1) 1 (Multiset.card_pos.mpr e.present)
  rw [leadingPick,hf,pow_one,geo_difference formalZ (posStars t).card] at h
  have z := (hv.mul (head_difference e)).add
    (((at_geo (posStars t).card).sub (at_geo (posStars v).card)).mul (slot_base_value e.present t))
  have cancel {Q : HeadField} {r : ℚ} (h : AtValue 1 Q r) (eq : (formalZ-1)*Q=0) : r=0 := by
    rw [(mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr D7.Zero.formalZ_ne)] at h
    exact h.unique (at_zero _)
  have w := cancel z (by
    rw [leadingPick,hf,pow_one]
    linear_combination h)
  rw [mul_zero,zero_add] at w
  have pos : 0<(widths t).card := by rw [Trunk.zero_widths];exact Multiset.card_pos.mpr ht
  exact Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp
    ((mul_eq_zero.mp w).resolve_right (Nat.cast_ne_zero.mpr pos.ne')))

theorem StarData.head_degree (e : StarData s t u v) (ht : zeroRows t≠0) : degree t=degree v := by
  rw [D7.Zero.active_count,D7.Zero.active_count,e.head_count ht,e.isolates]

end D7.RowRec
end

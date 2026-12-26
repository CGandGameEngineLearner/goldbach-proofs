import Conjectures.ChromaticTrees.DiameterSevenReconstruction.CoreOne
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecMixed

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.SingleData
/-! # Comparison data with precisely one zero centre -/
noncomputable section
namespace D7.Single
open Trunk

structure One (s t u v : Side) : Prop where
  trees : Match s t u v
  bare : leaves s=0
  lit : leaves t≠0
  bare' : leaves u=0
  lit' : leaves v≠0

structure Prepared (s t u v : Side) : Prop where
  dark : zeroRows s=zeroRows u
  other : zeroRows t=zeroRows v
  tips : direct s=direct u
  near : centreType t ::ₘ Zero.childKinds s = centreType v ::ₘ Zero.childKinds u
  far : Zero.childKinds t = Zero.childKinds v
  head : zeroRows t≠0 → centreType t=centreType v

variable {s t u v : Side}

lemma One.symm (e : One s t u v) : One u v s t := ⟨e.trees.symm,e.bare',e.lit',e.bare,e.lit⟩

lemma Prepared.symm (e : Prepared s t u v) : Prepared u v s t :=
  ⟨e.dark.symm,e.other.symm,e.tips.symm,e.near.symm,e.far.symm,
    fun h => (e.head (e.other.symm ▸ h)).symm⟩

end D7.Single
end

-- Original module D7.SingleLayout
/-! # Locating the marked centre in a single-bare-centre comparison -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

structure Located (s t u v : Trunk.Side) : Prop extends One s t u v, Prepared s t u v where
  mark : centreType t=centreType v

structure Placed (s t u v : Trunk.Side) : Prop extends Located s t u v where
  last : direct t=direct v

variable {s t u v : Trunk.Side}

lemma kind_card (s : Trunk.Side) : (childKinds s).card=(children s).card := by
  simp [childKinds,childData]

lemma Prepared.card (p : Prepared s t u v) :
    (children s).card=(children u).card ∧ (children t).card=(children v).card := by
  have a := congrArg Multiset.card p.near
  have b := congrArg Multiset.card p.far
  simp only [Multiset.card_cons,kind_card,Nat.succ.injEq] at a b
  exact ⟨a,b⟩

lemma Prepared.dark_type (p : Prepared s t u v) (o : One s t u v) :
    centreType s=centreType u := by
  refine Prod.ext ?_ (o.bare.trans o.bare'.symm)
  change degree s=degree u
  rw [degree_eq,degree_eq,p.card.1,p.tips]

lemma Prepared.wide (p : Prepared s t u v) (o : One s t u v)
    (w : 2≤(children t).card) : direct t=direct v := by
  rcases State.branching_centres o.trees with ⟨_,b⟩|⟨a,b⟩
  · exact b.2 w
  exact (b.2 w).trans (p.tips.symm.trans (a.2 (by rw [p.card.1,←b.1]; exact w)))

lemma Located.placement (e : Located s t u v) : EdgePlacement s t u v := by
  refine ⟨e.dark_type e.toOne,e.mark,.inr ⟨?_,e.far⟩⟩
  exact (Multiset.cons_inj_right _).mp (e.mark ▸ e.near : centreType v ::ₘ childKinds s =
    centreType v ::ₘ childKinds u)

lemma Located.leaves_eq (e : Located s t u v) : leaves t=leaves v := congrArg Prod.snd e.mark

lemma around {s u : Trunk.Side} (e : childKinds s=childKinds u)
    (r : zeroRows s=zeroRows u) (h : direct s=direct u) : neighbours s=neighbours u := by
  rw [child_kinds_split,child_kinds_split,widths,widths,r] at e
  rw [neighbours_parts,neighbours_parts,h,add_left_cancel e]

lemma Located.first (e : Located s t u v) : neighbours s=neighbours u :=
  around (e.placement.layout.resolve_left (by
    intro eq
    exact e.lit ((congrArg Prod.snd eq.symm : leaves t=leaves s).trans e.bare))).1 e.dark e.tips

lemma Placed.second (e : Placed s t u v) : neighbours t=neighbours v :=
  around e.far e.other e.last

def attached (t : Trunk.Side) := (direct t).map (Prod.mk (centreType t))

lemma keep_lit (h : leaves t≠0) :
    keepPositive (typedTable t)=attached t + RowRec.sideTable t := by
  rw [typedTable,Zero.keep_add,keep_branches]
  refine congrArg (· + RowRec.sideTable t) ?_
  apply Multiset.filter_eq_self.mpr
  intro i hi
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
  exact h

lemma Located.table (e : Located s t u v) :
    RowRec.sideTable s + (attached t + RowRec.sideTable t) =
    RowRec.sideTable u + (attached v + RowRec.sideTable v) := by
  have h := congrArg keepPositive (typed_edges e.trees e.placement)
  rw [Zero.keep_add,Zero.keep_add,keep_side e.bare,keep_side e.bare',keep_lit e.lit,keep_lit e.lit'] at h
  exact h

lemma Placed.good (e : Placed s t u v) : BrightGood s t u v := by
  constructor
  · simp only [Multiset.map_add,Deck.bright_types,e.first,e.second]
  have a : attached t=attached v := by rw [attached,attached,e.last,e.mark]
  have h := e.table
  rw [add_left_comm,add_left_comm (RowRec.sideTable u),a] at h
  rw [Deck.edges_add,Deck.edges_add]
  exact add_left_cancel h

end D7.Single
end

-- Original module D7.SingleTransit
/-! # Direct leaves of a positive centre in the transverse comparison -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

lemma transit_leaf (s : Trunk.Side) (i : Fin 3) :
    transit x y z a (0 ::ₘ s) i=State.tip (pin z) i*transit x y z a s i := by
  rw [transit,State.upper_cons]
  rfl

lemma full_transit (reg : TransRegular x y z) (s : Trunk.Side) (i : Fin 3) :
    transit x y z a s i=State.tip (pin z) i ^ leaves s *
      (terminalAxis x z (brightLabels s) * axis x y z a i s * increment (slant x y z i s)) := by
  induction eq : leaves s generalizing s with
  | zero => rw [pow_zero,one_mul,transit_formula x y z a reg eq]
  | succ n ih =>
    have hm : 0∈s := Multiset.count_pos.mp (show 0<leaves s by omega)
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hm
    have he : leaves s=n := by simpa [leaves] using eq
    rw [transit_leaf,ih s he,pow_succ']
    simp [brightLabels,axis,neighbours,zeroRows,children,Trunk.nil_row,slant,
      Deck.bright,label,mul_assoc]

lemma third_vanish (h : leaves t≠0) : transit x y z a t 2=0 := State.no_third _ _ _ _ _ h

lemma ordinary_at (hy : y≠0) (r : RegularShares y a) (s : Trunk.Side) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s 0).fst (plain y a s) := by
  induction eq : leaves s generalizing s with
  | zero =>
    have h := transit_at y z a hy eq 0
    rw [off_side y z a r,TrivSqZeroExt.fst_mul,pin_fst,increment_fst,mul_one] at h
    exact h
  | succ n ih =>
    have hm : 0∈s := Multiset.count_pos.mp (show 0<leaves s by omega)
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hm
    have he : leaves s=n := by simpa [leaves] using eq
    rw [transit_leaf,show State.tip (pin (constY z)) 0=1 from rfl,one_mul]
    simpa [plain,widths,zeroRows,children,Trunk.nil_row] using ih s he

lemma Prepared.labels (p : Prepared s t u v) (o : One s t u v) :
    brightLabels s + (direct t + brightLabels t) =
    brightLabels u + (direct v + brightLabels v) := by
  have e := o.trees.tips
  rw [terminals,terminals,terminals,terminals,bright_all,bright_all,bright_all,bright_all,
    p.tips,p.dark,p.other] at e
  have cancel (c d f : Trunk.Row) (e : c+f=d+f) : c=d := add_right_cancel e
  refine cancel _ _ (direct u + ((zeroRows u).sum+(zeroRows v).sum)) ?_
  convert e using 1 <;> ac_rfl

lemma Placed.labels_eq (p : Placed s t u v) :
    brightLabels s + brightLabels t = brightLabels u + brightLabels v := by
  have h := p.labels p.toOne
  rw [add_left_comm,add_left_comm (brightLabels u),p.last] at h
  exact add_left_cancel h

end D7.Single
end

-- Original module D7.SingleJet
/-! # Separating positive typed rows after placing the centre and its direct row -/
noncomputable section
open DualNumber Polynomial
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

lemma Placed.aligned (p : Placed s t u v) (i j : Fin 3) :
    slant x y z i s+slant x y z j t = slant x y z i u+slant x y z j v+
      (chosenPart i (RowRec.allocation x y z s u)-chosenPart j (RowRec.allocation x y z s u)) := by
  have h₀ := slant_total x y z p.good 0
  have h₂ := slant_total x y z p.good 2
  rcases State.states i with rfl|rfl|rfl <;> rcases State.states j with rfl|rfl|rfl <;>
    simp [chosenPart,RowRec.allocation,slant_one] <;> first | exact h₀ | exact h₂ | linear_combination h₀ |
      linear_combination h₂

lemma Placed.transit_pair (reg : TransRegular x y z) (p : Placed s t u v) (i j : Fin 3) :
    transit x y z a s i*transit x y z a t j =
    transit x y z a u i*transit x y z a v j*
      increment (chosenPart i (RowRec.allocation x y z s u)-chosenPart j (RowRec.allocation x y z s u)) := by
  have d₁ : axis x y z a i s=axis x y z a i u := by rw [axis,axis,p.first,p.dark]
  have d₂ : axis x y z a j t=axis x y z a j v := by rw [axis,axis,p.second,p.other]
  have mul (b c f g r w k : DualNumber K) : b*f*r*(k*(c*g*w))=b*c*(f*g*k)*(r*w) := by ring
  rw [transit_formula x y z a reg p.bare,full_transit x y z a reg t,
    transit_formula x y z a reg p.bare',full_transit x y z a reg v,
    d₁,d₂,p.leaves_eq,mul,mul (terminalAxis x z (brightLabels u)),←terminalAxis_add,
    ←terminalAxis_add,p.labels_eq,←increment_add,←increment_add,p.aligned x y z i j,
    increment_add (slant x y z i u + slant x y z j v)]
  simp only [mul_assoc]

lemma formal_condition : constY formalY+constY formalA=constY labelZ*(1+constY formalA) := by
  have h : formalY+formalA=labelZ*(1+formalA) := tilt_condition formalZ_ne
  simpa only [map_add,map_mul,map_one,RingHom.comp_apply,constY] using congrArg ((embedY JointField).comp C) h

lemma plain_ne (s : Trunk.Side) : plain formalY formalA s≠0 := by
  rw [plain,offWeight,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  exact (formal_shares formalZ _ (zero_row_positive hc)).1 e

lemma chosen_ne (s : Trunk.Side) : chosen formalY s≠0 := by
  apply mul_ne_zero (pow_ne_zero _ (varY_ne _))
  rw [Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  exact (formal_shares formalZ _ (zero_row_positive hc)).2 e

lemma formalA_ne : formalA≠0 := embedY_ne (tilt_ne formalZ_ne)

end D7.Single
end

-- Original module D7.SinglePlaced
/-! # Completing a comparison with known centre row -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {s t u v : Trunk.Side}

lemma third_at {y a : K} (z : K) (hy : y≠0) (r : RegularShares y a) (h : leaves s=0) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s 2).fst (chosen y s) := by
  have k := transit_at y z a hy h 2
  rw [on_side y z a r,TrivSqZeroExt.fst_mul,pin_fst,increment_fst,mul_one] at k
  exact k

lemma transit_zero (y z a : K) (s : Trunk.Side) (i : Fin 3) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s i).fst
      (Polynomial.eval 0 (statePoly y z a s i)) := by
  rw [transit_poly]
  exact at_poly _ _

lemma Placed.measured_zero (p : Placed s t u v) : measured s u=0 := by
  have hy : formalY≠0 := varY_ne _
  have h := joined_slant (p.transit_pair _ _ _ _ (trans_regular labelZ hy))
    (transit_core (varY JointField) _ _ _ p.trees formal_condition)
  rw [pin_fst,pin_fst,varyingG,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    pin_fst,fst_eps,zero_mul,add_zero] at h
  apply (mul_eq_zero.mp h).resolve_left
  rw [preference,third_vanish _ _ _ _ p.lit',TrivSqZeroExt.fst_zero,mul_zero,mul_zero,
    sub_zero,sub_zero]
  have gg := ((at_one (0:JointField)).add (at_var 0)).mul (at_literal 0 formalA)
  have r : RegularShares formalY formalA := formal_shares formalZ
  have a := third_at labelZ hy r p.bare'
  have b := ordinary_at formalY labelZ formalA hy r v
  have c := transit_zero formalY labelZ formalA v 1
  apply (gg.mul (((at_literal 0 formalY).mul (a.mul b)).add ((at_var 0).mul (a.mul c)))).nonzero
  simp only [add_zero,one_mul,zero_mul]
  exact mul_ne_zero formalA_ne (mul_ne_zero hy (mul_ne_zero (chosen_ne u) (plain_ne v)))

theorem Placed.recover (p : Placed s t u v) : allChildren s t=allChildren u v := by
  have first := shifted_injective (side_table_valid s) (side_table_valid u)
    (side_cost_eq p.measured_zero)
  exact Seat.one_children p.trees ⟨p.bare.trans p.bare'.symm,p.dark⟩ ⟨p.leaves_eq,p.other⟩
    p.bare p.lit p.good ⟨by rw [Deck.bright_types,Deck.bright_types,p.first],first⟩

theorem Located.wide_recover (e : Located s t u v) (w : 2≤(children t).card) :
    allChildren s t=allChildren u v :=
  Placed.recover ⟨e,e.wide e.toOne w⟩

end D7.Single
end

-- Original module D7.SingleBand
/-! # The ordinary product over the positive children of the marked centre -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

def band (s : Trunk.Side) := (positive s).map childType
def front (s t : Trunk.Side) := centreType t ::ₘ neighbours s
def innerTable (s t : Trunk.Side) := sideTable s + attached t

variable {s t u v : Trunk.Side}

lemma Prepared.band_eq (p : Prepared s t u v) : band t=band v := by
  have h := p.far
  rw [child_kinds_split,child_kinds_split,widths,widths,p.other] at h
  exact add_left_cancel h

lemma Prepared.front_eq (p : Prepared s t u v) : front s t=front u v := by
  have h := p.near
  rw [child_kinds_split,child_kinds_split,widths,widths,p.dark] at h
  rw [←Multiset.singleton_add,←Multiset.singleton_add] at h
  rw [add_left_comm,add_left_comm ({centreType v}:Multiset Kind)] at h
  rw [front,front,neighbours_parts,neighbours_parts,p.tips,←Multiset.singleton_add,
    ←Multiset.singleton_add,add_left_comm,add_left_comm ({centreType v}:Multiset Kind), add_left_cancel h]

lemma band_card (s : Trunk.Side) :
    (zeroRows s).card+(band s).card=(children s).card := by
  have h := congrArg Multiset.card (split_children s)
  simpa [band,childData] using h

lemma degree_parts (s : Trunk.Side) :
    degree s=(neighbours s).card+(zeroRows s).card := by
  have h := band_card s
  rw [degree_eq,neighbours_parts,Multiset.card_add,Multiset.card_map,←band,h.symm]
  omega

variable {K : Type} [Field K] (x y z : K)
def rootMass (k : Kind) := 1+x*edgeWeight y z k
def rootChange (k : Kind) := (z-1)*edgeWeight y z k/rootMass x y z k
def mass (l : Multiset Kind) := (l.map (rootMass x y z)).prod
def changeAt (l : Multiset Kind) := (l.map (rootChange x y z)).sum

lemma mass_tips (s : Trunk.Side) :
    pin (mass x y z (neighbours s)) =
      terminalAxis x z (direct s) * pin (mass x y z (band s)) := by
  simp [mass,neighbours_parts,band,map_multiset_prod,terminalAxis,State.terminalProd,
    Function.comp_def,tipType,rootMass,edgeWeight]

lemma change_tips (s : Trunk.Side) : changeAt x y z (neighbours s) =
    form (tipSlope x z) (direct s) + changeAt x y z (band s) := by
  simp [changeAt,neighbours_parts,band,Function.comp_def,tipType,rootChange,rootMass,
    edgeWeight,form]
  rfl

lemma parent_one (reg : TransRegular x y z) (k : Kind) :
    parentTerm x y z 1 k =
      pin y * pin (rootMass x y z k) * increment (rootChange x y z k) := by
  have he := reg.ordinary k
  apply TrivSqZeroExt.ext
  · simp [parentTerm,varyingV,rootMass]
  simp [parentTerm,varyingV,rootMass,rootChange,mul_assoc,mul_div_cancel₀ _ he]

lemma parents_one (reg : TransRegular x y z) (l : Multiset Kind) :
    (l.map (parentTerm x y z 1)).prod =
      pin (y^l.card) * pin (mass x y z l) * increment (changeAt x y z l) := by
  induction l using Multiset.induction_on with
  | empty => simp [mass,changeAt]
  | cons k l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,parent_one x y z reg,ih]
    simp only [Multiset.card_cons,pow_succ,mass,changeAt,Multiset.map_cons,Multiset.sum_cons,
      Multiset.prod_cons,increment_add,map_mul]
    ring

lemma parents_zero (l : Multiset Kind) :
    (l.map (parentTerm x y z 0)).prod = pin (mass x y z l) := by
  simp [mass,rootMass,map_multiset_prod,Function.comp_def]
  rfl

end D7.Single
end

-- Original module D7.SingleFactor
/-! # Removing the common terminal product and the unselected child factors -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K)

def markerWeight (t : Trunk.Side) := y^(neighbours t).card*z^leaves t
def zeroMass (t : Trunk.Side) (i : Fin 3) :=
  ((zeroRows t).map (zeroTransit x y z a i)).prod
def directSlope (t : Trunk.Side) := form (tipSlope x z) (direct t)
def markedVector (t : Trunk.Side) : State.Vector3 (DualNumber K) :=
  ![zeroMass x y z a t 0,
    pin (markerWeight y z t) * zeroMass x y z a t 1 *
      increment (directSlope x z t + changeAt x y z (band t)),0]
def litFactor (t : Trunk.Side) :=
  terminalAxis x z (direct t + brightLabels t) * pin (mass x y z (band t))

lemma factor_markedVector (reg : TransRegular x y z) {t : Trunk.Side} (h : leaves t≠0) :
    transit x y z a t = fun j => (litFactor x y z t * increment (slant x y z 0 t)) *
      markedVector x y z a t j := by
  funext j
  rcases State.states j with rfl|rfl|rfl
  · rw [full_transit x y z a reg,axis,parents_zero,mass_tips]
    simp [State.tip,litFactor,markedVector,zeroMass,terminalAxis_add]
    ring
  · rw [full_transit x y z a reg,axis,parents_one x y z reg,mass_tips,change_tips,slant_one]
    simp [State.tip,litFactor,markedVector,zeroMass,terminalAxis_add,markerWeight,directSlope]
    ring
  simp [third_vanish x y z a h,markedVector]

def centreTerm (s t : Trunk.Side) (i : Fin 3) :=
  axis x y z a i s * State.transfer (pin x) (varyingV x z) (pin y) (varyingG x y a)
    (markedVector x y z a t) i * increment (slant x y z i s + slant x y z 0 t)

def reducedJoin (s t : Trunk.Side) :=
  ∑ i, State.vertex (pin x) (pin y) (varyingG x y a) i * centreTerm x y z a s t i

def commonFactor (s t : Trunk.Side) :=
  terminalAxis x z (brightLabels s) * litFactor x y z t

lemma factor_joined (reg : TransRegular x y z) {s t : Trunk.Side} (h : leaves s=0) (k : leaves t≠0) :
    State.joined (pin x) (varyingV x z) (pin y) (varyingG x y a)
      (transit x y z a s) (transit x y z a t)=commonFactor x y z s t * reducedJoin x y z a s t := by
  rw [State.joined,factor_markedVector x y z a reg k,reducedJoin,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transit_formula x y z a reg h,State.transfer_scale,commonFactor,centreTerm,increment_add]
  ring

lemma terminal_axis_ne (reg : TransRegular x y z) (c : Trunk.Row) :
    (terminalAxis x z c).fst≠0 := by
  have he : terminalAxis x z c=pin (State.terminalProd x z c) := by
    simp [terminalAxis,State.terminalProd,map_multiset_prod]
  rw [he,pin_fst]
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨i,_,f⟩ := Multiset.mem_map.mp h
  exact reg.tips i f

lemma commonFactor_ne (reg : TransRegular x y z) (s t : Trunk.Side) :
    (commonFactor x y z s t).fst≠0 := by
  rw [commonFactor,litFactor,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_mul,pin_fst]
  refine mul_ne_zero (terminal_axis_ne x y z reg _) (mul_ne_zero (terminal_axis_ne x y z reg _) ?_)
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨k,_,f⟩ := Multiset.mem_map.mp h
  exact reg.ordinary k f

lemma cancel_jet {b c d : DualNumber K} (h : b.fst≠0) (e : b*c=b*d) : c=d := by
  have p : TrivSqZeroExt.fst c=TrivSqZeroExt.fst d := mul_left_cancel₀ h (congrArg TrivSqZeroExt.fst e : b.fst*c.fst=b.fst*d.fst)
  have q := congrArg TrivSqZeroExt.snd e
  rw [DualNumber.snd_mul,DualNumber.snd_mul,p] at q
  exact TrivSqZeroExt.ext p (mul_left_cancel₀ h (add_right_cancel q))

lemma transverse {s t u v : Trunk.Side} (reg : TransRegular x y z)
    (o : One s t u v) (p : Prepared s t u v) (r : y+a=z*(1+a)) :
    reducedJoin x y z a s t=reducedJoin x y z a u v := by
  have he : commonFactor x y z s t=commonFactor x y z u v := by
    simp only [commonFactor,litFactor,←mul_assoc,←terminalAxis_add,p.labels o,p.band_eq]
  have h := transit_core x y z a o.trees r
  rw [factor_joined x y z a reg o.bare o.lit,factor_joined x y z a reg o.bare' o.lit',he] at h
  exact cancel_jet (commonFactor_ne x y z reg u v) h

end D7.Single
end

-- Original module D7.SingleAt
/-! # Regular specialization of the centre factors -/
noncomputable section
open DualNumber Polynomial
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {y z a : K} {s t : Trunk.Side}

lemma at_prod {I : Type} {r : K} (l : Multiset I) (u : I → RatY K) (v : I → K)
    (h : ∀ i∈l, AtValue r (u i) (v i)) : AtValue r (l.map u).prod (l.map v).prod := by
  induction l using Multiset.induction_on with
  | empty => simpa using RowRec.at_one r
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma terminal_at (z : K) (c : Trunk.Row) :
    AtValue 0 (terminalAxis (varY K) (constY z) c).fst 1 := by
  have he (x z : RatY K) : terminalAxis x z c=pin (State.terminalProd x z c) := by
    simp [terminalAxis,State.terminalProd,map_multiset_prod]
  rw [he,pin_fst]
  simpa [State.terminalProd] using at_prod (r:=(0:K)) c (fun i => 1+varY K*constY z^i) (fun _ => 1)
    (fun i _ => by simpa using (RowRec.at_one (0:K)).add ((at_var 0).mul ((at_literal 0 z).pow i)))

lemma axis_at {i : Fin 3} {b : K} (hy : y≠0) (h : leaves s=0)
    (k : AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s i).fst b) :
    AtValue 0 (axis (varY K) (constY y) (constY z) (constY a) i s).fst b := by
  rw [transit_formula _ _ _ _ (trans_regular z hy) h,TrivSqZeroExt.fst_mul,increment_fst,
    mul_one,TrivSqZeroExt.fst_mul] at k
  have e := terminal_at z (brightLabels s)
  have d := k.div e one_ne_zero
  rw [mul_div_cancel_left₀ _ (e.nonzero one_ne_zero),div_one] at d
  exact d

lemma tip_start (z : K) (j : ℕ) :
    AtValue 0 (tipSlope (varY K) (constY z) j) ((z-1)*z^j) := by
  have f := (at_literal (0:K) z).pow j
  simpa [tipSlope] using (((at_literal 0 z).sub (RowRec.at_one 0)).mul f).div
    ((RowRec.at_one _).add ((at_var _).mul f)) (by simp)

lemma form_start (z : K) (c : Trunk.Row) :
    AtValue 0 (form (tipSlope (varY K) (constY z)) c) ((z-1)*labelSum z c) := by
  rw [form,labelSum,←Multiset.sum_map_mul_left]
  exact at_sum _ _ _ (fun i _ => tip_start z i)

lemma labelZ_ne : labelZ≠1 := by
  have h := formal_regular 0 1 (by decide)
  simpa using h

lemma direct_injective (e : directSlope (varY JointField) (constY labelZ) s =
    directSlope (varY JointField) (constY labelZ) t) : direct s=direct t := by
  have a := form_start labelZ (direct s)
  rw [←directSlope,e] at a
  have h := mul_left_cancel₀ (sub_ne_zero.mpr labelZ_ne) (a.unique (form_start labelZ (direct t)))
  rw [label_lift,label_lift] at h
  exact label_injective (C_injective (embedY_inj LabelField h))

end D7.Single
end

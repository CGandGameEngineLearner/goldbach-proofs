import Conjectures.ChromaticTrees.DiameterSevenReconstruction.SingleAt
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroBareInputs

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.SingleAttach
/-! # Accounting for the attached row of the marked centre -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

lemma mark_degree (t : Trunk.Side) :
    edgeWeight y z (centreType t)=y^(zeroRows t).card*markerWeight y z t := by
  change y^(Trunk.degree t)*z^(leaves t)=_
  rw [degree_parts,add_comm,pow_add,markerWeight,mul_assoc]

lemma attached_slope (t : Trunk.Side) (i : Fin 3) :
    edgeSlope x y z i (attached t)=rootSlope x y z i (centreType t)*directSlope x z t := by
  rw [attached,edgeSlope,Multiset.map_map,directSlope,form,←Multiset.sum_map_mul_left]
  rfl

lemma no_band {t : Trunk.Side} (h : band t=0) : sideTable t=0 := by
  have e : positive t=0 := by simpa [band] using h
  rw [sideTable,bright_edges,e]
  simp [Deck.edges]

lemma Located.marker_eq (e : Located s t u v) : markerWeight y z t=markerWeight y z v := by
  have hd : Trunk.degree t=Trunk.degree v := congrArg Prod.fst e.mark
  rw [degree_parts,degree_parts,e.other] at hd
  rw [markerWeight,markerWeight,e.leaves_eq,add_right_cancel hd]

lemma Located.slope_eq (e : Located s t u v) (i : Fin 3) :
    slant x y z i s + (rootSlope x y z i (centreType t)*directSlope x z t + slant x y z i t) =
    slant x y z i u + (rootSlope x y z i (centreType t)*directSlope x z v + slant x y z i v) := by
  have h := congrArg (edgeSlope x y z i) e.table
  simp only [edgeSlope_add,attached_slope,e.mark] at h
  rw [e.mark]
  exact h

lemma Located.axis_eq (e : Located s t u v) (i : Fin 3) :
    axis x y z a i s=axis x y z a i u := by rw [axis,axis,e.first,e.dark]

lemma Located.zeroMass_eq (e : Located s t u v) (i : Fin 3) :
    zeroMass x y z a t i=zeroMass x y z a v i := by rw [zeroMass,zeroMass,e.other]

lemma Located.solo_eq (e : Located s t u v) (j : band t=0) (i : Fin 3) :
    (slant x y z i s+slant x y z 0 t)-(slant x y z i u+slant x y z 0 v) =
    -(rootSlope x y z i (centreType t))*(directSlope x z t-directSlope x z v) := by
  have f (i : Fin 3) {b : Trunk.Side} (h : band b=0) : slant x y z i b=0 := by
    change edgeSlope x y z i (sideTable b)=0
    simp [no_band h,edgeSlope]
  have k := e.slope_eq x y z i
  simp only [f _ j,f _ (e.band_eq.symm.trans j)] at k ⊢
  linear_combination k

end D7.Single
end

-- Original module D7.SingleIsolate
/-! # The extra first variation when the only child of the lit centre is zero -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K]

lemma incremental_gap (A B C : DualNumber K) (s u d f : K) :
    (A*((B+C*increment d)*increment s)).snd - (A*((B+C*increment f)*increment u)).snd =
    A.fst*((B.fst+C.fst)*(s-u)+C.fst*(d-f)) := by
  simp only [DualNumber.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add,increment_fst,increment_snd]
  ring

lemma correction (x y w b l d e p q : K)
    (hn : b+x*(y*w)≠0) (h : p = -(x*(y*w)/(b+x*(y*w)))*q) :
    (l*b*d+l*x*w*e)*p+l*x*w*e*q = l*b/(b+x*(y*w)) * (x*w*(e-y*d)*q) := by
  rw [h]
  simp only [div_eq_mul_inv]
  linear_combination -(l*x*w*e*q) * mul_inv_cancel₀ hn

variable (x y z a : K) {s t u v : Trunk.Side}

def ground (i : Fin 3) : K := if i=1 then y else 1

def ambient (s : Trunk.Side) (i : Fin 3) :=
  State.vertex (pin x) (pin y) (varyingG x y a) i * axis x y z a i s

def unselected (t : Trunk.Side) (i : Fin 3) :=
  pin (ground y i)*pin (parentBase y i) * zeroMass x y z a t 0

def selectedTerm (t : Trunk.Side) (i : Fin 3) :=
  pin (ground y i)*(if i=1 then varyingV x z else pin x)*pin (markerWeight y z t)*
    zeroMass x y z a t 1

def contribution (s t : Trunk.Side) (i : Fin 3) :=
  State.vertex (pin x) (pin y) (varyingG x y a) i * centreTerm x y z a s t i

lemma with_isolate (s t : Trunk.Side) (i : Fin 3) (j : band t=0) :
    contribution x y z a s t i = ambient x y z a s i *
      ((unselected x y z a t i + selectedTerm x y z a t i * increment (directSlope x z t)) *
      increment (slant x y z i s + slant x y z 0 t)) := by
  rcases State.states i with rfl|rfl|rfl <;>
    simp [contribution,ambient,centreTerm,unselected,selectedTerm,markedVector,
      State.transfer,j,changeAt,ground,parentBase] <;> ring

def isolateCoeff (s t : Trunk.Side) (i : Fin 3) :=
  (ambient x y z a s i).fst * (ground y i*parentBase y i/
    (parentBase y i+x*edgeWeight y z (centreType t)))

def isolateDelta (t v : Trunk.Side) :=
  x*markerWeight y z t * ((zeroMass x y z a t 1).fst-y*(zeroMass x y z a t 0).fst) *
    (directSlope x z t-directSlope x z v)

lemma Located.isolate_gap (reg : TransRegular x y z) (e : Located s t u v)
    (j : band t=0) (k : (zeroRows t).card=1) (i : Fin 3) :
    (contribution x y z a s t i).snd - (contribution x y z a u v i).snd =
    isolateCoeff x y z a s t i * isolateDelta x y z a t v := by
  have e₁ : ambient x y z a u i=ambient x y z a s i := by rw [ambient,ambient,e.axis_eq]
  have e₂ : unselected x y z a v i=unselected x y z a t i := by
    rw [unselected,unselected,e.zeroMass_eq]
  have e₃ : selectedTerm x y z a v i=selectedTerm x y z a t i := by
    rw [selectedTerm,selectedTerm,e.zeroMass_eq,e.marker_eq]
  have w : edgeWeight y z (centreType t)=y*markerWeight y z t := by
    rw [mark_degree,k,pow_one]
  have hn : parentBase y i + x*edgeWeight y z (centreType t)≠0 := by
    unfold parentBase
    split
    · exact reg.shifted _
    exact reg.ordinary _
  have q := e.solo_eq x y z j i
  rw [rootSlope,w] at q
  rw [w] at hn
  have f : (if i=1 then varyingV x z else pin x).fst=x := by split <;> simp [varyingV]
  rw [with_isolate x y z a s t i j,with_isolate x y z a u v i (e.band_eq.symm.trans j),
    e₁,e₂,e₃,incremental_gap,isolateCoeff,isolateDelta,w,mul_assoc (ambient x y z a s i).fst]
  simp only [unselected,selectedTerm,TrivSqZeroExt.fst_mul,f,pin_fst]
  exact congrArg ((ambient x y z a s i).fst * ·) (correction _ _ _ _ _ _ _ _ _ hn q)

lemma Located.isolate_zero (reg : TransRegular x y z) (e : Located s t u v)
    (j : band t=0) (k : (zeroRows t).card=1) (r : y+a=z*(1+a)) :
    (∑ i, isolateCoeff x y z a s t i) * isolateDelta x y z a t v=0 := by
  have h := transverse x y z a reg e.toOne e.toPrepared r
  rw [show reducedJoin x y z a s t=∑ i, contribution x y z a s t i from rfl,
    show reducedJoin x y z a u v=∑ i, contribution x y z a u v i from rfl,
    Fin.sum_univ_three,Fin.sum_univ_three] at h
  have p := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.snd_add] at p
  rw [Finset.sum_mul]
  simp only [←e.isolate_gap x y z a reg j k,Fin.sum_univ_three]
  linear_combination p

end D7.Single
end

-- Original module D7.SingleWeight
/-! # The two polynomial weights of the bare centre -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

def offProduct (s : Trunk.Side) := ((widths s).map (offPoly formalZ)).prod
def onProduct (s : Trunk.Side) := ((widths s).map (onPoly LabelField)).prod
def thirdWeight (s : Trunk.Side) (d : ℕ) := tiltPoly formalZ * X^d * onProduct s
def weightsAt (s : Trunk.Side) (d : ℕ) := offProduct s + thirdWeight s d

lemma off_eval (s : Trunk.Side) : eval formalZ (offProduct s)=1 := by
  rw [offProduct,←coe_evalRingHom,map_multiset_prod,Multiset.map_map]
  simp [Function.comp_def,offPoly,tiltPoly]

lemma weights_eval (s : Trunk.Side) (d : ℕ) : eval formalZ (weightsAt s d)=1 := by
  simp [weightsAt,thirdWeight,off_eval,tiltPoly]

lemma weights_ne (s : Trunk.Side) (d : ℕ) : weightsAt s d≠0 := by
  intro h
  simpa [h] using weights_eval s d

lemma off_form (s : Trunk.Side) : embedY LabelField (offProduct s)=plain formalY formalA s := by
  rw [offProduct,map_multiset_prod,Multiset.map_map,plain,offWeight]
  exact congrArg Multiset.prod (Multiset.map_congr rfl (fun p _ => (off_embed formalZ p).symm))

lemma on_form (s : Trunk.Side) :
    embedY LabelField (onProduct s)=((widths s).map (onFactor formalY)).prod := by
  rw [onProduct,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl (fun p _ => (on_embed LabelField p).symm))

lemma third_form (s : Trunk.Side) :
    embedY LabelField (thirdWeight s (degree s))=formalA*chosen formalY s := by
  rw [thirdWeight,map_mul,map_mul,map_pow,on_form,mul_assoc]
  rfl

lemma lower_form {s : Trunk.Side} (h : Alive s) :
    formalY*embedY LabelField (weightsAt s (degree s-1)) =
      formalY*plain formalY formalA s + formalA*chosen formalY s := by
  have k : 1≤degree s := centre_positive h
  have r : X*thirdWeight s (degree s-1)=thirdWeight s (degree s) := by
    rw [thirdWeight,thirdWeight,←mul_assoc,mul_left_comm X,←pow_succ',Nat.sub_add_cancel k]
  rw [weightsAt,map_add,off_form,mul_add,←third_form,←r,map_mul]
  rfl

lemma lower_ne {s : Trunk.Side} (h : Alive s) :
    formalY*plain formalY formalA s + formalA*chosen formalY s≠0 := by
  rw [←lower_form h]
  exact mul_ne_zero (varY_ne _) (embedY_ne (weights_ne _ _))

end D7.Single
end

-- Original module D7.SingleIsolateWeight
/-! # Nonvanishing of the marked contribution for a single zero child -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {s t : Trunk.Side} {y z a : K}

lemma kind_start (y z : K) (k : Kind) :
    AtValue 0 (edgeWeight (constY y) (constY z) k) (edgeWeight y z k) :=
  ((at_literal 0 y).pow _).mul ((at_literal 0 z).pow _)

lemma ambient_terms (x y z a : K) (s : Trunk.Side) (i : Fin 3) :
    (ambient x y z a s i).fst = State.vertex x y ((1+x)*a) i * (axis x y z a i s).fst := by
  rcases State.states i with rfl|rfl|rfl <;> simp [ambient,State.vertex,varyingG]

lemma coefficient_start (hy : y≠0) (hr : RegularShares y a) (h : leaves s=0) (t : Trunk.Side) :
    AtValue 0 (∑ i, isolateCoeff (varY K) (constY y) (constY z) (constY a) s t i)
      (y*plain y a s+a*chosen y s) := by
  have w := (at_var (0:K)).mul (kind_start y z (centreType t))
  have d := (RowRec.at_one (0:K)).add w
  have b := (at_literal (0:K) y).add w
  have n := axis_at hy h (ordinary_at y z a hy hr s)
  have r := axis_at hy h (transit_zero y z a s 1)
  have q := axis_at hy h (third_at z hy hr h)
  have g := ((RowRec.at_one (0:K)).add (at_var 0)).mul (at_literal 0 a)
  have k₀ := ((at_literal 0 y).mul n).mul (((RowRec.at_one _).mul (RowRec.at_one _)).div d (by simp))
  have k₁ := ((at_var _).mul r).mul (((at_literal 0 y).mul (RowRec.at_one _)).div d (by simp))
  have k₂ := (g.mul q).mul (((RowRec.at_one _).mul (at_literal 0 y)).div b (by simp [hy]))
  simpa [Fin.sum_univ_three,isolateCoeff,ambient_terms,ground,parentBase,State.vertex,hy]
    using (k₀.add k₁).add k₂

lemma mass_gap (x y z a : K) (reg : TransRegular x y z) (hn : y≠1)
    (hg : (1+x)*a≠0) (h : (zeroRows t).card=1) :
    (zeroMass x y z a t 1).fst-y*(zeroMass x y z a t 0).fst≠0 := by
  obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp h
  have hs : (State.starProd (pin x) (pin y) (pin z) c).fst≠0 := by
    have he : State.starProd (pin x) (pin y) (pin z) c=pin (State.starProd x y z c) := by
      simp [State.starProd,map_multiset_prod]
    rw [he,pin_fst]
    apply Multiset.prod_ne_zero
    intro f
    obtain ⟨i,_,eq⟩ := Multiset.mem_map.mp f
    exact (show y+x*z^i≠0 by simpa [edgeWeight] using reg.shifted (0,i)) eq
  have ne := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn.symm) hg) hs
  convert ne using 2
  simp only [zeroMass,hc,Multiset.map_singleton,Multiset.prod_singleton,zeroTransit]
  simp [State.transfer,varyingV,varyingG]
  ring

end D7.Single
end

-- Original module D7.SingleAttached
/-! # Recovery when the lit centre has a zero child -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

abbrev fx := varY JointField
abbrev fy := constY formalY
abbrev fz := constY labelZ
abbrev fa := constY formalA

lemma fy_ne : fy≠0 := (at_literal 0 formalY).nonzero (varY_ne _)
lemma fz_ne : fz≠0 := (at_literal 0 labelZ).nonzero ((at_literal 0 formalZ).nonzero (varY_ne _))
lemma fy_one : fy≠1 := by
  intro h
  have b := at_literal (0:JointField) formalY
  rw [←fy,h] at b
  exact varY_ne_one LabelField (b.unique (RowRec.at_one _))

lemma fg_ne : (1+fx)*fa≠0 :=
  (((RowRec.at_one (0:JointField)).add (at_var _)).mul (at_literal 0 formalA)).nonzero
    (by simp [formalA_ne])

lemma regular : TransRegular fx fy fz := trans_regular labelZ (varY_ne _)

variable {s t u v : Trunk.Side}

lemma Located.solo_row (e : Located s t u v) (j : band t=0) (k : (zeroRows t).card=1) :
    direct t=direct v := by
  have h := e.isolate_zero fx fy fz fa regular j k formal_condition
  have r : RegularShares formalY formalA := formal_shares formalZ
  have c := (coefficient_start (z:=labelZ) (varY_ne _) r e.bare t).nonzero (lower_ne e.trees.left)
  have q := (mul_eq_zero.mp h).resolve_left c
  have w : markerWeight fy fz t≠0 := mul_ne_zero (pow_ne_zero _ fy_ne) (pow_ne_zero _ fz_ne)
  have m := mass_gap fx fy fz fa regular fy_one fg_ne k
  exact direct_injective (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left
    (mul_ne_zero (mul_ne_zero (varY_ne _) w) m)))

theorem with_zero_child (o : One s t u v) (p : Prepared s t u v) (h : zeroRows t≠0) :
    allChildren s t=allChildren u v := by
  have e : Located s t u v := ⟨o,p,p.head h⟩
  by_cases b : 2≤(children t).card
  · exact e.wide_recover b
  have n := band_card t
  have a := Multiset.card_pos.mpr h
  have j : band t=0 := Multiset.card_eq_zero.mp (by omega)
  exact Placed.recover ⟨e,e.solo_row j (by omega)⟩

end D7.Single
end

-- Original module D7.SingleUnmarked
/-! # The lit centre as a marked member of the near type list -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

structure Free (s t u v : Trunk.Side) : Prop extends One s t u v, Prepared s t u v where
  free : zeroRows t=0

variable {s t u v : Trunk.Side}

lemma Free.symm (e : Free s t u v) : Free u v s t :=
  ⟨e.toOne.symm,e.toPrepared.symm,e.other.symm.trans e.free⟩

lemma Free.present (e : Free s t u v) : band t≠0 := by
  intro h
  have a := band_card t
  rw [e.free,h,Multiset.card_zero,zero_add] at a
  exact e.trees.right (Multiset.card_eq_zero.mp a.symm)

lemma Free.located (e : Free s t u v) (h : centreType t=centreType v) : Located s t u v :=
  ⟨e.toOne,e.toPrepared,h⟩

variable {K : Type} [Field K] (x y z a : K)

def markedBase (s t : Trunk.Side) (i : Fin 3) :=
  (ambient x y z a s i * parentTerm x y z i (centreType t)).fst

def markedSlope (s t : Trunk.Side) (i : Fin 3) :=
  edgeSlope x y z i (innerTable s t) + slant x y z 0 t +
    rootSlope x y z i (centreType t)*changeAt x y z (band t)

lemma Prepared.base_eq (e : Prepared s t u v) (i : Fin 3) :
    ambient x y z a s i * parentTerm x y z i (centreType t) =
    ambient x y z a u i * parentTerm x y z i (centreType v) := by
  have h := congrArg (fun l => (Multiset.map (parentTerm x y z i) l).prod) e.front_eq
  simp only [front,Multiset.map_cons,Multiset.prod_cons] at h
  rw [ambient,ambient,axis,axis,e.dark]
  linear_combination State.vertex (pin x) (pin y) (varyingG x y a) i *
    ((zeroRows u).map (zeroTransit x y z a i)).prod * h

lemma free_term (reg : TransRegular x y z) (s : Trunk.Side) (h : zeroRows t=0) (i : Fin 3) :
    contribution x y z a s t i =
      ambient x y z a s i * parentTerm x y z i (centreType t) *
        increment (markedSlope x y z s t i) := by
  have w : markerWeight y z t=edgeWeight y z (centreType t) := by
    rw [mark_degree,h,Multiset.card_zero,pow_zero,one_mul]
  have he : markedVector x y z a t =
      ![1,pin (edgeWeight y z (centreType t))*
        increment (directSlope x z t+changeAt x y z (band t)),0] := by
    simp [markedVector,zeroMass,h,w]
  rw [contribution,centreTerm,he,parent_increment x y z a reg,ambient,markedSlope,innerTable,
    edgeSlope_add,attached_slope,mul_add,increment_add,increment_add,increment_add,
    increment_add,increment_add]
  unfold slant sideTable
  ring

theorem Free.marked_identity (reg : TransRegular x y z) (r : y+a=z*(1+a)) (e : Free s t u v) :
    ∑ i, markedBase x y z a s t i*(markedSlope x y z s t i-markedSlope x y z u v i)=0 := by
  have h := transverse x y z a reg e.toOne e.toPrepared r
  change ∑ i, contribution x y z a s t i=∑ i, contribution x y z a u v i at h
  simp only [free_term x y z a reg s e.free,free_term x y z a reg u e.symm.free,
    ←e.base_eq x y z a,Fin.sum_univ_three] at h
  have k := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul,increment_snd,increment_fst] at k
  rw [Fin.sum_univ_three]
  unfold markedBase
  linear_combination k

end D7.Single
end

-- Original module D7.SingleDivision
/-! # Removing the common variable X from the marked equation -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K)

def reducedRoot (i : Fin 3) (k : Kind) :=
  edgeWeight y z k/(parentBase y i+x*edgeWeight y z k)

def reducedEdges (i : Fin 3) (T : TypedTable) :=
  (T.map fun r => reducedRoot x y z i r.1*tipSlope x z r.2).sum

def reducedSlope (s t : Trunk.Side) (i : Fin 3) :=
  reducedEdges x y z i (innerTable s t) + reducedEdges x y z 0 (sideTable t) +
    reducedRoot x y z i (centreType t)*changeAt x y z (band t)

def edgeSumAt (T : TypedTable) := (T.map fun r => edgeWeight y z r.1*z^r.2).sum

def bandSum (t : Trunk.Side) := ((band t).map (edgeWeight y z)).sum

def markValue (s t : Trunk.Side) :=
  edgeSumAt y z (innerTable s t) + edgeWeight y z (centreType t)*bandSum y z t

def markLimit (s t : Trunk.Side) (i : Fin 3) :=
  (z-1)*(markValue y z s t/parentBase y i + edgeSumAt y z (sideTable t))

lemma reduce_root (i : Fin 3) (k : Kind) :
    rootSlope x y z i k=x*reducedRoot x y z i k := by
  rw [rootSlope,reducedRoot,mul_div_assoc]

lemma reduce_edges (i : Fin 3) (T : TypedTable) :
    edgeSlope x y z i T=x*reducedEdges x y z i T := by
  rw [edgeSlope,reducedEdges,←Multiset.sum_map_mul_left]
  simp only [reduce_root,mul_assoc]

lemma reduce_mark (s t : Trunk.Side) (i : Fin 3) :
    markedSlope x y z s t i=x*reducedSlope x y z s t i := by
  rw [markedSlope,slant,reduce_edges,reduce_edges,reduce_root,reducedSlope,sideTable]
  ring

variable {s t u v : Trunk.Side}

lemma Free.reduce_marked (reg : TransRegular x y z) (r : y+a=z*(1+a)) (hx : x≠0)
    (e : Free s t u v) :
    ∑ i, markedBase x y z a s t i*(reducedSlope x y z s t i-reducedSlope x y z u v i)=0 := by
  have h := e.marked_identity x y z a reg r
  simp only [reduce_mark,←mul_sub] at h
  apply mul_left_cancel₀ hx
  rw [mul_zero,Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)).trans h

lemma start_root {y : K} (hy : y≠0) (i : Fin 3) (k : Kind) :
    AtValue 0 (reducedRoot (varY K) (constY y) (constY z) i k)
      (edgeWeight y z k / parentBase y i) := by
  have e := kind_start y z k
  have b : AtValue 0 (parentBase (constY y) i) (parentBase y i) := by
    unfold parentBase
    split
    · exact at_literal _ _
    exact RowRec.at_one _
  have h : parentBase y i≠0 := by unfold parentBase;split <;> simp [hy]
  unfold reducedRoot
  simpa only [zero_mul,add_zero] using e.div (b.add ((at_var 0).mul e)) (by simp [h])

lemma start_edges {y : K} (hy : y≠0) (i : Fin 3) (T : TypedTable) :
    AtValue 0 (reducedEdges (varY K) (constY y) (constY z) i T)
      ((z-1)*edgeSumAt y z T/parentBase y i) := by
  rw [reducedEdges,edgeSumAt,div_eq_mul_inv,←Multiset.sum_map_mul_left,←Multiset.sum_map_mul_right]
  apply at_sum
  intro k _
  convert (start_root z hy i k.1).mul (tip_start z k.2) using 1
  ring

end D7.Single
end

-- Original module D7.SingleLimit
/-! # Constant term of the divided transverse comparison -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {y z a : K} {s t u v : Trunk.Side}

lemma start_band (y z : K) (t : Trunk.Side) :
    AtValue 0 (changeAt (varY K) (constY y) (constY z) (band t)) ((z-1)*bandSum y z t) := by
  rw [changeAt,bandSum,←Multiset.sum_map_mul_left]
  apply at_sum
  intro k _
  have w := kind_start y z k
  unfold rootChange rootMass
  simpa using (((at_literal 0 z).sub (RowRec.at_one 0)).mul w).div
    ((RowRec.at_one _).add ((at_var _).mul w)) (by simp)

lemma start_slope (z : K) (hy : y≠0) (s t : Trunk.Side) (i : Fin 3) :
    AtValue 0 (reducedSlope (varY K) (constY y) (constY z) s t i) (markLimit y z s t i) := by
  have e := ((start_edges z hy i (innerTable s t)).add (start_edges z hy 0 (sideTable t))).add
    ((start_root z hy i (centreType t)).mul (start_band y z t))
  unfold reducedSlope markLimit markValue
  convert e using 1
  rw [show parentBase y 0=1 from rfl]
  ring

lemma ambient_formula (x y z a : K) (s t : Trunk.Side) (i : Fin 3) :
    markedBase x y z a s t i =
    State.vertex x y ((1+x)*a) i * (axis x y z a i s).fst *
      (ground y i * (parentBase y i + x*edgeWeight y z (centreType t))) := by
  rw [markedBase,TrivSqZeroExt.fst_mul,ambient_terms]
  rcases State.states i with rfl|rfl|rfl <;> simp [State.vertex,parentTerm,parentBase,ground,varyingV]

def baseLimit (y a : K) (s : Trunk.Side) : Fin 3 → K :=
  ![y*plain y a s,0,a*chosen y s*y]

lemma start_base (z : K) (hy : y≠0) (r : RegularShares y a)
    (h : leaves s=0) (t : Trunk.Side) (i : Fin 3) :
    AtValue 0 (markedBase (varY K) (constY y) (constY z) (constY a) s t i)
      (baseLimit y a s i) := by
  have w := (at_var (0:K)).mul (kind_start y z (centreType t))
  have d := (RowRec.at_one (0:K)).add w
  have b := (at_literal (0:K) y).add w
  have n := axis_at hy h (ordinary_at y z a hy r s)
  have f := axis_at hy h (transit_zero y z a s 1)
  have q := axis_at hy h (third_at z hy r h)
  have g := ((RowRec.at_one (0:K)).add (at_var 0)).mul (at_literal 0 a)
  rw [ambient_formula]
  rcases State.states i with rfl|rfl|rfl
  · simpa [State.vertex,ground,parentBase,baseLimit] using ((at_literal 0 y).mul n).mul d
  · simpa [State.vertex,ground,parentBase,baseLimit] using
      ((at_var _).mul f).mul ((at_literal 0 y).mul d)
  simpa [State.vertex,ground,parentBase,baseLimit] using (g.mul q).mul b

theorem Free.first_mark (e : Free s t u v) :
    ∑ i, baseLimit formalY formalA s i *
      (markLimit formalY labelZ s t i-markLimit formalY labelZ u v i)=0 := by
  have h := e.reduce_marked fx fy fz fa regular formal_condition (varY_ne _)
  have f (i : Fin 3) := (start_base labelZ (varY_ne _) (formal_shares formalZ)
    e.bare t i).mul ((start_slope labelZ (varY_ne _) s t i).sub
    (start_slope labelZ (varY_ne _) u v i))
  rw [Fin.sum_univ_three] at h ⊢
  have k := ((f 0).add (f 1)).add (f 2)
  change AtValue 0 (_ + _ + _) (_ + _ + _) at k
  exact k.unique (h.symm ▸ (at_zero _))

end D7.Single
end

-- Original module D7.SinglePolynomial
/-! # A polynomial equation for the position of the lit centre -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

abbrev RecordPoly := Polynomial LabelField
def edgeIndex (a : Kind × ℕ) : Kind := (a.1.1,a.1.2+a.2)
def edgePoly (T : TypedTable) := neighbourPoly (T.map edgeIndex)

def farChange (t v : Trunk.Side) := edgePoly (sideTable t)-edgePoly (sideTable v)
def nearChange (s t u v : Trunk.Side) := edgePoly (innerTable s t)-edgePoly (innerTable u v)
def markChange (t v : Trunk.Side) :=
  typePower formalZ (centreType t)-typePower formalZ (centreType v)
def markedChange (s t u v : Trunk.Side) :=
  nearChange s t u v+markChange t v*neighbourPoly (band t)

lemma edge_add (A B : TypedTable) : edgePoly (A+B)=edgePoly A+edgePoly B := by
  simp [edgePoly,neighbourPoly]

lemma edge_form (T : TypedTable) :
    embedY LabelField (edgePoly T)=edgeSumAt formalY labelZ T := by
  simp [edgePoly,neighbourPoly,edgeSumAt,edgeIndex,formalY,varY,labelZ,constY,
    edgeWeight,map_multiset_sum,Function.comp_def,pow_add,mul_assoc]

lemma band_form (t : Trunk.Side) :
    embedY LabelField (neighbourPoly (band t))=bandSum formalY labelZ t := by
  simp [neighbourPoly,bandSum,formalY,varY,labelZ,constY,map_multiset_sum]
  rfl

variable {s t u v : Trunk.Side}

lemma Prepared.mark_form (p : Prepared s t u v) :
    embedY LabelField (markedChange s t u v)=markValue formalY labelZ s t-markValue formalY labelZ u v := by
  have r : bandSum formalY labelZ t=bandSum formalY labelZ v := by rw [bandSum,bandSum,p.band_eq]
  rw [markedChange,nearChange,markChange,map_add,map_sub,map_mul,map_sub,edge_form,edge_form,
    ←edge_weight_form,←edge_weight_form,band_form,markValue,markValue,r]
  unfold formalY labelZ
  ring

lemma split_limit {K : Type} [Field K] (x y a p c A B D E : K) (hy : y≠0)
    (h : y*p*((x-1)*(A/1+D)-(x-1)*(B/1+E))+0+
      a*c*y*((x-1)*(A/y+D)-(x-1)*(B/y+E))=0) (hx : x≠1) :
    y*(p+a*c)*(D-E)+(y*p+a*c)*(A-B)=0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  rw [mul_zero]
  have h₁ : y*(A/y)=A := mul_div_cancel₀ _ hy
  have h₂ : y*(B/y)=B := mul_div_cancel₀ _ hy
  linear_combination h - a*c*(x-1)*h₁ + a*c*(x-1)*h₂

theorem Free.polynomial (e : Free s t u v) :
    weightsAt s (degree s)*farChange t v + weightsAt s (degree s-1)*markedChange s t u v=0 := by
  have h := e.first_mark
  simp only [Fin.sum_univ_three,baseLimit,markLimit,show parentBase formalY 0=1 from rfl,
    show parentBase formalY 2=formalY from rfl,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,zero_mul] at h
  have q := split_limit _ _ _ _ _ _ _ _ _ (varY_ne _) h labelZ_ne
  apply embedY_inj LabelField
  apply mul_left_cancel₀ (show formalY≠0 from varY_ne _)
  rw [map_zero,mul_zero,map_add,map_mul,map_mul,mul_add,←mul_assoc formalY (embedY LabelField
    (weightsAt s (degree s-1))),lower_form e.trees.left,e.mark_form,farChange,map_sub,
    edge_form,edge_form,weightsAt,map_add,off_form,third_form,←mul_assoc]
  exact q

end D7.Single
end

-- Original module D7.SingleRegular
/-! # Rational functions regular at a point in the algebraic closure -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

abbrev Point := AlgebraicClosure LabelField

def RegularAt (a : Point) (f : JointField) : Prop :=
  ∃ p q : RecordPoly, poleEval a q≠0 ∧ f*embedY LabelField q=embedY LabelField p

variable {a : Point} {f g : JointField}

lemma reg_poly (a : Point) (p : RecordPoly) : RegularAt a (embedY LabelField p) :=
  ⟨p,1,by simp,by simp⟩

lemma reg_const (a : Point) (c : LabelField) : RegularAt a (constY c) := reg_poly a (C c)

lemma reg_zero (a : Point) : RegularAt a 0 := by simpa using reg_poly a 0

lemma RegularAt.mul (e : RegularAt a f) (h : RegularAt a g) : RegularAt a (f*g) := by
  obtain ⟨p,q,k,d⟩ := e
  obtain ⟨r,s,l,b⟩ := h
  exact ⟨p*r,q*s,by rw [map_mul];exact mul_ne_zero k l,
    by rw [map_mul,map_mul,mul_mul_mul_comm,d,b]⟩

lemma RegularAt.add (e : RegularAt a f) (h : RegularAt a g) : RegularAt a (f+g) := by
  obtain ⟨p,q,k,d⟩ := e
  obtain ⟨r,s,l,b⟩ := h
  exact ⟨p*s+r*q,q*s,by rw [map_mul];exact mul_ne_zero k l,
    by rw [map_add,map_mul,map_mul,map_mul,←d,←b];ring⟩

lemma RegularAt.sub (e : RegularAt a f) (h : RegularAt a g) : RegularAt a (f-g) := by
  simpa [sub_eq_add_neg] using e.add ((reg_poly a (-1)).mul h)

lemma reg_list {α : Type} {l : Multiset α} (b : α → JointField)
    (h : ∀ i∈l, RegularAt a (b i)) : RegularAt a (l.map b).sum := by
  induction l using Multiset.induction_on with
  | empty => simpa using reg_zero a
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self ..)).add (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma share_fraction {k : Kind} (h : 0<k.1) :
    typeShare formalY labelZ k * embedY LabelField (typePole formalZ k)=
    embedY LabelField (typePower formalZ k) := by
  have he : edgeWeight formalY labelZ k=embedY LabelField (typePower formalZ k) :=
    edge_weight_form _ _
  rw [typeShare,Zero.response,he]
  have hn := embedY_ne (type_den_ne formalZ h)
  rw [typePole,map_sub,map_one] at hn ⊢
  exact div_mul_cancel₀ _ hn

lemma reg_share {k : Kind} (h : 0<k.1) (r : poleEval a (typePower formalZ k)≠1) :
    RegularAt a (typeShare formalY labelZ k) :=
  ⟨_,_,by rw [typePole,map_sub,map_one];exact sub_ne_zero.mpr r,share_fraction h⟩

lemma reg_max {S : Finset Kind} {k : Kind} (hk : k∈S) (hp : ∀ j∈S, 0<j.1)
    (ha : poleEval a (typePower formalZ k)=1)
    (hu : ∀ j∈S, poleEval a (typePower formalZ j)=1 → j=k)
    (c : Kind → LabelField)
    (h : RegularAt a (∑ j∈S, typeShare formalY labelZ j*constY (c j))) : c k=0 := by
  by_contra hn
  obtain ⟨p,q,hq,e⟩ := h
  have f : (∑ j∈S, typedTerm formalZ S c j) * q=p*typedBase formalZ S := by
    apply embedY_inj LabelField
    rw [map_mul,map_mul,map_sum,←e,mul_right_comm _ (embedY LabelField q)]
    apply congrArg (· * embedY LabelField q)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => (typed_clear formalZ c hi (hp i hi)).symm)
  have g := congrArg (poleEval a) f
  have hz : poleEval a (typedBase formalZ S)=0 := by
    rw [typedBase,map_prod,Finset.prod_eq_zero hk]
    rw [typePole,map_sub,map_one,ha,sub_self]
  rw [map_mul,map_mul,hz,mul_zero,map_sum,Finset.sum_eq_single_of_mem k hk] at g
  · exact (mul_ne_zero (term_chosen formalZ c ha hn hu) hq) g
  exact fun j _ he => term_else formalZ c hk he ha

end D7.Single
end

-- Original module D7.SingleHigh
/-! # Equality of all typed rows above a prescribed width -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

def LowPoles (N : ℕ) (f : JointField) : Prop :=
  ∀ a : Point, (∀ k : Kind, 0<k.1 → k.1≤N → poleEval a (typePower formalZ k)≠1) → RegularAt a f

variable {N : ℕ} {S : Finset Kind}

theorem high_shares (c : Kind → LabelField) (hp : ∀ j∈S, 0<j.1)
    (h : LowPoles N (∑ j∈S, typeShare formalY labelZ j*constY (c j))) :
    ∀ j∈S, N<j.1 → c j=0 := by
  let _ := label_char_zero
  intro i hi ht
  by_contra he
  let T := S.filter fun k => c k≠0
  have mem (k : Kind) (hk : k∈T) := Finset.mem_filter.mp hk
  have hn : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  obtain ⟨k,hk,big⟩ := Finset.exists_max_image T Prod.fst hn
  have positive (j : Kind) (hj : j∈T) := hp j (mem j hj).1
  have large : N<k.1 := ht.trans_le (big i (Finset.mem_filter.mpr ⟨hi,he⟩))
  obtain ⟨a,ha,u⟩ := separating_pole formalZ (positive k hk) (varY_ne _)
  have inj : Function.Injective (fun n : ℕ => formalZ^n) := independent_powers ℚ
  have hreg := h a (by
    intro j hj le eq
    have f := u j hj (le.trans large.le) (.inl inj) eq
    rw [f] at le
    exact large.not_ge le)
  have eq : ∑ j∈T, typeShare formalY labelZ j*constY (c j) =
      ∑ j∈S, typeShare formalY labelZ j*constY (c j) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hne
    have z : c j=0 := by_contra fun b => hne (Finset.mem_filter.mpr ⟨hj,b⟩)
    simp [z,constY]
  rw [←eq] at hreg
  exact (mem k hk).2 (reg_max hk positive ha (fun j hj =>
    u j (positive j hj) (big j hj) (.inl inj)) c hreg)

variable {A B : TypedTable}

lemma high_counts (ha : ValidTable A) (hb : ValidTable B)
    (h : LowPoles N (tableCost formalY labelZ A-tableCost formalY labelZ B))
    (k : Kind) (i : ℕ) (hn : N<k.1) : A.count (k,i)=B.count (k,i) := by
  let F := ((A+B).map Prod.fst).toFinset
  have mem (j : Kind) : j∈F ↔ ∃ i ∈ A+B, i.1=j := Multiset.mem_toFinset.trans Multiset.mem_map
  have ma (r : Kind × ℕ) (hr : r∈A) : r.1∈F := (mem _).mpr ⟨r,Multiset.mem_add.mpr (.inl hr),rfl⟩
  have mb (r : Kind × ℕ) (hr : r∈B) : r.1∈F := (mem _).mpr ⟨r,Multiset.mem_add.mpr (.inr hr),rfl⟩
  by_cases hk : k∈F
  · have hp (j : Kind) (hj : j∈F) : 0<j.1 := by
      obtain ⟨r,hr,rfl⟩ := (mem j).mp hj
      exact ((Multiset.mem_add.mp hr).elim (ha r) (hb r)).1
    let c := fun j : Kind => tipShares formalZ (tipRow A j)-tipShares formalZ (tipRow B j)
    have eq : LowPoles N (∑ j∈F, typeShare formalY labelZ j*constY (c j)) := by
      simp only [c,const_diff,mul_sub,Finset.sum_sub_distrib]
      exact (by
        change LowPoles N (tableCost (varY LabelField) (constY formalZ) A -
          tableCost (varY LabelField) (constY formalZ) B) at h
        rw [typed_group formalZ _ F ma,typed_group formalZ _ F mb] at h
        exact h)
    have e := tipShares_inj (tip_row_positive ha k) (tip_row_positive hb k)
      (sub_eq_zero.mp (high_shares c hp eq k hk hn))
    rw [←Deck.count_fibre,←Deck.count_fibre]
    exact congrArg (Multiset.count i) e
  rw [Multiset.count_eq_zero.mpr (fun h => hk (ma (k,i) h)),
    Multiset.count_eq_zero.mpr (fun h => hk (mb (k,i) h))]

end D7.Single
end

-- Original module D7.SingleCost
/-! # The pole bound for a difference of marked lists -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {N : ℕ}

def darkEdges (s : Trunk.Side) := Deck.edges ((zeroRows s).map (Prod.mk 0))

lemma decompose_table (s : Trunk.Side) :
    typedTable s = attached s + (darkEdges s + sideTable s) := by
  rw [typedTable,←split_children,Deck.edges_add,attached,darkEdges,sideTable,bright_edges]

lemma band_eq_kinds (h : zeroRows t=0) : childKinds t=band t := by
  simp [child_kinds_split,widths,h,band]

abbrev cost := tableCost formalY labelZ
abbrev centerShare (s : Trunk.Side) := typeShare formalY labelZ (centreType s)
abbrev listShare := shares formalY labelZ

lemma Free.cost_eq (e : Free s t u v) :
    cost (innerTable s t) - cost (innerTable u v) =
    cost (sideTable v) - cost (sideTable t) +
    (centerShare v-centerShare t)*listShare (band t) := by
  have h := all_edges_eq formalY labelZ e.trees formal_regular (varY_ne _) (variable_constant_ne _)
  have ht : attached s=attached u := by rw [attached,attached,e.tips,e.dark_type e.toOne]
  have ha : darkEdges s=darkEdges u := by rw [darkEdges,darkEdges,e.dark]
  have hb : darkEdges t=darkEdges v := by rw [darkEdges,darkEdges,e.other]
  have f := congrArg listShare e.near
  have cs (r : Kind) (b : Multiset Kind) :
      listShare (r ::ₘ b)=typeShare formalY labelZ r + listShare b := by
    simp [listShare,shares]
  rw [cs,cs] at f
  simp only [allEdges,side_table,decompose_table,Zero.table_add,ht,ha,hb,e.dark_type e.toOne,
    band_eq_kinds e.free,band_eq_kinds e.symm.free,←e.band_eq] at h
  unfold cost centerShare listShare innerTable
  rw [Zero.table_add,Zero.table_add]
  unfold listShare at f
  linear_combination h-typeShare formalY labelZ (centreType u)*f

lemma band_pos {k : Kind} (h : k∈band t) : 0<k.1 := by
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp h
  exact State.positive_size hp

lemma parent_mem {r : Kind × ℕ} (hr : r∈sideTable t) : r.1∈band t := by
  rw [sideTable,bright_edges] at hr
  obtain ⟨p,hp,h⟩ := Multiset.mem_bind.mp hr
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩

lemma low_far (h : ∀ k∈band t, k.1≤N) : LowPoles N (cost (sideTable t)) := by
  intro a ha
  apply reg_list
  intro r hr
  have hm := parent_mem hr
  have p := band_pos hm
  exact (reg_share p (ha r.1 p (h _ hm))).mul
    (by rw [labelZ,terminal_const];exact reg_const a _)

lemma Free.low_near (e : Free s t u v) (h : ∀ k∈band t, k.1≤N)
    (l : degree t≤N) (r : degree v≤N) :
    LowPoles N (cost (innerTable s t) - cost (innerTable u v)) := by
  rw [e.cost_eq]
  intro a ha
  have hv : ∀ k∈band v, k.1≤N := e.band_eq ▸ h
  have b (j : Trunk.Side) (hj : Alive j) (d : degree j≤N) : RegularAt a (centerShare j) :=
    reg_share (centre_positive hj) (ha _ (centre_positive hj) d)
  refine ((low_far hv a ha).sub (low_far h a ha)).add
    (((b v e.trees.right' r).sub (b t e.trees.right l)).mul ?_)
  apply reg_list
  intro k hk
  exact reg_share (band_pos hk) (ha k (band_pos hk) (h k hk))

lemma inner_valid (m : Alive t) : ValidTable (innerTable s t) := by
  intro r hr
  rcases Multiset.mem_add.mp hr with hr|hr
  · exact side_table_valid s _ hr
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hr
  exact ⟨centre_positive m,State.direct_pos _ hi⟩

end D7.Single
end

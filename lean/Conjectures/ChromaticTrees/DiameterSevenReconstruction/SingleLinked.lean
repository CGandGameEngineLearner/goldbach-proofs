import Conjectures.ChromaticTrees.DiameterSevenReconstruction.SingleCost

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.SingleBound
/-! # Degree bounds for the ordinary and marked incidence polynomials -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {r N : ℕ} {s t u v : Trunk.Side}

lemma neighbour_bound {l : Multiset Kind} (le : ∀ k∈l, k.1≤r) :
    (neighbourPoly l).natDegree≤r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e : labelsAt l i=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hj
    obtain ⟨h,rfl⟩ := Multiset.mem_filter.mp ha
    exact hi.not_ge (le _ h)
  rw [coefficient_labels,e]
  simp [labelSum]

lemma neighbour_top {l : Multiset Kind} {k : Kind} (mem : k∈l) (big : ∀ j∈l, j.1≤k.1) :
    (neighbourPoly l).natDegree=k.1 := by
  refine (neighbour_bound big).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coefficient_labels]
  intro h
  have he := label_injective (show labelSum formalZ (labelsAt l k.1)=labelSum formalZ 0 by
    simpa [labelSum] using h)
  have hm : k.2∈labelsAt l k.1 := Multiset.mem_map.mpr ⟨k,Multiset.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
  simp [he] at hm

lemma far_degree (h : ∀ k∈band t, k.1≤r) :
    (edgePoly (sideTable t)).natDegree≤r := by
  apply neighbour_bound
  intro k hk
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hk
  exact h a.1 (parent_mem ha)

lemma Prepared.far_degree (e : Prepared s t u v) (h : ∀ k∈band t, k.1≤r) :
    (farChange t v).natDegree≤r :=
  natDegree_sub_le _ _ |>.trans (max_le (Single.far_degree h) (Single.far_degree (e.band_eq ▸ h)))

lemma edge_labels (A : TypedTable) (i : ℕ) :
    labelsAt (A.map edgeIndex) i =
      (A.filter fun a => i=a.1.1).map (fun a => a.1.2+a.2) := by
  rw [labelsAt,Multiset.filter_map,Multiset.map_map]
  rfl

theorem Free.near_degree (e : Free s t u v) (h : ∀ k∈band t, k.1≤N)
    (l : degree t≤N) (r : degree v≤N) :
    (nearChange s t u v).natDegree≤N := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have eq := high_counts (inner_valid e.trees.right) (inner_valid e.trees.right')
    (e.low_near h l r)
  have f : (innerTable s t).filter (fun a => i=a.1.1)=
      (innerTable u v).filter (fun a => i=a.1.1) := by
    apply Multiset.ext.mpr
    rintro ⟨k,j⟩
    by_cases h : i=k.1
    · simpa [Multiset.count_filter,h] using eq k j (hi.trans_eq h)
    simp [h]
  rw [nearChange,coeff_sub,edgePoly,edgePoly,coefficient_labels,coefficient_labels,
    edge_labels,edge_labels,f,sub_self]

end D7.Single
end

-- Original module D7.SingleHeight
/-! # Exact degrees of the two centre weights and of an exchanged mark -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

lemma height_product (l : Multiset ℕ) (h : ∀ p∈l, 0<p) :
    (l.map (onPoly LabelField)).prod≠0 ∧
    (l.map (onPoly LabelField)).prod.natDegree=l.sum ∧
    (l.map (offPoly formalZ)).prod≠0 ∧
    (l.map (offPoly formalZ)).prod.natDegree=l.card+l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons p l ih =>
    have hp := h p (Multiset.mem_cons_self ..)
    obtain ⟨a,b,c,d⟩ := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have f := on_ne LabelField hp
    have g := off_ne formalZ hp
    simp only [Multiset.map_cons,Multiset.prod_cons,natDegree_mul f a,natDegree_mul g c,b,d,
      on_deg hp,off_deg formalZ_ne,Multiset.sum_cons,Multiset.card_cons]
    exact ⟨mul_ne_zero f a,trivial,mul_ne_zero g c,by omega⟩

lemma weights_height (s : Trunk.Side) {d : ℕ} (h : (widths s).card≤d) :
    (weightsAt s d).natDegree=1+d+(widths s).sum := by
  obtain ⟨a,b,_,c⟩ := height_product (widths s) (widths_positive s)
  have k := tilt_ne formalZ_ne
  have e : (thirdWeight s d).natDegree=1+d+(widths s).sum := by
    rw [thirdWeight,onProduct,natDegree_mul (mul_ne_zero k (pow_ne_zero d X_ne_zero)) a,
      natDegree_mul k (pow_ne_zero d X_ne_zero),tilt_degree formalZ_ne,natDegree_X_pow,b]
  rw [weightsAt,natDegree_add_eq_right_of_natDegree_lt (by rw [e,offProduct,c];omega),e]

lemma kind_height (k : Kind) : (typePower formalZ k).natDegree=k.1 := by
  rw [typePower,natDegree_mul_C (pow_ne_zero _ (show formalZ≠0 from varY_ne _)),natDegree_X_pow]

variable {s t u v : Trunk.Side}

def largest (t v : Trunk.Side) := max (degree t) (degree v)

lemma mark_height (n : centreType t≠centreType v) :
    (markChange t v).natDegree=largest t v := by
  have e : (centreType t).1=degree t := rfl
  have f : (centreType v).1=degree v := rfl
  rw [markChange,largest]
  rcases lt_trichotomy (degree t) (degree v) with h|h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [kind_height,kind_height,e,f];exact h),
      kind_height,f,max_eq_right h.le]
  · have ne : (centreType t).2≠(centreType v).2 := fun he => n (Prod.ext h he)
    have q : formalZ^(centreType t).2-formalZ^(centreType v).2≠0 :=
      sub_ne_zero.mpr ((independent_powers ℚ).ne ne)
    rw [typePower,typePower,e,f,h,←mul_sub,←map_sub,natDegree_mul_C q,natDegree_X_pow,max_self]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [kind_height,kind_height,e,f];exact h),
    kind_height,e,max_eq_left h.le]

lemma Prepared.room (p : Prepared s t u v) (n : centreType t≠centreType v) :
    (widths s).card < degree s := by
  have a : centreType v∈front s t := by rw [p.front_eq];exact Multiset.mem_cons_self ..
  have e := (Multiset.mem_cons.mp a).resolve_left (Ne.symm n)
  have k := Multiset.card_pos.mpr (Multiset.ne_zero_iff_exists_mem.mpr ⟨_,e⟩)
  rw [degree_parts,widths,Multiset.card_map]
  omega

end D7.Single
end

-- Original module D7.SingleExchange
/-! # A genuine ambiguity would have two centres of width one -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind}

lemma Free.last_child (e : Free s t u v) : ∃ k∈band t, ∀ i∈band t, i.1≤k.1 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero e.present
  obtain ⟨k,hk,b⟩ := Finset.exists_max_image (band t).toFinset Prod.fst ⟨i,Multiset.mem_toFinset.mpr hi⟩
  exact ⟨k,Multiset.mem_toFinset.mp hk,fun z hz => b z (Multiset.mem_toFinset.mpr hz)⟩

lemma Free.excess (e : Free s t u v) (n : centreType t≠centreType v)
    (h : j∈band t) (b : ∀ i∈band t, i.1≤j.1) :
    (markedChange s t u v).natDegree=largest t v+j.1 := by
  have h₁ : 0<largest t v :=
    lt_of_lt_of_le (centre_positive e.trees.right) (le_max_left (degree t) (degree v))
  have h₂ := band_pos h
  have h₃ := mark_height n
  have h₄ := neighbour_top h b
  have x : markChange t v≠0 := by intro eq;rw [eq,natDegree_zero] at h₃;omega
  have y : neighbourPoly (band t)≠0 := by intro eq;rw [eq,natDegree_zero] at h₄;omega
  have f := e.near_degree (N:=max (largest t v) j.1) (fun k hk => (b k hk).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have ht := (natDegree_mul x y).trans (congrArg₂ (· + ·) h₃ h₄)
  rw [markedChange,natDegree_add_eq_right_of_natDegree_lt (by omega),ht]

lemma Free.thin (e : Free s t u v) (n : centreType t≠centreType v) :
    degree t=1 ∧ degree v=1 := by
  obtain ⟨k,hk,b⟩ := e.last_child
  have m := e.excess n hk b
  have r := e.room n
  have h := weights_height s r.le
  have h' := weights_height s (show (widths s).card≤degree s-1 by omega)
  have v₁ : 0<degree t := centre_positive e.trees.right
  have v₂ : 0<degree v := centre_positive e.trees.right'
  unfold largest at m
  have ne : markedChange s t u v≠0 := by intro f;rw [f,natDegree_zero] at m;omega
  have k₀ := e.far_degree b
  have ee := eq_neg_of_add_eq_zero_left e.polynomial
  have le := natDegree_mul_le (p:=weightsAt s (degree s)) (q:=farChange t v)
  rw [ee,natDegree_neg,natDegree_mul (weights_ne _ _) ne] at le
  omega

lemma thin_parts (d : degree t=1) (h : Alive t) (f : zeroRows t=0) :
    direct t=0 ∧ (band t).card=1 := by
  have b := band_card t
  rw [f,Multiset.card_zero] at b
  have pos := Multiset.card_pos.mpr h
  rw [degree_eq] at d
  exact ⟨Multiset.card_eq_zero.mp (by omega),by omega⟩

theorem Free.narrow (e : Free s t u v) (n : centreType t≠centreType v) :
    direct t=0 ∧ direct v=0 ∧ ∃ j, band t={j} := by
  obtain ⟨a,b⟩ := e.thin n
  obtain ⟨c,d⟩ := thin_parts a e.trees.right e.free
  exact ⟨c,(thin_parts b e.trees.right' e.symm.free).1,Multiset.card_eq_one.mp d⟩

end D7.Single
end

-- Original module D7.SingleMonomial
/-! # A monomial comparison in the width-one case -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

lemma product_constant (l : Multiset ℕ) (h : ∀ p∈l, 0<p) :
    eval 0 (l.map (offPoly formalZ)).prod=1 ∧ eval 0 (l.map (onPoly LabelField)).prod=1 := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons p l ih =>
    have hp := h p (Multiset.mem_cons_self ..)
    obtain ⟨a,b⟩ := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      eval_mul,eval_mul,a,b,off_const formalZ hp,onPoly]
    simp [zero_pow hp.ne']

lemma weights_constant (s : Trunk.Side) (d : ℕ) :
    eval 0 (weightsAt s d)=1+eval 0 (tiltPoly formalZ)*0^d := by
  obtain ⟨a,b⟩ := product_constant (widths s) (widths_positive s)
  rw [weightsAt,thirdWeight,offProduct,onProduct,eval_add,eval_mul,eval_mul,a,b,
    eval_pow,eval_X,mul_one]

lemma weights_unit (s : Trunk.Side) (d : ℕ) : IsCoprime (X:RecordPoly) (weightsAt s d) := by
  rw [prime_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_eq_eval_zero,weights_constant]
  cases d
  · simpa using tilt_constant formalZ_ne
  simp

lemma narrow_power {E : RecordPoly} {r : ℕ} (le : E.natDegree≤r) (dvd : X^r∣E) :
    ∃ a : LabelField, E=X^r*C a := by
  obtain ⟨p,rfl⟩ := dvd
  by_cases h : p=0
  · exact ⟨0,by rw [h,map_zero]⟩
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h,natDegree_X_pow] at le
  exact ⟨p.coeff 0,congrArg (X^r*·) (eq_C_of_natDegree_eq_zero (show p.natDegree=0 by omega))⟩

variable {s t u v : Trunk.Side} {j : Kind}

lemma single_side {t : Trunk.Side} (e : band t={j}) :
    ∃ c : Trunk.Row, positive t={(j.2,c)} ∧ c.card=j.1 ∧ sideTable t=c.map (Prod.mk j) := by
  obtain ⟨⟨b,c⟩,h⟩ := Multiset.card_eq_one.mp (show (positive t).card=1 by
    simpa [band] using congrArg Multiset.card e)
  rw [band,h,Multiset.map_singleton] at e
  have k := Multiset.singleton_inj.mp e
  subst j
  exact ⟨c,h,rfl,by rw [sideTable,bright_edges,h];simp [Deck.edges]⟩

lemma edge_single (j : Kind) (c : Trunk.Row) :
    edgePoly (c.map (Prod.mk j))=X^j.1*C (formalZ^j.2*labelSum formalZ c) := by
  induction c using Multiset.induction_on with
  | empty => simp [edgePoly,neighbourPoly,labelSum]
  | cons i c ih =>
    simp only [edgePoly,neighbourPoly,Multiset.map_cons,Multiset.sum_cons,edgeIndex,
      labelSum,pow_add] at ih ⊢
    rw [ih,map_mul,map_mul,map_mul,map_add]
    ring

lemma single_poly (h : band t={j}) :
    ∃ a : LabelField, edgePoly (sideTable t)=X^j.1*C a := by
  obtain ⟨c,_,_,e⟩ := single_side h
  exact ⟨_,by rw [e];exact edge_single _ _⟩

end D7.Single
end

-- Original module D7.SingleLinear
/-! # Dividing the narrow comparison by the width of the sole child -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

structure Narrow (s t u v : Trunk.Side) (j : Kind) : Prop extends Free s t u v where
  different : centreType t≠centreType v
  sole : band t={j}

def exchangeCoeff (t v : Trunk.Side) (j : Kind) :=
  (formalZ^leaves t-formalZ^leaves v)*formalZ^j.2

variable {s t u v : Trunk.Side} {j : Kind} {A : LabelField}

lemma Narrow.swap (e : Narrow s t u v j) : Narrow u v s t j :=
  ⟨e.toFree.symm,Ne.symm e.different,e.band_eq.symm.trans e.sole⟩

lemma Narrow.types (e : Narrow s t u v j) : degree t=1 ∧ degree v=1 := e.thin e.different

lemma Narrow.pos (e : Narrow s t u v j) : 0<j.1 :=
  band_pos (t:=t) (by rw [e.sole];simp)

lemma Narrow.upper (e : Narrow s t u v j) : (nearChange s t u v).natDegree≤j.1 :=
  e.near_degree (fun _ hk => by rw [e.sole,Multiset.mem_singleton] at hk;rw [hk])
    (by rw [e.types.1];exact e.pos) (by rw [e.types.2];exact e.pos)

lemma Narrow.ne (e : Narrow s t u v j) : exchangeCoeff t v j≠0 := by
  apply mul_ne_zero _ (pow_ne_zero _ (show formalZ≠0 from varY_ne ℚ))
  intro he
  have k := independent_powers ℚ (sub_eq_zero.mp he)
  exact e.different (Prod.ext (e.types.1.trans e.types.2.symm) k)

lemma Narrow.extra (e : Narrow s t u v j) :
    markChange t v*neighbourPoly (band t)=X^j.1*(X*C (exchangeCoeff t v j)) := by
  rw [e.sole,markChange,typePower,typePower,show (centreType t).1=1 from e.types.1,
    show (centreType v).1=1 from e.types.2,neighbourPoly,Multiset.map_singleton,
    Multiset.sum_singleton,exchangeCoeff,map_mul,map_sub,show (centreType t).2=leaves t from rfl,
    show (centreType v).2=leaves v from rfl]
  ring

lemma Narrow.divide (e : Narrow s t u v j) (ha : farChange t v=X^j.1*C A) :
    ∃ B : LabelField, nearChange s t u v=X^j.1*C B ∧
    weightsAt s (degree s)*C A + weightsAt s (degree s-1)*(C B+X*C (exchangeCoeff t v j))=0 := by
  have h := e.polynomial
  rw [markedChange,e.extra,ha] at h
  have dv : X^j.1 ∣ nearChange s t u v + X^j.1*(X*C (exchangeCoeff t v j)) := by
    apply (weights_unit s (degree s-1)).pow_left.dvd_of_dvd_mul_left
    rw [eq_neg_of_add_eq_zero_right h]
    exact ⟨-(weightsAt s (degree s)*C A),by ring⟩
  obtain ⟨B,hB⟩ := narrow_power e.upper ((dvd_add_left (dvd_mul_right _ _)).mp dv)
  refine ⟨B,hB,?_⟩
  rw [hB] at h
  apply mul_left_cancel₀ (pow_ne_zero j.1 (X_ne_zero (R:=LabelField)))
  rw [mul_zero]
  linear_combination h

end D7.Single
end

-- Original module D7.SingleEndpoints
/-! # The evaluations at zero and at the label variable -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind} {A B : LabelField}

lemma tilt_zero : (formalZ-1)*(1+eval 0 (tiltPoly formalZ))= -1 := by
  have hz := sub_ne_zero.mpr formalZ_ne
  simp only [tiltPoly,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
  field_simp
  ring

lemma Narrow.forced (e : Narrow s t u v j) (ha : farChange t v=X^j.1*C A) :
    degree s=1 ∧ A + exchangeCoeff t v j=0 ∧ nearChange s t u v≠0 := by
  obtain ⟨B,hB,h⟩ := e.divide ha
  have h₀ := congrArg (eval 0) h
  have h₁ := congrArg (eval formalZ) h
  have hz : formalZ≠0 := varY_ne _
  have hd : 0<degree s := centre_positive e.trees.left
  simp only [eval_add,eval_mul,eval_C,eval_zero,eval_X,weights_constant,zero_pow hd.ne',
    mul_zero,add_zero,one_mul,zero_mul] at h₀
  simp only [eval_add,eval_mul,eval_C,eval_zero,eval_X,weights_eval,one_mul] at h₁
  have d : degree s=1 := by
    by_contra f
    rw [zero_pow (by omega : degree s-1≠0),mul_zero,add_zero,one_mul] at h₀
    exact (mul_ne_zero hz e.ne) (by linear_combination h₁-h₀)
  rw [d,Nat.sub_self,pow_zero,mul_one] at h₀
  have k : (formalZ-1)*A-B=0 := by
    linear_combination (formalZ-1)*h₀ - B*tilt_zero
  have r : A + exchangeCoeff t v j=0 := by
    apply mul_left_cancel₀ hz
    rw [mul_zero]
    linear_combination h₁+k
  refine ⟨d,r,?_⟩
  rw [hB]
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr ?_)
  intro f
  rw [f,mul_zero,add_zero] at h₀
  exact e.ne (by linear_combination r-h₀)

lemma Narrow.far_term (e : Narrow s t u v j) :
    ∃ a : LabelField, farChange t v=X^j.1*C a := by
  obtain ⟨a,h⟩ := single_poly e.sole
  obtain ⟨b,k⟩ := single_poly e.swap.sole
  exact ⟨a-b,by rw [farChange,h,k,map_sub,mul_sub]⟩

lemma Narrow.path (e : Narrow s t u v j) : degree s=1 ∧ nearChange s t u v≠0 := by
  obtain ⟨_,h⟩ := e.far_term
  exact ⟨(e.forced h).1,(e.forced h).2.2⟩

lemma Narrow.empty (e : Narrow s t u v j) : zeroRows s=0 := by
  have h := e.room e.different
  rw [e.path.1,widths,Multiset.card_map] at h
  exact Multiset.card_eq_zero.mp (by omega)

end D7.Single
end

-- Original module D7.SinglePath
/-! # The remaining path has a single terminal at the unmarked near vertex -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind}

lemma Narrow.left_band (e : Narrow s t u v j) : band s={centreType v} := by
  have h := e.near
  rw [band_eq_kinds e.empty,band_eq_kinds e.swap.empty] at h
  have a : centreType v∈centreType t ::ₘ band s := by rw [h];simp
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (thin_parts e.path.1 e.trees.left e.empty).2
  have g := (Multiset.mem_cons.mp a).resolve_left (Ne.symm e.different)
  rw [hk,Multiset.mem_singleton] at g
  rw [hk,g]

lemma unpadded {p : Tag} (h : positive s={p}) (f : zeroRows s=0) (d : direct s=0) :
    terminals s=p.2 := by
  rw [terminals,d,zero_add,tips_eq,←split_children,h,f,Multiset.map_zero,zero_add,
    Multiset.map_singleton,Multiset.sum_singleton]

lemma Narrow.near_row (e : Narrow s t u v j) :
    ∃ l : ℕ, terminals s={l} ∧
      edgePoly (innerTable s t)=X*C (formalZ^leaves v*formalZ^l) := by
  obtain ⟨c,h,d,k⟩ := single_side e.left_band
  obtain ⟨l,rfl⟩ := Multiset.card_eq_one.mp (d.trans e.types.2)
  have f := (thin_parts e.path.1 e.trees.left e.empty).1
  have g := (thin_parts e.types.1 e.trees.right e.free).1
  refine ⟨l,unpadded h e.empty f,?_⟩
  rw [innerTable,attached,g,Multiset.map_zero,add_zero,k,edge_single,
    show (centreType v).1=1 from e.types.2,show (centreType v).2=leaves v from rfl]
  simp [labelSum]

lemma Narrow.far_row (e : Narrow s t u v j) :
    edgePoly (sideTable t)=X^j.1*C (formalZ^j.2*labelSum formalZ (terminals t)) := by
  obtain ⟨c,h,_,k⟩ := single_side e.sole
  have g := (thin_parts e.types.1 e.trees.right e.free).1
  rw [unpadded h e.free g,k,edge_single]

lemma Narrow.label_change (e : Narrow s t u v j) :
    labelSum formalZ (terminals t)-labelSum formalZ (terminals v) =
      formalZ^leaves v-formalZ^leaves t := by
  have q := (e.forced (A:=formalZ^j.2*labelSum formalZ (terminals t)-
    formalZ^j.2*labelSum formalZ (terminals v)) (by
      rw [farChange,e.far_row,e.swap.far_row,map_sub,mul_sub])).2.1
  apply mul_left_cancel₀ (pow_ne_zero j.2 (show formalZ≠0 from varY_ne _))
  unfold exchangeCoeff at q
  linear_combination q

end D7.Single
end

-- Original module D7.SingleIdentify
/-! # Identification of the lit centre in the near list -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind}

theorem Narrow.impossible (e : Narrow s t u v j) : False := by
  obtain ⟨l,hl,h⟩ := e.near_row
  obtain ⟨m,hm,g⟩ := e.swap.near_row
  have k := congrArg (labelSum formalZ) e.trees.tips
  rw [label_sum_add,label_sum_add,hl,hm] at k
  have eq : ({l,leaves v}:Trunk.Row)={m,leaves t} := by
    apply label_injective
    simp [labelSum] at k ⊢
    have d := e.label_change
    unfold labelSum at d
    linear_combination k-d
  have ne : leaves t≠leaves v := by
    intro p
    exact e.different (Prod.ext (e.types.1.trans e.types.2.symm) p)
  have f : leaves t∈({l,leaves v}:Trunk.Row) := by rw [eq];simp
  have b : leaves v∈({m,leaves t}:Trunk.Row) := by rw [←eq];simp
  have a : leaves t=l := by simpa [ne] using f
  have c : leaves v=m := by simpa [Ne.symm ne] using b
  exact e.path.2 (by rw [nearChange,h,g,←a,←c,mul_comm (formalZ^leaves v),sub_self])

theorem Free.identify (e : Free s t u v) : centreType t=centreType v := by
  by_contra n
  obtain ⟨_,_,j,hj⟩ := e.narrow n
  exact Narrow.impossible ⟨e,n,hj⟩

theorem Free.placed (e : Free s t u v) : Located s t u v := e.located e.identify

theorem Free.branching (e : Free s t u v) (w : 2≤(children t).card) :
    allChildren s t=allChildren u v := e.placed.wide_recover w

end D7.Single
end

-- Original module D7.SingleShift
/-! # Marked and unmarked incidences separate once the mark is fixed -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side}

lemma Free.marked_zero (e : Free s t u v) (i : Fin 3) (h : i≠2) :
    markedSlope fx fy fz s t i=markedSlope fx fy fz u v i := by
  have a := e.placed.slope_eq fx fy fz 0
  have b : edgeSlope fx fy fz i=edgeSlope fx fy fz 0 := by
    funext T
    simp [edgeSlope,rootSlope,parentBase,h]
  rw [markedSlope,markedSlope,b,innerTable,innerTable,edgeSlope_add,edgeSlope_add,
    attached_slope,attached_slope,e.identify,e.band_eq]
  rw [e.identify] at a
  unfold slant at a ⊢
  unfold sideTable
  linear_combination a

lemma Free.marked_third (e : Free s t u v) :
    markedSlope fx fy fz s t 2=markedSlope fx fy fz u v 2 := by
  have h := e.marked_identity fx fy fz fa regular formal_condition
  rw [Fin.sum_univ_three,e.marked_zero 0 (by decide),e.marked_zero 1 (by decide),
    sub_self,sub_self,mul_zero,mul_zero,add_zero,zero_add] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp h).resolve_left
  have d := start_base labelZ (y:=formalY) (a:=formalA) (varY_ne _)
    (formal_shares formalZ) e.bare t 2
  exact d.nonzero (mul_ne_zero (mul_ne_zero formalA_ne (chosen_ne s)) (varY_ne _))

def shiftValue (T : TypedTable) := edgeSlope fx fy fz 2 T-edgeSlope fx fy fz 0 T

lemma Free.shift (e : Free s t u v) :
    shiftValue (innerTable s t)=shiftValue (innerTable u v) := by
  have a := e.marked_zero 0 (by decide)
  have b := e.marked_third
  simp only [markedSlope,e.identify,e.band_eq] at a b
  unfold shiftValue
  linear_combination b-a

lemma inner_pos (m : Alive t) (l : leaves t≠0) (r : Kind × ℕ) (h : r∈innerTable s t) :
    0<r.1.1 ∧ 0<r.1.2 ∧ 0<r.2 := by
  rcases Multiset.mem_add.mp h with h|h
  · exact side_valid s _ h
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨centre_positive m,Nat.pos_of_ne_zero l,State.direct_pos _ hi⟩

lemma inner_at (s : Trunk.Side) (m : Alive t) (l : leaves t≠0) :
    AtValue (-1:JointField) (shiftValue (innerTable s t)) ((1-labelZ)*shiftedCost (innerTable s t)) := by
  unfold shiftValue edgeSlope shiftedCost tableCost lowerTable
  rw [Multiset.map_map,←Multiset.sum_map_sub,←Multiset.sum_map_sub,←Multiset.sum_map_mul_left]
  apply at_sum
  intro e he
  obtain ⟨hp,hr,ht⟩ := inner_pos m l e he
  have h := ((shifted_end formal_regular (varY_ne _) e.1 hp hr).mul
    (tip_end formal_regular ht)).sub ((root_end formal_regular e.1 hp).mul (tip_end formal_regular ht))
  simp only [Function.comp_apply,RowRec.lowerEdge]
  unfold fx fy fz
  convert h using 1
  ring

theorem Free.aggregates (e : Free s t u v) :
    innerTable s t=innerTable u v ∧ sideTable t=sideTable v := by
  have h := inner_at s e.trees.right e.lit
  rw [e.shift] at h
  have k := mul_left_cancel₀ (sub_ne_zero.mpr labelZ_ne.symm)
    (h.unique (inner_at u e.trees.right' e.lit'))
  have j := shifted_injective (inner_valid e.trees.right) (inner_valid e.trees.right') k
  have a := e.placed.table
  rw [←add_assoc,←add_assoc,←innerTable,←innerTable,j] at a
  exact ⟨j,add_left_cancel a⟩

end D7.Single
end

-- Original module D7.SingleMoment
/-! # Second coefficients with the third state absent -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] {b d l m q r w : K} {P Q : Polynomial K}

def line (r : K) := C (-1:K)+X*C r
def variance (q : K) := q*(1-q)

lemma scaled_constant (d : K) : TwoTerms (C d) d 0 0 := by
  constructor <;> simp

lemma minus_line (r : K) : TwoTerms (line r) (-1) (-r) (-(r^2)) := by
  simpa [line] using linear_terms (neg_ne_zero.mpr (one_ne_zero (α:=K))) r

lemma mix_moment (h : TwoTerms P b l q) (k : TwoTerms Q (-(b*w)) m r) (hw : w≠1) :
    TwoTerms (P+Q) ((1-w)*b) (l+response w*(m-l))
    (q+response w*(r-q)+variance (response w)*(m-l)^2) := by
  have hw' : (1-w)*response w= -w := by
    rw [response,←neg_sub w 1,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hw)]
  constructor
  · rw [coeff_add,h.base,k.base];ring
  · rw [coeff_add,h.slope,k.slope]
    linear_combination -b*(m-l)*hw'
  rw [coeff_add,mul_add,h.twice,k.twice,variance]
  linear_combination -b*(m^2+r-l^2-q)*hw'

lemma combine_moment (h : TwoTerms P b l q) (k : TwoTerms Q b m r) (hw : w≠1) (a : K) :
    TwoTerms (P+line a*C w*Q) ((1-w)*b) (l+response w*(m-l-a))
    (q+response w*(r-q-a^2)+variance (response w)*(m-l-a)^2) := by
  have f := ((minus_line a).mul (scaled_constant w)).mul k
  rw [show -1*w*b= -(b*w) by ring] at f
  have e := mix_moment h f hw
  rw [show -a+0+m-l=m-l-a by ring,show -(a^2)+0+r-q=r-q-a^2 by ring] at e
  exact e

def tipSquare (z : K) (c : Row) := (c.map fun i => (response (z^i))^2).sum
def rowPoly (r z : K) (c : Row) := State.terminalProd (line r) (C z) c

lemma one_tip (r w : K) (h : w≠1) :
    TwoTerms (1+line r*C w) (1-w) (-r*response w) (-(r^2)*(response w)^2) := by
  have e := combine_moment (scaled_constant (1:K)) (scaled_constant 1) h r
  rw [map_one,mul_one,mul_one] at e
  convert e using 1
  · ring
  unfold variance
  ring

lemma row_moment (r z : K) (hz : ∀ n : ℕ, 0<n → z^n≠1)
    {c : Row} (h : ∀ i ∈ c, 0 < i) :
    TwoTerms (rowPoly r z c) (startMass z c) (-r*tipShares z c) (-(r^2)*tipSquare z c) := by
  have f := two_terms_prod (p:=fun i : ℕ => 1+line r*C (z^i)) (b:=fun i => 1-z^i)
    (l:=fun i => -r*response (z^i)) (q:=fun i => -(r^2)*(response (z^i))^2) c
    (fun i hi => one_tip r (z^i) (hz i (h i hi)))
  simpa only [rowPoly,State.terminalProd,map_pow,Multiset.sum_map_mul_left,startMass,tipShares,tipSquare]
    using f

end D7.Single
end

-- Original module D7.SingleEntry
/-! # The logarithmic coefficients of an ordinary near vertex -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

abbrev Entry := Kind × Row
def entry (p : Tag) : Entry := (childType p,p.2)
def admissible (p : Entry) : Prop := 0<p.1.1 ∧ ∀ i ∈ p.2, 0 < i

variable {K : Type} [Field K] (y z r : K)

def leg (p : Entry) :=
  rowPoly y z p.2 + line r*C (edgeWeight y z p.1)*rowPoly z z p.2
def massAt (p : Entry) := (1-edgeWeight y z p.1)*startMass z p.2
def firstAt (p : Entry) :=
  -y*tipShares z p.2+typeShare y z p.1*((y-z)*tipShares z p.2-r)
def secondAt (p : Entry) :=
  -(y^2)*tipSquare z p.2+
    typeShare y z p.1*((y^2-z^2)*tipSquare z p.2-r^2) +
    variance (typeShare y z p.1)*((y-z)*tipShares z p.2-r)^2

lemma valid_tips (h : regularEdge y z) (n : ℕ) (hn : 0<n) : z^n≠1 := by
  simpa using h 0 n (by omega)

lemma leg_moment (h : regularEdge y z) {p : Entry} (hp : admissible p) :
    TwoTerms (leg y z r p) (massAt y z p) (firstAt y z r p) (secondAt y z r p) := by
  have k : edgeWeight y z p.1≠1 := h _ _ (Nat.add_pos_left hp.1 _)
  have a := row_moment y z (valid_tips y z h) hp.2
  have b := row_moment z z (valid_tips y z h) hp.2
  have f := combine_moment a b k r
  rw [show -z*tipShares z p.2- -y*tipShares z p.2-r=(y-z)*tipShares z p.2-r by ring,
      show -(z^2)*tipSquare z p.2- -(y^2)*tipSquare z p.2-r^2=(y^2-z^2)*tipSquare z p.2-r^2 by ring] at f
  exact f

lemma massAt_ne (h : regularEdge y z) {p : Entry} (hp : admissible p) :
    massAt y z p≠0 := by
  apply mul_ne_zero (sub_ne_zero.mpr (Ne.symm (h _ _ (Nat.add_pos_left hp.1 _))))
  apply Multiset.prod_ne_zero
  intro he
  obtain ⟨i,hi,eq⟩ := Multiset.mem_map.mp he
  exact valid_tips y z h i (hp.2 i hi) (sub_eq_zero.mp eq).symm

def linkedLeg (p j : Entry) :=
  rowPoly y z p.2 * leg y z y j +
    line r*C (edgeWeight y z p.1)*(rowPoly z z p.2 * leg y z z j)

def firstExtra (b : Kind) (j : Entry) :=
  firstAt y z y j + typeShare y z b*((y-z)*typeShare y z j.1)

def secondExtra (b : Kind) (j : Entry) :=
  secondAt y z y j + typeShare y z b*(secondAt y z z j-secondAt y z y j) +
  variance (typeShare y z b)*(((y-z)*typeShare y z j.1)^2-2*r*((y-z)*typeShare y z j.1))

def linkedCorrection (p j : Entry) :=
  2*variance (typeShare y z p.1)*typeShare y z j.1*tipShares z p.2

lemma link_moment (h : regularEdge y z) {p j : Entry} (hp : admissible p) (hj : admissible j) :
    TwoTerms (linkedLeg y z r p j) (massAt y z p * massAt y z j)
      (firstAt y z r p+firstExtra y z p.1 j)
      (secondAt y z r p+secondExtra y z r p.1 j+(y-z)^2*linkedCorrection y z p j) := by
  have k : edgeWeight y z p.1≠1 := h _ _ (Nat.add_pos_left hp.1 _)
  have a := (row_moment y z (valid_tips y z h) hp.2).mul (leg_moment y z y h hj)
  have b := (row_moment z z (valid_tips y z h) hp.2).mul (leg_moment y z z h hj)
  have e : firstAt y z z j=firstAt y z y j+(y-z)*typeShare y z j.1 := by
    unfold firstAt
    ring
  unfold linkedLeg
  convert combine_moment a b k r using 1
  · rw [massAt,mul_assoc]
  · rw [e,firstExtra,firstAt]
    unfold typeShare
    ring
  rw [e,secondExtra,secondAt,linkedCorrection]
  unfold typeShare
  ring

end D7.Single
end

-- Original module D7.SingleLinked
/-! # The augmented list, including the positive centre as a marked vertex -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

def nodes (s : Trunk.Side) := (childData s).map entry
def marked (t : Trunk.Side) : Entry := (centreType t,direct t)
def network (s t : Trunk.Side) := marked t ::ₘ nodes s
def incidences (A : Multiset Entry) : TypedTable := A.bind fun p => p.2.map (Prod.mk p.1)

structure Linked (s t u v : Trunk.Side) (j : Tag) : Prop extends Free s t u v where
  child : childData t={j}
  otherChild : childData v={j}

variable {s t u v : Trunk.Side} {j : Tag}

lemma free_children (h : zeroRows t=0) : childData t=positive t := by
  rw [←split_children,h,Multiset.map_zero,zero_add]

lemma Free.linked (e : Free s t u v) (n : (children t).card=1) :
    ∃ j, Linked s t u v j := by
  have h : (band t).card=1 := by rw [←n,←band_card,e.free,Multiset.card_zero,zero_add]
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp h
  obtain ⟨c,a,_,b⟩ := single_side hk
  obtain ⟨d,f,_,g⟩ := single_side (e.band_eq.symm.trans hk)
  have row : c=d := by
    have q := e.aggregates.2
    rw [b,g] at q
    exact Multiset.map_injective (show Function.Injective (Prod.mk k : ℕ → Kind × ℕ)
      from fun _ _ he => congrArg Prod.snd he) q
  exact ⟨(k.2,c),e,by rw [free_children e.free,a],by rw [free_children e.symm.free,f,row]⟩

lemma child_ok (h : j∈childData s) : admissible (entry j) := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2,row_pos b⟩

lemma mark_ok (h : Alive t) : admissible (marked t) :=
  ⟨centre_positive h,fun _ => State.direct_pos t⟩

lemma nodes_ok (s : Trunk.Side) : ∀ p∈nodes s, admissible p := by
  intro p hp
  obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hp
  exact child_ok hk

lemma network_ok (s : Trunk.Side) (h : Alive t) :
    ∀ p∈network s t, admissible p := by
  intro p hp
  rcases Multiset.mem_cons.mp hp with rfl|hm
  · exact mark_ok h
  exact nodes_ok s p hm

lemma Linked.ok (e : Linked s t u v j) : admissible (entry j) :=
  child_ok (s:=t) (by rw [e.child];simp)

lemma Linked.swap (e : Linked s t u v j) : Linked u v s t j :=
  ⟨e.toFree.symm,e.otherChild,e.child⟩

lemma network_kinds (s t : Trunk.Side) :
    (network s t).map Prod.fst=centreType t ::ₘ childKinds s := by
  rw [network,Multiset.map_cons,nodes,Multiset.map_map]
  rfl

lemma network_edges (s t : Trunk.Side) :
    incidences (network s t)=innerTable s t+darkEdges s := by
  have h : incidences (nodes s)=Deck.edges (childData s) := by
    rw [nodes,incidences,Multiset.bind_map]
    rfl
  rw [incidences,network,Multiset.cons_bind,←incidences,h,←split_children,Deck.edges_add,
    innerTable,RowRec.sideTable,bright_edges,marked,attached,darkEdges]
  dsimp
  ac_rfl

lemma Linked.incidence (e : Linked s t u v j) :
    incidences (network s t)=incidences (network u v) := by
  rw [network_edges,network_edges,e.aggregates.1,darkEdges,darkEdges,e.dark]

lemma Linked.kinds (e : Linked s t u v j) :
    (network s t).map Prod.fst=(network u v).map Prod.fst := by
  rw [network_kinds,network_kinds,e.near]

end D7.Single
end

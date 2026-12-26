import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecStarResidue

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecStarIsolate
/-! # The grouped labels at the isolated zero vertices -/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows)
open D7.Zero (formalZ LabelField labelSum varY constY plain chosen phi offFactor rowWeight bucket)

variable {s t u v : Trunk.Side} {p : ℕ}

lemma spoke_cancellation (s : Trunk.Side) (p : ℕ) :
    plain formalZ (-(formalZ^p)⁻¹) s * -labelSum (slotRoot formalZ p) (bucket s p) = 0 := by
  by_cases h : p ∈ widths s
  · have q : plain formalZ (-(formalZ^p)⁻¹) s = 0 :=
      Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨p,h,off_zero p⟩)
    exact mul_eq_zero_of_left q _
  simp [D7.Zero.bucket_empty h,labelSum]

lemma star_no_residue (hp : 0<p) (s t : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p*rawStar (constY formalZ) (varY LabelField) (starTilt formalZ) s t) 0 := by
  have y := at_literal (slotRoot formalZ p) formalZ
  have a := off_root hp
  have h := ((y.plain_at a s).mul (slotDen_rows hp s)).add
    ((slotDen_zero hp).mul ((a.mul (y.chosen_at s)).mul (y.load_at (at_var _) formal_powers s t)))
  rw [spoke_cancellation,zero_mul,add_zero] at h
  rw [rawStar,mul_add,mul_left_comm (slotDen p)]
  exact h

lemma star_residue (hp : 0<p) (s t : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p*rawPole (constY formalZ) (varY LabelField) (starTilt formalZ) s t)
      (starWeight formalZ (-(formalZ^p)⁻¹) s * -labelSum (slotRoot formalZ p) (bucket t p)) := by
  have y := at_literal (slotRoot formalZ p) formalZ
  have a := off_root hp
  have h := (star_no_residue hp s t).add
    (((y.plain_at a s).add (a.mul (y.chosen_at s))).mul (slotDen_rows hp t))
  rw [zero_add] at h
  rw [rawPole,mul_add,mul_left_comm (slotDen p) (starWeight _ _ _)]
  exact h

theorem StarData.isolate_groups (e : StarData s t u v) (p : ℕ) : bucket t p=bucket v p := by
  by_cases h : p ∈ widths t
  · have hp := Trunk.widths_positive t p h
    have nz : formalZ≠0 := D7.Zero.varY_ne _
    have un : constY formalZ≠1 := by
      intro k
      have w := at_literal 0 formalZ
      rw [k] at w
      exact D7.Zero.formalZ_ne (w.unique (at_one _))
    have r := e.raw_eq (constY formalZ) (varY LabelField) (starTilt formalZ)
      (constY_ne nz) un (tilt_rule _) (tilt_regular D7.Zero.formalZ_ne formal_powers)
    have m := star_residue hp s t
    rw [r] at m
    have k := m.unique (star_residue hp u v)
    have b (y a : LabelField) : starWeight y a s=starWeight y a u := by
      rw [starWeight,starWeight,plain,plain,chosen,chosen,e.radius,e.spokes]
    rw [←b] at k
    exact slotRoot_inj hp (neg_injective (mul_left_cancel₀ (e.star_root p) k))
  rw [D7.Zero.bucket_empty h,D7.Zero.bucket_empty (show p ∉ widths v from e.isolates ▸ h)]

lemma StarData.isolate_sum (e : StarData s t u v) {K : Type} [Field K] (z : K) (f : ℕ → K) :
    rowWeight z f t=rowWeight z f v := by
  let S := (widths t).toFinset
  have ht : ∀ p ∈ widths t, p ∈ S := fun _ hp => Multiset.mem_toFinset.mpr hp
  have hv : ∀ p ∈ widths v, p ∈ S := by rw [←e.isolates];exact ht
  rw [D7.Zero.bucket_sum z t S f ht,D7.Zero.bucket_sum z v S f hv]
  simp only [e.isolate_groups]

theorem StarData.raw_star (e : StarData s t u v) {K : Type} [Field K] (y z a : K)
    (hy : y≠0) (hy' : y≠1) (rule : y+a=z*(1+a)) (reg : D7.Zero.RegularShares y a) :
    rawStar y z a s t=rawStar y z a u v := by
  have h := e.raw_eq y z a hy hy' rule reg
  have b : starWeight y a s=starWeight y a u := by
    rw [starWeight,starWeight,plain,plain,chosen,chosen,e.radius,e.spokes]
  rw [rawPole,rawPole,e.isolate_sum,b] at h
  exact add_right_cancel h

end D7.RowRec
end

-- Original module D7.RowRecStarReflect
/-!
# Bounded polynomials at infinity

Replace Y by 1/W. If a polynomial in Y has a finite value at W=0,
successively subtract its constant term and divide by Y. This proves
that the original polynomial is constant, without any choice of a
leading coefficient.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open D7.Zero (RatY varY constY embedY formalZ LabelField typeValue neighbourPoly)

variable {K : Type} [Field K]

def reflectAt (K : Type) [Field K] : K[X] →+* RatY K :=
  eval₂RingHom ((embedY K).comp C) (varY K)⁻¹

lemma reflectAt_C (c : K) : reflectAt K (C c) = constY c := eval₂_C _ _

lemma reflectAt_X (K : Type) [Field K] : reflectAt K X = (varY K)⁻¹ := eval₂_X _ _

lemma reflectAt_step (p : K[X]) :
    reflectAt K p.divX = varY K * (reflectAt K p - constY (p.coeff 0)) := by
  have h := congrArg (reflectAt K) (X_mul_divX_add p)
  rw [map_add,map_mul,reflectAt_X,reflectAt_C] at h
  rw [←h,add_sub_cancel_right,mul_inv_cancel_left₀ (D7.Zero.varY_ne _)]

lemma reflectAt_const (n : ℕ) (p : K[X]) (c : K)
    (hp : ∀ i, n ≤ i → p.coeff i=0) (h : AtValue 0 (reflectAt K p) c) : p=C c := by
  induction n generalizing p c with
  | zero =>
    have e : p=0 := by ext i;rw [hp i (Nat.zero_le _),coeff_zero]
    rw [e,map_zero] at h
    rw [e,h.unique (at_zero _),map_zero]
  | succ n ih =>
    have f : AtValue 0 (reflectAt K p.divX) 0 := by
      rw [reflectAt_step]
      simpa only [zero_mul] using (at_var 0).mul (h.sub (at_literal _ _))
    have q := ih p.divX 0 (by intro i hi;rw [coeff_divX,hp (i+1) (by omega)]) f
    have u := (X_mul_divX_add p).symm
    rw [q,map_zero,mul_zero,zero_add] at u
    rw [u,reflectAt_C] at h
    rw [u,h.unique (at_literal _ _)]

lemma bounded_reflection {p : K[X]} {c : K} (h : AtValue 0 (reflectAt K p) c) : p=C c :=
  reflectAt_const (p.natDegree+1) p c (fun _ hi => coeff_eq_zero_of_natDegree_lt hi) h

lemma reflected_types (m : Multiset Trunk.Kind) :
    reflectAt LabelField (neighbourPoly m)=typeValue (varY LabelField)⁻¹ (constY formalZ) m := by
  simp [neighbourPoly,typeValue,map_multiset_sum,reflectAt_X,reflectAt_C,constY]

end D7.RowRec
end

-- Original module D7.RowRecStarInfinity
/-!
# Local factors at the upper end of the degree variable

Writing Y=1/W leaves the scaled tilt W a and each scaled factor
regular and nonzero at W=0. Both logarithmic shares have limit one.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (RatY varY constY offFactor onFactor phi psi varY_ne)

variable {K : Type} [Field K] {z : K}

def capBase (z : K) := (1-varY K*constY z)/(constY z-1)

def capTilt (z : K) := (varY K)⁻¹*capBase z

lemma cap_base (hz : z≠1) : AtValue 0 (capBase z) (z-1)⁻¹ := by
  have h := ((at_one (0:K)).sub ((at_var 0).mul (at_literal _ z))).div
    ((at_literal _ z).sub (at_one _)) (sub_ne_zero.mpr hz)
  simpa only [zero_mul,sub_zero,one_div,capBase] using h

lemma cap_base_ne (hz : z≠1) : capBase z≠0 :=
  (cap_base hz).nonzero (inv_ne_zero (sub_ne_zero.mpr hz))

lemma cap_tilt_ne (hz : z≠1) : capTilt z≠0 :=
  mul_ne_zero (inv_ne_zero (varY_ne _)) (cap_base_ne hz)

lemma cap_rule (hz : z≠1) : (varY K)⁻¹+capTilt z=constY z*(1+capTilt z) := by
  have h := ((at_literal 0 z).sub (at_one _)).nonzero (sub_ne_zero.mpr hz)
  have w := varY_ne K
  unfold capTilt capBase
  field_simp
  ring

lemma cap_off (z : K) (p : ℕ) :
    varY K^(p+1) * offFactor (varY K)⁻¹ (capTilt z) p =
      varY K^(p+1)+capBase z := by
  rw [offFactor,mul_add,mul_one,capTilt,pow_succ,inv_pow]
  have h := varY_ne K
  field_simp

lemma cap_on (K : Type) [Field K] (p : ℕ) :
    varY K^p * onFactor (varY K)⁻¹ p=varY K^p-1 := by
  rw [onFactor,mul_sub,mul_one,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (varY_ne _))]

lemma cap_off_at (hz : z≠1) (p : ℕ) :
    AtValue 0 (varY K^(p+1)*offFactor (varY K)⁻¹ (capTilt z) p) (z-1)⁻¹ := by
  rw [cap_off]
  simpa using ((at_var 0).pow (p+1)).add (cap_base hz)

lemma cap_on_at (K : Type) [Field K] {p : ℕ} (hp : 0<p) :
    AtValue 0 (varY K^p*onFactor (varY K)⁻¹ p) (-1) := by
  rw [cap_on]
  simpa only [zero_pow hp.ne',zero_sub] using ((at_var (0:K)).pow p).sub (at_one _)

lemma cap_regular (hz : z≠1) : D7.Zero.RegularShares (varY K)⁻¹ (capTilt z) := by
  intro p hp
  exact ⟨right_ne_zero_of_mul ((cap_off_at hz p).nonzero (inv_ne_zero (sub_ne_zero.mpr hz))),
    right_ne_zero_of_mul ((cap_on_at K hp).nonzero (neg_ne_zero.mpr one_ne_zero))⟩

lemma cap_phi (hz : z≠1) (p : ℕ) :
    AtValue 0 (phi (varY K)⁻¹ (capTilt z) p) 1 := by
  have e := cap_off z p
  rw [offFactor,mul_add,mul_one] at e
  rw [phi,←mul_div_mul_left _ _ (pow_ne_zero (p+1) (varY_ne K)),add_left_cancel e]
  have nz := inv_ne_zero (sub_ne_zero.mpr hz)
  simpa only [div_self nz] using (cap_base hz).div (cap_off_at hz p) nz

lemma cap_psi (K : Type) [Field K] {p : ℕ} (hp : 0<p) :
    AtValue 0 (psi (varY K)⁻¹ p) 1 := by
  rw [psi,←mul_div_mul_left _ _ (pow_ne_zero p (varY_ne K)),mul_neg,inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (varY_ne _))]
  have nz : -(1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  simpa only [div_self nz] using (at_one 0).neg.div (cap_on_at K hp) nz

end D7.RowRec
end

-- Original module D7.RowRecStarCap
/-!
# Scaling the off and on products at infinity

There are at most d spokes at a centre of degree d. After the common
scaling the product with the centre unselected has an extra zero,
whereas the selected product is a unit.
-/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows degree)
open D7.Zero (RatY varY constY offWeight plain chosen phi psi varY_ne offFactor onFactor
  rowWeight labelSum)

variable {K : Type} [Field K] {z : K}

lemma cap_off_weight (hz : z≠1) (M : Multiset ℕ) :
    AtValue 0 (varY K^(M.sum+M.card)*offWeight (varY K)⁻¹ (capTilt z) M) ((z-1)⁻¹^M.card) := by
  induction M using Multiset.induction_on with
  | empty => simpa [offWeight] using at_one (0:K)
  | cons p M ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,show p+M.sum+(M.card+1)=p+1+(M.sum+M.card) by omega,
      pow_add,pow_succ' ((z-1)⁻¹),offWeight,Multiset.map_cons,Multiset.prod_cons,mul_mul_mul_comm]
    exact (cap_off_at hz p).mul ih

lemma cap_on_weight (K : Type) [Field K] {M : Multiset ℕ} (pos : D7.Zero.Positive M) :
    AtValue 0 (varY K^M.sum*(M.map (onFactor (varY K)⁻¹)).prod) ((-1)^M.card) := by
  induction M using Multiset.induction_on with
  | empty => simpa using at_one (0:K)
  | cons p M ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,pow_add,pow_succ' (-1:K),
      Multiset.map_cons,Multiset.prod_cons,mul_mul_mul_comm]
    exact (cap_on_at K (pos p (Multiset.mem_cons_self ..))).mul
      (ih (fun i hi => pos i (Multiset.mem_cons_of_mem hi)))

def starScale (K : Type) [Field K] (s : Trunk.Side) :=
  varY K^((widths s).sum+(degree s+1))

lemma cap_unselected (hz : z≠1) (s : Trunk.Side) :
    AtValue 0 (starScale K s*plain (varY K)⁻¹ (capTilt z) s) 0 := by
  have q : (widths s).sum+(degree s+1) =
      (D7.Zero.posStars s).card+1+((widths s).sum+(widths s).card) := by
    rw [D7.Zero.active_count];omega
  rw [starScale,q,pow_add,mul_assoc]
  simpa [plain] using ((at_var 0).pow ((D7.Zero.posStars s).card+1)).mul (cap_off_weight hz (widths s))

lemma cap_selected (hz : z≠1) (s : Trunk.Side) :
    AtValue 0 (starScale K s*(capTilt z*chosen (varY K)⁻¹ s))
      ((z-1)⁻¹*(-1)^(widths s).card) := by
  have e := (cap_base hz).mul (cap_on_weight K (Trunk.widths_positive s))
  rw [starScale,chosen,D7.Zero.onWeight,pow_add,pow_succ,capTilt,inv_pow]
  have h := varY_ne K
  convert e using 1
  field_simp

def starRatio (z : K) (s : Trunk.Side) :=
  plain (varY K)⁻¹ (capTilt z) s / (capTilt z * chosen (varY K)⁻¹ s)

lemma cap_ratio (hz : z≠1) (s : Trunk.Side) : AtValue 0 (starRatio z s) 0 := by
  rw [starRatio,←mul_div_mul_left _ _ (show starScale K s≠0 from pow_ne_zero _ (varY_ne _))]
  simpa only [zero_div] using (cap_unselected hz s).div (cap_selected hz s)
    (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hz)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

lemma cap_den_ne (hz : z≠1) (s : Trunk.Side) : capTilt z*chosen (varY K)⁻¹ s≠0 :=
  right_ne_zero_of_mul ((cap_selected hz s).nonzero
    (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hz)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))

lemma row_weight_one (z : K) (s : Trunk.Side) :
    rowWeight z (fun _ => 1) s = labelSum z (zeroRows s).sum := by
  unfold rowWeight
  induction zeroRows s using Multiset.induction_on with
  | empty => simp [labelSum]
  | cons c B ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,ih,D7.Zero.label_sum_add,one_mul]

def starRegular (z : K) (s : Trunk.Side) :=
  starRatio z s*rowWeight (constY z) (phi (varY K)⁻¹ (capTilt z)) s +
    rowWeight (constY z) (psi (varY K)⁻¹) s

lemma cap_regular_at (hz : z≠1) (s : Trunk.Side) :
    AtValue 0 (starRegular z s) (labelSum z (zeroRows s).sum) := by
  have h := at_literal 0 z
  have f := h.row_at (phi (varY K)⁻¹ (capTilt z)) (fun _ => 1) (fun p _ => cap_phi hz p) s
  have g := h.row_at (psi (varY K)⁻¹) (fun _ => 1) (fun _ hp => cap_psi K hp) s
  simpa only [zero_mul,zero_add,row_weight_one,starRegular] using ((cap_ratio hz s).mul f).add g

end D7.RowRec
end

-- Original module D7.RowRecStarUpper
/-!
# The complete list seen at the zero centre

At the upper end in Y each terminal at a spoke receives weight one.
The marked centre neighbours, together with all these terminals,
are therefore determined as a multiset of types.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open Trunk (widths zeroRows degree tipType)
open D7.Zero (varY constY varY_ne typeValue labelSum formalZ LabelField neighbourPoly)

variable {K : Type} [Field K] {z : K} {s t u v : Trunk.Side}

lemma cap_value (hz : z≠1) (s t : Trunk.Side) :
    rawStar (varY K)⁻¹ (constY z) (capTilt z) s t /
      (capTilt z*D7.Zero.chosen (varY K)⁻¹ s) =
    typeValue (varY K)⁻¹ (constY z) (markedHeads s t) + starRegular z s := by
  rw [rawStar,starLoad,add_div,mul_div_cancel_left₀ _ (cap_den_ne hz s),
    starRegular,starRatio,div_mul_eq_mul_div]
  ring

lemma StarData.upper_eq (e : StarData s t u v) (hz : z≠1) :
    typeValue (varY K)⁻¹ (constY z) (markedHeads s t) -
      typeValue (varY K)⁻¹ (constY z) (markedHeads u v) =
    starRegular z u-starRegular z s := by
  have m := e.raw_star (varY K)⁻¹ (constY z) (capTilt z) (inv_ne_zero (varY_ne _))
    (inv_ne_one.mpr (D7.Zero.varY_ne_one _)) (cap_rule hz) (cap_regular hz)
  have cs : D7.Zero.chosen (varY K)⁻¹ s=D7.Zero.chosen (varY K)⁻¹ u := by
    rw [D7.Zero.chosen,D7.Zero.chosen,e.radius,e.spokes]
  have r := cap_value hz s t
  rw [m,cs,cap_value hz] at r
  linear_combination -r

lemma StarData.upper_polynomial (e : StarData s t u v) :
    neighbourPoly (markedHeads s t)-neighbourPoly (markedHeads u v)=
    C (labelSum formalZ (zeroRows u).sum-labelSum formalZ (zeroRows s).sum) := by
  apply bounded_reflection
  rw [map_sub,reflected_types,reflected_types,e.upper_eq D7.Zero.formalZ_ne]
  exact (cap_regular_at D7.Zero.formalZ_ne u).sub (cap_regular_at D7.Zero.formalZ_ne s)

def upperHeads (s t : Trunk.Side) := markedHeads s t + (zeroRows s).sum.map tipType

lemma upper_image (s t : Trunk.Side) :
    neighbourPoly (upperHeads s t) =
      neighbourPoly (markedHeads s t) + C (labelSum formalZ (zeroRows s).sum) := by
  simp [upperHeads,neighbourPoly,labelSum,Multiset.map_map,Function.comp_def,tipType,map_multiset_sum]

theorem StarData.upper_heads (e : StarData s t u v) : upperHeads s t=upperHeads u v := by
  apply D7.Zero.neighbour_injective
  rw [upper_image,upper_image]
  have h := e.upper_polynomial
  rw [map_sub] at h
  linear_combination h

end D7.RowRec
end

-- Original module D7.RowRecStarPlacement
/-! # Recovering the two lists of child types -/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows childType centreType tipType positive direct)
open D7.Zero (childKinds)

variable {s t u v : Trunk.Side}

def bareLabels (s : Trunk.Side) := direct s+(zeroRows s).sum

def starInner (s t : Trunk.Side) := centreType t ::ₘ (positive s).map childType

lemma star_layout (s t : Trunk.Side) :
    starInner s t + (bareLabels s).map tipType =
      if zeroRows t=0 then upperHeads s t else centreType t ::ₘ upperHeads s t := by
  unfold starInner bareLabels upperHeads markedHeads
  rw [D7.Zero.neighbours_parts,Multiset.map_add,Multiset.cons_add,add_left_comm]
  split <;> simp only [Multiset.cons_add,add_assoc]

lemma StarData.layout (e : StarData s t u v) :
    starInner s t + (bareLabels s).map tipType =
      starInner u v + (bareLabels u).map tipType := by
  rw [star_layout,star_layout,e.upper_heads]
  by_cases ht : zeroRows t=0
  · rw [ite_eq_left ht,ite_eq_left (e.no_other ht)]
  rw [ite_eq_right ht,ite_eq_right (show zeroRows v≠0 from fun h => ht (e.reversed.no_other h)),
    e.mark ht]

lemma star_layout_filter (s : Trunk.Side) (ht : Trunk.children t≠0) :
    ((starInner s t + (bareLabels s).map tipType).filter fun p => p.1≠0)=starInner s t := by
  rw [Multiset.filter_add]
  have h : (((bareLabels s).map tipType).filter fun p => p.1≠0) = 0 := by
    simp [Multiset.filter_map,tipType]
  rw [h,add_zero]
  apply Multiset.filter_eq_self.mpr
  intro p hp
  rcases Multiset.mem_cons.mp hp with rfl|hp
  · exact (Trunk.centre_positive ht).ne'
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp
  exact (State.positive_size hj).ne'

lemma StarData.inner_first (e : StarData s t u v) : starInner s t=starInner u v := by
  rw [←star_layout_filter s e.trees.right,e.layout,star_layout_filter u e.trees.symm.right]

lemma StarData.bare_labels (e : StarData s t u v) : bareLabels s=bareLabels u := by
  have h := e.layout
  rw [e.inner_first] at h
  have k := congrArg (Multiset.map Prod.snd) (add_left_cancel h)
  simpa only [Multiset.map_map,Function.comp_def,tipType,Multiset.map_id'] using k

lemma StarData.inner_last (e : StarData s t u v) : (positive t).map childType=(positive v).map childType := by
  have h := marked_inner e.toOne
  rw [Multiset.map_add,Multiset.map_add,←Multiset.cons_add,←Multiset.cons_add,←starInner,
    ←starInner,e.inner_first] at h
  exact add_left_cancel h

theorem StarData.near (e : StarData s t u v) :
    centreType t ::ₘ childKinds s=centreType v ::ₘ childKinds u := by
  rw [D7.Zero.child_kinds_split,D7.Zero.child_kinds_split,Multiset.add_comm,
    Multiset.add_comm _ ((positive u).map _),←Multiset.cons_add,←Multiset.cons_add,
    ←starInner,←starInner,e.inner_first,e.spokes]

theorem StarData.far (e : StarData s t u v) : childKinds t=childKinds v := by
  rw [D7.Zero.child_kinds_split,D7.Zero.child_kinds_split,e.inner_last,e.isolates]

end D7.RowRec
end

-- Original module D7.RowRecStarNext
/-!
# The subleading coefficient of the two row factors

The change of basis preserves monicity and shifts the subleading
coefficient by a fixed amount. This is needed only when at least two
spokes are present.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type*} [CommRing R] [Nontrivial R]
variable (x : ℕ → R) (h : ℕ) {P : R[X]}

lemma star_transform (m : P.Monic) :
    (transform x h P).Monic ∧ (transform x h P).natDegree=P.natDegree := by
  have a : (transform x h P).natDegree≤P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [transform_apply,coeff_sum,sum_def]
    exact Finset.sum_eq_zero fun j hj => by
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=rising x h j) (by
        rw [rising_degree]; exact (le_natDegree_of_mem_supp _ hj).trans_lt hk),mul_zero]
  have b : (transform x h P).coeff P.natDegree=1 := by
    rw [transform_top x h m.ne_zero,m.coeff_natDegree]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ a b,
    natDegree_eq_of_le_of_coeff_ne_zero a (b.trans_ne one_ne_zero)⟩

lemma star_next (m : P.Monic) :
    (transform x h P).nextCoeff = (rising x h P.natDegree).nextCoeff + P.nextCoeff := by
  have d := (star_transform x h m).2
  have r := rising_degree x h P.natDegree
  by_cases hn : P.natDegree=0
  · rw [nextCoeff_eq_zero.mpr (.inl (d.trans hn)),nextCoeff_eq_zero.mpr (.inl (r.trans hn)),
      nextCoeff_eq_zero.mpr (.inl hn),zero_add]
  have p := Nat.pos_of_ne_zero hn
  rw [nextCoeff_of_natDegree_pos (d.symm ▸ p),nextCoeff_of_natDegree_pos (p.trans_eq r.symm),
    nextCoeff_of_natDegree_pos p,d,r]
  have sub : P.support ⊆ Finset.range (P.natDegree+1) :=
    fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp _ hi))
  rw [transform_apply,sum_eq_of_subset _ (by simp) sub,Finset.sum_range_succ,m.coeff_natDegree,
    map_one,one_mul,coeff_add,add_comm]
  congr 1
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem (P.natDegree-1) (Finset.mem_range.mpr (by omega))]
  · have e := (rising_monic x h (P.natDegree-1)).coeff_natDegree
    rw [rising_degree] at e
    rw [coeff_C_mul,e,mul_one]
  intro j hj ne
  have lt := Finset.mem_range.mp hj
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=rising x h j) (by rw [rising_degree];omega),mul_zero]

lemma star_division (m : P.Monic) (p : 0<P.natDegree) :
    P.divX.Monic ∧ P.divX.natDegree=P.natDegree-1 := by
  have a : P.divX.natDegree≤P.natDegree-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_divX,coeff_eq_zero_of_natDegree_lt (by omega)]
  have b : P.divX.coeff (P.natDegree-1)=1 := by
    rw [coeff_divX,Nat.sub_add_cancel p,m.coeff_natDegree]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ a b,
    natDegree_eq_of_le_of_coeff_ne_zero a (b.trans_ne one_ne_zero)⟩

lemma star_div_next (m : P.Monic) (p : 2≤P.natDegree) :
    P.divX.nextCoeff=P.nextCoeff := by
  have d := (star_division m (by omega)).2
  rw [nextCoeff_of_natDegree_pos (p:=P.divX) (by omega),nextCoeff_of_natDegree_pos (by omega),d,
    coeff_divX,Nat.sub_add_cancel (by omega)]

omit [Nontrivial R] in
lemma star_full_next (W : Side) : (full x W).nextCoeff = form x W.sum := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product,form,nextCoeff]
  | cons c W ih =>
    rw [full,Multiset.map_cons,product_cons,Monic.nextCoeff_mul (monic_X_add_C _) (product_monic _),
      nextCoeff_X_add_C,←full,ih,Multiset.sum_cons]
    simp [form]

end D7.RowRec
end

-- Original module D7.RowRecStarTotal
/-!
# Dividing the total between direct labels and spokes
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (direct leaves zeroRows)

variable {s t u v : Trunk.Side}

lemma star_F_next (h : ℕ) (W : Side) : (F h curve W).Monic ∧
    (F h curve W).nextCoeff = (rising curve h W.card).nextCoeff + form curve W.sum := by
  have m : (full curve W).Monic := product_monic _
  exact ⟨(star_transform curve h m).1,by rw [F,star_next _ _ m,full_degree,star_full_next]⟩

lemma star_G_next {W : Side} (h : 2≤W.card) : (G curve W).Monic ∧
    (G curve W).nextCoeff = (rising curve 1 (W.card-1)).nextCoeff + form curve W.sum := by
  have m : (full curve W).Monic := product_monic _
  have d : 2≤(full curve W).natDegree := by rw [full_degree];exact h
  obtain ⟨md,deg⟩ := star_division m (by omega)
  exact ⟨(star_transform curve 1 md).1,by
    rw [G,star_next _ _ md,deg,star_div_next m d,full_degree,star_full_next]⟩

lemma StarData.isolate_total (e : StarData s t u v) : (zeroRows t).sum=(zeroRows v).sum := by
  apply D7.Zero.label_injective
  rw [←row_weight_one,←row_weight_one,e.isolate_sum]

lemma StarData.isolate_next (e : StarData s t u v) :
    (F (leaves t) curve (zeroRows t)).nextCoeff=(F (leaves v) curve (zeroRows v)).nextCoeff := by
  rw [(star_F_next _ _).2,(star_F_next _ (zeroRows v)).2,e.isolate_total,e.other_count]
  by_cases ht : zeroRows t=0
  · simp [e.no_other ht,rising]
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)]

theorem StarData.spoke_total (e : StarData s t u v) (h : 2≤(zeroRows s).card) :
    (zeroRows s).sum=(zeroRows u).sum := by
  have k := congrArg (Polynomial.map (atLabels curve)) (star_factors e.toOne)
  rw [Polynomial.map_mul,Polynomial.map_mul,labels_F,labels_F,labels_G,labels_G] at k
  have l := congrArg nextCoeff k
  obtain ⟨m,q⟩ := star_G_next h
  obtain ⟨n,r⟩ := star_G_next (h.trans_eq e.count)
  rw [Monic.nextCoeff_mul m (star_F_next _ _).1,Monic.nextCoeff_mul n (star_F_next _ _).1,
    e.isolate_next,q,r,e.count] at l
  exact curve_injective (add_left_cancel (add_right_cancel l))

theorem StarData.direct_eq (e : StarData s t u v) (h : 2≤(zeroRows s).card) :
    direct s=direct u := by
  have k := e.bare_labels
  rw [bareLabels,bareLabels,e.spoke_total h] at k
  exact add_right_cancel k

end D7.RowRec
end

-- Original module D7.RowRecStarInvert
/-!
# Reading the highest changing terminal label

The second reciprocal substitution is in the label variable.
A single scaling by the greatest relevant degree keeps every width
regular, including those whose leading labels had cancelled.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (formalZ LabelField JointField labelSum varY constY embedY varY_ne)

def reLabel : Poly →+* JointField :=
  eval₂RingHom (((embedY LabelField).comp C).comp ((embedY ℚ).comp C)) (varY LabelField)⁻¹

lemma reLabel_C (c : ℚ) : reLabel (C c) = constY (constY c) := eval₂_C _ _

lemma reLabel_X : reLabel X = (varY LabelField)⁻¹ := eval₂_X _ _

lemma reLabel_row (c : Row) :
    reLabel (form curve c) = labelSum (varY LabelField)⁻¹ c := by
  simp [form,curve,reLabel_X,labelSum,map_multiset_sum,Function.comp_def]

lemma scaled_monomial (c : ℚ) {n i : ℕ} (hi : i ≤ n) :
    AtValue 0 (varY LabelField^n * reLabel (C c * X^i)) (if i=n then constY c else 0) := by
  have h := mul_inv_cancel₀ (pow_ne_zero i (varY_ne LabelField))
  rw [map_mul,map_pow,reLabel_X,reLabel_C,inv_pow,mul_left_comm]
  have r : varY LabelField^n * (varY LabelField^i)⁻¹ = varY LabelField^(n-i) := by
    conv => lhs; lhs; rhs; rw [←Nat.sub_add_cancel hi]
    rw [pow_add,mul_assoc,h,mul_one]
  rw [r]
  have k := (at_literal 0 (constY c)).mul ((at_var 0).pow (n-i))
  by_cases e : i=n
  · simpa only [e,Nat.sub_self,pow_zero,mul_one,ite_true] using k
  simpa only [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne hi e)).ne',mul_zero,ite_eq_right e] using k

lemma scaled_label (P : Poly) {n : ℕ} (h : P.natDegree≤n) :
    AtValue 0 (varY LabelField^n * reLabel P) (constY (P.coeff n)) := by
  have w := at_fin_sum P.support (fun i => varY LabelField^n * reLabel (C (P.coeff i) * X^i))
    (fun i => if i=n then constY (P.coeff i) else 0)
    (fun i hi => scaled_monomial (P.coeff i) ((le_natDegree_of_mem_supp _ hi).trans h))
  rw [←Finset.mul_sum,←map_sum,←P.as_sum_support_C_mul_X_pow,Finset.sum_ite_eq'] at w
  by_cases hn : n∈P.support
  · rw [ite_eq_left hn] at w
    exact w
  rw [ite_eq_right hn] at w
  rw [notMem_support_iff.mp hn,show constY (0:ℚ)=0 by simp [constY]]
  exact w

lemma tip_share (p : ℕ) :
    D7.Zero.typeShare (varY ℚ) (constY 1) (D7.Zero.tipIndex p)=D7.Zero.psi formalZ p := by
  rw [D7.Zero.terminal_response,D7.Zero.response,D7.Zero.psi,D7.Zero.onFactor,
    ←neg_div_neg_eq (varY ℚ^p),neg_sub]
  rfl

lemma psi_independent {S : Finset ℕ} (c : ℕ → ℚ) (hp : ∀ p ∈ S, 0<p)
    (eq : ∑ p ∈ S, D7.Zero.psi formalZ p*constY (c p)=0) :
    ∀ p ∈ S, c p=0 := by
  let T := S.image D7.Zero.tipIndex
  have prop : ∀ k ∈ T, 0<k.1 ∧ k.2=0 := by
    intro k hk
    obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨hp p hm,rfl⟩
  have h : ∀ k ∈ T, c k.1=0 := by
    apply D7.Zero.type_shares_independent 1 (fun k => c k.1) one_ne_zero
      (fun k hk => (prop k hk).1) (.inr fun k hk => (prop k hk).2)
    have inj : Function.Injective D7.Zero.tipIndex := fun _ _ e => congrArg Prod.fst e
    rw [show T=S.image D7.Zero.tipIndex from rfl,Finset.sum_image inj.injOn]
    simp only [tip_share]
    exact eq
  exact fun p hm => h _ (Finset.mem_image_of_mem _ hm)

end D7.RowRec
end

-- Original module D7.RowRecStarLimit
/-!
# Independence of the spoke coefficients over the label polynomials

At Z=infinity the tilt becomes -1. The unselected and selected
products then have the same zero-child factors. Every coefficient
has the same nonzero multiplier times the ordinary endpoint share.
-/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows degree)
open D7.Zero (LabelField JointField formalZ varY constY labelZ phi psi plain chosen offFactor
  onFactor varY_ne)

lemma independent_limit {S : Finset ℕ} {b : LabelField} (hb : b≠0)
    (hp : ∀ p ∈ S, 0<p) (f : ℕ → JointField)
    (hf : ∀ p ∈ S, AtValue 0 (f p) (b*psi formalZ p))
    (g : ℕ → Poly) (eq : ∑ p ∈ S, f p*reLabel (g p)=0) :
    ∀ p ∈ S, g p=0 := by
  intro p hm
  by_contra ne
  let T := S.filter (fun i => g i≠0)
  have ht : T.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hm,ne⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image T (fun j => (g j).natDegree) ht
  obtain ⟨mem,nz⟩ := Finset.mem_filter.mp hk
  let n := (g k).natDegree
  have lim (j : ℕ) (hj : j∈S) : (g j).natDegree≤n := by
    by_cases z : g j=0
    · rw [z,Polynomial.natDegree_zero];exact Nat.zero_le _
    exact hmax j (Finset.mem_filter.mpr ⟨hj,z⟩)
  have r := at_fin_sum S (fun j => f j*(varY LabelField^n*reLabel (g j)))
    (fun j => b*psi formalZ j*constY ((g j).coeff n))
    (fun j hj => (hf j hj).mul (scaled_label (g j) (lim j hj)))
  have w : ∑ j ∈ S, f j*(varY LabelField^n*reLabel (g j))=0 := by
    simp_rw [mul_left_comm (f _) (varY LabelField^n)]
    rw [←Finset.mul_sum,eq,mul_zero]
  rw [w] at r
  have d := r.unique (at_zero _)
  simp_rw [mul_assoc b] at d
  rw [←Finset.mul_sum] at d
  exact (Polynomial.leadingCoeff_ne_zero.mpr nz)
    (psi_independent (fun j => (g j).coeff n) hp ((mul_eq_zero.mp d).resolve_left hb) k mem)

def lastTilt := (varY LabelField*labelZ-1)/(1-varY LabelField)

lemma last_rule : labelZ + lastTilt = (varY LabelField)⁻¹*(1+lastTilt) := by
  have h := varY_ne LabelField
  have d := sub_ne_zero.mpr (D7.Zero.varY_ne_one LabelField).symm
  unfold lastTilt
  field_simp
  ring

lemma last_at : AtValue 0 lastTilt (-1) := by
  simpa only [zero_mul,zero_sub,sub_zero,div_one,lastTilt,labelZ] using
    (((at_var 0).mul (at_literal _ formalZ)).sub (at_one _)).div
      ((at_one _).sub (at_var _)) (by simp)

lemma last_off (p : ℕ) :
    AtValue 0 (offFactor labelZ lastTilt p) (onFactor formalZ p) := by
  simpa only [neg_one_mul,←sub_eq_add_neg,offFactor,onFactor,labelZ] using
    (at_one _).add (last_at.mul ((at_literal _ formalZ).pow p))

lemma last_regular : D7.Zero.RegularShares labelZ lastTilt := by
  intro p hp
  have nz := sub_ne_zero.mpr (formal_powers p hp).symm
  exact ⟨(last_off p).nonzero nz,
    ((at_one 0).sub ((at_literal _ formalZ).pow p)).nonzero nz⟩

def spokeTest {K : Type} [Field K] (y a : K) (s : Trunk.Side) (p : ℕ) :=
  plain y a s * phi y a p + (a*chosen y s)*psi y p

lemma last_spoke (s : Trunk.Side) {p : ℕ} (hp : 0<p) :
    AtValue 0 (spokeTest labelZ lastTilt s p)
      ((plain formalZ (-1) s - chosen formalZ s)*psi formalZ p) := by
  have nz := sub_ne_zero.mpr (formal_powers p hp).symm
  have y := at_literal 0 formalZ
  have f := (last_at.mul (y.pow p)).div (last_off p) nz
  rw [neg_one_mul] at f
  have h := ((y.plain_at last_at s).mul f).add
    ((last_at.mul (y.chosen_at s)).mul ((y.pow p).neg.div ((at_one _).sub (y.pow p)) nz))
  rw [sub_mul,sub_eq_add_neg]
  rw [neg_one_mul,neg_mul] at h
  exact h

lemma last_multiplier (s : Trunk.Side) (hd : 0<degree s) :
    plain formalZ (-1) s-chosen formalZ s≠0 := by
  have f : offFactor formalZ (-1)=onFactor formalZ := by
    funext p;rw [offFactor,neg_one_mul,←sub_eq_add_neg,onFactor]
  have nz : ((widths s).map (onFactor formalZ)).prod≠0 := by
    rw [Ne,Multiset.prod_eq_zero_iff]
    intro h
    obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
    exact (sub_ne_zero.mpr (formal_powers _ (Trunk.widths_positive s _ hp)).symm) e
  rw [plain,chosen,D7.Zero.offWeight,D7.Zero.onWeight,f,←one_sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (formal_powers _ hd).symm) nz

end D7.RowRec
end

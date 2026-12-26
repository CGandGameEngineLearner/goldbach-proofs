import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroPrivateRegular

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroPrivateLimit
/-!
# Specialization at z = 1 along the independent-zero locus

For fixed y > 1 set g = 1/t and z = (1+yt)/(1+t). All normalized
shares are regular at t = 0, where each becomes 1/y. Polynomial
identity therefore gives the full limiting equation at every y > 1.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

lemma OnRay.div {f g : ℚ → ℚ} (a : OnRay f) (b : OnRay g)
    (hn : ∀ x, 0≤x → g x≠0) : OnRay (fun x => f x/g x) := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  refine ⟨p*s,q*r,fun x hx => ?_⟩
  obtain ⟨l,u⟩ := h x hx
  obtain ⟨m,v⟩ := k x hx
  rw [Polynomial.eval_mul,Polynomial.eval_mul,u,v]
  have hh := hn x hx
  refine ⟨mul_ne_zero l (mul_ne_zero hh m),?_⟩
  field_simp

lemma OnRay.pow {f : ℚ → ℚ} (a : OnRay f) (n : ℕ) : OnRay (fun x => f x^n) := by
  induction n with
  | zero => simpa using const_ray 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul a

lemma OnRay.origin {f g : ℚ → ℚ} (a : OnRay f) (b : OnRay g)
    (e : ∀ x, 0<x → f x=g x) : f 0=g 0 := by
  have h {f : ℚ → ℚ} (hf : OnRay f) : regularAtZero f := by
    obtain ⟨p,q,k⟩ := hf
    exact ⟨p,q,(k 0 le_rfl).1,fun x hx => (k x hx).2⟩
  exact regular_extend (h a) (h b) e

def axisZ (y t : ℚ) := (1+y*t)/(1+t)
def axisRate (y t : ℚ) (p : ℕ) := ((y*t+y^p)/(t+y^p))/y

lemma axis_relation (y : ℚ) {t : ℚ} (ht : 0<t) : y+t⁻¹ = axisZ y t*(1+t⁻¹) := by
  unfold axisZ
  field_simp
  ring

lemma axis_rate (y : ℚ) {t : ℚ} (ht : 0<t) (hy : 0<y) : axisRate y t=rateRatio y t⁻¹ := by
  funext p
  rw [axisRate,rateRatio,ratio,normal]
  have hn : 1+t⁻¹*y^p ≠ 0 := by positivity
  have hw : t+y^p ≠ 0 := by positivity
  field_simp

lemma axis_z_ray (y : ℚ) : OnRay (axisZ y) :=
  ((const_ray 1).add ((const_ray y).mul variable_ray)).div
    ((const_ray 1).add variable_ray) (by intro x hx;positivity)

lemma axis_rate_ray {y : ℚ} (hy : 0<y) (p : ℕ) : OnRay (fun x => axisRate y x p) :=
  (((const_ray y).mul variable_ray).add (const_ray (y^p))).div
    (variable_ray.add (const_ray (y^p))) (by intro x hx;positivity) |>.div
      (const_ray y) (fun _ _ => hy.ne')

lemma visible_ray {y : ℚ} (hy : 0<y) (s t : Trunk.Side) :
    OnRay (fun x => visibleScore y (axisZ y x) (axisRate y x) s t) := by
  have a : OnRay (fun x => excessTypes y (axisZ y x) s) := by
    apply OnRay.sum
    intro i
    exact (const_ray _).mul ((axis_z_ray y).pow _)
  have b : OnRay (fun x => ((allZero s t).map (axisRate y x)).prod) :=
    OnRay.prod _ (axis_rate_ray hy)
  exact (((axis_rate_ray hy (degree s)).sub (const_ray 1)).mul a).add
    ((b.sub (const_ray 1)).mul ((const_ray (y^degree t)).mul ((axis_z_ray y).pow (leaves t))))

variable {s t u v : Trunk.Side}

theorem Quiet.axis (e : Quiet s t u v) (h : zeroRows t≠0) {y : ℚ} (hy : 1<y) :
    visibleScore y 1 (fun _ => 1/y) s t = visibleScore y 1 (fun _ => 1/y) u v := by
  have hp := zero_lt_one.trans hy
  have k := OnRay.origin (visible_ray hp s t) (visible_ray hp u v) (by
    intro x hx
    rw [axis_rate y hx hp]
    exact e.visible_score y _ _ h hp (inv_pos.mpr hx) (axis_relation y hx))
  have he : axisRate y 0 = fun _ => 1/y := by
    funext i
    simp [axisRate,div_self (pow_pos hp i).ne']
  simpa only [he,axisZ,mul_zero,add_zero,div_one] using k

end D7.Zero
end

-- Original module D7.ZeroPrivateOrders
/-!
# The size polynomial of the independent-zero variation

The constant term counts the positive children at the zero centre,
up to the indicator of an empty effective degree opposite it. If no
positive child is on the opposite side, the aggregate type table
also gives the effective degree directly, including degree zero.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def sizeWeight (a : Kind) := (X:R)^a.1-1
def sizeExcess (s : Trunk.Side) := ((litKinds s).map sizeWeight).sum
def sizeTest (s t : Trunk.Side) :=
  sizeExcess s + X^(effective t)*geometric ((zeroRows t).card+1)

lemma effective_degree (s : Trunk.Side) : degree s = effective s + (zeroRows s).card := by
  rw [direct_total,effective,zero_widths]
  omega

lemma eval_size (y : ℚ) (s : Trunk.Side) : eval y (sizeExcess s) = excessTypes y 1 s := by
  have h (A : Deck.Bag) :
      eval y ((A.map childType).map sizeWeight).sum =
        (A.map fun i => (y^i.2.card-1)*(1:ℚ)^i.1).sum := by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a A ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,eval_add,ih,sizeWeight,
        eval_sub,eval_X_pow,eval_one,Multiset.map_cons,Multiset.sum_cons,one_pow,mul_one]
      rfl
  exact h _

lemma excess_zero (s : Trunk.Side) : eval 0 (sizeExcess s) = -((positive s).card : ℚ) := by
  rw [eval_size,excessTypes]
  have h : (positive s).map (fun i => ((0:ℚ)^i.2.card-1)*(1:ℚ)^i.1) =
      (positive s).map (fun _ => (-1:ℚ)) :=
    Multiset.map_congr rfl (fun i hi => by simp [zero_pow (positive_size hi).ne'])
  rw [h,Multiset.map_const',Multiset.sum_replicate]
  simp

lemma axis_geometric {y : ℚ} (hy : y≠0) (e r : ℕ) :
    ((1/y)^(r+1)-1)*y^(e+r) = (1/y-1)*(y^e*eval y (geometric (r+1))) := by
  have h := congrArg (eval y) (geometric_identity (r+1))
  rw [eval_mul,eval_sub,eval_one,eval_X,eval_sub,eval_one,eval_X_pow,pow_succ] at h
  rw [div_pow,one_pow,pow_succ,pow_add]
  field_simp
  linear_combination -h

lemma axis_formula {y : ℚ} (hy : y≠0) (s t : Trunk.Side) :
    visibleScore y 1 (fun _ => 1/y) s t = (1/y-1)*eval y (sizeTest s t) := by
  rw [visibleScore,weightTerm,allZero,Multiset.map_const',Multiset.prod_replicate,
    Multiset.card_cons,zero_widths,one_pow,mul_one,effective_degree t,axis_geometric hy,
    sizeTest,eval_add,eval_mul,eval_X_pow,eval_size,mul_add]

variable {s t u v : Trunk.Side}

lemma Quiet.size_test (m : Quiet s t u v) (ht : zeroRows t≠0) :
    sizeTest s t=sizeTest u v := by
  apply polynomial_on_grid
  intro y hy
  have k := m.axis ht hy
  have h := (zero_lt_one.trans hy).ne'
  rw [axis_formula h,axis_formula h] at k
  exact mul_left_cancel₀ (sub_ne_zero.mpr (fun e => hy.ne ((div_eq_one_iff_eq h).mp e))) k

lemma Quiet.child_counts (m : Quiet s t u v) (ht : zeroRows t≠0)
    (a : State.effective t≠0) (b : State.effective v≠0) :
    (positive s).card=(positive u).card ∧ (positive t).card=(positive v).card := by
  have h := congrArg (eval 0) (m.size_test ht)
  rw [sizeTest,sizeTest,eval_add,eval_add,eval_mul,eval_mul,eval_X_pow,eval_X_pow,
    zero_pow a,zero_pow b,zero_mul,zero_mul,add_zero,add_zero,excess_zero,excess_zero,
    neg_inj] at h
  have k := Nat.cast_injective (R:=ℚ) h
  have l := m.child_total
  rw [countBright,countBright,k] at l
  exact ⟨k,add_left_cancel l⟩

lemma Quiet.no_opposite_degree (m : Quiet s t u v) (ht : zeroRows t≠0)
    (a : positive t=0) (b : positive v=0) : degree t=degree v := by
  have h := congrArg (fun l => (l.map sizeWeight).sum) m.all_lit
  simp only [allLit,litKinds,a,b,Multiset.map_zero,add_zero,Multiset.map_cons,
    Multiset.sum_cons,sizeWeight] at h
  change X^degree t-1+sizeExcess s = X^degree v-1+sizeExcess u at h
  have k := m.size_test ht
  rw [sizeTest,sizeTest,m.counts,geometric,Finset.sum_range_succ,
    ←geometric,mul_add,mul_add,←pow_add,←pow_add] at k
  rw [effective_degree t,effective_degree v,m.counts] at h
  have hn := geometric_ne (show 0 < (zeroRows v).card from Multiset.card_pos.mpr
    (fun hv => ht (Multiset.card_eq_zero.mp (by rw [m.counts,hv];rfl))))
  have e : (X:R)^State.effective t * geometric (zeroRows v).card =
      X^State.effective v*geometric (zeroRows v).card := by linear_combination k-h
  rw [effective_degree t,effective_degree v,m.counts,power_inj (mul_right_cancel₀ hn e)]

end D7.Zero
end

-- Original module D7.ZeroPrivateDegree
/-!
# Identifying the degree of the positive centre

When it has a positive child and at least one zero child, its branching
record is visible. The leading reversal fixes all zero-child rows and
hence the opposite centre degree, resolving a possible exchange of the
two branching records. In the other case use the size polynomial.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma Quiet.opposite_dark (e : Quiet s t u v) (ht : zeroRows t≠0) : zeroRows v≠0 := by
  intro h
  exact ht (Multiset.card_eq_zero.mp (by rw [e.counts,h];rfl))

lemma Quiet.degree_by_rows (e : Quiet s t u v) (h : zeroRows t=zeroRows v) :
    degree s=degree u := by
  have k := e.widths
  rw [Trunk.widths,Trunk.widths,h,←Multiset.singleton_add,←Multiset.singleton_add] at k
  exact Multiset.singleton_inj.mp (add_right_cancel k)

lemma marked_degree {s v : Trunk.Side} (a : State.matchedSide s v) (h : 2 ≤ (children s).card) :
    degree s=degree v := by
  rw [degree_eq,degree_eq,a.1,a.2 h]

lemma Quiet.branch_degree (e : Quiet s t u v) (ht : zeroRows t≠0) (hp : positive t≠0)
    (a : State.effective t≠0) (b : State.effective v≠0) : degree t=degree v := by
  have hm := Multiset.card_pos.mpr ht
  have hn := Multiset.card_pos.mpr hp
  have hw : 2≤(children t).card := by rw [zero_child_count,zero_widths];omega
  have hv : 2≤(children v).card := by
    rw [zero_child_count,zero_widths,←e.counts,←(e.child_counts ht a b).2]
    omega
  rcases branching_centres e.trees with ⟨_,k⟩|⟨l,r⟩
  · exact marked_degree k hw
  have d := e.degree_by_rows (e.regular_rows a b)
  exact (marked_degree r hw).trans (d.symm.trans (marked_degree l (hv.trans_eq l.1.symm)))

theorem Quiet.positive_degree (e : Quiet s t u v) (ht : zeroRows t≠0) : degree t=degree v := by
  by_cases h : 2 ≤ countBright s t
  · by_cases a : State.effective t≠0
    · have b := (e.effective h).mp a
      by_cases hp : positive t=0
      · have hv : positive v=0 := Multiset.card_eq_zero.mp
          ((e.child_counts ht a b).2.symm.trans (Multiset.card_eq_zero.mpr hp))
        exact e.no_opposite_degree ht hp hv
      exact e.branch_degree ht hp a b
    have l := not_not.mp a
    have r := not_not.mp (mt (e.effective h).mpr a)
    rw [effective_degree,effective_degree,l,r,e.counts]
  have hs := Multiset.card_pos.mpr e.active
  have hu := Multiset.card_pos.mpr e.symm.active
  have he := e.child_total
  unfold countBright at he h
  exact e.no_opposite_degree ht (Multiset.card_eq_zero.mp (by omega))
    (Multiset.card_eq_zero.mp (by omega))

lemma Quiet.head (e : Quiet s t u v) (ht : zeroRows t≠0) : centreType t=centreType v :=
  Prod.ext (e.positive_degree ht) (e.read ht).1

lemma Quiet.excess_eq (e : Quiet s t u v) (ht : zeroRows t≠0) {y z g : ℚ}
    (hy : 0<y) (hg : 0<g) (he : y+g=z*(1+g)) :
    (rateRatio y g (degree s)-1) * excessTypes y z s =
    (rateRatio y g (degree u)-1) * excessTypes y z u := by
  have k := e.visible_score y z g ht hy hg he
  rw [visibleScore,visibleScore,weightTerm,weightTerm,e.positive_degree ht,(e.read ht).1,
    allZero,allZero,e.widths] at k
  exact add_right_cancel k

end D7.Zero
end

-- Original module D7.ZeroPrivatePole
/-!
# Identifying the degree of the isolated centre

At y = 2 each degree gives a different linear denominator in z.
At its zero the sum of all positive-child excess terms is strictly
positive, so the other polynomial must have the same denominator.
This proves the degree equality even when several rows have equal size.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def privatePole (p : ℕ) : R := X-1+(2-X)*C ((2:ℚ)^p)
def privateSignal (s : Trunk.Side) : R :=
  ((positive s).map fun j => C ((2:ℚ)^j.2.card-1)*X^j.1).sum

lemma pole_value (z : ℚ) (p : ℕ) :
    eval z (privatePole p) = z-1+(2-z)*2^p := by simp [privatePole,eval_mul]

lemma signal_value (z : ℚ) (s : Trunk.Side) :
    eval z (privateSignal s)=excessTypes 2 z s := by
  have h (A : Deck.Bag) :
      eval z (A.map fun j => C ((2:ℚ)^j.2.card-1)*X^j.1).sum =
        (A.map fun j => ((2:ℚ)^j.2.card-1)*z^j.1).sum := by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a A ih => rw [Multiset.map_cons,Multiset.sum_cons,eval_add,eval_mul,eval_C,eval_X_pow,
        ih,Multiset.map_cons,Multiset.sum_cons]
  exact h _

lemma rational_sum_gt (l : Multiset ℚ) (h : ∀ i ∈ l, 0 < i) (hn : l≠0) : 0<l.sum := by
  induction l using Multiset.induction_on with
  | empty => contradiction
  | cons i l ih =>
    rw [Multiset.sum_cons]
    have hi := h i (Multiset.mem_cons_self ..)
    by_cases m : l=0
    · simpa [m] using hi
    exact add_pos hi (ih (fun a ha => h a (Multiset.mem_cons_of_mem ha)) m)

lemma signal_pos {z : ℚ} (hz : 0<z) {s : Trunk.Side} (hs : positive s≠0) :
    0 < eval z (privateSignal s) := by
  rw [signal_value,excessTypes]
  apply rational_sum_gt
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp ha
    exact mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (positive_size hj).ne')) (pow_pos hz _)
  exact fun h => hs (Multiset.map_eq_zero.mp h)

lemma ratio_denominator {z g : ℚ} (hg : 0<g) (he : 2+g=z*(1+g)) (p : ℕ) :
    (rateRatio 2 g p-1)*eval z (privatePole p) = -(g*(z-1)/2)*2^p := by
  have h : 2-z = g*(z-1) := by linear_combination he
  have a := (normal_pos (by norm_num : (0:ℚ)<2) hg p).ne'
  rw [rateRatio,ratio,pole_value,h]
  unfold normal at a ⊢
  field_simp
  ring

variable {s t u v : Trunk.Side}

lemma Quiet.pole_identity (e : Quiet s t u v) (ht : zeroRows t≠0) :
    C ((2:ℚ)^degree s) * privatePole (degree u) * privateSignal s =
      C ((2:ℚ)^degree u) * privatePole (degree s) * privateSignal u := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (by norm_num : (1:ℚ)<2)).mono
  intro z hz
  obtain ⟨g,hg,he⟩ := incidence_parameter hz.1 hz.2
  have k := e.excess_eq ht (by norm_num) hg he
  change eval z _ = eval z _
  rw [eval_mul,eval_mul,eval_mul,eval_mul,eval_C,eval_C,signal_value,signal_value]
  apply mul_left_cancel₀ (neg_ne_zero.mpr (show g*(z-1)/2 ≠ 0 from
    div_ne_zero (mul_ne_zero hg.ne' (sub_ne_zero.mpr hz.1.ne')) two_ne_zero))
  linear_combination eval z (privatePole (degree u))*eval z (privatePole (degree s))*k -
    eval z (privatePole (degree u))*excessTypes 2 z s * ratio_denominator hg he (degree s) +
    eval z (privatePole (degree s))*excessTypes 2 z u * ratio_denominator hg he (degree u)

lemma pole_site {d : ℕ} (hd : 0<d) :
    ∃ z : ℚ, 0<z ∧ z ≠ 2 ∧ eval z (privatePole d)=0 := by
  have h : 1 < (2:ℚ)^d := one_lt_pow₀ (by norm_num) hd.ne'
  have q := sub_pos.mpr h
  refine ⟨2+1/(2^d-1),by positivity,?_,?_⟩
  · exact (lt_add_of_pos_right _ (by positivity)).ne'
  rw [pole_value]
  field_simp
  ring

theorem Quiet.first_degree (e : Quiet s t u v) (ht : zeroRows t≠0) : degree s=degree u := by
  obtain ⟨z,hz,hz2,hp⟩ := pole_site (d:=degree s) (centre_positive e.trees.left)
  have k := congrArg (eval z) (e.pole_identity ht)
  rw [eval_mul,eval_mul,eval_mul,eval_mul,hp,mul_zero,zero_mul,eval_C] at k
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right
    (signal_pos hz e.active).ne')).resolve_left (by positivity)
  rw [pole_value] at hp he
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective
    (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hz2)) (add_left_cancel (hp.trans he.symm)))

end D7.Zero
end

-- Original module D7.ZeroPrivateTypes
/-!
# Positive roots and the two typed sides

The excess records the difference between the actual positive child
types and the same roots treated as terminals. The latter have first
coordinate zero and are removed after the two-variable comparison.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def rootAsTips (s : Trunk.Side) := (positive s).map (fun j => tipType j.1)

lemma excess_pair (s : Trunk.Side) (y z : ℚ) :
    excessTypes y z s = typeValue y z (litKinds s) - typeValue y z (rootAsTips s) := by
  rw [excessTypes,typeValue,typeValue,litKinds,rootAsTips,Multiset.map_map,Multiset.map_map,
    ←Multiset.sum_map_sub]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i _
  simp [childType,tipType]
  ring

lemma remove_tip_roots (s t : Trunk.Side) :
    ((litKinds s + rootAsTips t).filter fun p => p.1≠0) = litKinds s := by
  rw [Multiset.filter_add]
  have h : ((rootAsTips t).filter fun p => p.1≠0) = 0 := by
    simp [rootAsTips,Multiset.filter_map,tipType]
  rw [h,add_zero]
  apply Multiset.filter_eq_self.mpr
  intro p hp
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp
  exact (State.positive_size hj).ne'

variable {s t u v : Trunk.Side}

theorem Quiet.near_lit (e : Quiet s t u v) (ht : zeroRows t≠0) : litKinds s=litKinds u := by
  have he : litKinds s + rootAsTips u=litKinds u + rootAsTips s := by
    apply kind_grid_inj
    intro y z hz hy
    obtain ⟨g,hg,h⟩ := incidence_parameter hz hy
    have q := e.excess_eq ht (zero_lt_one.trans (hz.trans hy)) hg h
    rw [←e.first_degree ht] at q
    have k := mul_left_cancel₀ (sub_ne_zero.mpr (rate_ne_one (hz.trans hy) hg _)) q
    rw [excess_pair,excess_pair] at k
    simp only [typeValue,Multiset.map_add,Multiset.sum_add] at k ⊢
    linear_combination k
  rw [←remove_tip_roots s u,he,remove_tip_roots]

lemma Quiet.near_kinds (e : Quiet s t u v) (ht : zeroRows t≠0) : childKinds s = childKinds u := by
  simpa only [child_kinds_split,Trunk.widths,e.empty,e.empty',Multiset.map_zero,zero_add,litKinds]
    using e.near_lit ht

lemma Quiet.far_kinds (e : Quiet s t u v) (ht : zeroRows t≠0) : childKinds t = childKinds v := by
  have he := e.trees.interior
  have hc : centreType s=centreType u := Prod.ext (e.first_degree ht) (e.bare.trans e.bare'.symm)
  rw [inner,inner,centres,centres,hc,e.head ht,allChildren,allChildren,Multiset.map_add,
    Multiset.map_add,←childKinds,←childKinds,←childKinds,←childKinds,e.near_kinds ht] at he
  exact add_left_cancel (add_left_cancel he)

lemma Quiet.root_labels (e : Quiet s t u v) (ht : zeroRows t≠0) :
    (positive s).map Prod.fst = (positive u).map Prod.fst := by
  have h := congrArg (Multiset.map Prod.snd) (e.near_lit ht)
  simpa only [litKinds,Multiset.map_map,Function.comp_def,childType] using h

lemma Quiet.row_iff (e : Quiet s t u v) (ht : zeroRows t≠0) :
    zeroRows t=zeroRows v ↔ direct s=direct u := by
  have h := (e.read ht).2
  rw [jointRows,jointRows,private_split e.left,private_split e.symm.left,e.root_labels ht] at h
  constructor
  · intro eq
    rw [eq,←Multiset.singleton_add,←Multiset.singleton_add] at h
    exact add_right_cancel (Multiset.singleton_inj.mp (add_right_cancel h))
  intro eq
  rw [eq] at h
  exact (Multiset.cons_inj_right _).mp h

lemma Quiet.prepared_of_rows (e : Quiet s t u v) (ht : zeroRows t≠0) (h : zeroRows t=zeroRows v) :
    Single.Prepared s t u v :=
  ⟨e.empty.trans e.empty'.symm,h,(e.row_iff ht).mp h,
    by rw [e.head ht,e.near_kinds ht],e.far_kinds ht,fun _ => e.head ht⟩

theorem Quiet.prepared_regular (e : Quiet s t u v) (ht : zeroRows t≠0)
    (h : State.effective t≠0) : Single.Prepared s t u v := by
  have hv : State.effective v≠0 := by
    have k := e.positive_degree ht
    rw [effective_degree,effective_degree,e.counts] at k
    rwa [←add_right_cancel k]
  exact e.prepared_of_rows ht (e.regular_rows h hv)

end D7.Zero
end

-- Original module D7.ZeroPrivateEmpty
/-!
# The opposite centre has only zero children

The first variation fixes the positive root types. The augmented row
sum then removes all private and zero-child terminals from the terminal
pool, leaving the complete list below the positive children. These are
precisely the factors needed for the singleton-order correction.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

def lowerLabels (s : Trunk.Side) := ((positive s).map Prod.snd).sum

variable {s t u v : Trunk.Side}

lemma Quiet.empty_transfer (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0) :
    State.effective v=0 := by
  have k := e.positive_degree ht
  rw [effective_degree,effective_degree,e.counts] at k
  exact (add_right_cancel k).symm.trans h

lemma Quiet.private_sum (e : Quiet s t u v) (ht : zeroRows t≠0) :
    direct s + (zeroRows t).sum = direct u + (zeroRows v).sum := by
  have k := congrArg Multiset.sum (e.read ht).2
  rw [jointRows,jointRows,Multiset.sum_cons,Multiset.sum_cons,
    private_split e.left,private_split e.symm.left,e.root_labels ht, add_right_comm,add_right_comm (direct u)] at k
  exact add_right_cancel k

lemma terminal_private (h : zeroRows s=0) : terminals s=direct s + lowerLabels s := by
  rw [terminals,tip_split,h,Multiset.sum_zero,zero_add]
  rfl

lemma terminal_empty (h : effective t=0) : terminals t=(zeroRows t).sum := by
  obtain ⟨l,r⟩ := effective_zero h
  simp [terminals,tip_split,l,r]

lemma Quiet.lower_labels (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0) :
    lowerLabels s=lowerLabels u := by
  have k := e.trees.tips
  rw [terminal_private e.empty,terminal_private e.empty',terminal_empty h,
    terminal_empty (e.empty_transfer ht h),add_right_comm,add_right_comm (direct u),
    e.private_sum ht] at k
  exact add_left_cancel k

variable (x z a : ℚ)

def selectedRoots (s : Trunk.Side) :=
  ((litKinds s).map fun p => x*z^p.2).prod * terminalProd x z (lowerLabels s)

def thirdRoots (s : Trunk.Side) :=
  ((litKinds s).map fun p => (0:ℚ)^(p.1-1)+x*z^p.2).prod * terminalProd x z (lowerLabels s)

lemma isolated_selected (hs : zeroRows s=0) :
    revOne x z a 0 s = selectedRoots x z s * terminalProd x z (direct s) := by
  rw [rev_one_zero,selectedRoots,litKinds,Multiset.map_map,lowerLabels,←packet_terminals,
    terminalMass,packet,Multiset.map_cons,Multiset.prod_cons,Multiset.map_map,hs]
  simp only [darkFactors,Multiset.map_zero,Multiset.prod_zero,mul_one,Function.comp_def,childType]
  ring

lemma isolated_third (hs : zeroRows s=0) : reversedThird x z 0 s = thirdRoots x z s := by
  rw [third_shape,hs,Multiset.card_zero,pow_zero,mul_one,thirdRoots,litKinds,Multiset.map_map,
    lowerLabels,←packet_terminals]
  unfold topLit
  rw [Multiset.prod_map_mul]
  rfl

lemma empty_selected (h : effective t=0) :
    revOne x z a 0 t = darkFactors x z a (zeroRows t) := by
  obtain ⟨l,r⟩ := effective_zero h
  simp [rev_one_zero,terminalMass,packet,l,r,terminalProd]

def unresolved (s t : Trunk.Side) :=
  terminalProd x z (direct s) *
    (a^(zeroRows t).card + x*z^leaves t*darkFactors x z a (zeroRows t))

lemma private_reading (hs : Seat.Isolated s) (hp : positive s≠0) (h : effective t=0) :
    mixedReversal x z a 0 s t = x*selectedRoots x z s*unresolved x z a s t +
      a*(0:ℚ)^((positive s).card-1)*thirdRoots x z s*a^(zeroRows t).card := by
  have hc := Multiset.card_pos.mpr hp
  have he : effective s ≠ 0 := by unfold effective;omega
  rw [mixedReversal,zero_pow hc.ne',mul_zero,zero_mul,zero_mul,add_zero,h,add_zero,
    flip_limit _ _ _ hs.1,ite_eq_right he,zero_add,lit_limit,singleCorrection,ite_eq_left h,
    isolated_selected _ _ _ hs.2,isolated_third _ _ hs.2,empty_selected _ _ _ h,
    rev_zero_zero _ _ _ h,unresolved]
  ring

end D7.Zero
end

-- Original module D7.ZeroPrivateCancel
/-!
# Marking the isolated centre among equal-sized rows

The extra leading contribution depends only on the pooled labels
already determined. Combine the remaining equality with the product
on all augmented rows. The difference of the two candidate private
terminal products is multiplied by a strictly positive scalar.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} {x z a : ℚ}

lemma dark_positive (hx : 0<x) (hz : 0<z) (ha : 0<a) (M : Multiset Row) :
    0 < darkFactors x z a M := by
  apply rational_prod_pos
  intro c _
  exact add_pos (mul_pos hx (terminal_positive x z hx hz c)) ha

lemma root_positive (hx : 0<x) (hz : 0<z) (s : Trunk.Side) :
    0 < selectedRoots x z s :=
  mul_pos (rational_prod_pos _ _ (by intros;positivity)) (terminal_positive x z hx hz _)

lemma Quiet.unresolved_eq (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0)
    (hx : 0<x) (hz : 0<z) (ha : (z-1)*a=1+x) :
    unresolved x z a s t = unresolved x z a u v := by
  have k := e.high _ _ _ ha
  have k1 : selectedRoots x z s=selectedRoots x z u := by
    rw [selectedRoots,selectedRoots,e.near_lit ht,e.lower_labels ht h]
  have k2 : thirdRoots x z s=thirdRoots x z u := by
    rw [thirdRoots,thirdRoots,e.near_lit ht,e.lower_labels ht h]
  have k3 : (positive s).card=(positive u).card := by
    simpa only [litKinds,Multiset.card_map] using congrArg Multiset.card (e.near_lit ht)
  rw [private_reading _ _ _ e.left e.active h,
    private_reading _ _ _ e.symm.left e.symm.active (e.empty_transfer ht h),
    k1,k2,k3,e.counts] at k
  exact mul_left_cancel₀ (mul_pos hx (root_positive hx hz u)).ne' (add_right_cancel k)

lemma expanded_joint (x z a : ℚ) (hs : Seat.Isolated s) (t : Trunk.Side) :
    darkFactors x z a (jointRows s t) =
      (x*terminalProd x z (direct s)*terminalProd x z ((positive s).map Prod.fst) + a) *
      darkFactors x z a (zeroRows t) := by
  rw [jointRows,darkFactors,Multiset.map_cons,Multiset.prod_cons,←darkFactors,darkMass,
    private_split hs,terminal_join,mul_assoc]

lemma positive_mark {P Q D E H A L b : ℚ} (hp : 0<P) (hd : 0<E) (hh : 0<H)
    (ha : 0<A) (hl : 0<L) (hb : 0<b)
    (f : P*(A+b*D) = Q*(A+b*E)) (g : (H*P+L)*D=(H*Q+L)*E) : P=Q := by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (show A*(H*P+L)+b*L*E ≠ 0 from ?_)
  · linear_combination (H*P+L)*f-b*P*g
  positivity

theorem Quiet.direct_samples (e : Quiet s t u v) (ht : zeroRows t≠0) (h : State.effective t=0)
    (hx : 0<x) (hz : 0<z) (ha : 0<a) (he : (z-1)*a=1+x) :
    terminalProd x z (direct s) = terminalProd x z (direct u) := by
  have f := e.unresolved_eq ht h hx hz he
  rw [unresolved,unresolved,e.counts,(e.read ht).1] at f
  have g := congrArg (darkFactors x z a) (e.read ht).2
  rw [expanded_joint _ _ _ e.left,expanded_joint _ _ _ e.symm.left,e.root_labels ht,
    mul_right_comm x,mul_right_comm x (terminalProd x z (direct u))] at g
  exact positive_mark (terminal_positive _ _ hx hz _) (dark_positive hx hz ha _)
    (mul_pos hx (terminal_positive _ _ hx hz _)) (pow_pos ha _) ha
    (mul_pos hx (pow_pos hz _)) f g

end D7.Zero
end

-- Original module D7.ZeroPrivatePrepared
/-!
# Preparation of all one-zero-centre comparisons without a zero edge

The sole structural assumption on the first tree is that its zero
centre has no zero child. The second tree's shape and the distinction
between a unique zero and several independent zeros follow from the
observations.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

theorem Quiet.direct_empty_opposite (e : Quiet s t u v) (ht : zeroRows t≠0)
    (h : State.effective t=0) : direct s=direct u := by
  apply RowRec.curve_injective
  apply polynomial_on_grid
  intro z hz
  have he : terminalSeries 1 z (direct s) = terminalSeries 1 z (direct u) := by
    apply polynomial_on_grid
    intro x hx
    have hp := zero_lt_one.trans hx
    have hq := sub_pos.mpr hz
    have ha : 0<(1+x)/(z-1) := by positivity
    rw [terminal_sample,terminal_sample]
    exact e.direct_samples ht h hp (zero_lt_one.trans hz) ha (mul_div_cancel₀ _ hq.ne')
  have k := congrArg (fun f : R => f.coeff 1) he
  rw [series_linear,series_linear] at k
  exact (value_sample _ _).trans (k.trans (value_sample _ _).symm)

theorem Quiet.prepared (e : Quiet s t u v) : Single.Prepared s t u v := by
  by_cases ht : zeroRows t=0
  · exact e.unique_zero ht
  by_cases h : State.effective t=0
  · exact e.prepared_of_rows ht ((e.row_iff ht).mpr (e.direct_empty_opposite ht h))
  exact e.prepared_regular ht h

theorem single_independent (e : Single.One s t u v) (hs : zeroRows s=0) :
    Single.Prepared s t u v := (quiet_from e hs).prepared

end D7.Zero
end

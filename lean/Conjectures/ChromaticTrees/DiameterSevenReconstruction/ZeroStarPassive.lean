import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecStarResidue
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroPrivatePrepared

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroStarSplit
/-!
# Splitting a known union at a single bare centre

The ordinary product keeps all coefficients. Its first changing
coefficient and the first changing coefficient of the truncated product
differ by precisely the constant term of the star polynomial. Since
the opposite product is monic, its variation has zero top coefficient,
so both first variations vanish.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.RowRec

variable {A B U V : RowRec.Side} {b k : ℕ} {z : ℕ → ℚ}

lemma union_linear {P Q a d : Poly} (hp : eval 0 P ≠ 0) {n : ℕ}
    (hq : Q.coeff n=1) (hd : d.coeff n=0)
    (all : Q*a+P*d=0) (top : Q*a.divX+P.divX*d=0) : a=0 ∧ d=0 := by
  have k : Q*C (eval 0 a)+C (eval 0 P)*d=0 := by
    linear_combination all - X*top + Q*undiv a + d*undiv P
  have r := congrArg (fun p : Poly => p.coeff n) k
  simp only [coeff_add,coeff_mul_C,coeff_C_mul,hq,hd,one_mul,mul_zero,add_zero,coeff_zero] at r
  rw [r,map_zero,mul_zero,zero_add] at k
  have e := (mul_eq_zero.mp k).resolve_left (C_eq_zero.not.mpr hp)
  rw [e,mul_zero,add_zero] at all
  exact ⟨(mul_eq_zero.mp all).resolve_left (fun h => by rw [h,coeff_zero] at hq;exact zero_ne_one hq),e⟩

lemma union_first (joint : A+B=U+V) (a : profile A=profile U) (d : profile B=profile V)
    (pos : ∀ p ∈ profile A, 0<p)
    (same : G labels A*F b labels B=G labels U*F b labels V)
    (left : Before k (input z A-input z U)) (right : Before k (input z B-input z V)) :
    jet k (input z A-input z U)=0 ∧ jet k (input z B-input z V)=0 := by
  by_cases eq : k=0
  · subst k
    simp only [jet_sub,jet_base,a,d,sub_self,and_self]
  have e : input z B*(input z A-input z U)+input z U*(input z B-input z V)=0 := by
    have r := congrArg (input z) joint
    rw [input_add,input_add] at r
    linear_combination r
  have r := congrArg (jet k) e
  rw [jet_add,jet_start left,jet_start right,jet_base,jet_base,jet_zero] at r
  let op := transform (displacement z) b
  have h : trim z (input z A)*op (input z B)=trim z (input z U)*op (input z V) := by
    have t := congrArg (Polynomial.map (atLabels (direction z))) same
    simp only [Polynomial.map_mul,labels_G,labels_F] at t
    have u := congrArg (fun p : RowRec.Bi => p.comp (X-1)) t
    rw [mul_comp,mul_comp,←trim_G,←trim_G,F,F,translate_transform,translate_transform] at u
    exact u
  have he : op (input z B)*trim z (input z A-input z U)+
      trim z (input z U)*op (input z B-input z V)=0 := by
    rw [trim_sub,map_sub]
    linear_combination h
  have low : Before k (op (input z B-input z V)) := by
    intro i hi
    exact (first_transform z b i _ (fun j hj => right j (hj.trans hi))).trans (right i hi)
  have t := congrArg (jet k) he
  unfold op at low t
  rw [jet_add,jet_start (trim_before z left),jet_start low,trim_base,trim_first z left,
    first_transform z b k _ right,first_transform z b 0 _ (fun _ e => by omega),
    jet_base,jet_zero] at t
  refine union_linear (a ▸ base_at_zero pos) (n:=B.card) ?_ ?_ r t
  · rw [←profile_card B,←base_degree]
    exact (base_monic _).coeff_natDegree
  · have cards := congrArg Multiset.card d
    rw [profile_card,profile_card] at cards
    rw [jet_sub,coeff_sub,input_bound _ _ _ _ (by omega),input_bound _ _ _ _ (by omega),sub_zero]

theorem split_union (joint : A+B=U+V) (a : profile A=profile U) (d : profile B=profile V)
    (pos : ∀ p ∈ profile A, 0<p)
    (same : G labels A*F b labels B=G labels U*F b labels V) : A=U ∧ B=V := by
  suffices h : A=U from ⟨h,add_left_cancel (h ▸ joint : U+B=U+V)⟩
  by_contra ne
  obtain ⟨z,hz,_⟩ := curve_detects ne ne
  have low (k : ℕ) : jet k (input z A-input z U)=0 ∧ jet k (input z B-input z V)=0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih => exact union_first joint a d pos same (fun i hi => (ih i hi).1) (fun i hi => (ih i hi).2)
  apply hz
  ext n k
  have e := congrArg (fun p : Poly => p.coeff n) (low k).1
  rw [jet_coeff,coeff_sub,coeff_sub,coeff_zero] at e
  exact sub_eq_zero.mp e

end D7.Zero
end

-- Original module D7.ZeroStarData
/-!
# Observations available before separating the star and the isolates
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

structure Spoked (s t u v : Trunk.Side) : Prop extends RowRec.StarData s t u v where
  many : 2 ≤ (zeroRows s).card
  close : ∀ p, bucket s p = bucket u p
  away : ∀ p, bucket t p = bucket v p
  tips : direct s=direct u
  inner : centreType t ::ₘ childKinds s = centreType v ::ₘ childKinds u
  outer : childKinds t=childKinds v

variable {s t u v : Trunk.Side}

lemma Spoked.reverse (e : Spoked s t u v) : Spoked u v s t :=
  ⟨e.toStarData.reversed,e.many.trans_eq e.count,fun p => (e.close p).symm,
    fun p => (e.away p).symm,e.tips.symm,e.inner.symm,e.outer.symm⟩

lemma Spoked.split (e : Spoked s t u v)
    (h : zeroRows s+zeroRows t=zeroRows u+zeroRows v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  by_cases ht : zeroRows t=0
  · have hv := Multiset.card_eq_zero.mp (e.other_count.symm.trans (by rw [ht,Multiset.card_zero]))
    rw [ht,hv,add_zero,add_zero] at h
    exact ⟨h,ht.trans hv.symm⟩
  have k := RowRec.star_factors e.toOne
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)] at k
  exact split_union h e.spokes e.isolates (widths_positive s) k

lemma bucket_totals (A : Multiset Row) (S : Finset ℕ) (h : ∀ c ∈ A, c.card ∈ S) :
    A.sum=∑ p ∈ S, (RowRec.group A p).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [RowRec.group]
  | cons c A ih =>
    rw [Multiset.sum_cons,ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))]
    have k (p : ℕ) : (RowRec.group (c ::ₘ A) p).sum =
        (if p=c.card then c else 0) + (RowRec.group A p).sum := by
      by_cases hp : p=c.card <;> simp [RowRec.group,hp]
    simp only [k,Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (h c (Multiset.mem_cons_self ..))]

lemma bucket_total_eq (h : widths s=widths u) (e : ∀ p, bucket s p=bucket u p) :
    (zeroRows s).sum=(zeroRows u).sum := by
  have k (s : Trunk.Side) : (zeroRows s).sum=∑ p ∈ (widths s).toFinset, bucket s p :=
    bucket_totals _ _ (fun c hc => Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨c,hc,rfl⟩))
  rw [k,k u,h]
  exact Finset.sum_congr rfl (fun p _ => e p)

lemma Spoked.packets (e : Spoked s t u v) :
    packetLabels s+packetLabels t=packetLabels u+packetLabels v := by
  have he := e.trees.tips
  simp only [packet_parts,bucket_total_eq e.spokes e.close,bucket_total_eq e.isolates e.away] at he
  rw [add_add_add_comm,add_add_add_comm (zeroRows u).sum (packetLabels u)] at he
  exact add_left_cancel he

lemma Spoked.near (e : Spoked s t u v) : centreType t ::ₘ litKinds s=centreType v ::ₘ litKinds u := by
  have h := e.inner
  rw [child_kinds_split,child_kinds_split,e.spokes,←Multiset.add_cons,←Multiset.add_cons] at h
  exact add_left_cancel h

lemma Spoked.far (e : Spoked s t u v) : litKinds t=litKinds v := by
  have h := e.outer
  rw [child_kinds_split,child_kinds_split,e.isolates] at h
  exact add_left_cancel h

lemma Spoked.left_count (e : Spoked s t u v) : (positive s).card=(positive u).card := by
  simpa only [Multiset.card_cons,litKinds,Multiset.card_map,Nat.succ.injEq]
    using congrArg Multiset.card e.near

lemma Spoked.right_count (e : Spoked s t u v) : (positive t).card=(positive v).card := by
  simpa only [litKinds,Multiset.card_map] using congrArg Multiset.card e.far

lemma Spoked.left_empty (e : Spoked s t u v) (h : positive s=0) : positive u=0 :=
  Multiset.card_eq_zero.mp (e.left_count.symm.trans (by rw [h,Multiset.card_zero]))

lemma Spoked.right_empty (e : Spoked s t u v) (ht : effective t=0) : effective v=0 := by
  have h : zeroRows t≠0 := fun k =>
    empty_width_lit e.trees.right (by simp [Trunk.widths,k]) (effective_zero ht).1
  have w := e.head_degree h
  rw [effective_degree,effective_degree,e.other_count] at w
  exact (add_right_cancel w).symm.trans ht

lemma Spoked.active (e : Spoked s t u v) (ht : effective t≠0) : effective v≠0 :=
  fun h => ht (e.reverse.right_empty h)

lemma Spoked.head (e : Spoked s t u v) (ht : effective t=0) : centreType t=centreType v :=
  e.mark (fun k => empty_width_lit e.trees.right (by simp [Trunk.widths,k]) (effective_zero ht).1)

lemma Spoked.scales (e : Spoked s t u v) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have k := congrArg Multiset.card e.trees.tips
  rw [Multiset.card_add,Multiset.card_add] at k
  rw [scaleCode,scaleCode,scaleCode,scaleCode,e.count,e.other_count,
    mul_mul_mul_comm,mul_mul_mul_comm (d^(zeroRows u).card) (b^_),←pow_add b,←pow_add b, add_add_add_comm,add_add_add_comm (terminals u).card,k]

lemma Spoked.total_root (e : Spoked s t u v) (z : ℚ) :
    totalRootCode z s t=totalRootCode z u v := by
  have k : allLit s t=allLit u v := by rw [allLit,allLit,←Multiset.cons_add,←Multiset.cons_add,e.near,e.far]
  have h := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) k
  simpa only [allLit,litKinds,Multiset.map_cons,Multiset.prod_cons,Multiset.map_add,
    Multiset.prod_add,Multiset.map_map,Function.comp_def,childType,totalRootCode,rootCode,
    centreType] using h

end D7.Zero
end

-- Original module D7.ZeroStarRoot
/-!
# A real zero detecting a star leaf

Write T = -t and Z = 1+D. At t = Z each terminal factor
1-Z^i/t lies in [0,1), while for fixed t = 1/3 their product
tends to one as Z tends to zero. Each nonempty row therefore
has a zero with 0 < Z < t < 1/2.
-/

noncomputable section
open Topology Filter Set
namespace D7.Zero
open D7.Trunk D7.State

def shadeTerms (z t : ℝ) (c : Row) := (c.map fun i => 1-z^i/t).prod

def shade (z t : ℝ) (c : Row) := (1-t)-(1-z)*shadeTerms z t c

lemma shade_start (c : Row) (hc : ∀ i ∈ c, 0 < i) : shadeTerms 0 (1/3) c=1 := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms]
  | cons i c ih =>
    rw [shadeTerms,Multiset.map_cons,Multiset.prod_cons,←shadeTerms,
      zero_pow (hc i (Multiset.mem_cons_self ..)).ne',zero_div,sub_zero,one_mul]
    exact ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))

lemma shade_bounds {z t : ℝ} (hz : 0<z) (ht : z≤t) (hs : t<1/2)
    {c : Row} (hc : ∀ i ∈ c, 0 < i) :
    0≤shadeTerms z t c ∧ shadeTerms z t c≤1 ∧ (0<c.card → shadeTerms z t c<1) := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms]
  | cons i c ih =>
    obtain ⟨l,r,_⟩ := ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))
    have pos := hz.trans_le ht
    have h : z^i≤t := (pow_le_of_le_one hz.le (by linarith)
      (hc i (Multiset.mem_cons_self ..)).ne').trans ht
    have n := sub_nonneg.mpr ((div_le_one pos).mpr h)
    have m : 1-z^i/t<1 := sub_lt_self _ (by positivity)
    rw [shadeTerms,Multiset.map_cons,Multiset.prod_cons,←shadeTerms]
    have e := (mul_le_of_le_one_right n r).trans_lt m
    exact ⟨mul_nonneg n l,e.le,fun _ => e⟩

lemma shade_abs {z t : ℝ} (hz : 0<z) (ht : z≤t) (hs : t<1/2)
    {c : Row} (hc : validRow c) : |shade z t c|≤1-t := by
  obtain ⟨l,r,_⟩ := shade_bounds hz ht hs hc.2
  unfold shade
  rw [abs_le]
  have k : 0≤1-z := by linarith
  constructor
  · linarith [mul_le_of_le_one_right k r]
  linarith [mul_nonneg k l]

lemma shade_first (c : Row) : Continuous fun z => shadeTerms z (1/3) c := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms,continuous_const]
  | cons i c ih =>
    simp only [shadeTerms,Multiset.map_cons,Multiset.prod_cons]
    exact (continuous_const.sub ((continuous_id.pow i).div_const _)).mul ih

lemma shade_second (c : Row) {z : ℝ} (hz : 0<z) :
    ContinuousOn (fun t => shadeTerms z t c) (Icc z (1/3)) := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms,continuousOn_const]
  | cons i c ih =>
    simp only [shadeTerms,Multiset.map_cons,Multiset.prod_cons]
    apply ContinuousOn.mul _ ih
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun t ht => (hz.trans_le ht.1).ne'))

theorem shade_root {c : Row} (hc : validRow c) :
    ∃ z t : ℝ, 0<z ∧ z<t ∧ t<1/2 ∧ shade z t c=0 := by
  have k : Continuous (fun z => shade z (1/3) c) :=
    continuous_const.sub ((continuous_const.sub continuous_id).mul (shade_first c))
  have e : shade 0 (1/3) c<0 := by
    rw [shade,shade_start c hc.2]
    norm_num
  have ev : ∀ᶠ z in 𝓝[>] (0:ℝ), shade z (1/3) c<0 :=
    (k.continuousAt.eventually_lt continuousAt_const e).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,he,hz,hz'⟩ := (ev.and (show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 (1/3) from
    Ioo_mem_nhdsGT (by norm_num))).exists
  have hp : 0<shade z z c := by
    have h := (shade_bounds hz le_rfl (by linarith) hc.2).2.2 hc.1
    exact sub_pos.mpr (mul_lt_of_lt_one_right (by linarith) h)
  have co : ContinuousOn (fun t => shade z t c) (Icc z (1/3)) :=
    (continuousOn_const.sub continuousOn_id).sub (continuousOn_const.mul (shade_second c hz))
  obtain ⟨t,⟨l,r⟩,ht⟩ := intermediate_value_Icc' hz'.le co (show 0 ∈ Icc _ _ from ⟨he.le,hp.le⟩)
  exact ⟨z,t,hz,l.lt_of_ne (fun e => hp.ne' (e ▸ ht)),by linarith,ht⟩

end D7.Zero
end

-- Original module D7.ZeroStarExclude
/-!
# Excluding a common crest at a positive centre of effective degree zero

At a real zero of the proposed crest, the absolute value of the
selected term is at most Z^b (1-t)^r, strictly smaller than the
unselected term t (1-t)^r. Only positivity of the centre label is used.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def markedPack (b : ℕ) (L : Multiset Row) : Bi :=
  (1+C X)^b * crests L + X^(rowTotal L+1)*(X+1)^L.card

def atShade (z t : ℝ) : Bi →+* ℝ :=
  eval₂RingHom (eval₂RingHom (Rat.castHom ℝ) (z-1)) (-t)

lemma shade_X (z t : ℝ) : atShade z t X = -t := eval₂_X _ _

lemma shade_Z (z t : ℝ) : atShade z t (C X) = z-1 := (eval₂_C _ _).trans (eval₂_X _ _)

variable {z t : ℝ}

lemma shade_labels (ht : 0<t) (z : ℝ) (c : Row) :
    atShade z t (RowRec.product (powers c))=(-t)^c.card*shadeTerms z t c := by
  induction c using Multiset.induction_on with
  | empty => simp [RowRec.product,powers,shadeTerms]
  | cons i c ih =>
    rw [powers,Multiset.map_cons,←powers,RowRec.product_cons,D7.HomRules.map_mul,ih,
      D7.HomRules.map_add,shade_X,D7.HomRules.map_pow,D7.HomRules.map_add,D7.HomRules.map_one,D7.HomRules.map_pow,
      D7.HomRules.map_add,D7.HomRules.map_one,shade_Z,Multiset.card_cons,pow_succ,
      shadeTerms,shadeTerms,Multiset.map_cons,Multiset.prod_cons]
    field_simp
    ring

lemma shade_crest (ht : 0<t) (z : ℝ) (c : Row) :
    atShade z t (crest c)=(-t)^c.card*shade z t c := by
  rw [crest,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_pow,shade_X,D7.HomRules.map_add,shade_X,
    D7.HomRules.map_one,D7.HomRules.map_mul,shade_Z,shade_labels ht,shade]
  ring

lemma shade_crests (ht : 0<t) (z : ℝ) (L : Multiset Row) :
    atShade z t (crests L)=(-t)^(rowTotal L)*(L.map (shade z t)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp [crests,rowTotal]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests,D7.HomRules.map_mul,shade_crest ht,
      ih,rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,Multiset.map_cons,
      Multiset.prod_cons]
    ring

lemma shade_rows (hz : 0<z) (ht : z<t) (hs : t<1/2) {L : Multiset Row}
    (h : ∀ c ∈ L, validRow c) :
    |(L.map (shade z t)).prod| ≤ (1-t)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons c L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,abs_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (shade_abs hz ht.le hs (h c (Multiset.mem_cons_self ..)))
      (ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))) (abs_nonneg _) (by linarith)

lemma marked_shade (hz : 0<z) (ht : z<t) (hs : t<1/2) {L : Multiset Row}
    (h : ∀ c ∈ L, validRow c) {b : ℕ} (hb : b≠0) :
    atShade z t (markedPack b L)≠0 := by
  have hp := hz.trans ht
  have lt := (pow_le_of_le_one hz.le (by linarith) hb).trans_lt ht
  have he : z^b*(L.map (shade z t)).prod < t*(1-t)^L.card := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (shade_rows hz ht hs h)) (pow_nonneg hz.le b))
    exact mul_lt_mul_of_pos_right lt (pow_pos (by linarith) _)
  rw [markedPack,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_pow,D7.HomRules.map_add,
    D7.HomRules.map_one,shade_Z,shade_crests hp,D7.HomRules.map_mul,D7.HomRules.map_pow,shade_X,
    D7.HomRules.map_pow,D7.HomRules.map_add,shade_X,D7.HomRules.map_one,add_sub_cancel,neg_add_eq_sub,pow_succ]
  convert mul_ne_zero (pow_ne_zero (rowTotal L) (neg_ne_zero.mpr hp.ne'))
    (sub_ne_zero.mpr he.ne) using 1
  ring

theorem crest_not_marked {c : Row} (hc : validRow c) {L : Multiset Row}
    (h : ∀ d ∈ L, validRow d) {b : ℕ} (hb : b≠0) :
    ¬ crest c ∣ markedPack b L := by
  obtain ⟨z,t,hz,ht,hs,he⟩ := shade_root hc
  rintro ⟨q,hq⟩
  apply marked_shade hz ht hs h hb
  rw [hq,D7.HomRules.map_mul,shade_crest (hz.trans ht),he,mul_zero,zero_mul]

end D7.Zero
end

-- Original module D7.ZeroStarHigh
/-!
# Removing the third-state boundary contribution

For m positive star children and k positive neighbours of the other
centre the exceptional term has order m+k-1 in the reversed variable.
At order zero it is already given by the pooled terminal data.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (x z a : ℚ)

lemma Spoked.gap (e : Spoked s t u v) (h : 0<(positive s).card+effective t) :
    0<(positive u).card+effective v := by
  rw [←e.left_count]
  by_cases k : effective t=0
  · omega
  have hv := e.active k
  omega

lemma Spoked.high (e : Spoked s t u v) (h : 0<(positive s).card+effective t)
    (ha : (z-1)*a=1+x) :
    mixedReversal x z a 0 s t=mixedReversal x z a 0 u v := by
  have k : mixedReversal (C x) (C z) (C a*(1-C z*X)) X s t =
      mixedReversal (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0<r at hr
    change eval r _=eval r _
    rw [mixed_evaluation,mixed_evaluation]
    let g := a*(r⁻¹-z)
    have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
      unfold g
      linear_combination (z-r⁻¹)*ha
    have hg : r*g = a*(1-z*r) := by
      unfold g
      rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr.ne']
      ring
    apply mul_left_cancel₀ hr.ne'
    rw [←hg,mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare e.lit h,
      mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare' e.lit' (e.gap h),
      exponent_total e.trees,e.trees.core _ _ _ _ _ he]
  simpa only [mixed_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

lemma star_rev_zero (t : Trunk.Side) :
    revZero x z a 0 t=((litKinds t).map fun p => x*z^p.2).prod *
      terminalProd x z (packetLabels t) * a^(zeroRows t).card := by
  have k : flippedDark x z a 0 0 = fun _ => a := by
    funext c
    simp [flippedDark,terminalProd,Multiset.map_const']
  rw [revZero,flipped_base_zero,k,Multiset.map_const',Multiset.prod_replicate,
    litKinds,Multiset.map_map,terminalMass,packet_terminals]
  rfl

lemma star_rev_third (s : Trunk.Side) :
    reversedThird x z 0 s = thirdRoots x z s * (-1)^(zeroRows s).card := by
  rw [third_shape,thirdRoots,litKinds,Multiset.map_map,lowerLabels,←packet_terminals]
  unfold topLit
  rw [Multiset.prod_map_mul]
  rfl

lemma Spoked.passive_tips (e : Spoked s t u v) (hs : positive s=0) :
    packetLabels t=packetLabels v := by
  have k := e.packets
  rw [labels_passive hs,labels_passive (e.left_empty hs),e.tips] at k
  exact add_left_cancel k

lemma Spoked.passive_lower (e : Spoked s t u v) (ht : effective t=0) :
    lowerLabels s=lowerLabels u := by
  have k := e.packets
  obtain ⟨p,d⟩ := effective_zero ht
  obtain ⟨p',d'⟩ := effective_zero (e.right_empty ht)
  rw [labels_passive p,labels_passive p',d,d',add_zero,add_zero] at k
  have r (w : Trunk.Side) : packetLabels w=direct w+lowerLabels w := by
    simp [packetLabels,packet,lowerLabels]
  rw [r,r u,e.tips] at k
  exact add_left_cancel k

lemma Spoked.passive_inner (e : Spoked s t u v) (ht : effective t=0) :
    litKinds s=litKinds u := by
  have l := e.near
  rw [e.head ht] at l
  simpa using l

lemma Spoked.third (e : Spoked s t u v) (ht : effective t=0) :
    reversedThird x z 0 s=reversedThird x z 0 u := by
  rw [star_rev_third,star_rev_third,thirdRoots,thirdRoots,e.passive_inner ht,
    e.passive_lower ht,e.count]

lemma Spoked.effective_eq (e : Spoked s t u v) (hs : positive s=0) :
    effective t=effective v := by
  have k := e.near
  simp only [litKinds,hs,e.left_empty hs,Multiset.map_zero,Multiset.cons_zero,
    Multiset.singleton_inj] at k
  have hd : degree t=degree v := congrArg Prod.fst k
  rw [effective_degree,effective_degree,e.other_count] at hd
  exact add_right_cancel hd

def starBoundary (s t : Trunk.Side) :=
  (0:ℚ)^((positive s).card+effective t-1)*(reversedThird x z 0 s*revZero x z a 0 t)

lemma Spoked.boundary (e : Spoked s t u v) :
    starBoundary x z a s t=starBoundary x z a u v := by
  by_cases ht : effective t=0
  · rw [starBoundary,starBoundary,e.third x z ht,rev_zero_zero _ _ _ ht,
      rev_zero_zero _ _ _ (e.right_empty ht),e.left_count,ht,e.right_empty ht,e.other_count]
  by_cases hs : positive s=0
  · rw [starBoundary,starBoundary,third_empty _ _ hs,third_empty _ _ (e.left_empty hs),
      star_rev_zero,star_rev_zero,e.count,e.other_count,e.far,e.passive_tips hs,
      e.effective_eq hs,e.left_count]
  have hc := Multiset.card_pos.mpr hs
  have hv := e.active ht
  rw [starBoundary,starBoundary,zero_pow (by omega : (positive s).card+effective t-1≠0),
    ←e.left_count,zero_pow (by omega : (positive s).card+effective v-1≠0),zero_mul,zero_mul]

end D7.Zero
end

-- Original module D7.ZeroStarActive
/-!
# The leading product with a positive child at the star centre

If both centres have positive effective degree the product determines
the union by irreducibility. The divided factor then splits it.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma active_star_limit (hs : leaves s=0) (hp : positive s≠0) (x z a : ℚ) :
    mixedReversal x z a 0 s t =
      x^(countBright s t+1)*singleTest x z a s t + a*starBoundary x z a s t := by
  have he : effective s≠0 := fun k => hp (effective_zero k).1
  have h := Multiset.card_pos.mpr hp
  rw [mixedReversal,zero_pow h.ne',mul_zero,zero_mul,zero_mul,add_zero,starBoundary,
    flip_limit _ _ _ hs,ite_eq_right he,zero_add,lit_limit,selected_factor,selected_factor,
    singleTest,countBright,pow_succ,pow_add]
  linear_combination -(x*x^(positive s).card*selectedMass x z a s)*single_scale x a t

theorem Spoked.test (e : Spoked s t u v) (hp : positive s≠0)
    (x z a : ℚ) (hx : x≠0) (ha : (z-1)*a=1+x) :
    singleTest x z a s t=singleTest x z a u v := by
  have hu : positive u≠0 := fun h => hp (e.reverse.left_empty h)
  have h := e.high x z a (Nat.add_pos_left (Multiset.card_pos.mpr hp) _) ha
  have k : countBright s t=countBright u v := by rw [countBright,countBright,e.left_count,e.right_count]
  rw [active_star_limit e.bare hp,active_star_limit e.bare' hu,k,e.boundary] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hx) (add_right_cancel h)

theorem Spoked.regular (e : Spoked s t u v) (hp : positive s≠0) (ht : effective t≠0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  have H : codeTerms s t = codeTerms u v := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    have hl : 0 < totalRootCode (1+d) s t :=
      mul_pos (by positivity) (mul_pos (hn s) (hn t))
    apply mul_left_cancel₀ (mul_pos (inv_pos.mpr h0) hl).ne'
    rw [single_code_sample hd h0 ht,e.total_root,single_code_sample hd h0 (e.active ht),e.scales,
      e.test hp _ _ _ (inv_ne_zero h0.ne') he]
  unfold codeTerms at H
  exact e.split (le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm))

end D7.Zero
end

-- Original module D7.ZeroStarMarked
/-!
# The positive centre has only zero children

The common terminal and positive-child product cancels directly.
Real-root exclusion separates the remaining ordinary crests from the
corrected opposite factor. The latter has a known additive term.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma crest_with_marked {A B U V : Multiset Row} {b : ℕ}
    (ha : ∀ c ∈ A, validRow c) (hu : ∀ c ∈ U, validRow c)
    (hv : ∀ c ∈ V, validRow c) (hb : b≠0)
    (he : crests A*markedPack b B=crests U*markedPack b V) : A≤U := by
  induction A using Multiset.induction_on generalizing U with
  | empty => exact Multiset.zero_le _
  | cons c A ih =>
    have h := ha c (Multiset.mem_cons_self ..)
    have p := (crest_irreducible h).prime
    have hd : crest c ∣ crests U*markedPack b V := by
      rw [←he,crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc]
      exact dvd_mul_right _ _
    have hm := crest_hit h hu ((p.dvd_or_dvd hd).resolve_right (crest_not_marked h hv hb))
    obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at he
    exact Multiset.cons_le_cons c (ih (fun i hi => ha i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hu i (Multiset.mem_cons_of_mem hi)) (mul_left_cancel₀ p.ne_zero he))

def markedTest (x z a : ℚ) (s t : Trunk.Side) :=
  darkFactors x z a (zeroRows s) *
    (a^(zeroRows t).card + x*z^leaves t*darkFactors x z a (zeroRows t))

lemma marked_scale {b d : ℚ} (hd : 0<d) (hb : 0<b) (t : Trunk.Side) :
    atPair d b (markedPack (leaves t) (zeroRows t)) =
      b*(d^(zeroRows t).card*b^(rowTotal (zeroRows t)+(zeroRows t).card)) *
        (((1+b⁻¹)/d)^(zeroRows t).card +
          b⁻¹*(1+d)^leaves t*darkFactors b⁻¹ (1+d) ((1+b⁻¹)/d) (zeroRows t)) := by
  have e : atPair d b (C X) = d := (eval₂_C _ _).trans (show evalRingHom d X=d from eval_X)
  have f : atPair d b X=b := eval₂_X _ _
  have k : (1+b⁻¹)/d = (b+1)/(b*d) := by field_simp
  rw [markedPack,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_pow,D7.HomRules.map_add,D7.HomRules.map_one,e,
    crests_sample hb hd,scale_clear,D7.HomRules.map_mul,D7.HomRules.map_pow,f,D7.HomRules.map_pow,
    D7.HomRules.map_add,f,D7.HomRules.map_one,k,div_pow,mul_pow,pow_add,pow_add,pow_succ]
  field_simp
  ring

lemma marked_sample {b d : ℚ} (hd : 0<d) (hb : 0<b) (s t : Trunk.Side) :
    atPair d b (crests (zeroRows s)*markedPack (leaves t) (zeroRows t)) =
      (d^(zeroRows s).card*b^(rowTotal (zeroRows s)+(zeroRows s).card)) *
        (b*(d^(zeroRows t).card*b^(rowTotal (zeroRows t)+(zeroRows t).card))) *
          markedTest b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [D7.HomRules.map_mul,marked_scale hd hb,crests_sample hb hd,scale_clear,markedTest]
  ring

lemma marked_read (ht : effective t=0) (x z a : ℚ) :
    singleTest x z a s t =
      ((((litKinds s).map fun p => z^p.2).prod * terminalProd x z (packetLabels s)) *
        markedTest x z a s t) := by
  obtain ⟨p,d⟩ := effective_zero ht
  rw [singleTest,singleCorrection,ite_eq_left ht,selectedMass,packet_terminals,selectedMass,
    packet_terminals,←packetLabels,←packetLabels,labels_passive p,d,p,markedTest,litKinds,
    Multiset.map_map]
  unfold darkFactors darkMass
  simp only [Multiset.map_zero,Multiset.prod_zero,terminalProd,mul_one,one_mul,
    Function.comp_def,childType]
  ring

theorem Spoked.marked (e : Spoked s t u v) (hp : positive s≠0) (ht : effective t=0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  have hv := e.right_empty ht
  have hc : leaves t=leaves v := congrArg Prod.snd (e.head ht)
  have r : packetLabels s=packetLabels u := by
    have k := e.packets
    obtain ⟨p,d⟩ := effective_zero ht
    obtain ⟨p',d'⟩ := effective_zero hv
    rw [labels_passive p,labels_passive p',d,d',add_zero,add_zero] at k
    exact k
  have m : rowTotal (zeroRows s)=rowTotal (zeroRows u) := congrArg Multiset.sum e.spokes
  have n : rowTotal (zeroRows t)=rowTotal (zeroRows v) := congrArg Multiset.sum e.isolates
  have eq : crests (zeroRows s)*markedPack (leaves t) (zeroRows t) =
      crests (zeroRows u)*markedPack (leaves v) (zeroRows v) := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have ha : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have k := e.test hp _ _ _ (inv_ne_zero h0.ne') ha
    rw [marked_read ht,marked_read hv,r,e.passive_inner ht] at k
    have p : 0<((litKinds u).map fun p => (1+d)^p.2).prod :=
      rational_prod_pos _ _ (by intros;positivity)
    have l := mul_left_cancel₀ (mul_pos p (terminal_positive b⁻¹ (1+d)
      (inv_pos.mpr h0) (by positivity) (packetLabels u))).ne' k
    rw [marked_sample hd h0,marked_sample hd h0,l,e.count,e.other_count,m,n]
  rw [hc] at eq
  have h (w : Trunk.Side) : ∀ c ∈ zeroRows w, validRow c := fun _ h => valid_zero h
  have a := le_antisymm (crest_with_marked (h s) (h u) (h v) e.lit' eq)
    (crest_with_marked (h u) (h s) (h t) e.lit' eq.symm)
  rw [a] at eq
  have k := mul_left_cancel₀ (crests_monic _).ne_zero eq
  rw [markedPack,markedPack,n,e.other_count] at k
  have hz : (1+C X : Bi)≠0 := by
    intro he
    have f := congrArg (atPair 1 1) he
    have l : atPair 1 1 (C X)=1 := (eval₂_C _ _).trans (show evalRingHom 1 X=1 from eval_X)
    rw [D7.HomRules.map_add,D7.HomRules.map_one,l,D7.HomRules.map_zero] at f
    norm_num at f
  have hq := mul_left_cancel₀ (pow_ne_zero _ hz) (add_right_cancel k)
  have l := congrArg (fun p => p * RowRec.product (0 : Multiset Uni)) hq
  exact ⟨a,le_antisymm (crest_compare_linear _ _ (h t) (h v) l)
    (crest_compare_linear _ _ (h v) (h t) l.symm)⟩

end D7.Zero
end

-- Original module D7.ZeroStarPassive
/-!
# A star with no positive child and an effective opposite centre

Only the star factor acquires a correction. It is the same correction
as in a double star, so the separation of ordinary crests and linear
factors applies without needing to know the identity of the other
centre when there are no isolates.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma passive_star_limit (hs : leaves s=0) (hp : positive s=0) (ht : effective t≠0)
    (x z a : ℚ) :
    mixedReversal x z a 0 s t =
      x^((positive t).card+1)*(z^leaves t*selectedMass x z a t) *
        (x*selectedMass x z a s+adjustment a s) + a*starBoundary x z a s t := by
  rw [mixedReversal,flip_limit _ _ _ hs,lit_limit,singleCorrection,ite_eq_right ht,
    zero_add,selected_factor,selected_factor,←sum_adjustment x z a s,
    starBoundary,pow_succ,hp,Multiset.card_zero,pow_zero]
  ring

lemma passive_star_sample {d b : ℚ} (hd : 0<d) (hb : 0<b) (hs : Passive s) (t : Trunk.Side) :
    totalRootCode (1+d) s t * atPair d b (coupledCode t s) =
      b*(scaleCode d b s * scaleCode d b t) *
        ((1+d)^leaves t*selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) t) *
        (b⁻¹*selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) s+adjustment ((1+b⁻¹)/d) s) := by
  have h : rootCode (1+d) s=1 := by simp [rootCode,hs.empty]
  rw [totalRootCode,h,one_mul,coupledCode,D7.HomRules.map_mul,mul_assoc,←mul_assoc (rootCode _ t),
    selected_scale hb hd,passive_scale hb hd hs]
  ring

theorem Spoked.passive (e : Spoked s t u v) (hp : positive s=0) (ht : effective t≠0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  have hu := e.left_empty hp
  have hv := e.active ht
  have ps : Passive s := ⟨hp,Multiset.card_pos.mpr e.present,.inl e.many⟩
  have pu : Passive u := ⟨hu,Multiset.card_pos.mpr e.reverse.present,.inl e.reverse.many⟩
  have eq : coupledCode t s=coupledCode v u := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have ha : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    have hl : 0 < totalRootCode (1+d) s t :=
      mul_pos (by positivity) (mul_pos (hn s) (hn t))
    have k := e.high _ _ _ (by omega) ha
    rw [passive_star_limit e.bare hp ht,passive_star_limit e.bare' hu hv,
      e.boundary,e.right_count,mul_assoc ((b⁻¹)^_),mul_assoc ((b⁻¹)^_)] at k
    have z := mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero h0.ne')) (add_right_cancel k)
    apply mul_left_cancel₀ hl.ne'
    rw [passive_star_sample hd h0 ps,e.total_root,passive_star_sample hd h0 pu,e.scales,
      mul_assoc (b*_),mul_assoc (b*_),z]
  obtain ⟨a,_,l⟩ := active_extracted ps pu eq
  exact ⟨(passive_extracted l e.spokes (congrArg Multiset.card e.tips)).1,a⟩

theorem Spoked.nonempty (e : Spoked s t u v) (h : positive s≠0 ∨ effective t≠0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  by_cases hs : positive s=0
  · exact e.passive hs (h.resolve_left (not_not.mpr hs))
  by_cases ht : effective t=0
  · exact e.marked hs ht
  exact e.regular hs ht

end D7.Zero
end

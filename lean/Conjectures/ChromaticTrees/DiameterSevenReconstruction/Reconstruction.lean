import Conjectures.ChromaticTrees.DiameterSevenReconstruction.OneComplete
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateDeepRecover

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.QuietRecords
/-! # The remaining monic and proportional records -/
noncomputable section
open Polynomial hiding degree
namespace D7.Quiet
open Trunk State
open RowRec (N merge group form curve)

abbrev Rows := Multiset Row
def dark (s t : Side) := zeroRows s+zeroRows t

structure Records (a b : ℕ) (A B : Rows) : Prop where
  lo : 0<a
  lt : a<b
  valid : ∀ c ∈ A+B, validRow c
  monic : A.map N=B.map N
  ratios : A.map (collapsed a b)=B.map (collapsed a b)
  total : A.sum=B.sum

variable {s t u v : Side} {a b p : ℕ} {A B : Rows}

lemma records (m : Singular s t u v) (d : direct t=direct v) (f : positive t=positive v)
    (ne : Trunk.leaves s≠Trunk.leaves t) :
    ∃ a b, Records a b (dark s t) (dark u v) := by
  have h := m.labels
  have e : Trunk.leaves u∈({Trunk.leaves s,Trunk.leaves t}:Row) := by rw [h];simp
  have g : Trunk.leaves v∈({Trunk.leaves s,Trunk.leaves t}:Row) := by rw [h];simp
  have pos : ∀ c ∈ dark s t+dark u v, validRow c :=
    fun c hc => (Multiset.mem_add.mp hc).elim (valid_joint s t c) (valid_joint u v c)
  have k : unpadded t=unpadded v := by rw [unpadded,unpadded,f]
  have z : (dark s t).sum=(dark u v).sum := by
    have b := m.terminal_sum
    rw [k,d] at b
    rw [dark,dark,Multiset.sum_add,Multiset.sum_add]
    exact add_right_cancel b
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨_,_,Nat.pos_of_ne_zero m.lit.1,l,pos,m.dark_monic d k,
      collapsed_rows m.compare m.lit _ _ (.inl rfl) (.inr rfl) (by simpa using e)
        (by simpa using g),z⟩
  exact ⟨_,_,Nat.pos_of_ne_zero m.lit.2,l,pos,m.dark_monic d k,
    collapsed_rows m.compare m.lit _ _ (.inr rfl) (.inl rfl)
      (by simpa [or_comm] using e) (by simpa [or_comm] using g),z⟩

lemma Records.reduce (e : Records a b A B) : Records a b (A-B) (B-A) := by
  refine ⟨e.lo,e.lt,residual_valid e.valid,RowRec.cancel_records e.monic,
    RowRec.cancel_records e.ratios,?_⟩
  have k := congrArg Multiset.sum (Multiset.sub_add_inter A B)
  have j := congrArg Multiset.sum (Multiset.sub_add_inter B A)
  rw [Multiset.sum_add,e.total] at k
  rw [Multiset.sum_add,Multiset.inter_comm] at j
  exact add_right_cancel (k.trans j.symm)

lemma Records.flip (e : Records a b A B) : Records a b B A :=
  ⟨e.lo,e.lt,by rw [add_comm];exact e.valid,e.monic.symm,e.ratios.symm,e.total.symm⟩

lemma remain_size {c : Row} (hc : c∈(A-B)+(B-A)) :
    group A c.card ≠ group B c.card := by
  intro eq
  have h := congrArg (Multiset.count c) eq
  simp only [group,Multiset.count_filter,ite_true] at h
  rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,
    Multiset.count_sub,Multiset.count_sub] at hc
  omega

lemma remove_equal (e : A-B=B-A) : A=B := by
  refine (Multiset.sub_add_inter A B).symm.trans (Eq.trans ?_ (Multiset.sub_add_inter B A))
  rw [e,Multiset.inter_comm]

end D7.Quiet
end

-- Original module D7.QuietOne
/-! # Recovery when at most one width remains -/
noncomputable section
open Polynomial hiding degree
namespace D7.Quiet
open Trunk State
open RowRec (N merge group form curve)

variable {s t u v : Side} {a b p : ℕ} {A B : Rows}

lemma singleton_rows (h : ∀ c∈A, c.card=1) :
    A.sum.map (fun i => ({i}:Row))=A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons c A ih =>
    obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (h c (Multiset.mem_cons_self ..))
    rw [Multiset.sum_cons,Multiset.map_add,Multiset.map_singleton,Multiset.singleton_add,
      ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))]

lemma merged_polys (a b : ℕ) (hp : 0<p) (h : ∀ c∈A, c.card=p) :
    (A.map (merge a b)).map (form curve) =
    (A.map (collapsed a b)).map (fun q => C (p:ℚ)*q) := by
  rw [Multiset.map_map,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro c hc
  simp only [Function.comp_apply,collapsed,proportion,merge,Multiset.card_map,h c hc,
    ←mul_assoc,←map_mul,mul_inv_cancel₀ (show (p:ℚ)≠0 from Nat.cast_ne_zero.mpr hp.ne'),map_one,one_mul]

lemma Records.uniform (e : Records a b A B) (h : ∀ c∈A+B, c.card=p) : A=B := by
  have f (c : Row) (hc : c∈A) := h c (Multiset.mem_add.mpr (.inl hc))
  have g (c : Row) (hc : c∈B) := h c (Multiset.mem_add.mpr (.inr hc))
  by_cases hp : 2≤p
  · apply RowRec.merger e.lo e.lt hp h e.monic
    apply Multiset.map_injective RowRec.curve_injective
    rw [merged_polys a b (by omega : 0<p) f,merged_polys a b (by omega : 0<p) g,e.ratios]
  have z (c : Row) (hc : c∈A+B) : c.card=1 := by
    have := (e.valid c hc).1
    have := h c hc
    omega
  exact (singleton_rows (A:=A) (fun c hc => z c (Multiset.mem_add.mpr (.inl hc)))).symm.trans
    (by rw [e.total];exact singleton_rows (fun c hc => z c (Multiset.mem_add.mpr (.inr hc))))

theorem single (m : Singular s t u v) (d : direct t=direct v) (f : positive t=positive v)
    (p : ℕ) (h : ∀ n : ℕ, 0<n → n≠p →
      group (zeroRows s+zeroRows t) n=group (zeroRows u+zeroRows v) n) :
    allChildren s t=allChildren u v := by
  refine m.finish ?_ f
  by_cases ne : Trunk.leaves s=Trunk.leaves t
  · obtain ⟨a,b⟩ := m.labels_same ne
    exact same_head_dark m.compare m.lit ne a b (m.dark_monic d (by rw [unpadded,unpadded,f]))
  obtain ⟨a,b,e⟩ := records m d f ne
  apply remove_equal
  refine e.reduce.uniform (p:=p) (fun c hc => ?_)
  by_contra bad
  exact remain_size hc (h _ (e.reduce.valid c hc).1 bad)

end D7.Quiet
end

-- Original module D7.RowRecAdjacentPure
/-!
# A proportion occurring at two consecutive widths

Coprimality forces every nonzero count in the smaller row to equal
its whole width. The normalized form is then one pure monomial.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open State (proportion collapsed)

variable {a b p : ℕ} {c d : Row}

lemma adjacent_power (hc : c.card=p) (hd : d.card=p+1) (hp : 0<p)
    (e : proportion c=proportion d) : ∃ i, proportion c=curve i := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (hp.trans_eq hc.symm))
  have h := State.prop_cross e (by omega) (by omega) i
  rw [hc,hd,Nat.add_mul,one_mul] at h
  have ht : p ∣ p*c.count i+c.count i := by rw [h];exact dvd_mul_right _ _
  have dvd : p ∣ c.count i := (Nat.dvd_add_right (Nat.dvd_mul_right p (c.count i))).mp ht
  have tot : c.count i=c.card := (Multiset.count_le_card _ _).antisymm
    (hc.trans_le (Nat.le_of_dvd (Multiset.count_pos.mpr hi) dvd))
  have hmap : c.map curve=c.map (fun _ => curve i) :=
    Multiset.map_congr rfl fun j hj => congrArg curve ((Multiset.count_eq_card.mp tot) j hj).symm
  refine ⟨i,?_⟩
  rw [proportion,form,hmap,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,←mul_assoc,
    ←map_natCast C,←map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),map_one,one_mul]

lemma adjacent_collapsed (hc : c.card=p) (hd : d.card=p+1) (hp : 0<p)
    (e : collapsed a b c=collapsed a b d) : ∃ i, collapsed a b d=curve i := by
  rw [←e]
  exact adjacent_power (by rw [merge,Multiset.card_map,hc]) (by rw [merge,Multiset.card_map,hd])
    hp e

def pureRatios (M : Multiset Poly) := ∀ f ∈ M, ∃ i, f=curve i

lemma curve_inj : Function.Injective curve := by
  intro i j e
  simpa only [curve,natDegree_X_pow] using congrArg natDegree e

lemma pure_coeff {M : Multiset Poly} (h : pureRatios M) (i : ℕ) :
    M.sum.coeff i=(M.count (curve i):ℚ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons f M ih =>
    obtain ⟨j,rfl⟩ := h _ (Multiset.mem_cons_self ..)
    rw [Multiset.sum_cons,coeff_add,ih (fun q hq => h _ (Multiset.mem_cons_of_mem hq)),
      Multiset.count_cons]
    simp only [curve_inj.eq_iff]
    rw [curve,coeff_X_pow]
    split <;> simp [add_comm]

lemma pure_inj {M N : Multiset Poly} (hm : pureRatios M) (hn : pureRatios N)
    (eq : M.sum=N.sum) : M=N := by
  apply Multiset.ext.mpr
  intro f
  by_cases hf : ∃ i, f=curve i
  · obtain ⟨i,rfl⟩ := hf
    apply Nat.cast_injective (R:=ℚ)
    rw [←pure_coeff hm,←pure_coeff hn,eq]
  rw [Multiset.count_eq_zero.mpr (fun h => hf (hm f h)),
    Multiset.count_eq_zero.mpr (fun h => hf (hn f h))]

end D7.RowRec
end

-- Original module D7.RowRecAdjacentSum
/-!
# Resolving the two totals

The sum of the normalized records and the merged total are respectively
the unweighted and width-weighted sums of the same two groups.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open State (collapsed)
open Quiet (Records)

variable {a b p : ℕ} {A B : Side}

def AdjacentSizes (p : ℕ) (A : Side) :=
  ∀ c ∈ A, c.card=p ∨ c.card=p+1

def atWidth (a b p : ℕ) (A : Side) := (group A p).map (collapsed a b)

lemma AdjacentSizes.split (e : AdjacentSizes p A) : group A p+group A (p+1)=A := by
  induction A using Multiset.induction_on with
  | empty => simp [group]
  | cons c A ih =>
    have h := ih (fun d hd => e d (Multiset.mem_cons_of_mem hd))
    rcases e c (Multiset.mem_cons_self ..) with a|a
    · simpa [group,←a,Multiset.cons_add] using congrArg (c ::ₘ ·) h
    simpa [group,a,Multiset.add_cons] using congrArg (c ::ₘ ·) h

lemma group_size (A : Side) (p : ℕ) : ∀ c ∈ group A p, c.card=p :=
  fun _ hc => (Multiset.mem_filter.mp hc).2.symm

lemma merge_form_add (a b : ℕ) (c d : Row) : form curve (merge a b (c+d)) =
    form curve (merge a b c)+form curve (merge a b d) := by
  simp [merge,form]

lemma merge_form_total (a b : ℕ) (A : Side) :
    form curve (merge a b A.sum)=((A.map (merge a b)).map (form curve)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [merge,form]
  | cons c A ih =>
    rw [Multiset.sum_cons,merge_form_add,ih,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons]

lemma width_sum (a b : ℕ) (A : Side) (hp : 0<p) :
    form curve (merge a b (group A p).sum)=C (p:ℚ)*(atWidth a b p A).sum := by
  rw [merge_form_total,Quiet.merged_polys a b hp (group_size A p),Multiset.sum_map_mul_left,
    Multiset.map_id',atWidth]

lemma AdjacentSizes.weighted (e : AdjacentSizes p A) (hp : 0<p) (a b : ℕ) :
    form curve (merge a b A.sum) =
      C (p:ℚ)*(atWidth a b p A).sum+C ((p+1:ℕ):ℚ)*(atWidth a b (p+1) A).sum := by
  conv => lhs;rw [←e.split,Multiset.sum_add]
  rw [merge_form_add,width_sum a b A hp,width_sum a b A (Nat.succ_pos _)]

lemma adjacent_union (e : Records a b A B) (f : AdjacentSizes p A) (g : AdjacentSizes p B) :
    atWidth a b p A+atWidth a b (p+1) A=atWidth a b p B+atWidth a b (p+1) B := by
  unfold atWidth
  rw [←Multiset.map_add,←Multiset.map_add,f.split,g.split,e.ratios]

lemma adjacent_total (e : Records a b A B) (f : AdjacentSizes p A)
    (g : AdjacentSizes p B) (hp : 0<p) :
    (atWidth a b (p+1) A).sum=(atWidth a b (p+1) B).sum := by
  have l := congrArg Multiset.sum (adjacent_union e f g)
  rw [Multiset.sum_add,Multiset.sum_add] at l
  have h := f.weighted hp a b
  rw [e.total,g.weighted hp,Nat.cast_succ,map_add,map_one] at h
  linear_combination -h-C (p:ℚ)*l

end D7.RowRec
end

-- Original module D7.RowRecAdjacent
/-!
# Adjacent widths in the remaining monic and proportional records

After common records are removed at the larger width, every surviving
record must come from the smaller width on the other side. Its purity
and the already separated sum determine the whole group.
-/

noncomputable section
namespace D7.RowRec
open Quiet (Records)

variable {a b p : ℕ} {A B : Side}

lemma adjacent_residual (e : Records a b A B) (f : AdjacentSizes p A)
    (g : AdjacentSizes p B) (hp : 0<p) :
    pureRatios (atWidth a b (p+1) A-atWidth a b (p+1) B) := by
  intro r hr
  have h := congrArg (Multiset.count r) (adjacent_union e f g)
  rw [Multiset.count_add,Multiset.count_add] at h
  have l := Multiset.count_pos.mpr hr
  rw [Multiset.count_sub] at l
  obtain ⟨d,hd,hd'⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (show 0<(atWidth a b (p+1) A).count r by omega))
  obtain ⟨c,hc,hc'⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (show 0<(atWidth a b p B).count r by omega))
  rw [←hd']
  exact adjacent_collapsed (group_size B p c hc) (group_size A (p+1) d hd) hp (hc'.trans hd'.symm)

lemma pure_residual_eq {M N : Multiset Poly} (h : pureRatios (M-N))
    (g : pureRatios (N-M)) (e : M.sum=N.sum) : M=N := by
  have l := congrArg Multiset.sum (Multiset.sub_add_inter M N)
  have r := congrArg Multiset.sum (Multiset.sub_add_inter N M)
  rw [Multiset.sum_add,e] at l
  rw [Multiset.sum_add,Multiset.inter_comm] at r
  have k := pure_inj h g (add_right_cancel (l.trans r.symm))
  rw [←Multiset.sub_add_inter M N,k,Multiset.inter_comm,Multiset.sub_add_inter]

lemma adjacent_group (e : Records a b A B) (hp : 2≤p)
    (h : atWidth a b p A=atWidth a b p B) : group A p=group B p := by
  apply merger e.lo e.lt hp _ (Inc.group_monic e.monic p)
  · apply Multiset.map_injective curve_injective
    rw [Quiet.merged_polys a b (by omega : 0<p) (group_size A p),
      Quiet.merged_polys a b (by omega : 0<p) (group_size B p),←atWidth,←atWidth,h]
  exact fun c hc => (Multiset.mem_add.mp hc).elim (group_size A p c) (group_size B p c)

theorem adjacent {a b p : ℕ} {A B : D7.Quiet.Rows} (e : D7.Quiet.Records a b A B)
    (size : ∀ c ∈ A+B, c.card=p ∨ c.card=p+1) : A=B := by
  by_cases hp : 0<p
  · have f : AdjacentSizes p A := fun c hc => size c (Multiset.mem_add.mpr (.inl hc))
    have g : AdjacentSizes p B := fun c hc => size c (Multiset.mem_add.mpr (.inr hc))
    have r := pure_residual_eq (adjacent_residual e f g hp)
      (adjacent_residual e.flip g f hp) (adjacent_total e f g hp)
    have high := adjacent_group e (by omega : 2≤p+1) r
    rw [←f.split,←g.split,high]
    congr 1
    by_cases h : 2≤p
    · have t := adjacent_union e f g
      rw [r] at t
      exact adjacent_group e h (add_right_cancel t)
    have k := e.total
    rw [←f.split,←g.split,Multiset.sum_add,Multiset.sum_add,high] at k
    have m : p=1 := by omega
    have w (W : Side) := Quiet.singleton_rows (A:=group W p)
      (fun c hc => (group_size W p c hc).trans m)
    rw [←w A,←w B,add_right_cancel k]
  apply e.uniform (p:=1)
  intro c hc
  have := size c hc
  have := (e.valid c hc).1
  omega

end D7.RowRec
end

-- Original module D7.QuietPole
/-! # A moving centre pole in the two-state edge comparison -/
noncomputable section
open Polynomial hiding degree
namespace D7.Quiet
open Trunk D7.Zero Single
open RowRec (AtValue at_literal at_var at_poly at_zero at_sum)

def residueAt (b k : Kind) : LabelField :=
  if scalar b k=1 then (k.1:LabelField)⁻¹ else 0

lemma at_weight (b k : Kind) :
    AtValue 0 (edgeWeight (scaleY b) (scaleZ b) k) (scalar b k) := by
  rw [scale_form]
  simpa [scalePoly] using at_poly 0 (scalePoly b k)

lemma at_share (b k : Kind) (h : scalar b k≠1) :
    AtValue 0 (typeShare (scaleY b) (scaleZ b) k) (response (scalar b k)) := by
  have e := at_weight b k
  exact e.div (e.sub (RowRec.at_one _)) (sub_ne_zero.mpr h)

lemma at_residue (b k : Kind) (hk : 0<k.1) :
    AtValue 0 (formalY*typeShare (scaleY b) (scaleZ b) k) (residueAt b k) := by
  let _ := label_char_zero
  by_cases h : scalar b k=1
  · have hx : formalY≠0 := varY_ne _
    let q := localFactor LabelField k.1
    have hq : eval 0 q=(k.1:LabelField) := by
      rw [←coeff_zero_eq_eval_zero]
      simp [q,localFactor,coeff_divX,coeff_one_add_X_pow,coeff_one]
    have hn : eval 0 q≠0 := hq.symm ▸ (Nat.cast_ne_zero.mpr hk.ne' : (k.1:LabelField)≠0)
    have e : edgeWeight (scaleY b) (scaleZ b) k-1=embedY LabelField q*formalY := by
      unfold q
      rw [scale_form,scalePoly,h,map_one,one_mul,formalY,varY,←map_mul,local_mul,map_sub,map_one]
    have f := (at_weight b k).div (at_poly 0 q) hn
    rw [h,hq,one_div] at f
    rw [residueAt,ite_eq_left h,typeShare,response,e,mul_comm (embedY LabelField q),
      ←mul_div_assoc,mul_div_mul_left _ _ hx]
    exact f
  rw [residueAt,ite_eq_right h]
  simpa only [formalY,zero_mul] using (at_var (0:LabelField)).mul (at_share b k h)

lemma scalar_ne_one (b k : Kind) (h : b.1*k.2≠b.2*k.1) : scalar b k≠1 := by
  intro eq
  apply h
  rw [scalar,scaleA,scaleB,inv_pow,←pow_mul,←pow_mul,inv_mul_eq_one₀
    (pow_ne_zero (b.2*k.1) (show formalZ≠0 from varY_ne _))] at eq
  exact (independent_powers ℚ) eq.symm

lemma residue_diff (b k : Kind) (hb : 0<b.1) (h : b.2≠k.2) :
    residueAt b b ≠ residueAt b k := by
  let _ := label_char_zero
  rw [residueAt,main_scalar,ite_eq_left rfl,residueAt]
  split
  next eq =>
    intro r
    have d : b.1=k.1 := Nat.cast_injective (inv_injective r)
    apply scalar_ne_one b k _ eq
    rw [←d,mul_comm b.2]
    exact fun he => h (Nat.eq_of_mul_eq_mul_left hb he.symm)
  exact inv_ne_zero (Nat.cast_ne_zero.mpr hb.ne')

end D7.Quiet
end

-- Original module D7.QuietEdges
/-! # The residue of the edge table at a positive centre -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single
open RowRec (AtValue at_literal at_var at_poly at_zero at_sum)

variable {s t u v : Side} {b k : Kind}

def neighbourReading (b : Kind) (s : Side) :=
  tipShares (scaleB b) (direct s)+tipShares (scaleA b) (widths s)

lemma zero_type {p : ℕ} (hh : 0<b.2) (hp : 0<p) :
    AtValue 0 (typeShare (scaleY b) (scaleZ b) (p,0)) (response (scaleA b^p)) := by
  have e := at_share b (p,0) (scalar_ne_one _ _ (by
    simp only [mul_zero]
    exact (Nat.mul_pos hh hp).ne))
  simpa only [scalar,pow_zero,mul_one] using e

lemma zero_shares (hh : 0<b.2) (h : positive s=0) :
    AtValue 0 (shares (scaleY b) (scaleZ b) (childKinds s)) (tipShares (scaleA b) (widths s)) := by
  rw [child_kinds_split,h,Multiset.map_zero,add_zero,shares,Multiset.map_map,tipShares]
  exact at_sum _ _ _ fun p hp => zero_type hh (widths_positive s p hp)

lemma child_edge_type {r : Kind × ℕ} (h : positive s=0) (hr : r∈Deck.edges (childData s)) :
    r.1.2=0 ∧ 0<r.1.1 := by
  rw [←split_children,h,add_zero] at hr
  obtain ⟨p,hp,f⟩ := Multiset.mem_bind.mp hr
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp f
  exact ⟨rfl,zero_row_positive hc⟩

lemma inside_at (hh : 0<b.2) (h : positive s=0) :
    AtValue 0 (formalY*tableCost (scaleY b) (scaleZ b) (Deck.edges (childData s))) 0 := by
  let L := Deck.edges (childData s)
  have m : AtValue 0 (tableCost (scaleY b) (scaleZ b) L)
      (L.map fun r => response (scaleA b^r.1.1)*response (scaleB b^r.2)).sum := by
    unfold tableCost
    apply at_sum
    rintro ⟨⟨p,j⟩,i⟩ hr
    obtain ⟨f,g⟩ := child_edge_type h hr
    change j=0 at f
    subst j
    rw [scaleZ,terminal_const]
    exact (zero_type hh g).mul (at_literal _ _)
  simpa only [formalY,L,zero_mul] using (at_var 0).mul m

lemma side_at (hh : 0<b.2) (h : positive s=0) (m : Alive s) :
    AtValue 0 (formalY*sideEdges (scaleY b) (scaleZ b) s)
      (residueAt b (centreType s)*neighbourReading b s) := by
  have t := at_residue b (centreType s) (centre_positive m)
  rw [side_table,typedTable,Zero.table_add,table_part,local_tips,mul_add,mul_add,
    ←mul_assoc formalY _ (constY _),←mul_assoc formalY _ (shares _ _ _),neighbourReading,mul_add]
  have q := ((t.mul (at_literal _ (tipShares (scaleB b) (direct s)))).add
    (inside_at hh h)).add (t.mul (zero_shares hh h))
  rw [add_zero] at q
  exact q

structure Paired (s t u v : Side) : Prop where
  trees : Match s t u v
  first : centreType s=centreType u
  second : centreType t=centreType v
  lit : 0<leaves s
  distinct : leaves s≠leaves t
  noS : positive s=0
  noT : positive t=0
  noU : positive u=0
  noV : positive v=0

lemma Paired.reading (e : Paired s t u v) (b : Kind) (hb : 0<b.1) (hh : 0<b.2) :
    residueAt b (centreType s)*neighbourReading b s+
    residueAt b (centreType t)*neighbourReading b t =
    residueAt b (centreType s)*neighbourReading b u+
    residueAt b (centreType t)*neighbourReading b v := by
  have k := all_edges_eq _ _ e.trees (scale_regular hb) (scaleY_ne b).1 (scaleY_ne b).2
  rw [allEdges,allEdges,e.first,e.second,add_left_inj] at k
  have x := (side_at hh e.noS e.trees.left).add (side_at hh e.noT e.trees.right)
  have y := (side_at hh e.noU e.trees.left').add (side_at hh e.noV e.trees.right')
  rw [←mul_add,k] at x
  rw [←mul_add,←e.first,←e.second] at y
  exact x.unique y

end D7.Quiet
end

-- Original module D7.QuietTerminal
/-! # Reading a count of children from a centre residue -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single
open RowRec (AtValue at_literal at_var at_zero at_sum)

variable {s t u v : Side} {b : Kind}

lemma opposite_tip {z : LabelField} (h : z≠0) (n : z≠1) :
    response z⁻¹=1-response z := by
  unfold response
  have k := inv_ne_one.mpr n
  field_simp
  ring

lemma opposite_tips (h : 0<b.2) (c : Row) (f : ∀ i ∈ c, 0 < i) :
    tipShares (scaleA b) c=(c.card:LabelField)-tipShares (formalZ^b.2) c := by
  induction c using Multiset.induction_on with
  | empty => simp [tipShares]
  | cons i c ih =>
    have hp := Nat.mul_pos h (f i (Multiset.mem_cons_self ..))
    have ne : (formalZ^b.2)^i ≠1 := by
      rw [←pow_mul]
      exact fun eq => hp.ne' (independent_powers ℚ (show formalZ^(b.2*i) = formalZ^0 by
        rw [eq,pow_zero]))
    have n := pow_ne_zero i (pow_ne_zero b.2 (show formalZ≠0 from varY_ne ℚ))
    simp only [tipShares,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ] at ih ⊢
    rw [ih (fun j hj => f j (Multiset.mem_cons_of_mem hj))]
    unfold scaleA
    rw [inv_pow,opposite_tip n ne]
    ring

lemma tips_zero {d : ℕ} (hd : 0<d) (c : Row) (f : ∀ i ∈ c, 0 < i) :
    AtValue (0:ℚ) (tipShares (formalZ^d) c) 0 := by
  have r : AtValue (0:ℚ) (tipShares (formalZ^d) c) (c.map (fun _ => (0:ℚ))).sum := by
    apply at_sum
    intro i hi
    have a := ((at_var (0:ℚ)).pow d).pow i
    rw [zero_pow hd.ne',zero_pow (f i hi).ne'] at a
    have g := a.div (a.sub (RowRec.at_one _)) (by simp)
    rw [zero_div] at g
    exact g
  simpa [Multiset.map_const'] using r

lemma at_count (n : ℕ) : AtValue (0:ℚ) (n:LabelField) n := by
  simpa [constY] using at_literal (0:ℚ) n

lemma reading_zero (hd : 0<b.1) (hh : 0<b.2) (s : Side) :
    AtValue (0:ℚ) (neighbourReading b s) ((widths s).card:ℚ) := by
  have g := (tips_zero hd (direct s) (fun _ => State.direct_pos s)).add
    ((at_count (widths s).card).sub (tips_zero hh (widths s) (widths_positive s)))
  rw [neighbourReading,opposite_tips hh _ (widths_positive s)]
  simpa only [zero_add,sub_zero,scaleB] using g

def rationalResidue (b k : Kind) : ℚ := if scalar b k=1 then (k.1:ℚ)⁻¹ else 0

lemma residue_zero (b k : Kind) :
    AtValue (0:ℚ) (residueAt b k) (rationalResidue b k) := by
  rw [residueAt,rationalResidue]
  split
  · have h : constY (k.1:ℚ)⁻¹=(k.1:LabelField)⁻¹ := by
      let f := (embedY ℚ).comp Polynomial.C
      change f (k.1:ℚ)⁻¹=_
      rw [map_inv₀,map_natCast]
    rw [←h]
    exact at_literal _ _
  exact at_zero _

end D7.Quiet
end

-- Original module D7.QuietCount
/-! # Aligning the two centres, even at a common pole -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single

variable {s t u v : Side}

lemma rational_diff (b k : Kind) (hb : 0<b.1) (h : b.2≠k.2) :
    rationalResidue b b ≠ rationalResidue b k := by
  rw [rationalResidue,main_scalar,ite_eq_left rfl,rationalResidue]
  split
  next eq =>
    intro r
    have d : b.1=k.1 := Nat.cast_injective (inv_injective r)
    apply scalar_ne_one b k _ eq
    rw [←d,mul_comm b.2]
    exact fun he => h (Nat.eq_of_mul_eq_mul_left hb he.symm)
  exact inv_ne_zero (Nat.cast_ne_zero.mpr hb.ne')

lemma separate_counts {K : Type} [Field K] {a b l m n p : K} (ne : a≠b)
    (h : l+m=n+p) (e : a*l+b*m=a*n+b*p) : l=n ∧ m=p := by
  have f : l=n := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination e-b*h
  rw [f] at h
  exact ⟨f,add_left_cancel h⟩

lemma Paired.count (e : Paired s t u v) (h : State.bothLit s t) :
    (widths s).card=(widths u).card ∧ (widths t).card=(widths v).card := by
  let b := centreType s
  have hd : 0<b.1 := centre_positive e.trees.left
  have hh : 0<b.2 := e.lit
  have w := e.reading b hd hh
  have k (x y : Side) :=
    ((residue_zero b b).mul (reading_zero hd hh x)).add
      ((residue_zero b (centreType t)).mul (reading_zero hd hh y))
  have f := k s t
  rw [w] at f
  have q := congrArg Multiset.card (State.packet_weights e.trees h)
  rw [Multiset.card_add,Multiset.card_add] at q
  have m := separate_counts (rational_diff b (centreType t) hd e.distinct)
    (by exact_mod_cast q) (f.unique (k u v))
  exact ⟨Nat.cast_injective m.1,Nat.cast_injective m.2⟩

lemma Paired.length (e : Paired s t u v) (h : State.bothLit s t) :
    (direct s).card=(direct u).card ∧ (direct t).card=(direct v).card := by
  obtain ⟨a,b⟩ := e.count h
  have l : degree s=degree u := congrArg Prod.fst e.first
  have r : degree t=degree v := congrArg Prod.fst e.second
  rw [degree_eq,degree_eq,State.quiet_count e.noS,State.quiet_count e.noU] at l
  rw [degree_eq,degree_eq,State.quiet_count e.noT,State.quiet_count e.noV] at r
  rw [zero_widths,zero_widths] at a b
  omega

end D7.Quiet
end

-- Original module D7.QuietWidths
/-! # The complete width multiset at each of the two different heads -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single

variable {s t u v : Side} {b : Kind}

lemma tips_inv_inj {A B : Row} (h : 0<b.2) (ha : ∀ i ∈ A, 0 < i) (hb : ∀ i ∈ B, 0 < i)
    (n : A.card=B.card) (e : tipShares (scaleA b) A=tipShares (scaleA b) B) : A=B := by
  rw [opposite_tips h A ha,opposite_tips h B hb,n] at e
  apply Multiset.map_injective (show Function.Injective (b.2*· : ℕ → ℕ)
    from fun _ _ k => Nat.eq_of_mul_eq_mul_left h k)
  refine tipShares_inj (positive_scaled ha h) (positive_scaled hb h) ?_
  rw [←formalZ,scaled_tips,scaled_tips]
  exact sub_right_inj.mp e

lemma Paired.sizes (e : Paired s t u v) (h : State.bothLit s t) (d : direct s=direct u)
    (f : direct t=direct v) : widths s=widths u ∧ widths t=widths v := by
  have hp : 0<(centreType s).1 := centre_positive e.trees.left
  have hn : 0<(centreType s).2 := e.lit
  have w := e.reading _ hp hn
  have m := congrArg (tipShares (scaleA (centreType s))) (State.packet_weights e.trees h)
  have plus (x y : Row) (p : LabelField) :
      tipShares p (x+y)=tipShares p x+tipShares p y := by simp [tipShares]
  rw [plus,plus] at m
  have o : neighbourReading (centreType s) s + neighbourReading (centreType s) t =
      neighbourReading (centreType s) u + neighbourReading (centreType s) v := by
    unfold neighbourReading
    rw [d,f]
    linear_combination m
  obtain ⟨a,b⟩ := separate_counts (residue_diff _ (centreType t) hp e.distinct) o w
  rw [neighbourReading,neighbourReading,d,add_right_inj] at a
  rw [neighbourReading,neighbourReading,f,add_right_inj] at b
  exact ⟨tips_inv_inj hn (widths_positive _) (widths_positive _) (e.count h).1 a,
    tips_inv_inj hn (widths_positive _) (widths_positive _) (e.count h).2 b⟩

end D7.Quiet
end

-- Original module D7.QuietAlign
/-! # Matching both positive centre types with their correct sides -/
noncomputable section
namespace D7.Quiet
open Trunk State

variable {s t u v : Side}

structure Aligned (s t u v : Side) : Prop extends Singular s t u v where
  paired : Paired s t u v

lemma Aligned.left_label (e : Aligned s t u v) : Trunk.leaves s=Trunk.leaves u :=
  congrArg Prod.snd e.paired.first

lemma Aligned.right_label (e : Aligned s t u v) : Trunk.leaves t=Trunk.leaves v :=
  congrArg Prod.snd e.paired.second

lemma Aligned.direct_known (e : Aligned s t u v) : direct t=direct v := by
  obtain ⟨a,b⟩ := e.paired.count e.lit
  rw [zero_widths,zero_widths] at a b
  exact e.direct_quiet e.paired.noT (e.span_sum (by rw [a,b,e.left_label,e.right_label]))

lemma Aligned.widths_eq (e : Aligned s t u v) : widths s=widths u ∧ widths t=widths v :=
  e.paired.sizes e.lit ((bare_parts e.es).1.trans (bare_parts e.eu).1.symm) e.direct_known

lemma Aligned.turn (e : Aligned s t u v) (hd : direct t=0) : Aligned t s v u := by
  have hn : direct v=0 := e.direct_known.symm.trans hd
  have h := Zero.exchange_left (Zero.exchange_right e.compare)
  have p := e.paired
  exact ⟨⟨h,⟨e.lit.2,e.lit.1⟩,e.dt,e.ds,by simp [effective,hd,p.noT],
    by simp [effective,hn,p.noV]⟩,⟨h,p.second,p.first,Nat.pos_of_ne_zero e.lit.2,
    Ne.symm p.distinct,p.noT,p.noS,p.noV,p.noU⟩⟩

lemma align (m : Singular s t u v) (h : positive t=0) (ne : Trunk.leaves s≠Trunk.leaves t) :
    Aligned s t u v ∨ Aligned s t v u := by
  have hh := m.heads
  rw [centres,centres,Multiset.singleton_add,Multiset.singleton_add] at hh
  have k : centreType s∈(centreType u ::ₘ ({centreType v}:Multiset Kind)) := by rw [←hh];simp
  have ns := (bare_parts m.es).2
  have nu := (bare_parts m.eu).2
  have nv := m.quiet h
  rcases (show centreType s=centreType u ∨ centreType s=centreType v by simpa using k) with eq|eq
  · rw [eq] at hh
    exact .inl ⟨m,⟨m.compare,eq,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hh),
      Nat.pos_of_ne_zero m.lit.1,ne,ns,h,nu,nv⟩⟩
  rw [eq,show (centreType u ::ₘ ({centreType v}:Multiset Kind))={centreType v,centreType u}
    from Multiset.cons_swap _ _ 0] at hh
  have p : Paired s t v u := ⟨Zero.exchange_right m.compare,eq,
    Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp hh),
    Nat.pos_of_ne_zero m.lit.1,ne,ns,h,nv,nu⟩
  have d := (p.length m.lit).1
  rw [(bare_parts m.es).1,Multiset.card_zero] at d
  exact .inr ⟨⟨p.trees,m.lit,m.ds,m.dt,m.es,by simp [effective,nv,d.symm]⟩,p⟩

end D7.Quiet
end

-- Original module D7.StateTail
/-!
# The missing part of the two head intervals

Subtract the interval observation from the two complete type
intervals. Only the tail at the active centre remains. That tail
cannot contain the smaller original centre label, because this
centre has at least one zero child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (form curve merge group)

def fullSpan (k : Kind) := spanCost k.2 k.1
def spanTail (s : Side) :=
  fullSpan (centreType s)-spanCost (Trunk.leaves s) (zeroRows s).card

variable {s t u v : Side} {i : ℕ}

lemma side_degree (s : Side) : Trunk.degree s=(zeroRows s).card+effective s := by
  rw [direct_total,zero_widths,effective]
  omega

lemma zero_tail (h : effective s=0) : spanTail s=0 := by
  rw [spanTail,fullSpan,show (centreType s).1 = Trunk.degree s from rfl,
    show (centreType s).2=Trunk.leaves s from rfl,side_degree,h,add_zero,sub_self]

lemma tail_zero (h : zeroRows s≠0) (k : i≤Trunk.leaves s) :
    (spanTail s).coeff i = 0 := by
  rw [spanTail,fullSpan,show (centreType s).1 = Trunk.degree s from rfl,
    show (centreType s).2=Trunk.leaves s from rfl,side_degree,
    spanCost,spanCost,Finset.sum_range_add,add_sub_cancel_left,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have r := Multiset.card_pos.mpr h
  rw [curve,coeff_X_pow,ite_eq_right (by omega)]

lemma Singular.full_spans (m : Singular s t u v) :
    fullSpan (centreType s)+fullSpan (centreType t) =
      fullSpan (centreType u)+fullSpan (centreType v) := by
  have h := congrArg (fun l => (l.map fullSpan).sum) m.heads
  simpa only [centres,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton] using h

lemma Singular.tail (m : Singular s t u v) (d : direct t=direct v) :
    form curve (unpadded t).sum+spanTail t=form curve (unpadded v).sum+spanTail v := by
  have a := span_total m.compare m.lit
  have b := m.full_spans
  have c := congrArg (form curve) m.terminal_sum
  simp only [span_form,d] at c
  have e := zero_tail m.es
  have f := zero_tail m.eu
  unfold spanTail at e f ⊢
  unfold spanValue at a
  linear_combination c-a+b-e+f

lemma Singular.low (m : Singular s t u v) (d : direct t=direct v)
    (ht : i≤Trunk.leaves t) (hv : i≤Trunk.leaves v) :
    (unpadded t).sum.count i=(unpadded v).sum.count i := by
  have a := congrArg (fun p : Uni => p.coeff i) (m.tail d)
  rw [coeff_add,coeff_add,tail_zero m.dt ht,tail_zero m.inverse.dt hv, add_zero,add_zero,RowRec.form_coeff,RowRec.form_coeff] at a
  exact Nat.cast_injective a

lemma Singular.lowest (m : Singular s t u v) (d : direct t=direct v) :
    (unpadded t).sum.count (min (Trunk.leaves s) (Trunk.leaves t)) =
      (unpadded v).sum.count (min (Trunk.leaves s) (Trunk.leaves t)) := by
  have h : Trunk.leaves v ∈ ({Trunk.leaves s,Trunk.leaves t} : Row) := by rw [m.labels];simp
  rcases (show Trunk.leaves v=Trunk.leaves s ∨ Trunk.leaves v=Trunk.leaves t by simpa using h)
    with e|e
  · exact m.low d (min_le_right _ _) (by rw [e]; exact min_le_left _ _)
  exact m.low d (min_le_right _ _) (by rw [e]; exact min_le_right _ _)

lemma Singular.pair_labels (m : Singular s t u v) :
    (Trunk.leaves u=Trunk.leaves s ∨ Trunk.leaves u=Trunk.leaves t) ∧
    (Trunk.leaves v=Trunk.leaves s ∨ Trunk.leaves v=Trunk.leaves t) := by
  have h : Trunk.leaves u ∈ ({Trunk.leaves s,Trunk.leaves t} : Row) := by rw [m.labels];simp
  have k : Trunk.leaves v ∈ ({Trunk.leaves s,Trunk.leaves t} : Row) := by rw [m.labels];simp
  simpa using And.intro h k

end D7.State
end

-- Original module D7.StateTailMerge
/-!
# Singleton zero rows and the aggregate positive row

When the bare minimum is one, all larger zero rows are already
known. The remaining projective records give the merged singleton
aggregate. The missing interval fixes the smaller of the two merged
labels, hence also the other one.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (merge curve form group)

variable {s t u v : Side} {a b : ℕ} {c d : Row} {A B : Multiset Row}

lemma merge_add (a b : ℕ) (c d : Row) :
    merge a b (c+d)=merge a b c+merge a b d := Multiset.map_add _ _ _

lemma merge_fold (a b : ℕ) (A : Multiset Row) :
    merge a b A.sum=(A.map (merge a b)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [merge]
  | cons c A ih => rw [Multiset.sum_cons,merge_add,ih,Multiset.map_cons,Multiset.sum_cons]

lemma erase_merge (g : merge a b c = merge a b d) (eq : c.count a=d.count a) : c=d := by
  by_cases e : a=b
  · subst b
    have h (c : Row) : merge a a c=c := by
      unfold merge
      apply (Multiset.map_congr rfl _).trans (Multiset.map_id' _)
      intro i _
      split <;> simp_all
    rw [h,h] at g
    exact g
  have k (c : Row) : merge a b c + Multiset.replicate (c.count b) b =
      c+Multiset.replicate (c.count b) a := by
    induction c using Multiset.induction_on with
    | empty => simp [merge]
    | cons i c ih =>
      rw [merge,Multiset.map_cons,←merge,Multiset.count_cons]
      by_cases j : i=b
      · subst i
        simp only [ite_true,Multiset.replicate_succ,←Multiset.singleton_add]
        calc
          _ = ({a}+{b}) + (merge a b c + Multiset.replicate (c.count b) b) := by ac_rfl
          _ = _ := by rw [ih]; ac_rfl
      simp [j,Ne.symm j,ih]
  have i := congrArg (Multiset.count a) (k c)
  have j := congrArg (Multiset.count a) (k d)
  simp only [Multiset.count_add,Multiset.count_replicate,ite_eq_right (Ne.symm e),ite_true, add_zero,g,eq] at i j
  have z := k c
  rw [g,show c.count b=d.count b by omega,k d] at z
  exact add_right_cancel z.symm

lemma merge_singletons (h : A.map (collapsed a b) = B.map (collapsed a b))
    (e : ∀ c ∈ (A-B)+(B-A), c.card=1) :
    merge a b A.sum=merge a b B.sum := by
  have x := Quiet.merged_polys a b (by decide : 0<1)
    (A:=A-B) (fun c hc => e c (Multiset.mem_add.mpr (.inl hc)))
  have y := Quiet.merged_polys a b (by decide : 0<1)
    (A:=B-A) (fun c hc => e c (Multiset.mem_add.mpr (.inr hc)))
  rw [RowRec.cancel_records h,←y] at x
  have z := Multiset.map_injective RowRec.curve_injective x
  rw [merge_fold,merge_fold]
  conv => lhs; rw [←Multiset.sub_add_inter A B]
  conv => rhs; rw [←Multiset.sub_add_inter B A]
  rw [Multiset.map_add,Multiset.map_add,z,Multiset.inter_comm]

lemma Singular.projected (m : Singular s t u v) (h : direct t=direct v)
    (a : ℕ) (b : ℕ) (e : Trunk.leaves s=a ∨ Trunk.leaves s=b)
    (f : Trunk.leaves t=a ∨ Trunk.leaves t=b)
    (k : ∀ q : ℕ, 1<q → group (zeroRows s+zeroRows t) q=group (zeroRows u+zeroRows v) q) :
    merge a b (unpadded t).sum = merge a b (unpadded v).sum := by
  have g := m.pair_labels
  have ratios := collapsed_rows m.compare m.lit a b e f
    (g.1.elim (fun j => j.symm ▸ e) (fun j => j.symm ▸ f))
    (g.2.elim (fun j => j.symm ▸ e) (fun j => j.symm ▸ f))
  have z := merge_singletons ratios (by
    intro c hc
    have d := residual_valid (A:=zeroRows s+zeroRows t) (B:=zeroRows u+zeroRows v)
      (fun c i => (Multiset.mem_add.mp i).elim (valid_joint _ _ c) (valid_joint _ _ c)) c hc
    have i : ¬ 1<c.card := fun i => Quiet.remain_size hc (k _ i)
    exact le_antisymm (le_of_not_gt i) d.1)
  have j := m.terminal_sum
  rw [←Multiset.sum_add,←Multiset.sum_add,h] at j
  have y := congrArg (merge a b) j
  simp only [merge_add,z,add_right_inj,add_left_inj] at y
  exact y

theorem Singular.smallest_one (m : Singular s t u v) (k : positive t ≠ 0)
    (h : ¬State.above 2 s) : (unpadded t).sum=(unpadded v).sum := by
  have d := m.active_direct k
  have i (q : ℕ) (hq : 1<q) := m.larger k (zero_lt_one.trans hq)
    (fun g => h fun c hc => hq.trans_le (g c hc))
  have e := m.lowest d
  rcases le_total (Trunk.leaves s) (Trunk.leaves t) with l|l
  · rw [min_eq_left l] at e
    exact erase_merge (m.projected d _ _ (.inl rfl) (.inr rfl) i) e
  rw [min_eq_right l] at e
  exact erase_merge (m.projected d _ _ (.inr rfl) (.inl rfl) i) e

end D7.State
end

-- Original module D7.StateSolo
/-!
# The positive terminal aggregate when the bare minimum exceeds one

At zero in the reversed variable, the centre factor is linear because
there are no singleton zero rows on the bare side. Its extra root is
the bare centre label. The count of the smaller centre label is
already fixed by the two head intervals, so the root can be removed.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u v : Side} {a : ℚ}

lemma no_single (h : above 2 s) : singleRows s=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro c hc
  obtain ⟨hi,hq⟩ := Multiset.mem_filter.mp hc
  have := h c hi
  omega

lemma residue_aggregate (a : ℚ) (A : Multiset Row) :
    (A.map (residue a)).prod = residue a A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [residue]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.sum_cons]
    simp [residue]

lemma near_aggregate (a : ℚ) (t : Side) :
    eval 0 (nearProduct a 0 t) = residue a (unpadded t).sum := by
  rw [nearProduct,eval_multiset_prod,Multiset.map_map,←residue_aggregate]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c hc
  rw [Function.comp_apply,eval_sub,eval_C,reversed_zero,
    zero_pow (valid_unpadded t c hc).1.ne',sub_zero]

lemma near_clean (a : ℚ) (t : Side) (h : above 2 s) :
    eval 0 (nearTest a 0 s t) = -a*residue a (direct t)*
      residue a (Trunk.leaves s ::ₘ (unpadded t).sum) := by
  rw [nearTest,eval_mul,near_aggregate]
  have f : eval 0 (farNum a 0 s)=0 := by simp [farNum]
  have i := no_single h
  rw [eval_sub,eval_mul,eval_mul,eval_mul,f,mul_zero,zero_mul,sub_zero,eval_C,
    nearNum]
  simp only [residue,resident,singleLabels,i,Multiset.map_zero,Multiset.sum_zero,Multiset.card_zero,
    Nat.cast_zero,sub_zero,eval_sub,eval_mul,eval_C,eval_X,eval_one,
    Multiset.map_cons,Multiset.prod_cons]
  ring

lemma Singular.augmented (m : Singular s t u v) (k : positive t≠0)
    (h : State.above 2 s) :
    Trunk.leaves s ::ₘ (unpadded t).sum = Trunk.leaves u ::ₘ (unpadded v).sum := by
  apply terminal_injective
  apply eq_of_infinite_eval_eq
  apply (Set.Iio_infinite (0:ℚ)).mono
  intro a ha
  change a<0 at ha
  change eval a _ = eval a _
  rw [terminal_eval,terminal_eval]
  have e := congrArg (eval 0) (m.near k (v:=0) ha.ne')
  rw [near_clean _ _ h,near_clean _ _ ((m.above k _).mp h),m.active_direct k] at e
  exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr ha.ne) (residue_ne ha _)) e

lemma Singular.clean_label (m : Singular s t u v) (k : positive t≠0)
    (h : State.above 2 s) : Trunk.leaves s=Trunk.leaves u := by
  by_contra e
  have g := m.pair_labels.1.resolve_left (Ne.symm e)
  let i := min (Trunk.leaves s) (Trunk.leaves t)
  have b := m.lowest (m.active_direct k)
  have z := congrArg (Multiset.count i) (m.augmented k h)
  have j : Trunk.leaves s ≠ Trunk.leaves t := fun q => e (q.trans g.symm)
  unfold i at z
  rw [Multiset.count_cons,Multiset.count_cons,b,g] at z
  rcases le_total (Trunk.leaves s) (Trunk.leaves t) with l|l
  · simp [min_eq_left l,j] at z
  simp [min_eq_right l,Ne.symm j] at z

theorem Singular.terminal_eq (m : Singular s t u v) (k : positive t≠0) :
    (unpadded t).sum=(unpadded v).sum := by
  by_cases h : State.above 2 s
  · have g := m.augmented k h
    rw [m.clean_label k h,Multiset.cons_inj_right] at g
    exact g
  exact m.smallest_one k h

theorem Singular.one_tag (m : Singular s t u v) (n : (positive t).card=1) :
    positive t=positive v := by
  have k : positive t≠0 := Multiset.card_pos.mp (by omega)
  have a := m.terminal_eq k
  have b := m.children
  obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp n
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (m.count.symm.trans n)
  rw [unpadded,unpadded,hi,hj,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.sum_singleton,Multiset.sum_singleton] at a
  rw [hi,hj,Multiset.map_singleton,Multiset.map_singleton,Multiset.singleton_inj] at b
  exact hi.trans ((congrArg (fun v => ({v}:Multiset Tag))
    (Prod.ext (congrArg Prod.snd b) a)).trans hj.symm)

theorem Singular.positive_tags (m : Singular s t u v) : positive t=positive v := by
  by_cases k : positive t=0
  · exact k.trans (m.quiet k).symm
  have h := Multiset.card_pos.mpr k
  by_cases n : (positive t).card=1
  · exact m.one_tag n
  exact m.many_tags (by omega)

end D7.State
end

-- Original module D7.ZeroQuietUpper
/-!
# A silent side with a larger minimum width

Below its minimum the factor on the side with direct terminals is a
known nonzero scalar times a power of the marker. Cancel only the
scalar. The retained power introduces no negative marker roots, and
the known subtraction on the bare side can be restored even at that
side's minimum width.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State
open D7.RowRec (group)

variable {s t u v : Trunk.Side} {p q n : ℕ} {l : ℚ}

lemma quiet_above (h : widths s=widths u) : above n s ↔ above n u := by
  have k (w : Trunk.Side) : above n w ↔ ∀ i ∈ widths w, n ≤ i := by
    constructor
    · intro a i hi
      obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hi
      exact a c hc
    exact fun a c hc => a _ (Multiset.mem_map.mpr ⟨c,hc,rfl⟩)
  rw [k,k,h]

lemma quiet_count (h : widths s=widths u) : (zeroRows s).card=(zeroRows u).card := by
  simpa only [zero_widths] using congrArg Multiset.card h

lemma quiet_visible (m : Singular s t u v) (ns : widths s=widths u) (n : ℕ) (l w : ℚ) :
    visibleL n l w s=visibleL n l w u := by
  obtain ⟨a,b⟩ := bare_parts m.es
  obtain ⟨c,d⟩ := bare_parts m.eu
  have k : tall n s ↔ tall n u := by rw [tall,tall,b,d,quiet_above ns]
  rw [visibleL,visibleL,a,c,quiet_count ns]
  by_cases h : tall n s
  · rw [ite_eq_left h,ite_eq_left (k.mp h)]
  rw [ite_eq_right h,ite_eq_right (mt k.mpr h)]

lemma quiet_scalar (h : positive t=0) (g : above (n+1) t) (l w : ℚ) :
    visibleR n l w t-visibleL n l w t =
      (residue l (direct t)-l^(direct t).card)*w^(zeroRows t).card := by
  rw [visible_full g,visibleL,ite_eq_left (show tall n t from ⟨h,g.weaken⟩),
    brightLoss,D7.State.unpadded,h,Multiset.map_zero,Multiset.map_zero,Multiset.prod_zero,
    mul_one,sub_mul]

lemma quiet_return (m : Singular s t u v) (h : positive t=0) (d : direct t=direct v)
    (ns : widths s=widths u) (nt : widths t=widths v)
    (g : above (n+1) t) (f : direct t≠0) (hn : 0<n) (ht : rich l t) (w : ℚ) :
    visibleR n l w s*w^(zeroRows t).card=visibleR n l w u*w^(zeroRows t).card := by
  have k := m.width_value n l w hn ht.1
  rw [quiet_scalar h g,quiet_scalar (m.quiet h) ((quiet_above nt).mp g),
    ←d,←quiet_count nt,←quiet_visible m ns] at k
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ht.direct f).2.ne)
  linear_combination k

lemma quiet_below (m : Singular s t u v) (h : positive t=0) (d : direct t=direct v)
    (ns : widths s=widths u) (nt : widths t=widths v)
    (g : above (n+1) t) (f : direct t≠0) (hn : 0<n) :
    group (zeroRows s+zeroRows t) n=group (zeroRows u+zeroRows v) n := by
  obtain ⟨l,hs,ht,hu,hv,k⟩ := sampling s t u v
  have e := ((reads_selected n hs).mul (reads_selected n ht)).equal
    ((reads_selected n hu).mul (reads_selected n hv)) (fun w => by
      rw [visible_full g,visible_full ((quiet_above nt).mp g),←quiet_count nt]
      have z : brightLoss l t=brightLoss l v := by
        rw [brightLoss,brightLoss,D7.State.unpadded,D7.State.unpadded,h,m.quiet h,d]
      rw [←z,mul_left_comm,mul_left_comm (visibleR n l w u),quiet_return m h d ns nt g f hn ht w])
  rw [←payload_add,←payload_add] at e
  exact sample_rows k e

lemma quiet_past (m : Singular s t u v) (ns : widths s=widths u) (nt : widths t=widths v)
    (hs : ¬above n s) (ht : ¬above n t) (hn : 0<n) :
    group (zeroRows s+zeroRows t) n=group (zeroRows u+zeroRows v) n :=
  m.regular_width hn (fun h => hs h.2) (fun h => ht h.2)
    (fun h => hs ((quiet_above ns).mpr h.2)) (fun h => ht ((quiet_above nt).mpr h.2))

theorem quiet_upper (m : Singular s t u v) (h : positive t=0) (d : direct t=direct v)
    (ns : widths s=widths u) (nt : widths t=widths v)
    (a : above q s) (l : ¬above (q+1) s) (b : above (q+1) t) (f : direct t≠0)
    (r : ¬above (p+1) t) (g : above p t) : allChildren s t=allChildren u v := by
  obtain ⟨c,hc,ec⟩ := reaches a l
  obtain ⟨i,hi,ei⟩ := reaches g r
  have hq := b i hi
  apply Quiet.single m d (h.trans (m.quiet h).symm) p
  intro n hn ne
  rcases lt_or_gt_of_ne ne with k|k
  · exact quiet_below m h d ns nt (fun j hj => k.trans_le (g j hj)) f hn
  exact quiet_past m ns nt (fun e => by have := e c hc;omega)
    (fun e => by have := e i hi;omega) hn

end D7.Zero
end

-- Original module D7.QuietComplete
/-! # Two positive centres with only zero children -/
noncomputable section
namespace D7.Quiet
open Trunk State
open RowRec (group)

variable {s t u v : Side} {q : ℕ}

lemma minimum_width (h : zeroRows s≠0) :
    ∃ n : ℕ, 0<n ∧ above n s ∧ ¬ above (n+1) s := by
  obtain ⟨c,hc,g⟩ := Multiset.exists_min_image Multiset.card h
  exact ⟨c.card,zero_size hc,g,fun k => (Nat.lt_irrefl c.card) (k c hc)⟩

lemma Aligned.boundary (e : Aligned s t u v) (hq : 0<q)
    (a : above q s) (l : ¬above (q+1) s) (r : ¬above (q+1) t) :
    allChildren s t=allChildren u v := by
  have p := e.paired.noT.trans e.paired.noV.symm
  have d := e.direct_known
  obtain ⟨x,y,k⟩ := records e.toSingular d p e.paired.distinct
  obtain ⟨ns,nt⟩ := e.widths_eq
  apply e.toSingular.finish _ p
  apply remove_equal
  apply RowRec.adjacent (p:=q-1) k.reduce
  intro c hc
  have hp := (k.reduce.valid c hc).1
  have ng := remain_size hc
  have lo : ¬ c.card+2≤q := by
    intro f
    have hl : above (c.card+2) s := fun i hi => f.trans (a i hi)
    exact ng (e.toSingular.deep_recover e.paired.noT d e.left_label _ hp hl
      ((Zero.quiet_above ns).mp hl))
  have hi : ¬ q+1≤c.card := by
    intro f
    have g : ¬above c.card s := fun b => l (fun i hi => f.trans (b i hi))
    have w : ¬above c.card t := fun b => r (fun i hi => f.trans (b i hi))
    exact ng (Zero.quiet_past e.toSingular ns nt g w hp)
  omega

theorem Aligned.recover (e : Aligned s t u v) : allChildren s t=allChildren u v := by
  obtain ⟨q,hq,a,l⟩ := minimum_width e.ds
  by_cases b : above (q+1) t
  · obtain ⟨p,hp,g,r⟩ := minimum_width e.dt
    by_cases f : direct t=0
    · have k : q+1≤p := by
        obtain ⟨i,hi,eq⟩ := reaches g r
        exact (b i hi).trans_eq eq
      have h : ¬above (p+1) s := fun b => l (fun i hi => (by omega : q+1≤p+1).trans (b i hi))
      exact (add_comm _ _).trans (((e.turn f).boundary hp g r h).trans (add_comm _ _))
    exact Zero.quiet_upper e.toSingular e.paired.noT e.direct_known
      e.widths_eq.1 e.widths_eq.2 a l b f r g
  exact e.boundary hq a l b

theorem recover (m : Singular s t u v) (h : positive t=0) (ne : Trunk.leaves s≠Trunk.leaves t) :
    allChildren s t=allChildren u v := by
  rcases align m h ne with e|e
  · exact e.recover
  exact e.recover.trans (add_comm _ _)

end D7.Quiet
end

-- Original module D7.StatePositiveRecover
/-!
# Recovery of all child branches at two positive centres

An active opposite side leaves at most the minimum width of the
bare side unresolved. Its remaining rows follow from the monic
and merged records. Two quiet sides use the independent quiet-side
comparison. No orientation of the candidate is assumed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u v : Side}

theorem Singular.active_recover (m : Singular s t u v) (h : positive t ≠ 0) :
    allChildren s t = allChildren u v := by
  obtain ⟨q,_,a,b⟩ := Quiet.minimum_width m.ds
  apply Quiet.single m (m.active_direct h) m.positive_tags q
  intro p hp hn
  rcases lt_or_gt_of_ne hn with lt|gt
  · exact m.smaller hp h (fun c hc => lt.trans_le (a c hc)) m.positive_tags
  exact m.larger h hp (fun g => b (fun c hc => gt.trans_le (g c hc)))

theorem Singular.recover (m : Singular s t u v) :
    allChildren s t = allChildren u v := by
  by_cases h : positive t=0
  · by_cases k : Trunk.leaves s=Trunk.leaves t
    · exact m.quiet_equal k h
    exact Quiet.recover m h k
  exact m.active_recover h

theorem bare_recover (m : Match s t u v) (h : bothLit s t) (k : effective s=0) :
    allChildren s t = allChildren u v := by
  by_cases e : zeroRows t=0
  · exact opposite_children m h (bare_parts k).2 e
  rcases singular_choice m h k e with a|a
  · exact a.recover
  exact a.recover.trans (add_comm _ _)

/-- If both original centre labels are positive, the ordinary cut
table determines the pooled multiset of labelled child branches. -/
theorem positive_recover (m : Match s t u v) (h : bothLit s t) :
    allChildren s t = allChildren u v := by
  by_cases a : effective s=0
  · exact bare_recover m h a
  by_cases b : effective t=0
  · exact (add_comm _ _).trans (bare_recover (Zero.exchange_left m) ⟨h.2,h.1⟩ b)
  exact regular_recover m h (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b)

end D7.State
end

-- Original module D7.Reconstruction
section
/-!
# Reconstruction of finite trees of diameter seven

The cut table supplies the entire multiset of child branches before
allocation. Splitting on the two original leaf counts of the first
tree suffices. No choice of orientation or prior agreement of the
centres is needed.
-/

open SimpleGraph
namespace D7
open Trunk

/-- Recover the pooled nonterminal children, with all multiplicities. -/
theorem recover_children {s t u v : Side} (m : Match s t u v) :
    allChildren s t = allChildren u v := by
  by_cases a : Trunk.leaves s = 0
  · exact some_bare m (.inl a)
  by_cases b : Trunk.leaves t = 0
  · exact some_bare m (.inr b)
  exact State.positive_recover m ⟨a, b⟩

/-- Recover the full unoriented branch multiset at the central edge. -/
theorem recover_branches {s t u v : Side} (m : Match s t u v) :
    s + t = u + v :=
  m.pool.mpr (recover_children m)

/-- A finite tree of diameter seven is determined among finite trees by
its ordinary chromatic symmetric function. The diameter hypothesis is
needed only on the first tree. -/
theorem diameter_seven {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam = 7) (e : OrdinaryCSFEq G H) :
    Nonempty (G ≃g H) :=
  Trunk.lift hg hh hd e fun _ _ m => recover_children m

end D7
end

import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PrimitiveRow
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateRegularRecover

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateProportions
/-!
# Projective zero rows from the positive star product

Identify the two centre coordinates and evaluate the star variable
at their negative. Every nonconstant rising term disappears. A fresh
linear coordinate then recovers all merged proportions, with their
multiplicities. Equal centre labels require no merger.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (form curve merge N F)

def patch (a b i : ℕ) := if i=b then a else i
def dialRow (a b i : ℕ) : Bi := X+C (curve (patch a b i))
def proportion (c : Row) : Uni := C ((c.card:ℚ)⁻¹)*form curve c
def collapsed (a b : ℕ) (c : Row) := proportion (merge a b c)

lemma F_ground {R : Type} [CommRing R] (x : ℕ → R) (h : ℕ) (l : Multiset Row) :
    eval (-(x h)) (F h x l) = (l.map (form x)).prod := by
  have f (p : R[X]) : eval (-(x h)) (RowRec.transform x h p) = eval 0 p := by
    rw [RowRec.transform_apply,eval_sum,eval_eq_sum (x:=0),sum_def,sum_def]
    apply Finset.sum_congr rfl
    intro n _
    rw [eval_mul,eval_C]
    by_cases hn : n=0
    · simp [hn,RowRec.rising]
    rw [zero_pow hn,mul_zero]
    have he : eval (-(x h)) (RowRec.rising x h n) = 0 := by
      rw [RowRec.rising,eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))
      simp
    rw [he,mul_zero]
  rw [RowRec.F,f,RowRec.full,RowRec.product,eval_multiset_prod]
  simp [Multiset.map_map]

lemma dial_product (a b : ℕ) (c : Row) :
    form (dialRow a b) c = C (c.card:Uni)*X + C (form curve (merge a b c)) := by
  induction c using Multiset.induction_on with
  | empty => simp [form,merge]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.card_cons]
    simp only [merge,form,dialRow,patch,Multiset.map_cons,Multiset.sum_cons,map_add,
      Nat.cast_succ,map_one]
    ring

lemma dial_factor (a b : ℕ) {c : Row} (hc : 0<c.card) :
    form (dialRow a b) c = C (c.card:Uni)*(X+C (collapsed a b c)) := by
  rw [dial_product,mul_add,←map_mul,collapsed,proportion,merge,Multiset.card_map]
  have e : (c.card:Uni)*C ((c.card:ℚ)⁻¹) = 1 := by
    rw [←D7.HomRules.map_natCast C,←map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc.ne'),map_one]
  rw [←mul_assoc,e,one_mul]

def widthFactor (l : Multiset Row) : Bi :=
  ((l.map Multiset.card).map fun n : ℕ => C (n:Uni)).prod

lemma dial_all (a b : ℕ) {l : Multiset Row} (h : ∀ c ∈ l, validRow c) :
    (l.map (form (dialRow a b))).prod =
      widthFactor l * RowRec.product (l.map (collapsed a b)) := by
  have eq : l.map (form (dialRow a b)) =
      l.map (fun c => C (c.card:Uni)*(X+C (collapsed a b c))) :=
    Multiset.map_congr rfl fun c hc => dial_factor a b (h c hc).1
  rw [eq,Multiset.prod_map_mul,widthFactor,RowRec.product,Multiset.map_map,Multiset.map_map]
  rfl

lemma width_nonzero {l : Multiset Row} (h : ∀ c ∈ l, validRow c) : widthFactor l ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨n,hn,hz⟩ := Multiset.mem_map.mp e
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hn
  exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr (h c hc).1.ne') hz

variable {s t u w : Side}

theorem collapsed_rows (m : Match s t u w) (h : bothLit s t)
    (a b : ℕ) (hs : Trunk.leaves s=a ∨ Trunk.leaves s=b)
    (ht : Trunk.leaves t=a ∨ Trunk.leaves t=b) (hu : Trunk.leaves u=a ∨ Trunk.leaves u=b)
    (hw : Trunk.leaves w=a ∨ Trunk.leaves w=b) :
    (zeroRows s+zeroRows t).map (collapsed a b) =
      (zeroRows u+zeroRows w).map (collapsed a b) := by
  obtain ⟨ku,kw⟩ := (recognize m).mp h
  let x := dialRow a b
  have f (v : Side) (e : Trunk.leaves v=a ∨ Trunk.leaves v=b) :
      eval (-x a) (F (Trunk.leaves v) x (zeroRows v)) =
        ((zeroRows v).map (form x)).prod := by
    have k : x a=x (Trunk.leaves v) := by
      rcases e with e|e
      · rw [e]
      simp [x,dialRow,patch,e]
    rw [k,F_ground]
  have g := congrArg (eval (-x a)) (Hub.positive_product x m h.1 h.2 ku kw)
  rw [eval_mul,eval_mul,f s hs,f t ht,f u hu,f w hw,←Multiset.prod_add,←Multiset.map_add,
    ←Multiset.prod_add,←Multiset.map_add] at g
  have we : widthFactor (zeroRows s+zeroRows t) = widthFactor (zeroRows u+zeroRows w) := by
    have k := packet_weights m h
    unfold widths at k
    rw [widthFactor,widthFactor,Multiset.map_add,Multiset.map_add Multiset.card,k]
  rw [dial_all _ _ (valid_joint s t),dial_all _ _ (valid_joint u w),we] at g
  exact RowRec.product_injective (mul_left_cancel₀ (width_nonzero (valid_joint u w)) g)

end D7.State
end

-- Original module D7.StateEqualProportions
/-!
# Unmerged projective data suffice at all widths simultaneously

Take a largest changed row and a different row sharing its monic
record. An extreme reciprocal gives a label appearing exactly once
in one of these two rows. Its projective partner therefore has at
least the same width, forcing equality by maximality.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (form curve merge N)

variable {c d : Row} {A B : Multiset Row}

lemma prop_coeff (c : Row) (i : ℕ) :
    (proportion c).coeff i = (c.card:ℚ)⁻¹*(c.count i:ℚ) := by
  rw [proportion,coeff_C_mul,RowRec.form_coeff]

lemma prop_cross (h : proportion c = proportion d) (hc : 0<c.card) (hd : 0<d.card)
    (i : ℕ) : d.card*c.count i = c.card*d.count i := by
  have he := congrArg (fun p : Uni => p.coeff i) h
  rw [prop_coeff,prop_coeff] at he
  have a : (c.card:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have b : (d.card:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp at he
  rw [mul_comm d.card]
  exact_mod_cast he

lemma prop_unique (h : proportion c = proportion d) (hc : 0<c.card) (hd : 0<d.card)
    {i : ℕ} (hi : c.count i=1) (le : d.card≤c.card) : c=d := by
  have e := prop_cross h hc hd i
  rw [hi,mul_one] at e
  have hk : 0 < d.count i := Nat.pos_of_ne_zero fun k => by rw [k,mul_zero] at e; omega
  have eq := le.antisymm (e.symm ▸ Nat.le_mul_of_pos_right _ hk)
  apply Multiset.ext.mpr
  intro j
  have v := prop_cross h hc hd j
  rw [eq] at v
  exact Nat.eq_of_mul_eq_mul_left hc v

lemma residual_valid (h : ∀ c ∈ A+B, validRow c) :
    ∀ c ∈ (A-B)+(B-A), validRow c :=
  fun _ hc => h _ (Multiset.mem_of_le
    (add_le_add (Multiset.sub_le_self _ _) (Multiset.sub_le_self _ _)) hc)

theorem prop_recover (h : ∀ c ∈ A+B, validRow c)
    (e : A.map N=B.map N) (f : A.map proportion=B.map proportion) : A=B := by
  by_contra ne
  let T := (A-B)+(B-A)
  have hv : ∀ c ∈ T, validRow c := residual_valid h
  obtain ⟨c,hc,hm⟩ := Multiset.exists_max_image Multiset.card (RowRec.residual_nonempty ne)
  obtain ⟨d,hd,hn,he⟩ := RowRec.partner e hc
  have hc' := (hv c hc).1
  have hd' := (hv d hd).1
  have k : c.card = d.card := by
    simpa only [N_size] using congrArg Polynomial.natDegree he
  have excl (a : Row) (ha : a ∈ T) (heq : a.card=c.card) (i : ℕ) (hi : a.count i=1) :
      False := by
    obtain ⟨b,hb,ne,e⟩ := RowRec.partner f ha
    exact ne (prop_unique e (hv _ ha).1 (hv _ hb).1 hi ((hm b hb).trans_eq heq.symm))
  rcases Lock.separated he hn (Multiset.card_pos.mp hc') (Multiset.card_pos.mp hd') with
    ⟨i,h₁,_⟩|⟨i,h₁,_⟩
  · exact excl c hc rfl i h₁
  exact excl d hd k.symm i h₁

lemma collapse_same (a : ℕ) : collapsed a a = proportion := by
  funext c
  have h : merge a a c = c := by
    unfold merge
    apply (Multiset.map_congr rfl _).trans (Multiset.map_id' c)
    intro i _
    split <;> simp_all
  rw [collapsed,h]

variable {s t u w : Side}

theorem same_head_dark (m : Match s t u w) (h : bothLit s t)
    (a : Trunk.leaves s=Trunk.leaves t) (b : Trunk.leaves s=Trunk.leaves u)
    (d : Trunk.leaves s=Trunk.leaves w)
    (e : (zeroRows s+zeroRows t).map N = (zeroRows u+zeroRows w).map N) :
    zeroRows s+zeroRows t = zeroRows u+zeroRows w := by
  have p := collapsed_rows m h (Trunk.leaves s) (Trunk.leaves s)
    (.inl rfl) (.inl a.symm) (.inl b.symm) (.inl d.symm)
  rw [collapse_same] at p
  exact prop_recover (fun _ hc => (Multiset.mem_add.mp hc).elim
    (valid_joint s t _) (valid_joint u w _)) e p

end D7.State
end

-- Original module D7.StateSpan
/-!
# The linear star coefficient

Scale all label coordinates by a polynomial variable. At centre
variable one, the next coefficient consists of the actual terminal
multiset below the zero children and the head interval, both encoded
by the same injective curve.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (F form curve full rising)

def station (i : ℕ) : Bi := X*C (curve i)
def spanCost (h n : ℕ) := ∑ j ∈ Finset.range n, curve (h+j)

lemma span_linear (p q : Bi) :
    (p*q).coeff 1 = eval 0 p*q.coeff 1 + p.coeff 1*eval 0 q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [zero_add,coeff_zero_eq_eval_zero]

lemma station_sum (c : Row) : form station c = X*C (form curve c) := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih]
    simp [station,form,mul_add]

lemma station_value (A : Multiset Row) :
    eval 0 (eval 1 (full station A)) = 1 ∧
      (eval 1 (full station A)).coeff 1 = form curve A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [full,RowRec.product,form,coeff_one]
  | cons c A ih =>
    rw [full,Multiset.map_cons,RowRec.product_cons,←full,eval_mul,eval_add,eval_X,eval_C,
      station_sum,span_linear,eval_mul,eval_add,eval_mul,eval_X,zero_mul,eval_one, add_zero,ih.1,ih.2,coeff_add,coeff_X_mul _ 0,coeff_C,coeff_one,
      Multiset.sum_cons]
    simp [form,add_comm]

lemma station_rising (h n : ℕ) :
    eval 0 (eval 1 (rising station h n)) = 1 ∧
      (eval 1 (rising station h n)).coeff 1 = spanCost h n := by
  induction n with
  | zero => simp [rising,spanCost,coeff_one]
  | succ n ih =>
    rw [rising,Finset.prod_range_succ,←rising,eval_mul,eval_add,eval_X,eval_C,
      station,span_linear,eval_mul,eval_add,eval_mul,eval_X,zero_mul,eval_one, add_zero,ih.1,ih.2,coeff_add,coeff_X_mul _ 0,coeff_C,coeff_one,spanCost,spanCost,Finset.sum_range_succ]
    simp [add_comm]

lemma station_base (A : Multiset Row) :
    (full station A).map (evalRingHom 0) = X^A.card := by
  induction A using Multiset.induction_on with
  | empty => simp [full,RowRec.product]
  | cons c A ih =>
    rw [full,Multiset.map_cons,RowRec.product_cons,←full,Polynomial.map_mul,ih,station_sum]
    rw [Multiset.card_cons,pow_succ',Polynomial.map_add,map_X,map_C]
    simp

lemma station_coefficient (A : Multiset Row) (i : ℕ) :
    eval 0 ((full station A).coeff i) = if A.card=i then 1 else 0 := by
  change evalRingHom 0 _ = _
  rw [←coeff_map,station_base,coeff_X_pow]
  simp only [eq_comm]

lemma station_read (h : ℕ) (A : Multiset Row) :
    eval 0 (eval 1 (F h station A)) = 1 ∧
      (eval 1 (F h station A)).coeff 1 = form curve A.sum + spanCost h A.card := by
  have e : eval 1 (F h station A) - eval 1 (full station A) =
      ∑ i ∈ (full station A).support,
        (full station A).coeff i * (eval 1 (rising station h i)-1) := by
    rw [F,RowRec.transform_apply,eval_sum,eval_eq_sum (x:=1),sum_def,sum_def,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,one_pow,mul_sub,mul_one]
  have hm : (full station A).Monic := RowRec.product_monic _
  have hn := natDegree_mem_support_of_ne_zero hm.ne_zero
  rw [RowRec.full_degree] at hn
  have h0 := congrArg (eval 0) e
  simp only [eval_sub,(station_value A).1,eval_finsetSum,eval_mul,
    (station_rising _ _).1,eval_one,sub_self,mul_zero,Finset.sum_const_zero] at h0
  have h1 := congrArg (fun p : Bi => p.coeff 1) e
  rw [coeff_sub,(station_value A).2,finsetSum_coeff] at h1
  refine ⟨sub_eq_zero.mp h0,?_⟩
  rw [Finset.sum_eq_single_of_mem _ hn] at h1
  · rw [span_linear,station_coefficient,ite_eq_left rfl,eval_sub,
      (station_rising _ _).1,eval_one,coeff_sub,(station_rising _ _).2,
      coeff_one,ite_eq_right one_ne_zero] at h1
    linear_combination h1
  intro i _ hi
  rw [span_linear,station_coefficient,ite_eq_right (Ne.symm hi),eval_sub,
    (station_rising _ _).1,eval_one,sub_self,mul_zero,zero_mul,add_zero]

def spanValue (s : Side) :=
  form curve (zeroRows s).sum + spanCost (Trunk.leaves s) (zeroRows s).card

theorem span_total {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    spanValue s+spanValue t = spanValue u+spanValue w := by
  obtain ⟨hu,hw⟩ := (recognize m).mp h
  have e := congrArg (eval 1) (Hub.positive_product station m h.1 h.2 hu hw)
  rw [eval_mul,eval_mul] at e
  have g := congrArg (fun p : Bi => p.coeff 1) e
  rw [span_linear,span_linear] at g
  simpa only [(station_read _ _).1,(station_read _ _).2,mul_one,one_mul,spanValue,add_comm]
    using g

end D7.State
end

-- Original module D7.StateSingular
/-!
# Orienting a singular pair

If a centre has effective degree zero it has neither positive children
nor direct terminals. The candidate can also be oriented this way.
When both centres have zero children, the centre types and hence the
positive child types are already known.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N form curve)

structure Singular (s t u w : Side) : Prop where
  compare : Match s t u w
  lit : bothLit s t
  ds : zeroRows s ≠ 0
  dt : zeroRows t ≠ 0
  es : effective s = 0
  eu : effective u = 0

variable {s t u w : Side}

lemma singular_choice (m : Match s t u w) (h : bothLit s t) (es : effective s=0)
    (dt : zeroRows t ≠ 0) : Singular s t u w ∨ Singular s t w u := by
  have ds : zeroRows s ≠ 0 := fun e => active_free m.left e (bare_parts es).2
  by_cases e : effective u=0
  · exact .inl ⟨m,h,ds,dt,es,e⟩
  right
  refine ⟨Zero.exchange_right m,h,ds,dt,es,Nat.eq_zero_of_not_pos (fun g => ?_)⟩
  exact es.symm.not_lt ((effective_iff m h).mpr ⟨Nat.pos_of_ne_zero e,g⟩).1

lemma Singular.right_lit (m : Singular s t u w) : bothLit u w :=
  (recognize m.compare).mp m.lit

lemma Singular.inverse (m : Singular s t u w) : Singular u w s t := by
  obtain ⟨a,b⟩ := affected_iff m.compare m.lit m.ds m.dt
  exact ⟨m.compare.symm,m.right_lit,a,b,m.eu,m.es⟩

lemma Singular.heads (m : Singular s t u w) : centres s t = centres u w :=
  affected_centres m.compare m.lit m.ds m.dt

lemma Singular.children (m : Singular s t u w) :
    (positive t).map childType = (positive w).map childType := by
  simpa only [(bare_parts m.es).2,(bare_parts m.eu).2,zero_add] using
    m.compare.positive_types m.heads

lemma Singular.rate (m : Singular s t u w) : effective t=effective w := by
  have e := congrArg (fun l => (l.map Prod.fst).sum) m.heads
  have g : Trunk.degree s+Trunk.degree t = Trunk.degree u+Trunk.degree w := by
    simpa [centres,centreType,Trunk.degree] using e
  have d := congrArg Multiset.card (packet_weights m.compare m.lit)
  rw [Multiset.card_add,Multiset.card_add] at d
  simp only [direct_total,(bare_parts m.es).1,(bare_parts m.es).2,
    (bare_parts m.eu).1,(bare_parts m.eu).2,Multiset.card_zero] at g
  unfold effective
  omega

lemma Singular.direct_size (m : Singular s t u w) : (direct t).card = (direct w).card := by
  have g := m.rate
  have n := congrArg Multiset.card m.children
  rw [Multiset.card_map,Multiset.card_map] at n
  unfold effective at g
  omega

lemma Singular.quiet (m : Singular s t u w) (h : positive t=0) : positive w=0 := by
  simpa only [h,Multiset.map_zero,eq_comm (a:=(0:Multiset Kind)),Multiset.map_eq_zero] using
    m.children

lemma Singular.direct_pair (m : Singular s t u w) (h : direct t=direct w) :
    directPair s t = directPair u w := by
  rw [directPair,directPair,(bare_parts m.es).1,(bare_parts m.eu).1,h]

lemma Singular.dark_monic (m : Singular s t u w)
    (h : direct t=direct w) (p : unpadded t=unpadded w) :
    (zeroRows s+zeroRows t).map N = (zeroRows u+zeroRows w).map N := by
  have k := padding_pair m.compare
  rw [m.direct_pair h,add_left_inj] at k
  have g := monic_rows m.compare
  rw [monic_part,monic_part,k,p,show unpadded s=0 by simp [unpadded,(bare_parts m.es).2],
    show unpadded u=0 by simp [unpadded,(bare_parts m.eu).2]] at g
  exact add_right_cancel g

lemma Singular.terminal_sum (m : Singular s t u w) :
    (zeroRows s).sum+(zeroRows t).sum + ((unpadded t).sum+direct t) =
    (zeroRows u).sum+(zeroRows w).sum + ((unpadded w).sum+direct w) := by
  have e := m.compare.tips
  simp only [terminals,tip_split,(bare_parts m.es).1,(bare_parts m.es).2,
    (bare_parts m.eu).1,(bare_parts m.eu).2,Multiset.map_zero,Multiset.sum_zero,
    zero_add,add_zero] at e
  unfold unpadded
  calc
    _ = (zeroRows s).sum + (direct t+((zeroRows t).sum+((positive t).map Prod.snd).sum)) := by
        ac_rfl
    _ = _ := by rw [e];ac_rfl

lemma Singular.child_sum (m : Singular s t u w) (d : direct t=direct w)
    (k : (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum) :
    (unpadded t).sum=(unpadded w).sum := by
  have e := m.terminal_sum
  rw [k,d,add_right_inj] at e
  exact add_right_cancel e

lemma Singular.finish (m : Singular s t u w) (d : zeroRows s+zeroRows t=zeroRows u+zeroRows w)
    (a : positive t=positive w) : allChildren s t=allChildren u w :=
  combine d (by rw [(bare_parts m.es).2,(bare_parts m.eu).2,a])

end D7.State
end

-- Original module D7.StateSingularEqual
/-!
# The singular case with equal original centre labels

The head intervals remove the ambiguity of the surviving direct
terminal list when neither centre has a positive child. Together
with the unmerged proportion argument this deals with all zero
children, including the case of two bare centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N form curve)

variable {s t u w : Side}

lemma Singular.labels (m : Singular s t u w) :
    ({Trunk.leaves s,Trunk.leaves t} : Row) = {Trunk.leaves u,Trunk.leaves w} := by
  have h := congrArg (Multiset.map Prod.snd) m.heads
  rw [centres,centres,Multiset.map_add,Multiset.map_add,Multiset.map_singleton,
    Multiset.map_singleton,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.singleton_add,Multiset.singleton_add] at h
  exact h

lemma Singular.labels_same (m : Singular s t u w) (k : Trunk.leaves s=Trunk.leaves t) :
    Trunk.leaves s=Trunk.leaves u ∧ Trunk.leaves s=Trunk.leaves w := by
  have l := m.labels
  rw [←k] at l
  have a : Trunk.leaves u ∈ ({Trunk.leaves s,Trunk.leaves s} : Row) := by rw [l];simp
  have b : Trunk.leaves w ∈ ({Trunk.leaves s,Trunk.leaves s} : Row) := by rw [l];simp
  exact ⟨by simpa using (show Trunk.leaves u=Trunk.leaves s by simpa using a).symm,
    by simpa using (show Trunk.leaves w=Trunk.leaves s by simpa using b).symm⟩

lemma span_form (a b : Row) : form curve (a+b) = form curve a + form curve b := by
  simp [form]

lemma Singular.span_sum (m : Singular s t u w)
    (k : spanCost (Trunk.leaves s) (zeroRows s).card + spanCost (Trunk.leaves t) (zeroRows t).card =
      spanCost (Trunk.leaves u) (zeroRows u).card + spanCost (Trunk.leaves w) (zeroRows w).card) :
    (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum := by
  have h := span_total m.compare m.lit
  unfold spanValue at h
  rw [add_add_add_comm,add_add_add_comm (form curve (zeroRows u).sum),k] at h
  apply RowRec.curve_injective
  rw [span_form,span_form]
  exact add_right_cancel h

lemma quiet_count {v : Side} (a : positive v=0) : (Trunk.children v).card=(zeroRows v).card := by
  rw [zero_child_count,zero_widths,a,Multiset.card_zero,add_zero]

lemma Singular.quiet_sum (m : Singular s t u w)
    (a : Trunk.leaves s=Trunk.leaves t) (p : positive t=0) :
    (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum := by
  obtain ⟨b,c⟩ := m.labels_same a
  have e : (Trunk.children s).card ::ₘ ({(Trunk.children t).card} : Row) =
      (Trunk.children u).card ::ₘ {(Trunk.children w).card} := branch_counts m.compare
  have g := congrArg (fun l => (l.map (spanCost (Trunk.leaves s))).sum) e
  apply m.span_sum
  rw [←a,←b,←c]
  simpa only [Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton,
    quiet_count (bare_parts m.es).2,quiet_count (bare_parts m.eu).2,
    quiet_count p,quiet_count (m.quiet p)] using g

lemma Singular.direct_quiet (m : Singular s t u w) (p : positive t=0)
    (k : (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum) :
    direct t=direct w := by
  have e := m.terminal_sum
  simp only [unpadded,p,m.quiet p,k,Multiset.map_zero,Multiset.sum_zero,zero_add, add_right_inj] at e
  exact e

theorem Singular.quiet_equal (m : Singular s t u w)
    (a : Trunk.leaves s=Trunk.leaves t) (p : positive t=0) : allChildren s t=allChildren u w := by
  obtain ⟨b,c⟩ := m.labels_same a
  have d := m.direct_quiet p (m.quiet_sum a p)
  have e := m.dark_monic d (by simp [unpadded,p,m.quiet p])
  exact m.finish (same_head_dark m.compare m.lit a b c e) (p.trans (m.quiet p).symm)

theorem quiet_equal_heads (m : Match s t u w) (h : bothLit s t)
    (hs : positive s=0) (ht : positive t=0) (d : Trunk.leaves s=Trunk.leaves t) :
    allChildren s t=allChildren u w := by
  have aux {s t : Side} (k : Match s t u w) (h : bothLit s t)
      (a : effective s=0) (b : positive t=0) (e : Trunk.leaves s=Trunk.leaves t) :
      allChildren s t=allChildren u w := by
    rcases singular_choice k h a (fun n => active_free k.right n b) with g|g
    · exact g.quiet_equal e b
    exact (g.quiet_equal e b).trans (add_comm _ _)
  by_cases a : effective s=0
  · exact aux m h a ht d
  by_cases b : effective t=0
  · exact (add_comm _ _).trans (aux (Zero.exchange_left m) ⟨h.2,h.1⟩ b hs d.symm)
  exact regular_recover m h (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b)

end D7.State
end

-- Original module D7.StateSingularProbe
/-!
# The first surviving factor in the singular case

The two trees have equal cleared first coefficients at every
nondegenerate point. The centre on the active side has at least two
children, so its direct row is already determined by the branching
test. No assignment of zero rows is used.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma Singular.count (m : Singular s t u w) : (positive t).card=(positive w).card := by
  simpa only [Multiset.card_map] using congrArg Multiset.card m.children

lemma Singular.bright (m : Singular s t u w) (k : positive t ≠ 0) : positive w ≠ 0 :=
  fun e => k (m.inverse.quiet e)

lemma Singular.active_direct (m : Singular s t u w) (k : positive t ≠ 0) :
    direct t = direct w := by
  have ht : 2 ≤ (Trunk.children t).card := by
    rw [zero_child_count,zero_widths]
    exact Nat.add_le_add (Multiset.card_pos.mpr m.dt) (Multiset.card_pos.mpr k)
  rcases branching_centres m.compare with ⟨_,e⟩|⟨_,e⟩
  · exact e.2 ht
  have h := (e.2 ht).trans (bare_parts m.eu).1
  have g := m.direct_size
  rw [h,Multiset.card_zero] at g
  exact h.trans (Multiset.card_eq_zero.mp g.symm).symm

lemma Singular.widths (m : Singular s t u w) :
    (unpadded t).map Multiset.card = (unpadded w).map Multiset.card := by
  have k := congrArg (Multiset.map Prod.fst) m.children
  simpa only [unpadded,Multiset.map_map,Function.comp_def,childType] using k

lemma Singular.weight (m : Singular s t u w) :
    lightCount t = lightCount w := by
  simpa only [unpadded,Multiset.map_map,Function.comp_def,lightCount]
    using congrArg Multiset.sum m.widths

lemma Singular.clear (m : Singular s t u w) {a b y : ℚ}
    (hy : y ≠ 0) (hy' : y ≠ 1) (hg : y*b-a ≠ 0) :
    litScale a b y t * nextFactor a b y s t = litScale a b y w * nextFactor a b y u w := by
  have e := next_coefficient a b y m.lit.1 m.lit.2 m.es
  rw [deformation_eq a b y m.compare,lit_count_eq m.compare m.lit,
      next_coefficient a b y m.right_lit.1 m.right_lit.2 m.eu,sideScale,sideScale] at e
  apply mul_left_cancel₀ hy
  have g : darkScale a b y s * darkScale a b y t =
      darkScale a b y u * darkScale a b y w := by
    rw [darkScale_product,darkScale_product,packet_weights m.compare m.lit]
  have k (v : Side) : darkScale a b y v ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ (sub_ne_zero.mpr hy'))
  apply mul_left_cancel₀ (mul_ne_zero (k u) (k w))
  calc
    _ = y*(darkScale a b y s*(litScale a b y t*darkScale a b y t)*nextFactor a b y s t) :=
      by rw [←g]; ring
    _ = _ := by rw [←e];ring

def reversedTerm (v : ℚ) (c : Row) : Uni :=
  (c.map fun i : ℕ => C v-X*C (i:ℚ)).prod

def nearProduct (a v : ℚ) (t : Side) : Uni :=
  ((unpadded t).map fun c => C (residue a c)-reversedTerm v c).prod

def nearNum (a v : ℚ) (s : Side) : Uni :=
  C ((v-a)*(a-resident s)) - (X-1)*C (singleLabels s:ℚ)

def farNum (a v : ℚ) (s : Side) : Uni :=
  C (v-a)*(C v-X*C (resident s)) - X*(X-1)*C (singleLabels s:ℚ)

def nearTest (a v : ℚ) (s t : Side) :=
  nearProduct a v t * (nearNum a v s*C (residue a (direct t)) -
    X^((positive t).card-1)*farNum a v s*reversedTerm v (direct t))

lemma reversed_eval (v : ℚ) {y : ℚ} (hy : y ≠ 0) (c : Row) :
    eval y (reversedTerm v c) = y^c.card*residue (v/y) c := by
  induction c using Multiset.induction_on with
  | empty => simp [reversedTerm,residue]
  | cons i c ih =>
    simp only [reversedTerm,residue,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,
      eval_X,eval_C,Multiset.card_cons,pow_succ] at *
    rw [ih]
    field_simp

lemma near_eval (a v : ℚ) {y : ℚ} (hy : y ≠ 0) (s t : Side) (k : positive t ≠ 0) :
    eval y (nearTest a v s t) = litScale a (v/y) y t*nextFactor a (v/y) y s t := by
  have e : eval y (nearProduct a v t) = litScale a (v/y) y t := by
    simp [nearProduct,unpadded,litScale,leadRow,Multiset.map_map,eval_multiset_prod,
      reversed_eval v hy]
  have f : eval y (nearNum a v s) = numerator a (v/y) y a s := by
    simp only [nearNum,numerator,correction,resident,eval_sub,eval_C,eval_mul,eval_X,eval_one]
    field_simp
    ring
  have g : eval y (farNum a v s) = y*numerator a (v/y) y (v/y) s := by
    simp only [farNum,numerator,correction,resident,eval_sub,eval_C,eval_mul,eval_X,eval_one]
    field_simp
    ring
  have p : y^effective t = y^((positive t).card-1)*y*y^(direct t).card := by
    rw [←pow_succ,Nat.sub_add_cancel (Multiset.card_pos.mpr k),←pow_add,effective,add_comm]
  rw [nearTest,eval_mul,e,eval_sub,eval_mul,eval_mul,eval_mul,eval_X_pow,f,g,
    reversed_eval v hy,eval_C,nextFactor,p]
  ring

lemma Singular.near (m : Singular s t u w) (k : positive t ≠ 0)
    {a v : ℚ} (hv : v ≠ a) : nearTest a v s t = nearTest a v u w := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℚ)).mono
  intro y hy
  have hi : 1 < y := hy
  have hn := (zero_lt_one.trans hi).ne'
  change eval y _ = eval y _
  rw [near_eval a v hn s t k,near_eval a v hn u w (m.bright k)]
  exact m.clear hn hi.ne' (by rw [mul_div_cancel₀ _ hn]; exact sub_ne_zero.mpr hv)

end D7.State
end

-- Original module D7.StateSingularLock
/-!
# A reciprocal polynomial for the singular row records

Put a = −1/k and let v = aY. For at least two positive children,
the surviving centre multiplier has degree one in Y. At k = 0 it
is Y−1. The remaining factors are ∏(1+kℓ)−Y^p.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def lens (c : Row) : Uni := (c.map fun i : ℕ => 1+X*C (i:ℚ)).prod
def disc (c : Row) : Bi := C (lens c)-X^c.card
def discs (l : Multiset Row) := (l.map disc).prod
def lockTerm (s : Side) : Bi :=
  (X-1) * C (1+X*C (resident s)) + C (X^2*C (singleLabels s:ℚ))

lemma reversed_zero (v : ℚ) (c : Row) : eval 0 (reversedTerm v c) = v^c.card := by
  simp [reversedTerm,eval_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma near_zero (a v : ℚ) (s t : Side) (h : 2 ≤ (positive t).card) :
    eval 0 (nearTest a v s t) = eval 0 (nearProduct a v t) *
      (((v-a)*(a-resident s) + (singleLabels s:ℚ))*residue a (direct t)) := by
  have hn : (positive t).card-1 ≠ 0 := by omega
  simp [nearTest,nearNum,hn]

lemma lens_eval (c : Row) {k a : ℚ} (ha : a*k = -1) :
    residue a c = a^c.card * eval k (lens c) := by
  induction c using Multiset.induction_on with
  | empty => simp [lens,residue]
  | cons i c ih =>
    rw [residue,Multiset.map_cons,Multiset.prod_cons,←residue,ih,lens,lens,
      Multiset.map_cons,Multiset.prod_cons,←lens,eval_mul,eval_add,eval_one,
      eval_mul,eval_X,eval_C,Multiset.card_cons,pow_succ]
    linear_combination -(i:ℚ)*a^c.card*eval k (lens c)*ha

lemma disc_eval (c : Row) {k a : ℚ} (ha : a*k = -1) (v : ℚ) :
    eval 0 (C (residue a c)-reversedTerm (a*v) c) =
      a^c.card * atPair k v (disc c) := by
  have h (q : Uni) : atPair k v (C q) = eval k q := eval₂_C _ _
  have e : atPair k v X = v := eval₂_X _ _
  rw [eval_sub,eval_C,reversed_zero,lens_eval c ha,disc,D7.HomRules.map_sub,
    D7.HomRules.map_pow,h,e,mul_pow,mul_sub]

lemma discs_eval (t : Side) {k a : ℚ} (ha : a*k = -1) (v : ℚ) :
    eval 0 (nearProduct a (a*v) t) =
      a^lightCount t * atPair k v (discs (unpadded t)) := by
  rw [nearProduct,eval_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,disc_eval _ ha,Multiset.prod_map_mul,
    product_powers,discs,map_multiset_prod,Multiset.map_map,unpadded,lightCount]

lemma lock_eval (s : Side) {k a : ℚ} (ha : a*k = -1) (v : ℚ) :
    (a*v-a)*(a-resident s)+(singleLabels s:ℚ) = a^2 * atPair k v (lockTerm s) := by
  have h (q : Uni) : atPair k v (C q) = eval k q := eval₂_C _ _
  have e : atPair k v X = v := eval₂_X _ _
  rw [lockTerm,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_one,e,
    h,h,eval_add,eval_one,eval_mul,eval_X,eval_C,eval_mul,eval_pow,eval_X,eval_C]
  linear_combination (-(a*v-a)*resident s + (1-a*k)*(singleLabels s:ℚ))*ha

variable {s t u w : Side}

lemma Singular.many_eq (m : Singular s t u w) (n : 2 ≤ (positive t).card) :
    discs (unpadded t)*lockTerm s = discs (unpadded w)*lockTerm u := by
  apply positive_ext
  intro k v hk hv
  let a := -k⁻¹
  have h : a*k = -1 := by simp [a,hk.ne']
  have ha : a < 0 := neg_neg_of_pos (inv_pos.mpr hk)
  have n' := n.trans_eq m.count
  have hv' : a*v ≠ a := by
    intro e
    have j := mul_left_cancel₀ ha.ne (e.trans (mul_one a).symm)
    exact hv.ne j.symm
  have e := congrArg (eval 0) (m.near (Multiset.card_pos.mp (by omega)) hv')
  rw [near_zero _ _ s t n,near_zero _ _ u w n',discs_eval t h,discs_eval w h,
    lock_eval s h,lock_eval u h,m.weight,m.active_direct (Multiset.card_pos.mp (by omega))] at e
  rw [D7.HomRules.map_mul,D7.HomRules.map_mul]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (lightCount w) ha.ne)
    (mul_ne_zero (pow_ne_zero 2 ha.ne) (residue_ne ha (direct w))))
  linear_combination e

end D7.State
end

-- Original module D7.StateDiscPrime
/-!
# Separating the linear centre multiplier

A prime over a primitive root of order p cannot divide the centre
multiplier when p exceeds one. For a singleton the whole factor is
linear; substituting its root leaves a nonzero linear coefficient.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def lensPoint (ζ : Closure) : Bi →+* Closure :=
  eval₂RingHom ((algebraMap ℚ Closure).comp (evalRingHom 0)) ζ

lemma lens_value (ζ : Closure) (p : Uni) :
    lensPoint ζ (C p) = algebraMap ℚ Closure (eval 0 p) := eval₂_C _ _

lemma lens_zero (c : Row) : eval 0 (lens c)=1 := by
  simp [lens,eval_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma lens_same {c d : Row} (hc : c.card=d.card) (e : lens c = lens d) : c=d := by
  apply terminal_injective
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro a ha
  change eval a _ = eval a _
  have h : a*(-a⁻¹)= -1 := by simp [(show 0 < a from ha).ne']
  rw [terminal_eval,terminal_eval,lens_eval _ h,lens_eval _ h,e,hc]

lemma disc_point (c : Row) (ζ : Closure) :
    lensPoint ζ (disc c) = 0 ↔ ζ^c.card=1 := by
  have e : lensPoint ζ X = ζ := eval₂_X _ _
  rw [disc,D7.HomRules.map_sub,lens_value,lens_zero,D7.HomRules.map_one,
    D7.HomRules.map_pow,e,sub_eq_zero,eq_comm]

lemma lock_point (s : Side) (ζ : Closure) :
    lensPoint ζ (lockTerm s) = ζ-1 := by
  have e : lensPoint ζ X = ζ := eval₂_X _ _
  rw [lockTerm,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_one,e,
    lens_value,lens_value]
  simp

lemma disc_nonzero (c : Row) (hc : 0<c.card) : disc c ≠ 0 := by
  intro he
  have h := (disc_point c 0).mp (by rw [he,map_zero])
  exact zero_ne_one ((zero_pow hc.ne').symm.trans h)

lemma lens_prime {q : Bi} (ζ : Closure) (h : q ≠ 0) (e : lensPoint ζ q=0) :
    ∃ f : Bi, Prime f ∧ f ∣ q ∧ lensPoint ζ f=0 := by
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ a ha => exact ((ha.map (lensPoint ζ)).ne_zero e).elim
  | h₃ a f ha hf ih =>
    rw [D7.HomRules.map_mul,mul_eq_zero] at e
    rcases e with i|i
    · exact ⟨f,hf,dvd_mul_right _ _,i⟩
    obtain ⟨p,hp,hd,ge⟩ := ih ha i
    exact ⟨p,hp,hd.trans (dvd_mul_left _ _),ge⟩

lemma disc_divisor {f : Bi} {c : Row} {ζ : Closure} (hc : 0<c.card)
    (hf : lensPoint ζ f=0) (hd : f ∣ disc c) : 0 < f.natDegree := by
  apply Nat.pos_of_ne_zero
  intro e
  have g := eq_C_of_natDegree_eq_zero e
  rw [g,lens_value,map_eq_zero_iff _ (algebraMap ℚ Closure).injective] at hf
  have a : atPair 0 0 f = 0 := by rw [g];exact (eval₂_C _ _).trans hf
  obtain ⟨w,hw⟩ := hd
  have k := congrArg (atPair 0 0) hw
  have b : atPair 0 0 X = 0 := eval₂_X _ _
  have l (p : Uni) : atPair 0 0 (C p) = eval 0 p := eval₂_C _ _
  rw [disc,D7.HomRules.map_sub,l,lens_zero,D7.HomRules.map_pow,b,zero_pow hc.ne',
    D7.HomRules.map_mul,a,zero_mul,sub_zero] at k
  exact one_ne_zero k

lemma singleton_lock {c : Row} (h : validRow c) (hc : c.card=1) (s : Side) :
    ¬ disc c ∣ lockTerm s := by
  intro e
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp hc
  have ne : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h.2 i (by simp)).ne'
  have ex : eval (lens {i}) (lockTerm s) = 0 := by
    obtain ⟨w,hw⟩ := e
    rw [hw,eval_mul,disc,eval_sub,eval_C,eval_X_pow,hc,pow_one,sub_self,zero_mul]
  rw [lockTerm,eval_add,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_C,
    lens,Multiset.map_singleton,Multiset.prod_singleton,add_sub_cancel_left] at ex
  have a := congrArg (fun p : Uni => p.coeff 1) ex
  rw [coeff_add,mul_assoc X,coeff_X_mul _ 0,coeff_X_pow_mul',
    ite_eq_right (by decide : ¬2≤1),coeff_zero,add_zero,coeff_zero_eq_eval_zero] at a
  exact ne (by simpa using a)

lemma disc_prime_lock {c : Row} (h : validRow c) {f : Bi} {ζ : Closure}
    (hp : IsPrimitiveRoot ζ c.card) (hf : Prime f) (hd : f ∣ disc c)
    (he : lensPoint ζ f=0) (s : Side) : ¬f ∣ lockTerm s := by
  intro e
  have g : lensPoint ζ (lockTerm s)=0 := by
    obtain ⟨q,hq⟩ := e
    rw [hq,D7.HomRules.map_mul,he,zero_mul]
  rw [lock_point,sub_eq_zero] at g
  have n : c.card=1 := by
    have hn := h.1
    by_contra hh
    exact hp.pow_ne_one_of_pos_of_lt (show (1:ℕ) ≠ 0 from one_ne_zero) (by omega) (by rw [pow_one,g])
  have m := (prime_X_sub_C (lens c)).irreducible
  have hv : f ∣ X-C (lens c) := by
    rw [disc,n,pow_one] at hd
    exact (dvd_sub_comm (a:=f)).mp hd
  have gg := hf.irreducible.dvd_symm m hv
  apply singleton_lock h n s
  rw [disc,n,pow_one]
  obtain ⟨w,hw⟩ := gg.trans e
  exact ⟨-w,by rw [hw];ring⟩

end D7.State
end

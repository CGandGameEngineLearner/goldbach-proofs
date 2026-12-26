import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroSplitData

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroSplitRecover
/-!
# Recovery from a residual sum

The coefficient field is ℚ(Z), and Y is transcendental over it.
The centre term is polynomial in Y. Within each zero-child size the
coefficients lie in ℚ(Z), where the known curve reads the label counts.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

abbrev LabelField := RatY ℚ
abbrev JointField := RatY LabelField
def formalZ : LabelField := varY ℚ
def formalY : JointField := varY LabelField
def labelZ : JointField := constY formalZ
def formalA : JointField := tilt formalZ

lemma label_char_zero : CharZero LabelField := by
  constructor
  intro m n h
  apply Nat.cast_injective (R:=R)
  apply embedY_inj ℚ
  rw [map_natCast,map_natCast]
  exact h

lemma formalZ_ne : formalZ ≠ 1 := varY_ne_one ℚ

lemma label_injective : Function.Injective (labelSum formalZ) := by
  have e (c : Row) : labelSum formalZ c = embedY ℚ (RowRec.form RowRec.curve c) := by
    simp [formalZ, labelSum,RowRec.form,RowRec.curve,varY,map_multiset_sum,Function.comp_def]
  intro a b h
  rw [e,e] at h
  exact RowRec.curve_injective (embedY_inj ℚ h)

lemma label_lift (c : Row) : labelSum labelZ c = constY (labelSum formalZ c) := by
  simp [labelSum, labelZ, constY, map_multiset_sum]

def neighbourPoly (m : Multiset Kind) : Polynomial LabelField :=
  (m.map fun k => X^k.1 * C (formalZ^k.2)).sum

lemma neighbour_lift (s : Trunk.Side) :
    centreSum formalY labelZ s = embedY LabelField (neighbourPoly (neighbours s)) := by
  rw [centre_value]
  simp [typeValue,neighbourPoly,formalY,varY,labelZ,constY,map_multiset_sum]

def labelsAt (m : Multiset Kind) (d : ℕ) := (m.filter fun k => d=k.1).map Prod.snd

lemma coefficient_labels (m : Multiset Kind) (d : ℕ) :
    (neighbourPoly m).coeff d = labelSum formalZ (labelsAt m d) := by
  induction m using Multiset.induction_on with
  | empty => simp [neighbourPoly,labelSum,labelsAt]
  | cons k m ih =>
    rw [neighbourPoly,Multiset.map_cons,Multiset.sum_cons,coeff_add,← neighbourPoly,ih,
      coeff_mul_C,coeff_X_pow]
    by_cases h : d=k.1 <;> simp [labelsAt,labelSum,h]

lemma labels_count (m : Multiset Kind) (d h : ℕ) :
    (labelsAt m d).count h = m.count (d,h) := by
  induction m using Multiset.induction_on with
  | empty => simp [labelsAt]
  | cons k m ih =>
    obtain ⟨i,j⟩ := k
    rw [Multiset.count_cons]
    by_cases e : d=i
    · subst i
      simp [labelsAt] at ih ⊢
      rw [Multiset.count_cons,ih]
    simp [labelsAt,e] at ih ⊢
    exact ih

lemma neighbour_injective : Function.Injective neighbourPoly := by
  intro m n h
  apply Multiset.ext'
  rintro ⟨d,k⟩
  have e := congrArg (fun p : Polynomial LabelField => p.coeff d) h
  rw [coefficient_labels,coefficient_labels] at e
  rw [← labels_count,← labels_count,label_injective e]

def formalD (s : Trunk.Side) := residualSum formalY labelZ formalA s

lemma split_denominators {s u : Trunk.Side} (same : widths s = widths u)
    (h : formalD s = formalD u) :
    neighbourPoly (neighbours s) = neighbourPoly (neighbours u) ∧
    ∀ p ∈ (widths s).toFinset, labelSum formalZ (bucket s p) = labelSum formalZ (bucket u p) := by
  let S := (widths s).toFinset
  let c := fun p => labelSum formalZ (bucket s p) - labelSum formalZ (bucket u p)
  have pos : ∀ p ∈ S, 0<p := fun p hp => widths_positive s p (Multiset.mem_toFinset.mp hp)
  have hs : ∀ p ∈ widths s, p ∈ S := fun _ hp => Multiset.mem_toFinset.mpr hp
  have hu : ∀ p ∈ widths u, p ∈ S := by rw [← same]; exact hs
  rw [formalD,formalD,residualSum,residualSum,neighbour_lift,neighbour_lift,
    bucket_sum labelZ s S _ hs, bucket_sum labelZ u S _ hu] at h
  have e : embedY LabelField (neighbourPoly (neighbours s) - neighbourPoly (neighbours u)) =
      ∑ p ∈ S, gap (varY LabelField) (tilt formalZ) p * constY (c p) := by
    rw [map_sub]
    have k (p : ℕ) : constY (c p) = labelSum labelZ (bucket s p) - labelSum labelZ (bucket u p) := by
      rw [label_lift,label_lift]
      simp [c,constY]
    simp only [k,mul_sub,Finset.sum_sub_distrib,← show formalY=varY LabelField from rfl,
      ← show formalA=tilt formalZ from rfl]
    linear_combination h
  obtain ⟨he,hc⟩ := gap_unique c formalZ_ne pos e
  exact ⟨sub_eq_zero.mp he,fun p hp => sub_eq_zero.mp (hc p hp)⟩

theorem side_from_residual {s u : Trunk.Side} (same : widths s = widths u)
    (h : formalD s = formalD u) : SideData s u := by
  obtain ⟨a,b⟩ := split_denominators same h
  refine ⟨neighbour_injective a,?_⟩
  intro p
  by_cases hp : p ∈ widths s
  · exact label_injective (b p (Multiset.mem_toFinset.mpr hp))
  have hq : p ∉ widths u := same ▸ hp
  rw [bucket_empty hp,bucket_empty hq]

end D7.Zero
end

-- Original module D7.ZeroSplitFirst
/-!
# Splitting aggregates on distinguishable sides

The sole inputs beyond the ordinary cut-table comparison are the
oriented weighted zero forest and the combined aggregates. If there
are no positive children the terminal-neighbour total follows from
the same grouped data and the original type profile.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

def DistinctSides (s t : Trunk.Side) := degree s ≠ degree t ∨ widths s ≠ widths t

lemma align_from_double (m : Trunk.Match s t u v) (h : nu s t = 2) :
    Aligned s t u v ∨ Aligned s t v u := by
  obtain ⟨a,b,c,d⟩ := m.both_bare h
  rcases m.double h with ⟨e,f,g,k⟩|⟨e,f,g,k⟩
  · exact .inl ⟨⟨a,b⟩,⟨c,d⟩,e,f,g,k⟩
  exact .inr ⟨⟨a,b⟩,⟨d,c⟩,e,f,g,k⟩

lemma formal_distinct (ne : DistinctSides s t) :
    centreW formalY formalA s t ≠ centreW formalY formalA t s := by
  let _ := label_char_zero
  intro h
  obtain ⟨a,b⟩ := (centre_equal_iff formalZ_ne s t).mp h
  exact ne.elim (fun e => e a) (fun e => e b)

theorem first_split (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (ne : DistinctSides s t) (rows : Combined s t u v)
    (heads : centreSum formalY labelZ s + centreSum formalY labelZ t =
      centreSum formalY labelZ u + centreSum formalY labelZ v) :
    SideData s u ∧ SideData t v := by
  obtain ⟨a,b⟩ := residual_eq_of_total formalY labelZ formalA m e
    (varY_ne _) (varY_ne_one _) (tilt_condition formalZ_ne) (formal_shares formalZ)
    heads (combined_rows labelZ rows) (formal_distinct ne)
  exact ⟨side_from_residual e.sizesA a,side_from_residual e.sizesB b⟩

theorem split_asymmetric (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (ne : DistinctSides s t) (rows : Combined s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    SideData s u ∧ SideData t v :=
  first_split m e ne rows (neighbours_total _ _ heads)

lemma no_lit_sum {K : Type} [Field K] (y z : K) (h : positive s = 0) :
    commonSum y z s = rowWeight z (fun _ => 1) s + centreSum y z s := by
  have he : tips s = (zeroRows s).sum := by
    rw [tips_eq,← split_children,h,add_zero,Multiset.map_map]
    simp
  have all (A : Multiset Row) : (A.map (labelSum z)).sum = labelSum z A.sum := by
    induction A using Multiset.induction_on with
    | empty => simp [labelSum]
    | cons a A ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,label_sum_add]
  rw [commonSum,centreSum,rowWeight]
  unfold baseSum
  rw [Multiset.sum_map_add]
  have k := all (s.map row)
  rw [Multiset.map_map] at k
  change _ = labelSum z (tips s) at k
  rw [he] at k
  simp only [one_mul]
  exact congrArg (· + (s.map (posMark y z)).sum) (k.trans (all _).symm)

lemma aligned_centres (e : Aligned s t u v) : centres s t = centres u v := by
  have a : centreType s = centreType u := Prod.ext e.headA (e.left.1.trans e.right.1.symm)
  have b : centreType t = centreType v := Prod.ext e.headB (e.left.2.trans e.right.2.symm)
  rw [centres,centres,a,b]

lemma no_lit_transfer (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : positive s + positive t = 0) : positive u = 0 ∧ positive v = 0 := by
  have hp := m.positive_types (aligned_centres e)
  rw [h,Multiset.map_zero] at hp
  have eq := Multiset.map_eq_zero.mp hp.symm
  simpa using eq

lemma no_lit_heads {K : Type} [Field K] (y z : K) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) (rows : Combined s t u v) (h : positive s + positive t = 0) :
    centreSum y z s + centreSum y z t = centreSum y z u + centreSum y z v := by
  obtain ⟨a,b⟩ : positive s = 0 ∧ positive t = 0 := by simpa using h
  obtain ⟨c,d⟩ := no_lit_transfer m e h
  have he := congrArg (typeSum y z) m.types
  rw [type_sum_add,type_sum_add,common_profile y z e.left.1,common_profile y z e.left.2,
    common_profile y z e.right.1,common_profile y z e.right.2,
    no_lit_sum y z a,no_lit_sum y z b,no_lit_sum y z c,no_lit_sum y z d] at he
  linear_combination he - combined_rows z rows (fun _ => 1)

lemma direct_of_data (h : SideData s u) (hs : positive s = 0) (hu : positive u = 0) :
    direct s = direct u := by
  have e := h.1
  rw [neighbours_parts,neighbours_parts,hs,hu,Multiset.map_zero,add_zero,add_zero] at e
  exact Multiset.map_injective tipType_inj e

/-- Form of the result directly usable by the zero-row recovery:
the two direct terminal lists and the two size-by-size row sums. -/
theorem split_no_positive (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (ne : DistinctSides s t) (rows : Combined s t u v)
    (h : positive s + positive t = 0) :
    direct s = direct u ∧ direct t = direct v ∧
      (∀ p, (RowRec.group (zeroRows s) p).sum = (RowRec.group (zeroRows u) p).sum) ∧
      (∀ p, (RowRec.group (zeroRows t) p).sum = (RowRec.group (zeroRows v) p).sum) := by
  obtain ⟨a,b⟩ : positive s = 0 ∧ positive t = 0 := by simpa using h
  obtain ⟨c,d⟩ := no_lit_transfer m e h
  obtain ⟨l,r⟩ := first_split m e ne rows (no_lit_heads _ _ m e rows h)
  exact ⟨direct_of_data l a c,direct_of_data r b d,l.2,r.2⟩

end D7.Zero
end

-- Original module D7.ZeroSquareCalc
/-!
# Two coefficients of products of ordinary-state factors

The slope and twice the quadratic logarithmic coefficient add under
multiplication. Polynomial identities below define the normalization
without dividing by a vanishing constant.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] {f g : Polynomial K}

lemma zero_product_coeff (f g : Polynomial K) : (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [coeff_zero_eq_eval_zero,eval_mul]

lemma one_product_coeff (f g : Polynomial K) :
    (f*g).coeff 1 = f.coeff 0*g.coeff 1 + f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_succ,Finset.sum_cons,Finset.sum_map,
    Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  rfl

lemma two_product_coeff (f g : Polynomial K) :
    (f*g).coeff 2 = f.coeff 0*g.coeff 2 + (f.coeff 1*g.coeff 1 + f.coeff 2*g.coeff 0) := by
  rw [coeff_mul,Finset.Nat.antidiagonal_succ,Finset.sum_cons,Finset.sum_map,
    Finset.Nat.antidiagonal_succ,Finset.sum_cons,Finset.sum_map,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  rfl

structure TwoTerms (f : Polynomial K) (b l q : K) : Prop where
  base : f.coeff 0 = b
  slope : f.coeff 1 = b*l
  twice : 2 * f.coeff 2 = b*(l^2+q)

structure SameTwo (f g : Polynomial K) : Prop where
  base : f.coeff 0 = g.coeff 0
  slope : f.coeff 1 = g.coeff 1
  quad : f.coeff 2 = g.coeff 2

lemma SameTwo.refl (f : Polynomial K) : SameTwo f f := ⟨rfl,rfl,rfl⟩

lemma SameTwo.mul {p q : Polynomial K} (h : SameTwo f g) (k : SameTwo p q) :
    SameTwo (f*p) (g*q) := by
  constructor <;> simp only [zero_product_coeff,one_product_coeff,two_product_coeff,
    h.base,h.slope,h.quad,k.base,k.slope,k.quad]

lemma TwoTerms.compare [CharZero K] {b l q : K} (hf : TwoTerms f b l q) (hg : TwoTerms g b l q) :
    SameTwo f g := by
  refine ⟨hf.base.trans hg.base.symm,hf.slope.trans hg.slope.symm,?_⟩
  exact mul_left_cancel₀ two_ne_zero (hf.twice.trans hg.twice.symm)

lemma TwoTerms.mul {b c l m q r : K} (hf : TwoTerms f b l q) (hg : TwoTerms g c m r) :
    TwoTerms (f*g) (b*c) (l+m) (q+r) := by
  constructor
  · rw [zero_product_coeff,hf.base,hg.base]
  · rw [one_product_coeff,hf.base,hg.base,hf.slope,hg.slope]
    ring
  rw [two_product_coeff,hf.base,hg.base,hf.slope,hg.slope]
  linear_combination c*hf.twice + b*hg.twice

lemma two_terms_prod {α : Type} {p : α → Polynomial K} {b l q : α → K}
    (M : Multiset α) (h : ∀ i ∈ M, TwoTerms (p i) (b i) (l i) (q i)) :
    TwoTerms (M.map p).prod (M.map b).prod (M.map l).sum (M.map q).sum := by
  induction M using Multiset.induction_on with
  | empty => constructor <;> simp [coeff_one]
  | cons i M ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul
      (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

def terminalSeries (y z : K) (c : Row) :=
  (c.map fun i => C y + X*C (z^i)).prod

lemma linear_terms {y : K} (hy : y ≠ 0) (v : K) :
    TwoTerms (C y + X*C v) y (y⁻¹*v) (-(y⁻¹)^2 * v^2) := by
  constructor
  · simp
  · simp [mul_inv_cancel_left₀ hy]
  · have h : (C y + X*C v).coeff 2 = (0:K) := by simp
    rw [h]
    ring

lemma terminals_two {y : K} (hy : y ≠ 0) (z : K) (c : Row) :
    TwoTerms (terminalSeries y z c) (y^c.card) (y⁻¹*labelSum z c)
      (-(y⁻¹)^2 * labelSum (z^2) c) := by
  have h := two_terms_prod (p:=fun i => C y + X*C (z^i))
    (b:=fun _ => y) (l:=fun i => y⁻¹*z^i) (q:=fun i => -(y⁻¹)^2*(z^i)^2)
    c (fun i _ => linear_terms hy (z^i))
  have e (i : ℕ) : (z^i)^2=(z^2)^i := by rw [← pow_mul,← pow_mul,mul_comm]
  simpa only [terminalSeries,Multiset.map_const',Multiset.prod_replicate,
    Multiset.sum_map_mul_left,e,labelSum] using h

end D7.Zero
end

-- Original module D7.ZeroSquareRows
/-!
# What the quadratic row data determine

Within a fixed size the available functions are one, L(Z), L(Z²)
and L(Z)². The first two linear sums are obtained from the terminal
multiset at that size. Only the last sum is an additional input.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (z : K)

def squareTotal (A : Multiset Row) (p : ℕ) :=
  ((RowRec.group A p).map fun c => labelSum z c ^ 2).sum

structure RowStats (A B : Multiset Row) : Prop where
  positive : ∀ c ∈ A, 0 < c.card
  sizes : RowRec.profile A = RowRec.profile B
  rows : ∀ p, (RowRec.group A p).sum = (RowRec.group B p).sum
  squares : ∀ p, squareTotal z A p = squareTotal z B p

def QuadraticRow (f : Row → K) : Prop :=
  ∀ p, ∃ a b c d : K, ∀ m : Row, m.card = p →
    f m = a + b * labelSum z m + c * labelSum (z^2) m + d * labelSum z m ^ 2

lemma grouped_values (A : Multiset Row) (S : Finset ℕ) (f : Row → K)
    (hs : ∀ i ∈ A, i.card ∈ S) :
    (A.map f).sum = ∑ p ∈ S, ((RowRec.group A p).map f).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [RowRec.group]
  | cons i A ih =>
    have e (p : ℕ) : ((RowRec.group (i ::ₘ A) p).map f).sum =
        (if p=i.card then f i else 0) + ((RowRec.group A p).map f).sum := by
      by_cases h : p=i.card <;> simp [RowRec.group,h]
    have hi := hs i (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons,Multiset.sum_cons,ih (fun j hj => hs j (Multiset.mem_cons_of_mem hj))]
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',hi,ite_true]

lemma label_total (A : Multiset Row) : (A.map (labelSum z)).sum = labelSum z A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [labelSum]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,label_sum_add]

lemma row_series_total (A : Multiset Row) (p : ℕ) (a b c d : K) :
    ((RowRec.group A p).map fun m =>
      a + b * labelSum z m + c * labelSum (z^2) m + d * labelSum z m ^ 2).sum =
    (RowRec.profile A).count p • a + b * labelSum z (RowRec.group A p).sum +
      c * labelSum (z^2) (RowRec.group A p).sum + d * squareTotal z A p := by
  simp only [Multiset.sum_map_add,Multiset.sum_map_mul_left,Multiset.map_const',
    Multiset.sum_replicate,RowRec.group_card,label_total,squareTotal]

variable {z} {A B : Multiset Row}

lemma stats_group (h : RowStats z A B) {f : Row → K} (hf : QuadraticRow z f) (p : ℕ) :
    ((RowRec.group A p).map f).sum = ((RowRec.group B p).map f).sum := by
  obtain ⟨a,b,c,d,hf⟩ := hf p
  have k (U : Multiset Row) : (RowRec.group U p).map f =
      (RowRec.group U p).map fun m =>
        a + b * labelSum z m + c * labelSum (z^2) m + d * labelSum z m ^ 2 := by
    apply Multiset.map_congr rfl
    intro m hm
    exact hf m (Multiset.mem_filter.mp hm).2.symm
  rw [k,k,row_series_total,row_series_total,h.sizes,h.rows,h.squares]

lemma stats_sum (h : RowStats z A B) {f : Row → K} (hf : QuadraticRow z f) :
    (A.map f).sum = (B.map f).sum := by
  let S := (RowRec.profile A).toFinset
  have ha : ∀ i ∈ A, i.card ∈ S := fun i hi =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  have hb : ∀ i ∈ B, i.card ∈ S := by
    unfold S
    rw [h.sizes]
    exact fun i hi => Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  rw [grouped_values A S f ha,grouped_values B S f hb]
  exact Finset.sum_congr rfl fun p _ => stats_group h hf p

lemma stats_pos (h : RowStats z A B) : ∀ c ∈ B, 0 < c.card := by
  intro c hc
  have he : c.card ∈ RowRec.profile B := Multiset.mem_map.mpr ⟨c,hc,rfl⟩
  rw [←h.sizes] at he
  obtain ⟨d,hd,e⟩ := Multiset.mem_map.mp he
  exact e ▸ h.positive d hd

lemma stats_prod [CharZero K] (h : RowStats z A B)
    {f : Row → Polynomial K} {b : ℕ → K} {l q : Row → K}
    (hl : QuadraticRow z l) (hq : QuadraticRow z q)
    (he : ∀ i : Row, 0 < i.card → TwoTerms (f i) (b i.card) (l i) (q i)) :
    SameTwo (A.map f).prod (B.map f).prod := by
  have hb : A.map (fun c => b c.card) = B.map fun c => b c.card := by
    simpa only [RowRec.profile,Multiset.map_map,Function.comp_def] using congrArg (Multiset.map b) h.sizes
  have u := two_terms_prod A (b:=fun c => b c.card) (fun i hi => he i (h.positive i hi))
  have v := two_terms_prod B (b:=fun c => b c.card) (fun i hi => he i (stats_pos h i hi))
  rw [hb,stats_sum h hl,stats_sum h hq] at u
  exact u.compare v

end D7.Zero
end

-- Original module D7.ZeroSquareMixture
/-!
# Two terms of a linear combination of terminal products

The coefficients f and g below may be arbitrary polynomials depending
on the size. This covers all three entries of an actual zero child.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (y z : K) (f g : ℕ → Polynomial K)

def mixture (m : Row) :=
  f m.card * terminalSeries 1 z m + g m.card * terminalSeries y z m

def mixBase (p : ℕ) := (f p).coeff 0 + (g p).coeff 0 * y^p
def mixA (p : ℕ) := (f p).coeff 1 + (g p).coeff 1 * y^p
def mixB (p : ℕ) := (f p).coeff 0 + (g p).coeff 0 * y^p * y⁻¹
def mixC (p : ℕ) := 2*((f p).coeff 2 + (g p).coeff 2 * y^p)
def mixD (p : ℕ) := 2*((f p).coeff 1 + (g p).coeff 1 * y^p * y⁻¹)
def mixE (p : ℕ) := (f p).coeff 0 + (g p).coeff 0 * y^p * (y⁻¹)^2

def mixFirst (m : Row) :=
  (mixA y f g m.card + mixB y f g m.card * labelSum z m) / mixBase y f g m.card

def mixSecond (m : Row) :=
  (mixC y f g m.card + mixD y f g m.card * labelSum z m +
    mixE y f g m.card * (labelSum z m^2 - labelSum (z^2) m)) /
      mixBase y f g m.card - mixFirst y z f g m ^ 2

lemma mix_first_row : QuadraticRow z (mixFirst y z f g) := by
  intro p
  refine ⟨mixA y f g p / mixBase y f g p,mixB y f g p / mixBase y f g p,0,0,?_⟩
  intro m hm
  rw [mixFirst,hm]
  ring

lemma mix_second_row : QuadraticRow z (mixSecond y z f g) := by
  intro p
  let b := (mixBase y f g p)⁻¹
  let c := mixA y f g p * b
  let d := mixB y f g p * b
  refine ⟨mixC y f g p*b - c^2, mixD y f g p*b - 2*c*d,
    -(mixE y f g p*b), mixE y f g p*b - d^2,?_⟩
  intro m hm
  rw [mixSecond,mixFirst,hm]
  unfold c d b
  ring

lemma terms_at_one (z : K) (m : Row) :
    TwoTerms (terminalSeries 1 z m) 1 (labelSum z m) (-labelSum (z^2) m) := by
  simpa using terminals_two (y:=1) one_ne_zero z m

lemma mixture_zero (hy : y ≠ 0) (m : Row) :
    (mixture y z f g m).coeff 0 = mixBase y f g m.card := by
  rw [mixture,coeff_add,zero_product_coeff,zero_product_coeff,(terminals_two hy z m).base,
    (terms_at_one z m).base,mul_one]
  rfl

lemma mixture_one (hy : y ≠ 0) (m : Row) :
    (mixture y z f g m).coeff 1 = mixA y f g m.card + mixB y f g m.card * labelSum z m := by
  rw [mixture,coeff_add,one_product_coeff,one_product_coeff,(terminals_two hy z m).base,
    (terms_at_one z m).base,(terminals_two hy z m).slope,(terms_at_one z m).slope,mixA,mixB]
  ring

lemma mixture_two (hy : y ≠ 0) (m : Row) :
    2 * (mixture y z f g m).coeff 2 = mixC y f g m.card + mixD y f g m.card * labelSum z m +
      mixE y f g m.card * (labelSum z m^2 - labelSum (z^2) m) := by
  rw [mixture,coeff_add,two_product_coeff,two_product_coeff,(terminals_two hy z m).base,
    (terms_at_one z m).base,(terminals_two hy z m).slope,(terms_at_one z m).slope,mixC,mixD,mixE]
  linear_combination (f m.card).coeff 0 * (terms_at_one z m).twice +
    (g m.card).coeff 0 * (terminals_two hy z m).twice

lemma terms_mixture (hy : y ≠ 0) (m : Row) (hn : mixBase y f g m.card ≠ 0) :
    TwoTerms (mixture y z f g m) (mixBase y f g m.card) (mixFirst y z f g m) (mixSecond y z f g m) := by
  refine ⟨mixture_zero y z f g hy m,?_,?_⟩
  · rw [mixFirst,mul_div_cancel₀ _ hn,mixture_one y z f g hy]
  rw [mixSecond,add_sub_cancel,mul_div_cancel₀ _ hn,mixture_two y z f g hy]

theorem compare_mixture [CharZero K] {A B : Multiset Row} (h : RowStats z A B)
    (hy : y ≠ 0) (hn : ∀ p, 0 < p → mixBase y f g p ≠ 0) :
    SameTwo (A.map (mixture y z f g)).prod (B.map (mixture y z f g)).prod :=
  stats_prod h (mix_first_row y z f g) (mix_second_row y z f g)
    (fun m hm => terms_mixture y z f g hy m (hn _ hm))

end D7.Zero
end

-- Original module D7.ZeroSquareSide
/-!
# Three polynomial entries of a bare centre

Each zero row contributes the mixture for its state. The other
branches give a common terminal product and ordinary type factors.
Both are kept over the polynomial ring throughout this calculation.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (y z a : K)

def mixLeft (i : Fin 3) (p : ℕ) : Polynomial K :=
  ![1+X*C (y^p), C y*(1+X*C (y^p)), C y+X*C (y^p)] i

def mixRight (i : Fin 3) (_ : ℕ) : Polynomial K :=
  ![(1+X)*C a,(1+X)*C a,-(C y+X)] i

def brightFactor (i : Fin 3) (k : Kind) : Polynomial K :=
  ![1+X*C (y^k.1*z^k.2), C y*(1+X*C (y^k.1*z^k.2)), C y+X*C (y^k.1*z^k.2)] i

def brightLabels (s : Trunk.Side) := ((s.filter fun b => label b ≠ 0).map row).sum

def brightPart (s : Trunk.Side) (i : Fin 3) :=
  terminalSeries 1 z (brightLabels s) * ((neighbours s).map (brightFactor y z i)).prod

def darkPart (A : Multiset Row) (i : Fin 3) :=
  (A.map (mixture y z (mixLeft y i) (mixRight y a i))).prod

def statePoly (s : Trunk.Side) :=
  State.upperThree X X (C y) (C z) ((1+X)*C a) s

lemma terminal_series_add (u v : Row) :
    terminalSeries y z (u+v) = terminalSeries y z u * terminalSeries y z v := by
  simp [terminalSeries]

lemma regular_series (m : Row) :
    State.terminalProd X (C z) m = terminalSeries 1 z m := by
  simp [State.terminalProd,terminalSeries]

lemma dark_series (m : Row) :
    State.starProd X (C y) (C z) m = terminalSeries y z m := by
  simp [State.starProd,terminalSeries]

lemma dark_mixture {b : Limb} (hb : b ≠ 0) (hl : label b = 0) (i : Fin 3) :
    State.message X X (C y) (C z) ((1+X)*C a) 2 b i =
      mixture y z (mixLeft y i) (mixRight y a i) (row b) := by
  obtain ⟨h,k,l⟩ := State.three_below X X (C y) (C z) ((1+X)*C a) b
  rw [State.three_limb _ _ _ _ _ hb]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [State.transfer,h,k,l,hl,mixture,mixLeft,mixRight,regular_series,dark_series] <;> ring

lemma bright_mixture {b : Limb} (hl : label b ≠ 0) (i : Fin 3) :
    State.message X X (C y) (C z) ((1+X)*C a) 2 b i =
      terminalSeries 1 z (row b) * brightFactor y z i (childType (tag b)) := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [label])
  obtain ⟨h,k,l⟩ := State.three_below X X (C y) (C z) ((1+X)*C a) b
  rw [State.three_limb _ _ _ _ _ hb]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [State.transfer,h,k,l,zero_pow hl,regular_series,brightFactor,tag,childType] <;> ring

lemma state_formula {s : Trunk.Side} (hs : leaves s = 0) (i : Fin 3) :
    statePoly y z a s i = brightPart y z s i * darkPart y z a (zeroRows s) i := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [statePoly,State.upperThree,brightPart,brightLabels,terminalSeries,neighbours,
      darkPart,zeroRows,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    rw [statePoly,State.upper_cons,← statePoly,ih hs']
    by_cases hl : label b=0
    · have hr : row b ≠ 0 := by
        intro e
        apply hb
        rw [simple_eq e,hl,Multiset.replicate_zero]
      rw [dark_mixture y z a hb hl]
      simp [brightPart,brightLabels,neighbours,darkPart,zeroRows,children,hl,hr]
      ring
    have e : zeroRows (b ::ₘ s) = zeroRows s := by
      by_cases h : row b = 0 <;> simp [zeroRows,children,h,hl]
    rw [e,bright_mixture y z a hl]
    simp [brightPart,brightLabels,neighbours,hl,terminal_series_add]
    ring

lemma mix_at_zero (i : Fin 3) (p : ℕ) :
    mixBase y (mixLeft y i) (mixRight y a i) p =
      ![1+a*y^p, y+a*y^p,y*(1-y^p)] i := by
  rcases State.states i with rfl|rfl|rfl <;>
    simp [mixBase,mixLeft,mixRight,coeff_zero_eq_eval_zero,eval_mul]
  ring

def AllRegular :=
  y ≠ 0 ∧ a ≠ 0 ∧ RegularShares y a ∧ ∀ p : ℕ, 0 < p → y+a*y^p ≠ 0

lemma mix_base_ne (h : AllRegular y a) (i : Fin 3) (p : ℕ) (hp : 0 < p) :
    mixBase y (mixLeft y i) (mixRight y a i) p ≠ 0 := by
  rw [mix_at_zero]
  obtain ⟨hy,_,reg,mid⟩ := h
  rcases State.states i with rfl|rfl|rfl
  · exact (reg p hp).1
  · exact mid p hp
  exact mul_ne_zero hy (reg p hp).2

lemma full_regular {F : Type} [Field F] {b : F} (hb : b ≠ 1) :
    AllRegular (varY F) (tilt b) := by
  refine ⟨varY_ne _,embedY_ne (tilt_ne hb),formal_shares b,?_⟩
  intro p hp
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ,← mul_assoc,← one_add_mul]
  apply mul_ne_zero _ (varY_ne _)
  change offFactor (varY F) (tilt b) p ≠ 0
  by_cases he : p=0
  · subst p
    rw [off_embed]
    apply embedY_ne
    intro h
    have e := congrArg (eval 0) h
    apply tilt_constant hb
    simpa [offPoly] using e
  exact (formal_shares b p (Nat.pos_of_ne_zero he)).1

end D7.Zero
end

-- Original module D7.ZeroSquareTotal
/-!
# The three diagonal products to second order

Combined terminal data determine the positive factors. Across all
zero children of the two halves the size classes control the first
two logarithmic coefficients of each remaining product.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def squareRows (A : Multiset Row) (p : ℕ) : R :=
  ((RowRec.group A p).map fun c => (RowRec.form RowRec.curve c)^2).sum

def CombinedSquares (s t u v : Trunk.Side) : Prop :=
  ∀ p, squareRows (zeroRows s + zeroRows t) p = squareRows (zeroRows u + zeroRows v) p

lemma square_lift (A : Multiset Row) (p : ℕ) :
    squareTotal labelZ A p = constY (embedY ℚ (squareRows A p)) := by
  have e (c : Row) : labelSum formalZ c = embedY ℚ (RowRec.form RowRec.curve c) := by
    simp [labelSum,formalZ,varY,RowRec.form,RowRec.curve,map_multiset_sum,Function.comp_def]
  simp [squareTotal,label_lift,e,squareRows,constY,map_multiset_sum]

lemma bright_all (s : Trunk.Side) : tips s = brightLabels s + (zeroRows s).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [tips,brightLabels,zeroRows,children]
  | cons b s ih =>
    rw [tips,Multiset.map_cons,Multiset.sum_cons,← tips,ih]
    by_cases hl : label b = 0 <;> by_cases hr : row b=0 <;>
      simp [hl,hr,brightLabels,zeroRows,children,add_assoc,add_left_comm]

variable {s t u v : Trunk.Side}

lemma stats_from (e : Aligned s t u v) (rows : Combined s t u v)
    (sq : CombinedSquares s t u v) :
    RowStats labelZ (zeroRows s + zeroRows t) (zeroRows u + zeroRows v) := by
  constructor
  · intro c hc
    rcases Multiset.mem_add.mp hc with h|h <;> exact zero_row_positive h
  · rw [RowRec.profile,RowRec.profile,Multiset.map_add,Multiset.map_add]
    exact congrArg₂ (· + ·) e.sizesA e.sizesB
  · exact rows
  · intro p
    rw [square_lift,square_lift,sq]

lemma combined_tips (rows : Combined s t u v) :
    (zeroRows s).sum + (zeroRows t).sum = (zeroRows u).sum + (zeroRows v).sum := by
  apply label_injective
  rw [label_sum_add,label_sum_add]
  simpa only [rowWeight,one_mul,label_total] using
    combined_rows formalZ rows (fun _ => 1)

lemma bright_totals (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (rows : Combined s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    brightLabels s + brightLabels t = brightLabels u + brightLabels v := by
  have he := m.positive_types (aligned_centres e)
  rw [Multiset.map_add,Multiset.map_add] at he
  rw [neighbours_parts,neighbours_parts,neighbours_parts,neighbours_parts, add_add_add_comm,add_add_add_comm (b := (positive u).map childType),he] at heads
  have hd : direct s + direct t = direct u + direct v := by
    apply Multiset.map_injective tipType_inj
    rw [Multiset.map_add,Multiset.map_add]
    exact add_right_cancel heads
  have ht := m.tips
  rw [terminals,terminals,terminals,terminals,add_add_add_comm,add_add_add_comm (b:=tips u),hd] at ht
  have h := add_left_cancel ht
  rw [bright_all,bright_all,bright_all,bright_all,add_add_add_comm, add_add_add_comm (b:=(zeroRows u).sum),combined_tips rows] at h
  exact add_right_cancel h

lemma dark_add {K : Type} [Field K] (y z a : K) (A B : Multiset Row) (i : Fin 3) :
    darkPart y z a (A+B) i = darkPart y z a A i * darkPart y z a B i := by
  simp [darkPart]

lemma joint_bright {K : Type} [Field K] (y z : K) (i : Fin 3)
    (labels : brightLabels s + brightLabels t = brightLabels u + brightLabels v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    brightPart y z s i * brightPart y z t i = brightPart y z u i * brightPart y z v i := by
  simp only [brightPart]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (b:=((neighbours u).map (brightFactor y z i)).prod),
    ←terminal_series_add,←terminal_series_add,labels,← Multiset.prod_add,
    ←Multiset.prod_add,← Multiset.map_add,← Multiset.map_add,heads]

def polynomialSide := statePoly formalY labelZ formalA

lemma diagonal_two (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) (i : Fin 3) :
    SameTwo (polynomialSide s i * polynomialSide t i)
      (polynomialSide u i * polynomialSide v i) := by
  let h : CharZero JointField := by
    let _ := label_char_zero
    constructor
    intro m n eq
    apply Nat.cast_injective (R:=Polynomial LabelField)
    apply embedY_inj LabelField
    rw [map_natCast,map_natCast]
    exact eq
  have r : AllRegular formalY formalA := full_regular formalZ_ne
  have k := joint_bright formalY labelZ i (bright_totals m e rows heads) heads
  unfold polynomialSide
  rw [state_formula _ _ _ e.left.1,state_formula _ _ _ e.left.2,
    state_formula _ _ _ e.right.1,state_formula _ _ _ e.right.2,
    mul_mul_mul_comm,mul_mul_mul_comm (b:=darkPart _ _ _ (zeroRows u) i),k,← dark_add,← dark_add]
  exact (SameTwo.refl _).mul (compare_mixture _ _ _ _ (stats_from e rows sq) r.1
    (mix_base_ne _ _ r i))

end D7.Zero
end

-- Original module D7.ZeroSquareJoin
/-!
# A quadratic determinant at equal profiles

Each diagonal product is known through order two. The mixed sums
containing state 1 are multiplied by X and need only one derivative.
The remaining mixed sum is recovered from the joined expression.
Its discriminant is the square of the antisymmetric minor.
-/

noncomputable section
open Polynomial
namespace D7.Zero

variable {K : Type} [Field K] {f g p q : Polynomial K}

lemma SameTwo.add (h : SameTwo f g) (k : SameTwo p q) : SameTwo (f+p) (g+q) := by
  constructor <;> simp only [coeff_add,h.base,h.slope,h.quad,k.base,k.slope,k.quad]

lemma SameTwo.sub (h : SameTwo f g) (k : SameTwo p q) : SameTwo (f-p) (g-q) := by
  constructor <;> simp only [coeff_sub,h.base,h.slope,h.quad,k.base,k.slope,k.quad]

lemma SameTwo.sq (h : SameTwo f g) : SameTwo (f^2) (g^2) := by
  rw [pow_two,pow_two]
  exact h.mul h

lemma SameTwo.cancel (h : SameTwo (f*p) (f*q)) (hn : f.coeff 0 ≠ 0) : SameTwo p q := by
  obtain ⟨b,l,d⟩ := h
  rw [zero_product_coeff,zero_product_coeff] at b
  have e := mul_left_cancel₀ hn b
  rw [one_product_coeff,one_product_coeff,e] at l
  have k := mul_left_cancel₀ hn (add_right_cancel l)
  rw [two_product_coeff,two_product_coeff,e,k] at d
  exact ⟨e,k,mul_left_cancel₀ hn (add_right_cancel d)⟩

abbrev ThreePoly (K : Type) [Field K] := Fin 3 → Polynomial K

def mixedPair (A B : ThreePoly K) (i j : Fin 3) := A i * B j + A j * B i
def minor (A B : ThreePoly K) := A 0 * B 2 - A 2 * B 0

structure Balanced (A B U V : ThreePoly K) : Prop where
  nz : ∀ i, (A i).coeff 0 ≠ 0
  left : ∀ i, (B i).coeff 0 = (A i).coeff 0
  right : ∀ i, (U i).coeff 0 = (A i).coeff 0
  last : ∀ i, (V i).coeff 0 = (A i).coeff 0
  diag : ∀ i, SameTwo (A i * B i) (U i * V i)

variable {A B U V : ThreePoly K}

lemma Balanced.sum_slope (h : Balanced A B U V) (i : Fin 3) :
    (A i).coeff 1 + (B i).coeff 1 = (U i).coeff 1 + (V i).coeff 1 := by
  have eq := (h.diag i).slope
  rw [one_product_coeff,one_product_coeff,h.left,h.right,h.last] at eq
  apply mul_left_cancel₀ (h.nz i)
  linear_combination eq

lemma Balanced.mixed (h : Balanced A B U V) (i j : Fin 3) :
    SameTwo (X * mixedPair A B i j) (X * mixedPair U V i j) := by
  constructor
  · simp
  · simp only [coeff_X_mul,mixedPair,coeff_add,zero_product_coeff,h.left,h.right,h.last]
  simp only [coeff_X_mul,mixedPair,coeff_add,one_product_coeff,h.left,h.right,h.last]
  linear_combination (A i).coeff 0 * h.sum_slope j + (A j).coeff 0 * h.sum_slope i

def knownPair (y a : K) (A B : ThreePoly K) :=
  C y * (A 0*B 0 + X*mixedPair A B 0 1 + X^2*(A 1*B 1)) +
    (1+X)*C a * (X*mixedPair A B 1 2 - (C y+X)*(A 2*B 2))

def joinedPair (y a : K) (A B : ThreePoly K) :=
  State.joined X X (C y) ((1+X)*C a) A B

lemma joined_pair (y a : K) (A B : ThreePoly K) :
    joinedPair y a A B = knownPair y a A B + C y * ((1+X)*C a) * mixedPair A B 0 2 := by
  simp [joinedPair,State.joined,Fin.sum_univ_three,State.vertex,State.transfer,knownPair,mixedPair]
  ring

lemma Balanced.known (h : Balanced A B U V) (y a : K) :
    SameTwo (knownPair y a A B) (knownPair y a U V) := by
  apply SameTwo.add
  · exact (SameTwo.refl _).mul (((h.diag 0).add (h.mixed 0 1)).add
      ((SameTwo.refl _).mul (h.diag 1)))
  exact (SameTwo.refl _).mul ((h.mixed 1 2).sub ((SameTwo.refl _).mul (h.diag 2)))

lemma Balanced.missing (h : Balanced A B U V) {y a : K} (hy : y ≠ 0) (ha : a ≠ 0)
    (he : joinedPair y a A B = joinedPair y a U V) :
    SameTwo (mixedPair A B 0 2) (mixedPair U V 0 2) := by
  have e : SameTwo (joinedPair y a A B) (joinedPair y a U V) := by
    rw [he]
    exact SameTwo.refl _
  have eq := e.sub (h.known y a)
  rw [joined_pair,joined_pair,add_sub_cancel_left,add_sub_cancel_left] at eq
  exact eq.cancel (by simp [coeff_zero_eq_eval_zero,eval_mul,hy,ha])

lemma minor_square (A B : ThreePoly K) :
    minor A B ^ 2 = mixedPair A B 0 2 ^ 2 - 4 * ((A 0 * B 0) * (A 2 * B 2)) := by
  unfold minor mixedPair
  ring

theorem Balanced.minor_sq (h : Balanced A B U V) {y a : K} (hy : y ≠ 0) (ha : a ≠ 0)
    (he : joinedPair y a A B = joinedPair y a U V) :
    (minor A B).coeff 1 ^ 2 = (minor U V).coeff 1 ^ 2 := by
  have k : SameTwo (minor A B ^ 2) (minor U V ^ 2) := by
    rw [minor_square,minor_square]
    exact (h.missing hy ha he).sq.sub
      ((SameTwo.refl _).mul ((h.diag 0).mul (h.diag 2)))
  have l : (minor A B).coeff 0 = 0 := by
    simp only [minor,coeff_sub,zero_product_coeff,h.left]
    ring
  have r : (minor U V).coeff 0 = 0 := by
    simp only [minor,coeff_sub,zero_product_coeff,h.right,h.last]
    ring
  have eq := k.quad
  simpa only [sq,two_product_coeff,l,r,mul_zero,zero_mul,zero_add,add_zero] using eq

end D7.Zero
end

-- Original module D7.ZeroSquareBase
/-!
# Equal-profile comparison at the formal values Y and Z

The three constant entries are identical for all four sides and
nonzero. Equality of the joined expression is the actual three-state
specialization in the polynomial ring over ℚ(Z)(Y).
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (y z a : K)

def brightBase (i : Fin 3) : K := ![1,y,y] i

def stateBase (i : Fin 3) (d : ℕ) (m : Weights) : K :=
  brightBase y i ^ (d-m.card) * (m.map (mixBase y (mixLeft y i) (mixRight y a i))).prod

lemma neighbours_card (s : Trunk.Side) :
    (neighbours s).card = Trunk.degree s - (widths s).card := by
  rw [active_count,Nat.add_sub_cancel]
  simp [neighbours,posStars]

lemma bright_zero (s : Trunk.Side) (i : Fin 3) :
    (brightPart y z s i).coeff 0 = brightBase y i ^ (Trunk.degree s - (widths s).card) := by
  have e (k : Kind) : eval 0 (brightFactor y z i k) = brightBase y i := by
    rcases State.states i with rfl|rfl|rfl <;> simp [brightFactor,brightBase,eval_mul]
  rw [← neighbours_card,coeff_zero_eq_eval_zero,brightPart,eval_mul]
  simp [terminalSeries,eval_multiset_prod,eval_mul,e,Multiset.map_const']

lemma dark_zero (hy : y ≠ 0) (s : Trunk.Side) (i : Fin 3) :
    (darkPart y z a (zeroRows s) i).coeff 0 =
    ((widths s).map (mixBase y (mixLeft y i) (mixRight y a i))).prod := by
  rw [coeff_zero_eq_eval_zero,darkPart,eval_multiset_prod,Multiset.map_map,widths,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c _
  simp only [Function.comp_apply,← coeff_zero_eq_eval_zero]
  exact mixture_zero y z _ _ hy c

lemma state_zero (hy : y ≠ 0) {s : Trunk.Side} (hs : leaves s = 0) (i : Fin 3) :
    (statePoly y z a s i).coeff 0 = stateBase y a i (Trunk.degree s) (widths s) := by
  rw [state_formula y z a hs,zero_product_coeff,bright_zero,dark_zero y z a hy]
  rfl

lemma state_base_ne (reg : AllRegular y a) (s : Trunk.Side) (i : Fin 3) :
    stateBase y a i (Trunk.degree s) (widths s) ≠ 0 := by
  have h : brightBase y i ≠ 0 := by
    rcases State.states i with rfl|rfl|rfl <;> simp [brightBase,reg.1]
  apply mul_ne_zero (pow_ne_zero _ h)
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨p,hp,hk⟩ := Multiset.mem_map.mp hz
  exact mix_base_ne y a reg i p (widths_positive s p hp) hk

def Twin (s t : Trunk.Side) : Prop := Trunk.degree s = Trunk.degree t ∧ widths s = widths t

variable {s t u v : Trunk.Side}

lemma base_same (e : Twin s t) (hs : leaves s = 0) (ht : leaves t = 0) (i : Fin 3) :
    (polynomialSide s i).coeff 0 = (polynomialSide t i).coeff 0 := by
  have hy : formalY ≠ 0 := varY_ne _
  rw [polynomialSide,state_zero _ _ _ hy hs,state_zero _ _ _ hy ht,e.1,e.2]

theorem balanced_from_match (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    Balanced (polynomialSide s) (polynomialSide t) (polynomialSide u) (polynomialSide v) where
  nz i := by
    have h : AllRegular formalY formalA := full_regular formalZ_ne
    rw [polynomialSide,state_zero _ _ _ h.1 e.left.1]
    exact state_base_ne _ _ h s i
  left i := (base_same pair e.left.1 e.left.2 i).symm
  right i := (base_same (s:=s) (t:=u) ⟨e.headA,e.sizesA⟩ e.left.1 e.right.1 i).symm
  last i := (base_same (s:=s) (t:=v) ⟨pair.1.trans e.headB,pair.2.trans e.sizesB⟩
    e.left.1 e.right.2 i).symm
  diag := diagonal_two m e rows sq heads

lemma joined_equal (m : Trunk.Match s t u v) :
    joinedPair formalY formalA (polynomialSide s) (polynomialSide t) =
    joinedPair formalY formalA (polynomialSide u) (polynomialSide v) := by
  have base : formalY + formalA = labelZ * (1+formalA) := tilt_condition formalZ_ne
  exact m.core X X (C formalY) (C labelZ) ((1+X)*C formalA) (by
    have he := congrArg (C : JointField →+* Polynomial JointField) base
    simp only [map_add,map_mul,map_one] at he
    linear_combination (1+X)*he)

end D7.Zero
end

-- Original module D7.ZeroSquareMinor
/-!
# Reading the first coefficient of the antisymmetric minor

At equal profiles the minor has no constant term, so the discarded
ordinary factor cannot change its first coefficient. Its intrinsic
unmarked part also vanishes. The coefficient is a common nonzero
multiple of the difference of the two residual sums.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K]

def firstJet : Polynomial K →+* DualNumber K := eval₂RingHom pin eps

@[simp] lemma firstJet_C (v : K) : firstJet (C v) = pin v := eval₂_C _ _
@[simp] lemma firstJet_X : firstJet (X : Polynomial K) = eps := eval₂_X _ _

lemma firstJet_coeff (f : Polynomial K) :
    (firstJet f).fst = f.coeff 0 ∧ (firstJet f).snd = f.coeff 1 := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp [hf.1,hg.1,hf.2,hg.2]
  | monomial n a _ =>
    rw [pow_succ,← mul_assoc,map_mul,firstJet_X]
    cases n <;> simp

variable (y z a : K)

def jetMinor (x : DualNumber K) (r : K) (s t : Trunk.Side) :=
  sideJet y z a x r s 0 * sideJet y z a x r t 2 -
    sideJet y z a x r s 2 * sideJet y z a x r t 0

lemma map_state (s : Trunk.Side) (i : Fin 3) :
    firstJet (statePoly y z a s i) =
      State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s i := by
  change firstJet (State.side (n:=2) X X (C y) (C z) ((1+X)*C a) s i) = _
  rw [State.map_side _ _ _ _ _ _ (n:=2) s i,firstJet_X,firstJet_C,firstJet_C,
    map_mul,map_add,map_one,firstJet_X,firstJet_C]
  rfl

lemma map_minor (hy : y ≠ 0) {s t : Trunk.Side} (bare : BarePair s t) :
    firstJet (minor (statePoly y z a s) (statePoly y z a t)) =
      increment (commonSum y z s + commonSum y z t) * jetMinor y z a eps (delta y) s t := by
  rw [minor,map_sub,map_mul,map_mul,map_state,map_state,map_state,map_state,
    actual_side y z a hy bare.1,actual_side y z a hy bare.1,
    actual_side y z a hy bare.2,actual_side y z a hy bare.2,increment_add,jetMinor]
  ring

lemma minor_expansion (s t : Trunk.Side) :
    Expansion (delta y) (jetMinor y z a eps (delta y) s t)
      (jetMinor y z a eps 0 s t) (jetMinor y z a 0 1 s t) :=
  ((side_expansion y z a (delta y) s 0).mul (side_expansion y z a (delta y) t 2)).sub
    ((side_expansion y z a (delta y) s 2).mul (side_expansion y z a (delta y) t 0))

variable {s t u v : Trunk.Side}

lemma twin_values (e : Twin s t) :
    plain y a s = plain y a t ∧ chosen y s = chosen y t := by
  simp [plain,chosen,e.1,e.2]

lemma minor_marked (e : Twin s t) (reg : RegularShares y a) :
    (jetMinor y z a 0 1 s t).snd = plain y a s * chosen y s *
      (residualSum y z a t - residualSum y z a s) := by
  obtain ⟨p,q⟩ := twin_values y a e
  rw [jetMinor,off_side y z a reg s,on_side y z a reg t,on_side y z a reg s,
    off_side y z a reg t,← p,← q]
  simp only [TrivSqZeroExt.snd_sub,DualNumber.snd_mul,TrivSqZeroExt.fst_mul,
    pin_fst,pin_snd,increment_fst,increment_snd]
  ring

theorem minor_slope (e : Twin s t) (bare : BarePair s t) (hy : y ≠ 0)
    (reg : RegularShares y a) :
    (minor (statePoly y z a s) (statePoly y z a t)).coeff 1 =
      delta y * (plain y a s * chosen y s) * (residualSum y z a t - residualSum y z a s) := by
  have eq : jetMinor y z a eps 0 s t = 0 := by
    rw [jetMinor, unmarked_side y z a e.1 e.2]
    ring
  have h := minor_expansion y z a s t
  have b := h.main
  have c := h.slope
  rw [eq,TrivSqZeroExt.fst_zero] at b
  rw [eq,TrivSqZeroExt.snd_zero,zero_add,minor_marked y z a e reg] at c
  rw [← (firstJet_coeff _).2,map_minor y z a hy bare,DualNumber.snd_mul,b,c,increment_fst]
  ring

lemma minor_scale_ne (hy : y ≠ 0) (hy' : y ≠ 1) (reg : RegularShares y a) (s : Trunk.Side) :
    delta y * (plain y a s * chosen y s) ≠ 0 := by
  apply mul_ne_zero (delta_ne y hy')
  apply mul_ne_zero
  · apply Multiset.prod_ne_zero
    intro h
    obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
    exact (reg p (widths_positive s p hp)).1 e
  apply mul_ne_zero (pow_ne_zero _ hy)
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  exact (reg p (widths_positive s p hp)).2 e

end D7.Zero
end

-- Original module D7.ZeroSplitSecond
/-!
# Splitting the equal-profile aggregates up to one simultaneous reversal

The derivative of the minor has known square and known nonzero scale.
The sum of the two residuals was already fixed by the combined data.
Consequently both residuals, and then every size class, are aligned
by a single choice of orientation.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma formalD_sum (rows : Combined s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    formalD s + formalD t = formalD u + formalD v := by
  unfold formalD residualSum
  linear_combination neighbours_total formalY labelZ heads -
    combined_rows labelZ rows (gap formalY formalA)

lemma right_twin (e : Aligned s t u v) (pair : Twin s t) : Twin u v :=
  ⟨e.headA.symm.trans (pair.1.trans e.headB),e.sizesA.symm.trans (pair.2.trans e.sizesB)⟩

lemma formalD_square (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    (formalD t - formalD s)^2 = (formalD v - formalD u)^2 := by
  have reg : AllRegular formalY formalA := full_regular formalZ_ne
  have h := (balanced_from_match m e pair rows sq heads).minor_sq reg.1 reg.2.1 (joined_equal m)
  have l := minor_slope formalY labelZ formalA pair e.left reg.1 reg.2.2.1
  have r := minor_slope formalY labelZ formalA (right_twin e pair) e.right reg.1 reg.2.2.1
  have eq := twin_values formalY formalA (s:=s) (t:=u) ⟨e.headA,e.sizesA⟩
  unfold polynomialSide at h
  rw [l,r,← eq.1,← eq.2] at h
  let scale := delta formalY * (plain formalY formalA s * chosen formalY s)
  change (scale * (formalD t - formalD s))^2 = (scale * (formalD v - formalD u))^2 at h
  rw [mul_pow scale,mul_pow scale] at h
  exact mul_left_cancel₀
    (pow_ne_zero 2 (minor_scale_ne formalY formalA reg.1 (varY_ne_one _) reg.2.2.1 s)) h

lemma equal_square_pair {a b c d : JointField}
    (hs : a+b=c+d) (hd : (b-a)^2 = (d-c)^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hn : (4:JointField) ≠ 0 := by
    let _ := label_char_zero
    have ne : (4 : Polynomial LabelField) ≠ 0 := by norm_num
    simpa only [map_ofNat] using embedY_ne ne
  apply D7.Edges.pair_eq hs
  apply mul_left_cancel₀ hn
  linear_combination (a+b+c+d)*hs - hd

theorem split_symmetric (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    (SideData s u ∧ SideData t v) ∨ (SideData s v ∧ SideData t u) := by
  have k := formalD_square m e pair rows sq heads
  rcases equal_square_pair (formalD_sum rows heads) k with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨side_from_residual e.sizesA l,side_from_residual e.sizesB r⟩
  exact .inr ⟨side_from_residual (pair.2.trans e.sizesB) l,
    side_from_residual (pair.2.symm.trans e.sizesA) r⟩

lemma no_positive_neighbours (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (rows : Combined s t u v) (h : positive s + positive t = 0) :
    neighbours s + neighbours t = neighbours u + neighbours v := by
  have k := no_lit_heads formalY labelZ m e rows h
  rw [neighbour_lift,neighbour_lift,neighbour_lift,neighbour_lift,← map_add,← map_add] at k
  apply neighbour_injective
  simpa only [neighbourPoly,Multiset.map_add,Multiset.sum_add] using embedY_inj _ k

def SideLabels (s u : Trunk.Side) : Prop :=
  direct s = direct u ∧ ∀ p, (RowRec.group (zeroRows s) p).sum = (RowRec.group (zeroRows u) p).sum

lemma labels_of_side (e : SideData s u) (hs : positive s = 0) (hu : positive u = 0) :
    SideLabels s u := ⟨direct_of_data e hs hu,e.2⟩

theorem split_twin_no_positive (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (h : positive s + positive t = 0) :
    (SideLabels s u ∧ SideLabels t v) ∨ (SideLabels s v ∧ SideLabels t u) := by
  obtain ⟨hs,ht⟩ : positive s = 0 ∧ positive t = 0 := by simpa using h
  obtain ⟨hu,hv⟩ := no_lit_transfer m e h
  rcases split_symmetric m e pair rows sq (no_positive_neighbours m e rows h) with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨labels_of_side l hs hu,labels_of_side r ht hv⟩
  exact .inr ⟨labels_of_side l hs hv,labels_of_side r ht hu⟩

end D7.Zero
end

-- Original module D7.ZeroShortCoefficient
/-!
# The remaining coefficient for one zero child

After cancelling a(1+a)Y^p, the coefficient of the possible exchange
between the centre and its only zero child can be tested at Y = Z.
At that point a = 0; the one surviving product is nonzero. The two
weights may coincide and no size is required to occur on the other side.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def exchangeTerm {K : Type} [Field K] (y a : K) (s t : Trunk.Side) (p : ℕ) :=
  centreW y a s t - childW y a s t p +
    childW y a t s p - childW y a t s (Trunk.degree s)

def remaining {K : Type} [CommRing K] (g x u P r : K) :=
  g*u*(u-x)*P*(1-u)*(1-x) - r*(1-2*u+u*x)*(1+g*x)*(1+g*u)

lemma exchange_algebra {K : Type} [Field K] (g x u P r : K)
    (hx : 1-x ≠ 0) (hu : 1-u ≠ 0) (fx : 1+g*x ≠ 0) (fu : 1+g*u ≠ 0) :
    let A := g*(u*(1-x))*(P-r)
    let B := g*r*((1+g*x)-u*(1-x))
    let W := (1+g*x)*P + g*(u*(1-x)*P+(1+g*x)*r-u*(1-x)*r)
    (A - (W*(g*x/(1+g*x))-A*(g*x/(1+g*x) - (-x)/(1-x))) +
      (W*(g*x/(1+g*x))-B*(g*x/(1+g*x) - (-x)/(1-x))) -
      (W*(g*u/(1+g*u))-B*(g*u/(1+g*u) - (-u)/(1-u)))) *
      ((1+g*x)*(1+g*u)*(1-u)*(1-x)) = g*(1+g)*x*remaining g x u P r := by
  dsimp only
  field_simp
  unfold remaining
  ring

lemma exchange_formula {K : Type} [Field K] (y a : K) (reg : RegularShares y a)
    {s : Trunk.Side} (t : Trunk.Side) {p : ℕ} (hm : widths s = {p})
    (hd : 0 < Trunk.degree s) :
    exchangeTerm y a s t p *
      (offFactor y a p * offFactor y a (Trunk.degree s) * onFactor y (Trunk.degree s) * onFactor y p) =
    a*(1+a)*y^p * remaining a (y^p) (y^Trunk.degree s) (plain y a t) (chosen y t) := by
  have hp : 0 < p := widths_positive s p (by simp [hm])
  obtain ⟨fx,hx⟩ := reg p hp
  obtain ⟨fu,hu⟩ := reg _ hd
  have f : plain y a s = 1+a*y^p := by simp [plain,offWeight,hm,offFactor]
  have g : chosen y s = y^Trunk.degree s * (1-y^p) := by simp [chosen,onWeight,hm,onFactor]
  simp only [exchangeTerm,childW]
  rw [totalW_swap y a t s]
  simp only [centreW,totalW,f,g,gap,phi,psi,offFactor,onFactor]
  exact exchange_algebra a (y^p) (y^Trunk.degree s) (plain y a t) (chosen y t) hx hu fx fu

lemma diagonal_tilt : eval formalZ (tiltPoly formalZ) = 0 := by
  simp [tiltPoly,eval_mul]

lemma label_pow_ne {p : ℕ} (hp : 0 < p) : 1 - formalZ^p ≠ 0 :=
  (formal_shares (0:ℚ) p hp).2

lemma diagonal_quadratic {d : ℕ} (hd : 0 < d) (p : ℕ) :
    1-2*formalZ^d+formalZ^d*formalZ^p ≠ 0 := by
  have e : 1-2*formalZ^d+formalZ^d*formalZ^p =
      embedY ℚ (1-2*X^d+X^d*X^p) := by
    simp only [formalZ,varY,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]
  rw [e]
  apply embedY_ne
  intro h
  have k := congrArg (eval 0) h
  simp [eval_mul,eval_pow,zero_pow hd.ne'] at k

lemma remaining_nonzero {d : ℕ} (hd : 0 < d) (t : Trunk.Side) (p : ℕ) :
    remaining formalA (formalY^p) (formalY^d) (plain formalY formalA t) (chosen formalY t) ≠ 0 := by
  let f := columnProduct (tiltPoly formalZ) (widths t)
  let q := X^Trunk.degree t * columnProduct (-1 : Polynomial LabelField) (widths t)
  have h : remaining formalA (formalY^p) (formalY^d) (plain formalY formalA t) (chosen formalY t) =
      embedY LabelField (remaining (tiltPoly formalZ) (X^p) (X^d) f q) := by
    rw [formalY,formalA,plain_column,chosen_column]
    simp only [remaining,tilt,varY,f,q,map_one,map_add,map_sub,map_mul,map_pow,map_ofNat]
  have hq : eval formalZ q ≠ 0 := by
    rw [show q = X^Trunk.degree t * columnProduct (-1 : Polynomial LabelField) (widths t) from rfl,
      eval_mul,eval_pow,eval_X,columnProduct,eval_multiset_prod,Multiset.map_map]
    apply mul_ne_zero (pow_ne_zero _ (varY_ne ℚ))
    apply Multiset.prod_ne_zero
    intro e
    obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp e
    apply label_pow_ne (widths_positive t i hi)
    simpa [eval_mul,eval_pow,sub_eq_add_neg] using he
  rw [h]
  apply embedY_ne
  intro eq
  have e := congrArg (eval formalZ) eq
  simp [remaining,eval_mul,eval_pow,diagonal_tilt,hq,diagonal_quadratic hd p] at e

theorem exchange_nonzero {s : Trunk.Side} (t : Trunk.Side) {p : ℕ} (hm : widths s = {p})
    (hd : 0 < Trunk.degree s) : exchangeTerm formalY formalA s t p ≠ 0 := by
  intro h
  have he := exchange_formula formalY formalA (formal_shares formalZ) t hm hd
  rw [h,zero_mul] at he
  have g : formalA ≠ 0 := embedY_ne (tilt_ne formalZ_ne)
  have f : 1+formalA ≠ 0 := by
    change 1+embedY LabelField (tiltPoly formalZ) ≠ 0
    rw [←map_one (embedY LabelField),← map_add]
    apply embedY_ne
    intro k
    have e := congrArg (eval formalZ) k
    simp [diagonal_tilt] at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero g f) (pow_ne_zero _ (varY_ne _)))
      (remaining_nonzero hd t p) he.symm

end D7.Zero
end

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Polynomial.Vieta
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecGroups

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecColumn
/-!
# The exact first-changing columns

For the term at size p remove k copies of its linear factor. A nonzero
term can only come from a group with at least k members. Thus D below
is represented by a polynomial after multiplication by the size product,
before applying the operator that deletes the constant.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def lin (p : ℕ) : Poly := X+C (p:ℚ)

def others (L : Multiset ℕ) (p : ℕ) := L.filter fun q => q≠p

def kernel (L : Multiset ℕ) (k p : ℕ) : Poly :=
  lin p^(L.count p-k) * base (others L p)

def column (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) :=
  ∑ p ∈ L.toFinset, C (f p) * kernel L k p

def supported (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ p, L.count p < k → f p=0

lemma base_split (L : Multiset ℕ) (p : ℕ) :
    base L = lin p^L.count p * base (others L p) := by
  induction L using Multiset.induction_on with
  | empty => simp [others]
  | cons q L ih =>
    rw [base_cons,ih,Multiset.count_cons]
    unfold others
    rw [Multiset.filter_cons]
    by_cases h : q=p
    · subst q
      simp [lin,pow_succ]
      ring
    · rw [ite_eq_right (Ne.symm h),ite_eq_left h,Multiset.singleton_add,base_cons]
      ring

lemma kernel_clear (L : Multiset ℕ) (k p : ℕ) (hp : k≤L.count p) :
    lin p^k * kernel L k p = base L := by
  rw [kernel,←mul_assoc,←pow_add,Nat.add_sub_of_le hp,←base_split]

lemma kernel_other (L : Multiset ℕ) (k : ℕ) {p q : ℕ} (ne : p≠q) :
    lin p^L.count p ∣ kernel L k q := by
  apply dvd_mul_of_dvd_right
  rw [base_split (others L q) p,others,Multiset.count_filter,ite_eq_left ne]
  exact dvd_mul_right _ _

lemma column_eval (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (hf : supported L k f)
    (v : ℚ) (hv : regular L v) :
    eval v (column L k f) = eval v (base L)*fractions L k f v := by
  rw [column,eval_finsetSum,fractions,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [eval_mul,eval_C]
  rcases lt_or_ge (L.count p) k with lt|ge
  · rw [hf p lt,zero_mul,zero_div,mul_zero]
  · have hn := hv p (Multiset.mem_toFinset.mp hp)
    rw [←kernel_clear L k p ge,eval_mul,eval_pow,lin,eval_add,eval_X,eval_C]
    field_simp

lemma supported_change {A B : Side} {z : ℕ → ℚ} {k : ℕ} (same : profile A=profile B)
    (low : earlier z A B k) : supported (profile A) k (change z A B k) :=
  fun _ => short_change same low

def PD (z : ℕ → ℚ) (A B : Side) (k : ℕ) := column (profile A) k (change z A B k)

theorem PD_eval {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (low : earlier z A B k) (v : ℚ)
    (hv : regular (profile A) v) :
    eval v (PD z A B k) =
      eval v (base (profile A))*fractions (profile A) k (change z A B k) v :=
  column_eval _ _ _ (supported_change same low) _ hv

theorem first_column {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    C (k:ℚ) * jet k (delta z A B) = C ((-1:ℚ)^(k-1))*PD z A B k := by
  apply regular_ext (profile A)
  intro v hv
  rw [eval_mul,eval_mul,eval_C,eval_C,PD_eval same low v hv,←mul_assoc]
  exact first_column_at same hk low v hv

theorem F_column {A B : Side} {z : ℕ → ℚ} {k : ℕ} (h : ℕ)
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    C (k:ℚ) * jet k ((F h (direction z) A - F h (direction z) B).comp (X-1)) =
      C ((-1:ℚ)^(k-1))*PD z A B k := by
  rw [first_F z h k A B (jet_earlier same low),first_column same hk low]

theorem G_column {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    C (k:ℚ) * jet k ((G (direction z) A - G (direction z) B).comp (X-1)) =
      C ((-1:ℚ)^(k-1))*(PD z A B k).divX := by
  rw [first_G z k A B (jet_earlier same low),←divX_C_mul,first_column same hk low,divX_C_mul]

end D7.RowRec
end

-- Original module D7.RowRecOrder
/-!
# Separating one-side columns

At -p every term except the p-term contains the full p-factor of P.
If the column is a nonzero constant, every multiplicity must be exactly
k. At the least size all remaining linear factors are strictly positive;
their product has strictly positive derivative if there is another size.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {k p : ℕ} {f : ℕ → ℚ}

lemma lin_zero (p : ℕ) : eval (-(p:ℚ)) (lin p) = 0 := by simp [lin]

lemma absent_nonzero (p : ℕ) (L : Multiset ℕ) (h : p ∉ L) :
    eval (-(p:ℚ)) (base L) ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [base,product]
  | cons q L ih =>
    rw [base_cons,eval_mul,eval_add,eval_X,eval_C]
    have ne : p ≠ q := fun e => h (Multiset.mem_cons.mpr (Or.inl e))
    exact mul_ne_zero (by have e : (p:ℚ) ≠ q := Nat.cast_injective.ne ne; exact fun h => e (by linarith))
      (ih (fun e => h (Multiset.mem_cons.mpr (Or.inr e))))

lemma others_nonzero (p : ℕ) (L : Multiset ℕ) :
    eval (-(p:ℚ)) (base (others L p)) ≠ 0 :=
  absent_nonzero p _ (fun h => (Multiset.mem_filter.mp h).2 rfl)

lemma remainder_dvd (k : ℕ) (f : ℕ → ℚ) (hp : p ∈ L) :
    lin p^L.count p ∣ column L k f - C (f p) * kernel L k p := by
  rw [column,←Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr hp),add_sub_cancel_left]
  apply Finset.dvd_sum
  intro q hq
  exact dvd_mul_of_dvd_right (kernel_other L k (Finset.mem_erase.mp hq).1.symm) _

lemma at_root {P : Poly} (h : lin p ∣ P) : eval (-(p:ℚ)) P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [eval_mul,lin_zero,zero_mul]

lemma at_double {P : Poly} (h : lin p^2 ∣ P) :
    eval (-(p:ℚ)) (derivative P) = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [derivative_mul,derivative_pow]
  simp [eval_mul,eval_pow,lin_zero]

lemma read_root (k : ℕ) (f : ℕ → ℚ) (hp : p ∈ L) :
    eval (-(p:ℚ)) (column L k f) = f p * eval (-(p:ℚ)) (kernel L k p) := by
  have h := at_root ((dvd_pow_self _ (Multiset.count_ne_zero.mpr hp)).trans
    (remainder_dvd k f hp))
  rwa [eval_sub,eval_mul,eval_C,sub_eq_zero] at h

/-- Once the constant is zero, cancel exactly m_p-k factors before
evaluation. This also covers m_p>k, where direct evaluation gives zero. -/
theorem column_zero (hk : 0<k) (hf : supported L k f) (hz : column L k f = 0) :
    ∀ p, f p=0 := by
  intro p
  rcases lt_or_ge (L.count p) k with lt|ge
  · exact hf p lt
  have hp := Multiset.count_pos.mp (hk.trans_le ge)
  have h := remainder_dvd k f hp
  rw [hz,zero_sub,dvd_neg,kernel,mul_left_comm] at h
  have h' := (pow_dvd_pow (lin p) (show L.count p-k+1≤L.count p by omega)).trans h
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _))] at h'
  have he := at_root h'
  rw [eval_mul,eval_C] at he
  exact (mul_eq_zero.mp he).resolve_right (others_nonzero _ _)

lemma constant_multiplicity {a : ℚ} (ha : a≠0) (hf : supported L k f)
    (hc : column L k f=C a) (hp : p ∈ L) : L.count p=k := by
  have h := read_root k f hp
  rw [hc,eval_C] at h
  rcases lt_trichotomy (L.count p) k with lt|eq|gt
  · rw [hf p lt,zero_mul] at h
    exact False.elim (ha h)
  · exact eq
  · rw [kernel,eval_mul,eval_pow,lin_zero,zero_pow (by omega),zero_mul,mul_zero] at h
    exact False.elim (ha h)

lemma above_positive (p : ℕ) (L : Multiset ℕ) (h : ∀ q ∈ L, p<q) :
    0 < eval (-(p:ℚ)) (base L) ∧
    0 ≤ eval (-(p:ℚ)) (derivative (base L)) ∧
    (L ≠ 0 → 0 < eval (-(p:ℚ)) (derivative (base L))) := by
  induction L using Multiset.induction_on with
  | empty => simp [base,product]
  | cons q L ih =>
    obtain ⟨h₁,h₂,_⟩ := ih (fun i hi => h i (Multiset.mem_cons.mpr (Or.inr hi)))
    have hq : 0 < -(p:ℚ) + q := by
      rw [add_comm,←sub_eq_add_neg,sub_pos]
      exact Nat.cast_lt.mpr (h q (Multiset.mem_cons.mpr (Or.inl rfl)))
    rw [base_cons,derivative_mul]
    simp only [map_add,derivative_X,derivative_C,add_zero,one_mul,eval_mul,eval_add,
      eval_X,eval_C]
    have pos := add_pos_of_pos_of_nonneg h₁ (mul_nonneg hq.le h₂)
    exact ⟨mul_pos hq h₁,pos.le,fun _ => pos⟩

lemma least_derivative (p : ℕ) (L : Multiset ℕ) (min : ∀ q ∈ L, p≤q)
    (sm : L.count p < L.card) :
    0 < eval (-(p:ℚ)) (derivative (base (others L p))) := by
  apply (above_positive p _ _).2.2
  · intro h
    apply sm.ne
    apply Multiset.count_eq_card.mpr
    intro q hq
    exact (not_ne_iff.mp (Multiset.filter_eq_nil.mp h q hq)).symm
  · intro q hq
    obtain ⟨hq,ne⟩ := Multiset.mem_filter.mp hq
    exact lt_of_le_of_ne (min _ hq) ne.symm

lemma constant_impossible {a : ℚ} (ha : a≠0) (hf : supported L k f)
    (hc : column L k f=C a) (hk : 2≤k) (hs : k<L.card) : False := by
  obtain ⟨p,hp,min⟩ := Multiset.exists_min_image id
    (Multiset.card_pos.mp (show 0<L.card by omega))
  have he := constant_multiplicity ha hf hc hp
  have hw := at_double ((pow_dvd_pow (lin p) (show 2≤L.count p by omega)).trans
    (remainder_dvd k f hp))
  rw [hc,kernel,he,Nat.sub_self,pow_zero,one_mul,map_sub,derivative_C,derivative_mul,
    derivative_C,zero_mul,zero_add,zero_sub,eval_neg,eval_mul,eval_C,neg_eq_zero] at hw
  have hz := (mul_eq_zero.mp hw).resolve_right (least_derivative p L min (he.trans_lt hs)).ne'
  have h := read_root k f hp
  rw [hc,eval_C,hz,zero_mul] at h
  exact ha h

/-- The second alternative is precisely the first-order repeated-size test. -/
theorem column_injective (hf : supported L k f)
    (range : (2≤k ∧ k<L.card) ∨ (k=1 ∧ ∃ p, 1<L.count p))
    (vanish : (column L k f).divX=0) : ∀ p, f p=0 := by
  have h := divX_mul_X_add (column L k f)
  rw [vanish,zero_mul,zero_add] at h
  have hk : 0<k := by rcases range with h|h <;> omega
  apply column_zero hk hf
  by_cases hz : (column L k f).coeff 0=0
  · rw [hz,map_zero] at h
    exact h.symm
  rcases range with ⟨h₁,h₂⟩|⟨rfl,p,hp⟩
  · exact False.elim (constant_impossible hz hf h.symm h₁ h₂)
  · have he := constant_multiplicity hz hf h.symm
      (Multiset.count_pos.mp (show 0<L.count p by omega))
    omega

end D7.RowRec
end

-- Original module D7.RowRecRecover
/-!
# Recovery from a single missing-constant side

The first moments are the aggregate label multisets in each size group.
When a size repeats they follow from G as well. The induction stops at
each group's own cardinality; for unequal sizes these are all below s.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {A B : Side} {z : ℕ → ℚ} {k : ℕ}

lemma jet_zero (k : ℕ) : jet k 0=0 := by
  ext n
  rw [jet_coeff,coeff_zero,coeff_zero,coeff_zero]

theorem read_column (same : profile A=profile B) (low : earlier z A B k)
    (range : (2≤k ∧ k<A.card) ∨ (k=1 ∧ ∃ p, 1<(profile A).count p))
    (eq : G (direction z) A=G (direction z) B) :
    ∀ p, change z A B k p=0 := by
  have hk : 0<k := by rcases range with h|h <;> omega
  have hc := G_column same hk low
  rw [eq,sub_self,zero_comp,jet_zero,mul_zero] at hc
  have hn : C ((-1:ℚ)^(k-1)) ≠ 0 :=
    C_eq_zero.not.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply column_injective (supported_change same low) _ ((mul_eq_zero.mp hc.symm).resolve_left hn)
  simpa only [profile,Multiset.card_map] using range

lemma all_columns (same : profile A=profile B) (eq : G (direction z) A=G (direction z) B)
    (first : ∀ p, change z A B 1 p=0) : earlier z A B A.card := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hlt
    by_cases he : i=1
    · rw [he]; exact first
    · exact read_column same (fun j hj hj' => ih j hj' hj (hj'.trans hlt))
        (Or.inl ⟨by omega,hlt⟩) eq

def nonconstant (A : Side) : Prop := ∃ p ∈ profile A, ∃ q ∈ profile A, p≠q

lemma group_lt (diff : nonconstant A) (p : ℕ) : (profile A).count p < A.card := by
  have hc : (profile A).card=A.card := Multiset.card_map _ _
  rw [←hc]
  apply lt_of_le_of_ne (Multiset.count_le_card _ _)
  intro e
  obtain ⟨r,hr,s,hs,hne⟩ := diff
  exact hne (((Multiset.count_eq_card.mp e) r hr).symm.trans ((Multiset.count_eq_card.mp e) s hs))

lemma recover_values (same : profile A=profile B) (diff : nonconstant A)
    (eq : G (direction z) A=G (direction z) B) (first : ∀ p, change z A B 1 p=0)
    (p : ℕ) : values z A p=values z B p := by
  apply moments_determine
  · rw [values_card,values_card,same]
  · intro j hj hle
    rw [values_card] at hle
    exact sub_eq_zero.mp (all_columns same eq first j hj (hle.trans_lt (group_lt diff p)) p)

lemma form_sum (z : ℕ → ℚ) (W : Side) :
    form z W.sum = moment (W.map (form z)) 1 := by
  induction W using Multiset.induction_on with
  | empty => simp [form,moment]
  | cons c W ih =>
    rw [Multiset.map_cons,moment_cons,pow_one,←ih,Multiset.sum_cons]
    simp [form]

lemma first_from_labels (z : ℕ → ℚ) (same : ∀ p, (group A p).sum=(group B p).sum) :
    ∀ p, change z A B 1 p=0 := by
  intro p
  rw [change,values,values,←form_sum,←form_sum,same,sub_self]

lemma curve_at (r : ℚ) (c : Row) : eval r (form curve c)=form (fun i => r^i) c := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    simp only [form,Multiset.map_cons,Multiset.sum_cons,eval_add,curve,eval_pow,eval_X] at ih ⊢
    rw [ih]

lemma full_curve_at (r : ℚ) (W : Side) :
    (full curve W).map (evalRingHom r) = full (fun i => r^i) W := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product]
  | cons c W ih =>
    simp only [full,Multiset.map_cons,product_cons,Polynomial.map_mul,Polynomial.map_add,
      map_X,map_C] at ih ⊢
    rw [ih]
    rw [show evalRingHom r (form curve c) = form (fun i => r^i) c from curve_at r c]

/-- Recover the rows themselves from the multiset of rational values
along the one-parameter curve. A single pairing valid for all r is not
part of the input. -/
theorem separate_rows (eq : ∀ r : ℚ,
    A.map (form (fun i => r^i))=B.map (form (fun i => r^i))) : A=B := by
  apply Multiset.map_injective curve_injective
  apply product_injective
  change full curve A=full curve B
  ext1
  apply Finsupp.ext
  intro n
  apply Polynomial.funext
  intro r
  change evalRingHom r ((full curve A).coeff n)=evalRingHom r ((full curve B).coeff n)
  rw [←coeff_map,←coeff_map,full_curve_at,full_curve_at,full,full,eq]

lemma groups_injective (eq : ∀ p, group A p=group B p) : A=B := by
  apply Multiset.ext'
  intro c
  have h := congrArg (Multiset.count c) (eq c.card)
  simpa [group,Multiset.count_filter] using h

theorem recover_side (same : profile A=profile B) (diff : nonconstant A)
    (eq : ∀ z : ℕ → ℚ, G (direction z) A=G (direction z) B)
    (first : ∀ z : ℕ → ℚ, ∀ p, change z A B 1 p=0) : A=B := by
  apply groups_injective
  intro p
  apply separate_rows
  exact fun r => recover_values same diff (eq (fun i => r^i)) (first _) p

/-- Nonconstant sizes and grouped first moments suffice. -/
theorem nonconstant_side (same : profile A=profile B) (diff : nonconstant A)
    (eq : ∀ z : ℕ → ℚ, G (direction z) A=G (direction z) B)
    (labels : ∀ p, (group A p).sum=(group B p).sum) : A=B :=
  recover_side same diff eq (fun z => first_from_labels z labels)

/-- With a repeated size, the grouped first moments need not be supplied. -/
theorem repeated_side (same : profile A=profile B) (diff : nonconstant A)
    (repeatSize : ∃ p, 1<(profile A).count p)
    (eq : ∀ z : ℕ → ℚ, G (direction z) A=G (direction z) B) : A=B := by
  apply recover_side same diff eq
  intro z
  exact read_column same (fun _ h h' => by omega) (Or.inr ⟨rfl,repeatSize⟩) (eq z)

end D7.RowRec
end

-- Original module D7.RowRecMerge
/-!
# A merger of two labels

After cancelling common rows, choose a row of least reciprocal sum.
Either that row or its partner with the same N omits the larger label.
Unmerging that row on the opposite side must strictly decrease its sum.
This uses neither a choice of bijections nor a constructed alternating cycle.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def merge (a b : ℕ) (c : Row) : Row := c.map (fun i => if i=b then a else i)

lemma merge_unchanged {b : ℕ} {c : Row} (a : ℕ) (h : b ∉ c) : merge a b c = c := by
  unfold merge
  apply (Multiset.map_congr rfl _).trans (Multiset.map_id' c)
  intro i hi
  exact ite_eq_right (fun e : i=b => h (e ▸ hi))

lemma weight_cons (i : ℕ) (c : Row) :
    weight (i ::ₘ c) = reciprocal i + weight c := by
  simp [weight]

lemma merge_weight (a b : ℕ) (c : Row) :
    weight (merge a b c) = weight c + (c.count b : ℚ) * (reciprocal a - reciprocal b) := by
  induction c using Multiset.induction_on with
  | empty => simp [merge,weight]
  | cons i c ih =>
    rw [merge,Multiset.map_cons,←merge,weight_cons,weight_cons,ih,Multiset.count_cons]
    by_cases he : i=b
    · simp [he]
      ring
    · simp [he,Ne.symm he]
      ring

lemma smaller {a b : ℕ} (ha : 0<a) (hb : a<b) {c d : Row} (hn : c ≠ d)
    (he : merge a b c = merge a b d) (hc : b ∉ c) : weight d < weight c := by
  rw [merge_unchanged _ hc] at he
  have hd : b ∈ d := by
    by_contra h
    rw [merge_unchanged _ h] at he
    exact hn he
  rw [he,merge_weight]
  refine lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr (Multiset.count_pos.mpr hd)) ?_)
  apply sub_pos.mpr
  exact (inv_lt_inv₀ (Nat.cast_pos.mpr (ha.trans hb)) (Nat.cast_pos.mpr ha)).mpr
    (Nat.cast_lt.mpr hb)

lemma cancel_records {α : Type*} {A B : Side} {f : Row → α}
    (h : A.map f=B.map f) : (A-B).map f=(B-A).map f := by
  apply add_right_cancel (b:=(A∩B).map f)
  rw [←Multiset.map_add,←Multiset.map_add,Multiset.sub_add_inter,
    Multiset.inter_comm,Multiset.sub_add_inter,h]

lemma no_common {A B : Side} {c : Row} (h : c ∈ A-B) : c ∉ B-A := by
  intro e
  have hc := Multiset.count_pos.mpr h
  have hd := Multiset.count_pos.mpr e
  rw [Multiset.count_sub] at hc hd
  omega

lemma partner {α : Type*} {A B : Side} {f : Row → α}
    (h : A.map f = B.map f) {c : Row} (hc : c ∈ (A-B)+(B-A)) :
    ∃ d ∈ (A-B)+(B-A), c ≠ d ∧ f c = f d := by
  have one {U V : Side} (e : U.map f = V.map f) (hU : c ∈ U-V) :
      ∃ d ∈ V-U, c ≠ d ∧ f c = f d := by
    have hm : f c ∈ (V-U).map f := by
      rw [←cancel_records e]
      exact Multiset.mem_map.mpr ⟨c,hU,rfl⟩
    obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp hm
    exact ⟨d,hd,fun eq => no_common hU (eq.symm ▸ hd),he.symm⟩
  rcases Multiset.mem_add.mp hc with hA|hB
  · obtain ⟨d,hd,ne,he⟩ := one h hA
    exact ⟨d,Multiset.mem_add.mpr (Or.inr hd),ne,he⟩
  · obtain ⟨d,hd,ne,he⟩ := one h.symm hB
    exact ⟨d,Multiset.mem_add.mpr (Or.inl hd),ne,he⟩

lemma residual_nonempty {A B : Side} (ne : A ≠ B) : (A-B)+(B-A) ≠ 0 := by
  intro e
  have ec := congrArg Multiset.card e
  rw [Multiset.card_add,Multiset.card_zero] at ec
  have ea := Multiset.sub_add_inter A B
  have eb := Multiset.sub_add_inter B A
  rw [Multiset.card_eq_zero.mp (show (A-B).card=0 by omega),zero_add] at ea
  rw [Multiset.card_eq_zero.mp (show (B-A).card=0 by omega),zero_add,Multiset.inter_comm] at eb
  exact ne (ea.symm.trans eb)

/-- The two observations are *separate* multisets. No pairing of the
merged records with the deleted-constant records is assumed. -/
theorem merger {a b p : ℕ} (ha : 0<a) (hb : a<b) (hp : 2≤p) {A B : Side}
    (size : ∀ c ∈ A+B, c.card=p) (rows : A.map N=B.map N)
    (merged : A.map (merge a b)=B.map (merge a b)) : A=B := by
  by_contra ne
  let T := (A-B)+(B-A)
  have card (c : Row) (hc : c ∈ T) : c.card=p := by
    apply size
    exact Multiset.mem_of_le (add_le_add (Multiset.sub_le_self _ _) (Multiset.sub_le_self _ _)) hc
  obtain ⟨c,hc,hle⟩ := Multiset.exists_min_image weight (residual_nonempty ne)
  have force (d : Row) (hd : d ∈ T) (eq : weight c=weight d) : b ∈ d := by
    by_contra hm
    obtain ⟨e,he,hne,hg⟩ := partner merged hd
    exact (not_lt_of_ge (hle e he)) (eq.symm ▸ smaller ha hb hne hg hm)
  obtain ⟨d,hd,hne,hn⟩ := partner rows hc
  have eq := weight_eq hn (by rw [card c hc]; exact hp) ((card c hc).trans (card d hd).symm)
  exact hne (shared_root hn (force c hc rfl) (force d hd eq))

end D7.RowRec
end

-- Original module D7.RowRecFormula
/-!
# Elementary symmetric formulas and specialization

The two finite sums are the star-coordinate expressions for F and G.
They commute with every specialization of the coordinate ring. G is
indexed here by j-1, so the empty side contributes the empty sum.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R S : Type*} [CommRing R] [CommRing S]

lemma product_coeff (L : Multiset R) (j : ℕ) (hj : j≤L.card) :
    (product L).coeff j = L.esymm (L.card-j) := by
  rw [product,Multiset.prod_X_add_C_eq_sum_esymm,finsetSum_coeff,
    Finset.sum_eq_single_of_mem (L.card-j) (Finset.mem_range.mpr (by omega)),
    coeff_C_mul_X_pow,ite_eq_left (by omega)]
  intro i hi ne
  have lt := Finset.mem_range.mp hi
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

lemma full_coeff (x : ℕ → R) (W : Side) (j : ℕ) (hj : j≤W.card) :
    (full x W).coeff j = (W.map (form x)).esymm (W.card-j) := by
  rw [full,product_coeff _ _ (by rwa [Multiset.card_map]),Multiset.card_map]

theorem F_formula [Nontrivial R] (h : ℕ) (x : ℕ → R) (W : Side) :
    F h x W = ∑ j ∈ Finset.range (W.card+1),
      C ((W.map (form x)).esymm (W.card-j)) * rising x h j := by
  have bound : (full x W).support ⊆ Finset.range (W.card+1) := by
    intro i hi
    have hle := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [F,transform_apply,sum_eq_of_subset _ (by simp) bound]
  apply Finset.sum_congr rfl
  intro j hj
  rw [full_coeff x W j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem G_formula [Nontrivial R] (x : ℕ → R) (W : Side) :
    G x W = ∑ j ∈ Finset.range W.card,
      C ((W.map (form x)).esymm (W.card-(j+1))) * rising x 1 j := by
  have bound : (full x W).divX.support ⊆ Finset.range W.card := by
    intro i hi
    rw [mem_support_iff,coeff_divX,←mem_support_iff] at hi
    have hle := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hle
    exact Finset.mem_range.mpr hle
  rw [G,transform_apply,sum_eq_of_subset _ (by simp) bound]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_divX,full_coeff x W (j+1) (Finset.mem_range.mp hj)]

theorem G_elementary [Nontrivial R] (x : ℕ → R) {A B : Side} (same : A.card=B.card) :
    G x A=G x B ↔ ∀ i, i<A.card →
      (A.map (form x)).esymm i = (B.map (form x)).esymm i := by
  constructor
  · intro eq i hi
    rw [G,G,(transform_injective x 1).eq_iff] at eq
    have hc := congrArg (fun P : R[X] => P.coeff (A.card-i-1)) eq
    rw [coeff_divX,coeff_divX,full_coeff _ _ _ (by omega),full_coeff _ _ _ (by omega),
      show A.card-(A.card-i-1+1)=i by omega,show B.card-(A.card-i-1+1)=i by omega] at hc
    exact hc
  · intro h
    rw [G_formula,G_formula,←same]
    apply Finset.sum_congr rfl
    intro j hj
    have lt := Finset.mem_range.mp hj
    rw [h _ (by omega : A.card-(j+1)<A.card)]

variable (φ : R →+* S) (x : ℕ → R)

lemma specialize_form (c : Row) : φ (form x c)=form (φ ∘ x) c := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    simp only [form,Multiset.map_cons,Multiset.sum_cons,D7.HomRules.map_add] at ih ⊢
    rw [ih]
    rfl

lemma specialize_full (W : Side) :
    (full x W).map φ = full (φ ∘ x) W := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product]
  | cons c W ih =>
    simp only [full,Multiset.map_cons,product_cons,Polynomial.map_mul,Polynomial.map_add,
      map_X,map_C,specialize_form φ x] at ih ⊢
    rw [ih]

lemma specialize_transform (h : ℕ) (P : R[X]) :
    (transform x h P).map φ = transform (φ ∘ x) h (P.map φ) := by
  rw [transform_apply,transform_apply,
    sum_eq_of_subset _ (by simp) (support_map_subset φ P),sum_def,Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rising,Polynomial.map_mul,map_C,Polynomial.map_prod,Polynomial.map_add,
    map_X,coeff_map,Function.comp_apply]

lemma specialize_div (P : R[X]) : P.divX.map φ = (P.map φ).divX := by
  ext i
  rw [coeff_map,coeff_divX,coeff_divX,coeff_map]

theorem specialize_F (h : ℕ) (W : Side) :
    (F h x W).map φ = F h (φ ∘ x) W := by
  rw [F,F,specialize_transform,specialize_full]

theorem specialize_G (W : Side) :
    (G x W).map φ = G (φ ∘ x) W := by
  rw [G,G,specialize_transform,specialize_div,specialize_full]

end D7.RowRec
end

-- Original module D7.RowRecFormal
/-!
# The formal single-side statements

All coordinates are independent here. Each hypothesis about a star
polynomial is one polynomial equality over the original coordinate ring.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

abbrev Coords := MvPolynomial ℕ ℚ

def labels : ℕ → Coords := MvPolynomial.X

def atLabels (x : ℕ → Poly) : Coords →+* Poly := MvPolynomial.eval₂Hom C x

lemma labels_apply (x : ℕ → Poly) : (atLabels x) ∘ labels = x :=
  funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _)

lemma labels_F (h : ℕ) (W : Side) (x : ℕ → Poly) :
    (F h labels W).map (atLabels x) = F h x W := by
  rw [specialize_F,labels_apply]

lemma labels_G (W : Side) (x : ℕ → Poly) :
    (G labels W).map (atLabels x) = G x W := by
  rw [specialize_G,labels_apply]

variable {A B : Side} {h j : ℕ}

theorem formal_known (h : ℕ) : Function.Injective (F h labels) := by
  intro A B eq
  apply known_head h
  rw [←labels_F,←labels_F,eq]

theorem formal_unknown (s : 2≤A.card) (pos : ∀ c ∈ A, 0<c.card)
    (eq : F h labels A=F j labels B) : h=j ∧ A=B := by
  apply unknown_head s pos
  intro x
  rw [←labels_F,←labels_F,eq]

theorem formal_nonconstant (same : profile A=profile B) (diff : nonconstant A)
    (eq : G labels A=G labels B) (agg : ∀ p, (group A p).sum=(group B p).sum) : A=B := by
  apply nonconstant_side same diff _ agg
  intro z
  rw [←labels_G,←labels_G,eq]

theorem formal_repeated (same : profile A=profile B) (diff : nonconstant A)
    (rep : ∃ p, 1<(profile A).count p) (eq : G labels A=G labels B) : A=B := by
  apply repeated_side same diff rep
  intro z
  rw [←labels_G,←labels_G,eq]

/-- If even one size is shared by the candidates, it fixes the missing
constant in the uniform specialization and therefore the whole profile. -/
theorem shared_size {p : ℕ} (ha : p ∈ profile A) (hb : p ∈ profile B)
    (eq : G labels A=G labels B) : profile A=profile B := by
  let x : ℕ → Poly := fun _ => 1
  have hg : G x A = G x B := by rw [←labels_G,←labels_G,eq]
  have vanish (W : Side) (hp : p∈profile W) : eval (-(p:Poly)) (full x W) = 0 := by
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hc
    rw [full,Multiset.map_cons,product_cons,eval_mul,eval_add,eval_X,eval_C]
    simp [x,form_const]
  obtain ⟨a,h⟩ := (G_iff x A B).mp hg
  have hv := congrArg (eval (-(p:Poly))) h
  rw [eval_sub,vanish _ ha,vanish _ hb,sub_self,eval_C] at hv
  rw [←hv,map_zero] at h
  have he := product_injective (sub_eq_zero.mp h)
  have hx : form x = (fun c : Row => (c.card:Poly)) := by
    funext c
    simp [x,form_const]
  rw [hx] at he
  apply Multiset.map_injective (f:=Nat.cast (R:=Poly)) Nat.cast_injective
  simpa only [profile,Multiset.map_map,Function.comp_def] using he

end D7.RowRec
end

-- Original module D7.PrimitiveRow
/-!
# A primitive direction from any two different rows with equal N

At the greatest reciprocal occurring in either row, the other polynomial
and its derivative are strictly positive. The derivative is unchanged by
removing the constant, so the extremal reciprocal has multiplicity one.
-/
noncomputable section
open Polynomial
namespace D7.Lock
open RowRec

lemma add_label (i : ℕ) (c : Row) :
    monicRow (i ::ₘ c)=(X-C (reciprocal i))*monicRow c := by simp [monicRow]

lemma beyond {c : Row} {z : ℚ} (h : ∀ i ∈ c, reciprocal i < z) :
    0 < eval z (monicRow c) ∧ 0 ≤ eval z (derivative (monicRow c)) ∧
      (c≠0 → 0 < eval z (derivative (monicRow c))) := by
  induction c using Multiset.induction_on with
  | empty => simp [monicRow]
  | cons i c ih =>
    obtain ⟨v,d,_⟩ := ih (fun k hk => h k (Multiset.mem_cons_of_mem hk))
    have f := sub_pos.mpr (h i (Multiset.mem_cons_self ..))
    simp only [add_label,derivative_mul,derivative_X_sub_C,one_mul,eval_mul,eval_add,
      eval_sub,eval_X,eval_C]
    have p := add_pos_of_pos_of_nonneg v (mul_nonneg f.le d)
    exact ⟨mul_pos f v,p.le,fun _ => p⟩

lemma simple {c d : Row} {i : ℕ} (h : N c=N d) (hne : c≠d) (hd : d≠0)
    (hi : i ∈ c) (top : ∀ j ∈ d, reciprocal j ≤ reciprocal i) :
    c.count i=1 ∧ d.count i=0 := by
  have dis : i ∉ d := fun h' => hne (shared_root h hi h')
  have lt (j : ℕ) (hj : j ∈ d) : reciprocal j < reciprocal i := by
    apply lt_of_le_of_ne (top j hj)
    intro he
    have hij : j=i := Nat.cast_injective (inv_injective he : (j:ℚ)=(i:ℚ))
    exact dis (hij ▸ hj)
  obtain ⟨r,hr⟩ := N_difference h
  have hdif : derivative (monicRow c)=derivative (monicRow d) := by
    rw [←sub_eq_zero,←derivative_sub,hr,derivative_C]
  have po := (beyond lt).2.2 hd
  rw [←hdif] at po
  obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.count_cons_self,Multiset.count_eq_zero.mpr dis]
  have e : i ∉ a := by
    intro hh
    simp [add_label,derivative_mul,row_root hh] at po
  simp [Multiset.count_eq_zero.mpr e]

lemma separated {c d : Row} (h : N c=N d) (hne : c≠d)
    (hc : c≠0) (hd : d≠0) :
    (∃ i, c.count i=1 ∧ d.count i=0) ∨ (∃ i, d.count i=1 ∧ c.count i=0) := by
  have ne : c+d≠0 := by simp [hc]
  obtain ⟨i,hi,hm⟩ := Multiset.exists_max_image reciprocal ne
  rcases Multiset.mem_add.mp hi with k|k
  · exact .inl ⟨i,simple h hne hd k (fun j hj => hm j (Multiset.mem_add.mpr (.inr hj)))⟩
  exact .inr ⟨i,simple h.symm (Ne.symm hne) hc k (fun j hj => hm j (Multiset.mem_add.mpr (.inl hj)))⟩

end D7.Lock
end

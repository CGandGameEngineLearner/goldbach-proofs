import Mathlib.Data.Finsupp.Lex
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecWords
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroPureShort

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecLex
/-!
# Laurent exponents of the ordered selections

The w_i are independent. The exponent of z_i=w_(i+1)/w_i is a
first difference. In these coordinates the marked pair changes the
exponent by e_(i+j)-e_(i+1)-e_(j+1), ordered first by the smaller
index and then by the larger index.
-/

noncomputable section
namespace D7.RowRec

abbrev Expo := Lex (ℕ →₀ ℤ)
abbrev Laurent := AddMonoidAlgebra ℚ Expo

lemma laurent_char : CharZero Laurent where
  cast_injective := by
    intro i j h
    apply Nat.cast_injective (R:=ℚ)
    apply (algebraMap ℚ Laurent).injective
    rwa [map_natCast,map_natCast]

def unitVec (i : ℕ) : Expo := toLex (Finsupp.single i 1)

def stepVec (i : ℕ) : Expo := unitVec (i+1)-unitVec i

def score (c : Row) : Expo := (c.map stepVec).sum

def correctionVec (i j : ℕ) : Expo := unitVec (i+j)-unitVec (i+1)-unitVec (j+1)

lemma score_cons (i : ℕ) (c : Row) : score (i ::ₘ c)=stepVec i+score c := by simp [score]

lemma score_zero (c : Row) : ofLex (score c) 0= -(c.count 0:ℤ) := by
  induction c using Multiset.induction_on with
  | empty => simp [score]
  | cons i c ih =>
    rw [score_cons,ofLex_add,Finsupp.add_apply,ih,Multiset.count_cons]
    by_cases he : i=0
    · subst i; simp [stepVec,unitVec]
    · simp [stepVec,unitVec,he,Ne.symm he]

lemma score_succ (c : Row) (k : ℕ) :
    ofLex (score c) (k+1)=(c.count k:ℤ)-c.count (k+1) := by
  induction c using Multiset.induction_on with
  | empty => simp [score]
  | cons i c ih =>
    rw [score_cons,ofLex_add,Finsupp.add_apply,ih,Multiset.count_cons,Multiset.count_cons]
    simp only [stepVec,unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply]
    split_ifs <;> push_cast <;> omega

lemma score_injective : Function.Injective score := by
  intro c d h
  apply Multiset.ext'
  intro i
  induction i with
  | zero =>
    have he := score_zero c
    rw [h,score_zero] at he
    omega
  | succ k ih =>
    have he := score_succ c k
    rw [h,score_succ,ih] at he
    omega

lemma score_before {c : Row} {i : ℕ} (least : ∀ j∈c, i≤j) {k : ℕ} (hk : k < i) :
    ofLex (score c) k=0 := by
  have count (a : ℕ) (lt : a < i) : c.count a=0 :=
    Multiset.count_eq_zero.mpr (fun hm => not_lt_of_ge (least _ hm) lt)
  cases k with
  | zero => rw [score_zero,count _ hk]; simp
  | succ k => rw [score_succ,count _ hk,count k (by omega)]; simp

lemma score_least {c : Row} {i : ℕ} (least : ∀ j∈c, i≤j) :
    ofLex (score c) i= -(c.count i:ℤ) := by
  cases i with
  | zero => exact score_zero _
  | succ k =>
    have hk : c.count k=0 := Multiset.count_eq_zero.mpr
      (fun h => Nat.not_succ_le_self k (least k h))
    rw [score_succ,hk]; simp

lemma minimum_order {c d : Row} {i j : ℕ} (hi : i∈c) (hc : ∀ k∈c, i≤k)
    (hd : ∀ k∈d, j≤k) (lt : i<j) : score c<score d := by
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨i,fun k hk => ?_,?_⟩
  · rw [score_before hc hk,score_before hd (hk.trans lt)]
  · rw [score_least hc,score_before hd lt]
    have := Multiset.count_pos.mpr hi
    omega

lemma vec_symm (i j : ℕ) : correctionVec i j=correctionVec j i := by
  rw [correctionVec,correctionVec,Nat.add_comm i j,sub_right_comm]

lemma vec_first {i j r s : ℕ} (hi : 2 ≤ i) (hij : i≤j) (hrs : r≤s) (lt : i<r) :
    correctionVec i j<correctionVec r s := by
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨i+1,fun k hk => ?_,?_⟩
  · simp only [correctionVec,unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply]
    split_ifs <;> omega
  · simp only [correctionVec,unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply]
    split_ifs <;> omega

lemma vec_second {i j s : ℕ} (hi : 2 ≤ i) (lt : j<s) :
    correctionVec i j<correctionVec i s := by
  rw [correctionVec,correctionVec,sub_right_comm,sub_right_comm (unitVec (i+s)),
    sub_lt_sub_iff_right]
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨j+1,fun k hk => ?_,?_⟩ <;>
    simp only [unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply] <;>
    split_ifs <;> omega

end D7.RowRec
end

-- Original module D7.RowRecChoose
/-! # Choosing the first two labels of a least input monomial -/

noncomputable section
open scoped Classical
namespace D7.RowRec

variable {S : Finset ℕ} {n : ℕ}

lemma tail_exists (c : Row) (len : c.card=n) (mem : ∀ i∈c, i∈S) :
    ∃ t : Fin n → S, tailBag t=c := by
  have e : n=c.toList.length := by simpa using len.symm
  subst n
  rw [show c.card=c.toList.length by simp]
  let t := fun i : Fin c.toList.length => (⟨c.toList.get i,
    mem _ (Multiset.mem_toList.mp (List.get_mem _ _))⟩ : S)
  refine ⟨t,?_⟩
  change (↑(List.ofFn c.toList.get) : Row)=c
  rw [List.ofFn_get,Multiset.coe_toList]

lemma min_decompose {c : Row} (pos : 0<c.card) :
    ∃ i d, c=i ::ₘ d ∧ ∀ j∈c, i≤j := by
  obtain ⟨i,hi,least⟩ := Multiset.exists_min_image id (Multiset.card_pos.mp pos)
  obtain ⟨d,hd⟩ := Multiset.exists_cons_of_mem hi
  exact ⟨i,d,hd,least⟩

lemma ordered_word (c : Row) (card : c.card=n+2) (cover : ∀ i∈c, i∈S) :
    ∃ a : Selection S n, word a=c ∧ (∀ k∈c, a.1.val≤k) ∧
      ∀ k∈a.2.1.val ::ₘ tailBag a.2.2, a.2.1.val≤k := by
  obtain ⟨i,d,rfl,hi⟩ := min_decompose (c:=c) (by omega)
  rw [Multiset.card_cons] at card
  obtain ⟨j,e,rfl,hj⟩ := min_decompose (c:=d) (by omega)
  rw [Multiset.card_cons] at card
  obtain ⟨t,ht⟩ := tail_exists (S:=S) (n:=n) e (by omega)
    (fun k hk => cover k (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hk)))
  refine ⟨(⟨i,cover i (by simp)⟩,⟨j,cover j (by simp)⟩,t),?_,hi,?_⟩
  · simp only [word,ht]
  · simpa only [ht] using hj

lemma ordered_labels {c d : Row} {i : ℕ} (hc : ∀ k∈c, i≤k)
    (le : score c≤score d) : ∀ k∈d, i≤k := by
  intro k hk
  obtain ⟨a,ha,min⟩ := Multiset.exists_min_image id
    (show d≠0 by rintro rfl; simp at hk)
  by_contra! lt
  exact (not_lt_of_ge le) (minimum_order ha min hc ((min k hk).trans_lt lt))

lemma ordered_pair {i j r s : ℕ} {c d : Row} (hi : 2 ≤ i)
    (first : ∀ k∈i ::ₘ j ::ₘ c, i≤k) (next : ∀ k∈j ::ₘ c, j≤k)
    (le : score (i ::ₘ j ::ₘ c)≤score (r ::ₘ s ::ₘ d)) (hrs : r≤s) :
    correctionVec i j≤correctionVec r s := by
  have hir := ordered_labels first le r (by simp)
  rcases eq_or_lt_of_le hir with rfl|lt
  · rw [score_cons,score_cons i (s ::ₘ d),add_le_add_iff_left] at le
    have hjs := ordered_labels next le s (by simp)
    rcases eq_or_lt_of_le hjs with rfl|lt
    · exact le_rfl
    · exact (vec_second hi lt).le
  · exact (vec_first hi (first j (by simp)) hrs lt).le

def output (a : Selection S n) :=
  score (word a)+correctionVec a.1.val a.2.1.val

lemma ordered_effect {a b : Selection (large S) n} (first : ∀ k∈word a, a.1.val≤k)
    (next : ∀ k∈a.2.1.val ::ₘ tailBag a.2.2, a.2.1.val≤k)
    (le : score (word a)≤score (word b)) :
    correctionVec a.1.val a.2.1.val≤correctionVec b.1.val b.2.1.val := by
  have hi := (Finset.mem_filter.mp a.1.property).2
  rcases le_total b.1.val b.2.1.val with h|h
  · exact ordered_pair hi first next le h
  · rw [vec_symm b.1.val]
    rw [word,word,Multiset.cons_swap b.1.val] at le
    exact ordered_pair hi first next le h

lemma preferred (S : Finset ℕ) (n : ℕ) (f : Row → ℚ)
    (ne : ∃ c, c.card=n+2 ∧ (∀ i∈c, i∈large S) ∧ f c≠0) :
    ∃ a : Selection (large S) n, f (word a)≠0 ∧
      ∀ b : Selection (large S) n, f (word b)≠0 → output a=output b → word a=word b := by
  obtain ⟨c,hc,cover,hf⟩ := ne
  obtain ⟨u,hu,_⟩ := ordered_word c hc cover
  let T := Finset.univ.filter (fun a : Selection (large S) n => f (word a)≠0)
  have ht : u∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [hu]⟩
  obtain ⟨v,hv,best⟩ := T.exists_min_image (fun a => score (word a)) ⟨u,ht⟩
  obtain ⟨a,ha,h₁,h₂⟩ := ordered_word (word v) (word_card v) (word_mem v)
  refine ⟨a,by rw [ha]; exact (Finset.mem_filter.mp hv).2,?_⟩
  intro b hb he
  have le : score (word a)≤score (word b) := by
    rw [ha]
    exact best b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  rw [←ha] at h₁
  apply score_injective
  exact le.antisymm (le_of_not_gt (fun lt =>
    (add_lt_add_of_lt_of_le lt (ordered_effect h₁ h₂ le)).ne he))

end D7.RowRec
end

-- Original module D7.RowRecLaurent
/-!
# Faithfulness of the residue operator

All repeated ordered selections at the first surviving exponent have
exactly the same input multiset. Their common rational coefficient is
multiplied by a strictly positive integer, so it cannot cancel.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def mono (i : Expo) : Laurent := AddMonoidAlgebra.single i 1

lemma mono_zero : mono 0=1 := AddMonoidAlgebra.one_def.symm

lemma mono_mul (i j : Expo) : mono i*mono j=mono (i+j) := by
  rw [mono,mono,AddMonoidAlgebra.single_mul_single,one_mul]; rfl

lemma mono_prod {I : Type} (s : Finset I) (f : I → Expo) :
    ∏ i∈s, mono (f i)=mono (∑ i∈s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,mono_zero]
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,mono_mul]

def laurentPoint : UnitsAt Laurent where
  w := fun i => mono (unitVec i)
  b := fun i => mono (-unitVec i)
  unit := fun i => by rw [mono_mul,add_neg_cancel,mono_zero]

lemma ratios_low {R : Type} [CommRing R] (P : UnitsAt R) (i : ℕ) (hi : i<2) : ratios P i=0 :=
  ite_eq_right (not_le.mpr hi)

lemma denom_low {R : Type} [CommRing R] (P : UnitsAt R) (i : ℕ) (hi : i<2) : denom P i=0 :=
  ite_eq_right (not_le.mpr hi)

lemma mon_ratio (i : ℕ) (hi : 2 ≤ i) : ratios laurentPoint i=mono (stepVec i) := by
  rw [ratios,ite_eq_left hi,stepVec,sub_eq_add_neg]
  exact mono_mul _ _

lemma mon_metric (i j : ℕ) (hi : 2 ≤ i) (hj : 2≤j) :
    metric laurentPoint i j=mono (-unitVec i + -unitVec j + unitVec (i+j)) := by
  simp only [metric,denom,ite_eq_left hi,ite_eq_left hj,laurentPoint,mono_mul]

variable {S : Finset ℕ} {n : ℕ}

lemma mon_sample (a : Selection (large S) n) :
    sample (metric laurentPoint) (ratios laurentPoint) a=mono (output a) := by
  have eq (k : Fin n) : ratios laurentPoint (a.2.2 k).val=mono (stepVec (a.2.2 k).val) :=
    mon_ratio _ (Finset.mem_filter.mp (a.2.2 k).property).2
  have tail : score (tailBag a.2.2)=∑ i, stepVec (a.2.2 i).val := by
    rw [score,tailBag,Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn]
    rfl
  rw [sample,mon_metric _ _ (Finset.mem_filter.mp a.1.property).2
    (Finset.mem_filter.mp a.2.1.property).2]
  simp only [eq,mono_prod,mono_mul,output,word,score_cons,tail]
  congr 1
  unfold stepVec correctionVec
  abel

def leadingRead (W : Side) (S : Finset ℕ) (n : ℕ) :=
  contraction (metric laurentPoint) W S (ratios laurentPoint) n

lemma leading_expand {W : Side} (hw : Covers W S) (n : ℕ) :
    leadingRead W S n=∑ a : Selection (large S) n,
      AddMonoidAlgebra.single (output a) (table W (word a)) := by
  rw [leadingRead,contraction_words _ _ (ratios_low _) _ _ hw]
  · apply Finset.sum_congr rfl
    intro a _
    rw [mon_sample,mono]
    change AddMonoidAlgebra.single _ 1*AddMonoidAlgebra.single 0 (table W (word a))=_
    rw [AddMonoidAlgebra.single_mul_single,add_zero,one_mul]
  · intro i j hi
    rw [metric,denom_low _ _ hi,zero_mul,zero_mul]
  · intro i j hj
    rw [metric,denom_low _ _ hj,mul_zero,zero_mul]

lemma no_cancellation (S : Finset ℕ) (n : ℕ) (f : Row → ℚ)
    (zero : (∑ a : Selection (large S) n, AddMonoidAlgebra.single (output a) (f (word a)) :
      Laurent)=0) (c : Row) (len : c.card=n+2) (cover : ∀ i∈c, i∈large S) : f c=0 := by
  by_contra ne
  obtain ⟨a,ha,unique⟩ := preferred S n f ⟨c,len,cover,ne⟩
  let T := Finset.univ.filter fun b : Selection (large S) n => output b=output a ∧ f (word b)≠0
  have ht : a∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,ha⟩
  have hz := congrArg (fun x : Laurent => x.coeff (output a)) zero
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hz
  change ∑ b : Selection (large S) n, (AddMonoidAlgebra.single (output b) (f (word b)) :
      Laurent).coeff (output a)=0 at hz
  have h : ∑ _b ∈ T, f (word a) = (0:ℚ) := by
    rw [←hz]
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases he : output b=output a
    · by_cases hb : f (word b)=0
      · simp [he,hb]
      · rw [ite_eq_left ⟨he,hb⟩,ite_eq_left he,unique b hb he.symm]
    · simp [he]
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a,ht⟩).ne') ha h

def TopAgreement (W U : Side) (S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ c : Row, c.card=n+2 → (∀ i∈c, i∈large S) → table W c=table U c

theorem leading_injective {W U : Side} (hw : Covers W S) (hu : Covers U S)
    (eq : leadingRead W S n=leadingRead U S n) : TopAgreement W U S n := by
  rw [leading_expand hw,leading_expand hu,←sub_eq_zero,←Finset.sum_sub_distrib] at eq
  simp only [←AddMonoidAlgebra.single_sub] at eq
  intro c len mem
  exact sub_eq_zero.mp (no_cancellation S n (fun J => table W J-table U J) eq c len mem)

end D7.RowRec
end

-- Original module D7.RowRecTopRead
/-!
# Recovering the last missing moment

Once all entries supported on labels at least two agree, positive
labels and constant row width restore the remaining entries by
translation. The lower moments remove the lower binomial terms.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {S : Finset ℕ} {n p : ℕ} {A B W U : Side}

lemma valid.add (a : valid A) (b : valid B) : valid (A+B) :=
  fun c hc => (Multiset.mem_add.mp hc).elim (a c) (b c)

lemma Below.add {V : Side} (a : Below A B n) (b : Below U V n) : Below (A+U) (B+V) n := by
  intro z k hk lt
  rw [rowMoment_add,rowMoment_add,a z k hk lt,b z k hk lt]

lemma TopAgreement.low (h : TopAgreement W U S n) (hw : Covers W S) (hu : Covers U S)
    (z : Vector) (low : ∀ i, i<2 → z i=0) : rowMoment W z (n+2)=rowMoment U z (n+2) := by
  have e : mask W 0 z (n+2)=mask U 0 z (n+2) := by
    rw [mask_words hw z low,mask_words hu z low]
    apply Finset.sum_congr rfl
    intro t _
    rw [zero_add,h (tailBag t) (by simp [tailBag])]
    intro i hi
    simp only [tailBag,Multiset.mem_coe,List.mem_ofFn] at hi
    obtain ⟨j,rfl⟩ := hi
    exact (t j).property
  simpa [mask,mass,atom,rowMoment,moment,Multiset.map_map] using e

def atOne (z : Vector) : Vector := fun i => if i=0 then 0 else z i-z 1

lemma atOne_low (z : Vector) (i : ℕ) (hi : i<2) : atOne z i=0 := by
  interval_cases i <;> simp [atOne]

lemma rowMoment_translate (sw : rowsOf p W) (vw : valid W) (z : Vector) (m : ℕ) :
    rowMoment W (atOne z) m=rowMoment W z m+
      ∑ k∈Finset.range m, ((-(p*z 1))^(m-k)*(m.choose k : ℚ))*rowMoment W z k := by
  have er (h : ℕ → ℚ) (j : ℕ) : rowMoment W h j=mass W (fun c => form h c^j) := by
    simp [rowMoment,moment,mass,Multiset.map_map]
  simp only [er,←mass_scale]
  rw [←mass_sum,←mass_add]
  apply mass_congr
  intro c hc
  have ec : form (atOne z) c=form (fun i => z i-z 1) c := by
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i hi
    exact ite_eq_right (vw c hc i hi).ne'
  rw [ec,form_shift,sw c hc,sub_eq_add_neg,add_pow,Finset.sum_range_succ,Nat.sub_self,
    pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem TopAgreement.extend (h : TopAgreement W U S n) (hw : Covers W S)
    (hu : Covers U S) (sw : rowsOf p W) (su : rowsOf p U) (vw : valid W) (vu : valid U)
    (same : W.card=U.card) (below : Below W U (n+2)) : Below W U (n+3) := by
  intro z j hj lt
  by_cases hs : j<n+2
  · exact below z j hj hs
  have he := h.low hw hu (atOne z) (atOne_low z)
  rw [rowMoment_translate sw vw,rowMoment_translate su vu] at he
  rw [show j=n+2 by omega]
  apply add_right_cancel (b:=∑ k∈Finset.range (n+2),
    ((-(p*z 1))^(n+2-k)*((n+2).choose k : ℚ))*rowMoment W z k)
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rcases eq_zero_or_pos k with rfl|pos
  · simp [rowMoment,moment,Multiset.map_const',same]
  · rw [below z k pos (Finset.mem_range.mp hk)]

theorem TopAgreement.recover (h : TopAgreement W U S n) (hw : Covers W S)
    (hu : Covers U S) (sw : rowsOf p W) (su : rowsOf p U) (vw : valid W) (vu : valid U)
    (cw : W.card=n+2) (cu : U.card=n+2) (eq : G labels W=G labels U) : W=U := by
  have same := cw.trans cu.symm
  have below := G_lower same eq
  rw [cw] at below
  have high := h.extend hw hu sw su vw vu same below
  apply separate_rows
  intro r
  apply moments_determine (by rw [Multiset.card_map,Multiset.card_map,same])
  intro j hj le
  rw [Multiset.card_map,cw] at le
  exact high _ j hj (by omega)

end D7.RowRec
end

-- Original module D7.RowRecTopBalance
/-!
# The common leading coefficient for two equal profiles

The two quadratic numerators first give the pooled moment. Faithfulness
recovers the whole pooled tensor from that coefficient. Substitution
back into the polynomial identity now gives a product of two differences.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

local instance : CharZero Laurent := laurent_char

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {A B U V : Side} {S : Finset ℕ} {p n : ℕ}

lemma contraction_add (D : ℕ → ℕ → R) (A B : Side) (S : Finset ℕ) (z : ℕ → R) (n : ℕ) :
    contraction D (A+B) S z n=contraction D A S z n+contraction D B S z n := by
  simp only [contraction,mask,mass,Multiset.map_add,Multiset.sum_add,mul_add,
    Finset.sum_add_distrib]

lemma diff_add (P : UnitsAt R) (r : R) :
    diffMatrix P r S (A+B) (U+V) n=diffMatrix P r S A U n+diffMatrix P r S B V n := by
  rw [diffMatrix,diffMatrix,diffMatrix,contraction_add,contraction_add]
  abel

lemma TopAgreement.zero (h : TopAgreement A U S n) (a : Covers A S) (u : Covers U S)
    (P : UnitsAt R) (r : R) : diffMatrix P r S A U n=0 := by
  have left (i j : ℕ) (hi : i<2) : matrix (dial P 0 r) i j=0 := by
    rw [matrix_value,denom_low _ _ hi,zero_mul,zero_mul]
  have right (i j : ℕ) (hj : j<2) : matrix (dial P 0 r) i j=0 := by
    rw [matrix_value,denom_low _ _ hj,mul_zero,zero_mul]
  rw [diffMatrix,sub_eq_zero,contraction_words _ _ (ratios_low _) left right a,
    contraction_words _ _ (ratios_low _) left right u]
  apply Finset.sum_congr rfl
  intro t _
  rw [h _ (word_card t) (word_mem t)]

lemma matrix_balance [IsDomain R] [CharZero R] (P : UnitsAt R) (r : R)
    (sa : rowsOf p A) (sb : rowsOf p B) (su : rowsOf p U) (sv : rowsOf p V)
    (a : Covers A S) (b : Covers B S) (u : Covers U S) (v : Covers V S)
    (ca : A.card=n+2) (cb : B.card=n+2) (cu : U.card=n+2) (cv : V.card=n+2)
    (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (e : correctionTerm P r A*divisor P r B+divisor P r A*correctionTerm P r B=
      correctionTerm P r U*divisor P r V+divisor P r U*correctionTerm P r V) :
    diffMatrix P r S A U n*divisor P r B+diffMatrix P r S B V n*divisor P r A=0 := by
  rw [←divisor_eq P r eq.1,←divisor_eq P r eq.2] at e
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero (α:=R))))
  rw [mul_zero,mul_add,←mul_assoc,←matrix_difference P r sa su a u ca cu eq.1,
    ←mul_assoc _ (diffMatrix P r S B V n),←matrix_difference P r sb sv b v cb cv eq.2]
  linear_combination 2 * e

abbrev readout (W : Side) := divisor laurentPoint.up X W

abbrev gap (W U : Side) (S : Finset ℕ) (n : ℕ) :=
  diffMatrix laurentPoint.up X S W U n

theorem pooled_top (sa : rowsOf p A) (sb : rowsOf p B) (hp : 0<p)
    (a : Covers A S) (b : Covers B S) (u : Covers U S) (v : Covers V S)
    (ca : A.card=n+2) (cb : B.card=n+2)
    (e : gap A U S n*readout B+gap B V S n*readout A=0) :
    TopAgreement (A+B) (U+V) S n := by
  have h := congrArg (fun Q : Laurent[X] => Q.coeff (2+(n+1))) e
  unfold gap readout at h
  rw [coeff_add,coeff_mul_add_eq_of_natDegree_le (diff_low _ _ _ _ _) (divisor_bound _ sb cb),
    coeff_mul_add_eq_of_natDegree_le (diff_low _ _ _ _ _) (divisor_bound _ sa ca),
    divisor_top _ sb cb,divisor_top _ sa ca,coeff_zero,←add_mul] at h
  have f := (mul_eq_zero.mp h).resolve_right (divisor_top_ne p n hp)
  rw [←coeff_add,←diff_add,diff_lead,sub_eq_zero] at f
  exact leading_injective (a.add b) (u.add v) f

lemma gap_recovers (a : Covers A S) (u : Covers U S) (sa : rowsOf p A) (su : rowsOf p U)
    (va : valid A) (vu : valid U) (ca : A.card=n+2) (cu : U.card=n+2)
    (eq : G labels A=G labels U) (e : gap A U S n=0) : A=U := by
  have h := congrArg (fun Q : Laurent[X] => Q.coeff 2) e
  rw [gap,diff_lead,coeff_zero,sub_eq_zero] at h
  exact (leading_injective a u h).recover a u sa su va vu ca cu eq

theorem split_balance (sa : rowsOf p A) (sb : rowsOf p B) (su : rowsOf p U) (sv : rowsOf p V)
    (a : Covers A S) (b : Covers B S) (u : Covers U S) (v : Covers V S)
    (va : valid A) (vb : valid B) (vu : valid U) (vv : valid V)
    (ca : A.card=n+2) (cb : B.card=n+2) (cu : U.card=n+2) (cv : V.card=n+2)
    (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (h : TopAgreement (A+B) (U+V) S n)
    (e : gap A U S n*readout B+gap B V S n*readout A=0) :
    A=U ∧ B=V ∨ readout A=readout B := by
  have he := h.zero (a.add b) (u.add v) laurentPoint.up X
  rw [diff_add] at he
  change gap A U S n + gap B V S n = 0 at he
  have hf : gap A U S n*(readout A-readout B)=0 := by
    linear_combination readout A * he - e
  rcases mul_eq_zero.mp hf with left|right
  · rw [left,zero_add] at he
    exact Or.inl ⟨gap_recovers a u sa su va vu ca cu eq.1 left,
      gap_recovers b v sb sv vb vv cb cv eq.2 he⟩
  · exact Or.inr (sub_eq_zero.mp right)

end D7.RowRec
end

-- Original module D7.RowRecReflect
/-!
# Recovering the formal factors from the Laurent reading

The ratios w_(i+1)/w_i may be specialized to x_i-x_1 for i at least two
in the fraction field of the original coordinate ring. A common Taylor
translation on all rows then removes the normalization x_1=0.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

local instance : CharZero Laurent := laurent_char

abbrev RatLabels := FractionRing Coords

def includeLabels : Coords →+* RatLabels := algebraMap Coords RatLabels

lemma include_inj : Function.Injective includeLabels :=
  IsFractionRing.injective Coords RatLabels

def labelUnit (i : ℕ) : RatLabelsˣ :=
  if h : 2 ≤ i then Units.mk0 (includeLabels (labels i)-includeLabels (labels 1))
    (sub_ne_zero.mpr (include_inj.ne (MvPolynomial.X_injective.ne (by omega))))
  else 1

def weightUnit (i : ℕ) : RatLabelsˣ := ∏ j∈Finset.range i, labelUnit j

def forgetOrder : Expo →+ (ℕ →₀ ℤ) where
  toFun := ofLex
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def unitPowers : ℕ → ℤ →+ Additive RatLabelsˣ :=
  fun i => zmultiplesHom _ (Additive.ofMul (weightUnit i))

def character : Multiplicative Expo →* RatLabels :=
  (Units.coeHom _).comp (AddMonoidHom.toMultiplicativeLeft
    ((Finsupp.liftAddHom unitPowers).comp forgetOrder))

def toLabels : Laurent →+* RatLabels :=
  (AddMonoidAlgebra.lift ℚ RatLabels Expo character).toRingHom

lemma toLabels_value (i : ℕ) : toLabels (mono (unitVec i))=weightUnit i := by
  change (AddMonoidAlgebra.lift ℚ RatLabels Expo character) (AddMonoidAlgebra.single (unitVec i) 1)=_
  rw [AddMonoidAlgebra.lift_single,Algebra.smul_def,map_one,one_mul]
  change (Additive.toMul ((Finsupp.liftAddHom unitPowers) (Finsupp.single i 1))).val=_
  rw [Finsupp.liftAddHom_apply_single,unitPowers,zmultiplesHom_apply,one_zsmul]
  rfl

lemma toLabels_ratio (i : ℕ) (hi : 0 < i) :
    toLabels (ratios laurentPoint i)=includeLabels (labels i)-includeLabels (labels 1) := by
  by_cases h : 2 ≤ i
  · apply mul_right_cancel₀ (weightUnit i).ne_zero
    rw [mon_ratio i h,←toLabels_value,←map_mul,mono_mul,stepVec,sub_add_cancel,
      toLabels_value,toLabels_value,weightUnit,Finset.prod_range_succ,Units.val_mul,
      labelUnit,mul_comm]
    simp only [h,↓reduceDIte]
    rfl
  · have h₁ : i=1 := by omega
    rw [ratios_low _ i (by omega),h₁,map_zero,sub_self]

lemma toLabels_full {W : Side} {p : ℕ} (sw : rowsOf p W) (vw : valid W) :
    (full (ratios laurentPoint) W).map toLabels=
      taylor (-(p*includeLabels (labels 1))) ((full labels W).map includeLabels) := by
  rw [specialize_full,specialize_full,←full_shift sw]
  apply congrArg product
  apply Multiset.map_congr rfl
  intro c hc
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  exact fun i hi => toLabels_ratio i (vw c hc i hi)

lemma taylor_div {K : Type} [CommRing K] {P Q : K[X]} {r : K}
    (h : (taylor r P).divX=(taylor r Q).divX) : P.divX=Q.divX := by
  obtain ⟨a,ha⟩ := (divX_iff _ _).mp h
  apply (divX_iff _ _).mpr
  refine ⟨a,taylor_injective r ?_⟩
  rw [map_sub,taylor_C,ha]

theorem readout_recovers {W U : Side} {p : ℕ} (sw : rowsOf p W) (su : rowsOf p U)
    (vw : valid W) (vu : valid U) (hp : 0<p) (eq : readout W=readout U) :
    G labels W=G labels U := by
  have h := congrArg (Polynomial.map toLabels) (divisor_div laurentPoint sw su hp eq)
  rw [specialize_div,specialize_div,toLabels_full sw vw,toLabels_full su vu] at h
  rw [G,G,(transform_injective _ _).eq_iff]
  apply Polynomial.map_injective includeLabels include_inj
  rw [specialize_div,specialize_div]
  exact taylor_div h

end D7.RowRec
end

-- Original module D7.RowRecFlat
/-!
# Equal constant profiles

For width one or two the recovered pooled moment suffices. At larger
width only the pooled deleted-constant records of that width are used.
The centre calculation distinguishes the two possible assignments
unless the formal factors coincide, in which case both assignments
give the same pooled multiset of rows.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Circle (Flat flat_card width_of fixed_rest own_group)
open Trunk (zeroRows)

local instance : CharZero Laurent := laurent_char

variable {A B U V : Side} {m p : ℕ}

lemma flat_agree (ha : Flat A m p) (hb : Flat B m p) (hu : Flat U m p) (hv : Flat V m p)
    (hm : 2≤m) (hp : 0<p) (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (h : G labels A=G labels B) (hn : (A+B).map N=(U+V).map N) : A+B=U+V := by
  rcases Circle.aligned_flat ha hb hu hv hm hp eq hn with ⟨l,r⟩|⟨l,r,_⟩
  · rw [l,r]
  have l' := h.trans eq.2
  have r' := h.symm.trans eq.1
  have f := fixed_rest ha hv (by omega) hp l' l
    (Lock.sum_of_G ((flat_card ha).trans (flat_card hv).symm) (hm.trans_eq (flat_card ha).symm) l')
  have g := fixed_rest hb hu (by omega) hp r' r
    (Lock.sum_of_G ((flat_card hb).trans (flat_card hu).symm) (hm.trans_eq (flat_card hb).symm) r')
  rw [f,g,add_comm]

lemma cover_four (A B U V : Side) :
    ∃ S, Covers A S ∧ Covers B S ∧ Covers U S ∧ Covers V S := by
  refine ⟨(A.sum.toFinset ∪ B.sum.toFinset) ∪ (U.sum.toFinset ∪ V.sum.toFinset),
    (cover_self A).enlarge ?_,(cover_self B).enlarge ?_,
    (cover_self U).enlarge ?_,(cover_self V).enlarge ?_⟩
  all_goals intro i hi; simp [hi]

variable {s t u v : Trunk.Side}

lemma CentralData.flip (e : CentralData s t u v) : CentralData s t v u := by
  refine ⟨Zero.exchange_right e.matchTrees,e.left,e.right,e.fourth,e.third,?_⟩
  rw [brightPair,brightPair,add_comm (Deck.bright v)]
  exact e.initial

lemma CentralData.flat_aligned (e : CentralData s t u v)
    (ha : Flat (zeroRows s) m p) (hb : Flat (zeroRows t) m p)
    (hu : Flat (zeroRows u) m p) (hv : Flat (zeroRows v) m p)
    (hm : 2≤m) (hp : 0<p)
    (eq : G labels (zeroRows s)=G labels (zeroRows u) ∧
      G labels (zeroRows t)=G labels (zeroRows v))
    (high : 3≤p → (zeroRows s+zeroRows t).map N=(zeroRows u+zeroRows v).map N) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hn
  subst m
  obtain ⟨S,a,b,c,d⟩ := cover_four (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v)
  have sa : rowsOf p (zeroRows s) := fun _ h => width_of ha h
  have sb : rowsOf p (zeroRows t) := fun _ h => width_of hb h
  have su : rowsOf p (zeroRows u) := fun _ h => width_of hu h
  have sv : rowsOf p (zeroRows v) := fun _ h => width_of hv h
  have ca := flat_card ha
  have cb := flat_card hb
  have cu := flat_card hu
  have cv := flat_card hv
  have bal := matrix_balance laurentPoint.up X sa sb su sv a b c d ca cb cu cv eq
    (e.residue laurentPoint.up X)
  have h := pooled_top sa sb hp a b c d ca cb bal
  by_cases small : p<3
  · have l := G_lower (ca.trans cu.symm) eq.1
    have r := G_lower (cb.trans cv.symm) eq.2
    rw [ca] at l
    rw [cb] at r
    have full := h.extend (a.add b) (c.add d) (sa.add sb) (su.add sv)
      ((valid_rows s).add (valid_rows t)) ((valid_rows u).add (valid_rows v))
      (by rw [Multiset.card_add,Multiset.card_add,ca,cb,cu,cv]) (l.add r)
    rcases (show p=1 ∨ p=2 by omega) with rfl|rfl
    · exact full.singles (by omega) (sa.add sb) (su.add sv)
    exact full.pairs (by omega) (sa.add sb) (su.add sv)
  rcases split_balance sa sb su sv a b c d (valid_rows s) (valid_rows t) (valid_rows u)
    (valid_rows v) ca cb cu cv eq h bal with ⟨l,r⟩|same
  · rw [l,r]
  exact flat_agree ha hb hu hv hm hp eq
    (readout_recovers sa sb (valid_rows s) (valid_rows t) hp same) (high (le_of_not_gt small))

theorem CentralData.flat_equal (e : CentralData s t u v)
    (ha : Flat (zeroRows s) m p) (hb : Flat (zeroRows t) m p)
    (hu : Flat (zeroRows u) m p) (hv : Flat (zeroRows v) m p)
    (hm : 2≤m) (hp : 0<p)
    (high : 3≤p → (zeroRows s+zeroRows t).map N=(zeroRows u+zeroRows v).map N) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  have prod := Hub.bare_product labels e.matchTrees e.left e.right e.third e.fourth
  rcases Circle.same_factors ha hu hv hm hp prod with left|right
  · exact e.flat_aligned ha hb hu hv hm hp left high
  rw [add_comm (zeroRows u)]
  exact e.flip.flat_aligned ha hb hv hu hm hp right (by rw [add_comm (zeroRows v)]; exact high)

theorem CentralData.flat_weak (e : CentralData s t u v)
    (ha : Flat (zeroRows s) m p) (hb : Flat (zeroRows t) m p)
    (hu : Flat (zeroRows u) m p) (hv : Flat (zeroRows v) m p)
    (hm : 2≤m) (hp : 0<p)
    (weak : Weak (zeroRows s+zeroRows t) (zeroRows u+zeroRows v)) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  apply e.flat_equal ha hb hu hv hm hp
  intro high
  have h := weak.high p high
  rwa [group_add,group_add,own_group ha,own_group hb,own_group hu,own_group hv] at h

end D7.RowRec
end

-- Original module D7.PureReduction
/-!
# Full different-profile recovery, and the one remaining pure comparison

A short side imposes no further hypothesis. Neither does a difference
of profiles. In the equal-profile case only disjoint constant profiles
of common width at least two and length at least two remain here.
-/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (profile nonconstant)
open Circle (Flat Shared)

variable {s t u v : Side}

lemma different_long (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (le : (zeroRows s).card≤(zeroRows t).card) :
    allChildren s t=allChildren u v := by
  have e := inputs m hs ht h (Zero.pure_side_pos m.a m.toMatch.left) le
  have hn := N_eq m hs ht
  obtain ⟨a,b⟩ := Circle.given_factors e hn (e.separate (Circle.weak_from_N hn))
  exact apply_joint m (by rw [joint,joint,a,b])

def Exceptional (s t : Side) :=
  ∃ n p : ℕ, 2≤n ∧ 2≤p ∧ Flat (zeroRows s) n p ∧ Flat (zeroRows t) n p ∧
    ¬Shared (zeroRows s) (zeroRows t)

lemma single_width {A B : RowRec.Side} (e : profile A=profile B)
    (h : ∀ c ∈ A, c.card=1) (a : (RowRec.group A 1).sum=(RowRec.group B 1).sum) :
    A=B := by
  have k (c : Row) (hc : c∈B) : c.card=1 := by
    have l : c.card∈profile A := e.symm ▸ Multiset.mem_map_of_mem Multiset.card hc
    obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp l
    exact he.symm.trans (h d hd)
  have ga : RowRec.group A 1=A := Multiset.filter_eq_self.mpr (fun _ hi => (h _ hi).symm)
  have gb : RowRec.group B 1=B := Multiset.filter_eq_self.mpr (fun _ hi => (k _ hi).symm)
  rw [ga,gb] at a
  rw [←RowRec.singles_sum A h,←RowRec.singles_sum B k,a]

theorem pure_except (m : Aligned s t u v) (h : ¬Exceptional s t) :
    allChildren s t=allChildren u v := by
  by_cases sh : Zero.ShortSide s t
  · exact Zero.pure_short_aligned m sh
  have l := Zero.pure_side_pos m.a m.toMatch.left
  have r := Zero.pure_side_pos m.b m.toMatch.right
  unfold Zero.ShortSide at sh
  have a : Marked s := .inl (by rw [Zero.child_count_pure m.a.2];omega)
  have b : Marked t := .inl (by rw [Zero.child_count_pure m.b.2];omega)
  by_cases eq : widths s=widths t
  · apply apply_joint m
    by_cases irr : nonconstant (zeroRows s)
    · exact recover_equal m a b ⟨eq,irr⟩
    obtain ⟨p,hp,fs⟩ := Circle.uniform_of l (widths_positive s) irr
    have ft : Flat (zeroRows t) (zeroRows s).card p := eq.symm.trans fs
    by_cases sm : p=1
    · subst p
      apply single_width _ _ (labels_eq m a b 1)
      · rw [joint,joint,RowRec.profile_add,RowRec.profile_add]
        exact congrArg₂ (· + ·) m.leftW m.rightW
      intro c hc
      exact (Multiset.mem_add.mp hc).elim (Circle.width_of fs) (Circle.width_of ft)
    apply shared_recovery m a b eq l
    by_contra miss
    exact h ⟨_,p,by omega,by omega,fs,ft,miss⟩
  rcases le_total (zeroRows s).card (zeroRows t).card with le|le
  · exact different_long m a b eq le
  exact (add_comm _ _).trans ((different_long (reverse m) b a (Ne.symm eq) le).trans (add_comm _ _))

theorem almost (m : Match s t u v) (n : nu s t=2)
    (z : positive s+positive t=0) (h : ¬Exceptional s t) :
    allChildren s t=allChildren u v := by
  rcases align m n z with e|e
  · exact pure_except e h
  exact (pure_except e h).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem pure_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ positive p.s+positive p.t=0 ∧
      ¬Exceptional p.s p.t) : Nonempty (G ≃g H) := by
  obtain ⟨p,n,z,k⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact almost (observations hg hh hd e p q) n z k

end D7.Pure
end

-- Original module D7.RowRecPure
/-!
# Double stars with no positive child

Equal constant profiles are the last case of the pure reduction.
All direct terminal lists needed for the first centre coefficient
come from branching centres. The side assignment can be reversed.
-/

noncomputable section
open SimpleGraph
namespace D7.RowRec
open Trunk (positive zeroRows children direct allChildren nu)

variable {s t u v : Trunk.Side}

lemma bare_bright (h : Pure.Bare s) :
    Deck.bright s=(direct s).map fun i => (i,(0:Row)) := by
  have eq : (s.filter fun b => Trunk.label b≠0)=s.filter fun b => Trunk.row b=0 := by
    apply Multiset.filter_congr
    intro b hb
    have r := Pure.proper_shape h hb
    constructor
    · exact fun hl => by_contra fun hn => hl (r.2 hn)
    · intro hr hl
      exact r.1 (by rw [Trunk.simple_eq hr,hl,Multiset.replicate_zero])
  rw [Deck.bright,direct,Pure.active_full h.1,eq,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro b hb
  exact Prod.ext rfl (Multiset.mem_filter.mp hb).2

lemma pure_central (e : Pure.Aligned s t u v)
    (hs : 2≤(children s).card) (ht : 2≤(children t).card) : CentralData s t u v := by
  refine ⟨e.toMatch,e.a.1,e.b.1,e.c.1,e.d.1,?_⟩
  have same : brightPair s t=brightPair u v := by
    rw [brightPair,brightPair,bare_bright e.a,bare_bright e.b,bare_bright e.c,bare_bright e.d]
    rcases State.branching_centres e.toMatch with ⟨a,b⟩|⟨a,b⟩
    · rw [a.2 hs,b.2 ht]
    rw [a.2 hs,b.2 ht,add_comm]
  rw [same]
  exact fun _ _ => rfl

lemma pure_exceptional (e : Pure.Aligned s t u v) (h : Pure.Exceptional s t) :
    allChildren s t=allChildren u v := by
  obtain ⟨m,p,hm,hp,ha,hb,_⟩ := h
  have hs : 2≤(children s).card := by rw [Zero.child_count_pure e.a.2,Circle.flat_card ha]; exact hm
  have ht : 2≤(children t).card := by rw [Zero.child_count_pure e.b.2,Circle.flat_card hb]; exact hm
  have hu : Circle.Flat (zeroRows u) m p := e.leftW.symm.trans ha
  have hv : Circle.Flat (zeroRows v) m p := e.rightW.symm.trans hb
  apply Pure.apply_joint e
  exact (pure_central e hs ht).flat_equal ha hb hu hv hm (by omega)
    (fun _ => Pure.N_eq e (.inl hs) (.inl ht))

theorem pure_aligned (e : Pure.Aligned s t u v) : allChildren s t=allChildren u v := by
  by_cases h : Pure.Exceptional s t
  · exact pure_exceptional e h
  exact Pure.pure_except e h

theorem pure_match (e : Trunk.Match s t u v) (n : nu s t=2)
    (z : positive s+positive t=0) : allChildren s t=allChildren u v := by
  rcases Pure.align e n z with a|a
  · exact pure_aligned a
  exact (pure_aligned a).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem pure_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : Trunk.OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ positive p.s+positive p.t=0) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,n,z⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [Trunk.graph_criterion hg hh hd e,Trunk.childPool_eq p,Trunk.childPool_eq q]
  exact pure_match (Trunk.observations hg hh hd e p q) n z

end D7.RowRec
end

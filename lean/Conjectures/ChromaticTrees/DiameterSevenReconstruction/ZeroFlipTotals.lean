import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroFlipRows

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroFlipSlope
/-!
# The extra contribution when one centre has no positive children

In the two-variable encoding T = 1/x, D = z-1 the recorded polynomial
is a product with a correction. Near (T,D) = (-1,0) put T = D U - 1.
After removal of D from each crest, the initial polynomial of the
corrected part has degree one. The power of U of higher degree cancels
even if there are no direct terminals.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def rowTotal (L : Multiset Row) := (L.map Multiset.card).sum

def rowPack (L : Multiset Row) (a : Row) :=
  crests L * RowRec.product (powers a)

def extraCode (r m p : ℕ) : Bi :=
  (C X : Bi)^(r-1) * X^(m+r+p) * (X+1) * (-1)^r +
    if p=0 then X^(m+1) * (X+1)^r else 0

def passiveCode (L : Multiset Row) (a : Row) :=
  rowPack L a + extraCode L.card (rowTotal L) a.card

def shiftedT : Bi := X * C X - 1

def rotate : Bi →+* Bi := eval₂RingHom (Polynomial.mapRingHom C) shiftedT

lemma rotate_T : rotate X = shiftedT := eval₂_X _ _

lemma rotate_D : rotate (C X) = X := (eval₂_C _ _).trans (map_X C)

def slopeLabels (a : Row) := rotate (RowRec.product (powers a))

def slopeCrest (c : Row) := shiftedT^c.card * C X + slopeLabels c

def slopeCrests (L : Multiset Row) := (L.map slopeCrest).prod

def slopeExtra (r m p : ℕ) : Bi :=
  shiftedT^(m+r+p) * C X * (-1)^r +
    if p=0 then shiftedT^(m+1) * (C X)^r else 0

def slopePassive (L : Multiset Row) (a : Row) :=
  slopeCrests L * slopeLabels a + slopeExtra L.card (rowTotal L) a.card

lemma slope_shift : shiftedT + 1 = X * C X := sub_add_cancel _ _

lemma rotate_crest (c : Row) : rotate (crest c) = X * slopeCrest c := by
  rw [crest,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_mul,D7.HomRules.map_pow,
    D7.HomRules.map_add,D7.HomRules.map_one,rotate_T,rotate_D,slope_shift,slopeCrest,slopeLabels]
  ring

lemma rotate_crests (L : Multiset Row) : rotate (crests L) = X^L.card * slopeCrests L := by
  induction L using Multiset.induction_on with
  | empty => simp [crests,slopeCrests]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,← crests,D7.HomRules.map_mul,rotate_crest,
      ih,Multiset.card_cons,pow_succ]
    rw [slopeCrests,slopeCrests,Multiset.map_cons,Multiset.prod_cons]
    ring

lemma rotate_extra {r : ℕ} (hr : 0 < r) (m p : ℕ) :
    rotate (extraCode r m p) = X^r * slopeExtra r m p := by
  have e : (X:Bi)^(r-1) * X = X^r := by rw [←pow_succ,Nat.sub_add_cancel hr]
  unfold extraCode slopeExtra
  split_ifs <;>
    simp only [D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_neg,D7.HomRules.map_one,D7.HomRules.map_pow,
      D7.HomRules.map_zero,rotate_D,rotate_T,slope_shift,mul_pow] <;>
    linear_combination (shiftedT^(m+r+p) * C X * (-1)^r) * e

lemma rotate_passive {L : Multiset Row} (h : 0 < L.card) (a : Row) :
    rotate (passiveCode L a) = X^L.card * slopePassive L a := by
  rw [passiveCode,rowPack,D7.HomRules.map_add,D7.HomRules.map_mul,rotate_crests,rotate_extra h,
    slopePassive,slopeLabels,mul_add,mul_assoc]

lemma slope_labels_cons (i : ℕ) (a : Row) :
    slopeLabels (i ::ₘ a) = (shiftedT + (1+X)^i) * slopeLabels a := by
  rw [slopeLabels,powers,Multiset.map_cons,← powers,RowRec.product_cons,D7.HomRules.map_mul,
    D7.HomRules.map_add,rotate_T,D7.HomRules.map_pow,D7.HomRules.map_add,D7.HomRules.map_one,
    D7.HomRules.map_pow,D7.HomRules.map_add,D7.HomRules.map_one,rotate_D]
  rfl

lemma slope_T_zero : eval 0 shiftedT = -1 := by simp [shiftedT]

lemma slope_labels_zero {a : Row} (h : 0 < a.card) : eval 0 (slopeLabels a) = 0 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp h)
  obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hi
  simp [slope_labels_cons,slope_T_zero,eval_pow]

lemma slope_crest_zero {c : Row} (h : validRow c) :
    eval 0 (slopeCrest c) = (-1:Uni)^c.card * X := by
  rw [slopeCrest,eval_add,eval_mul,eval_pow,slope_T_zero,eval_C,slope_labels_zero h.1,add_zero]

lemma slope_crests_zero {L : Multiset Row} (h : ∀ c ∈ L, validRow c) :
    eval 0 (slopeCrests L) = (-1:Uni)^(rowTotal L) * X^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [slopeCrests,rowTotal]
  | cons c L ih =>
    have hc := h c (Multiset.mem_cons_self ..)
    rw [slopeCrests,Multiset.map_cons,Multiset.prod_cons,←slopeCrests,eval_mul,
      slope_crest_zero hc,ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)),
      rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,Multiset.card_cons,pow_succ]
    ring

lemma slope_passive_zero {L : Multiset Row} (h : ∀ c ∈ L, validRow c) (a : Row) :
    eval 0 (slopePassive L a) = (-1:Uni)^(rowTotal L + a.card) * X := by
  have e : ((-1:Uni)^L.card)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];simp
  have q : (-1:Uni)^(rowTotal L+L.card+a.card) * X * (-1)^L.card =
      (-1:Uni)^(rowTotal L+a.card)*X := by
    simp only [pow_add]
    linear_combination (-1:Uni)^(rowTotal L) * (-1)^a.card * X * e
  rw [slopePassive,slopeExtra,eval_add,eval_mul,slope_crests_zero h,eval_add,eval_mul,
    eval_mul,eval_pow,slope_T_zero,eval_C,eval_pow,eval_neg,eval_one,q]
  by_cases ha : a=0
  · subst a
    simp [slopeLabels,RowRec.product,powers,eval_pow,slope_T_zero,pow_succ]
  rw [ite_eq_right (mt Multiset.card_eq_zero.mp ha),eval_zero,add_zero,
    slope_labels_zero (Multiset.card_pos.mpr ha),mul_zero,zero_add]

end D7.Zero
end

-- Original module D7.ZeroFlipOrder
/-!
# The two origins in the slope coordinates

A crest dividing the corrected factor would still divide it after
the change of variables and cancellation of the common powers of D.
At D = 0 their quotient would be nonzero at U = 0. Restricting to
U = 0 therefore fixes the size of the proposed row exactly.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def vanishOrder (n : ℕ) (p : Uni) : Prop := ∃ f : Uni, p = X^n * f ∧ eval 0 f ≠ 0

lemma order_mul {i j : ℕ} {p q : Uni} (a : vanishOrder i p) (b : vanishOrder j q) :
    vanishOrder (i+j) (p*q) := by
  obtain ⟨f,rfl,hf⟩ := a
  obtain ⟨g,rfl,hg⟩ := b
  exact ⟨f*g,by rw [pow_add,mul_mul_mul_comm],by rw [eval_mul];exact mul_ne_zero hf hg⟩

lemma order_unique {i j : ℕ} {p : Uni} (a : vanishOrder i p) (b : vanishOrder j p) : i=j := by
  obtain ⟨f,rfl,hf⟩ := a
  obtain ⟨g,h,hg⟩ := b
  exact le_antisymm (exact_order hg h.symm) (exact_order hf h)

lemma order_zero {p : Uni} (h : eval 0 p ≠ 0) : vanishOrder 0 p :=
  ⟨p,by simp,h⟩

lemma order_difference {i : ℕ} (h : 0 < i) : vanishOrder 1 (-1+(1+X:Uni)^i) := by
  have hd : X ∣ (-1+(1+X:Uni)^i) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simp [eval_pow]
  obtain ⟨f,hf⟩ := hd
  refine ⟨f,by rw [pow_one,hf],?_⟩
  rw [←coeff_zero_eq_eval_zero,←coeff_X_mul f 0,←hf]
  simp [coeff_one_add_X_pow,coeff_one,h.ne']

lemma collapse_T : collapse shiftedT = -1 := by simp [collapse,shiftedT]

lemma collapse_slope_order {a : Row} (h : ∀ i ∈ a, 0 < i) :
    vanishOrder a.card (collapse (slopeLabels a)) := by
  induction a using Multiset.induction_on with
  | empty =>
    apply order_zero
    simp [collapse,slopeLabels,powers,RowRec.product]
  | cons i a ih =>
    have e := order_difference (h i (Multiset.mem_cons_self ..))
    have d := ih (fun p hp => h p (Multiset.mem_cons_of_mem hp))
    rw [slope_labels_cons,Multiset.card_cons,add_comm]
    simpa only [collapse,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_one,map_X,show shiftedT.map (evalRingHom 0) = -1 from collapse_T] using
      order_mul e d

lemma collapse_crest_order {c : Row} (h : validRow c) :
    vanishOrder c.card (collapse (slopeCrest c)) := by
  have e : collapse (slopeCrest c) = collapse (slopeLabels c) := by
    simp [collapse,slopeCrest]
  rw [e]
  exact collapse_slope_order h.2

lemma collapse_mul (p q : Bi) : collapse (p*q) = collapse p * collapse q :=
  Polynomial.map_mul _

lemma collapse_crests_order {L : Multiset Row} (h : ∀ c ∈ L, validRow c) :
    vanishOrder (rowTotal L) (collapse (slopeCrests L)) := by
  induction L using Multiset.induction_on with
  | empty =>
    apply order_zero
    simp [collapse,slopeCrests]
  | cons c L ih =>
    rw [slopeCrests,Multiset.map_cons,Multiset.prod_cons,←slopeCrests,rowTotal,
      Multiset.map_cons,Multiset.sum_cons,collapse_mul]
    exact order_mul (collapse_crest_order (h c (Multiset.mem_cons_self ..)))
      (ih (fun d hd => h d (Multiset.mem_cons_of_mem hd)))

lemma collapse_passive_order {L : Multiset Row} (h : ∀ c ∈ L, validRow c) (hL : 0 < L.card)
    {a : Row} (ha : ∀ i ∈ a, 0 < i) :
    vanishOrder (rowTotal L + a.card) (collapse (slopePassive L a)) := by
  have e : collapse (slopePassive L a) = collapse (slopeCrests L) * collapse (slopeLabels a) := by
    unfold slopePassive slopeExtra
    split_ifs <;> simp [collapse,zero_pow hL.ne']
  rw [e]
  exact order_mul (collapse_crests_order h) (collapse_slope_order ha)

lemma distinct_initial {p q : Bi} {n : ℕ} (hp : eval 0 p ≠ 0) (hd : p ∣ X^n * q) : p ∣ q := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    obtain ⟨f,hf⟩ := hd
    rw [pow_succ',mul_assoc] at hf
    have hx : X ∣ p * f := ⟨_,hf.symm⟩
    have hn : ¬X ∣ p := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact hp
    obtain ⟨g,rfl⟩ := (prime_X.dvd_or_dvd hx).resolve_left hn
    rw [mul_left_comm p] at hf
    exact ih ⟨g,mul_left_cancel₀ X_ne_zero hf⟩

lemma slope_dvd {c : Row} (hc : validRow c) {L : Multiset Row} (hL : 0 < L.card)
    {a : Row} (hd : crest c ∣ passiveCode L a) : slopeCrest c ∣ slopePassive L a := by
  have e := D7.HomRules.map_dvd rotate hd
  rw [rotate_crest,rotate_passive hL] at e
  apply distinct_initial (n:=L.card) _ ((dvd_mul_left _ _).trans e)
  rw [slope_crest_zero hc]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) X_ne_zero

lemma collapse_at_zero (p : Bi) : eval 0 (collapse p) = eval 0 (eval 0 p) := by
  rw [←coeff_zero_eq_eval_zero,collapse_coeff,coeff_zero_eq_eval_zero]

lemma slope_dvd_size {c : Row} (hc : validRow c) {L : Multiset Row}
    (h : ∀ b ∈ L, validRow b) (hL : 0 < L.card)
    {a : Row} (ha : ∀ i ∈ a, 0 < i) (hd : crest c ∣ passiveCode L a) :
    c.card = rowTotal L + a.card := by
  obtain ⟨q,hq⟩ := slope_dvd hc hL hd
  have e := congrArg (eval 0) hq
  rw [slope_passive_zero h,eval_mul,slope_crest_zero hc,mul_right_comm] at e
  have he := mul_right_cancel₀ X_ne_zero e
  have hn : eval 0 (collapse q) ≠ 0 := by
    rw [collapse_at_zero]
    have ht := congrArg (eval 0) he
    rw [eval_pow,eval_neg,eval_one,eval_mul] at ht
    exact right_ne_zero_of_mul (ht ▸ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have k := collapse_passive_order h hL ha
  rw [hq,collapse_mul] at k
  have u := order_mul (collapse_crest_order hc) (order_zero hn)
  rw [add_zero] at u
  exact order_unique u k

end D7.Zero
end

-- Original module D7.ZeroFlipExclude
/-!
# The corrected factor cannot conceal an ordinary zero row

The order argument at T = -1 forces the candidate size to be the
entire number of terminal labels. At T = 0 the upper bound is the
number of labels strictly below zero children. Equality would force
a nonzero quotient at the origin, impossible with two zero children.
The only case left is the single child with no direct terminals,
whose correction already vanishes.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

lemma ordinary_crests (L : Multiset Row) :
    collapse (crests L) = X^(rowTotal L) * (X+1)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [crests,rowTotal,collapse]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests,collapse_mul,collapse_crest,
      ih,rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,
      Multiset.card_cons,pow_succ]
    ring

lemma ordinary_labels (a : Row) :
    eval 0 (collapse (RowRec.product (powers a))) = 1 := by
  rw [collapse_at_zero,powers_eval]
  simp [eval_multiset_prod,eval_pow,Multiset.map_map,Multiset.map_const']

lemma ordinary_extra (r m p : ℕ) (hr : 0 < r) :
    ∃ f : Uni, collapse (extraCode r m p) = X^(m+1) * f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [extraCode]
  have h : m+k.succ+p=m+1+(k+p) := by omega
  rw [h,pow_add]
  split_ifs
  · refine ⟨(0:Uni)^(k.succ-1)*X^(k+p)*(X+1)*(-1)^k.succ+(X+1)^k.succ,?_⟩
    simp [collapse]
    ring
  refine ⟨(0:Uni)^(k.succ-1)*X^(k+p)*(X+1)*(-1)^k.succ,?_⟩
  simp [collapse]
  ring

lemma passive_ordinary {L : Multiset Row} (hL : 0 < L.card) (a : Row) :
    vanishOrder (rowTotal L) (collapse (passiveCode L a)) := by
  obtain ⟨f,hf⟩ := ordinary_extra _ (rowTotal L) a.card hL
  have e : collapse (passiveCode L a) =
      collapse (crests L) * collapse (RowRec.product (powers a)) +
      collapse (extraCode L.card (rowTotal L) a.card) := by
    simp [collapse,passiveCode,rowPack]
  rw [e,hf,ordinary_crests,pow_succ,mul_assoc,mul_assoc,←mul_add]
  refine ⟨_,rfl,?_⟩
  rw [eval_add,eval_mul,eval_pow,eval_add,eval_X,eval_one,zero_add,one_pow,
    ordinary_labels,eval_mul,eval_X,zero_mul,mul_one,add_zero]
  exact one_ne_zero

lemma crest_origin {c : Row} (hc : validRow c) :
    vanishOrder 1 (eval 0 (crest c)) := by
  rw [←coeff_zero_eq_eval_zero,crest_zero hc.1]
  exact ⟨(1+X)^c.sum,by rw [pow_one],by simp [eval_pow]⟩

lemma crest_origins {L : Multiset Row} (h : ∀ c ∈ L, validRow c) :
    vanishOrder L.card (eval 0 (crests L)) := by
  induction L using Multiset.induction_on with
  | empty =>
    apply order_zero
    simp [crests]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests,eval_mul,Multiset.card_cons,add_comm]
    exact order_mul (crest_origin (h c (Multiset.mem_cons_self ..)))
      (ih (fun d hd => h d (Multiset.mem_cons_of_mem hd)))

lemma passive_origin {L : Multiset Row} (h : ∀ c ∈ L, validRow c)
    (hL : 0 < L.card) (a : Row) :
    vanishOrder L.card (eval 0 (passiveCode L a)) := by
  have e : eval 0 (extraCode L.card (rowTotal L) a.card) = 0 := by
    unfold extraCode
    split_ifs <;> simp [zero_pow (by omega : rowTotal L+L.card+a.card ≠ 0)]
  have he := ordinary_labels a
  rw [collapse_at_zero] at he
  rw [passiveCode,rowPack,eval_add,e,add_zero,eval_mul]
  simpa using order_mul (crest_origins h) (order_zero (he ▸ one_ne_zero))

theorem crest_not_passive {c : Row} (hc : validRow c) {L : Multiset Row}
    (h : ∀ b ∈ L, validRow b) (hL : 0 < L.card)
    {a : Row} (ha : ∀ i ∈ a, 0 < i) (nt : 1 < L.card ∨ a ≠ 0) :
    ¬ crest c ∣ passiveCode L a := by
  intro hd
  have k := slope_dvd_size hc h hL ha hd
  obtain ⟨q,hq⟩ := hd
  obtain ⟨f,hf,hf0⟩ := passive_ordinary hL a
  rw [hq,collapse_mul,collapse_crest,mul_assoc] at hf
  have le := exact_order hf0 hf.symm
  have eq : c.card = rowTotal L := by omega
  have many := nt.resolve_right (fun h => h (Multiset.card_eq_zero.mp (by omega)))
  rw [eq] at hf
  have e := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hf
  have hn : eval 0 (eval 0 q) ≠ 0 := by
    rw [←collapse_at_zero]
    rw [←e,eval_mul] at hf0
    exact right_ne_zero_of_mul hf0
  have o := passive_origin h hL a
  rw [hq,eval_mul] at o
  have u := order_unique o (order_mul (crest_origin hc) (order_zero hn))
  omega

end D7.Zero
end

-- Original module D7.ZeroFlipLinear
/-!
# No linear terminal factor divides the corrected factor

In slope coordinates the initial form of T + (1+D)^i is U+i.
The initial form of the corrected part is a nonzero multiple of U.
The positivity of the terminal labels excludes divisibility.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def linearLabel (i : ℕ) := (X:Bi) + C ((1+X)^i)

lemma rotate_linear {i : ℕ} (hi : 0 < i) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧ rotate (linearLabel i) = X * (C X + f.map C) := by
  obtain ⟨f,hf,h⟩ := order_difference hi
  have k := congrArg (fun p : Uni => p.map (C : ℚ →+* Uni)) hf
  simp only [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_neg,Polynomial.map_one,
    map_X,pow_one,Polynomial.map_mul] at k
  refine ⟨f,h,?_⟩
  rw [linearLabel,D7.HomRules.map_add,rotate_T,D7.HomRules.map_pow,D7.HomRules.map_add,
    D7.HomRules.map_one,D7.HomRules.map_pow,D7.HomRules.map_add,D7.HomRules.map_one,rotate_D,shiftedT]
  linear_combination k

lemma slope_linear_zero (f : Uni) : eval 0 (C X + f.map C) = X + C (eval 0 f) := by
  rw [eval_add,eval_C,←coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero]

lemma linear_not_passive {i : ℕ} (hi : 0 < i) {L : Multiset Row}
    (h : ∀ c ∈ L, validRow c) (hL : 0 < L.card) (a : Row) :
    ¬ linearLabel i ∣ passiveCode L a := by
  intro hd
  obtain ⟨f,hf,e⟩ := rotate_linear hi
  have he := D7.HomRules.map_dvd rotate hd
  rw [e,rotate_passive hL] at he
  have hu : eval 0 (C X + f.map C) ≠ 0 := by
    rw [slope_linear_zero]
    exact (monic_X_add_C _).ne_zero
  obtain ⟨g,hg⟩ := distinct_initial hu ((dvd_mul_left _ _).trans he)
  have k := congrArg (eval 0) hg
  rw [slope_passive_zero h,eval_mul,slope_linear_zero] at k
  have d := congrArg (eval (-(eval 0 f))) k
  rw [eval_mul,eval_pow,eval_neg,eval_one,eval_X,eval_mul,eval_add,eval_X,eval_C,
    neg_add_cancel,zero_mul] at d
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (neg_ne_zero.mpr hf) d

lemma linear_prime (i : ℕ) : Prime (linearLabel i) := by
  have e := prime_X_sub_C (-(1+X:Uni)^i)
  rw [D7.HomRules.map_neg,sub_neg_eq_add] at e
  exact e

lemma linear_member {i : ℕ} {a : Row}
    (hd : linearLabel i ∣ RowRec.product (powers a)) : i ∈ a := by
  have e : eval (-(1+X)^i) (RowRec.product (powers a)) = 0 := by
    obtain ⟨g,hg⟩ := hd
    rw [hg,linearLabel,eval_mul,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul]
  rw [powers_eval] at e
  obtain ⟨j,hj,h⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp e)
  have k := congrArg (fun p : Uni => p.coeff 1) (neg_add_eq_zero.mp h)
  have eq : i=j := by simpa [coeff_one_add_X_pow] using k
  rwa [eq]

lemma labels_compare_passive {a b : Row} (ha : ∀ i ∈ a, 0 < i)
    {L : Multiset Row} (h : ∀ c ∈ L, validRow c) (hL : 0 < L.card)
    {f : Bi} {d : Row}
    (e : RowRec.product (powers a) * f = RowRec.product (powers b) * passiveCode L d) :
    a ≤ b := by
  induction a using Multiset.induction_on generalizing b with
  | empty => exact Multiset.zero_le _
  | cons i a ih =>
    have hp := linear_prime i
    have hd : linearLabel i ∣ RowRec.product (powers b) * passiveCode L d := by
      rw [←e,powers,Multiset.map_cons,RowRec.product_cons,mul_assoc]
      exact dvd_mul_right _ _
    have k := ha i (Multiset.mem_cons_self ..)
    have hm := linear_member ((hp.dvd_or_dvd hd).resolve_right (linear_not_passive k h hL d))
    obtain ⟨b',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [powers,Multiset.map_cons,RowRec.product_cons,mul_assoc] at e
    exact Multiset.cons_le_cons i (ih (fun j hj => ha j (Multiset.mem_cons_of_mem hj))
      (mul_left_cancel₀ hp.ne_zero e))

end D7.Zero
end

-- Original module D7.ZeroFlipExtract
/-!
# Recovery of the active factors before subtraction of the correction

The factor for the side with no positive children absorbs neither an
irreducible zero-row polynomial nor a linear label factor. These tests
recover the entire contribution of the opposite side. The remaining
polynomial is then determined on its own.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

structure Passive (s : Trunk.Side) : Prop where
  empty : positive s = 0
  present : 0 < (zeroRows s).card
  corrected : 1 < (zeroRows s).card ∨ direct s ≠ 0

def passivePart (s : Trunk.Side) := passiveCode (zeroRows s) (direct s)
def activePart (s : Trunk.Side) := rowPack (zeroRows s) (packetLabels s)
def coupledCode (s t : Trunk.Side) := activePart s * passivePart t

lemma packet_positive (s : Trunk.Side) : ∀ i ∈ packetLabels s, 0 < i := by
  intro i hi
  obtain ⟨c,hc,hi⟩ := Lock.mem_sum _ hi
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hc
  rw [packet,Multiset.mem_cons] at hp
  rcases hp with rfl|hp
  · exact State.direct_pos s hi
  obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hk
  exact row_pos b i hi

variable {s t u v : Trunk.Side}

lemma passive_exclude (ht : Passive t) {c : Row} (hc : validRow c) :
    ¬ crest c ∣ passivePart t :=
  crest_not_passive hc (fun _ h => valid_zero h) ht.present (fun _ h => State.direct_pos t h)
    ht.corrected

lemma crest_with_passive {l k : Multiset Row} (a b : Multiset Uni)
    (hl : ∀ c ∈ l, validRow c) (hk : ∀ c ∈ k, validRow c) (hv : Passive v)
    (he : crests l * RowRec.product a * passivePart t =
      crests k * RowRec.product b * passivePart v) : l ≤ k := by
  induction l using Multiset.induction_on generalizing k with
  | empty => exact Multiset.zero_le _
  | cons c l ih =>
    have h := hl c (Multiset.mem_cons_self ..)
    have p := (crest_irreducible h).prime
    have hd : crest c ∣ crests k * RowRec.product b * passivePart v := by
      rw [←he,crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc,mul_assoc]
      exact dvd_mul_right _ _
    have ht := (p.dvd_or_dvd hd).resolve_right (passive_exclude hv h)
    have hm := crest_hit h hk ((p.dvd_or_dvd ht).resolve_right (crest_not_linear h _))
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at he
    have hnext := mul_left_cancel₀ p.ne_zero he
    rw [←mul_assoc,←mul_assoc] at hnext
    exact Multiset.cons_le_cons c (ih (fun i hi => hl i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hk i (Multiset.mem_cons_of_mem hi)) hnext)

lemma active_extracted (ht : Passive t) (hv : Passive v) (e : coupledCode s t = coupledCode u v) :
    zeroRows s = zeroRows u ∧ packetLabels s = packetLabels u ∧ passivePart t = passivePart v := by
  unfold coupledCode activePart rowPack at e
  have h (s : Trunk.Side) : ∀ c ∈ zeroRows s, validRow c := fun _ hc => valid_zero hc
  have eq := le_antisymm (crest_with_passive _ _ (h s) (h u) hv e)
    (crest_with_passive _ _ (h u) (h s) ht e.symm)
  rw [eq,mul_assoc,mul_assoc] at e
  have el := mul_left_cancel₀ (crests_monic _).ne_zero e
  have hl := le_antisymm (labels_compare_passive (packet_positive s) (h v) hv.present el)
    (labels_compare_passive (packet_positive u) (h t) ht.present el.symm)
  rw [hl] at el
  exact ⟨eq,hl,mul_left_cancel₀ (RowRec.product_monic _).ne_zero el⟩

lemma passive_extracted (h : passivePart t = passivePart v) (es : widths t = widths v)
    (ha : (direct t).card = (direct v).card) :
    zeroRows t = zeroRows v ∧ direct t = direct v := by
  have hr := congrArg Multiset.card es
  rw [zero_widths,zero_widths] at hr
  have hm : rowTotal (zeroRows t) = rowTotal (zeroRows v) := congrArg Multiset.sum es
  rw [passivePart,passivePart,passiveCode,passiveCode,hr,hm,ha] at h
  have e := add_right_cancel h
  unfold rowPack at e
  have k (s : Trunk.Side) : ∀ c ∈ zeroRows s, validRow c := fun _ hc => valid_zero hc
  have he := le_antisymm (crest_compare_linear _ _ (k t) (k v) e)
    (crest_compare_linear _ _ (k v) (k t) e.symm)
  rw [he] at e
  have eq := RowRec.product_injective (mul_left_cancel₀ (crests_monic _).ne_zero e)
  refine ⟨he,Multiset.map_injective (f:=fun i : ℕ => (1+X : Uni)^i) ?_ eq⟩
  intro i j h
  have H := congrArg (fun p : Uni => p.coeff 1) h
  simpa [coeff_one_add_X_pow] using H

end D7.Zero
end

-- Original module D7.ZeroFlipSample
/-!
# Clearing the highest coefficient with a passive side

The exponents cleared at a side depend only on the number of zero
children and the number of terminals, including all direct terminals.
Thus their joint value does not require an orientation in advance.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {b d : ℚ}

def scaleCode (d b : ℚ) (s : Trunk.Side) :=
  d^(zeroRows s).card * b^((terminals s).card+(zeroRows s).card)

def rootCode (z : ℚ) (s : Trunk.Side) := ((positive s).map fun p => z^p.1).prod

lemma terminal_exponent (s : Trunk.Side) :
    (terminals s).card = rowTotal (zeroRows s) + (packetLabels s).card := by
  rw [packet_parts,Multiset.card_add,State.dark_size]
  rfl

lemma scale_clear (d b : ℚ) (L : Multiset Row) :
    ((L.map Multiset.card).map fun n => d*b^(n+1)).prod = d^L.card*b^(rowTotal L+L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp [rowTotal]
  | cons c L ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,ih,Multiset.card_cons,
      rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,pow_succ,
      pow_add,pow_add,pow_add,pow_succ]
    ring

lemma selected_scale (hb : 0 < b) (hd : 0 < d) (s : Trunk.Side) :
    rootCode (1+d) s * atPair d b (activePart s) =
      scaleCode d b s * selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) s := by
  rw [activePart,rowPack,D7.HomRules.map_mul,crests_sample hb hd,scale_clear,powers_sample,
    clear_terminals hb,scaleCode,terminal_exponent,selectedMass,packet_terminals,←packetLabels,
    rootCode,darkFactors]
  unfold darkMass
  simp only [pow_add]
  ring

lemma extra_scale (hb : 0 < b) (hd : 0 < d) {r : ℕ} (hr : 0 < r) (m p : ℕ) :
    atPair d b (extraCode r m p) = b * (d^r*b^(m+p+r)) *
      ((if p=0 then ((1+b⁻¹)/d)^r else 0) + ((1+b⁻¹)/d)*(-1)^r) := by
  have e : atPair d b (C X) = d := (eval₂_C _ _).trans (show evalRingHom d X=d from eval_X)
  have f : atPair d b X=b := eval₂_X _ _
  have g : d^(r-1)=d^r/d := by rw [eq_div_iff hd.ne',←pow_succ,Nat.sub_add_cancel hr]
  have k : (1+b⁻¹)/d = (b+1)/(b*d) := by field_simp
  unfold extraCode
  split_ifs with hp
  · subst p
    simp only [D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_neg,D7.HomRules.map_one,D7.HomRules.map_pow,
      e,f,g,k,div_pow,mul_pow,pow_add,pow_succ]
    field_simp
    ring
  simp only [D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_neg,D7.HomRules.map_one,D7.HomRules.map_pow,
    D7.HomRules.map_zero,e,f,g,k,pow_add]
  field_simp
  ring

variable {s t u v : Trunk.Side}

lemma labels_passive (h : positive t = 0) : packetLabels t = direct t := by
  simp [packetLabels,packet,h]

lemma passive_scale (hb : 0 < b) (hd : 0 < d) (ht : Passive t) :
    atPair d b (passivePart t) = b * scaleCode d b t *
      (b⁻¹ * selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) t + adjustment ((1+b⁻¹)/d) t) := by
  have a := selected_scale hb hd t
  rw [rootCode,ht.empty,Multiset.map_zero,Multiset.prod_zero,one_mul,activePart,
    labels_passive ht.empty] at a
  have he : effective t = (direct t).card := by simp [effective,ht.empty]
  rw [passivePart,passiveCode,D7.HomRules.map_add,a,extra_scale hb hd ht.present,adjustment,
    ite_eq_left ht.empty,he,scaleCode,terminal_exponent,labels_passive ht.empty]
  field_simp

lemma coupled_sample (hb : 0 < b) (hd : 0 < d) (hs : positive s ≠ 0) (ht : Passive t) :
    rootCode (1+d) s * atPair d b (coupledCode s t) =
      b * (scaleCode d b s * scaleCode d b t) *
        testMass b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [coupledCode,D7.HomRules.map_mul,←mul_assoc,selected_scale hb hd,passive_scale hb hd ht,
    testMass,clean_lit hs _]
  ring

end D7.Zero
end

-- Original module D7.ZeroFlipInvariant
/-!
# Recognition of the two parts of a corrected highest coefficient

The orientation used for extracting the highest coefficient need not
be the orientation of the weighted forest. The shared scales and the
positive-root power remain invariant without this compatibility.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma combined_widths (m : Trunk.Match s t u v) (n : nu s t=2) :
    widths s + widths t = widths u + widths v := by
  rcases m.double n with ⟨_,_,a,b⟩|⟨_,_,a,b⟩
  · rw [a,b]
  rw [a,b,add_comm]

lemma bright_count (m : Trunk.Match s t u v) (n : nu s t=2) :
    countBright s t = countBright u v := by
  have h := congrArg Multiset.card (m.double_types n)
  simpa only [countBright,Multiset.card_map,Multiset.card_add] using h

lemma scale_pair (m : Trunk.Match s t u v) (n : nu s t=2) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have h := congrArg Multiset.card (combined_widths m n)
  simp only [Multiset.card_add,zero_widths] at h
  have k := congrArg Multiset.card m.tips
  simp only [Multiset.card_add] at k
  unfold scaleCode
  rw [mul_mul_mul_comm,mul_mul_mul_comm (d^(zeroRows u).card),←pow_add,←pow_add,
    ←pow_add,←pow_add,h]
  congr 2
  omega

lemma test_mass_swap (x z a : ℚ) (s t : Trunk.Side) :
    testMass x z a s t = testMass x z a t s := by
  unfold testMass
  ring

lemma general_mass (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (x z a : ℚ) (hx : x ≠ 0) (ha : (z-1)*a=1+x) :
    testMass x z a s t = testMass x z a u v := by
  rcases align_from_double m n with e|e
  · exact mass_equation m e h _ _ _ hx ha
  exact (mass_equation (exchange_right m) e h _ _ _ hx ha).trans (test_mass_swap _ _ _ _ _)

lemma root_one (m : Trunk.Match s t u v) (n : nu s t=2)
    (ht : Passive t) (hv : Passive v) (z : ℚ) :
    rootCode z s = rootCode z u := by
  have k := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) (m.double_types n)
  simpa only [rootCode,ht.empty,hv.empty,add_zero,Multiset.map_map,Function.comp_def,childType] using k

lemma other_active {t : Trunk.Side} (h : 2 ≤ countBright s t) (ht : Passive t) : positive s ≠ 0 := by
  intro hs
  simp [countBright,hs,ht.empty] at h

theorem coupled_code_eq (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hv : Passive v) : coupledCode s t = coupledCode u v := by
  have hs := other_active h ht
  have hu := other_active (h.trans_eq (bright_count m n)) hv
  apply positive_ext
  intro d b hd hb
  have h0 := zero_lt_one.trans hb
  have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have hn : 0 < rootCode (1+d) s := rational_prod_pos _ _ (by intros;positivity)
  apply mul_left_cancel₀ hn.ne'
  rw [coupled_sample h0 hd hs ht,root_one m n ht hv,coupled_sample h0 hd hu hv,
    scale_pair m n,general_mass m n h _ _ _ (inv_ne_zero h0.ne') he]

theorem coupled_recover (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hv : Passive v) :
    zeroRows s = zeroRows u ∧ zeroRows t = zeroRows v ∧ direct t = direct v ∧
      packetLabels s = packetLabels u := by
  obtain ⟨ha,hp,he⟩ := active_extracted ht hv (coupled_code_eq m n h ht hv)
  have hw := combined_widths m n
  have hs : widths s = widths u := congrArg (Multiset.map Multiset.card) ha
  rw [hs] at hw
  have hw' := add_left_cancel hw
  have hm := congrArg Multiset.card m.tips
  simp only [Multiset.card_add,terminal_exponent,hp,ha,labels_passive ht.empty,
    labels_passive hv.empty] at hm
  have hl : rowTotal (zeroRows t) = rowTotal (zeroRows v) := congrArg Multiset.sum hw'
  obtain ⟨hz,hk⟩ := passive_extracted he hw' (by omega)
  exact ⟨ha,hz,hk,hp⟩

end D7.Zero
end

-- Original module D7.ZeroFlipTotals
/-!
# All double stars with at least two positive children

Neither the allocation of the positive children nor the standing of
a centre with a single neighbour is assumed. If the correction is
visible it identifies the two sides separately. Otherwise the initial
form gives the full zero-row union and the branching hints give the
direct labels.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

def MixedTotals (s t u v : Trunk.Side) : Prop :=
  zeroRows s + zeroRows t = zeroRows u + zeroRows v ∧
    direct s + direct t = direct u + direct v

lemma mixed_totals_swap_right (e : MixedTotals s t v u) : MixedTotals s t u v := by
  rw [MixedTotals,add_comm (zeroRows u),add_comm (direct u)]
  exact e

lemma mixed_totals_swap_left (e : MixedTotals t s u v) : MixedTotals s t u v := by
  rw [MixedTotals,add_comm (zeroRows s),add_comm (direct s)]
  exact e

lemma unclean_passive (hw : widths s ≠ 0) (hs : ¬ CleanSide s) : Passive s := by
  have he := not_not.mp (mt clean_lit hs)
  have hc := Multiset.card_pos.mpr hw
  rw [zero_widths] at hc
  refine ⟨he,hc,?_⟩
  by_cases hd : direct s = 0
  · left
    by_contra! h
    have eq : (zeroRows s).card = 1 := by omega
    apply hs
    intro a
    simp [adjustment,he,effective,hd,eq]
  exact .inr hd

lemma passive_pair (n : nu s t=2) (hs : ¬CleanPair s t) : Passive s ∨ Passive t := by
  obtain ⟨_,_,l,r⟩ := (nu_two s t).mp n
  by_cases h : CleanSide s
  · exact .inr (unclean_passive r (fun ht => hs ⟨h,ht⟩))
  exact .inl (unclean_passive l h)

lemma regular_pair (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (hp : CleanPair s t) :
    CleanPair u v ∧ zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  rcases align_from_double m n with e|e
  · exact ⟨clean_transfer m e h hp,clean_zero_rows m e h hp⟩
  rw [add_comm (zeroRows u)]
  exact ⟨(clean_transfer (exchange_right m) e h hp).symm,
    clean_zero_rows (exchange_right m) e h hp⟩

lemma clean_marked (hw : widths s ≠ 0) (hs : CleanSide s) (h : ¬2 ≤ (children s).card) :
    direct s = 0 := by
  have hp := Multiset.card_pos.mpr hw
  rw [zero_child_count] at h
  have he : positive s = 0 := Multiset.card_eq_zero.mp (by omega)
  by_contra hd
  have hf : effective s ≠ 0 := by simp [effective,he,hd]
  have e := hs 1
  rw [adjustment,ite_eq_left he,ite_eq_right hf,zero_add,one_mul] at e
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) e

lemma clean_direct (hw : widths s ≠ 0) (hx : widths u ≠ 0) (hs : CleanSide s)
    (hu : CleanSide u) (he : matchedSide s u) : direct s = direct u := by
  by_cases h : 2 ≤ (children s).card
  · exact he.2 h
  rw [clean_marked hw hs h,clean_marked hx hu (by rwa [←he.1])]

lemma regular_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (hp : CleanPair s t) : MixedTotals s t u v := by
  obtain ⟨hk,e⟩ := regular_pair m n h hp
  obtain ⟨_,_,hs,ht⟩ := (nu_two s t).mp n
  obtain ⟨_,_,hu,hv⟩ := (nu_two u v).mp (m.nu_eq.symm.trans n)
  refine ⟨e,?_⟩
  rcases branching_centres m with ⟨a,b⟩|⟨a,b⟩
  · rw [clean_direct hs hu hp.1 hk.1 a,clean_direct ht hv hp.2 hk.2 b]
  rw [clean_direct hs hv hp.1 hk.2 a,clean_direct ht hu hp.2 hk.1 b,add_comm]

lemma active_branching (h : 2 ≤ countBright s t) (ht : Passive t) : 2 ≤ (children s).card := by
  rw [countBright,ht.empty,Multiset.card_zero] at h
  rw [zero_child_count]
  omega

lemma passive_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hv : Passive v) : MixedTotals s t u v := by
  obtain ⟨a,b,d,_⟩ := coupled_recover m n h ht hv
  have hs := active_branching h ht
  have hu := active_branching (h.trans_eq (bright_count m n)) hv
  refine ⟨congrArg₂ (·+·) a b,?_⟩
  rcases branching_centres m with ⟨l,r⟩|⟨l,r⟩
  · rw [l.2 hs,d]
  rw [l.2 hs,r.2 (by rwa [r.1]),add_comm]

lemma corrected_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hk : Passive u ∨ Passive v) : MixedTotals s t u v := by
  rcases hk with hu|hv
  · exact mixed_totals_swap_right (passive_totals (exchange_right m) n h ht hu)
  exact passive_totals m n h ht hv

theorem mixed_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t) :
    MixedTotals s t u v := by
  by_cases hc : CleanPair s t
  · exact regular_totals m n h hc
  have n' := m.nu_eq.symm.trans n
  have hk : ¬CleanPair u v := fun k =>
    hc (regular_pair m.symm n' (h.trans_eq (bright_count m n)) k).1
  have hv := passive_pair n' hk
  rcases passive_pair n hc with hs|ht
  · have h' : 2 ≤ countBright t s := by rwa [countBright,add_comm]
    exact mixed_totals_swap_left (corrected_totals (exchange_left m)
      ((exchange_left m).nu_eq.trans n') h' hs hv)
  exact corrected_totals m n h ht hv

end D7.Zero
end

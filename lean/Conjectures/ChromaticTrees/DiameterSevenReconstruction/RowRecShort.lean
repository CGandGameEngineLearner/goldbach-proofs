import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecSpan

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Jets
section
/-!
The two consecutive missing coefficients in Section 22. Rolle's theorem
with multiplicities gives splitting for each derivative. A strict
Laguerre inequality away from the roots rules out a double derivative
zero there. The last statement accepts vector-valued differences.
-/

open Polynomial
namespace D7.Jets

theorem split_derivative {p : ℝ[X]} (hs : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hs ⊢
  have h := card_roots_le_derivative p
  have h' := card_roots' (derivative p)
  rw [natDegree_derivative] at h' ⊢
  omega

noncomputable def lag (p : ℝ[X]) (x : ℝ) : ℝ :=
  (eval x (derivative p))^2 - eval x p * eval x (derivative (derivative p))

lemma lag_factor (p : ℝ[X]) (a x : ℝ) :
    lag ((X - C a) * p) x = (eval x p)^2 + (x-a)^2 * lag p x := by
  simp [lag, derivative_mul]
  ring

noncomputable def product (c : ℝ) (s : Multiset ℝ) : ℝ[X] :=
  C c * (s.map fun a => X - C a).prod

lemma product_cons (c a : ℝ) (s : Multiset ℝ) :
    product c (a ::ₘ s) = (X - C a) * product c s := by
  simp [product, mul_left_comm]

lemma lag_nonneg (c x : ℝ) (s : Multiset ℝ) : 0 ≤ lag (product c s) x := by
  induction s using Multiset.induction_on with
  | empty => simp [lag, product]
  | cons a s ih =>
    rw [product_cons, lag_factor]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) ih)

lemma lag_strict (c x : ℝ) (s : Multiset ℝ) (hs : 0 < s.card)
    (hne : eval x (product c s) ≠ 0) : 0 < lag (product c s) x := by
  cases s using Multiset.induction_on with
  | empty => simp at hs
  | cons a s =>
    rw [product_cons, eval_mul] at hne
    rw [product_cons, lag_factor]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (right_ne_zero_of_mul hne))
      (mul_nonneg (sq_nonneg _) (lag_nonneg c x s))

theorem multiple {p : ℝ[X]} (hs : p.Splits) (hn : 0 < p.natDegree) {x : ℝ}
    (h1 : eval x (derivative p) = 0) (h2 : eval x (derivative (derivative p)) = 0) :
    eval x p = 0 := by
  by_contra h
  have he : p = product p.leadingCoeff p.roots := hs.eq_prod_roots
  have hc : 0 < p.roots.card := by rwa [← hs.natDegree_eq_card_roots]
  have h0 : 0 < lag p x := by
    conv_rhs => rw [he]
    apply lag_strict _ _ _ hc
    rwa [← he]
  simp [lag, h1, h2] at h0

theorem two_missing {p : ℝ[X]} (hs : p.Splits) (d : ℕ)
    (hn : d+2 ≤ p.natDegree) (h1 : p.coeff (d+1) = 0)
    (h2 : p.coeff (d+2) = 0) : p.coeff d = 0 := by
  induction d generalizing p with
  | zero =>
    rw [coeff_zero_eq_eval_zero]
    apply multiple hs (by omega)
    · rw [← coeff_zero_eq_eval_zero, coeff_derivative, h1, zero_mul]
    · rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative, h2,
        zero_mul, zero_mul]
  | succ d ih =>
    have hh := ih (split_derivative hs) (by rw [natDegree_derivative]; omega)
      (by rw [coeff_derivative, h1, zero_mul])
      (by rw [coeff_derivative, h2, zero_mul])
    rw [coeff_derivative] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by positivity)

theorem obstruction {V : Type*} [AddCommGroup V] [Module ℝ V]
    {p q : ℝ[X]} {f g : V} {d h : ℕ} (x : ℝ)
    (hd : 0 < d) (hl : d+2 < h) (hp : p.natDegree = d)
    (hq : d+2 ≤ q.natDegree) (hs : q.Splits) (hf : f ≠ 0)
    (hj : ∀ i : ℕ, 0 < i → i < h →
      (taylor x p).coeff i • f + (taylor x q).coeff i • g = 0) : False := by
  have hd' : (taylor x p).natDegree = d := by rw [natDegree_taylor, hp]
  have hc : (taylor x p).coeff d ≠ 0 := by
    rw [← hd', ← leadingCoeff, leadingCoeff_ne_zero]
    intro he
    rw [he, natDegree_zero] at hd'
    omega
  have hm := hj d hd (by omega)
  have hg : g ≠ 0 := by
    intro hg
    rw [hg, smul_zero, add_zero, smul_eq_zero] at hm
    exact hm.elim hc hf
  have vanish (i : ℕ) (hi : d < i) (hi' : i < h) : (taylor x q).coeff i = 0 := by
    have ht := hj i (by omega) hi'
    rw [coeff_eq_zero_of_natDegree_lt (hd'.trans_lt hi), zero_smul, zero_add,
      smul_eq_zero] at ht
    exact ht.resolve_right hg
  have hz := two_missing (hs.taylor x) d (by rwa [natDegree_taylor])
    (vanish _ (by omega) (by omega)) (vanish _ (by omega) hl)
  rw [hz, zero_smul, add_zero, smul_eq_zero] at hm
  exact hm.elim hc hf

end D7.Jets
end

-- Original module D7.RowRecRolle
/-!
# The common high multiplicity test from actual row differences

Reduce the cleared cross equation modulo the h-th power of one linear
factor. Over the reals the remaining size product splits, so the two
missing Taylor coefficients trigger the Rolle obstruction.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L M : Multiset ℕ} {h p : ℕ} {f g : Vector}

lemma kernel_degree (hp : h≤L.count p) :
    (kernel L h p).natDegree=L.card-h := by
  have hn : kernel L h p≠0 := by
    intro he
    have eq := kernel_clear L h p hp
    rw [he,mul_zero] at eq
    exact (base_monic L).ne_zero eq.symm
  have he := congrArg natDegree (kernel_clear L h p hp)
  rw [natDegree_mul (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _)) hn,
    natDegree_pow,lin,natDegree_X_add_C,mul_one,base_degree] at he
  omega

lemma kernel_splits (hp : h≤L.count p) :
    ((kernel L h p).map (Rat.castHom ℝ)).Splits := by
  have split : (base L).Splits := by
    rw [base_product]
    apply Splits.prod
    intro i _
    exact (Splits.of_natDegree_le_one (natDegree_X_add_C (i:ℚ)).le).pow _
  have hs : (kernel L h p).Splits := by
    apply Splits.of_dvd split (base_monic L).ne_zero
    exact ⟨lin p^h,by rw [mul_comm,kernel_clear L h p hp]⟩
  exact hs.map _

lemma Relation.local_remainder (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h≤L.count p) (hq : h≤M.count p) :
    ∃ a : ℚ, lin p^h ∣ C (eval 0 (base M)*f p)*kernel L h p +
      C (eval 0 (base L)*g p)*kernel M h p - C a := by
  let P := base L
  let Q := base M
  let U := column L h f
  let V := column M h g
  let a := eval 0 P
  let b := eval 0 Q
  let u := eval 0 U
  let v := eval 0 V
  have hl : lin p^h ∣ U-C (f p)*kernel L h p :=
    (pow_dvd_pow _ hp).trans (remainder_dvd h f (Multiset.count_pos.mp (s.pos.trans_le hp)))
  have hr : lin p^h ∣ V-C (g p)*kernel M h p :=
    (pow_dvd_pow _ hq).trans (remainder_dvd h g (Multiset.count_pos.mp (s.pos.trans_le hq)))
  have hd : lin p^h ∣ (U-C u)*Q+P*(V-C v) :=
    dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ hq).trans factor_dvd) _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ hp).trans factor_dvd) _)
  have hc : (U-C u)*(Q-C b)+(P-C a)*(V-C v)=0 := cross_clear r.cross
  refine ⟨b*u+a*v,?_⟩
  change lin p^h ∣ C (b*f p)*kernel L h p + C (a*g p)*kernel M h p-C (b*u+a*v)
  convert dvd_sub hd (dvd_add (dvd_mul_of_dvd_right hl (C b)) (dvd_mul_of_dvd_right hr (C a))) using 1
  simp only [map_add,map_mul]
  linear_combination -hc

lemma local_taylor {P Q : Poly} {a u v : ℚ}
    (hd : lin p^h ∣ C u*P + C v*Q-C a) (i : ℕ) (hi : 0 < i) (hlt : i<h) :
    (taylor (-(p:ℚ)) P).coeff i*u+(taylor (-(p:ℚ)) Q).coeff i*v=0 := by
  obtain ⟨R,hR⟩ := hd
  have eq : (taylor (-(p:ℚ))) (lin p)=X := by
    rw [lin,map_add,taylor_X,taylor_C,map_neg]
    ring
  have hc := congrArg (taylor (-(p:ℚ))) hR
  rw [map_sub,map_add,taylor_mul,taylor_mul,taylor_mul,taylor_pow,eq,taylor_C,taylor_C,
    taylor_C] at hc
  have hz := congrArg (fun R : Poly => R.coeff i) hc
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C,ite_eq_right hi.ne',
    coeff_X_pow_mul',ite_eq_right (not_le.mpr hlt)] at hz
  linear_combination hz

theorem Relation.common_high (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h≤L.count p) (hq : h≤M.count p) (hf : f p≠0)
    (gap : L.card-h+2<h) (long : L.card-h+2≤M.card-h) : False := by
  obtain ⟨a,ha⟩ := r.local_remainder s hp hq
  let φ := Rat.castHom ℝ
  let u := eval 0 (base M)*f p
  let v := eval 0 (base L)*g p
  have hu : φ u ≠ 0 := Rat.cast_ne_zero.mpr (mul_ne_zero (base_at_zero s.right) hf)
  apply D7.Jets.obstruction (p:=(kernel L h p).map φ) (q:=(kernel M h p).map φ)
    (f:=φ u) (g:=φ v) (φ (-(p:ℚ))) (Nat.sub_pos_of_lt s.upper) gap
    (by rw [natDegree_map,kernel_degree hp]) (by rw [natDegree_map,kernel_degree hq]; exact long)
    (kernel_splits hq) hu
  intro i hi lt
  rw [←Polynomial.map_taylor,←Polynomial.map_taylor,coeff_map,coeff_map,smul_eq_mul,
    smul_eq_mul,←map_mul,←map_mul,←map_add,local_taylor ha i hi lt,map_zero]

theorem DifferentData.common_high {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) (hp : p ∈ moving (profile A) (differences A U h))
    (hq : h≤(group B p).card) (gap : A.card-h+2<h) (long : A.card-h+2≤B.card-h) : False := by
  have hm := moving_cost (fun z => (e.relation o z).left) hp
  obtain ⟨_,z,hz⟩ := moving_mem.mp hp
  rw [group_card] at hq
  exact (e.relation o z).common_high (e.sizes o) hm hq hz
    (by rwa [profile_card]) (by rwa [profile_card,profile_card])

end D7.RowRec
end

-- Original module D7.RowRecPolar
/-!
# Polarizing lower moments of actual rows

A rational direction may be replaced by x+t y. Extracting coefficients
then gives every mixed moment of the same total degree. In particular a
basis direction records the multiplicity of one specified label.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def coordinate (i j : ℕ) : ℚ := if i=j then 1 else 0

lemma form_coordinate (i : ℕ) (c : Row) : form (coordinate i) c=(c.count i:ℚ) := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons j c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.count_cons]
    by_cases h : i=j <;> simp [coordinate,h,add_comm]

lemma form_linear (x y : Vector) (t : ℚ) (c : Row) :
    form (fun i => x i+t*y i) c=form x c+t*form y c := by
  rw [form,Multiset.sum_map_add,Multiset.sum_map_mul_left]; rfl

def rowMoment (W : Side) (z : Vector) (k : ℕ) := moment (W.map (form z)) k

def Below (W U : Side) (h : ℕ) : Prop :=
  ∀ z k, 0<k → k<h → rowMoment W z k=rowMoment U z k

lemma Below.symm {W U : Side} {h : ℕ} (h₀ : Below W U h) : Below U W h :=
  fun z k hk lt => (h₀ z k hk lt).symm

lemma rowMoment_cons (c : Row) (W : Side) (z : Vector) (k : ℕ) :
    rowMoment (c ::ₘ W) z k=(form z c)^k+rowMoment W z k := by
  rw [rowMoment,Multiset.map_cons,moment_cons]; rfl

lemma rowMoment_add (W U : Side) (z : Vector) (k : ℕ) :
    rowMoment (W+U) z k=rowMoment W z k+rowMoment U z k := by
  simp [rowMoment,moment]

lemma Below.cancel {W U : Side} {h : ℕ} (h₀ : Below W U h) : Below (W-U) (U-W) h := by
  intro z k hk lt
  apply add_right_cancel (b:=rowMoment (W∩U) z k)
  rw [←rowMoment_add,←rowMoment_add,Multiset.sub_add_inter,Multiset.inter_comm,
    Multiset.sub_add_inter,h₀ z k hk lt]

lemma affine_coeff (a b : ℚ) (i j : ℕ) :
    ((C a+C b*X)^(i+j)).coeff j = ((i+j).choose j:ℚ)*a^i*b^j := by
  by_cases hb : b=0
  · subst b
    rw [map_zero,zero_mul,add_zero,←map_pow,coeff_C]
    cases j <;> simp
  have e : C a+C b*X=C b*(X+C (a/b)) := by
    rw [mul_add,←map_mul,mul_div_cancel₀ _ hb,add_comm]
  rw [e,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow,Nat.add_sub_cancel,pow_add,div_pow]
  field_simp

def affineSum (W : Side) (x y : Vector) (k : ℕ) : Poly :=
  (W.map fun c => (C (form x c)+C (form y c)*X)^k).sum

def mixed (W : Side) (x y : Vector) (i j : ℕ) :=
  (W.map fun c => (form x c)^i*(form y c)^j).sum

lemma affine_eval (W : Side) (x y : Vector) (t : ℚ) (k : ℕ) :
    eval t (affineSum W x y k)=rowMoment W (fun i => x i+t*y i) k := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment,affineSum]
  | cons c W ih =>
    rw [affineSum,Multiset.map_cons,Multiset.sum_cons,eval_add,←affineSum,ih,rowMoment_cons,
      form_linear,eval_pow,eval_add,eval_mul,eval_X,eval_C,eval_C,mul_comm (form y c)]

lemma affine_extract (W : Side) (x y : Vector) (i j : ℕ) :
    (affineSum W x y (i+j)).coeff j = ((i+j).choose j : ℚ)*mixed W x y i j := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,affineSum]
  | cons c W ih =>
    rw [affineSum,Multiset.map_cons,Multiset.sum_cons,coeff_add,←affineSum,ih,affine_coeff]
    unfold mixed
    rw [Multiset.map_cons,Multiset.sum_cons]
    ring

theorem Below.mixed {W U : Side} {h : ℕ} (h₀ : Below W U h) (x y : Vector) (i j : ℕ)
    (pos : 0 < i+j) (lt : i+j<h) : mixed W x y i j=mixed U x y i j := by
  have h : affineSum W x y (i+j)=affineSum U x y (i+j) := by
    apply Polynomial.funext
    intro t
    rw [affine_eval,affine_eval,h₀ _ _ pos lt]
  apply mul_left_cancel₀ (show ((i+j).choose j : ℚ)≠0 from
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [←affine_extract,←affine_extract,h]

theorem Below.aggregate {W U : Side} {h : ℕ} (h₀ : Below W U h) (hh : 2≤h) :
    W.sum=U.sum := by
  apply Multiset.ext'
  intro i
  apply Nat.cast_injective (R:=ℚ)
  rw [←form_coordinate,←form_coordinate,form_sum,form_sum]
  exact h₀ (coordinate i) 1 (by decide) hh

theorem Below.recover {W U : Side} {h : ℕ} (h₀ : Below W U h)
    (same : W.card=U.card) (lt : W.card<h) : W=U := by
  apply separate_rows
  intro r
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,same]
  · intro j hj hle
    rw [Multiset.card_map] at hle
    exact h₀ _ j hj (hle.trans_lt lt)

end D7.RowRec
end

-- Original module D7.RowRecHits
/-!
# A label used in few rows

The first unavailable elementary coefficient detects how many rows
contain the label. Positivity is used only for the nonzero integer
entries of that coordinate.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def hits (W : Side) (a : ℕ) := W.filter fun c => a∈c

def multiplicities (W : Side) (a : ℕ) := (hits W a).map (fun c => c.count a)

def level (W : Side) (a v : ℕ) := W.filter fun c => v=c.count a

lemma hits_mem {W : Side} {a : ℕ} {c : Row} : c∈hits W a ↔ c∈W ∧ a∈c :=
  Multiset.mem_filter

lemma mult_pos {W : Side} {a v : ℕ} (hv : v∈multiplicities W a) : 0<v := by
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hv
  exact Multiset.count_pos.mpr (hits_mem.mp hc).2

lemma mult_card (W : Side) (a : ℕ) : (multiplicities W a).card=(hits W a).card :=
  Multiset.card_map _ _

lemma mult_level (W : Side) (a v : ℕ) (hv : 0<v) :
    (multiplicities W a).count v=(level W a v).card := by
  rw [multiplicities,Multiset.count_map,hits,Multiset.filter_filter,level]
  congr 1
  apply Multiset.ext'
  intro c
  rw [Multiset.count_filter,Multiset.count_filter]
  by_cases he : v=c.count a
  · have hc : a∈c := Multiset.count_pos.mp (he ▸ hv)
    simp [he,hc]
  · simp [he]

lemma positive_elementary (L : Multiset ℚ) (pos : ∀ x∈L, 0<x) (i : ℕ) :
    0≤(elementary L).coeff i ∧ (i≤L.card → 0<(elementary L).coeff i) := by
  induction L using Multiset.induction_on generalizing i with
  | empty =>
    cases i <;> simp [elementary,coeff_one]
  | cons a L ih =>
    have ha := pos a (Multiset.mem_cons.mpr (Or.inl rfl))
    have hpos : ∀ x∈L, 0<x := fun x hx => pos x (Multiset.mem_cons.mpr (Or.inr hx))
    cases i with
    | zero => simp [elementary_zero]
    | succ i =>
      rw [elementary_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,
        Multiset.card_cons]
      have h₁ := ih hpos (i+1)
      have h₂ := ih hpos i
      exact ⟨add_nonneg h₁.1 (mul_nonneg ha.le h₂.1),fun h => add_pos_of_nonneg_of_pos h₁.1 (mul_pos ha (h₂.2 (by omega)))⟩

lemma positive_moment_bound {L M : Multiset ℚ} {h : ℕ}
    (pos : ∀ x∈M, 0<x) (len : L.card+1<h)
    (same : ∀ j, 0<j → j<h → moment L j=moment M j) : M.card≤L.card := by
  by_contra! lt
  have hz := newton_low same (L.card+1) len
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (elementary_bound L))] at hz
  exact (positive_elementary M pos _).2 lt |>.ne hz

lemma positive_moments {L M : Multiset ℚ} {h : ℕ}
    (posL : ∀ x∈L, 0<x) (posM : ∀ x∈M, 0<x) (len : L.card+1<h)
    (same : ∀ j, 0<j → j<h → moment L j=moment M j) : L=M := by
  have hle := positive_moment_bound posM len same
  have hge := positive_moment_bound (M:=L) (L:=M) (h:=h) posL (by omega)
    (fun j hj lt => (same j hj lt).symm)
  exact moments_determine (le_antisymm hge hle) (fun j hj lt => same j hj (by omega))

lemma coordinate_moments (W : Side) (a j : ℕ) (hj : 0<j) :
    moment ((multiplicities W a).map (Nat.cast : ℕ → ℚ)) j=rowMoment W (coordinate a) j := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment,hits,multiplicities]
  | cons c W ih =>
    rw [rowMoment_cons,form_coordinate,←ih]
    unfold multiplicities hits
    by_cases h : a∈c
    · rw [Multiset.filter_cons_of_pos (p:=fun c : Row => a∈c) (a:=c) _ h,Multiset.map_cons,Multiset.map_cons,moment_cons]
    · rw [Multiset.filter_cons_of_neg (p:=fun c : Row => a∈c) (a:=c) _ h,Multiset.count_eq_zero.mpr h,Nat.cast_zero,
        zero_pow hj.ne',zero_add]

theorem Below.sparse {W U : Side} {h a : ℕ} (low : Below W U h)
    (len : (hits W a).card + 1<h) : multiplicities W a=multiplicities U a := by
  apply Multiset.map_injective (f:=Nat.cast (R:=ℚ)) Nat.cast_injective
  have pos (V : Side) : ∀ x∈(multiplicities V a).map (Nat.cast : ℕ → ℚ), 0<x := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.cast_pos.mpr (mult_pos hv)
  apply positive_moments (h:=h) (pos W) (pos U) (by rwa [Multiset.card_map,mult_card])
  intro j hj lt
  rw [coordinate_moments _ _ _ hj,coordinate_moments _ _ _ hj,low _ _ hj lt]

end D7.RowRec
end

-- Original module D7.RowRecLevels
/-!
# Recovering each nonzero coordinate level

At a fixed label, the mixed equations start at the first positive
power of that coordinate. Vandermonde inversion over its distinct
positive values isolates every level, without dividing by zero.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma level_cons (W : Side) (c : Row) (a v : ℕ) (z : Vector) (i : ℕ) :
    rowMoment (level (c ::ₘ W) a v) z i =
      (if v=c.count a then (form z c)^i else 0) + rowMoment (level W a v) z i := by
  unfold level
  by_cases hv : v=c.count a
  · rw [Multiset.filter_cons_of_pos (p:=fun c : Row => v=c.count a) (a:=c) _ hv,
      rowMoment_cons,ite_eq_left hv]
  · rw [Multiset.filter_cons_of_neg (p:=fun c : Row => v=c.count a) (a:=c) _ hv,
      ite_eq_right hv,zero_add]

lemma mixed_levels (W : Side) (a : ℕ) (z : Vector) (i n : ℕ) (S : Finset ℕ)
    (hs : ∀ c∈W, a∈c → c.count a∈S) :
    mixed W (coordinate a) z (n+1) i =
      ∑ v ∈ S, (v:ℚ)^(n+1)*rowMoment (level W a v) z i := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,level,rowMoment,moment]
  | cons c W ih =>
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,form_coordinate,
      ih (fun d hd => hs d (Multiset.mem_cons.mpr (Or.inr hd)))]
    simp only [level_cons,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq']
    by_cases hc : c.count a∈S
    · rw [ite_eq_left hc]
    · have hm : a∉c := fun ha => hc (hs c (Multiset.mem_cons.mpr (Or.inl rfl)) ha)
      rw [ite_eq_right hc,Multiset.count_eq_zero.mpr hm,Nat.cast_zero,zero_pow (by omega),
        zero_mul]

lemma level_cost (W : Side) (a : ℕ) {v : ℕ} (hv : v∈multiplicities W a) :
    (multiplicities W a).toFinset.card+(level W a v).card ≤ (hits W a).card+1 := by
  let L := multiplicities W a
  have hm : v∈L.toFinset := Multiset.mem_toFinset.mpr hv
  have hs := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  rw [←Finset.add_sum_erase L.toFinset _ hm] at hs
  have lower : (L.toFinset.erase v).card ≤ ∑ p ∈ L.toFinset.erase v, L.count p := by
    simpa using Finset.sum_le_sum (s:=L.toFinset.erase v) (f:=fun _ => (1:ℕ))
      (g:=fun p => L.count p) (fun p hp =>
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hp).2))
  rw [Finset.card_erase_of_mem hm] at lower
  rw [←mult_level W a v (mult_pos hv),←mult_card]
  change L.toFinset.card + L.count v ≤ L.card+1
  omega

lemma level_support (W : Side) (a : ℕ) :
    ∀ c∈W, a∈c → c.count a∈(multiplicities W a).toFinset := by
  intro c hc ha
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨c,hits_mem.mpr ⟨hc,ha⟩,rfl⟩)

variable {W U : Side} {h a v : ℕ}

lemma Below.level_moment (low : Below W U h) (len : (hits W a).card+1<h)
    (hv : v∈multiplicities W a) (z : Vector) (i : ℕ) (hi : i≤(level W a v).card) :
    rowMoment (level W a v) z i = rowMoment (level U a v) z i := by
  let S := (multiplicities W a).toFinset
  let d := fun b => rowMoment (level W a b) z i-rowMoment (level U a b) z i
  have hs : ∀ c∈U, a∈c → c.count a ∈ S := by
    unfold S
    rw [low.sparse len]
    exact level_support U a
  have cost : S.card+(level W a v).card<h := (level_cost W a hv).trans_lt len
  have eq (n : ℕ) (hn : n<S.card) : ∑ b ∈ S, (b:ℚ)^n * ((b:ℚ)*d b)=0 := by
    have hm := low.mixed (coordinate a) z (n+1) i (by omega) (by omega)
    rw [mixed_levels _ _ _ _ _ S (level_support W a),mixed_levels _ _ _ _ _ S hs] at hm
    rw [←sub_eq_zero,←Finset.sum_sub_distrib] at hm
    refine Eq.trans (Finset.sum_congr rfl ?_) hm
    intro b _
    unfold d
    rw [pow_succ,mul_assoc,mul_assoc,←mul_sub,←mul_sub]
  have hz := vandermonde_at S (fun b => (b:ℚ)*d b) eq v (Multiset.mem_toFinset.mpr hv)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (mult_pos hv).ne'))

theorem Below.level_eq (low : Below W U h) (len : (hits W a).card+1<h)
    (hv : v∈multiplicities W a) : level W a v=level U a v := by
  have he : (level W a v).card=(level U a v).card := by
    rw [←mult_level W _ _ (mult_pos hv),←mult_level U _ _ (mult_pos hv),low.sparse len]
  apply separate_rows
  intro r
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,he]
  · intro j _ hj
    rw [Multiset.card_map] at hj
    exact low.level_moment len hv _ j hj

theorem Below.hit_common (low : Below W U h) (len : (hits W a).card+1<h)
    {c : Row} (hc : c ∈ W) (ha : a ∈ c) : c ∈ U := by
  have hv : c.count a ∈ multiplicities W a :=
    Multiset.mem_toFinset.mp (level_support W a c hc ha)
  have h : c ∈ level W a (c.count a) := Multiset.mem_filter.mpr ⟨hc,rfl⟩
  rw [low.level_eq len hv] at h
  exact (Multiset.mem_filter.mp h).1

end D7.RowRec
end

-- Original module D7.RowRecFew
/-!
# Few rows with common deleted-constant data

Remove common rows. A matched pair cannot use the same label. If the
residual length is at most 2h-3, one side uses any specified label in
at most h-2 rows. Level recovery then forces a common row. The separate
two-row argument also handles h=2.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma hits_cons (c : Row) (W : Side) (a : ℕ) :
    (hits (c ::ₘ W) a).card = (if a∈c then 1 else 0)+(hits W a).card := by
  rw [hits,Multiset.filter_cons,Multiset.card_add]
  split <;> simp [hits]

lemma disjoint_hits {W U : Side} (same : W.map N=U.map N)
    (disjoint : ∀ c ∈ W, c ∉ U) (a : ℕ) :
    (hits W a).card+(hits U a).card ≤ W.card := by
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at same
  induction same with
  | zero => simp [hits]
  | @cons c d W U he _ ih =>
    have lower := ih (fun r hr hr' => disjoint r (Multiset.mem_cons.mpr (Or.inr hr))
      (Multiset.mem_cons.mpr (Or.inr hr')))
    have ne : c≠d := fun eq => disjoint c (Multiset.mem_cons.mpr (Or.inl rfl))
      (Multiset.mem_cons.mpr (Or.inl eq))
    have hn : ¬ (a∈c ∧ a∈d) := fun h => ne (shared_root he h.1 h.2)
    rw [hits_cons,hits_cons,Multiset.card_cons]
    split <;> split <;> simp_all only [not_true_eq_false,not_false_eq_true,and_self] <;> omega

lemma side_residual {W U : Side} (same : W.card=U.card) (ne : W≠U) : W-U≠0 := by
  intro h
  have e := Multiset.sub_add_inter W U
  have g := Multiset.sub_add_inter U W
  rw [h,zero_add] at e
  rw [Multiset.inter_comm,e] at g
  have hg := congrArg Multiset.card g
  rw [Multiset.card_add] at hg
  rw [Multiset.card_eq_zero.mp (by omega : (U-W).card=0),zero_add] at g
  exact ne g

lemma map_card {α : Type*} {f : Row → α} {W U : Side} (h : W.map f=U.map f) :
    W.card=U.card := by simpa using congrArg Multiset.card h

variable {W U : Side} {h p : ℕ}

lemma Below.few_large (low : Below W U h) (size : ∀ c∈W, 0<c.card)
    (same : W.map N=U.map N) (cap : W.card+3 ≤ 2*h) : W=U := by
  by_contra ne
  have hn := side_residual (map_card same) ne
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero hn
  have pos := size c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp pos)
  have cnt := disjoint_hits (cancel_records same) (fun _ hx => no_common hx) a
  have le := Multiset.card_le_card (Multiset.sub_le_self W U)
  have few : (hits (W-U) a).card+1<h := by
    by_contra! bad
    have hl : (hits (U-W) a).card+1<h := by omega
    have eh := congrArg Multiset.card (low.cancel.symm.sparse hl)
    rw [mult_card,mult_card] at eh
    omega
  exact no_common hc (low.cancel.hit_common few hc ha)

lemma Below.two (low : Below W U h) (hh : 2≤h) (hp : 0<p)
    (size : ∀ c∈W, c.card=p) (same : W.map N=U.map N) (card : W.card=2) : W=U := by
  have card' := (map_card same).symm.trans card
  obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp card
  obtain ⟨r,s,rfl⟩ := Multiset.card_eq_two.mp card'
  have hc := size c (by simp)
  have hd := size d (by simp)
  have roots : c+d=r+s := by simpa using low.aggregate hh
  apply two_rows (hc.symm ▸ hp) (hc.trans hd.symm) roots
  simpa using same

theorem few_rows (hh : 2≤h) (hp : 0<p) (size : ∀ c∈W, c.card=p)
    (same : W.map N=U.map N) (low : Below W U h)
    (cap : W.card≤h ∨ W.card+3≤2*h) : W=U := by
  by_cases small : W.card<h
  · exact low.recover (map_card same) small
  by_cases two : h=2
  · exact low.two hh hp size same (by omega)
  apply low.few_large _ same (by omega)
  intro c hc
  rw [size c hc]; exact hp

end D7.RowRec
end

-- Original module D7.RowRecPowers
/-!
# The reciprocal directions of a complete monic record

A deleted-constant row of degree p is equivalent to its moments in
directions y_1 through y_(p-1). The direction y_0 records its size.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def reciprocalPower (j : ℕ) : Vector := fun a => reciprocal a ^ j

def negativeRoots (c : Row) : Multiset ℚ := c.map (fun a => -reciprocal a)

lemma negative_product (c : Row) : product (negativeRoots c) = monicRow c := by
  simp [negativeRoots,product,monicRow,sub_eq_add_neg,Multiset.map_map]

lemma neg_moment (c : Row) (j : ℕ) :
    moment (negativeRoots c) j = (-1:ℚ)^j*form (reciprocalPower j) c := by
  induction c using Multiset.induction_on with
  | empty => simp [moment,negativeRoots,form]
  | cons a c ih =>
    rw [negativeRoots,Multiset.map_cons,moment_cons,←negativeRoots,ih,
      show form (reciprocalPower j) (a ::ₘ c) =
        reciprocal a^j+form (reciprocalPower j) c by simp [form,reciprocalPower]]
    rw [neg_eq_neg_one_mul (reciprocal a),mul_pow,mul_add]

lemma reverse_coeff (L : Multiset ℚ) (i : ℕ) (hi : i≤L.card) :
    (product L).coeff (L.card-i) = (elementary L).coeff i := by
  induction L using Multiset.induction_on generalizing i with
  | empty =>
    have hi' : i=0 := by simpa using hi
    simp [hi',product,elementary]
  | cons a L ih =>
    cases i with
    | zero =>
      have e := (product_monic (a ::ₘ L)).coeff_natDegree
      rw [product_degree] at e
      rw [Nat.sub_zero,e,elementary_zero]
    | succ i =>
      rw [Multiset.card_cons] at hi
      rw [Multiset.card_cons,Nat.add_sub_add_right,product_cons,add_mul,coeff_add,coeff_C_mul,
        elementary_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,
        ih i (by omega)]
      rcases eq_or_lt_of_le (show i≤L.card by omega) with rfl|lt
      · rw [Nat.sub_self,coeff_X_mul_zero,coeff_eq_zero_of_natDegree_lt
          (Nat.lt_succ_of_le (elementary_bound L))]
      · rw [show L.card-i=L.card-(i+1)+1 by omega,coeff_X_mul,ih (i+1) lt]

lemma record_coeff (c : Row) (i : ℕ) (hi : i<c.card) :
    (N c).coeff (c.card-i)=(elementary (negativeRoots c)).coeff i := by
  have h := reverse_coeff (negativeRoots c) i (by simpa [negativeRoots] using hi.le)
  rw [negative_product,show (negativeRoots c).card=c.card from Multiset.card_map _ _] at h
  rw [N,coeff_sub,coeff_C,ite_eq_right (Nat.sub_pos_of_lt hi).ne',sub_zero,h]

theorem N_powers {c d : Row} (size : c.card=d.card) (eq : N c=N d) :
    ∀ j, 0<j → j<c.card → form (reciprocalPower j) c=form (reciprocalPower j) d := by
  have same : ∀ j, 0<j → j<c.card → moment (negativeRoots c) j=moment (negativeRoots d) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj lt
      have he := newton_first (L:=negativeRoots c) (M:=negativeRoots d) hj
        (fun k hk hlt => ih k hlt hk (hlt.trans lt))
      rw [←record_coeff c j lt,←record_coeff d j (by omega),eq,size,sub_self,mul_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  intro j hj lt
  have h := same j hj lt
  rw [neg_moment,neg_moment] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem powers_N {c d : Row} (size : c.card=d.card)
    (same : ∀ j, 0<j → j<c.card → form (reciprocalPower j) c=form (reciprocalPower j) d) :
    N c=N d := by
  have h : ∀ j, 0<j → j<c.card → moment (negativeRoots c) j=moment (negativeRoots d) j := by
    intro j hj lt
    rw [neg_moment,neg_moment,same j hj lt]
  ext i
  rcases eq_zero_or_pos i with rfl|hi
  · simp [N]
  rcases le_or_gt i c.card with le|gt
  · have hc := record_coeff c (c.card-i) (by omega)
    have hd := record_coeff d (c.card-i) (by omega)
    rw [show c.card-(c.card-i)=i by omega] at hc
    rw [show d.card-(c.card-i)=i by omega] at hd
    rw [hc,hd,newton_low h _ (by omega)]
  · rw [N,N,coeff_sub,coeff_sub,coeff_C,coeff_C,coeff_eq_zero_of_natDegree_lt
      (p:=monicRow c) (by rwa [monicRow_degree]),coeff_eq_zero_of_natDegree_lt
      (p:=monicRow d) (by rw [monicRow_degree]; omega),ite_eq_right hi.ne',ite_eq_right hi.ne']

def tests (p : ℕ) : Submodule ℚ Vector :=
  Submodule.span ℚ (Set.range fun i : Fin p => reciprocalPower i.val)

lemma test_power {i p : ℕ} (hi : i<p) : reciprocalPower i ∈ tests p :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

lemma N_test {c d : Row} {p : ℕ} (hc : c.card=p) (hd : d.card=p) (eq : N c=N d)
    {z : Vector} (hz : z ∈ tests p) : form z c=form z d := by
  apply Submodule.span_induction (R:=ℚ) (p:=fun v _ => form v c=form v d) _ _ _ _ hz
  · rintro _ ⟨i,rfl⟩
    dsimp only
    rcases eq_zero_or_pos i.val with hi|hi
    · rw [hi,show reciprocalPower 0=(fun _ => 1) by funext a; simp [reciprocalPower],
        form_const,form_const,hc,hd]
    · exact N_powers (hc.trans hd.symm) eq _ hi (hc.symm ▸ i.isLt)
  · simp [form]
  · intro x y _ _ he hf
    simp only [form,Pi.add_apply,Multiset.sum_map_add] at he hf ⊢
    rw [he,hf]
  · intro a x _ he
    simp only [form,Pi.smul_apply,smul_eq_mul,Multiset.sum_map_mul_left] at he ⊢
    rw [he]

end D7.RowRec
end

-- Original module D7.RowRecTests
/-!
# Passing between monic records and restricted moments

The restriction to the reciprocal directions is encoded by a polynomial
in an auxiliary variable. Its coefficients recover the individual
records without postulating a matching valid for all test directions.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def rowsOf (p : ℕ) (W : Side) := ∀ c∈W, c.card=p

lemma group_rows (A : Side) (p : ℕ) : rowsOf p (group A p) :=
  fun _ h => (Multiset.mem_filter.mp h).2.symm

lemma rowsOf.add {p : ℕ} {W U : Side} (a : rowsOf p W) (b : rowsOf p U) :
    rowsOf p (W+U) := fun c h => (Multiset.mem_add.mp h).elim (a c) (b c)

lemma transport {α β : Type*} {W U : Side} {f : Row → α} {g : Row → β}
    (h : W.map f=U.map f) (compat : ∀ c∈W, ∀ d∈U, f c=f d → g c=g d) : W.map g=U.map g := by
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at h
  induction h with
  | zero => rfl
  | @cons c d W U eq _ ih =>
    have he := compat c (by simp) d (by simp) eq
    rw [Multiset.map_cons,Multiset.map_cons,he,
      ih (fun a ha b hb => compat a (Multiset.mem_cons.mpr (Or.inr ha))
        b (Multiset.mem_cons.mpr (Or.inr hb)))]

lemma records_test {p : ℕ} {W U : Side} (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.map N=U.map N) {z : Vector} (hz : z∈tests p) :
    W.map (form z)=U.map (form z) :=
  transport same (fun c hc d hd he => N_test (sw c hc) (su d hd) he hz)

def probeVector (p : ℕ) (r : ℚ) : Vector :=
  ∑ i ∈ Finset.range p, r^i • reciprocalPower i

def probeCode (p : ℕ) (c : Row) : Poly :=
  ∑ i ∈ Finset.range p, C (form (reciprocalPower i) c)*X^i

lemma probeVector_mem (p : ℕ) (r : ℚ) : probeVector p r ∈ tests p := by
  apply Submodule.sum_mem
  exact fun i hi => Submodule.smul_mem _ _ (test_power (Finset.mem_range.mp hi))

lemma probeCode_coeff (p : ℕ) (c : Row) {i : ℕ} (hi : i<p) :
    (probeCode p c).coeff i=form (reciprocalPower i) c := by
  rw [probeCode,finsetSum_coeff,Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hi),
    coeff_C_mul_X_pow,ite_eq_left rfl]
  exact fun _ _ ne => by rw [coeff_C_mul_X_pow,ite_eq_right ne.symm]

lemma probeCode_eval (p : ℕ) (r : ℚ) (c : Row) :
    eval r (probeCode p c)=form (probeVector p r) c := by
  induction c using Multiset.induction_on with
  | empty => simp [probeCode,form]
  | cons a c ih =>
    have he (z : Vector) : form z (a ::ₘ c)=z a+form z c := by simp [form]
    rw [he,←ih]
    simp only [probeCode,he,map_add,add_mul,Finset.sum_add_distrib,eval_add,
      eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,probeVector,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _

lemma probeCode_full (p : ℕ) (r : ℚ) (W : Side) :
    (product (W.map (probeCode p))).map (evalRingHom r)=full (probeVector p r) W := by
  induction W using Multiset.induction_on with
  | empty => simp [product,full]
  | cons c W ih =>
    rw [Multiset.map_cons,product_cons,Polynomial.map_mul,Polynomial.map_add,map_X,map_C,
      show evalRingHom r (probeCode p c)=form (probeVector p r) c from probeCode_eval _ _ _,
      ih]
    simp only [full,Multiset.map_cons,product_cons]

theorem recover_records {p : ℕ} {W U : Side} (sw : rowsOf p W) (su : rowsOf p U)
    (same : ∀ z∈tests p, W.map (form z)=U.map (form z)) : W.map N=U.map N := by
  have matchCodes : W.map (probeCode p)=U.map (probeCode p) := by
    apply product_injective
    ext1
    apply Finsupp.ext
    intro i
    apply Polynomial.funext
    intro r
    have he := same _ (probeVector_mem p r)
    change evalRingHom r ((product (W.map (probeCode p))).coeff i) =
      evalRingHom r ((product (U.map (probeCode p))).coeff i)
    rw [←coeff_map,←coeff_map,probeCode_full,probeCode_full,full,full,he]
  apply transport matchCodes
  intro c hc d hd he
  apply powers_N ((sw c hc).trans (su d hd).symm)
  intro j _ lt
  rw [sw c hc] at lt
  rw [←probeCode_coeff _ c lt,←probeCode_coeff _ d lt,he]

theorem test_exclusion {W U : Side} {p h : ℕ} (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.card=U.card) (cap : W.card=h) (hp : 0<p) (hh : 2≤h)
    (low : Below W U h) (restricted : ∀ z∈tests p, rowMoment W z h=rowMoment U z h) : W=U := by
  apply few_rows hh hp sw _ low (Or.inl cap.le)
  apply recover_records sw su
  intro z hz
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,same]
  · intro j hj le
    rw [Multiset.card_map,cap] at le
    rcases eq_or_lt_of_le le with rfl|lt
    · exact restricted z hz
    · exact low z j hj lt

end D7.RowRec
end

-- Original module D7.RowRecShort
/-!
# Actual rows of sizes one and two

Single labels are read from the aggregate. Mixed quadratic moments count
unordered pairs; equal labels contribute a diagonal correction. When only
the reciprocal square sum is available it still determines the quadratic
form on the first two reciprocal directions.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma singles_sum (W : Side) (sw : rowsOf 1 W) :
    W.sum.map (fun a => ({a} : Row)) = W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons c W ih =>
    have hc := sw c (Multiset.mem_cons.mpr (Or.inl rfl))
    obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp hc
    rw [Multiset.sum_cons,Multiset.map_add,
      ih (fun c hc => sw c (Multiset.mem_cons.mpr (Or.inr hc))),
      Multiset.map_singleton,Multiset.singleton_add]

lemma Below.singles {W U : Side} {h : ℕ} (low : Below W U h) (hh : 2≤h)
    (sw : rowsOf 1 W) (su : rowsOf 1 U) : W=U := by
  rw [←singles_sum W sw,←singles_sum U su,low.aggregate hh]

lemma pair_labels {a b : ℕ} {c : Row} (hc : c.card=2) (hne : a≠b)
    (ha : a ∈ c) (hb : b ∈ c) : c={a,b} := by
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at hc
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (by omega : s.card=1)
  have he : b=x := by simpa [hne.symm] using hb
  rw [he]; rfl

lemma diagonal_bound {a : ℕ} {c : Row} (hc : c.card=2) (hn : c≠{a,a}) : c.count a≤1 := by
  by_contra! h
  have he := Multiset.count_eq_card.mp (show c.count a=c.card by
    have := Multiset.count_le_card a c; omega)
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hc
  exact hn (by rw [he x (by simp) |>.symm,he y (by simp) |>.symm])

lemma pair_entry (a b : ℕ) (c : Row) (hc : c.card=2) :
    (c.count a:ℚ)*(c.count b:ℚ) =
      (if a=b then (c.count a:ℚ) else 0) +
        (if a=b then 2 else 1)*(if ({a,b}:Row)=c then 1 else 0) := by
  by_cases h : c=({a,b}:Row)
  · subst c
    by_cases e : a=b
    · subst b
      norm_num [Multiset.count_cons]
    · simp [e,Ne.symm e]
  rw [ite_eq_right (Ne.symm h),mul_zero,add_zero]
  by_cases e : a=b
  · subst b
    have hl := diagonal_bound hc h
    rcases (show c.count a=0 ∨ c.count a=1 by omega) with he|he <;> simp [he]
  · rw [ite_eq_right e]
    by_cases ha : a∈c
    · have hb : b∉c := fun hb => h (pair_labels hc e ha hb)
      rw [Multiset.count_eq_zero.mpr hb,Nat.cast_zero,mul_zero]
    · rw [Multiset.count_eq_zero.mpr ha,Nat.cast_zero,zero_mul]

lemma pair_incidence (W : Side) (sw : rowsOf 2 W) (a b : ℕ) :
    mixed W (coordinate a) (coordinate b) 1 1 =
      (if a=b then rowMoment W (coordinate a) 1 else 0) +
        (if a=b then 2 else 1)*(W.count ({a,b}:Row):ℚ) := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,rowMoment,moment]
  | cons c W ih =>
    have he := ih (fun d hd => sw d (Multiset.mem_cons.mpr (Or.inr hd)))
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,he,pow_one,pow_one,rowMoment_cons,
      pow_one,form_coordinate,form_coordinate,pair_entry a b c (sw _ (by simp)),
      Multiset.count_cons,Nat.cast_add]
    split_ifs <;> push_cast <;> ring

theorem Below.pairs {W U : Side} {h : ℕ} (low : Below W U h) (hh : 3≤h)
    (sw : rowsOf 2 W) (su : rowsOf 2 U) : W=U := by
  apply Multiset.ext'
  intro c
  by_cases hc : c.card=2
  · obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp hc
    have he := low.mixed (coordinate a) (coordinate b) 1 1 (by decide) hh
    rw [pair_incidence W sw,pair_incidence U su,low _ 1 (by decide) (by omega)] at he
    exact Nat.cast_injective (R:=ℚ)
      (mul_left_cancel₀ (by split <;> norm_num) (add_left_cancel he))
  · rw [Multiset.count_eq_zero.mpr (fun hm => hc (sw c hm)),
      Multiset.count_eq_zero.mpr (fun hm => hc (su c hm))]

lemma tests_two {z : Vector} (hz : z∈tests 2) :
    ∃ a b : ℚ, z=fun i => a+b*reciprocal i := by
  apply Submodule.span_induction (R:=ℚ)
    (p:=fun z _ => ∃ a b : ℚ, z=fun i => a+b*reciprocal i) _ _ _ _ hz
  · rintro _ ⟨i,rfl⟩
    rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
    · exact ⟨1,0,by funext k; simp [reciprocalPower,h]⟩
    · exact ⟨0,1,by funext k; simp [reciprocalPower,h]⟩
  · exact ⟨0,0,by funext k; simp⟩
  · rintro _ _ _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by funext k; simp; ring⟩
  · rintro t _ _ ⟨a,b,rfl⟩
    exact ⟨t*a,t*b,by funext k; simp; ring⟩

lemma reciprocal_square (W : Side) (sw : rowsOf 2 W) (a b : ℚ) :
    rowMoment W (fun i => a+b*reciprocal i) 2 =
      W.card*(2*a)^2 + 4*a*b*rowMoment W reciprocal 1 + b^2*rowMoment W reciprocal 2 := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment]
  | cons c W ih =>
    have hc := sw c (Multiset.mem_cons.mpr (Or.inl rfl))
    rw [rowMoment_cons,form_linear (fun _ => a) reciprocal,form_const,hc,
      ih (fun d hd => sw d (Multiset.mem_cons.mpr (Or.inr hd))),
      rowMoment_cons c W reciprocal 1,rowMoment_cons c W reciprocal 2,Multiset.card_cons]
    push_cast
    ring

theorem weak_restriction {W U : Side} {h p : ℕ} (hh : 2≤h) (hp : 0<p)
    (sw : rowsOf p W) (su : rowsOf p U) (card : W.card=U.card) (low : Below W U h)
    (high : 3≤p → W.map N=U.map N)
    (two : p=2 → rowMoment W reciprocal 2=rowMoment U reciprocal 2) :
    ∀ z∈tests p, rowMoment W z h=rowMoment U z h := by
  intro z hz
  rcases (show p=1 ∨ p=2 ∨ 3≤p by omega) with rfl|rfl|ge
  · rw [low.singles hh sw su]
  · by_cases h₂ : h=2
    · obtain ⟨a,b,rfl⟩ := tests_two hz
      rw [h₂,reciprocal_square W sw,reciprocal_square U su,card,
        low reciprocal 1 (by decide) hh,two rfl]
    · rw [low.pairs (by omega) sw su]
  · rw [rowMoment,rowMoment,records_test sw su (high ge) hz]

end D7.RowRec
end

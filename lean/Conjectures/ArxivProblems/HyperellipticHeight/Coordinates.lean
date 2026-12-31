import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Branches

/-!
# Change of chart and exclusion of proper subsets of a line

Move a rational branch point to infinity and rescale. On the base
field compare the product over a subset and the product over its
complement, including the infinity term of the latter.
-/

/-! Moving a branch point to infinity by inversion. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

def reciprocal (S : Finset K) (a : K) :=
  (S.erase a).image fun x => (x-a)⁻¹

omit [Fintype K] [DecidableEq K] in
lemma reciprocal_inj (a : K) : Function.Injective (fun x => (x-a)⁻¹) := by
  intro x y hx
  exact sub_left_inj.mp (inv_injective hx)

omit [Fintype K] in
lemma reciprocal_card (ha : a ∈ S) : (reciprocal S a).card + 1 = S.card := by
  rw [reciprocal,card_image_of_injective _ (reciprocal_inj a),card_erase_add_one ha]

omit [Fintype K] [DecidableEq K] in
lemma eval_branch (S : Finset K) (a : K) :
    (branch S).eval a = ∏ x ∈ S, (a-x) := by
  simp only [branch,eval_prod,eval_sub,eval_X,eval_C]

omit [Fintype K] in
lemma scale_at (S : Finset K) (a : K) : (branch (S.erase a)).eval a ≠ 0 :=
  mt (branch_eval _ _).mp (notMem_erase _ _)

omit [Fintype K] in
lemma reciprocal_eval (S : Finset K) (a y : K) :
    (branch (S.erase a)).eval a * (branch (reciprocal S a)).eval y =
      ∏ x ∈ S.erase a, (1+(a-x)*y) := by
  rw [eval_branch,eval_branch,reciprocal,prod_image (reciprocal_inj _).injOn,← prod_mul_distrib]
  apply prod_congr rfl
  intro x hx
  have h := sub_ne_zero.mpr (mem_erase.mp hx).1
  field_simp
  ring

omit [Fintype K] in
lemma reciprocal_nonzero (ha : a ∈ S) (hy : y ≠ 0) :
    (branch (S.erase a)).eval a * (branch (reciprocal S a)).eval y =
      y^S.card * (branch S).eval (a+y⁻¹) := by
  rw [reciprocal_eval,eval_branch,← prod_const,← prod_mul_distrib,
    ← mul_prod_erase _ (fun x => y * (a+y⁻¹-x)) ha,
    show a+y⁻¹-a=y⁻¹ by ring,mul_inv_cancel₀ hy,one_mul]
  apply prod_congr rfl
  intro x _
  rw [mul_sub,mul_add,mul_inv_cancel₀ hy]
  ring
end PaleyWeil

end

/-! Projective character sums under inversion, counting the exchanged infinity term. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

lemma reciprocal_total (ha : a ∈ S) (hs : S.card=k+k) :
    total (C ((branch (S.erase a)).eval a)*branch (reciprocal S a)) 1 =
      total (branch S) 0 := by
  let f (y : K) := a+y⁻¹
  have hi : Function.Injective f := by
    intro x y he
    exact inv_injective (add_left_cancel he)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have hv (y : K) :
      quadraticChar K ((C ((branch (S.erase a)).eval a)*branch (reciprocal S a)).eval y) =
      quadraticChar K ((branch S).eval (e y)) + if y=0 then 1 else 0 := by
    rw [eval_mul,eval_C]
    change _ = quadraticChar K ((branch S).eval (a+y⁻¹)) + _
    by_cases hy : y=0
    · rw [hy,reciprocal_eval]
      simp [(branch_eval S a).mpr ha]
    rw [ite_eq_right hy,add_zero,reciprocal_nonzero ha hy,map_mul,hs,
      pow_add,← sq,quadraticChar_sq_one' (pow_ne_zero _ hy),one_mul]
  have hu := Equiv.sum_comp e (fun z => quadraticChar K ((branch S).eval z))
  unfold total
  simp_rw [hv]
  rw [sum_add_distrib,hu]
  simp [(branch_monic S).leadingCoeff]

lemma reciprocal_abs (ha : a ∈ S) (hs : S.card=k+k) :
    |total (branch (reciprocal S a)) 1| = |total (branch S) 0| := by
  rw [← reciprocal_total ha hs,abs_scale (scale_at _ _)]
end PaleyWeil

end

/-! Reduction to a Paley clique by a single affine scaling. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

omit [Fintype K] [DecidableEq K] in
lemma affine_inj {b c : K} (hc : c ≠ 0) : Function.Injective (fun y => b+c*y) := by
  intro y z h
  exact mul_left_cancel₀ hc (add_left_cancel h)

omit [Fintype K] in
lemma affine_eval (S : Finset K) (b : K) {c : K} (hc : c ≠ 0) (x : K) :
    (branch (S.image (fun y => b+c*y))).eval (b+c*x) =
    c^S.card * (branch S).eval x := by
  rw [eval_branch,prod_image (affine_inj hc).injOn,eval_branch,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro y _
  ring

lemma affine_total (S : Finset K) (b : K) {c : K} (hc : c ≠ 0) :
    total (branch (S.image (fun y => b+c*y))) 1 =
      quadraticChar K (c^S.card) * total (branch S) 1 := by
  let e := Equiv.ofBijective (fun x => b+c*x)
    (Finite.injective_iff_bijective.mp (affine_inj hc))
  have he := Equiv.sum_comp e
    (fun z => quadraticChar K ((branch (S.image (fun y => b+c*y))).eval z))
  simp only [total,ite_eq_right (by decide : (1:ℕ) ≠ 0),add_zero]
  rw [← he,mul_sum]
  apply sum_congr rfl
  intro x _
  exact (congrArg (quadraticChar K) (affine_eval S b hc x)).trans (map_mul _ _ _)

lemma affine_abs (S : Finset K) (b : K) {c : K} (hc : c ≠ 0) :
    |total (branch (S.image (fun y => b+c*y))) 1| = |total (branch S) 1| := by
  rw [affine_total S b hc,abs_mul,abs_char (pow_ne_zero _ hc),one_mul]

def Clique (S : Finset K) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x-y)

lemma Uniform.rescale (h : Uniform S) (hs : 1 < S.card) :
    ∃ c : K, c ≠ 0 ∧ Clique (S.image fun y => 0+c*y) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  have hc := sub_ne_zero.mpr hxy
  refine ⟨x-y,hc,?_⟩
  intro u hu v hv hn
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  have hh : s ≠ t := by intro he;rw [he] at hn;contradiction
  apply (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hn)).mp
  rw [add_sub_add_left_eq_sub,← mul_sub,map_mul,← h x hx y hy hxy s hs t ht hh,
    ← sq,quadraticChar_sq_one hc]
end PaleyWeil

end

/-! Every extreme of genus at least two gives a clique with the same point excess. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

def Frame (S : Finset K) (δ : ℕ) (T : Finset K) : Prop :=
  δ=1 ∧ T=S ∨ δ=0 ∧ ∃ a ∈ S, T=reciprocal S a

def Similar (S T : Finset K) : Prop := ∃ u c : K, c ≠ 0 ∧ S=T.image (fun y => u+c*y)

lemma select_frame (H : Shape F k δ) (hs : F.Splits) :
    ∃ S, Frame (zerosOf F) δ S ∧ S.card+1=k+k ∧
      |total (branch S) 1|=|total F δ| := by
  have h := H.degree
  have hc := count_zeros H.free hs
  rcases (show δ=1 ∨ δ=0 by have := H.cap;omega) with rfl|rfl
  · exact ⟨zerosOf F,Or.inl ⟨rfl,rfl⟩,by omega,abs_branch H.free hs _⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (zerosOf F).card by have := H.pos;omega)
  exact ⟨reciprocal (zerosOf F) a,Or.inr ⟨rfl,a,ha,rfl⟩,(reciprocal_card ha).trans (by omega),
    (reciprocal_abs ha (show (zerosOf F).card=k+k by omega)).trans (abs_branch H.free hs _)⟩

namespace SquareField

variable (L : SquareField K q d)

include L in
theorem normalize_extreme {p n : ℕ} [Fact p.Prime] [CharP K p]
    (hq : q=p^n) (H : Shape F k δ) (hk : 3 ≤ k) (he : |total F δ| = bound q k) :
    F.Splits ∧ ∃ S T, Frame (zerosOf F) δ S ∧ Similar T S ∧ Clique T ∧
      T.card+1=k+k ∧ |total (branch T) 1|=bound q k := by
  obtain ⟨hs,_⟩ := L.branches hq H hk he
  obtain ⟨S,hS,hc,ht⟩ := select_frame H hs
  have hb : Shape (branch S) k 1 := ⟨branch_free _,H.pos,le_rfl,by rw [branch_deg,hc]⟩
  have hn := (L.branches hq hb hk (ht.trans he)).2 rfl
  rw [zeros_branch] at hn
  obtain ⟨c,hc',hC⟩ := hn.rescale (by omega)
  refine ⟨hs,S,_,hS,⟨0,c,hc',rfl⟩,hC,?_,(affine_abs _ _ hc').trans (ht.trans he)⟩
  rw [card_image_of_injective _ (affine_inj hc'),hc]

end SquareField
end PaleyWeil

end

/-! The canonical subline as a rational split polynomial. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

def base (K : Type*) [Field K] [Fintype K] (q : ℕ) [DecidableEq K] :=
  univ.filter fun x : K => x^q=x

lemma mem_base (x : K) : x ∈ base K q ↔ x^q=x := by simp [base]

lemma base_zeros (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ) :
    zerosOf (X^q-X : K[X]) = base K q := by
  ext x
  rw [zeros_iff,eval_sub,eval_X_pow,eval_X,sub_eq_zero,mem_base]

namespace SquareField

variable (L : SquareField K q d) {p n : ℕ}

omit [DecidableEq K] in
include L in
lemma free_of_card_dvd (h : F ∣ X^(q*q)-X) : Squarefree F ∧ F.Splits := by
  have hs : (X^(q*q)-X : K[X]).Splits := by
    rw [splits_iff_card_roots,← L.card,FiniteField.roots_X_pow_card_sub_X,
      card_val,card_univ,natDegree_X_pow_sub_X Fintype.one_lt_card]
  have hF : Squarefree (X^(q*q)-X : K[X]) := by rw [← branch_univ L.card];exact branch_free _
  exact ⟨hF.squarefree_of_dvd h,hs.of_dvd hF.ne_zero h⟩

omit [DecidableEq K] in
include L in
lemma base_poly [Fact p.Prime] [CharP K p] (he : q=p^n) :
    Squarefree (X^q-X : K[X]) ∧ (X^q-X : K[X]).Splits := by
  apply L.free_of_card_dvd
  have hp : (X^q-X : K[X])^q = X^(q*q)-X^q := by
    rw [he,sub_pow_expChar_pow,← pow_mul]
  have hh := dvd_add (dvd_pow_self (X^q-X : K[X])
    (show q ≠ 0 by have := L.big;omega)) (dvd_refl _)
  rwa [hp,sub_add_sub_cancel] at hh

include L in
lemma base_data [Fact p.Prime] [CharP K p] (he : q=p^n) :
    (base K q).card=q ∧ branch (base K q) = X^q-X := by
  obtain ⟨hf,hs⟩ := L.base_poly he
  have h := from_branch hf hs
  have hm : (X^q-X : K[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast L.big
  rw [hm.leadingCoeff,map_one,one_mul,base_zeros] at h
  exact ⟨by rw [← branch_deg,← h,natDegree_X_pow_sub_X L.big],h.symm⟩

end SquareField
end PaleyWeil

end

/-! The constant sign outside a subline. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

lemma sign_abs (d : ℕ) : |(-1:ℤ)^d|=1 := by rw [abs_pow,abs_neg,abs_one,one_pow]

lemma sign_char {r : ℤ} (hr : |r|=1) : r ∈ ({0,1,-1} : Set ℤ) := by
  rw [abs_eq_max_neg] at hr
  exact Or.inr (show r=1 ∨ r= -1 by omega)

lemma char_member (x : K) : quadraticChar K x ∈ ({0,1,-1} : Set ℤ) := by
  by_cases h : x=0
  · exact Or.inl (quadraticChar_eq_zero_iff.mpr h)
  exact sign_char (abs_char h)

namespace SquareField

variable (L : SquareField K q d) {p : ℕ}

include L in
lemma char_skew {z : K} (hz : z^q = -z) (hn : z ≠ 0) :
    quadraticChar K z = (-1:ℤ)^d := by
  have h := L.euler_odd (v:=1) odd_one hn
  rw [mul_one,hz,← neg_one_mul z,mul_pow] at h
  apply Int.cast_injOn_of_ringChar_ne_two L.odd (char_member z) (sign_char (sign_abs d))
  rw [Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact (mul_right_cancel₀ (pow_ne_zero _ hn) h).symm

include L in
lemma base_off {x : K} (hx : x ∉ base K q) :
    quadraticChar K (x^q-x) = (-1:ℤ)^d := by
  apply L.char_skew
  · rw [← L.sub_field,L.twice,neg_sub]
  exact sub_ne_zero.mpr (mt (mem_base x).mpr hx)

include L in
lemma base_sum [Fact p.Prime] [CharP K p] {n : ℕ} (he : q=p^n) :
    total (X^q-X : K[X]) 1 = (-1:ℤ)^d*((q:ℤ)^2-q) := by
  have hv (x : K) : quadraticChar K ((X^q-X : K[X]).eval x) =
      (-1:ℤ)^d - if x ∈ base K q then (-1:ℤ)^d else 0 := by
    rw [eval_sub,eval_X_pow,eval_X]
    split
    · rename_i h;rw [(mem_base _).mp h,sub_self,quadraticChar_zero,sub_self]
    · rename_i h;rw [L.base_off h,sub_zero]
  unfold total
  simp_rw [hv]
  rw [ite_eq_right (by decide : (1:ℕ) ≠ 0),add_zero,sum_sub_distrib,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,card_univ,
    (L.base_data he).1,L.card,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  ring

end SquareField
end PaleyWeil

end

/-! The error in interchanging complementary factors is supported on the branch set. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

omit [Fintype K] in
lemma branch_complement (hS : S ⊆ T) :
    branch S*branch (T \ S) = branch T := by
  have hd : Disjoint S (T \ S) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  rw [branch,branch,branch,← prod_union hd,union_sdiff_of_subset hS]

lemma complementary (hS : S ⊆ T) {r : ℤ} (hr : |r|=1)
    (he : ∀ x ∉ T, quadraticChar K ((branch T).eval x) = r) (x : K) :
    |quadraticChar K ((branch S).eval x)-r*quadraticChar K ((branch (T \ S)).eval x)| =
    if x ∈ T then 1 else 0 := by
  by_cases ht : x ∈ T
  · rw [ite_eq_left ht]
    by_cases hs : x ∈ S
    · have hn : (branch (T \ S)).eval x ≠ 0 := by simp [branch_eval,hs]
      rw [(branch_eval _ _).mpr hs,quadraticChar_zero,zero_sub,abs_neg,abs_mul,hr,abs_char hn,one_mul]
    rw [(branch_eval _ _).mpr (mem_sdiff.mpr ⟨ht,hs⟩),quadraticChar_zero,mul_zero,sub_zero]
    exact abs_char (mt (branch_eval _ _).mp hs)
  have hh := he x ht
  have hn : (branch (T \ S)).eval x ≠ 0 := by simp [branch_eval,ht]
  rw [← branch_complement hS,eval_mul,map_mul] at hh
  rw [← hh,mul_assoc,← sq,quadraticChar_sq_one hn,mul_one,sub_self,abs_zero,ite_eq_right ht]

lemma sum_difference (hS : S ⊆ T) {r : ℤ} (hr : |r|=1)
    (he : ∀ x ∉ T, quadraticChar K ((branch T).eval x) = r) :
    |total (branch S) 1| ≤ |total (branch (T \ S)) 0| + T.card + 1 := by
  let u := ∑ x : K, quadraticChar K ((branch S).eval x)
  let v := ∑ x : K, quadraticChar K ((branch (T \ S)).eval x)
  have hh : |u-r*v| ≤ (T.card:ℤ) := by
    unfold u v
    rw [mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [complementary hS hr he]
    simp
  have hm : |r*v|=|v| := by rw [abs_mul,hr,one_mul]
  have hu : total (branch S) 1 = u := by simp [total,u]
  have hv : total (branch (T \ S)) 0 = v+1 := by simp [total,v,(branch_monic _).leadingCoeff]
  rw [hu,hv]
  simp only [abs_eq_max_neg] at hh hm ⊢
  omega
end PaleyWeil

end

/-! A large extreme cannot be supported on just part of a subline. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

namespace SquareField

variable (L : SquareField K q d)

omit [DecidableEq K] in
include L in
lemma complement_impossible (hk : d < k+k) (hkd : k < d)
    (h : bound q k ≤ bound q (d-k) + q + 1) : False := by
  unfold bound at h
  rw [Nat.cast_sub hkd.le] at h
  have hm : (d:ℤ)+1 ≤ (k:ℤ)+k := by omega
  have hp : 1 < (q:ℤ) := by exact_mod_cast L.big
  nlinarith only [h,hp,mul_le_mul_of_nonneg_right hm (show 0 ≤ (q:ℤ) by omega)]

include L in
lemma whole_line {p n : ℕ} [Fact p.Prime] [CharP K p] (he : q=p^n)
    (hs : S ⊆ base K q) (hS : S.card+1=k+k)
    (hw : d ≤ S.card) (hm : |total (branch S) 1| = bound q k) :
    S=base K q := by
  obtain ⟨hc,hb⟩ := L.base_data he
  by_contra hn
  have hl : S.card < q := by
    rw [← hc]
    exact card_lt_card (ssubset_of_subset_of_ne hs hn)
  have h₁ := L.half
  have h₂ : Shape (branch (base K q \ S)) (d-k) 0 := by
    refine ⟨branch_free _,by omega,by decide,?_⟩
    rw [branch_deg,card_sdiff_of_subset hs,hc]
    omega
  have h₃ := sum_difference hs (sign_abs d) (fun x hx => by
    rw [hb,eval_sub,eval_X_pow,eval_X];exact L.base_off hx)
  rw [hm,hc] at h₃
  exact L.complement_impossible (k := k) (by omega) (by omega)
    (h₃.trans (by gcongr; exact L.point_bound h₂))

end SquareField
end PaleyWeil

end

/-! Affine copies and centered cliques. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

variable {V : Finset K}

omit [Fintype K] in
lemma Similar.refl (S : Finset K) : Similar S S := ⟨0,1,one_ne_zero,by simp⟩

omit [Fintype K] in
lemma Similar.symm (h : Similar S T) : Similar T S := by
  obtain ⟨u,c,hc,rfl⟩ := h
  refine ⟨-u/c,c⁻¹,inv_ne_zero hc,?_⟩
  rw [image_image]
  have h : (fun x => -u/c+c⁻¹*(u+c*x)) = id := by
    funext x
    change _ = x
    field_simp
    ring
  rw [Function.comp_def,h,image_id]

omit [Fintype K] in
lemma Similar.trans (h : Similar S T) (g : Similar T V) : Similar S V := by
  obtain ⟨u,c,hc,rfl⟩ := h
  obtain ⟨w,m,hm,rfl⟩ := g
  refine ⟨u+c*w,c*m,mul_ne_zero hc hm,?_⟩
  rw [image_image]
  exact image_congr fun x _ => by rw [Function.comp_apply];ring

lemma Similar.total (h : Similar S T) : |total (branch S) 1| = |total (branch T) 1| := by
  obtain ⟨u,c,hc,rfl⟩ := h
  exact affine_abs _ _ hc

omit [Fintype K] in
lemma Similar.card (h : Similar S T) : S.card=T.card := by
  obtain ⟨u,c,hc,rfl⟩ := h
  exact card_image_of_injective _ (affine_inj hc)

omit [Fintype K] in
lemma Clique.shift (h : Clique S) (b : K) {c : K} (hc : IsSquare c) :
    Clique (S.image fun y => b+c*y) := by
  intro u hu v hv hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact hc.mul (h x hx y hy (by intro he;rw [he] at hn;contradiction))

omit [Fintype K] in
lemma Clique.center (h : Clique S) (hs : 1 < S.card) :
    ∃ T : Finset K, Similar T S ∧ Clique T ∧ 0 ∈ T ∧ 1 ∈ T := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  let c := (x-y)⁻¹
  have hc := inv_ne_zero (sub_ne_zero.mpr hxy)
  refine ⟨_,⟨-(c*y),c,hc,rfl⟩,h.shift _ (h x hx y hy hxy).inv,?_,?_⟩
  · exact mem_image.mpr ⟨y,hy,neg_add_cancel _⟩
  apply mem_image.mpr
  refine ⟨x,hx,?_⟩
  rw [add_comm,← sub_eq_add_neg,← mul_sub]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr hxy)
end PaleyWeil

end

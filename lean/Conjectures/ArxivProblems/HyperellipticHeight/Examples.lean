import Mathlib
import Conjectures.ArxivProblems.HyperellipticHeight.Coordinates

/-!
# Attainment and projective coordinates

The norm polynomial attains the upper bound. Square substitution splits
its sum into two sums with additive genus. Both attain their bounds.
Record the projective transformation rules with a marked branch point.
-/

/-! Splitting the projective sum of a square substitution, including infinity. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

lemma sum_squares (ho : ringChar K ≠ 2) (f : K → ℤ) :
    ∑ x : K, f (x^2) = ∑ y : K, (quadraticChar K y+1)*f y := by
  have hs (y : K) : (↑(univ.filter fun x : K => x^2=y).card : ℤ)=quadraticChar K y+1 := by
    have hd : (univ.filter fun x : K => x^2=y) = {x : K | x^2=y}.toFinset := by
      ext
      simp
    rw [hd,quadraticChar_card_sqrts ho]
  calc
    ∑ x : K, f (x^2) = ∑ x : K, ∑ y : K, if x^2=y then f y else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_filter,sum_const,nsmul_eq_mul,hs]

lemma split_sum (ho : ringChar K ≠ 2) (F : K[X]) (hδ : δ ≤ 1) :
    total (F.comp (X^2)) 0 = total F δ + total (X*F) (1-δ) := by
  have h₁ : (∑ x : K, quadraticChar K ((F.comp (X^2)).eval x)) =
      (∑ x : K, quadraticChar K (F.eval x)) +
      ∑ x : K, quadraticChar K ((X*F).eval x) := by
    have hu := sum_squares ho (fun x : K => quadraticChar K (F.eval x))
    simp only [eval_comp,eval_X_pow,eval_mul,eval_X,map_mul]
    rw [hu,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [total,total,total,h₁,leadingCoeff_comp (by rw [natDegree_X_pow];decide),
    (monic_X_pow _).leadingCoeff,one_pow,mul_one,leadingCoeff_mul,leadingCoeff_X,one_mul]
  rcases (show δ=0 ∨ δ=1 by omega) with h|h <;> rw [h] <;> norm_num <;> ring
end PaleyWeil

end

/-! The multiplicative subgroups and the norm fibers. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

omit [Fintype K] [DecidableEq K] in
lemma power_degree (K : Type*) [Field K] (d : ℕ) :
    (X^d-1 : K[X]).natDegree=d := by
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_sub_C]

namespace SquareField

variable (L : SquareField K q d)

omit [DecidableEq K] in
include L in
lemma power_split (hr : k ∣ q+1) :
    Squarefree (X*(X^k-1) : K[X]) ∧ (X*(X^k-1) : K[X]).Splits := by
  have hh : k ∣ q*q-1 := by
    have hq := L.big
    rw [show q*q-1=(q+1)*(q-1) by simpa [sq] using Nat.sq_sub_sq q 1]
    exact dvd_mul_of_dvd_left hr _
  have he : (X^(q*q)-X : K[X]) = X*(X^(q*q-1)-1) := by
    have h := one_lt_mul_of_lt_of_le L.big L.big.le
    rw [mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel h.le]
  apply L.free_of_card_dvd
  rw [he]
  exact mul_dvd_mul_left _ (dvd_pow_sub_one_of_dvd hh)

omit [DecidableEq K] in
include L in
lemma smaller_power (hr : k ∣ q+1) :
    Squarefree (X^k-1 : K[X]) ∧ (X^k-1 : K[X]).Splits := by
  obtain ⟨hf,hs⟩ := L.power_split hr
  exact ⟨hf.of_mul_right,hs.of_dvd hf.ne_zero (dvd_mul_left _ _)⟩

omit [DecidableEq K] in
include L in
lemma fixed_square (hx : x^q=x) : IsSquare x := by
  classical
  by_cases h : x=0
  · rw [h];exact IsSquare.zero
  have hh := L.euler_odd odd_one h
  rw [hx] at hh
  apply (quadraticChar_one_iff_isSquare h).mp
  apply Int.cast_injOn_of_ringChar_ne_two L.odd (char_member x) (by simp)
  rw [Int.cast_one]
  exact mul_right_cancel₀ (pow_ne_zero _ h) (hh.symm.trans (one_mul _).symm)

omit [DecidableEq K] in
include L in
lemma norm_square (x : K) : IsSquare (x^(q+1)-1) := by
  apply L.fixed_square
  rw [← L.sub_field,one_pow,pow_succ,mul_pow,L.twice,mul_comm]

end SquareField
end PaleyWeil

end

/-! Splitting a maximal square substitution produces two maximal character sums. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

namespace SquareField

variable (L : SquareField K q d)

omit [DecidableEq K] in
include L in
lemma norm_shape : Shape (X^(q+1)-1 : K[X]) d 0 := by
  refine ⟨(L.smaller_power dvd_rfl).1,L.pos,by decide,?_⟩
  rw [power_degree,L.half,two_mul]

include L in
lemma norm_maximal : total (X^(q+1)-1 : K[X]) 0 = bound q d := by
  let F := (X^(q+1)-1 : K[X])
  have hm : F.Monic := monic_X_pow_sub_one (by omega)
  have hs : dark F = ∅ := by
    ext x
    have hx : IsSquare (F.eval x) := by
      unfold F
      rw [eval_sub,eval_X_pow,eval_one]
      exact L.norm_square x
    simp only [dark_iff,hx,not_true,notMem_empty]
  have hz : flag F 0 = 0 := by simp [flag,hm.leadingCoeff]
  obtain ⟨hf,ht⟩ := L.smaller_power (dvd_rfl : q+1 ∣ q+1)
  have hc : (zerosOf F).card = q+1 := (count_zeros hf ht).trans (power_degree _ _)
  change total F 0 = _
  rw [count_total L.norm_shape,hc,hs,hz,card_empty,L.card,bound]
  push_cast
  have he := congrArg (fun v : ℕ => (v:ℤ)) L.half
  push_cast at he
  linarith only [congrArg (fun t => t*(q:ℤ)) he]

include L in
lemma division_extremes {m : ℕ}
    (h : Shape F k δ) (h' : Shape (X*F) m (1-δ))
    (he : total (F.comp (X^2)) 0=bound q F.natDegree) :
    total F δ = bound q k ∧ total (X*F) (1-δ) = bound q m := by
  have hj : k+m = F.natDegree+1 := by
    have ha := h.degree
    have hb := h'.degree
    rw [natDegree_mul X_ne_zero h.free.ne_zero,natDegree_X] at hb
    have := h.cap;omega
  have hh : bound q F.natDegree=bound q k + bound q m := by
    have ht := congrArg (fun v : ℕ => (v:ℤ)) hj
    push_cast at ht
    unfold bound
    linarith only [congrArg (fun t => t*(q:ℤ)) ht]
  rw [split_sum L.odd F h.cap,hh] at he
  have hu := L.upper h
  have hv := L.upper h'
  omega

end SquareField
end PaleyWeil

end

/-! Explicit sharp examples in both congruence classes. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {F : K[X]} {S T : Finset K}
  {q d k δ : ℕ} {a x y : K}

def model (K : Type*) [Field K] (d : ℕ) : K[X] :=
  if d % 2=0 then X*(X^d-1) else X^d-1

def circle (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :=
  univ.filter fun x : K => x^d=1

def poles (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :=
  if d % 2=0 then insert 0 (circle K d) else circle K d

lemma model_poles (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    zerosOf (model K d) = poles K d := by
  ext x
  rw [zeros_iff,model,poles]
  split <;> simp [eval_mul,eval_sub,circle,mul_eq_zero,sub_eq_zero]

namespace SquareField

variable (L : SquareField K q d)

omit [DecidableEq K] in
include L in
lemma power_shapes :
    Shape (X^d-1 : K[X]) ((d+1)/2) (d % 2) ∧ Shape (X*(X^d-1) : K[X]) (d/2+1) (1-d % 2) := by
  have h : d ∣ q+1 := by rw [L.half];exact dvd_mul_left _ _
  have hp := L.pos
  have hf := (L.smaller_power h).1
  refine ⟨⟨hf,by omega,by omega,by rw [power_degree];omega⟩,
    ⟨(L.power_split h).1,by omega,by omega,?_⟩⟩
  rw [natDegree_mul X_ne_zero hf.ne_zero,natDegree_X,power_degree]
  omega

include L in
lemma powers_maximal :
    total (X^d-1 : K[X]) (d % 2) = bound q ((d+1)/2) ∧
    total (X*(X^d-1) : K[X]) (1-d % 2) = bound q (d/2+1) := by
  apply L.division_extremes L.power_shapes.1 L.power_shapes.2
  rw [power_degree,sub_comp,pow_comp,X_comp,one_comp,← pow_mul,← L.half,L.norm_maximal]

include L in
lemma model_maximal :
    Shape (model K d) ((q+1)/4+1) 1 ∧
    total (model K d) 1 = bound q ((q+1)/4+1) := by
  have hd := L.half
  unfold model
  split
  · have h := L.power_shapes.2
    have h' := L.powers_maximal.2
    rw [show 1-d % 2=1 by omega] at h h'
    rw [show (q+1)/4=d/2 by omega]
    exact ⟨h,h'⟩
  have h := L.power_shapes.1
  have h' := L.powers_maximal.1
  rw [show d % 2=1 by omega] at h h'
  rw [show (q+1)/4+1=(d+1)/2 by omega]
  exact ⟨h,h'⟩

end SquareField
end PaleyWeil

end

/-! Changing a distinguished branch point in projective coordinates. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [DecidableEq K] {S T U V : Finset K}
  {δ : ℕ} {a b u : K}

/-- Change the point at infinity. Zero in the image records the old
point at infinity in the new coordinate. -/
def pivot (S : Finset K) (a : K) := S.image fun x => (x-a)⁻¹

/-- Projective equivalence to the affine set U together with infinity.
The first argument represents S with infinity adjoined precisely if δ=1. -/
def ChartEq (S : Finset K) (δ : ℕ) (U : Finset K) : Prop :=
  (δ=1 ∧ Similar S U) ∨
  ∃ a ∈ S, Similar (if δ=1 then pivot S a else reciprocal S a) U

lemma Frame.direct (h : Frame S δ T) (hs : Similar T U) : ChartEq S δ U := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,a,ha,rfl⟩
  · exact Or.inl ⟨rfl,hs⟩
  exact Or.inr ⟨a,ha,by simpa using hs⟩

lemma Similar.pivot (hs : Similar S T) (ha : a ∈ T) :
    ∃ b ∈ S, Similar (pivot S b) (pivot T a) := by
  obtain ⟨m,c,hc,rfl⟩ := hs
  refine ⟨m+c*a,mem_image_of_mem _ ha,0,c⁻¹,inv_ne_zero hc,?_⟩
  rw [PaleyWeil.pivot,PaleyWeil.pivot,image_image,image_image]
  apply image_congr
  intro x _
  rw [Function.comp_apply,Function.comp_apply,add_sub_add_left_eq_sub,← mul_sub,
    mul_inv,zero_add]

omit [DecidableEq K] in
lemma switch_fraction (hab : b ≠ a) (x : K) (hx : x ≠ a) (hy : x ≠ b) :
    ((x-a)⁻¹-(b-a)⁻¹)⁻¹ = -(b-a)+(-(b-a)^2)*(x-b)⁻¹ := by
  have h₁ := sub_ne_zero.mpr hab
  have h₂ := sub_ne_zero.mpr hx
  have h₃ := sub_ne_zero.mpr hy
  have h₄ : (x-a)⁻¹-(b-a)⁻¹ ≠ 0 := sub_ne_zero.mpr (fun he => hy (sub_left_inj.mp (inv_injective he)))
  apply mul_left_cancel₀ h₄
  rw [mul_inv_cancel₀ h₄]
  field_simp
  ring
end PaleyWeil

end

/-! One additional inversion still gives a single projective chart. -/

noncomputable section
namespace PaleyWeil

open Polynomial Polynomial.Bivariate PaleyCurve PaleyClass.Cubic Finset

variable {K : Type*} [Field K] [DecidableEq K] {S T U V : Finset K}
  {δ : ℕ} {a b u : K}

lemma switch_chart (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a) :
    Similar (pivot (reciprocal S a) (b-a)⁻¹) (reciprocal S b) := by
  have h := sub_ne_zero.mpr hne
  refine ⟨-(b-a),-(b-a)^2,neg_ne_zero.mpr (pow_ne_zero _ h),?_⟩
  rw [pivot,reciprocal,reciprocal,image_image,image_image]
  have cut : ((b-a)⁻¹-(b-a)⁻¹)⁻¹ = -(b-a)+(-(b-a)^2)*(a-b)⁻¹ := by
    rw [sub_self,inv_zero,← neg_sub b a,inv_neg]
    field_simp
    ring
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases e : x=b
    · subst x
      exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hne.symm,ha⟩,cut.symm⟩
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨x,mem_erase.mpr ⟨e,h₂⟩,(switch_fraction hne _ h₁ e).symm⟩
  intro hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_cases e : x=a
  · subst x
    exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hne,hb⟩,cut⟩
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hx
  exact mem_image.mpr ⟨x,mem_erase.mpr ⟨e,h₂⟩,switch_fraction hne _ e h₁⟩

lemma Frame.replace (h : Frame S δ T) (hu : u ∈ T)
    (hs : Similar (pivot T u) U) : ChartEq S δ U := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,a,ha,rfl⟩
  · exact Or.inr ⟨u,hu,by simpa using hs⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  exact Or.inr ⟨b,hb',by simpa using (switch_chart ha hb' hne).symm.trans hs⟩
end PaleyWeil

end

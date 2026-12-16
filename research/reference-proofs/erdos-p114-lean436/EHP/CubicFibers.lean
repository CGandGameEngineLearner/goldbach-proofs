module

public import EHP.CubicNormalForm
public import EHP.InverseLengthGlobal
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

noncomputable section

open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators

namespace EHP

/-- On one cubic-root fibre the Joukowski map is injective away from
the two branch values. In particular, this does not discard any sheets. -/
theorem cubic_joukowski_injective (u v U : ℂ) (hu : u≠0) (hv : v≠0)
    (hu3 : u^3=U) (hv3 : v^3=U) (hU : U^2≠1)
    (he : u+u⁻¹=v+v⁻¹) : u=v := by
  have hfactor : (u-v)*(u*v-1)=0 := by
    field_simp at he
    linear_combination he
  rcases mul_eq_zero.mp hfactor with hh|hh
  · exact sub_eq_zero.mp hh
  · have hprod := sub_eq_zero.mp hh
    apply False.elim
    apply hU
    calc
      U^2=u^3*v^3 := by rw [hu3,hv3]; ring
      _=(u*v)^3 := (mul_pow _ _ _).symm
      _=1 := by rw [hprod]; norm_num

theorem cubic_joukowski_target_regular (ζ b u : ℂ) (hζ : ζ≠0) (hu : u≠0)
    (hu6 : u^6≠1) :
    b+ζ^3*(u^3+u⁻¹^3) ∉ criticalValues (cubicNormalPolynomial ζ b) := by
  rw [cubicNormalPolynomial_critical_values]
  simp only [mem_insert_iff,mem_singleton_iff,not_or]
  have hu3 : u^3≠0 := pow_ne_zero _ hu
  have hn (e : ℂ) (he : e^2=1)
      (h : b+ζ^3*(u^3+u⁻¹^3)=b+2*ζ^3*e) : False := by
    have hh : u^3+u⁻¹^3=2*e := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hζ)
      linear_combination h
    have hf : (u^3-e)^2=0 := by
      rw [inv_pow] at hh
      have hh' := (div_eq_iff hu3).mp (show 1/u^3=2*e-u^3 by
        rw [one_div]; linear_combination hh)
      linear_combination hh'+he
    have huE : u^3=e := sub_eq_zero.mp (sq_eq_zero_iff.mp hf)
    apply hu6
    calc u^6=(u^3)^2 := by ring
         _=1 := by rw [huE,he]
  constructor
  · intro h
    apply hn (-1) (by norm_num)
    linear_combination h
  · intro h
    apply hn 1 (by norm_num)
    simpa only [mul_one] using h

/-- All three inverse points, not merely three local branch germs. -/
theorem cubic_joukowski_fiber_bijective (ζ b u ω : ℂ)
    (hζ : ζ≠0) (hu : u≠0) (hu6 : u^6≠1) (hω : IsPrimitiveRoot ω 3) :
    ∃ e : Fin 3 ≃ ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}),
      ∀ j, (e j).1=ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹) := by
  classical
  have hω0 : ω≠0 := hω.isUnit (by norm_num) |>.ne_zero
  have hj0 (j : Fin 3) : u*ω^(j:ℕ)≠0 := mul_ne_zero hu (pow_ne_zero _ hω0)
  have hj3 (j : Fin 3) : (u*ω^(j:ℕ))^3=u^3 := by
    rw [mul_pow,←pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one]
  let f : Fin 3 → ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}) := fun j =>
    ⟨ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹),by
      change (cubicNormalPolynomial ζ b).eval _=_
      rw [cubic_joukowski_identity _ _ _ (hj0 j),inv_pow,hj3,←inv_pow]⟩
  have hf : Function.Injective f := by
    intro j k h
    have hh := congrArg Subtype.val h
    change ζ*(_+_)=ζ*(_+_) at hh
    have hsum := mul_left_cancel₀ hζ hh
    have hr := cubic_joukowski_injective (u*ω^(j:ℕ)) (u*ω^(k:ℕ)) (u^3)
      (hj0 j) (hj0 k) (hj3 j) (hj3 k) (by simpa only [←pow_mul] using hu6) hsum
    exact Fin.ext (hω.pow_inj j.isLt k.isLt (mul_left_cancel₀ hu hr))
  have hn : 0<(cubicNormalPolynomial ζ b).natDegree := by
    rw [(cubicNormalPolynomial_normalization ζ b).2.1]; norm_num
  let : Fintype ((cubicNormalPolynomial ζ b).eval ⁻¹'
      {b+ζ^3*(u^3+u⁻¹^3)}) := (fiber_finite _ hn _).fintype
  have hcard : Fintype.card (Fin 3)=Fintype.card
      ((cubicNormalPolynomial ζ b).eval ⁻¹' {b+ζ^3*(u^3+u⁻¹^3)}) := by
    rw [Fintype.card_fin,Set.fintypeCard_eq_ncard]
    change 3= {z : ℂ | (cubicNormalPolynomial ζ b).eval z=
      b+ζ^3*(u^3+u⁻¹^3)}.ncard
    rw [regular_fiber_ncard _ hn _ (cubic_joukowski_target_regular ζ b u hζ hu hu6),
      (cubicNormalPolynomial_normalization ζ b).2.1]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩),
    fun _ => rfl⟩

theorem cubic_joukowski_derivative_product (ζ b u : ℂ) (hu : u≠0) :
    (cubicNormalPolynomial ζ b).derivative.eval (ζ*(u+u⁻¹))*(u-u⁻¹)=
      3*ζ^2*(u^3-u⁻¹^3) := by
  rw [cubicNormalPolynomial_derivative]
  simp only [eval_mul,eval_C,eval_sub,eval_add,eval_X]
  field_simp
  ring

theorem cubic_resolvent_difference_ne_zero (u : ℂ) (hu : u≠0) (hu6 : u^6≠1) :
    u^3-u⁻¹^3≠0 := by
  intro h
  have hh := sub_eq_zero.mp h
  rw [inv_pow] at hh
  have hh' : u^3*u^3=1 := by
    calc u^3*u^3=u^3*(u^3)⁻¹ := congrArg (fun x : ℂ => u^3*x) hh
         _=1 := mul_inv_cancel₀ (pow_ne_zero 3 hu)
  apply hu6
  convert hh' using 1; ring

/-- The inverse-speed formula sums the full regular fibre. -/
theorem cubic_joukowski_inverse_speed (ζ b u ω : ℂ)
    (hζ : ζ≠0) (hu : u≠0) (hu6 : u^6≠1) (hω : IsPrimitiveRoot ω 3) :
    inverseSpeed (cubicNormalPolynomial ζ b) (b+ζ^3*(u^3+u⁻¹^3)) =
      ENNReal.ofReal ((∑ j : Fin 3, ‖u*ω^(j:ℕ)-(u*ω^(j:ℕ))⁻¹‖)/
        (3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
  classical
  obtain ⟨e,he⟩ := cubic_joukowski_fiber_bijective ζ b u ω hζ hu hu6 hω
  have hω0 : ω≠0 := hω.isUnit (by norm_num) |>.ne_zero
  have hden : 0<3*‖ζ‖^2*‖u^3-u⁻¹^3‖ :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hζ)))
      (norm_pos_iff.mpr (cubic_resolvent_difference_ne_zero u hu hu6))
  have hterm (j : Fin 3) :
      (‖(cubicNormalPolynomial ζ b).derivative.eval
        (ζ*(u*ω^(j:ℕ)+(u*ω^(j:ℕ))⁻¹))‖₊ : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (‖u*ω^(j:ℕ)-(u*ω^(j:ℕ))⁻¹‖/
        (3*‖ζ‖^2*‖u^3-u⁻¹^3‖)) := by
    let s := u*ω^(j:ℕ)
    have hs0 : s≠0 := mul_ne_zero hu (pow_ne_zero _ hω0)
    have hs3 : s^3=u^3 := by
      dsimp only [s]
      rw [mul_pow,←pow_mul,pow_mul',hω.pow_eq_one,one_pow,mul_one]
    have hp := congrArg norm (cubic_joukowski_derivative_product ζ b s hs0)
    rw [inv_pow,hs3,←inv_pow] at hp
    simp only [norm_mul,norm_pow,norm_ofNat] at hp
    have hdpos : 0<‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖ := by
      have hh : 0<‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖*
          ‖s-s⁻¹‖ := by rwa [hp]
      exact (mul_pos_iff.mp hh).resolve_right (by
        rintro ⟨hh,_⟩; exact (norm_nonneg _).not_gt hh) |>.1
    have hr : ‖(cubicNormalPolynomial ζ b).derivative.eval (ζ*(s+s⁻¹))‖⁻¹ =
        ‖s-s⁻¹‖/(3*‖ζ‖^2*‖u^3-u⁻¹^3‖) := by
      apply (eq_div_iff hden.ne').mpr
      rw [←hp]
      rw [←mul_assoc,inv_mul_cancel₀ hdpos.ne',one_mul]
    rw [←ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal ‖(cubicNormalPolynomial ζ b).derivative.eval
      (ζ*(s+s⁻¹))‖)⁻¹=ENNReal.ofReal _
    rw [←ENNReal.ofReal_inv_of_pos hdpos,hr]
  rw [inverseSpeed,←e.tsum_eq]
  simp only [he,hterm,tsum_fintype]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_div]

end EHP

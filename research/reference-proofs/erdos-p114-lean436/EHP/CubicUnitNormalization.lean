module

public import EHP.CubicNormalForm
public import EHP.ShortArcPolynomialInverse
public import EHP.UnitCircleArcGeometry

@[expose] public section

noncomputable section

open Polynomial Complex Real Set

namespace EHP

theorem rotate_unit_pair (b d : ℂ) (hd : d≠0)
    (hm : ‖b-d‖=1) (hp : ‖b+d‖=1) :
    ∃ r : ℂ, ‖r‖=1 ∧ r*b= -(‖b‖:ℂ) ∧ (r*d).re=0 := by
  by_cases hb : b=0
  · let r := I*(‖d‖:ℂ)/d
    have hdpos : 0<‖d‖ := norm_pos_iff.mpr hd
    have hr : ‖r‖=1 := by
      dsimp only [r]
      rw [norm_div,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hdpos,div_self hdpos.ne']
    have he : r*d=I*(‖d‖:ℂ) := by dsimp only [r]; field_simp
    refine ⟨r,hr,by simp [hb],?_⟩
    rw [he]
    simp
  · let C := ‖b‖
    have hC : 0<C := norm_pos_iff.mpr hb
    let r := -(C:ℂ)/b
    have hr : ‖r‖=1 := by
      dsimp only [r,C]
      rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hb)]
    have he : r*b= -(C:ℂ) := by dsimp only [r]; field_simp
    have hm' : ‖-(C:ℂ)-r*d‖^2=1 := by
      rw [←he,←mul_sub,norm_mul,hr,one_mul,hm]
      norm_num
    have hp' : ‖-(C:ℂ)+r*d‖^2=1 := by
      rw [←he,←mul_add,norm_mul,hr,one_mul,hp]
      norm_num
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,
      neg_re,neg_im,ofReal_re,ofReal_im,neg_zero,zero_add,zero_sub] at hm' hp'
    have hprod : C*(r*d).re=0 := by nlinarith
    exact ⟨r,hr,he,(mul_eq_zero.mp hprod).resolve_left hC.ne'⟩

theorem cubic_normal_source_rotation (ζ b a : ℂ) (ha : a≠0) :
    affineNormalizedPolynomial (cubicNormalPolynomial ζ b) a 0=
      cubicNormalPolynomial (ζ/a) (b/a^3) := by
  apply Polynomial.funext
  intro z
  rw [affineNormalizedPolynomial_eval,(cubicNormalPolynomial_normalization ζ b).2.1]
  simp only [cubicNormalPolynomial_eval,add_zero]
  field_simp

theorem cubicNormalPolynomial_neg (ζ b : ℂ) :
    cubicNormalPolynomial (-ζ) b=cubicNormalPolynomial ζ b := by
  simp only [cubicNormalPolynomial,neg_sq]

/-- Every centered cubic with two distinct unit-circle critical values
has a length-preserving normal form with a real nonpositive midpoint. -/
theorem cubic_unit_normalization (ζ b : ℂ) (hζ : ζ≠0)
    (hm : ‖b-2*ζ^3‖=1) (hp : ‖b+2*ζ^3‖=1) :
    ∃ ζ' : ℂ, ∃ C S : ℝ,
      length (cubicNormalPolynomial ζ b)=length (cubicNormalPolynomial ζ' (-(C:ℂ))) ∧
      0≤C ∧ 0<S ∧ C^2+S^2=1 ∧ 2*ζ'^3=(S:ℂ)*I := by
  let d := 2*ζ^3
  have hd : d≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hζ)
  obtain ⟨r,hr,hrb,hrd⟩ := rotate_unit_pair b d hd hm hp
  obtain ⟨a,ha3⟩ := IsAlgClosed.exists_pow_nat_eq r⁻¹ (by norm_num : 0<(3:ℕ))
  have han3 : ‖a‖^3=1 := by rw [←norm_pow,ha3,norm_inv,hr,inv_one]
  have han : ‖a‖=1 :=
    (pow_left_inj₀ (norm_nonneg a) zero_le_one (by norm_num : (3:ℕ)≠0)).mp
      (by simpa only [one_pow] using han3)
  have ha : a≠0 := norm_ne_zero_iff.mp (by rw [han]; norm_num)
  let ζ₀ := ζ/a
  have hζ₀ : ζ₀≠0 := div_ne_zero hζ ha
  have hval : 2*ζ₀^3=r*d := by
    dsimp only [ζ₀,d]
    rw [div_pow,ha3,div_inv_eq_mul]
    ring
  have hb : b/a^3= -(‖b‖:ℂ) := by rw [ha3,div_inv_eq_mul,mul_comm,hrb]
  have hlen : length (cubicNormalPolynomial ζ₀ (-(‖b‖:ℂ)))=
      length (cubicNormalPolynomial ζ b) := by
    rw [←hb,←cubic_normal_source_rotation ζ b a ha,
      affineNormalizedPolynomial_unit_length _ a han]
  have hnorm : ‖r*d‖=‖d‖ := by rw [norm_mul,hr,one_mul]
  have hid : |(r*d).im|=‖d‖ := by
    have he : r*d=((r*d).im:ℂ)*I := by
      have hh := (Complex.re_add_im (r*d)).symm
      simpa only [hrd,ofReal_zero,zero_add] using hh
    conv_rhs => rw [←hnorm,he]
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hS : 0<‖d‖ := norm_pos_iff.mpr hd
  have hCS : ‖b‖^2+‖d‖^2=1 := (cubic_unit_critical_relations ζ b hm hp).1
  by_cases him : 0≤(r*d).im
  · refine ⟨ζ₀,‖b‖,‖d‖,hlen.symm,norm_nonneg _,hS,hCS,?_⟩
    rw [hval]
    apply Complex.ext
    · simp [hrd]
    · rw [abs_of_nonneg him] at hid
      calc (r*d).im = ‖d‖ := hid
           _ = ((‖d‖:ℂ)*I).im := by simp
  · refine ⟨-ζ₀,‖b‖,‖d‖,?_,norm_nonneg _,hS,hCS,?_⟩
    · rw [cubicNormalPolynomial_neg]
      exact hlen.symm
    · rw [show 2*(-ζ₀)^3= -(2*ζ₀^3) by ring,hval]
      apply Complex.ext
      · simp [hrd]
      · rw [abs_of_nonpos (le_of_not_ge him)] at hid
        calc (-(r*d)).im = -(r*d).im := neg_im _
             _ = ‖d‖ := hid
             _ = ((‖d‖:ℂ)*I).im := by simp

end EHP

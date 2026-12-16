module

public import EHP.CubicCircleBound
public import EHP.CubicRealParameters
public import EHP.CubicUnitNormalization

@[expose] public section

noncomputable section

open Polynomial Complex Real MeasureTheory Set
open scoped ENNReal

namespace EHP

theorem cubic_normalized_distinct_strict (ζ : ℂ) (C S : ℝ)
    (hC : 0≤C) (hS : 0<S) (hCS : C^2+S^2=1) (hζ3 : 2*ζ^3=(S:ℂ)*I) :
    length (cubicNormalPolynomial ζ (-(C:ℂ)))<length (model 3) := by
  obtain ⟨a,b,τ,hb,hba,ha,hab,hdiff,hprod,hτ,hτ1,haτ,hbτ,hbmax⟩ :=
    cubic_real_parameters C S hC hS hCS
  let q : ℂ := -(C:ℂ)+(S:ℂ)*I
  let v₁ : ℂ := (b:ℂ)+(a:ℂ)*I
  let v₂ : ℂ := (a:ℂ)-(b:ℂ)*I
  have hζ : ζ≠0 := by
    intro h
    have hi := congrArg Complex.im hζ3
    simp [h] at hi
    linarith
  have hq : q= -(C:ℂ)+2*ζ^3 := by rw [hζ3]
  have hqp : q*(-(C:ℂ)-2*ζ^3)=1 := by
    rw [hζ3]
    dsimp only [q]
    apply Complex.ext <;>
      simp only [mul_re,mul_im,add_re,add_im,sub_re,sub_im,neg_re,neg_im,
        ofReal_re,ofReal_im,I_re,I_im,one_re,one_im] <;> nlinarith
  have hqn : ‖q‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg q) zero_le_one).mp
    rw [Complex.sq_norm]
    dsimp only [q]
    simp only [Complex.normSq_apply,add_re,add_im,neg_re,neg_im,mul_re,mul_im,
      ofReal_re,ofReal_im,I_re,I_im]
    nlinarith
  have hqi : q.im≠0 := by dsimp only [q]; simpa using hS.ne'
  have hvp : ‖v₁‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg v₁) zero_le_one).mp
    rw [Complex.sq_norm]
    dsimp only [v₁]
    simp only [Complex.normSq_apply,add_re,add_im,mul_re,mul_im,
      ofReal_re,ofReal_im,I_re,I_im]
    nlinarith
  have hvm : ‖v₂‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg v₂) zero_le_one).mp
    rw [Complex.sq_norm]
    dsimp only [v₂]
    simp only [Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im,
      ofReal_re,ofReal_im,I_re,I_im]
    nlinarith
  have hvip : v₁.im≠0 := by dsimp only [v₁]; simpa using ha.ne'
  have hvim : v₂.im≠0 := by dsimp only [v₂]; simpa using hb.ne'
  have hvrp : v₁.re=b := by simp [v₁]
  have hvrm : v₂.re=a := by simp [v₂]
  have hv2p : v₁^2=q := by
    dsimp only [v₁,q]
    apply Complex.ext <;>
      simp only [pow_two,add_re,add_im,neg_re,neg_im,mul_re,mul_im,
        ofReal_re,ofReal_im,I_re,I_im] <;> nlinarith
  have hv2m : v₂^2= -q := by
    dsimp only [v₂,q]
    apply Complex.ext <;>
      simp only [pow_two,sub_re,sub_im,add_re,add_im,neg_re,neg_im,mul_re,mul_im,
        ofReal_re,ofReal_im,I_re,I_im] <;> nlinarith
  have hbound := cubic_normal_length_le_two_integrals ζ (-(C:ℂ)) q v₁ v₂
    hζ hq hqp hqn hqi hvp hvm hvip hvim (by rw [hvrp]; exact hb.le)
    (by rw [hvrm]; exact ha.le) hv2p hv2m
  rw [hvrp,hvrm,add_comm] at hbound
  have hζnorm : ‖ζ‖^3=a*b := by
    have hh := congrArg norm hζ3
    rw [norm_mul,norm_pow,Complex.norm_ofNat,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hS,norm_I,mul_one,hprod] at hh
    linarith
  have hs3 : ‖ζ‖^3=2*τ*(1-τ^2)/(1+τ^2)^2 := by
    rw [hζnorm,haτ,hbτ]
    field_simp
  have hstrict := cubic_two_integrals_strict τ ‖ζ‖ hτ hτ1 (norm_nonneg _) hs3
    (by rw [←hbτ]; exact hbmax)
  rw [←haτ,←hbτ] at hstrict
  have ha1 : a<1 := by nlinarith [sq_pos_of_pos hb]
  have hb1 : b<1 := by nlinarith [sq_pos_of_pos ha]
  have hnonneg : 0≤(2*‖ζ‖/3)*
      ((∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (a*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (b*Real.cos t))) :=
    mul_nonneg (by positivity) (add_nonneg (cubic_comparison_integral_nonneg a ha.le ha1)
      (cubic_comparison_integral_nonneg b hb.le hb1))
  have hf : length (model 3)≠⊤ :=
    (length_lt_top _ (by
      change 0 < (X^3-Polynomial.C (1:ℂ)).natDegree
      rw [natDegree_X_pow_sub_C]
      norm_num)).ne
  apply lt_of_le_of_lt hbound
  conv_rhs => rw [←ENNReal.ofReal_toReal hf]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mpr hstrict

theorem cubic_unit_distinct_strict (ζ b : ℂ) (hζ : ζ≠0)
    (hm : ‖b-2*ζ^3‖=1) (hp : ‖b+2*ζ^3‖=1) :
    length (cubicNormalPolynomial ζ b)<length (model 3) := by
  obtain ⟨ζ',C,S,hlen,hC,hS,hCS,hζ3⟩ := cubic_unit_normalization ζ b hζ hm hp
  rw [hlen]
  exact cubic_normalized_distinct_strict ζ' C S hC hS hCS hζ3

end EHP

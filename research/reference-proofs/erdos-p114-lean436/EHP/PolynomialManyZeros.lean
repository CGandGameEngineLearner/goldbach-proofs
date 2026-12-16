module

public import EHP.BlaschkeFactorBound
public import EHP.PolynomialDiskGrowth

@[expose] public section

noncomputable section

open Polynomial Finset Complex Metric Set
open scoped ComplexConjugate

namespace EHP

theorem polynomial_divisible_by_distinct_roots (p:ℂ[X]) (A:Finset ℂ)
    (hA:∀ a∈A,p.eval a=0) : (∏ a∈A,(X-C a))∣p := by
  classical
  by_cases hp:p=0
  · rw [hp]; exact dvd_zero _
  rw [Finset.prod_eq_multiset_prod]
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hp A.val).mpr
  apply (Multiset.le_iff_subset A.nodup).mpr
  intro a ha
  exact (mem_roots hp).mpr (hA a ha)

theorem blaschke_modified_factor_norm (b:ℝ) (hb:0<b) (a z:ℂ)
    (ha:‖a‖<b) (hz:‖z‖=b) :
    ‖(b:ℂ)⁻¹*((b:ℂ)^2-conj a*z)‖=‖z-a‖ := by
  have hza:z-a≠0:=by
    intro he
    have hza:=sub_eq_zero.mp he
    rw [hza] at hz
    linarith only [ha,hz]
  have hh:=Complex.norm_canonicalFactor_eval_circle_eq_one
    (by simpa only [mem_ball,dist_zero_right] using ha)
    (by simpa only [mem_sphere,dist_zero_right] using hz)
  rw [Complex.canonicalFactor_apply,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hb] at hh
  have hpos:0<b*‖z-a‖:=mul_pos hb (norm_pos_iff.mpr hza)
  have he:‖(b:ℂ)^2-conj a*z‖=b*‖z-a‖:=(div_eq_one_iff_eq hpos.ne').mp hh
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,he,
    ← mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]

theorem polynomial_many_zeros_bound (p:ℂ[X]) (A:Finset ℂ)
    (hA:∀ a∈A,p.eval a=0) (s b:ℝ) (hs:0≤s) (hb:s<b)
    (hsmall:∀ a∈A,‖a‖≤s) (M:ℝ) (hM:0≤M)
    (hbound:∀ z:ℂ,‖z‖=b→‖p.eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤s) :
    ‖p.eval z‖≤(2*s*b/(s^2+b^2))^A.card*M := by
  classical
  have hb0:0<b:=lt_of_le_of_lt hs hb
  have hbC:(b:ℂ)≠0:=by exact_mod_cast hb0.ne'
  obtain ⟨Q,hQ⟩:=polynomial_divisible_by_distinct_roots p A hA
  let H:ℂ[X]:=Q*∏ a∈A,C ((b:ℂ)⁻¹)*(C ((b:ℂ)^2)-C (conj a)*X)
  have hHnorm (w:ℂ) (hw:‖w‖=b) : ‖H.eval w‖=‖p.eval w‖ := by
    rw [hQ]
    simp only [H,eval_mul,eval_prod,eval_sub,eval_C,eval_X,norm_mul,norm_prod]
    rw [mul_comm ‖Q.eval w‖]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    have he:=blaschke_modified_factor_norm b hb0 a w ((hsmall a ha).trans_lt hb) hw
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0,norm_inv] using he
  have hH:‖H.eval z‖≤M:=polynomial_bound_inside_sphere H b hb0 M
    (fun w hw => (hHnorm w hw).trans_le (hbound w hw)) z (hz.trans hb.le)
  have he:p.eval z=H.eval z*∏ a∈A,((b:ℂ)*(z-a)/((b:ℂ)^2-conj a*z)) := by
    have hf (a:ℂ) (ha:a∈A) :
        ((b:ℂ)⁻¹*((b:ℂ)^2-conj a*z))*
          ((b:ℂ)*(z-a)/((b:ℂ)^2-conj a*z))=z-a := by
      have hd:=blaschke_denominator_ne_zero b s hs hb a z (hsmall a ha) hz
      field_simp
    rw [hQ]
    simp only [H,eval_mul,eval_prod,eval_sub,eval_C,eval_X]
    rw [mul_comm (∏ a∈A,(z-a)) (Q.eval z),mul_assoc,← prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    exact (hf a ha).symm
  have hp: (∏ a∈A,‖(b:ℂ)*(z-a)/((b:ℂ)^2-conj a*z)‖)≤
      (2*s*b/(s^2+b^2))^A.card := by
    calc
      _≤∏ _a∈A,(2*s*b/(s^2+b^2)):=by
        apply Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
        intro a ha
        rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0]
        exact blaschke_factor_small_disk_bound b s hs hb a z (hsmall a ha) hz
      _=_:=by rw [prod_const]
  rw [he,norm_mul,norm_prod]
  calc
    _≤M*(2*s*b/(s^2+b^2))^A.card:=mul_le_mul hH hp (Finset.prod_nonneg (fun a _ => norm_nonneg _)) hM
    _=_:=mul_comm _ _

end EHP

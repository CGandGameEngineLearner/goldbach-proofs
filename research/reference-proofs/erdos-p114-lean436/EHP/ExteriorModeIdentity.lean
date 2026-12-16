module

public import EHP.ComplexPhasePowers
public import EHP.ExteriorContourBound

@[expose] public section

noncomputable section

open Polynomial Complex Real MeasureTheory Set Metric
open scoped ComplexConjugate

namespace EHP

theorem unit_circle_inverse_argument (r : ℝ) (w : ℂ) (hw : ‖w‖=1) :
    conj (w/(r:ℂ))=((r:ℂ)*w)⁻¹ := by
  rw [map_div₀,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
  simp only [div_eq_mul_inv,mul_inv_rev]

theorem root_phase_algebra (m k q : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (w A B : ℂ) (hw : ‖w‖=1) (hA : A≠0) (hB : B≠0) :
    ((((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)))^k /
      ((((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)))^q =
      (w^(2*(m+k)*q))⁻¹*((A/conj A)^k/(B/conj B))^q := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hAc : conj A≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hA
  have hBc : conj B≠0 := (_root_.map_ne_zero (starRingEnd ℂ)).mpr hB
  have hv : ((m:ℂ)*A/((r:ℂ)*w))/conj ((m:ℂ)*A/((r:ℂ)*w)) =
      (A/conj A)/w^2 := by
    simp only [map_div₀,map_mul,Complex.conj_natCast,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    field_simp
  have hg : (((r:ℂ)*w)^m*B)/conj (((r:ℂ)*w)^m*B)=w^(2*m)*(B/conj B) := by
    simp only [map_mul,map_pow,Complex.conj_ofReal,← Complex.inv_eq_conj hw]
    simp only [mul_pow,inv_pow,pow_mul]
    field_simp
    ring
  rw [hv,hg]
  have hwq : (w^(2*(m+k)*q))⁻¹=((w^(2*(m+k)))⁻¹)^q := by
    rw [pow_mul,inv_pow]
  rw [hwq,← mul_pow]
  congr 1
  simp only [div_pow,pow_mul,pow_add]
  field_simp

def polynomialExteriorMode (p : ℂ[X]) (k q : ℕ) (z : ℂ) : ℂ :=
  (‖p.derivative.eval z/p.eval z‖ : ℂ)*
    Complex.exp (2*(q : ℂ)*(((k : ℝ)*(p.derivative.eval z/p.eval z).arg-
      (p.eval z).arg : ℝ) : ℂ)*Complex.I)

theorem polynomialExteriorMode_kernel (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (H : ℂ → ℂ) (hH : ∀ t ∈ ball (0 : ℂ) 1, ‖H t‖^2=‖rootResolvent ξ t‖)
    (k q : ℕ) (r : ℝ) (hr : 1 < r) (w : ℂ) (hw : ‖w‖=1) :
    polynomialExteriorMode p k q ((r:ℂ)*w)=
      ((p.natDegree:ℂ)/(r:ℂ))*exteriorModeKernel ξ H k q r w := by
  have hr0 : 0 < r := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hz0 : (r:ℂ)*w≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0
  have hzn : ‖(r:ℂ)*w‖=r := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr0.le,hw,mul_one]
  have hzn1 : 1 < ‖(r:ℂ)*w‖ := by rwa [hzn]
  have ht : ((r:ℂ)*w)⁻¹ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_inv,hzn]
    exact inv_lt_one_of_one_lt₀ hr
  have hA := rootResolvent_ne_zero hn ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hB := rootProduct_ne_zero ξ hunit _ (mem_ball_zero_iff.mp ht)
  have hP := rootProduct_polynomial_identity p hp ξ hξ ((r:ℂ)*w) hz0
  have hV := rootResolvent_logDerivative p hp hn ξ hξ hunit ((r:ℂ)*w) hzn1
  have hmC : (p.natDegree:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hPn : p.eval ((r:ℂ)*w)≠0 := by rw [hP]; exact mul_ne_zero (pow_ne_zero _ hz0) hB
  have hVn : p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)≠0 := by
    rw [hV]; exact div_ne_zero (mul_ne_zero hmC hA) hz0
  have hnorm : ‖p.derivative.eval ((r:ℂ)*w)/p.eval ((r:ℂ)*w)‖=
      (p.natDegree:ℝ)/r*‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ := by
    rw [hV,norm_div,norm_mul,Complex.norm_natCast,hzn]
    ring
  unfold polynomialExteriorMode
  rw [exp_phase_difference _ _ hVn hPn k q,hnorm,hV,hP,
    root_phase_algebra p.natDegree k q hn r hr0 w _ _ hw hA hB]
  unfold exteriorModeKernel exteriorModePlus exteriorModeMinus
  rw [unit_circle_inverse_argument r w hw]
  have hs := sqrt_mode_product (rootResolvent ξ ((r:ℂ)*w)⁻¹)
    (rootProduct ξ ((r:ℂ)*w)⁻¹) (H ((r:ℂ)*w)⁻¹) (hH _ ht) k q
  push_cast
  calc
    _ = ((p.natDegree:ℂ)/(r:ℂ))*(w^(2*(p.natDegree+k)*q))⁻¹*
        ((‖rootResolvent ξ ((r:ℂ)*w)⁻¹‖ : ℂ)*
        ((rootResolvent ξ ((r:ℂ)*w)⁻¹/conj (rootResolvent ξ ((r:ℂ)*w)⁻¹))^k /
          (rootProduct ξ ((r:ℂ)*w)⁻¹/conj (rootProduct ξ ((r:ℂ)*w)⁻¹)))^q) := by ring
    _ = _ := by rw [← hs]; ring

end EHP

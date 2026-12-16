module

public import EHP.SampledIntersections
public import EHP.ProjectionScaling
public import EHP.CriticalValueScaling

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem scaleRoots_eval_inverse_mul (p : ℂ[X]) (r z : ℂ) (hr : r≠0) :
    (p.scaleRoots r).eval z=r^p.natDegree*p.eval (r⁻¹*z) := by
  have h := scaleRoots_eval_mul p (r⁻¹*z) r
  simpa only [← mul_assoc,mul_inv_cancel₀ hr,one_mul] using h

theorem affineRealInverse_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0<r)
    (u : ℂ) (hu : u≠0) :
    affineRealInverse (p.scaleRoots (r:ℂ)) 0 u=
      (fun z : ℂ => (r⁻¹:ℝ)*z) ⁻¹' affineRealInverse p 0 u := by
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  ext z
  simp only [affineRealInverse,mem_preimage,affine_real_membership _ _ _ hu,sub_zero]
  rw [scaleRoots_eval_inverse_mul p _ z hrC]
  have he : u⁻¹*((r:ℂ)^p.natDegree*p.eval ((r:ℂ)⁻¹*z))=
      ((r^p.natDegree:ℝ):ℂ)*(u⁻¹*p.eval ((r⁻¹:ℝ)*z)) := by
    push_cast
    ring
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    mul_eq_zero,pow_ne_zero _ hr.ne',false_or]

theorem polynomialAngularCount_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0<r)
    (φ θ h : ℝ) :
    polynomialAngularCount (p.scaleRoots (r:ℂ)) φ θ h=
      polynomialAngularCount p φ θ (r⁻¹*h) := by
  rw [polynomialAngularCount_eq_intersections,
    affineRealInverse_scaleRoots_positive p r hr _ (Complex.exp_ne_zero _),
    curveIntersectionCount_preimage_real_mul _ r⁻¹ (inv_ne_zero hr.ne'),
    polynomialAngularCount_eq_intersections]

theorem sampledLineDeficit_scaleRoots_positive (p : ℂ[X]) (r : ℝ) (hr : 0<r)
    (k : ℕ) (ψ : ℝ) :
    sampledLineDeficit (p.scaleRoots (r:ℂ)) k ψ=ENNReal.ofReal r*sampledLineDeficit p k ψ := by
  unfold sampledLineDeficit
  simp only [natDegree_scaleRoots,polynomialAngularCount_scaleRoots_positive p r hr]
  have he (θ : ℝ) : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p (ψ-(k:ℝ)*θ) θ (r⁻¹*h))=
      ENNReal.ofReal r*(∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h) := by
    simpa only [inv_inv] using lintegral_comp_positive_mul
      (fun h : ℝ => (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h)
      r⁻¹ (inv_pos.mpr hr)
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

theorem root_enumeration_scaleRoots (p : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (r : ℂ) (hr : r≠0) :
    (List.ofFn (fun j => r*ξ j) : Multiset ℂ)=(p.scaleRoots r).roots := by
  rw [roots_scaleRoots p (isUnit_iff_ne_zero.mpr hr),← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Function.comp_def]

end EHP

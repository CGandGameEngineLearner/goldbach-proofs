module

public import EHP.RotatedExteriorInverse
public import EHP.PolynomialAngularCount

@[expose] public section

noncomputable section

open Polynomial Complex Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

def rotatedMonic (p : ℂ[X]) (a : ℝ) : ℂ[X] :=
  p.scaleRoots (Complex.exp ((a:ℂ)*Complex.I))⁻¹

theorem rotatedMonic_natDegree (p : ℂ[X]) (a : ℝ) :
    (rotatedMonic p a).natDegree=p.natDegree := natDegree_scaleRoots _ _

theorem rotatedMonic_monic (p : ℂ[X]) (hp : p.Monic) (a : ℝ) :
    (rotatedMonic p a).Monic := (monic_scaleRoots_iff _).mpr hp

theorem rotatedMonic_centered (p : ℂ[X]) (hc : IsCentered p) (a : ℝ) :
    IsCentered (rotatedMonic p a) := centered_scaleRoots p hc _

theorem rotatedMonic_eval (p : ℂ[X]) (a : ℝ) (z : ℂ) :
    (rotatedMonic p a).eval z=
      Complex.exp (-((p.natDegree:ℝ)*a:ℝ)*Complex.I)*
        p.eval (Complex.exp ((a:ℂ)*Complex.I)*z) := by
  let v := Complex.exp ((a:ℂ)*Complex.I)
  have hv : v≠0 := Complex.exp_ne_zero _
  have h := scaleRoots_eval_mul p (v*z) v⁻¹
  have he : v⁻¹^p.natDegree=Complex.exp (-((p.natDegree:ℝ)*a:ℝ)*Complex.I) := by
    dsimp [v]
    rw [inv_pow,← Complex.exp_nat_mul,← Complex.exp_neg]
    congr 1
    push_cast
    ring
  simpa only [rotatedMonic,← mul_assoc,inv_mul_cancel₀ hv,one_mul,he] using! h

theorem rotatedMonic_real_inverse (p : ℂ[X]) (a : ℝ) :
    {z : ℂ | ((rotatedMonic p a).eval z).im=0}=
      (fun z : ℂ => Complex.exp ((a:ℂ)*Complex.I)*z) ⁻¹'
        affineRealInverse p 0 (Complex.exp ((((p.natDegree:ℝ)*a:ℝ):ℂ)*Complex.I)) := by
  ext z
  simp only [mem_ofPred_eq,mem_preimage,rotatedMonic_eval,affineRealInverse,
    affine_real_membership _ _ _ (Complex.exp_ne_zero _),sub_zero]
  rw [← Complex.exp_neg]
  push_cast
  ring_nf

theorem rotatedMonic_intersection_count (p : ℂ[X]) (a θ h : ℝ) :
    curveIntersectionCount {z : ℂ | ((rotatedMonic p a).eval z).im=0} (θ-a) h=
      polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h := by
  rw [rotatedMonic_real_inverse,curveIntersectionCount_preimage_rotation,
    sub_add_cancel,polynomialAngularCount_eq_intersections]

theorem projectionLength_preimage_rotation (S : Set ℂ) (a θ : ℝ) :
    projectionLength ((fun z : ℂ => Complex.exp ((a:ℂ)*Complex.I)*z) ⁻¹' S) θ=
      projectionLength S (θ+a) := by
  unfold projectionLength
  simp only [curveIntersectionCount_preimage_rotation]

def targetDiskLineSlice (p : ℂ[X]) (φ T : ℝ) : Set ℂ :=
  {z : ℂ | ‖p.eval z‖ ≤ T^p.natDegree ∧
    (Complex.exp (-(φ:ℂ)*Complex.I)*p.eval z).im=0}

theorem rotatedMonic_truncation (p : ℂ[X]) (a T : ℝ) :
    inverseLineTruncation (rotatedMonic p a) T=
      (fun z : ℂ => Complex.exp ((a:ℂ)*Complex.I)*z) ⁻¹'
        targetDiskLineSlice p ((p.natDegree:ℝ)*a) T := by
  ext z
  rw [mem_inverseLineTruncation,rotatedMonic_eval,rotatedMonic_natDegree]
  have hn : ‖Complex.exp (-((p.natDegree:ℝ)*a:ℝ)*Complex.I)‖=1 := by
    simpa only [Complex.ofReal_neg] using
      Complex.norm_exp_ofReal_mul_I (-((p.natDegree:ℝ)*a))
  simp only [norm_mul,hn,one_mul,mem_preimage,targetDiskLineSlice,mem_ofPred_eq]
  exact and_comm

theorem rotatedMonic_truncated_projection (p : ℂ[X]) (a θ T : ℝ) :
    projectionLength (inverseLineTruncation (rotatedMonic p a) T) (θ-a)=
      projectionLength (targetDiskLineSlice p ((p.natDegree:ℝ)*a) T) θ := by
  rw [rotatedMonic_truncation,projectionLength_preimage_rotation,sub_add_cancel]

end EHP

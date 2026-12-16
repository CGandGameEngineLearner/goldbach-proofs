module

public import EHP.LogDerivativeDisk
public import EHP.WeightedRootEnergy

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal

namespace EHP

theorem integrable_inverse_distance_closedBall (a b : ℂ) (R : ℝ) (hR : 0<R) :
    IntegrableOn (fun z : ℂ => ‖z-a‖⁻¹) (closedBall b R) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (show AEStronglyMeasurable (fun z : ℂ => ‖z-a‖⁻¹)
      (volume.restrict (closedBall b R)) from (by fun_prop :
        Measurable (fun z : ℂ => ‖z-a‖⁻¹)).aestronglyMeasurable)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))).mp
  exact ne_of_lt ((inverse_distance_rearrangement a R hR _ measurableSet_closedBall
    (by simp)).trans_lt ENNReal.ofReal_lt_top)

theorem integral_inverse_distance_closedBall_le (a b : ℂ) (R : ℝ) (hR : 0<R) :
    (∫ z in closedBall b R, ‖z-a‖⁻¹)≤2*Real.pi*R := by
  have h := inverse_distance_rearrangement a R hR (closedBall b R)
    measurableSet_closedBall (by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_inverse_distance_closedBall a b R hR)
    (Eventually.of_forall (fun z => inv_nonneg.mpr (norm_nonneg (z-a))))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

theorem rootTriangleDefect_integrable_disk {m : ℕ} (ξ : Fin m → ℂ)
    (b : ℂ) (R : ℝ) (hR : 0<R) :
    IntegrableOn (rootTriangleDefect ξ) (closedBall b R) := by
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall b R) :=
    integrable_finsetSum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) b R hR)
  apply hsum.mono' (measurable_rootTriangleDefect ξ).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (rootTriangleDefect_nonneg ξ z)]
  dsimp only [rootTriangleDefect]
  simp only [one_div,norm_inv]
  simpa only [one_div] using sub_le_self (∑ j, ‖z-ξ j‖⁻¹)
    (norm_nonneg (∑ j, (1:ℂ)/(z-ξ j)))

theorem root_energy_disk_bound (p : ℂ[X]) (hp : p≠0)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (T : ℝ) (hT : 0<T) :
    (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)/Real.pi ≤
      2*(p.natDegree:ℝ)*T-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖)/Real.pi := by
  classical
  have hsum : IntegrableOn (fun z : ℂ => ∑ j, ‖z-ξ j‖⁻¹) (closedBall 0 T) :=
    integrable_finsetSum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)
  have hV := integrable_logDerivative_norm_disk p hp 0 T hT
  have hae : ∀ᵐ z : ℂ, p.eval z≠0 :=
    compl_mem_ae_iff.mpr ((Polynomial.finite_setOfPred_isRoot hp).measure_zero volume)
  have he : (∫ z in closedBall (0:ℂ) T, rootTriangleDefect ξ z)=
      (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹)-
        (∫ z in closedBall (0:ℂ) T, ‖p.derivative.eval z/p.eval z‖) := by
    rw [← integral_sub hsum hV]
    apply integral_congr_ae
    filter_upwards [hae.filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    rw [root_enumeration_logarithmic_derivative p ξ hξ z hz]
    simp only [rootTriangleDefect,one_div,norm_inv]
  have hs : (∫ z in closedBall (0:ℂ) T, ∑ j, ‖z-ξ j‖⁻¹)≤
      2*Real.pi*(p.natDegree:ℝ)*T := by
    rw [integral_finsetSum _ (fun j _ => integrable_inverse_distance_closedBall (ξ j) 0 T hT)]
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => integral_inverse_distance_closedBall_le (ξ j) 0 T hT)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_comm,mul_left_comm,mul_assoc] using hh
  rw [he,sub_div]
  have hh := (div_le_div_of_nonneg_right hs Real.pi_pos.le)
  have heq : (2*Real.pi*(p.natDegree:ℝ)*T)/Real.pi=2*(p.natDegree:ℝ)*T := by
    field_simp
  rw [heq] at hh
  exact sub_le_sub_right hh _

end EHP

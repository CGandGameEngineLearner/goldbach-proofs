module

public import EHP.MeanSegmentPhaseLoss
public import EHP.ParallelSliceRoots

@[expose] public section
noncomputable section
open Polynomial Complex MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace EHP

def averagedSliceCost {m : ℕ} (F : ℂ[X]) (ξ : Fin m → ℂ) (s θ h : ℝ) : ℝ≥0∞ :=
  (∑ i, ENNReal.ofReal (1-rotatingRootDrop (ξ i) s h θ/Real.pi))+
    ((F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 θ h)

set_option maxHeartbeats 1000000 in
private theorem measurable_missing_slice_count (F : ℂ[X]) :
    Measurable (fun z : ℝ×ℝ => (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 z.1 z.2) := by
  simpa only [Function.comp_def] using! (measurable_const (a:=(F.natDegree:ℝ≥0∞))).sub
    ((measurable_polynomialAngularCount F).comp (show Measurable (fun v : ℝ×ℝ => (0,v)) by fun_prop))

private theorem measurable_single_root_loss (ξ : ℂ) (s : ℝ) :
    Measurable (fun z : ℝ×ℝ => ENNReal.ofReal (1-rotatingRootDrop ξ s z.2 z.1/Real.pi)) :=
  ENNReal.measurable_ofReal.comp (measurable_const.sub ((measurable_rotatingRootDrop ξ s).div_const _))

theorem measurable_averagedSliceCost {m : ℕ} (F : ℂ[X]) (ξ : Fin m → ℂ) (s : ℝ) :
    Measurable (Function.uncurry (averagedSliceCost F ξ s)) :=
  (Finset.measurable_sum Finset.univ (fun i _ => measurable_single_root_loss (ξ i) s)).add
    (measurable_missing_slice_count F)

theorem averagedSliceCost_integral_le {m : ℕ} (F : ℂ[X]) (hF : F.Monic) (hn : 0<F.natDegree)
    (ξ : Fin m → ℂ) (s H : ℝ) (hs : 0<s) (hH : 0<H) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H, averagedSliceCost F ξ s θ h) ≤
      ENNReal.ofReal ((m:ℝ)*(2*H^2/s)+4*(∑ i, ‖ξ i‖)+2*lineDeficit F) := by
  let μ := volume.restrict (Icc (0:ℝ) (2*Real.pi))
  let ν := volume.restrict (Ioo (0:ℝ) H)
  let loss := fun (i : Fin m) (z : ℝ×ℝ) => ENNReal.ofReal (1-rotatingRootDrop (ξ i) s z.2 z.1/Real.pi)
  let miss := fun z : ℝ×ℝ => (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 z.1 z.2
  have hi (i : Fin m) : (∫⁻ z, loss i z ∂μ.prod ν)≤
      ENNReal.ofReal (2*H^2/s)+4*(‖ξ i‖₊:ℝ≥0∞) := by
    rw [lintegral_prod _ (measurable_single_root_loss _ _).aemeasurable]
    exact lintegral_root_phase_loss (ξ i) s H hs hH
  have hmiss : (∫⁻ z, miss z ∂μ.prod ν)≤ENNReal.ofReal (2*lineDeficit F) := by
    rw [lintegral_prod _ (measurable_missing_slice_count _).aemeasurable]
    exact bounded_positive_height_missing_intersections F hF hn H
  rw [lintegral_lintegral (measurable_averagedSliceCost F ξ s).aemeasurable]
  change (∫⁻ z, (∑ i, loss i z)+miss z ∂μ.prod ν)≤_
  rw [lintegral_add_left (Finset.measurable_sum Finset.univ (fun i _ => measurable_single_root_loss (ξ i) s)),
    lintegral_finsetSum _ (fun i _ => measurable_single_root_loss (ξ i) s)]
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hi i)) hmiss).trans_eq ?_
  have hcoef : 0≤2*H^2/s := by positivity
  have hδ := lineDeficit_nonneg F hF hn
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity : (0:ℝ)≤m),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [ENNReal.ofReal_natCast,ofReal_norm,eNorm_eq_nnNorm,ENNReal.ofReal_ofNat]

theorem averagedSliceCost_toReal {m : ℕ} (F : ℂ[X]) (hF : F.Monic) (ξ : Fin m → ℂ)
    (s θ h : ℝ) (hdir : (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0)
    (hex : ∀ i, normalProjection θ (ξ i)≠h) :
    (averagedSliceCost F ξ s θ h).toReal =
      (m:ℝ)-segmentPhaseDrop ξ (Complex.exp ((θ:ℂ)*I)) h s+
        F.natDegree-(realSlice F (Complex.exp ((θ:ℂ)*I)) h).roots.toFinset.card := by
  have hnon := realSlice_ne_zero F hF (Complex.exp_ne_zero _) h hdir
  have hpos (i : Fin m) : 0≤1-rotatingRootDrop (ξ i) s h θ/Real.pi :=
    sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (rotatingRootDrop_lt_pi (ξ i) s h θ (hex i)).le)
  rw [averagedSliceCost,polynomialAngularCount_zero_eq,
    polynomial_intersection_count_eq_root_card F θ h hnon,←ENNReal.natCast_sub,
    ←ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos i),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hpos i)),
    ENNReal.toReal_natCast,Nat.cast_sub (R:=ℝ) (sliceIntersection_count_le F (Complex.exp ((θ:ℂ)*I)) h)]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,←Finset.sum_div,segmentPhaseDrop,rotatingRootDrop,
    neg_mul,Complex.exp_neg]
  ring

end EHP

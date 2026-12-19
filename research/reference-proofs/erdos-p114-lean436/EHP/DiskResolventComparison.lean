module

public import EHP.WeightedRootSimilarity
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open Complex Real Set Metric MeasureTheory
open scoped ENNReal ComplexConjugate

namespace EHP

/-- Density of the pair (cos θ, sin θ cos φ), after the two angular
Jacobians have been removed. Only values inside the unit disk are used. -/
def angularDiskWeight (z : ℂ) : ℝ := Real.sqrt (1-‖z‖^2)/Real.sqrt (1-z.re^2)

private theorem measurable_diskWeight : Measurable angularDiskWeight := by
  unfold angularDiskWeight
  fun_prop

private theorem disk_weight_nonneg (z : ℂ) : 0≤angularDiskWeight z :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem ball_integral_isometry (e : ℂ ≃ₗᵢ[ℝ] ℂ) (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in ball (0:ℂ) 1, f (e z))=∫⁻ z in ball (0:ℂ) 1, f z := by
  classical
  let D := ball (0:ℂ) 1
  have hmem (z : ℂ) : e z∈D ↔ z∈D := by simp [D,mem_ball]
  have hind (z : ℂ) : D.indicator f (e z)=D.indicator (fun w => f (e w)) z := by
    by_cases hz : z∈D
    · simp [Set.indicator_of_mem,hz,(hmem z).mpr hz]
    · have hz' : e z∉D := fun h => hz ((hmem z).mp h)
      rw [indicator_of_notMem hz',indicator_of_notMem hz]
  have h := e.measurePreserving.lintegral_comp (hf.indicator (s:=D) measurableSet_ball)
  rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator measurableSet_ball]
  exact (lintegral_congr hind).symm.trans h

private theorem ennreal_two_le_cancel {a b : ℝ≥0∞} (h : 2*a≤2*b) : a≤b := by
  have hh := mul_le_mul_left h (2:ℝ≥0∞)⁻¹
  rw [mul_comm _ (2:ℝ≥0∞)⁻¹,mul_comm _ (2:ℝ≥0∞)⁻¹] at hh
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠⊤),one_mul] using hh

private theorem disk_pair_integral_le (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    (f g : ℂ → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ z∈ball (0:ℂ) 1, f z+f (e z)≤g z+g (e z)) :
    (∫⁻ z in ball (0:ℂ) 1, f z)≤∫⁻ z in ball (0:ℂ) 1, g z := by
  have hh : (∫⁻ z in ball (0:ℂ) 1, f z+f (e z))≤∫⁻ z in ball (0:ℂ) 1, g z+g (e z) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:ℂ)) (ε:=1))] with z hz
    exact h z hz
  rw [lintegral_add_left hf,lintegral_add_left hg,ball_integral_isometry e f hf,
    ball_integral_isometry e g hg,←two_mul,←two_mul] at hh
  exact ennreal_two_le_cancel hh

private def pairedResolvent (u v : ℝ) := 2*u/(u^2-v^2)

private theorem coord_bounds (e : ℂ ≃ₗᵢ[ℝ] ℂ) {z : ℂ} (hz : z∈ball (0:ℂ) 1) :
    |(e z).im|<1 ∧ |(e z).re|<1 := by
  have h : ‖e z‖<1 := by simpa [mem_ball] using hz
  exact ⟨(Complex.abs_im_le_norm _).trans_lt h,(Complex.abs_re_le_norm _).trans_lt h⟩

private theorem resolvent_den_pos {u v : ℝ} (hu : 1<u) (hv : |v|<1) : 0<u^2-v^2 := by
  have h := (sq_lt_sq₀ (abs_nonneg v) (by linarith : 0≤u)).mpr (hv.trans hu)
  rwa [sq_abs,←sub_pos] at h

private theorem pair_resolvent_nonneg {u v : ℝ} (hu : 1<u) (hv : |v|<1) : 0≤pairedResolvent u v :=
  div_nonneg (by linarith) (resolvent_den_pos hu hv).le

private theorem disk_resolvent_symmetry (e : ℂ ≃ₗᵢ[ℝ] ℂ) (u : ℝ) (hu : 1<u) :
    2*(∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-(e z).im))) =
      ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z*pairedResolvent u (e z).im) := by
  let f (z : ℂ) := ENNReal.ofReal (angularDiskWeight z/(u-(e z).im))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (measurable_diskWeight.div (measurable_const.sub (Complex.measurable_im.comp e.continuous.measurable)))
  let neg : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (-1)
  have he (z : ℂ) : neg z= -z := by simp [neg]
  have hsum := lintegral_add_left (μ:=volume.restrict (ball (0:ℂ) 1)) hf (fun z => f (neg z))
  rw [ball_integral_isometry neg f hf,←two_mul] at hsum
  change 2*(∫⁻ z in ball (0:ℂ) 1, f z)=_
  rw [←hsum]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:ℂ)) (ε:=1))] with z hz
  have h := abs_lt.mp (coord_bounds e hz).1
  have hminus : 0<u-(e z).im := by linarith only [hu,h.2]
  have hplus : 0<u+(e z).im := by linarith only [hu,h.1]
  have hd := resolvent_den_pos hu (coord_bounds e hz).1
  simp only [f,he,map_neg,Complex.neg_im,sub_neg_eq_add,
    show angularDiskWeight (-z)=angularDiskWeight z by simp [angularDiskWeight]]
  rw [←ENNReal.ofReal_add (div_nonneg (disk_weight_nonneg _) hminus.le)
    (div_nonneg (disk_weight_nonneg _) hplus.le)]
  congr 1
  unfold pairedResolvent
  field_simp [hminus.ne',hplus.ne',hd.ne']; ring

private theorem diskWeight_order (e : ℂ ≃ₗᵢ[ℝ] ℂ) {z : ℂ} (hz : z∈ball (0:ℂ) 1)
    (h : z.im^2≤(e z).im^2) : angularDiskWeight (e z)≤angularDiskWeight z := by
  have hsq (w : ℂ) : ‖w‖^2=w.re^2+w.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hrot := hsq (e z)
  rw [e.norm_map] at hrot
  have hx := (Complex.abs_re_le_norm z).trans_lt (show ‖z‖<1 by simpa [mem_ball] using hz)
  have hr := (sq_lt_sq₀ (abs_nonneg z.re) (by norm_num : (0:ℝ)≤1)).mpr hx
  rw [sq_abs,one_pow] at hr
  unfold angularDiskWeight
  rw [e.norm_map]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (sub_pos.mpr hr))
    (Real.sqrt_le_sqrt (by linarith only [hsq z,hrot,h]))

/-- Reflection across the angle bisector exchanges the two projections.
After pairing opposite points, the projection with larger square also
has the larger resolvent. -/
theorem disk_resolvent_reflection_minimum (e : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hi : Function.Involutive e) (u : ℝ) (hu : 1<u) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-z.im))) ≤
      ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-(e z).im)) := by
  let K (z : ℂ) := pairedResolvent u z.im
  let f (z : ℂ) := ENNReal.ofReal (angularDiskWeight z*K z)
  let g (z : ℂ) := ENNReal.ofReal (angularDiskWeight z*K (e z))
  have hK : Measurable K := by unfold K pairedResolvent; fun_prop
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_diskWeight.mul hK)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    (measurable_diskWeight.mul (hK.comp e.continuous.measurable))
  have hm (w : ℂ) (hw : w∈ball (0:ℂ) 1) : e w∈ball (0:ℂ) 1 := by simpa [mem_ball] using hw
  have ha (z : ℂ) (hz : z∈ball (0:ℂ) 1) : |z.im|<1 :=
    (Complex.abs_im_le_norm _).trans_lt (by simpa [mem_ball] using hz)
  have hk₀ (z : ℂ) (hz : z∈ball (0:ℂ) 1) : 0≤K z := pair_resolvent_nonneg hu (ha z hz)
  have horder (z : ℂ) (hz : z∈ball (0:ℂ) 1) (h : z.im^2≤(e z).im^2) :
      K z≤K (e z) := div_le_div_of_nonneg_left (by linarith : 0≤2*u)
        (resolvent_den_pos hu (ha _ (hm z hz))) (by linarith only [h])
  have hcomp := disk_pair_integral_le e f g hf hg (by
    intro z hz
    have hze := hm z hz
    dsimp only [f,g]
    rw [hi z,←ENNReal.ofReal_add (mul_nonneg (disk_weight_nonneg _) (hk₀ z hz))
      (mul_nonneg (disk_weight_nonneg _) (hk₀ _ hze)),
      ←ENNReal.ofReal_add (mul_nonneg (disk_weight_nonneg _) (hk₀ _ hze))
      (mul_nonneg (disk_weight_nonneg _) (hk₀ z hz))]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : z.im^2≤(e z).im^2
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (diskWeight_order e hz h))
          (sub_nonneg.mpr (horder z hz h))]
    · have hr : (e z).im^2≤(e (e z)).im^2 := by rw [hi]; exact le_of_not_ge h
      have hw := diskWeight_order e hze hr
      have hk := horder (e z) hze hr
      rw [hi] at hw hk
      nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hk)])
  apply ennreal_two_le_cancel
  have h0 := disk_resolvent_symmetry (LinearIsometryEquiv.refl ℝ ℂ) u hu
  change 2*(∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-z.im))) =
    ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z*pairedResolvent u z.im) at h0
  rw [h0,disk_resolvent_symmetry e u hu]
  exact hcomp

theorem disk_directional_resolvent_minimum (u η σ : ℝ) (hu : 1<u) (hun : η^2+σ^2=1) :
    (∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-z.im))) ≤
      ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (angularDiskWeight z/(u-(η*z.re+σ*z.im))) := by
  let c : ℂ := ⟨-σ,η⟩
  have hc : ‖c‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg c) (by norm_num : (0:ℝ)≤1)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (-σ)*(-σ)+η*η=1^2
    nlinarith only [hun]
  let a : Circle := ⟨c,mem_sphere_zero_iff_norm.mpr hc⟩
  let e := Complex.conjLIE.trans (rotation a)
  have hm (z : ℂ) : e z=c*conj z := rfl
  have hi : Function.Involutive e := by
    intro z
    rw [hm,hm,map_mul,conj_conj,←mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    simp
  have hp (z : ℂ) : (e z).im=η*z.re+σ*z.im := by
    rw [hm,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    change -σ*(-z.im)+η*z.re=_
    ring
  simpa only [hp] using disk_resolvent_reflection_minimum e hi u hu

end EHP

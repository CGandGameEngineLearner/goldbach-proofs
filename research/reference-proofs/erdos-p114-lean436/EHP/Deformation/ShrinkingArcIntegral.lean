module

public import EHP.Deformation.ExceptionalDirections
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Complex
open scoped ENNReal NNReal Topology ComplexConjugate

namespace EHP

theorem lintegral_unitCircle_le_of_pole_support (S : Finset ℂ) (R B : ℝ)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (f : ℂ → ℝ≥0∞)
    (hbound : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≤ ENNReal.ofReal B)
    (hsupport : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S R) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, f ξ ∂(μH[1] : Measure ℂ) ≤
      ENNReal.ofReal (B * (2 * Real.pi * S.card * R)) := by
  classical
  let E := poleDirectionNeighborhoods S R
  have hE : MeasurableSet E := measurableSet_poleDirectionNeighborhoods S R
  calc
    _ ≤ ∫⁻ ξ in sphere (0 : ℂ) 1, E.indicator (fun _ => ENNReal.ofReal B) ξ
        ∂(μH[1] : Measure ℂ) := by
      apply setLIntegral_mono' isClosed_sphere.measurableSet
      intro ξ hξ
      by_cases he : ξ ∈ E
      · rw [indicator_of_mem he]
        exact hbound ξ hξ
      · have hz : f ξ = 0 := by by_contra hz; exact he (hsupport ξ hξ hz)
        rw [hz]
        exact zero_le
    _ ≤ ∫⁻ ξ, E.indicator (fun _ => ENNReal.ofReal B) ξ ∂(μH[1] : Measure ℂ) :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal B * μH[1] E := by rw [lintegral_indicator hE, setLIntegral_const]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * Real.pi * S.card * R) :=
      mul_le_mul_of_nonneg_left (poleDirectionNeighborhoods_length_le S R hR) zero_le
    _ = _ := (ENNReal.ofReal_mul hB).symm

theorem lintegral_unitCircle_le_shrinking_support (S : Finset ℂ) (R C x t : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (ht : 0 < t) (f : ℂ → ℝ≥0∞)
    (hbound : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≤ ENNReal.ofReal (C * t ^ (-x)))
    (hsupport : ∀ ξ ∈ sphere (0 : ℂ) 1, f ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S (R * t)) :
    ∫⁻ ξ in sphere (0 : ℂ) 1, f ξ ∂(μH[1] : Measure ℂ) ≤
      ENNReal.ofReal ((2 * Real.pi * S.card * R * C) * t ^ (1 - x)) := by
  have H := lintegral_unitCircle_le_of_pole_support S (R * t) (C * t ^ (-x))
    (mul_nonneg hR ht.le) (mul_nonneg hC (Real.rpow_nonneg ht.le _)) f hbound hsupport
  have he : C * t ^ (-x) * (2 * Real.pi * S.card * (R * t)) =
      (2 * Real.pi * S.card * R * C) * t ^ (1 - x) := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]
    ring
  rwa [he] at H

theorem tendsto_lintegral_shrinking_pole_support (S : Finset ℂ) (R C x : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hx : x < 1) (f : ℝ → ℂ → ℝ≥0∞)
    (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ ∈ sphere (0 : ℂ) 1,
      f r ξ ≤ ENNReal.ofReal (C * (1 - r ^ 2) ^ (-x)))
    (hsupport : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ξ ∈ sphere (0 : ℂ) 1,
      f r ξ ≠ 0 → ξ ∈ poleDirectionNeighborhoods S (R * (1 - r ^ 2))) :
    Tendsto (fun r => ∫⁻ ξ in sphere (0 : ℂ) 1, f r ξ ∂(μH[1] : Measure ℂ))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (1 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hbase : Tendsto (fun r : ℝ => 1 - r ^ 2) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    simpa only [one_pow, sub_self] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hid.pow 2))
  have hpow := hbase.rpow_const_nhds_zero (by linarith : 0 < 1 - x)
  have hzero : Tendsto (fun r : ℝ =>
      ENNReal.ofReal ((2 * Real.pi * S.card * R * C) * (1 - r ^ 2) ^ (1 - x)))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] using!
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (show Tendsto (fun r : ℝ => (2 * Real.pi * S.card * R * C) * (1 - r ^ 2) ^ (1 - x))
          (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) from by simpa using hpow.const_mul _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
  · exact Eventually.of_forall (fun _ => zero_le)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact lintegral_unitCircle_le_shrinking_support S R C x (1 - r ^ 2) hR hC
      (by nlinarith [hr.1, hr.2]) (f r) (hbound r hr) (hsupport r hr)

end EHP

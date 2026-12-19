module

public import EHP.AnalyticLengthVariation
public import EHP.ConformalLength
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

noncomputable section

open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology Real ENNReal NNReal

namespace EHP

/-- A positive first Jacobian coefficient forces an actual increase in
polynomial lemniscate length. Only containment of the transported curve
is needed, so no unproved full-fiber assertion enters this implication. -/
theorem exists_length_increase_of_analytic_variation
    (p : ℂ[X]) (hn : 0 < p.natDegree) (F : ℂ → ℂ[X]) (Ψ : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hcurve : lemniscate p ⊆ U) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hspatial : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) U)
    (hinj : ∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) U)
    (hparam : ∀ z ∈ lemniscate p, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R))
    (hinit : ∀ z ∈ lemniscate p, deriv (Ψ 0) z = 1)
    (hne : ∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ lemniscate p, deriv (Ψ t) z ≠ 0)
    (hmap : ∀ t ∈ ball (0 : ℂ) R, MapsTo (Ψ t) (lemniscate p) (lemniscate (F t)))
    (hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) :
    ∃ t ∈ sphere (0 : ℂ) r, length p < length (F t) := by
  classical
  let J : lemniscate p → ℂ → ℂ := fun z t => deriv (Ψ t) z
  let μ : Measure (lemniscate p) := (μH[1] : Measure ℂ).comap Subtype.val
  have hs : MeasurableSet (lemniscate p) := (isCompact_lemniscate p hn).measurableSet
  have hmass : μ univ = length p := by
    rw [show μ univ = (μH[1] : Measure ℂ) (Subtype.val '' (univ : Set (lemniscate p))) from
      comap_subtype_coe_apply hs _ univ]
    simp only [image_univ, Subtype.range_coe, length]
  let : IsFiniteMeasure μ := ⟨by rw [hmass]; exact length_lt_top p hn⟩
  have henergy : 0 < ∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ := by
    rw [show (∫⁻ z, ENNReal.ofReal (‖deriv (J z) 0‖ ^ 2) ∂μ) =
      ∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) from
      by simpa only [J, μ] using!
        lintegral_subtype_comap (μ := (μH[1] : Measure ℂ)) hs
          (fun z : ℂ => ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2))]
    exact hpos
  have H := analytic_jacobian_average_strict μ J R r hr hrR
    (fun z => hparam z z.property)
    (fun t _ => (measurable_deriv (Ψ t)).comp measurable_subtype_coe)
    (fun z => hinit z z.property) (fun z t ht => hne t ht z z.property) henergy
  rw [hmass] at H
  by_contra hno
  push Not at hno
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ sphere (0 : ℂ) r := by
    simpa only [abs_of_pos hr] using circleMap_mem_sphere' (0 : ℂ) r θ
  have htime (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall (hcircle θ))
  have hupper (θ : ℝ) : (∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤ length p := by
    let t := circleMap 0 r θ
    have hlength := lemniscate_image_length p hn (Ψ t) (deriv (Ψ t))
      ((hinj t (htime θ)).mono hcurve)
      (fun z hz => (hspatial t (htime θ) z (hcurve hz)).hasStrictDerivAt)
      (hne t (htime θ))
    have hi : (∫⁻ z, ENNReal.ofReal ‖J z t‖ ∂μ) = μH[1] (Ψ t '' lemniscate p) := by
      rw [hlength]
      simpa only [J, μ, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal] using!
        lintegral_subtype_comap hs (fun z : ℂ => ENNReal.ofReal ‖deriv (Ψ t) z‖)
    rw [hi]
    exact (measure_mono (hmap t (htime θ)).image_subset).trans (hno t (hcircle θ))
  have hle : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ z, ENNReal.ofReal ‖J z (circleMap 0 r θ)‖ ∂μ) ≤
        length p := by
    calc
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ _θ in Ioc 0 (2 * Real.pi), length p) :=
        by gcongr; exact hupper _
      _ = length p := by
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Ioc, sub_zero]
        rw [mul_left_comm, ENNReal.inv_mul_cancel
          (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  exact (not_lt_of_ge hle) H

end EHP

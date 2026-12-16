module

public import EHP.CircleLocalLength
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

/-- Compact support and a uniform intersection bound turn almost-everywhere
convergence of Crofton counts into convergence of geometric length. -/
theorem tendsto_length_of_crofton_counts
    (S : ℕ → Set ℂ) (s : Set ℂ) (B : ℝ) (C₀ : ℝ≥0∞) (hC : C₀ ≠ ⊤)
    (hbound : ∀ k, S k ⊆ closedBall 0 B) (hbound₀ : s ⊆ closedBall 0 B)
    (hcount : ∀ k θ h, curveIntersectionCount (S k) θ h ≤ C₀)
    (hinner : ∀ k θ, AEMeasurable (curveIntersectionCount (S k) θ) volume)
    (houter : ∀ k, Measurable (fun θ => ∫⁻ h : ℝ, curveIntersectionCount (S k) θ h))
    (hlim : ∀ θ, ∀ᵐ h : ℝ, Tendsto (fun k => curveIntersectionCount (S k) θ h)
      atTop (𝓝 (curveIntersectionCount s θ h)))
    (hcrofton : ∀ k, (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (S k) θ h) = 2 * μH[1] (S k))
    (hcrofton₀ : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount s θ h) = 2 * μH[1] s) :
    Tendsto (fun k => μH[1] (S k)) atTop (𝓝 (μH[1] s)) := by
  let T := Icc (-B) B
  let J (A : Set ℂ) (θ : ℝ) := ∫⁻ h : ℝ, curveIntersectionCount A θ h
  have hsupport (A : Set ℂ) (hb : A ⊆ closedBall 0 B) (θ : ℝ) :
      Function.support (curveIntersectionCount A θ) ⊆ T := by
    simpa only [normalProjection, mul_zero, Complex.zero_im, zero_sub, zero_add] using
      projection_count_support_closedBall A 0 B θ hb
  have hJeq (A : Set ℂ) (hb : A ⊆ closedBall 0 B) (θ : ℝ) :
      J A θ = ∫⁻ h in T, curveIntersectionCount A θ h :=
    (setLIntegral_eq_of_support_subset (hsupport A hb θ)).symm
  have hJlim (θ : ℝ) : Tendsto (fun k => J (S k) θ) atTop (𝓝 (J s θ)) := by
    simp_rw [hJeq _ (hbound _) θ, hJeq _ hbound₀ θ]
    apply tendsto_lintegral_of_dominated_convergence' (fun _ => C₀)
      (fun k => (hinner k θ).restrict)
      (fun k => Eventually.of_forall (hcount k θ))
    · simp only [lintegral_const, Measure.restrict_apply_univ, T, Real.volume_Icc]
      exact ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top
    · exact ae_mono (Measure.restrict_le_self (μ := volume) (s := T)) (hlim θ)
  have hJbound (k : ℕ) (θ : ℝ) : J (S k) θ ≤ C₀ * ENNReal.ofReal (2 * B) := by
    rw [hJeq _ (hbound k) θ]
    calc
      _ ≤ ∫⁻ _h in T, C₀ := lintegral_mono (hcount k θ)
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
  have H := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : ℝ) Real.pi))
    (fun _ => C₀ * ENNReal.ofReal (2 * B)) houter
    (fun k => Eventually.of_forall (hJbound k))
    (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
    (Eventually.of_forall hJlim)
  have H' := (ENNReal.continuous_const_mul (a := (2 : ℝ≥0∞)⁻¹)
    (by norm_num)).tendsto _ |>.comp H
  simp only [Function.comp_def, J, hcrofton, hcrofton₀, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), one_mul] at H'
  exact H'

end EHP

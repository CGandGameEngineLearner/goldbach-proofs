module

public import EHP.ShortArcGluing
public import EHP.QuarticFamilyErrors
public import EHP.QuarticCurvedTailBound
public import EHP.Deformation.CriticalPropagation
public import EHP.Deformation.MovedRealCircle
public import EHP.QuarticCertifiedLine
public import EHP.ShortArcNormalization

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Set Metric
open scoped Topology ENNReal

namespace EHP

/-- The three certified errors give a uniform full-curve comparison
for a quartic family starting with critical values in the real unit interval. -/
theorem quartic_short_arc_family_comparison (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ))
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72) :
    lineDeficit (F 0)-(281/200:ℝ) ≤
      (μH[1] ((fun z : ℂ => z^4) ⁻¹'
        (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal -
      (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹'
        (mobius ((τ:ℂ)*I) '' (Complex.ofReal '' (univ : Set ℝ))))).toReal := by
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hunit (ζ : ℂ) (hζ : IsCriticalPoint (F 0) ζ) : ‖(F 0).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hcv ζ hζ
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using hr
  have hmoved (ζ : ℂ) (hζ : IsCriticalPoint (F ((τ:ℂ)*I)) ζ) :
      ∃ r : ℝ, |r| ≤ 1 ∧ (F ((τ:ℂ)*I)).eval ζ = mobius ((τ:ℂ)*I) (r:ℂ) := by
    obtain ⟨η, hη, he⟩ := critical_value_of_mobius_flow 4 (by norm_num) F
      (ball (0:ℂ) 1) isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected h0
      (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩) (hF 0 h0).2.2 hder
      (by
        intro β hb η hη
        apply mobius_denominator_ne_zero (by simpa only [mem_ball, dist_zero_right] using hb)
        exact hunit η ((mem_roots (derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; norm_num))).mp hη))
      ((τ:ℂ)*I) hβ ζ hζ
    obtain ⟨r, hr, her⟩ := hcv η hη
    exact ⟨r, hr, by simpa only [her] using he⟩
  have hunitβ (ζ : ℂ) (hζ : IsCriticalPoint (F ((τ:ℂ)*I)) ζ) :
      ‖(F ((τ:ℂ)*I)).eval ζ‖ ≤ 1 := by
    obtain ⟨r, hr, he⟩ := hmoved ζ hζ
    rw [he]
    exact (norm_mobius_imaginary_real_le τ r).trans hr
  have hs : 1 < curvedRayStart τ (5/2) :=
    lt_of_lt_of_le (by norm_num : (1:ℝ)<625/256) (quartic_curved_start_bounds τ hτ hsmall).1
  have hb := quartic_bounded_interval_comparison F hF hder hunit τ hτ.le hsmall
  have ht := quartic_straight_tail_comparison F hF hder hunit τ hτ.le hsmall
  have hc := quartic_curved_tail_bound (F ((τ:ℂ)*I)) (hF _ hβ).1
    (hF _ hβ).2.1 (hF _ hβ).2.2 τ hτ hsmall hmoved
  have hh := short_arc_comparison_from_errors (F 0) (F ((τ:ℂ)*I))
    (hF 0 h0).1 (hF _ hβ).1 (by rw [(hF 0 h0).2.1]; norm_num)
    ((hF _ hβ).2.1.trans (hF 0 h0).2.1.symm) hunit hunitβ τ (5/2)
    (3/5) (9/40) (29/50) hτ (by norm_num) hs
    (by simpa only [(hF 0 h0).2.1, neg_div] using hb) ht hc
  norm_num only [show (3/5:ℝ)+9/40+29/50 = 281/200 by norm_num,
    (hF 0 h0).2.1] at hh
  exact hh

theorem quartic_real_line_deficit_of_diameter_two (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hdiam : diam (criticalValues p) = 2)
    (hreal : ∀ ζ, IsCriticalPoint p ζ → ∃ r : ℝ, |r| ≤ 1 ∧ p.eval ζ = (r:ℂ)) :
    (29/20:ℝ) < lineDeficit p := by
  have hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y := by
    by_contra! hh
    have hz : diam (criticalValues p) = 0 := diam_subsingleton (by
      intro x hx y hy
      exact hh x hx y hy)
    linarith
  have hline : criticalValues p ⊆ range (fun t : ℝ => (0:ℂ)+1*(t:ℂ)) := by
    rintro w ⟨ζ, hζ, rfl⟩
    obtain ⟨r, hr, he⟩ := hreal ζ hζ
    exact ⟨r, by simpa using he.symm⟩
  have hb := quartic_line_comparison p hp hd hpair 0 1 (by simp) hline
  have he : affineLineDeficit p 0 1 = lineDeficit p := by
    simp only [affineLineDeficit, lineDeficit, affineLineTruncation,
      inverseLineTruncation, one_mul, zero_add]
  simpa only [hdiam, show (2:ℝ)/2=1 by norm_num, Real.sqrt_one, mul_one, he] using hb

/-- A positive margin for the complete target circle, including its
point omitted by the Möbius parametrization. -/
theorem quartic_short_arc_family_circle_margin (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ))
    (hdiam : diam (criticalValues (F 0)) = 2)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72) :
    (9/200:ℝ) <
      (μH[1] ((fun z : ℂ => z^4) ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)))).toReal -
      (μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)))).toReal := by
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hb := quartic_short_arc_family_comparison F hF hder hcv τ hτ hsmall
  have hl := quartic_real_line_deficit_of_diameter_two (F 0) (hF 0 h0).1
    (hF 0 h0).2.1 hdiam hcv
  have hm := inverse_moved_real_length_eq_circle (X^4 : ℂ[X]) (by simp) τ hτ
  simp only [eval_pow, eval_X] at hm
  rw [hm, inverse_moved_real_length_eq_circle (F ((τ:ℂ)*I))
    (by rw [(hF _ hβ).2.1]; norm_num) τ hτ] at hb
  linarith

theorem quartic_short_arc_family_strict (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ))
    (hdiam : diam (criticalValues (F 0)) = 2)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ≤ 1/72)
    (σ : ℂ) (hpow : σ^4 = ((2*τ:ℝ):ℂ)*I) :
    length (shortArcNormalizedPolynomial (F ((τ:ℂ)*I)) σ) < length (model 4) := by
  have hβ : (τ:ℂ)*I ∈ ball (0:ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ]
    linarith
  have hσ : σ ≠ 0 := by
    intro he
    rw [he, zero_pow (by norm_num : 4≠0)] at hpow
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero) hpow.symm
  have hm := quartic_short_arc_family_circle_margin F hF hder hcv hdiam τ hτ hsmall
  have hh := shortArcNormalizedPolynomial_strict_of_circle (F ((τ:ℂ)*I)) (hF _ hβ).1
    (by rw [(hF _ hβ).2.1]; norm_num) τ hτ σ hσ
    (by rw [(hF _ hβ).2.1]; exact hpow) (by rw [(hF _ hβ).2.1]; linarith)
  simpa only [(hF _ hβ).2.1] using hh

end EHP

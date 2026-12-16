module

public import EHP.Deformation.MobiusRayLength
public import EHP.InverseSpeedSquare

@[expose] public section

noncomputable section

open Polynomial Complex Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace EHP

theorem inverseSpeed_neg_polynomial (p : ℂ[X]) (w : ℂ) :
    inverseSpeed (-p) w = inverseSpeed p (-w) := by
  simp only [inverseSpeed_eq_indicator_sum, eval_neg, derivative_neg,
    nnNorm_neg, neg_eq_iff_eq_neg]

theorem mobius_neg_target (β w : ℂ) : mobius (-β) w = -mobius β (-w) := by
  simp only [mobius, neg_mul, mul_neg, sub_neg_eq_add, neg_div, neg_neg]

theorem mobius_imaginary_real_reflection (τ r : ℝ) :
    mobius ((τ : ℂ)*I) (-r : ℂ) = -conj (mobius ((τ : ℂ)*I) (r : ℂ)) := by
  simp only [mobius, map_div₀, map_sub, map_mul, map_one,
    conj_ofReal, conj_I, mul_neg, neg_mul, neg_div]

/-- The negative target ray is reduced to the already proved positive
ray formula by negating the polynomial, without assuming real coefficients. -/
theorem inverse_mobius_negative_ray_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) :
    μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
      ∫⁻ r in Ioi R, ENNReal.ofReal (1/‖1-(τ : ℂ)*I*(r : ℂ)‖^2)*
        inverseSpeed p (mobius ((τ : ℂ)*I) (-r : ℂ)) := by
  have hd : 0 < (-p).natDegree := by simpa only [natDegree_neg] using hn
  have hh := inverse_mobius_real_Ioi_length (-p) hd (-τ) R
  have hm (r : ℝ) : mobius (((-τ : ℝ) : ℂ)*I) (r : ℂ) =
      -mobius ((τ : ℂ)*I) (-r : ℂ) := by
    rw [Complex.ofReal_neg, neg_mul]
    exact mobius_neg_target _ _
  have hset : (-p).eval ⁻¹' (mobius (((-τ : ℝ) : ℂ)*I) '' (Complex.ofReal '' Ioi R)) =
      p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R) := by
    ext z
    simp only [mem_preimage, mem_image, eval_neg]
    constructor
    · rintro ⟨w, ⟨r, hr, rfl⟩, he⟩
      rw [hm] at he
      exact ⟨r, hr, neg_injective he⟩
    · rintro ⟨r, hr, he⟩
      exact ⟨r, ⟨r, hr, rfl⟩, by rw [hm, he]⟩
  rw [hset] at hh
  refine hh.trans (setLIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_))
  rw [inverseSpeed_neg_polynomial, hm, neg_neg,
    norm_imaginary_mobius_denominator_sq, norm_imaginary_mobius_denominator_sq, neg_sq]

theorem inverse_mobius_negative_ray_radial_length (p : ℂ[X]) (hn : 0 < p.natDegree)
    (τ R : ℝ) (hτ : 0 < τ) (hR : 0 < R) :
    μH[1] (p.eval ⁻¹' ((fun r : ℝ => mobius ((τ : ℂ)*I) (-r : ℂ)) '' Ioi R)) =
    ∫⁻ ρ in Ioo (curvedRayStart τ R) (1/τ),
      ENNReal.ofReal (1/Real.sqrt (1-(τ*ρ)^2))*inverseSpeed p (-conj (curvedTargetArm τ ρ)) := by
  rw [inverse_mobius_negative_ray_length p hn τ R]
  simp_rw [mobius_imaginary_real_reflection]
  exact lintegral_mobius_ray_radial τ R hτ hR (fun w => inverseSpeed p (-conj w))

end EHP

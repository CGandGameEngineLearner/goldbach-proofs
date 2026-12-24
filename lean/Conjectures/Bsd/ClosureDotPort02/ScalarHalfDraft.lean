import Conjectures.Goldbach.AlpogeRouteRatiosPoleSubtractedZetaEnvelope

-- Independent half-point nonvanishing proof on the accepted pole-subtracted zeta.
-- Accepted source blob 24f2e89b3c0980c65b97f9b6556bdd523d564e5e.
noncomputable section
namespace BsdScalarHalfDraft

private theorem izeta_half_re_nonpos :
    (PoleSubtracted.Izeta (1/2 : ℂ)).re ≤ 0 := by
  let f : ℝ → ℂ := fun t => PoleSubtracted.saw t * (t : ℂ) ^ (-((1/2 : ℂ)+1))
  have hi : MeasureTheory.IntegrableOn f (Set.Ioi (1 : ℝ)) :=
    PoleSubtracted.integrableOn_saw_integrand (s := (1/2 : ℂ)) (by norm_num)
  change (∫ t in Set.Ioi (1 : ℝ), f t).re ≤ 0
  have hre : (∫ t in Set.Ioi (1 : ℝ), (f t).re) =
      (∫ t in Set.Ioi (1 : ℝ), f t).re := integral_re hi
  rw [← hre]
  refine MeasureTheory.setIntegral_nonpos_ae measurableSet_Ioi ?_
  refine Filter.Eventually.of_forall fun t ht => ?_
  have ht0 : 0 ≤ t := by have ht' : (1 : ℝ) < t := ht; linarith
  have hSaw : (PoleSubtracted.saw t).re ≤ 0 := by
    simp only [PoleSubtracted.saw, Complex.sub_re, Complex.ofReal_re]
    linarith [Nat.floor_le ht0]
  have hpow : (t : ℂ) ^ (-((1/2 : ℂ)+1)) = ((t ^ (-3/2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow ht0]
    congr 1
    norm_num
  change (PoleSubtracted.saw t * (t : ℂ) ^ (-((1/2 : ℂ)+1))).re ≤ 0
  rw [hpow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hSaw (Real.rpow_nonneg ht0 _)

theorem zetaF_half_re_pos : 0 < (PoleSubtracted.zetaF (1/2 : ℂ)).re := by
  have hz := PoleSubtracted.zetaF_eq (s := (1/2 : ℂ)) (by norm_num)
  have hval : PoleSubtracted.zetaF (1/2 : ℂ) =
      ((1/2 : ℝ) : ℂ) + ((-1/4 : ℝ) : ℂ) * PoleSubtracted.Izeta (1/2 : ℂ) := by
    rw [hz]
    push_cast
    ring
  rw [hval]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [izeta_half_re_nonpos]

theorem zetaF_half_ne : PoleSubtracted.zetaF (1/2 : ℂ) ≠ 0 := by
  intro h
  have hz := congrArg Complex.re h
  have hp := zetaF_half_re_pos
  simp at hz
  linarith

theorem zeta_half_ne : riemannZeta (1/2 : ℂ) ≠ 0 := by
  intro h
  apply zetaF_half_ne
  rw [PoleSubtracted.zetaF_of_ne (by norm_num : (1/2 : ℂ) ≠ 1), h, mul_zero]

theorem D_zero_ne : ((0 : ℂ)-1/2) * PoleSubtracted.zetaF ((0 : ℂ)+1/2) ≠ 0 := by
  simpa using mul_ne_zero (by norm_num : (-1/2 : ℂ) ≠ 0) zetaF_half_ne

end BsdScalarHalfDraft

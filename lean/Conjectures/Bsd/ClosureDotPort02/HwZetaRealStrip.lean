import Conjectures.Goldbach.AlpogeRouteRatiosPoleSubtractedZetaEnvelope

/- The integral representation and floor error are the accepted PoleSubtracted
modules, in the official blob 24f2e89b3c0980c65b97f9b6556bdd523d564e5e.
Only the real segment of the critical strip is used. -/

open Complex MeasureTheory Set

namespace Conjectures.Bsd.SeedTests.Window

theorem riemannZeta_real_strip_ne_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  have hs : 0 < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs0
  have hI := PoleSubtracted.integrableOn_saw_integrand hs
  have hIRe : (PoleSubtracted.Izeta (s : ℂ)).re ≤ 0 := by
    unfold PoleSubtracted.Izeta
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]
    refine integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))
    change (PoleSubtracted.saw t * (t : ℂ) ^ (-((s : ℂ) + 1))).re ≤ 0
    have ht0 : 0 < t := lt_trans one_pos ht
    have hpow := Complex.ofReal_cpow ht0.le (-(s + 1))
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one] at hpow
    rw [← hpow, PoleSubtracted.saw,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.floor_le ht0.le))
      (Real.rpow_nonneg ht0.le _)
  have hs_ne : (s : ℂ) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at h'
    linarith
  intro hz
  have he := PoleSubtracted.zetaF_eq hs
  rw [PoleSubtracted.zetaF_of_ne hs_ne, hz, mul_zero] at he
  have hfac : (s : ℂ) * ((s : ℂ) - 1) = ((s * (s - 1) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hfac] at he
  have he' := congrArg Complex.re he
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at he'
  have hn : 0 ≤ s * (s - 1) * (PoleSubtracted.Izeta (s : ℂ)).re :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hs0.le (sub_nonpos.mpr hs1.le)) hIRe
  nlinarith only [he', hn, hs0]

theorem riemannZeta_half_ne_zero : riemannZeta (1/2 : ℂ) ≠ 0 := by
  have h := riemannZeta_real_strip_ne_zero (s := (1/2 : ℝ)) (by norm_num) (by norm_num)
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h

end Conjectures.Bsd.SeedTests.Window

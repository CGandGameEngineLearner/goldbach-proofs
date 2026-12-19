module

public import EHP.LargeDegreeCircleMass
public import EHP.UniversalModelGap

@[expose] public section

noncomputable section

open Polynomial Metric

namespace EHP

theorem large_degree_exponential_cutoff (n : ℕ) (hn : 256≤n) :
    (739/800:ℝ)^n < 1/(128*(n:ℝ)^2) := by
  have hdec (m : ℕ) (hm : 256≤m) :
      128*(m:ℝ)^2*(739/800:ℝ)^m < 1 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hmR : (256:ℝ)≤m := by exact_mod_cast hm
      have hstep : ((m:ℝ)+1)^2*(739/800) ≤ (m:ℝ)^2 := by
        nlinarith [sq_nonneg ((m:ℝ)-256)]
      calc
        128*((m+1:ℕ):ℝ)^2*(739/800:ℝ)^(m+1) =
            128*(((m:ℝ)+1)^2*(739/800))*(739/800:ℝ)^m := by rw [Nat.cast_succ,pow_succ]; ring
        _ ≤ 128*(m:ℝ)^2*(739/800:ℝ)^m := by gcongr
        _ < _ := ih
  apply (lt_div_iff₀ (by positivity : 0<128*(n:ℝ)^2)).mpr
  linarith only [hdec n hn]

/-- In large degree, any polynomial with critical values on the unit circle
that matches or exceeds the model length already lies in the short-arc range. -/
theorem large_degree_competitor_diameter (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hL : length (model n) ≤ length p) :
    diam (criticalValues p)/2 < (739/800:ℝ)^n := by
  have hd₀ : 0<p.natDegree := by omega
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnonneg : 0 ≤ (4/5:ℝ)*(diam (criticalValues p)/2)^(n:ℝ)⁻¹ :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hmass := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (large_degree_length_add_diameter n hn p hp hd hc hcv)
  rw [ENNReal.toReal_add (length_lt_top p hd₀).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hnonneg,ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg n (by omega))] at hmass
  have hcomp := ENNReal.toReal_mono (length_lt_top p hd₀).ne hL
  have hgap := mobiusUniversalBound_lt_model_add_gap n (by omega)
  have hr : (diam (criticalValues p)/2)^(n:ℝ)⁻¹ < (739/800:ℝ) := by
    linarith only [hmass,hcomp,hgap,mobius_gap_lt_rational]
  have h := pow_lt_pow_left₀ hr (Real.rpow_nonneg (by positivity) _) (by omega : n≠0)
  rw [← Real.rpow_natCast ((diam (criticalValues p)/2)^(n:ℝ)⁻¹) n,
    ← Real.rpow_mul (by positivity : 0≤diam (criticalValues p)/2),
    inv_mul_cancel₀ hn₀.ne',Real.rpow_one] at h
  exact h

theorem large_degree_strict_of_diameter (n : ℕ) (hn : 256≤n)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖=1)
    (hdiam : 1/(128*(n:ℝ)^2) ≤ diam (criticalValues p)/2) :
    length p < length (model n) := by
  by_contra! hL
  exact (not_lt_of_ge hdiam)
    ((large_degree_competitor_diameter n hn p hp hd hc hcv hL).trans (large_degree_exponential_cutoff n hn))

end EHP

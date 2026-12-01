import RationalError

open Real Complex TernaryGoldbach.Explicit
noncomputable section
namespace GoldbachEnergy

def logNormBox (a b U V θ : ℝ) :=
  Real.sqrt ((max |a-Real.log V| |b-Real.log U|)^2+θ^2)

theorem logNorm_in_box {N U V a b θ : ℝ} {z : ℂ}
    (hN : 0<N) (ha : a ≤ Real.log N) (hb : Real.log N ≤ b)
    (hU : 0<U) (hu : U ≤ ‖z‖) (hv : ‖z‖ ≤ V) (ht : |z.arg| ≤ θ) :
    ‖Complex.log (N:ℂ)-Complex.log z‖ ≤ logNormBox a b U V θ := by
  let m := max |a-Real.log V| |b-Real.log U|
  have h1 := Real.log_le_log hU hu
  have h2 := Real.log_le_log (hU.trans_le hu) hv
  have hlo : -m ≤ Real.log N-Real.log ‖z‖ := by
    have h := le_max_left |a-Real.log V| |b-Real.log U|
    dsimp [m]; linarith only [ha,h2,h,neg_abs_le (a-Real.log V)]
  have hhi : Real.log N-Real.log ‖z‖ ≤ m := by
    have h := le_max_right |a-Real.log V| |b-Real.log U|
    dsimp [m]; linarith only [hb,h1,h,le_abs_self (b-Real.log U)]
  have hsq := sq_le_sq' hlo hhi
  have htsq := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  unfold logNormBox
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    ← Complex.ofReal_log hN.le,Complex.ofReal_re,Complex.ofReal_im,Complex.log_re,Complex.log_im]
  dsimp [m] at hsq
  nlinarith only [hsq,htsq]

def verticalBox (D V R gap : ℝ) :=
  leftCoeff D * Real.sqrt (2*π)*(1+Real.sqrt V/R)/(π*gap)

theorem vertical_in_box {D D' N δ V R gap : ℝ} (hN : 0<N) (hR : 0<R)
    (hr : R ≤ Real.sqrt N) (hv : ‖twistRate δ‖ ≤ V)
    (hg : 0<gap) (hgap : gap ≤ gapAngle (twistRate δ))
    (hD : D ≤ D') (hD0 : 0 ≤ leftCoeff D') :
    contourBudget D N δ/(2*π) ≤ verticalBox D' V R gap := by
  let z := twistRate δ
  have hR' := Real.sqrt_pos.mpr hN
  have hgap' := hg.trans_le hgap
  have hd : leftCoeff D ≤ leftCoeff D' := by
    unfold leftCoeff
    have h : 0 ≤ 2/Real.log 2+4.8 := by positivity
    apply mul_le_mul_of_nonneg_left _ h
    linarith
  have hz : Real.sqrt ‖z‖/Real.sqrt N ≤ Real.sqrt V/R := by
    exact div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hv) hR hr
  have hmul := mul_le_mul hd (le_refl (Real.sqrt (2*π))) (Real.sqrt_nonneg _) hD0
  have hm := mul_le_mul hmul (add_le_add_right hz 1) (by positivity)
    (mul_nonneg hD0 (Real.sqrt_nonneg _))
  have hgg := mul_le_mul_of_nonneg_left hgap Real.pi_pos.le
  have he : contourBudget D N δ/(2*π) = leftCoeff D*Real.sqrt (2*π)*(1+Real.sqrt ‖z‖/Real.sqrt N)/(π*gapAngle z) := by
    unfold contourBudget
    rw [Real.rpow_neg hN.le,← Real.sqrt_eq_rpow]
    dsimp [z]; field_simp [Real.pi_ne_zero,hR'.ne',hgap'.ne'] <;> ring
  rw [he]
  exact div_le_div₀ (by positivity) hm (mul_pos Real.pi_pos hg) hgg

#print axioms logNorm_in_box
#print axioms vertical_in_box
end GoldbachEnergy

import Conjectures.Goldbach.F8Direct.EMD2Finite
import Conjectures.Goldbach.F8Direct.EMD2TailBounds

namespace F8Direct.EM10
noncomputable section

def horizontalCorrection (a σ : ℝ) : ℂ := correctionPolynomial ((σ : ℂ)+1000*Complex.I) a
def horizontalCorrectionD1 (a σ : ℝ) : ℂ := correctionPolynomialD1 ((σ : ℂ)+1000*Complex.I) a
def horizontalCorrectionD2 (a σ : ℝ) : ℂ := correctionPolynomialD2 ((σ : ℂ)+1000*Complex.I) a

theorem horizontalCorrection_hasDerivAt (a σ : ℝ) :
    HasDerivAt (horizontalCorrection a) (horizontalCorrectionD1 a σ) σ := by
  have hc : HasDerivAt (fun z : ℂ => correctionPolynomial (z+1000*Complex.I) a)
      (horizontalCorrectionD1 a σ) (σ : ℂ) :=
    (correctionPolynomial_hasDerivAt a (line_ne_one σ)).comp_add_const _ _
  exact hc.comp_ofReal

theorem horizontalCorrectionD1_hasDerivAt (a σ : ℝ) :
    HasDerivAt (horizontalCorrectionD1 a) (horizontalCorrectionD2 a σ) σ := by
  have hc : HasDerivAt (fun z : ℂ => correctionPolynomialD1 (z+1000*Complex.I) a)
      (horizontalCorrectionD2 a σ) (σ : ℂ) :=
    (correctionPolynomialD1_hasDerivAt a (line_ne_one σ)).comp_add_const _ _
  exact hc.comp_ofReal

def horizontalTail (r σ : ℝ) : ℂ :=
  horizontalPower (1200+r) σ * horizontalCorrection (r/3) σ

def horizontalTailD1 (r σ : ℝ) : ℂ :=
  horizontalPower (1200+r) σ * (horizontalCorrectionD1 (r/3) σ -
    (Real.log (1200+r) : ℂ) * horizontalCorrection (r/3) σ)

def horizontalTailD2 (r σ : ℝ) : ℂ :=
  horizontalPower (1200+r) σ * (horizontalCorrectionD2 (r/3) σ -
    2*(Real.log (1200+r) : ℂ)*horizontalCorrectionD1 (r/3) σ +
    (Real.log (1200+r) : ℂ)^2*horizontalCorrection (r/3) σ)

theorem horizontalTail_hasDerivAt {r : ℝ} (hr : 0 < 1200+r) (σ : ℝ) :
    HasDerivAt (horizontalTail r) (horizontalTailD1 r σ) σ := by
  convert (horizontalPower_hasDerivAt hr σ).mul (horizontalCorrection_hasDerivAt (r/3) σ) using 1
  · rfl
  · dsimp only [horizontalTailD1]
    ring

theorem horizontalTailD1_hasDerivAt {r : ℝ} (hr : 0 < 1200+r) (σ : ℝ) :
    HasDerivAt (horizontalTailD1 r) (horizontalTailD2 r σ) σ := by
  have h := (horizontalPower_hasDerivAt hr σ).mul
    ((horizontalCorrectionD1_hasDerivAt (r/3) σ).sub
      ((horizontalCorrection_hasDerivAt (r/3) σ).const_mul (Real.log (1200+r) : ℂ)))
  convert h using 1
  · rfl
  · dsimp only [horizontalTailD2, Pi.sub_apply]
    ring

theorem horizontalTailD2_norm_le {σ r : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) (hr0 : 1 ≤ r) (hr1 : r ≤ 2) :
    ‖horizontalTailD2 r σ‖ ≤ (81/34 : ℝ) := by
  have hp : ‖horizontalPower (1200+r) σ‖ ≤ (1/34 : ℝ) :=
    (horizontalPower_norm_le (by linarith) hσ0).trans (inv_sqrt_tail_le hr0)
  obtain ⟨hlog0,hlog8⟩ := log_le_eight (show 1 ≤ 1200+r by linarith) (by linarith)
  have hnlog : ‖(Real.log (1200+r) : ℂ)‖ ≤ (8 : ℝ) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0] using hlog8
  obtain ⟨hq0,hq1,hq2⟩ := correctionPolynomial_three_norm_bounds hσ0 hσ1
    (a := r/3) (by linarith) (by linarith)
  change ‖horizontalCorrection (r/3) σ‖ ≤ _ at hq0
  change ‖horizontalCorrectionD1 (r/3) σ‖ ≤ _ at hq1
  change ‖horizontalCorrectionD2 (r/3) σ‖ ≤ _ at hq2
  have hb1 : ‖2*(Real.log (1200+r) : ℂ)*horizontalCorrectionD1 (r/3) σ‖ ≤
      (16 : ℝ)*(3/1000) := by
    simp only [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul (by linarith) hq1 (norm_nonneg _) (by norm_num)
  have hb2 : ‖(Real.log (1200+r) : ℂ)^2*horizontalCorrection (r/3) σ‖ ≤
      (64 : ℝ)*(5/4) := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (by nlinarith [norm_nonneg (Real.log (1200+r) : ℂ)]) hq0
      (norm_nonneg _) (by norm_num)
  have hinside : ‖horizontalCorrectionD2 (r/3) σ -
      2*(Real.log (1200+r) : ℂ)*horizontalCorrectionD1 (r/3) σ +
      (Real.log (1200+r) : ℂ)^2*horizontalCorrection (r/3) σ‖ ≤ (81 : ℝ) := by
    have hsum := norm_add_le (horizontalCorrectionD2 (r/3) σ -
      2*(Real.log (1200+r) : ℂ)*horizontalCorrectionD1 (r/3) σ)
      ((Real.log (1200+r) : ℂ)^2*horizontalCorrection (r/3) σ)
    have hsub := norm_sub_le (horizontalCorrectionD2 (r/3) σ)
      (2*(Real.log (1200+r) : ℂ)*horizontalCorrectionD1 (r/3) σ)
    linarith
  unfold horizontalTailD2
  rw [norm_mul]
  calc _ ≤ (1/34 : ℝ)*81 := mul_le_mul hp hinside (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem integerCharacterApprox_on_line (σ : ℝ) :
    integerCharacterApprox ((σ : ℂ)+1000*Complex.I) =
      finiteCharacter σ + horizontalTail 1 σ - horizontalTail 2 σ := by
  unfold integerCharacterApprox integerBranchApprox finiteCharacter horizontalTail
    horizontalCorrection horizontalPower
  push_cast
  rw [Finset.sum_sub_distrib]
  ring

theorem integerCharacterApprox_d2_norm_lt {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖deriv (deriv (fun u : ℝ => integerCharacterApprox ((u : ℂ)+1000*Complex.I))) σ‖ < 2908 := by
  have he : (fun u : ℝ => integerCharacterApprox ((u : ℂ)+1000*Complex.I)) =
      fun u => finiteCharacter u + horizontalTail 1 u - horizontalTail 2 u :=
    funext integerCharacterApprox_on_line
  rw [he]
  have hD1 (u : ℝ) : HasDerivAt
      (fun u => finiteCharacter u + horizontalTail 1 u - horizontalTail 2 u)
      (finiteCharacterD1 u + horizontalTailD1 1 u - horizontalTailD1 2 u) u :=
    ((finiteCharacter_hasDerivAt u).add (horizontalTail_hasDerivAt (by norm_num) u)).sub
      (horizontalTail_hasDerivAt (by norm_num) u)
  have hD2 := ((finiteCharacterD1_hasDerivAt σ).add
    (horizontalTailD1_hasDerivAt (by norm_num : (0 : ℝ) < 1200+1) σ)).sub
      (horizontalTailD1_hasDerivAt (by norm_num : (0 : ℝ) < 1200+2) σ)
  have hD2' : deriv (fun u => finiteCharacterD1 u + horizontalTailD1 1 u - horizontalTailD1 2 u) σ =
      finiteCharacterD2 σ + horizontalTailD2 1 σ - horizontalTailD2 2 σ := hD2.deriv
  rw [show deriv (fun u => finiteCharacter u + horizontalTail 1 u - horizontalTail 2 u) =
    (fun u => finiteCharacterD1 u + horizontalTailD1 1 u - horizontalTailD1 2 u) from
      funext (fun u => (hD1 u).deriv), hD2']
  have hf := finite_sum_d2_le hσ0
  rw [show deriv finiteCharacter = finiteCharacterD1 from
    funext (fun u => (finiteCharacter_hasDerivAt u).deriv),
    (finiteCharacterD1_hasDerivAt σ).deriv] at hf
  have ht1 := horizontalTailD2_norm_le hσ0 hσ1 (r := 1) (by norm_num) (by norm_num)
  have ht2 := horizontalTailD2_norm_le hσ0 hσ1 (r := 2) (by norm_num) (by norm_num)
  have ha := norm_sub_le (finiteCharacterD2 σ + horizontalTailD2 1 σ) (horizontalTailD2 2 σ)
  have hb := norm_add_le (finiteCharacterD2 σ) (horizontalTailD2 1 σ)
  linarith

end
end F8Direct.EM10

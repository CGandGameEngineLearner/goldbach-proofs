import Conjectures.Goldbach.F8Direct.EMD2Actual

namespace F8Direct.EM10
noncomputable section

def frozenTail (r σ : ℝ) : ℂ :=
  horizontalPower (1200+r) σ * horizontalCorrection (r/3) (1/2)

def frozenTailD1 (r σ : ℝ) : ℂ :=
  -(Real.log (1200+r):ℂ) * frozenTail r σ

theorem correction_freeze_error {a σ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖horizontalCorrection a σ-horizontalCorrection a (1/2)‖ ≤ (9/4000:ℝ) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (1/2:ℝ)) (b := (5/4:ℝ)) (f := horizontalCorrection a)
    (f' := horizontalCorrectionD1 a) (C := (3/1000:ℝ))
    (fun x hx => (horizontalCorrection_hasDerivAt a x).hasDerivWithinAt)
    (fun x hx => (correctionPolynomial_three_norm_bounds hx.1 hx.2.le ha0 ha1).2.1)
    σ ⟨hσ0,hσ1⟩
  exact h.trans (by linarith)

theorem frozen_tail_error {r σ : ℝ}
    (hr0 : 1 ≤ r) (hr1 : r ≤ 2) (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖horizontalTail r σ-frozenTail r σ‖ ≤ (9/136000:ℝ) := by
  have hp : ‖horizontalPower (1200+r) σ‖ ≤ (1/34:ℝ) :=
    (horizontalPower_norm_le (by linarith) hσ0).trans (inv_sqrt_tail_le hr0)
  have hq := correction_freeze_error (a := r/3) (by linarith) (by linarith) hσ0 hσ1
  rw [horizontalTail,frozenTail,← mul_sub,norm_mul]
  calc _ ≤ (1/34:ℝ)*(9/4000) := mul_le_mul hp hq (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem frozen_tail_derivative_error {r σ : ℝ}
    (hr0 : 1 ≤ r) (hr1 : r ≤ 2) (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖horizontalTailD1 r σ-frozenTailD1 r σ‖ ≤ (21/34000:ℝ) := by
  have hp : ‖horizontalPower (1200+r) σ‖ ≤ (1/34:ℝ) :=
    (horizontalPower_norm_le (by linarith) hσ0).trans (inv_sqrt_tail_le hr0)
  have hq : ‖horizontalCorrectionD1 (r/3) σ‖ ≤ (3/1000:ℝ) :=
    (correctionPolynomial_three_norm_bounds hσ0 hσ1
      (a := r/3) (by linarith) (by linarith)).2.1
  have htail := frozen_tail_error hr0 hr1 hσ0 hσ1
  obtain ⟨hl0,hl8⟩ := log_le_eight (show 1 ≤ 1200+r by linarith) (by linarith)
  have hl : ‖(Real.log (1200+r):ℂ)‖ ≤ (8:ℝ) := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl0] using hl8
  have he : horizontalTailD1 r σ-frozenTailD1 r σ =
      horizontalPower (1200+r) σ*horizontalCorrectionD1 (r/3) σ -
      (Real.log (1200+r):ℂ)*(horizontalTail r σ-frozenTail r σ) := by
    unfold horizontalTailD1 frozenTailD1 horizontalTail
    ring
  rw [he]
  calc _ ≤ ‖horizontalPower (1200+r) σ*horizontalCorrectionD1 (r/3) σ‖ +
      ‖(Real.log (1200+r):ℂ)*(horizontalTail r σ-frozenTail r σ)‖ := norm_sub_le _ _
    _ = ‖horizontalPower (1200+r) σ‖*‖horizontalCorrectionD1 (r/3) σ‖ +
      ‖(Real.log (1200+r):ℂ)‖*‖horizontalTail r σ-frozenTail r σ‖ := by rw [norm_mul,norm_mul]
    _ ≤ (1/34:ℝ)*(3/1000)+8*(9/136000) := add_le_add
      (mul_le_mul hp hq (norm_nonneg _) (by norm_num))
        (mul_le_mul hl htail (norm_nonneg _) (by norm_num))
    _ = _ := by norm_num

theorem frozen_pair_error {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖(horizontalTail 1 σ-horizontalTail 2 σ)-(frozenTail 1 σ-frozenTail 2 σ)‖ ≤
      (9/68000:ℝ) := by
  have h1 := frozen_tail_error (r := 1) (by norm_num) (by norm_num) hσ0 hσ1
  have h2 := frozen_tail_error (r := 2) (by norm_num) (by norm_num) hσ0 hσ1
  have he : (horizontalTail 1 σ-horizontalTail 2 σ)-(frozenTail 1 σ-frozenTail 2 σ) =
      (horizontalTail 1 σ-frozenTail 1 σ)-(horizontalTail 2 σ-frozenTail 2 σ) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

theorem frozen_pair_derivative_error {σ : ℝ} (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖(horizontalTailD1 1 σ-horizontalTailD1 2 σ)-(frozenTailD1 1 σ-frozenTailD1 2 σ)‖ ≤
      (21/17000:ℝ) := by
  have h1 := frozen_tail_derivative_error (r := 1) (by norm_num) (by norm_num) hσ0 hσ1
  have h2 := frozen_tail_derivative_error (r := 2) (by norm_num) (by norm_num) hσ0 hσ1
  have he : (horizontalTailD1 1 σ-horizontalTailD1 2 σ)-(frozenTailD1 1 σ-frozenTailD1 2 σ) =
      (horizontalTailD1 1 σ-frozenTailD1 1 σ)-(horizontalTailD1 2 σ-frozenTailD1 2 σ) := by ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)

theorem frozen_tail_at_endpoint (r : ℝ) : frozenTail r (1/2) = horizontalTail r (1/2) := rfl

end
end F8Direct.EM10

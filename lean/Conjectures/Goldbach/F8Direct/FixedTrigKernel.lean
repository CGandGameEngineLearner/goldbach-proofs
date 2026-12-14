import Conjectures.Goldbach.F8Direct.FixedPointIntervals

namespace F8Direct.FixedTrig
noncomputable section
open Finset

def cos8 (u : ℝ) : ℝ := 1-u^2/2+u^4/24-u^6/720+u^8/40320
def sin9 (u : ℝ) : ℝ := u-u^3/6+u^5/120-u^7/5040+u^9/362880

def exp9 (u : ℝ) : ℂ := ∑ m ∈ range 10, ((u:ℂ)*Complex.I)^m/(m.factorial:ℂ)

theorem exp9_re (u : ℝ) : (exp9 u).re = cos8 u := by
  norm_num [exp9,cos8,sum_range_succ,Complex.mul_re,Complex.mul_im,
    pow_succ,Complex.I_sq]
  <;> ring

theorem exp9_im (u : ℝ) : (exp9 u).im = sin9 u := by
  norm_num [exp9,sin9,sum_range_succ,Complex.mul_re,Complex.mul_im,
    pow_succ,Complex.I_sq]
  <;> ring

theorem exp9_error {u : ℝ} (hu : |u| ≤ 4/5) :
    ‖Complex.exp ((u:ℂ)*Complex.I)-exp9 u‖ ≤ (1/10000000:ℝ) := by
  have hn : ‖(u:ℂ)*Complex.I‖ = |u| := by simp [norm_mul]
  have h := Complex.exp_bound (x := (u:ℂ)*Complex.I)
    (by rw [hn]; linarith) (n := 10) (by decide)
  rw [hn] at h
  have hp : |u|^10 ≤ (4/5:ℝ)^10 := pow_le_pow_left₀ (abs_nonneg u) hu 10
  change ‖Complex.exp ((u:ℂ)*Complex.I)-exp9 u‖ ≤ _ at h
  norm_num at h
  calc _ ≤ |u|^10*(11/36288000:ℝ) := h
    _ ≤ (4/5:ℝ)^10*(11/36288000) := mul_le_mul_of_nonneg_right hp (by norm_num)
    _ ≤ _ := by norm_num

theorem cos8_error {u : ℝ} (hu : |u| ≤ 4/5) :
    |Real.cos u-cos8 u| ≤ (1/10000000:ℝ) := by
  have h := (Complex.abs_re_le_norm (Complex.exp ((u:ℂ)*Complex.I)-exp9 u)).trans (exp9_error hu)
  simpa only [Complex.sub_re,Complex.exp_ofReal_mul_I_re,exp9_re] using h

theorem sin9_error {u : ℝ} (hu : |u| ≤ 4/5) :
    |Real.sin u-sin9 u| ≤ (1/10000000:ℝ) := by
  have h := (Complex.abs_im_le_norm (Complex.exp ((u:ℂ)*Complex.I)-exp9 u)).trans (exp9_error hu)
  simpa only [Complex.sub_im,Complex.exp_ofReal_mul_I_im,exp9_im] using h

end
end F8Direct.FixedTrig

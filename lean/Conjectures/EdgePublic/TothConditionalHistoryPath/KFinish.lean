import Mathlib

namespace Path765

lemma kfinish {k n : ℕ} (hk : 16 ≤ k) (hn : (n : ℝ) ≤ Real.sqrt (k : ℝ) / 8)
    (D A B : ℝ) (hd : 0 ≤ D) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let E := D + A + 2*(n:ℝ)/k + 1 / Real.sqrt (k:ℝ)
    E+A+n*(32*E+2*B)+3*((n:ℝ)+1)^2/k ≤
      200 * (1+(n:ℝ)) * (D+A+B+1/Real.sqrt (k:ℝ)) := by
  intro E
  let s := Real.sqrt (k:ℝ)
  have hs : 4 ≤ s := by
    unfold s
    rw [show (4:ℝ) = Real.sqrt 16 by norm_num]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hs0 : 0 < s := by linarith
  have hk0 : 0 < (k:ℝ) := by positivity
  have hsn : s * s = (k:ℝ) := Real.mul_self_sqrt hk0.le
  change (n:ℝ) ≤ s/8 at hn
  have h1 : 2*(n:ℝ)/k ≤ 1/s := by
    rw [div_le_div_iff₀ hk0 hs0, one_mul, ← hsn]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn,hs]) hs0.le
  have h2 : 3*((n:ℝ)+1)^2/k ≤ 3*((n:ℝ)+1)*(1/s) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hk0 hs0, ← hsn, pow_two, ← mul_assoc, mul_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (n:ℝ)+1 ≤ s by linarith only [hn,hs]) (show 0 ≤ 3*((n:ℝ)+1)*s by positivity)]
  let z := D+A+B+1/s
  have hz : 0 ≤ z := by unfold z; positivity
  have he : E ≤ 2*z := by
    change D+A+2*(n:ℝ)/k+1/s ≤ 2*(D+A+B+1/s)
    linarith only [ha,hb,hd,h1]
  have h3 : 32*E+2*B ≤ 66*z := by
    have bz : B ≤ z := by unfold z; linarith [show 0 ≤ 1/s by positivity]
    linarith only [he,bz]
  have h4 : 1/s ≤ z := by unfold z; linarith only [hd,ha,hb]
  have h5 : A ≤ z := by unfold z; linarith [show 0 ≤ 1/s by positivity]
  change E + A + (n:ℝ)*(32*E+2*B) + 3*((n:ℝ)+1)^2/k ≤ 200*(1+(n:ℝ))*z
  linarith only [he,h5,h2, mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3*((n:ℝ)+1) by positivity),
    hz, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hz]

end Path765

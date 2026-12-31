import Mathlib

namespace Wdg

theorem nums {L ρ V d δ s X w t u m : ℝ} (hl : 100 ≤ L) (hr : 0 < ρ) (hρ : 256 ≤ ρ*L)
    (hv : 0 < V) (hd : L^11 ≤ d) (hx : V*d = X) (hs : 1 ≤ s)
    (hδ : 1 ≤ 12*L^2*δ) (hw : w ≤ 2*δ^2)
    (ha : |u-t| *L ≤ 64*t)
    (hb : |t-s*m| *L^11 ≤ 4*s*X)
    (hc : |m-X*w| ≤ 2*V) : |u-s*X*w| ≤ ρ*δ^2*(s*X) := by
  have hL : 0 < L := by linarith
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hx0 : 0 < X := hx ▸ mul_pos hv hd0
  have hscale : 6 ≤ δ^2 * L^10 := by
    have h6 : 864 ≤ L^6 := by
      exact le_trans (by norm_num : (864:ℝ) ≤ 100^6) (pow_le_pow_left₀ (by norm_num) hl 6)
    have hh := mul_le_mul (one_le_pow₀ (n := 2) hδ) h6 (by norm_num) (sq_nonneg _)
    linarith
  have he : |t-s*X*w| * L ≤ s*X*δ^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < L^10 by positivity)
    have hm : |s*m-s*X*w| * L^11 ≤ 2*s*X := by
      rw [mul_assoc s X w, ← mul_sub, abs_mul, abs_of_pos hs0]
      calc
        _ ≤ s*(2*V)*d := by gcongr
        _ = 2*s*X := by rw [← hx]; ring
    calc
      _ = |t-s*X*w| * L^11 := by ring
      _ ≤ (|t-s*m| + |s*m-s*X*w|) * L^11 := by
        exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (by positivity)
      _ ≤ 6*(s*X) := by rw [add_mul]; linarith
      _ ≤ δ^2 * L^10 * (s*X) := by gcongr
      _ = s*X*δ^2*L^10 := by ring
  have ht : t ≤ 3*s*X*δ^2 := by
    have hh := le_trans (le_abs_self (t-s*X*w)) (le_trans
      (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ L by linarith)) he)
    linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ s*X by positivity)]
  apply le_of_mul_le_mul_right _ hL
  calc
    _ ≤ (|u-t| + |t-s*X*w|)*L :=
      mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) hL.le
    _ ≤ 256*δ^2*(s*X) := by
      rw [add_mul]
      linarith [show 0 ≤ s*X*δ^2 by positivity]
    _ ≤ ρ*L*δ^2*(s*X) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hρ (sq_nonneg δ)) le_rfl
        (mul_pos hs0 hx0).le (mul_nonneg (mul_pos hr hL).le (sq_nonneg δ))
    _ = _ := by ring

end Wdg

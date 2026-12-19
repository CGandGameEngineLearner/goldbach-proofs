module

public import EHP.NormalizedSliceCoefficients
public import EHP.Normalization

@[expose] public section
noncomputable section

open Polynomial Complex Finset

namespace EHP

/-- Three exact coefficients at the upper end of the normalized nonic slice. -/
theorem nonic_derivative_slice_top (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := normalizedSliceDerivative p u h
    q.coeff 8 = (u^9).im ∧ q.coeff 7 = 8*h*(u^9).re ∧
      q.coeff 6 = -28*h^2*(u^9).im + (7/9:ℝ)*(p.coeff 7*u^7).im := by
  have hc₈ : p.coeff 8 = 0 := by simpa [IsCentered, hd] using hc
  have hc₉ : p.coeff 9 = 1 := hd ▸ hp.coeff_natDegree
  let G := rotatedFirstDerivative p u
  have h₆ : G.coeff 6 = (7/9:ℂ)*(p.coeff 7*u^7) := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num; ring
  have h₇ : G.coeff 7 = 0 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num [hc₈]
  have h₈ : G.coeff 8 = u^9 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]; norm_num [hc₉]
  have ht := normalizedSliceDerivative_coeff_sum p u h 8 0 (by omega)
  have hs := normalizedSliceDerivative_coeff_sum p u h 7 1 (by omega)
  have hf := normalizedSliceDerivative_coeff_sum p u h 6 2 (by omega)
  change (normalizedSliceDerivative p u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at ht hs hf
  norm_num [sum_range_succ, Nat.choose, h₆, h₇, h₈, Complex.mul_im, Complex.mul_re,
    Complex.I_sq, mul_pow, Complex.add_im] at ht hs hf
  refine ⟨ht, by rw [hs]; ring, ?_⟩
  rw [hf, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

/-- Bound for the direct second Newton sum. The two height-squared terms
combine before replacing the two trigonometric factors by their bounds. -/
theorem nonic_slice_direct_moment (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 9)
    (hc : IsCentered p) (u : ℂ) (hu : ‖u‖ = 1) (h H X M : ℝ)
    (hh : |h| ≤ H) (hx : 0 < X) (hX : X ≤ |(u^9).im|) (hM : ‖p.coeff 7‖ ≤ M) :
    let q := normalizedSliceDerivative p u h
    q.natDegree = 8 ∧
    (q.coeff 7 / q.leadingCoeff)^2 - 2*q.coeff 6 / q.leadingCoeff ≤
      8*H^2*(8/X^2-1) + 2*(7/9:ℝ)*M/X := by
  let q := normalizedSliceDerivative p u h
  obtain ⟨h8,h7,h6⟩ := nonic_derivative_slice_top p hp hd hc u h
  change q.coeff 8 = _ at h8
  change q.coeff 7 = _ at h7
  change q.coeff 6 = _ at h6
  have hsin := hx.trans_le hX
  have hi : (u^9).im ≠ 0 := abs_pos.mp hsin
  have hder := Polynomial.natDegree_iterate_derivative (realSlice p u h) 1
  rw [Function.iterate_one] at hder
  have hdeg := realSlice_natDegree_le p u h
  have hdegq : q.natDegree = 8 := le_antisymm
    ((natDegree_C_mul_le _ _).trans (by omega))
    (le_natDegree_of_ne_zero (h8 ▸ hi))
  have hlc : q.leadingCoeff = (u^9).im := by rwa [leadingCoeff, hdegq]
  refine ⟨hdegq, ?_⟩
  have hnorm : (u^9).re^2 + (u^9).im^2 = 1 := by
    have he := Complex.sq_norm_sub_sq_im (u ^ 9)
    rw [norm_pow, hu, one_pow, one_pow] at he
    linarith only [he]
  have hX₁ : X ≤ 1 := hX.trans ((abs_im_le_norm _).trans (by rw [norm_pow, hu, one_pow]))
  have ht : 0 ≤ 8/X^2-1 := by
    have := pow_le_pow_left₀ hx.le hX₁ 2
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (sq_pos_of_pos hx)).mpr
    linarith
  have hrs : 8 / (u^9).im^2-1 ≤ 8/X^2-1 := by
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hx)
    simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have hheight : h^2 ≤ H^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hheightbound :
      8*h^2*(8/(u^9).im^2-1) ≤ 8*H^2*(8/X^2-1) :=
    (mul_le_mul_of_nonneg_left hrs (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hheight]) ht)
  have hcim : |(p.coeff 7*u^7).im| ≤ M :=
    (abs_im_le_norm _).trans (by simpa only [norm_mul, norm_pow, hu, one_pow, mul_one] using hM)
  have hlin : -((p.coeff 7*u^7).im/(u^9).im) ≤ M/X := by
    apply (neg_le_abs _).trans
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans hcim) hcim hx hX
  change (q.coeff 7 / q.leadingCoeff)^2 - 2*q.coeff 6 / q.leadingCoeff ≤ _
  rw [hlc, h7, h6]
  calc
    _ = 8*h^2*(8/(u^9).im^2-1) + (2*(7/9:ℝ))*(-((p.coeff 7*u^7).im/(u^9).im)) := by
      have hre : (u^9).re^2 = 1-(u^9).im^2 := by linarith only [hnorm]
      rw [div_pow, mul_pow, hre]
      field_simp [hi]; ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact add_le_add hheightbound (mul_le_mul_of_nonneg_left hlin (by norm_num))

end EHP

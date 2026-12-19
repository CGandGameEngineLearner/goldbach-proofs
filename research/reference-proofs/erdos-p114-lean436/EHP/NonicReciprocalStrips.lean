module

public import EHP.NonicSliceCoefficients
public import EHP.SliceHeightTail
public import EHP.ReciprocalSliceEnclosures

@[expose] public section
noncomputable section

open Polynomial Complex Finset

namespace EHP



def nonicDerivativeCaps {K : Type*} [Field K] (caps : ℕ → K) (j : ℕ) : K :=
  (((j+1:ℕ):K)/9)*caps (j+1)

/-- X bounds |Im(u^9)| below, and S bounds |Im(c₁u)| below. Each alternative
is a sufficient test on the whole closed strip of heights. -/
def nonicStripTest {K : Type*} [Field K] [LinearOrder K]
    (caps : ℕ → K) (H X S : K) : Prop :=
  let B := nonicDerivativeCaps caps
  let D := S/9-sliceHeightTail 8 0 B H
  let A := B 1 + sliceHeightTail 8 1 B H
  let Z := 2*(B 2 + sliceHeightTail 8 2 B H)
  let T := 8*H^2*(8/X^2-1)+2*(7/9:K)*caps 7/X
  0 < X ∧ 0 < D ∧
    (T*(A^2+D*Z) < 64*D^2 ∨ (A^2/D+Z)^8 < (8:K)^8*X^2*D^6)

theorem nonic_derivative_slice_not_splits
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=9) (hc : IsCentered p)
    (u : ℂ) (hu : ‖u‖=1) (h H X S : ℝ) (hh : |h| ≤ H)
    (caps : ℕ → ℝ) (hcap : ∀ j, 2 ≤ j → j ≤ 9 → ‖p.coeff j‖ ≤ caps j)
    (hX : X ≤ |(u^9).im|) (hS : S ≤ |(p.coeff 1*u).im|)
    (hcheck : nonicStripTest caps H X S) :
    ¬(normalizedSliceDerivative p u h).Splits := by
  let B := nonicDerivativeCaps caps
  let D := S/9-sliceHeightTail 8 0 B H
  let A := B 1+sliceHeightTail 8 1 B H
  let Z := 2*(B 2+sliceHeightTail 8 2 B H)
  let T := 8*H^2*(8/X^2-1)+2*(7/9:ℝ)*caps 7/X
  let G := rotatedFirstDerivative p u
  let q := normalizedSliceDerivative p u h
  obtain ⟨hXpos, hD, htest⟩ := hcheck
  change 0 < D at hD
  change T*(A^2+D*Z) < 64*D^2 ∨ (A^2/D+Z)^8 < (8:ℝ)^8*X^2*D^6 at htest
  have hB (j : ℕ) (hj : 0 < j) (hjm : j < 9) : ‖G.coeff j‖ ≤ B j := by
    dsimp only [G, B, nonicDerivativeCaps]
    rw [rotatedFirstDerivative_coeff, hd, norm_mul, norm_mul, norm_pow, hu,
      one_pow, mul_one, norm_div]
    norm_num only [Complex.norm_natCast, Complex.norm_ofNat, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hcap (j+1) (by omega) (by omega)) (by positivity)
  have err (j : ℕ) (hj : j < 9) :
      |q.coeff j-(G.coeff j).im| ≤ sliceHeightTail 8 j B H := by
    simpa only [hd, sliceHeightTail] using
      normalizedSliceDerivative_coeff_error p u h H hh j (by omega) B
        (fun t ht htn => hB t (by omega) (by omega))
  have hupp (j : ℕ) (hj : 0 < j) (hj9 : j < 9) :
      |q.coeff j| ≤ B j+sliceHeightTail 8 j B H := by
    calc
      _ = |(G.coeff j).im + (q.coeff j-(G.coeff j).im)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add ((abs_im_le_norm _).trans (hB j hj hj9)) (err j hj9))
  have hG₀ : (G.coeff 0).im = (p.coeff 1*u).im/9 := by
    dsimp only [G]; rw [rotatedFirstDerivative_coeff, hd]
    norm_num [Complex.mul_im, Complex.mul_re]; ring
  have hlower : D ≤ |q.coeff 0| := by
    have hg : |(G.coeff 0).im| ≤ |q.coeff 0| + sliceHeightTail 8 0 B H := by
      calc
        _ = |q.coeff 0 + ((G.coeff 0).im-q.coeff 0)| := by rw [add_sub_cancel]
        _ ≤ |q.coeff 0| + |(G.coeff 0).im-q.coeff 0| := abs_add_le ..
        _ ≤ _ := by
          rw [abs_sub_comm (G.coeff 0).im (q.coeff 0)]
          exact add_le_add le_rfl (err 0 (by decide))
    rw [hG₀, abs_div, abs_of_pos (by norm_num : (0:ℝ)<9)] at hg
    dsimp [D]
    linarith only [hS, hg]
  have ha : |q.coeff 1| ≤ A := hupp 1 (by decide) (by decide)
  have hz : 2*|q.coeff 2| ≤ Z := mul_le_mul_of_nonneg_left (hupp 2 (by decide) (by decide)) (by norm_num)
  have hM := hcap 7 (by decide) (by decide)
  obtain ⟨hq, htop⟩ := nonic_slice_direct_moment p hp hd hc u hu h H X (caps 7)
    hh hXpos hX hM
  change q.natDegree=8 at hq
  change (q.coeff 7/q.leadingCoeff)^2-2*q.coeff 6/q.leadingCoeff ≤ T at htop
  rcases htest with ht|ht
  · have hX₁ := hX.trans ((abs_im_le_norm _).trans (by rw [norm_pow, hu, one_pow]))
    have hposT : 0 ≤ T := by
      have he : X^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ hXpos.le hX₁ 2
      have hp₁ : 0 ≤ 8/X^2-1 := by
        apply sub_nonneg.mpr; apply (le_div_iff₀ (sq_pos_of_pos hXpos)).mpr; linarith only [he]
      have hM₀ := (norm_nonneg _).trans hM
      dsimp only [T]; positivity
    apply not_splits_of_reciprocal_moment_test q (by omega) D A Z T hD hlower ha hz hposT
    · simpa only [hq] using htop
    · norm_num [hq]; exact ht
  · have lead := (nonic_derivative_slice_top p hp hd hc u h).1
    have hl : X ≤ |q.leadingCoeff| := by
      change q.coeff 8 = _ at lead
      rwa [leadingCoeff, hq, lead]
    apply not_splits_of_reciprocal_product_test q (by omega) hXpos.le hl hD hlower ha hz
    simpa only [hq, Nat.cast_ofNat] using ht

end EHP

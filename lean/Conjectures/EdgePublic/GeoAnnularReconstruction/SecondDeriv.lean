import Mathlib
import Conjectures.EdgePublic.GeoAnnularReconstruction.KernelDeriv

open Finset Filter Topology Set Real
open scoped Classical

noncomputable section

namespace GeoAnnular

/-! ### Elementary 8-point grid recovery for 2D degree-2/3 polynomials -/

private def cubic2D (a₀ a₁ a₂ b₀ b₁ b₂ b₃ : ℝ) (z : ℂ) : ℝ :=
  a₀ * z.re ^ 2 + a₁ * z.re * z.im + a₂ * z.im ^ 2 +
    b₀ * z.re ^ 3 + b₁ * z.re ^ 2 * z.im + b₂ * z.re * z.im ^ 2 + b₃ * z.im ^ 3

private def cubicNorm (a₀ a₁ a₂ b₀ b₁ b₂ b₃ t : ℝ) : ℝ :=
  |a₀| * t ^ 2 + |a₁| * t ^ 2 + |a₂| * t ^ 2 +
    |b₀| * t ^ 3 + |b₁| * t ^ 3 + |b₂| * t ^ 3 + |b₃| * t ^ 3

private lemma cubic_grid_bound {a₀ a₁ a₂ b₀ b₁ b₂ b₃ t M : ℝ} (ht : 0 < t)
    (h1 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨t, 0⟩| ≤ M)
    (h2 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨-t, 0⟩| ≤ M)
    (h3 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨0, t⟩| ≤ M)
    (h4 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨0, -t⟩| ≤ M)
    (h5 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨t, t⟩| ≤ M)
    (h6 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨-t, -t⟩| ≤ M)
    (h7 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨t, -t⟩| ≤ M)
    (h8 : |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ ⟨-t, t⟩| ≤ M) :
    cubicNorm a₀ a₁ a₂ b₀ b₁ b₂ b₃ t ≤ 15 * M := by
  simp only [cubic2D] at h1 h2 h3 h4 h5 h6 h7 h8
  rw [abs_le] at h1 h2 h3 h4 h5 h6 h7 h8
  have ha0 : |a₀| * t ^ 2 ≤ M := by
    rw [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul, abs_le]; constructor <;> linarith
  have hb0 : |b₀| * t ^ 3 ≤ M := by
    rw [← abs_of_pos (pow_pos ht 3), ← abs_mul, abs_le]; constructor <;> linarith
  have ha2 : |a₂| * t ^ 2 ≤ M := by
    rw [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul, abs_le]; constructor <;> linarith
  have hb3 : |b₃| * t ^ 3 ≤ M := by
    rw [← abs_of_pos (pow_pos ht 3), ← abs_mul, abs_le]; constructor <;> linarith
  have ha1 : |a₁| * t ^ 2 ≤ 3 * M := by
    rw [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul, abs_le]
    have ha0' : |a₀ * t ^ 2| ≤ M := by rwa [abs_mul, abs_of_pos (sq_pos_of_pos ht)]
    have ha2' : |a₂ * t ^ 2| ≤ M := by rwa [abs_mul, abs_of_pos (sq_pos_of_pos ht)]
    rw [abs_le] at ha0' ha2'
    constructor <;> linarith
  have hb1 : |b₁| * t ^ 3 ≤ 2 * M := by
    rw [← abs_of_pos (pow_pos ht 3), ← abs_mul, abs_le]
    have hb3' : |b₃ * t ^ 3| ≤ M := by rwa [abs_mul, abs_of_pos (pow_pos ht 3)]
    rw [abs_le] at hb3'
    constructor <;> linarith
  have hb2 : |b₂| * t ^ 3 ≤ 2 * M := by
    rw [← abs_of_pos (pow_pos ht 3), ← abs_mul, abs_le]
    have hb0' : |b₀ * t ^ 3| ≤ M := by rwa [abs_mul, abs_of_pos (pow_pos ht 3)]
    rw [abs_le] at hb0'
    constructor <;> linarith
  unfold cubicNorm
  linarith

private lemma cubic_eval_le {a₀ a₁ a₂ b₀ b₁ b₂ b₃ t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z‖ ≤ t) :
    |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ z| ≤ (‖z‖ / t) ^ 2 * cubicNorm a₀ a₁ a₂ b₀ b₁ b₂ b₃ t := by
  have hx : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hy : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hq : ‖z‖ / t ≤ 1 := (div_le_one ht).mpr hz
  have hq_nn : 0 ≤ ‖z‖ / t := div_nonneg (norm_nonneg z) ht.le
  have hq3 : (‖z‖ / t) ^ 3 ≤ (‖z‖ / t) ^ 2 := by nlinarith
  have h1 : |z.re ^ 2| ≤ (‖z‖ / t) ^ 2 * t ^ 2 := by
    rw [abs_pow]; have : (‖z‖ / t) ^ 2 * t ^ 2 = ‖z‖ ^ 2 := by field_simp [ht.ne']
    rw [this]; nlinarith [abs_nonneg z.re, norm_nonneg z]
  have h2 : |z.re * z.im| ≤ (‖z‖ / t) ^ 2 * t ^ 2 := by
    rw [abs_mul]; have : (‖z‖ / t) ^ 2 * t ^ 2 = ‖z‖ ^ 2 := by field_simp [ht.ne']
    rw [this]; nlinarith [abs_nonneg z.re, abs_nonneg z.im, norm_nonneg z]
  have h3 : |z.im ^ 2| ≤ (‖z‖ / t) ^ 2 * t ^ 2 := by
    rw [abs_pow]; have : (‖z‖ / t) ^ 2 * t ^ 2 = ‖z‖ ^ 2 := by field_simp [ht.ne']
    rw [this]; nlinarith [abs_nonneg z.im, norm_nonneg z]
  have h4 : |z.re ^ 3| ≤ (‖z‖ / t) ^ 2 * t ^ 3 := by
    rw [abs_pow]; have : (‖z‖ / t) ^ 3 * t ^ 3 = ‖z‖ ^ 3 := by field_simp [ht.ne']
    have ha : |z.re| ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
    nlinarith [pow_pos ht 3]
  have h5 : |z.re ^ 2 * z.im| ≤ (‖z‖ / t) ^ 2 * t ^ 3 := by
    rw [abs_mul, abs_pow]; have : (‖z‖ / t) ^ 3 * t ^ 3 = ‖z‖ ^ 3 := by field_simp [ht.ne']
    have ha : |z.re| ^ 2 * |z.im| ≤ ‖z‖ ^ 2 * ‖z‖ := by
      gcongr
    have hb : ‖z‖ ^ 2 * ‖z‖ = ‖z‖ ^ 3 := by ring
    nlinarith [pow_pos ht 3]
  have h6 : |z.re * z.im ^ 2| ≤ (‖z‖ / t) ^ 2 * t ^ 3 := by
    rw [abs_mul, abs_pow]; have : (‖z‖ / t) ^ 3 * t ^ 3 = ‖z‖ ^ 3 := by field_simp [ht.ne']
    have ha : |z.re| * |z.im| ^ 2 ≤ ‖z‖ * ‖z‖ ^ 2 := by
      gcongr
    have hb : ‖z‖ * ‖z‖ ^ 2 = ‖z‖ ^ 3 := by ring
    nlinarith [pow_pos ht 3]
  have h7 : |z.im ^ 3| ≤ (‖z‖ / t) ^ 2 * t ^ 3 := by
    rw [abs_pow]; have : (‖z‖ / t) ^ 3 * t ^ 3 = ‖z‖ ^ 3 := by field_simp [ht.ne']
    have ha : |z.im| ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy 3
    nlinarith [pow_pos ht 3]
  unfold cubic2D cubicNorm
  have htri : |a₀ * z.re ^ 2 + a₁ * z.re * z.im + a₂ * z.im ^ 2 +
      b₀ * z.re ^ 3 + b₁ * z.re ^ 2 * z.im + b₂ * z.re * z.im ^ 2 + b₃ * z.im ^ 3| ≤
      |a₀| * |z.re ^ 2| + |a₁| * |z.re * z.im| + |a₂| * |z.im ^ 2| +
      |b₀| * |z.re ^ 3| + |b₁| * |z.re ^ 2 * z.im| + |b₂| * |z.re * z.im ^ 2| + |b₃| * |z.im ^ 3| := by
    have hmul : ∀ x y : ℝ, |x * y| = |x| * |y| := abs_mul
    have hma1 : |a₁ * z.re * z.im| = |a₁| * |z.re * z.im| := by rw [mul_assoc, abs_mul]
    have hmb1 : |b₁ * z.re ^ 2 * z.im| = |b₁| * |z.re ^ 2 * z.im| := by rw [mul_assoc, abs_mul]
    have hmb2 : |b₂ * z.re * z.im ^ 2| = |b₂| * |z.re * z.im ^ 2| := by rw [mul_assoc, abs_mul]
    linarith [abs_add_le (a₀ * z.re ^ 2 + a₁ * z.re * z.im + a₂ * z.im ^ 2 +
      b₀ * z.re ^ 3 + b₁ * z.re ^ 2 * z.im + b₂ * z.re * z.im ^ 2) (b₃ * z.im ^ 3),
      abs_add_le (a₀ * z.re ^ 2 + a₁ * z.re * z.im + a₂ * z.im ^ 2 +
      b₀ * z.re ^ 3 + b₁ * z.re ^ 2 * z.im) (b₂ * z.re * z.im ^ 2),
      abs_add_le (a₀ * z.re ^ 2 + a₁ * z.re * z.im + a₂ * z.im ^ 2 + b₀ * z.re ^ 3) (b₁ * z.re ^ 2 * z.im),
      abs_add_le (a₀ * z.re ^ 2 + a₁ * z.re * z.im + a₂ * z.im ^ 2) (b₀ * z.re ^ 3),
      abs_add_le (a₀ * z.re ^ 2 + a₁ * z.re * z.im) (a₂ * z.im ^ 2),
      abs_add_le (a₀ * z.re ^ 2) (a₁ * z.re * z.im),
      hmul a₀ (z.re ^ 2), hma1, hmul a₂ (z.im ^ 2), hmul b₀ (z.re ^ 3), hmb1, hmb2, hmul b₃ (z.im ^ 3)]
  have hcomb : |a₀| * |z.re ^ 2| + |a₁| * |z.re * z.im| + |a₂| * |z.im ^ 2| +
      |b₀| * |z.re ^ 3| + |b₁| * |z.re ^ 2 * z.im| + |b₂| * |z.re * z.im ^ 2| + |b₃| * |z.im ^ 3| ≤
      |a₀| * ((‖z‖ / t) ^ 2 * t ^ 2) + |a₁| * ((‖z‖ / t) ^ 2 * t ^ 2) + |a₂| * ((‖z‖ / t) ^ 2 * t ^ 2) +
      |b₀| * ((‖z‖ / t) ^ 2 * t ^ 3) + |b₁| * ((‖z‖ / t) ^ 2 * t ^ 3) + |b₂| * ((‖z‖ / t) ^ 2 * t ^ 3) +
      |b₃| * ((‖z‖ / t) ^ 2 * t ^ 3) := by gcongr
  linarith

private lemma cubic_lip_bound {a₀ a₁ a₂ b₀ b₁ b₂ b₃ t : ℝ} (ht : 0 < t)
    {z w : ℂ} (hz : ‖z‖ ≤ 2 * t) (hw : ‖w‖ ≤ 2 * t) :
    |cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ z - cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ w| ≤
      20 * (‖z - w‖ / t) * cubicNorm a₀ a₁ a₂ b₀ b₁ b₂ b₃ t := by
  have hxr : |z.re| ≤ 2 * t := (Complex.abs_re_le_norm z).trans hz
  have hxi : |z.im| ≤ 2 * t := (Complex.abs_im_le_norm z).trans hz
  have hwr : |w.re| ≤ 2 * t := (Complex.abs_re_le_norm w).trans hw
  have hwi : |w.im| ≤ 2 * t := (Complex.abs_im_le_norm w).trans hw
  have hdr : |z.re - w.re| ≤ ‖z - w‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
  have hdi : |z.im - w.im| ≤ ‖z - w‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
  have hd2 : ∀ u1 u2 : ℝ, |u1| ≤ 2 * t → |u2| ≤ 2 * t → |u1 - u2| ≤ ‖z - w‖ →
      |u1 ^ 2 - u2 ^ 2| ≤ 4 * t * ‖z - w‖ := by
    intro u1 u2 hu1 hu2 hdu
    rw [show u1 ^ 2 - u2 ^ 2 = (u1 - u2) * (u1 + u2) by ring, abs_mul]
    have hsum : |u1 + u2| ≤ 4 * t := (abs_add_le u1 u2).trans (by linarith)
    calc |u1 - u2| * |u1 + u2| ≤ ‖z - w‖ * (4 * t) := by gcongr
      _ = 4 * t * ‖z - w‖ := by ring
  have hd_prod : |z.re * z.im - w.re * w.im| ≤ 4 * t * ‖z - w‖ := by
    have : z.re * z.im - w.re * w.im = (z.re - w.re) * z.im + w.re * (z.im - w.im) := by ring
    rw [this]
    calc |(z.re - w.re) * z.im + w.re * (z.im - w.im)|
        ≤ |z.re - w.re| * |z.im| + |w.re| * |z.im - w.im| := by
          simpa [abs_mul] using abs_add_le ((z.re - w.re) * z.im) (w.re * (z.im - w.im))
      _ ≤ ‖z - w‖ * (2 * t) + (2 * t) * ‖z - w‖ := by gcongr
      _ = 4 * t * ‖z - w‖ := by ring
  have hd3 : ∀ u1 u2 : ℝ, |u1| ≤ 2 * t → |u2| ≤ 2 * t → |u1 - u2| ≤ ‖z - w‖ →
      |u1 ^ 3 - u2 ^ 3| ≤ 12 * t ^ 2 * ‖z - w‖ := by
    intro u1 u2 hu1 hu2 hdu
    rw [show u1 ^ 3 - u2 ^ 3 = (u1 - u2) * (u1 ^ 2 + u1 * u2 + u2 ^ 2) by ring, abs_mul]
    have hq : |u1 ^ 2 + u1 * u2 + u2 ^ 2| ≤ 12 * t ^ 2 := by
      have h1 : |u1 ^ 2| ≤ 4 * t ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg u1]
      have h2 : |u1 * u2| ≤ 4 * t ^ 2 := by rw [abs_mul]; nlinarith [abs_nonneg u1, abs_nonneg u2]
      have h3 : |u2 ^ 2| ≤ 4 * t ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg u2]
      linarith [abs_add_le (u1 ^ 2 + u1 * u2) (u2 ^ 2), abs_add_le (u1 ^ 2) (u1 * u2)]
    calc |u1 - u2| * |u1 ^ 2 + u1 * u2 + u2 ^ 2| ≤ ‖z - w‖ * (12 * t ^ 2) := by gcongr
      _ = 12 * t ^ 2 * ‖z - w‖ := by ring
  have hd21 : |z.re ^ 2 * z.im - w.re ^ 2 * w.im| ≤ 12 * t ^ 2 * ‖z - w‖ := by
    have : z.re ^ 2 * z.im - w.re ^ 2 * w.im = (z.re ^ 2 - w.re ^ 2) * z.im + w.re ^ 2 * (z.im - w.im) := by ring
    rw [this]
    have h1 := hd2 z.re w.re hxr hwr hdr
    have h2 : |w.re ^ 2| ≤ 4 * t ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg w.re]
    calc |(z.re ^ 2 - w.re ^ 2) * z.im + w.re ^ 2 * (z.im - w.im)|
        ≤ |z.re ^ 2 - w.re ^ 2| * |z.im| + |w.re ^ 2| * |z.im - w.im| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (4 * t * ‖z - w‖) * (2 * t) + (4 * t ^ 2) * ‖z - w‖ := by gcongr
      _ = 12 * t ^ 2 * ‖z - w‖ := by ring
  have hd12 : |z.re * z.im ^ 2 - w.re * w.im ^ 2| ≤ 12 * t ^ 2 * ‖z - w‖ := by
    have : z.re * z.im ^ 2 - w.re * w.im ^ 2 = (z.re - w.re) * z.im ^ 2 + w.re * (z.im ^ 2 - w.im ^ 2) := by ring
    rw [this]
    have h1 := hd2 z.im w.im hxi hwi hdi
    have h2 : |z.im ^ 2| ≤ 4 * t ^ 2 := by rw [abs_pow]; nlinarith [abs_nonneg z.im]
    calc |(z.re - w.re) * z.im ^ 2 + w.re * (z.im ^ 2 - w.im ^ 2)|
        ≤ |z.re - w.re| * |z.im ^ 2| + |w.re| * |z.im ^ 2 - w.im ^ 2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ‖z - w‖ * (4 * t ^ 2) + (2 * t) * (4 * t * ‖z - w‖) := by gcongr
      _ = 12 * t ^ 2 * ‖z - w‖ := by ring
  have hdiff : cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ z - cubic2D a₀ a₁ a₂ b₀ b₁ b₂ b₃ w =
      a₀ * (z.re ^ 2 - w.re ^ 2) + a₁ * (z.re * z.im - w.re * w.im) + a₂ * (z.im ^ 2 - w.im ^ 2) +
      b₀ * (z.re ^ 3 - w.re ^ 3) + b₁ * (z.re ^ 2 * z.im - w.re ^ 2 * w.im) +
      b₂ * (z.re * z.im ^ 2 - w.re * w.im ^ 2) + b₃ * (z.im ^ 3 - w.im ^ 3) := by
    unfold cubic2D; ring
  rw [hdiff]
  have htri : |a₀ * (z.re ^ 2 - w.re ^ 2) + a₁ * (z.re * z.im - w.re * w.im) + a₂ * (z.im ^ 2 - w.im ^ 2) +
      b₀ * (z.re ^ 3 - w.re ^ 3) + b₁ * (z.re ^ 2 * z.im - w.re ^ 2 * w.im) +
      b₂ * (z.re * z.im ^ 2 - w.re * w.im ^ 2) + b₃ * (z.im ^ 3 - w.im ^ 3)| ≤
      |a₀| * |z.re ^ 2 - w.re ^ 2| + |a₁| * |z.re * z.im - w.re * w.im| + |a₂| * |z.im ^ 2 - w.im ^ 2| +
      |b₀| * |z.re ^ 3 - w.re ^ 3| + |b₁| * |z.re ^ 2 * z.im - w.re ^ 2 * w.im| +
      |b₂| * |z.re * z.im ^ 2 - w.re * w.im ^ 2| + |b₃| * |z.im ^ 3 - w.im ^ 3| := by
    linarith [abs_add_le (a₀ * (z.re ^ 2 - w.re ^ 2) + a₁ * (z.re * z.im - w.re * w.im) + a₂ * (z.im ^ 2 - w.im ^ 2) +
      b₀ * (z.re ^ 3 - w.re ^ 3) + b₁ * (z.re ^ 2 * z.im - w.re ^ 2 * w.im) +
      b₂ * (z.re * z.im ^ 2 - w.re * w.im ^ 2)) (b₃ * (z.im ^ 3 - w.im ^ 3)),
      abs_add_le (a₀ * (z.re ^ 2 - w.re ^ 2) + a₁ * (z.re * z.im - w.re * w.im) + a₂ * (z.im ^ 2 - w.im ^ 2) +
      b₀ * (z.re ^ 3 - w.re ^ 3) + b₁ * (z.re ^ 2 * z.im - w.re ^ 2 * w.im)) (b₂ * (z.re * z.im ^ 2 - w.re * w.im ^ 2)),
      abs_add_le (a₀ * (z.re ^ 2 - w.re ^ 2) + a₁ * (z.re * z.im - w.re * w.im) + a₂ * (z.im ^ 2 - w.im ^ 2) +
      b₀ * (z.re ^ 3 - w.re ^ 3)) (b₁ * (z.re ^ 2 * z.im - w.re ^ 2 * w.im)),
      abs_add_le (a₀ * (z.re ^ 2 - w.re ^ 2) + a₁ * (z.re * z.im - w.re * w.im) + a₂ * (z.im ^ 2 - w.im ^ 2)) (b₀ * (z.re ^ 3 - w.re ^ 3)),
      abs_add_le (a₀ * (z.re ^ 2 - w.re ^ 2) + a₁ * (z.re * z.im - w.re * w.im)) (a₂ * (z.im ^ 2 - w.im ^ 2)),
      abs_add_le (a₀ * (z.re ^ 2 - w.re ^ 2)) (a₁ * (z.re * z.im - w.re * w.im)),
      abs_mul a₀ (z.re ^ 2 - w.re ^ 2), abs_mul a₁ (z.re * z.im - w.re * w.im), abs_mul a₂ (z.im ^ 2 - w.im ^ 2),
      abs_mul b₀ (z.re ^ 3 - w.re ^ 3), abs_mul b₁ (z.re ^ 2 * z.im - w.re ^ 2 * w.im),
      abs_mul b₂ (z.re * z.im ^ 2 - w.re * w.im ^ 2), abs_mul b₃ (z.im ^ 3 - w.im ^ 3)]
  have h1 := hd2 z.re w.re hxr hwr hdr
  have h2 := hd2 z.im w.im hxi hwi hdi
  have h3 := hd3 z.re w.re hxr hwr hdr
  have h4 := hd3 z.im w.im hxi hwi hdi
  have hcomb : |a₀| * |z.re ^ 2 - w.re ^ 2| + |a₁| * |z.re * z.im - w.re * w.im| + |a₂| * |z.im ^ 2 - w.im ^ 2| +
      |b₀| * |z.re ^ 3 - w.re ^ 3| + |b₁| * |z.re ^ 2 * z.im - w.re ^ 2 * w.im| +
      |b₂| * |z.re * z.im ^ 2 - w.re * w.im ^ 2| + |b₃| * |z.im ^ 3 - w.im ^ 3| ≤
      |a₀| * (4 * t * ‖z - w‖) + |a₁| * (4 * t * ‖z - w‖) + |a₂| * (4 * t * ‖z - w‖) +
      |b₀| * (12 * t ^ 2 * ‖z - w‖) + |b₁| * (12 * t ^ 2 * ‖z - w‖) +
      |b₂| * (12 * t ^ 2 * ‖z - w‖) + |b₃| * (12 * t ^ 2 * ‖z - w‖) := by gcongr
  have hrhs : 20 * (‖z - w‖ / t) * cubicNorm a₀ a₁ a₂ b₀ b₁ b₂ b₃ t =
      |a₀| * (20 * t * ‖z - w‖) + |a₁| * (20 * t * ‖z - w‖) + |a₂| * (20 * t * ‖z - w‖) +
      |b₀| * (20 * t ^ 2 * ‖z - w‖) + |b₁| * (20 * t ^ 2 * ‖z - w‖) +
      |b₂| * (20 * t ^ 2 * ‖z - w‖) + |b₃| * (20 * t ^ 2 * ‖z - w‖) := by
    unfold cubicNorm; field_simp [ht.ne']
  rw [hrhs]
  have hnn : 0 ≤ t * ‖z - w‖ := mul_nonneg ht.le (norm_nonneg _)
  have hnn2 : 0 ≤ t ^ 2 * ‖z - w‖ := mul_nonneg (sq_nonneg t) (norm_nonneg _)
  nlinarith [abs_nonneg a₀, abs_nonneg a₁, abs_nonneg a₂, abs_nonneg b₀, abs_nonneg b₁, abs_nonneg b₂, abs_nonneg b₃]

/-! ### Symmetry of `iteratedFDeriv` of orders 2 and 3 for scalar `ℂ → ℝ` -/

private lemma snd_fderiv_symm {f : ℂ → ℝ} {y' : ℂ} (hf : ContDiffAt ℝ (2 : ℕ) f y') (u v : ℂ) :
    iteratedFDeriv ℝ 2 f y' ![u, v] = iteratedFDeriv ℝ 2 f y' ![v, u] := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have h1 : iteratedFDeriv ℝ 2 f y' ![u, v] = fderiv ℝ (fderiv ℝ f) y' u v := by
    rw [iteratedFDeriv_two_apply]; rfl
  have h2 : iteratedFDeriv ℝ 2 f y' ![v, u] = fderiv ℝ (fderiv ℝ f) y' v u := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [h1, h2]
  exact hsym.eq u v

private lemma thd_fderiv_symm_12 {f : ℂ → ℝ} {y' : ℂ} (hf : ContDiffAt ℝ (3 : ℕ) f y') (u v w : ℂ) :
    iteratedFDeriv ℝ 3 f y' ![u, v, w] = iteratedFDeriv ℝ 3 f y' ![v, u, w] := by
  let g : ℂ → ℝ := fun z => fderiv ℝ f z w
  have hg_eq : g = (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ f := rfl
  have hfd_cd : ContDiffAt ℝ (2 : ℕ) (fderiv ℝ f) y' := hf.fderiv_right (by norm_cast)
  have hg_cd : ContDiffAt ℝ (2 : ℕ) g y' :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp y' hfd_cd
  have hsym := snd_fderiv_symm hg_cd u v
  have hrel : ∀ a b : ℂ, iteratedFDeriv ℝ 2 g y' ![a, b] = iteratedFDeriv ℝ 3 f y' ![a, b, w] := by
    intro a b
    have h1 := (ContinuousLinearMap.apply ℝ ℝ w).iteratedFDeriv_comp_left hfd_cd (by norm_cast : (2 : WithTop ℕ∞) ≤ (2 : ℕ))
    rw [hg_eq, h1, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
    have h2 : iteratedFDeriv ℝ 3 f y' ![a, b, w] =
        iteratedFDeriv ℝ 2 (fderiv ℝ f) y' ![a, b] w := by
      rw [iteratedFDeriv_succ_apply_right]
      have hinit : Fin.init ![a, b, w] = ![a, b] := by ext i; fin_cases i <;> rfl
      rw [hinit]
      rfl
    exact h2.symm
  rw [← hrel u v, ← hrel v u]
  exact hsym

private lemma thd_fderiv_symm_23 {f : ℂ → ℝ} {y' : ℂ} (hf : ContDiffAt ℝ (3 : ℕ) f y') (u v w : ℂ) :
    iteratedFDeriv ℝ 3 f y' ![u, v, w] = iteratedFDeriv ℝ 3 f y' ![u, w, v] := by
  have hev : (fun z => iteratedFDeriv ℝ 2 f z ![v, w]) =ᶠ[𝓝 y'] fun z => iteratedFDeriv ℝ 2 f z ![w, v] := by
    have hnhds : ∀ᶠ z in 𝓝 y', ContDiffAt ℝ (2 : ℕ) f z :=
      (hf.of_le (by norm_cast)).eventually (by simp)
    filter_upwards [hnhds] with z hz
    exact snd_fderiv_symm hz v w
  have heq : fderiv ℝ (fun z => iteratedFDeriv ℝ 2 f z ![v, w]) y' u =
      fderiv ℝ (fun z => iteratedFDeriv ℝ 2 f z ![w, v]) y' u := by
    rw [hev.fderiv_eq]
  have hrel : ∀ a b : ℂ, fderiv ℝ (fun z => iteratedFDeriv ℝ 2 f z ![a, b]) y' u =
      iteratedFDeriv ℝ 3 f y' ![u, a, b] := by
    intro a b
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![a, b]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) y' :=
      hf.differentiableAt_iteratedFDeriv (by norm_cast)
    have hcomp := (ev.hasFDerivAt.comp y' hdiff.hasFDerivAt).fderiv
    change fderiv ℝ (ev ∘ iteratedFDeriv ℝ 2 f) y' u = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  rw [← hrel v w, ← hrel w v]
  exact heq

/-- Scalar Taylor expansion of order 3 at `y'` for a `C⁴` function `f : ℂ → ℝ` with `fderiv ℝ f y' = 0`. -/
private lemma scalar_taylor3_bound {f : ℂ → ℝ} {y' h : ℂ} {M₄ : ℝ} (_hM₄ : 0 ≤ M₄)
    (hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (4 : ℕ) f (y' + t • h))
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 4 f (y' + t • h)‖ ≤ M₄) :
    |f (y' + h) - f y' - fderiv ℝ f y' h -
      cubic2D
        ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![1, 1])
        (iteratedFDeriv ℝ 2 f y' ![1, Complex.I])
        ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![Complex.I, Complex.I])
        ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![1, 1, 1])
        ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, 1, Complex.I])
        ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, Complex.I, Complex.I])
        ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![Complex.I, Complex.I, Complex.I]) h| ≤
      M₄ * ‖h‖ ^ 4 / 6 := by
  let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h
  let g : ℝ → ℝ := fun t => f (y' + L t)
  have hL : ∀ t : ℝ, L t = t • h := fun t => by simp [L]
  have hg_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (4 : ℕ) g t := by
    intro t ht
    have hft : ContDiffAt ℝ (4 : ℕ) f (y' + L t) := by rw [hL]; exact hcd t ht
    exact hft.comp t (contDiffAt_const.add L.contDiff.contDiffAt)
  have hiter_g : ∀ k, k ≤ 4 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDeriv k g t = iteratedFDeriv ℝ k f (y' + t • h) (fun _ => h) := by
    intro k hk t ht
    let fShift : ℂ → ℝ := fun u => f (y' + u)
    have hfS_cd : ContDiffAt ℝ (k : ℕ) fShift (L t) := by
      have h1 : ContDiffAt ℝ (k : ℕ) f (y' + L t) := by
        rw [hL]; exact (hcd t ht).of_le (by exact_mod_cast hk)
      exact h1.comp (L t) (contDiffAt_const.add contDiffAt_id)
    have hg_eq : g = fShift ∘ L := rfl
    rw [iteratedDeriv_eq_iteratedFDeriv, hg_eq, iteratedFDeriv_comp_clm_right_at k L hfS_cd]
    dsimp [fShift]
    rw [iteratedFDeriv_comp_add_left, hL]
    simp [L]
  have hiterW_eq : ∀ k, k ≤ 4 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k g (Set.Icc 0 1) t = iteratedDeriv k g t := by
    intro k hk t ht
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hg_cd t ht).of_le (by exact_mod_cast hk)) ht
  have hcd_on : ContDiffOn ℝ ((3 : ℕ) + 1) g (Set.Icc 0 1) := by
    intro t ht; exact_mod_cast (hg_cd t ht).contDiffWithinAt (s := Set.Icc 0 1)
  have hbd_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDerivWithin 4 g (Set.Icc 0 1) t‖ ≤ M₄ * ‖h‖ ^ 4 := by
    intro t ht
    rw [hiterW_eq 4 le_rfl t ht, hiter_g 4 le_rfl t ht]
    calc ‖iteratedFDeriv ℝ 4 f (y' + t • h) (fun _ => h)‖
        ≤ ‖iteratedFDeriv ℝ 4 f (y' + t • h)‖ * ∏ _i : Fin 4, ‖h‖ :=
          (iteratedFDeriv ℝ 4 f (y' + t • h)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 4 f (y' + t • h)‖ * ‖h‖ ^ 4 := by simp
      _ ≤ M₄ * ‖h‖ ^ 4 := by gcongr; exact hbd t ht
  have hrem := taylor_mean_remainder_bound (n := 3) hcd_on ⟨zero_le_one, le_rfl⟩ hbd_g
  -- Expand `taylorWithinEval g 3 (Set.Icc 0 1) 0 1` explicitly!
  have hf_at : ContDiffAt ℝ (3 : ℕ) f y' := by
    have := (hcd 0 ⟨le_rfl, zero_le_one⟩).of_le (by norm_cast : (3 : WithTop ℕ∞) ≤ (4 : ℕ))
    simpa using this
  have hf2 : ContDiffAt ℝ (2 : ℕ) f y' := hf_at.of_le (by norm_cast)
  have hdecomp : h = h.re • (1 : ℂ) + h.im • Complex.I := by apply Complex.ext <;> simp
  have hd2_expand : iteratedFDeriv ℝ 2 f y' (fun _ => h) =
      h.re ^ 2 * iteratedFDeriv ℝ 2 f y' ![1, 1] +
      2 * h.re * h.im * iteratedFDeriv ℝ 2 f y' ![1, Complex.I] +
      h.im ^ 2 * iteratedFDeriv ℝ 2 f y' ![Complex.I, Complex.I] := by
    let B := iteratedFDeriv ℝ 2 f y'
    have hfun : (fun _ : Fin 2 => h) = ![h, h] := by ext i; fin_cases i <;> rfl
    have hsym := snd_fderiv_symm hf2 1 Complex.I
    have h1 : B ![h, h] = h.re * B ![1, h] + h.im * B ![Complex.I, h] := by
      have hupd : ![h, h] = Function.update ![(0 : ℂ), h] 0 (h.re • (1 : ℂ) + h.im • Complex.I) := by
        ext i; fin_cases i
        · exact hdecomp
        · rfl
      have hu1 : Function.update ![(0 : ℂ), h] 0 (1 : ℂ) = ![1, h] := by ext i; fin_cases i <;> rfl
      have hu2 : Function.update ![(0 : ℂ), h] 0 Complex.I = ![Complex.I, h] := by ext i; fin_cases i <;> rfl
      rw [hupd, B.map_update_add, B.map_update_smul, B.map_update_smul, hu1, hu2]
      simp [smul_eq_mul]
    have h2 : ∀ e : ℂ, B ![e, h] = h.re * B ![e, 1] + h.im * B ![e, Complex.I] := by
      intro e
      have hupd : ![e, h] = Function.update ![e, (0 : ℂ)] 1 (h.re • (1 : ℂ) + h.im • Complex.I) := by
        ext i; fin_cases i
        · rfl
        · exact hdecomp
      have hu1 : Function.update ![e, (0 : ℂ)] 1 (1 : ℂ) = ![e, 1] := by ext i; fin_cases i <;> rfl
      have hu2 : Function.update ![e, (0 : ℂ)] 1 Complex.I = ![e, Complex.I] := by ext i; fin_cases i <;> rfl
      rw [hupd, B.map_update_add, B.map_update_smul, B.map_update_smul, hu1, hu2]
      simp [smul_eq_mul]
    change B (fun _ => h) = _
    rw [hfun, h1, h2 1, h2 Complex.I]
    dsimp [B] at hsym ⊢
    rw [snd_fderiv_symm hf2 Complex.I 1]
    ring
  have hd3_expand : iteratedFDeriv ℝ 3 f y' (fun _ => h) =
      h.re ^ 3 * iteratedFDeriv ℝ 3 f y' ![1, 1, 1] +
      3 * h.re ^ 2 * h.im * iteratedFDeriv ℝ 3 f y' ![1, 1, Complex.I] +
      3 * h.re * h.im ^ 2 * iteratedFDeriv ℝ 3 f y' ![1, Complex.I, Complex.I] +
      h.im ^ 3 * iteratedFDeriv ℝ 3 f y' ![Complex.I, Complex.I, Complex.I] := by
    let T := iteratedFDeriv ℝ 3 f y'
    have hfun : (fun _ : Fin 3 => h) = ![h, h, h] := by ext i; fin_cases i <;> rfl
    have he1 : ∀ a b : ℂ, T ![h, a, b] = h.re * T ![1, a, b] + h.im * T ![Complex.I, a, b] := by
      intro a b
      have hupd : ![h, a, b] = Function.update ![(0 : ℂ), a, b] 0 (h.re • (1 : ℂ) + h.im • Complex.I) := by
        ext i; fin_cases i
        · exact hdecomp
        · rfl
        · rfl
      have hu1 : Function.update ![(0 : ℂ), a, b] 0 (1 : ℂ) = ![1, a, b] := by ext i; fin_cases i <;> rfl
      have hu2 : Function.update ![(0 : ℂ), a, b] 0 Complex.I = ![Complex.I, a, b] := by ext i; fin_cases i <;> rfl
      rw [hupd, T.map_update_add, T.map_update_smul, T.map_update_smul, hu1, hu2]
      simp [smul_eq_mul]
    have he2 : ∀ a b : ℂ, T ![a, h, b] = h.re * T ![a, 1, b] + h.im * T ![a, Complex.I, b] := by
      intro a b
      have hupd : ![a, h, b] = Function.update ![a, (0 : ℂ), b] 1 (h.re • (1 : ℂ) + h.im • Complex.I) := by
        ext i; fin_cases i
        · rfl
        · exact hdecomp
        · rfl
      have hu1 : Function.update ![a, (0 : ℂ), b] 1 (1 : ℂ) = ![a, 1, b] := by ext i; fin_cases i <;> rfl
      have hu2 : Function.update ![a, (0 : ℂ), b] 1 Complex.I = ![a, Complex.I, b] := by ext i; fin_cases i <;> rfl
      rw [hupd, T.map_update_add, T.map_update_smul, T.map_update_smul, hu1, hu2]
      simp [smul_eq_mul]
    have he3 : ∀ a b : ℂ, T ![a, b, h] = h.re * T ![a, b, 1] + h.im * T ![a, b, Complex.I] := by
      intro a b
      have hupd : ![a, b, h] = Function.update ![a, b, (0 : ℂ)] 2 (h.re • (1 : ℂ) + h.im • Complex.I) := by
        ext i; fin_cases i
        · rfl
        · rfl
        · exact hdecomp
      have hu1 : Function.update ![a, b, (0 : ℂ)] 2 (1 : ℂ) = ![a, b, 1] := by ext i; fin_cases i <;> rfl
      have hu2 : Function.update ![a, b, (0 : ℂ)] 2 Complex.I = ![a, b, Complex.I] := by ext i; fin_cases i <;> rfl
      rw [hupd, T.map_update_add, T.map_update_smul, T.map_update_smul, hu1, hu2]
      simp [smul_eq_mul]
    change T (fun _ => h) = _
    rw [hfun, he1, he2, he2, he3, he3, he3, he3]
    have hs1 : T ![1, Complex.I, 1] = T ![1, 1, Complex.I] := thd_fderiv_symm_23 hf_at 1 Complex.I 1
    have hs2 : T ![Complex.I, 1, 1] = T ![1, 1, Complex.I] :=
      (thd_fderiv_symm_12 hf_at Complex.I 1 1).trans hs1
    have hs3 : T ![Complex.I, 1, Complex.I] = T ![1, Complex.I, Complex.I] :=
      thd_fderiv_symm_12 hf_at Complex.I 1 Complex.I
    have hs4 : T ![Complex.I, Complex.I, 1] = T ![1, Complex.I, Complex.I] :=
      (thd_fderiv_symm_23 hf_at Complex.I Complex.I 1).trans hs3
    rw [hs1, hs2, hs3, hs4]
    ring
  have htay_eq : taylorWithinEval g 3 (Set.Icc 0 1) 0 1 =
      f y' + fderiv ℝ f y' h +
        cubic2D
          ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![1, 1])
          (iteratedFDeriv ℝ 2 f y' ![1, Complex.I])
          ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![Complex.I, Complex.I])
          ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![1, 1, 1])
          ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, 1, Complex.I])
          ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, Complex.I, Complex.I])
          ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![Complex.I, Complex.I, Complex.I]) h := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hiterW_eq 0 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
      hiterW_eq 1 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
      hiterW_eq 2 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
      hiterW_eq 3 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
      hiter_g 0 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
      hiter_g 1 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
      hiter_g 2 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩,
      hiter_g 3 (by norm_num) 0 ⟨le_rfl, zero_le_one⟩]
    simp only [zero_smul, add_zero, sub_zero, one_pow, Nat.factorial, Nat.cast_mul,
      Nat.cast_one, smul_eq_mul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
    rw [hd2_expand, hd3_expand]
    unfold cubic2D
    ring
  rw [htay_eq] at hrem
  have hg1 : g 1 = f (y' + h) := by simp [g, hL]
  rw [hg1, Real.norm_eq_abs] at hrem
  have hfact : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfact] at hrem
  have hsub : f (y' + h) - (f y' + fderiv ℝ f y' h +
      cubic2D ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![1, 1])
        (iteratedFDeriv ℝ 2 f y' ![1, Complex.I])
        ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![Complex.I, Complex.I])
        ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![1, 1, 1])
        ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, 1, Complex.I])
        ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, Complex.I, Complex.I])
        ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![Complex.I, Complex.I, Complex.I]) h) =
      f (y' + h) - f y' - fderiv ℝ f y' h -
      cubic2D ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![1, 1])
        (iteratedFDeriv ℝ 2 f y' ![1, Complex.I])
        ((1 / 2) * iteratedFDeriv ℝ 2 f y' ![Complex.I, Complex.I])
        ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![1, 1, 1])
        ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, 1, Complex.I])
        ((1 / 2) * iteratedFDeriv ℝ 3 f y' ![1, Complex.I, Complex.I])
        ((1 / 6) * iteratedFDeriv ℝ 3 f y' ![Complex.I, Complex.I, Complex.I]) h := by ring
  rw [hsub] at hrem
  simpa using hrem

/-! ### Norm bounds for `iteratedFDeriv` of orders 2 and 3 from basis evaluations -/

private lemma norm_iteratedFDeriv2_le_of_basis {f : ℂ → ℝ} {y' : ℂ} (hf : ContDiffAt ℝ (2 : ℕ) f y')
    {B : ℝ} (hB : 0 ≤ B)
    (h11 : |iteratedFDeriv ℝ 2 f y' ![1, 1]| ≤ B)
    (h1I : |iteratedFDeriv ℝ 2 f y' ![1, Complex.I]| ≤ B)
    (hII : |iteratedFDeriv ℝ 2 f y' ![Complex.I, Complex.I]| ≤ B) :
    ‖iteratedFDeriv ℝ 2 f y'‖ ≤ 4 * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [hm]
  have hd0 : m 0 = (m 0).re • (1 : ℂ) + (m 0).im • Complex.I := by apply Complex.ext <;> simp
  have hd1 : m 1 = (m 1).re • (1 : ℂ) + (m 1).im • Complex.I := by apply Complex.ext <;> simp
  let M := iteratedFDeriv ℝ 2 f y'
  have he0 : ∀ v : ℂ, M ![m 0, v] = (m 0).re * M ![1, v] + (m 0).im * M ![Complex.I, v] := by
    intro v
    have hupd : ![m 0, v] = Function.update ![(0 : ℂ), v] 0 ((m 0).re • (1 : ℂ) + (m 0).im • Complex.I) := by
      ext i; fin_cases i
      · exact hd0
      · rfl
    have hu1 : Function.update ![(0 : ℂ), v] 0 (1 : ℂ) = ![1, v] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![(0 : ℂ), v] 0 Complex.I = ![Complex.I, v] := by ext i; fin_cases i <;> rfl
    rw [hupd, M.map_update_add, M.map_update_smul, M.map_update_smul, hu1, hu2]
    simp [smul_eq_mul]
  have he1 : ∀ e : ℂ, M ![e, m 1] = (m 1).re * M ![e, 1] + (m 1).im * M ![e, Complex.I] := by
    intro e
    have hupd : ![e, m 1] = Function.update ![e, (0 : ℂ)] 1 ((m 1).re • (1 : ℂ) + (m 1).im • Complex.I) := by
      ext i; fin_cases i
      · rfl
      · exact hd1
    have hu1 : Function.update ![e, (0 : ℂ)] 1 (1 : ℂ) = ![e, 1] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![e, (0 : ℂ)] 1 Complex.I = ![e, Complex.I] := by ext i; fin_cases i <;> rfl
    rw [hupd, M.map_update_add, M.map_update_smul, M.map_update_smul, hu1, hu2]
    simp [smul_eq_mul]
  have hI1 : |M ![Complex.I, 1]| ≤ B := by
    dsimp [M]; rw [snd_fderiv_symm hf Complex.I 1]; exact h1I
  change |M ![m 0, m 1]| ≤ _
  rw [he0, he1 1, he1 Complex.I, Fin.prod_univ_two]
  have hr0 : |(m 0).re| ≤ ‖m 0‖ := Complex.abs_re_le_norm (m 0)
  have hi0 : |(m 0).im| ≤ ‖m 0‖ := Complex.abs_im_le_norm (m 0)
  have hr1 : |(m 1).re| ≤ ‖m 1‖ := Complex.abs_re_le_norm (m 1)
  have hi1 : |(m 1).im| ≤ ‖m 1‖ := Complex.abs_im_le_norm (m 1)
  have htri : |(m 0).re * ((m 1).re * M ![1, 1] + (m 1).im * M ![1, Complex.I]) +
      (m 0).im * ((m 1).re * M ![Complex.I, 1] + (m 1).im * M ![Complex.I, Complex.I])| ≤
      |(m 0).re| * (|(m 1).re| * |M ![1, 1]| + |(m 1).im| * |M ![1, Complex.I]|) +
      |(m 0).im| * (|(m 1).re| * |M ![Complex.I, 1]| + |(m 1).im| * |M ![Complex.I, Complex.I]|) := by
    have h1 := abs_add_le ((m 0).re * ((m 1).re * M ![1, 1] + (m 1).im * M ![1, Complex.I]))
      ((m 0).im * ((m 1).re * M ![Complex.I, 1] + (m 1).im * M ![Complex.I, Complex.I]))
    rw [abs_mul, abs_mul] at h1
    have h2 := abs_add_le ((m 1).re * M ![1, 1]) ((m 1).im * M ![1, Complex.I])
    have h3 := abs_add_le ((m 1).re * M ![Complex.I, 1]) ((m 1).im * M ![Complex.I, Complex.I])
    rw [abs_mul, abs_mul] at h2 h3
    nlinarith [abs_nonneg (m 0).re, abs_nonneg (m 0).im]
  calc |(m 0).re * ((m 1).re * M ![1, 1] + (m 1).im * M ![1, Complex.I]) +
        (m 0).im * ((m 1).re * M ![Complex.I, 1] + (m 1).im * M ![Complex.I, Complex.I])|
      ≤ |(m 0).re| * (|(m 1).re| * |M ![1, 1]| + |(m 1).im| * |M ![1, Complex.I]|) +
        |(m 0).im| * (|(m 1).re| * |M ![Complex.I, 1]| + |(m 1).im| * |M ![Complex.I, Complex.I]|) := htri
    _ ≤ ‖m 0‖ * (‖m 1‖ * B + ‖m 1‖ * B) + ‖m 0‖ * (‖m 1‖ * B + ‖m 1‖ * B) := by gcongr
    _ = 4 * B * (‖m 0‖ * ‖m 1‖) := by ring

private lemma norm_iteratedFDeriv3_le_of_basis {f : ℂ → ℝ} {y' : ℂ} (hf : ContDiffAt ℝ (3 : ℕ) f y')
    {B : ℝ} (hB : 0 ≤ B)
    (h0 : |iteratedFDeriv ℝ 3 f y' ![1, 1, 1]| ≤ B)
    (h1 : |iteratedFDeriv ℝ 3 f y' ![1, 1, Complex.I]| ≤ B)
    (h2 : |iteratedFDeriv ℝ 3 f y' ![1, Complex.I, Complex.I]| ≤ B)
    (h3 : |iteratedFDeriv ℝ 3 f y' ![Complex.I, Complex.I, Complex.I]| ≤ B) :
    ‖iteratedFDeriv ℝ 3 f y'‖ ≤ 8 * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm : m = ![m 0, m 1, m 2] := by ext i; fin_cases i <;> rfl
  rw [hm]
  let T := iteratedFDeriv ℝ 3 f y'
  have hd : ∀ i : Fin 3, m i = (m i).re • (1 : ℂ) + (m i).im • Complex.I := fun i => by
    apply Complex.ext <;> simp
  have he0 : ∀ a b : ℂ, T ![m 0, a, b] = (m 0).re * T ![1, a, b] + (m 0).im * T ![Complex.I, a, b] := by
    intro a b
    have hupd : ![m 0, a, b] = Function.update ![(0 : ℂ), a, b] 0 ((m 0).re • (1 : ℂ) + (m 0).im • Complex.I) := by
      ext i; fin_cases i
      · exact hd 0
      · rfl
      · rfl
    have hu1 : Function.update ![(0 : ℂ), a, b] 0 (1 : ℂ) = ![1, a, b] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![(0 : ℂ), a, b] 0 Complex.I = ![Complex.I, a, b] := by ext i; fin_cases i <;> rfl
    rw [hupd, T.map_update_add, T.map_update_smul, T.map_update_smul, hu1, hu2]
    simp [smul_eq_mul]
  have he1 : ∀ a b : ℂ, T ![a, m 1, b] = (m 1).re * T ![a, 1, b] + (m 1).im * T ![a, Complex.I, b] := by
    intro a b
    have hupd : ![a, m 1, b] = Function.update ![a, (0 : ℂ), b] 1 ((m 1).re • (1 : ℂ) + (m 1).im • Complex.I) := by
      ext i; fin_cases i
      · rfl
      · exact hd 1
      · rfl
    have hu1 : Function.update ![a, (0 : ℂ), b] 1 (1 : ℂ) = ![a, 1, b] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![a, (0 : ℂ), b] 1 Complex.I = ![a, Complex.I, b] := by ext i; fin_cases i <;> rfl
    rw [hupd, T.map_update_add, T.map_update_smul, T.map_update_smul, hu1, hu2]
    simp [smul_eq_mul]
  have he2 : ∀ a b : ℂ, T ![a, b, m 2] = (m 2).re * T ![a, b, 1] + (m 2).im * T ![a, b, Complex.I] := by
    intro a b
    have hupd : ![a, b, m 2] = Function.update ![a, b, (0 : ℂ)] 2 ((m 2).re • (1 : ℂ) + (m 2).im • Complex.I) := by
      ext i; fin_cases i
      · rfl
      · rfl
      · exact hd 2
    have hu1 : Function.update ![a, b, (0 : ℂ)] 2 (1 : ℂ) = ![a, b, 1] := by ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![a, b, (0 : ℂ)] 2 Complex.I = ![a, b, Complex.I] := by ext i; fin_cases i <;> rfl
    rw [hupd, T.map_update_add, T.map_update_smul, T.map_update_smul, hu1, hu2]
    simp [smul_eq_mul]
  have hbound_e : ∀ a b : ℂ, (a = 1 ∨ a = Complex.I) → (b = 1 ∨ b = Complex.I) →
      |T ![a, b, m 2]| ≤ 2 * B * ‖m 2‖ := by
    intro a b ha hb
    rw [he2]
    have hba1 : |T ![a, b, 1]| ≤ B := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact h0
      · dsimp [T]; rw [thd_fderiv_symm_23 hf 1 Complex.I 1]; exact h1
      · dsimp [T]; rw [thd_fderiv_symm_12 hf Complex.I 1 1, thd_fderiv_symm_23 hf 1 Complex.I 1]; exact h1
      · dsimp [T]; rw [thd_fderiv_symm_23 hf Complex.I Complex.I 1, thd_fderiv_symm_12 hf Complex.I 1 Complex.I]; exact h2
    have hbaI : |T ![a, b, Complex.I]| ≤ B := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact h1
      · exact h2
      · dsimp [T]; rw [thd_fderiv_symm_12 hf Complex.I 1 Complex.I]; exact h2
      · exact h3
    have hr2 : |(m 2).re| ≤ ‖m 2‖ := Complex.abs_re_le_norm (m 2)
    have hi2 : |(m 2).im| ≤ ‖m 2‖ := Complex.abs_im_le_norm (m 2)
    calc |(m 2).re * T ![a, b, 1] + (m 2).im * T ![a, b, Complex.I]|
        ≤ |(m 2).re| * |T ![a, b, 1]| + |(m 2).im| * |T ![a, b, Complex.I]| := by
          simpa [abs_mul] using abs_add_le ((m 2).re * T ![a, b, 1]) ((m 2).im * T ![a, b, Complex.I])
      _ ≤ ‖m 2‖ * B + ‖m 2‖ * B := by gcongr
      _ = 2 * B * ‖m 2‖ := by ring
  have hbound_e1 : ∀ a : ℂ, (a = 1 ∨ a = Complex.I) →
      |T ![a, m 1, m 2]| ≤ 4 * B * ‖m 1‖ * ‖m 2‖ := by
    intro a ha
    rw [he1]
    have hr1 : |(m 1).re| ≤ ‖m 1‖ := Complex.abs_re_le_norm (m 1)
    have hi1 : |(m 1).im| ≤ ‖m 1‖ := Complex.abs_im_le_norm (m 1)
    calc |(m 1).re * T ![a, 1, m 2] + (m 1).im * T ![a, Complex.I, m 2]|
        ≤ |(m 1).re| * |T ![a, 1, m 2]| + |(m 1).im| * |T ![a, Complex.I, m 2]| := by
          simpa [abs_mul] using abs_add_le ((m 1).re * T ![a, 1, m 2]) ((m 1).im * T ![a, Complex.I, m 2])
      _ ≤ ‖m 1‖ * (2 * B * ‖m 2‖) + ‖m 1‖ * (2 * B * ‖m 2‖) := by
          gcongr
          · exact hbound_e a 1 ha (Or.inl rfl)
          · exact hbound_e a Complex.I ha (Or.inr rfl)
      _ = 4 * B * ‖m 1‖ * ‖m 2‖ := by ring
  change |T ![m 0, m 1, m 2]| ≤ _
  rw [he0, Fin.prod_univ_three]
  have hr0 : |(m 0).re| ≤ ‖m 0‖ := Complex.abs_re_le_norm (m 0)
  have hi0 : |(m 0).im| ≤ ‖m 0‖ := Complex.abs_im_le_norm (m 0)
  calc |(m 0).re * T ![1, m 1, m 2] + (m 0).im * T ![Complex.I, m 1, m 2]|
      ≤ |(m 0).re| * |T ![1, m 1, m 2]| + |(m 0).im| * |T ![Complex.I, m 1, m 2]| := by
        simpa [abs_mul] using abs_add_le ((m 0).re * T ![1, m 1, m 2]) ((m 0).im * T ![Complex.I, m 1, m 2])
    _ ≤ ‖m 0‖ * (4 * B * ‖m 1‖ * ‖m 2‖) + ‖m 0‖ * (4 * B * ‖m 1‖ * ‖m 2‖) := by
        gcongr
        · exact hbound_e1 1 (Or.inl rfl)
        · exact hbound_e1 Complex.I (Or.inr rfl)
    _ = 8 * B * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring

/-! ### Main uniform second-derivative / gradient-Lipschitz bound at any minimizer site -/

private lemma abs_kernel_bound (s : ℝ) {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (_hd₁ : d₀ ≤ d₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, d₀ ≤ r → r ≤ d₁ → |kernel s r| ≤ K := by
  have hcomp : IsCompact (Set.Icc d₀ d₁) := isCompact_Icc
  have hcont : ContinuousOn (kernel s) (Set.Icc d₀ d₁) := by
    intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hd₀ hr.1
    have hev : kernel s =ᶠ[𝓝 r] fun t => kerSq s (t ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hrpos)] with t ht
      exact (kerSq_sq s (Set.mem_Ioi.mp ht)).symm
    have hcd : ContinuousAt (fun t : ℝ => kerSq s (t ^ 2)) r :=
      (contDiffAt_kerSq s (sq_pos_of_pos hrpos)).continuousAt.comp
        (f := fun t : ℝ => t ^ 2) (continuous_pow 2).continuousAt
    exact (hcd.congr hev.symm).continuousWithinAt
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max K 0, le_max_right _ _, fun r hr1 hr2 => ?_⟩
  have h1 := hK r ⟨hr1, hr2⟩
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

private lemma iteratedFDeriv_finset_sum {ι : Type*} [DecidableEq ι] (s' : Finset ι)
    (f : ι → ℂ → ℝ) (k : ℕ) (hk : k ≠ 0) (w : ℂ) (hf : ∀ i ∈ s', ContDiffAt ℝ (⊤ : ℕ∞) (f i) w) :
    iteratedFDeriv ℝ k (fun z => ∑ i ∈ s', f i z) w = ∑ i ∈ s', iteratedFDeriv ℝ k (f i) w := by
  induction s' using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    ext m
    simp [iteratedFDeriv_const_of_ne hk]
  | insert a t ha ih =>
    have h1 : ContDiffAt ℝ (k : ℕ) (f a) w :=
      (hf a (Finset.mem_insert_self a t)).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffAt ℝ (k : ℕ) (fun z => ∑ i ∈ t, f i z) w :=
      (ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)).of_le (by exact_mod_cast le_top)
    have heq : (fun z => ∑ i ∈ insert a t, f i z) = f a + fun z => ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, iteratedFDeriv_add_apply h1 h2, Finset.sum_insert ha]
    congr 1
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma step3a_Q_lower {s c_sep t L R K_val N_near M_lin M₄ C_grid : ℝ}
    {n : ℕ} {y : Fin n → X} {k : Fin n}
    (hc : 0 < c_sep) (ht_pos : 0 < t) (ht_big : 1000 * (c_sep + 1) ≤ t)
    (hL_eq : L = 4 * t) (hR0 : 100 * L ≤ R)
    (hy : opt s n y) (hsep : ∀ i j, i ≠ j → c_sep ≤ R * chord (y i) (y j))
    (hk2 : 0 < y k 2) (hy'R4 : ‖proj R (y k)‖ ≤ R / 4)
    (hKv : ∀ r : ℝ, c_sep / 16 ≤ r → r ≤ 16 * L → |kernel s r| ≤ K_val)
    (hKv_nn : 0 ≤ K_val) (_hNn_nn : 0 ≤ N_near) (_hMlin_nn : 0 ≤ M_lin) (_hM4_nn : 0 ≤ M₄)
    (hCg_ge : 2 * N_near * K_val + M_lin * L + M₄ * L ^ 4 / 6 ≤ C_grid)
    (Near Far : Finset (Fin n))
    (hNear_eq : Near = (Finset.univ.erase k).filter fun j => R * chord (y k) (y j) < 4 * L)
    (hcard_near : (Near.card : ℝ) ≤ N_near)
    (hsplit_pot : ∀ w, scaledPot s R y k w = (∑ j ∈ Near, pairPot s R (y j) w) + ∑ j ∈ Far, pairPot s R (y j) w)
    {a20 a11 a02 a30 a21 a12 a03 : ℝ}
    (htay : ∀ h : ℂ, ‖h‖ ≤ L →
      |(∑ j ∈ Far, pairPot s R (y j) (proj R (y k) + h)) - (∑ j ∈ Far, pairPot s R (y j) (proj R (y k))) -
        fderiv ℝ (fun w => ∑ j ∈ Far, pairPot s R (y j) w) (proj R (y k)) h -
        cubic2D a20 a11 a02 a30 a21 a12 a03 h| ≤ M₄ * L ^ 4 / 6)
    (hlin_bd : ∀ h : ℂ, ‖h‖ ≤ L →
      |fderiv ℝ (fun w => ∑ j ∈ Far, pairPot s R (y j) w) (proj R (y k)) h| ≤ M_lin * L)
    {g : ℂ} (hg : ‖g‖ ≤ (3 / 2 : ℝ) * t) :
    -C_grid - (1 / 30 : ℝ) * cubicNorm a20 a11 a02 a30 a21 a12 a03 t ≤
      cubic2D a20 a11 a02 a30 a21 a12 a03 g := by
  have hL_pos : 0 < L := by linarith
  have hRpos : 0 < R := by linarith
  set y' := proj R (y k)
  have hy'_lift : lift R y' = y k := lift_proj hRpos (hy.1.1 k) hk2.le
  let U_near : ℂ → ℝ := fun w => ∑ j ∈ Near, pairPot s R (y j) w
  let U_far : ℂ → ℝ := fun w => ∑ j ∈ Far, pairPot s R (y j) w
  let Q : ℂ → ℝ := cubic2D a20 a11 a02 a30 a21 a12 a03
  let NQ : ℝ := cubicNorm a20 a11 a02 a30 a21 a12 a03 t
  have hNQ_nn : 0 ≤ NQ := by dsimp [NQ, cubicNorm]; positivity
  let w1 : ℂ := y' + g
  let w2 : ℂ := y' + g + ((c_sep / 6 : ℝ) : ℂ)
  have hw1_R2 : ‖w1‖ ≤ R / 2 := by
    calc ‖w1‖ ≤ ‖y'‖ + ‖g‖ := norm_add_le _ _
      _ ≤ R / 4 + (3 / 2 : ℝ) * t := by linarith
      _ ≤ R / 2 := by linarith
  have hw2_R2 : ‖w2‖ ≤ R / 2 := by
    calc ‖w2‖ ≤ ‖w1‖ + ‖((c_sep / 6 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖w1‖ + c_sep / 6 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ R / 2 := by
          have := norm_add_le y' g; linarith
  have hex_w : ∃ w : ℂ, (w = w1 ∨ w = w2) ∧
      ∀ j ∈ Finset.univ.erase k, c_sep / 12 ≤ R * chord (lift R w) (y j) := by
    by_contra hall
    push Not at hall
    obtain ⟨j1, hj1, hlt1⟩ := hall w1 (Or.inl rfl)
    obtain ⟨j2, hj2, hlt2⟩ := hall w2 (Or.inr rfl)
    have hdiff12 : ‖w1 - w2‖ = c_sep / 6 := by
      have : w1 - w2 = -((c_sep / 6 : ℝ) : ℂ) := by dsimp [w1, w2]; ring
      rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hch12_lo : c_sep / 6 ≤ R * chord (lift R w1) (lift R w2) := by
      have h1 := proj_dist_le_R_chord hRpos.le (lift R w1) (lift R w2)
      rw [proj_lift hRpos w1, proj_lift hRpos w2, hdiff12] at h1
      exact h1
    have hch12_hi : R * chord (lift R w1) (lift R w2) ≤ c_sep / 3 := by
      have h1 := R_chord_le_two_proj_dist hRpos
        (lift_sphere hRpos (by linarith : ‖w1‖ ≤ R)) (lift_sphere hRpos (by linarith : ‖w2‖ ≤ R))
        (lift_z2_pos hRpos (by linarith : ‖w1‖ < R)) (lift_z2_pos hRpos (by linarith : ‖w2‖ < R))
        (by rw [proj_lift hRpos w1]; exact hw1_R2) (by rw [proj_lift hRpos w2]; exact hw2_R2)
      rw [proj_lift hRpos w1, proj_lift hRpos w2, hdiff12] at h1
      linarith
    by_cases hjeq : j1 = j2
    · subst hjeq
      have htri := chord_triangle (lift R w1) (y j1) (lift R w2)
      rw [chord_symm (y j1) (lift R w2)] at htri
      have : R * chord (lift R w1) (lift R w2) ≤
          R * chord (lift R w1) (y j1) + R * chord (lift R w2) (y j1) := by nlinarith
      linarith
    · have hsep12 : c_sep ≤ R * chord (y j1) (y j2) := hsep j1 j2 hjeq
      have htri1 := chord_triangle (y j1) (lift R w1) (y j2)
      have htri2 := chord_triangle (lift R w1) (lift R w2) (y j2)
      rw [chord_symm (y j1) (lift R w1)] at htri1
      have : R * chord (y j1) (y j2) ≤
          R * chord (lift R w1) (y j1) + R * chord (lift R w1) (lift R w2) +
          R * chord (lift R w2) (y j2) := by nlinarith
      linarith
  obtain ⟨w, hw_or, hw_far⟩ := hex_w
  set h := w - y'
  have hhg : ‖h - g‖ ≤ c_sep / 6 := by
    rcases hw_or with rfl | rfl
    · have : w1 - y' - g = 0 := by dsimp [w1]; ring
      rw [show h - g = 0 from this, norm_zero]; positivity
    · have : w2 - y' - g = ((c_sep / 6 : ℝ) : ℂ) := by dsimp [w2]; ring
      rw [show h - g = ((c_sep / 6 : ℝ) : ℂ) from this, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hh_2t : ‖h‖ ≤ 2 * t := by
    have := norm_add_le g (h - g)
    have heq : g + (h - g) = h := by ring
    rw [heq] at this; linarith
  have hh_L : ‖h‖ ≤ L := by linarith
  have hw_R2 : ‖w‖ ≤ R / 2 := by rcases hw_or with rfl | rfl <;> assumption
  have hopt_w : scaledPot s R y k y' ≤ scaledPot s R y k w := by
    refine scaledPot_le_of_opt hRpos hy k hk2.le (by linarith) fun j hj hEq => ?_
    have hpos : c_sep / 12 ≤ R * chord (lift R w) (y j) := hw_far j hj
    rw [hEq, chord_self, mul_zero] at hpos; linarith
  rw [hsplit_pot y', hsplit_pot w] at hopt_w
  have hnear_diff : |U_near y' - U_near w| ≤ 2 * N_near * K_val := by
    have h1 : ∀ j ∈ Near, |pairPot s R (y j) y'| ≤ K_val := by
      intro j hj
      rw [hNear_eq] at hj
      unfold pairPot; rw [hy'_lift]
      exact hKv _ (by linarith [hsep k j (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm])
        (by linarith [(Finset.mem_filter.mp hj).2])
    have h2 : ∀ j ∈ Near, |pairPot s R (y j) w| ≤ K_val := by
      intro j hj
      rw [hNear_eq] at hj
      unfold pairPot
      have hlo : c_sep / 16 ≤ R * chord (lift R w) (y j) := by
        linarith [hw_far j (Finset.mem_filter.mp hj).1]
      have hhi : R * chord (lift R w) (y j) ≤ 16 * L := by
        have htri := chord_triangle (lift R w) (y k) (y j)
        have hwk : R * chord (lift R w) (y k) ≤ 2 * ‖w - y'‖ := by
          have h1 := R_chord_le_two_proj_dist hRpos
            (lift_sphere hRpos (by linarith : ‖w‖ ≤ R)) (hy.1.1 k)
            (lift_z2_pos hRpos (by linarith : ‖w‖ < R)) hk2
            (by rw [proj_lift hRpos w]; exact hw_R2) (by linarith : ‖proj R (y k)‖ ≤ R / 2)
          rwa [proj_lift hRpos w] at h1
        have hkj : R * chord (y k) (y j) < 4 * L := (Finset.mem_filter.mp hj).2
        have : R * chord (lift R w) (y j) ≤ R * chord (lift R w) (y k) + R * chord (y k) (y j) := by nlinarith
        linarith
      exact hKv _ hlo hhi
    have hsum_sub : U_near y' - U_near w = ∑ j ∈ Near, (pairPot s R (y j) y' - pairPot s R (y j) w) := by
      unfold U_near; rw [Finset.sum_sub_distrib]
    rw [hsum_sub]
    calc |∑ j ∈ Near, (pairPot s R (y j) y' - pairPot s R (y j) w)|
        ≤ ∑ j ∈ Near, |pairPot s R (y j) y' - pairPot s R (y j) w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Near, (2 * K_val) := Finset.sum_le_sum fun j hj => by
          have := abs_sub (pairPot s R (y j) y') (pairPot s R (y j) w)
          linarith [h1 j hj, h2 j hj]
      _ = (Near.card : ℝ) * (2 * K_val) := by simp
      _ ≤ N_near * (2 * K_val) := mul_le_mul_of_nonneg_right hcard_near (by positivity)
      _ = 2 * N_near * K_val := by ring
  have hw_eq : y' + h = w := by simp [h]
  have htay_h := htay h hh_L
  rw [hw_eq] at htay_h
  have hlin_h := hlin_bd h hh_L
  have hlip : |Q h - Q g| ≤ 20 * (‖h - g‖ / t) * NQ :=
    cubic_lip_bound ht_pos hh_2t (by linarith)
  have hcoeff_small : 20 * (‖h - g‖ / t) ≤ 1 / 30 := by
    have h1 : 20 * (‖h - g‖ / t) ≤ 20 * (c_sep / 6 / t) := by gcongr
    have h2 : 20 * (c_sep / 6 / t) = 10 * c_sep / (3 * t) := by ring
    have h3 : 10 * c_sep / (3 * t) ≤ 1 / 30 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hlip2 : |Q h - Q g| ≤ (1 / 30 : ℝ) * NQ :=
    hlip.trans (mul_le_mul_of_nonneg_right hcoeff_small hNQ_nn)
  have hA := (abs_le.mp htay_h).2
  have hB := (abs_le.mp hlin_h).2
  have hC_nd := (abs_le.mp hnear_diff).1
  have hD := (abs_le.mp hlip2).2
  change -C_grid - 1 / 30 * NQ ≤ Q g
  change U_near y' + U_far y' ≤ U_near w + U_far w at hopt_w
  change U_far w - U_far y' - fderiv ℝ U_far y' h - Q h ≤ M₄ * L ^ 4 / 6 at hA
  change fderiv ℝ U_far y' h ≤ M_lin * L at hB
  linarith only [hopt_w, hA, hB, hC_nd, hD, hCg_ge]

private lemma step3b_Q_upper {s c_sep C_cov t L R K_val N_near M_lin M₄ C_grid : ℝ}
    {n : ℕ} {y : Fin n → X} {k : Fin n}
    (hc : 0 < c_sep) (hC : 0 < C_cov) (ht_pos : 0 < t)
    (ht_big : 1000 * (C_cov + c_sep + 1) ≤ t)
    (hL_eq : L = 4 * t) (hR0 : 100 * L ≤ R)
    (hy : opt s n y) (hsep : ∀ i j, i ≠ j → c_sep ≤ R * chord (y i) (y j))
    (hcov : ∀ w, sphere w → ∃ i, R * chord w (y i) ≤ C_cov)
    (hk2 : 0 < y k 2) (hy'R4 : ‖proj R (y k)‖ ≤ R / 4)
    (hKv : ∀ r : ℝ, c_sep / 16 ≤ r → r ≤ 16 * L → |kernel s r| ≤ K_val)
    (hKv_nn : 0 ≤ K_val) (_hNn_nn : 0 ≤ N_near) (_hMlin_nn : 0 ≤ M_lin) (_hM4_nn : 0 ≤ M₄)
    (hCg_eq : C_grid = 2 * N_near * K_val + M_lin * (2 * L) + 2 * (M₄ * L ^ 4 / 6))
    (Near Far : Finset (Fin n))
    (hNear_eq : Near = (Finset.univ.erase k).filter fun j => R * chord (y k) (y j) < 4 * L)
    (hFar_eq : Far = (Finset.univ.erase k).filter fun j => 4 * L ≤ R * chord (y k) (y j))
    (hcard_near : (Near.card : ℝ) ≤ N_near)
    {a20 a11 a02 a30 a21 a12 a03 : ℝ}
    (htay : ∀ h : ℂ, ‖h‖ ≤ L →
      |(∑ j ∈ Far, pairPot s R (y j) (proj R (y k) + h)) - (∑ j ∈ Far, pairPot s R (y j) (proj R (y k))) -
        fderiv ℝ (fun w => ∑ j ∈ Far, pairPot s R (y j) w) (proj R (y k)) h -
        cubic2D a20 a11 a02 a30 a21 a12 a03 h| ≤ M₄ * L ^ 4 / 6)
    (hlin_bd : ∀ h : ℂ, ‖h‖ ≤ L →
      |fderiv ℝ (fun w => ∑ j ∈ Far, pairPot s R (y j) w) (proj R (y k)) h| ≤ M_lin * L)
    {g : ℂ} (hg_lo : t ≤ ‖g‖) (hg_hi : ‖g‖ ≤ (3 / 2 : ℝ) * t) :
    cubic2D a20 a11 a02 a30 a21 a12 a03 g ≤
      C_grid + (1 / 30 : ℝ) * cubicNorm a20 a11 a02 a30 a21 a12 a03 t := by
  have hL_pos : 0 < L := by linarith
  have hRpos : 0 < R := by linarith
  set y' := proj R (y k)
  let U_far : ℂ → ℝ := fun w => ∑ j ∈ Far, pairPot s R (y j) w
  let Q : ℂ → ℝ := cubic2D a20 a11 a02 a30 a21 a12 a03
  let NQ : ℝ := cubicNorm a20 a11 a02 a30 a21 a12 a03 t
  have hNQ_nn : 0 ≤ NQ := by dsimp [NQ, cubicNorm]; positivity
  set w_tgt := y' + g
  have hwtgt_R2 : ‖w_tgt‖ ≤ R / 2 := by
    have := norm_add_le y' g; linarith
  obtain ⟨j, hj_cov⟩ := hcov (lift R w_tgt) (lift_sphere hRpos (by linarith))
  have hwtgt_z : (1 / 2 : ℝ) ≤ lift R w_tgt 2 := by
    dsimp [lift]
    have hsq : (1 / 4 : ℝ) ≤ 1 - ‖w_tgt‖ ^ 2 / R ^ 2 := by
      have h1 : ‖w_tgt‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [norm_nonneg w_tgt]
      have h2 : ‖w_tgt‖ ^ 2 / R ^ 2 ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hRpos)).mpr (by linarith)
      linarith
    have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hsq
  have hj_pos2 : 0 < y j 2 := by
    have h2 := abs_sub_le_chord (lift R w_tgt) (y j) 2
    have hch : chord (lift R w_tgt) (y j) ≤ C_cov / R := (le_div_iff₀ hRpos).mpr (by linarith)
    have hsmall : C_cov / R ≤ 1 / 4 := (div_le_iff₀ hRpos).mpr (by linarith)
    linarith [(abs_le.mp h2).2]
  set w_j := proj R (y j)
  have hwj_lift : lift R w_j = y j := lift_proj hRpos (hy.1.1 j) hj_pos2.le
  have hwj_close : ‖w_j - w_tgt‖ ≤ C_cov := by
    have h1 := proj_dist_le_R_chord hRpos.le (y j) (lift R w_tgt)
    rw [proj_lift hRpos w_tgt, chord_symm] at h1
    exact h1.trans hj_cov
  set h_j := w_j - y'
  have hhj_g : ‖h_j - g‖ ≤ C_cov := by
    have : h_j - g = w_j - w_tgt := by dsimp [h_j, w_tgt]; ring
    rwa [this]
  have hjk : j ≠ k := by
    intro heq; subst heq
    have hhj0 : h_j = 0 := by simp [h_j, w_j, y']
    rw [hhj0, zero_sub, norm_neg] at hhj_g
    linarith
  have hhj_2t : ‖h_j‖ ≤ 2 * t := by
    have := norm_add_le g (h_j - g)
    have heq : g + (h_j - g) = h_j := by ring
    rw [heq] at this; linarith
  have hhj_L : ‖h_j‖ ≤ L := by linarith
  have hwj_R2 : ‖w_j‖ ≤ R / 2 := by
    have := norm_add_le y' h_j
    have heq : y' + h_j = w_j := by dsimp [h_j]; ring
    rw [heq] at this; linarith
  have hj_near : j ∈ Near := by
    rw [hNear_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩, ?_⟩
    have h1 := R_chord_le_two_proj_dist hRpos (hy.1.1 k) (hy.1.1 j) hk2 hj_pos2
      (by linarith : ‖proj R (y k)‖ ≤ R / 2) hwj_R2
    change R * chord (y k) (y j) ≤ 2 * ‖y' - w_j‖ at h1
    rw [norm_sub_rev] at h1; linarith
  set h0 : ℂ := ((c_sep / 12 : ℝ) : ℂ)
  set w0 : ℂ := y' + h0
  have hh0_norm : ‖h0‖ = c_sep / 12 := by
    dsimp [h0]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw0_R2 : ‖w0‖ ≤ R / 2 := by
    have := norm_add_le y' h0; linarith
  have hw0_far : ∀ m : Fin n, c_sep / 12 ≤ R * chord (lift R w0) (y m) := by
    intro m
    rcases eq_or_ne m k with rfl | hmk
    · have h1 := proj_dist_le_R_chord hRpos.le (lift R w0) (y m)
      rw [proj_lift hRpos w0] at h1
      have hsub : w0 - y' = h0 := by dsimp [w0]; ring
      rw [show w0 - proj R (y m) = h0 from hsub, hh0_norm] at h1
      exact h1
    · have hsep_m : c_sep ≤ R * chord (y k) (y m) := hsep k m (Ne.symm hmk)
      have hw0k : R * chord (lift R w0) (y k) ≤ c_sep / 6 := by
        have h1 := R_chord_le_two_proj_dist hRpos
          (lift_sphere hRpos (by linarith : ‖w0‖ ≤ R)) (hy.1.1 k)
          (lift_z2_pos hRpos (by linarith : ‖w0‖ < R)) hk2
          (by rw [proj_lift hRpos w0]; exact hw0_R2) (by linarith : ‖proj R (y k)‖ ≤ R / 2)
        rw [proj_lift hRpos w0] at h1
        have hsub : w0 - y' = h0 := by dsimp [w0]; ring
        rw [show w0 - proj R (y k) = h0 from hsub, hh0_norm] at h1
        linarith only [h1]
      have htri := chord_triangle (y k) (lift R w0) (y m)
      rw [chord_symm (y k) (lift R w0)] at htri
      have htriR : R * chord (y k) (y m) ≤ R * chord (lift R w0) (y k) + R * chord (lift R w0) (y m) := by
        nlinarith only [htri, hRpos]
      linarith only [hsep_m, hw0k, htriR, hc]
  have hopt_j : scaledPot s R y j w_j ≤ scaledPot s R y j w0 := by
    refine scaledPot_le_of_opt hRpos hy j hj_pos2.le (by linarith) fun m _ hEq => ?_
    have hpos := hw0_far m
    rw [hEq, chord_self, mul_zero] at hpos; linarith
  set Near_j := (Finset.univ.erase j) \ Far
  have hFar_sub_j : Far ⊆ Finset.univ.erase j := by
    intro m hm
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hmj; subst hmj
    rw [hNear_eq] at hj_near; rw [hFar_eq] at hm
    linarith [(Finset.mem_filter.mp hj_near).2, (Finset.mem_filter.mp hm).2]
  have hsplit_j : ∀ w : ℂ, scaledPot s R y j w = (∑ m ∈ Near_j, pairPot s R (y m) w) + U_far w := by
    intro w; unfold scaledPot U_far pairPot; rw [← Finset.sum_sdiff hFar_sub_j]
  rw [hsplit_j w_j, hsplit_j w0] at hopt_j
  have hNearj_sub : Near_j ⊆ insert k (Near.erase j) := by
    intro m hm
    have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1
    have hm_nf : m ∉ Far := (Finset.mem_sdiff.mp hm).2
    by_cases hmk : m = k
    · exact Finset.mem_insert.mpr (Or.inl hmk)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hmj, ?_⟩))
      rw [hNear_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ _⟩, ?_⟩
      by_contra hge
      rw [hFar_eq] at hm_nf
      exact hm_nf (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ _⟩, not_lt.mp hge⟩)
  have hNearj_card : (Near_j.card : ℝ) ≤ N_near := by
    have hk_nin : k ∉ Near.erase j := fun hk => by
      have h2 := (Finset.mem_erase.mp hk).2
      rw [hNear_eq] at h2
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp h2).1).1 rfl
    have h1 : Near_j.card ≤ (insert k (Near.erase j)).card := Finset.card_le_card hNearj_sub
    rw [Finset.card_insert_of_notMem hk_nin, Finset.card_erase_of_mem hj_near] at h1
    have hpos_card : 1 ≤ Near.card := Finset.one_le_card.mpr ⟨j, hj_near⟩
    have h2 : Near_j.card ≤ Near.card := by omega
    exact (Nat.cast_le.mpr h2).trans hcard_near
  have hNearj_bd : ∀ m ∈ Near_j, R * chord (y k) (y m) < 4 * L := by
    intro m hm
    rcases Finset.mem_insert.mp (hNearj_sub hm) with rfl | hm'
    · rw [chord_self, mul_zero]; positivity
    · have h2 := (Finset.mem_erase.mp hm').2
      rw [hNear_eq] at h2
      exact (Finset.mem_filter.mp h2).2
  have hnearj_diff : |(∑ m ∈ Near_j, pairPot s R (y m) w_j) - (∑ m ∈ Near_j, pairPot s R (y m) w0)| ≤
      2 * N_near * K_val := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ m ∈ Near_j, |pairPot s R (y m) w_j| ≤ K_val := by
      intro m hm
      have hmj : m ≠ j := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).1
      unfold pairPot; rw [hwj_lift]
      have hlo : c_sep / 16 ≤ R * chord (y j) (y m) := by linarith [hsep j m hmj.symm]
      have hhi : R * chord (y j) (y m) ≤ 16 * L := by
        have htri := chord_triangle (y j) (y k) (y m)
        rw [chord_symm (y j) (y k)] at htri
        have hkj : R * chord (y k) (y j) < 4 * L := by rw [hNear_eq] at hj_near; exact (Finset.mem_filter.mp hj_near).2
        have hkm := hNearj_bd m hm
        have : R * chord (y j) (y m) ≤ R * chord (y k) (y j) + R * chord (y k) (y m) := by nlinarith
        linarith
      exact hKv _ hlo hhi
    have h2 : ∀ m ∈ Near_j, |pairPot s R (y m) w0| ≤ K_val := by
      intro m hm
      unfold pairPot
      have hlo : c_sep / 16 ≤ R * chord (lift R w0) (y m) := by linarith [hw0_far m]
      have hhi : R * chord (lift R w0) (y m) ≤ 16 * L := by
        have htri := chord_triangle (lift R w0) (y k) (y m)
        have hw0k : R * chord (lift R w0) (y k) ≤ c_sep / 6 := by
          have h1 := R_chord_le_two_proj_dist hRpos
            (lift_sphere hRpos (by linarith : ‖w0‖ ≤ R)) (hy.1.1 k)
            (lift_z2_pos hRpos (by linarith : ‖w0‖ < R)) hk2
            (by rw [proj_lift hRpos w0]; exact hw0_R2) (by linarith : ‖proj R (y k)‖ ≤ R / 2)
          rw [proj_lift hRpos w0] at h1
          have hsub : w0 - y' = h0 := by dsimp [w0]; ring
          rw [show w0 - proj R (y k) = h0 from hsub, hh0_norm] at h1
          linarith only [h1]
        have hkm := hNearj_bd m hm
        have : R * chord (lift R w0) (y m) ≤ R * chord (lift R w0) (y k) + R * chord (y k) (y m) := by nlinarith
        linarith
      exact hKv _ hlo hhi
    calc |∑ m ∈ Near_j, (pairPot s R (y m) w_j - pairPot s R (y m) w0)|
        ≤ ∑ m ∈ Near_j, |pairPot s R (y m) w_j - pairPot s R (y m) w0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Near_j, (2 * K_val) := Finset.sum_le_sum fun m hm => by
          have := abs_sub (pairPot s R (y m) w_j) (pairPot s R (y m) w0)
          linarith [h1 m hm, h2 m hm]
      _ = (Near_j.card : ℝ) * (2 * K_val) := by simp
      _ ≤ N_near * (2 * K_val) := mul_le_mul_of_nonneg_right hNearj_card (by positivity)
      _ = 2 * N_near * K_val := by ring
  have htay_j := htay h_j hhj_L
  have hwj_eq : y' + h_j = w_j := by dsimp [h_j]; ring
  rw [hwj_eq] at htay_j
  have htay_0 := htay h0 (by linarith)
  have hlin_j := hlin_bd h_j hhj_L
  have hlin_0 := hlin_bd h0 (by linarith)
  have hQ0 : |Q h0| ≤ (‖h0‖ / t) ^ 2 * NQ :=
    cubic_eval_le ht_pos (by linarith : ‖h0‖ ≤ t)
  have hlip_jg : |Q g - Q h_j| ≤ 20 * (‖g - h_j‖ / t) * NQ :=
    cubic_lip_bound ht_pos (by linarith) hhj_2t
  have hsmall : 20 * (‖g - h_j‖ / t) + (‖h0‖ / t) ^ 2 ≤ 1 / 30 := by
    have h1 : ‖g - h_j‖ ≤ C_cov := by rwa [norm_sub_rev]
    have h2 : 20 * (‖g - h_j‖ / t) ≤ 20 * (C_cov / t) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 ht_pos.le) (by norm_num)
    have h3 : 20 * (C_cov / t) ≤ 1 / 50 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ ht_pos).mpr (by linarith only [ht_big, hc])
    have h4 : ‖h0‖ / t ≤ 1 / 100 := by
      rw [hh0_norm, div_le_iff₀ ht_pos]; linarith only [ht_big, hC, hc]
    have h5 : (‖h0‖ / t) ^ 2 ≤ (1 / 100) ^ 2 := by
      have hnn : 0 ≤ ‖h0‖ / t := div_nonneg (norm_nonneg h0) ht_pos.le
      nlinarith only [h4, hnn]
    linarith only [h2, h3, h5]
  have hA1 := (abs_le.mp htay_j).1
  have hA2 := (abs_le.mp htay_0).2
  have hB1 := (abs_le.mp hlin_j).1
  have hB2 := (abs_le.mp hlin_0).2
  have hC1 := (abs_le.mp hnearj_diff).1
  have hD1 := (abs_le.mp hQ0).2
  have hD2 := (abs_le.mp hlip_jg).2
  have hD3 : (20 * (‖g - h_j‖ / t)) * NQ + (‖h0‖ / t) ^ 2 * NQ ≤ (1 / 30 : ℝ) * NQ := by
    have := mul_le_mul_of_nonneg_right hsmall hNQ_nn
    linarith only [this]
  change -(M₄ * L ^ 4 / 6) ≤ U_far w_j - U_far y' - fderiv ℝ U_far y' h_j - Q h_j at hA1
  change U_far w0 - U_far y' - fderiv ℝ U_far y' h0 - Q h0 ≤ M₄ * L ^ 4 / 6 at hA2
  change -(M_lin * L) ≤ fderiv ℝ U_far y' h_j at hB1
  change fderiv ℝ U_far y' h0 ≤ M_lin * L at hB2
  change Q g ≤ C_grid + 1 / 30 * NQ
  linarith only [hopt_j, hA1, hA2, hB1, hB2, hC1, hD1, hD2, hD3, hCg_eq]

private lemma norm_grid_pt {t a b : ℝ} (ht : 0 < t)
    (ha : a = t ∨ a = -t ∨ a = 0) (hb : b = t ∨ b = -t ∨ b = 0) (hne : ¬(a = 0 ∧ b = 0)) :
    t ≤ ‖(⟨a, b⟩ : ℂ)‖ ∧ ‖(⟨a, b⟩ : ℂ)‖ ≤ (3 / 2 : ℝ) * t := by
  have hsq : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hlo_sq : t ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · rw [ha, hb]; nlinarith [sq_nonneg t]
    · exact absurd ⟨ha, hb⟩ hne
  have hhi_sq : a ^ 2 + b ^ 2 ≤ ((3 / 2 : ℝ) * t) ^ 2 := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;> nlinarith [sq_nonneg t]
  exact ⟨by nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)], by nlinarith [norm_nonneg (⟨a, b⟩ : ℂ)]⟩

private lemma gradC_lip_from_split {f U_near U_far : ℂ → ℝ} {y' z : ℂ} {ρ M2_near M2_far C_lip : ℝ}
    (hρ : 0 < ρ) (hz : ‖z - y'‖ ≤ ρ)
    (hsplit : ∀ w, f w = U_near w + U_far w)
    (hstat : fderiv ℝ f y' = 0)
    (hnear : ∀ w, ‖w - y'‖ ≤ ρ → ContDiffAt ℝ (⊤ : ℕ∞) U_near w ∧ ‖iteratedFDeriv ℝ 2 U_near w‖ ≤ M2_near)
    (hfar : ∀ w, ‖w - y'‖ ≤ ρ → ContDiffAt ℝ (⊤ : ℕ∞) U_far w ∧ ‖iteratedFDeriv ℝ 2 U_far w‖ ≤ M2_far)
    (hClip : 2 * (M2_near + M2_far) ≤ C_lip) :
    ‖gradC f z‖ ≤ C_lip * ‖z - y'‖ := by
  have hf_eq : f = U_near + U_far := by ext u; exact hsplit u
  have hgrad_mvt : ‖gradC f z - gradC f y'‖ ≤ C_lip * ‖z - y'‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall y' ρ)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖y' - y'‖ ≤ ρ by simp; positivity)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    · intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hcd_sc : ContDiffAt ℝ (⊤ : ℕ∞) f w := by rw [hf_eq]; exact (hnear w hw).1.add (hfar w hw).1
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) w :=
        (hcd_sc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
      exact gradCLM.differentiableAt.comp w hdiff_fd
    · intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hcd_n := (hnear w hw).1
      have hcd_f := (hfar w hw).1
      have hcd_sc : ContDiffAt ℝ (⊤ : ℕ∞) f w := by rw [hf_eq]; exact hcd_n.add hcd_f
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) w :=
        (hcd_sc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
      have hfd_grad : fderiv ℝ (gradC f) w = gradCLM.comp (fderiv ℝ (fderiv ℝ f) w) :=
        (gradCLM.hasFDerivAt.comp w hdiff_fd.hasFDerivAt).fderiv
      rw [hfd_grad]
      have hD2_sc : ‖iteratedFDeriv ℝ 2 f w‖ ≤ M2_near + M2_far := by
        rw [hf_eq, iteratedFDeriv_add_apply (hcd_n.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
          (hcd_f.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))]
        exact (norm_add_le _ _).trans (add_le_add (hnear w hw).2 (hfar w hw).2)
      have hnorm_fd2 : ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ ‖iteratedFDeriv ℝ 2 f w‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
        have heq : fderiv ℝ (fderiv ℝ f) w v u = iteratedFDeriv ℝ 2 f w ![v, u] := by
          rw [iteratedFDeriv_two_apply]; rfl
        rw [heq]
        have hle := (iteratedFDeriv ℝ 2 f w).le_opNorm ![v, u]
        simpa [Fin.prod_univ_two, mul_assoc] using hle
      calc ‖gradCLM.comp (fderiv ℝ (fderiv ℝ f) w)‖
          ≤ ‖gradCLM‖ * ‖fderiv ℝ (fderiv ℝ f) w‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 2 * (M2_near + M2_far) :=
            mul_le_mul norm_gradCLM_le (hnorm_fd2.trans hD2_sc) (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
        _ ≤ C_lip := hClip
  have hgrad0 : gradC f y' = 0 := by unfold gradC; rw [hstat, map_zero]
  rwa [hgrad0, sub_zero] at hgrad_mvt

/-- Uniform Lipschitz bound on `gradC (scaledPot s R y k)` in a neighborhood of `proj R (y k)`
for ALL `-2 < s < ∞`, proved directly from separation, covering, and global minimality. -/
theorem grad_scaledPot_lip_at_min {s c_sep C_cov : ℝ} (hs : -2 < s) (hc : 0 < c_sep) (hC : 0 < C_cov) :
    ∃ C_lip R₀ : ℝ, 0 < C_lip ∧ 0 < R₀ ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {y : Fin n → X}, opt s n y →
        let R := Real.sqrt (n : ℝ)
        R₀ ≤ R →
        (∀ i j, i ≠ j → c_sep ≤ R * chord (y i) (y j)) →
        (∀ w, sphere w → ∃ i, R * chord w (y i) ≤ C_cov) →
        ∀ k : Fin n, 0 < y k 2 → ‖proj R (y k)‖ ≤ R / 8 →
        ∀ z : ℂ, ‖z - proj R (y k)‖ ≤ c_sep / 8 →
          ‖gradC (scaledPot s R y k) z‖ ≤ C_lip * ‖z - proj R (y k)‖ := by
  set t : ℝ := max 4 (max (c_sep + C_cov + 1) (1000 * (C_cov + c_sep + 1)))
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_ge1 : c_sep + C_cov + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_big : 1000 * (C_cov + c_sep + 1) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  set L : ℝ := 4 * t
  have hL_pos : 0 < L := by positivity
  obtain ⟨C1, hC1, hbd1⟩ := norm_iteratedFDeriv_pairPot_le s 1 (by norm_num)
  obtain ⟨C2, hC2, hbd2⟩ := norm_iteratedFDeriv_pairPot_le s 2 (by norm_num)
  obtain ⟨C4, hC4, hbd4⟩ := norm_iteratedFDeriv_pairPot_le s 4 (by norm_num)
  obtain ⟨K_val, hKv_nn, hKv⟩ := abs_kernel_bound s (d₀ := c_sep / 16) (d₁ := 16 * L) (by positivity) (by linarith)
  set C_sh := 6 * (25 / c_sep) ^ 2 / (1 - (2 : ℝ) ^ (2 - (s + 4)))
  have hCsh_pos : 0 < C_sh := by
    have hlt : (2 : ℝ) ^ (2 - (s + 4)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (by linarith)
  set M₄ := C4 * C_sh * (4 * L) ^ (2 - (s + 4))
  have hM₄_nn : 0 ≤ M₄ := by positivity
  set N_near := 6 * (12 * (4 * L) / c_sep + 1) ^ 2
  have hNn_nn : 0 ≤ N_near := by positivity
  set S1 := max (c_sep ^ (-s - 1)) ((4 * L) ^ (-s - 1))
  have hS1_nn : 0 ≤ S1 := le_trans (Real.rpow_nonneg hc.le _) (le_max_left _ _)
  set M_lin := N_near * C1 * S1
  have hMlin_nn : 0 ≤ M_lin := by positivity
  set C_grid := 2 * N_near * K_val + M_lin * (2 * L) + 2 * (M₄ * L ^ 4 / 6)
  have hCg_nn : 0 ≤ C_grid := by positivity
  set B_poly := 30 * C_grid
  set B2_at := 4 * (2 * B_poly / t ^ 2)
  set B3_at := 8 * (6 * B_poly / t ^ 3)
  set M2_far := B2_at + B3_at * L + M₄ * L ^ 2
  set M2_near := N_near * C2 * c_sep ^ (-s - 2)
  set C_lip := 2 * (M2_near + M2_far) + 1
  set R₀ := 100 * L
  refine ⟨C_lip, R₀, by positivity, by positivity, ?_⟩
  intro n _hn y hy R hR0 hsep hcov k hk2 hkyR z hz
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR0
  set y' := proj R (y k)
  have hy'_lift : lift R y' = y k := lift_proj hRpos (hy.1.1 k) hk2.le
  have hy'R4 : ‖y'‖ ≤ R / 4 := by linarith
  set Near := (Finset.univ.erase k).filter fun j => R * chord (y k) (y j) < 4 * L
  set Far := (Finset.univ.erase k).filter fun j => 4 * L ≤ R * chord (y k) (y j)
  let U_near : ℂ → ℝ := fun w => ∑ j ∈ Near, pairPot s R (y j) w
  let U_far : ℂ → ℝ := fun w => ∑ j ∈ Far, pairPot s R (y j) w
  have hsplit_pot : ∀ w, scaledPot s R y k w = U_near w + U_far w := by
    intro w
    unfold scaledPot U_near U_far pairPot
    have hdisj : Disjoint Near Far := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      linarith [(Finset.mem_filter.mp hj1).2, (Finset.mem_filter.mp hj2).2]
    have hunion : Near ∪ Far = Finset.univ.erase k := by
      ext j; simp only [Finset.mem_union, Near, Far, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; by_cases hlt : R * chord (y k) (y j) < 4 * L
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, not_lt.mp hlt⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hcard_near : (Near.card : ℝ) ≤ N_near := by
    have hsub : Near ⊆ Finset.univ.filter fun j => R * chord (y k) (y j) ≤ 4 * L := by
      intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.le⟩
    have h1 : (Near.card : ℝ) ≤ ((Finset.univ.filter fun j => R * chord (y k) (y j) ≤ 4 * L).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact h1.trans (card_ball_sphere_le hy.1.1 hRpos hc hsep (y k) (by positivity))
  have hfar_cd_bd : ∀ w : ℂ, ‖w - y'‖ ≤ L →
      ContDiffAt ℝ (⊤ : ℕ∞) U_far w ∧ ‖iteratedFDeriv ℝ 4 U_far w‖ ≤ M₄ := by
    intro w hw
    have hterm : ∀ j ∈ Far, ContDiffAt ℝ (⊤ : ℕ∞) (pairPot s R (y j)) w ∧
        ‖iteratedFDeriv ℝ 4 (pairPot s R (y j)) w‖ ≤ C4 * (R * chord (y k) (y j)) ^ (-s - 4) := by
      intro j hj
      have hj_ge : 4 * L ≤ R * chord (y k) (y j) := (Finset.mem_filter.mp hj).2
      have hres := hbd4 hRpos hy'R4 (hy.1.1 j) (by rw [hy'_lift]; linarith)
        (z := w) (by rw [hy'_lift]; linarith) (by linarith)
      rw [hy'_lift] at hres
      simpa using hres
    refine ⟨ContDiffAt.sum fun j hj => (hterm j hj).1, ?_⟩
    have hsum_it : iteratedFDeriv ℝ 4 U_far w = ∑ j ∈ Far, iteratedFDeriv ℝ 4 (pairPot s R (y j)) w :=
      iteratedFDeriv_finset_sum Far (fun j => pairPot s R (y j)) 4 (by norm_num) w fun j hj => (hterm j hj).1
    rw [hsum_it]
    calc ‖∑ j ∈ Far, iteratedFDeriv ℝ 4 (pairPot s R (y j)) w‖
        ≤ ∑ j ∈ Far, ‖iteratedFDeriv ℝ 4 (pairPot s R (y j)) w‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Far, C4 * (R * chord (y k) (y j)) ^ (-s - 4) := Finset.sum_le_sum fun j hj => (hterm j hj).2
      _ = C4 * ∑ j ∈ Far, (R * chord (y k) (y j)) ^ (-(s + 4)) := by
          rw [← Finset.mul_sum]
          exact congrArg (C4 * ·) (Finset.sum_congr rfl fun j _ => congrArg ((R * chord (y k) (y j)) ^ ·) (by ring))
      _ ≤ C4 * ∑ j ∈ Finset.univ.filter (fun j => 4 * L ≤ R * chord (y k) (y j)),
            (R * chord (y k) (y j)) ^ (-(s + 4)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun j _ _ => Real.rpow_nonneg (mul_nonneg hRpos.le (chord_nonneg _ _)) _)) hC4.le
      _ ≤ C4 * (C_sh * (4 * L) ^ (2 - (s + 4))) :=
          mul_le_mul_of_nonneg_left
            (dyadic_shell_sum hy.1.1 hRpos hc (by linarith) (by linarith) hsep (y k)) hC4.le
      _ = M₄ := by ring
  have hnear_at : ∀ j ∈ Near, ContDiffAt ℝ (⊤ : ℕ∞) (pairPot s R (y j)) y' ∧
      ‖iteratedFDeriv ℝ 1 (pairPot s R (y j)) y'‖ ≤ C1 * S1 := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    have hsep_j : c_sep ≤ R * chord (y k) (y j) := hsep k j hjk.symm
    have hlt_j : R * chord (y k) (y j) < 4 * L := (Finset.mem_filter.mp hj).2
    have hres := hbd1 hRpos hy'R4 (hy.1.1 j) (by rw [hy'_lift]; linarith)
      (z := y') (by simp; rw [hy'_lift]; linarith) (by simp; positivity)
    rw [hy'_lift] at hres
    refine ⟨hres.1, hres.2.trans ?_⟩
    have hrpow : (R * chord (y k) (y j)) ^ (-s - (1 : ℕ)) ≤ S1 := by
      have heq : -s - ((1 : ℕ) : ℝ) = -s - 1 := by norm_num
      rw [heq]
      rcases le_total (-s - 1) 0 with hneg | hpos
      · exact (Real.rpow_le_rpow_of_nonpos hc hsep_j hneg).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (by linarith) hlt_j.le hpos).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left hrpow hC1.le
  have hUnear_diff : DifferentiableAt ℝ U_near y' :=
    (ContDiffAt.sum fun j hj => (hnear_at j hj).1).differentiableAt (by simp)
  have hUfar_diff : DifferentiableAt ℝ U_far y' :=
    (hfar_cd_bd y' (by simp; positivity)).1.differentiableAt (by simp)
  have hfd_Ufar_le : ‖fderiv ℝ U_far y'‖ ≤ M_lin := by
    have hstat : fderiv ℝ (scaledPot s R y k) y' = 0 :=
      fderiv_scaledPot_eq_zero hRpos hy k hk2 (by linarith)
    have hadd : fderiv ℝ (scaledPot s R y k) y' = fderiv ℝ U_near y' + fderiv ℝ U_far y' := by
      have heq : scaledPot s R y k = U_near + U_far := by ext w; exact hsplit_pot w
      rw [heq]; exact fderiv_add hUnear_diff hUfar_diff
    have hneg : fderiv ℝ U_far y' = -fderiv ℝ U_near y' := eq_neg_of_add_eq_zero_right (hadd.symm.trans hstat)
    rw [hneg, norm_neg]
    have hsum_fd : fderiv ℝ U_near y' = ∑ j ∈ Near, fderiv ℝ (pairPot s R (y j)) y' := by
      unfold U_near; exact fderiv_fun_sum fun j hj => (hnear_at j hj).1.differentiableAt (by simp)
    rw [hsum_fd]
    calc ‖∑ j ∈ Near, fderiv ℝ (pairPot s R (y j)) y'‖
        ≤ ∑ j ∈ Near, ‖fderiv ℝ (pairPot s R (y j)) y'‖ := norm_sum_le _ _
      _ = ∑ j ∈ Near, ‖iteratedFDeriv ℝ 1 (pairPot s R (y j)) y'‖ := by
          refine Finset.sum_congr rfl fun j _ => (norm_iteratedFDeriv_one _).symm
      _ ≤ ∑ _j ∈ Near, C1 * S1 := Finset.sum_le_sum fun j hj => (hnear_at j hj).2
      _ = (Near.card : ℝ) * (C1 * S1) := by simp
      _ ≤ N_near * (C1 * S1) := mul_le_mul_of_nonneg_right hcard_near (by positivity)
      _ = M_lin := by ring
  let a20 := (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 U_far y' ![1, 1]
  let a11 := iteratedFDeriv ℝ 2 U_far y' ![1, Complex.I]
  let a02 := (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 U_far y' ![Complex.I, Complex.I]
  let a30 := (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 U_far y' ![1, 1, 1]
  let a21 := (1 / 2 : ℝ) * iteratedFDeriv ℝ 3 U_far y' ![1, 1, Complex.I]
  let a12 := (1 / 2 : ℝ) * iteratedFDeriv ℝ 3 U_far y' ![1, Complex.I, Complex.I]
  let a03 := (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 U_far y' ![Complex.I, Complex.I, Complex.I]
  let Q : ℂ → ℝ := cubic2D a20 a11 a02 a30 a21 a12 a03
  let NQ : ℝ := cubicNorm a20 a11 a02 a30 a21 a12 a03 t
  have htay : ∀ h : ℂ, ‖h‖ ≤ L →
      |U_far (y' + h) - U_far y' - fderiv ℝ U_far y' h - Q h| ≤ M₄ * L ^ 4 / 6 := by
    intro h hh
    have h1 := scalar_taylor3_bound (f := U_far) (y' := y') (h := h) (M₄ := M₄) hM₄_nn
      (fun τ hτ => ((hfar_cd_bd (y' + τ • h) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
        nlinarith [hτ.2, norm_nonneg h])).1).of_le (WithTop.coe_le_coe.mpr (le_top : (4 : ℕ∞) ≤ ⊤)))
      (fun τ hτ => (hfar_cd_bd (y' + τ • h) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
        nlinarith [hτ.2, norm_nonneg h])).2)
    have hpow : ‖h‖ ^ 4 ≤ L ^ 4 := by gcongr
    calc |U_far (y' + h) - U_far y' - fderiv ℝ U_far y' h - Q h|
        ≤ M₄ * ‖h‖ ^ 4 / 6 := h1
      _ ≤ M₄ * L ^ 4 / 6 := by gcongr
  have hlin_bd : ∀ h : ℂ, ‖h‖ ≤ L → |fderiv ℝ U_far y' h| ≤ M_lin * L := by
    intro h hh
    calc |fderiv ℝ U_far y' h|
        = ‖fderiv ℝ U_far y' h‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ U_far y'‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_lin * L := mul_le_mul hfd_Ufar_le hh (norm_nonneg h) hMlin_nn
  have hQ_grid : ∀ g : ℂ, t ≤ ‖g‖ → ‖g‖ ≤ (3 / 2 : ℝ) * t → |Q g| ≤ C_grid + (1 / 30 : ℝ) * NQ := by
    intro g hlo hhi
    have hlow := step3a_Q_lower hc ht_pos (by linarith) rfl hR0 hy hsep hk2 hy'R4 hKv hKv_nn hNn_nn
      hMlin_nn hM₄_nn (by change 2 * N_near * K_val + M_lin * L + M₄ * L ^ 4 / 6 ≤ 2 * N_near * K_val + M_lin * (2 * L) + 2 * (M₄ * L ^ 4 / 6); nlinarith only [hMlin_nn, hL_pos, hM₄_nn, pow_nonneg hL_pos.le 4])
      Near Far rfl hcard_near hsplit_pot htay hlin_bd hhi
    have hup := step3b_Q_upper hc hC ht_pos ht_big rfl hR0 hy hsep hcov hk2 hy'R4 hKv hKv_nn hNn_nn
      hMlin_nn hM₄_nn rfl Near Far rfl rfl hcard_near htay hlin_bd hlo hhi
    exact abs_le.mpr ⟨by change -C_grid - 1 / 30 * NQ ≤ Q g at hlow; linarith only [hlow], hup⟩
  have hNQ_le_B : NQ ≤ B_poly := by
    have hne_t : ¬(t = 0 ∧ (0 : ℝ) = 0) := fun h => by linarith only [h.1, ht_pos]
    have hne_nt : ¬(-t = 0 ∧ (0 : ℝ) = 0) := fun h => by linarith only [h.1, ht_pos]
    have hne_0t : ¬((0 : ℝ) = 0 ∧ t = 0) := fun h => by linarith only [h.2, ht_pos]
    have hne_0nt : ¬((0 : ℝ) = 0 ∧ -t = 0) := fun h => by linarith only [h.2, ht_pos]
    have hne_tt : ¬(t = 0 ∧ t = 0) := fun h => by linarith only [h.1, ht_pos]
    have hne_ntnt : ¬(-t = 0 ∧ -t = 0) := fun h => by linarith only [h.1, ht_pos]
    have hne_tnt : ¬(t = 0 ∧ -t = 0) := fun h => by linarith only [h.1, ht_pos]
    have hne_ntt : ¬(-t = 0 ∧ t = 0) := fun h => by linarith only [h.1, ht_pos]
    have hgrid := cubic_grid_bound ht_pos (M := C_grid + (1 / 30 : ℝ) * NQ)
      (hQ_grid ⟨t, 0⟩ (norm_grid_pt ht_pos (Or.inl rfl) (Or.inr (Or.inr rfl)) hne_t).1
        (norm_grid_pt ht_pos (Or.inl rfl) (Or.inr (Or.inr rfl)) hne_t).2)
      (hQ_grid ⟨-t, 0⟩ (norm_grid_pt ht_pos (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hne_nt).1
        (norm_grid_pt ht_pos (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hne_nt).2)
      (hQ_grid ⟨0, t⟩ (norm_grid_pt ht_pos (Or.inr (Or.inr rfl)) (Or.inl rfl) hne_0t).1
        (norm_grid_pt ht_pos (Or.inr (Or.inr rfl)) (Or.inl rfl) hne_0t).2)
      (hQ_grid ⟨0, -t⟩ (norm_grid_pt ht_pos (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hne_0nt).1
        (norm_grid_pt ht_pos (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hne_0nt).2)
      (hQ_grid ⟨t, t⟩ (norm_grid_pt ht_pos (Or.inl rfl) (Or.inl rfl) hne_tt).1
        (norm_grid_pt ht_pos (Or.inl rfl) (Or.inl rfl) hne_tt).2)
      (hQ_grid ⟨-t, -t⟩ (norm_grid_pt ht_pos (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hne_ntnt).1
        (norm_grid_pt ht_pos (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hne_ntnt).2)
      (hQ_grid ⟨t, -t⟩ (norm_grid_pt ht_pos (Or.inl rfl) (Or.inr (Or.inl rfl)) hne_tnt).1
        (norm_grid_pt ht_pos (Or.inl rfl) (Or.inr (Or.inl rfl)) hne_tnt).2)
      (hQ_grid ⟨-t, t⟩ (norm_grid_pt ht_pos (Or.inr (Or.inl rfl)) (Or.inl rfl) hne_ntt).1
        (norm_grid_pt ht_pos (Or.inr (Or.inl rfl)) (Or.inl rfl) hne_ntt).2)
    change NQ ≤ 15 * (C_grid + 1 / 30 * NQ) at hgrid
    change NQ ≤ 30 * C_grid
    linarith only [hgrid]
  -- Step 3d: Bound `‖iteratedFDeriv ℝ 2 U_far w‖ ≤ M2_far` for `‖w - y'‖ ≤ c_sep / 8`.
  have hD2_y' : ‖iteratedFDeriv ℝ 2 U_far y'‖ ≤ B2_at := by
    have hcd2 : ContDiffAt ℝ (2 : ℕ) U_far y' :=
      (hfar_cd_bd y' (by simp; positivity)).1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht_pos.le 3
    have hNQ_exp : |a20| * t ^ 2 + |a11| * t ^ 2 + |a02| * t ^ 2 +
        |a30| * t ^ 3 + |a21| * t ^ 3 + |a12| * t ^ 3 + |a03| * t ^ 3 ≤ B_poly := hNQ_le_B
    have h20 : |a20| * t ^ 2 ≤ B_poly := by
      nlinarith only [hNQ_exp, ht2_nn, ht3_nn, abs_nonneg a20, abs_nonneg a11, abs_nonneg a02, abs_nonneg a30, abs_nonneg a21, abs_nonneg a12, abs_nonneg a03]
    have h11 : |a11| * t ^ 2 ≤ B_poly := by
      nlinarith only [hNQ_exp, ht2_nn, ht3_nn, abs_nonneg a20, abs_nonneg a11, abs_nonneg a02, abs_nonneg a30, abs_nonneg a21, abs_nonneg a12, abs_nonneg a03]
    have h02 : |a02| * t ^ 2 ≤ B_poly := by
      nlinarith only [hNQ_exp, ht2_nn, ht3_nn, abs_nonneg a20, abs_nonneg a11, abs_nonneg a02, abs_nonneg a30, abs_nonneg a21, abs_nonneg a12, abs_nonneg a03]
    refine norm_iteratedFDeriv2_le_of_basis hcd2 (by positivity) ?_ ?_ ?_
    · rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
      have heq : |a20| = (1 / 2 : ℝ) * |iteratedFDeriv ℝ 2 U_far y' ![1, 1]| := by
        dsimp [a20]; rw [abs_mul, abs_of_pos (by norm_num)]
      rw [heq] at h20; linarith only [h20]
    · rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
      have hB_nn : 0 ≤ B_poly := by positivity
      linarith only [h11, hB_nn]
    · rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
      have heq : |a02| = (1 / 2 : ℝ) * |iteratedFDeriv ℝ 2 U_far y' ![Complex.I, Complex.I]| := by
        dsimp [a02]; rw [abs_mul, abs_of_pos (by norm_num)]
      rw [heq] at h02; linarith only [h02]
  have hD3_y' : ‖iteratedFDeriv ℝ 3 U_far y'‖ ≤ B3_at := by
    have hcd3 : ContDiffAt ℝ (3 : ℕ) U_far y' :=
      (hfar_cd_bd y' (by simp; positivity)).1.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht_pos.le 3
    have hNQ_exp : |a20| * t ^ 2 + |a11| * t ^ 2 + |a02| * t ^ 2 +
        |a30| * t ^ 3 + |a21| * t ^ 3 + |a12| * t ^ 3 + |a03| * t ^ 3 ≤ B_poly := hNQ_le_B
    have h30 : |a30| * t ^ 3 ≤ B_poly := by
      nlinarith only [hNQ_exp, ht2_nn, ht3_nn, abs_nonneg a20, abs_nonneg a11, abs_nonneg a02, abs_nonneg a30, abs_nonneg a21, abs_nonneg a12, abs_nonneg a03]
    have h21 : |a21| * t ^ 3 ≤ B_poly := by
      nlinarith only [hNQ_exp, ht2_nn, ht3_nn, abs_nonneg a20, abs_nonneg a11, abs_nonneg a02, abs_nonneg a30, abs_nonneg a21, abs_nonneg a12, abs_nonneg a03]
    have h12 : |a12| * t ^ 3 ≤ B_poly := by
      nlinarith only [hNQ_exp, ht2_nn, ht3_nn, abs_nonneg a20, abs_nonneg a11, abs_nonneg a02, abs_nonneg a30, abs_nonneg a21, abs_nonneg a12, abs_nonneg a03]
    have h03 : |a03| * t ^ 3 ≤ B_poly := by
      nlinarith only [hNQ_exp, ht2_nn, ht3_nn, abs_nonneg a20, abs_nonneg a11, abs_nonneg a02, abs_nonneg a30, abs_nonneg a21, abs_nonneg a12, abs_nonneg a03]
    refine norm_iteratedFDeriv3_le_of_basis hcd3 (by positivity) ?_ ?_ ?_ ?_
    · rw [le_div_iff₀ (pow_pos ht_pos 3)]
      have heq : |a30| = (1 / 6 : ℝ) * |iteratedFDeriv ℝ 3 U_far y' ![1, 1, 1]| := by
        dsimp [a30]; rw [abs_mul, abs_of_pos (by norm_num)]
      rw [heq] at h30; linarith only [h30]
    · rw [le_div_iff₀ (pow_pos ht_pos 3)]
      have heq : |a21| = (1 / 2 : ℝ) * |iteratedFDeriv ℝ 3 U_far y' ![1, 1, Complex.I]| := by
        dsimp [a21]; rw [abs_mul, abs_of_pos (by norm_num)]
      have hB_nn : 0 ≤ B_poly := by positivity
      rw [heq] at h21; linarith only [h21, hB_nn]
    · rw [le_div_iff₀ (pow_pos ht_pos 3)]
      have heq : |a12| = (1 / 2 : ℝ) * |iteratedFDeriv ℝ 3 U_far y' ![1, Complex.I, Complex.I]| := by
        dsimp [a12]; rw [abs_mul, abs_of_pos (by norm_num)]
      have hB_nn : 0 ≤ B_poly := by positivity
      rw [heq] at h12; linarith only [h12, hB_nn]
    · rw [le_div_iff₀ (pow_pos ht_pos 3)]
      have heq : |a03| = (1 / 6 : ℝ) * |iteratedFDeriv ℝ 3 U_far y' ![Complex.I, Complex.I, Complex.I]| := by
        dsimp [a03]; rw [abs_mul, abs_of_pos (by norm_num)]
      rw [heq] at h03; linarith only [h03]
  have hD3_ball : ∀ w : ℂ, ‖w - y'‖ ≤ L → ‖iteratedFDeriv ℝ 3 U_far w‖ ≤ B3_at + M₄ * L := by
    intro w hw
    have hmvt : ‖iteratedFDeriv ℝ 3 U_far w - iteratedFDeriv ℝ 3 U_far y'‖ ≤ M₄ * ‖w - y'‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall y' L)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖y' - y'‖ ≤ L by simp; positivity)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
      · intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        exact (hfar_cd_bd u hu).1.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 3))
      · intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        rw [norm_fderiv_iteratedFDeriv]
        exact (hfar_cd_bd u hu).2
    have htri := norm_add_le (iteratedFDeriv ℝ 3 U_far y') (iteratedFDeriv ℝ 3 U_far w - iteratedFDeriv ℝ 3 U_far y')
    rw [add_sub_cancel] at htri
    have hmw : M₄ * ‖w - y'‖ ≤ M₄ * L := mul_le_mul_of_nonneg_left hw hM₄_nn
    linarith only [htri, hmvt, hmw, hD3_y']
  have hD2_far_ball : ∀ w : ℂ, ‖w - y'‖ ≤ L → ‖iteratedFDeriv ℝ 2 U_far w‖ ≤ M2_far := by
    intro w hw
    have hmvt : ‖iteratedFDeriv ℝ 2 U_far w - iteratedFDeriv ℝ 2 U_far y'‖ ≤ (B3_at + M₄ * L) * ‖w - y'‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall y' L)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using show ‖y' - y'‖ ≤ L by simp; positivity)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
      · intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        exact (hfar_cd_bd u hu).1.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
      · intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        rw [norm_fderiv_iteratedFDeriv]
        exact hD3_ball u hu
    have htri := norm_add_le (iteratedFDeriv ℝ 2 U_far y') (iteratedFDeriv ℝ 2 U_far w - iteratedFDeriv ℝ 2 U_far y')
    rw [add_sub_cancel] at htri
    have hB3_nn : 0 ≤ B3_at + M₄ * L := by positivity
    have hmw : (B3_at + M₄ * L) * ‖w - y'‖ ≤ (B3_at + M₄ * L) * L := mul_le_mul_of_nonneg_left hw hB3_nn
    change ‖iteratedFDeriv ℝ 2 U_far w‖ ≤ B2_at + B3_at * L + M₄ * L ^ 2
    linarith only [htri, hmvt, hmw, hD2_y']
  -- Step 4: Combine `U_near` and `U_far` on `‖w - y'‖ ≤ c_sep / 8`, and MVT on `gradC (scaledPot s R y k)`.
  have hD2_near_ball : ∀ w : ℂ, ‖w - y'‖ ≤ c_sep / 8 →
      ContDiffAt ℝ (⊤ : ℕ∞) U_near w ∧ ‖iteratedFDeriv ℝ 2 U_near w‖ ≤ M2_near := by
    intro w hw
    have hterm : ∀ j ∈ Near, ContDiffAt ℝ (⊤ : ℕ∞) (pairPot s R (y j)) w ∧
        ‖iteratedFDeriv ℝ 2 (pairPot s R (y j)) w‖ ≤ C2 * c_sep ^ (-s - 2) := by
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
      have hsep_j : c_sep ≤ R * chord (y k) (y j) := hsep k j hjk.symm
      have hres := hbd2 hRpos hy'R4 (hy.1.1 j) (by rw [hy'_lift]; linarith)
        (z := w) (by rw [hy'_lift]; linarith) (by linarith)
      rw [hy'_lift] at hres
      refine ⟨hres.1, hres.2.trans ?_⟩
      have heq : -s - ((2 : ℕ) : ℝ) = -s - 2 := by norm_num
      rw [heq]
      have hneg : -s - 2 ≤ 0 := by linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc hsep_j hneg) hC2.le
    refine ⟨ContDiffAt.sum fun j hj => (hterm j hj).1, ?_⟩
    have hsum_it : iteratedFDeriv ℝ 2 U_near w = ∑ j ∈ Near, iteratedFDeriv ℝ 2 (pairPot s R (y j)) w :=
      iteratedFDeriv_finset_sum Near (fun j => pairPot s R (y j)) 2 (by norm_num) w fun j hj => (hterm j hj).1
    rw [hsum_it]
    calc ‖∑ j ∈ Near, iteratedFDeriv ℝ 2 (pairPot s R (y j)) w‖
        ≤ ∑ j ∈ Near, ‖iteratedFDeriv ℝ 2 (pairPot s R (y j)) w‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Near, C2 * c_sep ^ (-s - 2) := Finset.sum_le_sum fun j hj => (hterm j hj).2
      _ = (Near.card : ℝ) * (C2 * c_sep ^ (-s - 2)) := by simp
      _ ≤ N_near * (C2 * c_sep ^ (-s - 2)) := by gcongr
      _ = M2_near := by ring
  exact gradC_lip_from_split (by positivity) hz hsplit_pot
    (fderiv_scaledPot_eq_zero hRpos hy k hk2 (by linarith))
    hD2_near_ball
    (fun w hw => ⟨(hfar_cd_bd w (by linarith)).1, hD2_far_ball w (by linarith)⟩)
    (by change 2 * (M2_near + M2_far) ≤ 2 * (M2_near + M2_far) + 1; linarith)

end GeoAnnular
end

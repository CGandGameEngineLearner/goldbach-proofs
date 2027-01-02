import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1FluxC

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_single_zero_deg_bd {W : Field} (hW_ok : okS W)
  {R C_ph C_m h : ℝ} (hCm : 0 < C_m) (hh_ge1 : 1 ≤ h)
  (hB_bd : ∀ w ∈ Metric.ball (0 : ℂ) (R + 9), |B W w - 1| ≤ C_m / h)
  (hseg_bd : ∀ (w₀ v : ℂ) (L : ℝ), w₀ ∈ Metric.closedBall (0 : ℂ) (R + 2) →
      ‖v‖ = 1 → 0 ≤ L → L ≤ 1 → (∀ t ∈ Set.Icc (0 : ℝ) L, W.1 (w₀ + (t : ℂ) * v) ≠ 0) →
    |∫ t in (0 : ℝ)..L, segForm W w₀ v t| ≤ C_ph)
  {d_w : ℂ → ℤ}
    (hd_w_eq : ∀ w ∈ Metric.ball (0 : ℂ) (R + 2),
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
        (∀ y : ℂ, 0 < dist y w → dist y w ≤ r → W.1 y ≠ 0) ∧
        ∀ t ∈ Set.Ioo 0 r, windingNum W.1 w t = (d_w w : ℝ)) :
    let D_max : ℝ := (4 * C_ph + 1 + C_m) / (2 * Real.pi)
    ∀ w ∈ Metric.ball (0 : ℂ) (R + 1), |(d_w w : ℝ)| ≤ D_max := by
  intro D_max w hw
  obtain ⟨r, hr, hr_le, hnz_a, hwind⟩ := hd_w_eq w (Metric.ball_subset_ball (by linarith only []) hw)
  set ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have h2ρ : 2 * ρ ≤ 1 := by dsimp only [ρ]; linarith only [hr_le]
  have ht : 0 < ρ / 2 := half_pos hρ
  have hsq := winding_square_eq hW_ok w ht (half_lt_self hρ) fun y hyr hyi hne => by
    have hdy : dist y w ≤ r := by
      rw [dist_eq_norm]
      have hns : ‖y - w‖ ^ 2 = (y.re - w.re) ^ 2 + (y.im - w.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hrx : (y.re - w.re) ^ 2 ≤ ρ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hyr 2; rwa [sq_abs] at this
      have hry : (y.im - w.im) ^ 2 ≤ ρ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hyi 2; rwa [sq_abs] at this
      have h2r : 2 * ρ ^ 2 ≤ r ^ 2 := by dsimp only [ρ]; nlinarith only [hr]
      have hsq_le : ‖y - w‖ ^ 2 ≤ r ^ 2 := by linarith only [hns, hrx, hry, h2r]
      nlinarith only [norm_nonneg (y - w), hr, hsq_le]
    exact hnz_a y (dist_pos.mpr hne) hdy
  rw [hwind (ρ / 2) ⟨ht, by dsimp only [ρ]; linarith only [hr]⟩] at hsq
  have hcorners : ∀ qx qy : ℝ, |qx| ≤ ρ → |qy| ≤ ρ →
      w + ((qx : ℂ) + (qy : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) (R + 2) := fun qx qy hqx hqy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hwn : ‖w‖ < R + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hdn : ‖(qx : ℂ) + (qy : ℂ) * Complex.I‖ ≤ 1 := by
      have hns : ‖(qx : ℂ) + (qy : ℂ) * Complex.I‖ ^ 2 = qx ^ 2 + qy ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hq1 : qx ^ 2 ≤ ρ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) hqx 2; rwa [sq_abs] at this
      have hq2 : qy ^ 2 ≤ ρ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) hqy 2; rwa [sq_abs] at this
      have h2r : 2 * ρ ^ 2 ≤ 1 := by nlinarith only [h2ρ, hρ]
      have hsq1 : ‖(qx : ℂ) + (qy : ℂ) * Complex.I‖ ^ 2 ≤ 1 := by linarith only [hns, hq1, hq2, h2r]
      nlinarith only [norm_nonneg ((qx : ℂ) + (qy : ℂ) * Complex.I), hsq1]
    linarith only [hwn, hdn, norm_add_le w ((qx : ℂ) + (qy : ℂ) * Complex.I)]
  have hnz_edge : ∀ qx qy : ℝ, ∀ v : ℂ, |qx| = ρ ∨ |qy| = ρ →
        (∀ t ∈ Set.Icc (0 : ℝ) (2 * ρ), |(qx + t * v.re)| ≤ ρ ∧ |(qy + t * v.im)| ≤ ρ ∧ (|(qx + t * v.re)| = ρ ∨ |(qy + t * v.im)| = ρ)) →
        ∀ t ∈ Set.Icc (0 : ℝ) (2 * ρ), W.1 ((w + ((qx : ℂ) + (qy : ℂ) * Complex.I)) + (t : ℂ) * v) ≠ 0 := by
    intro qx qy v _ hpt t ht
    obtain ⟨h1, h2, h3⟩ := hpt t ht
    set y := (w + ((qx : ℂ) + (qy : ℂ) * Complex.I)) + (t : ℂ) * v
    have hdy_r : y.re - w.re = qx + t * v.re := by simp [y]; ring
    have hdy_i : y.im - w.im = qy + t * v.im := by simp [y]; ring
    refine hnz_a y (dist_pos.mpr fun heq => by
      rw [heq, sub_self] at hdy_r hdy_i
      have h0r : qx + t * v.re = 0 := hdy_r.symm
      have h0i : qy + t * v.im = 0 := hdy_i.symm
      rcases h3 with h | h
      · rw [h0r, abs_zero] at h; linarith only [h, hρ]
      · rw [h0i, abs_zero] at h; linarith only [h, hρ]) ?_
    rw [dist_eq_norm]
    have hns : ‖y - w‖ ^ 2 = (y.re - w.re) ^ 2 + (y.im - w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [hdy_r, hdy_i] at hns
    have hq1 : (qx + t * v.re) ^ 2 ≤ ρ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) h1 2; rwa [sq_abs] at this
    have hq2 : (qy + t * v.im) ^ 2 ≤ ρ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) h2 2; rwa [sq_abs] at this
    have h2r : 2 * ρ ^ 2 ≤ r ^ 2 := by dsimp only [ρ]; nlinarith only [hr]
    have hsq_r : ‖y - w‖ ^ 2 ≤ r ^ 2 := by linarith only [hns, hq1, hq2, h2r]
    nlinarith only [norm_nonneg (y - w), hr, hsq_r]
  have hsb_bd : |sqBd W (w.re - ρ) (w.im - ρ) (w.re + ρ) (w.im + ρ)| ≤ 4 * C_ph := by
    rw [sqBd_eq_segForms hW_ok]
    have hlen_x : w.re + ρ - (w.re - ρ) = 2 * ρ := by ring
    have hlen_y : w.im + ρ - (w.im - ρ) = 2 * ρ := by ring
    rw [hlen_x, hlen_y]
    have hc_eq : ∀ qx qy : ℝ,
        ((w.re + qx : ℝ) : ℂ) + ((w.im + qy : ℝ) : ℂ) * Complex.I =
          w + ((qx : ℂ) + (qy : ℂ) * Complex.I) := fun qx qy => by apply Complex.ext <;> simp
    have hpt_mm : ((w.re - ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I =
        w + (((-ρ : ℝ) : ℂ) + ((-ρ : ℝ) : ℂ) * Complex.I) := by
      simpa [sub_eq_add_neg] using hc_eq (-ρ) (-ρ)
    have hpt_pm : ((w.re + ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I =
        w + ((ρ : ℂ) + ((-ρ : ℝ) : ℂ) * Complex.I) := by
      simpa [sub_eq_add_neg] using hc_eq ρ (-ρ)
    have hpt_mp : ((w.re - ρ : ℝ) : ℂ) + ((w.im + ρ : ℝ) : ℂ) * Complex.I =
        w + (((-ρ : ℝ) : ℂ) + (ρ : ℂ) * Complex.I) := by
      simpa [sub_eq_add_neg] using hc_eq (-ρ) ρ
    have habs_ρ : |ρ| = ρ := abs_of_pos hρ
    have habs_nρ : |-ρ| = ρ := by rw [abs_neg, abs_of_pos hρ]
    have e1 : |∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re - ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I) 1 t| ≤ C_ph := by
      rw [hpt_mm]
      exact hseg_bd _ 1 (2 * ρ) (hcorners (-ρ) (-ρ) habs_nρ.le habs_nρ.le) norm_one (by linarith only [hρ]) h2ρ
        (hnz_edge (-ρ) (-ρ) 1 (Or.inl habs_nρ) fun s hs =>
          ⟨abs_le.mpr ⟨by simp only [Complex.one_re, mul_one]; linarith only [hs.1],
                       by simp only [Complex.one_re, mul_one]; linarith only [hs.2]⟩,
           by simp only [Complex.one_im, mul_zero, add_zero, habs_nρ]; exact le_rfl,
           Or.inr (by simp only [Complex.one_im, mul_zero, add_zero, habs_nρ])⟩)
    have e2 : |∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re + ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I) Complex.I t| ≤ C_ph := by
      rw [hpt_pm]
      exact hseg_bd _ Complex.I (2 * ρ) (hcorners ρ (-ρ) habs_ρ.le habs_nρ.le) Complex.norm_I (by linarith only [hρ]) h2ρ
        (hnz_edge ρ (-ρ) Complex.I (Or.inl habs_ρ) fun s hs =>
          ⟨by simp only [Complex.I_re, mul_zero, add_zero, habs_ρ]; exact le_rfl,
           abs_le.mpr ⟨by simp only [Complex.I_im, mul_one]; linarith only [hs.1],
                       by simp only [Complex.I_im, mul_one]; linarith only [hs.2]⟩,
           Or.inl (by simp only [Complex.I_re, mul_zero, add_zero, habs_ρ])⟩)
    have e3 : |∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re - ρ : ℝ) : ℂ) + ((w.im + ρ : ℝ) : ℂ) * Complex.I) 1 t| ≤ C_ph := by
      rw [hpt_mp]
      exact hseg_bd _ 1 (2 * ρ) (hcorners (-ρ) ρ habs_nρ.le habs_ρ.le) norm_one (by linarith only [hρ]) h2ρ
        (hnz_edge (-ρ) ρ 1 (Or.inl habs_nρ) fun s hs =>
          ⟨abs_le.mpr ⟨by simp only [Complex.one_re, mul_one]; linarith only [hs.1],
                       by simp only [Complex.one_re, mul_one]; linarith only [hs.2]⟩,
           by simp only [Complex.one_im, mul_zero, add_zero, habs_ρ]; exact le_rfl,
           Or.inr (by simp only [Complex.one_im, mul_zero, add_zero, habs_ρ])⟩)
    have e4 : |∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re - ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I) Complex.I t| ≤ C_ph := by
      rw [hpt_mm]
      exact hseg_bd _ Complex.I (2 * ρ) (hcorners (-ρ) (-ρ) habs_nρ.le habs_nρ.le) Complex.norm_I (by linarith only [hρ]) h2ρ
        (hnz_edge (-ρ) (-ρ) Complex.I (Or.inl habs_nρ) fun s hs =>
          ⟨by simp only [Complex.I_re, mul_zero, add_zero, habs_nρ]; exact le_rfl,
           abs_le.mpr ⟨by simp only [Complex.I_im, mul_one]; linarith only [hs.1],
                       by simp only [Complex.I_im, mul_one]; linarith only [hs.2]⟩,
           Or.inl (by simp only [Complex.I_re, mul_zero, add_zero, habs_nρ])⟩)
    set I1 := ∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re - ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I) 1 t
    set I2 := ∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re + ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I) Complex.I t
    set I3 := ∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re - ρ : ℝ) : ℂ) + ((w.im + ρ : ℝ) : ℂ) * Complex.I) 1 t
    set I4 := ∫ t in (0 : ℝ)..(2 * ρ), segForm W (((w.re - ρ : ℝ) : ℂ) + ((w.im - ρ : ℝ) : ℂ) * Complex.I) Complex.I t
    linarith only [abs_sub (I1 + I2 - I3) I4, abs_sub (I1 + I2) I3, abs_add_le I1 I2, e1, e2, e3, e4]
  have hrect_bd : |rectB W (w.re - ρ) (w.im - ρ) (w.re + ρ) (w.im + ρ)| ≤ 1 + C_m := by
    unfold rectB
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := w.re - ρ) (b := w.re + ρ)
      (f := fun x : ℝ => ∫ y in (w.im - ρ)..(w.im + ρ), B W ((x : ℂ) + (y : ℂ) * Complex.I))
      (C := (1 + C_m) * (2 * ρ)) fun x hx => by
        rw [Set.uIoc_of_le (by linarith only [hρ])] at hx
        have hnb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := w.im - ρ) (b := w.im + ρ)
          (f := fun y : ℝ => B W ((x : ℂ) + (y : ℂ) * Complex.I))
          (C := 1 + C_m) fun y hy => by
            rw [Set.uIoc_of_le (by linarith only [hρ])] at hy
            have hm : (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) (R + 9) := by
              rw [Metric.mem_ball, dist_zero_right]
              have hwn : ‖w‖ < R + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
              have hdn : ‖((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
                have hns : ‖((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I‖ ^ 2 = (x - w.re) ^ 2 + (y - w.im) ^ 2 := by
                  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
                have hx_abs : |x - w.re| ≤ ρ := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
                have hy_abs : |y - w.im| ≤ ρ := abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
                have hx2 : (x - w.re) ^ 2 ≤ ρ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) hx_abs 2; rwa [sq_abs] at this
                have hy2 : (y - w.im) ^ 2 ≤ ρ ^ 2 := by have := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2; rwa [sq_abs] at this
                have h2r : 2 * ρ ^ 2 ≤ 1 := by nlinarith only [h2ρ, hρ]
                have hsq1 : ‖((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ 1 := by linarith only [hns, hx2, hy2, h2r]
                nlinarith only [norm_nonneg (((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I), hsq1]
              calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = ‖w + (((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I)‖ := by
                    congr 1; apply Complex.ext <;> simp
                _ ≤ ‖w‖ + 1 := by linarith only [hdn, norm_add_le w (((x - w.re : ℝ) : ℂ) + ((y - w.im : ℝ) : ℂ) * Complex.I)]
                _ < R + 9 := by linarith only [hwn]
            have hb := hB_bd _ hm
            have hch : C_m / h ≤ C_m := div_le_self hCm.le hh_ge1
            rw [Real.norm_eq_abs]
            have htri := abs_sub_abs_le_abs_sub (B W ((x : ℂ) + (y : ℂ) * Complex.I)) 1
            rw [abs_one] at htri
            linarith only [hb, hch, htri]
        rw [show w.im + ρ - (w.im - ρ) = 2 * ρ by ring, abs_of_pos (by linarith only [hρ])] at hnb2
        exact hnb2
    rw [show w.re + ρ - (w.re - ρ) = 2 * ρ by ring, abs_of_pos (by linarith only [hρ]), Real.norm_eq_abs] at hnb
    have h4r : 4 * ρ ^ 2 ≤ 1 := by nlinarith only [h2ρ, hρ]
    have h1 : (1 + C_m) * (2 * ρ) * (2 * ρ) = (1 + C_m) * (4 * ρ ^ 2) := by ring
    have h2 : (1 + C_m) * (4 * ρ ^ 2) ≤ 1 + C_m := by nlinarith only [h4r, hCm]
    linarith only [hnb, h1, h2]
  have h2p : 2 * Real.pi * |(d_w w : ℝ)| ≤ 4 * C_ph + 1 + C_m := by
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    have habs_eq : |2 * Real.pi * (d_w w : ℝ)| = 2 * Real.pi * |(d_w w : ℝ)| := by
      rw [abs_mul, abs_of_pos h2pi_pos]
    rw [← habs_eq, hsq]
    linarith only [abs_add_le (sqBd W (w.re - ρ) (w.im - ρ) (w.re + ρ) (w.im + ρ))
      (rectB W (w.re - ρ) (w.im - ρ) (w.re + ρ) (w.im + ρ)), hsb_bd, hrect_bd]
  dsimp only [D_max]; rw [le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos), mul_comm]; exact h2p

private lemma mv1_ann_card (δx δy : ℝ) (S : Finset (ℤ × ℤ)) (r₁ r₂ : ℝ)
  (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hsub : ∀ p ∈ S, ∀ w ∈ {w : ℂ | δx + (p.1 : ℝ) < w.re ∧ w.re < δx + (p.1 : ℝ) + 1 ∧
      δy + (p.2 : ℝ) < w.im ∧ w.im < δy + (p.2 : ℝ) + 1}, r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂) :
  (S.card : ℝ) ≤ Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
  let xL : ℤ → ℝ := fun i => δx + (i : ℝ)
  let yL : ℤ → ℝ := fun j => δy + (j : ℝ)
  let sqOpen : ℤ × ℤ → Set ℂ := fun p => {w : ℂ | xL p.1 < w.re ∧ w.re < xL p.1 + 1 ∧ yL p.2 < w.im ∧ w.im < yL p.2 + 1}
  have hdisj : Set.PairwiseDisjoint (S : Set (ℤ × ℤ)) sqOpen := by
    intro p _ q _ hne
    refine Set.disjoint_left.mpr fun w hwp hwq => hne ?_
    have h1 : p.1 = q.1 := by
      have hp' : Int.floor (w.re - δx) = p.1 := Int.floor_eq_iff.mpr ⟨by linarith only [hwp.1], by linarith only [hwp.2.1]⟩
      have hq' : Int.floor (w.re - δx) = q.1 := Int.floor_eq_iff.mpr ⟨by linarith only [hwq.1], by linarith only [hwq.2.1]⟩
      omega
    have h2 : p.2 = q.2 := by
      have hp' : Int.floor (w.im - δy) = p.2 := Int.floor_eq_iff.mpr ⟨by linarith only [hwp.2.2.1], by linarith only [hwp.2.2.2]⟩
      have hq' : Int.floor (w.im - δy) = q.2 := Int.floor_eq_iff.mpr ⟨by linarith only [hwq.2.2.1], by linarith only [hwq.2.2.2]⟩
      omega
    exact Prod.ext h1 h2
  have hvol_sq : ∀ p : ℤ × ℤ, volume (sqOpen p) = 1 := fun p => by
    have hpre : sqOpen p = Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioo (xL p.1) (xL p.1 + 1) ×ˢ Set.Ioo (yL p.2) (yL p.2 + 1)) := by
      ext w; simp [sqOpen, Complex.measurableEquivRealProd, and_assoc]
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
          ((measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet)]
    change (volume.prod volume) (Set.Ioo (xL p.1) (xL p.1 + 1) ×ˢ Set.Ioo (yL p.2) (yL p.2 + 1)) = 1
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    simp only [add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  have hmeas : ∀ p : ℤ × ℤ, MeasurableSet (sqOpen p) := fun p =>
    (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
     (isOpen_lt Complex.continuous_im continuous_const))) |>.measurableSet
  have hu_sub : ⋃ p ∈ S, sqOpen p ⊆ Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁ := by
    intro w hw; obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp hw
    have ⟨h1, h2⟩ := hsub p hp w hwp
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h2,
           by simpa [Metric.mem_ball, dist_zero_right, not_lt] using h1⟩
  have hv_le := measure_mono (μ := volume) hu_sub
  rw [measure_biUnion_finset hdisj (fun p _ => hmeas p)] at hv_le
  simp_rw [hvol_sq, Finset.sum_const, nsmul_eq_mul, mul_one] at hv_le
  have hdiff_v : volume (Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁) =
      ENNReal.ofReal (Real.pi * (r₂ ^ 2 - r₁ ^ 2)) := by
    have hsub_b : Metric.ball (0 : ℂ) r₁ ⊆ Metric.closedBall (0 : ℂ) r₂ :=
      Set.Subset.trans (Metric.ball_subset_ball h12) Metric.ball_subset_closedBall
    rw [measure_sdiff hsub_b measurableSet_ball.nullMeasurableSet
          (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top),
        Complex.volume_closedBall, Complex.volume_ball]
    rw [show (ENNReal.ofReal r₂) ^ 2 * (NNReal.pi : ENNReal) = ENNReal.ofReal (Real.pi * r₂ ^ 2) by
          rw [← ENNReal.ofReal_pow (by linarith), show (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi by
            rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl,
            ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm],
        show (ENNReal.ofReal r₁) ^ 2 * (NNReal.pi : ENNReal) = ENNReal.ofReal (Real.pi * r₁ ^ 2) by
          rw [← ENNReal.ofReal_pow hr₁, show (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi by
            rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl,
            ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm],
        ← ENNReal.ofReal_sub _ (by positivity)]
    ring_nf
  rw [hdiff_v] at hv_le
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv_le
  simpa [ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (by nlinarith : 0 ≤ r₂ ^ 2 - r₁ ^ 2))] using h1

open scoped Classical in
private lemma mv1_miss_bd {W : Field} {R D_max δx δy : ℝ} {M_c : ℕ} {N : ℤ}
    (hR : 0 < R) (hDmax_nn : 0 ≤ D_max)
    (hδx0 : 0 ≤ δx) (hδx1 : δx < 1) (hδy0 : 0 ≤ δy) (hδy1 : δy < 1)
    (hR4 : R ≤ (N : ℝ) - 4)
    {Zbig A' Z_grid : Finset ℂ}
    (hZbig_iff : ∀ w, w ∈ Zbig ↔ w ∈ Metric.closedBall (0 : ℂ) (R + 3) ∧ W.1 w = 0)
    (hunit_fin : ∀ w₀ ∈ Metric.closedBall (0 : ℂ) (R + 4),
      ∃ F : Finset ℂ, (∀ w : ℂ, w ∈ F ↔ w ∈ Metric.closedBall w₀ 1 ∧ W.1 w = 0) ∧ F.card ≤ M_c)
    {d_w : ℂ → ℤ}
    (hd_bd : ∀ w ∈ Metric.ball (0 : ℂ) (R + 1), |(d_w w : ℝ)| ≤ D_max)
    (hA'_sub : ∀ w ∈ A', w ∈ Zbig ∧ w ∈ Metric.ball (0 : ℂ) R)
    (hcov_grid : ∀ w ∈ Zbig, ‖w‖ < R - Real.sqrt 2 → w ∈ Z_grid) :
    |2 * Real.pi * ∑ w ∈ A' \ Z_grid, (d_w w : ℝ)| ≤
      32 * Real.pi ^ 2 * (M_c : ℝ) * D_max * (1 + R) := by
  classical
  let gridPts : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  let xL : ℤ → ℝ := fun i => δx + (i : ℝ)
  let yL : ℤ → ℝ := fun j => δy + (j : ℝ)
  let sqSet : ℤ × ℤ → Set ℂ := fun p => {w : ℂ | xL p.1 ≤ w.re ∧ w.re ≤ xL p.1 + 1 ∧ yL p.2 ≤ w.im ∧ w.im ≤ yL p.2 + 1}
  let sqOpen : ℤ × ℤ → Set ℂ := fun p => {w : ℂ | xL p.1 < w.re ∧ w.re < xL p.1 + 1 ∧ yL p.2 < w.im ∧ w.im < yL p.2 + 1}
  let Zsq : ℤ × ℤ → Finset ℂ := fun p => Zbig.filter fun w => w ∈ sqSet p
  let G_miss : Finset (ℤ × ℤ) := gridPts.filter fun p =>
    (sqSet p ∩ (Metric.ball (0 : ℂ) R \ Metric.ball (0 : ℂ) (R - Real.sqrt 2))).Nonempty
  have hmiss_cov : A' \ Z_grid ⊆ G_miss.biUnion Zsq := fun w hw => by
    obtain ⟨hwA, hwnG⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwZ, hwb⟩ := hA'_sub w hwA
    have hge : R - Real.sqrt 2 ≤ ‖w‖ := by
      by_contra hlt; push Not at hlt
      exact hwnG (hcov_grid w hwZ hlt)
    set p : ℤ × ℤ := (Int.floor (w.re - δx), Int.floor (w.im - δy))
    have hwp : w ∈ sqSet p :=
      ⟨by dsimp only [xL, p]; linarith only [Int.floor_le (w.re - δx)],
       by dsimp only [xL, p]; linarith only [Int.lt_floor_add_one (w.re - δx)],
       by dsimp only [yL, p]; linarith only [Int.floor_le (w.im - δy)],
       by dsimp only [yL, p]; linarith only [Int.lt_floor_add_one (w.im - δy)]⟩
    have hwR : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hwb
    have h1 : |w.re| < R := lt_of_le_of_lt (Complex.abs_re_le_norm w) hwR
    have h2 : |w.im| < R := lt_of_le_of_lt (Complex.abs_im_le_norm w) hwR
    have ⟨h1l, h1u⟩ := abs_lt.mp h1
    have ⟨h2l, h2u⟩ := abs_lt.mp h2
    have hwp' : xL p.1 ≤ w.re ∧ w.re ≤ xL p.1 + 1 ∧ yL p.2 ≤ w.im ∧ w.im ≤ yL p.2 + 1 := hwp
    dsimp only [xL, yL] at hwp'
    have hp1l : -N ≤ p.1 := by
      have : ((-N : ℤ) : ℝ) ≤ (p.1 : ℝ) := by push_cast; linarith only [hwp'.2.1, h1l, hδx1, hR4]
      exact Int.cast_le.mp this
    have hp1u : p.1 ≤ N := by
      have : (p.1 : ℝ) ≤ (N : ℝ) := by linarith only [hwp'.1, h1u, hδx0, hR4]
      exact Int.cast_le.mp this
    have hp2l : -N ≤ p.2 := by
      have : ((-N : ℤ) : ℝ) ≤ (p.2 : ℝ) := by push_cast; linarith only [hwp'.2.2.2, h2l, hδy1, hR4]
      exact Int.cast_le.mp this
    have hp2u : p.2 ≤ N := by
      have : (p.2 : ℝ) ≤ (N : ℝ) := by linarith only [hwp'.2.2.1, h2u, hδy0, hR4]
      exact Int.cast_le.mp this
    have hp_grid : p ∈ gridPts :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1l, hp1u⟩, Finset.mem_Icc.mpr ⟨hp2l, hp2u⟩⟩
    have hge_n : w ∉ Metric.ball (0 : ℂ) (R - Real.sqrt 2) := by
      intro hm; rw [Metric.mem_ball, dist_zero_right] at hm; linarith only [hm, hge]
    exact Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_filter.mpr ⟨hp_grid, ⟨w, hwp, hwb, hge_n⟩⟩,
      Finset.mem_filter.mpr ⟨hwZ, hwp⟩⟩
  have hGm_card : (G_miss.card : ℝ) ≤ 16 * Real.pi * (1 + R) := by
    let r₁ : ℝ := max (R - 2 * Real.sqrt 2) 0
    let r₂ : ℝ := R + Real.sqrt 2
    have hsub_ann : ∀ p ∈ G_miss, ∀ w ∈ sqOpen p, r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂ := fun p hp w hw => by
      obtain ⟨_, y, hyp, hy_hi, hy_lo⟩ := Finset.mem_filter.mp hp
      rw [Metric.mem_ball, dist_zero_right] at hy_hi
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hy_lo
      have hyp' : xL p.1 ≤ y.re ∧ y.re ≤ xL p.1 + 1 ∧ yL p.2 ≤ y.im ∧ y.im ≤ yL p.2 + 1 := hyp
      have hw' : xL p.1 < w.re ∧ w.re < xL p.1 + 1 ∧ yL p.2 < w.im ∧ w.im < yL p.2 + 1 := hw
      have hdx : |w.re - y.re| ≤ 1 := abs_le.mpr ⟨by linarith only [hyp'.2.1, hw'.1], by linarith only [hyp'.1, hw'.2.1]⟩
      have hdy : |w.im - y.im| ≤ 1 := abs_le.mpr ⟨by linarith only [hyp'.2.2.2, hw'.2.2.1], by linarith only [hyp'.2.2.1, hw'.2.2.2]⟩
      have hdx2 : (w.re - y.re) ^ 2 ≤ 1 := by
        have := sq_le_sq.mpr (by rwa [abs_one] : |w.re - y.re| ≤ |(1 : ℝ)|); linarith only [this]
      have hdy2 : (w.im - y.im) ^ 2 ≤ 1 := by
        have := sq_le_sq.mpr (by rwa [abs_one] : |w.im - y.im| ≤ |(1 : ℝ)|); linarith only [this]
      have hdn : ‖w - y‖ ≤ Real.sqrt 2 := by
        have hns : ‖w - y‖ ^ 2 = (w.re - y.re) ^ 2 + (w.im - y.im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith only [hns, hdx2, hdy2])
      have htri1 : ‖y‖ ≤ ‖w‖ + ‖w - y‖ := by
        have h := norm_add_le w (y - w)
        rwa [show w + (y - w) = y by ring, norm_sub_rev] at h
      have htri2 : ‖w‖ ≤ ‖y‖ + ‖w - y‖ := by
        have h := norm_add_le y (w - y)
        rwa [show y + (w - y) = w by ring] at h
      exact ⟨max_le (by linarith only [htri1, hdn, hy_lo]) (norm_nonneg w),
             by linarith only [htri2, hdn, hy_hi]⟩
    have hc := mv1_ann_card δx δy G_miss r₁ r₂ (le_max_right _ _)
      (max_le (by linarith only [Real.sqrt_nonneg 2]) (by linarith only [hR, Real.sqrt_nonneg 2]))
      hsub_ann
    have hsq2_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsq2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith only [hsq2_eq, Real.sqrt_nonneg 2]
    have hdiff : r₂ ^ 2 - r₁ ^ 2 ≤ 16 * (1 + R) := by
      by_cases hle : R ≤ 2 * Real.sqrt 2
      · have hr1_nn : 0 ≤ r₁ ^ 2 := sq_nonneg _
        have hR2_le : R ^ 2 ≤ 2 * Real.sqrt 2 * R := by nlinarith only [hle, hR]
        have hr2_sq : r₂ ^ 2 = R ^ 2 + 2 * Real.sqrt 2 * R + Real.sqrt 2 ^ 2 := by dsimp only [r₂]; ring
        rw [hsq2_eq] at hr2_sq
        nlinarith only [hr1_nn, hr2_sq, hR2_le, hsq2_le2, hR]
      · push Not at hle
        have hr1_eq : r₁ = R - 2 * Real.sqrt 2 := max_eq_left (by linarith only [hle])
        rw [hr1_eq]
        have halg : r₂ ^ 2 - (R - 2 * Real.sqrt 2) ^ 2 = 6 * Real.sqrt 2 * R - 3 * Real.sqrt 2 ^ 2 := by
          dsimp only [r₂]; ring
        rw [halg, hsq2_eq]
        nlinarith only [hsq2_le2, hR]
    calc (G_miss.card : ℝ) ≤ Real.pi * (r₂ ^ 2 - r₁ ^ 2) := hc
      _ ≤ Real.pi * (16 * (1 + R)) := mul_le_mul_of_nonneg_left hdiff Real.pi_pos.le
      _ = 16 * Real.pi * (1 + R) := by ring
  have hZsq_card : ∀ p ∈ G_miss, (Zsq p).card ≤ M_c := fun p hp => by
    obtain ⟨_, y, hyp, hy_hi, _⟩ := Finset.mem_filter.mp hp
    let c_p : ℂ := ((xL p.1 + 1 / 2 : ℝ) : ℂ) + ((yL p.2 + 1 / 2 : ℝ) : ℂ) * Complex.I
    have hcp_b : c_p ∈ Metric.closedBall (0 : ℂ) (R + 4) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hy_n : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy_hi
      have hyp' : xL p.1 ≤ y.re ∧ y.re ≤ xL p.1 + 1 ∧ yL p.2 ≤ y.im ∧ y.im ≤ yL p.2 + 1 := hyp
      have hdn : ‖c_p - y‖ ≤ 1 := by
        have hns : ‖c_p - y‖ ^ 2 = (xL p.1 + 1 / 2 - y.re) ^ 2 + (yL p.2 + 1 / 2 - y.im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [c_p, sq]
        have hx2 : (xL p.1 + 1 / 2 - y.re) ^ 2 ≤ 1 / 4 := by
          nlinarith only [hyp'.1, hyp'.2.1]
        have hy2 : (yL p.2 + 1 / 2 - y.im) ^ 2 ≤ 1 / 4 := by
          nlinarith only [hyp'.2.2.1, hyp'.2.2.2]
        nlinarith only [hns, hx2, hy2, norm_nonneg (c_p - y)]
      have htri : ‖c_p‖ ≤ ‖y‖ + ‖c_p - y‖ := by
        have h := norm_add_le y (c_p - y)
        rwa [show y + (c_p - y) = c_p by ring] at h
      linarith only [htri, hy_n, hdn]
    obtain ⟨F, hF, hFc⟩ := hunit_fin c_p hcp_b
    refine (Finset.card_le_card fun w hw => ?_).trans hFc
    obtain ⟨hwZ, hwp⟩ := Finset.mem_filter.mp hw
    refine (hF w).mpr ⟨?_, ((hZbig_iff w).mp hwZ).2⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hwp' : xL p.1 ≤ w.re ∧ w.re ≤ xL p.1 + 1 ∧ yL p.2 ≤ w.im ∧ w.im ≤ yL p.2 + 1 := hwp
    have hns : ‖w - c_p‖ ^ 2 = (w.re - (xL p.1 + 1 / 2)) ^ 2 + (w.im - (yL p.2 + 1 / 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [c_p, sq]
    have hx2 : (w.re - (xL p.1 + 1 / 2)) ^ 2 ≤ 1 / 4 := by
      nlinarith only [hwp'.1, hwp'.2.1]
    have hy2 : (w.im - (yL p.2 + 1 / 2)) ^ 2 ≤ 1 / 4 := by
      nlinarith only [hwp'.2.2.1, hwp'.2.2.2]
    nlinarith only [hns, hx2, hy2, norm_nonneg (w - c_p)]
  have hcard_miss : ((A' \ Z_grid).card : ℝ) ≤ 16 * Real.pi * (M_c : ℝ) * (1 + R) := by
    have h1 : (A' \ Z_grid).card ≤ ∑ p ∈ G_miss, (Zsq p).card :=
      (Finset.card_le_card hmiss_cov).trans Finset.card_biUnion_le
    have h2 : (∑ p ∈ G_miss, (Zsq p).card) ≤ G_miss.card * M_c :=
      (Finset.sum_le_sum hZsq_card).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have h3 : ((A' \ Z_grid).card : ℝ) ≤ (G_miss.card : ℝ) * (M_c : ℝ) := by exact_mod_cast h1.trans h2
    calc _ ≤ (G_miss.card : ℝ) * (M_c : ℝ) := h3
      _ ≤ (16 * Real.pi * (1 + R)) * (M_c : ℝ) := mul_le_mul_of_nonneg_right hGm_card (Nat.cast_nonneg _)
      _ = 16 * Real.pi * (M_c : ℝ) * (1 + R) := by ring
  have hsum_m : |∑ w ∈ A' \ Z_grid, (d_w w : ℝ)| ≤ ((A' \ Z_grid).card : ℝ) * D_max :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw =>
      hd_bd w (Metric.ball_subset_ball (by linarith : R ≤ R + 1) (hA'_sub w (Finset.mem_sdiff.mp hw).1).2))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  calc 2 * Real.pi * |∑ w ∈ A' \ Z_grid, (d_w w : ℝ)|
      ≤ 2 * Real.pi * (((A' \ Z_grid).card : ℝ) * D_max) :=
        mul_le_mul_of_nonneg_left hsum_m (mul_pos (by norm_num) Real.pi_pos).le
    _ ≤ 2 * Real.pi * ((16 * Real.pi * (M_c : ℝ) * (1 + R)) * D_max) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_miss hDmax_nn)
          (mul_pos (by norm_num) Real.pi_pos).le
    _ = 32 * Real.pi ^ 2 * (M_c : ℝ) * D_max * (1 + R) := by ring

private lemma mv1_rect_sub_one_le {W : Field} (hW_ok : okS W)
    {x₀ y₀ R C_m h : ℝ}
    (hB_bd : ∀ w ∈ Metric.ball (0 : ℂ) (R + 9), |B W w - 1| ≤ C_m / h)
    (hsub : ∀ w : ℂ, x₀ ≤ w.re ∧ w.re ≤ x₀ + 1 ∧ y₀ ≤ w.im ∧ w.im ≤ y₀ + 1 →
      w ∈ Metric.ball (0 : ℂ) R) :
    |rectB W x₀ y₀ (x₀ + 1) (y₀ + 1) - 1| ≤ C_m / h := by
  have hBc : Continuous (fun q : ℝ × ℝ => B W ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) :=
    (contDiff_B hW_ok).continuous.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hsub_gen : ∀ (f : ℝ → ℝ → ℝ), Continuous (Function.uncurry f) →
      (∫ x in x₀..(x₀ + 1), ∫ y in y₀..(y₀ + 1), f x y) - 1 =
      ∫ x in x₀..(x₀ + 1), ∫ y in y₀..(y₀ + 1), (f x y - 1) := fun f hf => by
    have hix : Continuous (fun x : ℝ => ∫ y in y₀..(y₀ + 1), f x y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf y₀ (y₀ + 1)
    have h1x : (∫ _x in x₀..(x₀ + 1), (1 : ℝ)) = 1 := by simp
    have h1y : (∫ _y in y₀..(y₀ + 1), (1 : ℝ)) = 1 := by simp
    have hsub_x := intervalIntegral.integral_sub
      (μ := volume) (a := x₀) (b := x₀ + 1)
      (hix.intervalIntegrable (μ := volume) x₀ (x₀ + 1))
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    rw [h1x] at hsub_x
    rw [← hsub_x]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hiy : Continuous (fun y : ℝ => f x y) := hf.comp (continuous_const.prodMk continuous_id)
    have hsub_y := intervalIntegral.integral_sub
      (μ := volume) (a := y₀) (b := y₀ + 1)
      (hiy.intervalIntegrable (μ := volume) y₀ (y₀ + 1))
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    rw [h1y] at hsub_y
    exact hsub_y.symm
  have hsub_eq : rectB W x₀ y₀ (x₀ + 1) (y₀ + 1) - 1 =
      ∫ x in x₀..(x₀ + 1), ∫ y in y₀..(y₀ + 1), (B W ((x : ℂ) + (y : ℂ) * Complex.I) - 1) :=
    hsub_gen (fun x y => B W ((x : ℂ) + (y : ℂ) * Complex.I)) hBc
  rw [hsub_eq]
  have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := x₀ + 1)
    (f := fun x : ℝ => ∫ y in y₀..(y₀ + 1), (B W ((x : ℂ) + (y : ℂ) * Complex.I) - 1))
    (C := C_m / h) fun x hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hnb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := y₀) (b := y₀ + 1)
        (f := fun y : ℝ => B W ((x : ℂ) + (y : ℂ) * Complex.I) - 1)
        (C := C_m / h) fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy
          have hw_sq : x₀ ≤ ((x : ℂ) + (y : ℂ) * Complex.I).re ∧
              ((x : ℂ) + (y : ℂ) * Complex.I).re ≤ x₀ + 1 ∧
              y₀ ≤ ((x : ℂ) + (y : ℂ) * Complex.I).im ∧
              ((x : ℂ) + (y : ℂ) * Complex.I).im ≤ y₀ + 1 := by
            simpa using ⟨hx.1.le, hx.2, hy.1.le, hy.2⟩
          have hm : (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) (R + 9) :=
            Metric.ball_subset_ball (by linarith : R ≤ R + 9) (hsub _ hw_sq)
          simpa [Real.norm_eq_abs] using hB_bd _ hm
      simpa [Real.norm_eq_abs] using hnb2
  simpa [Real.norm_eq_abs] using hnb

open scoped Classical in
private lemma mv1_grid_sum_bound {W : Field} (hW_ok : okS W)
    {R C_ph C_m h M_Ω : ℝ} {M_c : ℕ}
    (hR : 0 < R) (hCph : 0 < C_ph) (hCm : 0 < C_m) (_hMΩ_nn : 0 ≤ M_Ω)
    (hh_pos : 0 < h) (hRh : R / Real.sqrt h ≤ 2 * M_Ω)
    (hB_bd : ∀ w ∈ Metric.ball (0 : ℂ) (R + 9), |B W w - 1| ≤ C_m / h)
    (hseg_bd : ∀ (w₀ v : ℂ) (L : ℝ), w₀ ∈ Metric.closedBall (0 : ℂ) (R + 2) →
      ‖v‖ = 1 → 0 ≤ L → L ≤ 1 → (∀ t ∈ Set.Icc (0 : ℝ) L, W.1 (w₀ + (t : ℂ) * v) ≠ 0) →
      |∫ t in (0 : ℝ)..L, segForm W w₀ v t| ≤ C_ph)
    {Zbig : Finset ℂ}
    (hZbig_iff : ∀ w, w ∈ Zbig ↔ w ∈ Metric.closedBall (0 : ℂ) (R + 3) ∧ W.1 w = 0)
    (hunit_fin : ∀ w₀ ∈ Metric.closedBall (0 : ℂ) (R + 4),
      ∃ F : Finset ℂ, (∀ w : ℂ, w ∈ F ↔ w ∈ Metric.closedBall w₀ 1 ∧ W.1 w = 0) ∧ F.card ≤ M_c)
    {d_w : ℂ → ℤ}
    (hd_w_eq : ∀ w ∈ Metric.ball (0 : ℂ) (R + 2),
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
        (∀ y : ℂ, 0 < dist y w → dist y w ≤ r → W.1 y ≠ 0) ∧
        ∀ t ∈ Set.Ioo 0 r, windingNum W.1 w t = (d_w w : ℝ))
    (hd_bd : ∀ w ∈ Metric.ball (0 : ℂ) (R + 1), |(d_w w : ℝ)| ≤ (4 * C_ph + 1 + C_m) / (2 * Real.pi)) :
    let D_max : ℝ := (4 * C_ph + 1 + C_m) / (2 * Real.pi)
    let A' : Finset ℂ := Zbig.filter fun w => w ∈ Metric.ball (0 : ℂ) R
    |2 * Real.pi * ∑ w ∈ A', (d_w w : ℝ) - Real.pi * R ^ 2| ≤
      (24 * Real.pi * C_ph + 2 * Real.sqrt 2 * Real.pi + 4 * Real.pi * M_Ω ^ 2 * C_m +
        32 * Real.pi ^ 2 * (M_c : ℝ) * D_max + 1) * (1 + R) := by
  classical
  intro D_max A'
  set N : ℤ := (Nat.ceil (R + 4) : ℤ)
  let gridPts : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  -- 4. Pick a unit-grid shift `δ ∈ [0, 1)²` avoiding all points of `Zbig`
  have hshift_ex : ∃ δx δy : ℝ, 0 ≤ δx ∧ δx < 1 ∧ 0 ≤ δy ∧ δy < 1 ∧
      (∀ w ∈ Zbig, ∀ k : ℤ, w.re ≠ δx + (k : ℝ)) ∧
      (∀ w ∈ Zbig, ∀ k : ℤ, w.im ≠ δy + (k : ℝ)) := by
    let badX : Finset ℝ := Zbig.image (fun w => w.re - (Int.floor w.re : ℝ))
    let badY : Finset ℝ := Zbig.image (fun w => w.im - (Int.floor w.im : ℝ))
    have hpick : ∀ S : Finset ℝ, ∃ t ∈ Set.Ico (0 : ℝ) 1, t ∉ S := fun S =>
      Set.Infinite.exists_notMem_finset (Set.Ico_infinite (by norm_num : (0 : ℝ) < 1)) S
    obtain ⟨δx, ⟨hδx0, hδx1⟩, hδxn⟩ := hpick badX
    obtain ⟨δy, ⟨hδy0, hδy1⟩, hδyn⟩ := hpick badY
    refine ⟨δx, δy, hδx0, hδx1, hδy0, hδy1, fun w hw k heq => hδxn ?_, fun w hw k heq => hδyn ?_⟩
    · refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
      have hf : Int.floor w.re = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hf]; linarith
    · refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
      have hf : Int.floor w.im = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hf]; linarith
  obtain ⟨δx, δy, hδx0, hδx1, hδy0, hδy1, havoid_x, havoid_y⟩ := hshift_ex
  -- Define unit squares `sq p = [δx + p.1, δx + p.1 + 1] × [δy + p.2, δy + p.2 + 1]`
  let xL : ℤ → ℝ := fun i => δx + (i : ℝ)
  let yL : ℤ → ℝ := fun j => δy + (j : ℝ)
  let sqSet : ℤ × ℤ → Set ℂ := fun p => {w : ℂ | xL p.1 ≤ w.re ∧ w.re ≤ xL p.1 + 1 ∧ yL p.2 ≤ w.im ∧ w.im ≤ yL p.2 + 1}
  let sqOpen : ℤ × ℤ → Set ℂ := fun p => {w : ℂ | xL p.1 < w.re ∧ w.re < xL p.1 + 1 ∧ yL p.2 < w.im ∧ w.im < yL p.2 + 1}
  let G_in : Finset (ℤ × ℤ) := gridPts.filter fun p => sqSet p ⊆ Metric.ball (0 : ℂ) R
  -- Every `w ∈ ball 0 (R - √2)` lies in `sqOpen p` or on grid line inside `sqSet p` for some `p ∈ G_in`
  have hcov_in : ∀ w : ℂ, ‖w‖ < R - Real.sqrt 2 → ∃ p ∈ G_in, w ∈ sqSet p := by
    intro w hw
    set p : ℤ × ℤ := (Int.floor (w.re - δx), Int.floor (w.im - δy))
    have hwp : w ∈ sqSet p :=
      ⟨by dsimp [xL, p]; linarith [Int.floor_le (w.re - δx)],
       by dsimp [xL, p]; linarith [Int.lt_floor_add_one (w.re - δx)],
       by dsimp [yL, p]; linarith [Int.floor_le (w.im - δy)],
       by dsimp [yL, p]; linarith [Int.lt_floor_add_one (w.im - δy)]⟩
    have hsub : sqSet p ⊆ Metric.ball (0 : ℂ) R := fun y hy => by
      rw [Metric.mem_ball, dist_zero_right]
      have hdx : |y.re - w.re| ≤ 1 := abs_le.mpr ⟨by linarith [hwp.2.1, hy.1], by linarith [hwp.1, hy.2.1]⟩
      have hdy : |y.im - w.im| ≤ 1 := abs_le.mpr ⟨by linarith [hwp.2.2.2, hy.2.2.1], by linarith [hwp.2.2.1, hy.2.2.2]⟩
      have hdn : ‖y - w‖ ≤ Real.sqrt 2 := by
        have hns : ‖y - w‖ ^ 2 = (y.re - w.re) ^ 2 + (y.im - w.im) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        have hx2 : (y.re - w.re) ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (abs_nonneg _) hdx 2; rwa [sq_abs, one_pow] at this
        have hy2 : (y.im - w.im) ^ 2 ≤ 1 := by have := pow_le_pow_left₀ (abs_nonneg _) hdy 2; rwa [sq_abs, one_pow] at this
        have hle : (y.re - w.re) ^ 2 + (y.im - w.im) ^ 2 ≤ 2 := by linarith only [hx2, hy2]
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)
      calc ‖y‖ = ‖w + (y - w)‖ := by congr 1; ring
        _ ≤ ‖w‖ + ‖y - w‖ := norm_add_le _ _
        _ < R := by linarith
    have hp_grid : p ∈ gridPts := by
      have hR4 : R ≤ (N : ℝ) - 4 := by
        have hceil : R + 4 ≤ (N : ℝ) := by dsimp only [N]; exact_mod_cast Nat.le_ceil (R + 4)
        linarith only [hceil]
      have h1 : |w.re| < R := lt_of_le_of_lt (Complex.abs_re_le_norm w) (by linarith only [hw, Real.sqrt_nonneg 2])
      have h2 : |w.im| < R := lt_of_le_of_lt (Complex.abs_im_le_norm w) (by linarith only [hw, Real.sqrt_nonneg 2])
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · have : (-N : ℝ) ≤ (p.1 : ℝ) := by linarith only [hR4, (abs_lt.mp h1).1, hwp.2.1, hδx1]
        exact_mod_cast this
      · have : (p.1 : ℝ) ≤ (N : ℝ) := by linarith only [hR4, (abs_lt.mp h1).2, hwp.1, hδx0]
        exact_mod_cast this
      · have : (-N : ℝ) ≤ (p.2 : ℝ) := by linarith only [hR4, (abs_lt.mp h2).1, hwp.2.2.2, hδy1]
        exact_mod_cast this
      · have : (p.2 : ℝ) ≤ (N : ℝ) := by linarith only [hR4, (abs_lt.mp h2).2, hwp.2.2.1, hδy0]
        exact_mod_cast this
    exact ⟨p, Finset.mem_filter.mpr ⟨hp_grid, hsub⟩, hwp⟩
  -- Apply `rect_winding_sum` to every square `p ∈ G_in` and sum!
  let Zsq : ℤ × ℤ → Finset ℂ := fun p => Zbig.filter fun w => w ∈ sqSet p
  have hsq_eq : ∀ p ∈ G_in,
      2 * Real.pi * ∑ w ∈ Zsq p, (d_w w : ℝ) =
        sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1) +
        rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1) := by
    intro p hp
    have hsub := (Finset.mem_filter.mp hp).2
    refine rect_winding_sum hW_ok (by linarith) (by linarith) (fun w hw => ?_) (fun x hx y hy hz => ?_)
      (fun w hw => ?_)
    · obtain ⟨hwZ, hws⟩ := Finset.mem_filter.mp hw
      have hne1 : w.re ≠ xL p.1 := havoid_x w hwZ p.1
      have hne2 : w.re ≠ xL p.1 + 1 := by
        simpa [xL, add_assoc, add_comm, add_left_comm] using havoid_x w hwZ (p.1 + 1)
      have hne3 : w.im ≠ yL p.2 := havoid_y w hwZ p.2
      have hne4 : w.im ≠ yL p.2 + 1 := by
        simpa [yL, add_assoc, add_comm, add_left_comm] using havoid_y w hwZ (p.2 + 1)
      exact ⟨lt_of_le_of_ne hws.1 hne1.symm, lt_of_le_of_ne hws.2.1 hne2,
             lt_of_le_of_ne hws.2.2.1 hne3.symm, lt_of_le_of_ne hws.2.2.2 hne4⟩
    · have hm : (x : ℂ) + (y : ℂ) * Complex.I ∈ sqSet p := by simpa [sqSet] using ⟨hx.1, hx.2, hy.1, hy.2⟩
      have hb : (x : ℂ) + (y : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) (R + 3) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hsub hm))
      exact Finset.mem_filter.mpr ⟨(hZbig_iff _).mpr ⟨hb, hz⟩, hm⟩
    · obtain ⟨hwZ, hws⟩ := Finset.mem_filter.mp hw
      obtain ⟨r, hr, _, _, hwind⟩ := hd_w_eq w (Metric.ball_subset_ball (by linarith) (hsub hws))
      exact ⟨r, hr, hwind⟩
  -- Pairwise disjointness of `Zsq p` (since no zero lies on grid lines!)
  have hZsq_disj : Set.PairwiseDisjoint (G_in : Set (ℤ × ℤ)) Zsq := by
    intro p hp q hq hne
    refine Finset.disjoint_left.mpr fun w hwp hwq => hne ?_
    obtain ⟨hwZ, hp_m⟩ := Finset.mem_filter.mp hwp
    have hq_m := (Finset.mem_filter.mp hwq).2
    have h1 : p.1 = q.1 := by
      have hp' : Int.floor (w.re - δx) = p.1 := Int.floor_eq_iff.mpr
        ⟨by linarith only [hp_m.1],
         by have hne' := havoid_x w hwZ (p.1 + 1); push_cast at hne'
            have hlt : w.re < xL p.1 + 1 := lt_of_le_of_ne hp_m.2.1
              (fun heq => hne' (by dsimp only [xL] at heq; linarith only [heq]))
            dsimp only [xL] at hlt; linarith only [hlt]⟩
      have hq' : Int.floor (w.re - δx) = q.1 := Int.floor_eq_iff.mpr
        ⟨by linarith only [hq_m.1],
         by have hne' := havoid_x w hwZ (q.1 + 1); push_cast at hne'
            have hlt : w.re < xL q.1 + 1 := lt_of_le_of_ne hq_m.2.1
              (fun heq => hne' (by dsimp only [xL] at heq; linarith only [heq]))
            dsimp only [xL] at hlt; linarith only [hlt]⟩
      omega
    have h2 : p.2 = q.2 := by
      have hp' : Int.floor (w.im - δy) = p.2 := Int.floor_eq_iff.mpr
        ⟨by linarith only [hp_m.2.2.1],
         by have hne' := havoid_y w hwZ (p.2 + 1); push_cast at hne'
            have hlt : w.im < yL p.2 + 1 := lt_of_le_of_ne hp_m.2.2.2
              (fun heq => hne' (by dsimp only [yL] at heq; linarith only [heq]))
            dsimp only [yL] at hlt; linarith only [hlt]⟩
      have hq' : Int.floor (w.im - δy) = q.2 := Int.floor_eq_iff.mpr
        ⟨by linarith only [hq_m.2.2.1],
         by have hne' := havoid_y w hwZ (q.2 + 1); push_cast at hne'
            have hlt : w.im < yL q.2 + 1 := lt_of_le_of_ne hq_m.2.2.2
              (fun heq => hne' (by dsimp only [yL] at heq; linarith only [heq]))
            dsimp only [yL] at hlt; linarith only [hlt]⟩
      omega
    exact Prod.ext h1 h2
  let Z_grid : Finset ℂ := G_in.biUnion Zsq
  have hsum_grid : 2 * Real.pi * ∑ w ∈ Z_grid, (d_w w : ℝ) =
      (∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) +
      (∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) := by
    rw [Finset.sum_biUnion hZsq_disj, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsq_eq
  -- 5. Area helper: disjoint open unit squares in an annulus `r₁ ≤ ‖w‖ ≤ r₂` have count `≤ π (r₂² - r₁²)`
  have hann_card : ∀ (S : Finset (ℤ × ℤ)) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ ≤ r₂ →
      (∀ p ∈ S, ∀ w ∈ sqOpen p, r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂) →
      (S.card : ℝ) ≤ Real.pi * (r₂ ^ 2 - r₁ ^ 2) :=
    mv1_ann_card δx δy
  -- 6. Boundary edge cancellation and bound `|∑ sqBd| ≤ 24 π C_ph (1 + R)`
  let eB : ℤ × ℤ → ℝ := fun p => ∫ x in (xL p.1)..(xL p.1 + 1), formX W ((x : ℂ) + (yL p.2 : ℂ) * Complex.I)
  let eR : ℤ × ℤ → ℝ := fun p => ∫ y in (yL p.2)..(yL p.2 + 1), formY W (((xL p.1 + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)
  have hsq_expr : ∀ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1) =
      eB p + eR p - eB (p.1, p.2 + 1) - eR (p.1 - 1, p.2) := fun p _ => by
    unfold sqBd; dsimp [eB, eR]
    have h1 : yL (p.2 + 1) = yL p.2 + 1 := by dsimp [yL]; push_cast; ring
    have h2 : xL (p.1 - 1) + 1 = xL p.1 := by dsimp [xL]; push_cast; ring
    rw [h1, h2]
  have hcancel : ∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1) =
      (∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), eB p) +
      (∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), eR p) -
      (∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), eB (p.1, p.2 + 1)) -
      (∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∉ G_in), eR (p.1 - 1, p.2)) := by
    rw [Finset.sum_congr rfl hsq_expr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have htel_y : ∑ p ∈ G_in, eB p - ∑ p ∈ G_in, eB (p.1, p.2 + 1) =
        ∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), eB p -
        ∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), eB (p.1, p.2 + 1) := by
      have h1 : ∑ p ∈ G_in, eB p =
          ∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∈ G_in), eB p +
          ∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), eB p := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have h2 : ∑ p ∈ G_in, eB (p.1, p.2 + 1) =
          ∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∈ G_in), eB (p.1, p.2 + 1) +
          ∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), eB (p.1, p.2 + 1) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hbij : ∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∈ G_in), eB (p.1, p.2 + 1) =
          ∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∈ G_in), eB p :=
        Finset.sum_bij (fun p _ => (p.1, p.2 + 1))
          (fun p hp => by obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩)
          (fun p _ q _ h => by cases p; cases q; simp_all)
          (fun p hp => by obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp; exact ⟨(p.1, p.2 - 1), Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩, by simp⟩)
          (fun _ _ => rfl)
      linarith
    have htel_x : ∑ p ∈ G_in, eR p - ∑ p ∈ G_in, eR (p.1 - 1, p.2) =
        ∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), eR p -
        ∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∉ G_in), eR (p.1 - 1, p.2) := by
      have h1 : ∑ p ∈ G_in, eR p =
          ∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∈ G_in), eR p +
          ∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), eR p := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have h2 : ∑ p ∈ G_in, eR (p.1 - 1, p.2) =
          ∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∈ G_in), eR (p.1 - 1, p.2) +
          ∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∉ G_in), eR (p.1 - 1, p.2) := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hbij : ∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∈ G_in), eR (p.1 - 1, p.2) =
          ∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∈ G_in), eR p :=
        Finset.sum_bij (fun p _ => (p.1 - 1, p.2))
          (fun p hp => by obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩)
          (fun p _ q _ h => by cases p; cases q; simp_all)
          (fun p hp => by obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp; exact ⟨(p.1 + 1, p.2), Finset.mem_filter.mpr ⟨h2, by simpa using h1⟩, by simp⟩)
          (fun _ _ => rfl)
      linarith
    linarith
  have heB_bd : ∀ p ∈ G_in, |eB p| ≤ C_ph ∧ |eB (p.1, p.2 + 1)| ≤ C_ph := fun p hp => by
    have hsub := (Finset.mem_filter.mp hp).2
    have hside : ∀ j : ℤ, (j = p.2 ∨ j = p.2 + 1) →
        |∫ x in (xL p.1)..(xL p.1 + 1), formX W ((x : ℂ) + (yL j : ℂ) * Complex.I)| ≤ C_ph := fun j hj => by
      have heq : ∫ x in (xL p.1)..(xL p.1 + 1), formX W ((x : ℂ) + (yL j : ℂ) * Complex.I) =
          ∫ t in (0 : ℝ)..1, segForm W ((xL p.1 : ℂ) + (yL j : ℂ) * Complex.I) 1 t := by
        have h1 : ∀ t, segForm W ((xL p.1 : ℂ) + (yL j : ℂ) * Complex.I) 1 t =
            formX W (((xL p.1 + t : ℝ) : ℂ) + (yL j : ℂ) * Complex.I) := fun t => by
          rw [segForm_eq_forms hW_ok]; simp [mul_one, add_comm, add_left_comm]
        rw [intervalIntegral.integral_congr fun t _ => h1 t]
        simpa using (intervalIntegral.integral_comp_add_left
          (fun x : ℝ => formX W ((x : ℂ) + (yL j : ℂ) * Complex.I)) (xL p.1) (a := 0) (b := 1)).symm
      rw [heq]
      have hmem0 : ((xL p.1 : ℂ) + (yL j : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) (R + 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only []) (hsub (by
          rcases hj with rfl | rfl
          · exact ⟨by simp, by simp, by simp, by simp⟩
          · refine ⟨by simp, by simp, ?_, ?_⟩ <;> (simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, yL]; push_cast; linarith only []))))
      refine hseg_bd _ 1 1 hmem0 norm_one zero_le_one le_rfl fun t ht hz => ?_
      have hm : (xL p.1 : ℂ) + (yL j : ℂ) * Complex.I + (t : ℂ) * 1 ∈ sqSet p := by
        have hre_t : ((xL p.1 : ℂ) + (yL j : ℂ) * Complex.I + (t : ℂ) * 1).re = xL p.1 + t := by simp
        have him_t : ((xL p.1 : ℂ) + (yL j : ℂ) * Complex.I + (t : ℂ) * 1).im = yL j := by simp
        refine ⟨by linarith only [hre_t, ht.1], by linarith only [hre_t, ht.2], ?_, ?_⟩ <;>
          (rw [him_t]; rcases hj with rfl | rfl <;> (simp only [yL]; push_cast; linarith only []))
      have hZ := (hZbig_iff _).mpr ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only []) (hsub hm)), hz⟩
      exact havoid_y _ hZ j (by simp [yL])
    exact ⟨hside p.2 (Or.inl rfl), hside (p.2 + 1) (Or.inr rfl)⟩
  have heR_bd : ∀ p ∈ G_in, |eR p| ≤ C_ph ∧ |eR (p.1 - 1, p.2)| ≤ C_ph := fun p hp => by
    have hsub := (Finset.mem_filter.mp hp).2
    have hside : ∀ i : ℤ, (i = p.1 ∨ i = p.1 - 1) →
        |∫ y in (yL p.2)..(yL p.2 + 1), formY W (((xL i + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)| ≤ C_ph := fun i hi => by
      have heq : ∫ y in (yL p.2)..(yL p.2 + 1), formY W (((xL i + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          ∫ t in (0 : ℝ)..1, segForm W (((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I) Complex.I t := by
        have h1 : ∀ t, segForm W (((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I) Complex.I t =
            formY W (((xL i + 1 : ℝ) : ℂ) + ((yL p.2 + t : ℝ) : ℂ) * Complex.I) := fun t => by
          rw [segForm_eq_forms hW_ok]; simp [add_mul, add_assoc]
        rw [intervalIntegral.integral_congr fun t _ => h1 t]
        simpa using (intervalIntegral.integral_comp_add_left
          (fun y : ℝ => formY W (((xL i + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (yL p.2) (a := 0) (b := 1)).symm
      rw [heq]
      have hmem0 : (((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) (R + 2) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only []) (hsub (by
          have hre0 : (((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I).re = xL i + 1 := by simp
          have him0 : (((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I).im = yL p.2 := by simp
          refine ⟨?_, ?_, by linarith only [him0], by linarith only [him0]⟩ <;>
            (rw [hre0]; rcases hi with rfl | rfl <;> (simp only [xL]; push_cast; linarith only [])))))
      refine hseg_bd _ Complex.I 1 hmem0 Complex.norm_I zero_le_one le_rfl fun t ht hz => ?_
      have hm : ((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I + (t : ℂ) * Complex.I ∈ sqSet p := by
        have hre_t : (((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I + (t : ℂ) * Complex.I).re = xL i + 1 := by simp
        have him_t : (((xL i + 1 : ℝ) : ℂ) + (yL p.2 : ℂ) * Complex.I + (t : ℂ) * Complex.I).im = yL p.2 + t := by simp
        refine ⟨?_, ?_, by linarith only [him_t, ht.1], by linarith only [him_t, ht.2]⟩ <;>
          (rw [hre_t]; rcases hi with rfl | rfl <;> (simp only [xL]; push_cast; linarith only []))
      have hZ := (hZbig_iff _).mpr ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only []) (hsub hm)), hz⟩
      exact havoid_x _ hZ (i + 1) (by simp [xL]; ring)
    exact ⟨hside p.1 (Or.inl rfl), hside (p.1 - 1) (Or.inr rfl)⟩
  have hbdry_card : ∀ (dir : ℤ × ℤ), ‖(dir.1 : ℂ) + (dir.2 : ℂ) * Complex.I‖ = 1 →
      ((G_in.filter fun p => (p.1 + dir.1, p.2 + dir.2) ∉ G_in).card : ℝ) ≤ 6 * Real.pi * (1 + R) := by
    intro dir hdir
    set S := G_in.filter fun p => (p.1 + dir.1, p.2 + dir.2) ∉ G_in
    set r₁ := max (R - 3) 0
    have hsub : ∀ p ∈ S, ∀ w ∈ sqOpen p, r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ R := fun p hp w hw => by
      obtain ⟨hp_in, hnb_out⟩ := Finset.mem_filter.mp hp
      have hps := (Finset.mem_filter.mp hp_in).2
      have hhi : ‖w‖ ≤ R := by
        have hm' : w ∈ Metric.ball (0 : ℂ) R := hps ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
        rw [Metric.mem_ball, dist_zero_right] at hm'; exact hm'.le
      refine ⟨?_, hhi⟩
      have hlo_0 : 0 ≤ ‖w‖ := norm_nonneg w
      by_cases hR3 : R - 3 ≤ 0
      · exact max_le (hR3.trans hlo_0) hlo_0
      · push Not at hR3
        have hnb_not : ¬ sqSet (p.1 + dir.1, p.2 + dir.2) ⊆ Metric.ball (0 : ℂ) R := fun hsub_q => by
          apply hnb_out; refine Finset.mem_filter.mpr ⟨?_, hsub_q⟩
          have hy_mem : ((xL (p.1 + dir.1) : ℂ) + (yL (p.2 + dir.2) : ℂ) * Complex.I) ∈ sqSet (p.1 + dir.1, p.2 + dir.2) := by
            have hre_y : ((xL (p.1 + dir.1) : ℂ) + (yL (p.2 + dir.2) : ℂ) * Complex.I).re = xL (p.1 + dir.1) := by simp
            have him_y : ((xL (p.1 + dir.1) : ℂ) + (yL (p.2 + dir.2) : ℂ) * Complex.I).im = yL (p.2 + dir.2) := by simp
            exact ⟨by linarith only [hre_y], by linarith only [hre_y], by linarith only [him_y], by linarith only [him_y]⟩
          have hy_n : ‖(xL (p.1 + dir.1) : ℂ) + (yL (p.2 + dir.2) : ℂ) * Complex.I‖ < R := by
            simpa [Metric.mem_ball, dist_zero_right] using hsub_q hy_mem
          have hR4 : R + 4 ≤ (N : ℝ) := by dsimp only [N]; exact_mod_cast Nat.le_ceil (R + 4)
          have h1 : |xL (p.1 + dir.1)| < R :=
            lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm ((xL (p.1 + dir.1) : ℂ) + (yL (p.2 + dir.2) : ℂ) * Complex.I)) hy_n
          have h2 : |yL (p.2 + dir.2)| < R :=
            lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm ((xL (p.1 + dir.1) : ℂ) + (yL (p.2 + dir.2) : ℂ) * Complex.I)) hy_n
          have h1l : -R < δx + ((p.1 + dir.1 : ℤ) : ℝ) := (abs_lt.mp h1).1
          have h1r : δx + ((p.1 + dir.1 : ℤ) : ℝ) < R := (abs_lt.mp h1).2
          have h2l : -R < δy + ((p.2 + dir.2 : ℤ) : ℝ) := (abs_lt.mp h2).1
          have h2r : δy + ((p.2 + dir.2 : ℤ) : ℝ) < R := (abs_lt.mp h2).2
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
            ⟨by exact_mod_cast (by linarith only [hR4, h1l, hδx1] : (-N : ℝ) ≤ ((p.1 + dir.1 : ℤ) : ℝ)),
             by exact_mod_cast (by linarith only [hR4, h1r, hδx0] : ((p.1 + dir.1 : ℤ) : ℝ) ≤ (N : ℝ))⟩,
            Finset.mem_Icc.mpr
            ⟨by exact_mod_cast (by linarith only [hR4, h2l, hδy1] : (-N : ℝ) ≤ ((p.2 + dir.2 : ℤ) : ℝ)),
             by exact_mod_cast (by linarith only [hR4, h2r, hδy0] : ((p.2 + dir.2 : ℤ) : ℝ) ≤ (N : ℝ))⟩⟩
        obtain ⟨y, hyq, hy_ge⟩ := Set.not_subset.mp hnb_not
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hy_ge
        have hdx : |y.re - w.re| ≤ 2 := by
          have hd1 : |(dir.1 : ℝ)| ≤ 1 := by simpa using (Complex.abs_re_le_norm _).trans hdir.le
          have hq1 : δx + ((p.1 : ℝ) + (dir.1 : ℝ)) ≤ y.re := by simpa [xL] using hyq.1
          have hq2 : y.re ≤ δx + ((p.1 : ℝ) + (dir.1 : ℝ)) + 1 := by simpa [xL] using hyq.2.1
          have hw1 : δx + (p.1 : ℝ) < w.re := hw.1
          have hw2 : w.re < δx + (p.1 : ℝ) + 1 := hw.2.1
          exact abs_le.mpr ⟨by linarith only [(abs_le.mp hd1).1, hw2, hq1], by linarith only [(abs_le.mp hd1).2, hw1, hq2]⟩
        have hdy : |y.im - w.im| ≤ 2 := by
          have hd2 : |(dir.2 : ℝ)| ≤ 1 := by simpa using (Complex.abs_im_le_norm _).trans hdir.le
          have hq1 : δy + ((p.2 : ℝ) + (dir.2 : ℝ)) ≤ y.im := by simpa [yL] using hyq.2.2.1
          have hq2 : y.im ≤ δy + ((p.2 : ℝ) + (dir.2 : ℝ)) + 1 := by simpa [yL] using hyq.2.2.2
          have hw1 : δy + (p.2 : ℝ) < w.im := hw.2.2.1
          have hw2 : w.im < δy + (p.2 : ℝ) + 1 := hw.2.2.2
          exact abs_le.mpr ⟨by linarith only [(abs_le.mp hd2).1, hw2, hq1], by linarith only [(abs_le.mp hd2).2, hw1, hq2]⟩
        have hdn : ‖y - w‖ ≤ 3 := by
          have hns : ‖y - w‖ ^ 2 = (y.re - w.re) ^ 2 + (y.im - w.im) ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
          have hx2 : (y.re - w.re) ^ 2 ≤ 4 := by have := pow_le_pow_left₀ (abs_nonneg _) hdx 2; rw [sq_abs] at this; norm_num at this; exact this
          have hy2 : (y.im - w.im) ^ 2 ≤ 4 := by have := pow_le_pow_left₀ (abs_nonneg _) hdy 2; rw [sq_abs] at this; norm_num at this; exact this
          nlinarith only [norm_nonneg (y - w), hns, hx2, hy2]
        have htri : R - 3 ≤ ‖w‖ := by
          have h1 := norm_add_le w (y - w); rw [show w + (y - w) = y by ring] at h1
          linarith only [hy_ge, hdn, h1]
        exact max_le htri hlo_0
    have hcard := hann_card S r₁ R (le_max_right _ _) (max_le (by linarith) hR.le) hsub
    refine hcard.trans ?_
    have hsq_le : R ^ 2 - r₁ ^ 2 ≤ 6 * (1 + R) := by
      by_cases h3 : R ≤ 3
      · have : 0 ≤ r₁ ^ 2 := sq_nonneg _; nlinarith
      · have : r₁ = R - 3 := max_eq_left (by linarith); rw [this]; nlinarith
    nlinarith [Real.pi_pos]
  have hbdry_bd : |∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)| ≤
      24 * Real.pi * C_ph * (1 + R) := by
    rw [hcancel]
    have c1 := hbdry_card (0, -1) (by simp)
    have c2 := hbdry_card (1, 0) (by simp)
    have c3 := hbdry_card (0, 1) (by simp)
    have c4 := hbdry_card (-1, 0) (by simp)
    dsimp only at c1 c2 c3 c4
    have s1 : |∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), eB p| ≤ 6 * Real.pi * C_ph * (1 + R) := by
      have hc : ((G_in.filter fun p => (p.1, p.2 - 1) ∉ G_in).card : ℝ) ≤ 6 * Real.pi * (1 + R) := by
        convert c1 using 3; simp [sub_eq_add_neg]
      calc _ ≤ ∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), |eB p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), C_ph :=
            Finset.sum_le_sum fun p hp => (heB_bd p (Finset.mem_filter.mp hp).1).1
        _ = ((G_in.filter fun p => (p.1, p.2 - 1) ∉ G_in).card : ℝ) * C_ph := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * Real.pi * (1 + R)) * C_ph := mul_le_mul_of_nonneg_right hc hCph.le
        _ = 6 * Real.pi * C_ph * (1 + R) := by ring
    have s2 : |∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), eR p| ≤ 6 * Real.pi * C_ph * (1 + R) := by
      have hc : ((G_in.filter fun p => (p.1 + 1, p.2) ∉ G_in).card : ℝ) ≤ 6 * Real.pi * (1 + R) := by
        convert c2 using 3; simp
      calc _ ≤ ∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), |eR p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), C_ph :=
            Finset.sum_le_sum fun p hp => (heR_bd p (Finset.mem_filter.mp hp).1).1
        _ = ((G_in.filter fun p => (p.1 + 1, p.2) ∉ G_in).card : ℝ) * C_ph := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * Real.pi * (1 + R)) * C_ph := mul_le_mul_of_nonneg_right hc hCph.le
        _ = 6 * Real.pi * C_ph * (1 + R) := by ring
    have s3 : |∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), eB (p.1, p.2 + 1)| ≤ 6 * Real.pi * C_ph * (1 + R) := by
      have hc : ((G_in.filter fun p => (p.1, p.2 + 1) ∉ G_in).card : ℝ) ≤ 6 * Real.pi * (1 + R) := by
        convert c3 using 3; simp
      calc _ ≤ ∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), |eB (p.1, p.2 + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), C_ph :=
            Finset.sum_le_sum fun p hp => (heB_bd p (Finset.mem_filter.mp hp).1).2
        _ = ((G_in.filter fun p => (p.1, p.2 + 1) ∉ G_in).card : ℝ) * C_ph := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * Real.pi * (1 + R)) * C_ph := mul_le_mul_of_nonneg_right hc hCph.le
        _ = 6 * Real.pi * C_ph * (1 + R) := by ring
    have s4 : |∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∉ G_in), eR (p.1 - 1, p.2)| ≤ 6 * Real.pi * C_ph * (1 + R) := by
      have hc : ((G_in.filter fun p => (p.1 - 1, p.2) ∉ G_in).card : ℝ) ≤ 6 * Real.pi * (1 + R) := by
        convert c4 using 3; simp [sub_eq_add_neg]
      calc _ ≤ ∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∉ G_in), |eR (p.1 - 1, p.2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∉ G_in), C_ph :=
            Finset.sum_le_sum fun p hp => (heR_bd p (Finset.mem_filter.mp hp).1).2
        _ = ((G_in.filter fun p => (p.1 - 1, p.2) ∉ G_in).card : ℝ) * C_ph := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (6 * Real.pi * (1 + R)) * C_ph := mul_le_mul_of_nonneg_right hc hCph.le
        _ = 6 * Real.pi * C_ph * (1 + R) := by ring
    have ht1 := abs_sub
      ((∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), eB p) +
        (∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), eR p) -
        (∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), eB (p.1, p.2 + 1)))
      (∑ p ∈ G_in.filter (fun p => (p.1 - 1, p.2) ∉ G_in), eR (p.1 - 1, p.2))
    have ht2 := abs_sub
      ((∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), eB p) +
        (∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), eR p))
      (∑ p ∈ G_in.filter (fun p => (p.1, p.2 + 1) ∉ G_in), eB (p.1, p.2 + 1))
    have ht3 := abs_add_le
      (∑ p ∈ G_in.filter (fun p => (p.1, p.2 - 1) ∉ G_in), eB p)
      (∑ p ∈ G_in.filter (fun p => (p.1 + 1, p.2) ∉ G_in), eR p)
    linarith only [ht1, ht2, ht3, s1, s2, s3, s4]
  -- 7. Curvature and area bounds on `G_in`
  have hGin_le : (G_in.card : ℝ) ≤ Real.pi * R ^ 2 := by
    have := hann_card G_in 0 R le_rfl hR.le fun p hp w hw =>
      ⟨norm_nonneg w, (by simpa [Metric.mem_ball, dist_zero_right] using
        (Finset.mem_filter.mp hp).2 ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩ : ‖w‖ < R).le⟩
    linarith
  have hGin_ge : Real.pi * R ^ 2 - (G_in.card : ℝ) ≤ 2 * Real.sqrt 2 * Real.pi * (1 + R) := by
    by_cases hR2 : R ≤ Real.sqrt 2
    · have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hR2_le : R ^ 2 ≤ 2 := by nlinarith only [hR, hR2, hsq2]
      have h1 : (0 : ℝ) ≤ G_in.card := Nat.cast_nonneg _
      have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h2_le : 2 ≤ 2 * Real.sqrt 2 * (1 + R) := by nlinarith only [hs2_ge1, hR]
      nlinarith only [Real.pi_pos, hR2_le, h2_le, h1]
    · push Not at hR2
      have hsub_ball : Metric.ball (0 : ℂ) (R - Real.sqrt 2) ⊆ ⋃ p ∈ G_in, sqSet p := fun w hw => by
        obtain ⟨p, hp, hwp⟩ := hcov_in w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
        exact Set.mem_biUnion hp hwp
      have hvol_sq : ∀ p : ℤ × ℤ, volume (sqSet p) = 1 := fun p => by
        have hpre : sqSet p = Complex.measurableEquivRealProd ⁻¹'
            (Set.Icc (xL p.1) (xL p.1 + 1) ×ˢ Set.Icc (yL p.2) (yL p.2 + 1)) := by
          ext w; simp [sqSet, Complex.measurableEquivRealProd]; tauto
        rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
              ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
        change (volume.prod volume) (Set.Icc (xL p.1) (xL p.1 + 1) ×ˢ Set.Icc (yL p.2) (yL p.2 + 1)) = 1
        rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        simp only [add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
      have hvl : volume (Metric.ball (0 : ℂ) (R - Real.sqrt 2)) ≤ ∑ p ∈ G_in, volume (sqSet p) :=
        (measure_mono hsub_ball).trans (measure_biUnion_finset_le G_in sqSet)
      simp_rw [hvol_sq, Finset.sum_const, nsmul_eq_mul, mul_one] at hvl
      rw [Complex.volume_ball, show (ENNReal.ofReal (R - Real.sqrt 2)) ^ 2 * (NNReal.pi : ENNReal) =
          ENNReal.ofReal (Real.pi * (R - Real.sqrt 2) ^ 2) by
            rw [← ENNReal.ofReal_pow (by linarith only [hR2]), show (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi by
              rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl,
              ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]] at hvl
      have hle := ENNReal.toReal_mono (by simp) hvl
      rw [ENNReal.toReal_ofReal (by positivity)] at hle
      have hge : Real.pi * (R - Real.sqrt 2) ^ 2 ≤ (G_in.card : ℝ) := by simpa using hle
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [Real.pi_pos, hsq2, Real.sqrt_nonneg 2, hge]
  have hcurv_bd : |(∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) - (G_in.card : ℝ)| ≤
      4 * Real.pi * M_Ω ^ 2 * C_m := by
    have hpt_B : ∀ p ∈ G_in, |rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1) - 1| ≤ C_m / h :=
      fun p hp => mv1_rect_sub_one_le hW_ok hB_bd (fun w hw => (Finset.mem_filter.mp hp).2 hw)
    have hsum_le : |(∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) - (G_in.card : ℝ)| ≤
        (G_in.card : ℝ) * (C_m / h) := by
      have : (∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) - (G_in.card : ℝ) =
          ∑ p ∈ G_in, (rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1) - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [this]
      exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_B)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hR2h : R ^ 2 / h ≤ 4 * M_Ω ^ 2 := by
      have hs := pow_le_pow_left₀ (by positivity) hRh 2
      rw [div_pow, Real.sq_sqrt hh_pos.le] at hs
      linarith only [hs]
    calc _ ≤ (G_in.card : ℝ) * (C_m / h) := hsum_le
      _ ≤ (Real.pi * R ^ 2) * (C_m / h) := mul_le_mul_of_nonneg_right hGin_le (by positivity)
      _ = Real.pi * (R ^ 2 / h) * C_m := by ring
      _ ≤ Real.pi * (4 * M_Ω ^ 2) * C_m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2h Real.pi_pos.le) hCm.le
      _ = 4 * Real.pi * M_Ω ^ 2 * C_m := by ring
  -- 8. Missing zeros `A' \ Z_grid` bounded by `16 π M_c (1 + R)` via `mv1_miss_bd`
  have hZ_sub : Z_grid ⊆ A' := fun w hw => by
    obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwZ, hws⟩ := Finset.mem_filter.mp hwp
    exact Finset.mem_filter.mpr ⟨hwZ, (Finset.mem_filter.mp hp).2 hws⟩
  have hmiss_bd : |2 * Real.pi * ∑ w ∈ A' \ Z_grid, (d_w w : ℝ)| ≤
      32 * Real.pi ^ 2 * (M_c : ℝ) * D_max * (1 + R) := by
    have hR4 : R ≤ (N : ℝ) - 4 := by
      dsimp only [N]; push_cast; linarith only [Nat.le_ceil (R + 4)]
    have hDmax_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
    exact mv1_miss_bd hR hDmax_nn hδx0 hδx1 hδy0 hδy1 hR4 hZbig_iff hunit_fin hd_bd
      (fun w hw => Finset.mem_filter.mp hw)
      (fun w hwZ hlt => by
        obtain ⟨p, hp, hwp⟩ := hcov_in w hlt
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hwZ, hwp⟩⟩)
  rw [show ∑ w ∈ A', (d_w w : ℝ) = ∑ w ∈ Z_grid, (d_w w : ℝ) + ∑ w ∈ A' \ Z_grid, (d_w w : ℝ) by
        rw [← Finset.sum_sdiff hZ_sub]; ring,
      mul_add, hsum_grid]
  have hsplit : (∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) +
      (∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) +
      2 * Real.pi * ∑ w ∈ A' \ Z_grid, (d_w w : ℝ) - Real.pi * R ^ 2 =
      (∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) +
      ((∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) - (G_in.card : ℝ)) -
      (Real.pi * R ^ 2 - (G_in.card : ℝ)) +
      2 * Real.pi * ∑ w ∈ A' \ Z_grid, (d_w w : ℝ) := by ring
  rw [hsplit]
  have harea_abs : |Real.pi * R ^ 2 - (G_in.card : ℝ)| ≤ 2 * Real.sqrt 2 * Real.pi * (1 + R) := by
    rw [abs_of_nonneg (by linarith only [hGin_le])]; exact hGin_ge
  have h1_tr := abs_add_le
    ((∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) +
      ((∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) - (G_in.card : ℝ)) -
      (Real.pi * R ^ 2 - (G_in.card : ℝ)))
    (2 * Real.pi * ∑ w ∈ A' \ Z_grid, (d_w w : ℝ))
  have h2_tr := abs_sub
    ((∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) +
      ((∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) - (G_in.card : ℝ)))
    (Real.pi * R ^ 2 - (G_in.card : ℝ))
  have h3_tr := abs_add_le
    (∑ p ∈ G_in, sqBd W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1))
    ((∑ p ∈ G_in, rectB W (xL p.1) (yL p.2) (xL p.1 + 1) (yL p.2 + 1)) - (G_in.card : ℝ))
  have hcurv_mul : 4 * Real.pi * M_Ω ^ 2 * C_m ≤ 4 * Real.pi * M_Ω ^ 2 * C_m * (1 + R) := by
    have hnn : 0 ≤ 4 * Real.pi * M_Ω ^ 2 * C_m := by positivity
    nlinarith only [hnn, hR]
  linarith only [h1_tr, h2_tr, h3_tr, hbdry_bd, hcurv_bd, hcurv_mul, harea_abs, hmiss_bd, hR]

/-- `MV1` main interior theorem (for smooth `hMin` minimizers). -/
theorem mv1_signed_winding_disc_count {Ω : Set ℂ} (hΩ : SmoothDom Ω) {l u : ℝ}
    (hl : 0 < l) (hlu : l ≤ u) (hu : u < 1) :
    ∃ C D M : ℝ, 0 < C ∧ 0 < D ∧ 0 < M ∧
      ∀ κ b : ℝ, M ≤ κ → b ∈ Set.Icc l u →
        let h := b * κ ^ 2
        ∀ U : Field, GeoMovingDisc.hMin Ω (Real.sqrt 2 * κ) h U →
        ∀ (z : ℂ) (R : ℝ), 0 < R →
        Metric.ball z ((R + D) / Real.sqrt h) ⊆ Ω →
        let A := {x ∈ closure Ω | U.1 x = 0} ∩ Metric.ball z (R / Real.sqrt h)
        ∃ hf : A.Finite, ∃ d : ℂ → ℤ,
          (∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo 0 r,
            (∀ y : ℂ, dist y x = t → U.1 y ≠ 0) ∧ windingNum U.1 x t = (d x : ℝ)) ∧
          |2 * Real.pi * (∑ x ∈ hf.toFinset, (d x : ℝ)) - Real.pi * R ^ 2| ≤ C * (1 + R) := by
  obtain ⟨_, C_m, D₀, M₀, _, hCm, hD₀, hM₀, hap⟩ := mv1_a_priori hΩ hl hlu hu
  obtain ⟨D_w, M_c, M_c0, hDw, hMc0, hcount⟩ := mv3_unit_disc_count hΩ hl hlu hu
  obtain ⟨C_ph, D_ph, M_ph, hCph, hDph, hMph, hphase⟩ := mv4_unit_segment_phase hΩ hl hlu hu
  obtain ⟨M_Ω, hMΩ⟩ := hΩ.2.2.1.isBounded.subset_closedBall (0 : ℂ)
  have hMΩ_nn : 0 ≤ M_Ω := by
    obtain ⟨x, hx⟩ := hΩ.2.1.nonempty
    exact (norm_nonneg x).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hMΩ (subset_closure hx))
  set D : ℝ := max (max D₀ D_w) D_ph + 20
  set M : ℝ := max (max M₀ (M_c0 : ℝ)) (M_ph : ℝ) + 1 / Real.sqrt l + 1
  set D_max : ℝ := (4 * C_ph + 1 + C_m) / (2 * Real.pi)
  set C : ℝ := 24 * Real.pi * C_ph + 2 * Real.sqrt 2 * Real.pi +
    4 * Real.pi * M_Ω ^ 2 * C_m + 32 * Real.pi ^ 2 * (M_c : ℝ) * D_max + 1
  refine ⟨C, D, M, by positivity, by linarith [le_max_left D₀ D_w, le_max_left (max D₀ D_w) D_ph],
    by positivity, ?_⟩
  intro κ b hκ hb h U hmin z R hR hball A
  have hb_pos : 0 < b := lt_of_lt_of_le hl hb.1
  have hκ_pos : 0 < κ := lt_of_lt_of_le one_pos (by
    linarith [hM₀, le_max_left M₀ (M_c0 : ℝ), le_max_left (max M₀ (M_c0 : ℝ)) (M_ph : ℝ), show 0 ≤ 1 / Real.sqrt l by positivity])
  have hh_ge1 : 1 ≤ h := by
    have hk1 : 1 / Real.sqrt l ≤ κ := by
      have h1 : 0 ≤ max (max M₀ (M_c0 : ℝ)) (M_ph : ℝ) := le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith
    have hsq : 1 / l ≤ κ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hk1 2
      rwa [one_div, inv_pow, Real.sq_sqrt hl.le, ← one_div] at this
    calc (1 : ℝ) = l * (1 / l) := by field_simp [hl.ne']
      _ ≤ b * κ ^ 2 := mul_le_mul hb.1 hsq (by positivity) hb_pos.le
  have hh_pos : 0 < h := by linarith
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hκ_M0 : M₀ ≤ κ := by linarith [le_max_left M₀ (M_c0 : ℝ), le_max_left (max M₀ (M_c0 : ℝ)) (M_ph : ℝ), show 0 ≤ 1 / Real.sqrt l by positivity]
  have hκ_Mc0 : (M_c0 : ℝ) ≤ κ := by linarith [le_max_right M₀ (M_c0 : ℝ), le_max_left (max M₀ (M_c0 : ℝ)) (M_ph : ℝ), show 0 ≤ 1 / Real.sqrt l by positivity]
  have hκ_Mph : (M_ph : ℝ) ≤ κ := by linarith [le_max_right (max M₀ (M_c0 : ℝ)) (M_ph : ℝ), show 0 ≤ 1 / Real.sqrt l by positivity]
  have hD_ge0 : D₀ + 20 ≤ D := by linarith [le_max_left D₀ D_w, le_max_left (max D₀ D_w) D_ph]
  have hD_gew : D_w + 20 ≤ D := by linarith [le_max_right D₀ D_w, le_max_left (max D₀ D_w) D_ph]
  have hD_gep : D_ph + 20 ≤ D := by linarith [le_max_right (max D₀ D_w) D_ph]
  -- Rescaled field `W` centered at `z`
  let W : Field := rescaleField U z h
  have hW_ok : okS W := okS_rescaleField hmin.1 z h
  have hB_bd : ∀ w ∈ Metric.ball (0 : ℂ) (R + 9), |B W w - 1| ≤ C_m / h := by
    intro w hw
    have ⟨_, _, hBU⟩ := hap hκ_M0 hb hmin z R hR
      (Set.Subset.trans (Metric.ball_subset_ball (div_le_div_of_nonneg_right (by linarith) hsh.le)) hball)
    have hpt : z + w / (Real.sqrt h : ℂ) ∈ Metric.ball z ((R + 9) / Real.sqrt h) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh]
      exact div_lt_div_of_pos_right (by simpa [Metric.mem_ball, dist_zero_right] using hw) hsh
    rw [B_rescaleField hmin.1 z hh_pos w, show B U (z + w / (Real.sqrt h : ℂ)) / h - 1 =
      (B U (z + w / (Real.sqrt h : ℂ)) - h) / h by field_simp [hh_pos.ne'], abs_div, abs_of_pos hh_pos]
    exact div_le_div_of_nonneg_right (hBU _ hpt) hh_pos.le
  -- 1. Finiteness of zeros in `closedBall 0 (R + 3)` via `mv3_unit_disc_count`
  set N : ℤ := (Nat.ceil (R + 4) : ℤ)
  let gridPts : Finset (ℤ × ℤ) := Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N
  have hunit_fin : ∀ w₀ ∈ Metric.closedBall (0 : ℂ) (R + 4),
      ∃ F : Finset ℂ,
        (∀ w : ℂ, w ∈ F ↔ w ∈ Metric.closedBall w₀ 1 ∧ W.1 w = 0) ∧ F.card ≤ M_c := by
    intro w₀ hw₀
    have hsub : Metric.ball (z + w₀ / (Real.sqrt h : ℂ)) ((1 + D_w) / Real.sqrt h) ⊆ Ω := by
      refine Set.Subset.trans ?_ hball
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have h1 : ‖w₀ / (Real.sqrt h : ℂ)‖ ≤ (R + 4) / Real.sqrt h := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh]
        exact div_le_div_of_nonneg_right (by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀) hsh.le
      calc ‖y - z‖ = ‖(y - (z + w₀ / (Real.sqrt h : ℂ))) + w₀ / (Real.sqrt h : ℂ)‖ := by congr 1; ring
        _ ≤ ‖y - (z + w₀ / (Real.sqrt h : ℂ))‖ + ‖w₀ / (Real.sqrt h : ℂ)‖ := norm_add_le _ _
        _ < (1 + D_w) / Real.sqrt h + (R + 4) / Real.sqrt h := by linarith
        _ = (R + 5 + D_w) / Real.sqrt h := by ring
        _ ≤ (R + D) / Real.sqrt h := div_le_div_of_nonneg_right (by linarith) hsh.le
    obtain ⟨F₀, hF₀, hF₀c⟩ := hcount κ b U (z + w₀ / (Real.sqrt h : ℂ)) hκ_Mc0 hb hmin hsub
    classical
    refine ⟨F₀.image (fun y => w₀ + y), fun w => ?_, (Finset.card_image_le).trans hF₀c⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyb, hyz⟩ := (hF₀ y).mp hy
      refine ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hyb, ?_⟩
      simpa [W, rescaleField, add_div, add_assoc] using hyz
    · rintro ⟨hwb, hwz⟩
      refine ⟨w - w₀, (hF₀ (w - w₀)).mpr ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hwb, ?_⟩, by ring⟩
      have heq_pt : z + w₀ / (Real.sqrt h : ℂ) + (w - w₀) / (Real.sqrt (b * κ ^ 2) : ℂ) =
          z + w / (Real.sqrt h : ℂ) := by dsimp only [h]; ring
      rw [heq_pt]; exact hwz
  have hZbig_fin : ({w ∈ Metric.closedBall (0 : ℂ) (R + 3) | W.1 w = 0}).Finite := by
    let cover : Set (ℤ × ℤ) := {p | (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (R + 4) ^ 2}
    let coverF : Finset (ℤ × ℤ) := gridPts.filter fun p => (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (R + 4) ^ 2
    have hcov_sub : {w ∈ Metric.closedBall (0 : ℂ) (R + 3) | W.1 w = 0} ⊆
        ⋃ p ∈ coverF, {w ∈ Metric.closedBall ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) 1 | W.1 w = 0} := by
      intro w ⟨hwb, hwz⟩
      set i : ℤ := Int.floor (w.re + 1 / 2)
      set j : ℤ := Int.floor (w.im + 1 / 2)
      have hi : |w.re - i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [Int.floor_le (w.re + 1 / 2)], by linarith [Int.lt_floor_add_one (w.re + 1 / 2)]⟩
      have hj : |w.im - j| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [Int.floor_le (w.im + 1 / 2)], by linarith [Int.lt_floor_add_one (w.im + 1 / 2)]⟩
      have hdist : dist w ((i : ℂ) + (j : ℂ) * Complex.I) ≤ 1 := by
        rw [dist_eq_norm]
        have hns : ‖w - ((i : ℂ) + (j : ℂ) * Complex.I)‖ ^ 2 = (w.re - i) ^ 2 + (w.im - j) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        have hi2 : (w.re - (i : ℝ)) ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hi 2; rw [sq_abs] at this; linarith
        have hj2 : (w.im - (j : ℝ)) ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hj 2; rw [sq_abs] at this; linarith
        nlinarith [norm_nonneg (w - ((i : ℂ) + (j : ℂ) * Complex.I))]
      have hpn : ‖(i : ℂ) + (j : ℂ) * Complex.I‖ ≤ R + 4 := by
        have hw_n : ‖w‖ ≤ R + 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using hwb
        calc ‖(i : ℂ) + (j : ℂ) * Complex.I‖ = ‖w + (((i : ℂ) + (j : ℂ) * Complex.I) - w)‖ := by congr 1; ring
          _ ≤ ‖w‖ + ‖w - ((i : ℂ) + (j : ℂ) * Complex.I)‖ := by rw [norm_sub_rev]; exact norm_add_le _ _
          _ ≤ R + 4 := by linarith [show ‖w - ((i : ℂ) + (j : ℂ) * Complex.I)‖ ≤ 1 by simpa [dist_eq_norm] using hdist]
      have hsq_p : (i : ℝ) ^ 2 + (j : ℝ) ^ 2 ≤ (R + 4) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hpn 2
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; simpa [sq] using this
      have hiN : |i| ≤ N := by
        have h1 : |(i : ℝ)| ≤ R + 4 := by nlinarith [sq_abs (i : ℝ), sq_nonneg (j : ℝ)]
        have h2 : R + 4 ≤ (N : ℝ) := by exact_mod_cast Nat.le_ceil (R + 4)
        exact_mod_cast h1.trans h2
      have hjN : |j| ≤ N := by
        have h1 : |(j : ℝ)| ≤ R + 4 := by nlinarith [sq_abs (j : ℝ), sq_nonneg (i : ℝ)]
        have h2 : R + 4 ≤ (N : ℝ) := by exact_mod_cast Nat.le_ceil (R + 4)
        exact_mod_cast h1.trans h2
      have hmem_p : (i, j) ∈ coverF :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (abs_le.mp hiN), Finset.mem_Icc.mpr (abs_le.mp hjN)⟩, hsq_p⟩
      exact Set.mem_biUnion (show (i, j) ∈ (coverF : Set (ℤ × ℤ)) from hmem_p) ⟨hdist, hwz⟩
    refine (coverF.finite_toSet.biUnion fun p hp => ?_).subset hcov_sub
    have hpb : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ∈ Metric.closedBall (0 : ℂ) (R + 4) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq := (Finset.mem_filter.mp hp).2
      have : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      nlinarith [norm_nonneg ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)]
    obtain ⟨F, hF, _⟩ := hunit_fin _ hpb
    exact F.finite_toSet.subset fun w hw => (hF w).mpr hw
  let Zbig : Finset ℂ := hZbig_fin.toFinset
  have hZbig_iff : ∀ w, w ∈ Zbig ↔ w ∈ Metric.closedBall (0 : ℂ) (R + 3) ∧ W.1 w = 0 :=
    fun w => hZbig_fin.mem_toFinset
  -- 2. Finiteness of `A` and exact local integer degrees `d`
  have hA_fin : A.Finite := by
    have hsub : A ⊆ (fun w => z + w / (Real.sqrt h : ℂ)) '' (Zbig : Set ℂ) := by
      rintro x ⟨⟨_, hxz⟩, hxb⟩
      refine ⟨(Real.sqrt h : ℂ) * (x - z), ?_, by field_simp [show (Real.sqrt h : ℂ) ≠ 0 by exact_mod_cast hsh.ne']; ring⟩
      refine (hZbig_iff _).mpr ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh]
        have := (lt_div_iff₀ hsh).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hxb)
        linarith
      · show U.1 (z + ((Real.sqrt h : ℂ) * (x - z)) / (Real.sqrt h : ℂ)) = 0
        have : z + ((Real.sqrt h : ℂ) * (x - z)) / (Real.sqrt h : ℂ) = x := by
          field_simp [show (Real.sqrt h : ℂ) ≠ 0 by exact_mod_cast hsh.ne']; ring
        rwa [this]
    exact (Zbig.finite_toSet.image _).subset hsub
  have hloc_rad : ∀ w ∈ Metric.ball (0 : ℂ) (R + 2),
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
        (∀ y : ℂ, 0 < dist y w → dist y w ≤ r → W.1 y ≠ 0) ∧
        ∃ dw : ℤ, ∀ t ∈ Set.Ioo 0 r, windingNum W.1 w t = (dw : ℝ) := by
    intro w hw
    classical
    let Zother := Zbig.erase w
    set r₀ : ℝ := if hne : Zother.Nonempty then (Zother.image (fun y => dist y w)).min' (hne.image _) / 2 else 1 / 2
    have hr₀ : 0 < r₀ := by
      dsimp [r₀]; split_ifs with hne
      · obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp (Finset.min'_mem (Zother.image (fun y => dist y w)) (hne.image _))
        rw [← hyeq]; exact half_pos (dist_pos.mpr (Finset.mem_erase.mp hy).1)
      · norm_num
    set r := min r₀ (1 / 2)
    have hr : 0 < r := lt_min hr₀ (by norm_num)
    have hr_le : r ≤ 1 / 2 := min_le_right _ _
    have hnz_ann : ∀ y : ℂ, 0 < dist y w → dist y w ≤ r → W.1 y ≠ 0 := fun y hy0 hyr hyz => by
      have hy_b : y ∈ Metric.closedBall (0 : ℂ) (R + 3) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hw_n : ‖w‖ < R + 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw
        calc ‖y‖ = ‖w + (y - w)‖ := by congr 1; ring
          _ ≤ ‖w‖ + dist y w := by rw [dist_eq_norm]; exact norm_add_le _ _
          _ ≤ R + 3 := by linarith
      have hy_Z : y ∈ Zother := Finset.mem_erase.mpr ⟨(dist_pos.mp hy0), (hZbig_iff y).mpr ⟨hy_b, hyz⟩⟩
      have hne : Zother.Nonempty := ⟨y, hy_Z⟩
      have hmin_le : (Zother.image (fun q => dist q w)).min' (hne.image _) ≤ dist y w :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy_Z)
      have hle_r0 : dist y w ≤ r₀ := hyr.trans (min_le_left _ _)
      dsimp [r₀] at hle_r0; rw [dite_eq_left hne] at hle_r0; linarith
    obtain ⟨dw, hdw⟩ := exists_int_eq_windingNum hW_ok.1 (z := w) (half_pos hr)
      (fun y hy => hnz_ann y (by linarith only [hy, hr]) (by linarith only [hy, hr]))
    refine ⟨r, hr, hr_le, hnz_ann, dw, fun t ht => ?_⟩
    rcases le_total t (r / 2) with hle | hge
    · exact (windingNum_eq_of_annulus_nz hW_ok.1 ht.1 hle
        (fun y h1 h2 => hnz_ann y (by linarith only [ht.1, h1]) (by linarith only [h2, hr]))).trans hdw
    · exact ((windingNum_eq_of_annulus_nz hW_ok.1 (half_pos hr) hge
        (fun y h1 h2 => hnz_ann y (by linarith only [hr, h1]) (by linarith only [h2, ht.2]))).symm).trans hdw
  classical
  let d_w : ℂ → ℤ := fun w => if hw : w ∈ Metric.ball (0 : ℂ) (R + 2) then
    Classical.choose (Classical.choose_spec (hloc_rad w hw)).2.2.2 else 0
  have hd_w_eq : ∀ w ∈ Metric.ball (0 : ℂ) (R + 2),
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
        (∀ y : ℂ, 0 < dist y w → dist y w ≤ r → W.1 y ≠ 0) ∧
        ∀ t ∈ Set.Ioo 0 r, windingNum W.1 w t = (d_w w : ℝ) := fun w hw => by
    let r := Classical.choose (hloc_rad w hw)
    obtain ⟨hr, hrl, hnz_a, hspec⟩ := Classical.choose_spec (hloc_rad w hw)
    refine ⟨r, hr, hrl, hnz_a, fun t ht => ?_⟩
    have hd_eq : d_w w = Classical.choose hspec := by dsimp [d_w]; exact dite_eq_left hw
    rw [hd_eq]; exact Classical.choose_spec hspec t ht
  let d : ℂ → ℤ := fun x => d_w ((Real.sqrt h : ℂ) * (x - z))
  have hd_spec : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioo 0 r,
      (∀ y : ℂ, dist y x = t → U.1 y ≠ 0) ∧ windingNum U.1 x t = (d x : ℝ) := by
    intro x ⟨_, hxb⟩
    set w := (Real.sqrt h : ℂ) * (x - z)
    have hwb : w ∈ Metric.ball (0 : ℂ) (R + 2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh]
      linarith only [(lt_div_iff₀ hsh).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hxb)]
    obtain ⟨r, hr, _, hnz_a, hwind⟩ := hd_w_eq w hwb
    refine ⟨r / Real.sqrt h, div_pos hr hsh, fun t ht => ⟨?_, ?_⟩⟩
    · intro y hy hyz
      set yw := (Real.sqrt h : ℂ) * (y - z)
      have hdy : dist yw w = Real.sqrt h * t := by
        rw [dist_eq_norm, show yw - w = (Real.sqrt h : ℂ) * (y - x) by dsimp [yw, w]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh, ← dist_eq_norm, hy]
      have hlt : Real.sqrt h * t < r := by linarith only [(lt_div_iff₀ hsh).mp ht.2]
      refine hnz_a yw (by rw [hdy]; exact mul_pos hsh ht.1) (by linarith only [hdy, hlt]) ?_
      show U.1 (z + yw / (Real.sqrt h : ℂ)) = 0
      have : z + yw / (Real.sqrt h : ℂ) = y := by
        dsimp [yw]; field_simp [show (Real.sqrt h : ℂ) ≠ 0 by exact_mod_cast hsh.ne']; ring
      rwa [this]
    · have hst : Real.sqrt h * t ∈ Set.Ioo 0 r := ⟨mul_pos hsh ht.1, by linarith [(lt_div_iff₀ hsh).mp ht.2]⟩
      have hwr := windingNum_rescaleField U z hh_pos w (Real.sqrt h * t)
      have hx_eq : z + w / (Real.sqrt h : ℂ) = x := by
        dsimp [w]; field_simp [show (Real.sqrt h : ℂ) ≠ 0 by exact_mod_cast hsh.ne']; ring
      have ht_eq : Real.sqrt h * t / Real.sqrt h = t := mul_div_cancel_left₀ t hsh.ne'
      rw [hx_eq, ht_eq] at hwr; rw [← hwr]; exact hwind _ hst
  -- 3. Single-zero degree bound `|d_w w| ≤ D_max` via tiny square + `mv4_unit_segment_phase`
  have hseg_bd : ∀ (w₀ v : ℂ) (L : ℝ), w₀ ∈ Metric.closedBall (0 : ℂ) (R + 2) →
      ‖v‖ = 1 → 0 ≤ L → L ≤ 1 → (∀ t ∈ Set.Icc (0 : ℝ) L, W.1 (w₀ + (t : ℂ) * v) ≠ 0) →
      |∫ t in (0 : ℝ)..L, segForm W w₀ v t| ≤ C_ph := by
    intro w₀ v L hw₀ hv hL0 hL1 hnz_s
    have hsub : Metric.ball (z + w₀ / (Real.sqrt h : ℂ)) ((2 + D_ph) / Real.sqrt h) ⊆ Ω := by
      refine Set.Subset.trans ?_ hball
      intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have h1 : ‖w₀ / (Real.sqrt h : ℂ)‖ ≤ (R + 2) / Real.sqrt h := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh]
        exact div_le_div_of_nonneg_right (by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀) hsh.le
      calc ‖y - z‖ = ‖(y - (z + w₀ / (Real.sqrt h : ℂ))) + w₀ / (Real.sqrt h : ℂ)‖ := by congr 1; ring
        _ ≤ ‖y - (z + w₀ / (Real.sqrt h : ℂ))‖ + ‖w₀ / (Real.sqrt h : ℂ)‖ := norm_add_le _ _
        _ < (R + 4 + D_ph) / Real.sqrt h := by
            have hsum_eq : (2 + D_ph) / Real.sqrt h + (R + 2) / Real.sqrt h = (R + 4 + D_ph) / Real.sqrt h := by ring
            linarith only [hy, h1, hsum_eq]
        _ ≤ (R + D) / Real.sqrt h := div_le_div_of_nonneg_right (by linarith only [hD_gep]) hsh.le
    have hW_sh : rescaleField U (z + w₀ / (Real.sqrt h : ℂ)) h =
        (fun X => W.1 (w₀ + X), fun X => W.2.1 (w₀ + X), fun X => W.2.2 (w₀ + X)) := by
      have harg : ∀ X : ℂ, z + w₀ / (Real.sqrt h : ℂ) + X / (Real.sqrt h : ℂ) =
          z + (w₀ + X) / (Real.sqrt h : ℂ) := fun X => by ring
      simp only [W, rescaleField, harg]
    have hres := hphase κ b U (z + w₀ / (Real.sqrt h : ℂ)) v L hκ_Mph hb hmin hv hL0 hL1 hsub (by
      intro t ht; rw [hW_sh]; simpa using hnz_s t ht)
    rw [hW_sh] at hres
    simpa [segForm_shift] using hres
  have hd_bd : ∀ w ∈ Metric.ball (0 : ℂ) (R + 1), |(d_w w : ℝ)| ≤ D_max :=
    mv1_single_zero_deg_bd hW_ok hCm hh_ge1 hB_bd hseg_bd hd_w_eq
  let A' : Finset ℂ := Zbig.filter fun w => w ∈ Metric.ball (0 : ℂ) R
  -- 9. Final triangle inequality relating `∑ x ∈ A, d x` to `∑ w ∈ A', d_w w`
  have hbij_sum : ∑ x ∈ hA_fin.toFinset, (d x : ℝ) = ∑ w ∈ A', (d_w w : ℝ) :=
    Finset.sum_bij (fun x _ => (Real.sqrt h : ℂ) * (x - z))
      (fun x hx => by
        obtain ⟨⟨_, hxz⟩, hxb⟩ := hA_fin.mem_toFinset.mp hx
        have hwb : (Real.sqrt h : ℂ) * (x - z) ∈ Metric.ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh, mul_comm]
          exact (lt_div_iff₀ hsh).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hxb)
        refine Finset.mem_filter.mpr ⟨(hZbig_iff _).mpr ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hwb), ?_⟩, hwb⟩
        show U.1 (z + ((Real.sqrt h : ℂ) * (x - z)) / (Real.sqrt h : ℂ)) = 0
        have : z + ((Real.sqrt h : ℂ) * (x - z)) / (Real.sqrt h : ℂ) = x := by
          field_simp [show (Real.sqrt h : ℂ) ≠ 0 by exact_mod_cast hsh.ne']; ring
        rwa [this])
      (fun x₁ _ x₂ _ heq => by
        have h1 := mul_left_cancel₀ (show (Real.sqrt h : ℂ) ≠ 0 by exact_mod_cast hsh.ne') heq
        exact sub_left_inj.mp h1)
      (fun w hw => by
        obtain ⟨hwZ, hwb⟩ := Finset.mem_filter.mp hw
        set x := z + w / (Real.sqrt h : ℂ)
        have hxb : x ∈ Metric.ball z (R / Real.sqrt h) := by
          rw [Metric.mem_ball, dist_eq_norm, show x - z = w / (Real.sqrt h : ℂ) by dsimp [x]; ring,
              norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsh]
          exact div_lt_div_of_pos_right (by simpa [Metric.mem_ball, dist_zero_right] using hwb) hsh
        have hxΩ : x ∈ Ω := hball (Metric.ball_subset_ball (div_le_div_of_nonneg_right (by linarith) hsh.le) hxb)
        refine ⟨x, hA_fin.mem_toFinset.mpr ⟨⟨subset_closure hxΩ, ((hZbig_iff w).mp hwZ).2⟩, hxb⟩, ?_⟩
        dsimp [x]; field_simp [show (Real.sqrt h : ℂ) ≠ 0 by exact_mod_cast hsh.ne']; ring)
      (fun _ _ => rfl)
  have hRh : R / Real.sqrt h ≤ 2 * M_Ω := by
    have hz_m : z ∈ Ω := hball (Metric.mem_ball_self (by positivity))
    have hz_n : ‖z‖ ≤ M_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hMΩ (subset_closure hz_m)
    set r' := R / Real.sqrt h
    have h1 : z + (r' : ℂ) ∈ Ω := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hR hsh)]
      exact div_lt_div_of_pos_right (by linarith only [hD_ge0, hD₀]) hsh)
    have h1_n : ‖z + (r' : ℂ)‖ ≤ M_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hMΩ (subset_closure h1)
    have htri : r' ≤ ‖z + (r' : ℂ)‖ + ‖z‖ := by
      have := norm_sub_le (z + (r' : ℂ)) z
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hR hsh)] at this
      exact this
    linarith only [htri, h1_n, hz_n]
  refine ⟨hA_fin, d, hd_spec, ?_⟩
  rw [hbij_sum]
  exact mv1_grid_sum_bound hW_ok hR hCph hCm hMΩ_nn hh_pos hRh hB_bd hseg_bd hZbig_iff hunit_fin hd_w_eq hd_bd

end GeoMV1

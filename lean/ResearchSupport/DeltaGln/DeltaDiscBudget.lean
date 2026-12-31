import ResearchSupport.DeltaGln.DeltaPL
import ResearchSupport.DeltaGln.DeltaBudget

/-! Uniform on all Perron rectangles, including the largest allowed conductor and degree. -/
set_option autoImplicit false
noncomputable section
open Complex Metric
namespace GoldbachGL

theorem re_gt_half_of_disc {t : ℝ} {z : ℂ}
    (hz : z ∈ ball ((2:ℂ)+ t*I) (3/2)) : 1/2 < z.re := by
  rw [mem_ball, dist_eq_norm] at hz
  have h := (abs_lt.mp ((abs_re_le_norm _).trans_lt hz)).1
  norm_num at h
  linarith

theorem norm_add_two_of_disc {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : |t| ≤ ((n:ℝ)+1)^4) {z : ℂ} (hz : z ∈ ball ((2:ℂ)+t*I) (3/2)) :
    ‖z+2‖ ≤ 24 * (n:ℝ)^4 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' : |t| ≤ 16 * (n:ℝ)^4 := by
    refine ht.trans ?_
    calc
      _ ≤ (2*(n:ℝ))^4 := by gcongr; linarith
      _ = _ := by ring
  rw [mem_ball,dist_eq_norm] at hz
  have he : z + 2 = (z - (2 + t*I)) + (2 + t*I) + 2 := by ring
  rw [he]
  have hb := norm_add_le (2:ℂ) (t*I)
  rw [norm_ofNat,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at hb
  refine (norm_add_le _ _).trans ?_
  rw [norm_ofNat]
  linarith [norm_add_le (z - (2 + t*I)) (2 + t*I),one_le_pow₀ hn' (n:=4)]

theorem conductor_size {n D : ℕ} {d : ℝ} (hn : 5000 ≤ n)
    (hd : 1 ≤ d) (hd' : d ≤ n) (hD : (D:ℝ) ≤ 17 * n) {t : ℝ}
    (ht : |t| ≤ ((n:ℝ)+1)^4) {z : ℂ} (hz : z ∈ ball ((2:ℂ)+t*I) (3/2)) :
    d * (12 * D + 2) * ‖z+2‖ ≤ (n:ℝ)^7 := by
  have hn' : 5000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hdn : 0 ≤ d := by linarith
  have hR : 12 * (D:ℝ) + 2 ≤ 206 * n := by linarith
  have hZ := norm_add_two_of_disc (by omega : 1 ≤ n) ht hz
  calc
    _ ≤ (n:ℝ) * (206 * (n:ℝ)) * (24 * (n:ℝ)^4) := by gcongr
    _ = 4944 * (n:ℝ)^6 := by ring
    _ ≤ (n:ℝ) * (n:ℝ)^6 := by gcongr; linarith
    _ = _ := by ring

theorem disc_cost {n D : ℕ} {d : ℝ} {F : ℂ → ℂ} (hn : 5000 ≤ n)
    (hd : 1 ≤ d) (hd' : d ≤ n) (hD : (D:ℝ) ≤ 17 * n)
    (hstrip : ∀ z : ℂ, -1/2 ≤ z.re →
      ‖F z‖ ≤ Real.exp (8 * D) * (d * (12 * D + 2) * ‖z+2‖)^D)
    (hlow : ∀ z : ℂ, z.re = 2 → Real.exp (-2 * D) ≤ ‖F z‖)
    {t : ℝ} (ht : |t| ≤ ((n:ℝ)+1)^4)
    {z : ℂ} (hz : z ∈ ball ((2:ℂ)+t*I) (3/2)) :
    ‖F z‖ ≤ Real.exp (10 * D * (1 + Real.log n)) * ‖F (2 + t*I)‖ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsz := conductor_size hn hd hd' hD ht hz
  have h0 := re_gt_half_of_disc hz
  refine (hstrip _ (by linarith)).trans ?_
  calc
    _ ≤ Real.exp (8 * D) * ((n:ℝ)^7)^D := by
      have : 0 ≤ d := by linarith
      gcongr
    _ = Real.exp (8 * D + D * (7 * Real.log n)) := by
      rw [Real.exp_add, Real.exp_nat_mul, show (7:ℝ) = ((7:ℕ):ℝ) by norm_num,
        Real.exp_nat_mul,Real.exp_log hn']
    _ ≤ Real.exp (10 * D * (1 + Real.log n)) * Real.exp (-2 * D) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Real.log_natCast_nonneg n)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow _ (by simp)) (Real.exp_pos _).le

end GoldbachGL

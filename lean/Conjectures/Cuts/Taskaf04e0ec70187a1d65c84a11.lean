import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

/-!
For the large-x theta estimate we use the two one-sided bounds in
`SchoenfeldRH` at the scale `sqrt n / 3`. The prime-power correction is
controlled by the Costa Pereira inequality in Mathlib.
-/

namespace SchoenfeldThetaTail

open Real

section
open Complex
-- The reflection argument is adapted from Goldbach PR #4824 (Apache-2.0),
-- which credits RHPrimeError/Converse.lean, revision c55887da.
private theorem rh_of_half_plane
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hzero htriv hs1
  by_contra hre
  rcases lt_or_gt_of_ne hre with hlt | hgt
  swap
  · exact h s hgt hs1 hzero
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzero
    norm_num at hzero
  have hw : 1 / 2 < (1 - s).re := by
    rw [sub_re, one_re]
    linarith
  have hw1 : 1 - s ≠ 1 := fun h0 => hs0 (by linear_combination -h0)
  have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
    intro n h0
    have := congrArg re h0
    rw [neg_re, natCast_re] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hzero] at hfe
  have hζ : riemannZeta (1 - s) ≠ 0 := h _ hw hw1
  have hΓ : Gamma (1 - s) ≠ 0 := Gamma_ne_zero hwn
  have hpow : (2 * (π : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h0 => mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h0.1
  have hcos : cos (π * (1 - s) / 2) = 0 := by
    by_contra hc
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow) hΓ) hc) hζ hfe.symm
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsk : s = -2 * (k : ℂ) := by
    have h3 : (π : ℂ) * (s + 2 * k) = 0 := by linear_combination -2 * hk
    have h4 := (mul_eq_zero.1 h3).resolve_left hπ
    linear_combination h4
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have hk0 : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk0 with hk0 | hk0
    · exact hs0 (by simp [hsk, hk0])
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : s.re = -2 * (k : ℝ) := by simp [hsk]
      linarith
  refine htriv ⟨(k - 1).toNat, ?_⟩
  have hcast : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  rw [Int.cast_natCast] at hcast
  rw [hcast, hsk]
  push_cast
  ring

end

private lemma log_sq_le (y : ℝ) (hy : 1 ≤ y) : log y ^ 2 ≤ 4 * √y := by
  have hy0 : 0 < y := by linarith
  have h := SchoenfeldRH.Large.log_le_two_sqrt_div_e (sqrt_pos.2 hy0)
  rw [log_sqrt hy0.le, le_div_iff₀ (exp_pos 1)] at h
  have he : 2 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hlog := log_nonneg hy
  have h₁ : log y ≤ 2 * √(√y) := by
    nlinarith only [h, mul_nonneg hlog (sub_nonneg.mpr he)]
  calc
    log y ^ 2 ≤ (2 * √(√y)) ^ 2 := pow_le_pow_left₀ hlog h₁ 2
    _ = 4 * √y := by rw [mul_pow, sq_sqrt (sqrt_nonneg y)]; ring

private lemma prime_powers (hRH : RiemannHypothesis) {x : ℝ} (hx : 10^10 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 3 * √x / 2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hy : 100000 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hψ := (abs_lt.mp
    (SchoenfeldRH.schoenfeld_large_of_RH hRH (√x) (by linarith))).2
  have hlog : √(√x) * log (√x) ^ 2 ≤ 4 * √x := by
    calc
      _ ≤ √(√x) * (4 * √(√x)) := by
        gcongr
        exact log_sq_le _ (by linarith)
      _ = _ := by nlinarith only [sq_sqrt (sqrt_nonneg x)]
  have hquot : √(√x) * log (√x) ^ 2 / (8 * π) ≤ √x / 6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hlog, mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr pi_gt_three.le)]
  have hroot : (40 : ℝ) ≤ x ^ (6 : ℝ)⁻¹ := by
    apply (le_rpow_inv_iff_of_pos (by norm_num) hx0.le (by norm_num : (0:ℝ) < 6)).2
    norm_num at hx ⊢
    linarith
  have hthird : 40 * x ^ (3 : ℝ)⁻¹ ≤ √x := by
    calc
      _ ≤ x ^ (6 : ℝ)⁻¹ * x ^ (3 : ℝ)⁻¹ := by gcongr
      _ = √x := by rw [← rpow_add hx0, sqrt_eq_rpow]; norm_num
  have hfifth : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h4 : log 4 + 4 ≤ 6 := by
    rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have bound (z : ℝ) (hz : 0 ≤ z) : Chebyshev.psi z ≤ 6*z :=
    (Chebyshev.psi_le_const_mul_self hz).trans (mul_le_mul_of_nonneg_right h4 hz)
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [show x ^ (2 : ℝ)⁻¹ = √x by rw [sqrt_eq_rpow]; norm_num] at h
  linarith only [h, hψ, hquot, hthird, hfifth,
    bound (x ^ (3 : ℝ)⁻¹) (by positivity), bound (x ^ (5 : ℝ)⁻¹) (by positivity),
    sqrt_nonneg x]

private noncomputable def zeroBound (y : ℝ) := log (y / (3 * π)) ^ 2 / (2 * π) + 1/2

private lemma log_threshold {y : ℝ} (hy : 100000 ≤ y) : 11 ≤ log y := by
  have hy0 : 0 < y := by linarith
  apply (Real.le_log_iff_exp_le hy0).2
  calc
    exp 11 = exp 1 ^ 11 := (Real.exp_one_pow 11).symm
    _ ≤ (2.72 : ℝ)^11 := by gcongr; linarith [Real.exp_one_lt_d9]
    _ ≤ y := by norm_num1; linarith

/-- The shifted logarithm pays for the smoothing error and the discarded prime powers. -/
private lemma smoothing_budget {y : ℝ} (hy : 100000 ≤ y) :
    3*y + (y+2)*zeroBound y + 9 + 3*y/2 ≤ y*(log y^2-log y)/(2*π) := by
  have hy0 : 0 < y := by linarith
  have hL := log_threshold hy
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d4
  have hshift : (11/5:ℝ) ≤ log (3*π) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0:ℝ)<3) (exp_pos 1))
    rw [log_div (by norm_num) (exp_pos _).ne', log_exp, inv_div] at h
    rw [log_mul (by norm_num) pi_ne_zero]
    linarith [Real.exp_one_lt_d9, SchoenfeldRH.Large.log_pi_gt]
  have hnon : 0 ≤ log (y/(3*π)) := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hdiff : log (y/(3*π)) ≤ log y - 11/5 := by
    rw [log_div hy0.ne' (by positivity)]
    linarith
  have hsq := pow_le_pow_left₀ hnon hdiff 2
  have hZ : (zeroBound y - 1/2) * (2*π) = log (y/(3*π))^2 := by
    rw [zeroBound, add_sub_cancel_right, div_mul_cancel₀ _ (by positivity)]
  have hmain : 3 + 3/2 + 1/20 + zeroBound y ≤ (log y^2 - log y)/(2*π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hZ, hsq, hL, hπ']
  have hlog' := pow_le_pow_left₀ hnon (show log (y/(3*π)) ≤ log y by linarith) 2
  have hZ0 : 0 ≤ zeroBound y - 1/2 := by
    rw [zeroBound, add_sub_cancel_right]
    positivity
  have hs : 100 ≤ √y := le_sqrt_of_sq_le (by linarith)
  have hs' : 100 * √y ≤ y := by
    nlinarith only [sq_sqrt hy0.le, mul_nonneg (sqrt_nonneg y) (sub_nonneg.mpr hs)]
  have hextra : 2*zeroBound y + 9 ≤ y/20 := by
    nlinarith only [hZ, hlog', log_sq_le y (by linarith), hs', hy,
      mul_nonneg hZ0 (sub_nonneg.mpr hπ.le)]
  have hscale := mul_le_mul_of_nonneg_left hmain hy0.le
  rw [← mul_div_assoc] at hscale
  nlinarith only [hscale, hextra]

private lemma lower_parameter {n : ℕ} (k : ℕ) :
    √(n : ℝ)/3 - 1/2 ≠ 2*k := by
  intro h
  have hy : √(n : ℝ) = 6*k+3/2 := by linarith
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [hy] at hsq
  have hr : (4:ℝ)*n = 4*(36*(k:ℝ)^2+18*k+2)+1 := by linarith only [hsq]
  have hn : 4*n = 4*(36*k^2+18*k+2)+1 := by exact_mod_cast hr
  omega

private lemma psi_bounds (hRH : RiemannHypothesis) {n : ℕ} (hn : 10^10 ≤ n) :
    let y := √(n : ℝ)
    |Chebyshev.psi n - n| ≤ 3*y + (y+2)*zeroBound y + 8 := by
  intro y
  have hn' : (10:ℝ)^10 ≤ (n : ℝ) := by exact_mod_cast hn
  have hy : 100000 ≤ y := le_sqrt_of_sq_le (by linarith)
  have hy0 : 0 < y := by linarith
  have hy2 : y^2 = (n:ℝ) := sq_sqrt (Nat.cast_nonneg n)
  let W := SchoenfeldRH.zeroSumW (y/3)
  have hW : 0 ≤ W := SchoenfeldRH.zeroSumW_nonneg _
  have hZ : y/3 * W ≤ zeroBound y := by
    have h := SchoenfeldRH.zeroSumW_le_of_RH hRH (y/3) (by linarith)
    simpa only [zeroBound, div_div] using h
  have hZ0 : 0 ≤ zeroBound y := (mul_nonneg (by linarith) hW).trans hZ
  have hu := SchoenfeldRH.psi_sub_le_of_RH hRH n (by omega) (y/3+1/2) (by linarith)
  have hl := SchoenfeldRH.sub_psi_le_of_RH hRH n (by omega) (y/3-1/2) (by linarith)
    (lower_parameter (n := n))
  rw [show y/3+1/2-1/2 = y/3 by ring] at hu
  rw [show y/3-1/2+1/2 = y/3 by ring] at hl
  change Chebyshev.psi n - n ≤ (n:ℝ)/(y/3+1/2-1) + y*((y/3+1/2)*W) + 3 at hu
  change (n:ℝ) - Chebyshev.psi n ≤ (n:ℝ)/(y/3-1/2+1) + (y+1)*((y/3-1/2)*W) + 3 at hl
  have du : (n:ℝ)/(y/3+1/2-1) ≤ 3*y+5 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hy2, hy]
  have dl : (n:ℝ)/(y/3-1/2+1) ≤ 3*y := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hy2, hy0]
  have wu : y*((y/3+1/2)*W) ≤ (y+2)*zeroBound y := calc
    _ = (y+3/2)*(y/3*W) := by ring
    _ ≤ (y+3/2)*zeroBound y := mul_le_mul_of_nonneg_left hZ (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hZ0
  have wl : (y+1)*((y/3-1/2)*W) ≤ (y+2)*zeroBound y := calc
    _ ≤ (y+1)*(y/3*W) := by gcongr; linarith
    _ ≤ (y+1)*zeroBound y := mul_le_mul_of_nonneg_left hZ (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hZ0
  apply abs_le.mpr
  constructor <;> linarith

private lemma theta_tail (hRH : RiemannHypothesis) (x : ℝ) (hx : 10^10 ≤ x) :
    |Chebyshev.theta x - x| ≤ √x * (log x^2 - 2*log x)/(8*π) := by
  let n := ⌊x⌋₊
  have hn : 10^10 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn' : (10:ℝ)^10 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnx : (n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n:ℝ)+1 := Nat.lt_floor_add_one x
  let y := √(n : ℝ)
  have hy : 100000 ≤ y := le_sqrt_of_sq_le (by linarith)
  obtain ⟨hl, hu⟩ := abs_le.mp (psi_bounds hRH hn)
  have hθ := Chebyshev.theta_le_psi n
  have hpp := prime_powers hRH hn'
  have hbudget := smoothing_budget hy
  have hsame : Chebyshev.theta x = Chebyshev.theta n := Chebyshev.theta_eq_theta_coe_floor x
  have h := log_threshold hy
  have hlo : 0 ≤ log y^2 - log y := by
    have hprod := mul_nonneg (show 0 ≤ log y by linarith) (show 0 ≤ log y - 1 by linarith)
    nlinarith only [hprod]
  have hlog : 2*log y = log (n:ℝ) := by dsimp [y]; rw [log_sqrt (Nat.cast_nonneg n)]; ring
  have hxlog := Real.log_le_log (show 0 < (n:ℝ) by linarith) hnx
  have hsq : 4*(log y^2-log y) ≤ log x^2-2*log x := by
    have hd : 0 ≤ log x - 2*log y := by linarith
    have hs : 0 ≤ log x + 2*log y - 2 := by linarith
    nlinarith only [mul_nonneg hd hs]
  calc
    |Chebyshev.theta x - x| ≤ y*(log y^2-log y)/(2*π) := by
      rw [hsame, abs_le]
      change -(3*y + (y+2)*zeroBound y + 8) ≤ Chebyshev.psi n - n at hl
      change Chebyshev.psi n - n ≤ 3*y + (y+2)*zeroBound y + 8 at hu
      change Chebyshev.psi n - Chebyshev.theta n ≤ 3*y/2 at hpp
      constructor <;> linarith [show 0 ≤ y by exact sqrt_nonneg _]
    _ = y*(4*(log y^2-log y))/(8*π) := by
      field_simp
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (Real.sqrt_le_sqrt hnx) hsq (by positivity) (Real.sqrt_nonneg x)

end SchoenfeldThetaTail

theorem Conjectures.Cuts.Taskaf04e0ec70187a1d65c84a11 : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x2 → |Chebyshev.theta x2 - x2| ≤ √x2 * (Real.log x2 ^ (2 : ℕ) - (2 : ℝ) * Real.log x2) / ((8 : ℝ) * Real.pi)) := by
  intro hGRH
  apply SchoenfeldThetaTail.theta_tail
  apply SchoenfeldThetaTail.rh_of_half_plane
  intro s hs hs1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    (hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1))

import Conjectures.TriangleLogSaving.Mv04.InnerHigh

noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X : ℕ}

lemma log_limit : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma scales (a : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X:ℝ))^a ≤ (X:ℝ)^s := by
  have ht := (isLittleO_log_rpow_rpow_atTop (a:ℝ) hs).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht,
    log_limit.eventually_ge_atTop 0] with X hh hlog
  simpa only [Real.norm_of_nonneg (pow_nonneg hlog a),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) s), Real.rpow_natCast] using hh

structure Scale (X : ℕ) : Prop where
  hx : 4^12 ≤ X
  hl : 112 ≤ Real.log (X:ℝ)
  h22 : (Real.log (X:ℝ))^22 ≤ (X:ℝ)^(1/32:ℝ)
  h60 : (Real.log (X:ℝ))^60 ≤ (X:ℝ)^(1/8:ℝ)
  h12 : 4 ≤ (X:ℝ)^(1/12:ℝ)

lemma scale_eventually : ∀ᶠ X : ℕ in atTop, Scale X := by
  have hr : Tendsto (fun X : ℕ => (X:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4^12:ℕ), log_limit.eventually_ge_atTop 112,
    scales 22 (by norm_num : (0:ℝ)<1/32), scales 60 (by norm_num : (0:ℝ)<1/8),
    hr.eventually_ge_atTop 4] with X hx hl h22 h60 h12
  exact ⟨hx,hl,h22,h60,h12⟩

lemma Y_le (hs : Scale X) : Y X ≤ X := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X from le_trans (by decide) hs.hx)
  have hl : 1 ≤ Real.log (X:ℝ) := by linarith only [hs.hl]
  apply Nat.cast_le (α:=ℝ) |>.mp
  calc
    _ ≤ Real.sqrt (X:ℝ) / (Real.log (X:ℝ))^30 := Nat.floor_le (by positivity)
    _ ≤ Real.sqrt (X:ℝ) :=
      div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hl)
    _ ≤ (X:ℝ) := Real.sqrt_le_self_iff.mpr (.inr hx)

lemma Y_high (hs : Scale X) : (Y X:ℝ) ≤
    2*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-(12:ℝ)-10) := by
  have hl : 1 ≤ Real.log (X:ℝ) := by linarith only [hs.hl]
  calc
    _ ≤ Real.sqrt (X:ℝ) / (Real.log (X:ℝ))^30 := Nat.floor_le (by positivity)
    _ ≤ 2 * Real.sqrt (X:ℝ) / (Real.log (X:ℝ))^22 := by
      refine div_le_div₀ (by positivity) (by linarith only [Real.sqrt_nonneg (X:ℝ)])
        (by positivity) (pow_le_pow_right₀ hl (by decide))
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show -(12:ℝ)-10 = -((22:ℕ):ℝ) by norm_num,
        Real.rpow_neg (by positivity),Real.rpow_natCast, div_eq_mul_inv]

lemma size_scale (h : Size M N X) :
    (M:ℝ) * Real.sqrt N ≤ 8 * (X:ℝ)^(7/8:ℝ) := by
  have hmn : (M:ℝ)*N ≤ 64*(X:ℝ) := by exact_mod_cast h.mn
  calc
    _ = Real.sqrt (M:ℝ) * Real.sqrt ((M:ℝ)*N) := by
      rw [Real.sqrt_mul (by positivity), ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    _ ≤ Real.sqrt ((X:ℝ)^(3/4:ℝ)) * Real.sqrt (64*(X:ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt h.hm) (Real.sqrt_le_sqrt hmn)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity), mul_left_comm,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64),show Real.sqrt 64 = 8 by norm_num,
        Real.sqrt_eq_rpow, ← Real.rpow_add_one' (by positivity : 0 ≤ (X:ℝ))
          (by norm_num : (3/4:ℝ) + 1 ≠ 0), ← Real.rpow_mul (by positivity)]
      norm_num

lemma low_scale (hs : Scale X) (h : Size M N X) {C : ℝ} (hc : 0 < C) :
    let L := Real.log (X:ℝ)
    let D := 2 * L^22
    ((M:ℝ) * (7 * (D * (C * Real.sqrt (N:ℝ) * (3 * L)^2)))) *
      (D * (harmonic (Y X):ℝ)^2) ≤ 8064 * C * (X:ℝ) / L^12 := by
  intro L D
  have hl : 1 ≤ L := by dsimp [L]; linarith only [hs.hl]
  have h0 : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hh : (harmonic (Y X):ℝ) ≤ 2*L := harmonic_le_twice_log (Y_le hs) hl
  have hh0 := harmonic_real_nonneg (Y X)
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hs.hx)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((M:ℝ) * (7 * (D * (C * Real.sqrt (N:ℝ) * (3 * L)^2)))) *
        (D * (2*L)^2) * L^12 := by gcongr
    _ = 1008 * C * ((M:ℝ) * Real.sqrt N) * L^60 := by unfold D; ring
    _ ≤ 1008 * C * (8 * (X:ℝ)^(7/8:ℝ)) * (X:ℝ)^(1/8:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (size_scale h) (by positivity)) hs.h60
        (by positivity) (by positivity)
    _ = 8064 * C * ((X:ℝ)^(7/8:ℝ) * (X:ℝ)^(1/8:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx]; norm_num
end MVFour.Inn

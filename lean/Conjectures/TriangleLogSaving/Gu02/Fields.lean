import Conjectures.TriangleLogSaving.Gu02.World
import Conjectures.TriangleLogSaving.Gu02.Low
import Conjectures.TriangleLogSaving.Gu02.Sky

open Finset Filter Real
open scoped Classical
namespace ShiftR

private theorem floorCost (x θ C : ℝ) (hx : 1 ≤ x) (hc : 1 ≤ C)
    (ha : 100000*C ≤ x^(1/4-θ)) (r : ℕ) (hr : 1 ≤ r) :
    100000*C*(x^θ)^r ≤ (x^((1:ℝ)/100))^(25*r) := by
  have hp : 0 < x := by linarith
  have hs := pow_le_pow_right₀ (show 1 ≤ 100000*C by linarith) hr
  rw [pow_one] at hs
  calc
    _ ≤ (x^(1/4-θ))^r*(x^θ)^r :=
      mul_le_mul_of_nonneg_right (hs.trans (pow_le_pow_left₀ (by positivity) ha r)) (by positivity)
    _ = _ := by
      rw [← mul_pow, ← rpow_add hp, sub_add_cancel, pow_mul,
        ← rpow_mul_natCast hp.le ((1:ℝ)/100) 25]
      norm_num

private theorem logCost (k n : ℕ) (θ : ℝ) (hk : 1 ≤ (k:ℝ)) (hn : 2^k ≤ n)
    (hs : 2 ≤ (k:ℝ)^(1-θ*3)) : ((k:ℝ)^θ)^3 ≤ log n := by
  have hp : 0 < (k:ℝ) := by linarith
  have h := log_le_log (by positivity : (0:ℝ) < 2^k) (by exact_mod_cast hn : (2:ℝ)^k ≤ n)
  rw [log_pow] at h
  rw [← rpow_mul_natCast hp.le, Nat.cast_ofNat]
  have h' := mul_le_mul_of_nonneg_right hs (show 0 ≤ (k:ℝ)^(θ*3) by positivity)
  rw [← rpow_add hp, sub_add_cancel, rpow_one] at h'
  nlinarith [Real.log_two_gt_d9]

theorem fields (β : ℝ) (hb : 0 < β) (hu : β < 1/4) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ h n m d e b : ℕ, Stage k h n m d e b →
      ∃ l t : ℝ, (k:ℝ)^β ≤ l ∧ FieldG k h n l t := by
  let θ := max β (24/100)
  have ht : θ < 1/4 := max_lt hu (by norm_num)
  have hβ : β ≤ θ := le_max_left _ _
  have hθ : 24/100 ≤ θ := le_max_right _ _
  have hp : 0 < θ := hb.trans_le hβ
  obtain ⟨C,hc,hlo⟩ := lows
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlo
  have grow (a : ℝ) (ha : 0 < a) (c : ℝ) : ∀ᶠ k : ℕ in atTop, c ≤ (k:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1,
    grow (1/100) (by norm_num) 1000, grow θ hp 2,
    grow (1/4-θ) (by linarith) (100000*C), grow (1-θ*3) (by linarith) 2,
    skies θ hp (by linarith) (1/100) (by norm_num)]
    with k hk hk1 high level cost scale roof h n m d e b w
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
  have kp : 0 < (k:ℝ) := by linarith
  have tk : ((k:ℝ)^((1:ℝ)/100))^100 = (k:ℝ) := by
    rw [← rpow_mul_natCast kp.le]
    norm_num
  obtain ⟨hn,hn'⟩ := w.bounds
  refine ⟨(k:ℝ)^θ, (k:ℝ)^((1:ℝ)/100), rpow_le_rpow_of_exponent_le k1 hβ,
    high, level, tk, ?_, ?_, ?_⟩
  · apply le_antisymm
    all_goals
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [← pow_mul, show 50*2 = 100 by decide, tk, ← Nat.cast_pow, ← w.kH]
  · intro r hr hr' D hd hf hav
    have hnN := hk.trans (Nat.lt_two_pow_self.le.trans hn)
    have low := hN n hnN _ level (logCost k n θ k1 hn scale) r hr hr' D hd hf hav
    refine (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 100000)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (floorCost _ _ _ k1 hc cost r hr) (by positivity)
  · intro D hd hd' ha
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (roof n hn hn' D hd hd' ha)
    rw [← rpow_mul_natCast kp.le, Nat.cast_sub (by omega : 1 ≤ 24*D.card)]
    push_cast
    apply rpow_le_rpow_of_exponent_le k1
    linarith only [mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℝ) D.card)]

end ShiftR

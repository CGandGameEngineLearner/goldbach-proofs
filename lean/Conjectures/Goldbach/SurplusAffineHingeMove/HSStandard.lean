import Conjectures.Goldbach.SurplusAffineHingeMove.HSCut
namespace NianAffineMove.HS
open Finset Filter
noncomputable section

def Scales : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ y : ℕ, 2 ≤ y ∧
    Real.log (m:ℝ) ≤ 32*Real.log ((y:ℝ)+1) ∧
    (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) * (Real.log m)^2 ≤ 18*m

def Raw : Prop :=
  ∀ (a B m y : ℕ), 0 < B → Even B → 2 ≤ y →
    (live a B m y).card ≤ 2*(m:ℝ) * V B y + (((y^8:ℕ):ℝ)*(1+Real.log (y^8:ℕ)))^2

lemma V_nn (B y : ℕ) : 0 ≤ V B y := by
  refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
  have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  rw [div_le_iff₀ (by linarith : 0 < (p:ℝ))]
  split <;> linarith

lemma standard (hs : Scales) (hr : Raw) : Standard := by
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  unfold Scales at hs
  unfold Standard
  filter_upwards [hs,hL] with m hm hlog
  change 1 ≤ Real.log m at hlog
  obtain ⟨y,hy,hscale,hfee⟩ := hm
  have hy' : (2:ℝ) ≤ y := by exact_mod_cast hy
  let r : ℝ := (y^8:ℕ)
  have hr1 : 1 ≤ r := by unfold r; exact_mod_cast (show 1 ≤ y^8 from Nat.one_le_pow _ _ (by omega))
  have hrl := Real.log_nonneg hr1
  have hp1 : 1 ≤ (1+Real.log r)^4 := one_le_pow₀ (by linarith)
  have he1 : 1 ≤ (Real.log m)^2 := one_le_pow₀ hlog
  have hyM : 3*y^3 ≤ m := by
    have h16 : 18*(3*(y:ℝ)^3) ≤ r^2 := by
      have h13 : (2:ℝ)^13 ≤ (y:ℝ)^13 := pow_le_pow_left₀ (by norm_num) hy' _
      unfold r
      rw [Nat.cast_pow]
      calc
        _ = 54*(y:ℝ)^3 := by ring
        _ ≤ (y:ℝ)^13 * (y:ℝ)^3 := mul_le_mul_of_nonneg_right (by linarith only [h13]) (by positivity)
        _ = _ := by ring
    have hmid : r^2 ≤ 18*(m:ℝ) := by
      have hstep : r^2 ≤ r^2*(1+Real.log r)^4 + 2*(y:ℝ) := by
        exact (le_mul_of_one_le_right (sq_nonneg _) hp1).trans (le_add_of_nonneg_right (by positivity))
      exact hstep.trans ((le_mul_of_one_le_right ((sq_nonneg _).trans hstep) he1).trans hfee)
    exact_mod_cast (show 3*(y:ℝ)^3 ≤ m by linarith only [h16,hmid])
  refine ⟨y,hy,hyM,?_⟩
  intro a B d hB he hd hd'
  have hL1 := zero_le_one.trans hlog
  have hf : ((r*(1+Real.log r))^2 + (y:ℝ)) * (Real.log m)^d ≤ 18*m := by
    rw [mul_pow]
    have hg : (1+Real.log r)^2 ≤ (1+Real.log r)^4 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    refine le_trans (mul_le_mul (add_le_add
      (mul_le_mul_of_nonneg_left hg (sq_nonneg r)) (show (y:ℝ) ≤ 2*(y:ℝ) by linarith))
        (pow_le_pow_right₀ hlog hd') (pow_nonneg hL1 _) (by positivity)) hfee
  have hs' : (Real.log m)^d ≤ 1024*(Real.log ((y:ℝ)+1))^d := by
    have hpow := pow_le_pow_left₀ hL1 hscale d
    rw [mul_pow] at hpow
    have h32 : (32:ℝ)^d ≤ 1024 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 32) hd').trans_eq (by norm_num)
    exact hpow.trans (mul_le_mul_of_nonneg_right h32
      (pow_nonneg (Real.log_nonneg (by linarith)) _))
  have hb := mul_le_mul_of_nonneg_left hs'
    (mul_nonneg (by positivity : 0 ≤ 2*(m:ℝ)) (V_nn B y))
  have hraw := hr a B m y hB he hy
  have hc := mul_le_mul_of_nonneg_right (add_le_add_left hraw (y:ℝ)) (pow_nonneg hL1 d)
  change (((live a B m y).card:ℝ) + y) * (Real.log m)^d ≤ _
  unfold r at hf
  linarith only [hc,hf,hb]

end
end NianAffineMove.HS

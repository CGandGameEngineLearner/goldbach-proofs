import Conjectures.Goldbach.PoleLong.PrimePool

/-! Explicit budget for the logarithmic energy test. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Radial Finset Filter

def target (Y : ℕ) : Prop :=
  8388608 * ((deg Y:ℝ)+1) * Real.log Y * energy (pool Y) ≤ (Y:ℝ)^2

def allowance (Y : ℕ) : ℝ := Real.log Y / (32*((deg Y:ℝ)+1))

theorem class_energy {Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30)
    (hl : 1 ≤ Real.log Y) (ht : target Y)
    (hc : (Y:ℝ) ≤ 512*(samples Y a).card*Real.log Y) :
    energy (samples Y a) ≤ ((samples Y a).card:ℝ)^2 * allowance Y := by
  refine (energy_mono (pool_proper Y) (sample_subset ha)).trans ?_
  unfold allowance
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 262144*Real.log Y by linarith)
  unfold target at ht
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2]

theorem exp_bound {Y : ℕ} (hy : 0 < Y) :
    Real.exp (16*deg Y*allowance Y) ≤ (Y:ℝ)^(1/2:ℝ) := by
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  rw [allowance,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [Real.log_natCast_nonneg Y]

theorem cost_budget : ∀ᶠ Y : ℕ in atTop,
    1 ≤ Real.log Y ∧
    512*Real.log Y * (4*cap Y * ((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y)) ≤ Y := by
  have small := (isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/10000000)
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually small,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
    with Y hy ht hl
  change 1 ≤ Real.log Y at hl
  refine ⟨hl,?_⟩
  have hL := Real.log_natCast_nonneg Y
  change ‖(Real.log Y)^((4:ℕ):ℝ)‖ ≤ 1/10000000 * ‖(Y:ℝ)^(1/2:ℝ)‖ at ht
  rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at ht
  have hd : (deg Y:ℝ) ≤ 2*Real.log Y := by
    unfold deg
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log Y)^(1/8:ℝ)),
      Real.rpow_le_self_of_one_le hl (by norm_num : (1/8:ℝ) ≤ 1)]
  have hcap : (cap Y:ℝ) ≤ 480*Real.log Y := by
    unfold cap
    push_cast
    linarith
  have hc : (deg Y:ℝ)+1 ≤ 3*Real.log Y := by linarith
  have hp : 512*Real.log Y * (4*cap Y * ((deg Y:ℝ)+1)^2) ≤ (Y:ℝ)^(1/2:ℝ) := by
    calc
      _ ≤ 512*Real.log Y * (4*(480*Real.log Y) * (3*Real.log Y)^2) := by gcongr
      _ ≤ _ := by linarith [pow_nonneg hL 4]
  rw [← mul_assoc]
  apply (mul_le_mul hp (exp_bound hy) (Real.exp_pos _).le (by positivity)).trans_eq
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem numeric_test {Y : ℕ} {S : Finset ℕ} (hl : 1 ≤ Real.log Y)
    (hb : 512*Real.log Y * (4*cap Y * ((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y)) ≤ Y)
    (hc : (Y:ℝ) ≤ 512*S.card*Real.log Y) :
    8*deg Y < S.card ∧
    (cap Y:ℝ) * (((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y)) ≤ (↑(S.card/4+1:ℕ):ℝ) := by
  have hh : 4*(cap Y:ℝ)*((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y) ≤ S.card := by
    apply le_of_mul_le_mul_left _ (show 0 < 512*Real.log Y by linarith)
    linarith
  constructor
  · have hu : (1:ℝ) ≤ ((deg Y:ℝ)+1)^2 * Real.exp (16*deg Y*allowance Y) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
        (Real.one_le_exp (by unfold allowance; have := Real.log_natCast_nonneg Y; positivity))
    have hv := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 4*cap Y by positivity)
    have hw : 4*(cap Y:ℝ) ≤ S.card := by linarith
    unfold cap at hw
    push_cast at hw
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (deg Y)]
  · have hr : (S.card:ℝ) ≤ 4*(↑(S.card/4+1:ℕ):ℝ) := by
      exact_mod_cast (show S.card ≤ 4*(S.card/4+1) by omega)
    linarith

end HeckeShadow.Jacobi

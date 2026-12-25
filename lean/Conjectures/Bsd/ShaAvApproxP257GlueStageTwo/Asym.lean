import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1

/-!
Money-free asymptotic toolkit for the platform scale parameters `Param` / `ParamV`
(port of the parts of OAI `ShaFiniteness.Base` and `ShaAV.SF.Base` used by `Seed`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

open Conjectures.Bsd.ShaAvCoarseV1.SAV Filter Real

/-! ## `Param` -/

theorem p_r_eq (u : Param) : u.r = 2 ^ u.t := (Param.pow2Aux _).2

theorem p_X_eq (u : Param) : u.X = (2 : ℝ) ^ u.t := by
  change ((u.r : ℕ) : ℝ) = _
  rw [p_r_eq, Nat.cast_pow, Nat.cast_ofNat]

theorem p_t_real_big (u : Param) : (1e100 : ℝ) + 1 ≤ u.t :=
  (Real.add_one_le_exp _).trans u.t_big

theorem p_t_ge (u : Param) : (10 : ℝ) ^ 100 ≤ u.t := by
  have := p_t_real_big u
  norm_num at this ⊢
  linarith

theorem p_t_pos (u : Param) : 0 < u.t := by
  have := p_t_ge u
  exact_mod_cast (show (0 : ℝ) < u.t by positivity)

theorem p_t_lt_X (u : Param) : (u.t : ℝ) < u.X := by
  rw [p_X_eq]
  exact_mod_cast Nat.lt_two_pow_self

theorem p_X_pos (u : Param) : 0 < u.X := by
  rw [p_X_eq]; positivity

theorem p_one_le_X (u : Param) : 1 ≤ u.X := by
  have h1 := p_t_lt_X u
  have h2 := p_t_ge u
  have : (1 : ℝ) ≤ 10 ^ 100 := one_le_pow₀ (by norm_num)
  linarith

theorem p_D_dyadic (u : Param) : u.D = 2 ^ ((100 * Param.B) * u.t) := (Param.pow2Aux _).2

theorem p_D_pos (u : Param) : 0 < u.D := by rw [p_D_dyadic]; exact Nat.two_pow_pos _

theorem p_D_real (u : Param) : (u.D : ℝ) = u.X ^ (100 * Param.B) := by
  rw [p_D_dyadic, p_X_eq, Nat.cast_pow, ← pow_mul, Nat.mul_comm]
  norm_num

theorem p_P_eq (u : Param) : u.P = u.X ^ 100 := rfl

theorem p_h_eq (u : Param) : u.h = u.t * Real.log 2 := by
  change Real.log u.X = _
  rw [p_X_eq, Real.log_pow]

theorem p_h_pos (u : Param) : 0 < u.h := by
  rw [p_h_eq]
  exact mul_pos (by exact_mod_cast p_t_pos u) (Real.log_pos (by norm_num))

theorem p_L_eq (u : Param) : u.L = u.h * 100 := rfl

theorem p_L_pos (u : Param) : 0 < u.L := by
  rw [p_L_eq]; exact mul_pos (p_h_pos u) (by norm_num)

/-! ## `ParamV` -/

namespace V

variable (u : ParamV)

theorem t_eq : u.t = u.i * u.dim := u.t_eq'

theorem t_pos : 0 < u.t := p_t_pos u.base

theorem t_ge : (10 : ℝ) ^ 100 ≤ u.t := p_t_ge u.base

theorem X_eq : u.X = (2 : ℝ) ^ u.t := p_X_eq u.base

theorem X_pos : 0 < u.X := p_X_pos u.base

theorem one_le_X : 1 ≤ u.X := p_one_le_X u.base

theorem t_lt_X : (u.t : ℝ) < u.X := p_t_lt_X u.base

theorem h_pos : 0 < u.h := p_h_pos u.base

theorem L_pos : 0 < u.L := p_L_pos u.base

theorem Y_le_t : (u.Y : ℝ) ≤ u.t := by
  have ht : (1 : ℝ) ≤ u.t := le_trans (one_le_pow₀ (by norm_num)) (t_ge u)
  refine u.y_small.trans ?_
  calc (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    _ = u.t := Real.rpow_one _

theorem Y_le_t_nat : u.Y ≤ u.t := by exact_mod_cast Y_le_t u

theorem Y_ge : (10 : ℝ) ^ 100 ≤ u.Y := by
  have := (Real.add_one_le_exp (1e100 : ℝ)).trans u.y_big
  norm_num at this ⊢
  linarith

theorem Y_pos : 0 < u.Y := by
  have := Y_ge u
  exact_mod_cast (show (0 : ℝ) < u.Y by positivity)

theorem Y_lt_X : (u.Y : ℝ) < u.X := by
  have h1 := Y_le_t u
  have h2 := t_lt_X u
  linarith

theorem stepsAux_le : stepsAux u.dim ≤ u.Y := u.steps_bound

theorem dim_le_Y : u.dim ≤ u.Y := by
  refine le_trans ?_ u.steps_bound
  unfold stepsAux
  have h1 : 1 ≤ 100 * (1 + u.dim) * Param.B :=
    Nat.one_le_iff_ne_zero.mpr (by simp [Param.B])
  nlinarith [u.dim_pos]

theorem big_r : u.big.r = u.r ^ (1 + u.dim) := by
  change Param.r u.big = Param.r u.base ^ (1 + u.dim)
  rw [p_r_eq, p_r_eq, ← pow_mul]; rfl

theorem big_X : u.big.X = u.X ^ (1 + u.dim) := by
  change Param.X u.big = Param.X u.base ^ (1 + u.dim)
  rw [p_X_eq, p_X_eq, ← pow_mul]; rfl

theorem P_eq : u.P = u.X ^ (100 * (1 + u.dim)) := by
  change u.big.X ^ 100 = _
  rw [big_X, ← pow_mul, Nat.mul_comm]

theorem P_pos : 0 < u.P := by rw [P_eq]; exact pow_pos (X_pos u) _

theorem X_le_P : u.X ≤ u.P := by
  rw [P_eq]
  exact le_self_pow₀ (one_le_X u) (by have := u.dim_pos; omega)

theorem X100_le_P : u.X ^ 100 ≤ u.P := by
  rw [P_eq]
  exact pow_le_pow_right₀ (one_le_X u) (Nat.le_mul_of_pos_right _ (by omega))

theorem one_le_P : 1 ≤ u.P := by
  exact le_trans (one_le_X u) (X_le_P u)

set_option maxRecDepth 100000 in
theorem Y_lt_P : (u.Y : ℝ) < u.P := by
  exact lt_of_lt_of_le (Y_lt_X u) (X_le_P u)

theorem logP_eq : Real.log u.P = (100 * (1 + u.dim) : ℕ) * u.h := by
  rw [P_eq, Real.log_pow]; rfl

theorem D_dyadic : u.D = 2 ^ ((100 * Param.B) * u.big.t) := p_D_dyadic u.big

theorem D_pos : 0 < u.D := p_D_pos u.big

theorem D_real : (u.D : ℝ) = u.P ^ Param.B := by
  unfold ParamV.D ParamV.P
  rw [p_D_real, p_P_eq, ← pow_mul]

theorem f_def : u.f = u.X ^ 60 / u.P := rfl

/-! ## Filters -/

variable {g₀ : ℕ}

theorem tendsto_Y : Tendsto ParamV.Y (largeV g₀) atTop :=
  tendsto_comap.mono_left inf_le_left

theorem eventually_dim : ∀ᶠ u in largeV g₀, u.dim = g₀ :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem eventual_nat (c : ℕ) : ∀ᶠ u in largeV g₀, c ≤ u.Y :=
  tendsto_Y.eventually (eventually_ge_atTop c)

theorem eventual_real (c : ℝ) : ∀ᶠ u in largeV g₀, c ≤ u.Y :=
  (tendsto_natCast_atTop_atTop.comp tendsto_Y).eventually (eventually_ge_atTop c)

theorem eventual_L (c : ℝ) : ∀ᶠ u in largeV g₀, c ≤ u.L := by
  filter_upwards [eventual_real (g₀ := g₀) c] with u hu
  have h1 : (u.t : ℝ) ≤ u.h * 2 := by
    change (u.t : ℝ) ≤ u.base.h * 2
    rw [p_h_eq]
    have : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have ht : (0 : ℝ) ≤ u.t := by positivity
    nlinarith
  change c ≤ u.base.h * 100
  have h2 : 0 ≤ u.base.h := (p_h_pos u.base).le
  have := Y_le_t u
  change (u.t : ℝ) ≤ u.base.h * 2 at h1
  linarith

end V

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

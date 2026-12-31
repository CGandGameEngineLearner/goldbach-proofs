import Conjectures.Bsd.ShaAvCoarsePoincareReduction
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M11aSpecGlue
-- SPDX-License-Identifier: Apache-2.0

-- Scale
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
and CGandGameEngineLearner/goldbach-proofs, Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV,
M01Edge and M03Edge. Modified to use the finite parameter definitions from
Conjectures.Bsd.ShaAvCoarseV1. https://www.apache.org/licenses/LICENSE-2.0
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvCoarseV1.SAV
open Filter

namespace Param
def C0Bc : ℝ := 1e20
def r0Bc : ℝ := 64 * C0Bc

theorem r_eqBc (u : Param) : u.r = 2 ^ u.t := (pow2Aux _).2

variable (u : Param)

theorem t_posBc : 0 < u.t := by
  have h : (0 : ℝ) < u.t := lt_of_lt_of_le (Real.exp_pos _) u.t_big
  exact_mod_cast h

theorem r_posBc : 0 < u.r := by rw [r_eqBc]; exact Nat.two_pow_pos _

instance avBc008Line32 : NeZero u.r := ⟨u.r_posBc.ne'⟩

theorem D_dyadicBc : u.D = 2 ^ ((100 * B) * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `D_dyadic` or `D_real`
to avoid unification hazards. -/
theorem D_eqBc : u.D = u.r ^ (100 * B) := by
  rw [r_eqBc, ← pow_mul, D_dyadicBc]
  exact congrArg _ (Nat.mul_comm ..)

theorem D_realBc : (u.D : ℝ) = u.X ^ ((100 * B) : ℕ) := by
  rw [D_eqBc, Nat.cast_pow]
  rfl

theorem D_posBc : 0 < u.D := by rw [D_dyadicBc]; exact Nat.two_pow_pos _

instance avBc008Line48 : NeZero u.D := ⟨u.D_posBc.ne'⟩

theorem d_dyadicBc : u.d = 2 ^ (10000 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `d_dyadic` or `d_real`
to avoid unification hazards. -/
theorem d_eqBc : u.d = u.r ^ 10000 := by
  rw [r_eqBc, ← pow_mul, d_dyadicBc]
  exact congrArg _ (Nat.mul_comm ..)

theorem d_realBc : (u.d : ℝ) = u.X ^ (10000 : ℕ) := by
  rw [d_eqBc, Nat.cast_pow]
  rfl

theorem d_posBc : 0 < u.d := by rw [d_dyadicBc]; exact Nat.two_pow_pos _

instance avBc008Line64 : NeZero u.d := ⟨u.d_posBc.ne'⟩

theorem W_dyadicBc : u.W = 2 ^ (6000100 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `W_dyadic` or `W_real`
to avoid unification hazards. -/
theorem W_eqBc : u.W = u.r ^ 6000100 := by
  rw [r_eqBc, ← pow_mul, W_dyadicBc]
  exact congrArg _ (Nat.mul_comm ..)

theorem W_realBc : (u.W : ℝ) = u.X ^ (6000100 : ℕ) := by
  rw [W_eqBc, Nat.cast_pow]
  rfl

theorem W_posBc : 0 < u.W := by rw [W_dyadicBc]; exact Nat.two_pow_pos _

instance avBc008Line80 : NeZero u.W := ⟨u.W_posBc.ne'⟩

theorem X_posBc : 0 < u.X := by unfold X; exact_mod_cast u.r_posBc

theorem P_posBc : 0 < u.P := by
  have hx : 0 < u.X := u.X_posBc
  dsimp [P]; positivity

theorem h_posBc : 0 < u.h := by
  rw [h, X, r_eqBc, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_pos (by exact_mod_cast u.t_posBc) (Real.log_pos (by norm_num))

theorem L_posBc : 0 < u.L := mul_pos u.h_posBc (by norm_num)

end Param

namespace ParamV
open Param
variable (u : ParamV)
lemma t_bigBc : Real.exp 1e100 ≤ u.t := u.base.t_big
lemma t_eqBc : u.t = u.i * u.dim := u.t_eq'
lemma t_posBc : 0 < u.t := u.base.t_posBc
lemma r_eqBc : u.r = 2 ^ u.t := u.base.r_eqBc
lemma r_posBc : 0 < u.r := u.base.r_posBc
lemma X_posBc : 0 < u.X := u.base.X_posBc
lemma h_posBc : 0 < u.h := u.base.h_posBc
lemma L_posBc : 0 < u.L := u.base.L_posBc

lemma Y_posBc : 0 < u.Y := by
  have h : (0 : ℝ) < u.Y := lt_of_lt_of_le (Real.exp_pos _) u.y_big
  exact_mod_cast h

instance avBc008Line112 : NeZero u.dim := ⟨u.dim_pos.ne'⟩
instance avBc008Line113 : NeZero u.Y := ⟨u.Y_posBc.ne'⟩

def strideBc := 100 * (1 + u.dim) * B
def stepsBc := u.strideBc * (2 * u.dim)

lemma stride_posBc : 0 < u.strideBc := by unfold strideBc B; positivity
lemma steps_posBc : 0 < u.stepsBc := mul_pos u.stride_posBc (by have := u.dim_pos; omega)
lemma steps_boundsBc : 1 ≤ u.stepsBc ∧ u.stepsBc ≤ u.Y :=
  ⟨u.steps_posBc, u.steps_bound⟩

lemma stride_boundsBc : 1 ≤ u.strideBc ∧ u.strideBc ≤ u.Y := by
  refine ⟨u.stride_posBc, le_trans ?_ u.steps_boundsBc.2⟩
  unfold stepsBc
  exact Nat.le_mul_of_pos_right _ (by have := u.dim_pos; omega)

lemma dim_boundsBc : 1 ≤ u.dim ∧ u.dim ≤ u.Y := by
  refine ⟨u.dim_pos, le_trans ?_ u.steps_boundsBc.2⟩
  unfold stepsBc
  exact le_trans (by omega : u.dim ≤ 2 * u.dim) (Nat.le_mul_of_pos_left _ u.stride_posBc)

instance avBc008Line133 : NeZero u.strideBc := ⟨u.stride_posBc.ne'⟩
instance avBc008Line134 : NeZero u.stepsBc := ⟨u.steps_posBc.ne'⟩

def RBc : ℕ := pow2Aux u.i
lemma R_eqBc : u.RBc = 2 ^ u.i := (pow2Aux _).2
lemma R_posBc : 0 < u.RBc := by rw [R_eqBc]; exact Nat.two_pow_pos _
instance avBc008Line139 : NeZero u.RBc := ⟨u.R_posBc.ne'⟩

lemma r_eqBc' : u.r = u.RBc ^ u.dim := by rw [r_eqBc, R_eqBc, t_eqBc, pow_mul]

lemma h_eqBc : u.h = u.dim * Real.log u.RBc := by
  change Real.log (u.r : ℝ) = _
  rw [u.r_eqBc', Nat.cast_pow, Real.log_pow]

lemma R_boundsBc :
    u.L ^ (0.9 : ℝ) ≤ Real.log u.RBc ∧ u.RBc ≤ u.r ∧ 1 ≤ u.RBc := by
  refine ⟨?_, ?_, u.R_posBc⟩
  · have h1 := u.h_posBc
    have hL : u.L = 100 * u.h := by unfold ParamV.L Param.L; ring
    have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_boundsBc.2
    have hys : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hh : (0.69 : ℝ) * u.t ≤ u.h := by
      have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eqBc]
      have hheq : u.h = Real.log u.X := rfl
      rw [hheq, hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      nlinarith
    have hlogR : Real.log u.RBc = u.h / u.dim := by
      rw [u.h_eqBc]; field_simp [show (u.dim : ℝ) ≠ 0 by exact_mod_cast u.dim_pos.ne']
    have htpos : (0 : ℝ) < u.t := by exact_mod_cast u.t_posBc
    have htbig : (1e20 : ℝ) ≤ u.t := le_trans (by
      calc (1e20 : ℝ) = Real.exp (Real.log 1e20) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp 1e100 := Real.exp_le_exp.mpr (by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1e20 by norm_num); linarith)) u.t_bigBc
    have hY_le : (u.Y : ℝ) ≤ u.h ^ (0.01 : ℝ) := by
      calc (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := hys
        _ ≤ (u.t : ℝ) ^ (0.01 : ℝ) * (0.69 : ℝ) ^ (0.01 : ℝ) := by
          rw [show (0.01 : ℝ) = 1e-8 + (0.01 - 1e-8) by norm_num, Real.rpow_add htpos]
          rw [show (0.69 : ℝ) ^ ((1e-8 : ℝ) + (0.01 - 1e-8)) = (0.69 : ℝ) ^ (0.01 : ℝ) by congr 1; norm_num]
          rw [mul_assoc]; refine le_mul_of_one_le_right (Real.rpow_nonneg htpos.le _) ?_
          have h1c : (1 : ℝ) ≤ ((1e20 : ℝ) ^ (0.01 - 1e-8 : ℝ)) * (0.69 : ℝ) ^ (0.01 : ℝ) := by
            rw [← Real.log_nonneg_iff (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
            have hla : (2 : ℝ) ≤ Real.log 1e20 := by
              rw [Real.le_log_iff_exp_le (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
              nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
            have hlb : (-1 : ℝ) ≤ Real.log 0.69 := by
              rw [Real.le_log_iff_exp_le (by norm_num)]
              calc Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
                _ ≤ 0.69 := by have := Real.exp_one_gt_d9; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
            linarith
          exact le_trans h1c (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) htbig (by norm_num)) (by positivity))
        _ = (0.69 * u.t : ℝ) ^ (0.01 : ℝ) := by rw [Real.mul_rpow (by norm_num) htpos.le, mul_comm]
        _ ≤ u.h ^ (0.01 : ℝ) := Real.rpow_le_rpow (by positivity) hh (by norm_num)
    rw [hlogR, le_div_iff₀ (by exact_mod_cast u.dim_pos)]
    have hLpos : 0 < u.L := u.L_posBc
    calc u.L ^ (0.9 : ℝ) * u.dim
        ≤ u.L ^ (0.9 : ℝ) * u.h ^ (0.01 : ℝ) := mul_le_mul_of_nonneg_left (le_trans hdim hY_le) (by positivity)
      _ ≤ u.L ^ (0.9 : ℝ) * u.L ^ (0.01 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1.le (by linarith) (by norm_num)) (by positivity)
      _ = u.L ^ (0.91 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
      _ ≤ u.h := by
          have hLbig : (1000 : ℝ) ^ 12 ≤ u.L := by
            have h1e : (1e40 : ℝ) ≤ u.t := le_trans (by
              calc (1e40 : ℝ) = Real.exp (Real.log 1e40) := (Real.exp_log (by norm_num)).symm
                _ ≤ Real.exp 1e100 := Real.exp_le_exp.mpr (by
                  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1e40 by norm_num); linarith)) u.t_bigBc
            linarith
          rw [show u.h = u.L / 100 by linarith, le_div_iff₀ (by norm_num)]
          have hsplit : u.L ^ (0.91 : ℝ) * 100 = u.L * (100 * u.L ^ (-(0.09 : ℝ))) := by
            have : u.L ^ (0.91 : ℝ) = u.L * u.L ^ (-(0.09 : ℝ)) := by
              rw [show u.L * u.L ^ (-(0.09 : ℝ)) = u.L ^ (1 : ℝ) * u.L ^ (-(0.09 : ℝ)) by rw [Real.rpow_one],
                ← Real.rpow_add hLpos]; norm_num
            rw [this]; ring
          rw [hsplit]
          refine mul_le_of_le_one_right hLpos.le ?_
          rw [Real.rpow_neg hLpos.le, mul_inv_le_iff₀ (by positivity), one_mul]
          have h100 : (100 : ℝ) ≤ ((1000 : ℝ) ^ 12) ^ (0.09 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            calc (100 : ℝ) ≤ (1000 : ℝ) ^ (1 : ℝ) := by norm_num
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          exact le_trans h100 (Real.rpow_le_rpow (by norm_num) hLbig (by norm_num))
  rw [u.r_eqBc']
  exact Nat.le_self_pow u.dim_pos.ne' _

set_option maxRecDepth 8192 in
lemma P_posBc : 0 < u.P := by rw [P]; exact u.big.P_posBc
lemma big_rBc : u.big.r = u.r ^ (1 + u.dim) := by
  rw [Param.r_eqBc, u.r_eqBc, ← pow_mul]; rfl
lemma big_XBc : u.big.X = u.X ^ (1 + u.dim) := by
  rw [Param.X, u.big_rBc, Nat.cast_pow]; rfl
lemma P_eqBc : u.P = u.X ^ (100 * (1 + u.dim)) := by
  rw [P, Param.P, u.big_XBc, ← pow_mul, Nat.mul_comm]
lemma logP_eqBc : Real.log u.P = (1 + u.dim : ℝ) * u.L := by
  rw [u.P_eqBc, Real.log_pow]
  change _ = _ * (Real.log u.X * 100)
  push_cast
  ring

lemma P_boundsBc :
    u.X ^ 100 ≤ u.P ∧ Real.log u.P ≤ u.L ^ (1.000001 : ℝ) := by
  constructor
  · rw [u.P_eqBc]
    exact pow_le_pow_right₀ (show (1 : ℝ) ≤ u.X by change (1 : ℝ) ≤ u.r; rw [u.r_eqBc]; exact_mod_cast Nat.one_le_two_pow) (Nat.le_mul_of_pos_right _ (by omega))
  rw [u.logP_eqBc]
  have h1 := u.h_posBc
  have hL : u.L = 100 * u.h := by unfold ParamV.L Param.L; ring
  have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_boundsBc.2
  have htpos : (0 : ℝ) < u.t := by exact_mod_cast u.t_posBc
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh : (0.69 : ℝ) * u.t ≤ u.h := by
    have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eqBc]
    have hheq : u.h = Real.log u.X := rfl
    rw [hheq, hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith
  have hLpos : 0 < u.L := u.L_posBc
  have h_le : 1 + (u.dim : ℝ) ≤ 2 * (u.t : ℝ) ^ (1e-8 : ℝ) := by
    have h1Y : (1 : ℝ) ≤ u.Y := by exact_mod_cast u.Y_posBc
    linarith [u.y_small]
  have h2t : 2 * (u.t : ℝ) ^ (1e-8 : ℝ) ≤ u.L ^ (0.000001 : ℝ) := by
    have htb : (Real.exp 1e10) ≤ u.t := le_trans (Real.exp_le_exp.mpr (by norm_num)) u.t_bigBc
    have hLbig : Real.exp 1e10 ≤ u.L := le_trans htb (by linarith)
    calc 2 * (u.t : ℝ) ^ (1e-8 : ℝ)
        ≤ 2 * u.L ^ (1e-8 : ℝ) := by gcongr; linarith
      _ ≤ u.L ^ (0.000001 - 1e-8 : ℝ) * u.L ^ (1e-8 : ℝ) := by
          gcongr
          have h2 : (2 : ℝ) ≤ (Real.exp 1e10) ^ (0.000001 - 1e-8 : ℝ) := by
            rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow (Real.exp_pos _), Real.log_exp]
            linarith [Real.log_two_lt_d9]
          exact le_trans h2 (Real.rpow_le_rpow (Real.exp_pos _).le hLbig (by norm_num))
      _ = u.L ^ (0.000001 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
  calc (1 + (u.dim : ℝ)) * u.L ≤ u.L ^ (0.000001 : ℝ) * u.L := by gcongr; linarith
    _ = u.L ^ (1.000001 : ℝ) := by conv_rhs => rw [show (1.000001 : ℝ) = 0.000001 + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_one]

set_option maxRecDepth 8192 in
lemma f_posBc : 0 < u.f := by rw [f]; exact div_pos (pow_pos u.X_posBc _) u.P_posBc

lemma D_eqBc : u.D = u.r ^ u.strideBc := by
  rw [D, Param.D_eqBc, u.big_rBc, ← pow_mul]
  rw [strideBc, Nat.mul_left_comm, Nat.mul_assoc]
lemma D_dyadicBc : u.D = 2 ^ (u.strideBc * u.t) := by
  rw [u.D_eqBc, u.r_eqBc, ← pow_mul, Nat.mul_comm]
lemma D_posBc : 0 < u.D := u.big.D_posBc
instance avBc008Line275 : NeZero u.D := ⟨u.D_posBc.ne'⟩

lemma D_realBc : (u.D : ℝ) = u.P ^ B := by
  rw [D, Param.D_realBc, P, Param.P, ← pow_mul]

lemma d_eqBc : u.d = u.big.r ^ 10000 := u.big.d_eqBc
lemma d_dyadicBc : u.d = 2 ^ (10000 * u.big.t) := u.big.d_dyadicBc
lemma d_posBc : 0 < u.d := u.big.d_posBc
instance avBc008Line283 : NeZero u.d := ⟨u.d_posBc.ne'⟩

lemma d_realBc : (u.d : ℝ) = u.P ^ 100 := by
  rw [d, Param.d_realBc, P, Param.P, ← pow_mul]

lemma W_eqBc : u.W = u.big.r ^ 6000100 := u.big.W_eqBc
lemma W_dyadicBc : u.W = 2 ^ (6000100 * u.big.t) := u.big.W_dyadicBc
lemma W_posBc : 0 < u.W := u.big.W_posBc
instance avBc008Line291 : NeZero u.W := ⟨u.W_posBc.ne'⟩

lemma W_realBc : (u.W : ℝ) = u.P ^ 60001 := by
  rw [W, Param.W_realBc, P, Param.P, ← pow_mul]

abbrev ΓBc := Fin (2 * u.dim) → ZMod u.D
abbrev BoxBc := Fin u.d → Fin u.W

lemma card_ΓBc : Nat.card u.ΓBc = u.D ^ (2 * u.dim) := by
  rw [ΓBc, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

def gBc := Real.log (Nat.card u.ΓBc)
lemma g_eqBc : u.gBc = (u.stepsBc : ℝ) * u.h := by
  rw [gBc, u.card_ΓBc, u.D_eqBc, ← pow_mul, Nat.cast_pow, Real.log_pow]
  rfl

lemma g_posBc : 0 < u.gBc := by rw [g_eqBc]; exact mul_pos (by exact_mod_cast u.steps_posBc) u.h_posBc

end ParamV
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

-- Finite
section
/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV.SF.Grid, Jets.Arena and Switches, for the verified finite-data interface.
Licensed under Apache 2.0 at https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV

namespace GridV
variable {dim n m : ℕ}
lemma coe_incBc (h : n ∣ m) (x : GridV dim n) : (inc h x : Xtor dim) = x := rfl
lemma killedBc (x : GridV dim n) : n • x = 0 := Subtype.ext x.val_killed
variable [NeZero n]
lemma coord_valBc (v : Fin (2 * dim) → ZMod n) (i) :
    (ofCoord v).val i = ZMod.toAddCircle (v i) := rfl
lemma cardBc : Fintype.card (GridV dim n) = n ^ (2 * dim) := by
  rw [← Fintype.card_congr ofCoord.toEquiv]
  simp [ZMod.card]
end GridV

instance zoneZeroBc {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : ArenaV u K) : Zero B.Zone := B.zero

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable {B : ArenaV u K} {M : Type}
namespace SwitchV
variable {T T' : Type*}

theorem Realizes.monoBc {S : SwitchV B M} {ev sh a} (h : S.Realizes ev sh (T := T) a)
    {a' : VPlace K B.p → M → T'} (f : VPlace K B.p → T' → T)
    (hf : ∀ v m, f v (a' v m) = a v m) : S.Realizes ev sh a' where
  mass := h.mass
  branches w hw := by
    obtain ⟨A, hA, h'⟩ := h.branches w hw
    refine ⟨A, hA, fun σ hσ ha => ?_⟩
    obtain ⟨t, ht, χ, hχ⟩ := h' σ hσ ha
    refine ⟨t, ht, χ ∘ f (VPlace.mk (w.comp σ)), fun m => ?_⟩
    rw [Function.comp_apply, hf, hχ]
end SwitchV
end Conjectures.Bsd.ShaAvArenaV2

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
open Conjectures.Bsd.ShaAvArenaV2 Param

variable (u : ParamV)
abbrev capBc : ℕ := pCap u
abbrev IndexBc := pIndex u
abbrev dFBc : ℕ := pdF u
abbrev lvlBc := pLvl u
abbrev allowanceBc := pAllowance u
abbrev GridBc := GridV u.dim

lemma cap_dyadicBc : u.capBc = 2 ^ ((100 * A) * u.big.t) := (pow2Aux _).2

set_option maxRecDepth 8192 in
lemma cap_realBc : (u.capBc : ℝ) = u.P ^ A := by
  rw [cap_dyadicBc, P, Param.P, ← pow_mul, Param.X, Param.r_eqBc, Nat.cast_pow, Nat.cast_pow,
    ← pow_mul, Nat.mul_comm]

lemma dF_dyadicBc : u.dFBc = 2 ^ (u.t * 5) := by rw [dFBc, pdF, r_eqBc, ← pow_mul]

instance neZeroFBc : NeZero (pdF u) := ⟨by rw [pdF]; exact pow_ne_zero _ u.r_posBc.ne'⟩
instance neZeroLvlBc (i : u.IndexBc) : NeZero (pLvl u i) := by
  cases i <;> unfold pLvl <;> infer_instance

lemma dF_dvdBc : u.dFBc ∣ u.D := by
  rw [dFBc, pdF, u.D_eqBc]
  apply pow_dvd_pow
  unfold strideBc Param.B
  omega

lemma lvl_dvdBc (i : u.IndexBc) : u.lvlBc i ∣ u.D := by
  cases i
  · exact u.dF_dvdBc
  · exact dvd_rfl

end Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
end
end

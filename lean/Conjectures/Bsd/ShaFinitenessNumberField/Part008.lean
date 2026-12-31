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
def C0 : ℝ := 1e20
def r0 : ℝ := 64 * C0

theorem r_eq (u : Param) : u.r = 2 ^ u.t := (pow2Aux _).2

variable (u : Param)

theorem t_pos : 0 < u.t := by
  have h : (0 : ℝ) < u.t := lt_of_lt_of_le (Real.exp_pos _) u.t_big
  exact_mod_cast h

theorem r_pos : 0 < u.r := by rw [r_eq]; exact Nat.two_pow_pos _

instance : NeZero u.r := ⟨u.r_pos.ne'⟩

theorem D_dyadic : u.D = 2 ^ ((100 * B) * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `D_dyadic` or `D_real`
to avoid unification hazards. -/
theorem D_eq : u.D = u.r ^ (100 * B) := by
  rw [r_eq, ← pow_mul, D_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem D_real : (u.D : ℝ) = u.X ^ ((100 * B) : ℕ) := by
  rw [D_eq, Nat.cast_pow]
  rfl

theorem D_pos : 0 < u.D := by rw [D_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.D := ⟨u.D_pos.ne'⟩

theorem d_dyadic : u.d = 2 ^ (10000 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `d_dyadic` or `d_real`
to avoid unification hazards. -/
theorem d_eq : u.d = u.r ^ 10000 := by
  rw [r_eq, ← pow_mul, d_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem d_real : (u.d : ℝ) = u.X ^ (10000 : ℕ) := by
  rw [d_eq, Nat.cast_pow]
  rfl

theorem d_pos : 0 < u.d := by rw [d_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.d := ⟨u.d_pos.ne'⟩

theorem W_dyadic : u.W = 2 ^ (6000100 * u.t) := (pow2Aux _).2

/-- NB the RHS is a high power in ℕ; prefer `W_dyadic` or `W_real`
to avoid unification hazards. -/
theorem W_eq : u.W = u.r ^ 6000100 := by
  rw [r_eq, ← pow_mul, W_dyadic]
  exact congrArg _ (Nat.mul_comm ..)

theorem W_real : (u.W : ℝ) = u.X ^ (6000100 : ℕ) := by
  rw [W_eq, Nat.cast_pow]
  rfl

theorem W_pos : 0 < u.W := by rw [W_dyadic]; exact Nat.two_pow_pos _

instance : NeZero u.W := ⟨u.W_pos.ne'⟩

theorem X_pos : 0 < u.X := by unfold X; exact_mod_cast u.r_pos

theorem P_pos : 0 < u.P := by
  have hx : 0 < u.X := u.X_pos
  dsimp [P]; positivity

theorem h_pos : 0 < u.h := by
  rw [h, X, r_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  exact mul_pos (by exact_mod_cast u.t_pos) (Real.log_pos (by norm_num))

theorem L_pos : 0 < u.L := mul_pos u.h_pos (by norm_num)

end Param

namespace ParamV
open Param
variable (u : ParamV)
lemma t_big : Real.exp 1e100 ≤ u.t := u.base.t_big
lemma t_eq : u.t = u.i * u.dim := u.t_eq'
lemma t_pos : 0 < u.t := u.base.t_pos
lemma r_eq : u.r = 2 ^ u.t := u.base.r_eq
lemma r_pos : 0 < u.r := u.base.r_pos
lemma X_pos : 0 < u.X := u.base.X_pos
lemma h_pos : 0 < u.h := u.base.h_pos
lemma L_pos : 0 < u.L := u.base.L_pos

lemma Y_pos : 0 < u.Y := by
  have h : (0 : ℝ) < u.Y := lt_of_lt_of_le (Real.exp_pos _) u.y_big
  exact_mod_cast h

instance : NeZero u.dim := ⟨u.dim_pos.ne'⟩
instance : NeZero u.Y := ⟨u.Y_pos.ne'⟩

def stride := 100 * (1 + u.dim) * B
def steps := u.stride * (2 * u.dim)

lemma stride_pos : 0 < u.stride := by unfold stride B; positivity
lemma steps_pos : 0 < u.steps := mul_pos u.stride_pos (by have := u.dim_pos; omega)
lemma steps_bounds : 1 ≤ u.steps ∧ u.steps ≤ u.Y :=
  ⟨u.steps_pos, u.steps_bound⟩

lemma stride_bounds : 1 ≤ u.stride ∧ u.stride ≤ u.Y := by
  refine ⟨u.stride_pos, le_trans ?_ u.steps_bounds.2⟩
  unfold steps
  exact Nat.le_mul_of_pos_right _ (by have := u.dim_pos; omega)

lemma dim_bounds : 1 ≤ u.dim ∧ u.dim ≤ u.Y := by
  refine ⟨u.dim_pos, le_trans ?_ u.steps_bounds.2⟩
  unfold steps
  exact le_trans (by omega : u.dim ≤ 2 * u.dim) (Nat.le_mul_of_pos_left _ u.stride_pos)

instance : NeZero u.stride := ⟨u.stride_pos.ne'⟩
instance : NeZero u.steps := ⟨u.steps_pos.ne'⟩

def R : ℕ := pow2Aux u.i
lemma R_eq : u.R = 2 ^ u.i := (pow2Aux _).2
lemma R_pos : 0 < u.R := by rw [R_eq]; exact Nat.two_pow_pos _
instance : NeZero u.R := ⟨u.R_pos.ne'⟩

lemma r_eq' : u.r = u.R ^ u.dim := by rw [r_eq, R_eq, t_eq, pow_mul]

lemma h_eq : u.h = u.dim * Real.log u.R := by
  change Real.log (u.r : ℝ) = _
  rw [u.r_eq', Nat.cast_pow, Real.log_pow]

lemma R_bounds :
    u.L ^ (0.9 : ℝ) ≤ Real.log u.R ∧ u.R ≤ u.r ∧ 1 ≤ u.R := by
  refine ⟨?_, ?_, u.R_pos⟩
  · have h1 := u.h_pos
    have hL : u.L = 100 * u.h := by unfold ParamV.L Param.L; ring
    have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_bounds.2
    have hys : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hh : (0.69 : ℝ) * u.t ≤ u.h := by
      have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
      have hheq : u.h = Real.log u.X := rfl
      rw [hheq, hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      nlinarith
    have hlogR : Real.log u.R = u.h / u.dim := by
      rw [u.h_eq]; field_simp [show (u.dim : ℝ) ≠ 0 by exact_mod_cast u.dim_pos.ne']
    have htpos : (0 : ℝ) < u.t := by exact_mod_cast u.t_pos
    have htbig : (1e20 : ℝ) ≤ u.t := le_trans (by
      calc (1e20 : ℝ) = Real.exp (Real.log 1e20) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp 1e100 := Real.exp_le_exp.mpr (by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1e20 by norm_num); linarith)) u.t_big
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
    have hLpos : 0 < u.L := u.L_pos
    calc u.L ^ (0.9 : ℝ) * u.dim
        ≤ u.L ^ (0.9 : ℝ) * u.h ^ (0.01 : ℝ) := mul_le_mul_of_nonneg_left (le_trans hdim hY_le) (by positivity)
      _ ≤ u.L ^ (0.9 : ℝ) * u.L ^ (0.01 : ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1.le (by linarith) (by norm_num)) (by positivity)
      _ = u.L ^ (0.91 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
      _ ≤ u.h := by
          have hLbig : (1000 : ℝ) ^ 12 ≤ u.L := by
            have h1e : (1e40 : ℝ) ≤ u.t := le_trans (by
              calc (1e40 : ℝ) = Real.exp (Real.log 1e40) := (Real.exp_log (by norm_num)).symm
                _ ≤ Real.exp 1e100 := Real.exp_le_exp.mpr (by
                  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1e40 by norm_num); linarith)) u.t_big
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
  rw [u.r_eq']
  exact Nat.le_self_pow u.dim_pos.ne' _

set_option maxRecDepth 8192 in
lemma P_pos : 0 < u.P := by rw [P]; exact u.big.P_pos
lemma big_r : u.big.r = u.r ^ (1 + u.dim) := by
  rw [Param.r_eq, u.r_eq, ← pow_mul]; rfl
lemma big_X : u.big.X = u.X ^ (1 + u.dim) := by
  rw [Param.X, u.big_r, Nat.cast_pow]; rfl
lemma P_eq : u.P = u.X ^ (100 * (1 + u.dim)) := by
  rw [P, Param.P, u.big_X, ← pow_mul, Nat.mul_comm]
lemma logP_eq : Real.log u.P = (1 + u.dim : ℝ) * u.L := by
  rw [u.P_eq, Real.log_pow]
  change _ = _ * (Real.log u.X * 100)
  push_cast
  ring

lemma P_bounds :
    u.X ^ 100 ≤ u.P ∧ Real.log u.P ≤ u.L ^ (1.000001 : ℝ) := by
  constructor
  · rw [u.P_eq]
    exact pow_le_pow_right₀ (show (1 : ℝ) ≤ u.X by change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow) (Nat.le_mul_of_pos_right _ (by omega))
  rw [u.logP_eq]
  have h1 := u.h_pos
  have hL : u.L = 100 * u.h := by unfold ParamV.L Param.L; ring
  have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_bounds.2
  have htpos : (0 : ℝ) < u.t := by exact_mod_cast u.t_pos
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh : (0.69 : ℝ) * u.t ≤ u.h := by
    have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
    have hheq : u.h = Real.log u.X := rfl
    rw [hheq, hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    nlinarith
  have hLpos : 0 < u.L := u.L_pos
  have h_le : 1 + (u.dim : ℝ) ≤ 2 * (u.t : ℝ) ^ (1e-8 : ℝ) := by
    have h1Y : (1 : ℝ) ≤ u.Y := by exact_mod_cast u.Y_pos
    linarith [u.y_small]
  have h2t : 2 * (u.t : ℝ) ^ (1e-8 : ℝ) ≤ u.L ^ (0.000001 : ℝ) := by
    have htb : (Real.exp 1e10) ≤ u.t := le_trans (Real.exp_le_exp.mpr (by norm_num)) u.t_big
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
lemma f_pos : 0 < u.f := by rw [f]; exact div_pos (pow_pos u.X_pos _) u.P_pos

lemma D_eq : u.D = u.r ^ u.stride := by
  rw [D, Param.D_eq, u.big_r, ← pow_mul]
  rw [stride, Nat.mul_left_comm, Nat.mul_assoc]
lemma D_dyadic : u.D = 2 ^ (u.stride * u.t) := by
  rw [u.D_eq, u.r_eq, ← pow_mul, Nat.mul_comm]
lemma D_pos : 0 < u.D := u.big.D_pos
instance : NeZero u.D := ⟨u.D_pos.ne'⟩

lemma D_real : (u.D : ℝ) = u.P ^ B := by
  rw [D, Param.D_real, P, Param.P, ← pow_mul]

lemma d_eq : u.d = u.big.r ^ 10000 := u.big.d_eq
lemma d_dyadic : u.d = 2 ^ (10000 * u.big.t) := u.big.d_dyadic
lemma d_pos : 0 < u.d := u.big.d_pos
instance : NeZero u.d := ⟨u.d_pos.ne'⟩

lemma d_real : (u.d : ℝ) = u.P ^ 100 := by
  rw [d, Param.d_real, P, Param.P, ← pow_mul]

lemma W_eq : u.W = u.big.r ^ 6000100 := u.big.W_eq
lemma W_dyadic : u.W = 2 ^ (6000100 * u.big.t) := u.big.W_dyadic
lemma W_pos : 0 < u.W := u.big.W_pos
instance : NeZero u.W := ⟨u.W_pos.ne'⟩

lemma W_real : (u.W : ℝ) = u.P ^ 60001 := by
  rw [W, Param.W_real, P, Param.P, ← pow_mul]

abbrev Γ := Fin (2 * u.dim) → ZMod u.D
abbrev Box := Fin u.d → Fin u.W

lemma card_Γ : Nat.card u.Γ = u.D ^ (2 * u.dim) := by
  rw [Γ, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

def g := Real.log (Nat.card u.Γ)
lemma g_eq : u.g = (u.steps : ℝ) * u.h := by
  rw [g, u.card_Γ, u.D_eq, ← pow_mul, Nat.cast_pow, Real.log_pow]
  rfl

lemma g_pos : 0 < u.g := by rw [g_eq]; exact mul_pos (by exact_mod_cast u.steps_pos) u.h_pos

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
lemma coe_inc (h : n ∣ m) (x : GridV dim n) : (inc h x : Xtor dim) = x := rfl
lemma killed (x : GridV dim n) : n • x = 0 := Subtype.ext x.val_killed
variable [NeZero n]
lemma coord_val (v : Fin (2 * dim) → ZMod n) (i) :
    (ofCoord v).val i = ZMod.toAddCircle (v i) := rfl
lemma card : Fintype.card (GridV dim n) = n ^ (2 * dim) := by
  rw [← Fintype.card_congr ofCoord.toEquiv]
  simp [ZMod.card]
end GridV

instance zoneZero {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    (B : ArenaV u K) : Zero B.Zone := B.zero

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
variable {B : ArenaV u K} {M : Type}
namespace SwitchV
variable {T T' : Type*}

theorem Realizes.mono {S : SwitchV B M} {ev sh a} (h : S.Realizes ev sh (T := T) a)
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
abbrev cap : ℕ := pCap u
abbrev Index := pIndex u
abbrev dF : ℕ := pdF u
abbrev lvl := pLvl u
abbrev allowance := pAllowance u
abbrev Grid := GridV u.dim

lemma cap_dyadic : u.cap = 2 ^ ((100 * A) * u.big.t) := (pow2Aux _).2

set_option maxRecDepth 8192 in
lemma cap_real : (u.cap : ℝ) = u.P ^ A := by
  rw [cap_dyadic, P, Param.P, ← pow_mul, Param.X, Param.r_eq, Nat.cast_pow, Nat.cast_pow,
    ← pow_mul, Nat.mul_comm]

lemma dF_dyadic : u.dF = 2 ^ (u.t * 5) := by rw [dF, pdF, r_eq, ← pow_mul]

instance neZeroF : NeZero (pdF u) := ⟨by rw [pdF]; exact pow_ne_zero _ u.r_pos.ne'⟩
instance neZeroLvl (i : u.Index) : NeZero (pLvl u i) := by
  cases i <;> unfold pLvl <;> infer_instance

lemma dF_dvd : u.dF ∣ u.D := by
  rw [dF, pdF, u.D_eq]
  apply pow_dvd_pow
  unfold stride Param.B
  omega

lemma lvl_dvd (i : u.Index) : u.lvl i ∣ u.D := by
  cases i
  · exact u.dF_dvd
  · exact dvd_rfl

end Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV
end
end

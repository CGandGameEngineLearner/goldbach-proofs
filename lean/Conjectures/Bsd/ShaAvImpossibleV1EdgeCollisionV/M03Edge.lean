import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M02Edge

/-!
ShaAV EdgeCollisionV port part 3/20 (9 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Base ===
/-!
## Scales for the finiteness proof

Adapted from and relying on `ShaFiniteness.Base`. Also see the credits in
`ShaFiniteness.lean`.

* A digit still ranges over r = X = 2^t values; h = log X.
* In dimension g the digit splits as g pieces with R = 2^i values each.
* On the other hand, we take P (the reference size for log p) **larger**
  relative to X, depending on g. We take the frequency scale f = X^60 / P,
  so Pf X^(-60) = 1 as in the earlier proof. This preserves the amount of
  slack in comparing fees to the gain for a switch.
  Meanwhile Pf^(1+1/g) stays under control.
* D, W, d are based on P as in the earlier proof. The torsion grid
  Γ ≃ (ℤ/Dℤ)^(2g) decomposes into more digits but still a number independent
  of the period.
* Y is a bucket for constants, allowed to grow very slowly, used for
  example in running a schedule made of copies of the digit decomposition.
* In the API `dim` denotes g; the name `g` denotes log|Γ| as before.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Filter

def stepsAux (dim : ℕ) := (100 * (1 + dim) * Param.B) * (2 * dim)

structure ParamV where
  base : Param
  dim : ℕ
  Y : ℕ
  i : ℕ
  dim_pos : 0 < dim
  t_eq' : base.t = i * dim
  y_big : Real.exp 1e100 ≤ Y
  y_small : (Y : ℝ) ≤ (base.t : ℝ) ^ (1e-8 : ℝ)
  steps_bound : stepsAux dim ≤ Y

def largeV (dim : ℕ) : Filter ParamV :=
  comap ParamV.Y atTop ⊓ principal {u | u.dim = dim}

namespace ParamV
export Param (a A C B C0 r0 pow2Aux)

variable (u : ParamV)

abbrev t := u.base.t
abbrev r := u.base.r
abbrev X := u.base.X
abbrev h := u.base.h
abbrev L := u.base.L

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

def big : Param where
  t := u.t * (1 + u.dim)
  t_big := le_trans u.t_big (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by omega)))

def P : ℝ := u.big.P
lemma P_pos : 0 < u.P := u.big.P_pos
lemma big_r : u.big.r = u.r ^ (1 + u.dim) := by
  rw [Param.r_eq, u.r_eq, ← pow_mul]; rfl
lemma big_X : u.big.X = u.X ^ (1 + u.dim) := by
  rw [Param.X, u.big_r, Nat.cast_pow]; rfl
lemma P_eq : u.P = u.X ^ (100 * (1 + u.dim)) := by
  rw [P, Param.P, ← pow_mul, u.big_X, ← pow_mul, Nat.mul_comm]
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

def f : ℝ := (u.X ^ 10) ^ 6 / u.P
lemma f_pos : 0 < u.f := by
  have hx := u.X_pos; have hp := u.P_pos; dsimp [f]; positivity

/-- The combination entering the height cost. -/
lemma height_factor :
    u.P * u.f ^ (1 + 1 / (u.dim : ℝ)) ≤ 1 := by
  rw [Real.rpow_add u.f_pos, Real.rpow_one, ← mul_assoc]
  have h : u.P * u.f = u.X ^ 60 := by
    unfold f; rw [← pow_mul]; field_simp [u.P_pos.ne']
  rw [h]
  apply le_of_pow_le_pow_left₀ u.dim_pos.ne' (by norm_num)
  rw [one_pow, mul_pow, ← Real.rpow_mul_natCast u.f_pos.le]
  rw [one_div, inv_mul_cancel₀ (by exact_mod_cast u.dim_pos.ne'), Real.rpow_one]
  unfold f
  rw [← mul_div_assoc, div_le_iff₀ u.P_pos, one_mul, u.P_eq, ← pow_mul,
    show (u.X ^ 10) ^ 6 = u.X ^ 60 by rw [← pow_mul], ← pow_add]
  exact pow_le_pow_right₀ (show (1 : ℝ) ≤ u.X by change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow) (by omega)

def D : ℕ := u.big.D
lemma D_eq : u.D = u.r ^ u.stride := by
  rw [D, Param.D_eq, u.big_r, ← pow_mul]
  rw [stride, Nat.mul_left_comm, Nat.mul_assoc]
lemma D_dyadic : u.D = 2 ^ (u.stride * u.t) := by
  rw [u.D_eq, u.r_eq, ← pow_mul, Nat.mul_comm]
lemma D_pos : 0 < u.D := u.big.D_pos
instance : NeZero u.D := ⟨u.D_pos.ne'⟩

lemma D_real : (u.D : ℝ) = u.P ^ B := by
  rw [D, Param.D_real, P, Param.P, ← pow_mul, ← pow_mul]; congr 1

def d : ℕ := u.big.d
lemma d_eq : u.d = u.big.r ^ 10000 := u.big.d_eq
lemma d_dyadic : u.d = 2 ^ (10000 * u.big.t) := u.big.d_dyadic
lemma d_pos : 0 < u.d := u.big.d_pos
instance : NeZero u.d := ⟨u.d_pos.ne'⟩

lemma d_real : (u.d : ℝ) = u.P ^ 100 := by
  rw [d, Param.d_real, P, Param.P, ← pow_mul, ← pow_mul]

def W : ℕ := u.big.W
lemma W_eq : u.W = u.big.r ^ 6000100 := u.big.W_eq
lemma W_dyadic : u.W = 2 ^ (6000100 * u.big.t) := u.big.W_dyadic
lemma W_pos : 0 < u.W := u.big.W_pos
instance : NeZero u.W := ⟨u.W_pos.ne'⟩

lemma W_real : (u.W : ℝ) = u.P ^ 60001 := by
  rw [W, Param.W_real, P, Param.P, ← pow_mul, ← pow_mul]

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

variable {u : ParamV}

def IsEdgeV (e : Fin u.d → ℤ) : Prop := (∀ i, |e i| ≤ 1) ∧ e ≠ 0

def tagV (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (x : u.Box) (z : u.Γ) (b : Fin u.r) : u.Γ :=
  (∑ i, ((x i : ℤ) + b * e i) • q i) + z

def horizV (q : Fin u.d → u.Γ) (x : u.Box) : u.Γ := ∑ i, (x i : ℤ) • q i

namespace ParamV

variable {g₀ : ℕ}

lemma tendsto_Y : Tendsto Y (largeV g₀) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma tendsto_t : Tendsto t (largeV g₀) atTop :=
  tendsto_atTop_mono (fun u => show u.Y ≤ u.t by
    have h1 : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
    have ht1 : (1 : ℝ) ≤ u.t := by exact_mod_cast u.t_pos
    have h2 : (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    rw [Real.rpow_one] at h2; exact_mod_cast h1.trans h2) tendsto_Y

lemma tendsto_base : Tendsto base (largeV g₀) large :=
  tendsto_comap_iff.mpr tendsto_t

lemma tendsto_big : Tendsto big (largeV g₀) large :=
  tendsto_comap_iff.mpr (tendsto_atTop_mono (fun u =>
    show u.t ≤ u.t * (1 + u.dim) from Nat.le_mul_of_pos_right _ (by omega)) tendsto_t)

lemma eventually_dim : ∀ᶠ u in largeV g₀, u.dim = g₀ :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

lemma tendsto_r : Tendsto r (largeV g₀) atTop := Param.tendsto_r.comp tendsto_base
lemma tendsto_X : Tendsto X (largeV g₀) atTop := Param.tendsto_X.comp tendsto_base
lemma tendsto_h : Tendsto h (largeV g₀) atTop := Param.tendsto_h.comp tendsto_base
lemma tendsto_L : Tendsto L (largeV g₀) atTop := Param.tendsto_L.comp tendsto_base
lemma tendsto_P : Tendsto P (largeV g₀) atTop := Param.tendsto_P.comp tendsto_big

lemma realize {p : ParamV → Prop} (hd : 0 < g₀) (h : ∀ᶠ u in largeV g₀, p u) :
    ∀ᶠ i in atTop, ∃ u : ParamV, u.i = i ∧ u.dim = g₀ ∧ p u := by
  have eY : ∀ᶠ y : ℕ in atTop, Real.exp 1e100 ≤ y :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  rw [largeV, eventually_inf_principal, eventually_comap] at h
  obtain ⟨y, hy, hyb, hyc⟩ :=
    (h.and (eY.and (eventually_ge_atTop (stepsAux g₀)))).exists
  have hbow : ∀ᶠ i : ℕ in atTop,
      Real.exp 1e100 ≤ ((i * g₀ : ℕ) : ℝ) ∧
      (y : ℝ) ≤ ((i * g₀ : ℕ) : ℝ) ^ (1e-8 : ℝ) := by
    filter_upwards [eY, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((y : ℝ) ^ 100000000))] with i hib hiy
    have h1 : Real.exp 1e100 ≤ ((i * g₀ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact le_trans hib (le_mul_of_one_le_right (by linarith [Real.exp_pos 1e100]) (by exact_mod_cast hd))
    refine ⟨h1, ?_⟩
    have hiy' : (y : ℝ) ^ (100000000 : ℕ) ≤ ((i * g₀ : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact le_trans hiy (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd))
    have hpow := Real.rpow_le_rpow (by positivity) hiy' (show (0 : ℝ) ≤ 1e-8 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    rw [show ((100000000 : ℕ) : ℝ) * (1e-8 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
    simpa [Nat.cast_mul] using hpow
  filter_upwards [hbow] with i hi
  let u : ParamV := ⟨⟨_, hi.1⟩, g₀, y, i, hd, rfl, hyb, hi.2, hyc⟩
  exact ⟨u, rfl, rfl, hy u rfl rfl⟩

end ParamV
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Base ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Game.Tent ===
/-!
## Scalar kernel

Integrating the optimal scalar test produces the moment of a displacement.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open Real MeasureTheory Set

variable (p : Param)

/-- Integrand for the pair of scalar scores `x`, `y`. -/
def tent (x y z : ℝ) := min (exp ((z-x) / ρ p)) (exp ((y-z) / θ p))

lemma tent_nn (x y z : ℝ) : 0 ≤ tent p x y z :=
  le_min (exp_pos _).le (exp_pos _).le

lemma exponents_sub (x y z : ℝ) :
    (y-z) / θ p - (z-x) / ρ p = K p * (ρ p * y + θ p * x - z) := by
  have h : K p = 1 / ρ p + 1 / θ p := rfl
  linear_combination -y * (K_ρ p) - x * (K_θ p) + z * h

lemma tent_left {x y z : ℝ} (h : z ≤ ρ p * y + θ p * x) :
    tent p x y z = exp ((z-x) / ρ p) := by
  apply min_eq_left (exp_le_exp.mpr (sub_nonneg.mp ?_))
  rw [exponents_sub]
  exact mul_nonneg (K_pos p).le (sub_nonneg.mpr h)

lemma tent_right {x y z : ℝ} (h : ρ p * y + θ p * x ≤ z) :
    tent p x y z = exp ((y-z) / θ p) := by
  apply min_eq_right (exp_le_exp.mpr (sub_nonpos.mp ?_))
  rw [exponents_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (K_pos p).le (sub_nonpos.mpr h)

lemma integral_tent_zero : ∫ z, tent p 0 0 z = 1 := by
  have hl : EqOn (tent p 0 0) (fun z => exp ((ρ p)⁻¹ * z)) (Iic 0) := by
    intro z hz
    rw [tent_left p (by simpa using hz)]; ring_nf
  have hr : EqOn (tent p 0 0) (fun z => exp (-(θ p)⁻¹ * z)) (Ioi 0) := by
    intro z hz
    rw [tent_right p (by simpa using (mem_Ioi.mp hz).le)]; ring_nf
  have hρ := inv_pos.mpr (ρ_pos p)
  have hθ := neg_neg_of_pos (inv_pos.mpr (θ_pos p))
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_Iic hρ, integral_exp_mul_Ioi hθ]
  · simpa using ρ_add_θ p
  · exact (integrableOn_exp_mul_Iic hρ _).congr_fun hl.symm measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi hθ _).congr_fun hr.symm measurableSet_Ioi

lemma tent_shift (x y z : ℝ) :
    tent p x y (z + (ρ p * y + θ p * x)) = exp (y-x) * tent p 0 0 z := by
  rw [tent, tent, mul_min_of_nonneg _ _ (exp_pos _).le, ← exp_add, ← exp_add]
  have := ρ_pos p
  have := θ_pos p
  congr 2
  · field_simp
    linear_combination x * (ρ_add_θ p)
  · field_simp
    linear_combination -y * (ρ_add_θ p)

lemma integral_tent (x y : ℝ) : ∫ z, tent p x y z = exp (y-x) := by
  rw [← integral_add_right_eq_self _ (ρ p * y + θ p * x)]
  simp_rw [tent_shift]
  rw [integral_const_mul, integral_tent_zero, mul_one]

lemma integrable_tent (x y : ℝ) : Integrable (tent p x y) := by
  by_contra h
  exact (exp_pos _).ne' ((integral_tent p x y).symm.trans (integral_undef h))

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Game.Tent ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Path.Basic ===
/-!
## Tracks (finite-step flags) and sorted error
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open MeasureTheory Filter OAI.NumberTheory.HeckeWeil.AR

/-- A bounded nonincreasing track through a lattice. -/
structure Track (L : Type*) [Lattice L] [BoundedOrder L] where
  atZ : ℝ → L
  anti : Antitone atZ
  finite : (Set.range atZ).Finite
  low : ∀ᶠ z in atBot, atZ z = ⊤
  high : ∀ᶠ z in atTop, atZ z = ⊥

namespace Track

variable {L : Type*} [Lattice L] [BoundedOrder L]

instance : CoeFun (Track L) (fun _ => ℝ → L) := ⟨atZ⟩

variable (X : Track L)

def pair (Y : Track L) : Track (L × L) where
  atZ z := (X z, Y z)
  anti _ _ h := ⟨X.anti h, Y.anti h⟩
  finite := (X.finite.prod Y.finite).subset (by rintro _ ⟨z, rfl⟩; exact ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩)
  low := X.low.mp <| Y.low.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂
  high := X.high.mp <| Y.high.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂

lemma fiber (x) : MeasurableSet {z | X z = x} := by
  apply Set.OrdConnected.measurableSet
  exact ⟨fun _ h₁ _ h₂ _ hz => ((X.anti hz.1).trans_eq h₁).antisymm ((X.anti hz.2).trans' (ge_of_eq h₂))⟩

lemma locally {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x)) :
    LocallyIntegrable (fun z => F z (X z)) := by
  classical
  have eq : (fun z => F z (X z)) =
      (fun z => ∑ x ∈ X.finite.toFinset, {w | X w = x}.indicator (fun w => F w x) z) := by
    ext z; simp [Set.indicator]
  rw [eq]
  exact locallyIntegrable_finsetSum _ fun x _ =>
    (cont x).locallyIntegrable.indicator (X.fiber x)

lemma integrable {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x))
    (low : ∀ᶠ z in atBot, F z ⊤ = 0) (high : ∀ᶠ z in atTop, F z ⊥ = 0) :
    Integrable (fun z => F z (X z)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (X.low.and low)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (X.high.and high)
  refine ((X.locally cont).integrableOn_isCompact (isCompact_Icc (a := a) (b := b)))
    |>.integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  cases not_and_or.mp hz with
  | inl h =>
    obtain ⟨e, v⟩ := ha z (le_of_not_ge h)
    rw [e, v]
  | inr h =>
    obtain ⟨e, v⟩ := hb z (le_of_not_ge h)
    rw [e, v]

lemma cross (Y : Track L) (f : L → L → ℝ) (low : f ⊤ ⊤ = 0) (high : f ⊥ ⊥ = 0) :
    Integrable (fun z => f (X z) (Y z)) :=
  (X.pair Y).integrable (F := fun _ xy => f xy.1 xy.2) (fun _ => continuous_const)
    (Eventually.of_forall fun _ => low) (Eventually.of_forall fun _ => high)

def later (t : ℝ) : Track L where
  atZ z := X (z+t)
  anti _ _ h := X.anti (add_le_add_left h t)
  finite := X.finite.subset (by rintro _ ⟨z,rfl⟩; exact ⟨z+t,rfl⟩)
  low := (tendsto_atBot_add_const_right _ _ tendsto_id).eventually X.low
  high := (tendsto_atTop_add_const_right _ _ tendsto_id).eventually X.high

private def origin (L : Type*) [Lattice L] [BoundedOrder L] : Track L where
  atZ z := if z ≤ 0 then ⊤ else ⊥
  anti _ _ h := by dsimp; split_ifs <;> simp_all; order
  finite := (Set.toFinite {⊥,⊤}).subset (by rintro _ ⟨z,rfl⟩; dsimp; split <;> simp)
  low := (eventually_le_atBot 0).mono fun _ h => ite_eq_left h
  high := (eventually_gt_atTop 0).mono fun _ h => ite_eq_right (not_le.mpr h)

private lemma origin_atZ (L : Type*) [Lattice L] [BoundedOrder L] (z : ℝ) :
    (origin L).atZ z = if z ≤ 0 then ⊤ else ⊥ := rfl
private lemma later_atZ {L : Type*} [Lattice L] [BoundedOrder L] (X : Track L) (t z : ℝ) :
    (X.later t).atZ z = X.atZ (z + t) := rfl
private lemma origin_shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v (origin L z) - v (origin L (z+t))) = t * (v ⊤ - v ⊥) := by
  have eq : (fun z => v (origin L z) - v (origin L (z+t))) =
      (Set.Ioc (-t) 0).indicator fun _ => v ⊤ - v ⊥ := by
    ext z
    simp only [origin_atZ, Set.indicator, Set.mem_Ioc]
    split_ifs <;> grind
  rw [eq, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp [Real.volume_real_Ioc_of_le (neg_nonpos.mpr t0)]

lemma shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v.gap (X z) (X.later t z)) = t * (v ⊤ - v ⊥) := by
  let f := fun z => v (X z) - v (origin L z)
  have hi : Integrable f := X.cross _ (fun x y => v x - v y) (sub_self _) (sub_self _)
  have ho : Integrable fun z => v (origin L z) - v (origin L (z+t)) :=
    (origin L).cross ((origin L).later t) (fun x y => v x - v y) (sub_self _) (sub_self _)
  have eq : (fun z => v.gap (X z) (X.later t z)) =
      (fun z => (v (origin L z) - v (origin L (z+t))) + (f z - f (z+t))) := by
    ext z
    rw [later_atZ X t z, v.gap_of_ge (X.anti (le_add_of_nonneg_right t0))]
    unfold f; ring
  rw [eq, integral_add ho (hi.sub' (hi.comp_add_right _)), origin_shift v t0,
    integral_sub hi (hi.comp_add_right _), integral_add_right_eq_self, sub_self, add_zero]

end Track
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Path.Basic ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Draw ===
/-!
## A purity lemma for interval posteriors

Colored mass is additive along cuts, expense is superadditive. We can
isolate an inexpensive interval with its posterior nearly pure in the
following sense: all subintervals have nearly the same colors in
proportion (absolute error scaled to the isolated interval's mass).

Choose an interval with almost least ratio of
(expense minus quadratic score) to mass. The deficit relative to
the optimal ratio, using *fixed* forecast colors, is itself an
expense on intervals. Thus little score can be lost against posterior
anywhere within our interval.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

structure Draw (L : Type*) (ι : Type*) [Lattice L] where
  color : ι → Seg L → ℝ
  nn (i I) : 0 ≤ color i I
  split (i) (I : Seg L) {x} (h : x ∈ I) : color i (I.left h) + color i (I.right h) = color i I

namespace Draw

variable {L : Type*} {ι : Type*} [Fintype ι] [Lattice L] (d : Draw L ι) (I : Seg L)

def mass := ∑ i, d.color i I

lemma mass_nn : 0 ≤ d.mass I := Finset.sum_nonneg fun _ _ => d.nn ..

lemma mass_split {x} (h : x ∈ I) :
    d.mass (I.left h) + d.mass (I.right h) = d.mass I := by
  simp only [mass, ← Finset.sum_add_distrib, d.split]

lemma budget : Budget d.mass := ⟨d.mass_nn, fun I _ h => (d.mass_split I h).le⟩

lemma color_le (i) : d.color i I ≤ d.mass I :=
  Finset.single_le_sum (fun i _ => d.nn i I) (Finset.mem_univ i)

def post (i) := d.color i I / d.mass I

lemma post_nn (i) : 0 ≤ d.post I i := div_nonneg (d.nn ..) (d.mass_nn I)

lemma post_mul (i) : d.post I i * d.mass I = d.color i I := by
  rcases (d.mass_nn I).eq_or_lt with h|h
  · rw [← h, mul_zero]; exact le_antisymm (d.nn ..) ((d.color_le I i).trans_eq h.symm)
  · exact div_mul_cancel₀ _ h.ne'

lemma post_sum (h : 0 < d.mass I) : ∑ i, d.post I i = 1 := by
  apply mul_right_cancel₀ h.ne'
  simp only [Finset.sum_mul, post_mul, one_mul]
  rfl

/-- Additive score at fixed colors. -/
def score (b : ι → ℝ) :=
  ∑ i, (2 * b i * d.color i I - b i^2 * d.mass I)

lemma score_split {x} (h : x ∈ I) (b) :
    d.score (I.left h) b + d.score (I.right h) b = d.score I b := by
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.mass_split I h, ← d.split i I h]
  ring

lemma score_le_mass (b) : d.score I b ≤ d.mass I := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_nonneg (sq_nonneg (1 - b i)) (d.nn i I)
  linear_combination h + b i^2 * d.color_le I i

def perfect := d.score I (d.post I)

lemma gap (b) :
    d.perfect I - d.score I b = ∑ i, (b i - d.post I i)^2 * d.mass I := by
  rw [perfect, score, score, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d.post_mul I i]
  ring

lemma perfect_ge (b) : d.score I b ≤ d.perfect I := by
  rw [← sub_nonneg, d.gap]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (d.mass_nn I)

lemma perfect_nn : 0 ≤ d.perfect I := by simpa [score] using d.perfect_ge I 0

lemma perfect_le : d.perfect I ≤ d.mass I := d.score_le_mass ..

lemma gap_test (b) (i) (e) :
    2 * e * (b i * d.mass I - d.color i I) - e^2 * d.mass I ≤ d.perfect I - d.score I b := by
  rw [d.gap, ← d.post_mul I i]
  apply le_trans _ (Finset.single_le_sum (fun i _ => mul_nonneg (sq_nonneg (b i - d.post I i))
    (d.mass_nn I)) (Finset.mem_univ i))
  linear_combination mul_nonneg (sq_nonneg (b i - d.post I i - e)) (d.mass_nn I)

theorem isolate [BoundedOrder L] {cost} (h : Budget cost)
    (cheap : cost ⊤ ≤ 1) (total : d.mass ⊤ = 1)
    {e : ℝ} (pos : 0 < e) (small : e ≤ 1) :
    ∃ I, 0 < d.mass I ∧ cost I ≤ 3 * d.mass I ∧
      ∀ J ≤ I, ∀ i, d.post I i * d.mass J ≤ d.color i J + e * d.mass I := by
  let rat J := (cost J - d.perfect J) / d.mass J
  let s := rat '' {J | 0 < d.mass J}
  let c := sInf s
  have bd : BddBelow s := by
    use -1
    rintro _ ⟨J,hj,rfl⟩
    exact (le_div_iff₀ hj).mpr (by linarith [d.perfect_le J, h.nn J])
  have low J : c * d.mass J ≤ cost J - d.perfect J := by
    rcases (d.mass_nn J).eq_or_lt with g|g
    · rw [← g, mul_zero]; linarith [d.perfect_le J, h.nn J]
    · exact (le_div_iff₀ g).mp (csInf_le bd ⟨J,g,rfl⟩)
  have hi : c ≤ 1 := by
    have a := low ⊤
    rw [total, mul_one] at a
    linarith [d.perfect_nn ⊤]
  have ne : s.Nonempty := ⟨_,⊤,one_pos.trans_eq total.symm,rfl⟩
  obtain ⟨_,⟨I,hI,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne
    (show c < c + e^2 by simpa using pow_pos pos 2)
  change 0 < d.mass I at hI
  have m := ((div_lt_iff₀ hI).mp near).le
  refine ⟨I,hI,?_,?_⟩
  · have sq : e^2 ≤ 1 := pow_le_one₀ pos.le small
    linear_combination m + d.mass I * hi + d.mass I * sq + d.perfect_le I
  let slack J := cost J - d.score J (d.post I) - c * d.mass J
  have b : Budget slack := by
    constructor
    · intro J
      unfold slack
      linarith [low J, d.perfect_ge J (d.post I)]
    · intro J x hx
      unfold slack
      linear_combination h.split J hx - c * d.mass_split J hx - d.score_split J hx (d.post I)
  have t : slack I ≤ e^2 * d.mass I := by
    unfold slack
    change cost I - d.perfect I - _ ≤ _
    linear_combination m
  intro J sub i
  have v := (b.mono sub).trans t
  unfold slack at v
  apply le_of_mul_le_mul_left _ (mul_pos two_pos pos)
  linear_combination d.gap_test J (d.post I) i e + low J + v + e^2 * d.budget.mono sub

end Draw
end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Draw ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Reg ===
/-!
# Registers and their gates
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Reg
variable {α β : Type*} (r : Reg α)

theorem eq_iff {x y : TapeBits} : r x = r y ↔ Agree r.bits x y :=
  ⟨fun e i hi => congrFun (r.code.injective e) ⟨i, hi⟩, fun h => r.dep h⟩

/-- Write to this register. -/
def put (w : TapeBits) (a : α) : TapeBits :=
  fun i => if h : i ∈ r.bits then r.code.symm a ⟨i,h⟩ else w i

@[simp] theorem put_apply (w : TapeBits) (a : α) : r (r.put w a) = a := by
  apply r.code.eq_symm_apply.mp
  funext i
  exact dite_eq_left i.property

theorem put_out (w : TapeBits) (a : α) {i : ℕ} (hi : i ∉ r.bits) : r.put w a i = w i :=
  dite_eq_right hi

theorem eq_of_eq_and_out {x y : TapeBits} (e : r x = r y)
    (out : ∀ i ∉ r.bits, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ r.bits
  · exact r.eq_iff.mp e i hi
  · exact out i hi

@[simp] theorem put_self (w : TapeBits) : r.put w (r w) = w :=
  r.eq_of_eq_and_out (r.put_apply ..) (fun _ h => r.put_out _ _ h)

@[simp] theorem put_put (w : TapeBits) (a b : α) :
    r.put (r.put w a) b = r.put w b := by
  apply r.eq_of_eq_and_out (by simp)
  intro i hi
  simp [put_out, hi]

theorem put_disjoint {s : Reg β} (h : Disjoint r.bits s.bits) (w : TapeBits) (b : β) :
    r (s.put w b) = r w :=
  r.dep (fun _ hi => s.put_out _ _ (Finset.disjoint_left.mp h hi))

theorem surjective : Function.Surjective r :=
  fun a => ⟨_, r.put_apply (fun _ => false) a⟩

include r in
theorem finite : Finite α := Finite.of_equiv _ r.code

theorem card_eq : Nat.card α = 2 ^ r.bits.card := by
  rw [← Nat.card_congr r.code, Nat.card_fun]
  simp

theorem isLocal : Local r := ⟨_, r.dep⟩

theorem bits_subset {I : Set ℕ} (h : DependsOn r I) : ↑r.bits ⊆ I := by
  classical
  let x : TapeBits := fun _ => false
  let y : TapeBits := fun i => if i ∈ I then false else true
  have h' : r x = r y := h (fun _ hi => (ite_eq_left hi).symm)
  intro i hi
  simpa [x, y] using (r.eq_iff.mp h' i hi).symm

theorem ext {r s : Reg α} (h : ∀ w, r w = s w) : r = s := by
  have hb : r.bits = s.bits := Finset.coe_injective (Set.Subset.antisymm
    (r.bits_subset (funext h ▸ s.dep))
    (s.bits_subset ((funext h).symm ▸ r.dep)))
  obtain ⟨b, c⟩ := r
  obtain ⟨d, k⟩ := s
  change b = d at hb
  subst d
  congr
  apply Equiv.ext; intro x
  have e : (fun i : b => truncBits x i) = x := funext fun i => dite_eq_left i.property
  rw [← e]
  exact h _

theorem based (f : α → α) : Based (fun w => r.put w (f (r w))) r.bits where
  out w _ hi := r.put_out w _ hi
  agree x y h := r.eq_iff.mp (by rw [put_apply, put_apply, r.eq_iff.mpr h])

/-- Apply a permutation in situ. -/
def gate : Equiv.Perm α →* Gate where
  toFun g :=
    { perm :=
        { toFun := fun w => r.put w (g (r w))
          invFun := fun w => r.put w (g.symm (r w))
          left_inv := fun w => by simp
          right_inv := fun w => by simp }
      finite := ⟨_, r.based g⟩ }
  map_one' := Gate.ext fun w => r.put_self w
  map_mul' g h := Gate.ext fun w => by
    change _ = r.put (r.put w (h (r w))) (g (r (r.put w (h (r w)))))
    rw [put_put, put_apply]
    rfl

theorem gate_eq (g : Equiv.Perm α) (w : TapeBits) : r.gate g w = r.put w (g (r w)) := rfl

theorem gate_on (g : Equiv.Perm α) : (r.gate g).On r.bits := r.based g

@[simp] theorem gate_apply (g : Equiv.Perm α) (w : TapeBits) : r (r.gate g w) = g (r w) :=
  r.put_apply ..

@[simp] theorem gate_inv_apply (g : Equiv.Perm α) (w : TapeBits) :
    r ((r.gate g)⁻¹ w) = g⁻¹ (r w) := r.put_apply ..

/-- Register on the given set of bits, reading them out directly. -/
def raw (I : Finset ℕ) : Reg (I → Bool) := ⟨I, Equiv.refl _⟩

@[simp] theorem raw_bits (I : Finset ℕ) : (raw I).bits = I := rfl

@[simp] theorem raw_apply (I : Finset ℕ) (w : TapeBits) :
    raw I w = (fun i : I => w i) := rfl

def relabel (e : α ≃ β) : Reg β := ⟨r.bits, r.code.trans e⟩

@[simp] theorem relabel_bits (e : α ≃ β) : (r.relabel e).bits = r.bits := rfl

@[simp] theorem relabel_apply (e : α ≃ β) (w : TapeBits) : r.relabel e w = e (r w) := rfl

def bit (i : ℕ) : Reg Bool := (raw {i}).relabel (Equiv.funUnique _ _)

@[simp] theorem bit_bits (i : ℕ) : (bit i).bits = {i} := rfl

@[simp] theorem bit_apply (i : ℕ) (w : TapeBits) : bit i w = w i := rfl

/-- Renaming addresses. -/
def rename (e : ℕ ↪ ℕ) : Reg α :=
  let f : r.bits ≃ (r.bits.map e : Finset ℕ) :=
    (Equiv.Set.image _ _ e.injective).trans (Set.equivOfEq (Finset.coe_map ..).symm)
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans r.code⟩

@[simp] theorem rename_bits (e : ℕ ↪ ℕ) : (r.rename e).bits = r.bits.map e := rfl

@[simp] theorem rename_apply (e : ℕ ↪ ℕ) (w : TapeBits) :
    r.rename e w = r (w ∘ e) := rfl

variable (s : Reg β)

def prod (h : Disjoint r.bits s.bits) : Reg (α × β) :=
  let f : (r.bits ∪ s.bits : Finset ℕ) ≃ (r.bits ⊕ s.bits) :=
    (Set.equivOfEq (Finset.coe_union ..)).trans (Equiv.Set.union (Finset.disjoint_coe.mpr h))
  ⟨_, (Equiv.arrowCongr f (Equiv.refl Bool)).trans <|
      (Equiv.sumArrowEquivProdArrow ..).trans <|
      Equiv.prodCongr r.code s.code⟩

@[simp] theorem prod_bits (h : Disjoint r.bits s.bits) :
    (r.prod s h).bits = r.bits ∪ s.bits := rfl

@[simp] theorem prod_apply (h : Disjoint r.bits s.bits) (w : TapeBits) :
    r.prod s h w = (r w, s w) := rfl

theorem prod_put (h : Disjoint r.bits s.bits) (w : TapeBits) (a : α × β) :
    (r.prod s h).put w a = r.put (s.put w a.2) a.1 := by
  apply (r.prod s h).eq_of_eq_and_out
  · rw [put_apply, prod_apply, put_apply, s.put_disjoint h.symm, put_apply]
  · intro i hi; rw [put_out _ _ _ hi]
    simp only [prod_bits, Finset.mem_union, not_or] at hi
    rw [put_out _ _ _ hi.1, put_out _ _ _ hi.2]

section
variable {ι : Type*} [Fintype ι] {γ : ι → Type*} (q : ∀ i, Reg (γ i))
  (h : Pairwise (fun i j => Disjoint (q i).bits (q j).bits))

include h in
def pi : Reg (∀ i, γ i) :=
  let f : ((i : ι) × (q i).bits) ≃ ↥(Finset.univ.biUnion fun i => (q i).bits) :=
    Equiv.ofBijective (fun p => ⟨p.2, Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, p.2.prop⟩⟩) <| by
      constructor
      · rintro ⟨i, x⟩ ⟨j, y⟩ e
        have e' : x.val = y.val := by exact (congrArg Subtype.val e)
        have hij : i = j := by
          by_contra ne
          exact (Finset.disjoint_left.mp (h ne) x.prop) (e'.symm ▸ y.prop)
        subst j
        cases Subtype.ext e'
        rfl
      · rintro ⟨z, hz⟩
        obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hz
        exact ⟨⟨i, z, hi⟩, rfl⟩
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans <|
      (Equiv.piCurry _).trans <|
      Equiv.piCongrRight (fun i => (q i).code)⟩

@[simp] theorem pi_bits : (pi q h).bits = Finset.univ.biUnion fun i => (q i).bits := rfl

@[simp] theorem pi_apply (w : TapeBits) : pi q h w = (fun i => q i w) := rfl

end

theorem exists_bits (I : Finset ℕ) (h : Nat.card α = 2 ^ I.card) :
    ∃ r : Reg α, r.bits = I := by
  have : 0 < Nat.card α := h.symm ▸ Nat.two_pow_pos _
  have := (Nat.card_pos_iff.mp this).2
  obtain ⟨e⟩ := Finite.card_eq.mp ((raw I).card_eq.trans h.symm)
  exact ⟨⟨I,e⟩,rfl⟩

theorem exists_subset {n : ℕ} (h : Nat.card α = 2 ^ n) {I : Set ℕ} (hI : I.Infinite) :
    ∃ r : Reg α, ↑r.bits ⊆ I := by
  obtain ⟨J, sub, rfl⟩ := hI.exists_subset_card_eq n
  obtain ⟨r,rfl⟩ := exists_bits J h
  exact ⟨r, sub⟩

theorem exists_disjoint {n : ℕ} (h : Nat.card α = 2 ^ n) (I : Finset ℕ) :
    ∃ r : Reg α, Disjoint r.bits I := by
  obtain ⟨r, hr⟩ := exists_subset h I.finite_toSet.infinite_compl
  exact ⟨r, Finset.disjoint_left.mpr (fun _ hi => hr hi)⟩

end Reg
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Reg ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Flags ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Filter Set
open scoped Topology

/-- Centered tail rank. -/
def tailLen {L : Type*} [RankLat L] (f : ℝ → L) (t : ℝ) : ℝ :=
  len (f t) - if t ≤ 0 then total L else 0

/-- Decreasing left continuous family with integrable second moment. -/
structure IsFil {L : Type*} [RankLat L] (f : ℝ → L) : Prop where
  anti : Antitone f
  left (t : ℝ) : ContinuousWithinAt f (Iic t) t
  tail : Integrable (fun t => (1 + |t|) * tailLen f t) volume

universe u

/-- Presentation as filtrations (with integrable second moment) on a rank lattice,
respecting length, order, zero, shifts and dilations. `ind` provides indicator flags,
i.e., scores 1 on the object and 0 otherwise. -/
class Flags (X : Type u) extends BTCone X where
  Obj : Type u
  [rankLat : RankLat Obj]
  cut : X → ℝ → Obj
  ind : Obj → X
  isFil_cut (x : X) : IsFil (cut x)
  exists_cut (f : ℝ → Obj) : IsFil f → ∃ x, cut x = f
  le_iff_cut {x y : X} : x ≤ y ↔ ∀ t, cut x t ≤ cut y t
  len_eq_cut (x : X) : len x = ∫ t, tailLen (cut x) t
  cut_zero (t : ℝ) : cut (0 : X) t = if t ≤ 0 then ⊤ else ⊥
  cut_shift (x : X) (s t : ℝ) : cut (shift x s) t = cut x (t - s)
  cut_dil {s : ℝ} (h : 0 < s) (x : X) (t : ℝ) : cut (dil s x) t = cut x (t / s)
  cut_ind (U : Obj) (t : ℝ) :
    cut (ind U) t = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥

-- INST_TODO: attr [implicit_reducible] Flags.Obj Flags.rankLat
instance instFlagsRankLat {X : Type*} [Flags X] : RankLat (Flags.Obj X) := Flags.rankLat
export Flags (Obj cut ind isFil_cut exists_cut le_iff_cut len_eq_cut
  cut_zero cut_shift cut_dil cut_ind)

/-- Unique filtration with given levels, if any (0 otherwise). -/
def assemble (X : Type*) [Flags X] (f : ℝ → Obj X) : X := by
  classical
  exact if h : IsFil f then (exists_cut f h).choose else 0

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Flags ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Polar ===
/-!
# Pointed metric geometry and polarization

Basic API for `size`, `pair`, `halfChord`. Also re-export chord, convexity,
four-point results from the CAT library in `OAI.NumberTheory.Transcendence`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval Topology

export OAI.NumberTheory.Transcendence.Schanuel.CAT (cn eq_chord chord_zero chord_one chord_same
  chord_symm dist_chord_left dist_chord_right dist_chord_time dist_chord_tip
  dist_chord_le chord_convexComb chord_chord_tip continuous_chord
  halfTime coe_halfTime symm_halfTime Geoconvex Projects cross cross_le abs_cross_le)

lemma tendsto_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} {l : Filter ι} {f : ι → A} {g : ι → B} {a : A} {b : B}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => op (f i) (g i)) l (𝓝 (op a b)) :=
  (h.tendsto _).comp (hf.prodMk_nhds hg)

lemma continuous_op {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (op : A → B → C) (h : Continuous (fun p : A × B => op p.1 p.2))
    {ι : Type*} [TopologicalSpace ι] {f : ι → A} {g : ι → B}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => op (f i) (g i)) :=
  h.comp (hf.prodMk hg)

variable {X : Type*} [MetricSpace X]

section
variable [Zero X]

lemma dist_origin (x : X) : dist x 0 = size x := rfl
lemma dist_origin_left (x : X) : dist 0 x = size x := dist_comm ..

lemma size_nonneg (x : X) : 0 ≤ size x := dist_nonneg
lemma size_pos {x : X} : 0 < size x ↔ x ≠ 0 := dist_pos
@[simp] lemma size_zero : size (0 : X) = 0 := dist_self _
@[simp] lemma size_eq_zero {x : X} : size x = 0 ↔ x = 0 := dist_eq_zero

lemma size_triangle (x y : X) : size x ≤ dist x y + size y := dist_triangle ..
lemma abs_size_sub (x y : X) : |size x - size y| ≤ dist x y := abs_dist_sub_le ..
lemma dist_le_size_add (x y : X) : dist x y ≤ size x + size y := dist_triangle_right ..

lemma continuous_size : Continuous (size : X → ℝ) :=
  continuous_id.dist continuous_const

lemma ar_tendsto_size {ι : Type*} {l : Filter ι}
    {f : ι → X} {a : X}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => size (f i)) l (𝓝 (size a)) :=
  (continuous_size.tendsto _).comp hf

lemma ar_cont_size {ι : Type*} [TopologicalSpace ι]
    {f : ι → X}
    (hf : Continuous f) :
    Continuous (fun i => size (f i)) :=
  continuous_size.comp hf

lemma pair_eq (x y : X) :
    pair x y = (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2 := rfl

lemma dist_sq_eq (x y : X) :
    dist x y ^ 2 = size x ^ 2 + size y ^ 2 - 2 * pair x y := by
  rw [pair]; ring

lemma pair_comm (x y : X) : pair x y = pair y x := by
  rw [pair, pair, add_comm, dist_comm]

@[simp] lemma pair_self (x : X) : pair x x = size x ^ 2 := by
  rw [pair, dist_self]; ring

@[simp] lemma pair_zero_right (x : X) : pair x 0 = 0 := by
  rw [pair, size_zero, dist_origin]; ring

@[simp] lemma pair_zero_left (x : X) : pair 0 x = 0 := by rw [pair_comm, pair_zero_right]

lemma pair_le (x y : X) : pair x y ≤ size x * size y := by
  have h := sq_le_sq' (abs_le.mp (abs_size_sub x y)).1 (abs_le.mp (abs_size_sub x y)).2
  rw [pair]; linarith

lemma abs_pair_le (x y : X) : |pair x y| ≤ size x * size y := by
  refine abs_le.mpr ⟨?_, pair_le ..⟩
  have h := pow_le_pow_left₀ dist_nonneg (dist_le_size_add x y) 2
  rw [pair]; linarith

lemma eq_of_pair {x y : X} (hx : size x ^ 2 ≤ pair x y) (hy : size y ^ 2 ≤ pair x y) :
    x = y := by
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [dist_sq_eq]; linarith

lemma pair_ext {x y : X} (h : ∀ z, pair x z = pair y z) : x = y := by
  apply eq_of_pair
  · rw [pair_comm, ← h, pair_self]
  · rw [h, pair_self]

lemma continuous_pair : Continuous (fun p : X × X => pair p.1 p.2) := by
  unfold pair
  exact ((((continuous_size.comp continuous_fst).pow 2).add
    ((continuous_size.comp continuous_snd).pow 2)).sub
    ((continuous_fst.dist continuous_snd).pow 2)).div_const 2

lemma ar_tendsto_pair {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => pair (f i) (g i)) l (𝓝 (pair a b)) :=
  tendsto_op AR.pair continuous_pair hf hg

lemma ar_cont_pair {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => pair (f i) (g i)) :=
  continuous_op AR.pair continuous_pair hf hg

lemma cross_eq (x y z w : X) :
    cross x y z w = pair x z + pair y w - pair y z - pair x w := by
  rw [cross]; simp only [pair]; ring

lemma pair_sub_eq (x y z : X) : pair x z - pair y z = cross x y z 0 := by
  rw [cross_eq]; simp

variable [Space X]

lemma four_point (x y z w : X) :
    pair x z + pair y w - pair y z - pair x w ≤ dist x y * dist z w := by
  rw [← cross_eq]
  exact cross_le ..

lemma abs_pair_sub_left (x y z : X) :
    |pair x z - pair y z| ≤ dist x y * size z := by
  rw [pair_sub_eq]
  exact abs_cross_le ..

lemma abs_pair_sub_right (x y z : X) :
    |pair x y - pair x z| ≤ size x * dist y z := by
  rw [pair_comm x, pair_comm x, mul_comm]
  exact abs_pair_sub_left ..

lemma size_chord_le (x y : X) (t : I) :
    size (chord x y t) ≤ (1 - (t : ℝ)) * size x + t * size y := by
  simpa only [chord_same, dist_origin] using dist_chord_le x y 0 0 t

lemma size_sq_chord_le (x y : X) (t : I) :
    size (chord x y t) ^ 2 ≤
      (1 - (t : ℝ)) * size x ^ 2 + t * size y ^ 2 -
      (1 - (t : ℝ)) * t * dist x y ^ 2 := by
  simpa only [dist_origin_left] using cn x y t 0

@[simp] lemma size_chord_origin (x : X) (t : I) :
    size (chord 0 x t) = t * size x := by
  rw [size, dist_chord_left, dist_origin_left]

lemma chord_origin_pair_le (x y : X) (t : I) :
    t * pair x y ≤ pair (chord 0 x t) y := by
  have h := cn 0 x t y
  rw [dist_comm y, dist_sq_eq, size_chord_origin, dist_origin, dist_comm y x,
    dist_sq_eq, dist_origin_left] at h
  linarith

end

variable [Space X]

lemma halfChord_eq (x y : X) : halfChord x y = chord x y halfTime := rfl

lemma halfChord_comm (x y : X) : halfChord x y = halfChord y x :=
  chord_halfTime_symm ..

@[simp] lemma halfChord_self (x : X) : halfChord x x = x := chord_same ..

@[simp] lemma dist_halfChord_left (x y : X) : dist (halfChord x y) x = dist x y / 2 := by
  rw [halfChord_eq, dist_chord_left, coe_halfTime]
  ring

@[simp] lemma dist_halfChord_right (x y : X) : dist (halfChord x y) y = dist x y / 2 := by
  rw [halfChord_comm, dist_halfChord_left, dist_comm]

lemma half_cn (x y z : X) : dist z (halfChord x y) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [halfChord_eq]
  refine (cn ..).trans_eq ?_
  rw [coe_halfTime]
  ring

lemma dist_halfChord_le (x y z w : X) :
    dist (halfChord x y) (halfChord z w) ≤ (dist x z + dist y w) / 2 := by
  rw [halfChord_eq, halfChord_eq]
  refine (dist_chord_le ..).trans_eq ?_
  rw [coe_halfTime]
  ring

lemma continuous_halfChord : Continuous (fun p : X × X => halfChord p.1 p.2) :=
  continuous_chord continuous_fst continuous_snd continuous_const

lemma ar_tendsto_halfChord {ι : Type*} {l : Filter ι}
    {f : ι → X} {g : ι → X} {a : X} {b : X}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i => halfChord (f i) (g i)) l (𝓝 (halfChord a b)) :=
  tendsto_op AR.halfChord continuous_halfChord hf hg

lemma ar_cont_halfChord {ι : Type*} [TopologicalSpace ι]
    {f : ι → X} {g : ι → X}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => halfChord (f i) (g i)) :=
  continuous_op AR.halfChord continuous_halfChord hf hg

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Polar ===

-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Solar ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter

/-- Constant-speed ray, ignoring arguments < 0. -/
def IsRay {X : Type*} [MetricSpace X] (p : ℝ → X) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (p s) (p t) = |s - t| * dist (p 0) (p 1)

def rayPair {X : Type*} [Cat X] (p : ℝ → X) (z : X) : ℝ :=
  limUnder atTop (fun (t : ℝ) => (size (p t) ^ 2 - dist (p t) z ^ 2) / (2 * t))

/-- Directions at infinity (with speed). -/
structure Tits (X : Type*) [Cat X] where
  path : ℝ → X
  isRay : IsRay path
  nonpos ⦃s⦄ : s ≤ 0 → path s = 0

instance {X : Type*} [Cat X] : CoeFun (Tits X) (fun _ => ℝ → X) := ⟨Tits.path⟩

/-- Ray motion for positive time from any starting point. -/
def flow {X : Type*} [Cat X] (D : Tits X) (x : X) (t : ℝ) : X :=
  letI : Nonempty X := ⟨x⟩
  limUnder atTop (fun s => chord x (D s) (Set.projIcc 0 1 zero_le_one (t / s)))

/-- Solar map: core metric properties (enough, e.g., for the charge limit). -/
structure IsSolar {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) : Prop where
  size (x : X) : AR.size (R x) = AR.size x
  dist_le (x y : X) : dist (R x) (R y) ≤ dist x y

/-- A solar map commuting with scalar translations. -/
structure AxialSolar {X Y : Type*} [AxialCone X] [Axial Y] (R : X → Y) : Prop
    extends IsSolar R where
  shift (x : X) (t : ℝ) : R (AR.shift x t) = AR.shift (R x) t

/-- Specialization on the BT space.
For specialization on indicators see `AngleAPI`. -/
structure OrderedSolar {X Y : Type*} [BTCone X] [WBT Y] (R : X → Y) : Prop
    extends AxialSolar R where
  mono : Monotone R

def charge {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) (x : X) : Y → ℝ :=
  rayPair (fun t => R (dil t x))

end OAI.NumberTheory.HeckeWeil.AR
end
end

-- === END OAI.NumberTheory.HeckeWeil.AR.Solar ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Tensor.Tree ===
/-!
# Binary interpolation trees

Used to combine finitely many scales in tensorization.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

/-- Ordered binary interpolation tree with leaf labels. -/
inductive Blend (α : Type*) where
  | leaf (a : α)
  | fork (l r : Blend α) (t : I)

namespace Blend

variable {α X : Type*}

/-- Interpolate values on the leaves via geodesics. -/
@[simp] def eval [Cat X] (f : α → X) : Blend α → X
  | .leaf a => f a
  | .fork l r t => chord (eval f l) (eval f r) t

/-- Average values on the leaves according to interpolation weights. -/
@[simp] def avg (f : α → ℝ) : Blend α → ℝ
  | .leaf a => f a
  | .fork l r t => (1 - (t : ℝ)) * avg f l + t * avg f r

end Blend
end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Tensor.Tree ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

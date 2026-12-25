import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

/-!
Money-free port of OAI `ShaAV/Seed/Schedule.lean` (packet order, hypersurface degree,
fractions) over the platform `ParamV`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

open Conjectures.Bsd.ShaAvCoarseV1.SAV Filter Real

variable (u : ParamV)

set_option maxRecDepth 100000 in
/-- Packet order for a switch. -/
def ordSw : ℕ := Param.pow2Aux ((29900 + 30000 * u.dim) * u.t)

set_option maxRecDepth 100000 in
/-- Hypersurface degree. -/
def ell : ℕ := ordSw u * u.r ^ 100

set_option maxRecDepth 100000 in
theorem ordSw_real : (ordSw u : ℝ) = u.X ^ (29900 + 30000 * u.dim) := by
  rw [ordSw, (Param.pow2Aux _).2, V.X_eq, Nat.cast_pow, ← pow_mul, Nat.mul_comm]
  norm_num

set_option maxRecDepth 100000 in
theorem ell_ordSw : (ell u : ℝ) = ordSw u * u.X ^ 100 := by
  rw [ell, Nat.cast_mul, Nat.cast_pow]; rfl

set_option maxRecDepth 100000 in
theorem ell_eq : (ell u : ℝ) = u.P ^ 300 := by
  rw [ell_ordSw, ordSw_real, V.P_eq, ← pow_add, ← pow_mul]
  congr 1
  ring

set_option maxRecDepth 100000 in
theorem ordSw_pos : 0 < ordSw u := by
  have : (0 : ℝ) < ordSw u := by rw [ordSw_real]; exact pow_pos (V.X_pos u) _
  exact_mod_cast this

set_option maxRecDepth 100000 in
theorem ordSw_le : ordSw u ≤ ell u := by
  have : (ordSw u : ℝ) ≤ ell u := by
    rw [ell_ordSw]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (V.one_le_X u))
  exact_mod_cast this

set_option maxRecDepth 100000 in
theorem ell_pos : 0 < ell u := (ordSw_pos u).trans_le (ordSw_le u)

set_option maxRecDepth 100000 in
theorem cost_identity : u.P * ((ordSw u : ℝ) / ell u) ^ (u.dim + 1) = 1 := by
  have hx := (V.X_pos u).ne'
  have ho : (ordSw u : ℝ) ≠ 0 := by exact_mod_cast (ordSw_pos u).ne'
  rw [V.P_eq, ell_ordSw, ← div_div, div_self ho, Nat.add_comm u.dim 1, Nat.mul_comm,
    pow_mul, div_pow, one_pow]
  field_simp
  ring

set_option maxRecDepth 100000 in
theorem freq_identity :
    (u.X ^ 100 / u.P) * (ell u : ℝ) ^ u.dim = (ordSw u : ℝ) ^ u.dim := by
  have hx := (V.X_pos u).ne'
  rw [ell_ordSw, mul_pow, V.P_eq, pow_mul, pow_add, pow_one]
  field_simp

set_option maxRecDepth 100000 in
/-- Slack per ordinary packet (including the majority packet). -/
def loss : ℝ := (u.P ^ 210)⁻¹

set_option maxRecDepth 100000 in
theorem loss_pos : 0 < loss u := inv_pos.mpr (pow_pos (V.P_pos u) _)

set_option maxRecDepth 100000 in
theorem Y_le_ell : (u.Y : ℝ) ≤ ell u := by
  rw [ell_eq]
  exact (V.Y_lt_P u).le.trans (le_self_pow₀ (V.one_le_P u) (by norm_num))

set_option maxRecDepth 100000 in
theorem major_fraction {c : ℕ} (hc : c ≤ u.Y) :
    (1 - loss u) * (ell u : ℝ) ^ u.dim ≤ ((ell u - c : ℕ) : ℝ) ^ u.dim := by
  have hP := V.P_pos u
  have hP1 := V.one_le_P u
  have hℓ : (0 : ℝ) < ell u := by exact_mod_cast ell_pos u
  have hcY : (c : ℝ) ≤ u.Y := by exact_mod_cast hc
  have hcl : c ≤ ell u := by exact_mod_cast hcY.trans (Y_le_ell u)
  have hdY : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast V.dim_le_Y u
  have hYP := V.Y_lt_P u
  rw [Nat.cast_sub hcl, ← le_div_iff₀ (pow_pos hℓ _), ← div_pow,
    sub_div, div_self hℓ.ne', sub_eq_add_neg (1 : ℝ) ((c : ℝ) / _)]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hcle : (c : ℝ) / ell u ≤ 1 := by
    rw [div_le_one hℓ]; exact_mod_cast hcl
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
  rw [mul_neg, ← sub_eq_add_neg, sub_le_sub_iff_left]
  -- dim * (c / ell) ≤ P ^ -210
  rw [loss, ell_eq, ← mul_div_assoc, div_le_iff₀ (pow_pos hP _)]
  have h1 : (u.dim : ℝ) * c ≤ u.P ^ 2 := by
    rw [sq]
    exact mul_le_mul (hdY.trans hYP.le) (hcY.trans hYP.le) hc0 hP.le
  have h2 : (u.P ^ 210)⁻¹ * u.P ^ 300 = u.P ^ 90 := by
    rw [show (300 : ℕ) = 210 + 90 by norm_num, pow_add, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hP.ne'), one_mul]
  rw [h2]
  exact h1.trans (pow_le_pow_right₀ hP1 (by norm_num))

set_option maxRecDepth 100000 in
theorem ordinary_fraction {c : ℕ} (hc : c ≤ u.Y) :
    (1 - (u.P ^ 200)⁻¹ + loss u) * (ell u : ℝ) ^ u.dim ≤
      ((ell u - c : ℕ) : ℝ) ^ u.dim := by
  refine le_trans ?_ (major_fraction u hc)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hP := V.P_pos u
  have hP2 : (2 : ℝ) ≤ u.P := by
    have := V.Y_lt_P u
    have := V.Y_ge u
    have : (2 : ℝ) ≤ 10 ^ 100 := by norm_num
    linarith
  -- 2 * P^-210 ≤ P^-200
  have : 2 * (u.P ^ 210)⁻¹ ≤ (u.P ^ 200)⁻¹ := by
    rw [show (210 : ℕ) = 200 + 10 by norm_num, pow_add, mul_inv, ← mul_assoc,
      mul_comm 2, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hP2.trans (le_self_pow₀ (by linarith) (by norm_num))
  unfold loss
  linarith

set_option maxRecDepth 100000 in
theorem switch_fraction :
    (u.f + loss u) * (ell u : ℝ) ^ u.dim ≤ (ordSw u : ℝ) ^ u.dim := by
  rw [← freq_identity]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hP := V.P_pos u
  have hX1 := V.one_le_X u
  have hP1 := V.one_le_P u
  rw [V.f_def, loss, div_add' _ _ _ hP.ne', div_le_div_iff_of_pos_right hP]
  -- X^60 + P^-210 * P ≤ X^100
  have h1 : (u.P ^ 210)⁻¹ * u.P ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one (pow_pos hP _)]
    exact le_self_pow₀ hP1 (by norm_num)
  have h2 : u.X ^ 60 + 1 ≤ u.X ^ 100 := by
    have hX2 : (2 : ℝ) ≤ u.X := by
      have := V.t_lt_X u
      have := V.t_ge u
      have : (2 : ℝ) ≤ 10 ^ 100 := by norm_num
      linarith
    have : u.X ^ 100 = u.X ^ 60 * u.X ^ 40 := by rw [← pow_add]
    rw [this]
    have h60 : 1 ≤ u.X ^ 60 := one_le_pow₀ hX1
    have h40 : 2 ≤ u.X ^ 40 := hX2.trans (le_self_pow₀ hX1 (by norm_num))
    nlinarith
  linarith

set_option maxRecDepth 100000 in
/-- Fraction in the majority orbit hitting a fixed mark. -/
theorem fraction_inter {α : Type*} {A B T : Set α}
    (hT : T.Finite) (ha : A ⊆ T) (hb : B ⊆ T)
    {r s : ℝ} (hr : 0 ≤ r)
    (hac : (1 - s) * T.ncard ≤ A.ncard)
    (hbc : (r + s) * T.ncard ≤ B.ncard) :
    r * A.ncard ≤ (A ∩ B).ncard := by
  have eq := Set.ncard_union_add_ncard_inter A B (hT.subset ha) (hT.subset hb)
  have le := Set.ncard_le_ncard (Set.union_subset ha hb) hT
  have e : (A.ncard : ℝ) + B.ncard ≤ T.ncard + (A ∩ B).ncard := by
    exact_mod_cast show A.ncard + B.ncard ≤ T.ncard + (A ∩ B).ncard by omega
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_ncard ha hT)) hr) ?_
  linarith only [e, hac, hbc]

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Asym

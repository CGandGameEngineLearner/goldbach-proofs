import Conjectures.Bsd.S3P761CommonSupply.M15OriCompose

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   RADCOM/C06/Orientation/Syn/Boundary.lean (`Slack` convexity & rank-one width bound). -/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupplyAux.Ori

open Conjectures.Bsd.SeedC03 (HMat QMat QRow)

/-! ## Excess rank in one variable (`Slack`) -/

/-- Excess over a linear function: midpoint convex and zero on the positive axis
implies antitone and hence nonnegative. -/
structure Slack (δ : ℚ → ℝ) : Prop where
  mid (x : ℚ) {d : ℚ} : 0 < d → 2 * δ (x + d) ≤ δ x + δ (x + d + d)
  tail {x : ℚ} : 0 < x → δ x = 0

namespace Slack
variable {δ : ℚ → ℝ} (h : Slack δ)
include h

lemma slope (x : ℚ) {d : ℚ} (hd : 0 < d) (n : ℕ) :
    δ (x + d) - δ x ≤ δ (x + n * d + d) - δ (x + n * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    linarith [h.mid (x + n * d) hd]

lemma anti : Antitone δ := by
  rintro x y hxy
  obtain rfl | hxy := hxy.eq_or_lt
  · exact le_rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (-x / (y - x))
  have hn' : 0 < x + n * (y - x) := by
    rw [div_lt_iff₀ (sub_pos.mpr hxy)] at hn
    linarith
  have := h.slope x (sub_pos.mpr hxy) n
  rw [h.tail (add_pos hn' (sub_pos.mpr hxy)), h.tail hn', add_sub_cancel] at this
  linarith

lemma nonneg (x : ℚ) : 0 ≤ δ x :=
  (h.tail (show 0 < max x 1 by positivity)).symm.le.trans (h.anti (le_max_left _ _))

lemma zero {x y : ℚ} (hxy : 0 < x + y)
    (hz : ∀ z : ℚ, z + y < 0 → δ z = -((z : ℝ) + y)) :
    δ x = 0 := by
  by_contra hne
  obtain ⟨ε, he, he'⟩ := exists_rat_btwn ((h.nonneg x).lt_of_ne (Ne.symm hne))
  have heq : 0 < ε := by exact_mod_cast he
  have := h.anti (show -y - ε ≤ x by linarith)
  rw [hz (-y - ε) (by linarith)] at this
  push_cast at this
  linarith

end Slack

/-! ## Rank-one quadratic identity for boundary widths -/

lemma boundary_quad_identity (x y : ℝ) (u v : QRow ℕ) :
    (x + y) • (x • u.sq + y • v.sq) =
      (x * y) • (v - u).sq + (y • v + x • u).sq := by
  rw [QMat.sq_sub, QMat.sq_add, QMat.smul_cross, QMat.cross_smul,
    QMat.sq_smul_aux, QMat.sq_smul_aux, QMat.cross_comm v u]
  module

end Conjectures.Bsd.S3P761CommonSupplyAux.Ori

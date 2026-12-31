import Conjectures.TriangleLogSaving.Dc04.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology

structure Scale (T X : ℕ) : Prop where
  big : 1024 ≤ T
  size : (T:ℝ)^10000 ≤ X
  logs : Real.log X ≤ T

theorem Scale.pos {T X : ℕ} (h : Scale T X) : 0 < T := by have := h.big; omega
theorem Scale.one {T X : ℕ} (h : Scale T X) : 1 ≤ (T:ℝ) := by
  exact_mod_cast (show 1 ≤ T from h.pos)
theorem Scale.huge {T X : ℕ} (h : Scale T X) : (1024:ℝ) ≤ T := by exact_mod_cast h.big
theorem Scale.start {T X : ℕ} (h : Scale T X) : 1024 ≤ X := by
  exact_mod_cast h.huge.trans ((le_self_pow₀ h.one (by decide : 10000 ≠ 0)).trans h.size)
theorem Scale.xpos {T X : ℕ} (h : Scale T X) : 0 < X := by have := h.start; omega
theorem Scale.more {T X : ℕ} (h : Scale T X) {k : ℕ} (hk : k ≤ 10000) :
    (T:ℝ)^k ≤ X :=
  (pow_le_pow_right₀ h.one hk).trans h.size

theorem Scale.height {T X : ℕ} (h : Scale T X) : T^400 ≤ X := by
  exact_mod_cast h.more (show 400 ≤ 10000 by decide)

def Okay (T M P B : ℕ) : Prop :=
  Scale T M ∧ Scale T P ∧ Scale T B ∧ M ≤ 1000*(P*B) ∧ P*B ≤ M
end DR

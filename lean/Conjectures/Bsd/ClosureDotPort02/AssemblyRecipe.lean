import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Recipe blob 866d19a070554e54a6c8ed237a0624c4d67507e2.
Changes: ordinary arithmetic tactics.
-/

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

/-- Game-global parameters. -/
structure Recipe where
  rank : Bool
  N : ℕ
  η : ℝ
  pos : 1 ≤ N
  test : rank = false → N = 1
  jitter : 0 < η
  small : η ≤ 1/10
  integer : ∃ k : ℕ, η = (2 * k : ℝ)⁻¹

namespace Recipe
variable (d : Recipe)

theorem casts : 1 ≤ (d.N : ℝ) := by exact_mod_cast d.pos

def fee : ℝ := if d.rank then d.η^2 else 1

end Recipe

/-- Data for one slot, before realization in station.
`x` is log-frequency left endpoint. `ℓ` length.
`m` weight. `C` clip. `b` bank. `σ` sign. -/
structure Strip where
  x : ℝ
  ℓ : ℝ
  m : ℝ
  C : ℝ
  b : ℝ
  σ : ℝ
  pos : 0 < ℓ
  short : ℓ ≤ 1/10
  weight : 0 < m
  clip : 0 < C
  bank : 1000 * (1+C) ≤ b
  sign : σ = 1 ∨ σ = -1

namespace Strip

variable (q : Strip)

/-- Left frequency. -/
def s := exp q.x

def band := Set.Ioc q.x (q.x + q.ℓ)

/-- Thickness coefficient, i.e. actual thickness / ε. -/
def amp := 8 * q.b * q.m * √q.s

def taxLog (d : Recipe) := log (2 * d.N / (d.η * q.ℓ))

def tail := ((1+q.C)^2)⁻¹

def diag (d : Recipe) := q.ℓ * (q.b*q.m)^2 * q.taxLog d

def lin (d : Recipe) := q.ℓ * q.m * q.b * (q.b/d.N + q.tail + √d.η)

def cost (d : Recipe) := d.N * q.diag d + q.lin d + d.fee

theorem bank_one : 1 ≤ q.b := by linarith only [q.bank, q.clip]
theorem s_pos : 0 < q.s := exp_pos _
theorem amp_pos : 0 < q.amp := by
  unfold amp
  have hb : 0 < q.b := lt_of_lt_of_le zero_lt_one q.bank_one
  exact mul_pos (mul_pos (mul_pos (by norm_num) hb) q.weight) (Real.sqrt_pos.2 q.s_pos)

end Strip
end OAI.NumberTheory.RankCircuits.Assembly

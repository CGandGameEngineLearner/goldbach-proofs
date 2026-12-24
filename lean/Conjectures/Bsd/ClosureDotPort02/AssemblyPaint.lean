import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
Assembly/Paint blob 08109d574c1b2229d5c10b6b295923a534157d0c.
-/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly
namespace Strip
variable (q : Strip) (d : Recipe)

def δ := 1 / (d.N * Real.sqrt q.s)
def D := q.b * q.δ d
def ramp (j : ℕ) := (2 * j * q.C / d.N) * q.δ d

theorem δ_pos : 0 < q.δ d := by
  unfold δ
  have hN : (0 : ℝ) < d.N := zero_lt_one.trans_le d.casts
  exact div_pos zero_lt_one (mul_pos hN (Real.sqrt_pos.2 q.s_pos))

theorem D_pos : 0 < q.D d := by
  unfold D
  exact mul_pos (zero_lt_one.trans_le q.bank_one) (q.δ_pos d)

def paint (i u x v : ℝ) :=
  let V := Real.exp ((q.x-x)/2)*v
  q.δ d * (-(q.σ*i)*Conjectures.Bsd.SeedTests.Window.clip q.C V -
    d.η*u*Conjectures.Bsd.SeedTests.Window.clip (q.C/d.η) V)
end Strip
end OAI.NumberTheory.RankCircuits.Assembly

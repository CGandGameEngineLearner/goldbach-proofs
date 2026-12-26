import Conjectures.Erdos.P388.Part089
import Conjectures.Erdos.P388.Part099
import Conjectures.Erdos.P388.Part100

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.DecodeSchedule
section FileDecodeSchedule
section
noncomputable section

namespace Consecutive.Final.Fixed

open Real Filter Ratio Realize Detect
open IntegerProxy.PrimeTransport (Tuning)

variable {l : ℕ}

namespace Frame

def height (f : Frame l) (M : ℝ) := (3*f.C+4)*M

structure Schedule (f : Frame l) where
  ρ : ℝ
  ω : ℝ
  ε : ℝ
  R : Tuning (Fin (f.dim ω+1))
  positive : 0 < l
  aperture : 0 < ρ
  small : ρ ≤ rhoLimit f.C f.g
  depth : R.s = f.m + 1
  degree : ((f.m:ℝ)+3)*(f.C+3)+1 ≤ R.σ.Cstar
  radius : R.σ.rho ≤ ρ/2
  saving : R.σ.zeta ≤ f.g / (2*(3*f.C+4))
  precision : f.prec ω
  digits : ω ≤ 1/R.K
  axes : f.dim ω+1 ≤ R.σ.n
  fee : Decode.feeCut R.σ.S f.C ρ (min (f.g^2) ω) (f.dim ω+1) ≤ R.σ.n
  helpers : (max f.C (f.C+2) + 10*((f.b:ℝ)+f.z))/ω ≤ exp (350*R.X)
  exponent : 0 < ε
  half : ε < 1/2
  allowance : f.U*ε ≤ ω/8
  clearing : f.U*ε ≤ exp (-500*R.X)/100

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem schedule_exists (f : Frame l) (hl : 0 < l) : Nonempty f.Schedule := by
  have hg := f.gpos hl
  have hc := f.Cpos
  have hz : 0 < f.g / (2*(3*f.C+4)) := by positivity
  obtain ⟨S,hS⟩ := (Decode.Uniform.choose (f.m+1) (by have := f.many; omega)
    (f.rho_pos hl) hz (((f.m:ℝ)+3)*(f.C+3)+1)).exists
  obtain ⟨K,hK,hkp⟩ := (hS.and (eventually_gt_atTop 0)).exists
  obtain ⟨ω,ho,hk⟩ := f.precision hl (1/K) (by positivity)
  let w := (max f.C (f.C+2) + 10*((f.b:ℝ)+f.z))/ω
  obtain ⟨u,hw⟩ := hK (f.dim ω+1) ⌈w⌉₊ f.C (min (f.g^2) ω)
  obtain ⟨R,he,hs,hr⟩ := u.choice (Fin (f.dim ω+1)) (by simp)
  have hw' : w ≤ exp (350*R.X) := by
    have hn : w ≤ R.σ.n := by rw [he]; exact (Nat.le_ceil w).trans (Nat.cast_le.mpr hw)
    have hb : (1:ℝ) ≤ R.σ.B := one_le_pow₀ (by linarith only [R.σ.hS])
    have hx : (R.σ.n:ℝ) ≤ R.X := le_mul_of_one_le_right (by positivity) hb
    linarith only [hn,hx,Real.add_one_le_exp (350*R.X),R.X_pos]
  have hu : 0 < (f.U:ℝ) := Nat.cast_pos.mpr f.Upos
  obtain ⟨ε,hε,hhalf,he',hω⟩ := f.epsilon ho (exp (-500*R.X)/100/f.U) (by positivity)
  exact ⟨⟨rhoLimit f.C f.g,ω,ε,R,hl,f.rho_pos hl,le_rfl,hs,
    by rw [he]; exact u.degree, by rw [he]; exact u.radius,
    by rw [he]; exact u.saving, ho, by rwa [hr], by rw [he]; exact u.axes,
    by rw [he]; exact u.fee,hw',hε,hhalf,hω,(le_div_iff₀' hu).mp he'⟩⟩

end Frame
end Consecutive.Final.Fixed
end
end
end FileDecodeSchedule

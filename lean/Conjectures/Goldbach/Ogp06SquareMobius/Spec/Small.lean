import Conjectures.Goldbach.Ogp06SquareMobius.Geo.Error
import Mathlib.Analysis.SpecificLimits.Normed

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Spec.Small.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Errors smaller than every exponential of radius strictly above the target. -/
noncomputable section
namespace OGP.Spec
open R43 Filter Topology
def Small (r : ℝ) (u : ℕ → ℂ) := ∀ R : ℝ, r < R → Bound R u

variable {r : ℝ} {u v : ℕ → ℂ}
theorem Small.congr (a : Small r u) (e : ∀ n, 0 < n → u n = v n) : Small r v := by
  intro R h
  obtain ⟨C,c,t⟩ := a R h
  exact ⟨C,c,fun n hn => by rw [← e n hn];exact t _ hn⟩

theorem Small.add (a : Small r u) (b : Small r v) : Small r (fun n => u n + v n) := by
  intro R h
  obtain ⟨C,c,t⟩ := a R h
  obtain ⟨D,d,z⟩ := b R h
  refine ⟨C+D,add_nonneg c d,fun n hn => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (t n hn) (z n hn))

theorem Small.mul (a : Small r u) (b : ℂ) : Small r (fun n => b * u n) := by
  intro R h
  obtain ⟨C,c,t⟩ := a R h
  refine ⟨‖b‖*C,by positivity,fun n hn => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (t _ hn) (norm_nonneg _)

theorem Small.pow_mul (a : Small r u) {b : ℂ} (e : 0 < ‖b‖) :
    Small (‖b‖*r) (fun n => b^n * u n) := by
  intro R h
  obtain ⟨C,c,t⟩ := a (R/‖b‖) ((lt_div_iff₀' e).mpr h)
  refine ⟨C,c,fun n hn => ?_⟩
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (t n hn) (by positivity : 0 ≤ ‖b‖^n)).trans ?_
  rw [mul_left_comm,← mul_pow,mul_div_cancel₀ _ e.ne']

theorem Small.of_bound (r0 : 0 ≤ r) (a : Bound r u) : Small r u := by
  obtain ⟨C,c,t⟩ := a
  exact fun R h => ⟨C,c,fun n hn => (t _ hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 h.le _) c)⟩

theorem Small.poly (r0 : 0 ≤ r) (C : ℝ) (c : 0 ≤ C) (d : ℕ)
    (t : ∀ n : ℕ, 0 < n → ‖u n‖ ≤ C*((n:ℝ)+1)^d*r^n) : Small r u := by
  intro R h
  have hR := lt_of_le_of_lt r0 h
  have k := tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg r0 hR.le)
    ((div_lt_one hR).mpr h)
  obtain ⟨B,b⟩ := k.bddAbove_range
  refine ⟨C*(2:ℝ)^d*|B|,by positivity,fun n hn => (t n hn).trans ?_⟩
  have l : (n:ℝ)^d*(r/R)^n ≤ |B| := (b (Set.mem_range_self n)).trans (le_abs_self _)
  have a : (n:ℝ)+1 ≤ 2*n := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  calc
    _ ≤ C*(2*n)^d*r^n := by gcongr
    _ = C*2^d*((n:ℝ)^d*(r/R)^n)*R^n := by rw [mul_pow,div_pow]; field_simp
    _ ≤ _ := by gcongr

def radius (p w : ℕ) := Real.sqrt p ^ (w+1)
def pole (p w : ℕ) := (Real.sqrt p:ℂ) ^ (w+2)

theorem rad_sq (p w : ℕ) : radius p w ^ 2 = (p:ℝ)^(w+1) := by
  rw [radius,← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]

theorem pole_sq (p w : ℕ) : ‖pole p w‖^2 = (p:ℝ)^(w+2) := by
  rw [pole,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]

theorem rad_pos {p : ℕ} [hp : Fact p.Prime] (w : ℕ) : 0 < radius p w := by
  have := hp.out.pos
  unfold radius
  positivity

theorem rad_two (p w : ℕ) : radius p (w+2) = (p:ℝ)*radius p w := by
  rw [radius,radius,show w+2+1=2+(w+1) by omega,pow_add,Real.sq_sqrt (by positivity)]

theorem pole_two (p w : ℕ) : pole p (w+2) = (p:ℂ)*pole p w := by
  rw [pole,pole,show w+2+2=2+(w+2) by omega,pow_add,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
end OGP.Spec

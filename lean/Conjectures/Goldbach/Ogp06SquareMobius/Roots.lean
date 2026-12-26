import Conjectures.Goldbach.Ogp06SquareMobius.Local

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Roots.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The local square sum excludes the pole, and two small roots control every prime power. -/
noncomputable section
namespace OGP.Form
open Filter Topology
variable {N k p : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  (f : Form N k χ a) (hp : p.Prime) {x y : ℂ}
  (s : x+y = a p) (m : x*y = χ p * (p:ℂ)^(k-1))

include f hp s m in
theorem split_eq (j : ℕ) :
    a (p^(j+1)) - y * a (p^j) = x^(j+1) := by
  induction j with
  | zero => rw [pow_one,pow_one,pow_zero,f.one,mul_one,← s,add_sub_cancel_right]
  | succ j ih =>
    rw [f.recursion hp j,← s,← m,pow_succ x (j+1),← ih]
    ring

include f hp s m in
theorem off_pole : ‖x‖^2 ≠ (p:ℝ)^k := by
  intro hx
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  let v := localW p (wt k a)
  have e : Tendsto v atTop (𝓝 0) := (f.local_summable hp).tendsto_atTop_zero
  have t : Tendsto (fun n => 2*v (n+1) + (2*‖y‖^2/(p:ℝ)^k)*v n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,Function.comp_def] using
      ((e.comp (tendsto_add_atTop_nat 1)).const_mul (2:ℝ)).add
        (e.const_mul (2*‖y‖^2/(p:ℝ)^k))
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
  have u : ‖x^(n+1)‖^2 ≤
      2*‖a (p^(n+1))‖^2 + 2*‖y‖^2*‖a (p^n)‖^2 := by
    rw [← f.split_eq hp s m n]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    rw [norm_mul]
    nlinarith only [sq_nonneg (‖a (p^(n+1))‖ - ‖y‖*‖a (p^n)‖)]
  rw [norm_pow,← pow_mul,mul_comm (n+1),pow_mul,hx] at u
  apply hn.not_ge
  dsimp only [v]
  rw [f.local_eq,f.local_eq,pow_succ] 
  convert (one_le_div (by positivity : 0 < ((p:ℝ)^k)^(n+1))).mpr u using 1
  rw [pow_succ]
  field_simp
  ring

include f hp s m in
theorem pow_bound {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (j : ℕ) :
    ‖a (p^j)‖ ≤ (j+1:ℝ) * r^j := by
  have z := (norm_nonneg _).trans hx
  induction j with
  | zero => simp [f.one]
  | succ j ih =>
    have t := sub_eq_iff_eq_add.mp (f.split_eq hp s m j)
    rw [t]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow]
    apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx _) (mul_le_mul hy ih
      (norm_nonneg _) (by positivity))).trans
    push_cast
    rw [pow_succ]
    exact le_of_eq (by ring)

include f hp s m in
theorem good_power {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (b : r^2 = (p:ℝ)^(k-1)) (j : ℕ) : wt k a (p^j) ≤ (j+1:ℝ)^2 := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [wt_eq f.weight,Nat.cast_pow,div_le_iff₀ (by positivity)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (f.pow_bound hp s m hx hy j) 2).trans
  rw [mul_pow,← pow_mul,mul_comm j,pow_mul,b,← pow_mul,← pow_mul,Nat.mul_comm (k-1)]
end OGP.Form

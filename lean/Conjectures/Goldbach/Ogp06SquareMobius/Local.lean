import Conjectures.Goldbach.Ogp06SquareMobius.Exp
import Conjectures.Goldbach.Ogp06SquareMobius.Remove

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Local.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Exponential summability at every fixed prime, including primes dividing the level. -/
noncomputable section
open Finset Filter
namespace OGP.Form
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

lemma weights (f : Form N k χ a) : Weight (wt k a) :=
  ⟨wt_nonneg, f.zero_wt, f.one_wt, f.mul_wt, f.wave.mean, f.wave.harmonic⟩

lemma cut_lower (f : Form N k χ a) {p : ℕ} (hp : p.Prime) : RawLower (cut p (wt k a)) := by
  have h : cut p (wt k a) = wt k (drop p a) := by
    funext n
    unfold cut wt normalized drop
    split <;> simp
  rw [h]
  exact (f.drop_wave hp).linear

lemma local_summable (f : Form N k χ a) {p : ℕ} (hp : p.Prime) : Summable (localW p (wt k a)) :=
  f.weights.summable hp (f.cut_lower hp)

lemma product (f : Form N k χ a) {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    a (p^(i+j+2)) = a (p^(i+1)) * a (p^(j+1)) -
      (χ p * (p:ℂ)^(k-1)) * (a (p^i) * a (p^j)) := by
  induction i generalizing j with
  | zero => simp [f.recursion hp, f.one]
  | succ i ih =>
    rw [show i+1+j+2 = i+(j+1)+2 by omega, ih (j+1), f.recursion hp i, f.recursion hp j]
    ring

lemma local_eq (f : Form N k χ a) (p i : ℕ) :
    localW p (wt k a) i = ‖a (p^i)‖ ^ 2 / ((p:ℝ)^k)^i := by
  have hk : 1 ≤ k := le_trans (by decide) f.weight
  rw [localW, wt_eq f.weight, Nat.cast_pow, div_div, ← pow_succ,
    Nat.sub_add_cancel hk, ← pow_mul, Nat.mul_comm i, pow_mul]

lemma local_ineq (f : Form N k χ a) {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    localW p (wt k a) (i+j+2) ≤
      2 * localW p (wt k a) (i+1) * localW p (wt k a) (j+1) +
      2 * localW p (wt k a) i * localW p (wt k a) j := by
  let c := χ p * (p:ℂ)^(k-1)
  let x := a (p^(i+1)) * a (p^(j+1))
  let y := a (p^i) * a (p^j)
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hc : ‖c‖ ≤ (p:ℝ)^k := by
    dsimp only [c]
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
      (pow_le_pow_right₀ hp1 (by omega))
  have he : ‖x - c*y‖^2 ≤ 2*‖x‖^2 + 2*((p:ℝ)^k)^2*‖y‖^2 := by
    have hu : ‖x - c*y‖ ≤ ‖x‖ + (p:ℝ)^k * ‖y‖ := (norm_sub_le _ _).trans
      (by rw [norm_mul c y]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by
      nlinarith only [sq_nonneg (‖x‖ - (p:ℝ)^k*‖y‖)])
  simp only [f.local_eq p]
  rw [f.product hp]
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ ((p:ℝ)^k)^(i+j+2))).trans_eq ?_
  unfold x y
  rw [norm_mul, norm_mul, mul_pow, mul_pow, pow_add ((p:ℝ)^k) (i+j) 2, pow_add ((p:ℝ)^k) i j, pow_succ ((p:ℝ)^k) i,
    pow_succ ((p:ℝ)^k) j]
  field_simp

theorem exponential (f : Form N k χ a) {p : ℕ} (hp : p.Prime) :
    Exponential p (wt k a) :=
  exponential_of_local hp f.weights (f.local_summable hp) (f.local_ineq hp)

end OGP.Form

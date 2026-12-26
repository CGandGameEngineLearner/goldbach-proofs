import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Basic.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Coefficient and normalization identities for the eigenform in the question. -/

noncomputable section
open Finset Filter
open scoped Real
namespace OGP

def term (a : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  a n * Complex.exp (2 * π * Complex.I * n * z)

def series (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, term a z n

def normalized (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a n / Complex.ofReal ((n : ℝ) ^ (((k : ℝ) - 1) / 2))

def wt (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℝ := ‖normalized k a n‖ ^ 2

structure Wave (M k : ℕ) (a : ℕ → ℂ) : Prop where
  level : 0 < M
  weight : 2 ≤ k
  zero : a 0 = 0
  one : a 1 = 1
  summ : ∀ z : ℂ, 0 < z.im → Summable (term a z)
  bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
    ‖series a z‖ * z.im ^ ((k : ℝ)/2) ≤ C
  symm : ∀ u v w d : ℤ, u*d-v*w=1 → (M : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
    ‖series a ((u*z+v)/(w*z+d))‖ = ‖(w*z+d)^k * series a z‖

structure Form (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) : Prop where
  level : 0 < N
  weight : 2 ≤ k
  zero : a 0 = 0
  one : a 1 = 1
  summ : ∀ z : ℂ, 0 < z.im → Summable (term a z)
  bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
    ‖series a z‖ * z.im ^ ((k : ℝ)/2) ≤ C
  modular : ∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
    series a ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * series a z
  hecke : ∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
    ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2))

variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

lemma char_unit (χ : DirichletCharacter ℂ N) {u v w d : ℤ}
    (h : u*d-v*w=1) (hw : (N : ℤ) ∣ w) : ‖χ (d : ZMod N)‖ = 1 := by
  have he : (u : ZMod N) * d = 1 := by
    have ht : (u : ZMod N)*d-v*w=1 := by exact_mod_cast congrArg (Int.cast (R := ZMod N)) h
    rw [show (w : ZMod N) = 0 from (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw, mul_zero, sub_zero] at ht
    exact ht
  have hn : ‖χ (u : ZMod N)‖ * ‖χ (d : ZMod N)‖ = 1 := by
    rw [← norm_mul, ← map_mul, he, map_one, norm_one]
  exact le_antisymm (χ.norm_le_one _) (hn.symm.le.trans
    (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)))

theorem Form.wave (f : Form N k χ a) : Wave N k a := by
  refine ⟨f.level, f.weight, f.zero, f.one, f.summ, f.bound, ?_⟩
  intro u v w d h hw z hz
  rw [f.modular u v w d h hw z hz, mul_assoc, norm_mul, char_unit _ h hw, one_mul]

lemma wt_nonneg (n : ℕ) : 0 ≤ wt k a n := sq_nonneg _

lemma wt_eq (hk : 2 ≤ k) (a : ℕ → ℂ) (n : ℕ) :
    wt k a n = ‖a n‖^2 / (n : ℝ)^(k-1) := by
  unfold wt normalized
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (((k : ℝ) - 1) / 2 * (↑(2 : ℕ) : ℝ)) = ((k-1:ℕ):ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring,
    Real.rpow_natCast]

lemma Form.one_wt (f : Form N k χ a) : wt k a 1 = 1 := by simp [wt,normalized,f.one]

lemma Form.zero_wt (f : Form N k χ a) : wt k a 0 = 0 := by simp [wt,normalized,f.zero]

lemma Form.mul (f : Form N k χ a) (m n : ℕ) (hc : m.Coprime n) : a (m*n) = a m * a n := by
  rcases m.eq_zero_or_pos with rfl|hm
  · simp [f.zero]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [f.zero]
  rw [f.hecke _ _ hm hn, hc.gcd_eq_one]
  simp

lemma Form.mul_wt (f : Form N k χ a) (m n : ℕ) (hc : m.Coprime n) :
    wt k a (m*n) = wt k a m * wt k a n := by
  simp only [wt_eq f.weight, f.mul m n hc, norm_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

lemma Form.at_prime (f : Form N k χ a) {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    a p * a n = a (p*n) + if p ∣ n then χ p * (p:ℂ)^(k-1) * a (n/p) else 0 := by
  rw [f.hecke _ _ hp.pos hn]
  split
  next h =>
    rw [Nat.gcd_eq_left h, hp.divisors, sum_insert (by simp [hp.ne_one.symm]), sum_singleton,
      sq p, Nat.mul_div_mul_left _ _ hp.pos]
    simp
  next h =>
    rw [(hp.coprime_iff_not_dvd.mpr h).gcd_eq_one]
    simp

lemma Form.recursion (f : Form N k χ a) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    a (p^(j+2)) = a p * a (p^(j+1)) - χ p * (p : ℂ)^(k-1) * a (p^j) := by
  rw [f.at_prime hp (pow_pos hp.pos _), ite_eq_left (dvd_pow_self p (by omega : j+1 ≠ 0)),
    show p^(j+1)/p = p^j by rw [pow_succ, Nat.mul_div_cancel _ hp.pos], add_sub_cancel_right, pow_succ' p (j+1)]

end OGP

import Mathlib
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.WireBase

/-!
Explicit dyadic inequalities for the Euclidean induction. Scale definitions
follow openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/HeckeWeil/Flats/Scale.lean, Apache-2.0. The estimates
use ordinary inequalities on exponents.
-/

noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.Scale

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open scoped Classical

variable (c : Scale)

structure Levels : Prop where
  k : c.k ≤ c.M
  m : 1000000000000000000 ≤ c.M
  r0 : 1000000000000000000 * c.M ≤ c.R0
  r : 1000000000000000000 * c.R0 ≤ c.R
  ds : 1000000000000000000 * c.R ≤ c.dS
  s : 1000000000000000000 * c.dS ≤ c.S
  p : 1000000000000000000 * c.S ≤ c.dp
  j : 1000000000000000000 * c.dp ≤ c.dJ
  h : c.dH = 10 * c.dJ
  t : 1000000000000000000 * c.dJ ≤ c.dT
  big : 1000000000000000000 * c.dT ≤ c.h

lemma levels : c.Levels := by
  refine ⟨c.k_upper, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c.dH_eq, ?_, ?_⟩
  · simpa only [scaleGap, shield_eq] using c.M_lower
  · simpa only [scaleGap, shield_eq] using c.R0_lower
  · simpa only [scaleGap, shield_eq] using c.R_lower
  · simpa only [scaleGap, shield_eq] using c.dS_lower
  · simpa only [scaleGap, shield_eq] using c.S_lower
  · simpa only [scaleGap, shield_eq] using c.dp_lower
  · simpa only [scaleGap, shield_eq] using c.dJ_lower
  · simpa only [scaleGap, shield_eq] using c.dT_lower
  · simpa only [scaleGap, shield_eq] using c.h_lower

lemma expDiv {a b : ℕ} (h : b ≤ a) : 2 ^ a / 2 ^ b = 2 ^ (a - b) := by
  have e : 2 ^ (a - b) * 2 ^ b = (2 : ℕ) ^ a := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [← e, Nat.mul_div_cancel _ (by positivity : 0 < (2 : ℕ) ^ b)]

lemma expLe {a b : ℕ} (h : a ≤ b) : (2 : ℕ) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

lemma expPlus {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ a) (hab : a < b) :
    x + y ≤ 2 ^ b := by
  refine (Nat.add_le_add hx hy).trans ?_
  rw [← mul_two, ← pow_succ]
  exact expLe hab

def qLog := c.dH - c.dp * 20
def boxLog := c.h + c.dp * 10000 - c.S * 4
def eLog := c.dT + c.boxLog
lemma q_pow : c.q = 2 ^ c.qLog := by
  rw [c.q_eq, c.H_eq, c.p_eq, ← pow_mul, expDiv]
  · rfl
  · obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
    omega

lemma box_pow : c.P = 2 ^ c.boxLog := by
  have b : c.h = 2 ^ (c.dp * 10000) := by rw [c.h_eq, c.p_eq, shield_eq, pow_mul]
  rw [c.P_eq, c.s_eq, ← pow_mul, ← show 2 ^ (c.h + c.dp * 10000) =
      2 ^ c.h * c.h by rw [pow_add]; exact congrArg (2 ^ c.h * ·) b.symm, expDiv]
  · rfl
  · obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
    omega

lemma e_pow : c.E = 2 ^ c.eLog := by rw [c.E_eq, c.T_eq, c.box_pow, ← pow_add]; rfl

lemma expAdd {x y a b d : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b)
    (ha : a < d) (hb : b < d) : x + y ≤ 2 ^ d :=
  expPlus (hx.trans (expLe (le_max_left a b))) (hy.trans (expLe (le_max_right a b)))
    (max_lt ha hb)

lemma factor_k : c.k ≤ 2 ^ c.R :=
  (show c.k ≤ 2 ^ c.k from Nat.lt_two_pow_self.le).trans (expLe (by
    obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
    omega))

lemma exp_saved (i : ℕ) (hi : i ≤ 2000) :
    c.E / c.r ^ i = 2 ^ (c.eLog - c.R * i) := by
  rw [c.e_pow, c.r_eq, ← pow_mul, expDiv]
  exact (Nat.mul_le_mul_left _ hi).trans (by
    unfold eLog
    obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
    omega)

lemma r_large : 16 ≤ c.r := by
  rw [c.r_eq]
  change 2 ^ 4 ≤ 2 ^ c.R
  apply expLe
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma energy_pos : 0 < c.E := by rw [c.e_pow]; positivity

lemma h_pow : c.h = 2 ^ (c.dp * 10000) := by
  rw [c.h_eq, c.p_eq, shield_eq, pow_mul]

lemma q_bound : 0 < c.q := by rw [c.q_pow]; positivity

lemma s_strong : 1000000000000000000 * c.dT ≤ c.s := by
  rw [c.dT_eq, c.s_eq, c.S_eq, ← pow_mul]
  refine (Nat.mul_le_mul_right _ (show 1000000000000000000 ≤ 2 ^ 60 by decide)).trans ?_
  rw [← pow_add]
  apply expLe
  have he := c.S_eq
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma bit_bound : 2 ≤ c.S := by
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  omega

lemma s_pos : 0 < c.s := by rw [c.s_eq]; positivity
lemma t_pos : 0 < c.T := by rw [c.T_eq]; positivity
lemma h_pos : 0 < c.h := by rw [c.h_pow]; positivity
lemma box_pos : 0 < c.P := by rw [c.box_pow]; positivity
lemma lanes_pos : 0 < c.H := by rw [c.H_eq]; positivity

lemma tax_eq : c.speedSave = 2 ^ (c.eLog - c.R * 100) := by
  rw [speedSave, shield_eq, c.exp_saved _ (by decide)]

end Conjectures.Bsd.ShaFlatsIndstepV1.Scale

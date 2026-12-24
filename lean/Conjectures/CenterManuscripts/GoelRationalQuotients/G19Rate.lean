import Conjectures.CenterManuscripts.GoelRationalQuotients.G18Collect

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat
variable {B n T : ℕ} {x y : ℚ}

def rate (B : ℕ) : ℚ := 1 + 1/(B:ℚ)^3

theorem rate_pos : 0 < rate B := by unfold rate; positivity

theorem rate_le (hx : Box B x) (hy : Box B y) (hlt : y < x) : rate B * y ≤ x := by
  have b : 0 < (B:ℚ) := by exact_mod_cast hx.pos
  have d : (x-y).den ≤ B*B :=
    (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)).trans
      (Nat.mul_le_mul hx.2 hy.2)
  have h := one_le_abs_mul (sub_pos.mpr hlt).ne' d
  rw [abs_of_pos (sub_pos.mpr hlt), Nat.cast_mul] at h
  have u := (le_abs_self y).trans hy.abs_le
  have v := mul_le_mul_of_nonneg_left h b.le
  unfold rate
  field_simp
  nlinarith

theorem rate_large (hb : 0 < B) (hn : B^3*T ≤ n) : (T:ℚ) ≤ rate B ^ n := by
  have b : 0 < (B:ℚ) := by exact_mod_cast hb
  have e : (B:ℚ)^3 * T ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (one_add_mul_le_pow ((by norm_num : (-2:ℚ) ≤ 0).trans (by positivity)) n)
  rw [mul_one_div]
  exact le_add_of_nonneg_of_le zero_le_one ((le_div_iff₀' (by positivity)).mpr e)

def errStart (B : ℕ) := B^3 * (B * (B*B))^2
def prec (B R : ℕ) := 2 * (B^3*R)

theorem rate_error {q : ℚ} (hb : 0 < B) (hn : errStart B ≤ n)
    (h : |q| * rate B ^ n ≤ ((B * (B*B) : ℕ):ℚ)) (R : ℕ) :
    |q| ^ prec B R * (R:ℚ)^n ≤ 1 := by
  have b := @rate_pos B
  have v := rate_large (T := (B*(B*B))^2) hb hn
  rw [Nat.cast_pow] at v
  have u := (pow_le_pow_left₀ (by positivity) h 2).trans v
  have w : |q|^2 * rate B^n ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos b n)
    rw [one_mul, mul_assoc, ← sq, ← mul_pow]
    exact u
  rw [prec,pow_mul]
  calc
    _ ≤ (|q|^2)^(B^3*R) * (rate B^(B^3*R))^n := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (rate_large hb le_rfl) _) (by positivity)
    _ = (|q|^2 * rate B^n)^(B^3*R) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (B^3*R), pow_mul (rate B) n]
    _ ≤ _ := pow_le_one₀ (by positivity) w
end SparseRat

import Conjectures.CenterManuscripts.GoelMatrixDecision.K03Match

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

variable {n m B p q k : ℕ}

theorem approximate_slope (hn : 0 < n) (hm : m ≤ n) (hB : 0 < B) :
    ∃ p q : ℕ, 0 < p ∧ p ≤ B ∧ q ≤ p ∧
      |(p : ℤ) * m - n * q| * B ≤ n := by
  obtain ⟨p, hp, pb, e⟩ := Real.exists_nat_abs_mul_sub_round_le ((m : ℝ) / n) hB
  set u := round ((p : ℝ) * ((m : ℝ) / n)) with hu
  have case1 : (0 : ℝ) ≤ (p : ℝ) * ((m : ℝ) / n) := by positivity
  have case2 : (p : ℝ) * ((m : ℝ) / n) ≤ p :=
    mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast hm))
  have err : |(p : ℝ) * (m / (n : ℝ)) - u| < 1 := e.trans_lt (by
    rw [div_lt_one (by positivity)]
    simp [hB])
  obtain ⟨lo, up⟩ := abs_lt.1 err
  have un : 0 ≤ u := by
    have : (-1 : ℝ) < u := by linarith
    have : (-1 : ℤ) < u := by exact_mod_cast this
    omega
  have up' : u ≤ p := by
    have : (u : ℝ) < (p : ℝ) + 1 := by linarith
    have : u < (p : ℤ) + 1 := by exact_mod_cast this
    omega
  refine ⟨p, u.toNat, hp, pb, by omega, ?_⟩
  rw [Int.toNat_of_nonneg un]
  have h : |(p : ℝ) * (m / (n : ℝ)) - u| * B ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans
      ((le_div_iff₀ (by positivity)).1 e)
  have id : (p : ℝ) * m - n * u = (n : ℝ) * (p * (m / (n : ℝ)) - u) := by
    field_simp
  have goal : |(p : ℝ) * m - n * u| * B ≤ n := by
    rw [id, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n), mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h
  exact_mod_cast goal

theorem remainder_bound (hp : 0 < p) (hq : q ≤ B) (hk : k = n / p)
    (err : |(p : ℤ) * m - n * q| * B ≤ n) :
    B * ((m : ℤ) - k * (q : ℤ)).natAbs ≤ k + 1 + B * B := by
  have rem : (k : ℤ) * p ≤ n := by exact_mod_cast hk.symm ▸ Nat.div_mul_le_self n p
  have rem' : (n : ℤ) < ((k : ℤ) + 1) * p := by
    have h := Nat.div_add_mod n p
    rw [← hk, Nat.mul_comm] at h
    have : n < (k + 1) * p := by rw [Nat.add_mul, one_mul]; have := Nat.mod_lt n hp; omega
    exact_mod_cast this
  have r : |(n : ℤ) - k * p| ≤ p := by rw [abs_le]; rw [add_mul, one_mul] at rem'; omega
  have hq' : (q : ℤ) ≤ B := by exact_mod_cast hq
  have h₁ : |((n : ℤ) - k * p) * q| ≤ (p : ℤ) * B := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
    exact mul_le_mul r hq' (by positivity) (by positivity)
  have h₂ : (p : ℤ) * |(m : ℤ) - k * q| ≤ |(p : ℤ) * m - n * q| + p * B := by
    have h := (abs_add_le ((p : ℤ) * m - n * q) (((n : ℤ) - k * p) * q)).trans
      (add_le_add_right h₁ _)
    rwa [show (p : ℤ) * m - n * q + (n - k * p) * q = p * (m - k * q) by ring, abs_mul,
      abs_of_nonneg (Int.natCast_nonneg p)] at h
  have final : (B : ℤ) * |(m : ℤ) - k * q| ≤ k + 1 + B * B := by
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < p by exact_mod_cast hp)
    linarith [mul_le_mul_of_nonneg_right h₂ (Int.natCast_nonneg B)]
  have cast : (B : ℤ) * ((m : ℤ) - k * q).natAbs ≤ k + 1 + B * B := by
    rw [Int.natCast_natAbs]
    exact final
  exact_mod_cast cast
end OrbitMeet

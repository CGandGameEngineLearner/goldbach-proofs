import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The dyadic monotonicity of BKLNW Proposition 3

With `u_n = sum_{k=4}^{n} 2^(n/k - n/3)` and `f(2^n) = 1 + u_n`, the paper proves
`u_{n+1} < u_n` for `n >= 9` by the difference formula (2.5)

`u_{n+1} - u_n = 2^(-(n+1)/3) * (2 - S_n)`,
`S_n = sum_{k=4}^{n} 2^((n+1)/k) * (2^(1/3 - 1/k) - 1)`,

and then `S_n > 2` for every `n >= 9`. The paper checks `9 <= n <= 19` by hand and
handles `n >= 20` analytically with the single `k = 4` term.

Here `S_n > 2` is proved for **all** `n >= 9` at once, by keeping the six terms
`k = 4, ..., 9` (they are present once `n >= 9`) and bounding each of them by an
explicit rational certificate:

| k | `2^(10/k)` | bound  | `2^(1/3-1/k)` | bound  |
|---|-----------|--------|---------------|--------|
| 4 | 5.65685   | 5.65   | 1.05946       | 1.059  |
| 5 | 4         | 4      | 1.09682       | 1.096  |
| 6 | 3.17480   | 3.17   | 1.12246       | 1.122  |
| 7 | 2.69180   | 2.69   | 1.14080       | 1.140  |
| 8 | 2.37841   | 2.37   | 1.15523       | 1.155  |
| 9 | 2.16012   | 2.15   | 1.16653       | 1.166  |

The products sum to `2.205 > 2`, so neither interval arithmetic nor a per-`n`
computation is needed, and no decision procedure outside the static guard
allowlist is used.
-/

namespace Conjectures.Goldbach.PsiThirdOrderDyadic_aux

open Finset

/-- `c <= 2^p` from `c^q <= 2^m` and `p * q = m`. -/
theorem le_two_rpow {c : ℝ} (_hc : 0 < c) {p : ℝ} {q m : ℕ} (hq : 0 < q)
    (hp : p * (q : ℝ) = (m : ℝ)) (h : c ^ q ≤ (2 : ℝ) ^ m) : c ≤ (2 : ℝ) ^ p := by
  have h2 : ((2 : ℝ) ^ p) ^ q = (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ p) q, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hp,
      Real.rpow_natCast]
  rw [← h2] at h
  exact le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p) h

/-- `u_n = sum_{k=4}^n 2^(n/k - n/3)`. -/
noncomputable def u (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 4 n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3)

/-- `S_n = sum_{k=4}^n 2^((n+1)/k) * (2^(1/3 - 1/k) - 1)`. -/
noncomputable def S (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 4 n,
    (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1)

/-- The six explicit certificates behind `S_n > 2`. -/
theorem term_four : (5.65 : ℝ) * 0.058 ≤
    (2 : ℝ) ^ ((10 : ℝ) / 4) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 4) - 1) := by
  have hc : (5.65 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) / 4) :=
    le_two_rpow (c := 5.65) (p := (10 : ℝ) / 4) (q := 4) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : (1.058 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 4) :=
    le_two_rpow (c := 1.058) (p := (1 : ℝ) / 3 - 1 / 4) (q := 12) (m := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd' : (0.058 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 4) - 1 := by linarith
  nlinarith [hc, hd', Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) / 4)]

theorem term_five : (4 : ℝ) * 0.095 ≤
    (2 : ℝ) ^ ((10 : ℝ) / 5) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 5) - 1) := by
  have hc : (4 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) / 5) :=
    le_two_rpow (c := 4) (p := (10 : ℝ) / 5) (q := 5) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : (1.095 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 5) :=
    le_two_rpow (c := 1.095) (p := (1 : ℝ) / 3 - 1 / 5) (q := 15) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd' : (0.095 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 5) - 1 := by linarith
  nlinarith [hc, hd', Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) / 5)]

theorem term_six : (3.17 : ℝ) * 0.121 ≤
    (2 : ℝ) ^ ((10 : ℝ) / 6) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 6) - 1) := by
  have hc : (3.17 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) / 6) :=
    le_two_rpow (c := 3.17) (p := (10 : ℝ) / 6) (q := 6) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : (1.121 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 6) :=
    le_two_rpow (c := 1.121) (p := (1 : ℝ) / 3 - 1 / 6) (q := 6) (m := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd' : (0.121 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 6) - 1 := by linarith
  nlinarith [hc, hd', Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) / 6)]

theorem term_seven : (2.69 : ℝ) * 0.139 ≤
    (2 : ℝ) ^ ((10 : ℝ) / 7) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 7) - 1) := by
  have hc : (2.69 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) / 7) :=
    le_two_rpow (c := 2.69) (p := (10 : ℝ) / 7) (q := 7) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : (1.139 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 7) :=
    le_two_rpow (c := 1.139) (p := (1 : ℝ) / 3 - 1 / 7) (q := 21) (m := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd' : (0.139 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 7) - 1 := by linarith
  nlinarith [hc, hd', Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) / 7)]

theorem term_eight : (2.37 : ℝ) * 0.154 ≤
    (2 : ℝ) ^ ((10 : ℝ) / 8) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 8) - 1) := by
  have hc : (2.37 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) / 8) :=
    le_two_rpow (c := 2.37) (p := (10 : ℝ) / 8) (q := 8) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : (1.154 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 8) :=
    le_two_rpow (c := 1.154) (p := (1 : ℝ) / 3 - 1 / 8) (q := 24) (m := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd' : (0.154 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 8) - 1 := by linarith
  nlinarith [hc, hd', Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) / 8)]

theorem term_nine : (2.15 : ℝ) * 0.165 ≤
    (2 : ℝ) ^ ((10 : ℝ) / 9) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 9) - 1) := by
  have hc : (2.15 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) / 9) :=
    le_two_rpow (c := 2.15) (p := (10 : ℝ) / 9) (q := 9) (m := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : (1.165 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 9) :=
    le_two_rpow (c := 1.165) (p := (1 : ℝ) / 3 - 1 / 9) (q := 9) (m := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd' : (0.165 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 9) - 1 := by linarith
  nlinarith [hc, hd', Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((10 : ℝ) / 9)]

end Conjectures.Goldbach.PsiThirdOrderDyadic_aux

namespace Conjectures.Goldbach.PsiThirdOrderDyadic_aux

/-- `S_n > 2` for every `n >= 9`: the six terms `k = 4, ..., 9` alone already
exceed `2`, so neither the paper's `n >= 20` split nor a per-`n` computation is
needed. -/
theorem S_gt_two {n : ℕ} (hn : 9 ≤ n) : 2 < S n := by
  have hk10 : ∀ k ∈ Finset.Icc (4 : ℕ) n,
      (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) ≤
        (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ)) *
          ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hexp : (10 : ℝ) / (k : ℝ) ≤ ((n : ℝ) + 1) / (k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hkpos.le
      have : (10 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 10 ≤ n + 1)
      linarith
    have h2 : (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) ≤ (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3
    have hnonneg : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1 := by
      have hone : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) := by
        have h0 : (0 : ℝ) ≤ (1 : ℝ) / 3 - 1 / (k : ℝ) := by linarith
        calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h0
      linarith
    exact mul_le_mul_of_nonneg_right h2 hnonneg
  have hsub : Finset.Icc (4 : ℕ) 9 ⊆ Finset.Icc (4 : ℕ) n := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hmono : ∑ k ∈ Finset.Icc (4 : ℕ) 9,
        (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) ≤
      ∑ k ∈ Finset.Icc (4 : ℕ) n,
        (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) := by
    have hout : ∀ k ∈ Finset.Icc (4 : ℕ) n, k ∉ Finset.Icc (4 : ℕ) 9 →
        0 ≤ (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) *
          ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) := by
      intro k hk _
      have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
      have hone : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) := by
        have h0 : (0 : ℝ) ≤ (1 : ℝ) / 3 - 1 / (k : ℝ) := by
          have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 :=
            one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3
          linarith
        calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by rw [Real.rpow_zero]
          _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h0
      have h2 : 0 ≤ (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) := Real.rpow_nonneg (by norm_num) _
      have hgt : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1 := by linarith
      exact mul_nonneg h2 hgt
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hout
  have hcert : 2 < ∑ k ∈ Finset.Icc (4 : ℕ) 9,
      (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) := by
    have hsplit : ∑ k ∈ Finset.Icc (4 : ℕ) 9,
        (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1)
        = (2 : ℝ) ^ ((10 : ℝ) / 4) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 4) - 1)
          + (2 : ℝ) ^ ((10 : ℝ) / 5) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 5) - 1)
          + (2 : ℝ) ^ ((10 : ℝ) / 6) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 6) - 1)
          + (2 : ℝ) ^ ((10 : ℝ) / 7) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 7) - 1)
          + (2 : ℝ) ^ ((10 : ℝ) / 8) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 8) - 1)
          + (2 : ℝ) ^ ((10 : ℝ) / 9) * ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / 9) - 1) := by
      rw [show (Finset.Icc (4 : ℕ) 9 : Finset ℕ) = {4, 5, 6, 7, 8, 9} from by decide]
      simp [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]
      ring
    rw [hsplit]
    nlinarith [term_four, term_five, term_six, term_seven, term_eight, term_nine]
  calc 2 < ∑ k ∈ Finset.Icc (4 : ℕ) 9, (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) *
        ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) := hcert
    _ ≤ ∑ k ∈ Finset.Icc (4 : ℕ) n, (2 : ℝ) ^ ((10 : ℝ) / (k : ℝ)) *
        ((2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) - 1) := hmono
    _ ≤ S n := Finset.sum_le_sum hk10

end Conjectures.Goldbach.PsiThirdOrderDyadic_aux

namespace Conjectures.Goldbach.PsiThirdOrderDyadic_aux

/-- BKLNW (2.5), the difference formula. -/
theorem u_succ_sub (n : ℕ) (hn : 4 ≤ n) :
    u (n + 1) - u n = (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) * (2 - S n) := by
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hsplit : u (n + 1) = (∑ k ∈ Finset.Icc (4 : ℕ) n,
        (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3))
      + (2 : ℝ) ^ (1 - ((n : ℝ) + 1) / 3) := by
    rw [u, hcast]
    rw [Finset.sum_Icc_succ_top (f := fun k : ℕ =>
      (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3)) (by omega)]
    congr 1
    rw [hcast]
    congr 1
    field_simp
  have hterm : ∀ k ∈ Finset.Icc (4 : ℕ) n,
      (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3) -
        (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3)
      = (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) *
        ((2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ)) *
          (1 - (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)))) := by
    intro k hk
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    -- 2^(A) = 2^(-(n+1)/3) * 2^((n+1)/k)
    have hA : (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3)
        = (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) * (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    -- 2^(B) = 2^(A) * 2^(1/3 - 1/k)
    have hB : (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3)
        = (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3) *
            (2 : ℝ) ^ ((1 : ℝ) / 3 - 1 / (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      field_simp
      ring
    rw [hB, hA]
    ring_nf
  have hC : (2 : ℝ) ^ (1 - ((n : ℝ) + 1) / 3)
      = (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) * 2 := by
    rw [show (1 : ℝ) - ((n : ℝ) + 1) / 3 = 1 + (-(((n : ℝ) + 1) / 3)) by ring]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  rw [hsplit, hC, u]
  have hsum : (∑ k ∈ Finset.Icc (4 : ℕ) n,
        (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3))
      - (∑ k ∈ Finset.Icc (4 : ℕ) n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3))
      = -((2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) * S n) := by
    rw [S, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hterm k hk]
    ring
  have hrearr : (∑ k ∈ Finset.Icc (4 : ℕ) n,
        (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3))
      + (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) * 2
      - (∑ k ∈ Finset.Icc (4 : ℕ) n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3))
      = ((∑ k ∈ Finset.Icc (4 : ℕ) n,
          (2 : ℝ) ^ (((n : ℝ) + 1) / (k : ℝ) - ((n : ℝ) + 1) / 3))
        - (∑ k ∈ Finset.Icc (4 : ℕ) n, (2 : ℝ) ^ ((n : ℝ) / (k : ℝ) - (n : ℝ) / 3)))
        + (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) * 2 := by ring
  rw [hrearr, hsum]
  ring

/-- `u_{n+1} < u_n` for every `n >= 9`, hence `f(2^n) > f(2^(n+1))`. -/
theorem u_strictAnti {n : ℕ} (hn : 9 ≤ n) : u (n + 1) < u n := by
  have hn4 : 4 ≤ n := by omega
  have hdiff : u (n + 1) - u n < 0 := by
    rw [u_succ_sub n hn4]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 2 - S n < 0 := by
      have := S_gt_two hn
      linarith
    nlinarith [hpos, h2]
  linarith

end Conjectures.Goldbach.PsiThirdOrderDyadic_aux

/-- Entry point: the difference formula (2.5), `S_n > 2` for `n >= 9`, and
`u_{n+1} < u_n` for `n >= 9`. -/
theorem Conjectures.Goldbach.PsiThirdOrderDyadic :
    (∀ n : ℕ, 4 ≤ n →
        Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u (n + 1) -
            Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u n =
          (2 : ℝ) ^ (-(((n : ℝ) + 1) / 3)) *
            (2 - Conjectures.Goldbach.PsiThirdOrderDyadic_aux.S n)) ∧
      (∀ n : ℕ, 9 ≤ n → 2 < Conjectures.Goldbach.PsiThirdOrderDyadic_aux.S n) ∧
      (∀ n : ℕ, 9 ≤ n →
        Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u (n + 1) <
          Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u n) :=
  ⟨fun n hn => Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u_succ_sub n hn,
    fun n hn => Conjectures.Goldbach.PsiThirdOrderDyadic_aux.S_gt_two hn,
    fun n hn => Conjectures.Goldbach.PsiThirdOrderDyadic_aux.u_strictAnti hn⟩

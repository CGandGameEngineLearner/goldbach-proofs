import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Rank
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Select
-- SPDX-License-Identifier: Apache-2.0

/-!
# Amplifying a simultaneous product
The outer algorithm is chosen a little above the square exponent.
It needs at most y^193 rows for side y^80. Each row carries a
square product of side y^198, and the combined rank is at most y^615.
The side y^278 would require rank at least y^625.5.
-/

namespace DoubleProduct
open OAI.LinearAlgebra.MatrixExponent

theorem small_outer (h : omega ℂ < 12/5) (ht : Admissible ℂ 3) :
    ∃ b : ℕ, ∀ y : ℕ, b ≤ y → 2 ≤ y →
    ∃ r, r ≤ y^193 ∧ RankLE (Rat ℂ (y^80)) (y^80) r := by
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt ⟨3,ht⟩ h
  change Admissible ℂ a at ha
  obtain ⟨C,hC,hc⟩ := ha (12/5-a) (sub_pos.mpr ha')
  rw [add_sub_cancel] at hc
  obtain ⟨b,hb⟩ := exists_nat_gt (2*C)
  refine ⟨b, ?_⟩
  intro y hby hy
  obtain ⟨m,hm,hm'⟩ := hc (y^80) (by positivity)
  refine ⟨2*m, ?_, bilinearize hm⟩
  have hpow : ((↑(y^80 : ℕ) : ℝ) ^ ((12:ℝ)/5)) = (y:ℝ)^192 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [hpow] at hm'
  have hC' : 2 * C ≤ (y:ℝ) := hb.le.trans (by exact_mod_cast hby)
  have bound : (2:ℝ)*m ≤ (y:ℝ)^193 := by
    calc
      _ ≤ 2 * (C * (y:ℝ)^192) := mul_le_mul_of_nonneg_left hm' (by norm_num)
      _ = 2 * C * (y:ℝ)^192 := (mul_assoc _ _ _).symm
      _ ≤ (y:ℝ) * (y:ℝ)^192 := mul_le_mul_of_nonneg_right hC' (by positivity)
      _ = (y:ℝ)^193 := by rw [pow_succ (y:ℝ) 192, mul_comm (y:ℝ)]
  exact_mod_cast bound

theorem cheap_rank {k y : ℕ} (hy : 2 ≤ y) (hk : k ≤ y^205) :
    (↑(k * (k*k) : ℕ) : ℝ) < (↑(y^80 * y^198 : ℕ) : ℝ)^((9:ℝ)/4) := by
  have ht : (1:ℝ) < (y:ℝ) := by exact_mod_cast (show 1 < y by omega)
  have hk' : (k:ℝ) ≤ (y:ℝ)^205 := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.cast_mul, ← pow_add, Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity)]
  calc
    _ ≤ (y:ℝ)^205 * ((y:ℝ)^205 * (y:ℝ)^205) :=
      mul_le_mul hk' (mul_le_mul hk' hk' (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = (y:ℝ)^((615:ℕ):ℝ) := by rw [Real.rpow_natCast, ← pow_add, ← pow_add]
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt ht (by norm_num)

end DoubleProduct

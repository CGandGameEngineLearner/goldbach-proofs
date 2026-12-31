import Conjectures.TriangleLogSaving.Eg05.Endpoint

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

variable {S M T n b : ℕ}
def cut (n : ℕ) := ⌊(n:ℝ)/height n^12⌋₊

namespace Target
variable (h : Target T n) (r : Regime S M T)
include r

lemma three : 3 ≤ Real.log S := by
  have he : (2:ℝ)^6 ≤ S := by exact_mod_cast (le_trans (by decide : 2^6 ≤ 100) r.large)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^6) he
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

include h
lemma log_lo : Real.log S ≤ height n := by
  have hs : 0 < (S:ℝ) := by exact_mod_cast r.pos
  exact (Real.log_le_log hs (Nat.cast_le.mpr (h.big r))).trans
    (le_add_of_nonneg_left (by norm_num))

lemma log_hi : height n ≤ 40001*Real.log S := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast r.pos.trans_le (h.big r)
  have hl := Real.log_le_log hn (Nat.cast_le.mpr (h.max r))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  rw [height]
  linarith [three r]

lemma exp_log : Real.exp (height n^(3/50:ℝ)) ≤ S := by
  have hs : 0 < (S:ℝ) := by exact_mod_cast r.pos
  have hl := three r
  have hm : height n ≤ Real.log S^16 := by
    have hh : 40001 ≤ Real.log S^15 := (le_trans (by norm_num : (40001:ℝ) ≤ 3^15)
      (pow_le_pow_left₀ (by norm_num) hl _))
    rw [pow_succ]
    exact (h.log_hi r).trans (mul_le_mul_of_nonneg_right hh (by linarith))
  apply (Real.le_log_iff_exp_le hs).mp
  apply (Real.rpow_le_rpow (pos_height n).le hm (by norm_num : (0:ℝ) ≤ 3/50)).trans
  rw [←Real.rpow_natCast_mul (by linarith : 0 ≤ Real.log S)]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log S)
    (by norm_num : (↑(16:ℕ):ℝ)*(3/50) ≤ 1)).trans_eq (Real.rpow_one _)

lemma cut_small (h₀ : n ≤ 20*b) : cut n < b := by
  have hb : (0:ℝ) < b := by exact_mod_cast (by have := h.at_least r; omega : 0 < b)
  have hi : 20 < height n^12 :=
    lt_of_lt_of_le (by norm_num : (20:ℝ) < 3^12)
      (pow_le_pow_left₀ (by norm_num) ((three r).trans (h.log_lo r)) 12)
  have he : (n:ℝ)/height n^12 < b :=
    (div_lt_iff₀ (pow_pos (pos_height n) _)).mpr
      ((by exact_mod_cast h₀ : (n:ℝ) ≤ 20*b).trans_lt
        ((mul_lt_mul_of_pos_right hi hb).trans_eq (mul_comm ..)))
  have hf : (cut n:ℝ) ≤ (n:ℝ)/height n^12 :=
    Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (pos_height n).le _))
  exact_mod_cast hf.trans_lt he

end Target
end EG05
end

import Mathlib

/- Let H be the integer logarithm of A/(1+B) to base 12. The exponential
   loss 3^H still leaves room for H(H+1), since H+1 ≤ 2^H. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace DWA

private theorem growth (H : ℕ) :
    (H:ℝ) * ((H:ℝ) + 1) * 3^H ≤ (12 : ℝ)^H := by
  have ht : H < 2^H := Nat.lt_pow_self (by decide)
  have hs : (H:ℝ) + 1 ≤ 2^H := by exact_mod_cast ht
  calc
    _ ≤ ((2:ℝ)^H) * ((2:ℝ)^H) * (3:ℝ)^H := by gcongr; linarith
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

private theorem choose_cut {x : ℝ} (hx : 12 ≤ x) :
    ∃ H : ℕ, 1 ≤ H ∧ (12:ℝ)^H ≤ x ∧
      Real.log (2 + x) ≤ 2 * ((H:ℝ)+1) * Real.log 12 := by
  let n := ⌊x⌋₊
  let H := Nat.log 12 n
  have hn : 12 ≤ n := Nat.le_floor (by norm_num; exact hx)
  have hx0 : 0 ≤ x := by linarith
  have ht : 1 < (12:ℕ) := by decide
  refine ⟨H,Nat.log_pos ht hn,?_,?_⟩
  · apply le_trans _ (Nat.floor_le hx0)
    exact_mod_cast Nat.pow_log_le_self 12 (show n ≠ 0 by omega)
  · have hx1 : x < (12:ℝ)^(H+1) := by
      have hlt : n < 12^(H+1) := Nat.lt_pow_succ_log_self ht n
      exact_mod_cast (Nat.floor_lt hx0).mp hlt
    have hu : 2+x ≤ (12:ℝ)^(H+1+1) := by
      rw [pow_succ (12:ℝ) (H+1)]
      linarith
    refine (Real.log_le_log (by linarith : 0 < 2+x) hu).trans ?_
    rw [Real.log_pow]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    push_cast
    linarith

theorem absorb {A B E C K : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E) (hea : E ≤ A)
    (hc : 0 < C) (hk : 0 ≤ K)
    (hh : ∀ H : ℕ, 1 ≤ H → E ≤ C * (A / ((H:ℝ)+1) + (H:ℝ) * (K * (1+B) * 3^H))) :
    E * Real.log (2 + A / (1+B)) ≤ (13 + 2 * Real.log 12 * C * (1+K)) * A := by
  have hl : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have hp : 0 < 1 + B := by positivity
  by_cases hx : 12 ≤ A / (1+B)
  · obtain ⟨H,hH,hx',hlog⟩ := choose_cut hx
    have hb' := (le_div_iff₀ hp).mp ((growth H).trans hx')
    have hlin : E * ((H:ℝ)+1) ≤ C * (1+K) * A := by
      refine (mul_le_mul_of_nonneg_right (hh H hH) (by positivity : 0 ≤ (H:ℝ)+1)).trans ?_
      rw [mul_assoc C, add_mul,div_mul_cancel₀ _ (by positivity : (H:ℝ)+1 ≠ 0)]
      linarith only [mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ C*K)]
    calc
      _ ≤ E * (2 * ((H:ℝ)+1) * Real.log 12) := mul_le_mul_of_nonneg_left hlog he
      _ = 2 * Real.log 12 * (E * ((H:ℝ)+1)) := by ring
      _ ≤ 2 * Real.log 12 * (C * (1+K) * A) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      _ ≤ _ := by linarith only [ha]
  · have hlog : Real.log (2 + A / (1+B)) ≤ 13 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 + A / (1+B))]
    calc
      _ ≤ E * 13 := mul_le_mul_of_nonneg_left hlog he
      _ ≤ 13 * A := by linarith
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

end DWA
end

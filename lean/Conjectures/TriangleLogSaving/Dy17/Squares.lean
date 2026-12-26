import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Mass

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

def sqError (X m : ℕ) :=
  ∑ j ∈ (box X).filter (fun j => j^2 ∣ m), lg j

lemma sqError_nn (X m : ℕ) : 0 ≤ sqError X m := sum_nonneg fun _ _ => lg_nonneg _

lemma sqError_ge {X m j : ℕ} (hm : m ∈ box X) (hd : j^2 ∣ m) : lg j ≤ sqError X m := by
  have hj : 0 < j := Nat.pos_of_dvd_of_pos ((dvd_pow_self j (by decide : 2 ≠ 0)).trans hd) (box_pos hm)
  have hx := (Nat.le_of_dvd (box_pos hm) ((dvd_pow_self j (by decide : 2 ≠ 0)).trans hd)).trans (box_le hm)
  exact single_le_sum (f := lg) (fun k _ => lg_nonneg k) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hx⟩,hd⟩)

def sqMass : ℝ := ∑' n : ℕ, lg n * invN (n^2)

lemma sqMass_nn : 0 ≤ sqMass := tsum_nonneg fun n =>
  mul_nonneg (lg_nonneg n) (by unfold invN; positivity)

lemma sq_summable : Summable (fun n : ℕ => lg n * invN (n^2)) := by
  have hh : Summable (fun n : ℕ => (n:ℝ) ^ (1/(2:ℝ) - 2) / (1/2)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (1:ℝ)/2 - 2 < -1)).div_const _
  refine hh.of_nonneg_of_le (fun n => mul_nonneg (lg_nonneg n) (by unfold invN; positivity)) fun n => ?_
  by_cases hn : n = 0
  · subst n
    simp only [lg, Nat.cast_zero, Real.log_zero, zero_mul]
    positivity
  have hd := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) n) (by norm_num : (0:ℝ) < 1/2)
  unfold invN lg
  rw [Nat.cast_pow, Real.rpow_sub (by positivity : (0:ℝ) < (n:ℝ)), Real.rpow_two]
  exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹)).trans_eq (by ring)

lemma total_sqError {X : ℕ} {I : Finset ℕ} (hi : I ⊆ box X) :
    ∑ m ∈ I, sqError X m ≤ (X:ℝ) * sqMass := by
  unfold sqError
  simp_rw [sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sq_summable.sum_le_tsum (box X) (fun i _ => mul_nonneg (lg_nonneg i) (by unfold invN; positivity)))
    (Nat.cast_nonneg X))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (multiple_card hi (pow_pos (box_pos hj) 2)) (lg_nonneg j)).trans_eq
    (by ring)

lemma pow_sqError {X m d : ℕ} (hm : m ∈ box X) (hd : d ∣ m) (hp : ¬d.Prime)
    (hv : lm d ≠ 0) : lg d ≤ 3 * sqError X m := by
  have hpw : IsPrimePow d := of_not_not ((not_congr vonMangoldt_eq_zero_iff).mp hv)
  obtain ⟨p,k,hp',hk,hpk⟩ := (isPrimePow_nat_iff _).mp hpw
  subst d
  have hk1 : k ≠ 1 := by rintro rfl; simp [hp'] at hp
  have hkj : (p^(k/2))^2 ∣ m := (show (p^(k/2))^2 ∣ p^k by
    rw [← pow_mul]; exact pow_dvd_pow _ (by omega)).trans hd
  have hs := sqError_ge hm hkj
  rw [lg_pow] at hs ⊢
  have he : (k:ℝ) ≤ 3 * ((k/2:ℕ):ℝ) := by exact_mod_cast (show k ≤ 3*(k/2) by omega)
  linarith [mul_le_mul_of_nonneg_right he (lg_nonneg p)]

end DYSeparation


import Conjectures.TriangleLogSaving.Dc04.Minor
import Conjectures.TriangleLogSaving.Dc04.Major
import Conjectures.TriangleLogSaving.Dc04.Ltwo
import Conjectures.TriangleLogSaving.Dc04.Near

open Finset Real
open scoped Classical
noncomputable section
namespace DR
private theorem trivialBlock {T B : ℕ} (h : Scale T B) (P l u : ℕ) (hu : u ≤ B) (a : ℝ) :
    (∑ p ∈ range P, ‖block l u (a*p)‖^2) ≤ P * ((T:ℝ)*B)^2 := by
  apply le_trans (b := ∑ _p ∈ range P, ((T:ℝ)*B)^2)
  · refine sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    unfold block
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _x ∈ Ico l u, (T:ℝ))
    · refine sum_le_sum fun x hx => ?_
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact wt_bound h ((mem_Ico.mp hx).2.le.trans hu)
    · rw [sum_const, nsmul_eq_mul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (by rw [Nat.card_Ico]; omega : (Ico l u).card ≤ B)
  · simp

private theorem highB {T M P B : ℕ} {f g : ℝ} (ht : 1 ≤ (T:ℝ)) (hf : 0 ≤ f)
    (h1 : f * (T:ℝ)^2000 ≤ M) (h2 : g ≤ P * ((T:ℝ)*B)^2) :
    f^2 * g * (T:ℝ)^84 ≤ (M:ℝ)^2 * (P* (B:ℝ)^2) / (T:ℝ)^1300 := by
  have ht' : (0:ℝ) < T := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ f^2 * (P * ((T:ℝ)*B)^2) * (T:ℝ)^84 * (T:ℝ)^1300 := by gcongr
    _ = f^2 * (T:ℝ)^1386 * (P*(B:ℝ)^2) := by ring
    _ ≤ f^2 * (T:ℝ)^4000 * (P*(B:ℝ)^2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : (1386:ℕ) ≤ 4000)) (sq_nonneg f)) (by positivity)
    _ = (f * (T:ℝ)^2000)^2 * (P*(B:ℝ)^2) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by gcongr

private theorem lastB {T M P B : ℕ} (h : Scale T M) {V : ℝ}
    (hv : (M:ℝ)*V*T^84 ≤ (M*(M*(T:ℝ)^8))*(P*(B:ℝ)^2) + (M:ℝ)^2*(P*(B:ℝ)^2)) :
    V * (T:ℝ)^72 ≤ (M:ℝ)*P*(B:ℝ)^2 := by
  have ht := h.pos
  have hm := h.xpos
  have hg : (T:ℝ)^8 + 1 ≤ (T:ℝ)^12 := by
    have h4 : (2:ℝ) ≤ (T:ℝ)^4 :=
      le_trans (by linarith [h.huge]) (le_self_pow₀ h.one (by decide))
    rw [show (12:ℕ) = 8+4 by rfl, pow_add]
    linarith only [one_le_pow₀ h.one (n := 8), mul_le_mul_of_nonneg_left h4 (show 0 ≤ (T:ℝ)^8 by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < M*(T:ℝ)^12 by positivity)
  calc
    _ = (M:ℝ)*V*T^84 := by ring
    _ ≤ _ := hv
    _ = (M:ℝ)^2*(P*(B:ℝ)^2)*((T:ℝ)^8+1) := by ring
    _ ≤ (M:ℝ)^2*(P*(B:ℝ)^2)*(T:ℝ)^12 := by gcongr
    _ = _ := by ring

private theorem totalB {T M P B : ℕ} (h : Okay T M P B) (l u : ℕ) (hu : u ≤ B) :
    (M:ℝ) * (∑ n ∈ range M, ∑ p ∈ range P, (conv M (T^400) p l u n)^2) =
    ∑ j ∈ range M, ‖FT M (res (T^400)) ((j:ℝ)/M)‖^2 *
      (∑ p ∈ range P, ‖block l u ((j:ℝ)/M*p)‖^2) := by
  rw [sum_comm, mul_sum]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum]
  exact energy _ h.1.xpos ((Nat.mul_le_mul (mem_range.mp hp).le hu).trans h.2.2.2.2)


theorem block_sq {T M P B : ℕ} (h : Okay T M P B) (ap : AP T M)
    (l u : ℕ) (hu : u ≤ B) :
    (∑ n ∈ range M, ∑ p ∈ range P, (conv M (T^400) p l u n)^2) * (T:ℝ)^72 ≤
       (M:ℝ)*P*(B:ℝ)^2 := by
  have ht := h.1.pos
  apply lastB h.1
  rw [totalB h l u hu, sum_mul]
  apply le_trans (b := ∑ j ∈ range M, (‖FT M (res (T^400)) ((j:ℝ)/M)‖^2 * (P*(B:ℝ)^2) +
    if near M ((j:ℝ)/M) (T^400) then (M:ℝ)^2 * (P*(B:ℝ)^2) / (T:ℝ)^1300 else 0))
  · refine sum_le_sum fun j _ => ?_
    split
    next hj =>
      apply le_add_of_nonneg_of_le (by positivity)
      exact highB h.1.one (norm_nonneg _) (major h.1 ap hj)
        (trivialBlock h.2.2.1 P l u hu _)
    next hj =>
      rw [add_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (minor h hj l u hu) (sq_nonneg _)
  · rw [sum_add_distrib, ← sum_mul, parseval h.1.xpos, ← sum_filter, sum_const, nsmul_eq_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ltwo h.1) (by positivity)) (by positivity)
    · apply (mul_le_mul_of_nonneg_right (near_card h.1) (by positivity :
        0 ≤ (M:ℝ)^2 * (P*(B:ℝ)^2) / (T:ℝ)^1300)).trans
      rw [mul_div_cancel₀ _ (by positivity : (T:ℝ)^1300 ≠ 0)]

end DR

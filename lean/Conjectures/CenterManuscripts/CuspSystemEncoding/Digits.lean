import Mathlib
import Conjectures.CenterManuscripts.CuspSystemEncoding.Jets2

/-! Digit uniqueness in Q[T]/(J^2), Q[T]/(J^3) and degree bounds for L. -/

open Polynomial

namespace CSE
noncomputable section

theorem JT_natDeg (m : ℕ) : (JT m).natDegree = dd m := by
  unfold JT
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_X_pow]
  rw [natDegree_C]; exact dd_pos m

theorem JT_ne (m : ℕ) : JT m ≠ 0 := by
  intro h; have := JT_natDeg m; rw [h, natDegree_zero] at this; have := dd_pos m; omega

theorem JT_pow_natDeg (m k : ℕ) : (JT m ^ k).natDegree = k * dd m := by
  rw [natDegree_pow, JT_natDeg]

theorem small_dvd (m k : ℕ) (p : ℚ[X]) (hp : p.natDegree < k * dd m) (h : JT m ^ k ∣ p) :
    p = 0 := by
  by_contra hne
  have := natDegree_le_of_dvd h hne
  rw [JT_pow_natDeg] at this; omega

theorem mk2_eq_zero (m : ℕ) (p : ℚ[X]) : mk2 m p = 0 ↔ JT m ^ 2 ∣ p := by
  rw [mk2, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem mk3_eq_zero (m : ℕ) (p : ℚ[X]) : mk3 m p = 0 ↔ JT m ^ 3 ∣ p := by
  rw [mk3, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem natDeg_C_add_mul (m j : ℕ) (γ : ℚ) (v : ℚ[X]) (hv : v.natDegree < dd m) :
    (C γ + JT m ^ j * v).natDegree < (j + 1) * dd m := by
  have hd := dd_pos m
  refine (natDegree_add_le _ _).trans_lt ?_
  rw [natDegree_C, Nat.zero_max]
  refine (natDegree_mul_le).trans_lt ?_
  rw [JT_pow_natDeg]; nlinarith

theorem const_zero (m : ℕ) (γ : ℚ) (v : ℚ[X]) (j : ℕ) (hj : 0 < j)
    (h : C γ + JT m ^ j * v = 0) : γ = 0 ∧ v = 0 := by
  have hd := dd_pos m
  have h1 : C γ = 0 := by
    apply small_dvd m 1 _ (by rw [natDegree_C]; omega)
    exact ⟨-(JT m ^ (j - 1) * v), by
      rw [eq_neg_of_add_eq_zero_left h, pow_one]
      rw [show JT m ^ j = JT m * JT m ^ (j - 1) by rw [← pow_succ']; congr 1; omega]
      ring⟩
  have hγ : γ = 0 := C_eq_zero.mp h1
  refine ⟨hγ, ?_⟩
  rw [h1, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (JT_ne m))

/-- first-order digits: gamma + J v = 0 mod J^2 with deg v < d -/
theorem digits2 (m : ℕ) (γ : ℚ) (v : ℚ[X]) (hv : v.natDegree < dd m)
    (h : mk2 m (C γ + JT m * v) = 0) : γ = 0 ∧ v = 0 := by
  rw [mk2_eq_zero] at h
  have h0 := small_dvd m 2 _ (by simpa using natDeg_C_add_mul m 1 γ v hv) h
  exact const_zero m γ v 1 one_pos (by simpa using h0)

/-- second-order digits: gamma + J^2 w = J^2 v mod J^3 with deg v, w < d -/
theorem digits3 (m : ℕ) (γ : ℚ) (v w : ℚ[X]) (hv : v.natDegree < dd m) (hw : w.natDegree < dd m)
    (h : mk3 m (C γ + JT m ^ 2 * w) = mk3 m (JT m ^ 2 * v)) : γ = 0 ∧ w = v := by
  rw [← sub_eq_zero, ← map_sub, mk3_eq_zero] at h
  have hwv : (w - v).natDegree < dd m := (natDegree_sub_le _ _).trans_lt (max_lt hw hv)
  have e : C γ + JT m ^ 2 * w - JT m ^ 2 * v = C γ + JT m ^ 2 * (w - v) := by ring
  rw [e] at h
  have h0 := small_dvd m 3 _ (natDeg_C_add_mul m 2 γ (w - v) hwv) h
  obtain ⟨h1, h2⟩ := const_zero m γ (w - v) 2 two_pos h0
  exact ⟨h1, sub_eq_zero.mp h2⟩

theorem LL_natDeg (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : (LL m k n).natDegree ≤ 3 ^ m := by
  unfold LL
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_C]; exact Nat.zero_le _
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem LQ_natDeg (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : (LQ m k n).natDegree ≤ 3 ^ m :=
  natDegree_map_le.trans (LL_natDeg m k n)

theorem three_pow_lt (m : ℕ) : 2 * 3 ^ m < dd m := by
  unfold dd; rw [pow_add]; have := Nat.one_le_pow m 3 (by norm_num); omega

theorem LQ_natDeg_lt (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) (c : ℚ) :
    (C c * LQ m k n).natDegree < dd m := by
  have := three_pow_lt m
  refine (natDegree_C_mul_le _ _).trans_lt ?_
  have := LQ_natDeg m k n; omega

theorem LQ_sq_natDeg_lt (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) (c : ℚ) :
    (C c * LQ m k n ^ 2).natDegree < dd m := by
  have := three_pow_lt m
  refine (natDegree_C_mul_le _ _).trans_lt ?_
  refine (natDegree_pow_le).trans_lt ?_
  have := LQ_natDeg m k n; nlinarith

end
end CSE

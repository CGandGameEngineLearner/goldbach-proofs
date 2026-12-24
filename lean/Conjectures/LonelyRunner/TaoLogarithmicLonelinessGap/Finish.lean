import Conjectures.LonelyRunner.TaoLogarithmicLonelinessGap.Universal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity



namespace LonelyRunner



set_option maxRecDepth 4096 in
theorem finishTao (gap : ∀ V : Finset ℕ, 2 ≤ V.card → (∀ v ∈ V, 0 < v) →
    ∃ t : ℝ, ∀ v ∈ V, (1+1/((2:ℝ)^117-1))/(2*V.card) < distZ (v*t)) : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n,
          1 / (2 * (n : ℝ)) +
            c * Real.log (n : ℝ) / ((n : ℝ) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2) ≤
          ρ ((w j : ℝ) * t)) := by
  let ε : ℝ := 1 / (2 ^ 117 - 1)
  have hε : 0 < ε := by norm_num [ε]
  refine ⟨ε / 2, by positivity, ⌈Real.exp (Real.exp 1)⌉₊ + 16, by omega, ?_⟩
  intro n hn w hw hp
  let V := Finset.univ.image w
  have hc : V.card = n := by
    unfold V
    rw [Finset.card_image_of_injective _ hw.injective,
      Finset.card_univ, Fintype.card_fin]
  have hV : ∀ v ∈ V, 0 < v := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hp j
  obtain ⟨t, ht⟩ := gap V (by omega) hV
  obtain ⟨m, hm⟩ := exists_nat_gt (-t)
  refine ⟨t + m, neg_lt_iff_pos_add'.mp hm, ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.exp 1 ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le hn').mpr
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (Real.exp 1)⌉₊ ≤ n by omega))
  have hll : 1 ≤ Real.log (Real.log n) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlog)).mpr hlog
  have hlsq : 1 ≤ Real.log (Real.log n) ^ 2 := one_le_pow₀ hll
  have hll' : 0 < Real.log (Real.log n) := zero_lt_one.trans_le hll
  have hbound : Real.log n ≤ (n : ℝ) * (Real.log (Real.log n)) ^ 2 :=
    (Real.log_le_sub_one_of_pos hn').trans ((sub_le_self _ zero_le_one).trans
      (le_mul_of_one_le_right hn'.le hlsq))
  intro j
  have hjV : w j ∈ V := Finset.mem_image_of_mem w (Finset.mem_univ _)
  have hj := ht (w j) hjV
  rw [hc, distZ, abs_sub_round_eq_min] at hj
  dsimp only
  rw [mul_add, ← Nat.cast_mul, Int.fract_add_natCast]
  apply le_trans _ hj.le
  rw [add_div]
  apply add_le_add le_rfl
  change ε / 2 * Real.log n / ((n : ℝ) ^ 2 * (Real.log (Real.log n)) ^ 2) ≤ ε / (2 * n)
  field_simp
  exact hbound

end LonelyRunner

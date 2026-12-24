import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.J05SmallSum
import Conjectures.CenterManuscripts.GoelMatrixDecision.J07LowerBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/PowerSum/LargeIndex.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField Module Polynomial Size

namespace Recurrence

variable {τ : GrowthScale} {t n : ℕ}

theorem mul_log_le {B : ℕ} (hB : B ≤ 2 ^ τ t) (hn : 2 ^ τ (t + 5) ≤ n) :
    B * (Nat.log 2 n + 1) ≤ n := by

  by_contra! lt
  refine hn.not_gt ?_
  calc n ≤ (2 * B) ^ 2 := by simpa using Nat.le_of_le_mul_log_pow (d := 1) (by simpa using lt.le)
    _ ≤ (2 ^ (τ t + 1)) ^ 2 := by grw [hB, pow_succ' 2]
    _ = 2 ^ ((τ t + 1) * 2) := (pow_mul ..).symm
    _ < 2 ^ τ (t + 5) := Nat.pow_lt_pow_right one_lt_two (by (focus open Size in ((with_reducible apply GrowthScale.lt_size_succ_of_le_size); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))))

variable (n) in

def integersUpTo : Set ℂ := Int.cast '' {z : ℤ | z.natAbs ≤ n}

theorem absLogHeight₁_le_mul_log {g : ℕ} {x : ℂ} (hx : x ∈ smallPolyRoots g (integersUpTo n)) :
    absLogHeight₁ x ≤ 6 * g * (Nat.log 2 n + 1) := by

  have subset : integersUpTo n ⊆ smallPolyValues (Nat.log 2 n + 1) ∅ :=
    Set.image_subset_iff.2 fun z le =>
      intCast_mem_smallPolyValues (le.trans (Nat.lt_pow_succ_log_self one_lt_two n).le)
  have mem : x ∈ smallPolyRoots (g * (Nat.log 2 n + 1 + 2)) ∅ :=
    smallPolyRoots_smallPolyValues_subset (smallPolyRoots_mono le_rfl subset hx)
  calc absLogHeight₁ x
    _ ≤ 2 * (g * (Nat.log 2 n + 1 + 2) : ℕ) := absLogHeight₁_le_of_mem_smallPolyRoots_empty mem
    _ ≤ 2 * (g * (3 * (Nat.log 2 n + 1)) : ℕ) := by gcongr; omega
    _ = _ := by push_cast; ring

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {k : Fin s} {ε : ℝ}
  (h : IsSmallPowerSum τ t β Q (integersUpTo n))
  (hn : 2 ^ τ (t + 80) ≤ n) (hε : 1 + ∑ i, absLogHeight₁ (β i) ≤ τ (t + 60) * ε)
include h hn hε

open IntermediateField in

theorem IsSmallPowerSum.norm_pow_lt_exp_mul_norm_sum {a : Fin s → ℂ}
    (ha : ∀ i, a i ∈ smallPolyRoots (τ (t + 55)) (integersUpTo n)) (ne : a k ≠ 0) :
    ‖β k‖ ^ n < Real.exp (n * ε) * ‖∑ i, a i * β i ^ n‖ := by

  have card_le : s ≤ τ.dim t := h.card_le
  let x := Sum.elim a β
  have mem : ∀ i, x i ∈ smallPolyRoots (τ (t + 55)) (integersUpTo n) :=
    Sum.forall.2 ⟨ha, fun i => mem_smallPolyRoots_of_le (h.root_mem i) le_self_add⟩
  set η := τ (t + 60) * (Nat.log 2 n + 1) with hη
  have one_le : (1 : ℝ) ≤ η := mod_cast mul_pos (τ.one_le _) (Nat.succ_pos _)
  have x_le (i) : absLogHeight₁ (x i) ≤ η := by
    grw [absLogHeight₁_le_mul_log (mem i), hη]
    push_cast
    gcongr
    (focus open Size in ((with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); (refine GrowthScale.le_size_of_le_dim ?_ le_rfl; with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))

  have rational : integersUpTo n ⊆ (algebraMap ℚ ℂ).range :=
    Set.image_subset_iff.2 fun z _ => ⟨z, by simp⟩
  let K := adjoin ℚ (Set.range x)
  have x_mem (i) : x i ∈ K := subset_adjoin _ _ ⟨i, rfl⟩
  obtain ⟨_, finrank_le⟩ : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ τ (t + 56) :=
    finrank_adjoin_range_le rational (by (focus open Size in ((simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]); (with_reducible apply GrowthScale.add_le_dim); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) mem
  have degree_le : finrank ℚ K ≤ τ (t + 60) := by (focus open Size in (((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have discr_le := calc Real.log |(discr K : ℝ)|
    _ ≤ 4 * finrank ℚ K ^ 4 * (η + 1) := log_abs_discr_le_of_generators_height_le
      (adjoin_range_coord_eq_top ℚ x) (by positivity)
      (Set.forall_mem_range.2 fun i ↦ by grw [← absLogHeight₁_coe, x_le])
    _ ≤ 4 * finrank ℚ K ^ 4 * 2 * η := by grw [one_le, ← two_mul, ← mul_assoc]
    _ ≤ τ (t + 70) * η := by gcongr; (focus open Size in ((with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); (refine GrowthScale.le_size_of_le_dim ?_ le_rfl; with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); ((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (exact GrowthScale.le_dim_of_le_add_two (by omega)); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity); (with_reducible apply GrowthScale.ofNat_le); (refine GrowthScale.le_size_of_le_dim ?_ le_rfl; with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity)))

  clear_value K
  lift a to Fin s → K using (x_mem <| .inl ·)
  lift β to Fin s → K using (x_mem <| .inr ·)
  have a_ne : a k ≠ 0 := by simpa using ne
  have β_ne (i) : β i ≠ 0 := by simpa using h.root_ne_zero i
  have nondegenerate (i j) (finite : IsOfFinOrder (β i / β j)) : i = j :=
    h.eq_of_isOfFinOrder_div i j (by simpa using K.val.toMonoidHom.isOfFinOrder finite)
  have β_le : 1 + ∑ i, absLogHeight₁ (β i) ≤ τ (t + 60) * ε := by simpa using hε

  have a_le := calc τ (t + 67) * (1 + affineAbsLogHeight a)
    _ ≤ τ (t + 67) * (η + s * η) := by
      grw [one_le, affineAbsLogHeight_le_mul (Fintype.card_fin s).le
        fun i ↦ by simpa [x] using x_le (.inl i)]
    _ = τ (t + 67) * (1 + s) * η := by ring
    _ ≤ τ (t + 70) * η := by gcongr; (focus open Size in ((with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.cast_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity)))
  have large : 2 ^ τ (t + 74) * (τ (t + 70) * η) ≤ n := by
    have factor_le : 2 ^ τ (t + 74) * (τ (t + 70) * τ (t + 60)) ≤ 2 ^ τ (t + 75) := by (focus open Size in ((with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le_two_pow); (apply GrowthScale.le_two_pow_of_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (apply GrowthScale.le_two_pow_of_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
    simpa only [hη, mul_assoc] using mul_log_le factor_le hn
  let v := InfinitePlace.mk (algebraMap K ℂ)
  have lower : v (β k ^ n) < Real.exp (n * ε) * v (a ⬝ᵥ β ^ n) :=
    PowerSum.apply_pow_lt_exp_mul_apply_sum degree_le discr_le (mod_cast large) (by (focus open Size in ((simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) β_ne
      nondegenerate a_le β_le v a_ne
  simpa [v, InfinitePlace.apply, dotProduct] using lower

theorem IsSmallPowerSum.sum_norm_mul_lt_exp_mul_norm_sum (ne : (Q k).eval (n : ℂ) ≠ 0) :
    (∑ i, ‖(Q i).eval (n : ℂ)‖) * ‖β k‖ ^ n < Real.exp (n * ε) * ‖expPolySum β Q n‖ := by

  let a (i) := (Q i).eval (n : ℂ)
  obtain ⟨j, -, largest⟩ := Finset.univ.exists_max_image (‖a ·‖) ⟨k, by simp⟩
  let D := s * a j
  have le_D : ∑ i, ‖a i‖ ≤ ‖D‖ := by simpa [D] using Finset.sum_le_sum largest
  have D_ne : D ≠ 0 := by
    simpa [D, k.pos.ne'] using (norm_pos_iff.2 ne).trans_le (largest k (by simp))

  have s_mem : (s : ℂ) ∈ smallPolyRoots (τ (t + 35)) (integersUpTo n) := by (focus open Size in ((have := h.card_le); (with_reducible apply mem_smallPolyRoots_of_mem_smallPolyValues); (with_reducible apply natCast_mem_smallPolyValues); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have a_mem (i) : a i ∈ smallPolyRoots (τ (t + 35)) (integersUpTo n) :=
    h.eval_mem_roots i ⟨n, by simp, by simp⟩ le_rfl
  have div_mem (i) : a i / D ∈ smallPolyRoots (τ (t + 55)) (integersUpTo n) :=
    div_mem_smallPolyRoots
    (mem_smallPolyRoots_of_le (a_mem i) (by omega)) (mul_mem_smallPolyRoots s_mem (a_mem j))
  have lower : ‖β k‖ ^ n < Real.exp (n * ε) * ‖expPolySum β Q n / D‖ := by
    simpa only [div_mul_eq_mul_div, ← Finset.sum_div] using!
      h.norm_pow_lt_exp_mul_norm_sum hn hε div_mem (div_ne_zero ne D_ne)
  grw [le_D]
  rwa [norm_div, ← mul_div_assoc, lt_div_iff₀' (norm_pos_iff.2 D_ne)] at lower

end Recurrence

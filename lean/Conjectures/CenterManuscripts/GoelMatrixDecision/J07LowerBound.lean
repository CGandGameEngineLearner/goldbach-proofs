import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.J01Lehmer
import Conjectures.CenterManuscripts.GoelMatrixDecision.G04LowerBound

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/PowerSum/LowerBound.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField Module Real Finset Subspace

namespace PowerSum

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] {t n : ℕ} {a b x : ι → K} {k : ι}
  {S : Finset (Place K)} {A ε : ℝ} {τ : GrowthScale}

theorem subspaceThreshold_le {r d : ℕ} (hr : r ≤ τ.dim t) (hd : d ≤ τ t) :
    subspaceThreshold r 2 d (τ (t + 7)) ≤ 2 ^ τ (t + 13) := by

  have exponent_le : 3 * r + 37 ≤ τ.dim (t + 8) := by
    rw [show 3 * r = r + r + r by ring]
    (focus open Size in ((with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.add_le_dim); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num)))

  grw [subspaceThreshold, Nat.log_le_self, exponent_le]
  exact Nat.pow_le_pow_right two_pos (by (focus open Size in ((with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (refine GrowthScale.le_size_of_le_dim ?_ le_rfl; with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (with_reducible exact GrowthScale.le_dim_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (exact GrowthScale.le_dim_of_le_add_two (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); ((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (exact GrowthScale.le_dim_of_le_add_two (by omega)))))

variable [WittVanishing.HasSmallInterpolants K] (degree_le : finrank ℚ K ≤ τ t)
  (discr_le : log |(discr K : ℝ)| ≤ A) (large : 2 ^ τ (t + 14) * A ≤ n)
  (card_le : Fintype.card ι ≤ τ.dim t)
include degree_le discr_le large card_le

theorem exists_relation_pow (unit : ∀ w ∉ S, ∀ i, w.abs (b i) = 1)
    (primes_le : truncatedCount {v | .finite v ∈ S} ≤ 2 * ∑ i, absLogHeight₁ (b i))
    (a_le : 1 + affineAbsLogHeight a ≤ A) (ha : a k ≠ 0)
    (cancels : n * (1 + ∑ i, absLogHeight₁ (b i)) ≤
      τ (t + 7) * proximityOn S (b k ^ n / a ⬝ᵥ b ^ n)) :
    ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧ 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a) := by

  classical
  let L := sumSystem (b ^ n) S ha

  have form_le (c i) : affineAbsLogHeight (L.frame c i) ≤ affineAbsLogHeight a :=
    absLogHeight_le_of_range_subset <| by
    rw [frame_sumSystem]
    split_ifs <;> simp [Option.forall, Option.exists, Pi.single_apply, ← or_assoc, em']

  set r := Fintype.card ι
  set e := τ (t + 7)
  set Λ := proximityOn S (b k ^ n / a ⬝ᵥ b ^ n)
  set M := Subspace.logSize (L.proximity (b ^ n))
  have le_total : r * absLogHeight (b ^ n) + Λ ≤ M :=
    le_logSize_proximity ha (by simp +contextual [unit])

  set B := ∑ i, absLogHeight₁ (b i)
  have B_nonneg : 0 ≤ B := sum_absLogHeight₁_nonneg b
  have height_le : absLogHeight (b ^ n) ≤ (e + 1) * Λ :=
    calc absLogHeight (b ^ n) = n * absLogHeight b := absLogHeight_pow b n
      _ ≤ n * B := by grw [absLogHeight_le_affineAbsLogHeight, affineAbsLogHeight_le_sum]
      _ ≤ e * Λ := by linarith [cancels]
      _ ≤ (e + 1) * Λ := by linarith [(proximityOn_nonneg .. : 0 ≤ Λ)]
  have share : absLogHeight (b ^ n) / (e + 1) ≤ Λ := (div_le_iff₀' e.cast_add_one_pos).2 height_le
  have near : (r + 1 / (e + 1)) * absLogHeight (b ^ n) ≤ M := by
    grw [← le_total, add_mul, one_div_mul_eq_div, share]

  have a_nonneg := affineAbsLogHeight_nonneg a
  let c := subspaceThreshold r 2 (finrank ℚ K) e
  let E := 1 + affineAbsLogHeight a + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S}
  have c_le : (c * (2 * e) : ℝ) ≤ 2 ^ τ (t + 14) :=
    mod_cast by (focus open Size in ((have := subspaceThreshold_le card_le degree_le); (with_reducible apply GrowthScale.mul_le_two_pow); ((with_reducible apply GrowthScale.le_two_pow_of_le_two_pow); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible apply GrowthScale.mul_le_two_pow); ((with_reducible show OfNat.ofNat _ ≤ _); apply GrowthScale.le_two_pow_of_le); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (apply GrowthScale.le_two_pow_of_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have E_le : E ≤ 2 * A * (1 + B) :=
    calc E ≤ A + A + 2 * B := add_le_add_three a_le discr_le primes_le
      _ ≤ 2 * A * (1 + B) := by nlinarith
  have threshold : c * E ≤ M := by
    refine le_of_mul_le_mul_left ?_ (τ.cast_pos (t + 7))
    calc e * (c * E) ≤ c * (2 * e) * A * (1 + B) := by grw [E_le]; linarith
      _ ≤ 2 ^ τ (t + 14) * A * (1 + B) := by grw [c_le]; linarith
      _ ≤ n * (1 + B) := by grw [large]
      _ ≤ e * Λ := cancels
      _ ≤ e * M := by grw [← le_total, ← absLogHeight_nonneg, mul_zero, zero_add]
  have := Nonempty.intro k
  have frames_le : Fintype.card Bool ≤ 2 ^ r := Nat.le_self_pow Fintype.card_ne_zero 2
  obtain ⟨z, hz, relation, z_le⟩ : ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧
      absLogHeight z ≤ 4 ^ r * (r + 1) ^ 2 * (1 + affineAbsLogHeight a) :=
    L.exists_hyperplane e frames_le form_le threshold near
  refine ⟨z, hz, relation, ?_⟩
  calc 1 + absLogHeight z ≤ (4 ^ r * (r + 1) ^ 2 + 1) * (1 + affineAbsLogHeight a) := by linarith
    _ ≤ τ (t + 5) * (1 + affineAbsLogHeight a) := by
      gcongr
      (focus open Size in ((with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); (refine GrowthScale.le_size_of_le_dim ?_ le_rfl; with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible exact GrowthScale.one_le_cast _ _); (exact GrowthScale.le_dim_of_le_add_two (by omega)); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity); (with_reducible exact GrowthScale.one_le_cast _ _)))

variable (hb : ∀ i, b i ≠ 0)
include hb

theorem exists_relation_pow_of_eq_neg_one (a_le : 1 + affineAbsLogHeight a ≤ A) (ha : ∀ i, a i ≠ 0)
    (infinite : ∀ i, ¬IsOfFinOrder (b i)) (eq : a ⬝ᵥ b ^ n = -1) :
    ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧ 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a) := by

  have ne : a ⬝ᵥ b ^ n ≠ 0 := by simp [eq]
  obtain ⟨k, -, largest⟩ := exists_max_image _ (absLogHeight₁ <| b ·) (nonempty_of_sum_ne_zero ne)
  have nonneg := absLogHeight₁_nonneg (b k)
  have gap : 1 ≤ τ (t + 6) * absLogHeight₁ (b k) :=
    (one_le_mul_absLogHeight₁ (hb k) (infinite k)).trans (by gcongr; (focus open Size in ((with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); (refine GrowthScale.le_size_of_le_dim ?_ le_rfl; with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num); (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow; norm_num); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); ((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (exact GrowthScale.le_dim_of_le_add_two (by omega)); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity))))
  have rate := calc 1 + ∑ i, absLogHeight₁ (b i)
    _ ≤ (τ (t + 6) + Fintype.card ι) * absLogHeight₁ (b k) := by
      grw [add_mul, ← gap, sum_le_card_nsmul _ _ _ largest, card_univ, nsmul_eq_mul]
    _ ≤ τ (t + 7) * absLogHeight₁ (b k) := by
      gcongr
      (focus open Size in ((with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  obtain ⟨S, -, unit, primes_le⟩ := exists_places hb
  refine exists_relation_pow degree_le discr_le large card_le unit primes_le a_le (ha k) ?_
  calc _ ≤ τ (t + 7) * (n * absLogHeight₁ (b k)) := by grw [rate, mul_left_comm]
    _ = τ (t + 7) * absLogHeight₁ (b k ^ n / a ⬝ᵥ b ^ n) := by
      simp [eq, div_neg, absLogHeight₁_pow]
    _ = _ := by rw [proximityOn_eq_absLogHeight₁ (by simp +contextual [eq, unit])]

variable (nondegenerate : ∀ i j, IsOfFinOrder (b i / b j) → i = j)
include nondegenerate

theorem dotProduct_pow_ne_zero (ha : a ≠ 0)
    (a_le : τ (t + 5) ^ Fintype.card ι * (1 + absLogHeight a) ≤ A) : a ⬝ᵥ b ^ n ≠ 0 := by
  classical
  induction card_eq : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ r ih

  intro relation
  obtain ⟨j, hj : a j ≠ 0⟩ := Function.ne_iff.1 ha
  let others := {i ∈ univ.erase j | a i ≠ 0}
  let c (i : others) := a i / a j
  let β (i : others) := b i / b j
  have fewer : Fintype.card others < r :=
    card_eq ▸ Fintype.card_subtype_lt (x := j) (by simp [others])
  have rest : ∑ i ∈ others, a i * b i ^ n = -(a j * b j ^ n) := by
    rw [sum_filter_of_ne fun _ _ ↦ left_ne_zero_of_mul, sum_erase_eq_sub (mem_univ j)]
    simpa [dotProduct] using relation
  have sum_eq : c ⬝ᵥ β ^ n = -1 := by
    rw [← sum_coe_sort] at rest
    simp only [dotProduct, c, β, Pi.pow_apply, div_pow, div_mul_div_comm, ← sum_div, rest]
    simp [hj, hb]

  have a_nonneg := absLogHeight_nonneg a
  have β_ne (i) : β i ≠ 0 := div_ne_zero (hb i) (hb j)
  have c_le : affineAbsLogHeight c ≤ absLogHeight a := affineAbsLogHeight_div_le_absLogHeight a _ j
  obtain ⟨z, hz, shorter : z ⬝ᵥ β ^ n = 0, z_le : 1 + absLogHeight z ≤ τ (t + 5) * (1 + _)⟩ :=
    exists_relation_pow_of_eq_neg_one degree_le discr_le large (card_le := by omega) β_ne
      (a_le := by grw [c_le, ← a_le, ← one_le_pow₀ (τ.one_le_cast _), one_mul]) (ha := by grind)
      (infinite := fun i ↦ mt (nondegenerate i j) (by grind)) sum_eq

  have room : τ (t + 5) ^ Fintype.card others * (1 + absLogHeight z) ≤ A := by
    grw [z_le, c_le, ← mul_assoc, ← pow_succ, pow_le_pow_right₀ (τ.one_le_cast _) fewer,
      ← card_eq, a_le]
  have β_nondegenerate (i k) (finite : IsOfFinOrder (β i / β k)) : i = k :=
    Subtype.ext (nondegenerate i k (by rwa [div_div_div_cancel_right₀ (hb j)] at finite))
  exact ih _ fewer (by omega) β_ne β_nondegenerate hz room rfl shorter

theorem apply_pow_lt_exp_mul_apply_sum (a_le : τ (t + 7) * (1 + affineAbsLogHeight a) ≤ A)
    (b_le : 1 + ∑ i, absLogHeight₁ (b i) ≤ τ t * ε) (v : InfinitePlace K) (hk : a k ≠ 0) :
    v (b k ^ n) < exp (n * ε) * v (a ⬝ᵥ b ^ n) := by

  have a_nonneg := affineAbsLogHeight_nonneg a
  have independent {z : ι → K} (hz : z ≠ 0)
      (z_le : 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a)) : z ⬝ᵥ b ^ n ≠ 0 :=
    dotProduct_pow_ne_zero degree_le discr_le large card_le hb nondegenerate hz <| by
      grw [z_le, ← mul_assoc, ← a_le]
      gcongr
      (focus open Size in ((with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have ne : a ⬝ᵥ b ^ n ≠ 0 := independent (Function.ne_iff.2 ⟨k, hk⟩)
    (by grw [absLogHeight_le_affineAbsLogHeight, ← τ.one_le_cast, one_mul])

  by_contra! le
  obtain ⟨S, infinite, unit, primes_le⟩ := exists_places hb
  let Λ := proximityOn S (b k ^ n / a ⬝ᵥ b ^ n)
  have at_place := calc n * ε
    _ ≤ log (v (b k ^ n / a ⬝ᵥ b ^ n)) := by
      rwa [le_log_iff_exp_le (v.pos_iff.2 (by simp [ne, hb])), map_div₀,
        le_div_iff₀ (v.pos_iff.2 ne)]
    _ ≤ finrank ℚ K * Λ := log_le_finrank_mul_proximityOn (infinite v) _

  have Λ_nonneg : 0 ≤ Λ := proximityOn_nonneg ..
  have cancels := calc n * (1 + ∑ i, absLogHeight₁ (b i))
    _ ≤ τ t * (n * ε) := by grw [b_le, mul_left_comm]
    _ ≤ τ t * finrank ℚ K * Λ := by grw [at_place, mul_assoc]
    _ ≤ τ (t + 7) * Λ := by
      gcongr
      (focus open Size in ((with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); ((with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity)))
  obtain ⟨z, hz, relation : z ⬝ᵥ b ^ n = 0, z_le⟩ :=
    exists_relation_pow degree_le discr_le large card_le unit primes_le
      (a_le := by grw [← a_le, ← τ.one_le_cast, one_mul]) hk cancels
  exact independent hz z_le relation

end PowerSum

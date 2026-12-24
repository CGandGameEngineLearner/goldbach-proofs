import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G01Compound
import Conjectures.CenterManuscripts.GoelMatrixDecision.G02ShortestVector
import Conjectures.CenterManuscripts.GoelMatrixDecision.G07BoxInequality

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/HyperplaneOfGap.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open NumberField Module Matrix Real Set WittVanishing Size

namespace Subspace

variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype φ] {X : ℕ} {Λ η V γ : ℝ}

theorem add_mul_le_div {N : ℕ} {ε : ℝ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (hε : 0 ≤ ε)
    (large : heightThreshold N ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) * ε ≤ V) : ε + (Fintype.card φ) * ε ≤ V / X := by

  have threshold : ((Fintype.card φ) + 1) * X ≤ heightThreshold N ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) :=
    calc _ ≤ ((Fintype.card φ) + (finrank ℚ F)) * X * (64 * (N + ((Fintype.card φ) + (finrank ℚ F)))) := by
          grw [← Nat.le_mul_of_pos_right _ (by positivity), ← Nat.succ_le_of_lt finrank_pos]
      _ ≤ _ := mul_le_heightThreshold two_le eight_le ..
  rw [le_div_iff₀ (by positivity)]
  calc _ = (((Fintype.card φ) + 1) * X : ℕ) * ε := by push_cast; ring
    _ ≤ V := by grw [threshold, large]

namespace AdelicBox

section Shortest

variable [DecidableEq ι] {B : AdelicBox F ι φ Λ} {Y : Matrix ι ι F} {t : ι → ℝ}

variable (B) in

noncomputable abbrev toApproximateRootBox : ApproximateRootBox F ι φ Λ where
  toAdelicBox := B
  E := 0
  g := .X
  β := 0
  irreducible := by simpa using Polynomial.irreducible_X
  det_eq _ _ _ σ _ := by simp [σ.map_det]
  E_mem _ _ _ := Subring.zero_mem_logHouseBall _
  coeff_mem _ := by
    simp [Polynomial.coeff_X, ite_mem, Subring.zero_mem_logHouseBall,
      Subring.one_mem_logHouseBall _ B.bound_nonneg]
  abs_le _ := by simp [exp_nonneg]

omit [Fintype φ] in

theorem IsShort.toApproximateRootBox (short : B.IsShort t Y) :
    B.toApproximateRootBox.IsShort t Y := by
  intro w error i a
  cases error with
  | false =>

    simpa [ApproximateRootBox.forms] using! short a w i
  | true =>

    simp [ApproximateRootBox.forms, exp_nonneg]

variable (volume_le : logSize B.side ≤ V) (basis : B.IsMinkowskiBasis Y t)
include volume_le basis

theorem abs_logLength_le (le_V : (error B) ≤ V) (a : ι) : |t a| ≤ 2 * (Fintype.card ι) * V := by

  have lower (b) : -(2 * V) ≤ t b := by
    have height : absLogHeight (Y.col b) ≤ logSize B.side + (error B) + t b :=
      (height_le (basis.short b)).1
        fun eq ↦ basis.det_ne (det_eq_zero_of_column_eq_zero b (congrFun eq))
    linarith [absLogHeight_nonneg (Y.col b)]
  have le_sum : t a + 2 * V ≤ ∑ b, t b + (Fintype.card ι) * (2 * V) :=
    Finset.add_le_sum_add_card_mul (fun b _ ↦ lower b) (Finset.mem_univ a)
  have one_le : (1 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  exact abs_le.2 ⟨by nlinarith [lower a, B.error_pos],
    by linarith [basis.sum_le, B.error_pos, B.logSize_nonneg]⟩

variable [HasSmallInterpolants F] {j : ι} (eight_le : 8 ≤ X)
  (large : heightThreshold (Fintype.card ι) (Fintype.card φ + finrank ℚ F) X
    (Fintype.card φ) * B.error ≤ V)
  (gap : ∀ i ≠ j, t j + 10 * Fintype.card ι ^ 2 * (V / X) ≤ t i)
include eight_le large gap

theorem mul_absLogHeight_le_of_gap [Nontrivial ι] (ε_le : (error B) ≤ V / X) :
    ((Fintype.card φ) + 1) * absLogHeight (Y.col j) ≤ 2 * (Fintype.card ι) * (V / X) := by

  have two_le : (2 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.one_lt_card
  have V_nonneg : 0 ≤ V := B.logSize_nonneg.trans volume_le
  have le_V : (error B) ≤ V := ε_le.trans (div_le_self V_nonneg (mod_cast by lia))
  set J := 2 * (Fintype.card ι) * V with hJ
  have le_J : V ≤ J := le_mul_of_one_le_left V_nonneg (by linarith)
  have t_le (a) : |t a| ≤ J := abs_logLength_le volume_le basis le_V a
  have Y_le (l a) : absLogHeight₁ (Y l a) ≤ 8 * J :=
    have fits : B.Fits (·.arch * J) (Y.col a) := fun w i ↦
      (basis.short a w i).trans (by bound [le_of_abs_le (t_le a)])
    calc _ ≤ affineAbsLogHeight (Y.col a) := absLogHeight₁_le_affineAbsLogHeight (Y.col a) l
      _ ≤ logSize B.side + (error B) + J := (height_le fits).2 (by positivity)
      _ ≤ 8 * J := by linarith

  have threshold : heightThreshold (Fintype.card ι) ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) * Λ ≤ J := by grw [B.le_error, large, le_J]

  have le_sq : V / X ≤ (Fintype.card ι) ^ 2 * (V / X) := le_mul_of_one_le_left (by positivity) (by nlinarith)
  have volume := calc (2 * (Fintype.card ι) + 1 / 8) * J
    _ ≤ 9 / 2 * (Fintype.card ι) * J := by gcongr; linarith
    _ = X * (9 * (Fintype.card ι) ^ 2 * (V / X)) := by rw [hJ]; field
    _ ≤ (X + 1) * (10 * (Fintype.card ι) ^ 2 * (V / X) - logSize B.side - ∑ a, t a) := by
        gcongr <;> linarith [basis.sum_le]

  have frames_le : (Fintype.card φ) * B.toApproximateRootBox.g.natDegree ≤ (Fintype.card φ) + (finrank ℚ F) := by simp
  have β_le (c) : absLogHeight₁ (B.toApproximateRootBox.β c) ≤ 8 * J := by simpa using by positivity
  have side_le : logSize B.side ≤ 2 * J := by linarith
  have key : ((Fintype.card φ) + (finrank ℚ F) : ℕ) * X * absLogHeight (Y.col j) ≤ J :=
    B.toApproximateRootBox.height_col_le_of_gap frames_le basis.det_ne β_le Y_le
      basis.short.toApproximateRootBox (hd := le_add_self) eight_le t_le (hγ := by positivity) gap
      threshold side_le volume

  calc _ ≤ ((Fintype.card φ) + (finrank ℚ F) : ℕ) * absLogHeight (Y.col j) := by
        grw [← Nat.succ_le_of_lt finrank_pos, Nat.cast_succ]
        exact absLogHeight_nonneg _
    _ ≤ J / X := (le_div_iff₀ (by positivity)).2 (by linarith)
    _ = 2 * (Fintype.card ι) * (V / X) := mul_div_assoc ..

theorem absLogHeight_le_of_gap (hη : 1 ≤ η)
    (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) : absLogHeight (Y.col j) ≤ (Fintype.card ι) ^ 2 * η := by

  refine absLogHeight_le_of_lt hη forms_le basis fun i ne ↦ ?_
  have : Nontrivial ι := ⟨i, j, ne⟩
  have two_le : (2 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.one_lt_card
  have ε_pos := B.error_pos
  have add_le : (error B) + (Fintype.card φ) * (error B) ≤ V / X := add_mul_le_div Fintype.one_lt_card eight_le ε_pos.le large
  have ε_le : (error B) ≤ V / X := le_of_add_le_of_nonneg_left add_le (by positivity)
  have small : ((Fintype.card φ) + 1) * absLogHeight (Y.col j) ≤ 2 * (Fintype.card ι) * (V / X) :=
    mul_absLogHeight_le_of_gap volume_le basis eight_le large gap ε_le
  have coeff_lt : (2 + (Fintype.card ι) + 2 * (Fintype.card ι) ^ 2 : ℝ) < 10 * (Fintype.card ι) ^ 2 := by nlinarith only [two_le]
  calc _ = t j + (2 * (error B) + (Fintype.card ι) * ((error B) + (Fintype.card φ) * (error B) + ((Fintype.card φ) + 1) * absLogHeight (Y.col j))) := by ring
    _ ≤ t j + (2 * (V / X) + (Fintype.card ι) * (V / X + 2 * (Fintype.card ι) * (V / X))) := by
        grw [small, add_le, ε_le]
    _ = t j + (2 + (Fintype.card ι) + 2 * (Fintype.card ι) ^ 2) * (V / X) := by ring
    _ < t j + 10 * (Fintype.card ι) ^ 2 * (V / X) := by gcongr; exact ε_pos.trans_le ε_le
    _ ≤ t i := gap i ne

end Shortest

variable [LinearOrder ι] {B : AdelicBox F ι φ Λ} {Y : Matrix ι ι F} {t : ι → ℝ} {p : ℕ}

theorem error_compound : (B.compound p).error = ((Fintype.card (powersetCard ι p)) + 1) ^ 2 * (error B) := by
  unfold error
  ring

omit [Fintype φ] in

theorem logSize_compound_le : logSize (B.compound p).side ≤ 2 ^ (Fintype.card ι) * logSize B.side := by
  have nonneg := B.logSize_nonneg
  grw [B.logSize_compound, powersetCard.sum_sum_le le_rfl nonneg, powersetCard.card_le_two_pow,
    Nat.cast_pow, Nat.cast_two]

theorem IsMinkowskiBasis.compound (basis : B.IsMinkowskiBasis Y t) (hp : p ≤ (Fintype.card ι)) :
    (B.compound p).IsMinkowskiBasis (Y.compound p)
      fun I ↦ ∑ i ∈ I.val, t i + log p.factorial := by

  have one_le := B.one_le
  have ε_pos := B.error_pos
  have sum_le : ∑ i, (placeAverage (B.side · i) + t i) ≤ (error B) :=
    Finset.sum_add_distrib.trans_le basis.sum_le
  have factorial_le : log p.factorial ≤ (error B) := by
    grw [log_factorial_le_sq, hp, ← B.two_mul_le_error, ← one_le]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  refine ⟨det_compound_ne_zero basis.det_ne, basis.short.compound, ?_⟩
  calc _ = ∑ I : powersetCard ι p, ∑ i ∈ I.val, (placeAverage (B.side · i) + t i) +
        (Fintype.card (powersetCard ι p)) * log p.factorial := by simp [B.logSize_compound, Finset.sum_add_distrib, add_assoc]
    _ ≤ (Fintype.card (powersetCard ι p)) * (error B) + (Fintype.card (powersetCard ι p)) * (error B) := by grw [powersetCard.sum_sum_le sum_le ε_pos.le, factorial_le]
    _ ≤ ((Fintype.card (powersetCard ι p)) + 1) ^ 2 * (error B) := by linarith [show 0 ≤ ((Fintype.card (powersetCard ι p)) ^ 2 + 1) * (error B) by positivity]
    _ = _ := error_compound.symm

variable [HasSmallInterpolants F] (hη : 1 ≤ η)
  (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) (volume_le : logSize B.side ≤ V)
  (basis : B.IsMinkowskiBasis Y t) (eight_le : 8 ≤ X)
  (large : heightThreshold (2 ^ Fintype.card ι) (Fintype.card φ + finrank ℚ F) X
    (Fintype.card φ) * ((2 ^ Fintype.card ι + 1) ^ 2 * B.error) ≤ V)
  (hγ : 10 * (2 ^ Fintype.card ι) ^ 3 * (V / X) ≤ γ)
include hη forms_le volume_le basis eight_le large hγ

theorem absLogHeight_compound_le_of_gap {K : powersetCard ι p}
    (gap : ∀ I ≠ K, ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i) :
    absLogHeight ((Y.compound p).col K) ≤ 4 ^ (Fintype.card ι) * ((Fintype.card ι) + 1) ^ 2 * η := by

  have wedges := basis.compound (powersetCard.nonempty_iff.1 ⟨K⟩)
  have ε_pos := B.error_pos
  have V_nonneg := B.logSize_nonneg.trans volume_le

  have compound_volume_le : logSize (B.compound p).side ≤ 2 ^ (Fintype.card ι) * V := by
    grw [logSize_compound_le, volume_le]
  have minors_le (f I) : absLogHeight ((B.compound p).frame f I) ≤ ((Fintype.card ι) + 1) ^ 2 * η := by
    rw [frame_compound]
    exact absLogHeight_compound_le hη (forms_le f) I
  have one_le : 1 ≤ ((Fintype.card ι) + 1) ^ 2 * η := one_le_mul_of_one_le_of_one_le (by bound) hη
  have N_le : (Fintype.card (powersetCard ι p)) ≤ 2 ^ (Fintype.card ι) := powersetCard.card_le_two_pow
  have large' : heightThreshold (Fintype.card (powersetCard ι p)) ((Fintype.card φ) + (finrank ℚ F)) X (Fintype.card φ) * (B.compound p).error ≤ 2 ^ (Fintype.card ι) * V := by
    grw [error_compound, heightThreshold_mono N_le le_rfl, N_le, Nat.cast_pow, Nat.cast_two, large,
      ← one_le_pow₀ one_le_two, one_mul]
  have gap_le : 10 * (Fintype.card (powersetCard ι p)) ^ 2 * (2 ^ (Fintype.card ι) * V / X) ≤ γ := by
    grw [N_le, ← hγ]
    exact le_of_eq (by push_cast; ring)
  calc _ ≤ (Fintype.card (powersetCard ι p)) ^ 2 * (((Fintype.card ι) + 1) ^ 2 * η) :=
        absLogHeight_le_of_gap compound_volume_le wedges eight_le large'
          (fun I ne ↦ by linarith [gap I ne]) one_le minors_le
    _ ≤ (2 ^ (Fintype.card ι) : ℕ) ^ 2 * (((Fintype.card ι) + 1) ^ 2 * η) := by gcongr
    _ = _ := by norm_num [pow_right_comm _ (Fintype.card ι), mul_assoc]

theorem exists_hyperplane [Nonempty ι] {x : ι → F} {μ : Place F → ℝ} {s : ℝ} (fits : B.Fits μ x)
    (finite : μ.HasFiniteSupport) (mean_le : placeAverage μ ≤ s + (error B))
    (room : (Fintype.card ι) * (s + (Fintype.card ι) * γ) + γ ≤ -logSize B.side) :
    ∃ z ≠ 0, z ⬝ᵥ x = 0 ∧ absLogHeight z ≤ 4 ^ (Fintype.card ι) * ((Fintype.card ι) + 1) ^ 2 * η := by

  have ε_pos := B.error_pos
  have ⟨hY, short, sum_le⟩ := basis
  have error_le : 10 * (error B) ≤ γ := by
    have one_le : (1 : ℝ) ≤ 2 ^ (Fintype.card ι) := one_le_pow₀ one_le_two
    have le_div := add_mul_le_div (Nat.le_self_pow Fintype.card_ne_zero 2) eight_le (by positivity) large
    grw [← hγ, ← le_div, ← Nat.cast_nonneg (Fintype.card φ), ← one_le, ← one_le]
    linarith
  obtain ⟨p, K, low, high, gap⟩ := powersetCard.exists_gap t (show 0 ≤ γ by linarith) s

  obtain ⟨i, -, long⟩ : ∃ i ∈ Finset.univ, s + (Fintype.card ι) * γ < t i := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [short.nonneg hY]
  have lt : p < (Fintype.card ι) := K.prop.ge.trans_lt (Finset.card_lt_univ_of_notMem (mt (low i) long.not_ge))

  obtain ⟨z, z_ne, orthogonal, z_le⟩ := exists_dotProduct_col_eq_zero hY K lt
  have wedge_le :=
    absLogHeight_compound_le_of_gap hη forms_le volume_le basis eight_le large hγ gap
  refine ⟨z, z_ne, ?_, z_le.trans wedge_le⟩

  have vanish (i) : z ⬝ᵥ Y.col i * cramer Y x i = 0 := by
    by_cases mem : i ∈ K
    · rw [orthogonal i mem, zero_mul]
    · rw [cramer_eq_zero short fits finite (by linarith [high i mem]), mul_zero]
  have eq_zero : z ᵥ* Y ⬝ᵥ cramer Y x = 0 := Finset.sum_eq_zero fun i _ ↦ vanish i
  simpa [← dotProduct_mulVec, mulVec_cramer, hY] using eq_zero

end Subspace.AdelicBox

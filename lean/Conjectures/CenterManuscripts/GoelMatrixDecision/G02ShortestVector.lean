import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G00AdelicBox

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Approximation/ShortestVector.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Set Real Matrix Module Function NumberField

variable {F ι φ σ : Type} [Field F] [NumberField F]

theorem NumberField.absLogHeight_inv_le [Fintype σ] (y : σ → F) :
    absLogHeight (fun s ↦ (y s)⁻¹) ≤ Fintype.card σ * absLogHeight y := by

  obtain rfl | hy := eq_or_ne y 0
  · simp [← Pi.zero_def]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  grw [← absLogHeight_const_mul (fun s ↦ (y s)⁻¹) hj, absLogHeight_le_affineAbsLogHeight]
  simpa [div_eq_mul_inv] using
    affineAbsLogHeight_le_mul le_rfl (absLogHeight₁_div_le_absLogHeight y j) (absLogHeight_nonneg y)

namespace Subspace.AdelicBox

variable [Fintype ι] [DecidableEq ι] [Fintype φ] {Λ η : ℝ} {B : AdelicBox F ι φ Λ}

theorem exists_fits_of_vanishes {s : ℝ} {ω c : ι → F} (fits : B.Fits (·.arch * s) ω)
    (vanishes : ∀ f i, (B.frame f *ᵥ ω) i = 0 → (B.frame f *ᵥ c) i = 0) :
    ∃ μ : Place F → ℝ, B.Fits μ c ∧ μ.HasFiniteSupport ∧
      placeAverage μ ≤ s + (absLogHeight c + (error B) + (Fintype.card φ) * (Fintype.card ι) * (absLogHeight ω + (error B))) := by

  have finiteArch := Place.hasFiniteSupport_arch (K := F)
  let A : Matrix (φ × ι) ι F := of fun (f, i) ↦ B.frame f i
  have one_le := B.one_le
  have A_le : affineAbsLogHeight (fun (k, l) ↦ A k l) ≤ Λ :=
    (affineAbsLogHeight_le_placeAverage (fun w ↦ by positivity)
      fun w ((f, i), l) ↦ B.abs_frame_le w f i l).trans_eq (placeAverage_arch_mul Λ)
  have value_le (v) : absLogHeight (A *ᵥ v) ≤ absLogHeight v + (error B) := by

    grw [absLogHeight_mulVec_le, absLogHeight_le_affineAbsLogHeight, A_le]
    linarith [B.add_log_le_error]
  let ratio (k) := (A *ᵥ c) k * ((A *ᵥ ω) k)⁻¹
  have finiteRatio := Place.hasFiniteSupport_log_iSup_abs ratio
  have ratio_le : absLogHeight ratio ≤ absLogHeight c + (error B) + (Fintype.card φ) * (Fintype.card ι) * (absLogHeight ω + (error B)) := by
    grw [absLogHeight_mul_le, absLogHeight_inv_le, value_le, value_le]
    simp

  refine ⟨fun w ↦ w.arch * s + log (⨆ k, w.abs (ratio k)), fun w i ↦ ?_, by fun_prop, ?_⟩
  · calc _ = w.abs (ratio (B.chart w, i)) * w.abs ((B.frame (B.chart w) *ᵥ ω) i) := by
          rw [← map_mul, ← div_mul_cancel_of_imp (vanishes _ i), div_eq_mul_inv]
          rfl
      _ ≤ _ := by grw [w.abs_le_exp_log_iSup ratio, fits w i, ← exp_add, add_comm, add_assoc]
  · grw [placeAverage_add, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage, ratio_le]

theorem absLogHeight_le_of_lt (one_le : 1 ≤ η)
    (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) {Y : Matrix ι ι F} {t : ι → ℝ}
    (basis : B.IsMinkowskiBasis Y t) {j : ι}
    (gap : ∀ i ≠ j, t j + (2 * (error B) + ((Fintype.card φ) + 1) * (Fintype.card ι) * (absLogHeight (Y.col j) + (error B))) < t i) :
    absLogHeight (Y.col j) ≤ (Fintype.card ι) ^ 2 * η := by

  obtain ⟨hY, short, sum_le⟩ := basis
  set ω := Y.col j
  have ω_ne : ω ≠ 0 := fun zero ↦ hY (det_eq_zero_of_column_eq_zero j (congrFun zero))
  let rows := of fun k : {k : φ × ι // (B.frame k.1 *ᵥ ω) k.2 = 0} ↦ B.frame k.1.1 k.1.2
  obtain ⟨c, c_ne, kernel, cramer_le⟩ : ∃ c ≠ 0, rows *ᵥ c = 0 ∧ absLogHeight c ≤ (Fintype.card ι) * (η + log (Fintype.card ι)) :=
    rows.exists_ne_zero_mulVec_eq_zero_absLogHeight_le (by positivity) (fun _ ↦ forms_le ..) ω_ne
      (funext (·.2))
  have card_pos : (1 : ℝ) ≤ (Fintype.card ι) := mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  have c_le : absLogHeight c ≤ (Fintype.card ι) ^ 2 * η := by
    grw [cramer_le, log_le_sub_one_of_pos (by positivity), sq, mul_assoc]
    gcongr
    nlinarith

  obtain le | c_small := le_total (absLogHeight ω) (absLogHeight c)
  · exact le.trans c_le

  have add_le : absLogHeight ω + (error B) ≤ (Fintype.card ι) * (absLogHeight ω + (error B)) :=
    le_mul_of_one_le_left (add_nonneg (absLogHeight_nonneg ω) B.error_pos.le) card_pos
  obtain ⟨μ, fits, finite, mean_le⟩ := exists_fits_of_vanishes (short j)
    fun f i zero ↦ congrFun kernel ⟨(f, i), zero⟩
  have zero (i) (ne : i ≠ j) : cramer Y c i = 0 :=
    cramer_eq_zero short fits finite (by linarith [gap i ne])

  have multiple : cramer Y c j • ω = Y.det • c := by
    rw [← mulVec_cramer, mulVec_eq_sum, Fintype.sum_eq_single j (by simp +contextual [zero])]
    simp [ω, col]
  have coeff_ne : cramer Y c j ≠ 0 := left_ne_zero_of_smul (multiple ▸ smul_ne_zero hY c_ne)
  calc _ = absLogHeight (cramer Y c j • ω) := (absLogHeight_const_mul ω coeff_ne).symm
    _ = absLogHeight c := multiple ▸ absLogHeight_const_mul c hY
    _ ≤ _ := c_le

end Subspace.AdelicBox

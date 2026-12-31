import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelResidue
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBezout
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBase
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelPair
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBranches

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3 (Bézout Zero Certifications for `G_add` and `F_add` on `GoodB2`)

Certifies `ExactSimpleCubicZeros` and complete affine simple-zero data for both
`G_add` (`certify_G_add_zeros`, `m = 9`) and `F_add` (`certify_F_add_zeros`, all 4
infinity-branch cases plus the shared-`y`-pair case, and `m = 11` generic data).
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

set_option maxHeartbeats 1000000 in
lemma certify_B.G_add_zeros {C : CanonicalCharts} (B : AbelBranchSetup C) : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * B.δ), ∀ tB ∈ B.GoodB2 tA,
    let G := B.G_add tA tB
    let q := B.tQ tA tB
    let ZG : Fin 9 → ℂ × ℂ :=
      ![(1, 1), C.aff 0 (q 0), C.aff 1 (q 1), C.aff 2 (q 2), (1, 0), (5 / 2, 3 / 2),
        B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2]
    (∀ j, qfPoly (ZG j).1 (ZG j).2 1 = 0) ∧
    (∀ j, evalV3 G (ZG j).1 (ZG j).2 1 = 0) ∧
    (∀ j, qfDx (ZG j).1 (ZG j).2 1 ≠ 0) ∧
    (∀ j, evalV3Dy G (ZG j).1 (ZG j).2 1 -
      evalV3Dx G (ZG j).1 (ZG j).2 1 * (qfDy (ZG j).1 (ZG j).2 1 / qfDx (ZG j).1 (ZG j).2 1) ≠ 0) ∧
    Function.Injective (fun j => (ZG j).2) ∧
    (∀ x y, qfPoly x y 1 = 0 → evalV3 G x y 1 = 0 → ∃ j, ZG j = (x, y)) ∧
    (∀ j x, qfPoly x (ZG j).2 1 = 0 → qfDx x (ZG j).2 1 ≠ 0) ∧
    (evalV3 G 1 0 0 = 0 ∧ evalV3Dy G 1 0 0 ≠ 0) ∧
    (evalV3 G 0 1 0 = 0 ∧ evalV3Dz G 0 1 0 ≠ 0) ∧
    (evalV3 G 1 1 0 = 0 ∧ evalV3Dx G 1 1 0 + evalV3Dz G 1 1 0 ≠ 0) ∧
    ExactSimpleCubicZeros G
      ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1],
        C.γ 0 (q 0), C.γ 1 (q 1), C.γ 2 (q 2),
        ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
        ![(B.S_pt tA tB 0).1, (B.S_pt tA tB 0).2, 1],
        ![(B.S_pt tA tB 1).1, (B.S_pt tA tB 1).2, 1],
        ![(B.S_pt tA tB 2).1, (B.S_pt tA tB 2).2, 1] ] := by
  intro tA htA tB htB
  let y0f : ℂ → ℂ := fun t => t / C.w₀ t
  let y1f : ℂ → ℂ := fun t => 1 / t
  let y2f : ℂ → ℂ := fun t => (1 + t) / C.w₂ t
  set G := B.G_add tA tB
  set q := B.tQ tA tB
  have hq_r : ∀ j, q j ∈ Metric.ball 0 C.r₀ := B.htQ_ball tA htA tB htB.1
  have hq0_nz : q 0 ≠ 0 := htB.2.2.2.2.2.2.2.1
  have hq1_nz : q 1 ≠ 0 := htB.2.2.2.2.2.2.2.2.1
  have hq2_nz : q 2 ≠ 0 := htB.2.2.2.2.2.2.2.2.2.1
  have hq01_ne : y0f (q 0) ≠ y1f (q 1) := htB.2.2.2.2.2.2.2.2.2.2
  have hG0 : G 0 = -2 := by
    rw [show G = G_of_S (B.S_pt tA tB) from B.hG_eq tA tB]; unfold G_of_S; rw [Fin.cons_zero]
  have hG_vec : (fun k => G k.succ) = solveLinear9 (MGMat (B.S_pt tA tB)) (MGRhs (B.S_pt tA tB)) := by
    ext k; rw [show G = G_of_S (B.S_pt tA tB) from B.hG_eq tA tB]; unfold G_of_S; rw [Fin.cons_succ]
  obtain ⟨hG_P0, hG_P1, hG_P4, hG_P2, hG_P3, hG_P6, hG_S⟩ :=
    (MGMat_mulVec_iff (B.S_pt tA tB) G hG0).mp
      (by rw [hG_vec]; exact solveLinear9_mulVec (B.hG_det_ne tA htA tB htB.1) (MGRhs (B.S_pt tA tB)))
  have hG_q : ∀ j : Fin 3, evalV3 G (C.γ j (q j) 0) (C.γ j (q j) 1) (C.γ j (q j) 2) = 0 := by
    intro j
    have hdiv0 : divDiff (fun t => evalV3 G (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) 0 (q j) = 0 :=
      B.htQ_divDiff tA htA tB htB.1 j
    have hsm : ContDiffOn ℂ (⊤ : ℕ∞) (fun t => evalV3 G (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) (Metric.ball 0 C.r₀) := by
      have heq : (fun t => evalV3 G (C.γ j t 0) (C.γ j t 1) (C.γ j t 2)) =
          fun t => ∑ k : Fin 10, G k * mon3 k (C.γ j t 0) (C.γ j t 1) (C.γ j t 2) := funext fun _ => evalV3_eq_sum_mon3 _ _ _ _
      rw [heq]; exact ContDiffOn.sum fun k _ => contDiffOn_const.mul (C.mon3_γ_smooth k j)
    have hsub := divDiff_mul_sub hsm (Metric.mem_ball_self C.hr₀) (hq_r j)
    have h0j : evalV3 G (C.γ j 0 0) (C.γ j 0 1) (C.γ j 0 2) = 0 := by
      fin_cases j
      · simpa [CanonicalCharts.γ, C.hw0_0] using hG_P0
      · simpa [CanonicalCharts.γ, C.hw1_0] using hG_P1
      · simpa [CanonicalCharts.γ, C.hw2_0] using hG_P4
    rw [hdiv0, mul_zero, h0j, sub_zero] at hsub; exact hsub.symm
  have hD_ne : cubicDetPoly G ≠ 0 := fun h0 => B.hDG_ne tA htA tB htB.1 (by rw [h0, Polynomial.eval_zero])
  have hdeg_le : (cubicDetPoly G).natDegree ≤ 9 := by
    have h := cubicDetPoly_natDegree_le G
    have hk0 : 1 ≤ (if evalV3 G 1 0 0 ≠ 0 then 0 else if evalV3Dy G 1 0 0 ≠ 0 then 1 else 2) := by
      simp [hG_P0]; split_ifs <;> omega
    have hk1 : 1 ≤ (if evalV3 G 0 1 0 ≠ 0 then 0 else if evalV3Dz G 0 1 0 ≠ 0 then 1 else 2) := by
      simp [hG_P1]; split_ifs <;> omega
    have hk2 : 1 ≤ (if evalV3 G 1 1 0 ≠ 0 then 0 else if evalV3Dx G 1 1 0 + evalV3Dz G 1 1 0 ≠ 0 then 1 else 2) := by
      simp [hG_P2]; split_ifs <;> omega
    omega
  let Z : Fin 9 → ℂ × ℂ :=
    ![(1, 1), C.aff 0 (q 0), C.aff 1 (q 1), C.aff 2 (q 2), (1, 0), (5 / 2, 3 / 2),
      B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2]
  have hS0_b := B.hS_props tA htA tB htB.1 0
  have hS1_b := B.hS_props tA htA tB htB.1 1
  have hS2_b := B.hS_props tA htA tB htB.1 2
  have hq0_w := C.hw0_nz (q 0) (hq_r 0) hq0_nz
  have hq2_w := C.hw2_nz (q 2) (hq_r 2)
  have hq1_big : 100 ≤ ‖y1f (q 1)‖ := by
    dsimp [y1f]; rw [norm_div, norm_one]
    have hle : ‖q 1‖ < 1 / 200 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hq_r 1) C.hr₀_le
    rw [le_div_iff₀ (norm_pos_iff.mpr hq1_nz)]; linarith
  have hsep := complex_abel_sep6 1 (y2f (q 2)) (B.S_pt tA tB 0).2 (B.S_pt tA tB 1).2 (B.S_pt tA tB 2).2
    (by norm_num) hq2_w.2.1 hS0_b.2.2.1 hS1_b.2.2.1 hS2_b.2.2.1
  have hq2_ne_1 : y2f (q 2) ≠ 1 := fun h => hq2_nz (C.hy2_inj (q 2) (hq_r 2) 0 (Metric.mem_ball_self C.hr₀)
    (by simpa [y2f, C.hw2_0] using h))
  have hQ_Z : ∀ j : Fin 9, qfPoly (Z j).1 (Z j).2 1 = 0 := by
    have hhomQ : ∀ (c x y z : ℂ), qfPoly (c * x) (c * y) (c * z) = c ^ 4 * qfPoly x y z := fun _ _ _ _ => by unfold qfPoly; ring
    intro j; fin_cases j <;> dsimp [Z, CanonicalCharts.aff]
    · norm_num [qfPoly]
    · have h := hhomQ (C.w₀ (q 0))⁻¹ 1 (q 0) (C.w₀ (q 0)); rw [(C.hw0_on (q 0) (hq_r 0)).1, mul_zero] at h
      have h1 : (C.w₀ (q 0))⁻¹ * 1 = 1 / C.w₀ (q 0) := by field_simp [hq0_w.1]
      have h2 : (C.w₀ (q 0))⁻¹ * q 0 = q 0 / C.w₀ (q 0) := by field_simp [hq0_w.1]
      have h3 : (C.w₀ (q 0))⁻¹ * C.w₀ (q 0) = 1 := inv_mul_cancel₀ hq0_w.1
      rwa [h1, h2, h3] at h
    · have h := hhomQ (q 1)⁻¹ (C.w₁ (q 1)) 1 (q 1); rw [(C.hw1_on (q 1) (hq_r 1)).1, mul_zero] at h
      have h1 : (q 1)⁻¹ * C.w₁ (q 1) = C.w₁ (q 1) / q 1 := by field_simp [hq1_nz]
      have h2 : (q 1)⁻¹ * 1 = 1 / q 1 := by field_simp [hq1_nz]
      have h3 : (q 1)⁻¹ * q 1 = 1 := inv_mul_cancel₀ hq1_nz
      rwa [h1, h2, h3] at h
    · have h := hhomQ (C.w₂ (q 2))⁻¹ 1 (1 + q 2) (C.w₂ (q 2)); rw [(C.hw2_on (q 2) (hq_r 2)).1, mul_zero] at h
      have h1 : (C.w₂ (q 2))⁻¹ * 1 = 1 / C.w₂ (q 2) := by field_simp [hq2_w.1]
      have h2 : (C.w₂ (q 2))⁻¹ * (1 + q 2) = (1 + q 2) / C.w₂ (q 2) := by field_simp [hq2_w.1]
      have h3 : (C.w₂ (q 2))⁻¹ * C.w₂ (q 2) = 1 := inv_mul_cancel₀ hq2_w.1
      rwa [h1, h2, h3] at h
    · norm_num [qfPoly]
    · norm_num [qfPoly]
    · exact hS0_b.1
    · exact hS1_b.1
    · exact hS2_b.1
  have hF_Z : ∀ j : Fin 9, evalV3 G (Z j).1 (Z j).2 1 = 0 := by
    intro j; fin_cases j <;> dsimp [Z, CanonicalCharts.aff]
    · exact hG_P4
    · have h := evalV3_homog G (C.w₀ (q 0))⁻¹ 1 (q 0) (C.w₀ (q 0))
      have h0 := hG_q 0; dsimp [CanonicalCharts.γ] at h0; rw [h0, mul_zero] at h
      have h1 : (C.w₀ (q 0))⁻¹ * 1 = 1 / C.w₀ (q 0) := by field_simp [hq0_w.1]
      have h2 : (C.w₀ (q 0))⁻¹ * q 0 = q 0 / C.w₀ (q 0) := by field_simp [hq0_w.1]
      have h3 : (C.w₀ (q 0))⁻¹ * C.w₀ (q 0) = 1 := inv_mul_cancel₀ hq0_w.1
      rwa [h1, h2, h3] at h
    · have h := evalV3_homog G (q 1)⁻¹ (C.w₁ (q 1)) 1 (q 1)
      have h0 := hG_q 1; dsimp [CanonicalCharts.γ] at h0; rw [h0, mul_zero] at h
      have h1 : (q 1)⁻¹ * C.w₁ (q 1) = C.w₁ (q 1) / q 1 := by field_simp [hq1_nz]
      have h2 : (q 1)⁻¹ * 1 = 1 / q 1 := by field_simp [hq1_nz]
      have h3 : (q 1)⁻¹ * q 1 = 1 := inv_mul_cancel₀ hq1_nz
      rwa [h1, h2, h3] at h
    · have h := evalV3_homog G (C.w₂ (q 2))⁻¹ 1 (1 + q 2) (C.w₂ (q 2))
      have h0 := hG_q 2; dsimp [CanonicalCharts.γ] at h0; rw [h0, mul_zero] at h
      have h1 : (C.w₂ (q 2))⁻¹ * 1 = 1 / C.w₂ (q 2) := by field_simp [hq2_w.1]
      have h2 : (C.w₂ (q 2))⁻¹ * (1 + q 2) = (1 + q 2) / C.w₂ (q 2) := by field_simp [hq2_w.1]
      have h3 : (C.w₂ (q 2))⁻¹ * C.w₂ (q 2) = 1 := inv_mul_cancel₀ hq2_w.1
      rwa [h1, h2, h3] at h
    · exact hG_P3
    · have h := evalV3_homog G (2 : ℂ)⁻¹ 5 3 2; rw [hG_P6, mul_zero] at h; convert h using 1 <;> norm_num
    · exact hG_S 0
    · exact hG_S 1
    · exact hG_S 2
  have hne_big : ∀ a b : ℂ, 100 ≤ ‖a‖ → ‖b‖ < 5 → a ≠ b := fun a b ha hb h => by rw [h] at ha; linarith
  have hInjY : Function.Injective (fun j : Fin 9 => (Z j).2) := by
    have hne_pair : ∀ (i j : Fin 9), i < j → (Z i).2 ≠ (Z j).2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals dsimp [Z, CanonicalCharts.aff]
      · exact (hne_big _ _ hq0_w.2 hsep.1.1).symm
      · exact (hne_big _ _ hq1_big hsep.1.1).symm
      · exact hq2_ne_1.symm
      · exact hsep.2.1
      · exact hsep.2.2.1
      · exact hsep.2.2.2.1
      · exact hsep.2.2.2.2.1
      · exact hsep.2.2.2.2.2.1
      · exact hq01_ne
      · exact hne_big _ _ hq0_w.2 hsep.1.2.1
      · exact hne_big _ _ hq0_w.2 hsep.1.2.2.1
      · exact hne_big _ _ hq0_w.2 hsep.1.2.2.2.1
      · exact hne_big _ _ hq0_w.2 hsep.1.2.2.2.2.1
      · exact hne_big _ _ hq0_w.2 hsep.1.2.2.2.2.2.1
      · exact hne_big _ _ hq0_w.2 hsep.1.2.2.2.2.2.2
      · exact hne_big _ _ hq1_big hsep.1.2.1
      · exact hne_big _ _ hq1_big hsep.1.2.2.1
      · exact hne_big _ _ hq1_big hsep.1.2.2.2.1
      · exact hne_big _ _ hq1_big hsep.1.2.2.2.2.1
      · exact hne_big _ _ hq1_big hsep.1.2.2.2.2.2.1
      · exact hne_big _ _ hq1_big hsep.1.2.2.2.2.2.2
      · exact hsep.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hne_pair i j hlt)
    · rfl
    · exact absurd hij.symm (hne_pair j i hgt)
  have hUnram : ∀ (j : Fin 9) (x : ℂ), qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0 := by
    intro j; fin_cases j <;> dsimp [Z, CanonicalCharts.aff]
    · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.2.1
    · exact qfDx_ne_zero_of_large_y hq0_w.2
    · exact qfDx_ne_zero_of_large_y hq1_big
    · exact qfDx_ne_zero_of_qfDiscY_ne_zero hq2_w.2.2
    · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.1
    · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.2.2.2.1
    · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS0_b.2.2.2
    · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS1_b.2.2.2
    · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS2_b.2.2.2
  obtain ⟨hdeg_eq, hAll, hSimple⟩ := cubic_zeros_complete_and_simple G Z hD_ne hdeg_le hQ_Z hF_Z hInjY hUnram
  have hdeg_bd := cubicDetPoly_natDegree_le G; rw [hdeg_eq] at hdeg_bd
  have hk_ne : evalV3Dy G 1 0 0 ≠ 0 ∧ evalV3Dz G 0 1 0 ≠ 0 ∧ evalV3Dx G 1 1 0 + evalV3Dz G 1 1 0 ≠ 0 := by
    simp only [hG_P0, hG_P1, hG_P2, ne_eq, not_true_eq_false, ↓reduceIte] at hdeg_bd
    refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hdeg_bd <;> split_ifs at hdeg_bd <;> omega
  let PG : Fin 12 → (Fin 3 → ℂ) :=
    ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1],
      C.γ 0 (q 0), C.γ 1 (q 1), C.γ 2 (q 2),
      ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
      ![(B.S_pt tA tB 0).1, (B.S_pt tA tB 0).2, 1],
      ![(B.S_pt tA tB 1).1, (B.S_pt tA tB 1).2, 1],
      ![(B.S_pt tA tB 2).1, (B.S_pt tA tB 2).2, 1] ]
  let toIdx : Fin 9 → Fin 12 := ![2, 3, 4, 5, 7, 8, 9, 10, 11]
  have hPG_Z : ∀ j : Fin 9, ∃ c : ℂ, c ≠ 0 ∧ PG (toIdx j) = c • ![(Z j).1, (Z j).2, 1] := by
    intro j; fin_cases j <;> dsimp [PG, toIdx, Z, CanonicalCharts.γ, CanonicalCharts.aff]
    · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
    · exact ⟨C.w₀ (q 0), hq0_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hq0_w.1, mul_inv_cancel₀ hq0_w.1]⟩
    · exact ⟨q 1, hq1_nz, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hq1_nz, mul_inv_cancel₀ hq1_nz]⟩
    · exact ⟨C.w₂ (q 2), hq2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hq2_w.1, mul_inv_cancel₀ hq2_w.1]⟩
    · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
    · exact ⟨2, by norm_num, by ext i; fin_cases i <;> simp <;> norm_num⟩
    · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
    · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
    · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
  refine ⟨hQ_Z, hF_Z, fun j => hUnram j (Z j).1 (hQ_Z j), hSimple, hInjY, hAll, hUnram,
    ⟨hG_P0, hk_ne.1⟩, ⟨hG_P1, hk_ne.2.1⟩, ⟨hG_P2, hk_ne.2.2⟩,
    ⟨hD_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k; fin_cases k <;> simp [PG, CanonicalCharts.γ]
  · intro k; fin_cases k <;> dsimp [PG, CanonicalCharts.γ]
    · norm_num [qfPoly]
    · norm_num [qfPoly]
    · norm_num [qfPoly]
    · exact (C.hw0_on (q 0) (hq_r 0)).1
    · exact (C.hw1_on (q 1) (hq_r 1)).1
    · exact (C.hw2_on (q 2) (hq_r 2)).1
    · norm_num [qfPoly]
    · norm_num [qfPoly]
    · norm_num [qfPoly]
    · exact hS0_b.1
    · exact hS1_b.1
    · exact hS2_b.1
  · intro k; fin_cases k <;> dsimp [PG]
    · exact hG_P0
    · exact hG_P1
    · exact hG_P4
    · exact hG_q 0
    · exact hG_q 1
    · exact hG_q 2
    · exact hG_P2
    · exact hG_P3
    · exact hG_P6
    · exact hG_S 0
    · exact hG_S 1
    · exact hG_S 2
  · intro k₁ k₂ hne ⟨c, hc, heq⟩
    have haff_distinct : ∀ j₁ j₂ : Fin 9, j₁ ≠ j₂ →
        ¬ ∃ d : ℂ, d ≠ 0 ∧ PG (toIdx j₁) = d • PG (toIdx j₂) := by
      intro j₁ j₂ hjne ⟨d, hd, hdeq⟩
      obtain ⟨c1, hc1, h1⟩ := hPG_Z j₁; obtain ⟨c2, hc2, h2⟩ := hPG_Z j₂
      rw [h1, h2, smul_smul] at hdeq
      have hz : c1 * 1 = d * c2 * 1 := congrFun hdeq 2
      have hy : c1 * (Z j₁).2 = d * c2 * (Z j₂).2 := congrFun hdeq 1
      have hcc : c1 = d * c2 := by linear_combination hz
      rw [hcc] at hy; exact hjne (hInjY (mul_left_cancel₀ (mul_ne_zero hd hc2) hy))
    have hz_zero : ∀ k : Fin 12, k ∈ ({0, 1, 6} : Finset (Fin 12)) → PG k 2 = 0 := by
      intro k hk; fin_cases k <;> simp [PG] at hk ⊢
    have hz_nz : ∀ k : Fin 12, k ∉ ({0, 1, 6} : Finset (Fin 12)) → ∃ j : Fin 9, toIdx j = k ∧ PG k 2 ≠ 0 := by
      intro k hk; fin_cases k <;> simp at hk
      · exact ⟨0, rfl, by simp [PG]⟩
      · exact ⟨1, rfl, by simp [PG, CanonicalCharts.γ, hq0_w.1]⟩
      · exact ⟨2, rfl, by simp [PG, CanonicalCharts.γ, hq1_nz]⟩
      · exact ⟨3, rfl, by simp [PG, CanonicalCharts.γ, hq2_w.1]⟩
      · exact ⟨4, rfl, by simp [PG]⟩
      · exact ⟨5, rfl, by simp [PG]⟩
      · exact ⟨6, rfl, by simp [PG]⟩
      · exact ⟨7, rfl, by simp [PG]⟩
      · exact ⟨8, rfl, by simp [PG]⟩
    by_cases h1 : k₁ ∈ ({0, 1, 6} : Finset (Fin 12))
    · by_cases h2 : k₂ ∈ ({0, 1, 6} : Finset (Fin 12))
      · fin_cases k₁ <;> fin_cases k₂ <;> simp at h1 h2 hne
        · have := congrFun heq 0; simp [PG] at this
        · have := congrFun heq 1; simp [PG] at this; exact hc this.symm
        · have := congrFun heq 1; simp [PG] at this
        · have := congrFun heq 0; simp [PG] at this; exact hc this.symm
        · have h1' := congrFun heq 1; simp [PG] at h1'
        · have h0 := congrFun heq 0; simp [PG] at h0
      · obtain ⟨_, _, hnz2⟩ := hz_nz k₂ h2
        have hz : PG k₁ 2 = c * PG k₂ 2 := by simpa [PG] using congrFun heq 2
        rw [hz_zero k₁ h1] at hz
        rcases mul_eq_zero.mp hz.symm with rfl | h0; exact hc rfl; exact hnz2 h0
    · by_cases h2 : k₂ ∈ ({0, 1, 6} : Finset (Fin 12))
      · obtain ⟨_, _, hnz1⟩ := hz_nz k₁ h1
        have hz : PG k₁ 2 = c * PG k₂ 2 := by simpa [PG] using congrFun heq 2
        rw [hz_zero k₂ h2, mul_zero] at hz; exact hnz1 hz
      · obtain ⟨j₁, rfl, _⟩ := hz_nz k₁ h1; obtain ⟨j₂, rfl, _⟩ := hz_nz k₂ h2
        exact haff_distinct j₁ j₂ (fun h => hne (congrArg toIdx h)) ⟨c, hc, heq⟩
  · intro x y hQx hFx; obtain ⟨j, hj⟩ := hAll x y hQx hFx; obtain ⟨c, hc, hPG⟩ := hPG_Z j
    rw [hj] at hPG; exact ⟨toIdx j, c, hc, hPG⟩
  · intro k hkz
    have hnot : k ∉ ({0, 1, 6} : Finset (Fin 12)) := fun hm => by fin_cases k <;> simp [PG] at hm hkz
    obtain ⟨j, rfl, _⟩ : ∃ j : Fin 9, toIdx j = k ∧ PG k 2 ≠ 0 := by
      fin_cases k <;> simp at hnot
      · exact ⟨0, rfl, by simp [PG]⟩
      · exact ⟨1, rfl, by simp [PG, CanonicalCharts.γ, hq0_w.1]⟩
      · exact ⟨2, rfl, by simp [PG, CanonicalCharts.γ, hq1_nz]⟩
      · exact ⟨3, rfl, by simp [PG, CanonicalCharts.γ, hq2_w.1]⟩
      · exact ⟨4, rfl, by simp [PG]⟩
      · exact ⟨5, rfl, by simp [PG]⟩
      · exact ⟨6, rfl, by simp [PG]⟩
      · exact ⟨7, rfl, by simp [PG]⟩
      · exact ⟨8, rfl, by simp [PG]⟩
    obtain ⟨c, hc, hPG⟩ := hPG_Z j
    have hx : PG (toIdx j) 0 / PG (toIdx j) 2 = (Z j).1 := by rw [hPG]; simp [mul_div_cancel_left₀ _ hc]
    have hy : PG (toIdx j) 1 / PG (toIdx j) 2 = (Z j).2 := by rw [hPG]; simp [mul_div_cancel_left₀ _ hc]
    dsimp only; rw [hx, hy]; exact ⟨hUnram j (Z j).1 (hQ_Z j), hSimple j⟩
  · intro _; exact ⟨hk_ne.1, 0, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PG]⟩
  · intro _; exact ⟨hk_ne.2.1, 1, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PG]⟩
  · intro _; exact ⟨hk_ne.2.2, 6, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PG]⟩

set_option maxHeartbeats 1200000 in
lemma certify_F_add_zeros {C : CanonicalCharts} (B : AbelBranchSetup C) : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * B.δ), ∀ tB ∈ B.GoodB2 tA,
    ExactSimpleCubicZeros (F_add C tA tB)
      ![C.γ 0 (tA 0), C.γ 1 (tA 1), C.γ 2 (tA 2),
        C.γ 0 (tB 0), C.γ 1 (tB 1), C.γ 2 (tB 2),
        ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
        ![(B.S_pt tA tB 0).1, (B.S_pt tA tB 0).2, 1],
        ![(B.S_pt tA tB 1).1, (B.S_pt tA tB 1).2, 1],
        ![(B.S_pt tA tB 2).1, (B.S_pt tA tB 2).2, 1] ] ∧
    (tA 0 ≠ 0 → tA 1 ≠ 0 → (tA 0 / C.w₀ (tA 0)) ≠ (1 / tA 1) →
      let F := F_add C tA tB
      let ZF : Fin 11 → ℂ × ℂ :=
        ![C.aff 0 (tA 0), C.aff 1 (tA 1), C.aff 2 (tA 2),
          C.aff 0 (tB 0), C.aff 1 (tB 1), C.aff 2 (tB 2),
          (1, 0), (5 / 2, 3 / 2), B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2]
      (∀ j, qfPoly (ZF j).1 (ZF j).2 1 = 0) ∧
      (∀ j, evalV3 F (ZF j).1 (ZF j).2 1 = 0) ∧
      (∀ j, qfDx (ZF j).1 (ZF j).2 1 ≠ 0) ∧
      (∀ j, evalV3Dy F (ZF j).1 (ZF j).2 1 -
        evalV3Dx F (ZF j).1 (ZF j).2 1 * (qfDy (ZF j).1 (ZF j).2 1 / qfDx (ZF j).1 (ZF j).2 1) ≠ 0) ∧
      Function.Injective (fun j => (ZF j).2) ∧
      (∀ x y, qfPoly x y 1 = 0 → evalV3 F x y 1 = 0 → ∃ j, ZF j = (x, y)) ∧
      (∀ j x, qfPoly x (ZF j).2 1 = 0 → qfDx x (ZF j).2 1 ≠ 0) ∧
      evalV3 F 1 0 0 ≠ 0 ∧ evalV3 F 0 1 0 ≠ 0 ∧
      (evalV3 F 1 1 0 = 0 ∧ evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0)) := by
  intro tA htA tB htB
  let y0f : ℂ → ℂ := fun t => t / C.w₀ t
  let y1f : ℂ → ℂ := fun t => 1 / t
  let y2f : ℂ → ℂ := fun t => (1 + t) / C.w₂ t
  set F := F_add C tA tB
  have htA_r : ∀ j, tA j ∈ Metric.ball 0 C.r₀ := fun j => by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_le_pi_norm tA j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htA) B.h2δ_le_r0)
  have htB_r : ∀ j, tB j ∈ Metric.ball 0 C.r₀ := fun j => by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_le_pi_norm tB j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htB.1) B.h2δ_le_r0)
  obtain ⟨_, hFA, _, hFB, hF_P2, hF_P3, hF_P6⟩ := F_add_props C htA_r htB_r (B.hF_det_ne tA htA tB htB.1)
  have hS0_b := B.hS_props tA htA tB htB.1 0
  have hS1_b := B.hS_props tA htA tB htB.1 1
  have hS2_b := B.hS_props tA htA tB htB.1 2
  have hD_ne : cubicDetPoly F ≠ 0 := fun h0 => B.hDF_ne tA htA tB htB.1 (by rw [h0, Polynomial.eval_zero])
  have hb0_nz : tB 0 ≠ 0 := htB.2.1
  have hb1_nz : tB 1 ≠ 0 := htB.2.2.1
  have hb01_ne : y0f (tB 0) ≠ y1f (tB 1) := htB.2.2.2.1
  have ha2b2_ne : y2f (tB 2) ≠ y2f (tA 2) := htB.2.2.2.2.2.2.1
  have hb0_w := C.hw0_nz (tB 0) (htB_r 0) hb0_nz
  have ha2_w := C.hw2_nz (tA 2) (htA_r 2)
  have hb2_w := C.hw2_nz (tB 2) (htB_r 2)
  have hb1_big : 100 ≤ ‖y1f (tB 1)‖ := by
    dsimp [y1f]; rw [norm_div, norm_one]
    have hle : ‖tB 1‖ < 1 / 200 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htB_r 1) C.hr₀_le
    rw [le_div_iff₀ (norm_pos_iff.mpr hb1_nz)]; linarith
  have hsep := complex_abel_sep6 (y2f (tA 2)) (y2f (tB 2)) (B.S_pt tA tB 0).2 (B.S_pt tA tB 1).2 (B.S_pt tA tB 2).2
    ha2_w.2.1 hb2_w.2.1 hS0_b.2.2.1 hS1_b.2.2.1 hS2_b.2.2.1
  have hne_big : ∀ a b : ℂ, 100 ≤ ‖a‖ → ‖b‖ < 5 → a ≠ b := fun a b ha hb h => by rw [h] at ha; linarith
  have hhomQ : ∀ (c x y z : ℂ), qfPoly (c * x) (c * y) (c * z) = c ^ 4 * qfPoly x y z := fun _ _ _ _ => by unfold qfPoly; ring
  have hQ_aff0 : ∀ t ∈ Metric.ball 0 C.r₀, t ≠ 0 → qfPoly (C.aff 0 t).1 (C.aff 0 t).2 1 = 0 := fun t ht htnz => by
    have hw := (C.hw0_nz t ht htnz).1
    have h := hhomQ (C.w₀ t)⁻¹ 1 t (C.w₀ t); rw [(C.hw0_on t ht).1, mul_zero] at h
    have h1 : (C.w₀ t)⁻¹ * 1 = 1 / C.w₀ t := by field_simp [hw]
    have h2 : (C.w₀ t)⁻¹ * t = t / C.w₀ t := by field_simp [hw]
    have h3 : (C.w₀ t)⁻¹ * C.w₀ t = 1 := inv_mul_cancel₀ hw
    dsimp [CanonicalCharts.aff]; rwa [h1, h2, h3] at h
  have hQ_aff1 : ∀ t ∈ Metric.ball 0 C.r₀, t ≠ 0 → qfPoly (C.aff 1 t).1 (C.aff 1 t).2 1 = 0 := fun t ht htnz => by
    have h := hhomQ t⁻¹ (C.w₁ t) 1 t; rw [(C.hw1_on t ht).1, mul_zero] at h
    have h1 : t⁻¹ * C.w₁ t = C.w₁ t / t := by field_simp [htnz]
    have h2 : t⁻¹ * 1 = 1 / t := by field_simp [htnz]
    have h3 : t⁻¹ * t = 1 := inv_mul_cancel₀ htnz
    dsimp [CanonicalCharts.aff]; rwa [h1, h2, h3] at h
  have hQ_aff2 : ∀ t ∈ Metric.ball 0 C.r₀, qfPoly (C.aff 2 t).1 (C.aff 2 t).2 1 = 0 := fun t ht => by
    have hw := (C.hw2_nz t ht).1
    have h := hhomQ (C.w₂ t)⁻¹ 1 (1 + t) (C.w₂ t); rw [(C.hw2_on t ht).1, mul_zero] at h
    have h1 : (C.w₂ t)⁻¹ * 1 = 1 / C.w₂ t := by field_simp [hw]
    have h2 : (C.w₂ t)⁻¹ * (1 + t) = (1 + t) / C.w₂ t := by field_simp [hw]
    have h3 : (C.w₂ t)⁻¹ * C.w₂ t = 1 := inv_mul_cancel₀ hw
    dsimp [CanonicalCharts.aff]; rwa [h1, h2, h3] at h
  have hF_aff : ∀ (j : Fin 3) (t : ℂ), t ∈ Metric.ball 0 C.r₀ → (j = 0 → t ≠ 0) → (j = 1 → t ≠ 0) →
      evalV3 F (C.γ j t 0) (C.γ j t 1) (C.γ j t 2) = 0 → evalV3 F (C.aff j t).1 (C.aff j t).2 1 = 0 := by
    intro j t ht h0 h1 hFv
    fin_cases j
    · have hw := (C.hw0_nz t ht (h0 rfl)).1
      have h := evalV3_homog F (C.w₀ t)⁻¹ 1 t (C.w₀ t); dsimp [CanonicalCharts.γ] at hFv; rw [hFv, mul_zero] at h
      have ha : (C.w₀ t)⁻¹ * 1 = 1 / C.w₀ t := by field_simp [hw]
      have hb : (C.w₀ t)⁻¹ * t = t / C.w₀ t := by field_simp [hw]
      have hc : (C.w₀ t)⁻¹ * C.w₀ t = 1 := inv_mul_cancel₀ hw
      dsimp [CanonicalCharts.aff]; rwa [ha, hb, hc] at h
    · have htnz := h1 rfl
      have h := evalV3_homog F t⁻¹ (C.w₁ t) 1 t; dsimp [CanonicalCharts.γ] at hFv; rw [hFv, mul_zero] at h
      have ha : t⁻¹ * C.w₁ t = C.w₁ t / t := by field_simp [htnz]
      have hb : t⁻¹ * 1 = 1 / t := by field_simp [htnz]
      have hc : t⁻¹ * t = 1 := inv_mul_cancel₀ htnz
      dsimp [CanonicalCharts.aff]; rwa [ha, hb, hc] at h
    · have hw := (C.hw2_nz t ht).1
      have h := evalV3_homog F (C.w₂ t)⁻¹ 1 (1 + t) (C.w₂ t); dsimp [CanonicalCharts.γ] at hFv; rw [hFv, mul_zero] at h
      have ha : (C.w₂ t)⁻¹ * 1 = 1 / C.w₂ t := by field_simp [hw]
      have hb : (C.w₂ t)⁻¹ * (1 + t) = (1 + t) / C.w₂ t := by field_simp [hw]
      have hc : (C.w₂ t)⁻¹ * C.w₂ t = 1 := inv_mul_cancel₀ hw
      dsimp [CanonicalCharts.aff]; rwa [ha, hb, hc] at h
  let PF : Fin 12 → (Fin 3 → ℂ) :=
    ![C.γ 0 (tA 0), C.γ 1 (tA 1), C.γ 2 (tA 2),
      C.γ 0 (tB 0), C.γ 1 (tB 1), C.γ 2 (tB 2),
      ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
      ![(B.S_pt tA tB 0).1, (B.S_pt tA tB 0).2, 1],
      ![(B.S_pt tA tB 1).1, (B.S_pt tA tB 1).2, 1],
      ![(B.S_pt tA tB 2).1, (B.S_pt tA tB 2).2, 1] ]
  have hPF_basic : (∀ k, PF k 0 ≠ 0 ∨ PF k 1 ≠ 0 ∨ PF k 2 ≠ 0) ∧
      (∀ k, qfPoly (PF k 0) (PF k 1) (PF k 2) = 0) ∧
      (∀ k, evalV3 F (PF k 0) (PF k 1) (PF k 2) = 0) := by
    refine ⟨fun k => by fin_cases k <;> simp [PF, CanonicalCharts.γ], fun k => ?_, fun k => ?_⟩
    · fin_cases k <;> dsimp [PF, CanonicalCharts.γ]
      · exact (C.hw0_on (tA 0) (htA_r 0)).1
      · exact (C.hw1_on (tA 1) (htA_r 1)).1
      · exact (C.hw2_on (tA 2) (htA_r 2)).1
      · exact (C.hw0_on (tB 0) (htB_r 0)).1
      · exact (C.hw1_on (tB 1) (htB_r 1)).1
      · exact (C.hw2_on (tB 2) (htB_r 2)).1
      · norm_num [qfPoly]
      · norm_num [qfPoly]
      · norm_num [qfPoly]
      · exact hS0_b.1
      · exact hS1_b.1
      · exact hS2_b.1
    · fin_cases k <;> dsimp [PF]
      · exact hFA 0
      · exact hFA 1
      · exact hFA 2
      · exact hFB 0
      · exact hFB 1
      · exact hFB 2
      · exact hF_P2
      · exact hF_P3
      · exact hF_P6
      · exact hS0_b.2.1
      · exact hS1_b.2.1
      · exact hS2_b.2.1
  -- Generic builder: given affine list Z : Fin m → ℂ × ℂ, embedding toIdx : Fin m → Fin 12,
  -- infinite-index set InfSet : Finset (Fin 12), and the Bézout completeness output, assemble ExactSimpleCubicZeros!
  have hbuild_exact : ∀ {m : ℕ} (Z : Fin m → ℂ × ℂ) (toIdx : Fin m → Fin 12) (InfSet : Finset (Fin 12)),
      (cubicDetPoly F).natDegree = m →
      (∀ j, qfPoly (Z j).1 (Z j).2 1 = 0) →
      (∀ j, ∃ c : ℂ, c ≠ 0 ∧ PF (toIdx j) = c • ![(Z j).1, (Z j).2, 1]) →
      Function.Injective Z →
      (∀ k ∈ InfSet, PF k 2 = 0) →
      (∀ k ∉ InfSet, ∃ j : Fin m, toIdx j = k ∧ PF k 2 ≠ 0) →
      (∀ k₁ ∈ InfSet, ∀ k₂ ∈ InfSet, k₁ ≠ k₂ → ¬ ∃ c : ℂ, c ≠ 0 ∧ PF k₁ = c • PF k₂) →
      (∀ x y : ℂ, qfPoly x y 1 = 0 → evalV3 F x y 1 = 0 → ∃ j, Z j = (x, y)) →
      (∀ j : Fin m, evalV3Dy F (Z j).1 (Z j).2 1 -
        evalV3Dx F (Z j).1 (Z j).2 1 * (qfDy (Z j).1 (Z j).2 1 / qfDx (Z j).1 (Z j).2 1) ≠ 0) →
      (∀ j x, qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0) →
      (evalV3 F 1 0 0 = 0 → evalV3Dy F 1 0 0 ≠ 0 ∧ ∃ k : Fin 12, ∃ c : ℂ, c ≠ 0 ∧ PF k = c • ![1, 0, 0]) →
      (evalV3 F 0 1 0 = 0 → evalV3Dz F 0 1 0 ≠ 0 ∧ ∃ k : Fin 12, ∃ c : ℂ, c ≠ 0 ∧ PF k = c • ![0, 1, 0]) →
      (evalV3 F 1 1 0 = 0 → evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 ∧ ∃ k : Fin 12, ∃ c : ℂ, c ≠ 0 ∧ PF k = c • ![1, 1, 0]) →
      ExactSimpleCubicZeros F PF := by
    intro m Z toIdx InfSet _ hQZ hPFZ hInjZ hInf0 hAff_cov hInf_dist hAll hSimp hUnram hI0 hI1 hI2
    refine ⟨hD_ne, hPF_basic.1, hPF_basic.2.1, hPF_basic.2.2, ?_, ?_, ?_, hI0, hI1, hI2⟩
    · intro k₁ k₂ hne ⟨c, hc, heq⟩
      by_cases h1 : k₁ ∈ InfSet
      · by_cases h2 : k₂ ∈ InfSet
        · exact hInf_dist k₁ h1 k₂ h2 hne ⟨c, hc, heq⟩
        · obtain ⟨_, _, hnz2⟩ := hAff_cov k₂ h2
          have hz := congrFun heq 2; rw [hInf0 k₁ h1] at hz; simp at hz
          rcases hz with rfl | h0; exact hc rfl; exact hnz2 h0
      · by_cases h2 : k₂ ∈ InfSet
        · obtain ⟨_, _, hnz1⟩ := hAff_cov k₁ h1
          have hz := congrFun heq 2; simp only [Pi.smul_apply, smul_eq_mul] at hz
          rw [hInf0 k₂ h2, mul_zero] at hz; exact hnz1 hz
        · obtain ⟨j₁, rfl, _⟩ := hAff_cov k₁ h1; obtain ⟨j₂, rfl, _⟩ := hAff_cov k₂ h2
          obtain ⟨c1, hc1, hp1⟩ := hPFZ j₁; obtain ⟨c2, hc2, hp2⟩ := hPFZ j₂
          rw [hp1, hp2, smul_smul] at heq
          have hz : c1 * 1 = c * c2 * 1 := congrFun heq 2
          have hcc : c1 = c * c2 := by linear_combination hz
          have hx : c1 * (Z j₁).1 = c * c2 * (Z j₂).1 := congrFun heq 0
          have hy : c1 * (Z j₁).2 = c * c2 * (Z j₂).2 := congrFun heq 1
          rw [hcc] at hx hy
          have hZj : Z j₁ = Z j₂ := Prod.ext (mul_left_cancel₀ (mul_ne_zero hc hc2) hx)
            (mul_left_cancel₀ (mul_ne_zero hc hc2) hy)
          exact hne (congrArg toIdx (hInjZ hZj))
    · intro x y hQx hFx
      obtain ⟨j, hj⟩ := hAll x y hQx hFx; obtain ⟨c, hc, hPF⟩ := hPFZ j
      rw [hj] at hPF; exact ⟨toIdx j, c, hc, hPF⟩
    · intro k hkz
      have hnot : k ∉ InfSet := fun hm => hkz (hInf0 k hm)
      obtain ⟨j, rfl, _⟩ := hAff_cov k hnot
      obtain ⟨c, hc, hPF⟩ := hPFZ j
      have hx : PF (toIdx j) 0 / PF (toIdx j) 2 = (Z j).1 := by rw [hPF]; simp [mul_div_cancel_left₀ _ hc]
      have hy : PF (toIdx j) 1 / PF (toIdx j) 2 = (Z j).2 := by rw [hPF]; simp [mul_div_cancel_left₀ _ hc]
      dsimp only; rw [hx, hy]; exact ⟨hUnram j (Z j).1 (hQZ j), hSimp j⟩
  -- Helper: prove the 9 core affine points (A2, B0, B1, B2, P3, P6, S0, S1, S2) have pairwise distinct y!
  have hcore9_y : ∀ (i j : Fin 9), i < j →
      ((![C.aff 2 (tA 2), C.aff 0 (tB 0), C.aff 1 (tB 1), C.aff 2 (tB 2), (1, 0), (5 / 2, 3 / 2),
        B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2] : Fin 9 → ℂ × ℂ) i).2 ≠
      ((![C.aff 2 (tA 2), C.aff 0 (tB 0), C.aff 1 (tB 1), C.aff 2 (tB 2), (1, 0), (5 / 2, 3 / 2),
        B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2] : Fin 9 → ℂ × ℂ) j).2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp [CanonicalCharts.aff]
    · exact (hne_big _ _ hb0_w.2 hsep.1.1).symm
    · exact (hne_big _ _ hb1_big hsep.1.1).symm
    · exact ha2b2_ne.symm
    · exact hsep.2.1
    · exact hsep.2.2.1
    · exact hsep.2.2.2.1
    · exact hsep.2.2.2.2.1
    · exact hsep.2.2.2.2.2.1
    · exact hb01_ne
    · exact hne_big _ _ hb0_w.2 hsep.1.2.1
    · exact hne_big _ _ hb0_w.2 hsep.1.2.2.1
    · exact hne_big _ _ hb0_w.2 hsep.1.2.2.2.1
    · exact hne_big _ _ hb0_w.2 hsep.1.2.2.2.2.1
    · exact hne_big _ _ hb0_w.2 hsep.1.2.2.2.2.2.1
    · exact hne_big _ _ hb0_w.2 hsep.1.2.2.2.2.2.2
    · exact hne_big _ _ hb1_big hsep.1.2.1
    · exact hne_big _ _ hb1_big hsep.1.2.2.1
    · exact hne_big _ _ hb1_big hsep.1.2.2.2.1
    · exact hne_big _ _ hb1_big hsep.1.2.2.2.2.1
    · exact hne_big _ _ hb1_big hsep.1.2.2.2.2.2.1
    · exact hne_big _ _ hb1_big hsep.1.2.2.2.2.2.2
    · exact hsep.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hsep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Split into the 4 cases of (tA 0 = 0, tA 1 = 0)!
  by_cases ha0 : tA 0 = 0
  · by_cases ha1 : tA 1 = 0
    · -- Case (0, 0): m = 9, InfSet = {0, 1, 6}
      have hF_P0 : evalV3 F 1 0 0 = 0 := by simpa [ha0, CanonicalCharts.γ, C.hw0_0] using hFA 0
      have hF_P1 : evalV3 F 0 1 0 = 0 := by simpa [ha1, CanonicalCharts.γ, C.hw1_0] using hFA 1
      have hdeg_le : (cubicDetPoly F).natDegree ≤ 9 := by
        have h := cubicDetPoly_natDegree_le F
        simp only [hF_P0, hF_P1, hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at h
        split_ifs at h <;> omega
      let Z : Fin 9 → ℂ × ℂ :=
        ![C.aff 2 (tA 2), C.aff 0 (tB 0), C.aff 1 (tB 1), C.aff 2 (tB 2), (1, 0), (5 / 2, 3 / 2),
          B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2]
      let toIdx : Fin 9 → Fin 12 := ![2, 3, 4, 5, 7, 8, 9, 10, 11]
      have hQ_Z : ∀ j, qfPoly (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hQ_aff2 (tA 2) (htA_r 2)
        · exact hQ_aff0 (tB 0) (htB_r 0) hb0_nz
        · exact hQ_aff1 (tB 1) (htB_r 1) hb1_nz
        · exact hQ_aff2 (tB 2) (htB_r 2)
        · norm_num [qfPoly]
        · norm_num [qfPoly]
        · exact hS0_b.1
        · exact hS1_b.1
        · exact hS2_b.1
      have hF_Z : ∀ j, evalV3 F (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hF_aff 2 (tA 2) (htA_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFA 2)
        · exact hF_aff 0 (tB 0) (htB_r 0) (fun _ => hb0_nz) (fun h => absurd h (by decide)) (hFB 0)
        · exact hF_aff 1 (tB 1) (htB_r 1) (fun h => absurd h (by decide)) (fun _ => hb1_nz) (hFB 1)
        · exact hF_aff 2 (tB 2) (htB_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFB 2)
        · exact hF_P3
        · have h := evalV3_homog F (2 : ℂ)⁻¹ 5 3 2; rw [hF_P6, mul_zero] at h; convert h using 1; norm_num
        · exact hS0_b.2.1
        · exact hS1_b.2.1
        · exact hS2_b.2.1
      have hInjY : Function.Injective (fun j => (Z j).2) := fun i j hij => by
        rcases lt_trichotomy i j with h | rfl | h
        · exact absurd hij (hcore9_y i j h)
        · rfl
        · exact absurd hij.symm (hcore9_y j i h)
      have hUnram : ∀ j x, qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0 := fun j => by
        fin_cases j <;> dsimp [Z, CanonicalCharts.aff]
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero ha2_w.2.2
        · exact qfDx_ne_zero_of_large_y hb0_w.2
        · exact qfDx_ne_zero_of_large_y hb1_big
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hb2_w.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.2.2.2.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS0_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS1_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS2_b.2.2.2
      obtain ⟨hdeg_eq, hAll, hSimple⟩ := cubic_zeros_complete_and_simple F Z hD_ne hdeg_le hQ_Z hF_Z hInjY hUnram
      have hdeg_bd := cubicDetPoly_natDegree_le F; rw [hdeg_eq] at hdeg_bd
      simp only [hF_P0, hF_P1, hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at hdeg_bd
      have hk_ne : evalV3Dy F 1 0 0 ≠ 0 ∧ evalV3Dz F 0 1 0 ≠ 0 ∧ evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hdeg_bd <;> split_ifs at hdeg_bd <;> omega
      refine ⟨hbuild_exact Z toIdx {0, 1, 6} hdeg_eq hQ_Z ?_ (fun i j h => hInjY (congrArg Prod.snd h))
        ?p1 ?p2 ?p3 hAll hSimple hUnram ?_ ?_ ?_, fun h => absurd ha0 h⟩
      · intro j; fin_cases j <;> dsimp [PF, toIdx, Z, CanonicalCharts.γ, CanonicalCharts.aff]
        · exact ⟨C.w₂ (tA 2), ha2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha2_w.1, mul_inv_cancel₀ ha2_w.1]⟩
        · exact ⟨C.w₀ (tB 0), hb0_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb0_w.1, mul_inv_cancel₀ hb0_w.1]⟩
        · exact ⟨tB 1, hb1_nz, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb1_nz, mul_inv_cancel₀ hb1_nz]⟩
        · exact ⟨C.w₂ (tB 2), hb2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb2_w.1, mul_inv_cancel₀ hb2_w.1]⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨2, by norm_num, by ext i; fin_cases i <;> simp <;> norm_num⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
      case p1 => intro k hk; fin_cases k <;> simp [PF, CanonicalCharts.γ, ha0, ha1, C.hw0_0] at hk ⊢
      case p2 =>
        intro k hk; fin_cases k <;> simp at hk
        · exact ⟨0, rfl, by simp [PF, CanonicalCharts.γ, ha2_w.1]⟩
        · exact ⟨1, rfl, by simp [PF, CanonicalCharts.γ, hb0_w.1]⟩
        · exact ⟨2, rfl, by simp [PF, CanonicalCharts.γ, hb1_nz]⟩
        · exact ⟨3, rfl, by simp [PF, CanonicalCharts.γ, hb2_w.1]⟩
        · exact ⟨4, rfl, by simp [PF]⟩
        · exact ⟨5, rfl, by simp [PF]⟩
        · exact ⟨6, rfl, by simp [PF]⟩
        · exact ⟨7, rfl, by simp [PF]⟩
        · exact ⟨8, rfl, by simp [PF]⟩
      case p3 =>
        intro k₁ hk₁ k₂ hk₂ hne ⟨c, hc, heq⟩
        fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁ hk₂ hne
        · have := congrFun heq 0; simp [PF, CanonicalCharts.γ, ha0, ha1, C.hw1_0] at this
        · have := congrFun heq 1; simp [PF, CanonicalCharts.γ, ha0] at this; exact hc this.symm
        · have := congrFun heq 1; simp [PF, CanonicalCharts.γ, ha0, ha1] at this
        · have := congrFun heq 0; simp [PF, CanonicalCharts.γ, ha1, C.hw1_0] at this; exact hc this.symm
        · have := congrFun heq 1; simp [PF, CanonicalCharts.γ, ha0] at this
        · have := congrFun heq 0; simp [PF, CanonicalCharts.γ, ha1, C.hw1_0] at this
      · intro _; exact ⟨hk_ne.1, 0, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF, CanonicalCharts.γ, ha0, C.hw0_0]⟩
      · intro _; exact ⟨hk_ne.2.1, 1, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF, CanonicalCharts.γ, ha1, C.hw1_0]⟩
      · intro _; exact ⟨hk_ne.2.2, 6, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF]⟩
    · -- Case (0, ≠0): m = 10, InfSet = {0, 6}
      have hF_P0 : evalV3 F 1 0 0 = 0 := by simpa [ha0, CanonicalCharts.γ, C.hw0_0] using hFA 0
      have ha1_big : 100 ≤ ‖y1f (tA 1)‖ := by
        dsimp [y1f]; rw [norm_div, norm_one]
        have hle : ‖tA 1‖ < 1 / 200 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htA_r 1) C.hr₀_le
        rw [le_div_iff₀ (norm_pos_iff.mpr ha1)]; linarith
      have hdeg_le : (cubicDetPoly F).natDegree ≤ 10 := by
        have h := cubicDetPoly_natDegree_le F
        simp only [hF_P0, hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at h
        split_ifs at h <;> omega
      let Z : Fin 10 → ℂ × ℂ :=
        ![C.aff 1 (tA 1), C.aff 2 (tA 2), C.aff 0 (tB 0), C.aff 1 (tB 1), C.aff 2 (tB 2),
          (1, 0), (5 / 2, 3 / 2), B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2]
      let toIdx : Fin 10 → Fin 12 := ![1, 2, 3, 4, 5, 7, 8, 9, 10, 11]
      have hQ_Z : ∀ j, qfPoly (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hQ_aff1 (tA 1) (htA_r 1) ha1
        · exact hQ_aff2 (tA 2) (htA_r 2)
        · exact hQ_aff0 (tB 0) (htB_r 0) hb0_nz
        · exact hQ_aff1 (tB 1) (htB_r 1) hb1_nz
        · exact hQ_aff2 (tB 2) (htB_r 2)
        · norm_num [qfPoly]
        · norm_num [qfPoly]
        · exact hS0_b.1
        · exact hS1_b.1
        · exact hS2_b.1
      have hF_Z : ∀ j, evalV3 F (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hF_aff 1 (tA 1) (htA_r 1) (fun h => absurd h (by decide)) (fun _ => ha1) (hFA 1)
        · exact hF_aff 2 (tA 2) (htA_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFA 2)
        · exact hF_aff 0 (tB 0) (htB_r 0) (fun _ => hb0_nz) (fun h => absurd h (by decide)) (hFB 0)
        · exact hF_aff 1 (tB 1) (htB_r 1) (fun h => absurd h (by decide)) (fun _ => hb1_nz) (hFB 1)
        · exact hF_aff 2 (tB 2) (htB_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFB 2)
        · exact hF_P3
        · have h := evalV3_homog F (2 : ℂ)⁻¹ 5 3 2; rw [hF_P6, mul_zero] at h; convert h using 1; norm_num
        · exact hS0_b.2.1
        · exact hS1_b.2.1
        · exact hS2_b.2.1
      have hne_a1 : ∀ k : Fin 9, (Z 0).2 ≠ (Z k.succ).2 := fun k => by
        fin_cases k <;> dsimp [Z, CanonicalCharts.aff]
        · exact hne_big _ _ ha1_big hsep.1.1
        · exact (htB.2.2.2.2.2.1 ha1).1.symm
        · exact (htB.2.2.2.2.2.1 ha1).2.symm
        · exact hne_big _ _ ha1_big hsep.1.2.1
        · exact hne_big _ _ ha1_big hsep.1.2.2.1
        · exact hne_big _ _ ha1_big hsep.1.2.2.2.1
        · exact hne_big _ _ ha1_big hsep.1.2.2.2.2.1
        · exact hne_big _ _ ha1_big hsep.1.2.2.2.2.2.1
        · exact hne_big _ _ ha1_big hsep.1.2.2.2.2.2.2
      have hInjY : Function.Injective (fun j => (Z j).2) := by
        intro i j hij
        refine Fin.cases (fun hij => ?_) (fun i' hij => ?_) i hij
        · refine Fin.cases (fun _ => rfl) (fun j' hij => absurd hij (hne_a1 j')) j hij
        · refine Fin.cases (fun hij => absurd hij.symm (hne_a1 i')) (fun j' hij => ?_) j hij
          congr 1
          rcases lt_trichotomy i' j' with h | rfl | h
          · exact absurd hij (hcore9_y i' j' h)
          · rfl
          · exact absurd hij.symm (hcore9_y j' i' h)
      have hUnram : ∀ j x, qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0 := fun j => by
        fin_cases j <;> dsimp [Z, CanonicalCharts.aff]
        · exact qfDx_ne_zero_of_large_y ha1_big
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero ha2_w.2.2
        · exact qfDx_ne_zero_of_large_y hb0_w.2
        · exact qfDx_ne_zero_of_large_y hb1_big
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hb2_w.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.2.2.2.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS0_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS1_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS2_b.2.2.2
      obtain ⟨hdeg_eq, hAll, hSimple⟩ := cubic_zeros_complete_and_simple F Z hD_ne hdeg_le hQ_Z hF_Z hInjY hUnram
      have hdeg_bd := cubicDetPoly_natDegree_le F; rw [hdeg_eq] at hdeg_bd
      simp only [hF_P0, hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at hdeg_bd
      have hk_ne : evalV3Dy F 1 0 0 ≠ 0 ∧ evalV3 F 0 1 0 ≠ 0 ∧ evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hdeg_bd <;> split_ifs at hdeg_bd <;> omega
      refine ⟨hbuild_exact Z toIdx {0, 6} hdeg_eq hQ_Z ?_ (fun i j h => hInjY (congrArg Prod.snd h))
        ?q1 ?q2 ?q3 hAll hSimple hUnram ?_ ?_ ?_, fun h => absurd ha0 h⟩
      · intro j; fin_cases j <;> dsimp [PF, toIdx, Z, CanonicalCharts.γ, CanonicalCharts.aff]
        · exact ⟨tA 1, ha1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha1, mul_inv_cancel₀ ha1]⟩
        · exact ⟨C.w₂ (tA 2), ha2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha2_w.1, mul_inv_cancel₀ ha2_w.1]⟩
        · exact ⟨C.w₀ (tB 0), hb0_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb0_w.1, mul_inv_cancel₀ hb0_w.1]⟩
        · exact ⟨tB 1, hb1_nz, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb1_nz, mul_inv_cancel₀ hb1_nz]⟩
        · exact ⟨C.w₂ (tB 2), hb2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb2_w.1, mul_inv_cancel₀ hb2_w.1]⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨2, by norm_num, by ext i; fin_cases i <;> simp <;> norm_num⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
      case q1 => intro k hk; fin_cases k <;> simp [PF, CanonicalCharts.γ, ha0, C.hw0_0] at hk ⊢
      case q2 =>
        intro k hk; fin_cases k <;> simp at hk
        · exact ⟨0, rfl, by simp [PF, CanonicalCharts.γ, ha1]⟩
        · exact ⟨1, rfl, by simp [PF, CanonicalCharts.γ, ha2_w.1]⟩
        · exact ⟨2, rfl, by simp [PF, CanonicalCharts.γ, hb0_w.1]⟩
        · exact ⟨3, rfl, by simp [PF, CanonicalCharts.γ, hb1_nz]⟩
        · exact ⟨4, rfl, by simp [PF, CanonicalCharts.γ, hb2_w.1]⟩
        · exact ⟨5, rfl, by simp [PF]⟩
        · exact ⟨6, rfl, by simp [PF]⟩
        · exact ⟨7, rfl, by simp [PF]⟩
        · exact ⟨8, rfl, by simp [PF]⟩
        · exact ⟨9, rfl, by simp [PF]⟩
      case q3 =>
        intro k₁ hk₁ k₂ hk₂ hne ⟨c, hc, heq⟩
        fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁ hk₂ hne
        · have := congrFun heq 1; simp [PF, CanonicalCharts.γ, ha0] at this; exact hc this.symm
        · have := congrFun heq 1; simp [PF, CanonicalCharts.γ, ha0] at this
      · intro _; exact ⟨hk_ne.1, 0, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF, CanonicalCharts.γ, ha0, C.hw0_0]⟩
      · intro h0; exact absurd h0 hk_ne.2.1
      · intro _; exact ⟨hk_ne.2.2, 6, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF]⟩
  · by_cases ha1 : tA 1 = 0
    · -- Case (≠0, 0): m = 10, InfSet = {1, 6}
      have hF_P1 : evalV3 F 0 1 0 = 0 := by simpa [ha1, CanonicalCharts.γ, C.hw1_0] using hFA 1
      have ha0_w := C.hw0_nz (tA 0) (htA_r 0) ha0
      have hdeg_le : (cubicDetPoly F).natDegree ≤ 10 := by
        have h := cubicDetPoly_natDegree_le F
        simp only [hF_P1, hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at h
        split_ifs at h <;> omega
      let Z : Fin 10 → ℂ × ℂ :=
        ![C.aff 0 (tA 0), C.aff 2 (tA 2), C.aff 0 (tB 0), C.aff 1 (tB 1), C.aff 2 (tB 2),
          (1, 0), (5 / 2, 3 / 2), B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2]
      let toIdx : Fin 10 → Fin 12 := ![0, 2, 3, 4, 5, 7, 8, 9, 10, 11]
      have hQ_Z : ∀ j, qfPoly (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hQ_aff0 (tA 0) (htA_r 0) ha0
        · exact hQ_aff2 (tA 2) (htA_r 2)
        · exact hQ_aff0 (tB 0) (htB_r 0) hb0_nz
        · exact hQ_aff1 (tB 1) (htB_r 1) hb1_nz
        · exact hQ_aff2 (tB 2) (htB_r 2)
        · norm_num [qfPoly]
        · norm_num [qfPoly]
        · exact hS0_b.1
        · exact hS1_b.1
        · exact hS2_b.1
      have hF_Z : ∀ j, evalV3 F (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hF_aff 0 (tA 0) (htA_r 0) (fun _ => ha0) (fun h => absurd h (by decide)) (hFA 0)
        · exact hF_aff 2 (tA 2) (htA_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFA 2)
        · exact hF_aff 0 (tB 0) (htB_r 0) (fun _ => hb0_nz) (fun h => absurd h (by decide)) (hFB 0)
        · exact hF_aff 1 (tB 1) (htB_r 1) (fun h => absurd h (by decide)) (fun _ => hb1_nz) (hFB 1)
        · exact hF_aff 2 (tB 2) (htB_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFB 2)
        · exact hF_P3
        · have h := evalV3_homog F (2 : ℂ)⁻¹ 5 3 2; rw [hF_P6, mul_zero] at h; convert h using 1; norm_num
        · exact hS0_b.2.1
        · exact hS1_b.2.1
        · exact hS2_b.2.1
      have hne_a0 : ∀ k : Fin 9, (Z 0).2 ≠ (Z k.succ).2 := fun k => by
        fin_cases k <;> dsimp [Z, CanonicalCharts.aff]
        · exact hne_big _ _ ha0_w.2 hsep.1.1
        · exact (htB.2.2.2.2.1 ha0).1.symm
        · exact (htB.2.2.2.2.1 ha0).2.symm
        · exact hne_big _ _ ha0_w.2 hsep.1.2.1
        · exact hne_big _ _ ha0_w.2 hsep.1.2.2.1
        · exact hne_big _ _ ha0_w.2 hsep.1.2.2.2.1
        · exact hne_big _ _ ha0_w.2 hsep.1.2.2.2.2.1
        · exact hne_big _ _ ha0_w.2 hsep.1.2.2.2.2.2.1
        · exact hne_big _ _ ha0_w.2 hsep.1.2.2.2.2.2.2
      have hInjY : Function.Injective (fun j => (Z j).2) := by
        intro i j hij
        refine Fin.cases (fun hij => ?_) (fun i' hij => ?_) i hij
        · refine Fin.cases (fun _ => rfl) (fun j' hij => absurd hij (hne_a0 j')) j hij
        · refine Fin.cases (fun hij => absurd hij.symm (hne_a0 i')) (fun j' hij => ?_) j hij
          congr 1
          rcases lt_trichotomy i' j' with h | rfl | h
          · exact absurd hij (hcore9_y i' j' h)
          · rfl
          · exact absurd hij.symm (hcore9_y j' i' h)
      have hUnram : ∀ j x, qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0 := fun j => by
        fin_cases j <;> dsimp [Z, CanonicalCharts.aff]
        · exact qfDx_ne_zero_of_large_y ha0_w.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero ha2_w.2.2
        · exact qfDx_ne_zero_of_large_y hb0_w.2
        · exact qfDx_ne_zero_of_large_y hb1_big
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hb2_w.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.2.2.2.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS0_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS1_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS2_b.2.2.2
      obtain ⟨hdeg_eq, hAll, hSimple⟩ := cubic_zeros_complete_and_simple F Z hD_ne hdeg_le hQ_Z hF_Z hInjY hUnram
      have hdeg_bd := cubicDetPoly_natDegree_le F; rw [hdeg_eq] at hdeg_bd
      simp only [hF_P1, hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at hdeg_bd
      have hk_ne : evalV3 F 1 0 0 ≠ 0 ∧ evalV3Dz F 0 1 0 ≠ 0 ∧ evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 := by
        refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hdeg_bd <;> split_ifs at hdeg_bd <;> omega
      refine ⟨hbuild_exact Z toIdx {1, 6} hdeg_eq hQ_Z ?_ (fun i j h => hInjY (congrArg Prod.snd h))
        ?r1 ?r2 ?r3 hAll hSimple hUnram ?_ ?_ ?_, fun _ h => absurd ha1 h⟩
      · intro j; fin_cases j <;> dsimp [PF, toIdx, Z, CanonicalCharts.γ, CanonicalCharts.aff]
        · exact ⟨C.w₀ (tA 0), ha0_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha0_w.1, mul_inv_cancel₀ ha0_w.1]⟩
        · exact ⟨C.w₂ (tA 2), ha2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha2_w.1, mul_inv_cancel₀ ha2_w.1]⟩
        · exact ⟨C.w₀ (tB 0), hb0_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb0_w.1, mul_inv_cancel₀ hb0_w.1]⟩
        · exact ⟨tB 1, hb1_nz, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb1_nz, mul_inv_cancel₀ hb1_nz]⟩
        · exact ⟨C.w₂ (tB 2), hb2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb2_w.1, mul_inv_cancel₀ hb2_w.1]⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨2, by norm_num, by ext i; fin_cases i <;> simp <;> norm_num⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
      case r1 => intro k hk; fin_cases k <;> simp [PF, CanonicalCharts.γ, ha1] at hk ⊢
      case r2 =>
        intro k hk; fin_cases k <;> simp at hk
        · exact ⟨0, rfl, by simp [PF, CanonicalCharts.γ, ha0_w.1]⟩
        · exact ⟨1, rfl, by simp [PF, CanonicalCharts.γ, ha2_w.1]⟩
        · exact ⟨2, rfl, by simp [PF, CanonicalCharts.γ, hb0_w.1]⟩
        · exact ⟨3, rfl, by simp [PF, CanonicalCharts.γ, hb1_nz]⟩
        · exact ⟨4, rfl, by simp [PF, CanonicalCharts.γ, hb2_w.1]⟩
        · exact ⟨5, rfl, by simp [PF]⟩
        · exact ⟨6, rfl, by simp [PF]⟩
        · exact ⟨7, rfl, by simp [PF]⟩
        · exact ⟨8, rfl, by simp [PF]⟩
        · exact ⟨9, rfl, by simp [PF]⟩
      case r3 =>
        intro k₁ hk₁ k₂ hk₂ hne ⟨c, hc, heq⟩
        fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁ hk₂ hne
        · have := congrFun heq 0; simp [PF, CanonicalCharts.γ, ha1, C.hw1_0] at this; exact hc this.symm
        · have := congrFun heq 0; simp [PF, CanonicalCharts.γ, ha1, C.hw1_0] at this
      · intro h0; exact absurd h0 hk_ne.1
      · intro _; exact ⟨hk_ne.2.1, 1, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF, CanonicalCharts.γ, ha1, C.hw1_0]⟩
      · intro _; exact ⟨hk_ne.2.2, 6, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF]⟩
    · -- Case (≠0, ≠0): m = 11, InfSet = {6}! Split on y0f (tA 0) ≠ y1f (tA 1) vs =!
      have ha0_w := C.hw0_nz (tA 0) (htA_r 0) ha0
      have ha1_big : 100 ≤ ‖y1f (tA 1)‖ := by
        dsimp [y1f]; rw [norm_div, norm_one]
        have hle : ‖tA 1‖ < 1 / 200 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htA_r 1) C.hr₀_le
        rw [le_div_iff₀ (norm_pos_iff.mpr ha1)]; linarith
      have hdeg_le : (cubicDetPoly F).natDegree ≤ 11 := by
        have h := cubicDetPoly_natDegree_le F
        simp only [hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at h
        split_ifs at h <;> omega
      let Z : Fin 11 → ℂ × ℂ :=
        ![C.aff 0 (tA 0), C.aff 1 (tA 1), C.aff 2 (tA 2),
          C.aff 0 (tB 0), C.aff 1 (tB 1), C.aff 2 (tB 2),
          (1, 0), (5 / 2, 3 / 2), B.S_pt tA tB 0, B.S_pt tA tB 1, B.S_pt tA tB 2]
      let toIdx : Fin 11 → Fin 12 := ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11]
      have hQ_Z : ∀ j, qfPoly (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hQ_aff0 (tA 0) (htA_r 0) ha0
        · exact hQ_aff1 (tA 1) (htA_r 1) ha1
        · exact hQ_aff2 (tA 2) (htA_r 2)
        · exact hQ_aff0 (tB 0) (htB_r 0) hb0_nz
        · exact hQ_aff1 (tB 1) (htB_r 1) hb1_nz
        · exact hQ_aff2 (tB 2) (htB_r 2)
        · norm_num [qfPoly]
        · norm_num [qfPoly]
        · exact hS0_b.1
        · exact hS1_b.1
        · exact hS2_b.1
      have hF_Z : ∀ j, evalV3 F (Z j).1 (Z j).2 1 = 0 := fun j => by
        fin_cases j <;> dsimp [Z]
        · exact hF_aff 0 (tA 0) (htA_r 0) (fun _ => ha0) (fun h => absurd h (by decide)) (hFA 0)
        · exact hF_aff 1 (tA 1) (htA_r 1) (fun h => absurd h (by decide)) (fun _ => ha1) (hFA 1)
        · exact hF_aff 2 (tA 2) (htA_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFA 2)
        · exact hF_aff 0 (tB 0) (htB_r 0) (fun _ => hb0_nz) (fun h => absurd h (by decide)) (hFB 0)
        · exact hF_aff 1 (tB 1) (htB_r 1) (fun h => absurd h (by decide)) (fun _ => hb1_nz) (hFB 1)
        · exact hF_aff 2 (tB 2) (htB_r 2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (hFB 2)
        · exact hF_P3
        · have h := evalV3_homog F (2 : ℂ)⁻¹ 5 3 2; rw [hF_P6, mul_zero] at h; convert h using 1; norm_num
        · exact hS0_b.2.1
        · exact hS1_b.2.1
        · exact hS2_b.2.1
      have hUnram : ∀ j x, qfPoly x (Z j).2 1 = 0 → qfDx x (Z j).2 1 ≠ 0 := fun j => by
        fin_cases j <;> dsimp [Z, CanonicalCharts.aff]
        · exact qfDx_ne_zero_of_large_y ha0_w.2
        · exact qfDx_ne_zero_of_large_y ha1_big
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero ha2_w.2.2
        · exact qfDx_ne_zero_of_large_y hb0_w.2
        · exact qfDx_ne_zero_of_large_y hb1_big
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hb2_w.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero qfDiscY_base_ne_zero.2.2.2.1
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS0_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS1_b.2.2.2
        · exact qfDx_ne_zero_of_qfDiscY_ne_zero hS2_b.2.2.2
      have hPFZ : ∀ j : Fin 11, ∃ c : ℂ, c ≠ 0 ∧ PF (toIdx j) = c • ![(Z j).1, (Z j).2, 1] := fun j => by
        fin_cases j <;> dsimp [PF, toIdx, Z, CanonicalCharts.γ, CanonicalCharts.aff]
        · exact ⟨C.w₀ (tA 0), ha0_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha0_w.1, mul_inv_cancel₀ ha0_w.1]⟩
        · exact ⟨tA 1, ha1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha1, mul_inv_cancel₀ ha1]⟩
        · exact ⟨C.w₂ (tA 2), ha2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ ha2_w.1, mul_inv_cancel₀ ha2_w.1]⟩
        · exact ⟨C.w₀ (tB 0), hb0_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb0_w.1, mul_inv_cancel₀ hb0_w.1]⟩
        · exact ⟨tB 1, hb1_nz, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb1_nz, mul_inv_cancel₀ hb1_nz]⟩
        · exact ⟨C.w₂ (tB 2), hb2_w.1, by ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hb2_w.1, mul_inv_cancel₀ hb2_w.1]⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨2, by norm_num, by ext i; fin_cases i <;> simp <;> norm_num⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
        · exact ⟨1, one_ne_zero, by ext i; fin_cases i <;> simp⟩
      have hne_a0_rest : ∀ k : Fin 9, (Z k.succ.succ).2 ≠ (Z 0).2 := fun k => by
        fin_cases k <;> dsimp [Z, CanonicalCharts.aff]
        · exact (hne_big _ _ ha0_w.2 hsep.1.1).symm
        · exact (htB.2.2.2.2.1 ha0).1
        · exact (htB.2.2.2.2.1 ha0).2
        · exact (hne_big _ _ ha0_w.2 hsep.1.2.1).symm
        · exact (hne_big _ _ ha0_w.2 hsep.1.2.2.1).symm
        · exact (hne_big _ _ ha0_w.2 hsep.1.2.2.2.1).symm
        · exact (hne_big _ _ ha0_w.2 hsep.1.2.2.2.2.1).symm
        · exact (hne_big _ _ ha0_w.2 hsep.1.2.2.2.2.2.1).symm
        · exact (hne_big _ _ ha0_w.2 hsep.1.2.2.2.2.2.2).symm
      have hne_a1_rest : ∀ k : Fin 9, (Z k.succ.succ).2 ≠ (Z 1).2 := fun k => by
        fin_cases k <;> dsimp [Z, CanonicalCharts.aff]
        · exact (hne_big _ _ ha1_big hsep.1.1).symm
        · exact (htB.2.2.2.2.2.1 ha1).1
        · exact (htB.2.2.2.2.2.1 ha1).2
        · exact (hne_big _ _ ha1_big hsep.1.2.1).symm
        · exact (hne_big _ _ ha1_big hsep.1.2.2.1).symm
        · exact (hne_big _ _ ha1_big hsep.1.2.2.2.1).symm
        · exact (hne_big _ _ ha1_big hsep.1.2.2.2.2.1).symm
        · exact (hne_big _ _ ha1_big hsep.1.2.2.2.2.2.1).symm
        · exact (hne_big _ _ ha1_big hsep.1.2.2.2.2.2.2).symm
      have hrest_inj : Function.Injective (fun k : Fin 9 => (Z k.succ.succ).2) := fun i j hij => by
        rcases lt_trichotomy i j with h | rfl | h
        · exact absurd hij (hcore9_y i j h)
        · rfl
        · exact absurd hij.symm (hcore9_y j i h)
      have hinf_cov : ∀ k : Fin 12, k ∉ ({6} : Finset (Fin 12)) → ∃ j : Fin 11, toIdx j = k ∧ PF k 2 ≠ 0 := by
        intro k hk; fin_cases k <;> simp at hk
        · exact ⟨0, rfl, by simp [PF, CanonicalCharts.γ, ha0_w.1]⟩
        · exact ⟨1, rfl, by simp [PF, CanonicalCharts.γ, ha1]⟩
        · exact ⟨2, rfl, by simp [PF, CanonicalCharts.γ, ha2_w.1]⟩
        · exact ⟨3, rfl, by simp [PF, CanonicalCharts.γ, hb0_w.1]⟩
        · exact ⟨4, rfl, by simp [PF, CanonicalCharts.γ, hb1_nz]⟩
        · exact ⟨5, rfl, by simp [PF, CanonicalCharts.γ, hb2_w.1]⟩
        · exact ⟨6, rfl, by simp [PF]⟩
        · exact ⟨7, rfl, by simp [PF]⟩
        · exact ⟨8, rfl, by simp [PF]⟩
        · exact ⟨9, rfl, by simp [PF]⟩
        · exact ⟨10, rfl, by simp [PF]⟩
      by_cases ha01 : y0f (tA 0) = y1f (tA 1)
      · -- Subcase y0f (tA 0) = y1f (tA 1): use cubic_zeros_complete_and_simple_pair!
        have hDiffX : (Z 0).1 ≠ (Z 1).1 := by
          intro hxeq
          have h1 : 1 / C.w₀ (tA 0) = C.w₁ (tA 1) / tA 1 := hxeq
          have h2 : tA 0 / C.w₀ (tA 0) = 1 / tA 1 := ha01
          have hprod : (1 : ℂ) = tA 0 * C.w₁ (tA 1) := by
            have ha' : tA 1 = C.w₀ (tA 0) * C.w₁ (tA 1) := by field_simp [ha0_w.1, ha1] at h1; linear_combination h1
            have hb' : tA 0 * tA 1 = C.w₀ (tA 0) := by field_simp [ha0_w.1, ha1] at h2; linear_combination h2
            have hc' : C.w₀ (tA 0) * (1 - tA 0 * C.w₁ (tA 1)) = 0 := by linear_combination -hb' + tA 0 * ha'
            linear_combination (mul_eq_zero.mp hc').resolve_left ha0_w.1
          have hnorm := congrArg norm hprod; rw [norm_one, norm_mul] at hnorm
          have hlt1 : ‖tA 0‖ < 1 / 4 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htA_r 0) (by linarith [C.hr₀_le])
          have hlt2 : ‖C.w₁ (tA 1)‖ < 1 / 4 := C.hw1_small (tA 1) (htA_r 1)
          nlinarith [norm_nonneg (tA 0), norm_nonneg (C.w₁ (tA 1))]
        obtain ⟨hdeg_eq, hAll, hSimple⟩ := cubic_zeros_complete_and_simple_pair F Z hD_ne hdeg_le hQ_Z hF_Z
          ha01 hDiffX hne_a0_rest hrest_inj hUnram
        have hdeg_bd := cubicDetPoly_natDegree_le F; rw [hdeg_eq] at hdeg_bd
        simp only [hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at hdeg_bd
        have hk_ne : evalV3 F 1 0 0 ≠ 0 ∧ evalV3 F 0 1 0 ≠ 0 ∧ evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hdeg_bd <;> split_ifs at hdeg_bd <;> omega
        have hInjZ : Function.Injective Z := by
          intro i j hij
          refine Fin.cases (fun hij => ?_) (fun i1 hij =>
            Fin.cases (fun hij => ?_) (fun i2 hij => ?_) i1 hij) i hij
          · refine Fin.cases (fun _ => rfl) (fun j1 hij =>
              Fin.cases (fun hij => absurd (congrArg Prod.fst hij) hDiffX)
                (fun j2 hij => absurd (congrArg Prod.snd hij).symm (hne_a0_rest j2)) j1 hij) j hij
          · refine Fin.cases (fun hij => absurd (congrArg Prod.fst hij).symm hDiffX) (fun j1 hij =>
              Fin.cases (fun _ => rfl)
                (fun j2 hij => absurd (congrArg Prod.snd hij).symm (hne_a1_rest j2)) j1 hij) j hij
          · refine Fin.cases (fun hij => absurd (congrArg Prod.snd hij) (hne_a0_rest i2)) (fun j1 hij =>
              Fin.cases (fun hij => absurd (congrArg Prod.snd hij) (hne_a1_rest i2))
                (fun j2 hij => congrArg (fun k : Fin 9 => k.succ.succ) (hrest_inj (congrArg Prod.snd hij))) j1 hij) j hij
        refine ⟨hbuild_exact Z toIdx {6} hdeg_eq hQ_Z hPFZ hInjZ
          (fun k hk => by fin_cases k <;> simp [PF] at hk ⊢) hinf_cov
          (fun k₁ hk₁ k₂ hk₂ hne => by simp at hk₁ hk₂; exact absurd (hk₁.trans hk₂.symm) hne)
          hAll hSimple hUnram
          (fun h0 => absurd h0 hk_ne.1) (fun h0 => absurd h0 hk_ne.2.1)
          (fun _ => ⟨hk_ne.2.2, 6, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF]⟩),
          fun _ _ h => absurd ha01 h⟩
      · -- Subcase y0f (tA 0) ≠ y1f (tA 1): m = 11 with ALL 11 y-coordinates distinct!
        have hInjY : Function.Injective (fun j => (Z j).2) := by
          intro i j hij
          refine Fin.cases (fun hij => ?_) (fun i1 hij =>
            Fin.cases (fun hij => ?_) (fun i2 hij => ?_) i1 hij) i hij
          · refine Fin.cases (fun _ => rfl) (fun j1 hij =>
              Fin.cases (fun hij => absurd hij ha01)
                (fun j2 hij => absurd hij.symm (hne_a0_rest j2)) j1 hij) j hij
          · refine Fin.cases (fun hij => absurd hij.symm ha01) (fun j1 hij =>
              Fin.cases (fun _ => rfl)
                (fun j2 hij => absurd hij.symm (hne_a1_rest j2)) j1 hij) j hij
          · refine Fin.cases (fun hij => absurd hij (hne_a0_rest i2)) (fun j1 hij =>
              Fin.cases (fun hij => absurd hij (hne_a1_rest i2))
                (fun j2 hij => congrArg (fun k : Fin 9 => k.succ.succ) (hrest_inj hij)) j1 hij) j hij
        obtain ⟨hdeg_eq, hAll, hSimple⟩ := cubic_zeros_complete_and_simple F Z hD_ne hdeg_le hQ_Z hF_Z hInjY hUnram
        have hdeg_bd := cubicDetPoly_natDegree_le F; rw [hdeg_eq] at hdeg_bd
        simp only [hF_P2, ne_eq, not_true_eq_false, ↓reduceIte] at hdeg_bd
        have hk_ne : evalV3 F 1 0 0 ≠ 0 ∧ evalV3 F 0 1 0 ≠ 0 ∧ evalV3Dx F 1 1 0 + evalV3Dz F 1 1 0 ≠ 0 := by
          refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hdeg_bd <;> split_ifs at hdeg_bd <;> omega
        refine ⟨hbuild_exact Z toIdx {6} hdeg_eq hQ_Z hPFZ (fun i j h => hInjY (congrArg Prod.snd h))
          (fun k hk => by fin_cases k <;> simp [PF] at hk ⊢) hinf_cov
          (fun k₁ hk₁ k₂ hk₂ hne => by simp at hk₁ hk₂; exact absurd (hk₁.trans hk₂.symm) hne)
          hAll hSimple hUnram
          (fun h0 => absurd h0 hk_ne.1) (fun h0 => absurd h0 hk_ne.2.1)
          (fun _ => ⟨hk_ne.2.2, 6, 1, one_ne_zero, by ext i; fin_cases i <;> simp [PF]⟩),
          fun _ _ _ => ⟨hQ_Z, hF_Z, fun j => hUnram j (Z j).1 (hQ_Z j), hSimple, hInjY, hAll, hUnram,
            hk_ne.1, hk_ne.2.1, ⟨hF_P2, hk_ne.2.2⟩⟩⟩

end BdmtvSplitCartan13.Stage3

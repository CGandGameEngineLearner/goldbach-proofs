import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.HeckeCorresp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexExp
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelJacobiBase

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3: Complex Abel-Jacobi Equivariance of `T₂` and `π₇`, Torus Index, and Descent

Proves the 10 exported Stage 3 theorems in `BdmtvSplitCartan13.Stage3`:
1. `T2Endo_complexExp_canon`: `T₂ ∘ complexExp_canon = complexExp_canon ∘ matLinC3 T2diffMatInt`.
2. `pi7Endo_complexExp_canon`: `π₇ ∘ complexExp_canon = complexExp_canon ∘ matLinC3 (T2diffMatInt + 3 • 1)`.
3. `pi7Endo_surjective_complex` and `card_ker_pi7Endo_complex` (`Nat.card ker π₇ = 49` over `ℂ`).
4. `T2Endo_charpoly_of_emb`, `pi7Endo_mul_cofactor_of_emb`, `cofactor_mul_pi7Endo_of_emb`,
   `seven_smul_eq_zero_of_mem_ker_pi7Endo` over any char-0 field `F` with `φ : F →+* ℂ`.
5. `pi7Endo_surjective_of_isAlgClosed_emb` and `card_ker_pi7Endo_of_isAlgClosed_emb` (`= 49`)
   over any algebraically closed char-0 field `L` with `ι : L →+* ℂ`.
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

/-! ## Section 1: Analytic Pullback of Holomorphic 1-Forms Along the Three `T₂` Branches -/

private lemma hasDerivAt_evalV3_z1 (c : Fin 10 → ℂ) {f g : ℂ → ℂ} {f' g' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun w => evalV3 c (f w) (g w) 1)
      (evalV3Dx c (f t) (g t) 1 * f' + evalV3Dy c (f t) (g t) 1 * g') t := by
  unfold evalV3 evalV3Dx evalV3Dy
  simp only [one_pow, mul_one]
  have hd := (((((((((hasDerivAt_const t (c 0)).add
    (hg.const_mul (c 1))).add
    ((hg.pow 2).const_mul (c 2))).add
    ((hg.pow 3).const_mul (c 3))).add
    (hf.const_mul (c 4))).add
    ((hf.const_mul (c 5)).mul hg)).add
    ((hf.const_mul (c 6)).mul (hg.pow 2))).add
    ((hf.pow 2).const_mul (c 7))).add
    (((hf.pow 2).const_mul (c 8)).mul hg)).add
    ((hf.pow 3).const_mul (c 9))
  exact hd.congr_deriv (by simp only [Pi.pow_apply]; ring)

-- Exact cubic coefficient vectors matching Stage2.t2Den, t2E1z, t2E2z, t2E3z at z = 1!
private def v_t2Den : Fin 10 → ℂ := ![-118, 156, -76, 16, 214, -148, 28, -128, 34, 27]
private def v_t2E1z : Fin 10 → ℂ := ![-298, 480, -284, 48, 419, -398, 150, -136, 54, 0]
private def v_t2E2z : Fin 10 → ℂ := ![-178, 294, -224, 64, 226, -174, 90, -63, 0, 0]
private def v_t2E3z : Fin 10 → ℂ := ![-37, 62, -42, 24, 26, -28, 4, -4, 0, 0]

private lemma t2_four_eq_evalV3 (x y : ℂ) :
    Stage2.t2Den x y 1 = evalV3 v_t2Den x y 1 ∧
    Stage2.t2E1z x y 1 = evalV3 v_t2E1z x y 1 ∧
    Stage2.t2E2z x y 1 = evalV3 v_t2E2z x y 1 ∧
    Stage2.t2E3z x y 1 = evalV3 v_t2E3z x y 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Stage2.t2Den, Stage2.t2E1z, Stage2.t2E2z, Stage2.t2E3z,
      evalV3, v_t2Den, v_t2E1z, v_t2E2z, v_t2E3z] <;> ring

private lemma hasDerivAt_t2Cubic_z1 {f g h : ℂ → ℂ} {f' g' h' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun w => Stage2.t2Cubic (f w) (g w) 1 (h w))
      (Stage2.t2CubicDx (f t) (g t) 1 (h t) * f' +
       Stage2.t2CubicDy (f t) (g t) 1 (h t) * g' +
       Stage2.t2CubicDz (f t) (g t) 1 (h t) * h') t := by
  have hd_den : HasDerivAt (fun w => Stage2.t2Den (f w) (g w) 1)
      (evalV3Dx v_t2Den (f t) (g t) 1 * f' + evalV3Dy v_t2Den (f t) (g t) 1 * g') t := by
    simpa only [funext fun w => (t2_four_eq_evalV3 (f w) (g w)).1] using
      hasDerivAt_evalV3_z1 v_t2Den hf hg
  have hd_e1 : HasDerivAt (fun w => Stage2.t2E1z (f w) (g w) 1)
      (evalV3Dx v_t2E1z (f t) (g t) 1 * f' + evalV3Dy v_t2E1z (f t) (g t) 1 * g') t := by
    simpa only [funext fun w => (t2_four_eq_evalV3 (f w) (g w)).2.1] using
      hasDerivAt_evalV3_z1 v_t2E1z hf hg
  have hd_e2 : HasDerivAt (fun w => Stage2.t2E2z (f w) (g w) 1)
      (evalV3Dx v_t2E2z (f t) (g t) 1 * f' + evalV3Dy v_t2E2z (f t) (g t) 1 * g') t := by
    simpa only [funext fun w => (t2_four_eq_evalV3 (f w) (g w)).2.2.1] using
      hasDerivAt_evalV3_z1 v_t2E2z hf hg
  have hd_e3 : HasDerivAt (fun w => Stage2.t2E3z (f w) (g w) 1)
      (evalV3Dx v_t2E3z (f t) (g t) 1 * f' + evalV3Dy v_t2E3z (f t) (g t) 1 * g') t := by
    simpa only [funext fun w => (t2_four_eq_evalV3 (f w) (g w)).2.2.2] using
      hasDerivAt_evalV3_z1 v_t2E3z hf hg
  have hcomb := (((hd_den.mul (hh.pow 3)).sub (hd_e1.mul (hh.pow 2))).add (hd_e2.mul hh)).sub hd_e3
  refine hcomb.congr_deriv ?_
  have hdx : evalV3Dx v_t2Den (f t) (g t) 1 * (h t) ^ 3 - evalV3Dx v_t2E1z (f t) (g t) 1 * (h t) ^ 2 +
      evalV3Dx v_t2E2z (f t) (g t) 1 * h t - evalV3Dx v_t2E3z (f t) (g t) 1 =
      Stage2.t2CubicDx (f t) (g t) 1 (h t) := by
    simp [Stage2.t2CubicDx, evalV3Dx, v_t2Den, v_t2E1z, v_t2E2z, v_t2E3z]; ring
  have hdy : evalV3Dy v_t2Den (f t) (g t) 1 * (h t) ^ 3 - evalV3Dy v_t2E1z (f t) (g t) 1 * (h t) ^ 2 +
      evalV3Dy v_t2E2z (f t) (g t) 1 * h t - evalV3Dy v_t2E3z (f t) (g t) 1 =
      Stage2.t2CubicDy (f t) (g t) 1 (h t) := by
    simp [Stage2.t2CubicDy, evalV3Dy, v_t2Den, v_t2E1z, v_t2E2z, v_t2E3z]; ring
  have hdz : 3 * Stage2.t2Den (f t) (g t) 1 * (h t) ^ 2 - 2 * Stage2.t2E1z (f t) (g t) 1 * h t +
      Stage2.t2E2z (f t) (g t) 1 = Stage2.t2CubicDz (f t) (g t) 1 (h t) := rfl
  simp only [Pi.pow_apply]
  linear_combination f' * hdx + g' * hdy + h' * hdz

private lemma hasDerivAt_qfPoly_z1 {f g : ℂ → ℂ} {f' g' t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun w => qfPoly (f w) (g w) 1)
      (qfDx (f t) (g t) 1 * f' + qfDy (f t) (g t) 1 * g') t := by
  unfold qfPoly qfDx qfDy
  simp only [one_pow, mul_one]
  have hd := ((((((((hf.pow 3).sub ((hf.pow 2).mul (hg.pow 2))).sub
    ((hasDerivAt_const t (3 : ℂ)).mul (hf.pow 2))).add
    (hf.mul (hg.pow 3))).add
    (((hasDerivAt_const t (2 : ℂ)).mul hf).mul hg)).add
    hf).add
    (hg.pow 2)).sub
    ((hasDerivAt_const t (3 : ℂ)).mul hg)).add
    (hasDerivAt_const t (1 : ℂ))
  exact hd.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply]; ring)

private lemma hasDerivAt_qfPoly_x1 {g h : ℂ → ℂ} {g' h' t : ℂ}
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun w => qfPoly 1 (g w) (h w))
      (qfDy 1 (g t) (h t) * g' + qfDz 1 (g t) (h t) * h') t := by
  unfold qfPoly qfDy qfDz
  simp only [one_pow, mul_one, one_mul]
  have hd := (((((((hh.sub (hg.pow 2)).sub ((hasDerivAt_const t (3 : ℂ)).mul (hh.pow 2))).add
    (hg.pow 3)).add (((hasDerivAt_const t (2 : ℂ)).mul hg).mul (hh.pow 2))).add
    (hh.pow 3)).add ((hg.pow 2).mul (hh.pow 2))).sub
    (((hasDerivAt_const t (3 : ℂ)).mul hg).mul (hh.pow 3))).add (hh.pow 4)
  exact hd.congr_deriv (by simp only [Pi.mul_apply, Pi.pow_apply]; ring)

private lemma t2Cubic_homog (c x y z z' : ℂ) :
    Stage2.t2Cubic (c * x) (c * y) (c * z) z' = c ^ 3 * Stage2.t2Cubic x y z z' := by
  unfold Stage2.t2Cubic Stage2.t2Den Stage2.t2E1z Stage2.t2E2z Stage2.t2E3z; ring

private lemma t2CubicDz_homog (c x y z z' : ℂ) :
    Stage2.t2CubicDz (c * x) (c * y) (c * z) z' = c ^ 3 * Stage2.t2CubicDz x y z z' := by
  unfold Stage2.t2CubicDz Stage2.t2Den Stage2.t2E1z Stage2.t2E2z; ring

private lemma qfDx_homog (c x y z : ℂ) :
    qfDx (c * x) (c * y) (c * z) = c ^ 3 * qfDx x y z := by
  unfold qfDx; ring

private lemma qfPoly_euler_x1 {y z : ℂ} (hQ : qfPoly 1 y z = 0) :
    qfDx 1 y z + y * qfDy 1 y z + z * qfDz 1 y z = 0 := by
  unfold qfPoly at hQ; unfold qfDx qfDy qfDz; linear_combination 4 * hQ

/-- Exact pullback of `ω_i` along the 3 moving branches `Q_l(t)` of `T₂(γ₂(t))`:
`∑ l, (ω_i / Q_X)(Q_l(t)) * (Q_l(t).2)' = -(matLinC3 T2diffMatInt (fun j => C.omegaPull 2 j t)) i`. -/
private lemma t2_branch_omega_sum {C : CanonicalCharts} (B : T2BranchData C)
    {t : ℂ} (ht : t ∈ Metric.ball 0 B.r_br)
    (hQdx : ∀ l : Fin 3, qfDx (B.Q_aff l t).1 (B.Q_aff l t).2 1 ≠ 0) (i : Fin 3) :
    ∑ l : Fin 3,
      (omegaNum i (B.Q_aff l t).1 (B.Q_aff l t).2 1 / qfDx (B.Q_aff l t).1 (B.Q_aff l t).2 1) *
        deriv (fun w => (B.Q_aff l w).2) t =
    -(matLinC3 Stage2.T2diffMatInt (fun j => C.omegaPull 2 j t)) i := by
  have ht0 : t ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball B.hr_br_le ht
  let x₂ : ℂ → ℂ := fun w => (C.aff 2 w).1
  let y₂ : ℂ → ℂ := fun w => (C.aff 2 w).2
  have hw2_nz_t : C.w₂ t ≠ 0 := (C.hw2_nz t ht0).1
  have hw2_d : DifferentiableAt ℂ C.w₂ t := (C.hw2_on t ht0).2.2.differentiableAt
  have hx2_d : DifferentiableAt ℂ x₂ t := (differentiableAt_const 1).div hw2_d hw2_nz_t
  have hy2_d : DifferentiableAt ℂ y₂ t := ((differentiableAt_const 1).add differentiableAt_id).div hw2_d hw2_nz_t
  have hQ_aff2 : ∀ w ∈ Metric.ball 0 B.r_br, qfPoly (x₂ w) (y₂ w) 1 = 0 := fun w hw => by
    have hw0 : w ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball B.hr_br_le hw
    have hwnz := (C.hw2_nz w hw0).1
    have hhom := Stage2.qfPoly_homog (C.w₂ w)⁻¹ 1 (1 + w) (C.w₂ w)
    rw [(C.hw2_on w hw0).1, mul_zero, inv_mul_cancel₀ hwnz] at hhom
    have h1 : (C.w₂ w)⁻¹ * 1 = x₂ w := by simp [x₂, CanonicalCharts.aff, div_eq_inv_mul]
    have h2 : (C.w₂ w)⁻¹ * (1 + w) = y₂ w := by simp [y₂, CanonicalCharts.aff, div_eq_inv_mul, mul_comm]
    rwa [h1, h2] at hhom
  have hDx2_ne : qfDx (x₂ t) (y₂ t) 1 ≠ 0 :=
    qfDx_ne_zero_of_qfDiscY_ne_zero (C.hw2_nz t ht0).2.2 (x₂ t) (hQ_aff2 t ht)
  have hQ2_deriv : qfDx (x₂ t) (y₂ t) 1 * deriv x₂ t + qfDy (x₂ t) (y₂ t) 1 * deriv y₂ t = 0 := by
    have hd := hasDerivAt_qfPoly_z1 hx2_d.hasDerivAt hy2_d.hasDerivAt
    have hev : (fun w => qfPoly (x₂ w) (y₂ w) 1) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with w hw using hQ_aff2 w hw
    exact hd.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev)
  have hx2'_eq : deriv x₂ t = -(qfDy (x₂ t) (y₂ t) 1 / qfDx (x₂ t) (y₂ t) 1) * deriv y₂ t := by
    field_simp [hDx2_ne]; linear_combination hQ2_deriv
  have hterm : ∀ l : Fin 3,
      (omegaNum i (B.Q_aff l t).1 (B.Q_aff l t).2 1 / qfDx (B.Q_aff l t).1 (B.Q_aff l t).2 1) *
        deriv (fun w => (B.Q_aff l w).2) t =
      Stage2.omegaPullbackCoeff (x₂ t) (y₂ t) (B.yp_br l t) (B.z_br l t) i *
        (deriv y₂ t / qfDx (x₂ t) (y₂ t) 1) := by
    intro l
    have hzl_d : DifferentiableAt ℂ (B.z_br l) t := B.hz_diff l t ht
    have hypl_d : DifferentiableAt ℂ (B.yp_br l) t := B.hyp_diff l t ht
    have hzl_ne : B.z_br l t ≠ 0 := B.hz_ne l t ht
    have hqdy_ne : qfDy 1 (B.yp_br l t) (B.z_br l t) ≠ 0 := B.hqfDy_ne l t ht
    have hcub_aff : ∀ w ∈ Metric.ball 0 B.r_br, Stage2.t2Cubic (x₂ w) (y₂ w) 1 (B.z_br l w) = 0 := fun w hw => by
      have hw0 : w ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball B.hr_br_le hw
      have hwnz := (C.hw2_nz w hw0).1
      have hhom := t2Cubic_homog (C.w₂ w)⁻¹ 1 (1 + w) (C.w₂ w) (B.z_br l w)
      rw [B.hcub l w hw, mul_zero, inv_mul_cancel₀ hwnz] at hhom
      have h1 : (C.w₂ w)⁻¹ * 1 = x₂ w := by simp [x₂, CanonicalCharts.aff, div_eq_inv_mul]
      have h2 : (C.w₂ w)⁻¹ * (1 + w) = y₂ w := by simp [y₂, CanonicalCharts.aff, div_eq_inv_mul, mul_comm]
      rwa [h1, h2] at hhom
    have hcub_dz_ne : Stage2.t2CubicDz (x₂ t) (y₂ t) 1 (B.z_br l t) ≠ 0 := by
      have hhom := t2CubicDz_homog (C.w₂ t)⁻¹ 1 (1 + t) (C.w₂ t) (B.z_br l t)
      have h1 : (C.w₂ t)⁻¹ * 1 = x₂ t := by simp [x₂, CanonicalCharts.aff, div_eq_inv_mul]
      have h2 : (C.w₂ t)⁻¹ * (1 + t) = y₂ t := by simp [y₂, CanonicalCharts.aff, div_eq_inv_mul, mul_comm]
      rw [h1, h2, inv_mul_cancel₀ hw2_nz_t] at hhom
      rw [hhom]
      exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hw2_nz_t)) (B.hdz_ne l t ht)
    have hcub_deriv :
        Stage2.t2CubicDx (x₂ t) (y₂ t) 1 (B.z_br l t) * deriv x₂ t +
        Stage2.t2CubicDy (x₂ t) (y₂ t) 1 (B.z_br l t) * deriv y₂ t +
        Stage2.t2CubicDz (x₂ t) (y₂ t) 1 (B.z_br l t) * deriv (B.z_br l) t = 0 := by
      have hd := hasDerivAt_t2Cubic_z1 hx2_d.hasDerivAt hy2_d.hasDerivAt hzl_d.hasDerivAt
      have hev : (fun w => Stage2.t2Cubic (x₂ w) (y₂ w) 1 (B.z_br l w)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with w hw using hcub_aff w hw
      exact hd.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev)
    have hzl'_eq : deriv (B.z_br l) t =
        -(Stage2.t2NumDZ (x₂ t) (y₂ t) 1 (B.z_br l t) /
          (qfDx (x₂ t) (y₂ t) 1 * Stage2.t2CubicDz (x₂ t) (y₂ t) 1 (B.z_br l t))) * deriv y₂ t := by
      rw [hx2'_eq] at hcub_deriv
      set a := Stage2.t2CubicDx (x₂ t) (y₂ t) 1 (B.z_br l t)
      set b := Stage2.t2CubicDy (x₂ t) (y₂ t) 1 (B.z_br l t)
      set c := Stage2.t2CubicDz (x₂ t) (y₂ t) 1 (B.z_br l t)
      set qx := qfDx (x₂ t) (y₂ t) 1
      set qy := qfDy (x₂ t) (y₂ t) 1
      have hnum : Stage2.t2NumDZ (x₂ t) (y₂ t) 1 (B.z_br l t) = qx * b - qy * a := rfl
      rw [hnum]
      field_simp [hDx2_ne, hcub_dz_ne] at hcub_deriv ⊢
      linear_combination hcub_deriv
    have hQhom_deriv : qfDy 1 (B.yp_br l t) (B.z_br l t) * deriv (B.yp_br l) t +
        qfDz 1 (B.yp_br l t) (B.z_br l t) * deriv (B.z_br l) t = 0 := by
      have hd := hasDerivAt_qfPoly_x1 hypl_d.hasDerivAt hzl_d.hasDerivAt
      have hev : (fun w => qfPoly 1 (B.yp_br l w) (B.z_br l w)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with w hw using B.hQf_hom l w hw
      exact hd.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev)
    have heuler := qfPoly_euler_x1 (B.hQf_hom l t ht)
    have hQaff2_d : deriv (fun w => (B.Q_aff l w).2) t =
        (deriv (B.yp_br l) t * B.z_br l t - B.yp_br l t * deriv (B.z_br l) t) / (B.z_br l t) ^ 2 := by
      exact (hypl_d.hasDerivAt.div hzl_d.hasDerivAt hzl_ne).deriv
    have hQaff2_eq : deriv (fun w => (B.Q_aff l w).2) t =
        (qfDx 1 (B.yp_br l t) (B.z_br l t) / ((B.z_br l t) ^ 2 * qfDy 1 (B.yp_br l t) (B.z_br l t))) *
          deriv (B.z_br l) t := by
      rw [hQaff2_d]
      set zl := B.z_br l t
      set ypl := B.yp_br l t
      set qx1 := qfDx 1 ypl zl
      set qy1 := qfDy 1 ypl zl
      set qz1 := qfDz 1 ypl zl
      field_simp [hzl_ne, hqdy_ne]
      linear_combination zl * hQhom_deriv - deriv (B.z_br l) t * heuler
    have hDx_hom : qfDx (B.Q_aff l t).1 (B.Q_aff l t).2 1 =
        (B.z_br l t)⁻¹ ^ 3 * qfDx 1 (B.yp_br l t) (B.z_br l t) := by
      have hhom := qfDx_homog (B.z_br l t)⁻¹ 1 (B.yp_br l t) (B.z_br l t)
      rw [mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ hzl_ne] at hhom
      exact hhom
    have hDx1_ne : qfDx 1 (B.yp_br l t) (B.z_br l t) ≠ 0 := by
      intro h0
      apply hQdx l
      rw [hDx_hom, h0, mul_zero]
    have hom_scale : omegaNum i (B.Q_aff l t).1 (B.Q_aff l t).2 1 =
        (B.z_br l t)⁻¹ * (![1, B.yp_br l t, B.z_br l t] : Fin 3 → ℂ) i := by
      fin_cases i <;> simp [omegaNum, T2BranchData.Q_aff, div_eq_inv_mul, inv_mul_cancel₀ hzl_ne]
    rw [hQaff2_eq, hzl'_eq, hDx_hom, hom_scale, Stage2.omegaPullbackCoeff]
    set zl := B.z_br l t
    set qx1 := qfDx 1 (B.yp_br l t) zl
    set qy1 := qfDy 1 (B.yp_br l t) zl
    set qx2 := qfDx (x₂ t) (y₂ t) 1
    set cdz := Stage2.t2CubicDz (x₂ t) (y₂ t) 1 zl
    set ndz := Stage2.t2NumDZ (x₂ t) (y₂ t) 1 zl
    set mi := (![1, B.yp_br l t, zl] : Fin 3 → ℂ) i
    set dy2 := deriv y₂ t
    field_simp [hzl_ne, hDx1_ne, hqdy_ne, hDx2_ne, hcub_dz_ne]
  simp_rw [hterm, ← Finset.sum_mul]
  have hvi := B.aff_vieta ht
  have htr := Stage2.t2_trace_omega (x := x₂ t) (y := y₂ t)
    (z := fun l => B.z_br l t) (y' := fun l => B.yp_br l t)
    (hQ_aff2 t ht) hvi.1 hvi.2.1 hvi.2.2.1 hvi.2.2.2.1 hvi.2.2.2.2.1
    (fun h => absurd (B.hz_inj t ht h) (by decide))
    (fun h => absurd (B.hz_inj t ht h) (by decide))
    (fun h => absurd (B.hz_inj t ht h) (by decide))
    hvi.2.2.2.2.2 (fun l => B.hqfDy_ne l t ht) i
  rw [htr, Finset.sum_mul]
  have hmat : -(matLinC3 Stage2.T2diffMatInt (fun j => C.omegaPull 2 j t)) i =
      ∑ j : Fin 3, (Stage2.T2diffMatInt i j : ℂ) * (-C.omegaPull 2 j t) := by
    simp only [matLinC3_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, mul_neg, Finset.sum_neg_distrib]
  rw [hmat]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpull := (C.omegaPull_eq_neg_affine 2 j ht0 (by simp) (by simp)).2
  have hnum_eq : (![x₂ t, y₂ t, 1] : Fin 3 → ℂ) j = omegaNum j (x₂ t) (y₂ t) 1 := by
    fin_cases j <;> rfl
  rw [hnum_eq, ← hpull]
  ring

/-! ## Section 2: Differential Equation for `F.s` and Local Abel-Jacobi Equivariance -/

private lemma sum_fin11_expand (f : Fin 11 → ℂ) :
    ∑ j : Fin 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) = _
  ring

private lemma ajLoc_single2_eq (C : CanonicalCharts) (t : ℂ) (i : Fin 3) :
    C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t) i = holoInt (C.omegaPull 2 i) t := by
  simp [CanonicalCharts.ajLoc, Fin.sum_univ_three, holoInt_zero]

private lemma ajLoc_differentiableAt_comp (C : CanonicalCharts) {s : ℂ → Fin 3 → ℂ} {t : ℂ}
    (hs_b : ∀ j, s t j ∈ Metric.ball 0 C.r₀)
    (hs_d : ∀ j, DifferentiableAt ℂ (fun w => s w j) t) (i : Fin 3) :
    HasDerivAt (fun w => C.ajLoc (s w) i)
      (∑ j : Fin 3, C.omegaPull j i (s t j) * deriv (fun w => s w j) t) t := by
  have hterm : ∀ j : Fin 3, HasDerivAt (fun w => holoInt (C.omegaPull j i) (s w j))
      (C.omegaPull j i (s t j) * deriv (fun w => s w j) t) t := fun j =>
    HasDerivAt.comp (h := fun w => s w j) t
      (holoInt_hasDerivAt (C.omegaPull_smooth j i) (hs_b j)) (hs_d j).hasDerivAt
  simpa only [CanonicalCharts.ajLoc] using HasDerivAt.fun_sum fun j _ => hterm j

set_option maxHeartbeats 800000 in
/-- Core Abel-Jacobi differential identity along the moving cubic family `F : T2CubicFamily C`:
there exists `0 < δ₁ ≤ F.δ` such that `-C.ajLoc (F.s t) = matLinC3 T2diffMatInt (C.ajLoc (Pi.single 2 t))`
for ALL `t ∈ Metric.ball 0 δ₁`! -/
private theorem t2_ajLoc_eq_on_ball (C : CanonicalCharts) (F : T2CubicFamily C) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ F.δ ∧
      ∀ t ∈ Metric.ball (0 : ℂ) δ₁,
        -C.ajLoc (F.s t) = matLinC3 Stage2.T2diffMatInt (C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t)) := by
  -- Analyticity trichotomy for s₀(t) = F.s t 0 at t = 0
  have hs0_ana : AnalyticAt ℂ (fun t => F.s t 0) 0 :=
    DifferentiableOn.analyticAt (fun t ht => (F.hs_diff t ht 0).differentiableWithinAt)
      (Metric.ball_mem_nhds 0 F.hδ)
  have htri : (∀ᶠ t in 𝓝 (0 : ℂ), F.s t 0 = 0) ∨ (∀ᶠ t in 𝓝[≠] (0 : ℂ), F.s t 0 ≠ 0) :=
    hs0_ana.eventually_eq_zero_or_eventually_ne_zero
  obtain ⟨δ₁, hδ₁, hδ₁_le, hcase⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ F.δ ∧
      ((∀ t ∈ Metric.ball (0 : ℂ) δ₁, F.s t 0 = 0) ∨
       (∀ t ∈ Metric.ball (0 : ℂ) δ₁, t ≠ 0 → F.s t 0 ≠ 0)) := by
    rcases htri with hzero | hnz
    · obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hzero
      refine ⟨min r F.δ, lt_min hr F.hδ, min_le_right _ _, Or.inl fun t ht =>
        hr_sub (Metric.ball_subset_ball (min_le_left _ _) ht)⟩
    · rw [eventually_nhdsWithin_iff] at hnz
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hnz
      refine ⟨min r F.δ, lt_min hr F.hδ, min_le_right _ _, Or.inr fun t ht ht0 =>
        hr_sub (Metric.ball_subset_ball (min_le_left _ _) ht) ht0⟩
  -- Helper: aff j is differentiable and maps to Q_f, and evalV3 (F.H t) vanishes on aff j (s_j t)
  have haff_on_Qf : ∀ (j : Fin 3) (u : ℂ), u ∈ Metric.ball 0 C.r₀ →
      (j = 0 → u ≠ 0) → (j = 1 → u ≠ 0) → qfPoly (C.aff j u).1 (C.aff j u).2 1 = 0 := by
    intro j u hu h0 h1
    have hhomQ : ∀ (c x y z : ℂ), qfPoly (c * x) (c * y) (c * z) = c ^ 4 * qfPoly x y z :=
      fun _ _ _ _ => by unfold qfPoly; ring
    fin_cases j <;> dsimp [CanonicalCharts.aff]
    · have hw := (C.hw0_nz u hu (h0 rfl)).1
      have h := hhomQ (C.w₀ u)⁻¹ 1 u (C.w₀ u); rw [(C.hw0_on u hu).1, mul_zero] at h
      have h1' : (C.w₀ u)⁻¹ * 1 = 1 / C.w₀ u := by field_simp [hw]
      have h2' : (C.w₀ u)⁻¹ * u = u / C.w₀ u := by field_simp [hw]
      have h3' : (C.w₀ u)⁻¹ * C.w₀ u = 1 := inv_mul_cancel₀ hw
      rwa [h1', h2', h3'] at h
    · have hu0 := h1 rfl
      have h := hhomQ u⁻¹ (C.w₁ u) 1 u; rw [(C.hw1_on u hu).1, mul_zero] at h
      have h1' : u⁻¹ * C.w₁ u = C.w₁ u / u := by field_simp [hu0]
      have h2' : u⁻¹ * 1 = 1 / u := by field_simp [hu0]
      have h3' : u⁻¹ * u = 1 := inv_mul_cancel₀ hu0
      rwa [h1', h2', h3'] at h
    · have hw := (C.hw2_nz u hu).1
      have h := hhomQ (C.w₂ u)⁻¹ 1 (1 + u) (C.w₂ u); rw [(C.hw2_on u hu).1, mul_zero] at h
      have h1' : (C.w₂ u)⁻¹ * 1 = 1 / C.w₂ u := by field_simp [hw]
      have h2' : (C.w₂ u)⁻¹ * (1 + u) = (1 + u) / C.w₂ u := by field_simp [hw]
      have h3' : (C.w₂ u)⁻¹ * C.w₂ u = 1 := inv_mul_cancel₀ hw
      rwa [h1', h2', h3'] at h
  have haff_H : ∀ (j : Fin 3) (t : ℂ), t ∈ Metric.ball 0 F.δ →
      (j = 0 → F.s t 0 ≠ 0) → (j = 1 → F.s t 1 ≠ 0) →
      evalV3 (F.H t) (C.aff j (F.s t j)).1 (C.aff j (F.s t j)).2 1 = 0 := by
    intro j t ht h0 h1
    have hu := F.hs_ball t ht j
    have hz := F.hs_zero t ht j
    fin_cases j <;> dsimp [CanonicalCharts.aff, CanonicalCharts.γ] at hz ⊢
    · have hw := (C.hw0_nz (F.s t 0) hu (h0 rfl)).1
      have h := evalV3_homog (F.H t) (C.w₀ (F.s t 0))⁻¹ 1 (F.s t 0) (C.w₀ (F.s t 0))
      rw [hz, mul_zero] at h
      have h1' : (C.w₀ (F.s t 0))⁻¹ * 1 = 1 / C.w₀ (F.s t 0) := by field_simp [hw]
      have h2' : (C.w₀ (F.s t 0))⁻¹ * F.s t 0 = F.s t 0 / C.w₀ (F.s t 0) := by field_simp [hw]
      have h3' : (C.w₀ (F.s t 0))⁻¹ * C.w₀ (F.s t 0) = 1 := inv_mul_cancel₀ hw
      rwa [h1', h2', h3'] at h
    · have hu0 := h1 rfl
      have h := evalV3_homog (F.H t) (F.s t 1)⁻¹ (C.w₁ (F.s t 1)) 1 (F.s t 1)
      rw [hz, mul_zero] at h
      have h1' : (F.s t 1)⁻¹ * C.w₁ (F.s t 1) = C.w₁ (F.s t 1) / F.s t 1 := by field_simp [hu0]
      have h2' : (F.s t 1)⁻¹ * 1 = 1 / F.s t 1 := by field_simp [hu0]
      have h3' : (F.s t 1)⁻¹ * F.s t 1 = 1 := inv_mul_cancel₀ hu0
      rwa [h1', h2', h3'] at h
    · have hw := (C.hw2_nz (F.s t 2) hu).1
      have h := evalV3_homog (F.H t) (C.w₂ (F.s t 2))⁻¹ 1 (1 + F.s t 2) (C.w₂ (F.s t 2))
      rw [hz, mul_zero] at h
      have h1' : (C.w₂ (F.s t 2))⁻¹ * 1 = 1 / C.w₂ (F.s t 2) := by field_simp [hw]
      have h2' : (C.w₂ (F.s t 2))⁻¹ * (1 + F.s t 2) = (1 + F.s t 2) / C.w₂ (F.s t 2) := by field_simp [hw]
      have h3' : (C.w₂ (F.s t 2))⁻¹ * C.w₂ (F.s t 2) = 1 := inv_mul_cancel₀ hw
      rwa [h1', h2', h3'] at h
  have hQ_H : ∀ (l : Fin 3) (t : ℂ), t ∈ Metric.ball 0 F.δ →
      evalV3 (F.H t) (F.B.Q_aff l t).1 (F.B.Q_aff l t).2 1 = 0 := by
    intro l t ht
    have htB : t ∈ Metric.ball 0 F.B.r_br := Metric.ball_subset_ball F.hδ_le ht
    have hzl := F.B.hz_ne l t htB
    have h := evalV3_homog (F.H t) (F.B.z_br l t)⁻¹ 1 (F.B.yp_br l t) (F.B.z_br l t)
    rw [F.hH_Q t ht l, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ hzl] at h
    exact h
  have haff_d : ∀ (j : Fin 3) (u : ℂ), u ∈ Metric.ball 0 C.r₀ → (j = 0 → u ≠ 0) → (j = 1 → u ≠ 0) →
      DifferentiableAt ℂ (fun v => (C.aff j v).1) u ∧ DifferentiableAt ℂ (fun v => (C.aff j v).2) u := by
    intro j u hu h0 h1; fin_cases j
    · have hw := (C.hw0_nz u hu (h0 rfl)).1
      have hwd := (C.hw0_on u hu).2.2.differentiableAt
      exact ⟨(differentiableAt_const 1).div hwd hw, differentiableAt_id.div hwd hw⟩
    · have hwd := (C.hw1_on u hu).2.2.differentiableAt
      exact ⟨hwd.div differentiableAt_id (h1 rfl), (differentiableAt_const 1).div differentiableAt_id (h1 rfl)⟩
    · have hw := (C.hw2_nz u hu).1
      have hwd := (C.hw2_on u hu).2.2.differentiableAt
      exact ⟨(differentiableAt_const 1).div hwd hw, ((differentiableAt_const 1).add differentiableAt_id).div hwd hw⟩
  -- For each coordinate i : Fin 3, prove deriv φ_i t = 0 on ball 0 δ₁ \ {0}, then integrate!
  refine ⟨δ₁, hδ₁, hδ₁_le, fun t ht => ?_⟩
  ext i
  let φ : ℂ → ℂ := fun w => -C.ajLoc (F.s w) i -
    (matLinC3 Stage2.T2diffMatInt (C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 w))) i
  have hφ_hasDeriv : ∀ w ∈ Metric.ball (0 : ℂ) δ₁,
      HasDerivAt φ
        (-(∑ j : Fin 3, C.omegaPull j i (F.s w j) * deriv (fun u => F.s u j) w) -
          (matLinC3 Stage2.T2diffMatInt (fun j => C.omegaPull 2 j w)) i) w := by
    intro w hw
    have hwF : w ∈ Metric.ball 0 F.δ := Metric.ball_subset_ball hδ₁_le hw
    have hw0 : w ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball (le_trans hδ₁_le (le_trans F.hδ_le F.B.hr_br_le)) hw
    have h1 := (ajLoc_differentiableAt_comp C (F.hs_ball w hwF) (F.hs_diff w hwF) i).neg
    have h2 : HasDerivAt (fun u => (matLinC3 Stage2.T2diffMatInt (C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 u))) i)
        ((matLinC3 Stage2.T2diffMatInt (fun j => C.omegaPull 2 j w)) i) w := by
      have hrew : (fun u => (matLinC3 Stage2.T2diffMatInt (C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 u))) i) =
          fun u => ∑ j : Fin 3, (Stage2.T2diffMatInt i j : ℂ) * holoInt (C.omegaPull 2 j) u := by
        ext u
        simp only [matLinC3_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        exact Finset.sum_congr rfl fun j _ => by rw [ajLoc_single2_eq]
      rw [hrew]
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (holoInt_hasDerivAt (C.omegaPull_smooth 2 j) hw0).const_mul (Stage2.T2diffMatInt i j : ℂ)
      exact hsum.congr_deriv (by
        simp only [matLinC3_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom])
    exact h1.sub h2
  have hφ_deriv_nz : ∀ t₀ ∈ Metric.ball (0 : ℂ) δ₁, t₀ ≠ 0 → deriv φ t₀ = 0 := by
    intro t₀ ht₀ ht₀_ne
    have ht₀F : t₀ ∈ Metric.ball 0 F.δ := Metric.ball_subset_ball hδ₁_le ht₀
    have ht₀B : t₀ ∈ Metric.ball 0 F.B.r_br := Metric.ball_subset_ball F.hδ_le ht₀F
    have hD_ne : cubicDetPoly (F.H t₀) ≠ 0 := fun h0 =>
      F.hH_D_ne t₀ ht₀F (by rw [h0, Polynomial.eval_zero])
    have hs1_ne_t₀ : F.s t₀ 1 ≠ 0 := F.hs1_ne t₀ ht₀F ht₀_ne
    have hs1_big : 100 ≤ ‖(C.aff 1 (F.s t₀ 1)).2‖ := by
      dsimp [CanonicalCharts.aff]; rw [norm_div, norm_one]
      have hle : ‖F.s t₀ 1‖ < 1 / 200 :=
        lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using F.hs_ball t₀ ht₀F 1) C.hr₀_le
      rw [le_div_iff₀ (norm_pos_iff.mpr hs1_ne_t₀)]; linarith
    have hP1_ne : evalV3 (F.H t₀) 0 1 0 ≠ 0 := fun h0 => hs1_ne_t₀ (F.hs_uniq1 t₀ ht₀F h0)
    have hP2_ne : evalV3 (F.H t₀) 1 1 0 ≠ 0 := F.hH_P2_ne t₀ ht₀F
    -- Open ball around t₀ inside (ball 0 δ₁) \ {0}
    obtain ⟨ρ_loc, hρ_loc, hρ_sub⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.inter isOpen_ne) t₀ ⟨ht₀, ht₀_ne⟩
    let u : ℂ → ℂ := fun w => if w ∈ Metric.ball t₀ ρ_loc then w else t₀
    have hu_mem : ∀ w, u w ∈ Metric.ball (0 : ℂ) δ₁ ∧ u w ≠ 0 := fun w => by
      dsimp only [u]; split_ifs with hw
      · exact hρ_sub hw
      · exact ⟨ht₀, ht₀_ne⟩
    have hu_F : ∀ w, u w ∈ Metric.ball (0 : ℂ) F.δ := fun w => Metric.ball_subset_ball hδ₁_le (hu_mem w).1
    have hu_B : ∀ w, u w ∈ Metric.ball (0 : ℂ) F.B.r_br := fun w => Metric.ball_subset_ball F.hδ_le (hu_F w)
    have hu_t₀ : u t₀ = t₀ := by dsimp only [u]; simp only [Metric.mem_ball_self hρ_loc, ↓reduceIte]
    have hu_ev : u =ᶠ[𝓝 t₀] id := by
      filter_upwards [Metric.ball_mem_nhds t₀ hρ_loc] with w hw
      dsimp only [u, id]; simp only [hw, ↓reduceIte]
    let H_loc : ℂ → Fin 10 → ℂ := fun w => F.H (u w)
    let Q_loc : Fin 3 → ℂ → ℂ × ℂ := fun l w => F.B.Q_aff l (u w)
    let A_loc : Fin 3 → ℂ → ℂ × ℂ := fun j w => C.aff j (F.s (u w) j)
    have hH_ev : H_loc =ᶠ[𝓝 t₀] F.H := hu_ev.mono fun w hw => by dsimp only [H_loc]; rw [hw]; rfl
    have hQ_ev : ∀ l, Q_loc l =ᶠ[𝓝 t₀] F.B.Q_aff l := fun l =>
      hu_ev.mono fun w hw => by dsimp only [Q_loc]; rw [hw]; rfl
    have hA_ev : ∀ j, A_loc j =ᶠ[𝓝 t₀] fun w => C.aff j (F.s w j) := fun j =>
      hu_ev.mono fun w hw => by dsimp only [A_loc]; rw [hw]; rfl
    have hQ_diff : ∀ l : Fin 3, DifferentiableAt ℂ (fun w => (Q_loc l w).1) t₀ ∧
        DifferentiableAt ℂ (fun w => (Q_loc l w).2) t₀ := fun l => by
      have h1 : DifferentiableAt ℂ (fun w => (F.B.Q_aff l w).1) t₀ :=
        (F.B.hz_diff l t₀ ht₀B).inv (F.B.hz_ne l t₀ ht₀B)
      have h2 : DifferentiableAt ℂ (fun w => (F.B.Q_aff l w).2) t₀ :=
        (F.B.hyp_diff l t₀ ht₀B).div (F.B.hz_diff l t₀ ht₀B) (F.B.hz_ne l t₀ ht₀B)
      exact ⟨h1.congr_of_eventuallyEq ((hQ_ev l).mono fun _ h => congrArg Prod.fst h),
        h2.congr_of_eventuallyEq ((hQ_ev l).mono fun _ h => congrArg Prod.snd h)⟩
    have hA_deriv : ∀ j : Fin 3, (j = 0 → F.s t₀ 0 ≠ 0) →
        DifferentiableAt ℂ (fun w => (A_loc j w).1) t₀ ∧
        DifferentiableAt ℂ (fun w => (A_loc j w).2) t₀ ∧
        (omegaNum i (C.aff j (F.s t₀ j)).1 (C.aff j (F.s t₀ j)).2 1 /
          qfDx (C.aff j (F.s t₀ j)).1 (C.aff j (F.s t₀ j)).2 1) *
          deriv (fun w => (A_loc j w).2) t₀ =
          -C.omegaPull j i (F.s t₀ j) * deriv (fun w => F.s w j) t₀ := by
      intro j h0
      have h0j : j = 0 → F.s t₀ j ≠ 0 := fun h => by subst h; exact h0 rfl
      have h1j : j = 1 → F.s t₀ j ≠ 0 := fun h => by subst h; exact hs1_ne_t₀
      have had := haff_d j (F.s t₀ j) (F.hs_ball t₀ ht₀F j) h0j h1j
      have hsd := F.hs_diff t₀ ht₀F j
      have hc1 : DifferentiableAt ℂ (fun w => (C.aff j (F.s w j)).1) t₀ :=
        DifferentiableAt.comp (f := fun w => F.s w j) t₀ had.1 hsd
      have hc2 : HasDerivAt (fun w => (C.aff j (F.s w j)).2)
          (deriv (fun u => (C.aff j u).2) (F.s t₀ j) * deriv (fun w => F.s w j) t₀) t₀ :=
        HasDerivAt.comp (h := fun w => F.s w j) t₀ had.2.hasDerivAt hsd.hasDerivAt
      have hd1 : DifferentiableAt ℂ (fun w => (A_loc j w).1) t₀ :=
        hc1.congr_of_eventuallyEq ((hA_ev j).mono fun _ h => congrArg Prod.fst h)
      have hd2 : HasDerivAt (fun w => (A_loc j w).2)
          (deriv (fun u => (C.aff j u).2) (F.s t₀ j) * deriv (fun w => F.s w j) t₀) t₀ :=
        hc2.congr_of_eventuallyEq ((hA_ev j).mono fun _ h => congrArg Prod.snd h)
      refine ⟨hd1, hd2.differentiableAt, ?_⟩
      rw [hd2.deriv, ← mul_assoc, (C.omegaPull_eq_neg_affine j i (F.hs_ball t₀ ht₀F j) h0j h1j).2]
    have hQdx : ∀ l : Fin 3, qfDx (F.B.Q_aff l t₀).1 (F.B.Q_aff l t₀).2 1 ≠ 0 := fun l => by
      have hd : qfDiscY (F.B.Q_aff l t₀).2 ≠ 0 := by
        fin_cases l
        · exact F.hy10_disc t₀ ht₀F 6
        · exact F.hy10_disc t₀ ht₀F 7
        · exact F.hy10_disc t₀ ht₀F 8
      exact qfDx_ne_zero_of_qfDiscY_ne_zero hd _ (F.B.Q_aff_on_Qf l ht₀B)
    have hQ_sum := t2_branch_omega_sum F.B ht₀B hQdx i
    have hQ_loc_d : ∀ l : Fin 3, deriv (fun w => (Q_loc l w).2) t₀ = deriv (fun w => (F.B.Q_aff l w).2) t₀ :=
      fun l => Filter.EventuallyEq.deriv_eq ((hQ_ev l).mono fun _ h => congrArg Prod.snd h)
    have hH_loc_d : (fun k => deriv (fun w => H_loc w k) t₀) = fun k => deriv (fun w => F.H w k) t₀ :=
      funext fun k => Filter.EventuallyEq.deriv_eq (hH_ev.mono fun _ h => congrFun h k)
    have hH_loc_t₀ : H_loc t₀ = F.H t₀ := congrArg F.H hu_t₀
    have hQ_at : ∀ l : Fin 3, Q_loc l t₀ = F.B.Q_aff l t₀ := fun l => congrArg (F.B.Q_aff l) hu_t₀
    have hA_at : ∀ j : Fin 3, A_loc j t₀ = C.aff j (F.s t₀ j) := fun j =>
      congrArg (fun w => C.aff j (F.s w j)) hu_t₀
    have h0c : ∀ m : Fin 6, deriv (fun _ : ℂ => (R_pt_T2 m).2) t₀ = 0 := fun _ => deriv_const t₀ _
    -- Common 11-branch initial block Z11 shared by both Case 1 (m = 11) and Case 2 (m = 12)
    let Z11 : Fin 11 → ℂ → ℂ × ℂ := fun j w =>
      match j with
      | 0 => R_pt_T2 0 | 1 => R_pt_T2 1 | 2 => R_pt_T2 2
      | 3 => R_pt_T2 3 | 4 => R_pt_T2 4 | 5 => R_pt_T2 5
      | 6 => Q_loc 0 w | 7 => Q_loc 1 w | 8 => Q_loc 2 w
      | 9 => A_loc 2 w | 10 => A_loc 1 w
    have hZ11_lt10 : ∀ (k : Fin 11) (hk : k.1 < 10), (Z11 k t₀).2 =
        (match (⟨k.1, hk⟩ : Fin 10) with
        | 0 => (R_pt_T2 0).2 | 1 => (R_pt_T2 1).2 | 2 => (R_pt_T2 2).2
        | 3 => (R_pt_T2 3).2 | 4 => (R_pt_T2 4).2 | 5 => (R_pt_T2 5).2
        | 6 => (F.B.Q_aff 0 t₀).2 | 7 => (F.B.Q_aff 1 t₀).2 | 8 => (F.B.Q_aff 2 t₀).2
        | 9 => (C.aff 2 (F.s t₀ 2)).2) := fun k hk => by
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | 6 => exact congrArg Prod.snd (hQ_at 0)
      | 7 => exact congrArg Prod.snd (hQ_at 1)
      | 8 => exact congrArg Prod.snd (hQ_at 2)
      | 9 => exact congrArg Prod.snd (hA_at 2)
      | 10 => exact absurd hk (by decide)
    have hQ11 : ∀ j w, qfPoly (Z11 j w).1 (Z11 j w).2 1 = 0 := fun j w => by
      match j with
      | 0 => exact R_pt_T2_on_Qf 0 | 1 => exact R_pt_T2_on_Qf 1 | 2 => exact R_pt_T2_on_Qf 2
      | 3 => exact R_pt_T2_on_Qf 3 | 4 => exact R_pt_T2_on_Qf 4 | 5 => exact R_pt_T2_on_Qf 5
      | 6 => exact F.B.Q_aff_on_Qf 0 (hu_B w)
      | 7 => exact F.B.Q_aff_on_Qf 1 (hu_B w)
      | 8 => exact F.B.Q_aff_on_Qf 2 (hu_B w)
      | 9 => exact haff_on_Qf 2 _ (F.hs_ball (u w) (hu_F w) 2) (by simp) (by simp)
      | 10 => exact haff_on_Qf 1 _ (F.hs_ball (u w) (hu_F w) 1) (by simp)
                (fun _ => F.hs1_ne (u w) (hu_F w) (hu_mem w).2)
    have hF11 : ∀ j w, evalV3 (H_loc w) (Z11 j w).1 (Z11 j w).2 1 = 0 := fun j w => by
      match j with
      | 0 => exact F.hH_R (u w) (hu_F w) 0 | 1 => exact F.hH_R (u w) (hu_F w) 1
      | 2 => exact F.hH_R (u w) (hu_F w) 2 | 3 => exact F.hH_R (u w) (hu_F w) 3
      | 4 => exact F.hH_R (u w) (hu_F w) 4 | 5 => exact F.hH_R (u w) (hu_F w) 5
      | 6 => exact hQ_H 0 (u w) (hu_F w) | 7 => exact hQ_H 1 (u w) (hu_F w)
      | 8 => exact hQ_H 2 (u w) (hu_F w)
      | 9 => exact haff_H 2 (u w) (hu_F w) (by simp) (by simp)
      | 10 => exact haff_H 1 (u w) (hu_F w) (by simp)
                (fun _ => F.hs1_ne (u w) (hu_F w) (hu_mem w).2)
    have hZ11_diff : ∀ j : Fin 11, DifferentiableAt ℂ (fun w => (Z11 j w).1) t₀ ∧
        DifferentiableAt ℂ (fun w => (Z11 j w).2) t₀ := fun j => by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 => exact ⟨differentiableAt_const _, differentiableAt_const _⟩
      | 6 => exact hQ_diff 0 | 7 => exact hQ_diff 1 | 8 => exact hQ_diff 2
      | 9 => exact ⟨(hA_deriv 2 (by simp)).1, (hA_deriv 2 (by simp)).2.1⟩
      | 10 => exact ⟨(hA_deriv 1 (by simp)).1, (hA_deriv 1 (by simp)).2.1⟩
    have hInj11 : Function.Injective (fun j : Fin 11 => (Z11 j t₀).2) := by
      intro a b hab; dsimp only at hab
      by_cases ha : a.1 < 10
      · by_cases hb : b.1 < 10
        · rw [hZ11_lt10 a ha, hZ11_lt10 b hb] at hab
          exact Fin.ext (congrArg (fun x : Fin 10 => x.1) (F.hy10_inj t₀ ht₀F hab))
        · exfalso
          have hb10 : b = 10 := Fin.ext (by omega)
          subst hb10
          have hlt : ‖(Z11 a t₀).2‖ < 60 := by rw [hZ11_lt10 a ha]; exact F.hy10_bound t₀ ht₀F ⟨a.1, ha⟩
          rw [hab] at hlt; dsimp only [Z11] at hlt; rw [hA_at 1] at hlt; linarith
      · by_cases hb : b.1 < 10
        · exfalso
          have ha10 : a = 10 := Fin.ext (by omega)
          subst ha10
          have hlt : ‖(Z11 b t₀).2‖ < 60 := by rw [hZ11_lt10 b hb]; exact F.hy10_bound t₀ ht₀F ⟨b.1, hb⟩
          rw [← hab] at hlt; dsimp only [Z11] at hlt; rw [hA_at 1] at hlt; linarith
        · exact Fin.ext (by omega)
    have hUnram11 : ∀ (j : Fin 11) (x : ℂ), qfPoly x (Z11 j t₀).2 1 = 0 → qfDx x (Z11 j t₀).2 1 ≠ 0 := by
      intro j
      by_cases hj : j.1 < 10
      · exact qfDx_ne_zero_of_qfDiscY_ne_zero (by rw [hZ11_lt10 j hj]; exact F.hy10_disc t₀ ht₀F ⟨j.1, hj⟩)
      · have hj10 : j = 10 := Fin.ext (by omega)
        subst hj10; dsimp only [Z11]; rw [hA_at 1]; exact qfDx_ne_zero_of_large_y hs1_big
    rw [(hφ_hasDeriv t₀ ht₀).deriv]
    rcases hcase with hs0_zero | hs0_nz
    · -- Case 1: s₀ ≡ 0 on ball 0 δ₁ (m = 11 finite zeros, RegularAtInf via Or.inr at P₀!)
      have hs0_d0 : deriv (fun w => F.s w 0) t₀ = 0 := by
        have hev : (fun w => F.s w 0) =ᶠ[𝓝 t₀] fun _ => 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds ht₀] with w hw using hs0_zero w hw
        exact ((hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq hev).deriv
      have hP0_eq : ∀ w ∈ Metric.ball (0 : ℂ) δ₁, evalV3 (F.H w) 1 0 0 = 0 := fun w hw => by
        simpa [CanonicalCharts.γ, hs0_zero w hw, C.hw0_0] using F.hs_zero w (Metric.ball_subset_ball hδ₁_le hw) 0
      have hP0_d0 : evalV3 (fun k => deriv (fun w => F.H w k) t₀) 1 0 0 = 0 := by
        have hsum_d : HasDerivAt (fun w => evalV3 (F.H w) 1 0 0)
            (evalV3 (fun k => deriv (fun w => F.H w k) t₀) 1 0 0) t₀ := by
          simp_rw [evalV3_eq_sum_mon3]
          exact HasDerivAt.fun_sum fun k _ => (F.hH_diff t₀ ht₀F k).hasDerivAt.mul_const _
        have hev : (fun w => evalV3 (F.H w) 1 0 0) =ᶠ[𝓝 t₀] fun _ => 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds ht₀] with w hw using hP0_eq w hw
        exact hsum_d.unique ((hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq hev)
      have hdeg_le : (cubicDetPoly (F.H t₀)).natDegree ≤ 11 := by
        have h := cubicDetPoly_natDegree_le (F.H t₀)
        have hk0 : 1 ≤ (if evalV3 (F.H t₀) 1 0 0 ≠ 0 then 0 else if evalV3Dy (F.H t₀) 1 0 0 ≠ 0 then 1 else 2) := by
          simp [hP0_eq t₀ ht₀, F.hH_P0dy_ne t₀ ht₀F]
        omega
      obtain ⟨_, hAll11, hSimple11⟩ := cubic_zeros_complete_and_simple (F.H t₀) (fun j => Z11 j t₀)
        hD_ne hdeg_le (fun j => hQ11 j t₀) (fun j => by rw [← hH_loc_t₀]; exact hF11 j t₀) hInj11 hUnram11
      have hreg11 : RegularAtInf (fun k => deriv (fun w => H_loc w k) t₀) (H_loc t₀) := by
        rw [hH_loc_t₀, hH_loc_d]
        exact ⟨Or.inr ⟨hP0_eq t₀ ht₀, F.hH_P0dy_ne t₀ ht₀F, hP0_d0⟩, Or.inl hP1_ne, Or.inl hP2_ne⟩
      have hAbel := cubic_family_abel_deriv_zero H_loc Z11 t₀
        (fun k => (F.hH_diff t₀ ht₀F k).congr_of_eventuallyEq (hH_ev.mono fun _ h => congrFun h k))
        hZ11_diff hQ11 hF11 (fun j => hUnram11 j _ (hQ11 j t₀))
        (fun j => by rw [hH_loc_t₀]; exact hSimple11 j) hInj11
        (fun x y hQ hF => by rw [hH_loc_t₀] at hF; exact hAll11 x y hQ hF) hUnram11 hreg11 i
      rw [sum_fin11_expand] at hAbel
      dsimp only [Z11] at hAbel
      simp only [h0c, mul_zero, zero_add] at hAbel
      rw [hQ_at 0, hQ_at 1, hQ_at 2, hA_at 1, hA_at 2, hQ_loc_d 0, hQ_loc_d 1, hQ_loc_d 2,
        (hA_deriv 1 (by simp)).2.2, (hA_deriv 2 (by simp)).2.2] at hAbel
      rw [Fin.sum_univ_three] at hQ_sum ⊢
      rw [hs0_d0, mul_zero, zero_add]
      linear_combination hAbel - hQ_sum
    · -- Case 2: s₀(t) ≠ 0 on ball 0 δ₁ \ {0} (m = 12 finite zeros, RegularAtInf via Or.inl at all 3!)
      have hs0_ne_t₀ : F.s t₀ 0 ≠ 0 := hs0_nz t₀ ht₀ ht₀_ne
      have hs0_big : 100 ≤ ‖(C.aff 0 (F.s t₀ 0)).2‖ :=
        (C.hw0_nz (F.s t₀ 0) (F.hs_ball t₀ ht₀F 0) hs0_ne_t₀).2
      have hP0_ne : evalV3 (F.H t₀) 1 0 0 ≠ 0 := fun h0 => hs0_ne_t₀ (F.hs_uniq0 t₀ ht₀F h0)
      have hdeg_le : (cubicDetPoly (F.H t₀)).natDegree ≤ 12 :=
        le_trans (cubicDetPoly_natDegree_le (F.H t₀)) (by omega)
      let Z12 : Fin 12 → ℂ → ℂ × ℂ := fun j w => if h : j.1 < 11 then Z11 ⟨j.1, h⟩ w else A_loc 0 w
      have hQ12 : ∀ j w, qfPoly (Z12 j w).1 (Z12 j w).2 1 = 0 := fun j w => by
        dsimp only [Z12]; split_ifs with h
        · exact hQ11 ⟨j.1, h⟩ w
        · exact haff_on_Qf 0 _ (F.hs_ball (u w) (hu_F w) 0)
            (fun _ => hs0_nz (u w) (hu_mem w).1 (hu_mem w).2) (by simp)
      have hF12 : ∀ j w, evalV3 (H_loc w) (Z12 j w).1 (Z12 j w).2 1 = 0 := fun j w => by
        dsimp only [Z12]; split_ifs with h
        · exact hF11 ⟨j.1, h⟩ w
        · exact haff_H 0 (u w) (hu_F w)
            (fun _ => hs0_nz (u w) (hu_mem w).1 (hu_mem w).2) (by simp)
      have hZ12_diff : ∀ j : Fin 12, DifferentiableAt ℂ (fun w => (Z12 j w).1) t₀ ∧
          DifferentiableAt ℂ (fun w => (Z12 j w).2) t₀ := fun j => by
        by_cases h : j.1 < 11
        · simpa only [Z12, dite_eq_left h] using hZ11_diff ⟨j.1, h⟩
        · simpa only [Z12, dite_eq_right h] using
            ⟨(hA_deriv 0 (fun _ => hs0_ne_t₀)).1, (hA_deriv 0 (fun _ => hs0_ne_t₀)).2.1⟩
      have hInj12 : Function.Injective (fun j : Fin 12 => (Z12 j t₀).2) := by
        have hne11 : ∀ k : Fin 11, (Z11 k t₀).2 ≠ (A_loc 0 t₀).2 := fun k hk => by
          rw [hA_at 0] at hk
          by_cases h10 : k.1 < 10
          · have hlt : ‖(Z11 k t₀).2‖ < 60 := by rw [hZ11_lt10 k h10]; exact F.hy10_bound t₀ ht₀F ⟨k.1, h10⟩
            rw [hk] at hlt; linarith
          · have hk10 : k = 10 := Fin.ext (by omega)
            subst hk10; dsimp only [Z11] at hk; rw [hA_at 1] at hk
            exact F.hs01_sep t₀ ht₀F ht₀_ne hs0_ne_t₀ hk.symm
        intro a b hab; dsimp only [Z12] at hab
        by_cases ha : a.1 < 11 <;> by_cases hb : b.1 < 11
        · simp only [dite_eq_left ha, dite_eq_left hb] at hab
          exact Fin.ext (congrArg (fun x : Fin 11 => x.1) (hInj11 hab))
        · simp only [dite_eq_left ha, dite_eq_right hb] at hab; exact absurd hab (hne11 ⟨a.1, ha⟩)
        · simp only [dite_eq_right ha, dite_eq_left hb] at hab; exact absurd hab.symm (hne11 ⟨b.1, hb⟩)
        · exact Fin.ext (by omega)
      have hUnram12 : ∀ (j : Fin 12) (x : ℂ), qfPoly x (Z12 j t₀).2 1 = 0 → qfDx x (Z12 j t₀).2 1 ≠ 0 := by
        intro j
        by_cases h : j.1 < 11
        · simpa only [Z12, dite_eq_left h] using hUnram11 ⟨j.1, h⟩
        · simpa only [Z12, dite_eq_right h, hA_at 0] using qfDx_ne_zero_of_large_y hs0_big
      obtain ⟨_, hAll12, hSimple12⟩ := cubic_zeros_complete_and_simple (F.H t₀) (fun j => Z12 j t₀)
        hD_ne hdeg_le (fun j => hQ12 j t₀) (fun j => by rw [← hH_loc_t₀]; exact hF12 j t₀) hInj12 hUnram12
      have hreg12 : RegularAtInf (fun k => deriv (fun w => H_loc w k) t₀) (H_loc t₀) := by
        rw [hH_loc_t₀]
        exact ⟨Or.inl hP0_ne, Or.inl hP1_ne, Or.inl hP2_ne⟩
      have hAbel := cubic_family_abel_deriv_zero H_loc Z12 t₀
        (fun k => (F.hH_diff t₀ ht₀F k).congr_of_eventuallyEq (hH_ev.mono fun _ h => congrFun h k))
        hZ12_diff hQ12 hF12 (fun j => hUnram12 j _ (hQ12 j t₀))
        (fun j => by rw [hH_loc_t₀]; exact hSimple12 j) hInj12
        (fun x y hQ hF => by rw [hH_loc_t₀] at hF; exact hAll12 x y hQ hF) hUnram12 hreg12 i
      rw [Fin.sum_univ_castSucc] at hAbel
      have hZ12_cs : ∀ j : Fin 11, Z12 j.castSucc = Z11 j := fun j => funext fun w => by
        dsimp only [Z12]; exact dite_eq_left j.2
      have hZ12_last : Z12 (Fin.last 11) = A_loc 0 := funext fun w => by
        dsimp only [Z12]; exact dite_eq_right (by decide)
      simp only [hZ12_cs, hZ12_last] at hAbel
      rw [sum_fin11_expand] at hAbel
      dsimp only [Z11] at hAbel
      simp only [h0c, mul_zero, zero_add] at hAbel
      rw [hQ_at 0, hQ_at 1, hQ_at 2, hA_at 0, hA_at 1, hA_at 2, hQ_loc_d 0, hQ_loc_d 1, hQ_loc_d 2,
        (hA_deriv 0 (fun _ => hs0_ne_t₀)).2.2, (hA_deriv 1 (by simp)).2.2,
        (hA_deriv 2 (by simp)).2.2] at hAbel
      rw [Fin.sum_univ_three] at hQ_sum ⊢
      linear_combination hAbel - hQ_sum
  -- Extend deriv φ = 0 to t = 0 by analyticity/continuity, then integrate on the convex ball!
  have hφ_diffOn : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) δ₁) := fun w hw =>
    (hφ_hasDeriv w hw).differentiableAt.differentiableWithinAt
  have hφ_deriv0 : deriv φ 0 = 0 := by
    have hana : AnalyticAt ℂ φ 0 := hφ_diffOn.analyticAt (Metric.ball_mem_nhds 0 hδ₁)
    have hcont : ContinuousAt (deriv φ) 0 := hana.deriv.continuousAt
    have hseq : Tendsto (fun n : ℕ => ((δ₁ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun n : ℕ => δ₁ / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hval : (fun n : ℕ => deriv φ ((δ₁ / ((n : ℝ) + 2) : ℝ) : ℂ)) = fun _ => 0 := by
      funext n
      have hpos : 0 < δ₁ / ((n : ℝ) + 2) := by positivity
      have hlt : δ₁ / ((n : ℝ) + 2) < δ₁ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact hφ_deriv_nz _ (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
        exact hlt) (Complex.ofReal_ne_zero.mpr hpos.ne')
    have ht1 : Tendsto (fun n : ℕ => deriv φ ((δ₁ / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (deriv φ 0)) :=
      hcont.tendsto.comp hseq
    rw [hval] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  have hφ_all_deriv : ∀ w ∈ Metric.ball (0 : ℂ) δ₁, fderivWithin ℂ φ (Metric.ball (0 : ℂ) δ₁) w = 0 := by
    intro w hw
    have hd0 : deriv φ w = 0 := by
      by_cases hw0 : w = 0
      · subst hw0; exact hφ_deriv0
      · exact hφ_deriv_nz w hw hw0
    have hfd := (hφ_hasDeriv w hw).hasFDerivAt
    rw [← (hφ_hasDeriv w hw).deriv, hd0] at hfd
    rw [hfd.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn w hw)]
    ext; simp
  have hφ_eq : φ t = φ 0 :=
    (convex_ball (0 : ℂ) δ₁).is_const_of_fderivWithin_eq_zero hφ_diffOn hφ_all_deriv ht
      (Metric.mem_ball_self hδ₁)
  have hφ0 : φ 0 = 0 := by
    have haj0 : C.ajLoc 0 = 0 := by ext j; simp [CanonicalCharts.ajLoc, holoInt_zero]
    have hsp0 : Pi.single (M := fun _ : Fin 3 => ℂ) 2 (0 : ℂ) = 0 := Pi.single_zero 2
    simp [φ, F.hs0, hsp0, haj0]
  rw [hφ0] at hφ_eq
  exact sub_eq_zero.mp hφ_eq

/-! ## Section 3: Exact Divisor Relation Along `γ₂(t)` and Local Equivariance -/

private lemma mkPt_y_div_z_eq {a b c x y z : ℂ} (hc : c ≠ 0)
    (h1 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (h2 : qfPoly a b c = 0)
    (h3 : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (h4 : qfPoly x y z = 0)
    (hEq : Stage2.mkPt a b c h1 h2 = Stage2.mkPt x y z h3 h4) :
    z ≠ 0 ∧ y / z = b / c := by
  rcases Stage2.mkPt_eq_iff.mp hEq with ⟨u, hu, _, hy, hz⟩
  have hzn : z ≠ 0 := fun h0 => hc (by rw [h0, mul_zero] at hz; exact hz)
  refine ⟨hzn, ?_⟩
  rw [div_eq_div_iff hzn hc]
  apply mul_left_cancel₀ hu
  linear_combination -c * hy + b * hz

private lemma div_sum_fin12_split (f : Fin 12 → Stage2.Div ℂ) :
    ∑ k : Fin 12, f k = (∑ m : Fin 6, f ⟨m.1, by omega⟩) +
      (∑ l : Fin 3, f ⟨6 + l.1, by omega⟩) + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, add_zero]
  abel

private lemma divHom_cubic_eq_sum_fin12 {c : Fin 10 → ℂ} (hc : toV3 c ≠ 0)
    (pts : Fin 12 → Stage2.QfPoint ℂ) (hinj : Function.Injective pts)
    (hpos : ∀ k : Fin 12, 0 < Stage2.divHom 3 (toV3 c) hc (Stage2.ptPlace (pts k))) :
    Stage2.divHom 3 (toV3 c) hc = ∑ k : Fin 12, Finsupp.single (Stage2.ptPlace (pts k)) 1 := by
  have hpl_inj : Function.Injective (fun k : Fin 12 => Stage2.ptPlace (pts k)) :=
    (Stage2.ptPlace_injective ℂ).comp hinj
  let D : Stage2.Div ℂ := ∑ k : Fin 12, Finsupp.single (Stage2.ptPlace (pts k)) 1
  have hle : D ≤ Stage2.divHom 3 (toV3 c) hc := by
    intro w
    by_cases hw : ∃ k : Fin 12, Stage2.ptPlace (pts k) = w
    · rcases hw with ⟨k, rfl⟩
      have hDw : D (Stage2.ptPlace (pts k)) = 1 := by
        change (Finsupp.applyAddHom _) (∑ j : Fin 12, Finsupp.single (Stage2.ptPlace (pts j)) (1 : ℤ)) = 1
        rw [map_sum, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; exact Finsupp.single_eq_of_ne (fun h => hjk (hpl_inj h.symm))
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hDw]; have := hpos k; omega
    · push Not at hw
      have hDw : D w = 0 := by
        change (Finsupp.applyAddHom _) (∑ j : Fin 12, Finsupp.single (Stage2.ptPlace (pts j)) (1 : ℤ)) = 0
        rw [map_sum]; exact Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hw j).symm
      rw [hDw]; exact Stage2.divHom_nonneg 3 _ hc w
  exact (Stage2.eq_of_le_of_degDiv_eq hle (by
    rw [Stage2.degDiv_divHom]; dsimp [D]; rw [map_sum]
    simp [Stage2.degDiv_single, Stage2.placeDeg_ptPlace])).symm

private lemma divHom_pos_of_evalV3 {c : Fin 10 → ℂ} (hc : toV3 c ≠ 0)
    {x y z : ℂ} (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0)
    (h0 : evalV3 c x y z = 0) :
    0 < Stage2.divHom 3 (toV3 c) hc (Stage2.ptPlace (Stage2.mkPt x y z hne hQ)) :=
  (Stage2.divHom_ptPlace_pos_iff 3 _ hc x y z hne hQ).mpr (by rw [evalV_toV3]; exact h0)

set_option maxHeartbeats 800000 in
private theorem t2_complexExp_on_gamma2 :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ canonCharts.r₀ ∧
      ∀ t ∈ Metric.ball (0 : ℂ) δ₂,
        let u := canonCharts.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t)
        Stage2.T2Endo (complexExp_canon u) = complexExp_canon (matLinC3 Stage2.T2diffMatInt u) := by
  let C := canonCharts
  let A := canonAbelData
  obtain ⟨F⟩ := exists_t2CubicFamily C
  obtain ⟨δ₁, hδ₁, hδ₁_le, haj_eq⟩ := t2_ajLoc_eq_on_ball C F
  -- Continuity of ajLoc ∘ s and ajLoc ∘ single 2 at 0 to stay inside B(0, A.ε₁)
  have hs_aj_cont : ContinuousAt (fun t => C.ajLoc (F.s t)) 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    have h1 := (ajLoc_differentiableAt_comp C (F.hs_ball 0 (Metric.mem_ball_self F.hδ))
      (F.hs_diff 0 (Metric.mem_ball_self F.hδ)) i).continuousAt
    exact h1
  have hu_aj_cont : ContinuousAt (fun t => C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t)) 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    have hrew : (fun t => C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t) i) =
        fun t => holoInt (C.omegaPull 2 i) t := funext fun t => ajLoc_single2_eq C t i
    rw [hrew]
    exact (holoInt_hasDerivAt (C.omegaPull_smooth 2 i) (Metric.mem_ball_self C.hr₀)).continuousAt
  have haj0 : C.ajLoc 0 = 0 := by ext i; simp [CanonicalCharts.ajLoc, holoInt_zero]
  have hs_nhds : { t : ℂ | C.ajLoc (F.s t) ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ } ∈ 𝓝 (0 : ℂ) :=
    hs_aj_cont.preimage_mem_nhds (by rw [F.hs0, haj0]; exact Metric.ball_mem_nhds 0 A.hε₁_pos)
  have hu_nhds : { t : ℂ | C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t) ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ } ∈ 𝓝 (0 : ℂ) :=
    hu_aj_cont.preimage_mem_nhds (by rw [Pi.single_zero, haj0]; exact Metric.ball_mem_nhds 0 A.hε₁_pos)
  obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs_nhds hu_nhds)
  let δ₂ := min r_b δ₁
  have hδ₂ : 0 < δ₂ := lt_min hr_b hδ₁
  have hδ₂_le1 : δ₂ ≤ δ₁ := min_le_right _ _
  have hδ₂_leF : δ₂ ≤ F.δ := le_trans hδ₂_le1 hδ₁_le
  have hδ₂_leB : δ₂ ≤ F.B.r_br := le_trans hδ₂_leF F.hδ_le
  have hδ₂_leC : δ₂ ≤ C.r₀ := le_trans hδ₂_leB F.B.hr_br_le
  -- Compute divHom 3 (toV3 H0_T2) once!
  have hH0v_ne : toV3 H0_T2 ≠ 0 := by
    intro h0; have h := congrFun h0 (mon3ToRed 0); simp [toV3, mon3ToRed, redToMon3, H0_T2] at h
  let Rpt : Fin 6 → Stage2.QfPoint ℂ := fun m => Stage2.mkAffPt (R_pt_T2 m).1 (R_pt_T2 m).2 (R_pt_T2_on_Qf m)
  let Rdiv : Stage2.Div ℂ := ∑ m : Fin 6, Finsupp.single (Stage2.ptPlace (Rpt m)) 1
  have hQ0_aff : ∀ l : Fin 3, qfPoly (z0_T2 l)⁻¹ (yp0_T2 l / z0_T2 l) 1 = 0 := fun l => by
    have h := F.B.Q_aff_on_Qf l (Metric.mem_ball_self F.B.hr_br)
    simpa [T2BranchData.Q_aff, F.B.hz_0, F.B.hyp_0] using h
  let Q0pt : Fin 3 → Stage2.QfPoint ℂ := fun l => Stage2.mkAffPt (z0_T2 l)⁻¹ (yp0_T2 l / z0_T2 l) (hQ0_aff l)
  have hT2_P4 : Stage2.T2Place (Stage2.ptPlace P4_pt_C) =
      ∑ l : Fin 3, Finsupp.single (Stage2.ptPlace (Q0pt l)) 1 := by
    have hv := F.B.hvieta_hom 0 (Metric.mem_ball_self F.B.hr_br)
    simp only [add_zero, C.hw2_0, F.B.hz_0] at hv
    have hden0 : Stage2.t2Den (1 : ℂ) 1 1 ≠ 0 := by
      have := F.B.hden_ne 0 (Metric.mem_ball_self F.B.hr_br); simpa [C.hw2_0] using this
    have hp30 : Stage2.t2P3 (1 : ℂ) 1 1 ≠ 0 := by
      have := F.B.hp3_ne 0 (Metric.mem_ball_self F.B.hr_br); simpa [C.hw2_0] using this
    have hy0 : ∀ l : Fin 3, Stage2.t2YRel (1 : ℂ) 1 1 (yp0_T2 l) (z0_T2 l) = 0 := fun l => by
      have := F.B.hyrel l 0 (Metric.mem_ball_self F.B.hr_br); simpa [C.hw2_0, F.B.hz_0, F.B.hyp_0] using this
    exact (Stage2.T2Place_and_normRes_of_simple_roots (x0 := (1 : ℂ)) (y0 := 1) (z0 := 1)
      (Or.inl one_ne_zero) (by unfold qfPoly; ring) hden0 hp30 z0_T2 yp0_T2 z0_T2_ne_zero
      z0_T2_injective hv.1 hv.2.1 hv.2.2 hy0).1
  have hdiv_H0 : Stage2.divHom 3 (toV3 H0_T2) hH0v_ne =
      Rdiv + Stage2.T2Place (Stage2.ptPlace P4_pt_C) +
      Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
      Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
      Finsupp.single (Stage2.ptPlace P4_pt_C) 1 := by
    let pts0 : Fin 12 → Stage2.QfPoint ℂ := fun k =>
      match k with
      | 0 => Rpt 0 | 1 => Rpt 1 | 2 => Rpt 2 | 3 => Rpt 3 | 4 => Rpt 4 | 5 => Rpt 5
      | 6 => Q0pt 0 | 7 => Q0pt 1 | 8 => Q0pt 2
      | 9 => P4_pt_C | 10 => Stage2.P0_pt ℂ | 11 => Stage2.P1_pt ℂ
    have hy10 : ∀ (j : Fin 10) (x y z : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0),
        pts0 ⟨j.1, by omega⟩ = Stage2.mkPt x y z hne hQ → z ≠ 0 ∧ y / z = yBase10_T2 j := by
      intro j x y z hne hQ hEq
      have ha : ∀ a b hQb, Stage2.mkAffPt a b hQb = Stage2.mkPt x y z hne hQ → z ≠ 0 ∧ y / z = b :=
        fun a b hQb h => by simpa [div_one] using mkPt_y_div_z_eq one_ne_zero _ hQb hne hQ h
      fin_cases j
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
    have hpts0_inj : Function.Injective pts0 := by
      intro a b hab
      by_cases ha : a.1 < 10
      · by_cases hb : b.1 < 10
        · have hrep : ∃ x y z hne hQ, pts0 b = Stage2.mkPt x y z hne hQ :=
            Quotient.inductionOn (pts0 b) fun t => ⟨t.x, t.y, t.z, t.hne, t.hQ, rfl⟩
          rcases hrep with ⟨x, y, z, hne, hQ, hb_eq⟩
          have h1 := (hy10 ⟨a.1, ha⟩ x y z hne hQ (hab.trans hb_eq)).2
          have h2 := (hy10 ⟨b.1, hb⟩ x y z hne hQ hb_eq).2
          exact Fin.ext (congrArg (fun u : Fin 10 => u.1) (yBase10_T2_injective (h1.symm.trans h2)))
        · exfalso
          have hb' : b = 10 ∨ b = 11 := by omega
          rcases hb' with rfl | rfl
          · exact (hy10 ⟨a.1, ha⟩ 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) hab).1 rfl
          · exact (hy10 ⟨a.1, ha⟩ 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring) hab).1 rfl
      · by_cases hb : b.1 < 10
        · exfalso
          have ha' : a = 10 ∨ a = 11 := by omega
          rcases ha' with rfl | rfl
          · exact (hy10 ⟨b.1, hb⟩ 1 0 0 (Or.inl one_ne_zero) (by unfold qfPoly; ring) hab.symm).1 rfl
          · exact (hy10 ⟨b.1, hb⟩ 0 1 0 (Or.inr (Or.inl one_ne_zero)) (by unfold qfPoly; ring) hab.symm).1 rfl
        · have ha' : a = 10 ∨ a = 11 := by omega
          have hb' : b = 10 ∨ b = 11 := by omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · rfl
          · exfalso; rcases Stage2.mkPt_eq_iff.mp hab with ⟨_, _, hx, _, _⟩; simp at hx
          · exfalso; rcases Stage2.mkPt_eq_iff.mp hab.symm with ⟨_, _, hx, _, _⟩; simp at hx
          · rfl
    have hpos0 : ∀ k : Fin 12, 0 < Stage2.divHom 3 (toV3 H0_T2) hH0v_ne (Stage2.ptPlace (pts0 k)) := by
      have hQ0_van : ∀ l : Fin 3, evalV3 H0_T2 (z0_T2 l)⁻¹ (yp0_T2 l / z0_T2 l) 1 = 0 := fun l => by
        have h := evalV3_homog H0_T2 (z0_T2 l)⁻¹ 1 (yp0_T2 l) (z0_T2 l)
        rw [z0_yp0_T2_H0 l, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (z0_T2_ne_zero l)] at h
        exact h
      intro k
      match k with
      | 0 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (R_pt_T2_H0 0)
      | 1 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (R_pt_T2_H0 1)
      | 2 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (R_pt_T2_H0 2)
      | 3 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (R_pt_T2_H0 3)
      | 4 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (R_pt_T2_H0 4)
      | 5 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (R_pt_T2_H0 5)
      | 6 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (hQ0_van 0)
      | 7 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (hQ0_van 1)
      | 8 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (hQ0_van 2)
      | 9 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (by simp [evalV3, H0_T2]; norm_num)
      | 10 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (by simp [evalV3, H0_T2])
      | 11 => exact divHom_pos_of_evalV3 hH0v_ne _ _ (by simp [evalV3, H0_T2])
    rw [divHom_cubic_eq_sum_fin12 hH0v_ne pts0 hpts0_inj hpos0, hT2_P4, div_sum_fin12_split]
    have hR : (∑ m : Fin 6, Finsupp.single (Stage2.ptPlace (pts0 ⟨m.1, by omega⟩)) (1 : ℤ)) = Rdiv :=
      Finset.sum_congr rfl fun m _ => by fin_cases m <;> rfl
    have hQ : (∑ l : Fin 3, Finsupp.single (Stage2.ptPlace (pts0 ⟨6 + l.1, by omega⟩)) (1 : ℤ)) =
        ∑ l : Fin 3, Finsupp.single (Stage2.ptPlace (Q0pt l)) 1 :=
      Finset.sum_congr rfl fun l _ => by fin_cases l <;> rfl
    have h9 : pts0 9 = P4_pt_C := rfl
    have h10 : pts0 10 = Stage2.P0_pt ℂ := rfl
    have h11 : pts0 11 = Stage2.P1_pt ℂ := rfl
    rw [hR, hQ, h9, h10, h11]; abel
  refine ⟨δ₂, hδ₂, hδ₂_leC, fun t ht => ?_⟩
  intro u
  by_cases ht0 : t = 0
  · subst ht0
    have hu0 : u = 0 := by
      change C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 (0 : ℂ)) = 0
      rw [Pi.single_zero, haj0]
    rw [hu0, map_zero, map_zero, map_zero, map_zero]
  · have ht1 : t ∈ Metric.ball 0 δ₁ := Metric.ball_subset_ball hδ₂_le1 ht
    have htF : t ∈ Metric.ball 0 F.δ := Metric.ball_subset_ball hδ₂_leF ht
    have htB : t ∈ Metric.ball 0 F.B.r_br := Metric.ball_subset_ball hδ₂_leB ht
    have htC : t ∈ Metric.ball 0 C.r₀ := Metric.ball_subset_ball hδ₂_leC ht
    have hHtv_ne : toV3 (F.H t) ≠ 0 := by
      intro h0
      have h := congrFun h0 (mon3ToRed 0)
      have h4 : F.H t 0 = 4 := by rw [F.hH_eq]; exact Fin.cons_zero 4 _
      simp [toV3, mon3ToRed, redToMon3, h4] at h
    let Qt : Fin 3 → Stage2.QfPoint ℂ := fun l =>
      Stage2.mkAffPt (F.B.Q_aff l t).1 (F.B.Q_aff l t).2 (F.B.Q_aff_on_Qf l htB)
    have hT2_t : Stage2.T2Place (Stage2.ptPlace (gammaPt C 2 t htC)) =
        ∑ l : Fin 3, Finsupp.single (Stage2.ptPlace (Qt l)) 1 := by
      have hv := F.B.hvieta_hom t htB
      have hres := (Stage2.T2Place_and_normRes_of_simple_roots (x0 := (1 : ℂ)) (y0 := 1 + t) (z0 := C.w₂ t)
        (Or.inl one_ne_zero) (C.hw2_on t htC).1 (F.B.hden_ne t htB) (F.B.hp3_ne t htB)
        (fun l => F.B.z_br l t) (fun l => F.B.yp_br l t)
        (fun l => F.B.hz_ne l t htB) (F.B.hz_inj t htB)
        hv.1 hv.2.1 hv.2.2 (fun l => F.B.hyrel l t htB)).1
      simpa [gammaPt, ptOfVec, CanonicalCharts.γ, Qt, T2BranchData.Q_aff] using hres
    -- Build the 12 distinct zeros of F.H t!
    let pts_t : Fin 12 → Stage2.QfPoint ℂ := fun k =>
      match k with
      | 0 => Rpt 0 | 1 => Rpt 1 | 2 => Rpt 2 | 3 => Rpt 3 | 4 => Rpt 4 | 5 => Rpt 5
      | 6 => Qt 0 | 7 => Qt 1 | 8 => Qt 2
      | 9 => gammaPt C 2 (F.s t 2) (F.hs_ball t htF 2)
      | 10 => gammaPt C 1 (F.s t 1) (F.hs_ball t htF 1)
      | 11 => gammaPt C 0 (F.s t 0) (F.hs_ball t htF 0)
    have hy10_t : ∀ (j : Fin 10) (x y z : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0),
        pts_t ⟨j.1, by omega⟩ = Stage2.mkPt x y z hne hQ →
        z ≠ 0 ∧ y / z = (match j with
          | 0 => (R_pt_T2 0).2 | 1 => (R_pt_T2 1).2 | 2 => (R_pt_T2 2).2
          | 3 => (R_pt_T2 3).2 | 4 => (R_pt_T2 4).2 | 5 => (R_pt_T2 5).2
          | 6 => (F.B.Q_aff 0 t).2 | 7 => (F.B.Q_aff 1 t).2 | 8 => (F.B.Q_aff 2 t).2
          | 9 => (C.aff 2 (F.s t 2)).2) := by
      intro j x y z hne hQ hEq
      have ha : ∀ a b hQb, Stage2.mkAffPt a b hQb = Stage2.mkPt x y z hne hQ → z ≠ 0 ∧ y / z = b :=
        fun a b hQb h => by simpa [div_one] using mkPt_y_div_z_eq one_ne_zero _ hQb hne hQ h
      fin_cases j
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact ha _ _ _ hEq
      · exact mkPt_y_div_z_eq (C.hw2_nz (F.s t 2) (F.hs_ball t htF 2)).1 _ _ hne hQ hEq
    have hs1_ne : F.s t 1 ≠ 0 := F.hs1_ne t htF ht0
    have hs1_big : 100 ≤ ‖1 / F.s t 1‖ := by
      rw [norm_div, norm_one]
      have hle : ‖F.s t 1‖ < 1 / 200 :=
        lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using F.hs_ball t htF 1) C.hr₀_le
      rw [le_div_iff₀ (norm_pos_iff.mpr hs1_ne)]; linarith
    have hy10_10 : ∀ (x y z : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hQ : qfPoly x y z = 0),
        pts_t 10 = Stage2.mkPt x y z hne hQ → z ≠ 0 ∧ y / z = 1 / F.s t 1 := fun x y z hne hQ hEq =>
      mkPt_y_div_z_eq hs1_ne _ _ hne hQ hEq
    have hpts_t_inj : Function.Injective pts_t := by
      intro a b hab
      have hrep_b : ∃ x y z hne hQ, pts_t b = Stage2.mkPt x y z hne hQ :=
        Quotient.inductionOn (pts_t b) fun q => ⟨q.x, q.y, q.z, q.hne, q.hQ, rfl⟩
      rcases hrep_b with ⟨x, y, z, hne, hQ, hb_eq⟩
      by_cases ha : a.1 < 10
      · by_cases hb : b.1 < 10
        · have h1 := (hy10_t ⟨a.1, ha⟩ x y z hne hQ (hab.trans hb_eq)).2
          have h2 := (hy10_t ⟨b.1, hb⟩ x y z hne hQ hb_eq).2
          exact Fin.ext (congrArg (fun u : Fin 10 => u.1) (F.hy10_inj t htF (h1.symm.trans h2)))
        · exfalso
          have h1 := hy10_t ⟨a.1, ha⟩ x y z hne hQ (hab.trans hb_eq)
          have hlt : ‖y / z‖ < 60 := by rw [h1.2]; exact F.hy10_bound t htF ⟨a.1, ha⟩
          have hb' : b = 10 ∨ b = 11 := by omega
          rcases hb' with rfl | rfl
          · have h2 := hy10_10 x y z hne hQ hb_eq; rw [h2.2] at hlt; linarith
          · by_cases hs0 : F.s t 0 = 0
            · rcases Stage2.mkPt_eq_iff.mp (hb_eq.symm) with ⟨c, _, _, _, hz⟩
              simp [CanonicalCharts.γ, hs0, C.hw0_0] at hz
              exact h1.1 (by linear_combination hz)
            · have hw0 := C.hw0_nz (F.s t 0) (F.hs_ball t htF 0) hs0
              have hyz : y / z = F.s t 0 / C.w₀ (F.s t 0) := (mkPt_y_div_z_eq hw0.1 _ _ hne hQ hb_eq).2
              rw [hyz] at hlt; linarith [hw0.2]
      · by_cases hb : b.1 < 10
        · exfalso
          have h2 := hy10_t ⟨b.1, hb⟩ x y z hne hQ hb_eq
          have hlt : ‖y / z‖ < 60 := by rw [h2.2]; exact F.hy10_bound t htF ⟨b.1, hb⟩
          have ha' : a = 10 ∨ a = 11 := by omega
          rcases ha' with rfl | rfl
          · have h1 := hy10_10 x y z hne hQ (hab.trans hb_eq); rw [h1.2] at hlt; linarith
          · by_cases hs0 : F.s t 0 = 0
            · rcases Stage2.mkPt_eq_iff.mp ((hab.trans hb_eq).symm) with ⟨c, _, _, _, hz⟩
              simp [CanonicalCharts.γ, hs0, C.hw0_0] at hz
              exact h2.1 (by linear_combination hz)
            · have hw0 := C.hw0_nz (F.s t 0) (F.hs_ball t htF 0) hs0
              have hyz : y / z = F.s t 0 / C.w₀ (F.s t 0) := (mkPt_y_div_z_eq hw0.1 _ _ hne hQ (hab.trans hb_eq)).2
              rw [hyz] at hlt; linarith [hw0.2]
        · have ha' : a = 10 ∨ a = 11 := by omega
          have hb' : b = 10 ∨ b = 11 := by omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · rfl
          · exfalso
            have h1 := hy10_10 x y z hne hQ (hab.trans hb_eq)
            by_cases hs0 : F.s t 0 = 0
            · rcases Stage2.mkPt_eq_iff.mp hb_eq.symm with ⟨c, _, _, _, hz⟩
              simp [CanonicalCharts.γ, hs0, C.hw0_0] at hz
              exact h1.1 (by linear_combination hz)
            · have hw0 := C.hw0_nz (F.s t 0) (F.hs_ball t htF 0) hs0
              have hyz : y / z = F.s t 0 / C.w₀ (F.s t 0) := (mkPt_y_div_z_eq hw0.1 _ _ hne hQ hb_eq).2
              exact F.hs01_sep t htF ht0 hs0 (hyz.symm.trans h1.2)
          · exfalso
            have h2 := hy10_10 x y z hne hQ hb_eq
            by_cases hs0 : F.s t 0 = 0
            · rcases Stage2.mkPt_eq_iff.mp (hab.trans hb_eq).symm with ⟨c, _, _, _, hz⟩
              simp [CanonicalCharts.γ, hs0, C.hw0_0] at hz
              exact h2.1 (by linear_combination hz)
            · have hw0 := C.hw0_nz (F.s t 0) (F.hs_ball t htF 0) hs0
              have hyz : y / z = F.s t 0 / C.w₀ (F.s t 0) := (mkPt_y_div_z_eq hw0.1 _ _ hne hQ (hab.trans hb_eq)).2
              exact F.hs01_sep t htF ht0 hs0 (hyz.symm.trans h2.2)
          · rfl
    have hpos_t : ∀ k : Fin 12, 0 < Stage2.divHom 3 (toV3 (F.H t)) hHtv_ne (Stage2.ptPlace (pts_t k)) := by
      have hQt_van : ∀ l : Fin 3, evalV3 (F.H t) (F.B.Q_aff l t).1 (F.B.Q_aff l t).2 1 = 0 := fun l => by
        have h := evalV3_homog (F.H t) (F.B.z_br l t)⁻¹ 1 (F.B.yp_br l t) (F.B.z_br l t)
        rw [F.hH_Q t htF l, mul_zero, mul_one, ← div_eq_inv_mul, inv_mul_cancel₀ (F.B.hz_ne l t htB)] at h
        exact h
      intro k
      match k with
      | 0 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hH_R t htF 0)
      | 1 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hH_R t htF 1)
      | 2 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hH_R t htF 2)
      | 3 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hH_R t htF 3)
      | 4 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hH_R t htF 4)
      | 5 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hH_R t htF 5)
      | 6 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (hQt_van 0)
      | 7 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (hQt_van 1)
      | 8 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (hQt_van 2)
      | 9 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hs_zero t htF 2)
      | 10 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hs_zero t htF 1)
      | 11 => exact divHom_pos_of_evalV3 hHtv_ne _ _ (F.hs_zero t htF 0)
    have hdiv_Ht : Stage2.divHom 3 (toV3 (F.H t)) hHtv_ne =
        Rdiv + Stage2.T2Place (Stage2.ptPlace (gammaPt C 2 t htC)) +
        Finsupp.single (Stage2.ptPlace (gammaPt C 0 (F.s t 0) (F.hs_ball t htF 0))) 1 +
        Finsupp.single (Stage2.ptPlace (gammaPt C 1 (F.s t 1) (F.hs_ball t htF 1))) 1 +
        Finsupp.single (Stage2.ptPlace (gammaPt C 2 (F.s t 2) (F.hs_ball t htF 2))) 1 := by
      rw [divHom_cubic_eq_sum_fin12 hHtv_ne pts_t hpts_t_inj hpos_t, hT2_t, div_sum_fin12_split]
      have hR : (∑ m : Fin 6, Finsupp.single (Stage2.ptPlace (pts_t ⟨m.1, by omega⟩)) (1 : ℤ)) = Rdiv :=
        Finset.sum_congr rfl fun m _ => by fin_cases m <;> rfl
      have hQ : (∑ l : Fin 3, Finsupp.single (Stage2.ptPlace (pts_t ⟨6 + l.1, by omega⟩)) (1 : ℤ)) =
          ∑ l : Fin 3, Finsupp.single (Stage2.ptPlace (Qt l)) 1 :=
        Finset.sum_congr rfl fun l _ => by fin_cases l <;> rfl
      have h9 : pts_t 9 = gammaPt C 2 (F.s t 2) (F.hs_ball t htF 2) := rfl
      have h10 : pts_t 10 = gammaPt C 1 (F.s t 1) (F.hs_ball t htF 1) := rfl
      have h11 : pts_t 11 = gammaPt C 0 (F.s t 0) (F.hs_ball t htF 0) := rfl
      rw [hR, hQ, h9, h10, h11]; abel
    -- Subtract div(H_t) - div(H_0) in Pic0 ℂ!
    have hprin := Stage2.divHom_sub_mem_Prin 3 (toV3 (F.H t)) (toV3 H0_T2) hHtv_ne hH0v_ne
    have hsingle_ball : ∀ j : Fin 3, Pi.single (M := fun _ : Fin 3 => ℂ) 2 t j ∈ Metric.ball (0 : ℂ) C.r₀ :=
      fun j => by
        match j with
        | 0 => simp [Metric.mem_ball_self C.hr₀]
        | 1 => simp [Metric.mem_ball_self C.hr₀]
        | 2 => simp [htC]
    have hsum_pic : Stage2.T2Endo (divOfT C (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t) hsingle_ball) +
        divOfT C (F.s t) (F.hs_ball t htF) = 0 := by
      rw [divOfT_single_2 C htC, Stage2.jEmb, Stage2.jEmb, ← Stage2.mkPic0_sub,
        Stage2.T2Endo_mkPic0, divOfT_eq_mkPic0, ← Stage2.mkPic0_add]
      refine (mkPic0_congr ?_).trans hprin
      rw [hdiv_Ht, hdiv_H0]
      have hsub_t2 : Stage2.T2Div
          ((Finsupp.single (Stage2.ptPlace (gammaPt C 2 t htC)) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) -
           (Finsupp.single (Stage2.ptPlace P4_pt_C) 1 - Finsupp.single (Stage2.Place.inf .P0) 1)) =
          Stage2.T2Place (Stage2.ptPlace (gammaPt C 2 t htC)) - Stage2.T2Place (Stage2.ptPlace P4_pt_C) := by
        have h1 : (Finsupp.single (Stage2.ptPlace (gammaPt C 2 t htC)) (1 : ℤ) - Finsupp.single (Stage2.Place.inf .P0) 1) -
            (Finsupp.single (Stage2.ptPlace P4_pt_C) 1 - Finsupp.single (Stage2.Place.inf .P0) 1) =
            Finsupp.single (Stage2.ptPlace (gammaPt C 2 t htC)) 1 - Finsupp.single (Stage2.ptPlace P4_pt_C) 1 := by abel
        rw [h1, map_sub, Stage2.T2Div_single_one, Stage2.T2Div_single_one]
      rw [hsub_t2]; abel
    have hmem_s := (hr_b_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).1
    have hmem_u := (hr_b_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).2
    have hcu := complexExp_canon_ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t) hsingle_ball hmem_u
    have hcs := complexExp_canon_ajLoc (F.s t) (F.hs_ball t htF) hmem_s
    change Stage2.T2Endo (complexExp_canon (C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t))) =
      complexExp_canon (matLinC3 Stage2.T2diffMatInt (C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t)))
    rw [hcu, eq_neg_of_add_eq_zero_left hsum_pic, ← hcs, ← map_neg, haj_eq t ht1]

/-! ## Section 4: 3-Point Open-Mapping Extension and Global `T2Endo_complexExp_canon` -/

set_option maxHeartbeats 400000 in
/-- **Export 1**: Global complex Abel-Jacobi equivariance of the Hecke operator `T₂` on `ℂ³`. -/
theorem T2Endo_complexExp_canon (v : Fin 3 → ℂ) :
    Stage2.T2Endo (complexExp_canon v) = complexExp_canon (matLinC3 Stage2.T2diffMatInt v) := by
  let C := canonCharts
  obtain ⟨δ₂, hδ₂, hδ₂_le, hloc⟩ := t2_complexExp_on_gamma2
  let u : ℂ → (Fin 3 → ℂ) := fun t => C.ajLoc (Pi.single (M := fun _ : Fin 3 => ℂ) 2 t)
  -- Step 1: Find ε ∈ B(0, δ₂ / 2) with g(ε) := C.w₂ (2*ε) - 2*C.w₂ ε + 1 ≠ 0!
  let g : ℂ → ℂ := fun ε => C.w₂ (2 * ε) - 2 * C.w₂ ε + 1
  have hg_ex : ∃ ε ∈ Metric.ball (0 : ℂ) (δ₂ / 2), g ε ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev : g =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < δ₂ / 2)] with ε hε using hall ε hε
    have hd1 : ∀ᶠ ε in 𝓝 (0 : ℂ), deriv g ε = 2 * deriv C.w₂ (2 * ε) - 2 * deriv C.w₂ ε := by
      filter_upwards [Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < δ₂ / 2)] with ε hε
      have hε0 : ε ∈ Metric.ball 0 C.r₀ := by
        rw [Metric.mem_ball, dist_zero_right] at hε ⊢; linarith
      have h2ε0 : 2 * ε ∈ Metric.ball 0 C.r₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_ofNat]
        have : ‖ε‖ < δ₂ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hε
        linarith
      have h1 : HasDerivAt (fun x => C.w₂ (2 * x)) (deriv C.w₂ (2 * ε) * 2) ε :=
        HasDerivAt.comp (h := fun x : ℂ => 2 * x) ε (C.hw2_on (2 * ε) h2ε0).2.2.differentiableAt.hasDerivAt
          (by simpa using (hasDerivAt_id ε).const_mul (2 : ℂ))
      have h2 : HasDerivAt (fun x => 2 * C.w₂ x) (2 * deriv C.w₂ ε) ε :=
        (C.hw2_on ε hε0).2.2.differentiableAt.hasDerivAt.const_mul 2
      have h3 := (h1.sub h2).add (hasDerivAt_const ε (1 : ℂ))
      exact h3.deriv.trans (by ring)
    have hdd_g : HasDerivAt (deriv g) (2 * deriv (deriv C.w₂) 0) 0 := by
      have hw2_d_sm : ContDiffOn ℂ 1 (deriv C.w₂) (Metric.ball 0 C.r₀) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : ℕ∞)) Metric.isOpen_ball).mp
          (C.hw2_sm.of_le (by simp))).2.2
      have hwd0 : HasDerivAt (deriv C.w₂) (deriv (deriv C.w₂) 0) 0 :=
        ((hw2_d_sm.differentiableOn (by simp)).differentiableAt (Metric.ball_mem_nhds 0 C.hr₀)).hasDerivAt
      have h1 : HasDerivAt (fun x => 2 * deriv C.w₂ (2 * x)) (2 * (deriv (deriv C.w₂) 0 * 2)) 0 := by
        have hcomp : HasDerivAt (deriv C.w₂ ∘ fun x : ℂ => 2 * x) (deriv (deriv C.w₂) 0 * 2) 0 :=
          HasDerivAt.comp (0 : ℂ) (by simpa only [mul_zero] using hwd0)
            (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ))
        exact hcomp.const_mul 2
      have h2 : HasDerivAt (fun x => 2 * deriv C.w₂ x) (2 * deriv (deriv C.w₂) 0) 0 := hwd0.const_mul 2
      exact ((h1.sub h2).congr_of_eventuallyEq hd1).congr_deriv (by ring)
    have hd_zero : deriv g =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
      (hev.deriv).trans (Filter.Eventually.of_forall fun x => deriv_const x (0 : ℂ))
    have h0 : 2 * deriv (deriv C.w₂) 0 = 0 :=
      hdd_g.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hd_zero)
    rw [C.hw2_dd0] at h0; norm_num at h0
  obtain ⟨ε, hε_ball, hgε_ne⟩ := hg_ex
  have hε_ne : ε ≠ 0 := by
    rintro rfl; apply hgε_ne; simp [g, C.hw2_0]; norm_num
  -- Step 2: 3-point map Φ(p) = u(p 0) + u(p 1) + u(p 2) has invertible strict derivative at p₀ = ![0, ε, 2*ε]!
  let Φ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun p => u (p 0) + u (p 1) + u (p 2)
  let p₀ : Fin 3 → ℂ := ![0, ε, 2 * ε]
  have hp₀_ball : ∀ j : Fin 3, p₀ j ∈ Metric.ball (0 : ℂ) δ₂ := fun j => by
    have hεn : ‖ε‖ < δ₂ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hε_ball
    match j with
    | 0 => simp [p₀, hδ₂]
    | 1 => rw [Metric.mem_ball, dist_zero_right]; change ‖ε‖ < δ₂; linarith
    | 2 =>
      rw [Metric.mem_ball, dist_zero_right]; change ‖2 * ε‖ < δ₂
      rw [norm_mul, Complex.norm_ofNat]; linarith
  have hp₀_r0 : ∀ j : Fin 3, p₀ j ∈ Metric.ball (0 : ℂ) C.r₀ :=
    fun j => Metric.ball_subset_ball hδ₂_le (hp₀_ball j)
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => C.omegaPull 2 i (p₀ j)
  have hM_det_ne : M.det ≠ 0 := by
    set d0 := qfDz 1 (1 + p₀ 0) (C.w₂ (p₀ 0))
    set d1 := qfDz 1 (1 + p₀ 1) (C.w₂ (p₀ 1))
    set d2 := qfDz 1 (1 + p₀ 2) (C.w₂ (p₀ 2))
    have hd0 : d0 ≠ 0 := (C.hw2_on (p₀ 0) (hp₀_r0 0)).2.1
    have hd1 : d1 ≠ 0 := (C.hw2_on (p₀ 1) (hp₀_r0 1)).2.1
    have hd2 : d2 ≠ 0 := (C.hw2_on (p₀ 2) (hp₀_r0 2)).2.1
    have hdet_alg : ∀ (a0 a1 a2 w1 w2 : ℂ), a0 ≠ 0 → a1 ≠ 0 → a2 ≠ 0 →
        (1 / a0) * ((1 + ε) / a1) * (w2 / a2) -
        (1 / a0) * ((1 + 2 * ε) / a2) * (w1 / a1) -
        (1 / a1) * (1 / a0) * (w2 / a2) +
        (1 / a1) * ((1 + 2 * ε) / a2) * (1 / a0) +
        (1 / a2) * (1 / a0) * (w1 / a1) -
        (1 / a2) * ((1 + ε) / a1) * (1 / a0) =
        (ε * (w2 - 2 * w1 + 1)) / (a0 * a1 * a2) := fun a0 a1 a2 w1 w2 ha0 ha1 ha2 => by
      field_simp [ha0, ha1, ha2]; ring
    have hdet_eq : M.det = (ε * g ε) / (d0 * d1 * d2) := by
      rw [Matrix.det_fin_three]
      change (1 / d0) * ((1 + ε) / d1) * (C.w₂ (2 * ε) / d2) -
        (1 / d0) * ((1 + 2 * ε) / d2) * (C.w₂ ε / d1) -
        (1 / d1) * ((1 + 0) / d0) * (C.w₂ (2 * ε) / d2) +
        (1 / d1) * ((1 + 2 * ε) / d2) * (C.w₂ 0 / d0) +
        (1 / d2) * ((1 + 0) / d0) * (C.w₂ ε / d1) -
        (1 / d2) * ((1 + ε) / d1) * (C.w₂ 0 / d0) = _
      rw [add_zero, C.hw2_0]
      exact hdet_alg d0 d1 d2 (C.w₂ ε) (C.w₂ (2 * ε)) hd0 hd1 hd2
    rw [hdet_eq]
    exact div_ne_zero (mul_ne_zero hε_ne hgε_ne) (mul_ne_zero (mul_ne_zero hd0 hd1) hd2)
  let L_equiv : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := M.mulVec
        invFun := M⁻¹.mulVec
        map_add' := fun a b => Matrix.mulVec_add M a b
        map_smul' := fun c a => Matrix.mulVec_smul M c a
        left_inv := fun w => by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det_ne), Matrix.one_mulVec]
        right_inv := fun w => by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM_det_ne), Matrix.one_mulVec] }
  have hΦ_strict : HasStrictFDerivAt Φ (L_equiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) p₀ := by
    have hL_pi : (L_equiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) =
        ContinuousLinearMap.pi fun i =>
          ∑ j : Fin 3, C.omegaPull 2 i (p₀ j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j := by
      ext w i
      simp [L_equiv, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hL_pi, hasStrictFDerivAt_pi]
    intro i
    have hrew : (fun p : Fin 3 → ℂ => Φ p i) =
        fun p => ∑ j : Fin 3, holoInt (C.omegaPull 2 i) (p j) := by
      ext p; simp [Φ, u, ajLoc_single2_eq, Fin.sum_univ_three]
    rw [hrew]
    refine HasStrictFDerivAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun j (p : Fin 3 → ℂ) => holoInt (C.omegaPull 2 i) (p j))
      (A' := fun j => C.omegaPull 2 i (p₀ j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j)
      fun j _ => ?_
    have hd := (holoInt_hasStrictDerivAt (C.omegaPull_smooth 2 i) (hp₀_r0 j)).hasStrictFDerivAt
    have hproj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).hasStrictFDerivAt (x := p₀)
    have hcomp := HasStrictFDerivAt.comp (f := fun p : Fin 3 → ℂ => p j)
      (g := holoInt (C.omegaPull 2 i)) p₀ hd hproj
    refine hcomp.congr_fderiv ?_
    ext w; simp [mul_comm]
  -- Step 3: Local open-mapping neighborhood around Φ(p₀), then translate to ball 0 ρ, then scale to all ℂ³!
  let hΦ := hΦ_strict.toOpenPartialHomeomorph Φ
  have hp₀_src : p₀ ∈ hΦ.source := hΦ_strict.mem_toOpenPartialHomeomorph_source
  have hΦp₀_tgt : Φ p₀ ∈ hΦ.target := hΦ.map_source hp₀_src
  have hsymm_p₀ : hΦ.symm (Φ p₀) = p₀ := hΦ.left_inv hp₀_src
  have hp₀_ball3 : p₀ ∈ Metric.ball (0 : Fin 3 → ℂ) δ₂ := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ₂]
    intro j; simpa [Metric.mem_ball, dist_zero_right] using hp₀_ball j
  have hsymm_cont : ContinuousAt hΦ.symm (Φ p₀) :=
    hΦ.continuousOn_invFun.continuousAt (hΦ.open_target.mem_nhds hΦp₀_tgt)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hΦ.open_target.mem_nhds hΦp₀_tgt)
      (hsymm_cont.preimage_mem_nhds (by rw [hsymm_p₀]; exact Metric.isOpen_ball.mem_nhds hp₀_ball3)))
  -- Both AddMonoidHoms agree on Metric.ball (Φ p₀) ρ!
  have hball_shift : ∀ w ∈ Metric.ball (Φ p₀) ρ,
      Stage2.T2Endo (complexExp_canon w) = complexExp_canon (matLinC3 Stage2.T2diffMatInt w) := by
    intro w hw
    have hmem := hρ_sub hw
    let q := hΦ.symm w
    have hΦq : Φ q = w := hΦ.right_inv hmem.1
    have hq_j : ∀ j : Fin 3, q j ∈ Metric.ball (0 : ℂ) δ₂ := fun j => by
      have hqb : q ∈ Metric.ball (0 : Fin 3 → ℂ) δ₂ := hmem.2
      rw [Metric.mem_ball, dist_zero_right] at hqb ⊢
      exact lt_of_le_of_lt (norm_le_pi_norm q j) hqb
    rw [← hΦq]
    dsimp only [Φ]
    have hq0 : Stage2.T2Endo (complexExp_canon (u (q 0))) =
        complexExp_canon (matLinC3 Stage2.T2diffMatInt (u (q 0))) := hloc (q 0) (hq_j 0)
    have hq1 : Stage2.T2Endo (complexExp_canon (u (q 1))) =
        complexExp_canon (matLinC3 Stage2.T2diffMatInt (u (q 1))) := hloc (q 1) (hq_j 1)
    have hq2 : Stage2.T2Endo (complexExp_canon (u (q 2))) =
        complexExp_canon (matLinC3 Stage2.T2diffMatInt (u (q 2))) := hloc (q 2) (hq_j 2)
    simp only [map_add, hq0, hq1, hq2]
  -- Subtract Φ p₀ to get agreement on Metric.ball 0 ρ!
  have hball_zero : ∀ d ∈ Metric.ball (0 : Fin 3 → ℂ) ρ,
      Stage2.T2Endo (complexExp_canon d) = complexExp_canon (matLinC3 Stage2.T2diffMatInt d) := by
    intro d hd
    have h1 := hball_shift (Φ p₀ + d) (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_ball, dist_zero_right] using hd)
    have h0 := hball_shift (Φ p₀) (Metric.mem_ball_self hρ)
    have hsub := congrArg₂ (· - ·) h1 h0
    simpa only [map_add, add_sub_cancel_left] using hsub
  -- Scale by N : ℕ with ‖v‖ / N < ρ!
  obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / ρ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    have : 0 ≤ ‖v‖ / ρ := div_nonneg (norm_nonneg v) hρ.le
    linarith
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_C_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let d : Fin 3 → ℂ := (N : ℂ)⁻¹ • v
  have hd_ball : d ∈ Metric.ball (0 : Fin 3 → ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [d]
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact (div_lt_iff₀ hN_real_pos).mpr ((div_lt_iff₀ hρ).mp hN |>.trans_eq (mul_comm _ _))
  have hv_eq : v = N • d := by
    ext j
    simp only [d, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hN_C_ne]
  have hmat_nsmul : matLinC3 Stage2.T2diffMatInt (N • d) = N • matLinC3 Stage2.T2diffMatInt d :=
    map_nsmul (matLinC3 Stage2.T2diffMatInt) N d
  rw [hv_eq, hmat_nsmul, map_nsmul, map_nsmul, map_nsmul, hball_zero d hd_ball]

/-! ## Section 5: Torus Index of `π₇` and Characteristic Polynomial Relations -/

/-- **Export 2**: Global complex Abel-Jacobi equivariance of `π₇ = T₂ + 3` on `ℂ³`. -/
theorem pi7Endo_complexExp_canon (v : Fin 3 → ℂ) :
    Stage2.pi7Endo (complexExp_canon v) =
      complexExp_canon (matLinC3 (Stage2.T2diffMatInt + 3 • 1) v) := by
  rw [Stage2.pi7Endo_apply, T2Endo_complexExp_canon]
  have hmat : matLinC3 (Stage2.T2diffMatInt + 3 • 1) v =
      matLinC3 Stage2.T2diffMatInt v + (3 : ℤ) • v := by
    ext i
    simp only [matLinC3_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
      Int.coe_castRingHom, Pi.add_apply, zsmul_eq_mul,
      Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hmat, map_add, map_zsmul]

private theorem pi7Endo_torus_complex :
    Function.Surjective (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ) ∧
    Nat.card (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ).ker = 49 := by
  have hdet : (Stage2.T2diffMatInt + 3 • (1 : Matrix (Fin 3) (Fin 3) ℤ)).det = 7 :=
    Stage2.T2diffMatInt_add_three_det
  have hres := complex_torus_endomorphism_surj_and_ker_card complexExp_canon
    complexExp_canon_discrete_ker complexExp_canon_bounded_cover
    (Stage2.T2diffMatInt + 3 • 1) (by rw [hdet]; norm_num)
    Stage2.pi7Endo pi7Endo_complexExp_canon
  rw [hdet] at hres
  norm_num at hres
  exact hres

/-- **Export 3**: `π₇ : Pic0 ℂ →+ Pic0 ℂ` is surjective. -/
theorem pi7Endo_surjective_complex :
    Function.Surjective (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ) :=
  pi7Endo_torus_complex.1

/-- **Export 4**: `ker(π₇ : Pic0 ℂ →+ Pic0 ℂ)` has exact cardinality `49`. -/
theorem card_ker_pi7Endo_complex :
    Nat.card (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ).ker = 49 :=
  pi7Endo_torus_complex.2

private lemma matLinC3_mul (A B : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℂ) :
    matLinC3 (A * B) v = matLinC3 A (matLinC3 B v) := by
  simp only [matLinC3_apply, Matrix.map_mul, Matrix.mulVec_mulVec]

private lemma matLinC3_add (A B : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℂ) :
    matLinC3 (A + B) v = matLinC3 A v + matLinC3 B v := by
  ext i
  simp only [matLinC3_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
    Int.coe_castRingHom, Int.cast_add, add_mul, Finset.sum_add_distrib, Pi.add_apply]

private lemma matLinC3_sub (A B : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℂ) :
    matLinC3 (A - B) v = matLinC3 A v - matLinC3 B v := by
  ext i
  simp only [matLinC3_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply,
    Int.coe_castRingHom, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]

private lemma matLinC3_zsmul (n : ℤ) (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℂ) :
    matLinC3 (n • A) v = n • matLinC3 A v := by
  ext i
  rw [matLinC3_apply, Pi.smul_apply, matLinC3_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, Int.coe_castRingHom]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring

private lemma matLinC3_one (v : Fin 3 → ℂ) : matLinC3 1 v = v := by
  ext i
  rw [matLinC3_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.one_apply, Int.coe_castRingHom]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma T2Endo_charpoly_complex (z : Stage2.Pic0 ℂ) :
    Stage2.T2Endo (Stage2.T2Endo (Stage2.T2Endo z)) + (2 : ℤ) • Stage2.T2Endo (Stage2.T2Endo z) -
      Stage2.T2Endo z - z = 0 := by
  obtain ⟨v, rfl⟩ := complexExp_canon_surjective z
  have h2 : Stage2.T2Endo (Stage2.T2Endo (complexExp_canon v)) =
      complexExp_canon (matLinC3 (Stage2.T2diffMatInt ^ 2) v) := by
    rw [T2Endo_complexExp_canon, T2Endo_complexExp_canon, ← matLinC3_mul, sq]
  have h3 : Stage2.T2Endo (Stage2.T2Endo (Stage2.T2Endo (complexExp_canon v))) =
      complexExp_canon (matLinC3 (Stage2.T2diffMatInt ^ 3) v) := by
    rw [h2, T2Endo_complexExp_canon, ← matLinC3_mul, ← pow_succ']
  rw [h3, h2, T2Endo_complexExp_canon, ← map_zsmul, ← map_add, ← map_sub, ← map_sub]
  have hpoly : matLinC3 (Stage2.T2diffMatInt ^ 3) v +
      (2 : ℤ) • matLinC3 (Stage2.T2diffMatInt ^ 2) v -
      matLinC3 Stage2.T2diffMatInt v - v = 0 := by
    have hch := Stage2.T2diffMatInt_charpoly
    have h0 : matLinC3 (Stage2.T2diffMatInt ^ 3 + 2 • Stage2.T2diffMatInt ^ 2 -
        Stage2.T2diffMatInt - 1) v = 0 := by
      rw [hch]; simp [matLinC3_apply]
    rw [matLinC3_sub, matLinC3_sub, matLinC3_add, matLinC3_one] at h0
    have h2s : matLinC3 ((2 : ℕ) • Stage2.T2diffMatInt ^ 2) v =
        (2 : ℤ) • matLinC3 (Stage2.T2diffMatInt ^ 2) v := by
      have : (2 : ℕ) • Stage2.T2diffMatInt ^ 2 = (2 : ℤ) • Stage2.T2diffMatInt ^ 2 := by
        rw [← natCast_zsmul]; rfl
      rw [this, matLinC3_zsmul]
    rwa [h2s] at h0
  rw [hpoly, map_zero]

/-- **Export 5**: Characteristic polynomial `T₂³ + 2 T₂² - T₂ - 1 = 0` on `Pic0 F` for any
characteristic-0 field `F` admitting an embedding `φ : F →+* ℂ`. -/
theorem T2Endo_charpoly_of_emb {F : Type*} [Field F] [CharZero F] (φ : F →+* ℂ) (x : Stage2.Pic0 F) :
    Stage2.T2Endo (Stage2.T2Endo (Stage2.T2Endo x)) + (2 : ℤ) • Stage2.T2Endo (Stage2.T2Endo x) -
      Stage2.T2Endo x - x = 0 := by
  apply Stage2.mapPic0_injective φ
  simp only [map_sub, map_add, map_zsmul, map_zero, Stage2.mapPic0_T2Endo]
  exact T2Endo_charpoly_complex (Stage2.mapPic0 φ x)

/-- **Export 6**: `π₇ ∘ (T₂² - T₂ + 2) = 7` on `Pic0 F`. -/
theorem pi7Endo_mul_cofactor_of_emb {F : Type*} [Field F] [CharZero F] (φ : F →+* ℂ)
    (x : Stage2.Pic0 F) :
    Stage2.pi7Endo (Stage2.T2Endo (Stage2.T2Endo x) - Stage2.T2Endo x + (2 : ℤ) • x) = (7 : ℤ) • x := by
  have hch := T2Endo_charpoly_of_emb φ x
  rw [Stage2.pi7Endo_apply]
  simp only [map_add, map_sub, map_zsmul]
  have hgoal : (Stage2.T2Endo (Stage2.T2Endo (Stage2.T2Endo x)) - Stage2.T2Endo (Stage2.T2Endo x) +
      (2 : ℤ) • Stage2.T2Endo x + (3 : ℤ) • (Stage2.T2Endo (Stage2.T2Endo x) - Stage2.T2Endo x + (2 : ℤ) • x)) -
      (7 : ℤ) • x =
      Stage2.T2Endo (Stage2.T2Endo (Stage2.T2Endo x)) + (2 : ℤ) • Stage2.T2Endo (Stage2.T2Endo x) -
      Stage2.T2Endo x - x := by
    module
  exact sub_eq_zero.mp (hgoal.trans hch)

/-- **Export 7**: `(T₂² - T₂ + 2) ∘ π₇ = 7` on `Pic0 F`. -/
theorem cofactor_mul_pi7Endo_of_emb {F : Type*} [Field F] [CharZero F] (φ : F →+* ℂ)
    (x : Stage2.Pic0 F) :
    Stage2.T2Endo (Stage2.T2Endo (Stage2.pi7Endo x)) - Stage2.T2Endo (Stage2.pi7Endo x) +
      (2 : ℤ) • Stage2.pi7Endo x = (7 : ℤ) • x := by
  have hch := T2Endo_charpoly_of_emb φ x
  simp only [Stage2.pi7Endo_apply, map_add, map_zsmul]
  have hgoal : (Stage2.T2Endo (Stage2.T2Endo (Stage2.T2Endo x)) + (3 : ℤ) • Stage2.T2Endo (Stage2.T2Endo x) -
      (Stage2.T2Endo (Stage2.T2Endo x) + (3 : ℤ) • Stage2.T2Endo x) +
      (2 : ℤ) • (Stage2.T2Endo x + (3 : ℤ) • x)) - (7 : ℤ) • x =
      Stage2.T2Endo (Stage2.T2Endo (Stage2.T2Endo x)) + (2 : ℤ) • Stage2.T2Endo (Stage2.T2Endo x) -
      Stage2.T2Endo x - x := by
    module
  exact sub_eq_zero.mp (hgoal.trans hch)

/-- **Export 8**: Every element of `ker(π₇ : Pic0 F →+ Pic0 F)` is `7`-torsion. -/
theorem seven_smul_eq_zero_of_mem_ker_pi7Endo {F : Type*} [Field F] [CharZero F] (φ : F →+* ℂ)
    {x : Stage2.Pic0 F} (hx : Stage2.pi7Endo x = 0) :
    (7 : ℤ) • x = 0 := by
  have h := cofactor_mul_pi7Endo_of_emb φ x
  rw [hx, map_zero, map_zero, smul_zero, sub_zero, add_zero] at h
  exact h.symm

/-! ## Section 6: Transcendence-Basis Descent from `ℂ` to Any AlgClosed Subfield `ι : L →+* ℂ` -/

/-- If `L` is algebraically closed of characteristic `0`, `ι : L →+* ℂ`, and `α ∉ Set.range ι`,
then for every `n : ℕ` there exists a ring endomorphism `σ : ℂ →+* ℂ` fixing `ι(L)` pointwise
with `σ α = α + n`. -/
private lemma exists_aut_shift_of_not_mem_range {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : L →+* ℂ) {α : ℂ} (hα : α ∉ Set.range ι) (n : ℕ) :
    ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ α = α + (n : ℂ) := by
  let _ : Algebra L ℂ := ι.toAlgebra
  have hnot_alg : ¬ IsAlgebraic L α := by
    intro halg
    have hint : IsIntegral L α := halg.isIntegral
    let p := minpoly L α
    have hp_irr : Irreducible p := minpoly.irreducible hint
    have hp_mon : p.Monic := minpoly.monic hint
    have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos hint
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.mp hp_deg).ne'
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
    have hq_unit : IsUnit q := by
      rcases hp_irr.isUnit_or_isUnit hq with hlin | hqu
      · exfalso; have h0 := Polynomial.natDegree_eq_zero_of_isUnit hlin; simp at h0
      · exact hqu
    have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    have hq_lc : q.leadingCoeff = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hp_mon.leadingCoeff, Polynomial.leadingCoeff_mul,
        (Polynomial.monic_X_sub_C c).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq1 : q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      have : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
      rw [this, map_one]
    have hp_lin : p = Polynomial.X - Polynomial.C c := by rw [hq, hq1, mul_one]
    have haev := minpoly.aeval L α
    change Polynomial.aeval α p = 0 at haev
    rw [hp_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    exact hα ⟨c, (sub_eq_zero.mp haev).symm⟩
  have hind : AlgebraicIndepOn L id ({α} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    intro p1 p2 hp
    have hsub : MvPolynomial.aeval (fun i : ({α} : Set ℂ) => id i.1) (p1 - p2) = 0 := by
      rw [map_sub, hp, sub_self]
    let toP : MvPolynomial ({α} : Set ℂ) L →ₐ[L] Polynomial L := MvPolynomial.aeval (fun _ => Polynomial.X)
    let fromP : Polynomial L →ₐ[L] MvPolynomial ({α} : Set ℂ) L :=
      Polynomial.aeval (MvPolynomial.X ⟨α, Set.mem_singleton α⟩)
    have hleft : fromP.comp toP = AlgHom.id L _ := by
      apply MvPolynomial.algHom_ext; rintro ⟨x, hx⟩
      have hxa : x = α := Set.mem_singleton_iff.mp hx
      subst hxa; simp [toP, fromP]
    have htoP_inj : Function.Injective toP :=
      Function.LeftInverse.injective (g := fromP) fun p => AlgHom.congr_fun hleft p
    have hcomp : (Polynomial.aeval α).comp toP = MvPolynomial.aeval (fun i : ({α} : Set ℂ) => id i.1) := by
      apply MvPolynomial.algHom_ext; rintro ⟨x, hx⟩
      have hxa : x = α := Set.mem_singleton_iff.mp hx
      subst hxa; simp [toP]
    have hval : Polynomial.aeval α (toP (p1 - p2)) = 0 := (AlgHom.congr_fun hcomp (p1 - p2)).trans hsub
    have h0 : toP (p1 - p2) = 0 := by
      by_contra hne
      exact hnot_alg ⟨toP (p1 - p2), hne, hval⟩
    exact sub_eq_zero.mp (htoP_inj (by rwa [map_zero]))
  obtain ⟨B, hαB_sub, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hαB : α ∈ B := hαB_sub (Set.mem_singleton α)
  let R := Algebra.adjoin L (Set.range (Subtype.val : B → ℂ))
  have hB_alg : Algebra.IsAlgebraic R ℂ := hB.isAlgebraic
  let eR : MvPolynomial B L ≃ₐ[L] R := hB.1.aevalEquiv
  let τ : MvPolynomial B L →ₐ[L] MvPolynomial B L :=
    MvPolynomial.aeval fun b : B => if b.1 = α then MvPolynomial.X b + MvPolynomial.C (n : L) else MvPolynomial.X b
  let τinv : MvPolynomial B L →ₐ[L] MvPolynomial B L :=
    MvPolynomial.aeval fun b : B => if b.1 = α then MvPolynomial.X b - MvPolynomial.C (n : L) else MvPolynomial.X b
  have hτ_inv : τinv.comp τ = AlgHom.id L (MvPolynomial B L) := by
    apply MvPolynomial.algHom_ext; intro b
    by_cases hb : b.1 = α <;> simp [τ, τinv, hb]
  have hτ_inj : Function.Injective τ :=
    Function.LeftInverse.injective (g := τinv) fun p => AlgHom.congr_fun hτ_inv p
  let g : R →ₐ[L] ℂ := (Subalgebra.val R).comp ((eR.toAlgHom.comp τ).comp eR.symm.toAlgHom)
  have hg_inj : Function.Injective g :=
    Subtype.val_injective.comp (eR.injective.comp (hτ_inj.comp eR.symm.injective))
  let algS : Algebra R ℂ := R.toAlgebra
  let algM : Algebra R ℂ := g.toRingHom.toAlgebra
  have htfS : @Module.IsTorsionFree R ℂ _ _ algS.toModule := by
    rw [@Module.isTorsionFree_iff_smul_eq_zero R ℂ _ _ algS.toModule]
    intro r x hrx
    have hmul : r.1 * x = 0 := hrx
    rcases mul_eq_zero.mp hmul with hr | hx
    · exact Or.inl (Subtype.ext hr)
    · exact Or.inr hx
  have htfM : @Module.IsTorsionFree R ℂ _ _ algM.toModule := by
    rw [@Module.isTorsionFree_iff_smul_eq_zero R ℂ _ _ algM.toModule]
    intro r x hrx
    have hmul : g r * x = 0 := hrx
    rcases mul_eq_zero.mp hmul with hr | hx
    · exact Or.inl (hg_inj (hr.trans (map_zero g).symm))
    · exact Or.inr hx
  let σA : @AlgHom R ℂ ℂ _ _ _ algS algM :=
    @IsAlgClosed.lift ℂ _ _ R _ _ ℂ _ _ algS algM htfS htfM hB_alg
  refine ⟨@AlgHom.toRingHom R ℂ ℂ _ _ _ algS algM σA, ?_, ?_⟩
  · ext c
    have hcR : (algebraMap L R c).1 = ι c := rfl
    change σA (ι c) = ι c
    rw [← hcR]
    have hcomm := @AlgHom.commutes R ℂ ℂ _ _ _ algS algM σA (algebraMap L R c)
    change σA (algebraMap L R c).1 = g (algebraMap L R c) at hcomm
    rw [hcomm, AlgHom.commutes]; rfl
  · have hαR : α ∈ R := Algebra.subset_adjoin ⟨⟨α, hαB⟩, rfl⟩
    have hcomm := @AlgHom.commutes R ℂ ℂ _ _ _ algS algM σA ⟨α, hαR⟩
    change σA α = g ⟨α, hαR⟩ at hcomm
    change σA α = α + (n : ℂ)
    rw [hcomm]
    have hcoe : ∀ p : MvPolynomial B L, (eR p).1 = MvPolynomial.aeval (Subtype.val : B → ℂ) p :=
      fun p => hB.1.algebraMap_aevalEquiv p
    have heX : eR (MvPolynomial.X ⟨α, hαB⟩) = ⟨α, hαR⟩ := by
      apply Subtype.ext
      rw [hcoe, MvPolynomial.aeval_X]
    have hsym : eR.symm ⟨α, hαR⟩ = MvPolynomial.X ⟨α, hαB⟩ := by
      rw [← heX, eR.symm_apply_apply]
    change (eR (τ (eR.symm ⟨α, hαR⟩))).1 = α + (n : ℂ)
    rw [hsym, hcoe]
    simp [τ, map_add, map_natCast]

private lemma mem_range_of_finite_orbit {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : L →+* ℂ) {α : ℂ}
    (hfin : ({ β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ α = β }).Finite) :
    α ∈ Set.range ι := by
  by_contra hnot
  have hsub : Set.range (fun n : ℕ => α + (n : ℂ)) ⊆
      { β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ α = β } := by
    rintro _ ⟨n, rfl⟩
    exact exists_aut_shift_of_not_mem_range ι hnot n
  have hinf : (Set.range (fun n : ℕ => α + (n : ℂ))).Infinite :=
    Set.infinite_range_of_injective fun m n h =>
      Nat.cast_injective (add_left_cancel h)
  exact hinf (hfin.subset hsub)

private lemma pt_descent_of_finite_orbit {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : L →+* ℂ) {P : Stage2.QfPoint ℂ}
    (hfin : ({ Q : Stage2.QfPoint ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapPt σ P = Q }).Finite) :
    P ∈ Set.range (Stage2.mapPt ι) := by
  have hrep : ∃ x y z hne hQ, P = Stage2.mkPt x y z hne hQ :=
    Quotient.inductionOn P fun t => ⟨t.x, t.y, t.z, t.hne, t.hQ, rfl⟩
  rcases hrep with ⟨x, y, z, hne, hQ, rfl⟩
  have hmap_mk : ∀ (σ : ℂ →+* ℂ) (a b c : ℂ) (h1 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (h2 : qfPoly a b c = 0),
      Stage2.mapPt σ (Stage2.mkPt a b c h1 h2) = Stage2.mkPt (σ a) (σ b) (σ c)
        (by rcases h1 with h | h | h
            · exact Or.inl (map_ne_zero_iff σ σ.injective |>.mpr h)
            · exact Or.inr (Or.inl (map_ne_zero_iff σ σ.injective |>.mpr h))
            · exact Or.inr (Or.inr (map_ne_zero_iff σ σ.injective |>.mpr h)))
        (by simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat] using congrArg σ h2) :=
    fun _ _ _ _ _ _ => rfl
  rcases hne with hx | hy | hz
  · -- Normalize x = 1: P = (1 : y/x : z/x)
    let a := y / x; let b := z / x
    have hQ1 : qfPoly 1 a b = 0 := by
      have h := Stage2.qfPoly_homog x⁻¹ x y z
      rw [hQ, mul_zero, inv_mul_cancel₀ hx] at h
      have ha : x⁻¹ * y = a := by dsimp [a]; field_simp [hx]
      have hb : x⁻¹ * z = b := by dsimp [b]; field_simp [hx]
      rwa [ha, hb] at h
    have hP_eq : Stage2.mkPt x y z (Or.inl hx) hQ = Stage2.mkPt 1 a b (Or.inl one_ne_zero) hQ1 :=
      Stage2.mkPt_eq_iff.mpr ⟨x, hx, by ring, by dsimp [a]; field_simp [hx], by dsimp [b]; field_simp [hx]⟩
    rw [hP_eq] at hfin ⊢
    let Orb := { Q : Stage2.QfPoint ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧
        Stage2.mapPt σ (Stage2.mkPt 1 a b (Or.inl one_ne_zero) hQ1) = Q }
    have hfin_a : ({ β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ a = β }).Finite := by
      have h1 : ∀ Q ∈ Orb,
          ∃ u : ℂ, ∀ σ : ℂ →+* ℂ, σ.comp ι = ι →
            Stage2.mapPt σ (Stage2.mkPt 1 a b (Or.inl one_ne_zero) hQ1) = Q → σ a = u := by
        rintro Q ⟨σ₀, _, rfl⟩
        refine ⟨σ₀ a, fun σ _ hEq => ?_⟩
        rw [hmap_mk, hmap_mk, Stage2.mkPt_eq_iff] at hEq
        rcases hEq with ⟨c, _, hx', hy', _⟩
        simp only [map_one, mul_one] at hx'
        rw [← hx', one_mul] at hy'; exact hy'
      choose f hf using h1
      refine (hfin.image (fun Q => if hQ' : Q ∈ Orb then f Q hQ' else 0)).subset ?_
      rintro β ⟨σ, hσ, rfl⟩
      have hmem : Stage2.mapPt σ (Stage2.mkPt 1 a b (Or.inl one_ne_zero) hQ1) ∈ Orb := ⟨σ, hσ, rfl⟩
      refine ⟨_, hmem, ?_⟩
      simp only [hmem, ↓reduceDIte]
      exact (hf _ hmem σ hσ rfl).symm
    have hfin_b : ({ β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ b = β }).Finite := by
      have h1 : ∀ Q ∈ Orb,
          ∃ u : ℂ, ∀ σ : ℂ →+* ℂ, σ.comp ι = ι →
            Stage2.mapPt σ (Stage2.mkPt 1 a b (Or.inl one_ne_zero) hQ1) = Q → σ b = u := by
        rintro Q ⟨σ₀, _, rfl⟩
        refine ⟨σ₀ b, fun σ _ hEq => ?_⟩
        rw [hmap_mk, hmap_mk, Stage2.mkPt_eq_iff] at hEq
        rcases hEq with ⟨c, _, hx', _, hz'⟩
        simp only [map_one, mul_one] at hx'
        rw [← hx', one_mul] at hz'; exact hz'
      choose f hf using h1
      refine (hfin.image (fun Q => if hQ' : Q ∈ Orb then f Q hQ' else 0)).subset ?_
      rintro β ⟨σ, hσ, rfl⟩
      have hmem : Stage2.mapPt σ (Stage2.mkPt 1 a b (Or.inl one_ne_zero) hQ1) ∈ Orb := ⟨σ, hσ, rfl⟩
      refine ⟨_, hmem, ?_⟩
      simp only [hmem, ↓reduceDIte]
      exact (hf _ hmem σ hσ rfl).symm
    obtain ⟨aL, haL⟩ := mem_range_of_finite_orbit ι hfin_a
    obtain ⟨bL, hbL⟩ := mem_range_of_finite_orbit ι hfin_b
    have hQL : qfPoly 1 aL bL = 0 := ι.injective (by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, haL, hbL] using hQ1)
    refine ⟨Stage2.mkPt 1 aL bL (Or.inl one_ne_zero) hQL, ?_⟩
    change Stage2.mkPt (ι 1) (ι aL) (ι bL) _ _ = _
    rw [Stage2.mkPt_eq_iff]
    exact ⟨1, one_ne_zero, by simp, by simp [haL], by simp [hbL]⟩
  · -- Normalize y = 1: P = (x/y : 1 : z/y)
    let a := x / y; let b := z / y
    have hQ1 : qfPoly a 1 b = 0 := by
      have h := Stage2.qfPoly_homog y⁻¹ x y z
      rw [hQ, mul_zero, inv_mul_cancel₀ hy] at h
      have ha : y⁻¹ * x = a := by dsimp [a]; field_simp [hy]
      have hb : y⁻¹ * z = b := by dsimp [b]; field_simp [hy]
      rwa [ha, hb] at h
    have hP_eq : Stage2.mkPt x y z (Or.inr (Or.inl hy)) hQ = Stage2.mkPt a 1 b (Or.inr (Or.inl one_ne_zero)) hQ1 :=
      Stage2.mkPt_eq_iff.mpr ⟨y, hy, by dsimp [a]; field_simp [hy], by ring, by dsimp [b]; field_simp [hy]⟩
    rw [hP_eq] at hfin ⊢
    let Orb := { Q : Stage2.QfPoint ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧
        Stage2.mapPt σ (Stage2.mkPt a 1 b (Or.inr (Or.inl one_ne_zero)) hQ1) = Q }
    have hfin_a : ({ β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ a = β }).Finite := by
      have h1 : ∀ Q ∈ Orb,
          ∃ u : ℂ, ∀ σ : ℂ →+* ℂ, σ.comp ι = ι →
            Stage2.mapPt σ (Stage2.mkPt a 1 b (Or.inr (Or.inl one_ne_zero)) hQ1) = Q → σ a = u := by
        rintro Q ⟨σ₀, _, rfl⟩
        refine ⟨σ₀ a, fun σ _ hEq => ?_⟩
        rw [hmap_mk, hmap_mk, Stage2.mkPt_eq_iff] at hEq
        rcases hEq with ⟨c, _, hx', hy', _⟩
        simp only [map_one, mul_one] at hy'
        rw [← hy', one_mul] at hx'; exact hx'
      choose f hf using h1
      refine (hfin.image (fun Q => if hQ' : Q ∈ Orb then f Q hQ' else 0)).subset ?_
      rintro β ⟨σ, hσ, rfl⟩
      have hmem : Stage2.mapPt σ (Stage2.mkPt a 1 b (Or.inr (Or.inl one_ne_zero)) hQ1) ∈ Orb := ⟨σ, hσ, rfl⟩
      refine ⟨_, hmem, ?_⟩
      simp only [hmem, ↓reduceDIte]
      exact (hf _ hmem σ hσ rfl).symm
    have hfin_b : ({ β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ b = β }).Finite := by
      have h1 : ∀ Q ∈ Orb,
          ∃ u : ℂ, ∀ σ : ℂ →+* ℂ, σ.comp ι = ι →
            Stage2.mapPt σ (Stage2.mkPt a 1 b (Or.inr (Or.inl one_ne_zero)) hQ1) = Q → σ b = u := by
        rintro Q ⟨σ₀, _, rfl⟩
        refine ⟨σ₀ b, fun σ _ hEq => ?_⟩
        rw [hmap_mk, hmap_mk, Stage2.mkPt_eq_iff] at hEq
        rcases hEq with ⟨c, _, _, hy', hz'⟩
        simp only [map_one, mul_one] at hy'
        rw [← hy', one_mul] at hz'; exact hz'
      choose f hf using h1
      refine (hfin.image (fun Q => if hQ' : Q ∈ Orb then f Q hQ' else 0)).subset ?_
      rintro β ⟨σ, hσ, rfl⟩
      have hmem : Stage2.mapPt σ (Stage2.mkPt a 1 b (Or.inr (Or.inl one_ne_zero)) hQ1) ∈ Orb := ⟨σ, hσ, rfl⟩
      refine ⟨_, hmem, ?_⟩
      simp only [hmem, ↓reduceDIte]
      exact (hf _ hmem σ hσ rfl).symm
    obtain ⟨aL, haL⟩ := mem_range_of_finite_orbit ι hfin_a
    obtain ⟨bL, hbL⟩ := mem_range_of_finite_orbit ι hfin_b
    have hQL : qfPoly aL 1 bL = 0 := ι.injective (by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, haL, hbL] using hQ1)
    refine ⟨Stage2.mkPt aL 1 bL (Or.inr (Or.inl one_ne_zero)) hQL, ?_⟩
    change Stage2.mkPt (ι aL) (ι 1) (ι bL) _ _ = _
    rw [Stage2.mkPt_eq_iff]
    exact ⟨1, one_ne_zero, by simp [haL], by simp, by simp [hbL]⟩
  · -- Normalize z = 1: P = (x/z : y/z : 1)
    let a := x / z; let b := y / z
    have hQ1 : qfPoly a b 1 = 0 := by
      have h := Stage2.qfPoly_homog z⁻¹ x y z
      rw [hQ, mul_zero, inv_mul_cancel₀ hz] at h
      have ha : z⁻¹ * x = a := by dsimp [a]; field_simp [hz]
      have hb : z⁻¹ * y = b := by dsimp [b]; field_simp [hz]
      rwa [ha, hb] at h
    have hP_eq : Stage2.mkPt x y z (Or.inr (Or.inr hz)) hQ = Stage2.mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ1 :=
      Stage2.mkPt_eq_iff.mpr ⟨z, hz, by dsimp [a]; field_simp [hz], by dsimp [b]; field_simp [hz], by ring⟩
    rw [hP_eq] at hfin ⊢
    let Orb := { Q : Stage2.QfPoint ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧
        Stage2.mapPt σ (Stage2.mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ1) = Q }
    have hfin_a : ({ β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ a = β }).Finite := by
      have h1 : ∀ Q ∈ Orb,
          ∃ u : ℂ, ∀ σ : ℂ →+* ℂ, σ.comp ι = ι →
            Stage2.mapPt σ (Stage2.mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ1) = Q → σ a = u := by
        rintro Q ⟨σ₀, _, rfl⟩
        refine ⟨σ₀ a, fun σ _ hEq => ?_⟩
        rw [hmap_mk, hmap_mk, Stage2.mkPt_eq_iff] at hEq
        rcases hEq with ⟨c, _, hx', _, hz'⟩
        simp only [map_one, mul_one] at hz'
        rw [← hz', one_mul] at hx'; exact hx'
      choose f hf using h1
      refine (hfin.image (fun Q => if hQ' : Q ∈ Orb then f Q hQ' else 0)).subset ?_
      rintro β ⟨σ, hσ, rfl⟩
      have hmem : Stage2.mapPt σ (Stage2.mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ1) ∈ Orb := ⟨σ, hσ, rfl⟩
      refine ⟨_, hmem, ?_⟩
      simp only [hmem, ↓reduceDIte]
      exact (hf _ hmem σ hσ rfl).symm
    have hfin_b : ({ β : ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ σ b = β }).Finite := by
      have h1 : ∀ Q ∈ Orb,
          ∃ u : ℂ, ∀ σ : ℂ →+* ℂ, σ.comp ι = ι →
            Stage2.mapPt σ (Stage2.mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ1) = Q → σ b = u := by
        rintro Q ⟨σ₀, _, rfl⟩
        refine ⟨σ₀ b, fun σ _ hEq => ?_⟩
        rw [hmap_mk, hmap_mk, Stage2.mkPt_eq_iff] at hEq
        rcases hEq with ⟨c, _, _, hy', hz'⟩
        simp only [map_one, mul_one] at hz'
        rw [← hz', one_mul] at hy'; exact hy'
      choose f hf using h1
      refine (hfin.image (fun Q => if hQ' : Q ∈ Orb then f Q hQ' else 0)).subset ?_
      rintro β ⟨σ, hσ, rfl⟩
      have hmem : Stage2.mapPt σ (Stage2.mkPt a b 1 (Or.inr (Or.inr one_ne_zero)) hQ1) ∈ Orb := ⟨σ, hσ, rfl⟩
      refine ⟨_, hmem, ?_⟩
      simp only [hmem, ↓reduceDIte]
      exact (hf _ hmem σ hσ rfl).symm
    obtain ⟨aL, haL⟩ := mem_range_of_finite_orbit ι hfin_a
    obtain ⟨bL, hbL⟩ := mem_range_of_finite_orbit ι hfin_b
    have hQL : qfPoly aL bL 1 = 0 := ι.injective (by
      simpa [qfPoly, map_add, map_sub, map_mul, map_pow, map_ofNat, haL, hbL] using hQ1)
    refine ⟨Stage2.mkPt aL bL 1 (Or.inr (Or.inr one_ne_zero)) hQL, ?_⟩
    change Stage2.mkPt (ι aL) (ι bL) (ι 1) _ _ = _
    rw [Stage2.mkPt_eq_iff]
    exact ⟨1, one_ne_zero, by simp [haL], by simp [hbL], by simp⟩

/-- Effective degree-`n` divisor decomposition over `ℂ` into `n` points. -/
private lemma eff_div_decomp_complex : ∀ (n : ℕ) (D : Stage2.Div ℂ), 0 ≤ D → Stage2.degDiv D = n →
    ∃ f : Fin n → Stage2.QfPoint ℂ, D = ∑ i : Fin n, Finsupp.single (Stage2.ptPlace (f i)) 1 := by
  intro n
  induction n with
  | zero =>
    intro D hD hdeg
    exact ⟨Fin.elim0, by simp [Stage2.degDiv_eq_zero_of_nonneg hD hdeg]⟩
  | succ k ih =>
    intro D hD hdeg
    have hDne : D ≠ 0 := by rintro rfl; simp only [map_zero, Nat.cast_add, Nat.cast_one] at hdeg; omega
    have hex : ∃ v : Stage2.Place ℂ, 0 < D v := by
      by_contra hall; push Not at hall
      exact hDne (Finsupp.ext fun v => le_antisymm (hall v) (hD v))
    obtain ⟨v, hv⟩ := hex
    obtain ⟨P, rfl⟩ := exists_ptPlace_complex v
    let D' : Stage2.Div ℂ := D - Finsupp.single (Stage2.ptPlace P) 1
    have hD'_nn : 0 ≤ D' := fun u => by
      simp only [D', Finsupp.zero_apply, Finsupp.sub_apply, Finsupp.single_apply]
      have hDu : (0 : ℤ) ≤ D u := hD u
      split_ifs with hu
      · subst hu; omega
      · omega
    have hD'_deg : Stage2.degDiv D' = k := by
      simp only [D', map_sub, hdeg, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]; omega
    obtain ⟨f', hf'⟩ := ih D' hD'_nn hD'_deg
    refine ⟨Fin.cons P f', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hf']; dsimp only [D']; abel

/-- Any `z : Pic0 ℂ` with finite `Aut(ℂ/L)`-orbit descends to `Pic0 L`! -/
private lemma pic0_descent_of_finite_orbit {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : L →+* ℂ) {z : Stage2.Pic0 ℂ}
    (hfin : ({ w : Stage2.Pic0 ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapPic0 σ z = w }).Finite) :
    z ∈ Set.range (Stage2.mapPic0 ι) := by
  obtain ⟨E, hE_nn, hE_deg, hz⟩ := Stage2.exists_eff_deg3_rep z
  by_cases hbot : Stage2.homSpace 1 E = ⊥
  · -- Noncollinear case: E is uniquely determined by z, so { mapDiv σ E } is finite!
    obtain ⟨P, hE_eq⟩ := eff_div_decomp_complex 3 E hE_nn hE_deg
    have hdiv_uniq : ∀ (σ₁ σ₂ : ℂ →+* ℂ),
        Stage2.mapPic0 σ₁ z = Stage2.mapPic0 σ₂ z →
        Stage2.mapDiv σ₁ E = Stage2.mapDiv σ₂ E := by
      intro σ₁ σ₂ hEq
      have hE1_nn : 0 ≤ Stage2.mapDiv σ₁ E := by
        rw [Stage2.mapDiv, Stage2.specDiv_of_nonneg (R := ℂ) σ₁ hE_nn]
        exact Stage2.specEff_nonneg (R := ℂ) σ₁ hE_nn
      have hE2_nn : 0 ≤ Stage2.mapDiv σ₂ E := by
        rw [Stage2.mapDiv, Stage2.specDiv_of_nonneg (R := ℂ) σ₂ hE_nn]
        exact Stage2.specEff_nonneg (R := ℂ) σ₂ hE_nn
      have hE1_deg : Stage2.degDiv (Stage2.mapDiv σ₁ E) = 3 := by rw [Stage2.degDiv_mapDiv, hE_deg]
      have hE2_deg : Stage2.degDiv (Stage2.mapDiv σ₂ E) = 3 := by rw [Stage2.degDiv_mapDiv, hE_deg]
      have hbot1 : Stage2.homSpace 1 (Stage2.mapDiv σ₁ E) = ⊥ :=
        Stage2.homSpace_mapDiv_eq_bot σ₁ hE_nn hbot
      by_contra hne
      apply Stage2.noncollinear_deg3_ne_zero hE1_nn hE2_nn hE1_deg hE2_deg hbot1 hne
      have hP0_fix : ∀ σ : ℂ →+* ℂ, Stage2.mapDiv σ (Finsupp.single (Stage2.Place.inf .P0) (1 : ℤ)) =
          Finsupp.single (Stage2.Place.inf .P0) 1 := fun σ => by
        rw [← Stage2.ptPlace_P0 ℂ, Stage2.mapDiv_ptPlace]
        have hP0 : Stage2.mapPt σ (Stage2.P0_pt ℂ) = Stage2.P0_pt ℂ :=
          Stage2.mkPt_eq_iff.mpr ⟨1, one_ne_zero, by simp, by simp, by simp⟩
        rw [hP0]
      have hsub : Stage2.mapPic0 σ₁ z - Stage2.mapPic0 σ₂ z = 0 := sub_eq_zero.mpr hEq
      rw [hz, Stage2.mapDiv_mkPic0, Stage2.mapDiv_mkPic0, ← Stage2.mkPic0_sub] at hsub
      refine (mkPic0_congr ?_).trans hsub
      simp only [map_sub, map_nsmul, hP0_fix]; abel
    let S_div : Set (Stage2.Div ℂ) := { D | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapDiv σ E = D }
    let OrbZ := { w : Stage2.Pic0 ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapPic0 σ z = w }
    have hS_div_fin : S_div.Finite := by
      have hex : ∀ w ∈ OrbZ,
          ∃ D : Stage2.Div ℂ, ∀ σ : ℂ →+* ℂ, σ.comp ι = ι → Stage2.mapPic0 σ z = w → Stage2.mapDiv σ E = D := by
        rintro w ⟨σ₀, _, rfl⟩
        exact ⟨Stage2.mapDiv σ₀ E, fun σ _ hEq => hdiv_uniq σ σ₀ hEq⟩
      choose f hf using hex
      refine (hfin.image (fun w => if hw : w ∈ OrbZ then f w hw else 0)).subset ?_
      rintro D ⟨σ, hσ, rfl⟩
      have hmem : Stage2.mapPic0 σ z ∈ OrbZ := ⟨σ, hσ, rfl⟩
      refine ⟨_, hmem, ?_⟩
      simp only [hmem, ↓reduceDIte]
      exact (hf _ hmem σ hσ rfl).symm
    have hPl_fin : (⋃ D ∈ S_div, (D.support : Set (Stage2.Place ℂ))).Finite :=
      hS_div_fin.biUnion fun D _ => D.support.finite_toSet
    have hPt_desc : ∀ k : Fin 3, P k ∈ Set.range (Stage2.mapPt ι) := fun k => by
      apply pt_descent_of_finite_orbit ι
      have hsub : (Stage2.ptPlace) '' { Q : Stage2.QfPoint ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapPt σ (P k) = Q } ⊆
          ⋃ D ∈ S_div, (D.support : Set (Stage2.Place ℂ)) := by
        rintro _ ⟨Q, ⟨σ, hσ, rfl⟩, rfl⟩
        refine Set.mem_biUnion (show Stage2.mapDiv σ E ∈ S_div from ⟨σ, hσ, rfl⟩) ?_
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hE_eq, map_sum]
        have hpos : (0 : ℤ) < (∑ j : Fin 3, Stage2.mapDiv σ (Finsupp.single (Stage2.ptPlace (P j)) 1))
            (Stage2.ptPlace (Stage2.mapPt σ (P k))) := by
          simp_rw [Stage2.mapDiv_ptPlace]
          change (0 : ℤ) < (Finsupp.applyAddHom _) (∑ j : Fin 3, Finsupp.single (Stage2.ptPlace (Stage2.mapPt σ (P j))) (1 : ℤ))
          rw [map_sum]
          refine Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ k, by simp⟩
          simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]; split_ifs <;> omega
        omega
      exact (hPl_fin.subset hsub).of_finite_image (Stage2.ptPlace_injective ℂ).injOn
    choose Q hQ using hPt_desc
    refine ⟨Stage2.jEmb (Q 0) + Stage2.jEmb (Q 1) + Stage2.jEmb (Q 2), ?_⟩
    simp only [map_add, Stage2.mapPic0_jEmb, hQ]
    rw [hz, Stage2.jEmb, Stage2.jEmb, Stage2.jEmb, ← Stage2.mkPic0_add, ← Stage2.mkPic0_add]
    apply mkPic0_congr
    rw [hE_eq, Fin.sum_univ_three]; module
  · -- Collinear case: ∃ nonzero L1 ∈ homSpace 1 E, giving divHom 1 L1 = E + P and z = jEmb P1 + jEmb P2 - jEmb P!
    obtain ⟨L1, hL1_mem, hL1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let R := Stage2.divHom 1 L1 hL1_ne - E
    have hR_nn : 0 ≤ R := sub_nonneg.mpr (hL1_mem hL1_ne)
    have hR_deg : Stage2.degDiv R = 1 := by
      rw [show R = Stage2.divHom 1 L1 hL1_ne - E from rfl, map_sub, Stage2.degDiv_divHom, hE_deg]; norm_num
    obtain ⟨f, hf⟩ := eff_div_decomp_complex 1 R hR_nn hR_deg
    let P := f 0
    have hR_eq : R = Finsupp.single (Stage2.ptPlace P) 1 := by simpa [P] using hf
    have hz_eq : z = Stage2.jEmb (Stage2.P1_pt ℂ) + Stage2.jEmb (Stage2.P2_pt ℂ) - Stage2.jEmb P := by
      have hdiff : z - (Stage2.jEmb (Stage2.P1_pt ℂ) + Stage2.jEmb (Stage2.P2_pt ℂ) - Stage2.jEmb P) = 0 := by
        rw [hz, Stage2.jEmb, Stage2.jEmb, Stage2.jEmb, ← Stage2.mkPic0_add, ← Stage2.mkPic0_sub,
          ← Stage2.mkPic0_sub]
        have hprin : Stage2.mkPic0 (Stage2.divHom 1 L1 hL1_ne - Stage2.H_Z ℂ)
            (by rw [map_sub, Stage2.degDiv_divHom, Stage2.degDiv_H_Z]; norm_num) = 0 := by
          rw [Stage2.mkPic0_eq_zero_iff]
          exact ⟨Stage2.toFuncFieldUnit 1 L1 hL1_ne, by simp [Stage2.divHom]⟩
        refine (mkPic0_congr ?_).trans hprin
        have hER : E + Finsupp.single (Stage2.ptPlace P) 1 = Stage2.divHom 1 L1 hL1_ne := by
          rw [← hR_eq]; dsimp only [R]; abel
        rw [← hER, Stage2.H_Z, Stage2.ptPlace_P1 ℂ, Stage2.ptPlace_P2 ℂ]
        module
      exact sub_eq_zero.mp hdiff
    have hP_fin : ({ Q : Stage2.QfPoint ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapPt σ P = Q }).Finite := by
      let ψ : Stage2.QfPoint ℂ → Stage2.Pic0 ℂ := fun Q =>
        Stage2.jEmb (Stage2.P1_pt ℂ) + Stage2.jEmb (Stage2.P2_pt ℂ) - Stage2.jEmb Q
      have hψ_inj : Function.Injective ψ := fun Q1 Q2 h =>
        Stage2.jEmb_injective ℂ (sub_right_inj.mp h)
      have hsub : ψ '' { Q : Stage2.QfPoint ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapPt σ P = Q } ⊆
          { w : Stage2.Pic0 ℂ | ∃ σ : ℂ →+* ℂ, σ.comp ι = ι ∧ Stage2.mapPic0 σ z = w } := by
        rintro _ ⟨Q, ⟨σ, hσ, rfl⟩, rfl⟩
        refine ⟨σ, hσ, ?_⟩
        rw [hz_eq, map_sub, map_add, Stage2.mapPic0_jEmb, Stage2.mapPic0_jEmb, Stage2.mapPic0_jEmb,
          Stage2.mapPt_P1, Stage2.mapPt_P2]
      exact (hfin.subset hsub).of_finite_image hψ_inj.injOn
    obtain ⟨PL, hPL⟩ := pt_descent_of_finite_orbit ι hP_fin
    refine ⟨Stage2.jEmb (Stage2.P1_pt L) + Stage2.jEmb (Stage2.P2_pt L) - Stage2.jEmb PL, ?_⟩
    rw [hz_eq, map_sub, map_add, Stage2.mapPic0_jEmb, Stage2.mapPic0_jEmb, Stage2.mapPic0_jEmb,
      Stage2.mapPt_P1, Stage2.mapPt_P2, hPL]

private lemma pi7_preimage_descends {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : L →+* ℂ) {y : Stage2.Pic0 L} {z : Stage2.Pic0 ℂ}
    (hz : Stage2.pi7Endo z = Stage2.mapPic0 ι y) :
    z ∈ Set.range (Stage2.mapPic0 ι) := by
  have hker_fin : Finite (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ).ker :=
    Nat.finite_of_card_ne_zero (by rw [card_ker_pi7Endo_complex]; norm_num)
  apply pic0_descent_of_finite_orbit ι
  refine (Set.finite_range (fun k : (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ).ker => z + k.1)).subset ?_
  rintro w ⟨σ, hσ, rfl⟩
  have hker : Stage2.mapPic0 σ z - z ∈ (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, ← Stage2.mapPic0_pi7Endo, hz, ← Stage2.mapPic0_comp, hσ, sub_self]
  exact ⟨⟨Stage2.mapPic0 σ z - z, hker⟩, add_sub_cancel z (Stage2.mapPic0 σ z)⟩

/-- **Export 9**: `π₇ : Pic0 L →+ Pic0 L` is surjective for any algebraically closed char-0 field `L`
admitting an embedding `ι : L →+* ℂ`. -/
theorem pi7Endo_surjective_of_isAlgClosed_emb {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : L →+* ℂ) :
    Function.Surjective (Stage2.pi7Endo : Stage2.Pic0 L →+ Stage2.Pic0 L) := by
  intro y
  obtain ⟨z, hz⟩ := pi7Endo_surjective_complex (Stage2.mapPic0 ι y)
  obtain ⟨x, hx⟩ := pi7_preimage_descends ι hz
  refine ⟨x, Stage2.mapPic0_injective ι ?_⟩
  rw [Stage2.mapPic0_pi7Endo, hx, hz]

/-- **Export 10**: `ker(π₇ : Pic0 L →+ Pic0 L)` has exact cardinality `49` for any algebraically
closed char-0 field `L` admitting an embedding `ι : L →+* ℂ`. -/
theorem card_ker_pi7Endo_of_isAlgClosed_emb {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : L →+* ℂ) :
    Nat.card (Stage2.pi7Endo : Stage2.Pic0 L →+ Stage2.Pic0 L).ker = 49 := by
  let f : (Stage2.pi7Endo : Stage2.Pic0 L →+ Stage2.Pic0 L).ker →
      (Stage2.pi7Endo : Stage2.Pic0 ℂ →+ Stage2.Pic0 ℂ).ker :=
    fun x => ⟨Stage2.mapPic0 ι x.1, by
      rw [AddMonoidHom.mem_ker, ← Stage2.mapPic0_pi7Endo, x.2, map_zero]⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (Stage2.mapPic0_injective ι (congrArg Subtype.val h)), fun z => ?_⟩
    have hz : Stage2.pi7Endo z.1 = Stage2.mapPic0 ι 0 := by rw [map_zero]; exact z.2
    obtain ⟨x, hx⟩ := pi7_preimage_descends ι hz
    have hx_ker : x ∈ (Stage2.pi7Endo : Stage2.Pic0 L →+ Stage2.Pic0 L).ker := by
      rw [AddMonoidHom.mem_ker]
      apply Stage2.mapPic0_injective ι
      rw [Stage2.mapPic0_pi7Endo, hx, z.2, map_zero]
    exact ⟨⟨x, hx_ker⟩, Subtype.ext hx⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij), card_ker_pi7Endo_complex]

end BdmtvSplitCartan13.Stage3

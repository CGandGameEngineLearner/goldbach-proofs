import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexCharts
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelResidue
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBezout
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBase
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelPair
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelBranches
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.ComplexAbelZeros
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 3 (Complex Analytic Abel Addition Law on `Q_f(ℂ)` via `F_add / G_add`)

Proves the local Abel addition identity `C.ajLoc (B.tQ tA tB) = C.ajLoc tA + C.ajLoc tB`
via 1-variable radial lines (`abel_add_identity`) and packages `exists_abelAdditionData`
together with `exists_good_shift`.
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

set_option maxHeartbeats 1200000 in
lemma abel_add_identity {C : CanonicalCharts} (B : AbelBranchSetup C) : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ, ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ,
    C.ajLoc (B.tQ tA tB) = C.ajLoc tA + C.ajLoc tB := by
  let y0f : ℂ → ℂ := fun t => t / C.w₀ t
  let y1f : ℂ → ℂ := fun t => 1 / t
  have hajLoc_cont : ContinuousOn C.ajLoc (Metric.ball (0 : Fin 3 → ℂ) C.r₀) := fun t ht =>
    (C.ajLoc_hasFDerivAt fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm t j) (by simpa [Metric.mem_ball, dist_zero_right] using ht)).continuousAt.continuousWithinAt
  -- First prove for tA ∈ A_good and tB ∈ B.GoodB tA using radial line u ↦ u • tB!
  have hgood_eq : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ,
      tA 0 ≠ 0 → tA 1 ≠ 0 → y0f (tA 0) ≠ y1f (tA 1) →
      ∀ tB ∈ B.GoodB tA, C.ajLoc (B.tQ tA tB) = C.ajLoc tA + C.ajLoc tB := by
    intro tA htA ha0 ha1 ha01 tB htB
    ext i
    let φ : ℂ → ℂ := fun u => C.ajLoc (B.tQ tA (u • tB)) i - C.ajLoc (u • tB) i
    have hu_in_2δ : ∀ u ∈ Metric.ball (0 : ℂ) 2, u • tB ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * B.δ) := fun u hu => by
      rw [Metric.mem_ball, dist_zero_right, norm_smul]
      have h1 : ‖u‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have h2 : ‖tB‖ < B.δ := by simpa [Metric.mem_ball, dist_zero_right] using htB.2
      calc ‖u‖ * ‖tB‖ ≤ 2 * ‖tB‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg tB)
        _ < 2 * B.δ := by linarith only [h2, B.hδ_pos]
    have htA_2δ : tA ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * B.δ) :=
      Metric.ball_subset_ball (by linarith only [B.hδ_pos]) htA
    have hφ_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 2,
        HasDerivAt φ
          ((∑ j : Fin 3, C.omegaPull j i (B.tQ tA (u • tB) j) * deriv (fun w => B.tQ tA (w • tB) j) u) -
           (∑ j : Fin 3, C.omegaPull j i ((u • tB) j) * tB j)) u := by
      intro u hu
      have hu2 := hu_in_2δ u hu
      have hline : HasDerivAt (fun w : ℂ => w • tB) tB u := by
        simpa using (hasDerivAt_id u).smul_const tB
      have htQ_d : DifferentiableAt ℂ (fun w : ℂ => B.tQ tA (w • tB)) u :=
        DifferentiableAt.comp (f := fun w : ℂ => (tA, w • tB)) u (B.htQ_diff tA htA_2δ (u • tB) hu2)
          ((differentiableAt_const tA).prodMk hline.differentiableAt)
      have haj1 : HasDerivAt (fun w : ℂ => C.ajLoc (B.tQ tA (w • tB)) i)
          (∑ j : Fin 3, C.omegaPull j i (B.tQ tA (u • tB) j) * deriv (fun w => B.tQ tA (w • tB) j) u) u := by
        have hpi := (C.ajLoc_hasFDerivAt (B.htQ_ball tA htA_2δ (u • tB) hu2)).comp u htQ_d.hasFDerivAt
        have hd := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt.comp u hpi).hasDerivAt
        refine hd.congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.pi_apply, sum_apply, smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj_d : HasDerivAt (fun w => B.tQ tA (w • tB) j) ((fderiv ℂ (fun w => B.tQ tA (w • tB)) u 1) j) u :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).hasFDerivAt.comp u htQ_d.hasFDerivAt).hasDerivAt
        rw [hj_d.deriv]
      have haj2 : HasDerivAt (fun w : ℂ => C.ajLoc (w • tB) i)
          (∑ j : Fin 3, C.omegaPull j i ((u • tB) j) * tB j) u := by
        have hu_r : ∀ j, (u • tB) j ∈ Metric.ball 0 C.r₀ := fun j => by
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_le_of_lt (norm_le_pi_norm (u • tB) j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hu2) B.h2δ_le_r0)
        have hpi := (C.ajLoc_hasFDerivAt hu_r).comp u hline.hasFDerivAt
        have hd := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt.comp u hpi).hasDerivAt
        refine hd.congr_deriv ?_
        simp [sum_apply, smul_eq_mul]
      exact haj1.sub haj2
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 2) := fun u hu =>
      (hφ_deriv u hu).differentiableAt.differentiableWithinAt
    have hline_cont : ContinuousAt (fun u : ℂ => u • tB) 1 := continuousAt_id.smul continuousAt_const
    have hgood_nhds : { u : ℂ | u ∈ Metric.ball (0 : ℂ) 2 ∧ u • tB ∈ B.GoodB2 tA } ∈ 𝓝 (1 : ℂ) :=
      Filter.inter_mem
        (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right, norm_one]; norm_num))
        (hline_cont.preimage_mem_nhds ((B.hGoodB2_open tA htA_2δ).mem_nhds (by change (1 : ℂ) • tB ∈ _; rw [one_smul]; exact htB.1)))
    have hderiv_nhds : ∀ᶠ u in 𝓝 (1 : ℂ), deriv φ u = 0 := by
      filter_upwards [hgood_nhds] with u ⟨hu_b, hu_g⟩
      rw [(hφ_deriv u hu_b).deriv]
      have hu2 := hu_in_2δ u hu_b
      have hline_d : HasDerivAt (fun w : ℂ => w • tB) tB u := by simpa using (hasDerivAt_id u).smul_const tB
      have hF_u_d : DifferentiableAt ℂ (fun w : ℂ => F_add C tA (w • tB)) u :=
        DifferentiableAt.comp (f := fun w : ℂ => (tA, w • tB)) u (B.hF_diff tA htA_2δ (u • tB) hu2)
          ((differentiableAt_const tA).prodMk hline_d.differentiableAt)
      have hG_u_d : DifferentiableAt ℂ (fun w : ℂ => B.G_add tA (w • tB)) u :=
        DifferentiableAt.comp (f := fun w : ℂ => (tA, w • tB)) u (B.hG_diff tA htA_2δ (u • tB) hu2)
          ((differentiableAt_const tA).prodMk hline_d.differentiableAt)
      have htQ_u_d : DifferentiableAt ℂ (fun w : ℂ => B.tQ tA (w • tB)) u :=
        DifferentiableAt.comp (f := fun w : ℂ => (tA, w • tB)) u (B.htQ_diff tA htA_2δ (u • tB) hu2)
          ((differentiableAt_const tA).prodMk hline_d.differentiableAt)
      have hS_u_d : ∀ s : Fin 3, DifferentiableAt ℂ (fun w => (B.S_pt tA (w • tB) s).1) u ∧
          DifferentiableAt ℂ (fun w => (B.S_pt tA (w • tB) s).2) u := fun s =>
        ⟨DifferentiableAt.comp (f := fun w : ℂ => (tA, w • tB)) u (B.hS_diff tA htA_2δ (u • tB) hu2 s).1
          ((differentiableAt_const tA).prodMk hline_d.differentiableAt),
         DifferentiableAt.comp (f := fun w : ℂ => (tA, w • tB)) u (B.hS_diff tA htA_2δ (u • tB) hu2 s).2
          ((differentiableAt_const tA).prodMk hline_d.differentiableAt)⟩
      have hF_data := (certify_F_add_zeros B tA htA_2δ (u • tB) hu_g).2 ha0 ha1 ha01
      have hG_data := certify_B.G_add_zeros B tA htA_2δ (u • tB) hu_g
      -- Helper: RegularAtInf for F_add(tA, u • tB) and B.G_add(tA, u • tB)
      have hreg_F : RegularAtInf (fun k => deriv (fun w => F_add C tA (w • tB) k) u) (F_add C tA (u • tB)) := by
        refine ⟨Or.inl hF_data.2.2.2.2.2.2.2.1, Or.inl hF_data.2.2.2.2.2.2.2.2.1,
          Or.inr ⟨hF_data.2.2.2.2.2.2.2.2.2.1, hF_data.2.2.2.2.2.2.2.2.2.2, ?_⟩⟩
        -- Since evalV3 (F_add tA (w • tB)) 1 1 0 = 0 identically near u, its derivative at u is 0!
        have hev0 : (fun w => evalV3 (F_add C tA (w • tB)) 1 1 0) =ᶠ[𝓝 u] fun _ => 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hu_b] with w hw
          have hw2 := hu_in_2δ w hw
          have htA_r : ∀ j, tA j ∈ Metric.ball 0 C.r₀ := fun j => by
            rw [Metric.mem_ball, dist_zero_right]
            exact lt_of_le_of_lt (norm_le_pi_norm tA j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htA_2δ) B.h2δ_le_r0)
          have hw_r : ∀ j, (w • tB) j ∈ Metric.ball 0 C.r₀ := fun j => by
            rw [Metric.mem_ball, dist_zero_right]
            exact lt_of_le_of_lt (norm_le_pi_norm (w • tB) j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hw2) B.h2δ_le_r0)
          exact (F_add_props C htA_r hw_r (B.hF_det_ne tA htA_2δ (w • tB) hw2)).2.2.2.2.1
        have hsum_d : HasDerivAt (fun w => evalV3 (F_add C tA (w • tB)) 1 1 0)
            (evalV3 (fun k => deriv (fun w => F_add C tA (w • tB) k) u) 1 1 0) u := by
          have hrew : ∀ (c : Fin 10 → ℂ), evalV3 c 1 1 0 = ∑ k : Fin 10, c k * mon3 k 1 1 0 :=
            fun c => evalV3_eq_sum_mon3 c 1 1 0
          simp_rw [hrew]
          exact HasDerivAt.fun_sum fun k _ => ((differentiableAt_pi.mp hF_u_d k).hasDerivAt).mul_const _
        exact ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hev0).unique hsum_d |>.symm
      have hreg_G : RegularAtInf (fun k => deriv (fun w => B.G_add tA (w • tB) k) u) (B.G_add tA (u • tB)) := by
        have hvan_G : ∀ (x y z : ℂ), (∀ w ∈ Metric.ball (0 : ℂ) 2, evalV3 (B.G_add tA (w • tB)) x y z = 0) →
            evalV3 (fun k => deriv (fun w => B.G_add tA (w • tB) k) u) x y z = 0 := fun x y z hv => by
          have hev0 : (fun w => evalV3 (B.G_add tA (w • tB)) x y z) =ᶠ[𝓝 u] fun _ => 0 := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hu_b] with w hw; exact hv w hw
          have hsum_d : HasDerivAt (fun w => evalV3 (B.G_add tA (w • tB)) x y z)
              (evalV3 (fun k => deriv (fun w => B.G_add tA (w • tB) k) u) x y z) u := by
            have hrew : ∀ (c : Fin 10 → ℂ), evalV3 c x y z = ∑ k : Fin 10, c k * mon3 k x y z :=
              fun c => evalV3_eq_sum_mon3 c x y z
            simp_rw [hrew]
            exact HasDerivAt.fun_sum fun k _ => ((differentiableAt_pi.mp hG_u_d k).hasDerivAt).mul_const _
          exact ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hev0).unique hsum_d |>.symm
        have hG_inf_all : ∀ w ∈ Metric.ball (0 : ℂ) 2,
            evalV3 (B.G_add tA (w • tB)) 1 0 0 = 0 ∧ evalV3 (B.G_add tA (w • tB)) 0 1 0 = 0 ∧
            evalV3 (B.G_add tA (w • tB)) 1 1 0 = 0 := fun w hw => by
          have hG0 : B.G_add tA (w • tB) 0 = -2 := by rw [B.hG_eq]; unfold G_of_S; rw [Fin.cons_zero]
          have hGvec : (fun k => B.G_add tA (w • tB) k.succ) =
              solveLinear9 (MGMat (B.S_pt tA (w • tB))) (MGRhs (B.S_pt tA (w • tB))) := by
            ext k; rw [B.hG_eq]; unfold G_of_S; rw [Fin.cons_succ]
          have hGm := (MGMat_mulVec_iff (B.S_pt tA (w • tB)) (B.G_add tA (w • tB)) hG0).mp
            (by rw [hGvec]; exact solveLinear9_mulVec (B.hG_det_ne tA htA_2δ (w • tB) (hu_in_2δ w hw)) (MGRhs (B.S_pt tA (w • tB))))
          exact ⟨hGm.1, hGm.2.1, hGm.2.2.2.1⟩
        refine ⟨Or.inr ⟨hG_data.2.2.2.2.2.2.2.1.1, hG_data.2.2.2.2.2.2.2.1.2, hvan_G 1 0 0 fun w hw => (hG_inf_all w hw).1⟩,
          Or.inr ⟨hG_data.2.2.2.2.2.2.2.2.1.1, hG_data.2.2.2.2.2.2.2.2.1.2, hvan_G 0 1 0 fun w hw => (hG_inf_all w hw).2.1⟩,
          Or.inr ⟨hG_data.2.2.2.2.2.2.2.2.2.1.1, hG_data.2.2.2.2.2.2.2.2.2.1.2, hvan_G 1 1 0 fun w hw => (hG_inf_all w hw).2.2⟩⟩
      -- Apply cubic_family_abel_deriv_zero to F_add and B.G_add along w ↦ (tA, w • tB) at u!
      -- Note: cubic_family_abel_deriv_zero takes hQ, hF for ALL w : ℂ; since it only uses them on a nhds of u,
      -- wait: cubic_family_abel_deriv_zero uses (fun w => qfPoly (Z j w).1 (Z j w).2 1) = fun _ => 0 globally!
      -- So simply define cutoff versions Z_F_glob, F_glob that equal our family inside ball u ρ_loc and constant at u outside!
      -- Wait: even simpler! Only `F_glob w` and `Z_glob j w` at `u` matter for derivatives; we can just set them
      -- to `if w ∈ Metric.ball u ρ_loc then ... else ...(u)`!
      obtain ⟨ρ_loc, hρ_loc, hρ_loc_sub⟩ := Metric.isOpen_iff.mp
        (Metric.isOpen_ball.inter (continuous_id.smul continuous_const |>.isOpen_preimage _ (B.hGoodB2_open tA htA_2δ))) u ⟨hu_b, hu_g⟩
      let F_loc : ℂ → Fin 10 → ℂ := fun w => if w ∈ Metric.ball u ρ_loc then F_add C tA (w • tB) else F_add C tA (u • tB)
      let G_loc : ℂ → Fin 10 → ℂ := fun w => if w ∈ Metric.ball u ρ_loc then B.G_add tA (w • tB) else B.G_add tA (u • tB)
      let S_loc : Fin 3 → ℂ → ℂ × ℂ := fun s w => if w ∈ Metric.ball u ρ_loc then B.S_pt tA (w • tB) s else B.S_pt tA (u • tB) s
      let B_loc : Fin 3 → ℂ → ℂ × ℂ := fun j w => if w ∈ Metric.ball u ρ_loc then C.aff j ((w • tB) j) else C.aff j ((u • tB) j)
      let Q_loc : Fin 3 → ℂ → ℂ × ℂ := fun j w => if w ∈ Metric.ball u ρ_loc then C.aff j (B.tQ tA (w • tB) j) else C.aff j (B.tQ tA (u • tB) j)
      let ZF_loc : Fin 11 → ℂ → ℂ × ℂ := fun j w =>
        match j with
        | 0 => C.aff 0 (tA 0)
        | 1 => C.aff 1 (tA 1)
        | 2 => C.aff 2 (tA 2)
        | 3 => B_loc 0 w
        | 4 => B_loc 1 w
        | 5 => B_loc 2 w
        | 6 => (1, 0)
        | 7 => (5 / 2, 3 / 2)
        | 8 => S_loc 0 w
        | 9 => S_loc 1 w
        | 10 => S_loc 2 w
      let ZG_loc : Fin 9 → ℂ → ℂ × ℂ := fun j w =>
        match j with
        | 0 => (1, 1)
        | 1 => Q_loc 0 w
        | 2 => Q_loc 1 w
        | 3 => Q_loc 2 w
        | 4 => (1, 0)
        | 5 => (5 / 2, 3 / 2)
        | 6 => S_loc 0 w
        | 7 => S_loc 1 w
        | 8 => S_loc 2 w
      have hFloc_ev : F_loc =ᶠ[𝓝 u] fun w => F_add C tA (w • tB) := by
        filter_upwards [Metric.ball_mem_nhds u hρ_loc] with w hw; dsimp only [F_loc]; simp only [hw, ↓reduceIte]
      have hGloc_ev : G_loc =ᶠ[𝓝 u] fun w => B.G_add tA (w • tB) := by
        filter_upwards [Metric.ball_mem_nhds u hρ_loc] with w hw; dsimp only [G_loc]; simp only [hw, ↓reduceIte]
      have hSloc_ev : ∀ s, S_loc s =ᶠ[𝓝 u] fun w => B.S_pt tA (w • tB) s := fun s => by
        filter_upwards [Metric.ball_mem_nhds u hρ_loc] with w hw; dsimp only [S_loc]; simp only [hw, ↓reduceIte]
      have hBloc_ev : ∀ j, B_loc j =ᶠ[𝓝 u] fun w => C.aff j ((w • tB) j) := fun j => by
        filter_upwards [Metric.ball_mem_nhds u hρ_loc] with w hw; dsimp only [B_loc]; simp only [hw, ↓reduceIte]
      have hQloc_ev : ∀ j, Q_loc j =ᶠ[𝓝 u] fun w => C.aff j (B.tQ tA (w • tB) j) := fun j => by
        filter_upwards [Metric.ball_mem_nhds u hρ_loc] with w hw; dsimp only [Q_loc]; simp only [hw, ↓reduceIte]
      have hu_r : ∀ j, (u • tB) j ∈ Metric.ball 0 C.r₀ := fun j => by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (norm_le_pi_norm (u • tB) j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hu2) B.h2δ_le_r0)
      have hq_r : ∀ j, B.tQ tA (u • tB) j ∈ Metric.ball 0 C.r₀ := B.htQ_ball tA htA_2δ (u • tB) hu2
      -- Differentiability of aff j at t ∈ ball 0 C.r₀ (t ≠ 0 for j = 0, 1)
      have haff_d : ∀ (j : Fin 3) (t : ℂ), t ∈ Metric.ball 0 C.r₀ → (j = 0 → t ≠ 0) → (j = 1 → t ≠ 0) →
          DifferentiableAt ℂ (fun s => (C.aff j s).1) t ∧ DifferentiableAt ℂ (fun s => (C.aff j s).2) t := by
        intro j t ht h0 h1; fin_cases j
        · have hw := (C.hw0_nz t ht (h0 rfl)).1
          have hwd := (C.hw0_on t ht).2.2.differentiableAt
          exact ⟨(differentiableAt_const 1).div hwd hw, differentiableAt_id.div hwd hw⟩
        · have hwd := (C.hw1_on t ht).2.2.differentiableAt
          exact ⟨hwd.div differentiableAt_id (h1 rfl), (differentiableAt_const 1).div differentiableAt_id (h1 rfl)⟩
        · have hw := (C.hw2_nz t ht).1
          have hwd := (C.hw2_on t ht).2.2.differentiableAt
          exact ⟨(differentiableAt_const 1).div hwd hw, ((differentiableAt_const 1).add differentiableAt_id).div hwd hw⟩
      have hB_deriv : ∀ j : Fin 3,
          DifferentiableAt ℂ (fun w => (B_loc j w).1) u ∧ DifferentiableAt ℂ (fun w => (B_loc j w).2) u ∧
          (omegaNum i (C.aff j ((u • tB) j)).1 (C.aff j ((u • tB) j)).2 1 /
            qfDx (C.aff j ((u • tB) j)).1 (C.aff j ((u • tB) j)).2 1) *
            deriv (fun w => (B_loc j w).2) u = -C.omegaPull j i ((u • tB) j) * tB j := by
        intro j
        have hnz0 : j = 0 → (u • tB) j ≠ 0 := fun h => by rw [h]; exact hu_g.2.1
        have hnz1 : j = 1 → (u • tB) j ≠ 0 := fun h => by rw [h]; exact hu_g.2.2.1
        have ha_d := haff_d j ((u • tB) j) (hu_r j) hnz0 hnz1
        have hlin : HasDerivAt (fun w : ℂ => (w • tB) j) (tB j) u := by
          simpa using (hasDerivAt_id u).mul_const (tB j)
        have hc1 : DifferentiableAt ℂ (fun w => (C.aff j ((w • tB) j)).1) u :=
          DifferentiableAt.comp (f := fun w : ℂ => (w • tB) j) u ha_d.1 hlin.differentiableAt
        have hc2 : HasDerivAt (fun w => (C.aff j ((w • tB) j)).2) (deriv (fun s => (C.aff j s).2) ((u • tB) j) * tB j) u :=
          HasDerivAt.comp (h := fun w : ℂ => (w • tB) j) u ha_d.2.hasDerivAt hlin
        have hd1 : DifferentiableAt ℂ (fun w => (B_loc j w).1) u :=
          hc1.congr_of_eventuallyEq ((hBloc_ev j).mono fun _ h => congrArg Prod.fst h)
        have hd2 : HasDerivAt (fun w => (B_loc j w).2) (deriv (fun s => (C.aff j s).2) ((u • tB) j) * tB j) u :=
          hc2.congr_of_eventuallyEq ((hBloc_ev j).mono fun _ h => congrArg Prod.snd h)
        refine ⟨hd1, hd2.differentiableAt, ?_⟩
        rw [hd2.deriv, ← mul_assoc, (C.omegaPull_eq_neg_affine j i (hu_r j) hnz0 hnz1).2]
      have hQ_deriv : ∀ j : Fin 3,
          DifferentiableAt ℂ (fun w => (Q_loc j w).1) u ∧ DifferentiableAt ℂ (fun w => (Q_loc j w).2) u ∧
          (omegaNum i (C.aff j (B.tQ tA (u • tB) j)).1 (C.aff j (B.tQ tA (u • tB) j)).2 1 /
            qfDx (C.aff j (B.tQ tA (u • tB) j)).1 (C.aff j (B.tQ tA (u • tB) j)).2 1) *
            deriv (fun w => (Q_loc j w).2) u =
            -C.omegaPull j i (B.tQ tA (u • tB) j) * deriv (fun w => B.tQ tA (w • tB) j) u := by
        intro j
        have hnz0 : j = 0 → B.tQ tA (u • tB) j ≠ 0 := fun h => by rw [h]; exact hu_g.2.2.2.2.2.2.2.1
        have hnz1 : j = 1 → B.tQ tA (u • tB) j ≠ 0 := fun h => by rw [h]; exact hu_g.2.2.2.2.2.2.2.2.1
        have ha_d := haff_d j (B.tQ tA (u • tB) j) (hq_r j) hnz0 hnz1
        have hqj_d : DifferentiableAt ℂ (fun w => B.tQ tA (w • tB) j) u :=
          (differentiableAt_pi.mp htQ_u_d j)
        have hc1 : DifferentiableAt ℂ (fun w => (C.aff j (B.tQ tA (w • tB) j)).1) u :=
          DifferentiableAt.comp (f := fun w : ℂ => B.tQ tA (w • tB) j) u ha_d.1 hqj_d
        have hc2 : HasDerivAt (fun w => (C.aff j (B.tQ tA (w • tB) j)).2)
            (deriv (fun s => (C.aff j s).2) (B.tQ tA (u • tB) j) * deriv (fun w => B.tQ tA (w • tB) j) u) u :=
          HasDerivAt.comp (h := fun w : ℂ => B.tQ tA (w • tB) j) u ha_d.2.hasDerivAt hqj_d.hasDerivAt
        have hd1 : DifferentiableAt ℂ (fun w => (Q_loc j w).1) u :=
          hc1.congr_of_eventuallyEq ((hQloc_ev j).mono fun _ h => congrArg Prod.fst h)
        have hd2 : HasDerivAt (fun w => (Q_loc j w).2)
            (deriv (fun s => (C.aff j s).2) (B.tQ tA (u • tB) j) * deriv (fun w => B.tQ tA (w • tB) j) u) u :=
          hc2.congr_of_eventuallyEq ((hQloc_ev j).mono fun _ h => congrArg Prod.snd h)
        refine ⟨hd1, hd2.differentiableAt, ?_⟩
        rw [hd2.deriv, ← mul_assoc, (C.omegaPull_eq_neg_affine j i (hq_r j) hnz0 hnz1).2]
      have hB_in : ∀ (k : Fin 3) w, w ∈ Metric.ball u ρ_loc → B_loc k w = C.aff k ((w • tB) k) :=
        fun k w hw => by dsimp only [B_loc]; simp only [hw, ↓reduceIte]
      have hB_out : ∀ (k : Fin 3) w, w ∉ Metric.ball u ρ_loc → B_loc k w = B_loc k u :=
        fun k w hw => by dsimp only [B_loc]; simp only [hw, Metric.mem_ball_self hρ_loc, ↓reduceIte]
      have hQ_in : ∀ (k : Fin 3) w, w ∈ Metric.ball u ρ_loc → Q_loc k w = C.aff k (B.tQ tA (w • tB) k) :=
        fun k w hw => by dsimp only [Q_loc]; simp only [hw, ↓reduceIte]
      have hQ_out : ∀ (k : Fin 3) w, w ∉ Metric.ball u ρ_loc → Q_loc k w = Q_loc k u :=
        fun k w hw => by dsimp only [Q_loc]; simp only [hw, Metric.mem_ball_self hρ_loc, ↓reduceIte]
      have hS_in : ∀ (k : Fin 3) w, w ∈ Metric.ball u ρ_loc → S_loc k w = B.S_pt tA (w • tB) k :=
        fun k w hw => by dsimp only [S_loc]; simp only [hw, ↓reduceIte]
      have hS_out : ∀ (k : Fin 3) w, w ∉ Metric.ball u ρ_loc → S_loc k w = S_loc k u :=
        fun k w hw => by dsimp only [S_loc]; simp only [hw, Metric.mem_ball_self hρ_loc, ↓reduceIte]
      have hZF_in : ∀ w ∈ Metric.ball u ρ_loc, ∀ j : Fin 11, ZF_loc j w =
          (![C.aff 0 (tA 0), C.aff 1 (tA 1), C.aff 2 (tA 2),
             C.aff 0 ((w • tB) 0), C.aff 1 ((w • tB) 1), C.aff 2 ((w • tB) 2),
             (1, 0), (5 / 2, 3 / 2), B.S_pt tA (w • tB) 0, B.S_pt tA (w • tB) 1, B.S_pt tA (w • tB) 2] : Fin 11 → ℂ × ℂ) j := by
        intro w hw j; fin_cases j <;> dsimp only [ZF_loc]
        · rfl
        · rfl
        · rfl
        · exact hB_in 0 w hw
        · exact hB_in 1 w hw
        · exact hB_in 2 w hw
        · rfl
        · rfl
        · exact hS_in 0 w hw
        · exact hS_in 1 w hw
        · exact hS_in 2 w hw
      have hZF_out : ∀ w, w ∉ Metric.ball u ρ_loc → ∀ j : Fin 11, ZF_loc j w = ZF_loc j u := by
        intro w hw j; fin_cases j <;> dsimp only [ZF_loc]
        · exact hB_out 0 w hw
        · exact hB_out 1 w hw
        · exact hB_out 2 w hw
        · exact hS_out 0 w hw
        · exact hS_out 1 w hw
        · exact hS_out 2 w hw
      have hZG_in : ∀ w ∈ Metric.ball u ρ_loc, ∀ j : Fin 9, ZG_loc j w =
          (![(1, 1), C.aff 0 (B.tQ tA (w • tB) 0), C.aff 1 (B.tQ tA (w • tB) 1), C.aff 2 (B.tQ tA (w • tB) 2),
             (1, 0), (5 / 2, 3 / 2), B.S_pt tA (w • tB) 0, B.S_pt tA (w • tB) 1, B.S_pt tA (w • tB) 2] : Fin 9 → ℂ × ℂ) j := by
        intro w hw j; fin_cases j <;> dsimp only [ZG_loc]
        · rfl
        · exact hQ_in 0 w hw
        · exact hQ_in 1 w hw
        · exact hQ_in 2 w hw
        · rfl
        · rfl
        · exact hS_in 0 w hw
        · exact hS_in 1 w hw
        · exact hS_in 2 w hw
      have hZG_out : ∀ w, w ∉ Metric.ball u ρ_loc → ∀ j : Fin 9, ZG_loc j w = ZG_loc j u := by
        intro w hw j; fin_cases j <;> dsimp only [ZG_loc]
        · exact hQ_out 0 w hw
        · exact hQ_out 1 w hw
        · exact hQ_out 2 w hw
        · exact hS_out 0 w hw
        · exact hS_out 1 w hw
        · exact hS_out 2 w hw
      have hFu : F_loc u = F_add C tA (u • tB) := by dsimp only [F_loc]; simp only [Metric.mem_ball_self hρ_loc, ↓reduceIte]
      have hGu : G_loc u = B.G_add tA (u • tB) := by dsimp only [G_loc]; simp only [Metric.mem_ball_self hρ_loc, ↓reduceIte]
      have hF_in : ∀ w, w ∈ Metric.ball u ρ_loc → F_loc w = F_add C tA (w • tB) := fun w hw => by
        dsimp only [F_loc]; simp only [hw, ↓reduceIte]
      have hF_out : ∀ w, w ∉ Metric.ball u ρ_loc → F_loc w = F_add C tA (u • tB) := fun w hw => by
        dsimp only [F_loc]; simp only [hw, ↓reduceIte]
      have hG_in : ∀ w, w ∈ Metric.ball u ρ_loc → G_loc w = B.G_add tA (w • tB) := fun w hw => by
        dsimp only [G_loc]; simp only [hw, ↓reduceIte]
      have hG_out : ∀ w, w ∉ Metric.ball u ρ_loc → G_loc w = B.G_add tA (u • tB) := fun w hw => by
        dsimp only [G_loc]; simp only [hw, ↓reduceIte]
      have hAbel_F := cubic_family_abel_deriv_zero F_loc ZF_loc u
        (fun k => (differentiableAt_pi.mp hF_u_d k).congr_of_eventuallyEq (hFloc_ev.mono fun _ h => congrFun h k))
        (fun j => by
          fin_cases j <;> dsimp [ZF_loc]
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨(hB_deriv 0).1, (hB_deriv 0).2.1⟩
          · exact ⟨(hB_deriv 1).1, (hB_deriv 1).2.1⟩
          · exact ⟨(hB_deriv 2).1, (hB_deriv 2).2.1⟩
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨(hS_u_d 0).1.congr_of_eventuallyEq ((hSloc_ev 0).mono fun _ h => congrArg Prod.fst h),
              (hS_u_d 0).2.congr_of_eventuallyEq ((hSloc_ev 0).mono fun _ h => congrArg Prod.snd h)⟩
          · exact ⟨(hS_u_d 1).1.congr_of_eventuallyEq ((hSloc_ev 1).mono fun _ h => congrArg Prod.fst h),
              (hS_u_d 1).2.congr_of_eventuallyEq ((hSloc_ev 1).mono fun _ h => congrArg Prod.snd h)⟩
          · exact ⟨(hS_u_d 2).1.congr_of_eventuallyEq ((hSloc_ev 2).mono fun _ h => congrArg Prod.fst h),
              (hS_u_d 2).2.congr_of_eventuallyEq ((hSloc_ev 2).mono fun _ h => congrArg Prod.snd h)⟩)
        (fun j w => by
          by_cases hw : w ∈ Metric.ball u ρ_loc
          · rw [hZF_in w hw j]; exact ((certify_F_add_zeros B tA htA_2δ (w • tB) (hρ_loc_sub hw).2).2 ha0 ha1 ha01).1 j
          · rw [hZF_out w hw j, hZF_in u (Metric.mem_ball_self hρ_loc) j]; exact hF_data.1 j)
        (fun j w => by
          by_cases hw : w ∈ Metric.ball u ρ_loc
          · rw [hF_in w hw, hZF_in w hw j]
            exact ((certify_F_add_zeros B tA htA_2δ (w • tB) (hρ_loc_sub hw).2).2 ha0 ha1 ha01).2.1 j
          · rw [hF_out w hw, hZF_out w hw j, hZF_in u (Metric.mem_ball_self hρ_loc) j]
            exact hF_data.2.1 j)
        (fun j => by rw [hZF_in u (Metric.mem_ball_self hρ_loc) j]; exact hF_data.2.2.1 j)
        (fun j => by rw [hFu, hZF_in u (Metric.mem_ball_self hρ_loc) j]; exact hF_data.2.2.2.1 j)
        (by
          have heq : (fun j : Fin 11 => (ZF_loc j u).2) = fun j =>
              ((![C.aff 0 (tA 0), C.aff 1 (tA 1), C.aff 2 (tA 2),
                C.aff 0 ((u • tB) 0), C.aff 1 ((u • tB) 1), C.aff 2 ((u • tB) 2),
                (1, 0), (5 / 2, 3 / 2), B.S_pt tA (u • tB) 0, B.S_pt tA (u • tB) 1, B.S_pt tA (u • tB) 2] : Fin 11 → ℂ × ℂ) j).2 :=
            funext fun j => congrArg Prod.snd (hZF_in u (Metric.mem_ball_self hρ_loc) j)
          rw [heq]; exact hF_data.2.2.2.2.1)
        (fun x y hQ hF => by
          rw [hFu] at hF
          obtain ⟨j, hj⟩ := hF_data.2.2.2.2.2.1 x y hQ hF
          exact ⟨j, by rw [hZF_in u (Metric.mem_ball_self hρ_loc) j]; exact hj⟩)
        (fun j x => by rw [hZF_in u (Metric.mem_ball_self hρ_loc) j]; exact hF_data.2.2.2.2.2.2.1 j x)
        (by
          have hHd : (fun k => deriv (fun w => F_loc w k) u) = fun k => deriv (fun w => F_add C tA (w • tB) k) u :=
            funext fun k => Filter.EventuallyEq.deriv_eq (hFloc_ev.mono fun _ h => congrFun h k)
          rw [hFu, hHd]; exact hreg_F)
        i
      have hAbel_G := cubic_family_abel_deriv_zero G_loc ZG_loc u
        (fun k => (differentiableAt_pi.mp hG_u_d k).congr_of_eventuallyEq (hGloc_ev.mono fun _ h => congrFun h k))
        (fun j => by
          fin_cases j <;> dsimp [ZG_loc]
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨(hQ_deriv 0).1, (hQ_deriv 0).2.1⟩
          · exact ⟨(hQ_deriv 1).1, (hQ_deriv 1).2.1⟩
          · exact ⟨(hQ_deriv 2).1, (hQ_deriv 2).2.1⟩
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨differentiableAt_const _, differentiableAt_const _⟩
          · exact ⟨(hS_u_d 0).1.congr_of_eventuallyEq ((hSloc_ev 0).mono fun _ h => congrArg Prod.fst h),
              (hS_u_d 0).2.congr_of_eventuallyEq ((hSloc_ev 0).mono fun _ h => congrArg Prod.snd h)⟩
          · exact ⟨(hS_u_d 1).1.congr_of_eventuallyEq ((hSloc_ev 1).mono fun _ h => congrArg Prod.fst h),
              (hS_u_d 1).2.congr_of_eventuallyEq ((hSloc_ev 1).mono fun _ h => congrArg Prod.snd h)⟩
          · exact ⟨(hS_u_d 2).1.congr_of_eventuallyEq ((hSloc_ev 2).mono fun _ h => congrArg Prod.fst h),
              (hS_u_d 2).2.congr_of_eventuallyEq ((hSloc_ev 2).mono fun _ h => congrArg Prod.snd h)⟩)
        (fun j w => by
          by_cases hw : w ∈ Metric.ball u ρ_loc
          · rw [hZG_in w hw j]; exact (certify_B.G_add_zeros B tA htA_2δ (w • tB) (hρ_loc_sub hw).2).1 j
          · rw [hZG_out w hw j, hZG_in u (Metric.mem_ball_self hρ_loc) j]; exact hG_data.1 j)
        (fun j w => by
          by_cases hw : w ∈ Metric.ball u ρ_loc
          · rw [hG_in w hw, hZG_in w hw j]
            exact (certify_B.G_add_zeros B tA htA_2δ (w • tB) (hρ_loc_sub hw).2).2.1 j
          · rw [hG_out w hw, hZG_out w hw j, hZG_in u (Metric.mem_ball_self hρ_loc) j]
            exact hG_data.2.1 j)
        (fun j => by rw [hZG_in u (Metric.mem_ball_self hρ_loc) j]; exact hG_data.2.2.1 j)
        (fun j => by rw [hGu, hZG_in u (Metric.mem_ball_self hρ_loc) j]; exact hG_data.2.2.2.1 j)
        (by
          have heq : (fun j : Fin 9 => (ZG_loc j u).2) = fun j =>
              ((![(1, 1), C.aff 0 (B.tQ tA (u • tB) 0), C.aff 1 (B.tQ tA (u • tB) 1), C.aff 2 (B.tQ tA (u • tB) 2),
                (1, 0), (5 / 2, 3 / 2), B.S_pt tA (u • tB) 0, B.S_pt tA (u • tB) 1, B.S_pt tA (u • tB) 2] : Fin 9 → ℂ × ℂ) j).2 :=
            funext fun j => congrArg Prod.snd (hZG_in u (Metric.mem_ball_self hρ_loc) j)
          rw [heq]; exact hG_data.2.2.2.2.1)
        (fun x y hQ hG => by
          rw [hGu] at hG
          obtain ⟨j, hj⟩ := hG_data.2.2.2.2.2.1 x y hQ hG
          exact ⟨j, by rw [hZG_in u (Metric.mem_ball_self hρ_loc) j]; exact hj⟩)
        (fun j x => by rw [hZG_in u (Metric.mem_ball_self hρ_loc) j]; exact hG_data.2.2.2.2.2.2.1 j x)
        (by
          have hHd : (fun k => deriv (fun w => G_loc w k) u) = fun k => deriv (fun w => B.G_add tA (w • tB) k) u :=
            funext fun k => Filter.EventuallyEq.deriv_eq (hGloc_ev.mono fun _ h => congrFun h k)
          rw [hGu, hHd]; exact hreg_G)
        i
      -- Expand both Fin 11 and Fin 9 sums with concrete numerals so `ZF_loc`/`ZG_loc` reduce cleanly!
      have hsum11 : ∀ f : Fin 11 → ℂ, ∑ j : Fin 11, f j =
          f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) := fun f => by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
      have hsum9 : ∀ f : Fin 9 → ℂ, ∑ j : Fin 9, f j =
          f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := fun f => by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
      have hBu : ∀ j, B_loc j u = C.aff j ((u • tB) j) := fun j => by
        dsimp only [B_loc]; simp only [Metric.mem_ball_self hρ_loc, ↓reduceIte]
      have hQu : ∀ j, Q_loc j u = C.aff j (B.tQ tA (u • tB) j) := fun j => by
        dsimp only [Q_loc]; simp only [Metric.mem_ball_self hρ_loc, ↓reduceIte]
      rw [hsum11] at hAbel_F
      rw [hsum9] at hAbel_G
      dsimp only [ZF_loc] at hAbel_F
      dsimp only [ZG_loc] at hAbel_G
      simp only [deriv_const, mul_zero, zero_add, hBu, hQu] at hAbel_F hAbel_G
      have hF_simp : -(C.omegaPull 0 i ((u • tB) 0) * tB 0 + C.omegaPull 1 i ((u • tB) 1) * tB 1 +
          C.omegaPull 2 i ((u • tB) 2) * tB 2) +
          ((omegaNum i (S_loc 0 u).1 (S_loc 0 u).2 1 / qfDx (S_loc 0 u).1 (S_loc 0 u).2 1) * deriv (fun w => (S_loc 0 w).2) u +
           (omegaNum i (S_loc 1 u).1 (S_loc 1 u).2 1 / qfDx (S_loc 1 u).1 (S_loc 1 u).2 1) * deriv (fun w => (S_loc 1 w).2) u +
           (omegaNum i (S_loc 2 u).1 (S_loc 2 u).2 1 / qfDx (S_loc 2 u).1 (S_loc 2 u).2 1) * deriv (fun w => (S_loc 2 w).2) u) = 0 := by
        have hb0 := (hB_deriv 0).2.2; have hb1 := (hB_deriv 1).2.2; have hb2 := (hB_deriv 2).2.2
        linear_combination hAbel_F - hb0 - hb1 - hb2
      have hG_simp : -(C.omegaPull 0 i (B.tQ tA (u • tB) 0) * deriv (fun w => B.tQ tA (w • tB) 0) u +
          C.omegaPull 1 i (B.tQ tA (u • tB) 1) * deriv (fun w => B.tQ tA (w • tB) 1) u +
          C.omegaPull 2 i (B.tQ tA (u • tB) 2) * deriv (fun w => B.tQ tA (w • tB) 2) u) +
          ((omegaNum i (S_loc 0 u).1 (S_loc 0 u).2 1 / qfDx (S_loc 0 u).1 (S_loc 0 u).2 1) * deriv (fun w => (S_loc 0 w).2) u +
           (omegaNum i (S_loc 1 u).1 (S_loc 1 u).2 1 / qfDx (S_loc 1 u).1 (S_loc 1 u).2 1) * deriv (fun w => (S_loc 1 w).2) u +
           (omegaNum i (S_loc 2 u).1 (S_loc 2 u).2 1 / qfDx (S_loc 2 u).1 (S_loc 2 u).2 1) * deriv (fun w => (S_loc 2 w).2) u) = 0 := by
        have hq0 := (hQ_deriv 0).2.2; have hq1 := (hQ_deriv 1).2.2; have hq2 := (hQ_deriv 2).2.2
        linear_combination hAbel_G - hq0 - hq1 - hq2
      simp only [Fin.sum_univ_three]
      linear_combination hF_simp - hG_simp
    have heq10 := holo_eq_at_one_zero_of_deriv_zero_nhds hφ_diff hderiv_nhds
    dsimp only [φ] at heq10
    rw [one_smul, zero_smul, B.htQ_zero_right tA (Metric.ball_subset_ball (by linarith only [B.hδ_pos]) htA)] at heq10
    have haj0 : C.ajLoc 0 i = 0 := by simp [CanonicalCharts.ajLoc, holoInt_zero]
    rw [haj0, sub_zero] at heq10
    simp only [Pi.add_apply]; linear_combination heq10
  -- Extend from tB ∈ B.GoodB tA (dense in ball 0 δ) to ALL tB ∈ ball 0 δ by continuity!
  have hA_good_eq : ∀ tA ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ,
      tA 0 ≠ 0 → tA 1 ≠ 0 → y0f (tA 0) ≠ y1f (tA 1) →
      ∀ tB ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ, C.ajLoc (B.tQ tA tB) = C.ajLoc tA + C.ajLoc tB := by
    intro tA htA ha0 ha1 ha01 tB htB
    have hδ2 : B.δ ≤ 2 * B.δ := by linarith only [B.hδ_pos]
    have hcontL : ContinuousAt (fun x => C.ajLoc (B.tQ tA x)) tB :=
      ContinuousAt.comp (f := fun x => B.tQ tA x)
        (C.ajLoc_hasFDerivAt (B.htQ_ball tA (Metric.ball_subset_ball hδ2 htA) tB (Metric.ball_subset_ball hδ2 htB))).continuousAt
        (ContinuousAt.comp (f := fun x => (tA, x))
          (B.htQ_diff tA (Metric.ball_subset_ball hδ2 htA) tB (Metric.ball_subset_ball hδ2 htB)).continuousAt
          (continuousAt_const.prodMk continuousAt_id))
    have hcontR : ContinuousAt (fun x => C.ajLoc tA + C.ajLoc x) tB :=
      continuousAt_const.add (hajLoc_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball B.hδ_le_r0 htB)))
    by_contra hne
    have hnhds := (hcontL.sub hcontR).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨x, hx1, hx2⟩ := B.hGoodB_dense tA htA (Metric.ball tB ρ) Metric.isOpen_ball ⟨tB, Metric.mem_ball_self hρ, htB⟩
    exact sub_ne_zero.mp (hρ_sub hx1) (hgood_eq tA htA ha0 ha1 ha01 x hx2)
  -- Finally extend from A_good (dense in ball 0 δ) to ALL tA ∈ ball 0 δ by continuity!
  intro tA htA tB htB
  have hδ2 : B.δ ≤ 2 * B.δ := by linarith only [B.hδ_pos]
  have hcontL : ContinuousAt (fun x => C.ajLoc (B.tQ x tB)) tA :=
    ContinuousAt.comp (f := fun x => B.tQ x tB)
      (C.ajLoc_hasFDerivAt (B.htQ_ball tA (Metric.ball_subset_ball hδ2 htA) tB (Metric.ball_subset_ball hδ2 htB))).continuousAt
      (ContinuousAt.comp (f := fun x => (x, tB))
        (B.htQ_diff tA (Metric.ball_subset_ball hδ2 htA) tB (Metric.ball_subset_ball hδ2 htB)).continuousAt
        (continuousAt_id.prodMk continuousAt_const))
  have hcontR : ContinuousAt (fun x => C.ajLoc x + C.ajLoc tB) tA :=
    (hajLoc_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball B.hδ_le_r0 htA))).add continuousAt_const
  by_contra hne
  have hnhds := Filter.inter_mem ((hcontL.sub hcontR).preimage_mem_nhds (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)))
    (Metric.isOpen_ball.mem_nhds htA)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨a0, ha0_b, ha0_ne⟩ := complex_abel_pick_ne (tA 0) ρ hρ {0}
  have ha0_nz : a0 ≠ 0 := by simpa using ha0_ne
  obtain ⟨a1, ha1_b, ha1_ne⟩ := complex_abel_pick_ne (tA 1) ρ hρ {0, (y0f a0)⁻¹}
  have ha1_nz : a1 ≠ 0 := fun h => ha1_ne (by simp [h])
  have ha01_ne : y0f a0 ≠ y1f a1 := fun h => ha1_ne (by
    have h1 : a1 = (y0f a0)⁻¹ := by dsimp [y1f] at h; rw [h]; field_simp [ha1_nz]
    simp [h1])
  let x : Fin 3 → ℂ := ![a0, a1, tA 2]
  have hx_b : x ∈ Metric.ball tA ρ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hρ]
    intro j; fin_cases j <;> [exact Metric.mem_ball.mp ha0_b; exact Metric.mem_ball.mp ha1_b; simpa [x] using hρ]
  exact sub_ne_zero.mp (hρ_sub hx_b).1 (hA_good_eq x (hρ_sub hx_b).2 ha0_nz ha1_nz ha01_ne tB htB)

private lemma ajLoc_eq_raw (C : CanonicalCharts) (t : Fin 3 → ℂ) :
    C.ajLoc t = fun i => ∑ j : Fin 3, holoInt (match j with
      | 0 => fun s => (![1, s, C.w₀ s] : Fin 3 → ℂ) i / qfDz 1 s (C.w₀ s)
      | 1 => fun s => (![C.w₁ s, 1, s] : Fin 3 → ℂ) i / qfDx (C.w₁ s) 1 s
      | 2 => fun s => (![1, 1 + s, C.w₂ s] : Fin 3 → ℂ) i / qfDz 1 (1 + s) (C.w₂ s)) (t j) := by
  ext i; unfold CanonicalCharts.ajLoc; refine Finset.sum_congr rfl fun j _ => ?_; fin_cases j <;> rfl

set_option maxHeartbeats 600000 in
/-- Existence of complete `AbelAdditionData` around `(P₀, P₁, P₄)` with local Abel addition and good shifts! -/
theorem exists_abelAdditionData (C : CanonicalCharts) : Nonempty (AbelAdditionData C) := by
  obtain ⟨B⟩ := exists_abelBranchSetup C
  have hδ2 : B.δ ≤ 2 * B.δ := by linarith only [B.hδ_pos]
  have hajRight : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) C.ε₀, C.ajLoc (C.ajInv v) = v := fun v hv => by
    rw [ajLoc_eq_raw]; exact C.hajInv_right v hv
  have hajLeft : ∀ t : Fin 3 → ℂ, (∀ j, t j ∈ Metric.ball 0 C.r₀) →
      C.ajLoc t ∈ Metric.ball (0 : Fin 3 → ℂ) C.ε₀ → C.ajInv (C.ajLoc t) = t := fun t ht hm => by
    rw [ajLoc_eq_raw] at hm ⊢; exact C.hajInv_left_open t ht hm
  -- 9. Choose ε₁ > 0 with 3 * ε₁ ≤ C.ε₀ and C.ajInv '' ball 0 (3 * ε₁) ⊆ ball 0 δ, and prove exists_good_shift!
  have hinv_nhds : { v : Fin 3 → ℂ | C.ajInv v ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ } ∈ 𝓝 (0 : Fin 3 → ℂ) :=
    (C.hajInv_cont.continuousAt (Metric.ball_mem_nhds 0 C.hε₀)).preimage_mem_nhds
      (by rw [C.hajInv_zero]; exact Metric.ball_mem_nhds 0 B.hδ_pos)
  obtain ⟨rε, hrε, hrε_sub⟩ := Metric.mem_nhds_iff.mp hinv_nhds
  let ε₁ : ℝ := (min rε C.ε₀) / 3
  have hε₁_pos : 0 < ε₁ := div_pos (lt_min hrε C.hε₀) (by norm_num)
  have hε₁_le : 3 * ε₁ ≤ C.ε₀ := by dsimp [ε₁]; linarith [min_le_right rε C.ε₀]
  have h3ε_le_rε : 3 * ε₁ ≤ rε := by dsimp [ε₁]; linarith [min_le_left rε C.ε₀]
  have hε₁_inv_ball : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * ε₁), C.ajInv v ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ :=
    fun v hv => hrε_sub (Metric.ball_subset_ball h3ε_le_rε hv)
  have htQ_ajInv : ∀ v₁ ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * ε₁), ∀ v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁,
      B.tQ (C.ajInv v₁) (C.ajInv v₂) = C.ajInv (v₁ + v₂) := by
    intro v₁ hv₁ v₂ hv₂
    have hv12 : v₁ + v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * ε₁) := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖v₁‖ < 2 * ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv₁
      have h2 : ‖v₂‖ < ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv₂
      exact lt_of_le_of_lt (norm_add_le v₁ v₂) (by linarith only [h1, h2])
    have hA_b := hε₁_inv_ball v₁ (Metric.ball_subset_ball (by linarith only [hε₁_pos]) hv₁)
    have hB_b := hε₁_inv_ball v₂ (Metric.ball_subset_ball (by linarith only [hε₁_pos]) hv₂)
    have hQ_r := B.htQ_ball (C.ajInv v₁) (Metric.ball_subset_ball hδ2 hA_b)
      (C.ajInv v₂) (Metric.ball_subset_ball hδ2 hB_b)
    have haj_eq : C.ajLoc (B.tQ (C.ajInv v₁) (C.ajInv v₂)) = v₁ + v₂ := by
      rw [abel_add_identity B _ hA_b _ hB_b,
        hajRight v₁ (Metric.ball_subset_ball (by linarith only [hε₁_pos, hε₁_le]) hv₁),
        hajRight v₂ (Metric.ball_subset_ball (by linarith only [hε₁_pos, hε₁_le]) hv₂)]
    have hleft := hajLeft (B.tQ (C.ajInv v₁) (C.ajInv v₂)) hQ_r
      (by rw [haj_eq]; exact Metric.ball_subset_ball hε₁_le hv12)
    rw [haj_eq] at hleft; exact hleft.symm
  have hajLoc_cont : ContinuousOn C.ajLoc (Metric.ball (0 : Fin 3 → ℂ) C.r₀) := fun t ht =>
    (C.ajLoc_hasFDerivAt fun j => by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm t j) (by simpa [Metric.mem_ball, dist_zero_right] using ht)).continuousAt.continuousWithinAt
  have hshift_dense : ∀ (a : Fin 3 → ℂ) (ha : a ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * ε₁))
      (tA : Fin 3 → ℂ) (htA : tA ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ),
      IsOpen { u ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁ | C.ajInv (a + u) ∈ B.GoodB tA } ∧
      ∀ W : Set (Fin 3 → ℂ), IsOpen W → (W ∩ Metric.ball (0 : Fin 3 → ℂ) ε₁).Nonempty →
        (W ∩ { u ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁ | C.ajInv (a + u) ∈ B.GoodB tA } ∩
          Metric.ball (0 : Fin 3 → ℂ) ε₁).Nonempty := by
    intro a ha tA htA
    have hau_in : ∀ u ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁, a + u ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * ε₁) := fun u hu => by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : ‖a‖ < 2 * ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using ha
      have h2 : ‖u‖ < ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hu
      exact lt_of_le_of_lt (norm_add_le a u) (by linarith only [h1, h2])
    constructor
    · rw [Metric.isOpen_iff]
      intro u ⟨hu_b, hu_g⟩
      have hcont : ContinuousAt (fun x => C.ajInv (a + x)) u :=
        ContinuousAt.comp (f := fun x => a + x)
          (C.hajInv_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hε₁_le (hau_in u hu_b))))
          (continuousAt_const.add continuousAt_id)
      exact Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hu_b)
        (hcont.preimage_mem_nhds ((B.hGoodB_open htA).mem_nhds hu_g)))
    · intro W hW ⟨w₀, hw₀W, hw₀B⟩
      let W' : Set (Fin 3 → ℂ) := { v | v - a ∈ W ∩ Metric.ball (0 : Fin 3 → ℂ) ε₁ }
      have hW'_open : IsOpen W' := (continuous_id.sub continuous_const).isOpen_preimage _ (hW.inter Metric.isOpen_ball)
      let T' : Set (Fin 3 → ℂ) := { t ∈ Metric.ball (0 : Fin 3 → ℂ) B.δ | C.ajLoc t ∈ W' }
      have hT'_open : IsOpen T' := by
        rw [Metric.isOpen_iff]; intro t ⟨ht_b, ht_W⟩
        exact Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.isOpen_ball.mem_nhds ht_b)
          ((hajLoc_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball B.hδ_le_r0 ht_b))).preimage_mem_nhds
            (hW'_open.mem_nhds ht_W)))
      have hT'_ne : (T' ∩ Metric.ball (0 : Fin 3 → ℂ) B.δ).Nonempty := by
        refine ⟨C.ajInv (a + w₀), ⟨hε₁_inv_ball _ (hau_in w₀ hw₀B), ?_⟩, hε₁_inv_ball _ (hau_in w₀ hw₀B)⟩
        change C.ajLoc (C.ajInv (a + w₀)) - a ∈ W ∩ Metric.ball (0 : Fin 3 → ℂ) ε₁
        rw [hajRight (a + w₀) (Metric.ball_subset_ball hε₁_le (hau_in w₀ hw₀B)), add_sub_cancel_left]
        exact ⟨hw₀W, hw₀B⟩
      obtain ⟨t, htT, htG⟩ := B.hGoodB_dense tA htA T' hT'_open hT'_ne
      let u := C.ajLoc t - a
      have hu_W : u ∈ W := htT.2.1
      have hu_B : u ∈ Metric.ball (0 : Fin 3 → ℂ) ε₁ := htT.2.2
      have hau_eq : a + u = C.ajLoc t := by dsimp [u]; abel
      have ht_r : ∀ j, t j ∈ Metric.ball 0 C.r₀ := fun j => by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (norm_le_pi_norm t j) (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using htT.1) B.hδ_le_r0)
      have hinv_eq : C.ajInv (a + u) = t := by
        rw [hau_eq]
        exact hajLeft t ht_r (by rw [← hau_eq]; exact Metric.ball_subset_ball hε₁_le (hau_in u hu_B))
      exact ⟨u, ⟨hu_W, hu_B, hinv_eq ▸ htG⟩, hu_B⟩
  refine ⟨⟨B.δ, B.hδ_pos, B.hδ_le_r0, B.S_pt, B.G_add, B.tQ,
    fun tA htA tB htB => B.htQ_ball tA (Metric.ball_subset_ball hδ2 htA) tB (Metric.ball_subset_ball hδ2 htB),
    abel_add_identity B, B.GoodB, fun _ _ _ h => h.2,
    fun tA htA tB htB => (certify_F_add_zeros B tA (Metric.ball_subset_ball hδ2 htA) tB htB.1).1,
    fun tA htA tB htB => (certify_B.G_add_zeros B tA (Metric.ball_subset_ball hδ2 htA) tB htB.1).2.2.2.2.2.2.2.2.2.2,
    ε₁, hε₁_pos, hε₁_le, hε₁_inv_ball, htQ_ajInv, ?_⟩⟩
  intro v₁ hv₁ v₂ hv₂
  have hv12 : v₁ + v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (2 * ε₁) := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖v₁‖ < ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv₁
    have h2 : ‖v₂‖ < ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv₂
    exact lt_of_le_of_lt (norm_add_le v₁ v₂) (by linarith)
  have h1 := hshift_dense 0 (Metric.mem_ball_self (by linarith only [hε₁_pos])) (C.ajInv v₁) (hε₁_inv_ball v₁ (Metric.ball_subset_ball (by linarith only [hε₁_pos]) hv₁))
  have h2 := hshift_dense v₁ (Metric.ball_subset_ball (by linarith only [hε₁_pos]) hv₁) (C.ajInv v₂) (hε₁_inv_ball v₂ (Metric.ball_subset_ball (by linarith only [hε₁_pos]) hv₂))
  have h3 := hshift_dense 0 (Metric.mem_ball_self (by linarith only [hε₁_pos]))
    (C.ajInv (v₁ + v₂)) (hε₁_inv_ball (v₁ + v₂) (Metric.ball_subset_ball (by linarith only [hε₁_pos]) hv12))
  have h12 := isOpen_inter_dense_ball h1.1 h2.1 h1.2 h2.2
  have h123 := isOpen_inter_dense_ball (h1.1.inter h2.1) h3.1 h12 h3.2
  obtain ⟨u, ⟨_, ⟨⟨huB, hu1⟩, ⟨_, hu2⟩⟩, ⟨_, hu3⟩⟩, _⟩ :=
    h123 Set.univ isOpen_univ ⟨0, trivial, Metric.mem_ball_self hε₁_pos⟩
  exact ⟨u, huB, by simpa using hu1, hu2, by simpa using hu3⟩


end BdmtvSplitCartan13.Stage3

end MergedPart0

section MergedPart1

/-!
# Stage 3 (Complex Abel-Jacobi Exponential Core: Bridge, Global Homomorphism & Discrete Kernel)

Foundational part of `Stage3/ComplexExp.lean`:
1. Bridge `ExactSimpleCubicZeros` to `Stage2.divHom 3`: `toV3`, `fromV3`, `evalV_toV3`,
   and `divHom_toV3_of_exactSimpleCubicZeros`.
2. Chart points `gammaPt`, divisor map `divOfT`, local exponential `expLocal`, local additivity
   `expLocal_add` (via 3 good shifts from `AbelAdditionData`), and global dyadic extension
   `complexExp : (Fin 3 → ℂ) →+ Stage2.Pic0 ℂ` with `complexExp_eq_divOfT` and `complexExp_ajLoc`.
3. Discrete kernel `complexExp_discrete_ker` via noncollinear degree-3 rigidity
   (`Stage2.noncollinear_deg3_ne_zero`).
-/

open Polynomial Set Filter Topology MeasureTheory
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

instance fact_thirteen_ne_zero_complex : Fact ((13 : ℂ) ≠ 0) := ⟨by norm_num⟩

/-! ## 1. Bridge `ExactSimpleCubicZeros` to `Stage2.divHom 3` -/

/-- Canonical embedding of the 10 cubic monomial indices `Fin 10` into `Stage2.ReducedMon 3`,
matching the monomial order of `evalV3` and `mon3`. -/
def mon3ToRed : Fin 10 → Stage2.ReducedMon 3
  | 0 => ⟨(0, 0, 3), ⟨rfl, by decide⟩⟩
  | 1 => ⟨(0, 1, 2), ⟨rfl, by decide⟩⟩
  | 2 => ⟨(0, 2, 1), ⟨rfl, by decide⟩⟩
  | 3 => ⟨(0, 3, 0), ⟨rfl, by decide⟩⟩
  | 4 => ⟨(1, 0, 2), ⟨rfl, by decide⟩⟩
  | 5 => ⟨(1, 1, 1), ⟨rfl, by decide⟩⟩
  | 6 => ⟨(1, 2, 0), ⟨rfl, by decide⟩⟩
  | 7 => ⟨(2, 0, 1), ⟨rfl, by decide⟩⟩
  | 8 => ⟨(2, 1, 0), ⟨rfl, by decide⟩⟩
  | 9 => ⟨(3, 0, 0), ⟨rfl, by decide⟩⟩

/-- Inverse map from `Stage2.ReducedMon 3` to `Fin 10`. -/
def redToMon3 (m : Stage2.ReducedMon 3) : Fin 10 :=
  match m.1 with
  | (0, 0, 3) => 0
  | (0, 1, 2) => 1
  | (0, 2, 1) => 2
  | (0, 3, 0) => 3
  | (1, 0, 2) => 4
  | (1, 1, 1) => 5
  | (1, 2, 0) => 6
  | (2, 0, 1) => 7
  | (2, 1, 0) => 8
  | (3, 0, 0) => 9
  | _ => 0

/-- Equivalence `Fin 10 ≃ Stage2.ReducedMon 3` matching `evalV3` and `Stage2.evalV 3`. -/
def mon3Equiv : Fin 10 ≃ Stage2.ReducedMon 3 where
  toFun := mon3ToRed
  invFun := redToMon3
  left_inv k := by fin_cases k <;> rfl
  right_inv m := by
    rcases m with ⟨⟨a, b, c⟩, hm⟩
    have hsum : a + b + c = 3 := hm.1
    have hle : a ≤ 3 ∧ b ≤ 3 ∧ c ≤ 3 := by omega
    rcases hle with ⟨ha, hb, hc⟩
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | omega | rfl

/-- Convert a cubic coefficient vector `F : Fin 10 → ℂ` to `Stage2.V 3 ℂ`. -/
def toV3 (F : Fin 10 → ℂ) : Stage2.V 3 ℂ := fun m => F (redToMon3 m)

/-- Convert `v : Stage2.V 3 ℂ` back to `Fin 10 → ℂ`. -/
def fromV3 (v : Stage2.V 3 ℂ) : Fin 10 → ℂ := fun k => v (mon3ToRed k)

@[simp]
lemma fromV3_toV3 (F : Fin 10 → ℂ) : fromV3 (toV3 F) = F := by
  ext k; exact congrArg F (mon3Equiv.left_inv k)

@[simp]
lemma toV3_fromV3 (v : Stage2.V 3 ℂ) : toV3 (fromV3 v) = v := by
  ext m; exact congrArg v (mon3Equiv.right_inv m)

lemma toV3_add (F G : Fin 10 → ℂ) : toV3 (F + G) = toV3 F + toV3 G := rfl

lemma toV3_sub (F G : Fin 10 → ℂ) : toV3 (F - G) = toV3 F - toV3 G := rfl

lemma toV3_smul (c : ℂ) (F : Fin 10 → ℂ) : toV3 (c • F) = c • toV3 F := rfl

lemma fin10_sum_expand {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ k : Fin 10, f k =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

lemma evalV_toV3 (F : Fin 10 → ℂ) (x y z : ℂ) :
    Stage2.evalV 3 (toV3 F) x y z = evalV3 F x y z := by
  unfold Stage2.evalV
  rw [← Equiv.sum_comp mon3Equiv, fin10_sum_expand]
  simp only [mon3Equiv, Equiv.coe_fn_mk, toV3, mon3ToRed, redToMon3,
    pow_zero, pow_one, mul_one]
  unfold evalV3
  ring

lemma evalV3_fromV3 (v : Stage2.V 3 ℂ) (x y z : ℂ) :
    evalV3 (fromV3 v) x y z = Stage2.evalV 3 v x y z := by
  rw [← evalV_toV3, toV3_fromV3]

lemma toV3_ne_zero_of_exactSimpleCubicZeros {F : Fin 10 → ℂ} {P : Fin 12 → (Fin 3 → ℂ)}
    (h : ExactSimpleCubicZeros F P) : toV3 F ≠ 0 := by
  intro h0
  have hF0 : F = 0 := by
    ext k
    have hk := congrArg (fun v : Stage2.V 3 ℂ => v (mon3ToRed k)) h0
    have hred : redToMon3 (mon3ToRed k) = k := mon3Equiv.left_inv k
    simpa [toV3, hred] using hk
  apply h.hD_ne
  rw [hF0]
  have hev0 : evalV3PolyY (0 : Fin 10 → ℂ) = 0 := by
    simp [evalV3PolyY]
  simp [cubicDetPoly, hev0, mulMatCubic, Matrix.det_fin_three]

/-- **Bridge Theorem**: Any cubic certified by `ExactSimpleCubicZeros F P` has divisor
`Stage2.divHom 3 (toV3 F)` equal to the exact sum of the 12 simple points `P k`. -/
theorem divHom_toV3_of_exactSimpleCubicZeros {F : Fin 10 → ℂ} {P : Fin 12 → (Fin 3 → ℂ)}
    (h : ExactSimpleCubicZeros F P) :
    Stage2.divHom 3 (toV3 F) (toV3_ne_zero_of_exactSimpleCubicZeros h) =
      ∑ k : Fin 12, Finsupp.single
        (Stage2.ptPlace (Stage2.mkPt (P k 0) (P k 1) (P k 2) (h.hP_nz k) (h.hP_Qf k))) 1 := by
  let hne := toV3_ne_zero_of_exactSimpleCubicZeros h
  let pts : Fin 12 → Stage2.QfPoint ℂ :=
    fun k => Stage2.mkPt (P k 0) (P k 1) (P k 2) (h.hP_nz k) (h.hP_Qf k)
  let pl : Fin 12 → Stage2.Place ℂ := fun k => Stage2.ptPlace (pts k)
  have hpl_inj : Function.Injective pl := by
    intro k₁ k₂ hEq
    have hpt : pts k₁ = pts k₂ := Stage2.ptPlace_injective ℂ hEq
    rw [Stage2.mkPt_eq_iff] at hpt
    rcases hpt with ⟨c, hc, hx, hy, hz⟩
    by_contra hk
    exact h.hP_distinct k₁ k₂ hk ⟨c, hc, by ext i; fin_cases i <;> assumption⟩
  let D : Stage2.Div ℂ := ∑ k : Fin 12, Finsupp.single (pl k) 1
  have hD_le : D ≤ Stage2.divHom 3 (toV3 F) hne := by
    intro v
    by_cases hv : ∃ k : Fin 12, pl k = v
    · rcases hv with ⟨k, rfl⟩
      have hDv : D (pl k) = 1 := by
        change (Finsupp.applyAddHom (pl k)) (∑ j : Fin 12, Finsupp.single (pl j) (1 : ℤ)) = 1
        rw [map_sum, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp only [Finsupp.applyAddHom_apply]
          exact Finsupp.single_eq_of_ne (fun hEq => hjk (hpl_inj hEq.symm))
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hDv]
      have hpos : 0 < Stage2.divHom 3 (toV3 F) hne (pl k) :=
        (Stage2.divHom_ptPlace_pos_iff 3 (toV3 F) hne (P k 0) (P k 1) (P k 2)
          (h.hP_nz k) (h.hP_Qf k)).mpr (by rw [evalV_toV3]; exact h.hP_F k)
      omega
    · push Not at hv
      have hDv : D v = 0 := by
        change (Finsupp.applyAddHom v) (∑ k : Fin 12, Finsupp.single (pl k) (1 : ℤ)) = 0
        rw [map_sum]
        exact Finset.sum_eq_zero fun k _ => by
          simp only [Finsupp.applyAddHom_apply]
          exact Finsupp.single_eq_of_ne (hv k).symm
      rw [hDv]
      exact Stage2.divHom_nonneg 3 (toV3 F) hne v
  have hdeg_D : Stage2.degDiv D = 12 := by
    dsimp only [D]
    rw [map_sum]
    simp [Stage2.degDiv_single, pl, Stage2.placeDeg_ptPlace]
  have hdeg_H : Stage2.degDiv (Stage2.divHom 3 (toV3 F) hne) = 12 := by
    rw [Stage2.degDiv_divHom]; norm_num
  exact (Stage2.eq_of_le_of_degDiv_eq hD_le (hdeg_D.trans hdeg_H.symm)).symm

/-! ## 2. Local and Global Abel-Jacobi Exponential `complexExp` -/

/-- The canonical rational basepoint `P₄ = (1 : 1 : 1)` on `Q_f(ℂ)`. -/
noncomputable def P4_pt_C : Stage2.QfPoint ℂ :=
  Stage2.mkPt 1 1 1 (Or.inl one_ne_zero) (by unfold qfPoly; ring)

/-- Projective point on `Q_f(ℂ)` associated to a homogeneous triple `p : Fin 3 → ℂ`. -/
noncomputable def ptOfVec (p : Fin 3 → ℂ) (hnz : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0)
    (hQ : qfPoly (p 0) (p 1) (p 2) = 0) : Stage2.QfPoint ℂ :=
  Stage2.mkPt (p 0) (p 1) (p 2) hnz hQ

lemma gamma_ne_zero (C : CanonicalCharts) (j : Fin 3) (t : ℂ) :
    C.γ j t 0 ≠ 0 ∨ C.γ j t 1 ≠ 0 ∨ C.γ j t 2 ≠ 0 := by
  fin_cases j <;> simp [CanonicalCharts.γ]

lemma gamma_on_Qf (C : CanonicalCharts) (j : Fin 3) {t : ℂ} (ht : t ∈ Metric.ball 0 C.r₀) :
    qfPoly (C.γ j t 0) (C.γ j t 1) (C.γ j t 2) = 0 := by
  fin_cases j
  · exact (C.hw0_on t ht).1
  · exact (C.hw1_on t ht).1
  · exact (C.hw2_on t ht).1

/-- Point `γ_j(t)` on `Q_f(ℂ)` along the `j`-th canonical chart around `(P₀, P₁, P₄)`. -/
noncomputable def gammaPt (C : CanonicalCharts) (j : Fin 3) (t : ℂ)
    (ht : t ∈ Metric.ball 0 C.r₀) : Stage2.QfPoint ℂ :=
  ptOfVec (C.γ j t) (gamma_ne_zero C j t) (gamma_on_Qf C j ht)

lemma gammaPt_zero_0 (C : CanonicalCharts) :
    gammaPt C 0 0 (Metric.mem_ball_self C.hr₀) = Stage2.P0_pt ℂ := by
  unfold gammaPt ptOfVec Stage2.P0_pt
  rw [Stage2.mkPt_eq_iff]
  exact ⟨1, one_ne_zero, by simp [CanonicalCharts.γ, C.hw0_0],
    by simp [CanonicalCharts.γ, C.hw0_0], by simp [CanonicalCharts.γ, C.hw0_0]⟩

lemma gammaPt_zero_1 (C : CanonicalCharts) :
    gammaPt C 1 0 (Metric.mem_ball_self C.hr₀) = Stage2.P1_pt ℂ := by
  unfold gammaPt ptOfVec Stage2.P1_pt
  rw [Stage2.mkPt_eq_iff]
  exact ⟨1, one_ne_zero, by simp [CanonicalCharts.γ, C.hw1_0],
    by simp [CanonicalCharts.γ, C.hw1_0], by simp [CanonicalCharts.γ, C.hw1_0]⟩

lemma gammaPt_zero_2 (C : CanonicalCharts) :
    gammaPt C 2 0 (Metric.mem_ball_self C.hr₀) = P4_pt_C := by
  unfold gammaPt ptOfVec P4_pt_C
  rw [Stage2.mkPt_eq_iff]
  exact ⟨1, one_ne_zero, by simp [CanonicalCharts.γ, C.hw2_0],
    by simp [CanonicalCharts.γ, C.hw2_0], by simp [CanonicalCharts.γ, C.hw2_0]⟩

/-- The `Pic0 ℂ` class `[γ₀(t₀) + γ₁(t₁) + γ₂(t₂) - (P₀ + P₁ + P₄)]` of a chart triple `t`. -/
noncomputable def divOfT (C : CanonicalCharts) (t : Fin 3 → ℂ)
    (ht : ∀ j, t j ∈ Metric.ball 0 C.r₀) : Stage2.Pic0 ℂ :=
  Stage2.jEmb (gammaPt C 0 (t 0) (ht 0)) +
  Stage2.jEmb (gammaPt C 1 (t 1) (ht 1)) +
  Stage2.jEmb (gammaPt C 2 (t 2) (ht 2)) -
  (Stage2.jEmb (Stage2.P0_pt ℂ) + Stage2.jEmb (Stage2.P1_pt ℂ) + Stage2.jEmb P4_pt_C)

lemma divOfT_congr (C : CanonicalCharts) {t₁ t₂ : Fin 3 → ℂ}
    {h₁ : ∀ j, t₁ j ∈ Metric.ball 0 C.r₀} {h₂ : ∀ j, t₂ j ∈ Metric.ball 0 C.r₀}
    (heq : t₁ = t₂) : divOfT C t₁ h₁ = divOfT C t₂ h₂ := by
  subst heq; rfl

lemma mkPic0_congr {D₁ D₂ : Stage2.Div ℂ} {h₁ : Stage2.degDiv D₁ = 0}
    {h₂ : Stage2.degDiv D₂ = 0} (heq : D₁ = D₂) :
    Stage2.mkPic0 D₁ h₁ = Stage2.mkPic0 D₂ h₂ := by
  subst heq; rfl

lemma divOfT_zero (C : CanonicalCharts) :
    divOfT C 0 (fun _ => Metric.mem_ball_self C.hr₀) = 0 := by
  unfold divOfT
  change Stage2.jEmb (gammaPt C 0 0 _) + Stage2.jEmb (gammaPt C 1 0 _) +
      Stage2.jEmb (gammaPt C 2 0 _) - _ = 0
  rw [gammaPt_zero_0, gammaPt_zero_1, gammaPt_zero_2, sub_self]

lemma divOfT_eq_mkPic0 (C : CanonicalCharts) (t : Fin 3 → ℂ)
    (ht : ∀ j, t j ∈ Metric.ball 0 C.r₀) :
    divOfT C t ht = Stage2.mkPic0
      ((Finsupp.single (Stage2.ptPlace (gammaPt C 0 (t 0) (ht 0))) 1 +
        Finsupp.single (Stage2.ptPlace (gammaPt C 1 (t 1) (ht 1))) 1 +
        Finsupp.single (Stage2.ptPlace (gammaPt C 2 (t 2) (ht 2))) 1) -
       (Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
        Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
        Finsupp.single (Stage2.ptPlace P4_pt_C) 1))
      (by simp [Stage2.degDiv_single, Stage2.placeDeg_ptPlace]) := by
  unfold divOfT Stage2.jEmb
  simp only [← Stage2.mkPic0_add, ← Stage2.mkPic0_sub]
  apply mkPic0_congr
  abel

lemma divOfT_single_0 (C : CanonicalCharts) {s : ℂ} (hs : s ∈ Metric.ball 0 C.r₀) :
    divOfT C (Pi.single (M := fun _ : Fin 3 => ℂ) 0 s)
      (fun j => by fin_cases j <;> simp [hs, Metric.mem_ball_self C.hr₀]) =
      Stage2.jEmb (gammaPt C 0 s hs) - Stage2.jEmb (Stage2.P0_pt ℂ) := by
  unfold divOfT
  have h0 : gammaPt C 0 ((Pi.single (M := fun _ : Fin 3 => ℂ) 0 s) 0)
      (by simp [hs]) = gammaPt C 0 s hs := by
    simp [gammaPt, ptOfVec]
  have h1 : gammaPt C 1 ((Pi.single (M := fun _ : Fin 3 => ℂ) 0 s) 1)
      (by simp [Metric.mem_ball_self C.hr₀]) = Stage2.P1_pt ℂ := by
    simpa [gammaPt, ptOfVec] using gammaPt_zero_1 C
  have h2 : gammaPt C 2 ((Pi.single (M := fun _ : Fin 3 => ℂ) 0 s) 2)
      (by simp [Metric.mem_ball_self C.hr₀]) = P4_pt_C := by
    simpa [gammaPt, ptOfVec] using gammaPt_zero_2 C
  rw [h0, h1, h2]
  abel

lemma divOfT_single_1 (C : CanonicalCharts) {s : ℂ} (hs : s ∈ Metric.ball 0 C.r₀) :
    divOfT C (Pi.single (M := fun _ : Fin 3 => ℂ) 1 s)
      (fun j => by fin_cases j <;> simp [hs, Metric.mem_ball_self C.hr₀]) =
      Stage2.jEmb (gammaPt C 1 s hs) - Stage2.jEmb (Stage2.P1_pt ℂ) := by
  unfold divOfT
  have h0 : gammaPt C 0 ((Pi.single (M := fun _ : Fin 3 => ℂ) 1 s) 0)
      (by simp [Metric.mem_ball_self C.hr₀]) = Stage2.P0_pt ℂ := by
    simpa [gammaPt, ptOfVec] using gammaPt_zero_0 C
  have h1 : gammaPt C 1 ((Pi.single (M := fun _ : Fin 3 => ℂ) 1 s) 1)
      (by simp [hs]) = gammaPt C 1 s hs := by
    simp [gammaPt, ptOfVec]
  have h2 : gammaPt C 2 ((Pi.single (M := fun _ : Fin 3 => ℂ) 1 s) 2)
      (by simp [Metric.mem_ball_self C.hr₀]) = P4_pt_C := by
    simpa [gammaPt, ptOfVec] using gammaPt_zero_2 C
  rw [h0, h1, h2]
  abel

lemma divOfT_single_2 (C : CanonicalCharts) {s : ℂ} (hs : s ∈ Metric.ball 0 C.r₀) :
    divOfT C (Pi.single (M := fun _ : Fin 3 => ℂ) 2 s)
      (fun j => by fin_cases j <;> simp [hs, Metric.mem_ball_self C.hr₀]) =
      Stage2.jEmb (gammaPt C 2 s hs) - Stage2.jEmb P4_pt_C := by
  unfold divOfT
  have h0 : gammaPt C 0 ((Pi.single (M := fun _ : Fin 3 => ℂ) 2 s) 0)
      (by simp [Metric.mem_ball_self C.hr₀]) = Stage2.P0_pt ℂ := by
    simpa [gammaPt, ptOfVec] using gammaPt_zero_0 C
  have h1 : gammaPt C 1 ((Pi.single (M := fun _ : Fin 3 => ℂ) 2 s) 1)
      (by simp [Metric.mem_ball_self C.hr₀]) = Stage2.P1_pt ℂ := by
    simpa [gammaPt, ptOfVec] using gammaPt_zero_1 C
  have h2 : gammaPt C 2 ((Pi.single (M := fun _ : Fin 3 => ℂ) 2 s) 2)
      (by simp [hs]) = gammaPt C 2 s hs := by
    simp [gammaPt, ptOfVec]
  rw [h0, h1, h2]
  abel

private lemma ajLoc_eq_raw' (C : CanonicalCharts) (t : Fin 3 → ℂ) :
    C.ajLoc t = fun i => ∑ j : Fin 3, holoInt (match j with
      | 0 => fun s => (![1, s, C.w₀ s] : Fin 3 → ℂ) i / qfDz 1 s (C.w₀ s)
      | 1 => fun s => (![C.w₁ s, 1, s] : Fin 3 → ℂ) i / qfDx (C.w₁ s) 1 s
      | 2 => fun s => (![1, 1 + s, C.w₂ s] : Fin 3 → ℂ) i / qfDz 1 (1 + s) (C.w₂ s)) (t j) := by
  ext i; unfold CanonicalCharts.ajLoc; refine Finset.sum_congr rfl fun j _ => ?_; fin_cases j <;> rfl

lemma ajLoc_ajInv_eq (C : CanonicalCharts) {v : Fin 3 → ℂ} (hv : v ∈ Metric.ball (0 : Fin 3 → ℂ) C.ε₀) :
    C.ajLoc (C.ajInv v) = v := by
  rw [ajLoc_eq_raw']; exact C.hajInv_right v hv

lemma ajInv_ajLoc_eq (C : CanonicalCharts) {t : Fin 3 → ℂ}
    (ht : ∀ j, t j ∈ Metric.ball 0 C.r₀)
    (hm : C.ajLoc t ∈ Metric.ball (0 : Fin 3 → ℂ) C.ε₀) :
    C.ajInv (C.ajLoc t) = t := by
  rw [ajLoc_eq_raw'] at hm ⊢; exact C.hajInv_left_open t ht hm

private lemma ball_coord_of_ball_delta {C : CanonicalCharts} {A : AbelAdditionData C}
    {t : Fin 3 → ℂ} (ht : t ∈ Metric.ball (0 : Fin 3 → ℂ) A.δ) (j : Fin 3) :
    t j ∈ Metric.ball 0 C.r₀ := by
  rw [Metric.mem_ball, dist_zero_right] at ht ⊢
  exact lt_of_le_of_lt (norm_le_pi_norm t j) (lt_of_lt_of_le ht A.hδ_le)

private lemma sum12_sub_cancel {M : Type*} [AddCommGroup M]
    (a0 a1 a2 b0 b1 b2 p0 p1 p4 q0 q1 q2 c6 c7 c8 c9 c10 c11 : M) :
    (∑ k : Fin 12, ![a0, a1, a2, b0, b1, b2, c6, c7, c8, c9, c10, c11] k) -
    (∑ k : Fin 12, ![p0, p1, p4, q0, q1, q2, c6, c7, c8, c9, c10, c11] k) =
    ((a0 + a1 + a2) - (p0 + p1 + p4)) + ((b0 + b1 + b2) - (p0 + p1 + p4)) -
    ((q0 + q1 + q2) - (p0 + p1 + p4)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  abel

private lemma mkPt_congr_coords {x₁ y₁ z₁ x₂ y₂ z₂ : ℂ} {h₁ h₁' h₂ h₂'}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) :
    Stage2.mkPt x₁ y₁ z₁ h₁ h₁' = Stage2.mkPt x₂ y₂ z₂ h₂ h₂' := by
  subst hx; subst hy; subst hz; rfl

/-- For any good pair `tA ∈ B(0, A.δ)` and `tB ∈ A.GoodB tA`, the cubic ratio `F_add / G_add`
gives the exact addition relation `divOfT (tQ tA tB) = divOfT tA + divOfT tB` in `Pic0 ℂ`. -/
lemma divOfT_tQ_of_goodB {C : CanonicalCharts} (A : AbelAdditionData C)
    {tA tB : Fin 3 → ℂ} (htA : tA ∈ Metric.ball (0 : Fin 3 → ℂ) A.δ) (htB : tB ∈ A.GoodB tA) :
    divOfT C (A.tQ tA tB) (A.htQ_ball tA htA tB (A.hGoodB_sub tA htA htB)) =
      divOfT C tA (ball_coord_of_ball_delta htA) +
      divOfT C tB (ball_coord_of_ball_delta (A.hGoodB_sub tA htA htB)) := by
  have htB_b : tB ∈ Metric.ball (0 : Fin 3 → ℂ) A.δ := A.hGoodB_sub tA htA htB
  let ptsF : Fin 12 → (Fin 3 → ℂ) :=
    ![C.γ 0 (tA 0), C.γ 1 (tA 1), C.γ 2 (tA 2), C.γ 0 (tB 0), C.γ 1 (tB 1), C.γ 2 (tB 2),
      ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
      ![(A.S_pt tA tB 0).1, (A.S_pt tA tB 0).2, 1],
      ![(A.S_pt tA tB 1).1, (A.S_pt tA tB 1).2, 1],
      ![(A.S_pt tA tB 2).1, (A.S_pt tA tB 2).2, 1] ]
  let ptsG : Fin 12 → (Fin 3 → ℂ) :=
    ![![1, 0, 0], ![0, 1, 0], ![1, 1, 1],
      C.γ 0 (A.tQ tA tB 0), C.γ 1 (A.tQ tA tB 1), C.γ 2 (A.tQ tA tB 2),
      ![1, 1, 0], ![1, 0, 1], ![5, 3, 2],
      ![(A.S_pt tA tB 0).1, (A.S_pt tA tB 0).2, 1],
      ![(A.S_pt tA tB 1).1, (A.S_pt tA tB 1).2, 1],
      ![(A.S_pt tA tB 2).1, (A.S_pt tA tB 2).2, 1] ]
  have hF : ExactSimpleCubicZeros (F_add C tA tB) ptsF := A.hGoodB_F tA htA tB htB
  have hG : ExactSimpleCubicZeros (A.G_add tA tB) ptsG := A.hGoodB_G tA htA tB htB
  have hdivF := divHom_toV3_of_exactSimpleCubicZeros hF
  have hdivG := divHom_toV3_of_exactSimpleCubicZeros hG
  have hprin := Stage2.divHom_sub_mem_Prin 3 (toV3 (F_add C tA tB)) (toV3 (A.G_add tA tB))
    (toV3_ne_zero_of_exactSimpleCubicZeros hF) (toV3_ne_zero_of_exactSimpleCubicZeros hG)
  let spt : Stage2.QfPoint ℂ → Stage2.Div ℂ := fun P => Finsupp.single (Stage2.ptPlace P) 1
  let a0 := spt (gammaPt C 0 (tA 0) (ball_coord_of_ball_delta htA 0))
  let a1 := spt (gammaPt C 1 (tA 1) (ball_coord_of_ball_delta htA 1))
  let a2 := spt (gammaPt C 2 (tA 2) (ball_coord_of_ball_delta htA 2))
  let b0 := spt (gammaPt C 0 (tB 0) (ball_coord_of_ball_delta htB_b 0))
  let b1 := spt (gammaPt C 1 (tB 1) (ball_coord_of_ball_delta htB_b 1))
  let b2 := spt (gammaPt C 2 (tB 2) (ball_coord_of_ball_delta htB_b 2))
  let p0 := spt (Stage2.P0_pt ℂ)
  let p1 := spt (Stage2.P1_pt ℂ)
  let p4 := spt P4_pt_C
  let q0 := spt (gammaPt C 0 (A.tQ tA tB 0) (A.htQ_ball tA htA tB htB_b 0))
  let q1 := spt (gammaPt C 1 (A.tQ tA tB 1) (A.htQ_ball tA htA tB htB_b 1))
  let q2 := spt (gammaPt C 2 (A.tQ tA tB 2) (A.htQ_ball tA htA tB htB_b 2))
  let c6 := spt (Stage2.mkPt (ptsG 6 0) (ptsG 6 1) (ptsG 6 2) (hG.hP_nz 6) (hG.hP_Qf 6))
  let c7 := spt (Stage2.mkPt (ptsG 7 0) (ptsG 7 1) (ptsG 7 2) (hG.hP_nz 7) (hG.hP_Qf 7))
  let c8 := spt (Stage2.mkPt (ptsG 8 0) (ptsG 8 1) (ptsG 8 2) (hG.hP_nz 8) (hG.hP_Qf 8))
  let c9 := spt (Stage2.mkPt (ptsG 9 0) (ptsG 9 1) (ptsG 9 2) (hG.hP_nz 9) (hG.hP_Qf 9))
  let c10 := spt (Stage2.mkPt (ptsG 10 0) (ptsG 10 1) (ptsG 10 2) (hG.hP_nz 10) (hG.hP_Qf 10))
  let c11 := spt (Stage2.mkPt (ptsG 11 0) (ptsG 11 1) (ptsG 11 2) (hG.hP_nz 11) (hG.hP_Qf 11))
  have hsumF : Stage2.divHom 3 (toV3 (F_add C tA tB)) (toV3_ne_zero_of_exactSimpleCubicZeros hF) =
      ∑ k : Fin 12, ![a0, a1, a2, b0, b1, b2, c6, c7, c8, c9, c10, c11] k := by
    rw [hdivF]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> exact congrArg spt (mkPt_congr_coords (by simp [ptsF, ptsG]) (by simp [ptsF, ptsG]) (by simp [ptsF, ptsG]))
  have hsumG : Stage2.divHom 3 (toV3 (A.G_add tA tB)) (toV3_ne_zero_of_exactSimpleCubicZeros hG) =
      ∑ k : Fin 12, ![p0, p1, p4, q0, q1, q2, c6, c7, c8, c9, c10, c11] k := by
    rw [hdivG]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> exact congrArg spt (mkPt_congr_coords (by simp [ptsG]) (by simp [ptsG]) (by simp [ptsG]))
  have hdiff : Stage2.divHom 3 (toV3 (F_add C tA tB)) (toV3_ne_zero_of_exactSimpleCubicZeros hF) -
      Stage2.divHom 3 (toV3 (A.G_add tA tB)) (toV3_ne_zero_of_exactSimpleCubicZeros hG) =
      ((a0 + a1 + a2) - (p0 + p1 + p4)) + ((b0 + b1 + b2) - (p0 + p1 + p4)) -
      ((q0 + q1 + q2) - (p0 + p1 + p4)) := by
    rw [hsumF, hsumG]
    exact sum12_sub_cancel a0 a1 a2 b0 b1 b2 p0 p1 p4 q0 q1 q2 c6 c7 c8 c9 c10 c11
  have hzero : divOfT C tA (ball_coord_of_ball_delta htA) +
      divOfT C tB (ball_coord_of_ball_delta htB_b) -
      divOfT C (A.tQ tA tB) (A.htQ_ball tA htA tB htB_b) = 0 := by
    rw [divOfT_eq_mkPic0, divOfT_eq_mkPic0, divOfT_eq_mkPic0, ← Stage2.mkPic0_add, ← Stage2.mkPic0_sub]
    exact (mkPic0_congr hdiff.symm).trans hprin
  exact (sub_eq_zero.mp hzero).symm

/-- Local Abel-Jacobi exponential defined on `B(0, 3 * A.ε₁)`. -/
noncomputable def expLocal (C : CanonicalCharts) (A : AbelAdditionData C) (v : Fin 3 → ℂ) :
    Stage2.Pic0 ℂ :=
  if hv : v ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) then
    divOfT C (C.ajInv v) (fun j => C.hajInv_ball v (Metric.ball_subset_ball A.hε₁_le hv) j)
  else 0

lemma expLocal_eq_divOfT (C : CanonicalCharts) (A : AbelAdditionData C) {v : Fin 3 → ℂ}
    (hv : v ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁)) :
    expLocal C A v =
      divOfT C (C.ajInv v) (fun j => C.hajInv_ball v (Metric.ball_subset_ball A.hε₁_le hv) j) := by
  simp [expLocal, hv]

lemma expLocal_zero (C : CanonicalCharts) (A : AbelAdditionData C) :
    expLocal C A 0 = 0 := by
  have h0 : (0 : Fin 3 → ℂ) ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) :=
    Metric.mem_ball_self (by linarith [A.hε₁_pos])
  rw [expLocal_eq_divOfT C A h0, divOfT_congr C C.hajInv_zero]
  exact divOfT_zero C

private lemma tQ_ajInv_of_sum_ball {C : CanonicalCharts} (A : AbelAdditionData C)
    {w₁ w₂ : Fin 3 → ℂ}
    (hw₁ : w₁ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁))
    (hw₂ : w₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁))
    (hw₁₂ : w₁ + w₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁)) :
    A.tQ (C.ajInv w₁) (C.ajInv w₂) = C.ajInv (w₁ + w₂) := by
  have hA := A.hε₁_inv_ball w₁ hw₁
  have hB := A.hε₁_inv_ball w₂ hw₂
  have hQ_r := A.htQ_ball (C.ajInv w₁) hA (C.ajInv w₂) hB
  have haj : C.ajLoc (A.tQ (C.ajInv w₁) (C.ajInv w₂)) = w₁ + w₂ := by
    rw [A.hajLoc_add _ hA _ hB,
      ajLoc_ajInv_eq C (Metric.ball_subset_ball A.hε₁_le hw₁),
      ajLoc_ajInv_eq C (Metric.ball_subset_ball A.hε₁_le hw₂)]
  have hleft := ajInv_ajLoc_eq C hQ_r (by rw [haj]; exact Metric.ball_subset_ball A.hε₁_le hw₁₂)
  rw [haj] at hleft
  exact hleft.symm

private lemma expLocal_add_of_goodB {C : CanonicalCharts} (A : AbelAdditionData C)
    {w₁ w₂ : Fin 3 → ℂ}
    (hw₁ : w₁ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁))
    (hw₂ : w₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁))
    (hw₁₂ : w₁ + w₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁))
    (hgood : C.ajInv w₂ ∈ A.GoodB (C.ajInv w₁)) :
    expLocal C A (w₁ + w₂) = expLocal C A w₁ + expLocal C A w₂ := by
  have hA := A.hε₁_inv_ball w₁ hw₁
  have hadd := divOfT_tQ_of_goodB A hA hgood
  have htQ := tQ_ajInv_of_sum_ball A hw₁ hw₂ hw₁₂
  rw [expLocal_eq_divOfT C A hw₁₂, expLocal_eq_divOfT C A hw₁, expLocal_eq_divOfT C A hw₂]
  rw [divOfT_congr C htQ.symm]
  exact hadd

/-- **Local Additivity of `expLocal`**: for all `v₁, v₂ ∈ Metric.ball 0 A.ε₁`,
`expLocal C A (v₁ + v₂) = expLocal C A v₁ + expLocal C A v₂`. -/
theorem expLocal_add (C : CanonicalCharts) (A : AbelAdditionData C)
    {v₁ v₂ : Fin 3 → ℂ}
    (hv₁ : v₁ ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁)
    (hv₂ : v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁) :
    expLocal C A (v₁ + v₂) = expLocal C A v₁ + expLocal C A v₂ := by
  obtain ⟨u, hu, hg1, hg2, hg3⟩ := A.exists_good_shift v₁ hv₁ v₂ hv₂
  have h1n : ‖v₁‖ < A.ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv₁
  have h2n : ‖v₂‖ < A.ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hv₂
  have hun : ‖u‖ < A.ε₁ := by simpa [Metric.mem_ball, dist_zero_right] using hu
  have hv1_3 : v₁ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) :=
    Metric.ball_subset_ball (by linarith [A.hε₁_pos]) hv₁
  have hv2_3 : v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) :=
    Metric.ball_subset_ball (by linarith [A.hε₁_pos]) hv₂
  have hu_3 : u ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) :=
    Metric.ball_subset_ball (by linarith [A.hε₁_pos]) hu
  have hv1u_3 : v₁ + u ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_add_le v₁ u) (by linarith [A.hε₁_pos])
  have hv12_3 : v₁ + v₂ ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_add_le v₁ v₂) (by linarith [A.hε₁_pos])
  have hv12u_3 : (v₁ + v₂) + u ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) := by
    rw [Metric.mem_ball, dist_zero_right]
    have := norm_add_le (v₁ + v₂) u
    have := norm_add_le v₁ v₂
    linarith
  have hv2_1u_eq : v₂ + (v₁ + u) = (v₁ + v₂) + u := by abel
  have heq1 := expLocal_add_of_goodB A hv1_3 hu_3 hv1u_3 hg1
  have heq2 := expLocal_add_of_goodB A hv2_3 hv1u_3 (hv2_1u_eq ▸ hv12u_3) hg2
  have heq3 := expLocal_add_of_goodB A hv12_3 hu_3 hv12u_3 hg3
  rw [hv2_1u_eq, heq3, heq1] at heq2
  have hcancel : expLocal C A (v₁ + v₂) + expLocal C A u =
      (expLocal C A v₁ + expLocal C A v₂) + expLocal C A u := by
    calc expLocal C A (v₁ + v₂) + expLocal C A u
        = expLocal C A v₂ + (expLocal C A v₁ + expLocal C A u) := heq2
      _ = (expLocal C A v₁ + expLocal C A v₂) + expLocal C A u := by abel
  exact add_right_cancel hcancel

private noncomputable def expScaled (C : CanonicalCharts) (A : AbelAdditionData C)
    (n : ℕ) (v : Fin 3 → ℂ) : Stage2.Pic0 ℂ :=
  (2 ^ n : ℕ) • expLocal C A (((2 : ℂ)⁻¹ ^ n) • v)

private lemma norm_inv_two_pow_smul (n : ℕ) (v : Fin 3 → ℂ) :
    ‖((2 : ℂ)⁻¹ ^ n) • v‖ = (2 : ℝ)⁻¹ ^ n * ‖v‖ := by
  rw [norm_smul, norm_pow, norm_inv]
  norm_num

private lemma expScaled_succ (C : CanonicalCharts) (A : AbelAdditionData C) (n : ℕ)
    (v : Fin 3 → ℂ) (hv : ‖v‖ < (2 : ℝ) ^ n * A.ε₁) :
    expScaled C A (n + 1) v = expScaled C A n v := by
  let w : Fin 3 → ℂ := ((2 : ℂ)⁻¹ ^ (n + 1)) • v
  have hw_ball : w ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [w]
    rw [norm_inv_two_pow_smul]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [inv_pow, inv_mul_lt_iff₀ hpos, pow_succ]
    nlinarith [A.hε₁_pos, pow_pos (by norm_num : (0 : ℝ) < 2) n]
  have hww : w + w = ((2 : ℂ)⁻¹ ^ n) • v := by
    dsimp only [w]
    rw [← add_smul]
    congr 1
    rw [pow_succ]
    ring
  have hadd := expLocal_add C A hw_ball hw_ball
  rw [hww] at hadd
  unfold expScaled
  rw [hadd, ← two_nsmul, ← mul_nsmul, pow_succ']

private lemma expScaled_eq_of_le (C : CanonicalCharts) (A : AbelAdditionData C) {m n : ℕ}
    (hmn : m ≤ n) (v : Fin 3 → ℂ) (hv : ‖v‖ < (2 : ℝ) ^ m * A.ε₁) :
    expScaled C A n v = expScaled C A m v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have hmk : ‖v‖ < (2 : ℝ) ^ (m + k) * A.ε₁ := by
      have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + k) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right m k)
      have hmul : (2 : ℝ) ^ m * A.ε₁ ≤ (2 : ℝ) ^ (m + k) * A.ε₁ :=
        mul_le_mul_of_nonneg_right hpow A.hε₁_pos.le
      exact lt_of_lt_of_le hv hmul
    rw [← Nat.add_assoc, expScaled_succ C A (m + k) v hmk, ih]

private lemma expScaled_eq_of_both (C : CanonicalCharts) (A : AbelAdditionData C)
    {m n : ℕ} (v : Fin 3 → ℂ)
    (hm : ‖v‖ < (2 : ℝ) ^ m * A.ε₁) (hn : ‖v‖ < (2 : ℝ) ^ n * A.ε₁) :
    expScaled C A m v = expScaled C A n v := by
  rcases le_total m n with hle | hle
  · exact (expScaled_eq_of_le C A hle v hm).symm
  · exact expScaled_eq_of_le C A hle v hn

private noncomputable def scaleIdx {C : CanonicalCharts} (A : AbelAdditionData C)
    (v : Fin 3 → ℂ) : ℕ :=
  Nat.floor (‖v‖ / A.ε₁) + 1

private lemma norm_lt_two_pow_scaleIdx {C : CanonicalCharts} (A : AbelAdditionData C)
    (v : Fin 3 → ℂ) :
    ‖v‖ < (2 : ℝ) ^ (scaleIdx A v) * A.ε₁ := by
  have h1 : ‖v‖ / A.ε₁ < (scaleIdx A v : ℝ) := by
    dsimp only [scaleIdx]
    push_cast
    exact Nat.lt_floor_add_one (‖v‖ / A.ε₁)
  have h2 : (scaleIdx A v : ℝ) < (2 : ℝ) ^ (scaleIdx A v) := by
    exact_mod_cast Nat.lt_two_pow_self (n := scaleIdx A v)
  have h3 : ‖v‖ / A.ε₁ < (2 : ℝ) ^ (scaleIdx A v) := lt_trans h1 h2
  exact (div_lt_iff₀ A.hε₁_pos).mp h3

/-- **Global Complex Abel-Jacobi Exponential Homomorphism** `complexExp : ℂ³ →+ Pic0 ℂ`. -/
noncomputable def complexExp (C : CanonicalCharts) (A : AbelAdditionData C) :
    (Fin 3 → ℂ) →+ Stage2.Pic0 ℂ where
  toFun v := expScaled C A (scaleIdx A v) v
  map_zero' := by
    have h0 : ‖(0 : Fin 3 → ℂ)‖ < (2 : ℝ) ^ (0 : ℕ) * A.ε₁ := by
      simpa using A.hε₁_pos
    rw [expScaled_eq_of_both C A 0 (norm_lt_two_pow_scaleIdx A 0) h0]
    simp [expScaled, expLocal_zero]
  map_add' v₁ v₂ := by
    let n : ℕ := max (scaleIdx A v₁) (scaleIdx A v₂) + 1
    have h1 : ‖v₁‖ < (2 : ℝ) ^ (n - 1) * A.ε₁ := by
      have hpow : (2 : ℝ) ^ (scaleIdx A v₁) ≤ (2 : ℝ) ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [n]; omega)
      exact lt_of_lt_of_le (norm_lt_two_pow_scaleIdx A v₁)
        (mul_le_mul_of_nonneg_right hpow A.hε₁_pos.le)
    have h2 : ‖v₂‖ < (2 : ℝ) ^ (n - 1) * A.ε₁ := by
      have hpow : (2 : ℝ) ^ (scaleIdx A v₂) ≤ (2 : ℝ) ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [n]; omega)
      exact lt_of_lt_of_le (norm_lt_two_pow_scaleIdx A v₂)
        (mul_le_mul_of_nonneg_right hpow A.hε₁_pos.le)
    have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      dsimp only [n]
      rw [pow_succ', Nat.add_sub_cancel]
    have h1n : ‖v₁‖ < (2 : ℝ) ^ n * A.ε₁ := by
      rw [h2n]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n - 1), A.hε₁_pos]
    have h2n' : ‖v₂‖ < (2 : ℝ) ^ n * A.ε₁ := by
      rw [h2n]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n - 1), A.hε₁_pos]
    have h12n : ‖v₁ + v₂‖ < (2 : ℝ) ^ n * A.ε₁ := by
      have htri := norm_add_le v₁ v₂
      rw [h2n]; linarith
    rw [expScaled_eq_of_both C A (v₁ + v₂) (norm_lt_two_pow_scaleIdx A (v₁ + v₂)) h12n,
      expScaled_eq_of_both C A v₁ (norm_lt_two_pow_scaleIdx A v₁) h1n,
      expScaled_eq_of_both C A v₂ (norm_lt_two_pow_scaleIdx A v₂) h2n']
    unfold expScaled
    rw [smul_add, expLocal_add C A, nsmul_add]
    · rw [Metric.mem_ball, dist_zero_right, norm_inv_two_pow_smul, inv_pow,
        inv_mul_lt_iff₀ (by positivity)]
      linarith
    · rw [Metric.mem_ball, dist_zero_right, norm_inv_two_pow_smul, inv_pow,
        inv_mul_lt_iff₀ (by positivity)]
      linarith

lemma complexExp_eq_expScaled (C : CanonicalCharts) (A : AbelAdditionData C) {n : ℕ}
    {v : Fin 3 → ℂ} (hv : ‖v‖ < (2 : ℝ) ^ n * A.ε₁) :
    complexExp C A v = expScaled C A n v :=
  expScaled_eq_of_both C A v (norm_lt_two_pow_scaleIdx A v) hv

theorem complexExp_eq_divOfT (C : CanonicalCharts) (A : AbelAdditionData C) {v : Fin 3 → ℂ}
    (hv : v ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁) :
    complexExp C A v =
      divOfT C (C.ajInv v) (fun j => C.hajInv_ball v
        (Metric.ball_subset_ball (by linarith [A.hε₁_pos, A.hε₁_le]) hv) j) := by
  have hv0 : ‖v‖ < (2 : ℝ) ^ (0 : ℕ) * A.ε₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hv
  rw [complexExp_eq_expScaled C A hv0]
  have hv3 : v ∈ Metric.ball (0 : Fin 3 → ℂ) (3 * A.ε₁) :=
    Metric.ball_subset_ball (by linarith [A.hε₁_pos]) hv
  simp [expScaled, expLocal_eq_divOfT C A hv3]

theorem complexExp_ajLoc (C : CanonicalCharts) (A : AbelAdditionData C) (t : Fin 3 → ℂ)
    (ht : ∀ j, t j ∈ Metric.ball 0 C.r₀)
    (hm : C.ajLoc t ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁) :
    complexExp C A (C.ajLoc t) = divOfT C t ht := by
  rw [complexExp_eq_divOfT C A hm]
  exact divOfT_congr C (ajInv_ajLoc_eq C ht
    (Metric.ball_subset_ball (by linarith [A.hε₁_pos, A.hε₁_le]) hm))

/-! ## 3. Discrete Kernel (`complexExp_discrete_ker`) -/

/-- The base divisor `P₀ + P₁ + P₄` is noncollinear: `homSpace 1 (P₀ + P₁ + P₄) = ⊥`. -/
theorem homSpace_one_P0P1P4_eq_bot :
    Stage2.homSpace 1
      (Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
       Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
       Finsupp.single (Stage2.ptPlace P4_pt_C) 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro L hL
  by_contra hLne
  have hle := hL hLne
  have hpos0 : 0 < Stage2.divHom 1 L hLne (Stage2.ptPlace (Stage2.P0_pt ℂ)) := by
    have h1 := hle (Stage2.ptPlace (Stage2.P0_pt ℂ))
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
    have hp1 : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1
        (Stage2.ptPlace (Stage2.P0_pt ℂ)) := by simp [Finsupp.single_apply]; split_ifs <;> omega
    have hp4 : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace P4_pt_C) 1
        (Stage2.ptPlace (Stage2.P0_pt ℂ)) := by simp [Finsupp.single_apply]; split_ifs <;> omega
    omega
  have hpos1 : 0 < Stage2.divHom 1 L hLne (Stage2.ptPlace (Stage2.P1_pt ℂ)) := by
    have h1 := hle (Stage2.ptPlace (Stage2.P1_pt ℂ))
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
    have hp0 : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1
        (Stage2.ptPlace (Stage2.P1_pt ℂ)) := by simp [Finsupp.single_apply]; split_ifs <;> omega
    have hp4 : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace P4_pt_C) 1
        (Stage2.ptPlace (Stage2.P1_pt ℂ)) := by simp [Finsupp.single_apply]; split_ifs <;> omega
    omega
  have hpos4 : 0 < Stage2.divHom 1 L hLne (Stage2.ptPlace P4_pt_C) := by
    have h1 := hle (Stage2.ptPlace P4_pt_C)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
    have hp0 : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1
        (Stage2.ptPlace P4_pt_C) := by simp [Finsupp.single_apply]; split_ifs <;> omega
    have hp1 : (0 : ℤ) ≤ Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1
        (Stage2.ptPlace P4_pt_C) := by simp [Finsupp.single_apply]; split_ifs <;> omega
    omega
  have hev0 : Stage2.evalV 1 L 1 0 0 = 0 :=
    (Stage2.divHom_ptPlace_pos_iff 1 L hLne 1 0 0 (Or.inl one_ne_zero)
      (by unfold qfPoly; ring)).mp hpos0
  have hev1 : Stage2.evalV 1 L 0 1 0 = 0 :=
    (Stage2.divHom_ptPlace_pos_iff 1 L hLne 0 1 0 (Or.inr (Or.inl one_ne_zero))
      (by unfold qfPoly; ring)).mp hpos1
  have hev4 : Stage2.evalV 1 L 1 1 1 = 0 :=
    (Stage2.divHom_ptPlace_pos_iff 1 L hLne 1 1 1 (Or.inl one_ne_zero)
      (by unfold qfPoly; ring)).mp hpos4
  let mX : Stage2.ReducedMon 1 := ⟨(1, 0, 0), ⟨rfl, by decide⟩⟩
  let mY : Stage2.ReducedMon 1 := ⟨(0, 1, 0), ⟨rfl, by decide⟩⟩
  let mZ : Stage2.ReducedMon 1 := ⟨(0, 0, 1), ⟨rfl, by decide⟩⟩
  have huniv : (Finset.univ : Finset (Stage2.ReducedMon 1)) = {mX, mY, mZ} := by
    ext ⟨⟨a, b, c⟩, hm⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum : a + b + c = 1 := hm.1
    have hle' : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 := by omega
    rcases hle' with ⟨ha, hb, hc⟩
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | omega | (left; rfl) | (right; left; rfl) | (right; right; rfl)
  have hXY : mX ≠ mY := by intro h; have := congrArg (fun t : Stage2.ReducedMon 1 => t.1.1) h; norm_num [mX, mY] at this
  have hXZ : mX ≠ mZ := by intro h; have := congrArg (fun t : Stage2.ReducedMon 1 => t.1.1) h; norm_num [mX, mZ] at this
  have hYZ : mY ≠ mZ := by intro h; have := congrArg (fun t : Stage2.ReducedMon 1 => t.1.2.1) h; norm_num [mY, mZ] at this
  have hev_lin : ∀ x y z : ℂ, Stage2.evalV 1 L x y z = L mX * x + L mY * y + L mZ * z := by
    intro x y z
    rw [Stage2.evalV, huniv, Finset.sum_insert (by simp [hXY, hXZ]),
      Finset.sum_insert (by simp [hYZ]), Finset.sum_singleton]
    simp only [mX, mY, mZ, pow_one, pow_zero, mul_one]
    ring
  rw [hev_lin] at hev0 hev1 hev4
  have hX0 : L mX = 0 := by linear_combination hev0
  have hY0 : L mY = 0 := by linear_combination hev1
  have hZ0 : L mZ = 0 := by linear_combination hev4 - hX0 - hY0
  apply hLne
  ext m
  have hm : m ∈ ({mX, mY, mZ} : Finset (Stage2.ReducedMon 1)) := by rw [← huniv]; exact Finset.mem_univ m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl <;> simp [hX0, hY0, hZ0]

private lemma gammaPt_eq_base_imp_zero (C : CanonicalCharts) (j : Fin 3) {s : ℂ}
    (hs : s ∈ Metric.ball 0 C.r₀)
    (hmem : gammaPt C j s hs = Stage2.P0_pt ℂ ∨
      gammaPt C j s hs = Stage2.P1_pt ℂ ∨ gammaPt C j s hs = P4_pt_C) :
    s = 0 := by
  have hs_lt : ‖s‖ < 1 / 200 :=
    lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hs) C.hr₀_le
  fin_cases j
  · rcases hmem with h0 | h1 | h4
    · rw [gammaPt, ptOfVec, Stage2.P0_pt, Stage2.mkPt_eq_iff] at h0
      rcases h0 with ⟨c, _, hx, hy, _⟩
      simp only [CanonicalCharts.γ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] at hx hy
      exact hy
    · rw [gammaPt, ptOfVec, Stage2.P1_pt, Stage2.mkPt_eq_iff] at h1
      rcases h1 with ⟨c, _, hx, _, _⟩
      simp [CanonicalCharts.γ] at hx
    · rw [gammaPt, ptOfVec, P4_pt_C, Stage2.mkPt_eq_iff] at h4
      rcases h4 with ⟨c, _, hx, hy, _⟩
      simp only [CanonicalCharts.γ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hx hy
      have hs1 : s = 1 := hy.trans hx.symm
      rw [hs1, norm_one] at hs_lt; linarith
  · rcases hmem with h0 | h1 | h4
    · rw [gammaPt, ptOfVec, Stage2.P0_pt, Stage2.mkPt_eq_iff] at h0
      rcases h0 with ⟨c, _, _, hy, _⟩
      simp [CanonicalCharts.γ] at hy
    · rw [gammaPt, ptOfVec, Stage2.P1_pt, Stage2.mkPt_eq_iff] at h1
      rcases h1 with ⟨c, _, _, _, hz⟩
      simp only [CanonicalCharts.γ, Matrix.cons_val, mul_zero] at hz
      exact hz
    · rw [gammaPt, ptOfVec, P4_pt_C, Stage2.mkPt_eq_iff] at h4
      rcases h4 with ⟨c, _, _, hy, hz⟩
      simp only [CanonicalCharts.γ, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hy hz
      have hs1 : s = 1 := hz.trans hy.symm
      rw [hs1, norm_one] at hs_lt; linarith
  · rcases hmem with h0 | h1 | h4
    · rw [gammaPt, ptOfVec, Stage2.P0_pt, Stage2.mkPt_eq_iff] at h0
      rcases h0 with ⟨c, _, _, hy, _⟩
      simp [CanonicalCharts.γ] at hy
      have hsm1 : s = -1 := by linear_combination hy
      rw [hsm1, norm_neg, norm_one] at hs_lt; linarith
    · rw [gammaPt, ptOfVec, Stage2.P1_pt, Stage2.mkPt_eq_iff] at h1
      rcases h1 with ⟨c, _, hx, _, _⟩
      simp [CanonicalCharts.γ] at hx
    · rw [gammaPt, ptOfVec, P4_pt_C, Stage2.mkPt_eq_iff] at h4
      rcases h4 with ⟨c, _, hx, hy, _⟩
      simp [CanonicalCharts.γ] at hx hy
      linear_combination hy - hx

/-- **Discrete Kernel of `complexExp`**: any `v ∈ ker(complexExp)` with `‖v‖ < A.ε₁` is `0`. -/
theorem complexExp_discrete_ker (C : CanonicalCharts) (A : AbelAdditionData C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin 3 → ℂ, complexExp C A v = 0 → ‖v‖ < δ → v = 0 := by
  refine ⟨A.ε₁, A.hε₁_pos, fun v hv0 hnorm => ?_⟩
  have hv_ball : v ∈ Metric.ball (0 : Fin 3 → ℂ) A.ε₁ := by
    simpa [Metric.mem_ball, dist_zero_right] using hnorm
  have hv_eps0 : v ∈ Metric.ball (0 : Fin 3 → ℂ) C.ε₀ :=
    Metric.ball_subset_ball (by linarith [A.hε₁_pos, A.hε₁_le]) hv_ball
  let t : Fin 3 → ℂ := C.ajInv v
  have ht : ∀ j, t j ∈ Metric.ball 0 C.r₀ := fun j => C.hajInv_ball v hv_eps0 j
  have hdiv0 : divOfT C t ht = 0 := by
    rw [← complexExp_eq_divOfT C A hv_ball, hv0]
  let E1 : Stage2.Div ℂ :=
    Finsupp.single (Stage2.ptPlace (Stage2.P0_pt ℂ)) 1 +
    Finsupp.single (Stage2.ptPlace (Stage2.P1_pt ℂ)) 1 +
    Finsupp.single (Stage2.ptPlace P4_pt_C) 1
  let E2 : Stage2.Div ℂ :=
    Finsupp.single (Stage2.ptPlace (gammaPt C 0 (t 0) (ht 0))) 1 +
    Finsupp.single (Stage2.ptPlace (gammaPt C 1 (t 1) (ht 1))) 1 +
    Finsupp.single (Stage2.ptPlace (gammaPt C 2 (t 2) (ht 2))) 1
  have hE1_nn : 0 ≤ E1 := fun u => by
    simp only [E1, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hE2_nn : 0 ≤ E2 := fun u => by
    simp only [E2, Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hdeg1 : Stage2.degDiv E1 = 3 := by
    simp [E1, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have hdeg2 : Stage2.degDiv E2 = 3 := by
    simp [E2, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have hE12 : E1 = E2 := by
    by_contra hne
    have hnz := Stage2.noncollinear_deg3_ne_zero hE1_nn hE2_nn hdeg1 hdeg2
      homSpace_one_P0P1P4_eq_bot hne
    apply hnz
    have hneg : Stage2.mkPic0 (E1 - E2) (by rw [map_sub, hdeg1, hdeg2, sub_self]) =
        -divOfT C t ht := by
      rw [divOfT_eq_mkPic0, ← Stage2.mkPic0_neg]
      apply mkPic0_congr; simp only [E1, E2]; abel
    rw [hneg, hdiv0, neg_zero]
  have ht0 : t = 0 := by
    ext j
    have hpos : 0 < E2 (Stage2.ptPlace (gammaPt C j (t j) (ht j))) := by
      have hsingle_nn : ∀ (p q : Stage2.Place ℂ), (0 : ℤ) ≤ Finsupp.single p 1 q := fun p q => by
        simp only [Finsupp.single_apply]; split_ifs <;> omega
      let q0 := Stage2.ptPlace (gammaPt C 0 (t 0) (ht 0))
      let q1 := Stage2.ptPlace (gammaPt C 1 (t 1) (ht 1))
      let q2 := Stage2.ptPlace (gammaPt C 2 (t 2) (ht 2))
      fin_cases j
      · change 0 < ((Finsupp.single q0 (1 : ℤ) + Finsupp.single q1 1 + Finsupp.single q2 1 :
            Stage2.Div ℂ) q0)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        linarith [hsingle_nn q1 q0, hsingle_nn q2 q0]
      · change 0 < ((Finsupp.single q0 (1 : ℤ) + Finsupp.single q1 1 + Finsupp.single q2 1 :
            Stage2.Div ℂ) q1)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        linarith [hsingle_nn q0 q1, hsingle_nn q2 q1]
      · change 0 < ((Finsupp.single q0 (1 : ℤ) + Finsupp.single q1 1 + Finsupp.single q2 1 :
            Stage2.Div ℂ) q2)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        linarith [hsingle_nn q0 q2, hsingle_nn q1 q2]
    rw [← hE12] at hpos
    have hmem : Stage2.ptPlace (gammaPt C j (t j) (ht j)) = Stage2.ptPlace (Stage2.P0_pt ℂ) ∨
        Stage2.ptPlace (gammaPt C j (t j) (ht j)) = Stage2.ptPlace (Stage2.P1_pt ℂ) ∨
        Stage2.ptPlace (gammaPt C j (t j) (ht j)) = Stage2.ptPlace P4_pt_C := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨h0, h1, h4⟩
      simp only [E1, Finsupp.add_apply, Finsupp.single_apply,
        Ne.symm h0, Ne.symm h1, Ne.symm h4, ↓reduceIte, add_zero] at hpos
      omega
    have hmem_pt : gammaPt C j (t j) (ht j) = Stage2.P0_pt ℂ ∨
        gammaPt C j (t j) (ht j) = Stage2.P1_pt ℂ ∨
        gammaPt C j (t j) (ht j) = P4_pt_C := by
      rcases hmem with h0 | h1 | h4
      · exact Or.inl (Stage2.ptPlace_injective ℂ h0)
      · exact Or.inr (Or.inl (Stage2.ptPlace_injective ℂ h1))
      · exact Or.inr (Or.inr (Stage2.ptPlace_injective ℂ h4))
    exact gammaPt_eq_base_imp_zero C j (ht j) hmem_pt
  have hv_eq : v = C.ajLoc t := (ajLoc_ajInv_eq C hv_eps0).symm
  rw [hv_eq, ht0]
  ext i; simp [CanonicalCharts.ajLoc, holoInt_zero]

end BdmtvSplitCartan13.Stage3

end MergedPart1

import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula

noncomputable section

namespace ParityWeilDiag

open Complex Real Filter Set MeasureTheory DirichletCharacter GoldbachR581
open scoped Topology BigOperators ContDiff

/-! ### Section 1: Autocorrelation weight `h_phi` and Mellin-Laplace identity -/

private def M_tilde (φ : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), (φ u : ℂ) * (u : ℂ) ^ (s - 1)

private def c_phi (φ : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, (φ u) ^ 2

private def h_phi (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), φ (v * Real.exp y) * φ v

private lemma phi_eq_zero_of_not_mem_Ioo {φ : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0)
    {u : ℝ} (hu : u ∉ Set.Ioo ((1 : ℝ) / 3) ((2 : ℝ) / 3)) : φ u = 0 := by
  apply hsupp
  by_contra h
  push Not at h
  exact hu ⟨h.1, h.2⟩

private lemma h_phi_eq_zero_of_abs_ge_log_two {φ : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0)
    {y : ℝ} (hy : Real.log 2 ≤ |y|) : h_phi φ y = 0 := by
  unfold h_phi
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have h0 : φ (v * Real.exp y) = 0 := by
    apply hsupp
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy
      right
      have hexp : (2 : ℝ) ≤ Real.exp y := by
        simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hy
      nlinarith [hv.1]
    · rw [abs_of_neg hy0] at hy
      left
      have hexp : Real.exp y ≤ (1 : ℝ) / 2 := by
        have h1 : Real.exp y ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at h1
      nlinarith [hv.2, Real.exp_pos y]
  rw [h0, zero_mul]

private lemma tsupport_h_phi_subset {φ : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    tsupport (h_phi φ) ⊆ Set.Icc (-Real.log 2) (Real.log 2) := by
  refine closure_minimal (fun y hy => ?_) isClosed_Icc
  by_contra hnot
  apply hy
  apply h_phi_eq_zero_of_abs_ge_log_two hsupp
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]
    linarith
  · rw [abs_of_pos (lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 2)) h2)]
    exact h2.le

private lemma hasCompactSupport_h_phi {φ : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    HasCompactSupport (h_phi φ) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (tsupport_h_phi_subset hsupp)

private lemma h_phi_zero {φ : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    h_phi φ 0 = c_phi φ := by
  unfold h_phi c_phi
  have h1 : (∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), φ (v * Real.exp 0) * φ v) =
      ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), (φ v) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    rw [Real.exp_zero, mul_one, sq]
  rw [h1]
  have hsub : Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro v hv; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  symm
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet hsub ?_
  filter_upwards with v hv
  have h0 : φ v = 0 := by
    apply hsupp
    have hv2 := hv.2
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hv2
    rcases hv2 with hlt | hgt
    · exact Or.inl hlt.le
    · exact Or.inr hgt.le
  simp [h0]

private lemma mangoldtSum_h_phi_eq_zero {q : ℕ} (ψ : DirichletCharacter ℂ q) {φ : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    GoldbachR581.mangoldtSum ψ (h_phi φ) = 0 := by
  unfold GoldbachR581.mangoldtSum
  have hzero : (fun n : ℕ =>
      (ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) *
        (h_phi φ (Real.log (n : ℝ)) : ℂ)) = fun _ => 0 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [ArithmeticFunction.vonMangoldt_apply_one]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hlog : Real.log 2 ≤ |Real.log (n : ℝ)| := by
      have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      rw [abs_of_nonneg hnn]
      exact Real.log_le_log (by norm_num) hn2
    simp [h_phi_eq_zero_of_abs_ge_log_two hsupp hlog]
  rw [hzero, tsum_zero]

private lemma contDiff_param_setIntegral_Icc (n : ℕ) :
    ∀ g : ℝ → ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) →
      ContDiff ℝ n (fun y : ℝ => ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), g y v) := by
  induction n with
  | zero =>
    intro g hg
    change ContDiff ℝ 0 (fun y : ℝ => ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), g y v)
    rw [contDiff_zero]
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hcont : Continuous (Function.uncurry g) := hg.continuous
    have hcomp : IsCompact (Metric.closedBall y 1 ×ˢ Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3)) :=
      (isCompact_closedBall y 1).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine continuousAt_of_dominated
      (F := fun x v => g x v) (bound := fun _ => B)
      (Eventually.of_forall fun x =>
        (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrableOn_const isCompact_Icc.measure_ne_top)
      (Eventually.of_forall fun v =>
        (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds y zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact hB (x, v) ⟨hx, hv⟩
  | succ n ih =>
    intro g hg
    let g' : ℝ → ℝ → ℝ := fun y v => fderiv ℝ (Function.uncurry g) (y, v) (1, 0)
    have hg'_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g') := by
      have hfderiv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Function.uncurry g)) :=
        hg.fderiv_right (by simp)
      have heval : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ => (fderiv ℝ (Function.uncurry g) p) ((1 : ℝ), (0 : ℝ))) :=
        hfderiv.clm_apply contDiff_const
      convert heval using 1
      ext ⟨y, v⟩
      rfl
    have hderiv_pt : ∀ y v, HasDerivAt (fun x => g x v) (g' y v) y := by
      intro y v
      have h1 : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (y, v)) (y, v) :=
        (hg.differentiable (by simp) (y, v)).hasFDerivAt
      have h2 : HasDerivAt (fun x : ℝ => (x, v)) ((1 : ℝ), (0 : ℝ)) y :=
        (hasDerivAt_id y).prodMk (hasDerivAt_const y v)
      simpa [Function.comp_def, Function.uncurry, g'] using h1.comp_hasDerivAt y h2
    have hderiv_int : ∀ y : ℝ,
        HasDerivAt (fun x : ℝ => ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), g x v)
          (∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), g' y v) y := by
      intro y
      have hcont : Continuous (Function.uncurry g) := hg.continuous
      have hcont' : Continuous (Function.uncurry g') := hg'_smooth.continuous
      have hcomp : IsCompact (Metric.closedBall y 1 ×ˢ Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3)) :=
        (isCompact_closedBall y 1).prod isCompact_Icc
      obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont'.continuousOn
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x v => g x v) (F' := fun x v => g' x v) (bound := fun _ => B)
        (Metric.closedBall_mem_nhds y zero_lt_one)
        (Eventually.of_forall fun x =>
          (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hcont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_Icc)
        ((hcont'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ?_ (integrableOn_const isCompact_Icc.measure_ne_top) ?_).2
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv x hx
        exact hB (x, v) ⟨hx, hv⟩
      · exact Eventually.of_forall fun v x _ => hderiv_pt x v
    change ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun y : ℝ => ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), g y v)
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun y => (hderiv_int y).differentiableAt, ?_, ?_⟩
    · simp
    · have heq : deriv (fun x : ℝ => ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), g x v) =
          fun y => ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), g' y v := by
        ext y; exact (hderiv_int y).deriv
      rw [heq]
      exact ih g' hg'_smooth

private lemma contDiff_h_phi {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (h_phi φ) := by
  rw [contDiff_infty]
  intro n
  let g : ℝ → ℝ → ℝ := fun y v => φ (v * Real.exp y) * φ v
  have hg : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 * Real.exp p.1) :=
      contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst)
    exact (hφ.comp h1).mul (hφ.comp contDiff_snd)
  exact contDiff_param_setIntegral_Icc n g hg

private lemma cpow_mul_exp_simplify {v : ℝ} (hv : 0 < v) (y : ℝ) (s : ℂ) :
    ((v * Real.exp y : ℝ) : ℂ) * ((v * Real.exp y : ℝ) : ℂ) ^ (s - 1) * (v : ℂ) ^ (-s) =
      Complex.exp (s * (y : ℂ)) := by
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hve_pos : 0 < v * Real.exp y := mul_pos hv hexp_pos
  have hveC : ((v * Real.exp y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hve_pos.ne'
  have h1 : ((v * Real.exp y : ℝ) : ℂ) * ((v * Real.exp y : ℝ) : ℂ) ^ (s - 1) =
      ((v * Real.exp y : ℝ) : ℂ) ^ s := by
    conv_lhs => arg 1; rw [← Complex.cpow_one ((v * Real.exp y : ℝ) : ℂ)]
    rw [← Complex.cpow_add _ _ hveC]
    ring_nf
  rw [h1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hv.le hexp_pos.le]
  rw [mul_assoc, mul_comm ((Real.exp y : ℂ) ^ s), ← mul_assoc]
  rw [← Complex.cpow_add _ _ hvC, add_neg_cancel, Complex.cpow_zero, one_mul]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
    ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]

private lemma M_tilde_eq_integral_exp_subst {φ : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0)
    {v : ℝ} (hv : 0 < v) (s : ℂ) :
    M_tilde φ s = ∫ y : ℝ,
      ((v * Real.exp y : ℝ) : ℂ) * (φ (v * Real.exp y) : ℂ) *
        ((v * Real.exp y : ℝ) : ℂ) ^ (s - 1) := by
  let F : ℝ → ℂ := fun u => (φ u : ℂ) * (u : ℂ) ^ (s - 1)
  have hIoi : M_tilde φ s = ∫ u in Set.Ioi (0 : ℝ), F u := by
    unfold M_tilde
    have hsub : Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3) ⊆ Set.Ioi (0 : ℝ) :=
      fun u hu => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hu.1
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet hsub ?_
    filter_upwards with u hu
    have h0 : φ u = 0 := by
      apply hsupp
      have hu2 := hu.2
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu2
      rcases hu2 with hlt | hgt
      · exact Or.inl hlt.le
      · exact Or.inr hgt.le
    simp [F, h0]
  rw [hIoi]
  let g : ℝ → ℝ := fun y => v * Real.exp y
  have hg_img : g '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, g]
    constructor
    · rintro ⟨y, rfl⟩; exact mul_pos hv (Real.exp_pos y)
    · intro hu
      refine ⟨Real.log (u / v), ?_⟩
      rw [Real.exp_log (div_pos hu hv)]
      field_simp [hv.ne']
  have hg_inj : Set.InjOn g Set.univ := by
    intro y₁ _ y₂ _ h
    dsimp [g] at h
    exact Real.exp_injective (mul_left_cancel₀ hv.ne' h)
  have hg_deriv : ∀ y ∈ (Set.univ : Set ℝ), HasDerivWithinAt g (v * Real.exp y) Set.univ y := by
    intro y _
    exact ((Real.hasDerivAt_exp y).const_mul v).hasDerivWithinAt
  rw [← hg_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hg_deriv hg_inj F,
    MeasureTheory.setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [F, g]
  rw [abs_of_pos (mul_pos hv (Real.exp_pos y)), Complex.real_smul]
  ring

private lemma laplaceTransform_h_phi_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) (s : ℂ) :
    GoldbachR581.laplaceTransform (h_phi φ) s = M_tilde φ s * M_tilde φ (1 - s) := by
  have hprod : M_tilde φ s * M_tilde φ (1 - s) =
      ∫ v in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3),
        ∫ y : ℝ, ((φ (v * Real.exp y) * φ v : ℝ) : ℂ) * Complex.exp (s * (y : ℂ)) := by
    rw [mul_comm (M_tilde φ s), M_tilde, ← MeasureTheory.integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
    have hsub1 : (1 - s) - 1 = -s := by ring
    rw [hsub1, M_tilde_eq_integral_exp_subst hsupp hv_pos s, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hsimp := cpow_mul_exp_simplify hv_pos y s
    calc
      (φ v : ℂ) * (v : ℂ) ^ (-s) *
          (((v * Real.exp y : ℝ) : ℂ) * (φ (v * Real.exp y) : ℂ) *
            ((v * Real.exp y : ℝ) : ℂ) ^ (s - 1))
          = ((φ (v * Real.exp y) * φ v : ℝ) : ℂ) *
              (((v * Real.exp y : ℝ) : ℂ) * ((v * Real.exp y : ℝ) : ℂ) ^ (s - 1) * (v : ℂ) ^ (-s)) := by
            rw [Complex.ofReal_mul (φ (v * Real.exp y)) (φ v)]
            ring
      _ = ((φ (v * Real.exp y) * φ v : ℝ) : ℂ) * Complex.exp (s * (y : ℂ)) := by rw [hsimp]
  rw [hprod]
  let K : ℝ × ℝ → ℂ := fun p =>
    ((φ (p.1 * Real.exp p.2) * φ p.1 : ℝ) : ℂ) * Complex.exp (s * (p.2 : ℂ))
  have hK_cont : Continuous K := by
    unfold K
    have h1 : Continuous (fun p : ℝ × ℝ => φ (p.1 * Real.exp p.2) * φ p.1) :=
      (hφ.continuous.comp (continuous_fst.mul (Real.continuous_exp.comp continuous_snd))).mul
        (hφ.continuous.comp continuous_fst)
    exact (Complex.continuous_ofReal.comp h1).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hK_int : Integrable K ((volume.restrict (Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3))).prod volume) := by
    let S : Set (ℝ × ℝ) := Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3) ×ˢ Set.Icc (-Real.log 2) (Real.log 2)
    have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hS_comp.exists_bound_of_continuousOn hK_cont.continuousOn
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hS_fin : ((volume.restrict (Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3))).prod volume) S < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp [Measure.restrict_apply])
        isCompact_Icc.measure_lt_top
    refine Integrable.mono' (integrable_indicator_iff hS_meas |>.mpr
      (integrableOn_const hS_fin.ne)) hK_cont.aestronglyMeasurable ?_
    filter_upwards with p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      exact hB p hp
    · rw [Set.indicator_of_notMem hp]
      have h0 : K p = 0 := by
        unfold K
        by_cases hp1 : p.1 ∈ Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3)
        · have hp2 : p.2 ∉ Set.Icc (-Real.log 2) (Real.log 2) := fun h => hp ⟨hp1, h⟩
          have hge : Real.log 2 ≤ |p.2| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp2
            rcases hp2 with h1 | h2
            · rw [abs_of_neg (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]; linarith
            · rw [abs_of_pos (lt_trans (Real.log_pos (by norm_num : (1 : ℝ) < 2)) h2)]; exact h2.le
          have hφ0 : φ (p.1 * Real.exp p.2) = 0 := by
            apply hsupp
            rcases le_or_gt 0 p.2 with hpos | hneg
            · rw [abs_of_nonneg hpos] at hge
              right
              have hexp : (2 : ℝ) ≤ Real.exp p.2 := by
                simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hge
              nlinarith [hp1.1]
            · rw [abs_of_neg hneg] at hge
              left
              have hexp : Real.exp p.2 ≤ (1 : ℝ) / 2 := by
                have h1 := Real.exp_le_exp.mpr (show p.2 ≤ -Real.log 2 by linarith)
                rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at h1
              nlinarith [hp1.2, Real.exp_pos p.2]
          simp [hφ0]
        · have hφ0 : φ p.1 = 0 := by
            apply hsupp
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp1
            rcases hp1 with h1 | h2
            · exact Or.inl h1.le
            · exact Or.inr h2.le
          simp [hφ0]
      rw [h0, norm_zero]
  rw [MeasureTheory.integral_integral_swap hK_int]
  unfold GoldbachR581.laplaceTransform h_phi
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [K]
  rw [MeasureTheory.integral_mul_const, ← integral_complex_ofReal]

private lemma laplaceTransform_h_phi_one_sub {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) (s : ℂ) :
    GoldbachR581.laplaceTransform (h_phi φ) (1 - s) =
      GoldbachR581.laplaceTransform (h_phi φ) s := by
  rw [laplaceTransform_h_phi_eq hφ hsupp, laplaceTransform_h_phi_eq hφ hsupp,
    sub_sub_cancel, mul_comm]

private lemma M_tilde_conj (φ : ℝ → ℝ) (s : ℂ) :
    M_tilde φ (starRingEnd ℂ s) = starRingEnd ℂ (M_tilde φ s) := by
  unfold M_tilde
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero huC,
    Complex.cpow_def_of_ne_zero huC, ← Complex.ofReal_log hu_pos.le, ← Complex.exp_conj]
  simp

private lemma laplaceTransform_h_phi_half {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) (t : ℝ) :
    GoldbachR581.laplaceTransform (h_phi φ) (GoldbachR581.verticalPoint (1 / 2) t) =
      ((Complex.normSq (M_tilde φ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))) : ℝ) : ℂ) := by
  have hpt : GoldbachR581.verticalPoint (1 / 2) t = (1 : ℂ) / 2 + Complex.I * (t : ℂ) := by
    simp [GoldbachR581.verticalPoint, mul_comm]
  rw [hpt, laplaceTransform_h_phi_eq hφ hsupp]
  have hconj : (1 : ℂ) - ((1 : ℂ) / 2 + Complex.I * (t : ℂ)) =
      starRingEnd ℂ ((1 : ℂ) / 2 + Complex.I * (t : ℂ)) := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [hconj, M_tilde_conj, Complex.mul_conj]

/-! ### Section 2: Contour shift from `Re(s) = 2` to `Re(s) = -1/2` -/

private lemma dirichletTrivialIndices_neg_half_eq_empty {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 3 ≤ q) (hodd : χ (-1) = -1) :
    GoldbachR581.dirichletTrivialIndices χ (-(1 / 2 : ℝ)) = ∅ := by
  ext n
  simp only [Finset.notMem_empty, iff_false]
  intro hn
  have hre := (GoldbachR581.mem_dirichletTrivialIndices hχ).1 hn
  have hq1 : q ≠ 1 := by omega
  have hneven : ¬ χ.Even := by
    intro he
    have h1 : χ (-1) = 1 := he
    rw [hodd] at h1
    norm_num at h1
  unfold GoldbachR581.dirichletTrivialZero at hre
  simp only [hq1, hneven, ↓reduceIte] at hre
  have hval : (-(2 * (n : ℂ) + 1)).re = -(2 * (n : ℝ) + 1) := by simp
  rw [hval] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma integrable_right_edge_smooth {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    Integrable (fun t : ℝ =>
      (-logDeriv χ.LFunction (GoldbachR581.verticalPoint 2 t)) *
        GoldbachR581.laplaceTransform h (GoldbachR581.verticalPoint 2 t)) := by
  obtain ⟨C, hC, hb⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_of_re_ge χ (σ := 2) (by norm_num)
  refine ((GoldbachR581.integrable_laplace_vertical hs hc 2).norm.const_mul C).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro t
    let z := GoldbachR581.verticalPoint 2 t
    have ho : GoldbachR581.dirichletOrder χ z = 0 := by
      apply GoldbachR581.dirichletOrder_eq_zero_of_one_le_re χ
        (by rw [GoldbachR581.verticalPoint_re]; norm_num)
      exact Or.inl fun he => by
        have := congrArg Complex.re he
        rw [GoldbachR581.verticalPoint_re] at this
        norm_num at this
    have ho' : meromorphicOrderAt χ.LFunction z = 0 := by
      simpa only [ho, WithTop.coe_zero] using (GoldbachR581.dirichletOrder_spec χ z).symm
    obtain ⟨hA, hn⟩ := GoldbachR581.analytic_ne_zero_of_dirichlet_order_zero ho'
    have hA' : AnalyticAt ℂ (logDeriv χ.LFunction) z := hA.deriv.div hA hn
    have hcont := hA'.continuousAt.neg.mul
      (GoldbachR581.analyticAt_laplaceTransform hs.continuous hc z).continuousAt
    have hv : Continuous (GoldbachR581.verticalPoint 2) := by
      unfold GoldbachR581.verticalPoint; fun_prop
    exact hcont.comp' (f := GoldbachR581.verticalPoint 2) hv.continuousAt
  · filter_upwards with t
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_right (hb _ (GoldbachR581.verticalPoint_re 2 t).ge) (norm_nonneg _)

private lemma critical_zero_sum_eq_left_integral {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 3 ≤ q) (hodd : χ (-1) = -1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    (∑' z, GoldbachR581.dirichletCriticalZeroTerm χ
        (GoldbachR581.laplaceTransform (h_phi φ)) z) =
      (↑(2 * Real.pi) : ℂ)⁻¹ *
        ∫ t : ℝ, GoldbachR581.leftContourIntegrand χ (h_phi φ) 0 t := by
  let h := h_phi φ
  have hs : ContDiff ℝ ∞ h := contDiff_h_phi hφ
  have hab : tsupport h ⊆ Set.Icc (-Real.log 2) (Real.log 2) := tsupport_h_phi_subset hsupp
  have hcs : HasCompactSupport h := hasCompactSupport_h_phi hsupp
  let x₀ : ℝ := -((0 : ℕ) + 1 / 2 : ℝ)
  have hx₀_eq : x₀ = -(1 / 2 : ℝ) := by dsimp [x₀]; norm_num
  have hx : x₀ ≤ 0 := by rw [hx₀_eq]; norm_num
  have hx₂ : x₀ < 2 := by rw [hx₀_eq]; norm_num
  obtain ⟨c, d, hc, hd, hsign, hregular, hvan⟩ :=
    GoldbachR581.exists_horizontalContour_vanishing hχ hx₂.le
  obtain ⟨_, _, hleft⟩ := GoldbachR581.leftContourIntegral_exponential_bound hχ hs hab
  let W := GoldbachR581.laplaceTransform h
  let F := fun z => (-logDeriv χ.LFunction z) * W z
  let U := ∫ t : ℝ, F (GoldbachR581.verticalPoint 2 t)
  let V := ∫ t : ℝ, GoldbachR581.leftContourIntegrand χ h 0 t
  let P := (↑(2 * Real.pi) : ℂ)
  let Z := ∑' z, GoldbachR581.dirichletCriticalZeroTerm χ W z
  have hbd (n : ℕ) (z : ℂ) (hz : z ∈ Set.Icc x₀ 2 ×ℂ Set.Icc (c n) (d n))
      (ho : GoldbachR581.dirichletOrder χ z ≠ 0) :
      z ∈ Set.Ioo x₀ 2 ×ℂ Set.Ioo (c n) (d n) := by
    obtain ⟨hre, him⟩ := Complex.mem_reProdIm.mp hz
    have e₀ : GoldbachR581.verticalPoint z.re z.im = z :=
      Complex.ext (GoldbachR581.verticalPoint_re _ _) (GoldbachR581.verticalPoint_im _ _)
    have hzl : z.re ≠ x₀ := fun e => ho (GoldbachR581.dirichletOrder_eq_zero_on_left_halfInteger hχ 0 e)
    have hzr : z.re ≠ 2 := fun e => ho (by
      apply GoldbachR581.dirichletOrder_eq_zero_of_one_le_re χ (by rw [e]; norm_num)
      exact Or.inl fun he => by simp [he] at e)
    have hzb : z.im ≠ c n := by
      intro e
      have h' := (hregular n z.re hre).1
      rw [← e, e₀] at h'
      exact ho h'
    have hzt : z.im ≠ d n := by
      intro e
      have h' := (hregular n z.re hre).2
      rw [← e, e₀] at h'
      exact ho h'
    exact Complex.mem_reProdIm.mpr
      ⟨⟨lt_of_le_of_ne hre.1 hzl.symm, lt_of_le_of_ne hre.2 hzr⟩,
        ⟨lt_of_le_of_ne him.1 hzb.symm, lt_of_le_of_ne him.2 hzt⟩⟩
  have hq1 : q ≠ 1 := by omega
  have htriv : GoldbachR581.dirichletTrivialIndices χ x₀ = ∅ := by
    rw [hx₀_eq]; exact dirichletTrivialIndices_neg_half_eq_empty hχ hq hodd
  have hRect (n : ℕ) : GoldbachR581.rectangleIntegral F x₀ 2 (c n) (d n) =
      P * I * (-∑ z ∈ GoldbachR581.dirichletRectangleSingularities χ x₀ 2 (c n) (d n),
        GoldbachR581.dirichletCriticalZeroTerm χ W z) := by
    have h1 := GoldbachR581.rectangleIntegral_dirichletL_laplace χ hs.continuous hcs hx₂
      ((hsign n).1.trans (hsign n).2) (hbd n)
    have h2 := GoldbachR581.dirichletRectangle_residueSum_eq hχ W hx (hsign n).1.le (hsign n).2.le
    rw [ite_eq_right hq1, htriv, Finset.sum_empty, sub_zero, zero_sub] at h2
    exact h1.trans (congrArg (fun r => P * I * r) h2)
  have hCrit := GoldbachR581.tendsto_dirichletCriticalZero_sum_rectangles χ
    (GoldbachR581.summable_norm_laplace_dirichletCriticalZero χ hs hab).of_norm
    hx (by norm_num : (1 : ℝ) ≤ 2) hc hd
  have hres : Tendsto (fun n => GoldbachR581.rectangleIntegral F x₀ 2 (c n) (d n)) atTop
      (𝓝 (P * I * (-Z))) :=
    (hCrit.neg.const_mul (P * I)).congr fun n => (hRect n).symm
  have hR := intervalIntegral_tendsto_integral (integrable_right_edge_smooth χ hs hcs) hc hd
  have hL := intervalIntegral_tendsto_integral (hleft 0).1 hc hd
  have hhor := hvan hs hab
  have hcont : Tendsto (fun n => GoldbachR581.rectangleIntegral F x₀ 2 (c n) (d n)) atTop
      (𝓝 (I * U - I * V)) := by
    dsimp only [U, V]
    simpa only [GoldbachR581.rectangleIntegral, GoldbachR581.horizontalContourIntegral,
      F, W, x₀, GoldbachR581.leftContourIntegrand, zero_sub, sub_zero, zero_add] using
      (((hhor.1.sub hhor.2).add (hR.const_mul I)).sub (hL.const_mul I))
  have hUV : U - V = P * (-Z) := by
    apply mul_left_cancel₀ I_ne_zero
    calc
      I * (U - V) = I * U - I * V := mul_sub _ _ _
      _ = P * I * (-Z) := tendsto_nhds_unique hcont hres
      _ = I * (P * (-Z)) := by ring
  have hP : P ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hU_zero : U = 0 := by
    have hm := GoldbachR581.mangoldtSum_eq_rightLine χ hs hcs (σ := 2) (by norm_num)
    rw [mangoldtSum_h_phi_eq_zero χ hsupp] at hm
    have hcomm : (∫ t : ℝ, W (GoldbachR581.verticalPoint 2 t) *
        (-logDeriv χ.LFunction (GoldbachR581.verticalPoint 2 t))) = U := by
      refine integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
    rw [hcomm] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (inv_ne_zero hP)
  rw [hU_zero, zero_sub] at hUV
  have hZ : Z = P⁻¹ * V := by
    have h1 : P * Z = V := by linear_combination hUV
    rw [← h1, ← mul_assoc, inv_mul_cancel₀ hP, one_mul]
  exact hZ

/-! ### Section 3: Archimedean digamma contour shift and left-line evaluation -/

private lemma digamma_conj {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma (starRingEnd ℂ w) = starRingEnd ℂ (Complex.digamma w) := by
  have hnot : ∀ n : ℕ, w ≠ -(n : ℂ) := by
    intro n he
    have := congrArg Complex.re he
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnot' : ∀ n : ℕ, starRingEnd ℂ w ≠ -(n : ℂ) := by
    intro n he
    have := congrArg Complex.re he
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma w) w :=
    (Complex.differentiableAt_Gamma w hnot).hasDerivAt
  have hd_conj : HasDerivAt (starRingEnd ℂ ∘ Complex.Gamma ∘ starRingEnd ℂ)
      (starRingEnd ℂ (deriv Complex.Gamma w)) (starRingEnd ℂ w) :=
    hd.conj_conj
  have hfun : (starRingEnd ℂ ∘ Complex.Gamma ∘ starRingEnd ℂ) = Complex.Gamma := by
    ext z
    simp [Complex.Gamma_conj]
  rw [hfun] at hd_conj
  unfold Complex.digamma
  rw [logDeriv_apply, logDeriv_apply, hd_conj.deriv, Complex.Gamma_conj, map_div₀]

private lemma differentiableAt_digamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Complex.digamma w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hnot : ∀ z : ℂ, 0 < z.re → ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro z hz n he
    have := congrArg Complex.re he
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG_an : AnalyticAt ℂ Complex.Gamma w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hopen.mem_nhds hw] with z hz
    exact Complex.differentiableAt_Gamma z (hnot z hz)
  have hG_nz : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero (hnot w hw)
  exact hG_an.deriv.differentiableAt.div hG_an.differentiableAt hG_nz

private lemma norm_digamma_le_linear_of_quarter_le_re :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, (1 : ℝ) / 4 ≤ w.re → ‖Complex.digamma w‖ ≤ C * (1 + ‖w‖) := by
  obtain ⟨B, hB, hb⟩ := GoldbachR581.norm_digamma_le_linear_of_half_le_re
  refine ⟨2 * B + 4, by positivity, fun w hw => ?_⟩
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hw; norm_num at hw
  have hnot : ∀ n : ℕ, w ≠ -(n : ℂ) := by
    intro n he
    have := congrArg Complex.re he
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : Complex.digamma (w + 1) = Complex.digamma w + w⁻¹ := by
    have hG1 : Complex.Gamma (w + 1) = w * Complex.Gamma w := Complex.Gamma_add_one w hw_ne
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : (fun z => Complex.Gamma (z + 1)) =ᶠ[nhds w] (fun z => z * Complex.Gamma z) := by
      filter_upwards [hopen.mem_nhds (by linarith : 0 < w.re)] with z hz
      exact Complex.Gamma_add_one z (fun h0 => by rw [h0, Complex.zero_re] at hz; linarith)
    have hGw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero (hnot)
    have hd1 : HasDerivAt (fun z => Complex.Gamma (z + 1)) (deriv Complex.Gamma (w + 1)) w := by
      have h := (Complex.differentiableAt_Gamma (w + 1) (fun n he => by
        have := congrArg Complex.re he; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])).hasDerivAt
      have hc := h.comp w ((hasDerivAt_id w).add_const (1 : ℂ))
      simpa [Function.comp_def, mul_one] using hc
    have hd2 : HasDerivAt (fun z => z * Complex.Gamma z)
        (1 * Complex.Gamma w + w * deriv Complex.Gamma w) w :=
      (hasDerivAt_id w).mul (Complex.differentiableAt_Gamma w hnot).hasDerivAt
    have hder : deriv Complex.Gamma (w + 1) = Complex.Gamma w + w * deriv Complex.Gamma w := by
      have := (hd1.congr_of_eventuallyEq heq.symm).unique hd2
      simpa using this
    unfold Complex.digamma
    rw [logDeriv_apply, logDeriv_apply, hder, hG1]
    field_simp [hw_ne, hGw_ne]
    ring
  have hinv : ‖w⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    have h14 : (1 : ℝ) / 4 ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have h1 : ‖Complex.digamma (w + 1)‖ ≤ B * (1 + ‖w + 1‖) :=
    hb (w + 1) (by simp; linarith)
  have hw1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
    simpa [norm_one] using norm_add_le w (1 : ℂ)
  have htri : ‖Complex.digamma w‖ ≤ ‖Complex.digamma (w + 1)‖ + ‖w⁻¹‖ := by
    have : Complex.digamma w = Complex.digamma (w + 1) - w⁻¹ := by linear_combination -hstep
    rw [this]
    exact norm_sub_le _ _
  nlinarith [norm_nonneg w]

private lemma five_add_div_quartic_le (t : ℝ) :
    (5 + |t|) / (1 + |t| ^ 4) ≤ 20 * (1 + t ^ 2)⁻¹ := by
  let x := |t|
  have hx : 0 ≤ x := abs_nonneg t
  rw [← div_eq_mul_inv, show t ^ 2 = x ^ 2 from (sq_abs t).symm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total x 1 with h | h
  · have hx2 : x ^ 2 ≤ 1 := by
      calc x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx h 2
        _ = 1 := one_pow 2
    have h1 : (5 + x) * (1 + x ^ 2) ≤ 6 * 2 :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have h2 : 0 ≤ x ^ 4 := pow_nonneg hx 4
    linarith
  · have hx1 : 1 ≤ x ^ 2 := one_le_pow₀ h
    have h1 : (5 + x) * (1 + x ^ 2) ≤ (6 * x) * (2 * x ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hx3 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ h (by norm_num : 3 ≤ 4)
    linarith

private lemma rect_integral_eq_zero_of_diff {G : ℂ → ℂ} {a b c d : ℝ}
    (hdiff : DifferentiableOn ℂ G (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    (∫ x in a..b, G (GoldbachR581.verticalPoint x c)) -
      (∫ x in a..b, G (GoldbachR581.verticalPoint x d)) +
      I * (∫ t in c..d, G (GoldbachR581.verticalPoint b t)) -
      I * (∫ t in c..d, G (GoldbachR581.verticalPoint a t)) = 0 := by
  have hz := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    (GoldbachR581.verticalPoint a c) (GoldbachR581.verticalPoint b d)
    (by simpa only [GoldbachR581.verticalPoint_re, GoldbachR581.verticalPoint_im] using hdiff)
  rw [GoldbachR581.verticalPoint_re, GoldbachR581.verticalPoint_re,
    GoldbachR581.verticalPoint_im, GoldbachR581.verticalPoint_im] at hz
  simpa only [GoldbachR581.verticalPoint, smul_eq_mul] using hz

set_option maxHeartbeats 600000 in
private lemma digamma_contour_shift {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    (∫ t : ℝ,
      ((1 / 2 : ℂ) * (Complex.digamma ((GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t + 1) / 2) +
        Complex.digamma ((2 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t) / 2))) *
        GoldbachR581.laplaceTransform (h_phi φ) (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)) =
    ∫ t : ℝ,
      ((1 / 2 : ℂ) * (Complex.digamma ((GoldbachR581.verticalPoint (1 / 2 : ℝ) t + 1) / 2) +
        Complex.digamma ((2 - GoldbachR581.verticalPoint (1 / 2 : ℝ) t) / 2))) *
        GoldbachR581.laplaceTransform (h_phi φ) (GoldbachR581.verticalPoint (1 / 2 : ℝ) t) := by
  let h := h_phi φ
  have hs : ContDiff ℝ ∞ h := contDiff_h_phi hφ
  have hab : tsupport h ⊆ Set.Icc (-Real.log 2) (Real.log 2) := tsupport_h_phi_subset hsupp
  have hcs : HasCompactSupport h := hasCompactSupport_h_phi hsupp
  let G : ℂ → ℂ := fun s =>
    ((1 / 2 : ℂ) * (Complex.digamma ((s + 1) / 2) + Complex.digamma ((2 - s) / 2))) *
      GoldbachR581.laplaceTransform h s
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | -(1 : ℝ) < s.re ∧ s.re < 2} := by
    intro s hsmem
    have h1 : 0 < ((s + 1) / 2).re := by
      rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith [hsmem.1]
    have h2 : 0 < ((2 - s) / 2).re := by
      rw [Complex.div_ofNat_re, Complex.sub_re, Complex.re_ofNat]; linarith [hsmem.2]
    have hd1 : DifferentiableAt ℂ (fun z => Complex.digamma ((z + 1) / 2)) s :=
      (differentiableAt_digamma_of_re_pos h1).comp s
        ((differentiableAt_id.add_const (1 : ℂ)).div_const 2)
    have hd2 : DifferentiableAt ℂ (fun z => Complex.digamma ((2 - z) / 2)) s :=
      (differentiableAt_digamma_of_re_pos h2).comp s
        (((differentiableAt_const (2 : ℂ)).sub differentiableAt_id).div_const 2)
    have hdW : DifferentiableAt ℂ (GoldbachR581.laplaceTransform h) s :=
      GoldbachR581.differentiable_laplaceTransform hs.continuous hcs s
    exact (((hd1.add hd2).const_mul (1 / 2 : ℂ)).mul hdW).differentiableWithinAt
  obtain ⟨Cψ, hCψ, hψ⟩ := norm_digamma_le_linear_of_quarter_le_re
  obtain ⟨B, hB, hG_bound⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 / 2 →
      ‖G s‖ ≤ Cψ * (4 + ‖s‖) * B / (1 + |s.im| ^ 4) := by
    let B : ℝ := ((∫ x : ℝ, ‖h x‖) + (∫ x : ℝ, ‖iteratedDeriv 4 h x‖)) * Real.exp (Real.log 2)
    have hB : 0 ≤ B := mul_nonneg
      (add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
      (Real.exp_nonneg _)
    refine ⟨B, hB, fun s hs1 hs2 => ?_⟩
    have hre1 : (1 : ℝ) / 4 ≤ ((s + 1) / 2).re := by
      rw [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith
    have hre2 : (1 : ℝ) / 4 ≤ ((2 - s) / 2).re := by
      rw [Complex.div_ofNat_re, Complex.sub_re, Complex.re_ofNat]; linarith
    have hb1 := hψ _ hre1
    have hb2 := hψ _ hre2
    have hn1 : ‖(s + 1) / 2‖ ≤ (‖s‖ + 1) / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (by simpa [norm_one] using norm_add_le s 1) (by norm_num)
    have hn2 : ‖(2 - s) / 2‖ ≤ (2 + ‖s‖) / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (by simpa [Complex.norm_ofNat] using norm_sub_le (2 : ℂ) s)
        (by norm_num)
    have hsumψ : ‖(1 / 2 : ℂ) * (Complex.digamma ((s + 1) / 2) + Complex.digamma ((2 - s) / 2))‖ ≤
        Cψ * (4 + ‖s‖) := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have htri := norm_add_le (Complex.digamma ((s + 1) / 2)) (Complex.digamma ((2 - s) / 2))
      nlinarith [norm_nonneg s]
    have hW := GoldbachR581.laplaceTransform_contour_bound hs hab 4 s
    have hmax : max (s.re * (-Real.log 2)) (s.re * Real.log 2) ≤ Real.log 2 := by
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      refine max_le ?_ ?_ <;> nlinarith
    have hW' : ‖GoldbachR581.laplaceTransform h s‖ ≤ B / (1 + |s.im| ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        ‖GoldbachR581.laplaceTransform h s‖ * (1 + |s.im| ^ 4)
            = (1 + |s.im| ^ 4) * ‖GoldbachR581.laplaceTransform h s‖ := mul_comm _ _
        _ ≤ ((∫ x : ℝ, ‖h x‖) + (∫ x : ℝ, ‖iteratedDeriv 4 h x‖)) *
              Real.exp (max (s.re * (-Real.log 2)) (s.re * Real.log 2)) := hW
        _ ≤ B := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax)
            (add_nonneg (integral_nonneg fun _ => norm_nonneg _)
              (integral_nonneg fun _ => norm_nonneg _))
    calc
      ‖G s‖ = ‖(1 / 2 : ℂ) * (Complex.digamma ((s + 1) / 2) + Complex.digamma ((2 - s) / 2))‖ *
            ‖GoldbachR581.laplaceTransform h s‖ := norm_mul _ _
      _ ≤ (Cψ * (4 + ‖s‖)) * (B / (1 + |s.im| ^ 4)) :=
          mul_le_mul hsumψ hW' (norm_nonneg _) (by positivity)
      _ = Cψ * (4 + ‖s‖) * B / (1 + |s.im| ^ 4) := by ring
  have hG_vert_int : ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 1 / 2 →
      Integrable (fun t : ℝ => G (GoldbachR581.verticalPoint σ t)) := by
    intro σ hσ1 hσ2
    have hcont : Continuous (fun t : ℝ => G (GoldbachR581.verticalPoint σ t)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hopen : IsOpen {s : ℂ | -(1 : ℝ) < s.re ∧ s.re < 2} := by
        change IsOpen ({s : ℂ | -(1 : ℝ) < s.re} ∩ {s : ℂ | s.re < 2})
        exact (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      have hmem : GoldbachR581.verticalPoint σ t ∈ {s : ℂ | -(1 : ℝ) < s.re ∧ s.re < 2} := by
        simp [GoldbachR581.verticalPoint_re]; constructor <;> linarith
      have hd := (hG_diff _ hmem).differentiableAt (hopen.mem_nhds hmem)
      exact hd.continuousAt.comp
        (by unfold GoldbachR581.verticalPoint; fun_prop : Continuous (GoldbachR581.verticalPoint σ)).continuousAt
    let M : ℝ := Cψ * 20 * B
    refine (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    have hb := hG_bound (GoldbachR581.verticalPoint σ t)
      (by rw [GoldbachR581.verticalPoint_re]; exact hσ1)
      (by rw [GoldbachR581.verticalPoint_re]; exact hσ2)
    have hnorm : ‖GoldbachR581.verticalPoint σ t‖ ≤ 1 + |t| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (GoldbachR581.verticalPoint σ t)
      rw [GoldbachR581.verticalPoint_re, GoldbachR581.verticalPoint_im] at h1
      have hσabs : |σ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have h4 : (5 + |t|) / (1 + |t| ^ 4) ≤ 20 * (1 + t ^ 2)⁻¹ := five_add_div_quartic_le t
    rw [GoldbachR581.verticalPoint_im] at hb
    calc
      ‖G (GoldbachR581.verticalPoint σ t)‖
          ≤ Cψ * (4 + ‖GoldbachR581.verticalPoint σ t‖) * B / (1 + |t| ^ 4) := hb
      _ ≤ Cψ * (5 + |t|) * B / (1 + |t| ^ 4) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hB
          exact mul_le_mul_of_nonneg_left (by linarith only [hnorm]) hCψ
      _ = Cψ * B * ((5 + |t|) / (1 + |t| ^ 4)) := by ring
      _ ≤ Cψ * B * (20 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h4 (mul_nonneg hCψ hB)
      _ = M * (1 + t ^ 2)⁻¹ := by dsimp [M]; ring
  have hrect_zero : ∀ T : ℝ, 0 < T →
      ((∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x (-T))) -
        (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x T)) +
        I * (∫ t in (-T)..T, G (GoldbachR581.verticalPoint (1 / 2 : ℝ) t)) -
        I * (∫ t in (-T)..T, G (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t))) = 0 := by
    intro T hT
    have hdiff_rect : DifferentiableOn ℂ G
        (Set.uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ×ℂ Set.uIcc (-T) T) := by
      refine hG_diff.mono fun s hs => ?_
      rw [Complex.mem_reProdIm, Set.uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hs
      exact ⟨by linarith only [hs.1.1], by linarith only [hs.1.2]⟩
    exact rect_integral_eq_zero_of_diff hdiff_rect
  have hhor_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun n : ℕ =>
        ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x (sgn * ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
    intro sgn hsgn
    have hlim : Tendsto (fun n : ℕ => Cψ * (5 + ((n : ℝ) + 1)) * B / (1 + ((n : ℝ) + 1) ^ 4))
        atTop (𝓝 0) := by
      have hdom : ∀ n : ℕ,
          Cψ * (5 + ((n : ℝ) + 1)) * B / (1 + ((n : ℝ) + 1) ^ 4) ≤
            (Cψ * 6 * B) / ((n : ℝ) + 1) ^ 2 := by
        intro n
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 5 + ((n : ℝ) + 1) ≤ 6 * ((n : ℝ) + 1) := by linarith
        have h3 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 4 :=
          pow_le_pow_right₀ hn1 (by norm_num : 3 ≤ 4)
        have h2 : (5 + ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 ≤ 6 * (1 + ((n : ℝ) + 1) ^ 4) := by
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) 2]
        have hCB : 0 ≤ Cψ * B := mul_nonneg hCψ hB
        nlinarith
      refine squeeze_zero (fun n => by positivity) hdom ?_
      have hsq : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero_norm' ?_ hlim
    refine Eventually.of_forall fun n => ?_
    have hTpos : 0 < (n : ℝ) + 1 := by positivity
    have hbound : ∀ x ∈ Set.uIoc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        ‖G (GoldbachR581.verticalPoint x (sgn * ((n : ℝ) + 1)))‖ ≤
          Cψ * (5 + ((n : ℝ) + 1)) * B / (1 + ((n : ℝ) + 1) ^ 4) := by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)] at hx
      have hb := hG_bound (GoldbachR581.verticalPoint x (sgn * ((n : ℝ) + 1)))
        (by rw [GoldbachR581.verticalPoint_re]; exact hx.1.le)
        (by rw [GoldbachR581.verticalPoint_re]; exact hx.2)
      have him : |sgn * ((n : ℝ) + 1)| = (n : ℝ) + 1 := by
        rw [abs_mul, hsgn, one_mul, abs_of_pos hTpos]
      have hnorm : ‖GoldbachR581.verticalPoint x (sgn * ((n : ℝ) + 1))‖ ≤ 1 + ((n : ℝ) + 1) := by
        have h1 := Complex.norm_le_abs_re_add_abs_im
          (GoldbachR581.verticalPoint x (sgn * ((n : ℝ) + 1)))
        rw [GoldbachR581.verticalPoint_re, GoldbachR581.verticalPoint_im, him] at h1
        have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        linarith
      rw [GoldbachR581.verticalPoint_im, him] at hb
      refine hb.trans ?_
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ hB
      exact mul_le_mul_of_nonneg_left (by linarith only [hnorm]) hCψ
    have hlen : |(1 / 2 : ℝ) - (-(1 / 2 : ℝ))| = 1 := by norm_num
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rwa [hlen, mul_one] at hint
  have hbot : Tendsto (fun n : ℕ =>
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x (-((n : ℝ) + 1))))
      atTop (𝓝 0) := by
    simpa [neg_one_mul] using hhor_tendsto (-1) (by norm_num)
  have htop : Tendsto (fun n : ℕ =>
      ∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa [one_mul] using hhor_tendsto 1 (by norm_num)
  have hTN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hTN_neg : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTN
  have hR_lim := intervalIntegral_tendsto_integral
    (hG_vert_int (1 / 2) (by norm_num) le_rfl) hTN_neg hTN
  have hL_lim := intervalIntegral_tendsto_integral
    (hG_vert_int (-(1 / 2)) le_rfl (by norm_num)) hTN_neg hTN
  have hcomb : Tendsto (fun n : ℕ =>
      (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x (-((n : ℝ) + 1)))) -
        (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x ((n : ℝ) + 1))) +
        I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G (GoldbachR581.verticalPoint (1 / 2 : ℝ) t)) -
        I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)))
      atTop (𝓝 (I * (∫ t : ℝ, G (GoldbachR581.verticalPoint (1 / 2 : ℝ) t)) -
        I * (∫ t : ℝ, G (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)))) := by
    simpa only [sub_zero, zero_add] using
      (((hbot.sub htop).add (hR_lim.const_mul I)).sub (hL_lim.const_mul I))
  have hzero_lim : Tendsto (fun n : ℕ =>
      (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x (-((n : ℝ) + 1)))) -
        (∫ x in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G (GoldbachR581.verticalPoint x ((n : ℝ) + 1))) +
        I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G (GoldbachR581.verticalPoint (1 / 2 : ℝ) t)) -
        I * (∫ t in (-((n : ℝ) + 1))..((n : ℝ) + 1), G (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hrect_zero ((n : ℝ) + 1) (by positivity)).symm
  have heq0 := tendsto_nhds_unique hcomb hzero_lim
  have hIeq : I * (∫ t : ℝ, G (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)) =
      I * (∫ t : ℝ, G (GoldbachR581.verticalPoint (1 / 2 : ℝ) t)) :=
    (sub_eq_zero.mp heq0).symm
  exact mul_left_cancel₀ I_ne_zero hIeq

private lemma left_integral_eq_main_plus_kappa {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 3 ≤ q) (hodd : χ (-1) = -1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : ∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) :
    (↑(2 * Real.pi) : ℂ)⁻¹ *
      (∫ t : ℝ, GoldbachR581.leftContourIntegrand χ (h_phi φ) 0 t) =
    (((c_phi φ * Real.log ((q : ℝ) / Real.pi) +
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, Complex.normSq (M_tilde φ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))) *
          ((deriv Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2) /
            Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)).re)) : ℝ) : ℂ) := by
  let h := h_phi φ
  have hs : ContDiff ℝ ∞ h := contDiff_h_phi hφ
  have hab : tsupport h ⊆ Set.Icc (-Real.log 2) (Real.log 2) := tsupport_h_phi_subset hsupp
  have hcs : HasCompactSupport h := hasCompactSupport_h_phi hsupp
  let W := GoldbachR581.laplaceTransform h
  have hχ_odd : χ.Odd := hodd
  have hχ_neven : ¬ χ.Even := hχ_odd.not_even
  have hχinv_odd : (χ⁻¹).Odd := by
    change (χ⁻¹) (-1 : ZMod q) = -1
    have hmul : (χ⁻¹) (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (IsUnit.neg isUnit_one)]
    rw [hodd] at hmul
    linear_combination -hmul
  have hχinv_neven : ¬ (χ⁻¹).Even := hχinv_odd.not_even
  let f1 : ℝ → ℂ := fun t =>
    ((Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) * W (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)
  let f2 : ℝ → ℂ := fun t =>
    ((1 / 2 : ℂ) * (Complex.digamma ((GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t + 1) / 2) +
      Complex.digamma ((2 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t) / 2))) *
      W (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)
  let f3 : ℝ → ℂ := fun t =>
    logDeriv (χ⁻¹).LFunction (1 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t) *
      W (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)
  have hsplit : ∀ t : ℝ,
      GoldbachR581.leftContourIntegrand χ h 0 t = f1 t + f2 t + f3 t := by
    intro t
    let z := GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t
    have hz_eq : GoldbachR581.verticalPoint (-((0 : ℕ) + 1 / 2 : ℝ)) t = z := by
      simp [z]
    change (-logDeriv χ.LFunction (GoldbachR581.verticalPoint (-((0 : ℕ) + 1 / 2 : ℝ)) t)) *
      W (GoldbachR581.verticalPoint (-((0 : ℕ) + 1 / 2 : ℝ)) t) = f1 t + f2 t + f3 t
    rw [hz_eq]
    have hz_re : z.re < 0 := by rw [GoldbachR581.verticalPoint_re]; norm_num
    have hΓz : χ.gammaFactor z ≠ 0 := by
      rw [hχ_odd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z, GoldbachR581.verticalPoint_re]; norm_num)
    have hΓ1z : (χ⁻¹).gammaFactor (1 - z) ≠ 0 := by
      rw [hχinv_odd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z, GoldbachR581.verticalPoint_re]; norm_num)
    rw [GoldbachR581.neg_logDeriv_dirichletL_eq_reflected hχ hz_re hΓz,
      GoldbachR581.logDeriv_gammaFactor_eq_digamma hΓ1z,
      GoldbachR581.logDeriv_gammaFactor_eq_digamma hΓz]
    simp only [hχ_neven, hχinv_neven, ↓reduceIte]
    have hlog_eq : Complex.log (q : ℂ) - Complex.log (Real.pi : ℂ) =
        ((Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.log_div hq_pos.ne' Real.pi_ne_zero, Complex.ofReal_sub,
        Complex.ofReal_log hq_pos.le, Complex.ofReal_log Real.pi_pos.le, Complex.ofReal_natCast]
    have h2sub : (1 - z + 1) / 2 = (2 - z) / 2 := by ring
    rw [h2sub]
    dsimp only [f1, f2, f3]
    rw [← hlog_eq]
    ring
  have hf1_int : Integrable f1 :=
    (GoldbachR581.integrable_laplace_vertical hs hcs (-(1 / 2 : ℝ))).const_mul _
  have hf3_int : Integrable f3 := by
    obtain ⟨C, hC, hb⟩ := GoldbachR581.norm_logDeriv_dirichletL_le_of_re_ge χ⁻¹ (σ := 3 / 2) (by norm_num)
    refine ((GoldbachR581.integrable_laplace_vertical hs hcs (-(1 / 2 : ℝ))).norm.const_mul C).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      apply continuous_iff_continuousAt.mpr
      intro t
      let w := 1 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t
      have hw_re : w.re = 3 / 2 := by simp [w, GoldbachR581.verticalPoint_re]; norm_num
      have ho : GoldbachR581.dirichletOrder χ⁻¹ w = 0 := by
        apply GoldbachR581.dirichletOrder_eq_zero_of_one_le_re χ⁻¹ (by rw [hw_re]; norm_num)
        exact Or.inl fun he => by
          have := congrArg Complex.re he
          rw [hw_re] at this
          norm_num at this
      have ho' : meromorphicOrderAt (χ⁻¹).LFunction w = 0 := by
        simpa only [ho, WithTop.coe_zero] using (GoldbachR581.dirichletOrder_spec χ⁻¹ w).symm
      obtain ⟨hA, hn⟩ := GoldbachR581.analytic_ne_zero_of_dirichlet_order_zero ho'
      have hA' : AnalyticAt ℂ (logDeriv (χ⁻¹).LFunction) w := hA.deriv.div hA hn
      have hline1 : Continuous (fun t : ℝ => 1 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t) := by
        unfold GoldbachR581.verticalPoint; fun_prop
      have hline2 : Continuous (GoldbachR581.verticalPoint (-(1 / 2 : ℝ))) := by
        unfold GoldbachR581.verticalPoint; fun_prop
      have hc1 : ContinuousAt (fun t : ℝ =>
          logDeriv (χ⁻¹).LFunction (1 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)) t :=
        hA'.continuousAt.comp (f := fun t : ℝ => 1 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)
          (x := t) hline1.continuousAt
      have hc2 : ContinuousAt (fun t : ℝ =>
          W (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)) t :=
        (GoldbachR581.analyticAt_laplaceTransform hs.continuous hcs _).continuousAt.comp
          (f := GoldbachR581.verticalPoint (-(1 / 2 : ℝ))) (x := t) hline2.continuousAt
      exact hc1.mul hc2
    · filter_upwards with t
      rw [norm_mul]
      have hre : (3 : ℝ) / 2 ≤ (1 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t).re := by
        simp [GoldbachR581.verticalPoint_re]; norm_num
      exact mul_le_mul_of_nonneg_right (hb _ hre) (norm_nonneg _)
  have hf2_int : Integrable f2 := by
    obtain ⟨_, _, hleft⟩ := GoldbachR581.leftContourIntegral_exponential_bound hχ hs hab
    have htot := (hleft 0).1
    have heq : f2 = fun t => GoldbachR581.leftContourIntegrand χ h 0 t - f1 t - f3 t := by
      ext t; rw [hsplit t]; ring
    rw [heq]
    exact (htot.sub hf1_int).sub hf3_int
  have hint_split : (∫ t : ℝ, GoldbachR581.leftContourIntegrand χ h 0 t) =
      (∫ t : ℝ, f1 t) + (∫ t : ℝ, f2 t) + (∫ t : ℝ, f3 t) := by
    have h12 : Integrable (fun t => f1 t + f2 t) := hf1_int.add hf2_int
    simp_rw [hsplit]
    rw [integral_add h12 hf3_int, integral_add hf1_int hf2_int]
  have hI1 : (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ t : ℝ, f1 t) =
      ((c_phi φ * Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) := by
    dsimp only [f1]
    rw [integral_const_mul]
    have hinv := GoldbachR581.laplace_inversion hs hcs (-(1 / 2 : ℝ)) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hinv
    dsimp only [h] at hinv
    rw [h_phi_zero hsupp] at hinv
    calc
      (↑(2 * Real.pi) : ℂ)⁻¹ *
          (((Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) *
            ∫ t : ℝ, W (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t))
          = ((Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) *
              ((↑(2 * Real.pi) : ℂ)⁻¹ *
                ∫ t : ℝ, W (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) t)) := by ring
      _ = ((Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) * (c_phi φ : ℂ) := by rw [← hinv]
      _ = ((c_phi φ * Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ) := by push_cast; ring
  have hI3 : (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ t : ℝ, f3 t) = 0 := by
    have hneg : (∫ t : ℝ, f3 t) =
        -(∫ t : ℝ, W (GoldbachR581.verticalPoint (3 / 2 : ℝ) t) *
          (-logDeriv (χ⁻¹).LFunction (GoldbachR581.verticalPoint (3 / 2 : ℝ) t))) := by
      rw [← integral_neg]
      rw [← MeasureTheory.integral_neg_eq_self f3]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only [f3]
      have h1sub : 1 - GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) (-t) =
          GoldbachR581.verticalPoint (3 / 2 : ℝ) t := by
        apply Complex.ext <;> simp [GoldbachR581.verticalPoint] <;> norm_num
      have hWsym : W (GoldbachR581.verticalPoint (-(1 / 2 : ℝ)) (-t)) =
          W (GoldbachR581.verticalPoint (3 / 2 : ℝ) t) := by
        rw [← h1sub]
        exact (laplaceTransform_h_phi_one_sub hφ hsupp _).symm
      rw [h1sub, hWsym]
      ring
    rw [hneg, mul_neg]
    have hm := GoldbachR581.mangoldtSum_eq_rightLine χ⁻¹ hs hcs (σ := 3 / 2) (by norm_num)
    rw [mangoldtSum_h_phi_eq_zero χ⁻¹ hsupp] at hm
    rw [← hm, neg_zero]
  have hI2 : (↑(2 * Real.pi) : ℂ)⁻¹ * (∫ t : ℝ, f2 t) =
      (((1 / (2 * Real.pi)) *
        ∫ t : ℝ, Complex.normSq (M_tilde φ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))) *
          ((deriv Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2) /
            Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)).re) : ℝ) : ℂ) := by
    have hshift : (∫ t : ℝ, f2 t) =
        ∫ t : ℝ, ((Complex.normSq (M_tilde φ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))) *
          ((deriv Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2) /
            Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)).re) : ℝ) : ℂ) := by
      rw [digamma_contour_shift hφ hsupp]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [laplaceTransform_h_phi_half hφ hsupp t]
      let w : ℂ := (3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2
      have hw1 : (GoldbachR581.verticalPoint (1 / 2 : ℝ) t + 1) / 2 = w := by
        apply Complex.ext <;> simp [w, GoldbachR581.verticalPoint] <;> ring
      have hw2 : (2 - GoldbachR581.verticalPoint (1 / 2 : ℝ) t) / 2 = starRingEnd ℂ w := by
        apply Complex.ext
        · rw [Complex.conj_re]; simp [w, GoldbachR581.verticalPoint]; ring
        · rw [Complex.conj_im]; simp [w, GoldbachR581.verticalPoint]; ring
      have hw_pos : 0 < w.re := by simp [w]
      rw [hw1, hw2, digamma_conj hw_pos, Complex.add_conj]
      unfold Complex.digamma
      rw [logDeriv_apply]
      push_cast
      ring
    rw [hshift, integral_complex_ofReal]
    push_cast
    ring
  rw [hint_split, mul_add, mul_add, hI1, hI2, hI3, add_zero]
  push_cast
  ring

/-! ### Section 4: Matching `dirichletOrder` with `analyticOrderAt` and `HasSum` -/

private lemma dirichletOrder_eq_analyticOrderAt_toNat {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 3 ≤ q) {z : ℂ} :
    GoldbachR581.dirichletOrder χ z = ((analyticOrderAt χ.LFunction z).toNat : ℤ) := by
  have hne : χ ≠ 1 := by
    intro h1
    have hcond := hχ
    rw [h1, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hcond
    omega
  have ha : AnalyticAt ℂ χ.LFunction z := (χ.differentiable_LFunction hne).analyticAt z
  have hne_top : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro htop
    have hm := GoldbachR581.meromorphicOrderAt_dirichletL_ne_top χ z
    rw [ha.meromorphicOrderAt_eq, htop] at hm
    exact hm rfl
  apply WithTop.coe_injective
  rw [GoldbachR581.dirichletOrder_spec χ z, ha.meromorphicOrderAt_eq]
  cases hord : analyticOrderAt χ.LFunction z with
  | top => exact (hne_top hord).elim
  | coe n => simp

end ParityWeilDiag

theorem Conjectures.Goldbach.ParityWeilZeroDiagonalPrimefreeIdentity : (by
  classical
  exact ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (φ : ℝ → ℝ),
    3 ≤ q → χ.IsPrimitive → χ (-1) = -1 →
    ContDiff ℝ (⊤ : ℕ∞) φ →
    (∀ u : ℝ, (u ≤ (1 : ℝ) / 3 ∨ (2 : ℝ) / 3 ≤ u) → φ u = 0) →
    let M_tilde (s : ℂ) : ℂ :=
      ∫ u in Set.Icc ((1 : ℝ) / 3) ((2 : ℝ) / 3), (φ u : ℂ) * (u : ℂ) ^ (s - 1);
    let c_phi : ℝ := ∫ u in Set.Icc (0 : ℝ) 1, (φ u) ^ 2;
    let kappa_phi : ℝ := (1 / (2 * Real.pi)) *
      ∫ t : ℝ, Complex.normSq (M_tilde ((1 : ℂ) / 2 + Complex.I * (t : ℂ))) *
        ((deriv Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2) /
          Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)).re);
    HasSum
      (fun ρ : {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ DirichletCharacter.LFunction χ z = 0} =>
        (((analyticOrderAt (DirichletCharacter.LFunction χ) ρ.1).toNat : ℕ) : ℂ) *
          M_tilde ρ.1 * M_tilde (1 - ρ.1))
      (((c_phi * Real.log ((q : ℝ) / Real.pi) + kappa_phi) : ℝ) : ℂ)) := by
  classical
  intro q _ χ φ hq hχ hodd hφ hsupp
  dsimp only
  let S : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ DirichletCharacter.LFunction χ z = 0}
  let F : ℂ → ℂ := GoldbachR581.dirichletCriticalZeroTerm χ
    (GoldbachR581.laplaceTransform (ParityWeilDiag.h_phi φ))
  have hsumF : Summable F :=
    (GoldbachR581.summable_norm_laplace_dirichletCriticalZero χ
      (ParityWeilDiag.contDiff_h_phi hφ) (ParityWeilDiag.tsupport_h_phi_subset hsupp)).of_norm
  have htsum : ∑' z : ℂ, F z =
      (((ParityWeilDiag.c_phi φ * Real.log ((q : ℝ) / Real.pi) +
        (1 / (2 * Real.pi)) *
          ∫ t : ℝ, Complex.normSq (ParityWeilDiag.M_tilde φ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))) *
            ((deriv Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2) /
              Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)).re)) : ℝ) : ℂ) := by
    rw [ParityWeilDiag.critical_zero_sum_eq_left_integral hχ hq hodd hφ hsupp,
      ParityWeilDiag.left_integral_eq_main_plus_kappa hχ hq hodd hφ hsupp]
  have hhasSumF : HasSum F
      (((ParityWeilDiag.c_phi φ * Real.log ((q : ℝ) / Real.pi) +
        (1 / (2 * Real.pi)) *
          ∫ t : ℝ, Complex.normSq (ParityWeilDiag.M_tilde φ ((1 : ℂ) / 2 + Complex.I * (t : ℂ))) *
            ((deriv Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2) /
              Complex.Gamma ((3 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)).re)) : ℝ) : ℂ) := by
    rw [← htsum]
    exact hsumF.hasSum
  have hsuppF : Function.support F ⊆ S := by
    intro z hz
    have hz_ne : F z ≠ 0 := hz
    unfold F GoldbachR581.dirichletCriticalZeroTerm at hz_ne
    by_cases hre : z.re ∈ Set.Ioo (0 : ℝ) 1
    · rw [ite_eq_left hre] at hz_ne
      have hord_ne : GoldbachR581.dirichletOrder χ z ≠ 0 := by
        intro h0
        apply hz_ne
        simp [h0]
      rw [ParityWeilDiag.dirichletOrder_eq_analyticOrderAt_toNat hχ hq] at hord_ne
      have hzero : χ.LFunction z = 0 := by
        by_contra hnz
        have h0 : analyticOrderAt χ.LFunction z = 0 :=
          analyticOrderAt_eq_zero.mpr (Or.inr hnz)
        simp [h0] at hord_ne
      exact ⟨hre.1, hre.2, hzero⟩
    · rw [ite_eq_right hre] at hz_ne
      exact (hz_ne rfl).elim
  have hsub := (hasSum_subtype_iff_of_support_subset hsuppF).mpr hhasSumF
  refine hsub.congr_fun fun ρ => ?_
  have hre : ρ.1.re ∈ Set.Ioo (0 : ℝ) 1 := ⟨ρ.2.1, ρ.2.2.1⟩
  simp only [Function.comp_apply, F, GoldbachR581.dirichletCriticalZeroTerm, ite_eq_left hre,
    ParityWeilDiag.dirichletOrder_eq_analyticOrderAt_toNat hχ hq,
    ParityWeilDiag.laplaceTransform_h_phi_eq hφ hsupp]
  unfold ParityWeilDiag.M_tilde
  push_cast
  ring


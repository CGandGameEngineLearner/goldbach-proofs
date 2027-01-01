import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.TransportField

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Module 5a: Parametric Smoothness on `ℝ × ℂ`, Velocity Field `V = W / ρ`, and Finite Picard Iterates

Provides:
1. `param_Icc_smooth_tx`: global `ContDiff ℝ smTop` smoothness of `(t, x) ↦ ∫ u in Icc 0 1, F (t, x) u`
   for any globally smooth `F : (ℝ × ℂ) → ℝ → ℝ`, plus `dx`/`dy` differentiation under the integral sign.
2. `TransportHyp`: bundled `(MT4)` hypotheses on `(W1, W2, J)` with smallness `(C_W + C_J)/(h d²) ≤ 10⁻⁵`.
3. Globally smooth time-clamped density `ρ(t, x) = (1 - tauCut t) * J x + tauCut t` (equal to
   `(1 - t) J x + t` on `[-1, 2]` and bounded in `[1/2, 3/2]` everywhere) and velocity `V = W / ρ`,
   with localized segment MVT and `C^2` spatial bounds.
4. `N`-step Picard iterates `picardF k (t, x)`, globally `ContDiff ℝ smTop`, with exact `t`-derivatives
   for both values and spatial coordinate derivatives via 1D FTC (`intervalIntegral.integral_hasDerivAt_right`).
-/

/-! ### Part 1: Global Parametric Smoothness on `ℝ × ℂ` -/

/-- Any `ℝ`-linear map `(ℝ × ℂ) →L[ℝ] ℝ` is determined by its values on `(1, 0)`, `(0, 1)`, `(0, I)`. -/
lemma clm_tx_real_eq (L : (ℝ × ℂ) →L[ℝ] ℝ) :
    L = (L (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℂ +
        (L (0, 1)) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
        (L (0, Complex.I)) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) := by
  apply ContinuousLinearMap.ext
  rintro ⟨t, v⟩
  have hv : (t, v) = t • ((1 : ℝ), (0 : ℂ)) + v.re • ((0 : ℝ), (1 : ℂ)) + v.im • ((0 : ℝ), Complex.I) := by
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Complex.real_smul, mul_one,
        Complex.re_add_im]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  change t * L (1, 0) + v.re * L (0, 1) + v.im * L (0, Complex.I) =
      L (1, 0) * t + L (0, 1) * v.re + L (0, Complex.I) * v.im
  ring

/-- Partial directional derivative in `(t, x)` along a fixed direction `v : ℝ × ℂ`. -/
private lemma contDiff_param_dir {F : (ℝ × ℂ) → ℝ → ℝ}
    (hF : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => F q.1 q.2)) (v : ℝ × ℂ) :
    ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => fderiv ℝ (fun p => F p q.2) q.1 v) := by
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have hDF : ContDiff ℝ smTop (fderiv ℝ (fun q : (ℝ × ℂ) × ℝ => F q.1 q.2)) :=
    hF.fderiv_right (by rw [hsm])
  have heq : (fun q : (ℝ × ℂ) × ℝ => fderiv ℝ (fun p => F p q.2) q.1 v) =
      fun q => fderiv ℝ (fun r : (ℝ × ℂ) × ℝ => F r.1 r.2) q (v, (0 : ℝ)) := funext fun q => by
    have hfd := (hF.differentiable smTop_ne_zero q).hasFDerivAt
    have hpair : HasFDerivAt (fun p : ℝ × ℂ => (p, q.2)) (ContinuousLinearMap.inl ℝ (ℝ × ℂ) ℝ) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hcomp := hfd.comp q.1 hpair
    change fderiv ℝ ((fun r : (ℝ × ℂ) × ℝ => F r.1 r.2) ∘ fun p => (p, q.2)) q.1 v = _
    rw [hcomp.fderiv]; simp [ContinuousLinearMap.inl_apply]
  rw [heq]; exact hDF.clm_apply (contDiff_const (c := (v, (0 : ℝ))))

/-- Parametric `HasFDerivAt` on `ℝ × ℂ` for `p ↦ ∫ u in Icc 0 1, F p u`. -/
private lemma param_Icc_hasFDerivAt_tx {F : (ℝ × ℂ) → ℝ → ℝ}
    (hF : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => F q.1 q.2)) (p₀ : ℝ × ℂ) :
    HasFDerivAt (fun p : ℝ × ℂ => ∫ u in Set.Icc (0 : ℝ) 1, F p u)
      ((∫ u in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun p => F p u) p₀ (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℂ +
       (∫ u in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun p => F p u) p₀ (0, 1)) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
       (∫ u in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun p => F p u) p₀ (0, Complex.I)) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      p₀ := by
  have hFt := contDiff_param_dir hF (1, 0)
  have hFx := contDiff_param_dir hF (0, 1)
  have hFy := contDiff_param_dir hF (0, Complex.I)
  let Ft : (ℝ × ℂ) → ℝ → ℝ := fun p u => fderiv ℝ (fun q => F q u) p (1, 0)
  let Fx : (ℝ × ℂ) → ℝ → ℝ := fun p u => fderiv ℝ (fun q => F q u) p (0, 1)
  let Fy : (ℝ × ℂ) → ℝ → ℝ := fun p u => fderiv ℝ (fun q => F q u) p (0, Complex.I)
  let eT : (ℝ × ℂ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℂ
  let eX : (ℝ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let eY : (ℝ × ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let F' : (ℝ × ℂ) → ℝ → ((ℝ × ℂ) →L[ℝ] ℝ) := fun p u => Ft p u • eT + Fx p u • eX + Fy p u • eY
  have hF'_cont : Continuous (fun q : (ℝ × ℂ) × ℝ => F' q.1 q.2) :=
    ((hFt.continuous.smul continuous_const).add (hFx.continuous.smul continuous_const)).add
      (hFy.continuous.smul continuous_const)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hdiff : ∀ u : ℝ, ∀ p : ℝ × ℂ, HasFDerivAt (fun q => F q u) (F' p u) p := fun u p => by
    have hfd := (hF.differentiable smTop_ne_zero (p, u)).hasFDerivAt
    have hpair : HasFDerivAt (fun q : ℝ × ℂ => (q, u)) (ContinuousLinearMap.inl ℝ (ℝ × ℂ) ℝ) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const u p)
    have hcomp := hfd.comp p hpair
    have hda : DifferentiableAt ℝ (fun q => F q u) p := hcomp.differentiableAt
    have hL : fderiv ℝ (fun q => F q u) p = F' p u := clm_tx_real_eq (fderiv ℝ (fun q => F q u) p)
    rw [← hL]; exact hda.hasFDerivAt
  have hpair_cont : ∀ p : ℝ × ℂ, Continuous (fun u : ℝ => (p, u)) := fun p =>
    continuous_const.prodMk continuous_id
  have hF_cont_u : ∀ p : ℝ × ℂ, Continuous (F p) := fun p => hF.continuous.comp (hpair_cont p)
  have hFt_cont_u : Continuous (Ft p₀) := hFt.continuous.comp (hpair_cont p₀)
  have hFx_cont_u : Continuous (Fx p₀) := hFx.continuous.comp (hpair_cont p₀)
  have hFy_cont_u : Continuous (Fy p₀) := hFy.continuous.comp (hpair_cont p₀)
  have hF'_cont_u : Continuous (F' p₀) :=
    ((hFt_cont_u.smul continuous_const).add (hFx_cont_u.smul continuous_const)).add
      (hFy_cont_u.smul continuous_const)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (F := F) (F' := F') (bound := fun _ => M)
    (Metric.ball_mem_nhds p₀ one_pos)
    (Eventually.of_forall fun p => (hF_cont_u p).aestronglyMeasurable)
    ((hF_cont_u p₀).continuousOn.integrableOn_compact isCompact_Icc)
    (hF'_cont_u.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Icc fun u hu p hp =>
      hM (p, u) ⟨Metric.ball_subset_closedBall hp, hu⟩)
    (integrableOn_const measure_Icc_lt_top.ne)
    (ae_restrict_of_forall_mem measurableSet_Icc fun u _ p _ => hdiff u p)
  have hFt_i : IntegrableOn (Ft p₀) (Set.Icc (0 : ℝ) 1) := hFt_cont_u.continuousOn.integrableOn_compact isCompact_Icc
  have hFx_i : IntegrableOn (Fx p₀) (Set.Icc (0 : ℝ) 1) := hFx_cont_u.continuousOn.integrableOn_compact isCompact_Icc
  have hFy_i : IntegrableOn (Fy p₀) (Set.Icc (0 : ℝ) 1) := hFy_cont_u.continuousOn.integrableOn_compact isCompact_Icc
  have h12_i : IntegrableOn (fun u => Ft p₀ u • eT + Fx p₀ u • eX) (Set.Icc (0 : ℝ) 1) :=
    (hFt_i.smul_const eT).add (hFx_i.smul_const eX)
  have hL_eq : (∫ u in Set.Icc (0 : ℝ) 1, F' p₀ u) =
      (∫ u in Set.Icc (0 : ℝ) 1, Ft p₀ u) • eT +
      (∫ u in Set.Icc (0 : ℝ) 1, Fx p₀ u) • eX +
      (∫ u in Set.Icc (0 : ℝ) 1, Fy p₀ u) • eY := by
    dsimp only [F']
    rw [integral_add h12_i (hFy_i.smul_const eY),
        integral_add (hFt_i.smul_const eT) (hFx_i.smul_const eX),
        integral_smul_const, integral_smul_const, integral_smul_const]
  rwa [hL_eq] at hmain

/-- Global `C^∞` smoothness on `ℝ × ℂ` and spatial differentiation under `∫ u in Icc 0 1`. -/
lemma param_Icc_smooth_tx {F : (ℝ × ℂ) → ℝ → ℝ}
    (hF : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => F q.1 q.2)) :
    ContDiff ℝ smTop (fun p : ℝ × ℂ => ∫ u in Set.Icc (0 : ℝ) 1, F p u) ∧
    (∀ (t : ℝ) (x : ℂ), dx (fun w => ∫ u in Set.Icc (0 : ℝ) 1, F (t, w) u) x =
      ∫ u in Set.Icc (0 : ℝ) 1, dx (fun w => F (t, w) u) x) ∧
    (∀ (t : ℝ) (x : ℂ), dy (fun w => ∫ u in Set.Icc (0 : ℝ) 1, F (t, w) u) x =
      ∫ u in Set.Icc (0 : ℝ) 1, dy (fun w => F (t, w) u) x) := by
  have hnat : ∀ n : ℕ, ∀ G : (ℝ × ℂ) → ℝ → ℝ,
      ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => G q.1 q.2) →
      ContDiff ℝ n (fun p : ℝ × ℂ => ∫ u in Set.Icc (0 : ℝ) 1, G p u) := by
    intro n; induction n with
    | zero =>
      intro G hG
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun p =>
        (param_Icc_hasFDerivAt_tx hG p).continuousAt)
    | succ k ih =>
      intro G hG
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (param_Icc_hasFDerivAt_tx hG p).differentiableAt, ?_, ?_⟩
      · simp
      · have hfd_eq : fderiv ℝ (fun p : ℝ × ℂ => ∫ u in Set.Icc (0 : ℝ) 1, G p u) = fun p =>
            (∫ u in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun q => G q u) p (1, 0)) • ContinuousLinearMap.fst ℝ ℝ ℂ +
            (∫ u in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun q => G q u) p (0, 1)) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
            (∫ u in Set.Icc (0 : ℝ) 1, fderiv ℝ (fun q => G q u) p (0, Complex.I)) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :=
          funext fun p => (param_Icc_hasFDerivAt_tx hG p).fderiv
        rw [hfd_eq]
        exact (((ih _ (contDiff_param_dir hG (1, 0))).smul contDiff_const).add
               ((ih _ (contDiff_param_dir hG (0, 1))).smul contDiff_const)).add
               ((ih _ (contDiff_param_dir hG (0, Complex.I))).smul contDiff_const)
  refine ⟨contDiff_infty.mpr fun n => hnat n F hF, fun t x => ?_, fun t x => ?_⟩
  · have hslice : ContDiffOn ℝ smTop (fun q : ℂ × ℝ => F (t, q.1) q.2) (Set.univ ×ˢ Set.univ) :=
      (hF.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).contDiffOn
    exact (param_setIntegral_smooth isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne isOpen_univ (Set.subset_univ _) hslice).2.1 x
  · have hslice : ContDiffOn ℝ smTop (fun q : ℂ × ℝ => F (t, q.1) q.2) (Set.univ ×ˢ Set.univ) :=
      (hF.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).contDiffOn
    exact (param_setIntegral_smooth isCompact_Icc measurableSet_Icc measure_Icc_lt_top.ne isOpen_univ (Set.subset_univ _) hslice).2.2 x

/-! ### Part 2: `TransportHyp`, Time Cutoff `tauCut`, Velocity Field `V = W / ρ`, and MVT -/

/-- Bundled `(MT4)` hypotheses on `(W1, W2, J)` with smallness `(C_W + C_J) / (h d²) ≤ 10⁻⁵`. -/
structure TransportHyp (z : ℂ) (d h : ℝ) (S : Set ℂ) (C_W C_J : ℝ)
    (W1 W2 J : ℂ → ℝ) : Prop where
  hd : 0 < d
  hh : 0 < h
  hCW : 1 ≤ C_W
  hCJ : 1 ≤ C_J
  hsmall : (C_W + C_J) / (h * d ^ 2) ≤ 1 / 10 ^ 5
  hW1 : ContDiff ℝ smTop W1
  hW2 : ContDiff ℝ smTop W2
  hJ : ContDiff ℝ smTop J
  hdiv : ∀ x : ℂ, dx W1 x + dy W2 x = J x - 1
  hzero_in : ∀ x ∈ Metric.ball z (d / 4), W1 x = 0 ∧ W2 x = 0
  hzero_out : ∀ x : ℂ, x ∉ S → W1 x = 0 ∧ W2 x = 0 ∧ J x = 1
  hW_bd : ∀ x : ℂ,
    let r := d + ‖x - z‖
    let η := 1 / (h * (d + ‖x - z‖) ^ 2)
    |W1 x| ≤ C_W * r * η ∧ |W2 x| ≤ C_W * r * η ∧
    |dx W1 x| ≤ C_W * η ∧ |dy W1 x| ≤ C_W * η ∧
    |dx W2 x| ≤ C_W * η ∧ |dy W2 x| ≤ C_W * η ∧
    |dx (dx W1) x| ≤ C_W * η / r ∧ |dx (dy W1) x| ≤ C_W * η / r ∧
    |dy (dx W1) x| ≤ C_W * η / r ∧ |dy (dy W1) x| ≤ C_W * η / r ∧
    |dx (dx W2) x| ≤ C_W * η / r ∧ |dx (dy W2) x| ≤ C_W * η / r ∧
    |dy (dx W2) x| ≤ C_W * η / r ∧ |dy (dy W2) x| ≤ C_W * η / r
  hJ_bd : ∀ x : ℂ,
    let r := d + ‖x - z‖
    let η := 1 / (h * (d + ‖x - z‖) ^ 2)
    |J x - 1| ≤ C_J * η ∧
    |dx J x| ≤ C_J * η / r ∧ |dy J x| ≤ C_J * η / r ∧
    |dx (dx J) x| ≤ C_J * η / r ^ 2 ∧ |dx (dy J) x| ≤ C_J * η / r ^ 2 ∧
    |dy (dx J) x| ≤ C_J * η / r ^ 2 ∧ |dy (dy J) x| ≤ C_J * η / r ^ 2

/-- Radial scale `rScale z d x = d + ‖x - z‖`. -/
noncomputable def rScale (z : ℂ) (d : ℝ) (x : ℂ) : ℝ := d + ‖x - z‖

/-- Decay weight `etaW z d h x = 1 / (h * (d + ‖x - z‖) ^ 2)`. -/
noncomputable def etaW (z : ℂ) (d h : ℝ) (x : ℂ) : ℝ := 1 / (h * (d + ‖x - z‖) ^ 2)

lemma rScale_pos {z : ℂ} {d : ℝ} (hd : 0 < d) (x : ℂ) : 0 < rScale z d x := by
  dsimp [rScale]; linarith only [hd, norm_nonneg (x - z)]

lemma etaW_pos {z : ℂ} {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (x : ℂ) : 0 < etaW z d h x := by
  dsimp [etaW]; have := rScale_pos (z := z) hd x; dsimp [rScale] at this; positivity

lemma etaW_le_top {z : ℂ} {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (x : ℂ) :
    etaW z d h x ≤ 1 / (h * d ^ 2) := by
  dsimp [etaW]
  refine one_div_le_one_div_of_le (by positivity) ?_
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  exact pow_le_pow_left₀ hd.le (by linarith only [norm_nonneg (x - z)]) 2

lemma small_CW_eta {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (x : ℂ) :
    (C_W + C_J) * etaW z d h x ≤ 1 / 10 ^ 5 := by
  have h1 := etaW_le_top (z := z) H.hd H.hh x
  have hnn : 0 ≤ C_W + C_J := by linarith only [H.hCW, H.hCJ]
  calc (C_W + C_J) * etaW z d h x ≤ (C_W + C_J) * (1 / (h * d ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hnn
    _ = (C_W + C_J) / (h * d ^ 2) := by ring
    _ ≤ 1 / 10 ^ 5 := H.hsmall

/-- Smooth time clamp `tauCut t = t * ramp (3 - t) * ramp (t + 2)`:
    equals `t` on `[-1, 2]`, vanishes outside `(-2, 3)`, and satisfies `|tauCut t| ≤ 3` everywhere. -/
noncomputable def tauCut (t : ℝ) : ℝ :=
  t * ramp (3 - t) * ramp (t + 2)

lemma contDiff_tauCut : ContDiff ℝ smTop tauCut :=
  (contDiff_id.mul (contDiff_ramp.comp (contDiff_const.sub contDiff_id))).mul
    (contDiff_ramp.comp (contDiff_id.add contDiff_const))

lemma tauCut_eq_self {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 2) : tauCut t = t := by
  dsimp [tauCut]
  rw [ramp_one_of_ge_one (by linarith only [hhi]), ramp_one_of_ge_one (by linarith only [hlo])]; ring

lemma abs_tauCut_le (t : ℝ) : |tauCut t| ≤ 3 := by
  dsimp [tauCut]
  by_cases h1 : t ≤ -2
  · rw [ramp_zero_of_nonpos (by linarith only [h1] : t + 2 ≤ 0), mul_zero, abs_zero]; norm_num
  · by_cases h2 : 3 ≤ t
    · rw [ramp_zero_of_nonpos (by linarith only [h2] : 3 - t ≤ 0), mul_zero, zero_mul, abs_zero]; norm_num
    · push Not at h1 h2
      have hr1 := ramp_mem_Icc (3 - t)
      have hr2 := ramp_mem_Icc (t + 2)
      have ht : |t| ≤ 3 := abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
      rw [abs_mul, abs_mul, abs_of_nonneg hr1.1, abs_of_nonneg hr2.1]
      calc |t| * ramp (3 - t) * ramp (t + 2) ≤ 3 * 1 * 1 :=
            mul_le_mul (mul_le_mul ht hr1.2 hr1.1 (by norm_num)) hr2.2 hr2.1 (by norm_num)
        _ = 3 := by ring

/-- Globally positive smooth density `rhoT J t x = (1 - tauCut t) * J x + tauCut t`. -/
noncomputable def rhoT (J : ℂ → ℝ) (t : ℝ) (x : ℂ) : ℝ :=
  (1 - tauCut t) * J x + tauCut t

/-- Time-dependent Moser velocity components `vVel1 = W1 / rhoT`, `vVel2 = W2 / rhoT`. -/
noncomputable def vVel1 (W1 J : ℂ → ℝ) (t : ℝ) (x : ℂ) : ℝ := W1 x / rhoT J t x
noncomputable def vVel2 (W2 J : ℂ → ℝ) (t : ℝ) (x : ℂ) : ℝ := W2 x / rhoT J t x
noncomputable def vVel (W1 W2 J : ℂ → ℝ) (t : ℝ) (x : ℂ) : ℂ :=
  (vVel1 W1 J t x : ℂ) + Complex.I * (vVel2 W2 J t x : ℂ)

lemma rhoT_eq_on_Icc (J : ℂ → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    rhoT J t x = (1 - t) * J x + t := by
  dsimp [rhoT]; rw [tauCut_eq_self (by linarith only [ht.1]) (by linarith only [ht.2])]

lemma rhoT_bounds {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (t : ℝ) (x : ℂ) :
    |rhoT J t x - 1| ≤ 4 * C_J * etaW z d h x ∧ 1 / 2 ≤ rhoT J t x ∧ rhoT J t x ≤ 3 / 2 := by
  have heq : rhoT J t x - 1 = (1 - tauCut t) * (J x - 1) := by dsimp [rhoT]; ring
  have h1t : |1 - tauCut t| ≤ 4 := by
    have := abs_tauCut_le t; rw [abs_le] at this ⊢; constructor <;> linarith only [this.1, this.2]
  have hJ1 := (H.hJ_bd x).1
  have habs : |rhoT J t x - 1| ≤ 4 * C_J * etaW z d h x := by
    rw [heq, abs_mul]
    calc _ ≤ 4 * (C_J * etaW z d h x) := mul_le_mul h1t hJ1 (abs_nonneg _) (by norm_num)
      _ = 4 * C_J * etaW z d h x := by ring
  have hsm := small_CW_eta H x
  have hCje : C_J * etaW z d h x ≤ 1 / 10 ^ 5 := by
    have h1 : C_J * etaW z d h x ≤ (C_W + C_J) * etaW z d h x :=
      mul_le_mul_of_nonneg_right (by linarith only [H.hCW]) (etaW_pos H.hd H.hh x).le
    linarith only [h1, hsm]
  have hb := abs_le.mp habs
  exact ⟨habs, by linarith only [hb.1, hCje], by linarith only [hb.2, hCje]⟩

lemma contDiff_rhoT {J : ℂ → ℝ} (hJ : ContDiff ℝ smTop J) :
    ContDiff ℝ smTop (fun p : ℝ × ℂ => rhoT J p.1 p.2) :=
  ((contDiff_const.sub (contDiff_tauCut.comp contDiff_fst)).mul (hJ.comp contDiff_snd)).add
    (contDiff_tauCut.comp contDiff_fst)

lemma contDiff_vVel {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) :
    ContDiff ℝ smTop (fun p : ℝ × ℂ => vVel1 W1 J p.1 p.2) ∧
    ContDiff ℝ smTop (fun p : ℝ × ℂ => vVel2 W2 J p.1 p.2) ∧
    ContDiff ℝ smTop (fun p : ℝ × ℂ => vVel W1 W2 J p.1 p.2) := by
  have hne : ∀ p : ℝ × ℂ, rhoT J p.1 p.2 ≠ 0 := fun p => by linarith only [(rhoT_bounds H p.1 p.2).2.1]
  have h1 : ContDiff ℝ smTop (fun p : ℝ × ℂ => vVel1 W1 J p.1 p.2) :=
    (H.hW1.comp contDiff_snd).div (contDiff_rhoT H.hJ) hne
  have h2 : ContDiff ℝ smTop (fun p : ℝ × ℂ => vVel2 W2 J p.1 p.2) :=
    (H.hW2.comp contDiff_snd).div (contDiff_rhoT H.hJ) hne
  refine ⟨h1, h2, (Complex.ofRealCLM.contDiff.comp h1).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h2))⟩

lemma contDiff_vVel_comp {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ft : E → ℝ} {fx : E → ℂ} (hft : ContDiff ℝ smTop ft) (hfx : ContDiff ℝ smTop fx) :
    ContDiff ℝ smTop (fun e => vVel1 W1 J (ft e) (fx e)) ∧
    ContDiff ℝ smTop (fun e => vVel2 W2 J (ft e) (fx e)) := by
  have htau : ContDiff ℝ smTop (fun e => tauCut (ft e)) := contDiff_tauCut.comp hft
  have hρ : ContDiff ℝ smTop (fun e => rhoT J (ft e) (fx e)) :=
    (((contDiff_const (c := (1 : ℝ))).sub htau).mul (H.hJ.comp hfx)).add htau
  have hne : ∀ e, rhoT J (ft e) (fx e) ≠ 0 := fun e => by linarith only [(rhoT_bounds H (ft e) (fx e)).2.1]
  exact ⟨(H.hW1.comp hfx).div hρ hne, (H.hW2.comp hfx).div hρ hne⟩

lemma vVel_zero_in {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (t : ℝ) {x : ℂ} (hx : x ∈ Metric.ball z (d / 4)) :
    vVel1 W1 J t x = 0 ∧ vVel2 W2 J t x = 0 ∧ vVel W1 W2 J t x = 0 := by
  obtain ⟨h1, h2⟩ := H.hzero_in x hx
  simp [vVel1, vVel2, vVel, h1, h2]

lemma vVel_zero_out {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (t : ℝ) {x : ℂ} (hx : x ∉ S) :
    vVel1 W1 J t x = 0 ∧ vVel2 W2 J t x = 0 ∧ vVel W1 W2 J t x = 0 := by
  obtain ⟨h1, h2, _⟩ := H.hzero_out x hx
  simp [vVel1, vVel2, vVel, h1, h2]

/-- Explicit spatial derivative formulas for `f(x) / rhoT J t x` for fixed `t ∈ [0, 1]`. -/
private lemma dx_div_rhoT {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    dx (fun u => f u / rhoT J t u) x =
      (dx f x * rhoT J t x - f x * ((1 - t) * dx J x)) / rhoT J t x ^ 2 := by
  have hρ_ne : rhoT J t x ≠ 0 := by linarith only [(rhoT_bounds H t x).2.1]
  have hdf : HasDerivAt (fun s : ℝ => f (x + (s : ℂ))) (dx f x) 0 :=
    (hasDerivAt_x_comp (hf.differentiable smTop_ne_zero x)).congr_deriv (dx_eq_fderiv (hf.differentiable smTop_ne_zero x)).symm
  have hdJ : HasDerivAt (fun s : ℝ => J (x + (s : ℂ))) (dx J x) 0 :=
    (hasDerivAt_x_comp (H.hJ.differentiable smTop_ne_zero x)).congr_deriv (dx_eq_fderiv (H.hJ.differentiable smTop_ne_zero x)).symm
  have hdρ : HasDerivAt (fun s : ℝ => rhoT J t (x + (s : ℂ))) ((1 - t) * dx J x) 0 := by
    have heq : (fun s : ℝ => rhoT J t (x + (s : ℂ))) = fun s : ℝ => (1 - t) * J (x + (s : ℂ)) + t :=
      funext fun s => rhoT_eq_on_Icc J ht _
    rw [heq]; exact (hdJ.const_mul (1 - t)).add_const t
  have hq := (hdf.div hdρ (by simpa using hρ_ne)).deriv
  change deriv ((fun s : ℝ => f (x + (s : ℂ))) / (fun s : ℝ => rhoT J t (x + (s : ℂ)))) 0 = _
  rw [hq]; simp only [Complex.ofReal_zero, add_zero]

private lemma dy_div_rhoT {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    dy (fun u => f u / rhoT J t u) x =
      (dy f x * rhoT J t x - f x * ((1 - t) * dy J x)) / rhoT J t x ^ 2 := by
  have hρ_ne : rhoT J t x ≠ 0 := by linarith only [(rhoT_bounds H t x).2.1]
  have hdf : HasDerivAt (fun s : ℝ => f (x + Complex.I * (s : ℂ))) (dy f x) 0 :=
    (hasDerivAt_y_comp (hf.differentiable smTop_ne_zero x)).congr_deriv (dy_eq_fderiv (hf.differentiable smTop_ne_zero x)).symm
  have hdJ : HasDerivAt (fun s : ℝ => J (x + Complex.I * (s : ℂ))) (dy J x) 0 :=
    (hasDerivAt_y_comp (H.hJ.differentiable smTop_ne_zero x)).congr_deriv (dy_eq_fderiv (H.hJ.differentiable smTop_ne_zero x)).symm
  have hdρ : HasDerivAt (fun s : ℝ => rhoT J t (x + Complex.I * (s : ℂ))) ((1 - t) * dy J x) 0 := by
    have heq : (fun s : ℝ => rhoT J t (x + Complex.I * (s : ℂ))) = fun s : ℝ => (1 - t) * J (x + Complex.I * (s : ℂ)) + t :=
      funext fun s => rhoT_eq_on_Icc J ht _
    rw [heq]; exact (hdJ.const_mul (1 - t)).add_const t
  have hq := (hdf.div hdρ (by simpa using hρ_ne)).deriv
  change deriv ((fun s : ℝ => f (x + Complex.I * (s : ℂ))) / (fun s : ℝ => rhoT J t (x + Complex.I * (s : ℂ)))) 0 = _
  rw [hq]; simp only [Complex.ofReal_zero, mul_zero, add_zero]

/-- Second spatial derivative bounds for `f(x) / rhoT J t x` for `t ∈ [0, 1]`. -/
private lemma vVel_second_deriv_bound {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℂ)
    {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f)
    (hf0 : |f x| ≤ C_W * rScale z d x * etaW z d h x)
    (hfx : |dx f x| ≤ C_W * etaW z d h x) (hfy : |dy f x| ≤ C_W * etaW z d h x)
    (hfxx : |dx (dx f) x| ≤ C_W * etaW z d h x / rScale z d x)
    (hfyx : |dy (dx f) x| ≤ C_W * etaW z d h x / rScale z d x)
    (hfxy : |dx (dy f) x| ≤ C_W * etaW z d h x / rScale z d x)
    (hfyy : |dy (dy f) x| ≤ C_W * etaW z d h x / rScale z d x) :
    let r := rScale z d x
    let η := etaW z d h x
    |dx (dx (fun u => f u / rhoT J t u)) x| ≤ 64 * C_W * η / r ∧
    |dy (dx (fun u => f u / rhoT J t u)) x| ≤ 64 * C_W * η / r ∧
    |dx (dy (fun u => f u / rhoT J t u)) x| ≤ 64 * C_W * η / r ∧
    |dy (dy (fun u => f u / rhoT J t u)) x| ≤ 64 * C_W * η / r := by
  dsimp only
  set r := rScale z d x
  set η := etaW z d h x
  have hr_pos : 0 < r := rScale_pos H.hd x
  have hη_pos : 0 < η := etaW_pos H.hd H.hh x
  have hCW_pos : 0 < C_W := by linarith only [H.hCW]
  have hsm : (C_W + C_J) * η ≤ 1 / 10 ^ 5 := small_CW_eta H x
  have hCje : C_J * η ≤ 1 / 10 ^ 5 := by nlinarith only [hsm, hCW_pos, hη_pos]
  have hCWη_nn : 0 ≤ C_W * η := mul_nonneg hCW_pos.le hη_pos.le
  have hρb := rhoT_bounds H t x
  have hρ_lo : 1 / 2 ≤ rhoT J t x := hρb.2.1
  have hρ_hi : rhoT J t x ≤ 3 / 2 := hρb.2.2
  have hρ_pos : 0 < rhoT J t x := by linarith only [hρ_lo]
  have h1mt : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hJ := H.hJ_bd x
  have hinv_le : (rhoT J t x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hρ_pos (by norm_num)]; linarith only [hρ_lo]
  have hinv3_le : (rhoT J t x ^ 3)⁻¹ ≤ 8 := by
    rw [← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hinv_le 3).trans (by norm_num)
  have hρ_eq : rhoT J t = fun u => (1 - t) * J u + t := funext fun u => rhoT_eq_on_Icc J ht u
  have hρ_cd : ContDiff ℝ smTop (rhoT J t) := by
    rw [hρ_eq]; exact ((contDiff_const (c := 1 - t)).mul H.hJ).add (contDiff_const (c := t))
  have hdx_f_eq : dx (fun u => f u / rhoT J t u) =
      fun u => (dx f u * rhoT J t u - f u * ((1 - t) * dx J u)) / rhoT J t u ^ 2 :=
    funext fun u => dx_div_rhoT H hf ht u
  have hdy_f_eq : dy (fun u => f u / rhoT J t u) =
      fun u => (dy f u * rhoT J t u - f u * ((1 - t) * dy J u)) / rhoT J t u ^ 2 :=
    funext fun u => dy_div_rhoT H hf ht u
  have hdxρ : dx (rhoT J t) x = (1 - t) * dx J x := by
    rw [hρ_eq]; dsimp only [dx]
    have hdJ : HasDerivAt (fun s : ℝ => J (x + (s : ℂ))) (dx J x) 0 :=
      (hasDerivAt_x_comp (H.hJ.differentiable smTop_ne_zero x)).congr_deriv (dx_eq_fderiv (H.hJ.differentiable smTop_ne_zero x)).symm
    exact ((hdJ.const_mul (1 - t)).add_const t).deriv
  have hdyρ : dy (rhoT J t) x = (1 - t) * dy J x := by
    rw [hρ_eq]; dsimp only [dy]
    have hdJ : HasDerivAt (fun s : ℝ => J (x + Complex.I * (s : ℂ))) (dy J x) 0 :=
      (hasDerivAt_y_comp (H.hJ.differentiable smTop_ne_zero x)).congr_deriv (dy_eq_fderiv (H.hJ.differentiable smTop_ne_zero x)).symm
    exact ((hdJ.const_mul (1 - t)).add_const t).deriv
  have hquot : ∀ {g : ℂ → ℝ} (hg : ContDiff ℝ smTop g),
      |g x| ≤ 4 * C_W * η → |dx g x| ≤ 4 * C_W * η / r → |dy g x| ≤ 4 * C_W * η / r →
      |dx (fun u => g u / rhoT J t u ^ 2) x| ≤ 64 * C_W * η / r ∧
      |dy (fun u => g u / rhoT J t u ^ 2) x| ≤ 64 * C_W * η / r := fun {g} hg hg0 hgx hgy => by
    have hdx_q : dx (fun u => g u / rhoT J t u ^ 2) x =
        (dx g x * rhoT J t x - 2 * g x * ((1 - t) * dx J x)) / rhoT J t x ^ 3 := by
      have hdg : HasDerivAt (fun s : ℝ => g (x + (s : ℂ))) (dx g x) 0 :=
        (hasDerivAt_x_comp (hg.differentiable smTop_ne_zero x)).congr_deriv (dx_eq_fderiv (hg.differentiable smTop_ne_zero x)).symm
      have hdJ : HasDerivAt (fun s : ℝ => J (x + (s : ℂ))) (dx J x) 0 :=
        (hasDerivAt_x_comp (H.hJ.differentiable smTop_ne_zero x)).congr_deriv (dx_eq_fderiv (H.hJ.differentiable smTop_ne_zero x)).symm
      have hdρ : HasDerivAt (fun s : ℝ => rhoT J t (x + (s : ℂ))) ((1 - t) * dx J x) 0 := by
        have heq : (fun s : ℝ => rhoT J t (x + (s : ℂ))) = fun s : ℝ => (1 - t) * J (x + (s : ℂ)) + t :=
          funext fun s => rhoT_eq_on_Icc J ht _
        rw [heq]; exact (hdJ.const_mul (1 - t)).add_const t
      have hdρ2 : HasDerivAt (fun s : ℝ => rhoT J t (x + (s : ℂ)) ^ 2) (2 * rhoT J t x * ((1 - t) * dx J x)) 0 := by
        exact ((hdρ.mul hdρ).congr_of_eventuallyEq (Eventually.of_forall fun s => sq _)).congr_deriv
          (by simp only [Complex.ofReal_zero, add_zero]; ring)
      have hq := (hdg.div hdρ2 (by simpa [Complex.ofReal_zero, add_zero] using pow_ne_zero 2 hρ_pos.ne')).deriv
      have hq' : dx (fun u => g u / rhoT J t u ^ 2) x =
          (dx g x * rhoT J t x ^ 2 - g x * (2 * rhoT J t x * ((1 - t) * dx J x))) / (rhoT J t x ^ 2) ^ 2 := by
        change deriv ((fun s : ℝ => g (x + (s : ℂ))) / (fun s : ℝ => rhoT J t (x + (s : ℂ)) ^ 2)) 0 = _
        rw [hq]; simp only [Complex.ofReal_zero, add_zero]
      rw [hq']; field_simp [hρ_pos.ne']
    have hdy_q : dy (fun u => g u / rhoT J t u ^ 2) x =
        (dy g x * rhoT J t x - 2 * g x * ((1 - t) * dy J x)) / rhoT J t x ^ 3 := by
      have hdg : HasDerivAt (fun s : ℝ => g (x + Complex.I * (s : ℂ))) (dy g x) 0 :=
        (hasDerivAt_y_comp (hg.differentiable smTop_ne_zero x)).congr_deriv (dy_eq_fderiv (hg.differentiable smTop_ne_zero x)).symm
      have hdJ : HasDerivAt (fun s : ℝ => J (x + Complex.I * (s : ℂ))) (dy J x) 0 :=
        (hasDerivAt_y_comp (H.hJ.differentiable smTop_ne_zero x)).congr_deriv (dy_eq_fderiv (H.hJ.differentiable smTop_ne_zero x)).symm
      have hdρ : HasDerivAt (fun s : ℝ => rhoT J t (x + Complex.I * (s : ℂ))) ((1 - t) * dy J x) 0 := by
        have heq : (fun s : ℝ => rhoT J t (x + Complex.I * (s : ℂ))) = fun s : ℝ => (1 - t) * J (x + Complex.I * (s : ℂ)) + t :=
          funext fun s => rhoT_eq_on_Icc J ht _
        rw [heq]; exact (hdJ.const_mul (1 - t)).add_const t
      have hdρ2 : HasDerivAt (fun s : ℝ => rhoT J t (x + Complex.I * (s : ℂ)) ^ 2) (2 * rhoT J t x * ((1 - t) * dy J x)) 0 := by
        exact ((hdρ.mul hdρ).congr_of_eventuallyEq (Eventually.of_forall fun s => sq _)).congr_deriv
          (by simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring)
      have hq := (hdg.div hdρ2 (by simpa [Complex.ofReal_zero, mul_zero, add_zero] using pow_ne_zero 2 hρ_pos.ne')).deriv
      have hq' : dy (fun u => g u / rhoT J t u ^ 2) x =
          (dy g x * rhoT J t x ^ 2 - g x * (2 * rhoT J t x * ((1 - t) * dy J x))) / (rhoT J t x ^ 2) ^ 2 := by
        change deriv ((fun s : ℝ => g (x + Complex.I * (s : ℂ))) / (fun s : ℝ => rhoT J t (x + Complex.I * (s : ℂ)) ^ 2)) 0 = _
        rw [hq]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rw [hq']; field_simp [hρ_pos.ne']
    have hbd_step : ∀ {dg dj : ℝ}, |dg| ≤ 4 * C_W * η / r → |dj| ≤ C_J * η / r →
        |(dg * rhoT J t x - 2 * g x * ((1 - t) * dj)) / rhoT J t x ^ 3| ≤ 64 * C_W * η / r := fun {dg dj} hdg hdj => by
      rw [abs_div, abs_of_pos (pow_pos hρ_pos 3), div_eq_mul_inv]
      have ht1 : |dg * rhoT J t x| ≤ 6 * C_W * η / r := by
        rw [abs_mul, abs_of_pos hρ_pos]
        calc |dg| * rhoT J t x ≤ (4 * C_W * η / r) * (3 / 2) := mul_le_mul hdg hρ_hi hρ_pos.le (by positivity)
          _ = 6 * C_W * η / r := by ring
      have ht2 : |2 * g x * ((1 - t) * dj)| ≤ 8 * C_W * C_J * η ^ 2 / r := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hd1 : |1 - t| * |dj| ≤ C_J * η / r := (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hdj
        calc 2 * |g x| * (|1 - t| * |dj|) ≤ (2 * (4 * C_W * η)) * (C_J * η / r) :=
              mul_le_mul (by linarith only [hg0]) hd1 (by positivity) (by positivity)
          _ = 8 * C_W * C_J * η ^ 2 / r := by ring
      have ht2' : 8 * C_W * C_J * η ^ 2 / r ≤ C_W * η / r := by
        refine div_le_div_of_nonneg_right ?_ hr_pos.le
        calc 8 * C_W * C_J * η ^ 2 = 8 * ((C_W * η) * (C_J * η)) := by ring
          _ ≤ 8 * ((C_W * η) * (1 / 10 ^ 5)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCje hCWη_nn) (by norm_num)
          _ ≤ C_W * η := by linarith only [hCWη_nn]
      have hnum : |dg * rhoT J t x - 2 * g x * ((1 - t) * dj)| ≤ 8 * C_W * η / r := by
        have hsum8 : 6 * C_W * η / r + C_W * η / r ≤ 8 * C_W * η / r := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hCWη_nn]) hr_pos.le
        calc _ ≤ |dg * rhoT J t x| + |2 * g x * ((1 - t) * dj)| := abs_sub _ _
          _ ≤ 8 * C_W * η / r := by linarith only [ht1, ht2, ht2', hsum8]
      calc _ ≤ (8 * C_W * η / r) * 8 := mul_le_mul hnum hinv3_le (by positivity) (by positivity)
        _ = 64 * C_W * η / r := by ring
    exact ⟨by rw [hdx_q]; exact hbd_step hgx hJ.2.1, by rw [hdy_q]; exact hbd_step hgy hJ.2.2.1⟩
  have hnum_bd : ∀ {df dj : ℂ → ℝ} (hdf : ContDiff ℝ smTop df) (hdj : ContDiff ℝ smTop dj),
      |df x| ≤ C_W * η → |dx df x| ≤ C_W * η / r → |dy df x| ≤ C_W * η / r →
      |dj x| ≤ C_J * η / r → |dx dj x| ≤ C_J * η / r ^ 2 → |dy dj x| ≤ C_J * η / r ^ 2 →
      let g := fun u => df u * rhoT J t u - f u * ((1 - t) * dj u)
      ContDiff ℝ smTop g ∧ |g x| ≤ 4 * C_W * η ∧ |dx g x| ≤ 4 * C_W * η / r ∧ |dy g x| ≤ 4 * C_W * η / r :=
    fun {df dj} hdf hdj hdf0 hdfx hdfy hdj0 hdjx hdjy => by
      dsimp only
      have h1mt_dj : ContDiff ℝ smTop (fun u => (1 - t) * dj u) := (contDiff_const (c := 1 - t)).mul hdj
      have hterm2_cd : ContDiff ℝ smTop (fun u => f u * ((1 - t) * dj u)) := hf.mul h1mt_dj
      have hg_cd : ContDiff ℝ smTop (fun u => df u * rhoT J t u - f u * ((1 - t) * dj u)) :=
        (hdf.mul hρ_cd).sub hterm2_cd
      have hg0 : |df x * rhoT J t x - f x * ((1 - t) * dj x)| ≤ 4 * C_W * η := by
        have ht1 : |df x * rhoT J t x| ≤ (3 / 2) * C_W * η := by
          rw [abs_mul, abs_of_pos hρ_pos]
          calc |df x| * rhoT J t x ≤ (C_W * η) * (3 / 2) := mul_le_mul hdf0 hρ_hi hρ_pos.le (by positivity)
            _ = (3 / 2) * C_W * η := by ring
        have ht2 : |f x * ((1 - t) * dj x)| ≤ C_W * C_J * η ^ 2 := by
          rw [abs_mul, abs_mul]
          have hd1 : |1 - t| * |dj x| ≤ C_J * η / r := (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hdj0
          calc |f x| * (|1 - t| * |dj x|) ≤ (C_W * r * η) * (C_J * η / r) := mul_le_mul hf0 hd1 (by positivity) (by positivity)
            _ = C_W * C_J * η ^ 2 := by field_simp [hr_pos.ne']
        have ht2' : C_W * C_J * η ^ 2 ≤ C_W * η := by
          calc C_W * C_J * η ^ 2 = (C_W * η) * (C_J * η) := by ring
            _ ≤ (C_W * η) * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left hCje hCWη_nn
            _ ≤ C_W * η := by linarith only [hCWη_nn]
        calc _ ≤ |df x * rhoT J t x| + |f x * ((1 - t) * dj x)| := abs_sub _ _
          _ ≤ 4 * C_W * η := by linarith only [ht1, ht2, ht2', show (0 : ℝ) ≤ C_W * η by positivity]
      have hstep_d : ∀ (d_df d_f d_dj d_J : ℝ),
          |d_df| ≤ C_W * η / r → |d_f| ≤ C_W * η → |d_dj| ≤ C_J * η / r ^ 2 → |d_J| ≤ C_J * η / r →
          |(d_df * rhoT J t x + df x * ((1 - t) * d_J)) - (d_f * ((1 - t) * dj x) + f x * ((1 - t) * d_dj))| ≤
            4 * C_W * η / r := fun d_df d_f d_dj d_J hddf hddf1 hddj hdJ => by
        have ht1 : |d_df * rhoT J t x| ≤ (3 / 2) * C_W * η / r := by
          rw [abs_mul, abs_of_pos hρ_pos]
          calc |d_df| * rhoT J t x ≤ (C_W * η / r) * (3 / 2) := mul_le_mul hddf hρ_hi hρ_pos.le (by positivity)
            _ = (3 / 2) * C_W * η / r := by ring
        have ht2 : |df x * ((1 - t) * d_J)| ≤ C_W * C_J * η ^ 2 / r := by
          rw [abs_mul, abs_mul]
          have hd1 : |1 - t| * |d_J| ≤ C_J * η / r := (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hdJ
          calc _ ≤ (C_W * η) * (C_J * η / r) := mul_le_mul hdf0 hd1 (by positivity) (by positivity)
            _ = C_W * C_J * η ^ 2 / r := by ring
        have ht3 : |d_f * ((1 - t) * dj x)| ≤ C_W * C_J * η ^ 2 / r := by
          rw [abs_mul, abs_mul]
          have hd1 : |1 - t| * |dj x| ≤ C_J * η / r := (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hdj0
          calc _ ≤ (C_W * η) * (C_J * η / r) := mul_le_mul hddf1 hd1 (by positivity) (by positivity)
            _ = C_W * C_J * η ^ 2 / r := by ring
        have ht4 : |f x * ((1 - t) * d_dj)| ≤ C_W * C_J * η ^ 2 / r := by
          rw [abs_mul, abs_mul]
          have hd1 : |1 - t| * |d_dj| ≤ C_J * η / r ^ 2 := (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hddj
          calc _ ≤ (C_W * r * η) * (C_J * η / r ^ 2) := mul_le_mul hf0 hd1 (by positivity) (by positivity)
            _ = C_W * C_J * η ^ 2 / r := by field_simp [hr_pos.ne']
        have hq : C_W * C_J * η ^ 2 / r ≤ (1 / 2) * C_W * η / r := by
          refine div_le_div_of_nonneg_right ?_ hr_pos.le
          calc C_W * C_J * η ^ 2 = (C_W * η) * (C_J * η) := by ring
            _ ≤ (C_W * η) * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left hCje hCWη_nn
            _ ≤ (1 / 2) * C_W * η := by linarith only [hCWη_nn]
        have hsum4 : (3 / 2) * C_W * η / r + 3 * ((1 / 2) * C_W * η / r) ≤ 4 * C_W * η / r := by
          rw [show 3 * ((1 / 2) * C_W * η / r) = (3 / 2) * C_W * η / r by ring, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith only [hCWη_nn]) hr_pos.le
        calc _ ≤ |d_df * rhoT J t x + df x * ((1 - t) * d_J)| + |d_f * ((1 - t) * dj x) + f x * ((1 - t) * d_dj)| := abs_sub _ _
          _ ≤ (|d_df * rhoT J t x| + |df x * ((1 - t) * d_J)|) + (|d_f * ((1 - t) * dj x)| + |f x * ((1 - t) * d_dj)|) := by
              exact add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ 4 * C_W * η / r := by linarith only [ht1, ht2, ht3, ht4, hq, hsum4]
      have hdx_g : dx (fun u => df u * rhoT J t u - f u * ((1 - t) * dj u)) x =
          (dx df x * rhoT J t x + df x * ((1 - t) * dx J x)) - (dx f x * ((1 - t) * dj x) + f x * ((1 - t) * dx dj x)) := by
        have heq : (fun u => df u * rhoT J t u - f u * ((1 - t) * dj u)) =
            fun u => df u * rhoT J t u + (-1) * (f u * ((1 - t) * dj u)) := funext fun u => by ring
        rw [heq, congrFun (dx_add_eq (hdf.mul hρ_cd) ((contDiff_const (c := (-1 : ℝ))).mul hterm2_cd)) x,
            congrFun (dx_const_mul_eq (-1) hterm2_cd) x,
            congrFun (dx_mul_eq hdf hρ_cd) x, congrFun (dx_mul_eq hf h1mt_dj) x,
            congrFun (dx_const_mul_eq (1 - t) hdj) x, hdxρ]; ring
      have hdy_g : dy (fun u => df u * rhoT J t u - f u * ((1 - t) * dj u)) x =
          (dy df x * rhoT J t x + df x * ((1 - t) * dy J x)) - (dy f x * ((1 - t) * dj x) + f x * ((1 - t) * dy dj x)) := by
        have heq : (fun u => df u * rhoT J t u - f u * ((1 - t) * dj u)) =
            fun u => df u * rhoT J t u + (-1) * (f u * ((1 - t) * dj u)) := funext fun u => by ring
        rw [heq, congrFun (dy_add_eq (hdf.mul hρ_cd) ((contDiff_const (c := (-1 : ℝ))).mul hterm2_cd)) x,
            congrFun (dy_const_mul_eq (-1) hterm2_cd) x,
            congrFun (dy_mul_eq hdf hρ_cd) x, congrFun (dy_mul_eq hf h1mt_dj) x,
            congrFun (dy_const_mul_eq (1 - t) hdj) x, hdyρ]; ring
      exact ⟨hg_cd, hg0, by rw [hdx_g]; exact hstep_d _ _ _ _ hdfx hfx hdjx hJ.2.1,
        by rw [hdy_g]; exact hstep_d _ _ _ _ hdfy hfy hdjy hJ.2.2.1⟩
  obtain ⟨hg1_cd, hg1_0, hg1_x, hg1_y⟩ := hnum_bd (contDiff_dx hf) (contDiff_dx H.hJ) hfx hfxx hfyx hJ.2.1 hJ.2.2.2.1 hJ.2.2.2.2.2.1
  obtain ⟨hg2_cd, hg2_0, hg2_x, hg2_y⟩ := hnum_bd (contDiff_dy hf) (contDiff_dy H.hJ) hfy hfxy hfyy hJ.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.2
  obtain ⟨hq1x, hq1y⟩ := hquot hg1_cd hg1_0 hg1_x hg1_y
  obtain ⟨hq2x, hq2y⟩ := hquot hg2_cd hg2_0 hg2_x hg2_y
  rw [hdx_f_eq, hdy_f_eq]
  exact ⟨hq1x, hq1y, hq2x, hq2y⟩

/-- Pointwise values, first derivatives, `DV - DW`, and second derivatives of `V = (vVel1, vVel2)`
    for `t ∈ [0, 1]`. -/
lemma vVel_deriv_bounds {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℂ) :
    let r := rScale z d x
    let η := etaW z d h x
    (|vVel1 W1 J t x| ≤ 2 * C_W * r * η ∧ |vVel2 W2 J t x| ≤ 2 * C_W * r * η ∧ ‖vVel W1 W2 J t x‖ ≤ 4 * C_W * r * η) ∧
    (|dx (vVel1 W1 J t) x| ≤ 8 * C_W * η ∧ |dy (vVel1 W1 J t) x| ≤ 8 * C_W * η ∧
     |dx (vVel2 W2 J t) x| ≤ 8 * C_W * η ∧ |dy (vVel2 W2 J t) x| ≤ 8 * C_W * η) ∧
    (|dx (vVel1 W1 J t) x - dx W1 x| ≤ 16 * C_W * C_J * η ^ 2 ∧
     |dy (vVel1 W1 J t) x - dy W1 x| ≤ 16 * C_W * C_J * η ^ 2 ∧
     |dx (vVel2 W2 J t) x - dx W2 x| ≤ 16 * C_W * C_J * η ^ 2 ∧
     |dy (vVel2 W2 J t) x - dy W2 x| ≤ 16 * C_W * C_J * η ^ 2) ∧
    (|dx (dx (vVel1 W1 J t)) x| ≤ 64 * C_W * η / r ∧ |dy (dx (vVel1 W1 J t)) x| ≤ 64 * C_W * η / r ∧
     |dx (dy (vVel1 W1 J t)) x| ≤ 64 * C_W * η / r ∧ |dy (dy (vVel1 W1 J t)) x| ≤ 64 * C_W * η / r ∧
     |dx (dx (vVel2 W2 J t)) x| ≤ 64 * C_W * η / r ∧ |dy (dx (vVel2 W2 J t)) x| ≤ 64 * C_W * η / r ∧
     |dx (dy (vVel2 W2 J t)) x| ≤ 64 * C_W * η / r ∧ |dy (dy (vVel2 W2 J t)) x| ≤ 64 * C_W * η / r) := by
  dsimp only
  set r := rScale z d x
  set η := etaW z d h x
  have hr_pos : 0 < r := rScale_pos H.hd x
  have hη_pos : 0 < η := etaW_pos H.hd H.hh x
  have hCW_pos : 0 < C_W := by linarith only [H.hCW]
  have hCJ_pos : 0 < C_J := by linarith only [H.hCJ]
  have hsm : (C_W + C_J) * η ≤ 1 / 10 ^ 5 := small_CW_eta H x
  have hCje : C_J * η ≤ 1 / 10 ^ 5 := by nlinarith only [hsm, hCW_pos, hη_pos]
  have hCWη_nn : 0 ≤ C_W * η := mul_nonneg hCW_pos.le hη_pos.le
  have hρb := rhoT_bounds H t x
  have hρ_lo : 1 / 2 ≤ rhoT J t x := hρb.2.1
  have hρ_hi : rhoT J t x ≤ 3 / 2 := hρb.2.2
  have hρ_pos : 0 < rhoT J t x := by linarith only [hρ_lo]
  have h1mt : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hW := H.hW_bd x
  have hJ := H.hJ_bd x
  have hinv_le : (rhoT J t x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hρ_pos (by norm_num)]; linarith only [hρ_lo]
  have hinv2_le : (rhoT J t x ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hinv_le 2).trans (by norm_num)
  have hv_val : ∀ {f : ℂ → ℝ}, |f x| ≤ C_W * r * η → |f x / rhoT J t x| ≤ 2 * C_W * r * η := fun {f} hf => by
    rw [abs_div, abs_of_pos hρ_pos, div_eq_mul_inv]
    calc |f x| * (rhoT J t x)⁻¹ ≤ (C_W * r * η) * 2 := mul_le_mul hf hinv_le (by positivity) (by positivity)
      _ = 2 * C_W * r * η := by ring
  have hv1 : |vVel1 W1 J t x| ≤ 2 * C_W * r * η := hv_val hW.1
  have hv2 : |vVel2 W2 J t x| ≤ 2 * C_W * r * η := hv_val hW.2.1
  have hv_norm : ‖vVel W1 W2 J t x‖ ≤ 4 * C_W * r * η := by
    dsimp [vVel]
    calc ‖(vVel1 W1 J t x : ℂ) + Complex.I * (vVel2 W2 J t x : ℂ)‖
        ≤ ‖(vVel1 W1 J t x : ℂ)‖ + ‖Complex.I * (vVel2 W2 J t x : ℂ)‖ := norm_add_le _ _
      _ = |vVel1 W1 J t x| + |vVel2 W2 J t x| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 4 * C_W * r * η := by linarith only [hv1, hv2]
  have h1st : ∀ {a b dj : ℝ}, |a| ≤ C_W * r * η → |b| ≤ C_W * η → |dj| ≤ C_J * η / r →
      |(b * rhoT J t x - a * ((1 - t) * dj)) / rhoT J t x ^ 2| ≤ 8 * C_W * η ∧
      |(b * rhoT J t x - a * ((1 - t) * dj)) / rhoT J t x ^ 2 - b| ≤ 16 * C_W * C_J * η ^ 2 := fun {a b dj} ha hb hdj => by
    have h1 : |b * rhoT J t x| ≤ (3 / 2) * C_W * η := by
      rw [abs_mul, abs_of_pos hρ_pos]
      calc |b| * rhoT J t x ≤ (C_W * η) * (3 / 2) := mul_le_mul hb hρ_hi hρ_pos.le (by positivity)
        _ = (3 / 2) * C_W * η := by ring
    have h2 : |a * ((1 - t) * dj)| ≤ C_W * C_J * η ^ 2 := by
      rw [abs_mul, abs_mul]
      have hd1 : |1 - t| * |dj| ≤ C_J * η / r := (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hdj
      calc |a| * (|1 - t| * |dj|) ≤ (C_W * r * η) * (C_J * η / r) := mul_le_mul ha hd1 (by positivity) (by positivity)
        _ = C_W * C_J * η ^ 2 := by field_simp [hr_pos.ne']
    have h3 : C_W * C_J * η ^ 2 ≤ (1 / 2) * C_W * η := by
      calc C_W * C_J * η ^ 2 = (C_W * η) * (C_J * η) := by ring
        _ ≤ (C_W * η) * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left hCje hCWη_nn
        _ ≤ (1 / 2) * C_W * η := by linarith only [hCWη_nn]
    constructor
    · rw [abs_div, abs_of_pos (pow_pos hρ_pos 2), div_eq_mul_inv]
      have hnum : |b * rhoT J t x - a * ((1 - t) * dj)| ≤ 2 * C_W * η := by
        calc _ ≤ |b * rhoT J t x| + |a * ((1 - t) * dj)| := abs_sub _ _
          _ ≤ 2 * C_W * η := by linarith only [h1, h2, h3]
      calc _ ≤ (2 * C_W * η) * 4 := mul_le_mul hnum hinv2_le (by positivity) (by positivity)
        _ = 8 * C_W * η := by ring
    · have hsub_eq : (b * rhoT J t x - a * ((1 - t) * dj)) / rhoT J t x ^ 2 - b =
          (b * (1 - rhoT J t x) * rhoT J t x - a * ((1 - t) * dj)) / rhoT J t x ^ 2 := by
        field_simp [hρ_pos.ne']; ring
      rw [hsub_eq, abs_div, abs_of_pos (pow_pos hρ_pos 2), div_eq_mul_inv]
      have hρ1_sharp : |1 - rhoT J t x| ≤ C_J * η := by
        rw [rhoT_eq_on_Icc J ht, show 1 - ((1 - t) * J x + t) = -(1 - t) * (J x - 1) by ring, abs_mul, abs_neg]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1mt).trans hJ.1
      have hterm1' : |b * (1 - rhoT J t x) * rhoT J t x| ≤ (3 / 2) * C_W * C_J * η ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hρ_pos]
        have hm := mul_le_mul hb hρ1_sharp (abs_nonneg _) (by positivity)
        calc |b| * |1 - rhoT J t x| * rhoT J t x ≤ (C_W * η * (C_J * η)) * (3 / 2) :=
              mul_le_mul hm hρ_hi hρ_pos.le (by positivity)
          _ = (3 / 2) * C_W * C_J * η ^ 2 := by ring
      have hnum' : |b * (1 - rhoT J t x) * rhoT J t x - a * ((1 - t) * dj)| ≤ 4 * C_W * C_J * η ^ 2 := by
        calc _ ≤ |b * (1 - rhoT J t x) * rhoT J t x| + |a * ((1 - t) * dj)| := abs_sub _ _
          _ ≤ 4 * C_W * C_J * η ^ 2 := by linarith only [hterm1', h2, show (0 : ℝ) ≤ C_W * C_J * η ^ 2 by positivity]
      calc _ ≤ (4 * C_W * C_J * η ^ 2) * 4 := mul_le_mul hnum' hinv2_le (by positivity) (by positivity)
        _ = 16 * C_W * C_J * η ^ 2 := by ring
  have h1x := h1st hW.1 hW.2.2.1 hJ.2.1
  have h1y := h1st hW.1 hW.2.2.2.1 hJ.2.2.1
  have h2x := h1st hW.2.1 hW.2.2.2.2.1 hJ.2.1
  have h2y := h1st hW.2.1 hW.2.2.2.2.2.1 hJ.2.2.1
  have h2v1 := vVel_second_deriv_bound H ht x H.hW1 hW.1 hW.2.2.1 hW.2.2.2.1
    hW.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.1
  have h2v2 := vVel_second_deriv_bound H ht x H.hW2 hW.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1
    hW.2.2.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨hv1, hv2, hv_norm⟩,
    ⟨by rw [show vVel1 W1 J t = fun u => W1 u / rhoT J t u from rfl, dx_div_rhoT H H.hW1 ht x]; exact h1x.1,
     by rw [show vVel1 W1 J t = fun u => W1 u / rhoT J t u from rfl, dy_div_rhoT H H.hW1 ht x]; exact h1y.1,
     by rw [show vVel2 W2 J t = fun u => W2 u / rhoT J t u from rfl, dx_div_rhoT H H.hW2 ht x]; exact h2x.1,
     by rw [show vVel2 W2 J t = fun u => W2 u / rhoT J t u from rfl, dy_div_rhoT H H.hW2 ht x]; exact h2y.1⟩,
    ⟨by rw [show vVel1 W1 J t = fun u => W1 u / rhoT J t u from rfl, dx_div_rhoT H H.hW1 ht x]; exact h1x.2,
     by rw [show vVel1 W1 J t = fun u => W1 u / rhoT J t u from rfl, dy_div_rhoT H H.hW1 ht x]; exact h1y.2,
     by rw [show vVel2 W2 J t = fun u => W2 u / rhoT J t u from rfl, dx_div_rhoT H H.hW2 ht x]; exact h2x.2,
     by rw [show vVel2 W2 J t = fun u => W2 u / rhoT J t u from rfl, dy_div_rhoT H H.hW2 ht x]; exact h2y.2⟩,
    ⟨h2v1.1, h2v1.2.1, h2v1.2.2.1, h2v1.2.2.2, h2v2.1, h2v2.2.1, h2v2.2.2.1, h2v2.2.2.2⟩⟩

/-- Segment Mean Value Theorem on `ℂ`: if `|dx f y|, |dy f y| ≤ M` on the segment `[x₁, x₂]`,
    then `|f x₂ - f x₁| ≤ 2 * M * ‖x₂ - x₁‖`. -/
lemma segment_mvt_real {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f) {x₁ x₂ : ℂ} {M : ℝ} (_hM : 0 ≤ M)
    (hgrad : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let y := x₁ + (s : ℂ) * (x₂ - x₁)
      |dx f y| ≤ M ∧ |dy f y| ≤ M) :
    |f x₂ - f x₁| ≤ 2 * M * ‖x₂ - x₁‖ := by
  let g : ℝ → ℝ := fun s => f (x₁ + (s : ℂ) * (x₂ - x₁))
  let g' : ℝ → ℝ := fun s =>
    (x₂.re - x₁.re) * dx f (x₁ + (s : ℂ) * (x₂ - x₁)) +
    (x₂.im - x₁.im) * dy f (x₁ + (s : ℂ) * (x₂ - x₁))
  have hder : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s _ => by
    have hline : HasDerivAt (fun t : ℝ => x₁ + (t : ℂ) * (x₂ - x₁)) (x₂ - x₁) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (x₂ - x₁)).const_add x₁
    have hcomp := (hf.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline
    refine hcomp.congr_deriv ?_
    rw [clm_complex_real_eq (fderiv ℝ f _)]
    simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Complex.sub_re, Complex.sub_im, ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _),
      ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]; dsimp [g']; ring
  have hcont : Continuous g' :=
    (continuous_const.mul ((contDiff_dx hf).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).add
      (continuous_const.mul ((contDiff_dy hf).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable 0 1)
  have hg10 : g 1 - g 0 = f x₂ - f x₁ := by dsimp [g]; simp
  rw [← hg10, ← hftc]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖g' s‖ ≤ 2 * M * ‖x₂ - x₁‖ := fun s hs => by
    rw [Real.norm_eq_abs]
    obtain ⟨hx, hy⟩ := hgrad s ⟨hs.1.le, hs.2⟩
    have hre : |x₂.re - x₁.re| ≤ ‖x₂ - x₁‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (x₂ - x₁)
    have him : |x₂.im - x₁.im| ≤ ‖x₂ - x₁‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm (x₂ - x₁)
    dsimp [g']
    calc |(x₂.re - x₁.re) * dx f _ + (x₂.im - x₁.im) * dy f _|
        ≤ |(x₂.re - x₁.re) * dx f _| + |(x₂.im - x₁.im) * dy f _| := abs_add_le _ _
      _ = |x₂.re - x₁.re| * |dx f _| + |x₂.im - x₁.im| * |dy f _| := by rw [abs_mul, abs_mul]
      _ ≤ ‖x₂ - x₁‖ * M + ‖x₂ - x₁‖ * M := by
          exact add_le_add (mul_le_mul hre hx (abs_nonneg _) (norm_nonneg _)) (mul_le_mul him hy (abs_nonneg _) (norm_nonneg _))
      _ = 2 * M * ‖x₂ - x₁‖ := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2 * M * ‖x₂ - x₁‖)
    (fun s hs => hbd s (by rwa [Set.uIoc_of_le zero_le_one] at hs))
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
  exact hnorm

/-- Localized scale comparison on a ball of radius `rScale z d x / 2`. -/
lemma rScale_etaW_near {z : ℂ} {d h : ℝ} (hd : 0 < d) (hh : 0 < h) {x y : ℂ}
    (hxy : ‖y - x‖ ≤ rScale z d x / 2) :
    rScale z d x / 2 ≤ rScale z d y ∧ rScale z d y ≤ 2 * rScale z d x ∧
    etaW z d h y ≤ 4 * etaW z d h x ∧ etaW z d h y / rScale z d y ≤ 8 * etaW z d h x / rScale z d x := by
  have hr_pos : 0 < rScale z d x := rScale_pos hd x
  have htri1 : ‖x - z‖ ≤ ‖y - z‖ + ‖y - x‖ := by
    calc ‖x - z‖ = ‖(y - z) - (y - x)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have htri2 : ‖y - z‖ ≤ ‖x - z‖ + ‖y - x‖ := by
    calc ‖y - z‖ = ‖(x - z) + (y - x)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  have hlo : rScale z d x / 2 ≤ rScale z d y := by dsimp [rScale] at hxy ⊢; linarith only [htri1, hxy, hd]
  have hhi : rScale z d y ≤ 2 * rScale z d x := by
    dsimp [rScale] at hxy ⊢; linarith only [htri2, hxy, hd, norm_nonneg (x - z)]
  have hry_pos : 0 < rScale z d y := rScale_pos hd y
  have hηx_pos : 0 < etaW z d h x := etaW_pos hd hh x
  have heta : etaW z d h y ≤ 4 * etaW z d h x := by
    dsimp [etaW, rScale] at hlo ⊢
    have hsq : (d + ‖x - z‖) ^ 2 / 4 ≤ (d + ‖y - z‖) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlo 2; linarith only [this]
    rw [show 4 * (1 / (h * (d + ‖x - z‖) ^ 2)) = 1 / (h * ((d + ‖x - z‖) ^ 2 / 4)) by
      field_simp [hh.ne', hr_pos.ne']]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq hh.le)
  have hetar : etaW z d h y / rScale z d y ≤ 8 * etaW z d h x / rScale z d x := by
    calc etaW z d h y / rScale z d y ≤ (4 * etaW z d h x) / (rScale z d x / 2) :=
          div_le_div₀ (by positivity) heta (half_pos hr_pos) hlo
      _ = 8 * etaW z d h x / rScale z d x := by field_simp [hr_pos.ne']; ring
  exact ⟨hlo, hhi, heta, hetar⟩

/-- Localized Lipschitz bounds on `V` and its first spatial derivatives inside `closedBall x (r(x) / 2)`. -/
lemma vVel_local_lipschitz {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x x₁ x₂ : ℂ} (h₁ : ‖x₁ - x‖ ≤ rScale z d x / 2) (h₂ : ‖x₂ - x‖ ≤ rScale z d x / 2) :
    let r := rScale z d x
    let η := etaW z d h x
    (|vVel1 W1 J t x₂ - vVel1 W1 J t x₁| ≤ 64 * C_W * η * ‖x₂ - x₁‖ ∧
     |vVel2 W2 J t x₂ - vVel2 W2 J t x₁| ≤ 64 * C_W * η * ‖x₂ - x₁‖ ∧
     ‖vVel W1 W2 J t x₂ - vVel W1 W2 J t x₁‖ ≤ 128 * C_W * η * ‖x₂ - x₁‖) ∧
    (|dx (vVel1 W1 J t) x₂ - dx (vVel1 W1 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖ ∧
     |dy (vVel1 W1 J t) x₂ - dy (vVel1 W1 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖ ∧
     |dx (vVel2 W2 J t) x₂ - dx (vVel2 W2 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖ ∧
     |dy (vVel2 W2 J t) x₂ - dy (vVel2 W2 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖) := by
  dsimp only
  set r := rScale z d x
  set η := etaW z d h x
  have hCW_nn : 0 ≤ C_W := by linarith only [H.hCW]
  have hη_pos : 0 < η := etaW_pos H.hd H.hh x
  have hr_pos : 0 < r := rScale_pos H.hd x
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(x₁ + (s : ℂ) * (x₂ - x₁)) - x‖ ≤ r / 2 := fun s hs => by
    have heq : (x₁ + (s : ℂ) * (x₂ - x₁)) - x = ((1 - s : ℝ) : ℂ) * (x₁ - x) + (s : ℂ) * (x₂ - x) := by push_cast; ring
    rw [heq]
    calc _ ≤ ‖((1 - s : ℝ) : ℂ) * (x₁ - x)‖ + ‖(s : ℂ) * (x₂ - x)‖ := norm_add_le _ _
      _ = (1 - s) * ‖x₁ - x‖ + s * ‖x₂ - x‖ := by
            rw [norm_mul, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hs.2), Complex.norm_of_nonneg hs.1]
      _ ≤ (1 - s) * (r / 2) + s * (r / 2) := by
            exact add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs.2)) (mul_le_mul_of_nonneg_left h₂ hs.1)
      _ = r / 2 := by ring
  have hv_sl := contDiff_vVel_comp H (contDiff_const (c := t)) (contDiff_id (𝕜 := ℝ) (E := ℂ))
  have hv1_cd : ContDiff ℝ smTop (vVel1 W1 J t) := hv_sl.1
  have hv2_cd : ContDiff ℝ smTop (vVel2 W2 J t) := hv_sl.2
  have hv1_lip : |vVel1 W1 J t x₂ - vVel1 W1 J t x₁| ≤ 64 * C_W * η * ‖x₂ - x₁‖ := by
    have h := segment_mvt_real hv1_cd (M := 32 * C_W * η) (by positivity) fun s hs => by
      have hnr := rScale_etaW_near H.hd H.hh (hseg s hs)
      have hb := (vVel_deriv_bounds H ht (x₁ + (s : ℂ) * (x₂ - x₁))).2.1
      exact ⟨hb.1.trans (by nlinarith only [hnr.2.2.1, hCW_nn]), hb.2.1.trans (by nlinarith only [hnr.2.2.1, hCW_nn])⟩
    linarith only [h]
  have hv2_lip : |vVel2 W2 J t x₂ - vVel2 W2 J t x₁| ≤ 64 * C_W * η * ‖x₂ - x₁‖ := by
    have h := segment_mvt_real hv2_cd (M := 32 * C_W * η) (by positivity) fun s hs => by
      have hnr := rScale_etaW_near H.hd H.hh (hseg s hs)
      have hb := (vVel_deriv_bounds H ht (x₁ + (s : ℂ) * (x₂ - x₁))).2.1
      exact ⟨hb.2.2.1.trans (by nlinarith only [hnr.2.2.1, hCW_nn]), hb.2.2.2.trans (by nlinarith only [hnr.2.2.1, hCW_nn])⟩
    linarith only [h]
  have hv_lip : ‖vVel W1 W2 J t x₂ - vVel W1 W2 J t x₁‖ ≤ 128 * C_W * η * ‖x₂ - x₁‖ := by
    have heq : vVel W1 W2 J t x₂ - vVel W1 W2 J t x₁ =
        ((vVel1 W1 J t x₂ - vVel1 W1 J t x₁ : ℝ) : ℂ) +
        Complex.I * ((vVel2 W2 J t x₂ - vVel2 W2 J t x₁ : ℝ) : ℂ) := by dsimp [vVel]; push_cast; ring
    rw [heq]
    calc _ ≤ ‖((vVel1 W1 J t x₂ - vVel1 W1 J t x₁ : ℝ) : ℂ)‖ + ‖Complex.I * ((vVel2 W2 J t x₂ - vVel2 W2 J t x₁ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |vVel1 W1 J t x₂ - vVel1 W1 J t x₁| + |vVel2 W2 J t x₂ - vVel2 W2 J t x₁| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 128 * C_W * η * ‖x₂ - x₁‖ := by linarith only [hv1_lip, hv2_lip]
  have hm_step : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      64 * C_W * etaW z d h (x₁ + (s : ℂ) * (x₂ - x₁)) / rScale z d (x₁ + (s : ℂ) * (x₂ - x₁)) ≤ 512 * C_W * (η / r) := fun s hs => by
    have hnr := rScale_etaW_near H.hd H.hh (hseg s hs)
    rw [show 64 * C_W * etaW z d h _ / rScale z d _ = 64 * C_W * (etaW z d h _ / rScale z d _) by ring,
        show 512 * C_W * (η / r) = 64 * C_W * (8 * η / r) by ring]
    exact mul_le_mul_of_nonneg_left hnr.2.2.2 (by positivity)
  have hdv1x : |dx (vVel1 W1 J t) x₂ - dx (vVel1 W1 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖ := by
    have h := segment_mvt_real (contDiff_dx hv1_cd) (M := 512 * C_W * (η / r)) (by positivity) fun s hs => by
      have hb := (vVel_deriv_bounds H ht (x₁ + (s : ℂ) * (x₂ - x₁))).2.2.2
      exact ⟨hb.1.trans (hm_step s hs), hb.2.1.trans (hm_step s hs)⟩
    linarith only [h]
  have hdv1y : |dy (vVel1 W1 J t) x₂ - dy (vVel1 W1 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖ := by
    have h := segment_mvt_real (contDiff_dy hv1_cd) (M := 512 * C_W * (η / r)) (by positivity) fun s hs => by
      have hb := (vVel_deriv_bounds H ht (x₁ + (s : ℂ) * (x₂ - x₁))).2.2.2
      exact ⟨hb.2.2.1.trans (hm_step s hs), hb.2.2.2.1.trans (hm_step s hs)⟩
    linarith only [h]
  have hdv2x : |dx (vVel2 W2 J t) x₂ - dx (vVel2 W2 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖ := by
    have h := segment_mvt_real (contDiff_dx hv2_cd) (M := 512 * C_W * (η / r)) (by positivity) fun s hs => by
      have hb := (vVel_deriv_bounds H ht (x₁ + (s : ℂ) * (x₂ - x₁))).2.2.2
      exact ⟨hb.2.2.2.2.1.trans (hm_step s hs), hb.2.2.2.2.2.1.trans (hm_step s hs)⟩
    linarith only [h]
  have hdv2y : |dy (vVel2 W2 J t) x₂ - dy (vVel2 W2 J t) x₁| ≤ 1024 * C_W * (η / r) * ‖x₂ - x₁‖ := by
    have h := segment_mvt_real (contDiff_dy hv2_cd) (M := 512 * C_W * (η / r)) (by positivity) fun s hs => by
      have hb := (vVel_deriv_bounds H ht (x₁ + (s : ℂ) * (x₂ - x₁))).2.2.2
      exact ⟨hb.2.2.2.2.2.2.1.trans (hm_step s hs), hb.2.2.2.2.2.2.2.trans (hm_step s hs)⟩
    linarith only [h]
  exact ⟨⟨hv1_lip, hv2_lip, hv_lip⟩, ⟨hdv1x, hdv1y, hdv2x, hdv2y⟩⟩

/-! ### Part 3: Finite-Step Picard Iterates `picardF`, Global Smoothness, and FTC `t`-Derivatives -/

/-- `k`-th Picard iterate for `∂_t F = V(t, F)`, `F(0, x) = x`, written via `u ∈ [0, 1]`. -/
noncomputable def picardF (W1 W2 J : ℂ → ℝ) : ℕ → (ℝ × ℂ) → ℂ
  | 0, p => p.2
  | k + 1, p =>
      p.2 +
      ((∫ u in Set.Icc (0 : ℝ) 1, p.1 * vVel1 W1 J (p.1 * u) (picardF W1 W2 J k (p.1 * u, p.2)) : ℝ) : ℂ) +
      Complex.I * ((∫ u in Set.Icc (0 : ℝ) 1, p.1 * vVel2 W2 J (p.1 * u) (picardF W1 W2 J k (p.1 * u, p.2)) : ℝ) : ℂ)

lemma picardF_zero_t (W1 W2 J : ℂ → ℝ) (k : ℕ) (x : ℂ) : picardF W1 W2 J k (0, x) = x := by
  cases k with
  | zero => rfl
  | succ k => simp [picardF]

lemma picardF_re_succ (W1 W2 J : ℂ → ℝ) (k : ℕ) (t : ℝ) (x : ℂ) :
    (picardF W1 W2 J (k + 1) (t, x)).re =
      x.re + ∫ u in Set.Icc (0 : ℝ) 1, t * vVel1 W1 J (t * u) (picardF W1 W2 J k (t * u, x)) := by
  dsimp [picardF]; simp

lemma picardF_im_succ (W1 W2 J : ℂ → ℝ) (k : ℕ) (t : ℝ) (x : ℂ) :
    (picardF W1 W2 J (k + 1) (t, x)).im =
      x.im + ∫ u in Set.Icc (0 : ℝ) 1, t * vVel2 W2 J (t * u) (picardF W1 W2 J k (t * u, x)) := by
  dsimp [picardF]; simp

lemma contDiff_picardF {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) :
    ContDiff ℝ smTop (picardF W1 W2 J k) := by
  have h_t : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.1) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ))
  have h_x : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.2) :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ))
  have h_u : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.2) :=
    contDiff_snd (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ)
  have h_tu : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.1 * q.2) := h_t.mul h_u
  have hmap : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => (q.1.1 * q.2, q.1.2)) := h_tu.prodMk h_x
  induction k with
  | zero => exact contDiff_snd
  | succ k ih =>
    have hvc := contDiff_vVel_comp H h_tu (ih.comp hmap)
    have hk1 : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.1 * vVel1 W1 J (q.1.1 * q.2) (picardF W1 W2 J k (q.1.1 * q.2, q.1.2))) :=
      h_t.mul hvc.1
    have hk2 : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.1 * vVel2 W2 J (q.1.1 * q.2) (picardF W1 W2 J k (q.1.1 * q.2, q.1.2))) :=
      h_t.mul hvc.2
    have hI1 := (param_Icc_smooth_tx (F := fun p u => p.1 * vVel1 W1 J (p.1 * u) (picardF W1 W2 J k (p.1 * u, p.2))) hk1).1
    have hI2 := (param_Icc_smooth_tx (F := fun p u => p.1 * vVel2 W2 J (p.1 * u) (picardF W1 W2 J k (p.1 * u, p.2))) hk2).1
    exact (contDiff_snd.add (Complex.ofRealCLM.contDiff.comp hI1)).add
      ((contDiff_const (c := Complex.I)).mul (Complex.ofRealCLM.contDiff.comp hI2))

/-- 1D substitution `∫ u in Icc 0 1, t * g (t * u) = ∫ s in 0..t, g s`. -/
lemma integral_Icc_mul_eq_intervalIntegral (g : ℝ → ℝ) (t : ℝ) :
    ∫ u in Set.Icc (0 : ℝ) 1, t * g (t * u) = ∫ s in (0 : ℝ)..t, g s := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left]
  simp

/-- Chain rule for `dx` and `dy` of `u ↦ g (F u)` where `F : ℂ → ℂ` and `g : ℂ → ℝ` are `smTop`. -/
lemma dx_comp_complex {g : ℂ → ℝ} {F : ℂ → ℂ} (hg : ContDiff ℝ smTop g) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    dx (fun u => g (F u)) x =
      dx g (F x) * dx (fun u => (F u).re) x + dy g (F x) * dx (fun u => (F u).im) x := by
  have hFx : HasDerivAt (fun s : ℝ => F (x + (s : ℂ)))
      (((dx (fun u => (F u).re) x : ℝ) : ℂ) + Complex.I * ((dx (fun u => (F u).im) x : ℝ) : ℂ)) 0 := by
    have hr := (hasDerivAt_x_comp ((Complex.reCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).congr_deriv
      (dx_eq_fderiv ((Complex.reCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).symm
    have hi := (hasDerivAt_x_comp ((Complex.imCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).congr_deriv
      (dx_eq_fderiv ((Complex.imCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).symm
    have hsum := hr.ofReal_comp.add (hi.ofReal_comp.const_mul Complex.I)
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    conv_rhs => rw [mul_comm Complex.I]
    exact (Complex.re_add_im _).symm
  have hF0 : F (x + ((0 : ℝ) : ℂ)) = F x := by simp
  have hg_fd : HasFDerivAt g (fderiv ℝ g (F x)) (F (x + ((0 : ℝ) : ℂ))) := by
    rw [hF0]; exact (hg.differentiable smTop_ne_zero (F x)).hasFDerivAt
  have hcomp := hg_fd.comp_hasDerivAt (0 : ℝ) hFx
  have hd := hcomp.deriv
  change dx (fun u => g (F u)) x = _ at hd
  rw [hd, clm_complex_real_eq (fderiv ℝ g (F x))]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, ← dx_eq_fderiv (hg.differentiable smTop_ne_zero (F x)),
    ← dy_eq_fderiv (hg.differentiable smTop_ne_zero (F x))]; ring

lemma dy_comp_complex {g : ℂ → ℝ} {F : ℂ → ℂ} (hg : ContDiff ℝ smTop g) (hF : ContDiff ℝ smTop F) (x : ℂ) :
    dy (fun u => g (F u)) x =
      dx g (F x) * dy (fun u => (F u).re) x + dy g (F x) * dy (fun u => (F u).im) x := by
  have hFy : HasDerivAt (fun s : ℝ => F (x + Complex.I * (s : ℂ)))
      (((dy (fun u => (F u).re) x : ℝ) : ℂ) + Complex.I * ((dy (fun u => (F u).im) x : ℝ) : ℂ)) 0 := by
    have hr := (hasDerivAt_y_comp ((Complex.reCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).congr_deriv
      (dy_eq_fderiv ((Complex.reCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).symm
    have hi := (hasDerivAt_y_comp ((Complex.imCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).congr_deriv
      (dy_eq_fderiv ((Complex.imCLM.contDiff.comp hF).differentiable smTop_ne_zero x)).symm
    have hsum := hr.ofReal_comp.add (hi.ofReal_comp.const_mul Complex.I)
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I ((F (x + Complex.I * (s : ℂ))).im : ℂ)]
    exact (Complex.re_add_im _).symm
  have hF0 : F (x + Complex.I * ((0 : ℝ) : ℂ)) = F x := by simp
  have hg_fd : HasFDerivAt g (fderiv ℝ g (F x)) (F (x + Complex.I * ((0 : ℝ) : ℂ))) := by
    rw [hF0]; exact (hg.differentiable smTop_ne_zero (F x)).hasFDerivAt
  have hcomp := hg_fd.comp_hasDerivAt (0 : ℝ) hFy
  have hd := hcomp.deriv
  change dy (fun u => g (F u)) x = _ at hd
  rw [hd, clm_complex_real_eq (fderiv ℝ g (F x))]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, ← dx_eq_fderiv (hg.differentiable smTop_ne_zero (F x)),
    ← dy_eq_fderiv (hg.differentiable smTop_ne_zero (F x))]; ring

/-- Spatial `dx` and `dy` of `w ↦ ∫ u in Icc 0 1, t * v (t * u) (F (t * u, w))` for a single component `v`. -/
private lemma picardF_integral_deriv_comp {v : ℝ → ℂ → ℝ} {F : (ℝ × ℂ) → ℂ}
    (hF : ContDiff ℝ smTop F) (hv_s : ∀ s : ℝ, ContDiff ℝ smTop (v s))
    (hk : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.1 * v (q.1.1 * q.2) (F (q.1.1 * q.2, q.1.2))))
    (t : ℝ) (x : ℂ) :
    ContDiff ℝ smTop (fun w : ℂ => ∫ u in Set.Icc (0 : ℝ) 1, t * v (t * u) (F (t * u, w))) ∧
    dx (fun w : ℂ => ∫ u in Set.Icc (0 : ℝ) 1, t * v (t * u) (F (t * u, w))) x =
      ∫ s in (0 : ℝ)..t,
        (dx (v s) (F (s, x)) * dx (fun w => (F (s, w)).re) x +
         dy (v s) (F (s, x)) * dx (fun w => (F (s, w)).im) x) ∧
    dy (fun w : ℂ => ∫ u in Set.Icc (0 : ℝ) 1, t * v (t * u) (F (t * u, w))) x =
      ∫ s in (0 : ℝ)..t,
        (dx (v s) (F (s, x)) * dy (fun w => (F (s, w)).re) x +
         dy (v s) (F (s, x)) * dy (fun w => (F (s, w)).im) x) := by
  have hp := param_Icc_smooth_tx (F := fun p u => p.1 * v (p.1 * u) (F (p.1 * u, p.2))) hk
  have hslice_t : ContDiff ℝ smTop (fun w : ℂ => (t, w)) :=
    (contDiff_const (c := t)).prodMk (contDiff_id (𝕜 := ℝ) (E := ℂ))
  have hI_cd : ContDiff ℝ smTop (fun w : ℂ => ∫ u in Set.Icc (0 : ℝ) 1, t * v (t * u) (F (t * u, w))) := by
    simpa only [Function.comp_def] using hp.1.comp hslice_t
  have hchain_x : ∀ u : ℝ,
      dx (fun w => t * v (t * u) (F (t * u, w))) x =
        t * (dx (v (t * u)) (F (t * u, x)) * dx (fun w => (F (t * u, w)).re) x +
             dy (v (t * u)) (F (t * u, x)) * dx (fun w => (F (t * u, w)).im) x) := fun u => by
    have htu : ContDiff ℝ smTop (fun w : ℂ => (t * u, w)) :=
      (contDiff_const (c := t * u)).prodMk (contDiff_id (𝕜 := ℝ) (E := ℂ))
    have hF_s : ContDiff ℝ smTop (fun w : ℂ => F (t * u, w)) := hF.comp htu
    have hvf : ContDiff ℝ smTop (fun w : ℂ => v (t * u) (F (t * u, w))) := (hv_s (t * u)).comp hF_s
    rw [congrFun (dx_const_mul_eq t hvf) x, dx_comp_complex (hv_s (t * u)) hF_s x]
  have hchain_y : ∀ u : ℝ,
      dy (fun w => t * v (t * u) (F (t * u, w))) x =
        t * (dx (v (t * u)) (F (t * u, x)) * dy (fun w => (F (t * u, w)).re) x +
             dy (v (t * u)) (F (t * u, x)) * dy (fun w => (F (t * u, w)).im) x) := fun u => by
    have htu : ContDiff ℝ smTop (fun w : ℂ => (t * u, w)) :=
      (contDiff_const (c := t * u)).prodMk (contDiff_id (𝕜 := ℝ) (E := ℂ))
    have hF_s : ContDiff ℝ smTop (fun w : ℂ => F (t * u, w)) := hF.comp htu
    have hvf : ContDiff ℝ smTop (fun w : ℂ => v (t * u) (F (t * u, w))) := (hv_s (t * u)).comp hF_s
    rw [congrFun (dy_const_mul_eq t hvf) x, dy_comp_complex (hv_s (t * u)) hF_s x]
  refine ⟨hI_cd, ?_, ?_⟩
  · rw [hp.2.1 t x]
    simp_rw [hchain_x]
    exact integral_Icc_mul_eq_intervalIntegral
      (fun s => dx (v s) (F (s, x)) * dx (fun w => (F (s, w)).re) x +
                dy (v s) (F (s, x)) * dx (fun w => (F (s, w)).im) x) t
  · rw [hp.2.2 t x]
    simp_rw [hchain_y]
    exact integral_Icc_mul_eq_intervalIntegral
      (fun s => dx (v s) (F (s, x)) * dy (fun w => (F (s, w)).re) x +
                dy (v s) (F (s, x)) * dy (fun w => (F (s, w)).im) x) t

/-- Exact interval-integral formulas for `picardF (k + 1)` and its 4 spatial coordinate derivatives. -/
lemma picardF_integral_formulas {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (t : ℝ) (x : ℂ) :
    let Fk := picardF W1 W2 J k
    let Fkp := picardF W1 W2 J (k + 1)
    ((Fkp (t, x)).re = x.re + ∫ s in (0 : ℝ)..t, vVel1 W1 J s (Fk (s, x))) ∧
    ((Fkp (t, x)).im = x.im + ∫ s in (0 : ℝ)..t, vVel2 W2 J s (Fk (s, x))) ∧
    (dx (fun w => (Fkp (t, w)).re) x =
      1 + ∫ s in (0 : ℝ)..t,
        (dx (vVel1 W1 J s) (Fk (s, x)) * dx (fun w => (Fk (s, w)).re) x +
         dy (vVel1 W1 J s) (Fk (s, x)) * dx (fun w => (Fk (s, w)).im) x)) ∧
    (dy (fun w => (Fkp (t, w)).re) x =
      ∫ s in (0 : ℝ)..t,
        (dx (vVel1 W1 J s) (Fk (s, x)) * dy (fun w => (Fk (s, w)).re) x +
         dy (vVel1 W1 J s) (Fk (s, x)) * dy (fun w => (Fk (s, w)).im) x)) ∧
    (dx (fun w => (Fkp (t, w)).im) x =
      ∫ s in (0 : ℝ)..t,
        (dx (vVel2 W2 J s) (Fk (s, x)) * dx (fun w => (Fk (s, w)).re) x +
         dy (vVel2 W2 J s) (Fk (s, x)) * dx (fun w => (Fk (s, w)).im) x)) ∧
    (dy (fun w => (Fkp (t, w)).im) x =
      1 + ∫ s in (0 : ℝ)..t,
        (dx (vVel2 W2 J s) (Fk (s, x)) * dy (fun w => (Fk (s, w)).re) x +
         dy (vVel2 W2 J s) (Fk (s, x)) * dy (fun w => (Fk (s, w)).im) x)) := by
  dsimp only
  have hFk := contDiff_picardF H k
  have h_t : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.1) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ))
  have h_x : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.2) :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ))
  have h_u : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.2) :=
    contDiff_snd (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ)
  have h_tu : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => q.1.1 * q.2) := h_t.mul h_u
  have hmap : ContDiff ℝ smTop (fun q : (ℝ × ℂ) × ℝ => (q.1.1 * q.2, q.1.2)) := h_tu.prodMk h_x
  have hvc := contDiff_vVel_comp H h_tu (hFk.comp hmap)
  have hvs1 : ∀ s : ℝ, ContDiff ℝ smTop (vVel1 W1 J s) := fun s =>
    (contDiff_vVel_comp H (contDiff_const (c := s)) (contDiff_id (𝕜 := ℝ) (E := ℂ))).1
  have hvs2 : ∀ s : ℝ, ContDiff ℝ smTop (vVel2 W2 J s) := fun s =>
    (contDiff_vVel_comp H (contDiff_const (c := s)) (contDiff_id (𝕜 := ℝ) (E := ℂ))).2
  obtain ⟨hI1_cd, hI1_dx, hI1_dy⟩ := picardF_integral_deriv_comp hFk hvs1 (h_t.mul hvc.1) t x
  obtain ⟨hI2_cd, hI2_dx, hI2_dy⟩ := picardF_integral_deriv_comp hFk hvs2 (h_t.mul hvc.2) t x
  have hre_eq : (fun w : ℂ => (picardF W1 W2 J (k + 1) (t, w)).re) =
      fun w => w.re + ∫ u in Set.Icc (0 : ℝ) 1, t * vVel1 W1 J (t * u) (picardF W1 W2 J k (t * u, w)) :=
    funext fun w => picardF_re_succ W1 W2 J k t w
  have him_eq : (fun w : ℂ => (picardF W1 W2 J (k + 1) (t, w)).im) =
      fun w => w.im + ∫ u in Set.Icc (0 : ℝ) 1, t * vVel2 W2 J (t * u) (picardF W1 W2 J k (t * u, w)) :=
    funext fun w => picardF_im_succ W1 W2 J k t w
  have hdx_re : dx (fun w : ℂ => w.re) x = 1 := by
    have : (fun s : ℝ => (x + (s : ℂ)).re) = fun s => x.re + s := funext fun s => by simp
    dsimp only [dx]; rw [this]; exact ((hasDerivAt_id (0 : ℝ)).const_add x.re).deriv
  have hdy_re : dy (fun w : ℂ => w.re) x = 0 := by
    have : (fun s : ℝ => (x + Complex.I * (s : ℂ)).re) = fun _ => x.re := funext fun s => by simp
    dsimp only [dy]; rw [this, deriv_const]
  have hdx_im : dx (fun w : ℂ => w.im) x = 0 := by
    have : (fun s : ℝ => (x + (s : ℂ)).im) = fun _ => x.im := funext fun s => by simp
    dsimp only [dx]; rw [this, deriv_const]
  have hdy_im : dy (fun w : ℂ => w.im) x = 1 := by
    have : (fun s : ℝ => (x + Complex.I * (s : ℂ)).im) = fun s => x.im + s := funext fun s => by simp
    dsimp only [dy]; rw [this]; exact ((hasDerivAt_id (0 : ℝ)).const_add x.im).deriv
  have hre_cd : ContDiff ℝ smTop (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him_cd : ContDiff ℝ smTop (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [picardF_re_succ, integral_Icc_mul_eq_intervalIntegral (fun s => vVel1 W1 J s (picardF W1 W2 J k (s, x))) t]
  · rw [picardF_im_succ, integral_Icc_mul_eq_intervalIntegral (fun s => vVel2 W2 J s (picardF W1 W2 J k (s, x))) t]
  · rw [hre_eq, congrFun (dx_add_eq hre_cd hI1_cd) x, hdx_re, hI1_dx]
  · rw [hre_eq, congrFun (dy_add_eq hre_cd hI1_cd) x, hdy_re, zero_add, hI1_dy]
  · rw [him_eq, congrFun (dx_add_eq him_cd hI2_cd) x, hdx_im, zero_add, hI2_dx]
  · rw [him_eq, congrFun (dy_add_eq him_cd hI2_cd) x, hdy_im, hI2_dy]

/-- Exact `t`-derivatives of `picardF (k + 1)` and its 4 spatial coordinate derivatives at any `t : ℝ`. -/
lemma hasDerivAt_picardF_all {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (t : ℝ) (x : ℂ) :
    let Fk := picardF W1 W2 J k
    let Fkp := picardF W1 W2 J (k + 1)
    HasDerivAt (fun s : ℝ => (Fkp (s, x)).re) (vVel1 W1 J t (Fk (t, x))) t ∧
    HasDerivAt (fun s : ℝ => (Fkp (s, x)).im) (vVel2 W2 J t (Fk (t, x))) t ∧
    HasDerivAt (fun s : ℝ => dx (fun w => (Fkp (s, w)).re) x)
      (dx (vVel1 W1 J t) (Fk (t, x)) * dx (fun w => (Fk (t, w)).re) x +
       dy (vVel1 W1 J t) (Fk (t, x)) * dx (fun w => (Fk (t, w)).im) x) t ∧
    HasDerivAt (fun s : ℝ => dy (fun w => (Fkp (s, w)).re) x)
      (dx (vVel1 W1 J t) (Fk (t, x)) * dy (fun w => (Fk (t, w)).re) x +
       dy (vVel1 W1 J t) (Fk (t, x)) * dy (fun w => (Fk (t, w)).im) x) t ∧
    HasDerivAt (fun s : ℝ => dx (fun w => (Fkp (s, w)).im) x)
      (dx (vVel2 W2 J t) (Fk (t, x)) * dx (fun w => (Fk (t, w)).re) x +
       dy (vVel2 W2 J t) (Fk (t, x)) * dx (fun w => (Fk (t, w)).im) x) t ∧
    HasDerivAt (fun s : ℝ => dy (fun w => (Fkp (s, w)).im) x)
      (dx (vVel2 W2 J t) (Fk (t, x)) * dy (fun w => (Fk (t, w)).re) x +
       dy (vVel2 W2 J t) (Fk (t, x)) * dy (fun w => (Fk (t, w)).im) x) t := by
  dsimp only
  have hv := contDiff_vVel H
  have hFk := contDiff_picardF H k
  have hFk_re : ContDiff ℝ smTop (fun p : ℝ × ℂ => (picardF W1 W2 J k p).re) := Complex.reCLM.contDiff.comp hFk
  have hFk_im : ContDiff ℝ smTop (fun p : ℝ × ℂ => (picardF W1 W2 J k p).im) := Complex.imCLM.contDiff.comp hFk
  have hcont_dx : ∀ {g : ℝ → ℂ → ℝ}, ContDiff ℝ smTop (fun p : ℝ × ℂ => g p.1 p.2) →
      Continuous (fun p : ℝ × ℂ => dx (g p.1) p.2) := fun {g} hg => by
    have hsm : smTop + 1 = smTop := by change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
    have hDF : ContDiff ℝ smTop (fderiv ℝ (fun p : ℝ × ℂ => g p.1 p.2)) := hg.fderiv_right (by rw [hsm])
    have heq : (fun p : ℝ × ℂ => dx (g p.1) p.2) = fun p => fderiv ℝ (fun q : ℝ × ℂ => g q.1 q.2) p (0, 1) :=
      funext fun p => by
        have hfd := (hg.differentiable smTop_ne_zero p).hasFDerivAt
        have hpair : HasFDerivAt (fun w : ℂ => (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        have hcomp := hfd.comp p.2 hpair
        change dx ((fun q : ℝ × ℂ => g q.1 q.2) ∘ fun w => (p.1, w)) p.2 = _
        rw [dx_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]; simp [ContinuousLinearMap.inr_apply]
    rw [heq]; exact (hDF.clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℂ))))).continuous
  have hcont_dy : ∀ {g : ℝ → ℂ → ℝ}, ContDiff ℝ smTop (fun p : ℝ × ℂ => g p.1 p.2) →
      Continuous (fun p : ℝ × ℂ => dy (g p.1) p.2) := fun {g} hg => by
    have hsm : smTop + 1 = smTop := by change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
    have hDF : ContDiff ℝ smTop (fderiv ℝ (fun p : ℝ × ℂ => g p.1 p.2)) := hg.fderiv_right (by rw [hsm])
    have heq : (fun p : ℝ × ℂ => dy (g p.1) p.2) = fun p => fderiv ℝ (fun q : ℝ × ℂ => g q.1 q.2) p (0, Complex.I) :=
      funext fun p => by
        have hfd := (hg.differentiable smTop_ne_zero p).hasFDerivAt
        have hpair : HasFDerivAt (fun w : ℂ => (p.1, w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        have hcomp := hfd.comp p.2 hpair
        change dy ((fun q : ℝ × ℂ => g q.1 q.2) ∘ fun w => (p.1, w)) p.2 = _
        rw [dy_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]; simp [ContinuousLinearMap.inr_apply]
    rw [heq]; exact (hDF.clm_apply (contDiff_const (c := ((0 : ℝ), Complex.I)))).continuous
  have hpath : Continuous (fun s : ℝ => (s, picardF W1 W2 J k (s, x))) :=
    continuous_id.prodMk (hFk.continuous.comp (continuous_id.prodMk continuous_const))
  have hftc_add : ∀ {f g : ℝ → ℝ} (c : ℝ), Continuous g → (∀ s, f s = c + ∫ u in (0 : ℝ)..s, g u) →
      HasDerivAt f (g t) t := fun {f g} c hg heq => by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).const_add c
    have hf_eq : f = fun s => c + ∫ u in (0 : ℝ)..s, g u := funext heq
    rw [hf_eq]; exact h1
  have hc_re_x : Continuous (fun s : ℝ => dx (fun w => (picardF W1 W2 J k (s, w)).re) x) :=
    (hcont_dx (g := fun s w => (picardF W1 W2 J k (s, w)).re) hFk_re).comp (continuous_id.prodMk continuous_const)
  have hc_re_y : Continuous (fun s : ℝ => dy (fun w => (picardF W1 W2 J k (s, w)).re) x) :=
    (hcont_dy (g := fun s w => (picardF W1 W2 J k (s, w)).re) hFk_re).comp (continuous_id.prodMk continuous_const)
  have hc_im_x : Continuous (fun s : ℝ => dx (fun w => (picardF W1 W2 J k (s, w)).im) x) :=
    (hcont_dx (g := fun s w => (picardF W1 W2 J k (s, w)).im) hFk_im).comp (continuous_id.prodMk continuous_const)
  have hc_im_y : Continuous (fun s : ℝ => dy (fun w => (picardF W1 W2 J k (s, w)).im) x) :=
    (hcont_dy (g := fun s w => (picardF W1 W2 J k (s, w)).im) hFk_im).comp (continuous_id.prodMk continuous_const)
  refine ⟨hftc_add x.re (hv.1.continuous.comp hpath) (fun s => (picardF_integral_formulas H k s x).1),
    hftc_add x.im (hv.2.1.continuous.comp hpath) (fun s => (picardF_integral_formulas H k s x).2.1),
    hftc_add 1 ((((hcont_dx hv.1).comp hpath).mul hc_re_x).add (((hcont_dy hv.1).comp hpath).mul hc_im_x))
      (fun s => (picardF_integral_formulas H k s x).2.2.1),
    hftc_add 0 ((((hcont_dx hv.1).comp hpath).mul hc_re_y).add (((hcont_dy hv.1).comp hpath).mul hc_im_y))
      (fun s => by rw [zero_add]; exact (picardF_integral_formulas H k s x).2.2.2.1),
    hftc_add 0 ((((hcont_dx hv.2.1).comp hpath).mul hc_re_x).add (((hcont_dy hv.2.1).comp hpath).mul hc_im_x))
      (fun s => by rw [zero_add]; exact (picardF_integral_formulas H k s x).2.2.2.2.1),
    hftc_add 1 ((((hcont_dx hv.2.1).comp hpath).mul hc_re_y).add (((hcont_dy hv.2.1).comp hpath).mul hc_im_y))
      (fun s => (picardF_integral_formulas H k s x).2.2.2.2.2)⟩

end GeoSampleMI1


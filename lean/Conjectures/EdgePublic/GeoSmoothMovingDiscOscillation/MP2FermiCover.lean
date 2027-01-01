import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Fermi

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- Real-2×2 Jacobian determinant magnitude of `FermiChart.Psi`: `|det DΨ(s, τ)| = |α(s, τ)|`. -/
lemma fermi_det_abs {Ω : Set ℂ} (c : FermiChart Ω) {p : ℝ × ℝ}
    (hs : p.1 ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :
    |((Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ c.Psi p)).toLinearMap).det| =
      |c.alpha p| := by
  let L := (Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ c.Psi p)).toLinearMap
  have hd_s : fderiv ℝ c.Psi p (1, 0) = (c.alpha p : ℂ) * c.tauVec p.1 := by
    have h := (c.psi_cd.contDiffAt (isOpen_Ioo.prod isOpen_univ |>.mem_nhds ⟨hs, Set.mem_univ _⟩)).differentiableAt
      smTop_ne_zero |>.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h.unique (c.hasDerivAt_psi_s hs)
  have hd_t : fderiv ℝ c.Psi p (0, 1) = c.nu p.1 := by
    have h := (c.psi_cd.contDiffAt (isOpen_Ioo.prod isOpen_univ |>.mem_nhds ⟨hs, Set.mem_univ _⟩)).differentiableAt
      smTop_ne_zero |>.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact h.unique (c.hasDerivAt_psi_tau p)
  let ν := c.nu p.1
  have htr : (c.tauVec p.1).re = -ν.im := by dsimp [FermiChart.tauVec]; simp [ν]
  have hti : (c.tauVec p.1).im = ν.re := by dsimp [FermiChart.tauVec]; simp [ν]
  have hns : ν.re ^ 2 + ν.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, c.nu_norm p.1]; norm_num
  have hdet : L.det = -(c.alpha p) := by
    let b := Module.Basis.finTwoProd ℝ
    have hmat := LinearMap.det_toMatrix b L
    rw [← hmat, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b L 0 0 = -c.alpha p * ν.im := by
      change (Complex.equivRealProdCLM (fderiv ℝ c.Psi p (1, 0))).1 = _
      rw [hd_s, Complex.equivRealProdCLM_apply]; simp [htr]
    have h10 : LinearMap.toMatrix b b L 1 0 = c.alpha p * ν.re := by
      change (Complex.equivRealProdCLM (fderiv ℝ c.Psi p (1, 0))).2 = _
      rw [hd_s, Complex.equivRealProdCLM_apply]; simp [hti]
    have h01 : LinearMap.toMatrix b b L 0 1 = ν.re := by
      change (Complex.equivRealProdCLM (fderiv ℝ c.Psi p (0, 1))).1 = _
      rw [hd_t, Complex.equivRealProdCLM_apply]
    have h11 : LinearMap.toMatrix b b L 1 1 = ν.im := by
      change (Complex.equivRealProdCLM (fderiv ℝ c.Psi p (0, 1))).2 = _
      rw [hd_t, Complex.equivRealProdCLM_apply]
    rw [h00, h01, h10, h11]; linear_combination -c.alpha p * hns
  rw [hdet, abs_neg]

/-- Extended chart record bundling all local diffeomorphism, domain-membership, and derivative bounds. -/
structure GoodFermiChart (Ω : Set ℂ) extends FermiChart Ω where
  hα_pos : ∀ p ∈ Set.Icc (-ρ) ρ ×ˢ Set.Icc (-δ) δ, 1 / 2 ≤ toFermiChart.alpha p ∧ toFermiChart.alpha p ≤ 2
  hα_d : ∀ p ∈ Set.Icc (-ρ) ρ ×ˢ Set.Icc (-δ) δ,
    |deriv (fun s => toFermiChart.alpha (s, p.2)) p.1| ≤ hM_α ∧
    |deriv (fun t => toFermiChart.alpha (p.1, t)) p.2| ≤ hM_α ∧
    |deriv (fun s => deriv (fun r => toFermiChart.alpha (r, p.2)) s) p.1| ≤ hM_α ∧
    |deriv (fun s => deriv (fun t => toFermiChart.alpha (s, t)) p.2) p.1| ≤ hM_α
  hκ_bd : ∀ s ∈ Set.Icc (-ρ) ρ, |toFermiChart.kappa s| ≤ hM_α
  hinj : Set.InjOn toFermiChart.Psi (Set.Ioo (-2 * ρ) (2 * ρ) ×ˢ Set.Ioo (-2 * δ) (2 * δ))
  hmem_Ω : ∀ p ∈ Set.Ioo (-2 * ρ) (2 * ρ) ×ˢ Set.Ioo (-2 * δ) (2 * δ),
    (toFermiChart.Psi p ∈ Ω ↔ 0 < p.2)
  hmem_fr : ∀ s ∈ Set.Icc (-ρ) ρ, toFermiChart.Psi (s, 0) ∈ frontier Ω
  hcov : ∀ z ∈ Metric.ball p₀ r_cov ∩ closure Ω,
    ∃ p ∈ Set.Icc (-ρ / 2) (ρ / 2) ×ˢ Set.Icc (0 : ℝ) (δ / 2), toFermiChart.Psi p = z
  htau_dist : ∀ z ∈ Metric.ball p₀ r_cov ∩ closure Ω, ∀ p ∈ Set.Icc (-ρ / 2) (ρ / 2) ×ˢ Set.Icc (0 : ℝ) (δ / 2),
    toFermiChart.Psi p = z → ∀ q ∈ frontier Ω, p.2 ≤ 2 * ‖z - q‖

private lemma local_inv_ball_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} {y₀ : F}
    {f' : E ≃L[ℝ] F} (hf : HasStrictFDerivAt f (f' : E →L[ℝ] F) x₀) (hf0 : f x₀ = y₀)
    {U : Set E} (hU : U ∈ 𝓝 x₀) :
    ∃ r > 0, Metric.ball y₀ r ⊆
      (hf.toOpenPartialHomeomorph f).target ∩ (hf.toOpenPartialHomeomorph f).symm ⁻¹' U := by
  let hloc := hf.toOpenPartialHomeomorph f
  have hx_mem : x₀ ∈ hloc.source := hf.mem_toOpenPartialHomeomorph_source
  have hloc0 : hloc x₀ = y₀ := by simpa [hloc] using hf0
  have hy_mem : y₀ ∈ hloc.target := by rw [← hloc0]; exact hloc.map_source hx_mem
  have hsymm0 : hloc.symm y₀ = x₀ := by rw [← hloc0]; exact hloc.left_inv hx_mem
  have hpre : hloc.symm ⁻¹' U ∈ 𝓝 y₀ :=
    (hloc.continuousAt_symm hy_mem).preimage_mem_nhds (by rwa [hsymm0])
  exact Metric.mem_nhds_iff.mp (Filter.inter_mem (hloc.open_target.mem_nhds hy_mem) hpre)

private lemma r_four_pos : (0 : ℝ) < 4 := by norm_num

private lemma exists_fermi_alpha_bounds {Ω : Set ℂ} (c : FermiChart Ω) :
    ∃ M1 M2 M3 M4 : ℝ,
      ∀ p ∈ Set.Icc (-c.ρ) c.ρ ×ˢ Set.Icc (-c.δ) c.δ,
        |deriv (fun s => c.alpha (s, p.2)) p.1| ≤ M1 ∧
        |deriv (fun t => c.alpha (p.1, t)) p.2| ≤ M2 ∧
        |deriv (fun s => deriv (fun r => c.alpha (r, p.2)) s) p.1| ≤ M3 ∧
        |deriv (fun s => deriv (fun t => c.alpha (s, t)) p.2) p.1| ≤ M4 := by
  have hsm : smTop + 1 = smTop := by
    change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have hα_s_cd : ContDiffOn ℝ smTop (fun p => deriv (fun s => c.alpha (s, p.2)) p.1)
      (Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (c.alpha_cd.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by rw [hsm]))).congr fun p hp => by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply] using
        (((c.alpha_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv)
  have hα_t_cd : ContDiffOn ℝ smTop (fun p => deriv (fun t => c.alpha (p.1, t)) p.2)
      (Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (c.alpha_cd.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by rw [hsm]))).congr fun p hp => by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply] using
        (((c.alpha_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
  have hα_ss_cd : ContDiffOn ℝ smTop (fun p => deriv (fun s => deriv (fun r => c.alpha (r, p.2)) s) p.1)
      (Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hα_s_cd.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by rw [hsm]))).congr fun p hp => by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply] using
        (((hα_s_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv)
  have hα_st_cd : ContDiffOn ℝ smTop (fun p => deriv (fun s => deriv (fun t => c.alpha (s, t)) p.2) p.1)
      (Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hα_t_cd.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by rw [hsm]))).congr fun p hp => by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply] using
        (((hα_t_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv)
  let Kbox : Set (ℝ × ℝ) := Set.Icc (-c.ρ) c.ρ ×ˢ Set.Icc (-c.δ) c.δ
  have hKbox_sub : Kbox ⊆ Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ := fun p hp =>
    ⟨⟨by linarith only [hp.1.1, c.hρ], by linarith only [hp.1.2, c.hρ]⟩, Set.mem_univ _⟩
  have hKbox_cpct : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M1, hM1⟩ := hKbox_cpct.exists_bound_of_continuousOn (hα_s_cd.continuousOn.mono hKbox_sub)
  obtain ⟨M2, hM2⟩ := hKbox_cpct.exists_bound_of_continuousOn (hα_t_cd.continuousOn.mono hKbox_sub)
  obtain ⟨M3, hM3⟩ := hKbox_cpct.exists_bound_of_continuousOn (hα_ss_cd.continuousOn.mono hKbox_sub)
  obtain ⟨M4, hM4⟩ := hKbox_cpct.exists_bound_of_continuousOn (hα_st_cd.continuousOn.mono hKbox_sub)
  refine ⟨M1, M2, M3, M4, fun p hp => ?_⟩
  exact ⟨by simpa [Real.norm_eq_abs] using hM1 p hp,
         by simpa [Real.norm_eq_abs] using hM2 p hp,
         by simpa [Real.norm_eq_abs] using hM3 p hp,
         by simpa [Real.norm_eq_abs] using hM4 p hp⟩

private lemma fermi_hcov {Ω : Set ℂ} (c : FermiChart Ω)
    {f : ℂ → ℝ} {r_f : ℝ} (hf_cd : ContDiff ℝ smTop f)
    (hf_iff : ∀ w ∈ Metric.ball c.p₀ r_f, w ∈ Ω ↔ f w < 0)
    (hball_box : ∀ p ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.Ioo (-2 * c.δ) (2 * c.δ), c.Psi p ∈ Metric.ball c.p₀ r_f)
    (hf_s0 : ∀ s ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ), f (c.Psi (s, 0)) = 0)
    (hder_neg : ∀ s ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ), ∀ τ ∈ Set.Ioo (-2 * c.δ) (2 * c.δ),
      fderiv ℝ f (c.Psi (s, τ)) (c.nu s) < 0)
    (hloc : OpenPartialHomeomorph (ℝ × ℝ) ℂ)
    (hloc_inv : ∀ w ∈ hloc.target, c.Psi (hloc.symm w) = w)
    {z : ℂ} (hz_t : z ∈ hloc.target)
    (hz_pre : hloc.symm z ∈ Set.Ioo (-c.ρ / 2) (c.ρ / 2) ×ˢ Set.Ioo (-c.δ / 2) (c.δ / 2))
    (hz_cl : z ∈ closure Ω) :
    ∃ p ∈ Set.Icc (-c.ρ / 2) (c.ρ / 2) ×ˢ Set.Icc (0 : ℝ) (c.δ / 2), c.Psi p = z := by
  refine ⟨hloc.symm z, ?_, hloc_inv z hz_t⟩
  have hτ_nn : 0 ≤ (hloc.symm z).2 := by
    by_contra hlt; push Not at hlt
    let U_neg := hloc.target ∩ hloc.symm ⁻¹' (Set.Ioo (-c.ρ / 2) (c.ρ / 2) ×ˢ Set.Ioo (-c.δ / 2) 0)
    have hU_open : IsOpen U_neg :=
      hloc.continuousOn_symm.isOpen_inter_preimage hloc.open_target (isOpen_Ioo.prod isOpen_Ioo)
    obtain ⟨w, hw_U, hw_Ω⟩ := mem_closure_iff.mp hz_cl U_neg hU_open ⟨hz_t, ⟨hz_pre.1, ⟨hz_pre.2.1, hlt⟩⟩⟩
    let sw : ℝ := (hloc.symm w).1
    let tw : ℝ := (hloc.symm w).2
    have hw_neg : tw < 0 := hw_U.2.2.2
    have hs_mem : sw ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) :=
      ⟨by linarith only [hw_U.2.1.1, c.hρ], by linarith only [hw_U.2.1.2, c.hρ]⟩
    have hw_eq : c.Psi (sw, tw) = w := hloc_inv w hw_U.1
    have hfw : f w < 0 := (hf_iff w (hw_eq ▸ hball_box (sw, tw) ⟨hs_mem, ⟨by linarith only [hw_U.2.2.1, c.hδ], by linarith only [hw_neg, c.hδ]⟩⟩)).mp hw_Ω
    let ψf : ℝ → ℝ := fun t => f (c.Psi (sw, t))
    have hd : ∀ τ, HasDerivAt ψf (fderiv ℝ f (c.Psi (sw, τ)) (c.nu sw)) τ := fun τ =>
      (hf_cd.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt τ (c.hasDerivAt_psi_tau (sw, τ))
    have hanti : StrictAntiOn ψf (Set.Icc tw 0) :=
      strictAntiOn_of_deriv_neg (convex_Icc tw 0)
        (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
        (fun τ hτ => by
          rw [interior_Icc] at hτ; rw [(hd τ).deriv]
          exact hder_neg sw hs_mem τ ⟨by linarith only [hw_U.2.2.1, hτ.1, c.hδ], by linarith only [hτ.2, c.hδ]⟩)
    have hgt : ψf 0 < ψf tw := hanti ⟨le_rfl, hw_neg.le⟩ ⟨hw_neg.le, le_rfl⟩ hw_neg
    change f (c.Psi (sw, 0)) < f (c.Psi (sw, tw)) at hgt
    rw [hw_eq] at hgt
    linarith only [hfw, hf_s0 sw hs_mem, hgt]
  exact ⟨⟨hz_pre.1.1.le, hz_pre.1.2.le⟩, ⟨hτ_nn, hz_pre.2.2.le⟩⟩

private lemma fermi_hmem_Ω_and_fr {Ω : Set ℂ} (hΩ : SmoothDom Ω) (c : FermiChart Ω)
    {f : ℂ → ℝ} {r_f : ℝ} (hf_cd : ContDiff ℝ smTop f)
    (hf_iff : ∀ w ∈ Metric.ball c.p₀ r_f, w ∈ Ω ↔ f w < 0)
    (hball_box : ∀ p ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.Ioo (-2 * c.δ) (2 * c.δ), c.Psi p ∈ Metric.ball c.p₀ r_f)
    (hf_s0 : ∀ s ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ), f (c.Psi (s, 0)) = 0)
    (hder_neg : ∀ s ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ), ∀ τ ∈ Set.Ioo (-2 * c.δ) (2 * c.δ),
      fderiv ℝ f (c.Psi (s, τ)) (c.nu s) < 0) :
    (∀ p ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.Ioo (-2 * c.δ) (2 * c.δ), c.Psi p ∈ Ω ↔ 0 < p.2) ∧
    (∀ s ∈ Set.Icc (-c.ρ) c.ρ, c.Psi (s, 0) ∈ frontier Ω) := by
  have hanti : ∀ s ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ),
      StrictAntiOn (fun t => f (c.Psi (s, t))) (Set.Ioo (-2 * c.δ) (2 * c.δ)) := fun s hs => by
    have hd : ∀ τ, HasDerivAt (fun t => f (c.Psi (s, t))) (fderiv ℝ f (c.Psi (s, τ)) (c.nu s)) τ := fun τ =>
      (hf_cd.differentiable smTop_ne_zero _).hasFDerivAt.comp_hasDerivAt τ (c.hasDerivAt_psi_tau (s, τ))
    exact strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
      (fun τ hτ => by rw [interior_Ioo] at hτ; rw [(hd τ).deriv]; exact hder_neg s hs τ hτ)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-2 * c.δ) (2 * c.δ) :=
    ⟨by linarith only [c.hδ], by linarith only [c.hδ]⟩
  refine ⟨fun p hp => ?_, fun s hs => ?_⟩
  · rw [hf_iff _ (hball_box p hp)]
    constructor
    · intro hlt; by_contra hle; push Not at hle
      rcases hle.eq_or_lt with he | hgt
      · have hfp : f (c.Psi p) = 0 := by rw [show p = (p.1, 0) from Prod.ext rfl he]; exact hf_s0 p.1 hp.1
        linarith only [hlt, hfp]
      · linarith only [hlt, hf_s0 p.1 hp.1, hanti p.1 hp.1 hp.2 h0_mem hgt]
    · intro hpos; linarith only [hf_s0 p.1 hp.1, hanti p.1 hp.1 h0_mem hp.2 hpos]
  · have hs' : s ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) :=
      ⟨by linarith only [hs.1, c.hρ], by linarith only [hs.2, c.hρ]⟩
    have hnotΩ : c.Psi (s, 0) ∉ Ω := by
      intro h
      have hlt := (hf_iff _ (hball_box (s, 0) ⟨hs', h0_mem⟩)).mp h
      linarith only [hlt, hf_s0 s hs']
    have hcl : c.Psi (s, 0) ∈ closure Ω := by
      rw [Metric.mem_closure_iff]; intro ε hε
      have hct : ContinuousAt (fun τ : ℝ => c.Psi (s, τ)) 0 :=
        ((c.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs', Set.mem_univ _⟩)).continuousAt).comp
          (continuousAt_const.prodMk continuousAt_id)
      obtain ⟨η, hη, hη_p⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hct.tendsto ε hε)
      let τ := min (η / 2) c.δ
      have hτ : 0 < τ := lt_min (half_pos hη) c.hδ
      have hτ_mem : τ ∈ Set.Ioo (-2 * c.δ) (2 * c.δ) :=
        ⟨by linarith only [hτ, c.hδ], by linarith only [min_le_right (η / 2) c.δ, c.hδ]⟩
      refine ⟨c.Psi (s, τ), ?_, by
        rw [dist_comm]
        exact hη_p (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ]; linarith only [min_le_left (η / 2) c.δ, hη])⟩
      rw [hf_iff _ (hball_box (s, τ) ⟨hs', hτ_mem⟩), ← hf_s0 s hs']
      exact hanti s hs' h0_mem hτ_mem hτ
    exact ⟨hcl, by rwa [hΩ.1.interior_eq]⟩

private lemma fermi_htau_dist {Ω : Set ℂ} (c : FermiChart Ω)
    {f : ℂ → ℝ} {r_f r₂ : ℝ} {rot : ℝ × ℝ → ℂ} {F G : ℝ × ℝ → ℝ × ℝ}
    (hr_f : 0 < r_f) (hr₂ : 0 < r₂)
    (hrot_def : ∀ q : ℝ × ℝ, rot q = c.p₀ + (q.1 : ℂ) * c.e_n + (q.2 : ℂ) * c.e_t)
    (hf_iff : ∀ w ∈ Metric.ball c.p₀ r_f, w ∈ Ω ↔ f w < 0)
    (hf_fr : ∀ w ∈ Metric.ball c.p₀ r_f, w ∈ frontier Ω → f w = 0)
    (hF_def : ∀ q : ℝ × ℝ, F q = (f (rot q), q.2))
    (hr₂_p : ∀ ⦃y : ℝ × ℝ⦄, dist y (0, 0) < r₂ → G (F y) = y)
    (hG_g : ∀ s : ℝ, (G (0, s)).1 = c.g s)
    (hr_cov_le : c.r_cov ≤ min (r_f / 4) (min (c.δ / 4) (r₂ / 4)))
    (hδ_le_rf : c.δ ≤ r_f / 8) (hδ_le_r2 : c.δ ≤ r₂ / 8) (hδ_le_rho : c.δ ≤ c.ρ)
    {z q : ℂ} (hz_b : z ∈ Metric.ball c.p₀ c.r_cov)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (-c.ρ / 2) (c.ρ / 2) ×ˢ Set.Icc (0 : ℝ) (c.δ / 2))
    (hz_eq : c.Psi p = z) (hq : q ∈ frontier Ω) :
    p.2 ≤ 2 * ‖z - q‖ := by
  by_cases hfar : c.δ / 4 ≤ ‖z - q‖
  · linarith only [hp.2.2, hfar]
  · push Not at hfar
    have hz_q_b : q ∈ Metric.ball c.p₀ (min r_f r₂ / 2) := by
      have h1 : ‖z - c.p₀‖ < c.r_cov := by simpa [Metric.mem_ball, dist_eq_norm] using hz_b
      have h3 : ‖q - c.p₀‖ ≤ ‖z - c.p₀‖ + ‖z - q‖ := by
        calc ‖q - c.p₀‖ = ‖(z - c.p₀) - (z - q)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      have hrc_f : c.r_cov ≤ r_f / 4 := hr_cov_le.trans (min_le_left _ _)
      have hrc_r : c.r_cov ≤ r₂ / 4 := hr_cov_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h4 : c.r_cov + c.δ / 4 ≤ min r_f r₂ / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact le_min (by linarith only [hrc_f, hδ_le_rf, hr_f]) (by linarith only [hrc_r, hδ_le_r2, hr₂])
      simpa [Metric.mem_ball, dist_eq_norm] using h3.trans_lt (by linarith only [h1, hfar, h4])
    let xy_q : ℝ × ℝ := (((q - c.p₀) * starRingEnd ℂ c.e_n).re, ((q - c.p₀) * starRingEnd ℂ c.e_t).re)
    have hn1 : c.e_n.re ^ 2 + c.e_n.im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, c.he_n]; norm_num
    have hrot_q : rot xy_q = q := by
      have hsub : rot xy_q - c.p₀ = q - c.p₀ := by
        rw [hrot_def]; dsimp [xy_q]
        apply Complex.ext
        · simp only [FermiChart.e_t, add_sub_cancel_left, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
          linear_combination (q.re - c.p₀.re) * hn1
        · simp only [FermiChart.e_t, add_sub_cancel_left, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
          linear_combination (q.im - c.p₀.im) * hn1
      linear_combination hsub
    have hq_norm : ‖xy_q‖ ≤ ‖q - c.p₀‖ := by
      rw [Prod.norm_def, max_le_iff]; constructor
      · calc |((q - c.p₀) * starRingEnd ℂ c.e_n).re| ≤ ‖(q - c.p₀) * starRingEnd ℂ c.e_n‖ := Complex.abs_re_le_norm _
          _ = ‖q - c.p₀‖ := by rw [norm_mul, Complex.norm_conj, c.he_n, mul_one]
      · calc |((q - c.p₀) * starRingEnd ℂ c.e_t).re| ≤ ‖(q - c.p₀) * starRingEnd ℂ c.e_t‖ := Complex.abs_re_le_norm _
          _ = ‖q - c.p₀‖ := by rw [norm_mul, Complex.norm_conj, c.e_t_norm, mul_one]
    have hq_lt_r2 : dist xy_q (0, 0) < r₂ := by
      have h1 : ‖q - c.p₀‖ < min r_f r₂ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_q_b
      have h2 : min r_f r₂ / 2 ≤ r₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      change ‖xy_q - (0 : ℝ × ℝ)‖ < r₂; rw [sub_zero]; linarith only [hq_norm, h1, h2, hr₂]
    have hfq0 : f q = 0 := hf_fr q (Metric.ball_subset_ball ((div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (half_le_self hr_f.le)) hz_q_b) hq
    have hgx_q : xy_q.1 = c.g xy_q.2 := by
      have hinv := hr₂_p hq_lt_r2
      have hFxy : F xy_q = (0, xy_q.2) := by rw [hF_def, hrot_q, hfq0]
      rw [hFxy] at hinv; rw [← hG_g xy_q.2]; exact (congrArg Prod.fst hinv).symm
    let xy_z : ℝ × ℝ := (c.g p.1 + p.2 / c.v p.1, p.1 - p.2 * deriv c.g p.1 / c.v p.1)
    have hrot_z : rot xy_z = z := by
      rw [hrot_def, ← hz_eq]; dsimp [xy_z, FermiChart.Psi, FermiChart.nu, FermiChart.v]; push_cast; ring
    have hdz_q : ‖xy_z - xy_q‖ ≤ ‖z - q‖ := by
      have hsub_eq : z - q = ((xy_z.1 - xy_q.1 : ℝ) : ℂ) * c.e_n + ((xy_z.2 - xy_q.2 : ℝ) : ℂ) * c.e_t := by
        rw [← hrot_z, ← hrot_q, hrot_def, hrot_def]; push_cast; ring
      have h1 : |xy_z.1 - xy_q.1| ≤ ‖z - q‖ := by
        have hre : ((z - q) * starRingEnd ℂ c.e_n).re = xy_z.1 - xy_q.1 := by
          rw [hsub_eq]; simp only [FermiChart.e_t, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
          linear_combination (xy_z.1 - xy_q.1) * hn1
        rw [← hre]
        calc _ ≤ ‖(z - q) * starRingEnd ℂ c.e_n‖ := Complex.abs_re_le_norm _
          _ = ‖z - q‖ := by rw [norm_mul, Complex.norm_conj, c.he_n, mul_one]
      have h2 : |xy_z.2 - xy_q.2| ≤ ‖z - q‖ := by
        have hre : ((z - q) * starRingEnd ℂ c.e_t).re = xy_z.2 - xy_q.2 := by
          rw [hsub_eq]; simp only [FermiChart.e_t, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
          linear_combination (xy_z.2 - xy_q.2) * hn1
        rw [← hre]
        calc _ ≤ ‖(z - q) * starRingEnd ℂ c.e_t‖ := Complex.abs_re_le_norm _
          _ = ‖z - q‖ := by rw [norm_mul, Complex.norm_conj, c.e_t_norm, mul_one]
      rw [Prod.norm_def, max_le_iff]; exact ⟨h1, h2⟩
    have hg_lip : |c.g xy_q.2 - c.g p.1| ≤ (1 / 100) * |xy_q.2 - p.1| := by
      have hy_mem : xy_q.2 ∈ Set.Icc (-c.ρ) c.ρ := by
        have h1 : |xy_q.2| ≤ ‖q - c.p₀‖ := (le_max_right _ _).trans hq_norm
        have hz1 : ‖z - c.p₀‖ < c.r_cov := by simpa [Metric.mem_ball, dist_eq_norm] using hz_b
        have h2 : ‖q - c.p₀‖ < c.r_cov + c.δ / 4 :=
          calc ‖q - c.p₀‖ = ‖(z - c.p₀) - (z - q)‖ := by ring_nf
            _ ≤ ‖z - c.p₀‖ + ‖z - q‖ := norm_sub_le _ _
            _ < c.r_cov + c.δ / 4 := add_lt_add hz1 hfar
        have hrc : c.r_cov ≤ c.δ / 4 := hr_cov_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact abs_le.mp (by linarith only [h1, h2, hrc, hδ_le_rho, c.hρ])
      exact (convex_Icc (-c.ρ) c.ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := c.g) (C := 1 / 100)
        (fun s hs => ((c.hg_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [hs.1, c.hρ], by linarith only [hs.2, c.hρ]⟩)).differentiableAt smTop_ne_zero).hasDerivAt.hasDerivWithinAt)
        (fun s hs => by simpa [Real.norm_eq_abs] using c.hg_slope s hs)
        ⟨by linarith only [hp.1.1, c.hρ], by linarith only [hp.1.2, c.hρ]⟩ hy_mem
    have h1 : |xy_z.1 - xy_q.1| ≤ ‖z - q‖ := (le_max_left _ _).trans hdz_q
    have h2 : |xy_z.2 - xy_q.2| ≤ ‖z - q‖ := (le_max_right _ _).trans hdz_q
    have hsl : |deriv c.g p.1| ≤ 1 / 100 := c.hg_slope p.1 ⟨by linarith only [hp.1.1, c.hρ], by linarith only [hp.1.2, c.hρ]⟩
    have hv_hi : c.v p.1 ≤ 1 + 1 / 100 := by
      have hsq : deriv c.g p.1 ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hsl 2).trans (by norm_num)
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hsq]⟩
    have htri : |xy_q.2 - p.1| ≤ ‖z - q‖ + (1 / 100) * (p.2 / c.v p.1) := by
      have hsplit : xy_q.2 - p.1 = (xy_q.2 - xy_z.2) + (-(p.2 * deriv c.g p.1 / c.v p.1)) := by dsimp [xy_z]; ring
      rw [hsplit]
      calc _ ≤ |xy_q.2 - xy_z.2| + |p.2 * deriv c.g p.1 / c.v p.1| := (abs_add_le _ _).trans (by rw [abs_neg])
        _ ≤ ‖z - q‖ + (p.2 / c.v p.1) * |deriv c.g p.1| := add_le_add (by rwa [abs_sub_comm]) (by
            rw [abs_div, abs_mul, abs_of_pos (c.v_pos p.1), abs_of_nonneg hp.2.1]; ring_nf; exact le_rfl)
        _ ≤ ‖z - q‖ + (1 / 100) * (p.2 / c.v p.1) := add_le_add le_rfl (by
            nlinarith only [hsl, div_nonneg hp.2.1 (c.v_pos p.1).le])
    have htau_eq : p.2 / c.v p.1 = (xy_z.1 - xy_q.1) + (c.g xy_q.2 - c.g p.1) := by dsimp [xy_z]; rw [hgx_q]; ring
    have htau_le : p.2 / c.v p.1 ≤ ‖z - q‖ + (1 / 100) * (‖z - q‖ + (1 / 100) * (p.2 / c.v p.1)) :=
      calc p.2 / c.v p.1 = (xy_z.1 - xy_q.1) + (c.g xy_q.2 - c.g p.1) := htau_eq
        _ ≤ |xy_z.1 - xy_q.1| + |c.g xy_q.2 - c.g p.1| := add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ ‖z - q‖ + (1 / 100) * |xy_q.2 - p.1| := add_le_add h1 hg_lip
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left htri (by norm_num))
    have hpv : p.2 / c.v p.1 ≤ (10100 / 9999) * ‖z - q‖ := by linarith only [htau_le]
    have hpm := mul_le_mul_of_nonneg_right hpv (c.v_pos p.1).le
    rw [div_mul_cancel₀ _ (c.v_pos p.1).ne'] at hpm
    nlinarith only [hpm, hv_hi, norm_nonneg (z - q)]

private lemma fermi_hinj {Ω : Set ℂ} (c0 : FermiChart Ω) (L₀ : (ℝ × ℝ) ≃L[ℝ] ℂ) {Mκ' : ℝ}
    (hMκ'_pos : 0 < Mκ') (hδ_M : c0.δ ≤ 1 / (8 * Mκ'))
    (hL0_10 : (L₀ : (ℝ × ℝ) →L[ℝ] ℂ) (1, 0) = c0.e_t) (hL0_01 : (L₀ : (ℝ × ℝ) →L[ℝ] ℂ) (0, 1) = c0.e_n)
    (hL0_app : ∀ q : ℝ × ℝ, L₀ q = (q.2 : ℂ) * c0.e_n + (q.1 : ℂ) * c0.e_t)
    (hMκ_bd : ∀ s ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ), |c0.kappa s| ≤ Mκ')
    (hsl_bd : ∀ s ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ), |deriv c0.g s| ≤ 1 / 100)
    {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ) ×ˢ Set.Ioo (-2 * c0.δ) (2 * c0.δ))
    (hp₂ : p₂ ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ) ×ˢ Set.Ioo (-2 * c0.δ) (2 * c0.δ))
    (heq : c0.Psi p₁ = c0.Psi p₂) : p₁ = p₂ := by
  have hM_le : ∀ p ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ) ×ˢ Set.Ioo (-2 * c0.δ) (2 * c0.δ),
      ‖fderiv ℝ (fun q => c0.Psi q - L₀ q) p‖ ≤ 1 / 2 := fun p hp => by
    have hsl : |deriv c0.g p.1| ≤ 1 / 100 := hsl_bd p.1 hp.1
    have hκ_p : |c0.kappa p.1| ≤ Mκ' := hMκ_bd p.1 hp.1
    have htk : |p.2 * c0.kappa p.1| ≤ 1 / 4 := by
      rw [abs_mul]
      have ht' : |p.2| ≤ 1 / (4 * Mκ') := by
        have h1 : |p.2| < 2 * c0.δ := abs_lt.mpr ⟨by linarith only [hp.2.1], hp.2.2⟩
        have h3 : 2 * (1 / (8 * Mκ')) = 1 / (4 * Mκ') := by ring
        linarith only [h1, hδ_M, h3]
      calc |p.2| * |c0.kappa p.1| ≤ (1 / (4 * Mκ')) * Mκ' := mul_le_mul ht' hκ_p (abs_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp [hMκ'_pos.ne']
    have hfd_psi := (c0.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp.1, Set.mem_univ _⟩)).differentiableAt smTop_ne_zero
    have hd_sub := hfd_psi.hasFDerivAt.sub L₀.hasFDerivAt
    have hds := c0.hasDerivAt_psi_s (p := p) hp.1
    have hdt' := c0.hasDerivAt_psi_tau (p := p)
    have hv1 : 1 ≤ c0.v p.1 := c0.v_ge_one p.1
    have hv_sub : |1 / c0.v p.1 - 1| ≤ 1 / 100 := by
      have hsq : deriv c0.g p.1 ^ 2 ≤ 1 / 10000 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hsl 2).trans (by norm_num)
      have hv_hi : c0.v p.1 ≤ 1 + 1 / 100 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        change 1 + deriv c0.g p.1 ^ 2 ≤ _; linarith only [hsq]
      rw [abs_le]; constructor
      · have : 1 / (1 + 1 / 100) ≤ 1 / c0.v p.1 := one_div_le_one_div_of_le (c0.v_pos p.1) hv_hi
        linarith only [this]
      · have : 1 / c0.v p.1 ≤ 1 := (div_le_one (c0.v_pos p.1)).mpr hv1
        linarith only [this]
    have hcol1 : ‖fderiv ℝ (fun q => c0.Psi q - L₀ q) p (1, 0)‖ ≤ 3 / 10 := by
      rw [show (fun q => c0.Psi q - L₀ q) = c0.Psi - ⇑L₀ from rfl, hd_sub.fderiv, sub_apply]
      have h1 : fderiv ℝ c0.Psi p (1, 0) = (c0.alpha p : ℂ) * c0.tauVec p.1 :=
        (hfd_psi.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hds
      rw [h1, hL0_10, c0.tauVec_eq p.1]
      have hvt : (c0.v p.1 : ℂ) * ((1 / c0.v p.1 : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr (c0.v_pos p.1).ne']
      have heq' : (c0.alpha p : ℂ) * (((1 / c0.v p.1 : ℝ) : ℂ) * (((deriv c0.g p.1 : ℝ) : ℂ) * c0.e_n + c0.e_t)) - c0.e_t =
          (((1 - p.2 * c0.kappa p.1) * deriv c0.g p.1 : ℝ) : ℂ) * c0.e_n - ((p.2 * c0.kappa p.1 : ℝ) : ℂ) * c0.e_t := by
        have hal' : (c0.alpha p : ℂ) = (1 - (p.2 : ℂ) * (c0.kappa p.1 : ℂ)) * (c0.v p.1 : ℂ) := by
          dsimp [FermiChart.alpha]; push_cast; ring
        rw [hal']; push_cast at hvt ⊢
        linear_combination (1 - (p.2 : ℂ) * (c0.kappa p.1 : ℂ)) * (((deriv c0.g p.1 : ℝ) : ℂ) * c0.e_n + c0.e_t) * hvt
      rw [heq']
      have htk_lo := (abs_le.mp htk).1; have htk_hi := (abs_le.mp htk).2
      calc _ ≤ ‖(((1 - p.2 * c0.kappa p.1) * deriv c0.g p.1 : ℝ) : ℂ) * c0.e_n‖ + ‖((p.2 * c0.kappa p.1 : ℝ) : ℂ) * c0.e_t‖ := norm_sub_le _ _
        _ = |1 - p.2 * c0.kappa p.1| * |deriv c0.g p.1| + |p.2 * c0.kappa p.1| := by
            rw [norm_mul, norm_mul, c0.he_n, c0.e_t_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        _ ≤ (5 / 4) * (1 / 100) + 1 / 4 := by
            have h1m : |1 - p.2 * c0.kappa p.1| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith only [htk_lo, htk_hi]
            exact add_le_add (mul_le_mul h1m hsl (abs_nonneg _) (by norm_num)) htk
        _ ≤ 3 / 10 := by norm_num
    have hcol2 : ‖fderiv ℝ (fun q => c0.Psi q - L₀ q) p (0, 1)‖ ≤ 1 / 10 := by
      rw [show (fun q => c0.Psi q - L₀ q) = c0.Psi - ⇑L₀ from rfl, hd_sub.fderiv, sub_apply]
      have h2 : fderiv ℝ c0.Psi p (0, 1) = c0.nu p.1 :=
        (hfd_psi.hasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (p.1, τ)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).unique hdt'
      rw [h2, hL0_01]
      have heq' : c0.nu p.1 - c0.e_n = ((1 / c0.v p.1 - 1 : ℝ) : ℂ) * c0.e_n - ((deriv c0.g p.1 / c0.v p.1 : ℝ) : ℂ) * c0.e_t := by
        have hnu : c0.nu p.1 = ((1 / c0.v p.1 : ℝ) : ℂ) * (c0.e_n - ((deriv c0.g p.1 : ℝ) : ℂ) * c0.e_t) := rfl
        rw [hnu]; push_cast; ring
      rw [heq']
      calc _ ≤ ‖((1 / c0.v p.1 - 1 : ℝ) : ℂ) * c0.e_n‖ + ‖((deriv c0.g p.1 / c0.v p.1 : ℝ) : ℂ) * c0.e_t‖ := norm_sub_le _ _
        _ = |1 / c0.v p.1 - 1| + |deriv c0.g p.1| / c0.v p.1 := by
            rw [norm_mul, norm_mul, c0.he_n, c0.e_t_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (c0.v_pos p.1)]
        _ ≤ 1 / 100 + 1 / 100 := add_le_add hv_sub ((div_le_self (abs_nonneg _) hv1).trans hsl)
        _ ≤ 1 / 10 := by norm_num
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => ?_
    have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_smul]
    calc _ ≤ ‖q.1 • fderiv ℝ (fun q => c0.Psi q - L₀ q) p (1, 0)‖ +
             ‖q.2 • fderiv ℝ (fun q => c0.Psi q - L₀ q) p (0, 1)‖ := norm_add_le _ _
      _ = |q.1| * ‖fderiv ℝ (fun q => c0.Psi q - L₀ q) p (1, 0)‖ +
          |q.2| * ‖fderiv ℝ (fun q => c0.Psi q - L₀ q) p (0, 1)‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖q‖ * (3 / 10) + ‖q‖ * (1 / 10) := add_le_add
          (mul_le_mul (le_max_left _ _) hcol1 (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (le_max_right _ _) hcol2 (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 / 2) * ‖q‖ := by linarith only [norm_nonneg q]
  have hcvx : Convex ℝ (Set.Ioo (-2 * c0.ρ) (2 * c0.ρ) ×ˢ Set.Ioo (-2 * c0.δ) (2 * c0.δ)) :=
    (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hmvt := hcvx.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun q => c0.Psi q - L₀ q) (f' := fun p => fderiv ℝ (fun q => c0.Psi q - L₀ q) p) (C := 1 / 2)
    (fun p hp => by
      have hpm : p ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ) ×ˢ Set.univ := ⟨hp.1, Set.mem_univ _⟩
      have h1 : HasFDerivAt c0.Psi (fderiv ℝ c0.Psi p) p :=
        ((c0.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hpm)).differentiableAt smTop_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt (fun q => L₀ q) (L₀.toContinuousLinearMap) p := L₀.toContinuousLinearMap.hasFDerivAt
      have hsub := h1.sub h2
      exact (hsub.congr_fderiv hsub.fderiv.symm).hasFDerivWithinAt)
    hM_le hp₂ hp₁
  have hL_lb : ‖p₁ - p₂‖ ≤ ‖L₀ (p₁ - p₂)‖ := by
    have hns : c0.e_n.re ^ 2 + c0.e_n.im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, c0.he_n]; norm_num
    have hL_norm : ‖L₀ (p₁ - p₂)‖ ^ 2 = (p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2 := by
      rw [hL0_app, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [FermiChart.e_t, Prod.fst_sub, Prod.snd_sub, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
      linear_combination ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) * hns
    have hmax : ‖p₁ - p₂‖ ^ 2 ≤ ‖L₀ (p₁ - p₂)‖ ^ 2 := by
      rw [hL_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
      rcases le_total |p₁.1 - p₂.1| |p₁.2 - p₂.2| with h | h
      · rw [max_eq_right h, sq_abs]; linarith only [sq_nonneg (p₁.1 - p₂.1)]
      · rw [max_eq_left h, sq_abs]; linarith only [sq_nonneg (p₁.2 - p₂.2)]
    nlinarith only [hmax, norm_nonneg (p₁ - p₂), norm_nonneg (L₀ (p₁ - p₂))]
  have hsub0 : c0.Psi p₁ - L₀ p₁ - (c0.Psi p₂ - L₀ p₂) = -L₀ (p₁ - p₂) := by
    rw [heq, map_sub]; ring
  rw [hsub0, norm_neg] at hmvt
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hL_lb, hmvt, norm_nonneg (p₁ - p₂)]))

/-- Existence of a local `GoodFermiChart` centered at any boundary point `p₀ ∈ frontier Ω`
    using the 1D implicit function theorem on `(x, y) ↦ (f(p₀ + x e_n + y e_t), y)`. -/
lemma exists_good_fermi_chart {Ω : Set ℂ} (hΩ : SmoothDom Ω) {p₀ : ℂ} (hp₀ : p₀ ∈ frontier Ω) :
    ∃ c : GoodFermiChart Ω, c.p₀ = p₀ := by
  obtain ⟨f, r_f, hr_f, hf_cd, hf0, hgrad, hf_iff⟩ := hΩ.2.2.2 p₀ hp₀
  let gx := dx f p₀; let gy := dy f p₀
  let gn := Real.sqrt (gx ^ 2 + gy ^ 2)
  have hgn_pos : 0 < gn := Real.sqrt_pos.mpr (by
    rcases hgrad with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h))
  let e_n : ℂ := ((-gx / gn : ℝ) : ℂ) + ((-gy / gn : ℝ) : ℂ) * Complex.I
  let e_t : ℂ := Complex.I * e_n
  have he_n : ‖e_n‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hns : gx ^ 2 + gy ^ 2 = gn ^ 2 := (Real.sq_sqrt (by positivity)).symm
    simp only [e_n, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, zero_add]
    rw [show (-gx / gn) * (-gx / gn) + (-gy / gn) * (-gy / gn) = (gx ^ 2 + gy ^ 2) / gn ^ 2 by ring,
        hns, div_self (pow_ne_zero 2 hgn_pos.ne'), Real.sqrt_one]
  let rot : ℝ × ℝ → ℂ := fun q => p₀ + (q.1 : ℂ) * e_n + (q.2 : ℂ) * e_t
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (f (rot q), q.2)
  have hrot_cd : ContDiff ℝ smTop rot :=
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hF_cd : ContDiff ℝ smTop F := (hf_cd.comp hrot_cd).prodMk contDiff_snd
  have hF0 : F (0, 0) = (0, 0) := by simp [F, rot, hf0]
  have hdf : ∀ v : ℂ, fderiv ℝ f p₀ v = v.re * gx + v.im * gy := fun v => by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [map_add, show (v.re : ℂ) = v.re • (1 : ℂ) by simp,
        show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp [Complex.real_smul],
        map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hf_cd.differentiable smTop_ne_zero p₀),
        ← dy_eq_fderiv (hf_cd.differentiable smTop_ne_zero p₀)]
  have hdn : fderiv ℝ f p₀ e_n = -gn := by
    rw [hdf e_n]
    have hns : gx ^ 2 + gy ^ 2 = gn ^ 2 := (Real.sq_sqrt (by positivity)).symm
    simp only [e_n, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, zero_add]
    field_simp [hgn_pos.ne']; linarith only [hns]
  have hdt : fderiv ℝ f p₀ e_t = 0 := by
    rw [hdf e_t]
    simp only [e_t, e_n, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, zero_add]
    ring
  let L_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun q => (-gn * q.1, q.2)
        invFun := fun q => (-q.1 / gn, q.2)
        map_add' := fun a b => by ext <;> dsimp <;> ring
        map_smul' := fun r a => by ext <;> dsimp <;> ring
        left_inv := fun q => by ext <;> dsimp <;> field_simp [hgn_pos.ne']
        right_inv := fun q => by ext <;> dsimp <;> field_simp [hgn_pos.ne'] }
  have hF_deriv : HasStrictFDerivAt F (L_equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) := by
    have hfd := (hF_cd.contDiffAt (x := (0, 0))).hasStrictFDerivAt (hF_cd.differentiable smTop_ne_zero (0, 0)).hasFDerivAt smTop_ne_zero
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun q => Prod.ext ?_ ?_)
    · have hlin : HasDerivAt (fun t : ℝ => (t * q.1, t * q.2)) q 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const q.1).congr_deriv (one_mul _)).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const q.2).congr_deriv (one_mul _))
      have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (by simpa only [zero_mul] using (hF_cd.differentiable smTop_ne_zero (0, 0)).hasFDerivAt) hlin
      have hf1 : HasDerivAt (fun t : ℝ => f (rot (t * q.1, t * q.2))) (fderiv ℝ F (0, 0) q).1 0 :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
      have hrot_d : HasDerivAt (fun t : ℝ => rot (t * q.1, t * q.2)) ((q.1 : ℂ) * e_n + (q.2 : ℂ) * e_t) 0 := by
        have : (fun t : ℝ => rot (t * q.1, t * q.2)) = fun t : ℝ => p₀ + (t : ℂ) * ((q.1 : ℂ) * e_n + (q.2 : ℂ) * e_t) :=
          funext fun t => by dsimp [rot]; push_cast; ring
        rw [this]
        exact ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const _).const_add p₀ |>.congr_deriv (by simp)
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (by simpa [rot] using (hf_cd.differentiable smTop_ne_zero p₀).hasFDerivAt) hrot_d
      have hval := hf1.unique hcomp
      rw [hval, map_add, show (q.1 : ℂ) * e_n = q.1 • e_n from (Complex.real_smul ..).symm,
          show (q.2 : ℂ) * e_t = q.2 • e_t from (Complex.real_smul ..).symm,
          map_smul, map_smul, smul_eq_mul, smul_eq_mul, hdn, hdt]
      change q.1 * -gn + q.2 * 0 = -gn * q.1; ring
    · have hlin : HasDerivAt (fun t : ℝ => (t * q.1, t * q.2)) q 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const q.1).congr_deriv (one_mul _)).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const q.2).congr_deriv (one_mul _))
      have hd := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (by simpa only [zero_mul] using (hF_cd.differentiable smTop_ne_zero (0, 0)).hasFDerivAt) hlin
      have hf2 : HasDerivAt (fun t : ℝ => t * q.2) (fderiv ℝ F (0, 0) q).2 0 :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
      have hval := hf2.unique (((hasDerivAt_id (0 : ℝ)).mul_const q.2).congr_deriv (one_mul _))
      exact hval
  -- Local inverse `G` gives graph `g(s) = (G (0, s)).1` with `g(0) = 0`, `g'(0) = 0`.
  let G := hF_deriv.localInverse F L_equiv (0, 0)
  have hG_cd : ContDiffAt ℝ smTop G (0, 0) := by
    have := (hF_cd.contDiffAt (x := (0, 0))).to_localInverse (hF_deriv.hasFDerivAt) smTop_ne_zero
    rwa [hF0] at this
  let g : ℝ → ℝ := fun s => (G (0, s)).1
  have hG0 : G (0, 0) = (0, 0) := by
    have := hF_deriv.localInverse_apply_image
    rw [hF0] at this; exact this
  have hg0 : g 0 = 0 := congrArg Prod.fst hG0
  have hG_right : ∀ᶠ y in 𝓝 (0, 0), F (G y) = y := by
    have := hF_deriv.eventually_right_inverse; rwa [hF0] at this
  have hG_left : ∀ᶠ q in 𝓝 (0, 0), G (F q) = q := hF_deriv.eventually_left_inverse
  have hG_cd_ev : ∀ᶠ y in 𝓝 (0, 0), ContDiffAt ℝ smTop G y := by
    have hF_fd_c : Continuous (fderiv ℝ F) := hF_cd.continuous_fderiv smTop_ne_zero
    have hdet_c : Continuous (fun q : ℝ × ℝ => (fderiv ℝ F q).toLinearMap |> fun L => (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1) := by
      have hc1 : Continuous (fun q => fderiv ℝ F q (1, 0)) := hF_fd_c.clm_apply continuous_const
      have hc2 : Continuous (fun q => fderiv ℝ F q (0, 1)) := hF_fd_c.clm_apply continuous_const
      exact ((continuous_fst.comp hc1).mul (continuous_snd.comp hc2)).sub ((continuous_snd.comp hc1).mul (continuous_fst.comp hc2))
    have hdet0 : (fderiv ℝ F (0, 0) (1, 0)).1 * (fderiv ℝ F (0, 0) (0, 1)).2 - (fderiv ℝ F (0, 0) (1, 0)).2 * (fderiv ℝ F (0, 0) (0, 1)).1 ≠ 0 := by
      rw [hF_deriv.hasFDerivAt.fderiv]; simp [L_equiv]; linarith only [hgn_pos]
    have hdet_ne : ∀ᶠ q in 𝓝 (0, 0),
        (fderiv ℝ F q (1, 0)).1 * (fderiv ℝ F q (0, 1)).2 - (fderiv ℝ F q (1, 0)).2 * (fderiv ℝ F q (0, 1)).1 ≠ 0 :=
      hdet_c.continuousAt.eventually_ne hdet0
    have hG_t : Tendsto G (𝓝 (0, 0)) (𝓝 (0, 0)) := by
      simpa only [hG0] using hG_cd.continuousAt.tendsto
    have hG_inv_eq : ∀ᶠ y in 𝓝 (0, 0), ∀ᶠ q in 𝓝 (G y), G (F q) = q :=
      hG_t.eventually (by
        have hopen : ∃ r > 0, ∀ q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r, G (F q) = q := Metric.eventually_nhds_iff.mp hG_left
        obtain ⟨r, hr, hrp⟩ := hopen
        exact Filter.eventually_of_mem (Metric.ball_mem_nhds (0, 0) hr) fun q hq =>
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun x hx => hrp x hx)
    filter_upwards [hG_right, hG_t.eventually hdet_ne, hG_inv_eq] with y hy_r hy_det hy_l
    set a := (fderiv ℝ F (G y) (1, 0)).1; set b := (fderiv ℝ F (G y) (0, 1)).1
    set c' := (fderiv ℝ F (G y) (1, 0)).2; set d := (fderiv ℝ F (G y) (0, 1)).2
    set Δ := a * d - c' * b
    have hΔ : Δ ≠ 0 := hy_det
    let Ly : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => (a * v.1 + b * v.2, c' * v.1 + d * v.2)
        invFun := fun w => ((d * w.1 - b * w.2) / Δ, (-c' * w.1 + a * w.2) / Δ)
        map_add' := fun u v => by ext <;> dsimp <;> ring
        map_smul' := fun r u => by ext <;> dsimp <;> ring
        left_inv := fun v => by
          ext <;> dsimp only
          · rw [show d * (a * v.1 + b * v.2) - b * (c' * v.1 + d * v.2) = Δ * v.1 by dsimp [Δ]; ring, mul_div_cancel_left₀ _ hΔ]
          · rw [show -c' * (a * v.1 + b * v.2) + a * (c' * v.1 + d * v.2) = Δ * v.2 by dsimp [Δ]; ring, mul_div_cancel_left₀ _ hΔ]
        right_inv := fun w => by
          ext <;> dsimp only
          · rw [show a * ((d * w.1 - b * w.2) / Δ) + b * ((-c' * w.1 + a * w.2) / Δ) =
              (a * d - c' * b) * w.1 / Δ by ring, show a * d - c' * b = Δ from rfl, mul_div_cancel_left₀ _ hΔ]
          · rw [show c' * ((d * w.1 - b * w.2) / Δ) + d * ((-c' * w.1 + a * w.2) / Δ) =
              (a * d - c' * b) * w.2 / Δ by ring, show a * d - c' * b = Δ from rfl, mul_div_cancel_left₀ _ hΔ] }
    have hLy_eq : fderiv ℝ F (G y) = (Ly : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := ContinuousLinearMap.ext fun v => by
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]; ext <;> simp [Ly, a, b, c', d] <;> ring
    have hFy_fd : HasStrictFDerivAt F (Ly : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (G y) := by
      rw [← hLy_eq]; exact (hF_cd.contDiffAt (x := G y)).hasStrictFDerivAt (hF_cd.differentiable smTop_ne_zero (G y)).hasFDerivAt smTop_ne_zero
    have hloc_cd : ContDiffAt ℝ smTop (hFy_fd.localInverse F Ly (G y)) y := by
      have := (hF_cd.contDiffAt (x := G y)).to_localInverse hFy_fd.hasFDerivAt smTop_ne_zero
      rwa [hy_r] at this
    have hev_eq : G =ᶠ[𝓝 y] hFy_fd.localInverse F Ly (G y) := by
      have hri : ∀ᶠ z in 𝓝 y, F (hFy_fd.localInverse F Ly (G y) z) = z := by
        have := hFy_fd.eventually_right_inverse; rwa [hy_r] at this
      have hlt : Tendsto (hFy_fd.localInverse F Ly (G y)) (𝓝 y) (𝓝 (G y)) := by
        have := hFy_fd.localInverse_apply_image; rw [hy_r] at this
        have hc := hloc_cd.continuousAt.tendsto; rwa [this] at hc
      filter_upwards [hri, hlt.eventually hy_l] with z hzr hzl
      have : G (F (hFy_fd.localInverse F Ly (G y) z)) = hFy_fd.localInverse F Ly (G y) z := hzl
      rw [hzr] at this; exact this
    exact hloc_cd.congr_of_eventuallyEq hev_eq
  have hg_cd0 : ContDiffAt ℝ smTop g 0 :=
    contDiffAt_fst.comp 0 (hG_cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  have hderiv_g_cd0 : ContDiffAt ℝ smTop (deriv g) 0 := by
    have hcd_ev : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ smTop g s :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hG_cd_ev).mono fun s hs =>
        contDiffAt_fst.comp s (hs.comp s (contDiffAt_const.prodMk contDiffAt_id))
    have hfd_cd : ContDiffAt ℝ smTop (fun s => fderiv ℝ g s 1) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hg_cd0.fderiv_right (by change smTop + 1 ≤ smTop; rfl))
    exact hfd_cd.congr_of_eventuallyEq (hcd_ev.mono fun s hs =>
      (hs.differentiableAt smTop_ne_zero).hasFDerivAt.hasDerivAt.deriv.symm)
  have hg'_0 : deriv g 0 = 0 := by
    have h1 : HasDerivAt (fun s => f (rot (g s, s))) 0 0 := by
      have hev : (fun s => f (rot (g s, s))) =ᶠ[𝓝 0] fun _ => 0 := by
        have ht : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝 0) (𝓝 (0, 0)) :=
          (continuous_const.prodMk continuous_id).continuousAt.tendsto
        exact (ht.eventually hG_right).mono fun s hs => by
          have hs1 : f (rot (G (0, s))) = 0 := congrArg Prod.fst hs
          have hs2 : (G (0, s)).2 = s := congrArg Prod.snd hs
          change f (rot ((G (0, s)).1, s)) = 0
          have hpair : ((G (0, s)).1, s) = G (0, s) := Prod.ext rfl hs2.symm
          rw [hpair]; exact hs1
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    have hg_hd : HasDerivAt g (deriv g 0) 0 := (hg_cd0.differentiableAt smTop_ne_zero).hasDerivAt
    have h2 : HasDerivAt (fun s => rot (g s, s)) (((deriv g 0 : ℝ) : ℂ) * e_n + e_t) 0 := by
      have ha : HasDerivAt (fun s : ℝ => ((g s : ℝ) : ℂ) * e_n) (((deriv g 0 : ℝ) : ℂ) * e_n) 0 :=
        (hg_hd.ofReal_comp).mul_const e_n
      have hb : HasDerivAt (fun s : ℝ => (s : ℂ) * e_t) e_t 0 :=
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const e_t).congr_deriv (by simp)
      have heq_r : (fun s => rot (g s, s)) = fun s => p₀ + ((g s : ℝ) : ℂ) * e_n + (s : ℂ) * e_t := rfl
      rw [heq_r]
      exact (ha.const_add p₀).add hb
    have h3 : HasDerivAt (fun s => f (rot (g s, s))) (-gn * deriv g 0) 0 := by
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (by simpa [rot, hg0] using (hf_cd.differentiable smTop_ne_zero p₀).hasFDerivAt) h2
      refine hcomp.congr_deriv ?_
      rw [map_add, show ((deriv g 0 : ℝ) : ℂ) * e_n = deriv g 0 • e_n from (Complex.real_smul ..).symm,
          map_smul, smul_eq_mul, hdn, hdt]; ring
    have := h3.unique h1
    nlinarith only [this, hgn_pos]
  -- Choose `ρ_0 > 0` where `g` is `C^∞`, satisfies `F (g s, s) = (0, s)`, and `|g'(s)| ≤ 1/100`.
  have hg_ev_eq : ∀ᶠ s : ℝ in 𝓝 0, f (rot (g s, s)) = 0 := by
    have ht : Tendsto (fun s : ℝ => ((0 : ℝ), s)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact (ht.eventually hG_right).mono fun s hs => by
      have hs1 : f (rot (G (0, s))) = 0 := congrArg Prod.fst hs
      have hs2 : (G (0, s)).2 = s := congrArg Prod.snd hs
      change f (rot ((G (0, s)).1, s)) = 0
      have hpair : ((G (0, s)).1, s) = G (0, s) := Prod.ext rfl hs2.symm
      rw [hpair]; exact hs1
  have hg_ev_cd : ∀ᶠ s : ℝ in 𝓝 0, ContDiffAt ℝ smTop g s :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hG_cd_ev).mono fun s hs =>
      contDiffAt_fst.comp s (hs.comp s (contDiffAt_const.prodMk contDiffAt_id))
  have hg_ev_sl : ∀ᶠ s : ℝ in 𝓝 0, |deriv g s| ≤ 1 / 100 := by
    have hc : ContinuousAt (deriv g) 0 := hderiv_g_cd0.continuousAt
    exact (Metric.tendsto_nhds.mp hc.tendsto (1 / 100) (by norm_num)).mono fun s hs => by
      rw [Real.dist_eq, hg'_0, sub_zero] at hs; exact hs.le
  obtain ⟨r₁, hr₁, hr₁_p⟩ := Metric.eventually_nhds_iff.mp (hg_ev_cd.and (hg_ev_eq.and hg_ev_sl))
  -- Also ensure `G` is defined near `(0, 0)` so we get a radius `r_loc` where `f(rot(x, y)) = 0 → x = g(y)`.
  obtain ⟨r₂, hr₂, hr₂_p⟩ := Metric.eventually_nhds_iff.mp hG_left
  let ρ_pre : ℝ := min (r₁ / 4) (min (r_f / 8) (r₂ / 8))
  have hρ_pre : 0 < ρ_pre := by positivity
  -- Build temporary chart parameters `(ρ, δ)` small enough that `1/2 ≤ α ≤ 2`, `Ψ ∈ ball p₀ r_f`,
  -- `∂_τ (f ∘ Ψ) ≤ -gn / 2`, and `‖(DΨ - L₀)(u, v)‖ ≤ (1/2) ‖(u, v)‖`.
  have base_g_cd : ContDiffOn ℝ smTop g (Set.Ioo (-2 * ρ_pre) (2 * ρ_pre)) := fun s hs => by
    have hd : dist s 0 < r₁ := by
      have : |s| < 2 * ρ_pre := abs_lt.mpr ⟨by linarith only [hs.1], hs.2⟩
      have hρ1 : ρ_pre ≤ r₁ / 4 := min_le_left _ _
      rw [Real.dist_eq, sub_zero]; linarith only [this, hρ1, hr₁]
    exact (hr₁_p hd).1.contDiffWithinAt
  have hκ_pre_cd : ContDiffOn ℝ smTop (fun s => deriv (deriv g) s / Real.sqrt (1 + deriv g s ^ 2) ^ 3)
      (Set.Ioo (-2 * ρ_pre) (2 * ρ_pre)) := by
    have hd1 : ContDiffOn ℝ smTop (deriv g) (Set.Ioo (-2 * ρ_pre) (2 * ρ_pre)) := by
      have hsm : smTop + 1 = smTop := by
        change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
      refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
        (base_g_cd.fderiv_of_isOpen isOpen_Ioo (by rw [hsm]))).congr fun s hs => ?_
      exact ((base_g_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt smTop_ne_zero).hasFDerivAt.hasDerivAt.deriv.symm
    have hd2 : ContDiffOn ℝ smTop (deriv (deriv g)) (Set.Ioo (-2 * ρ_pre) (2 * ρ_pre)) := by
      have hsm : smTop + 1 = smTop := by
        change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
      refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
        (hd1.fderiv_of_isOpen isOpen_Ioo (by rw [hsm]))).congr fun s hs => ?_
      exact ((hd1.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt smTop_ne_zero).hasFDerivAt.hasDerivAt.deriv.symm
    exact hd2.div (((contDiffOn_const.add (hd1.pow 2)).sqrt fun _ _ => by positivity).pow 3)
      fun _ _ => by positivity
  obtain ⟨Mκ, hMκ⟩ := (isCompact_Icc (a := -ρ_pre) (b := ρ_pre)).exists_bound_of_continuousOn
    (hκ_pre_cd.continuousOn.mono fun s hs => ⟨by linarith only [hs.1, hρ_pre], by linarith only [hs.2, hρ_pre]⟩)
  let Mκ' := max 1 Mκ
  let ρ : ℝ := ρ_pre / 2
  have hρ_pos : 0 < ρ := half_pos hρ_pre
  let ν_g : ℝ → ℂ := fun s =>
    ((1 / Real.sqrt (1 + deriv g s ^ 2) : ℝ) : ℂ) * (e_n - ((deriv g s : ℝ) : ℂ) * e_t)
  let Ψ_g : ℝ × ℝ → ℂ := fun p => p₀ + ((g p.1 : ℂ) * e_n + (p.1 : ℂ) * e_t) + (p.2 : ℂ) * ν_g p.1
  let hfn : ℝ × ℝ → ℝ := fun p => fderiv ℝ f (Ψ_g p) (ν_g p.1)
  have hν_cont0 : ContinuousAt ν_g 0 := by
    have hd1 : ContinuousAt (deriv g) 0 := hderiv_g_cd0.continuousAt
    have hsq_pos : 0 < Real.sqrt (1 + deriv g 0 ^ 2) := Real.sqrt_pos.mpr (by linarith only [sq_nonneg (deriv g 0)])
    have hinv : ContinuousAt (fun s => 1 / Real.sqrt (1 + deriv g s ^ 2)) 0 :=
      continuousAt_const.div ((continuousAt_const.add (hd1.pow 2)).sqrt) hsq_pos.ne'
    have hvec : ContinuousAt (fun s => e_n - ((deriv g s : ℝ) : ℂ) * e_t) 0 :=
      continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt.comp hd1).mul continuousAt_const)
    exact (Complex.continuous_ofReal.continuousAt.comp hinv).mul hvec
  have hΨ_cont : ContinuousAt Ψ_g (0, 0) := by
    have hgc : ContinuousAt (fun p : ℝ × ℝ => g p.1) (0, 0) :=
      ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hg_cd0.continuousAt continuousAt_fst
    have hνp : ContinuousAt (fun p : ℝ × ℝ => ν_g p.1) (0, 0) :=
      ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hν_cont0 continuousAt_fst
    exact (continuousAt_const.add (((Complex.continuous_ofReal.continuousAt.comp hgc).mul continuousAt_const).add
      ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).mul continuousAt_const))).add
      ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).mul hνp)
  have hν0 : ν_g 0 = e_n := by simp [ν_g, hg'_0]
  have hh_cont : ContinuousAt hfn (0, 0) := by
    have hfd_c : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ f (Ψ_g p)) (0, 0) :=
      ((hf_cd.continuous_fderiv smTop_ne_zero).continuousAt).comp hΨ_cont
    have hνp : ContinuousAt (fun p : ℝ × ℝ => ν_g p.1) (0, 0) :=
      ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hν_cont0 continuousAt_fst
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℝ)).continuous.continuousAt.comp (hfd_c.prodMk hνp)
  have hh0 : hfn (0, 0) = -gn := by dsimp [hfn]; simp [Ψ_g, hg0, hν0, hdn]
  obtain ⟨r₃, hr₃, hr₃_p⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp hh_cont.tendsto (gn / 2) (half_pos hgn_pos)).and
     (Metric.tendsto_nhds.mp hΨ_cont.tendsto (min r_f r₂ / 2) (by positivity)))
  let δ : ℝ := min (1 / (8 * Mκ')) (min (r₃ / 8) (min (r_f / 8) (min (r₂ / 8) ρ)))
  let ρ' : ℝ := min ρ (r₃ / 8)
  have hρ'_pos : 0 < ρ' := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hbase_sub : Set.Ioo (-2 * ρ') (2 * ρ') ⊆ Set.Ioo (-2 * ρ_pre) (2 * ρ_pre) := fun s hs => by
    have hρ'le : ρ' ≤ ρ := min_le_left ρ (r₃ / 8)
    have hρeq : ρ = ρ_pre / 2 := rfl
    exact ⟨by linarith only [hs.1, hρ'le, hρeq, hρ_pos], by linarith only [hs.2, hρ'le, hρeq, hρ_pos]⟩
  -- Build `FermiChart` and compute `M_α` on compact `[-ρ', ρ'] × [-δ, δ]`.
  let c0 : FermiChart Ω :=
    { p₀ := p₀, e_n := e_n, he_n := he_n, ρ := ρ', δ := δ, hρ := hρ'_pos, hδ := hδ_pos,
      r_cov := 1, hr_cov := one_pos, g := g, hg_cd := base_g_cd.mono hbase_sub,
      hg_slope := fun s hs => (hr₁_p (by
        rw [Real.dist_eq, sub_zero]
        have h1 : |s| ≤ ρ' := abs_le.mpr hs
        have h2 : ρ' ≤ ρ := min_le_left ρ (r₃ / 8)
        have hρeq : ρ = ρ_pre / 2 := rfl
        have h3 : ρ_pre ≤ r₁ / 4 := min_le_left (r₁ / 4) (min (r_f / 8) (r₂ / 8))
        linarith only [h1, h2, hρeq, h3, hρ_pre, hr₁])).2.2,
      hM_α := 1, hhM_α := le_rfl }
  obtain ⟨M1, M2, M3, M4, hM1234⟩ := exists_fermi_alpha_bounds c0
  let M_α : ℝ := max Mκ' (max (max M1 M2) (max M3 M4))
  -- Open-neighborhood property of `Ψ` at `(0, 0)` gives `r_cov > 0`!
  let L₀ : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun q => (q.2 : ℂ) * e_n + (q.1 : ℂ) * e_t
        invFun := fun z => ((z * starRingEnd ℂ e_t).re, (z * starRingEnd ℂ e_n).re)
        map_add' := fun a b => by
          change ((a.2 + b.2 : ℝ) : ℂ) * e_n + ((a.1 + b.1 : ℝ) : ℂ) * e_t =
            ((a.2 : ℂ) * e_n + (a.1 : ℂ) * e_t) + ((b.2 : ℂ) * e_n + (b.1 : ℂ) * e_t)
          push_cast; ring
        map_smul' := fun r a => by simp [Complex.real_smul]; ring
        left_inv := fun q => by
          have hn1 : e_n.re ^ 2 + e_n.im ^ 2 = 1 := by
            rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, he_n]; norm_num
          ext
          · simp only [e_t, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
            linear_combination q.1 * hn1
          · simp only [e_t, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
            linear_combination q.2 * hn1
        right_inv := fun z => by
          have hn1 : e_n.re ^ 2 + e_n.im ^ 2 = 1 := by
            rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, he_n]; norm_num
          apply Complex.ext
          · simp only [e_t, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
            linear_combination z.re * hn1
          · simp only [e_t, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
            linear_combination z.im * hn1 }
  have hΨ_strict : HasStrictFDerivAt c0.Psi (L₀ : (ℝ × ℝ) →L[ℝ] ℂ) (0, 0) := by
    have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Ioo (-2 * ρ') (2 * ρ') ×ˢ Set.univ :=
      ⟨⟨by linarith only [hρ'_pos], by linarith only [hρ'_pos]⟩, Set.mem_univ _⟩
    have hψ_at : ContDiffAt ℝ smTop c0.Psi (0, 0) :=
      c0.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds h0_mem)
    have hfd := hψ_at.hasStrictFDerivAt (hψ_at.differentiableAt smTop_ne_zero).hasFDerivAt smTop_ne_zero
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    have hds := c0.hasDerivAt_psi_s (p := (0, 0)) ⟨by linarith only [hρ'_pos], by linarith only [hρ'_pos]⟩
    have hdt' := c0.hasDerivAt_psi_tau (p := (0, 0))
    have hx : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
    have hy : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) ((0 : ℝ), (1 : ℝ)) 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)
    have h1 : fderiv ℝ c0.Psi (0, 0) (1, 0) = e_t := by
      have hd1 : HasDerivAt (fun s : ℝ => c0.Psi (s, 0)) (fderiv ℝ c0.Psi (0, 0) (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, (0 : ℝ))) (0 : ℝ) hfd.hasFDerivAt hx
      have h := hd1.unique hds
      simpa [FermiChart.alpha, FermiChart.v, FermiChart.tauVec, FermiChart.nu, c0, hg'_0, e_t] using h
    have h2 : fderiv ℝ c0.Psi (0, 0) (0, 1) = e_n := by
      have hd2 : HasDerivAt (fun t : ℝ => c0.Psi (0, t)) (fderiv ℝ c0.Psi (0, 0) (0, 1)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((0 : ℝ), t)) (0 : ℝ) hfd.hasFDerivAt hy
      have h := hd2.unique hdt'
      simpa [FermiChart.nu, FermiChart.v, c0, hg'_0] using h
    have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hq]
    rw [map_add, map_smul, map_smul, h1, h2, Complex.real_smul, Complex.real_smul]
    change _ = (q.2 : ℂ) * e_n + (q.1 : ℂ) * e_t; ring
  let hΨ_loc := hΨ_strict.toOpenPartialHomeomorph c0.Psi
  have hPsi_zero : ∀ s : ℝ, c0.Psi (s, 0) = rot (g s, s) := fun s => by
    dsimp [c0, FermiChart.Psi, FermiChart.e_t, rot, e_t]
    simp only [zero_mul, add_zero, add_assoc]
  have hΨ0 : c0.Psi (0, 0) = p₀ := by rw [hPsi_zero, hg0]; simp [rot]
  have hbox_nhds : Set.Ioo (-ρ' / 2) (ρ' / 2) ×ˢ Set.Ioo (-δ / 2) (δ / 2) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by rw [neg_div]; exact neg_lt_zero.mpr (half_pos hρ'_pos), half_pos hρ'_pos⟩,
       ⟨by rw [neg_div]; exact neg_lt_zero.mpr (half_pos hδ_pos), half_pos hδ_pos⟩⟩
  obtain ⟨r_cov0, hr_cov0, hr_cov0_p⟩ := local_inv_ball_subset hΨ_strict hΨ0 hbox_nhds
  let r_cov : ℝ := min r_cov0 (min (r_f / 4) (min (δ / 4) (r₂ / 4)))
  have hr_cov_pos : 0 < r_cov :=
    lt_min hr_cov0 (lt_min (div_pos hr_f r_four_pos) (lt_min (div_pos hδ_pos r_four_pos) (div_pos hr₂ r_four_pos)))
  have hball_box : ∀ q ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ) ×ˢ Set.Ioo (-2 * c0.δ) (2 * c0.δ), c0.Psi q ∈ Metric.ball c0.p₀ r_f := fun q hq => by
    have hpd : dist q (0, 0) < r₃ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have h1 : |q.1| < 2 * ρ' := abs_lt.mpr ⟨by linarith only [hq.1.1], hq.1.2⟩
      have h2 : ρ' ≤ r₃ / 8 := min_le_right ρ (r₃ / 8)
      have h3 : |q.2| < 2 * δ := abs_lt.mpr ⟨by linarith only [hq.2.1], hq.2.2⟩
      have h4 : δ ≤ r₃ / 8 := (min_le_right (1 / (8 * Mκ')) _).trans (min_le_left (r₃ / 8) _)
      exact ⟨by linarith only [h1, h2, hr₃], by linarith only [h3, h4, hr₃]⟩
    have := (hr₃_p hpd).2
    rw [show Ψ_g (0, 0) = p₀ by simp [Ψ_g, hg0]] at this
    exact this.trans_le ((div_le_div_of_nonneg_right (min_le_left r_f r₂) (by norm_num)).trans (half_le_self hr_f.le))
  have hf_s0 : ∀ s ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ), f (c0.Psi (s, 0)) = 0 := fun s hs => by
    rw [hPsi_zero]
    exact (hr₁_p (by
      rw [Real.dist_eq, sub_zero]
      have h1 : |s| < 2 * ρ' := abs_lt.mpr ⟨by linarith only [hs.1], hs.2⟩
      have h2 : 2 * ρ' ≤ ρ_pre := (mul_le_mul_of_nonneg_left (min_le_left ρ (r₃ / 8)) (by norm_num)).trans_eq (by dsimp [ρ]; ring)
      have h3 : ρ_pre ≤ r₁ / 4 := min_le_left _ _
      linarith only [h1, h2, h3, hr₁])).2.1
  have hder_neg : ∀ s ∈ Set.Ioo (-2 * c0.ρ) (2 * c0.ρ), ∀ τ ∈ Set.Ioo (-2 * c0.δ) (2 * c0.δ),
      fderiv ℝ f (c0.Psi (s, τ)) (c0.nu s) < 0 := fun s hs τ hτ => by
    have hpd : dist (s, τ) (0, 0) < r₃ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      have h1 : |s| < 2 * ρ' := abs_lt.mpr ⟨by linarith only [hs.1], hs.2⟩
      have h2 : ρ' ≤ r₃ / 8 := min_le_right ρ (r₃ / 8)
      have h3 : |τ| < 2 * δ := abs_lt.mpr ⟨by linarith only [hτ.1], hτ.2⟩
      have h4 : δ ≤ r₃ / 8 := (min_le_right (1 / (8 * Mκ')) _).trans (min_le_left (r₃ / 8) _)
      exact ⟨by linarith only [h1, h2, hr₃], by linarith only [h3, h4, hr₃]⟩
    have hlt := (hr₃_p hpd).1; rw [Real.dist_eq, hh0] at hlt
    change |fderiv ℝ f (c0.Psi (s, τ)) (c0.nu s) - -gn| < gn / 2 at hlt
    linarith only [(abs_lt.mp hlt).2, hgn_pos]
  have hmem_pair := fermi_hmem_Ω_and_fr hΩ c0 hf_cd hf_iff hball_box hf_s0 hder_neg
  -- Assemble the complete `GoodFermiChart`!
  refine ⟨
    { toFermiChart := { c0 with r_cov := r_cov, hr_cov := hr_cov_pos, hM_α := M_α, hhM_α := le_trans (le_max_left 1 Mκ) (le_max_left _ _) }
      hα_pos := fun p hp => by
        have hρ'_le : c0.ρ ≤ ρ_pre := (min_le_left ρ (r₃ / 8)).trans (by dsimp [ρ]; linarith only [hρ_pre])
        have hs' : |p.1| ≤ ρ_pre := (abs_le.mpr hp.1).trans hρ'_le
        have hκ : |c0.kappa p.1| ≤ Mκ' := by
          have h1 : |c0.kappa p.1| ≤ Mκ := by
            have := hMκ p.1 (abs_le.mp hs')
            rw [Real.norm_eq_abs] at this; exact this
          exact h1.trans (le_max_right _ _)
        have ht' : |p.2| ≤ 1 / (8 * Mκ') := (abs_le.mpr hp.2).trans (min_le_left _ _)
        have htk : |p.2 * c0.kappa p.1| ≤ 1 / 8 := by
          rw [abs_mul]
          calc |p.2| * |c0.kappa p.1| ≤ (1 / (8 * Mκ')) * Mκ' := mul_le_mul ht' hκ (abs_nonneg _) (by positivity)
            _ = 1 / 8 := by field_simp [show Mκ' ≠ 0 by positivity]
        have hv1 : 1 ≤ c0.v p.1 := c0.v_ge_one p.1
        have hv2 : c0.v p.1 ≤ 3 / 2 := by
          have hsl := c0.hg_slope p.1 hp.1
          have hsq : deriv c0.g p.1 ^ 2 ≤ 1 / 10000 := by
            rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hsl 2).trans (by norm_num)
          calc c0.v p.1 = Real.sqrt (1 + deriv c0.g p.1 ^ 2) := rfl
            _ ≤ Real.sqrt (9 / 4) := Real.sqrt_le_sqrt (by linarith only [hsq])
            _ = 3 / 2 := by norm_num
        have hlo := (abs_le.mp htk).1; have hhi := (abs_le.mp htk).2
        change 1 / 2 ≤ (1 - p.2 * c0.kappa p.1) * c0.v p.1 ∧ (1 - p.2 * c0.kappa p.1) * c0.v p.1 ≤ 2
        constructor <;> nlinarith only [hv1, hv2, hlo, hhi]
      hα_d := fun p hp =>
        ⟨(hM1234 p hp).1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
         (hM1234 p hp).2.1.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))),
         (hM1234 p hp).2.2.1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
         (hM1234 p hp).2.2.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
      hκ_bd := fun s hs => by
        have hρ'_le : c0.ρ ≤ ρ_pre := (min_le_left ρ (r₃ / 8)).trans (by dsimp [ρ]; linarith only [hρ_pre])
        have hs' : |s| ≤ ρ_pre := (abs_le.mpr hs).trans hρ'_le
        have h1 : |c0.kappa s| ≤ Mκ := by have := hMκ s (abs_le.mp hs'); rwa [Real.norm_eq_abs] at this
        exact (h1.trans (le_max_right 1 Mκ)).trans (le_max_left _ _)
      hinj := fun p₁ hp₁ p₂ hp₂ heq =>
        fermi_hinj c0 L₀ (by positivity : 0 < Mκ') (min_le_left _ _)
          (by simp [L₀]; rfl) (by simp [L₀]; rfl) (fun q => by simp [L₀]; rfl)
          (fun s hs => by
            have h1 : |s| < 2 * ρ' := abs_lt.mpr ⟨by linarith only [hs.1], hs.2⟩
            have h2 : 2 * ρ' ≤ ρ_pre := (mul_le_mul_of_nonneg_left (min_le_left ρ (r₃ / 8)) (by norm_num)).trans_eq (by dsimp [ρ]; ring)
            have h3 : |c0.kappa s| ≤ Mκ := by have := hMκ s (abs_le.mp (h1.le.trans h2)); rwa [Real.norm_eq_abs] at this
            exact h3.trans (le_max_right 1 Mκ))
          (fun s hs => (hr₁_p (by
            rw [Real.dist_eq, sub_zero]
            have h1 : |s| < 2 * ρ' := abs_lt.mpr ⟨by linarith only [hs.1], hs.2⟩
            have h2 : 2 * ρ' ≤ ρ_pre := (mul_le_mul_of_nonneg_left (min_le_left ρ (r₃ / 8)) (by norm_num)).trans_eq (by dsimp [ρ]; ring)
            have h3 : ρ_pre ≤ r₁ / 4 := min_le_left _ _
            linarith only [h1, h2, h3, hr₁])).2.2)
          hp₁ hp₂ heq
      hmem_Ω := hmem_pair.1
      hmem_fr := hmem_pair.2
      hcov := fun z ⟨hz_b, hz_cl⟩ => by
        have ⟨hz_t, hz_pre⟩ := hr_cov0_p (Metric.ball_subset_ball (min_le_left _ _) hz_b)
        exact fermi_hcov c0 hf_cd hf_iff hball_box hf_s0 hder_neg hΨ_loc (fun w hw => hΨ_loc.right_inv hw) hz_t hz_pre hz_cl
      htau_dist := fun z ⟨hz_b, _⟩ p hp hz_eq q hq =>
        fermi_htau_dist
          { c0 with r_cov := r_cov, hr_cov := hr_cov_pos, hM_α := M_α, hhM_α := le_trans (le_max_left 1 Mκ) (le_max_left _ _) }
          hr_f hr₂ (fun _ => rfl) hf_iff
          (fun w hw hwf => by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hwf.2 (by rw [hΩ.1.interior_eq]; exact (hf_iff w hw).mpr hlt)
            · have hopen : IsOpen ({x | 0 < f x} ∩ Metric.ball p₀ r_f) :=
                (isOpen_lt continuous_const hf_cd.continuous).inter Metric.isOpen_ball
              obtain ⟨x, hx, hxΩ⟩ := mem_closure_iff.mp hwf.1 _ hopen ⟨hgt, hw⟩
              have hx1 : 0 < f x := hx.1
              linarith only [hx1, (hf_iff x hx.2).mp hxΩ])
          (fun _ => rfl) hr₂_p (fun _ => rfl) (min_le_right _ _)
          ((min_le_right (1 / (8 * Mκ')) _).trans ((min_le_right (r₃ / 8) _).trans (min_le_left _ _)))
          ((min_le_right (1 / (8 * Mκ')) _).trans ((min_le_right (r₃ / 8) _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          (by
            have htail : δ ≤ min (r_f / 8) (min (r₂ / 8) ρ) :=
              (min_le_right (1 / (8 * Mκ')) _).trans (min_le_right (r₃ / 8) _)
            exact le_min (htail.trans ((min_le_right _ _).trans (min_le_right _ _)))
              ((min_le_right (1 / (8 * Mκ')) _).trans (min_le_left (r₃ / 8) _)))
          hz_b hp hz_eq hq }, rfl⟩

/-- Finite open cover of compact `frontier Ω` by `GoodFermiChart` balls, plus uniform chart parameters. -/
lemma exists_fermi_cover {Ω : Set ℂ} (hΩ : SmoothDom Ω) :
    ∃ (charts : Finset (GoodFermiChart Ω)) (r_min ρ_min δ_min M_max : ℝ),
      0 < r_min ∧ 0 < ρ_min ∧ 0 < δ_min ∧ 1 ≤ M_max ∧
      (∀ c ∈ charts, r_min ≤ c.r_cov ∧ ρ_min ≤ c.ρ ∧ δ_min ≤ c.δ ∧ c.hM_α ≤ M_max) ∧
      (∀ z ∈ closure Ω, Metric.closedBall z r_min ⊆ Ω ∨
        ∃ c ∈ charts, z ∈ Metric.ball c.p₀ (c.r_cov / 2)) := by
  classical
  have hfr_cpct : IsCompact (frontier Ω) :=
    IsCompact.of_isClosed_subset hΩ.2.2.1 isClosed_frontier frontier_subset_closure
  let chartOf : (p : ℂ) → p ∈ frontier Ω → GoodFermiChart Ω := fun p hp =>
    (exists_good_fermi_chart hΩ hp).choose
  have hchart_p₀ : ∀ (p : ℂ) (hp : p ∈ frontier Ω), (chartOf p hp).p₀ = p := fun p hp =>
    (exists_good_fermi_chart hΩ hp).choose_spec
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hclopen : IsClopen Ω := ⟨by
      rw [← closure_eq_iff_isClosed]; ext z; constructor
      · intro hz; by_contra hnot
        have : z ∈ frontier Ω := ⟨hz, by rwa [hΩ.1.interior_eq]⟩
        rw [h] at this; exact this
      · exact fun hz => subset_closure hz, hΩ.1⟩
    rcases isClopen_iff.mp hclopen with rfl | rfl
    · exact hΩ.2.1.nonempty.ne_empty rfl
    · exact (not_compactSpace_iff.mpr inferInstance : ¬CompactSpace ℂ)
        (isCompact_univ_iff.mp (by simpa using hΩ.2.2.1))
  let ch : ℂ → GoodFermiChart Ω := fun p =>
    if hp : p ∈ frontier Ω then chartOf p hp else chartOf hfr_ne.choose hfr_ne.choose_spec
  have hcov_fr : frontier Ω ⊆ ⋃ p ∈ frontier Ω, Metric.ball p ((ch p).r_cov / 4) := fun p hp => by
    refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
    have hr : 0 < (ch p).r_cov := (ch p).hr_cov
    simp [Metric.mem_ball, hr]
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hfr_cpct.elim_finite_subcover_image
    (fun p _ => Metric.isOpen_ball) hcov_fr
  let Sf : Finset ℂ := hS_fin.toFinset
  have hS_ne : Sf.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : frontier Ω ⊆ ∅ := by
      intro p hp
      obtain ⟨q, hqS, _⟩ := Set.mem_iUnion₂.mp (hS_cov hp)
      have hqSf : q ∈ Sf := hS_fin.mem_toFinset.mpr hqS
      rw [h] at hqSf; simp at hqSf
    exact (Set.not_nonempty_iff_eq_empty.mpr (Set.subset_empty_iff.mp this)) hfr_ne
  let charts : Finset (GoodFermiChart Ω) := Sf.image ch
  have hch_ne : charts.Nonempty := hS_ne.image ch
  let r_min : ℝ := charts.inf' hch_ne (fun c => c.r_cov / 4)
  let ρ_min : ℝ := charts.inf' hch_ne (fun c => c.ρ)
  let δ_min : ℝ := charts.inf' hch_ne (fun c => c.δ)
  let M_max : ℝ := charts.sup' hch_ne (fun c => c.hM_α)
  have hr_pos : 0 < r_min := by
    obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_inf' hch_ne (fun c => c.r_cov / 4)
    rw [show r_min = c.r_cov / 4 from heq]; linarith only [c.hr_cov]
  have hρ_pos : 0 < ρ_min := by
    obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_inf' hch_ne (fun c => c.ρ)
    rw [show ρ_min = c.ρ from heq]; exact c.hρ
  have hδ_pos : 0 < δ_min := by
    obtain ⟨c, hc, heq⟩ := Finset.exists_mem_eq_inf' hch_ne (fun c => c.δ)
    rw [show δ_min = c.δ from heq]; exact c.hδ
  have hM_ge1 : 1 ≤ M_max := by
    obtain ⟨c, hc⟩ := hch_ne
    exact c.hhM_α.trans (Finset.le_sup' (fun c => c.hM_α) hc)
  refine ⟨charts, r_min, ρ_min, δ_min, M_max, hr_pos, hρ_pos, hδ_pos, hM_ge1, ?_, ?_⟩
  · intro c hc
    exact ⟨(Finset.inf'_le (fun c => c.r_cov / 4) hc).trans (by linarith only [c.hr_cov]),
      Finset.inf'_le (fun c => c.ρ) hc, Finset.inf'_le (fun c => c.δ) hc,
      Finset.le_sup' (fun c => c.hM_α) hc⟩
  · intro z hz
    by_cases hsub : Metric.closedBall z r_min ⊆ Ω
    · exact Or.inl hsub
    · right
      obtain ⟨w, hw_b, hw_not⟩ := Set.not_subset.mp hsub
      -- Walk along segment `[z, w]` to find `q ∈ frontier Ω` with `‖z - q‖ ≤ r_min`.
      have hseg : ∃ t ∈ Set.Icc (0 : ℝ) 1, (z + (t : ℂ) * (w - z)) ∈ frontier Ω := by
        let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | z + (t : ℂ) * (w - z) ∉ Ω}
        have hA_ne : A.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa using hw_not⟩
        have hA_bdd : BddBelow A := ⟨0, fun _ ht => ht.1.1⟩
        let t₀ := sInf A
        have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_csInf hA_ne fun _ ht => ht.1.1, csInf_le hA_bdd ⟨⟨by norm_num, le_rfl⟩, by simpa using hw_not⟩⟩
        have hA_cl : IsClosed A :=
          isClosed_Icc.inter (hΩ.1.isClosed_compl.preimage
            (continuous_const.add ((Complex.continuous_ofReal).mul continuous_const)))
        have ht₀_not : z + (t₀ : ℂ) * (w - z) ∉ Ω := (hA_cl.csInf_mem hA_ne hA_bdd).2
        have ht₀_cl : z + (t₀ : ℂ) * (w - z) ∈ closure Ω := by
          rcases ht₀_mem.1.eq_or_lt with h0 | hpos
          · simpa [← h0] using hz
          · rw [Metric.mem_closure_iff]; intro ε hε
            have hct : ContinuousAt (fun t : ℝ => z + (t : ℂ) * (w - z)) t₀ :=
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
            obtain ⟨η, hη, hη_p⟩ := Metric.tendsto_nhds.mp hct.tendsto ε hε |> Metric.eventually_nhds_iff.mp
            let s := max 0 (t₀ - η / 2)
            have hs_lt : s < t₀ := max_lt hpos (by linarith only [hη])
            have hs_Ω : z + (s : ℂ) * (w - z) ∈ Ω := by
              by_contra hnot
              exact not_lt_of_ge (csInf_le hA_bdd ⟨⟨le_max_left _ _, hs_lt.le.trans ht₀_mem.2⟩, hnot⟩) hs_lt
            refine ⟨z + (s : ℂ) * (w - z), hs_Ω, ?_⟩
            have hd : dist s t₀ < η := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
              linarith only [le_max_right 0 (t₀ - η / 2), hη]
            simpa [dist_comm] using hη_p hd
        exact ⟨t₀, ht₀_mem, ht₀_cl, by rwa [hΩ.1.interior_eq]⟩
      obtain ⟨t, ht, hq_fr⟩ := hseg
      set q := z + (t : ℂ) * (w - z)
      have hz_q : ‖z - q‖ ≤ r_min := by
        have hw_d : ‖w - z‖ ≤ r_min := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_b
        have : z - q = -(t : ℂ) * (w - z) := by dsimp [q]; ring
        rw [this, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw_d
      obtain ⟨p, hp_S, hq_p⟩ := Set.mem_iUnion₂.mp (hS_cov hq_fr)
      have hp_fr : p ∈ frontier Ω := hS_sub hp_S
      have hc_mem : ch p ∈ charts := Finset.mem_image_of_mem ch (hS_fin.mem_toFinset.mpr hp_S)
      have hp₀_eq : (ch p).p₀ = p := by dsimp [ch]; rw [dite_eq_left hp_fr]; exact hchart_p₀ p hp_fr
      refine ⟨ch p, hc_mem, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, hp₀_eq]
      have hq_d : ‖q - p‖ < (ch p).r_cov / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hq_p
      have hrm : r_min ≤ (ch p).r_cov / 4 := Finset.inf'_le (fun c => c.r_cov / 4) hc_mem
      calc ‖z - p‖ = ‖(z - q) + (q - p)‖ := by ring_nf
        _ ≤ ‖z - q‖ + ‖q - p‖ := norm_add_le _ _
        _ < r_min + (ch p).r_cov / 4 := add_lt_add_of_le_of_lt hz_q hq_d
        _ ≤ (ch p).r_cov / 2 := by linarith only [hrm]

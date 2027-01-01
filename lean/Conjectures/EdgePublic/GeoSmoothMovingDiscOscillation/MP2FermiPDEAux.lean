import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.HomogDefs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexInsert
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Fermi
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2FermiCover
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2FermiAux
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2BdyBoot
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2BdyMain

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

lemma contDiff_phi_smTop {At_K An_K : ℝ × ℝ → ℝ}
    (hAt : ContDiff ℝ smTop At_K) (hAn : ContDiff ℝ smTop An_K) :
    ContDiff ℝ smTop (fun p : ℝ × ℝ => (∫ r in (0 : ℝ)..p.1, At_K (r, 0)) + ∫ v in (0 : ℝ)..p.2, An_K (p.1, v)) :=
  ((contDiff_param_int_smTop (g := fun q : ℝ × ℝ => At_K (q.2, 0))
      (hAt.comp (contDiff_snd.prodMk contDiff_const))).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_fst)).add
  (contDiff_param_int_smTop hAn)

lemma fermi_hweak_rect {Ω : Set ℂ} (hΩ : SmoothDom Ω) (c : GoodFermiChart Ω)
    {K h s₀ : ℝ} {U : Field} (hK_pos : 0 < K) (hm : hMin Ω K h U)
    {s_fn t_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {α_K φ a At_K An_K : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hs_oo : ∀ σ, s_fn σ ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ))
    (ht_oo : ∀ t, t_fn t ∈ Set.Ioo (-2 * c.δ) (2 * c.δ))
    (hs_eq : ∀ {σ}, |σ| ≤ 5 → s_fn σ = s₀ + σ / K)
    (ht_eq : ∀ {t}, -1 ≤ t → t ≤ 12 → t_fn t = t / K)
    (hΨ_K_cd : ContDiff ℝ smTop Ψ_K) (hφ_cd : ContDiff ℝ smTop φ)
    (hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16)
    (hΨ_eq_loc : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → Ψ_K p = c.Psi (s₀ + p.1 / K, p.2 / K))
    (hΨ_ds : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (1, 0) = ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1))
    (hΨ_dt : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (0, 1) = ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1))
    (hdet_K : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 →
      |((Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ Ψ_K p)).toLinearMap).det| = α_K p / K ^ 2)
    (hΨ_inj : Set.InjOn Ψ_K (Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12))
    (hΨ_equiv : ∀ p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12, ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ, (L : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ Ψ_K p)
    (hAt_def : ∀ p, At_K p = (α_K p / K) * ((c.tauVec (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.tauVec (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hAn_def : ∀ p, An_K p = (1 / K) * ((c.nu (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.nu (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hAt_sub_φ : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → At_K p - pds φ p = a p)
    (hpdt_φ : ∀ p : ℝ × ℝ, pdt φ p = An_K p)
    (hu_def : ∀ p, u p = Complex.exp (-Complex.I * (φ p : ℂ)) * U.1 (Ψ_K p))
    (hcov_u_s : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 →
      cpds u p - Complex.I * (a p : ℂ) * u p =
        ((α_K p / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
          (((c.tauVec (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.tauVec (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)))
    (hcov_u_t : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 →
      cpdt u p = ((1 / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
        (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)))
    (hnorm_e : ∀ r : ℝ, ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1)
    {ψ : ℝ × ℝ → ℂ} (hψ_cd : ContDiff ℝ smTop ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    ∫ p in Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (0 : ℝ) 12,
      ((1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
        α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
        (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) = 0 := by
  let U₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12
  let R₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (0 : ℝ) 12
  have hR0_U0 : R₀ ⊆ U₀ := fun p hp => ⟨hp.1, ⟨by linarith only [hp.2.1], hp.2.2⟩⟩
  classical
  let Q : ℂ → ℂ := fun z =>
    if hz : ∃ p ∈ U₀, Ψ_K p = z then Complex.exp (Complex.I * (φ hz.choose : ℂ)) * ψ hz.choose else 0
  have hQ_apply : ∀ {p : ℝ × ℝ}, p ∈ U₀ → Q (Ψ_K p) = Complex.exp (Complex.I * (φ p : ℂ)) * ψ p := fun {p} hp => by
    have hex : ∃ q ∈ U₀, Ψ_K q = Ψ_K p := ⟨p, hp, rfl⟩
    dsimp [Q]; rw [dif_pos hex]
    have heq := hΨ_inj hex.choose_spec.1 hp hex.choose_spec.2
    rw [heq]
  have hQ_cd : ContDiff ℝ smTop Q := by
    rw [contDiff_iff_contDiffAt]; intro z₀
    by_cases hz : ∃ p ∈ U₀, Ψ_K p = z₀
    · obtain ⟨p₀, hp₀, hp₀_eq⟩ := hz
      obtain ⟨L₀, hL₀⟩ := hΨ_equiv p₀ hp₀
      have hΨ_st : HasStrictFDerivAt Ψ_K (L₀ : (ℝ × ℝ) →L[ℝ] ℂ) p₀ := by
        rw [hL₀]; exact (hΨ_K_cd.contDiffAt (x := p₀)).hasStrictFDerivAt (hΨ_K_cd.differentiable smTop_ne_zero p₀).hasFDerivAt smTop_ne_zero
      let inv := hΨ_st.localInverse Ψ_K L₀ p₀
      have hinv_cd : ContDiffAt ℝ smTop inv z₀ := by
        have := (hΨ_K_cd.contDiffAt (x := p₀)).to_localInverse hΨ_st.hasFDerivAt smTop_ne_zero
        rwa [hp₀_eq] at this
      have hinv_ri : ∀ᶠ z in 𝓝 z₀, Ψ_K (inv z) = z := by
        have := hΨ_st.eventually_right_inverse; rwa [hp₀_eq] at this
      have hinv_in : ∀ᶠ z in 𝓝 z₀, inv z ∈ U₀ := by
        have ht : Tendsto inv (𝓝 z₀) (𝓝 p₀) := by
          have h0 : inv z₀ = p₀ := by have := hΨ_st.localInverse_apply_image; rwa [hp₀_eq] at this
          rw [← h0]; exact hinv_cd.continuousAt.tendsto
        exact ht.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp₀)
      have hev : Q =ᶠ[𝓝 z₀] fun z => Complex.exp (Complex.I * (φ (inv z) : ℂ)) * ψ (inv z) :=
        (hinv_ri.and hinv_in).mono fun z ⟨hr, hi⟩ => by rw [← hr, hQ_apply hi, hr]
      exact (((Complex.contDiff_exp.contDiffAt.comp z₀ (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z₀ (hφ_cd.contDiffAt.comp z₀ hinv_cd))))).mul
        (hψ_cd.contDiffAt.comp z₀ hinv_cd)).congr_of_eventuallyEq hev
    · have hK_cl : IsClosed (Ψ_K '' tsupport ψ) := (hψ_cs.isCompact.image hΨ_K_cd.continuous).isClosed
      have hz_not : z₀ ∉ Ψ_K '' tsupport ψ := fun ⟨p, hp, he⟩ => hz ⟨p, hψ_sub hp, he⟩
      have hev : Q =ᶠ[𝓝 z₀] fun _ => 0 :=
        Filter.eventually_of_mem (hK_cl.isOpen_compl.mem_nhds hz_not) fun z hz' => by
          dsimp [Q]; split_ifs with h
          · have hnot : h.choose ∉ tsupport ψ := fun hm => hz' ⟨h.choose, hm, h.choose_spec.2⟩
            simp [image_eq_zero_of_notMem_tsupport hnot]
          · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hEL := EL.first_var_P hΩ (hCoeffsOk Ω hK_pos h) hm.1 hm.2 hQ_cd
  have hcov_Q : ∀ {p : ℝ × ℝ}, p ∈ U₀ →
      ((c.tauVec (s_fn p.1)).re : ℂ) * covX (Q, U.2.1, U.2.2) (Ψ_K p) +
        ((c.tauVec (s_fn p.1)).im : ℂ) * covY (Q, U.2.1, U.2.2) (Ψ_K p) =
        ((K / α_K p : ℝ) : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * (cpds ψ p - Complex.I * (a p : ℂ) * ψ p) ∧
      ((c.nu (s_fn p.1)).re : ℂ) * covX (Q, U.2.1, U.2.2) (Ψ_K p) +
        ((c.nu (s_fn p.1)).im : ℂ) * covY (Q, U.2.1, U.2.2) (Ψ_K p) =
        (K : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * cpdt ψ p := fun {p} hp => by
    have hαp : 0 < α_K p := by linarith only [(hα_pos p).1]
    have hQ_ok : okS (Q, U.2.1, U.2.2) := ⟨hQ_cd, hm.1.2.1, hm.1.2.2⟩
    have hev_s : (fun σ => Q (Ψ_K (σ, p.2))) =ᶠ[𝓝 p.1] fun σ => Complex.exp (Complex.I * (φ (σ, p.2) : ℂ)) * ψ (σ, p.2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun σ hσ => hQ_apply ⟨hσ, hp.2⟩
    have hev_t : (fun t => Q (Ψ_K (p.1, t))) =ᶠ[𝓝 p.2] fun t => Complex.exp (Complex.I * (φ (p.1, t) : ℂ)) * ψ (p.1, t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.2) fun t ht => hQ_apply ⟨hp.1, ht⟩
    have hd_φs : HasDerivAt (fun σ => φ (σ, p.2)) (pds φ p) p.1 := by
      have h0 := (hφ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      exact h0.congr_deriv h0.deriv.symm
    have hd_φt : HasDerivAt (fun t => φ (p.1, t)) (An_K p) p.2 := by
      have h0 := (hφ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      exact h0.congr_deriv (h0.deriv.symm.trans (hpdt_φ p))
    have hd_ψs : HasDerivAt (fun σ => ψ (σ, p.2)) (cpds ψ p) p.1 := by
      have h0 := (hψ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      exact h0.congr_deriv h0.deriv.symm
    have hd_ψt : HasDerivAt (fun t => ψ (p.1, t)) (cpdt ψ p) p.2 := by
      have h0 := (hψ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
      exact h0.congr_deriv h0.deriv.symm
    have hLs : fderiv ℝ Q (Ψ_K p) (fderiv ℝ Ψ_K p (1, 0)) =
        Complex.exp (Complex.I * (φ p : ℂ)) * (cpds ψ p + Complex.I * (pds φ p : ℂ) * ψ p) := by
      have h1 := ((hQ_cd.differentiable smTop_ne_zero (Ψ_K p)).hasFDerivAt.comp_hasDerivAt p.1
        ((hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))).deriv
      change deriv (fun σ => Q (Ψ_K (σ, p.2))) p.1 = _ at h1
      have h2 := ((((hd_φs.ofReal_comp).const_mul Complex.I).cexp).mul hd_ψs).deriv
      change deriv (fun σ => Complex.exp (Complex.I * (φ (σ, p.2) : ℂ)) * ψ (σ, p.2)) p.1 = _ at h2
      rw [← h1, hev_s.deriv_eq, h2]; ring
    have hLt : fderiv ℝ Q (Ψ_K p) (fderiv ℝ Ψ_K p (0, 1)) =
        Complex.exp (Complex.I * (φ p : ℂ)) * (cpdt ψ p + Complex.I * (An_K p : ℂ) * ψ p) := by
      have h1 := ((hQ_cd.differentiable smTop_ne_zero (Ψ_K p)).hasFDerivAt.comp_hasDerivAt p.2
        ((hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))).deriv
      change deriv (fun t => Q (Ψ_K (p.1, t))) p.2 = _ at h1
      have h2 := ((((hd_φt.ofReal_comp).const_mul Complex.I).cexp).mul hd_ψt).deriv
      change deriv (fun t => Complex.exp (Complex.I * (φ (p.1, t) : ℂ)) * ψ (p.1, t)) p.2 = _ at h2
      rw [← h1, hev_t.deriv_eq, h2]; ring
    rw [hΨ_ds hp, show ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1) = (α_K p / K) • c.tauVec (s_fn p.1) from (Complex.real_smul ..).symm,
        map_smul, Complex.real_smul] at hLs
    rw [hΨ_dt hp, show ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1) = (1 / K) • c.nu (s_fn p.1) from (Complex.real_smul ..).symm,
        map_smul, Complex.real_smul] at hLt
    constructor
    · rw [FermiChart.cov_dir_eq hQ_ok (Ψ_K p) (c.tauVec (s_fn p.1))]
      change fderiv ℝ Q (Ψ_K p) (c.tauVec (s_fn p.1)) -
        Complex.I * ((((c.tauVec (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.tauVec (s_fn p.1)).im * U.2.2 (Ψ_K p)) : ℝ) : ℂ) * Q (Ψ_K p) = _
      rw [hQ_apply hp]
      have hfd : fderiv ℝ Q (Ψ_K p) (c.tauVec (s_fn p.1)) =
          ((K / α_K p : ℝ) : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * (cpds ψ p + Complex.I * (pds φ p : ℂ) * ψ p) := by
        calc _ = ((K / α_K p : ℝ) : ℂ) * (((α_K p / K : ℝ) : ℂ) * fderiv ℝ Q (Ψ_K p) (c.tauVec (s_fn p.1))) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hαp.ne', Complex.ofReal_ne_zero.mpr hK_pos.ne']
          _ = _ := by rw [hLs]; ring
      have ha_eq' : (a p : ℂ) = (At_K p : ℂ) - (pds φ p : ℂ) := by exact_mod_cast (hAt_sub_φ hp).symm
      rw [hfd, ha_eq', hAt_def p]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hαp.ne', Complex.ofReal_ne_zero.mpr hK_pos.ne']; ring
    · rw [FermiChart.cov_dir_eq hQ_ok (Ψ_K p) (c.nu (s_fn p.1))]
      change fderiv ℝ Q (Ψ_K p) (c.nu (s_fn p.1)) -
        Complex.I * ((((c.nu (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.nu (s_fn p.1)).im * U.2.2 (Ψ_K p)) : ℝ) : ℂ) * Q (Ψ_K p) = _
      rw [hQ_apply hp]
      have hfd : fderiv ℝ Q (Ψ_K p) (c.nu (s_fn p.1)) =
          (K : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * (cpdt ψ p + Complex.I * (An_K p : ℂ) * ψ p) := by
        calc _ = (K : ℂ) * (((1 / K : ℝ) : ℂ) * fderiv ℝ Q (Ψ_K p) (c.nu (s_fn p.1))) := by
              push_cast; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']
          _ = _ := by rw [hLt]; ring
      rw [hfd, hAn_def p]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']; ring
  let integr : ℂ → ℝ := fun z =>
    1 * ((covX U z * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) z)).re +
         (covY U z * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) z)).re) -
    K ^ 2 / 2 * (1 - ‖U.1 z‖ ^ 2) * (U.1 z * starRingEnd ℂ (Q z)).re
  have hsub_R0 : Ψ_K '' R₀ ⊆ Ω := fun _ ⟨p, hp, he⟩ => by
    rw [← he, hΨ_eq_loc (hR0_U0 hp)]
    have hs' : s₀ + p.1 / K ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) := by
      rw [← hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)]; exact hs_oo p.1
    have ht' : p.2 / K ∈ Set.Ioo (-2 * c.δ) (2 * c.δ) := by
      rw [← ht_eq (by linarith only [hp.2.1]) hp.2.2.le]; exact ht_oo p.2
    exact (c.hmem_Ω _ ⟨hs', ht'⟩).mpr (div_pos hp.2.1 hK_pos)
  have hzero_out : ∀ z ∈ Ω \ (Ψ_K '' R₀), integr z = 0 := fun z ⟨hzΩ, hznot⟩ => by
    have hz_not_U : z ∉ Ψ_K '' U₀ := fun ⟨p, hp, he⟩ => by
      rw [← he, hΨ_eq_loc hp] at hzΩ
      have hs' : s₀ + p.1 / K ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) := by
        rw [← hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)]; exact hs_oo p.1
      have ht' : p.2 / K ∈ Set.Ioo (-2 * c.δ) (2 * c.δ) := by
        rw [← ht_eq (by linarith only [hp.2.1]) hp.2.2.le]; exact ht_oo p.2
      have hpos := (c.hmem_Ω _ ⟨hs', ht'⟩).mp hzΩ
      have htp : 0 < p.2 := (div_pos_iff_of_pos_right hK_pos).mp hpos
      exact hznot ⟨p, ⟨hp.1, ⟨htp, hp.2.2⟩⟩, he⟩
    have hK_cl : IsClosed (Ψ_K '' tsupport ψ) := (hψ_cs.isCompact.image hΨ_K_cd.continuous).isClosed
    have hz_not_K : z ∉ Ψ_K '' tsupport ψ := fun ⟨p, hp, he⟩ => hz_not_U ⟨p, hψ_sub hp, he⟩
    have hev : Q =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hK_cl.isOpen_compl.mem_nhds hz_not_K) fun w hw => by
        dsimp [Q]; split_ifs with h
        · simp [image_eq_zero_of_notMem_tsupport (fun hm => hw ⟨h.choose, hm, h.choose_spec.2⟩)]
        · rfl
    have hQz : Q z = 0 := hev.self_of_nhds
    have hcx0 : covX (Q, U.2.1, U.2.2) z = 0 := by
      dsimp [covX]; rw [hQz]
      have ht0 : Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝 0) (𝓝 z) := by simpa using ((Complex.continuous_ofReal.continuousAt (x := 0)).const_add z).tendsto
      have hx : (fun t : ℝ => Q (z + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := ht0.eventually hev
      simp [hx.deriv_eq]
    have hcy0 : covY (Q, U.2.1, U.2.2) z = 0 := by
      dsimp [covY]; rw [hQz]
      have ht0 : Tendsto (fun t : ℝ => z + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 z) := by simpa using (((Complex.continuous_ofReal.continuousAt (x := 0)).const_mul Complex.I).const_add z).tendsto
      have hy : (fun t : ℝ => Q (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := ht0.eventually hev
      simp [hy.deriv_eq]
    dsimp [integr]; simp [hQz, hcx0, hcy0]
  have hrest : ∫ z in Ψ_K '' R₀, integr z = 0 := by
    have hop : IsOpen (Ψ_K '' R₀) := by
      rw [isOpen_iff_mem_nhds]; rintro z ⟨p₀, hp₀, rfl⟩
      obtain ⟨L₀, hL₀⟩ := hΨ_equiv p₀ (hR0_U0 hp₀)
      have hst : HasStrictFDerivAt Ψ_K (L₀ : (ℝ × ℝ) →L[ℝ] ℂ) p₀ := by
        rw [hL₀]; exact (hΨ_K_cd.contDiffAt (x := p₀)).hasStrictFDerivAt (hΨ_K_cd.differentiable smTop_ne_zero p₀).hasFDerivAt smTop_ne_zero
      let hph := hst.toOpenPartialHomeomorph Ψ_K
      have hsrc : p₀ ∈ hph.source := hst.mem_toOpenPartialHomeomorph_source
      have htgt := hph.open_target.mem_nhds (hph.map_source hsrc)
      have hsym : hph.symm (hph p₀) = p₀ := hph.left_inv hsrc
      have hpre := (hph.continuousAt_symm (hph.map_source hsrc)).preimage_mem_nhds
        ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (by rw [hsym]; exact hp₀))
      exact Filter.mem_of_superset (Filter.inter_mem htgt hpre) fun z ⟨hz1, hz2⟩ =>
        ⟨hph.symm z, hz2, hph.right_inv hz1⟩
    have h : ∫ z in Ψ_K '' R₀, integr z = ∫ z in Ω, integr z := by
      rw [← integral_indicator hop.measurableSet, ← integral_indicator hΩ.1.measurableSet]
      congr 1; ext z
      by_cases h1 : z ∈ Ψ_K '' R₀
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub_R0 h1)]
      · rw [Set.indicator_of_notMem h1]; by_cases h2 : z ∈ Ω
        · rw [Set.indicator_of_mem h2, hzero_out z ⟨h2, h1⟩]
        · rw [Set.indicator_of_notMem h2]
    exact h.trans hEL
  -- Change of variables via `Complex.equivRealProdCLM`!
  let e := Complex.equivRealProdCLM
  have heq_cv : ∫ z in Ψ_K '' R₀, integr z =
      ∫ p in R₀, |((e.toContinuousLinearMap.comp (fderiv ℝ Ψ_K p)).toLinearMap).det| • integr (Ψ_K p) := by
    have h1 : ∫ z in Ψ_K '' R₀, integr z = ∫ x in (e ∘ Ψ_K) '' R₀, integr (e.symm x) := by
      rw [Set.image_comp]
      have hmp := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun x => integr (e.symm x)) (e '' (Ψ_K '' R₀))
      have hpre_eq : Complex.measurableEquivRealProd ⁻¹' (e '' (Ψ_K '' R₀)) = Ψ_K '' R₀ := by
        ext z; constructor
        · rintro ⟨w, hw, hew⟩
          have : w = z := by apply Complex.ext <;> [exact congrArg Prod.fst hew; exact congrArg Prod.snd hew]
          rwa [← this]
        · intro hz; exact ⟨z, hz, by ext <;> rfl⟩
      have hfn_eq : (fun z => integr (e.symm (Complex.measurableEquivRealProd z))) = integr :=
        funext fun z => congrArg integr (by apply Complex.ext <;> simp [e, Complex.equivRealProdCLM_apply, Complex.measurableEquivRealProd])
      rw [hpre_eq, hfn_eq] at hmp; exact hmp
    rw [h1, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      (fun p _ => (e.hasFDerivAt.comp p (hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt).hasFDerivWithinAt)
      (fun p₁ hp₁ p₂ hp₂ he => hΨ_inj (hR0_U0 hp₁) (hR0_U0 hp₂) (e.injective he))]
    exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p _ => by
      rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [heq_cv] at hrest
  refine (setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_).symm.trans hrest
  have hpU : p ∈ U₀ := hR0_U0 hp
  have hαp : 0 < α_K p := by linarith only [(hα_pos p).1]
  rw [hdet_K hpU, smul_eq_mul]
  have hpar : (covX U (Ψ_K p) * starRingEnd ℂ (covX (Q, U.2.1, U.2.2) (Ψ_K p))).re +
      (covY U (Ψ_K p) * starRingEnd ℂ (covY (Q, U.2.1, U.2.2) (Ψ_K p))).re =
      ((((c.tauVec (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.tauVec (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) *
        (starRingEnd ℂ (((c.tauVec (s_fn p.1)).re : ℂ) * covX (Q, U.2.1, U.2.2) (Ψ_K p) + ((c.tauVec (s_fn p.1)).im : ℂ) * covY (Q, U.2.1, U.2.2) (Ψ_K p)))).re +
      ((((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) *
        (starRingEnd ℂ (((c.nu (s_fn p.1)).re : ℂ) * covX (Q, U.2.1, U.2.2) (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY (Q, U.2.1, U.2.2) (Ψ_K p)))).re := by
    have htr : (c.tauVec (s_fn p.1)).re = -(c.nu (s_fn p.1)).im := by change (Complex.I * c.nu (s_fn p.1)).re = _; simp
    have hti : (c.tauVec (s_fn p.1)).im = (c.nu (s_fn p.1)).re := by change (Complex.I * c.nu (s_fn p.1)).im = _; simp
    have hns : (c.nu (s_fn p.1)).re ^ 2 + (c.nu (s_fn p.1)).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, c.nu_norm (s_fn p.1)]; norm_num
    rw [htr, hti]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
    linear_combination -((covX U (Ψ_K p)).re * (covX (Q, U.2.1, U.2.2) (Ψ_K p)).re +
      (covX U (Ψ_K p)).im * (covX (Q, U.2.1, U.2.2) (Ψ_K p)).im +
      (covY U (Ψ_K p)).re * (covY (Q, U.2.1, U.2.2) (Ψ_K p)).re +
      (covY U (Ψ_K p)).im * (covY (Q, U.2.1, U.2.2) (Ψ_K p)).im) * hns
  have hts : ((c.tauVec (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.tauVec (s_fn p.1)).im : ℂ) * covY U (Ψ_K p) =
      ((K / α_K p : ℝ) : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * (cpds u p - Complex.I * (a p : ℂ) * u p) := by
    rw [hcov_u_s hpU]
    have h1 : Complex.exp (Complex.I * (φ p : ℂ)) * Complex.exp (-Complex.I * (φ p : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (φ p : ℂ) + -Complex.I * (φ p : ℂ) = 0 by ring, Complex.exp_zero]
    calc _ = (((K / α_K p : ℝ) : ℂ) * ((α_K p / K : ℝ) : ℂ)) * (Complex.exp (Complex.I * (φ p : ℂ)) * Complex.exp (-Complex.I * (φ p : ℂ))) *
              (((c.tauVec (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.tauVec (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) := by
            rw [h1]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hαp.ne', Complex.ofReal_ne_zero.mpr hK_pos.ne']
      _ = _ := by ring
  have hns_v : ((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p) =
      (K : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * cpdt u p := by
    rw [hcov_u_t hpU]
    have h1 : Complex.exp (Complex.I * (φ p : ℂ)) * Complex.exp (-Complex.I * (φ p : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (φ p : ℂ) + -Complex.I * (φ p : ℂ) = 0 by ring, Complex.exp_zero]
    calc _ = ((K : ℂ) * ((1 / K : ℝ) : ℂ)) * (Complex.exp (Complex.I * (φ p : ℂ)) * Complex.exp (-Complex.I * (φ p : ℂ))) *
              (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) := by
            rw [h1]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hK_pos.ne']
      _ = _ := by ring
  have hP_u : U.1 (Ψ_K p) = Complex.exp (Complex.I * (φ p : ℂ)) * u p := by
    rw [hu_def p, ← mul_assoc, ← Complex.exp_add, show Complex.I * (φ p : ℂ) + -Complex.I * (φ p : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have hcnj_e : ∀ (r : ℝ) (z w : ℂ),
      (((r : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * z) * starRingEnd ℂ ((r : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * w)).re =
        r ^ 2 * (z * starRingEnd ℂ w).re := fun r z w => by
    have h1 : Complex.exp (Complex.I * (φ p : ℂ)) * starRingEnd ℂ (Complex.exp (Complex.I * (φ p : ℂ))) = 1 := by
      rw [← Complex.exp_conj]; simp [← Complex.exp_add]
    rw [map_mul, map_mul, Complex.conj_ofReal,
        show (r : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)) * z *
          ((r : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * (φ p : ℂ))) * starRingEnd ℂ w) =
          ((r ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (φ p : ℂ)) * starRingEnd ℂ (Complex.exp (Complex.I * (φ p : ℂ)))) * (z * starRingEnd ℂ w) by push_cast; ring,
        h1, mul_one, Complex.re_ofReal_mul]
  have hcnj_1 : ((Complex.exp (Complex.I * (φ p : ℂ)) * u p) * starRingEnd ℂ (Complex.exp (Complex.I * (φ p : ℂ)) * ψ p)).re =
      (u p * starRingEnd ℂ (ψ p)).re := by
    simpa only [Complex.ofReal_one, one_mul, one_pow] using hcnj_e 1 (u p) (ψ p)
  have hnorm_ep : ‖Complex.exp (Complex.I * (φ p : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  dsimp only [integr]
  rw [one_mul, hpar, hts, hns_v, (hcov_Q hpU).1, (hcov_Q hpU).2, hQ_apply hpU, hP_u, norm_mul, hnorm_ep, one_mul,
      hcnj_e (K / α_K p), hcnj_e K, hcnj_1]
  field_simp [hαp.ne', hK_pos.ne']

lemma fermi_hH1 {u : ℝ × ℝ → ℂ} {α_K a b : ℝ × ℝ → ℝ}
    {C₀ C_r M₀ A_max C_cov C₁ : ℝ}
    (hC₀ : 0 < C₀) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hM₀ : M₀ = 3 * C_r) (hA_max : A_max = 44 * C₀)
    (hC_cov : C_cov = 4 * (5 / 2) * (2 * M₀ ^ 2 * 96) + 4 * (17 / 32) * 96)
    (hC₁ : C₁ = 2 * C_cov + 2 * 66 * A_max ^ 2)
    (hu_cd : ContDiff ℝ smTop u) (hα_K_cd : ContDiff ℝ smTop α_K)
    (ha_cd : ContDiff ℝ smTop a) (hb_cd : ContDiff ℝ smTop b)
    (hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16)
    (hu_clR0 : ∀ p ∈ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12, ‖u p‖ ≤ 1)
    (hub_Q1 : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, ‖u p‖ ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 2 * C₀)
    (ha_def : ∀ p, a p = ∫ v in (0 : ℝ)..p.2, α_K (p.1, v) * b (p.1, v))
    (hweak_rect : ∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ smTop ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 →
      ∫ p in Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (0 : ℝ) 12,
        ((1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
          α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
          (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) = 0) :
    ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, (‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2) ≤ C₁ := by
  let U₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12
  let R₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (0 : ℝ) 12
  let Q₁ : Set (ℝ × ℝ) := Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11
  let ηx : ℝ → ℝ := fun σ => ramp ((σ + 39 / 10) / (9 / 10)) * ramp ((39 / 10 - σ) / (9 / 10))
  let ηt : ℝ → ℝ := fun t => ramp ((t + 4 / 10) / (4 / 10)) * ramp ((119 / 10 - t) / (9 / 10))
  let χ : ℝ × ℝ → ℝ := fun p => ηx p.1 * ηt p.2
  have hηx_cd : ContDiff ℝ smTop ηx :=
    (contDiff_ramp.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (contDiff_ramp.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hηt_cd : ContDiff ℝ smTop ηt :=
    (contDiff_ramp.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (contDiff_ramp.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ_cd : ContDiff ℝ smTop χ := (hηx_cd.comp contDiff_fst).mul (hηt_cd.comp contDiff_snd)
  have hχ_rng : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p => by
    have a1 := ramp_mem_Icc ((p.1 + 39 / 10) / (9 / 10))
    have a2 := ramp_mem_Icc ((39 / 10 - p.1) / (9 / 10))
    have b1 := ramp_mem_Icc ((p.2 + 4 / 10) / (4 / 10))
    have b2 := ramp_mem_Icc ((119 / 10 - p.2) / (9 / 10))
    have h1 : 0 ≤ ηx p.1 ∧ ηx p.1 ≤ 1 := ⟨mul_nonneg a1.1 a2.1, (mul_le_of_le_one_left a2.1 a1.2).trans a2.2⟩
    have h2 : 0 ≤ ηt p.2 ∧ ηt p.2 ≤ 1 := ⟨mul_nonneg b1.1 b2.1, (mul_le_of_le_one_left b2.1 b1.2).trans b2.2⟩
    exact ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩
  have hχ_1 : ∀ p ∈ Q₁, χ p = 1 := fun p hp => by
    dsimp [χ, ηx, ηt]
    rw [ramp_one_of_ge_one ((one_le_div (by norm_num)).mpr (by linarith only [hp.1.1])),
        ramp_one_of_ge_one ((one_le_div (by norm_num)).mpr (by linarith only [hp.1.2])),
        ramp_one_of_ge_one ((one_le_div (by norm_num)).mpr (by linarith only [hp.2.1])),
        ramp_one_of_ge_one ((one_le_div (by norm_num)).mpr (by linarith only [hp.2.2]))]; ring
  have hχ_ts : tsupport χ ⊆ Set.Icc (-39 / 10 : ℝ) (39 / 10) ×ˢ Set.Icc (-4 / 10 : ℝ) (119 / 10) :=
    closure_minimal (fun p hp => by
      by_contra hn; rw [Set.mem_prod, not_and_or] at hn
      rcases hn with h | h
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · have hz : ramp ((p.1 + 39 / 10) / (9 / 10)) = 0 := ramp_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by norm_num : (0 : ℝ) ≤ 9 / 10))
          exact hp (by dsimp [χ, ηx]; rw [hz]; ring)
        · have hz : ramp ((39 / 10 - p.1) / (9 / 10)) = 0 := ramp_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by norm_num : (0 : ℝ) ≤ 9 / 10))
          exact hp (by dsimp [χ, ηx]; rw [hz]; ring)
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · have hz : ramp ((p.2 + 4 / 10) / (4 / 10)) = 0 := ramp_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by norm_num : (0 : ℝ) ≤ 4 / 10))
          exact hp (by dsimp [χ, ηt]; rw [hz]; ring)
        · have hz : ramp ((119 / 10 - p.2) / (9 / 10)) = 0 := ramp_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by norm_num : (0 : ℝ) ≤ 9 / 10))
          exact hp (by dsimp [χ, ηt]; rw [hz]; ring))
      (isClosed_Icc.prod isClosed_Icc)
  have hχ_sub : tsupport χ ⊆ U₀ := hχ_ts.trans fun p hp =>
    ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
  have hχ_cs : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc) ((subset_tsupport χ).trans hχ_ts)
  let ψ : ℝ × ℝ → ℂ := fun p => ((χ p ^ 2 : ℝ) : ℂ) * u p
  have hψ_cd : ContDiff ℝ smTop ψ := (Complex.ofRealCLM.contDiff.comp (hχ_cd.pow 2)).mul hu_cd
  have hψ_ts : tsupport ψ ⊆ U₀ := (tsupport_mul_subset_left).trans ((closure_minimal (fun p hp => by
    by_contra hn; exact hp (by simp [image_eq_zero_of_notMem_tsupport hn])) isClosed_closure).trans hχ_sub)
  have hψ_cs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact
    (fun p hp => by by_contra hn; exact hp (by simp [ψ, image_eq_zero_of_notMem_tsupport hn]))
  have hw := hweak_rect ψ hψ_cd hψ_cs hψ_ts
  have hχ_d : ∀ p ∈ R₀, |pds χ p| ≤ M₀ ∧ |pdt χ p| ≤ M₀ := fun p hp => by
    have a1 := ramp_mem_Icc ((p.1 + 39 / 10) / (9 / 10)); have a2 := ramp_mem_Icc ((39 / 10 - p.1) / (9 / 10))
    have b2 := ramp_mem_Icc ((119 / 10 - p.2) / (9 / 10))
    have hηx_d : |deriv ηx p.1| ≤ M₀ := by
      rw [hM₀]
      have hd1 : HasDerivAt (fun σ => ramp ((σ + 39 / 10) / (9 / 10))) (deriv ramp ((p.1 + 39 / 10) / (9 / 10)) / (9 / 10)) p.1 :=
        ((contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp p.1 (((hasDerivAt_id p.1).add_const _).div_const _)).congr_deriv (by simp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun σ => ramp ((39 / 10 - σ) / (9 / 10))) (-(deriv ramp ((39 / 10 - p.1) / (9 / 10)) / (9 / 10))) p.1 :=
        ((contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp p.1 (((hasDerivAt_const p.1 _).sub (hasDerivAt_id p.1)).div_const _)).congr_deriv (by simp only [id_eq, Pi.sub_apply]; ring)
      have heq := (hd1.mul hd2).deriv
      change deriv ηx p.1 = _ at heq; rw [heq]
      calc _ ≤ |deriv ramp ((p.1 + 39 / 10) / (9 / 10)) / (9 / 10) * ramp ((39 / 10 - p.1) / (9 / 10))| +
               |ramp ((p.1 + 39 / 10) / (9 / 10)) * -(deriv ramp ((39 / 10 - p.1) / (9 / 10)) / (9 / 10))| := abs_add_le _ _
        _ ≤ (C_r / (9 / 10)) * 1 + 1 * (C_r / (9 / 10)) := add_le_add
            (by rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10), abs_of_nonneg a2.1]; exact mul_le_mul (div_le_div_of_nonneg_right (hCr _) (by norm_num)) a2.2 a2.1 (by positivity))
            (by rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10), abs_of_nonneg a1.1]; exact mul_le_mul a1.2 (div_le_div_of_nonneg_right (hCr _) (by norm_num)) (by positivity) zero_le_one)
        _ ≤ 3 * C_r := by linarith only [hCr_pos]
    have hηt_eq : ηt =ᶠ[𝓝 p.2] fun t => ramp ((119 / 10 - t) / (9 / 10)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.2) fun t ht => by
        dsimp [ηt]; rw [ramp_one_of_ge_one ((one_le_div (by norm_num)).mpr (by linarith only [ht.1])), one_mul]
    have hηt_d : |deriv ηt p.2| ≤ M₀ := by
      rw [hM₀]
      rw [hηt_eq.deriv_eq]
      have hd_in : HasDerivAt (fun t : ℝ => (119 / 10 - t) / (9 / 10)) (-(1 / (9 / 10))) p.2 :=
        (((hasDerivAt_const p.2 (119 / 10 : ℝ)).sub (hasDerivAt_id p.2)).div_const (9 / 10 : ℝ)).congr_deriv (by ring)
      have hd := ((contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt.comp p.2 hd_in).congr_deriv
        (show deriv ramp ((119 / 10 - p.2) / (9 / 10)) * -(1 / (9 / 10)) = -(deriv ramp ((119 / 10 - p.2) / (9 / 10)) / (9 / 10)) by ring)
      have hd_eq : deriv (fun t => ramp ((119 / 10 - t) / (9 / 10))) p.2 = -(deriv ramp ((119 / 10 - p.2) / (9 / 10)) / (9 / 10)) := hd.deriv
      rw [hd_eq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      have := div_le_div_of_nonneg_right (hCr ((119 / 10 - p.2) / (9 / 10))) (by norm_num : (0 : ℝ) ≤ 9 / 10)
      linarith only [this, hCr_pos]
    have hηt_1 : |ηt p.2| ≤ 1 := by
      have b1 := ramp_mem_Icc ((p.2 + 4 / 10) / (4 / 10))
      dsimp [ηt]; rw [abs_of_nonneg (mul_nonneg b1.1 b2.1)]
      exact (mul_le_of_le_one_left b2.1 b1.2).trans b2.2
    have hηx_1 : |ηx p.1| ≤ 1 := by
      dsimp [ηx]; rw [abs_of_nonneg (mul_nonneg a1.1 a2.1)]
      exact (mul_le_of_le_one_left a2.1 a1.2).trans a2.2
    constructor
    · have h1 : pds χ p = deriv ηx p.1 * ηt p.2 := ((hηx_cd.differentiable smTop_ne_zero p.1).hasDerivAt.mul_const (ηt p.2)).deriv
      rw [h1, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hηt_1).trans hηx_d
    · have h1 : pdt χ p = ηx p.1 * deriv ηt p.2 := ((hηt_cd.differentiable smTop_ne_zero p.2).hasDerivAt.const_mul (ηx p.1)).deriv
      rw [h1, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hηx_1).trans hηt_d
  have hpt_cacc : ∀ p ∈ R₀,
      (1 / 4 : ℝ) * (χ p ^ 2 * (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)) ≤
        ((5 / 2 : ℝ) * (2 * M₀ ^ 2) + 17 / 32) +
        ((1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
         α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
         (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) := fun p hp => by
    have hcl : p ∈ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12 := ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
    have hu1 : ‖u p‖ ≤ 1 := hu_clR0 p hcl
    have hu2 : ‖u p‖ ^ 2 ≤ 1 := by nlinarith only [hu1, norm_nonneg (u p)]
    have hχ1 : 0 ≤ χ p ∧ χ p ≤ 1 := hχ_rng p
    have hχ2 : χ p ^ 2 ≤ 1 := by nlinarith only [hχ1.1, hχ1.2]
    have hα := hα_pos p
    have hγ_lo : 16 / 17 ≤ 1 / α_K p := by rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 17) (by linarith only [hα.1])]; linarith only [hα.2]
    have hγ_hi : 1 / α_K p ≤ 16 / 15 := by rw [div_le_div_iff₀ (by linarith only [hα.1]) (by norm_num : (0 : ℝ) < 15)]; linarith only [hα.1]
    have hψs : cpds ψ p - Complex.I * (a p : ℂ) * ψ p =
        ((χ p ^ 2 : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) + ((2 * χ p * pds χ p : ℝ) : ℂ) * u p := by
      have h1 : cpds ψ p = ((2 * χ p * pds χ p : ℝ) : ℂ) * u p + ((χ p ^ 2 : ℝ) : ℂ) * cpds u p := by
        have hdχ : HasDerivAt (fun σ => χ (σ, p.2)) (pds χ p) p.1 := by
          have h0 := (hχ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
          exact h0.congr_deriv h0.deriv.symm
        have hdu : HasDerivAt (fun σ => u (σ, p.2)) (cpds u p) p.1 := by
          have h0 := (hu_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
          exact h0.congr_deriv h0.deriv.symm
        have := (((hdχ.pow 2).ofReal_comp).mul hdu).deriv
        change cpds ψ p = _ at this; rw [this]; simp only [Pi.pow_apply]; push_cast; ring
      rw [h1]; dsimp [ψ]; ring
    have hψt : cpdt ψ p = ((χ p ^ 2 : ℝ) : ℂ) * cpdt u p + ((2 * χ p * pdt χ p : ℝ) : ℂ) * u p := by
      have hdχ : HasDerivAt (fun t => χ (p.1, t)) (pdt χ p) p.2 := by
        have h0 := (hχ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        exact h0.congr_deriv h0.deriv.symm
      have hdu : HasDerivAt (fun t => u (p.1, t)) (cpdt u p) p.2 := by
        have h0 := (hu_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
        exact h0.congr_deriv h0.deriv.symm
      have := (((hdχ.pow 2).ofReal_comp).mul hdu).deriv
      change cpdt ψ p = _ at this; rw [this]; simp only [Pi.pow_apply]; push_cast; ring
    have hre_self : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
    have hre_y : ∀ (z w : ℂ) (c1 c2 : ℝ), 0 ≤ c1 → ‖w‖ ≤ 1 →
        |(z * starRingEnd ℂ (((2 * c1 * c2 : ℝ) : ℂ) * w)).re| ≤ (1 / 2) * c1 ^ 2 * ‖z‖ ^ 2 + 2 * c2 ^ 2 := fun z w c1 c2 hc1 hw1 => by
      have h1 : |(z * starRingEnd ℂ (((2 * c1 * c2 : ℝ) : ℂ) * w)).re| ≤ 2 * (c1 * ‖z‖) * |c2| := by
        calc _ ≤ ‖z * starRingEnd ℂ (((2 * c1 * c2 : ℝ) : ℂ) * w)‖ := Complex.abs_re_le_norm _
          _ = ‖z‖ * (2 * c1 * |c2| * ‖w‖) := by rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hc1]
          _ ≤ ‖z‖ * (2 * c1 * |c2| * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1 (by positivity)) (norm_nonneg _)
          _ = 2 * (c1 * ‖z‖) * |c2| := by ring
      nlinarith only [h1, sq_nonneg (c1 * ‖z‖ - 2 * |c2|), sq_abs c2]
    have hs_re : ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re =
        χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 +
        ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (((2 * χ p * pds χ p : ℝ) : ℂ) * u p)).re := by
      rw [hψs, map_add, map_mul, Complex.conj_ofReal, mul_add, Complex.add_re,
          show (cpds u p - Complex.I * (a p : ℂ) * u p) * (((χ p ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (cpds u p - Complex.I * (a p : ℂ) * u p)) =
            ((χ p ^ 2 : ℝ) : ℂ) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds u p - Complex.I * (a p : ℂ) * u p)) by ring,
          Complex.re_ofReal_mul, hre_self]
    have ht_re : (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re =
        χ p ^ 2 * ‖cpdt u p‖ ^ 2 + (cpdt u p * starRingEnd ℂ (((2 * χ p * pdt χ p : ℝ) : ℂ) * u p)).re := by
      rw [hψt, map_add, map_mul, Complex.conj_ofReal, mul_add, Complex.add_re,
          show cpdt u p * (((χ p ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (cpdt u p)) =
            ((χ p ^ 2 : ℝ) : ℂ) * (cpdt u p * starRingEnd ℂ (cpdt u p)) by ring,
          Complex.re_ofReal_mul, hre_self]
    have hu_re : (u p * starRingEnd ℂ (ψ p)).re = χ p ^ 2 * ‖u p‖ ^ 2 := by
      dsimp [ψ]; rw [map_mul, Complex.conj_ofReal,
        show u p * (((χ p ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (u p)) = ((χ p ^ 2 : ℝ) : ℂ) * (u p * starRingEnd ℂ (u p)) by ring,
        Complex.re_ofReal_mul, hre_self]
    have hys := hre_y (cpds u p - Complex.I * (a p : ℂ) * u p) (u p) (χ p) (pds χ p) hχ1.1 hu1
    have hyt := hre_y (cpdt u p) (u p) (χ p) (pdt χ p) hχ1.1 hu1
    have hds2 : pds χ p ^ 2 ≤ M₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ_d p hp).1 2
    have hdt2 : pdt χ p ^ 2 ≤ M₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ_d p hp).2 2
    have hpot : (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (χ p ^ 2 * ‖u p‖ ^ 2) ≤ 17 / 32 := by
      have h1 : (1 - ‖u p‖ ^ 2) * (χ p ^ 2 * ‖u p‖ ^ 2) ≤ 1 := by
        have ha : 0 ≤ 1 - ‖u p‖ ^ 2 := by linarith only [hu2]
        have hb : χ p ^ 2 * ‖u p‖ ^ 2 ≤ 1 := (mul_le_of_le_one_left (sq_nonneg _) hχ2).trans hu2
        nlinarith only [ha, hb, sq_nonneg ‖u p‖]
      nlinarith only [hα.2, h1, mul_nonneg (show 0 ≤ 1 - ‖u p‖ ^ 2 by linarith only [hu2]) (mul_nonneg (sq_nonneg (χ p)) (sq_nonneg ‖u p‖))]
    rw [hs_re, ht_re, hu_re]
    have hys' := (abs_le.mp hys).1; have hyt' := (abs_le.mp hyt).1
    have hs_ge : (1 / 4 : ℝ) * (χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2) - (5 / 2 : ℝ) * M₀ ^ 2 ≤
        (1 / α_K p) * (χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 +
          ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (((2 * χ p * pds χ p : ℝ) : ℂ) * u p)).re) := by
      have hb1 : (1 / 2 : ℝ) * (χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2) - 2 * M₀ ^ 2 ≤
          χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 +
          ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (((2 * χ p * pds χ p : ℝ) : ℂ) * u p)).re := by linarith only [hys', hds2]
      have hγp : 0 ≤ 1 / α_K p := by linarith only [hγ_lo]
      have hmul := mul_le_mul_of_nonneg_left hb1 hγp
      have hM : (1 / α_K p) * (2 * M₀ ^ 2) ≤ (5 / 2 : ℝ) * M₀ ^ 2 := by nlinarith only [hγ_hi, sq_nonneg M₀]
      have hS : (1 / 4 : ℝ) * (χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2) ≤
          (1 / α_K p) * ((1 / 2 : ℝ) * (χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2)) := by
        nlinarith only [hγ_lo, mul_nonneg (sq_nonneg (χ p)) (sq_nonneg ‖cpds u p - Complex.I * (a p : ℂ) * u p‖)]
      linarith only [hmul, hM, hS]
    have ht_ge : (1 / 4 : ℝ) * (χ p ^ 2 * ‖cpdt u p‖ ^ 2) - (5 / 2 : ℝ) * M₀ ^ 2 ≤
        α_K p * (χ p ^ 2 * ‖cpdt u p‖ ^ 2 + (cpdt u p * starRingEnd ℂ (((2 * χ p * pdt χ p : ℝ) : ℂ) * u p)).re) := by
      have hb1 : (1 / 2 : ℝ) * (χ p ^ 2 * ‖cpdt u p‖ ^ 2) - 2 * M₀ ^ 2 ≤
          χ p ^ 2 * ‖cpdt u p‖ ^ 2 + (cpdt u p * starRingEnd ℂ (((2 * χ p * pdt χ p : ℝ) : ℂ) * u p)).re := by linarith only [hyt', hdt2]
      have hmul := mul_le_mul_of_nonneg_left hb1 (show 0 ≤ α_K p by linarith only [hα.1])
      have hM : α_K p * (2 * M₀ ^ 2) ≤ (5 / 2 : ℝ) * M₀ ^ 2 := by nlinarith only [hα.2, sq_nonneg M₀]
      have hT : (1 / 4 : ℝ) * (χ p ^ 2 * ‖cpdt u p‖ ^ 2) ≤ α_K p * ((1 / 2 : ℝ) * (χ p ^ 2 * ‖cpdt u p‖ ^ 2)) := by
        nlinarith only [hα.1, mul_nonneg (sq_nonneg (χ p)) (sq_nonneg ‖cpdt u p‖)]
      linarith only [hmul, hM, hT]
    have hdist : (1 / 4 : ℝ) * (χ p ^ 2 * (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)) =
        (1 / 4 : ℝ) * (χ p ^ 2 * ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2) + (1 / 4 : ℝ) * (χ p ^ 2 * ‖cpdt u p‖ ^ 2) := by ring
    linarith only [hs_ge, ht_ge, hpot, hdist]
  -- Integrate `hpt_cacc` over `R₀`, use `hw`, and restrict to `Q₁`!
  let lhs_f : ℝ × ℝ → ℝ := fun p => (1 / 4 : ℝ) * (χ p ^ 2 * (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2))
  let rhs_w : ℝ × ℝ → ℝ := fun p =>
    (1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
    α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
    (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re
  have hD_c : Continuous (fun p => cpds u p - Complex.I * (a p : ℂ) * u p) :=
    (cpds_cd hu_cd).continuous.sub ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ha_cd.continuous)).mul hu_cd.continuous)
  have hDψ_c : Continuous (fun p => cpds ψ p - Complex.I * (a p : ℂ) * ψ p) :=
    (cpds_cd hψ_cd).continuous.sub ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ha_cd.continuous)).mul hψ_cd.continuous)
  have hlhs_c : Continuous lhs_f :=
    continuous_const.mul ((hχ_cd.continuous.pow 2).mul ((hD_c.norm.pow 2).add ((cpdt_cd hu_cd).continuous.norm.pow 2)))
  have hrhs_c : Continuous rhs_w := by
    have hγc : Continuous (fun p => 1 / α_K p) := continuous_const.div hα_K_cd.continuous fun p => by linarith only [(hα_pos p).1]
    have hns_c : Continuous (fun p => ‖u p‖ ^ 2) := hu_cd.continuous.norm.pow 2
    exact ((hγc.mul (Complex.continuous_re.comp (hD_c.mul (Complex.continuous_conj.comp hDψ_c)))).add
      (hα_K_cd.continuous.mul (Complex.continuous_re.comp ((cpdt_cd hu_cd).continuous.mul (Complex.continuous_conj.comp (cpdt_cd hψ_cd).continuous))))).sub
      (((hα_K_cd.continuous.div_const 2).mul (continuous_const.sub hns_c)).mul (Complex.continuous_re.comp (hu_cd.continuous.mul (Complex.continuous_conj.comp hψ_cd.continuous))))
  have hR0_i : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → IntegrableOn f R₀ := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  have hvol_R0 : (volume R₀).toReal = 96 := by
    rw [show volume R₀ = volume (Set.Ioo (-4 : ℝ) 4) * volume (Set.Ioo (0 : ℝ) 12) from Measure.prod_prod _ _,
        Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hint_bd : ∫ p in R₀, lhs_f p ≤ ((5 / 2 : ℝ) * (2 * M₀ ^ 2) + 17 / 32) * 96 := by
    have h1 : ∫ p in R₀, lhs_f p ≤ ∫ p in R₀, (((5 / 2 : ℝ) * (2 * M₀ ^ 2) + 17 / 32) + rhs_w p) :=
      setIntegral_mono_on (hR0_i hlhs_c) (hR0_i (continuous_const.add hrhs_c)) (isOpen_Ioo.prod isOpen_Ioo).measurableSet hpt_cacc
    rw [integral_add (μ := volume.restrict R₀) (f := fun _ => (5 / 2 : ℝ) * (2 * M₀ ^ 2) + 17 / 32) (g := rhs_w) (hR0_i continuous_const) (hR0_i hrhs_c), show ∫ p in R₀, rhs_w p = 0 from hw, add_zero,
        setIntegral_const, smul_eq_mul, Measure.real, hvol_R0] at h1
    linarith only [h1]
  have hcov_Q1 : ∫ p in Q₁, (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) ≤ C_cov := by
    have hQ1_o : Set.Ioo (-3 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) 11 ⊆ R₀ :=
      Set.prod_mono (Set.Ioo_subset_Ioo (by norm_num) (by norm_num)) (Set.Ioo_subset_Ioo le_rfl (by norm_num))
    have hsub : ∫ p in Set.Ioo (-3 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) 11, (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) ≤
        4 * ∫ p in R₀, lhs_f p := by
      calc _ = 4 * ∫ p in Set.Ioo (-3 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) 11, lhs_f p := by
            rw [← integral_const_mul]; refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
            dsimp [lhs_f]; rw [hχ_1 p ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩]; ring
        _ ≤ 4 * ∫ p in R₀, lhs_f p := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (hR0_i hlhs_c) (Eventually.of_forall fun _ => by dsimp [lhs_f]; positivity) (Eventually.of_forall hQ1_o)) (by norm_num)
    have hae_Q1 : (Set.Ioo (-3 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) 11 : Set (ℝ × ℝ)) =ᵐ[volume] Q₁ := by
      change (Set.Ioo (-3 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) 11 : Set (ℝ × ℝ)) =ᵐ[volume] (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11 : Set (ℝ × ℝ))
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self), measure_empty], by
        have : (Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11) \ (Set.Ioo (-3 : ℝ) 3 ×ˢ Set.Ioo (0 : ℝ) 11) ⊆
            (({(-3 : ℝ)} ∪ {3}) ×ˢ Set.Icc (0 : ℝ) 11) ∪ (Set.Icc (-3 : ℝ) 3 ×ˢ ({(0 : ℝ)} ∪ {11})) := by
          intro p hp; by_contra h; apply hp.2; constructor
          · exact ⟨lt_of_le_of_ne hp.1.1.1 fun he => h (Or.inl ⟨Or.inl he.symm, hp.1.2⟩),
                   lt_of_le_of_ne hp.1.1.2 fun he => h (Or.inl ⟨Or.inr he, hp.1.2⟩)⟩
          · exact ⟨lt_of_le_of_ne hp.1.2.1 fun he => h (Or.inr ⟨hp.1.1, Or.inl he.symm⟩),
                   lt_of_le_of_ne hp.1.2.2 fun he => h (Or.inr ⟨hp.1.1, Or.inr he⟩)⟩
        refine measure_mono_null this (measure_union_null ?_ ?_)
        · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, (Set.toFinite ({(-3 : ℝ)} ∪ {3})).measure_zero volume, zero_mul]
        · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, (Set.toFinite ({(0 : ℝ)} ∪ {11})).measure_zero volume, mul_zero]⟩
    rw [← setIntegral_congr_set hae_Q1]; rw [hC_cov]; linarith only [hsub, hint_bd]
  -- Convert `‖D_s u‖² + ‖cpdt u‖²` to `‖cpds u‖² + ‖cpdt u‖²` on `Q₁`!
  have hpt_u : ∀ p ∈ Q₁, ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2 ≤
      2 * (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) + 2 * A_max ^ 2 := fun p hp => by
    have ha_bd : |a p| ≤ A_max := by
      rw [ha_def p]
      calc |∫ v in (0 : ℝ)..p.2, α_K (p.1, v) * b (p.1, v)|
          ≤ ∫ v in (0 : ℝ)..p.2, |α_K (p.1, v) * b (p.1, v)| := intervalIntegral.abs_integral_le_integral_abs hp.2.1
        _ ≤ ∫ _v in (0 : ℝ)..p.2, 4 * C₀ :=
            intervalIntegral.integral_mono_on (μ := volume) hp.2.1
              ((hα_K_cd.continuous.mul hb_cd.continuous).abs.comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 p.2)
              intervalIntegrable_const fun v hv => by
                have hvQ : (p.1, v) ∈ Q₁ := ⟨hp.1, ⟨hv.1, hv.2.trans hp.2.2⟩⟩
                rw [abs_mul, abs_of_pos (by linarith only [(hα_pos (p.1, v)).1]), abs_of_nonneg (hub_Q1 (p.1, v) hvQ).2.1]
                nlinarith only [(hα_pos (p.1, v)).2, (hub_Q1 (p.1, v) hvQ).2.1, (hub_Q1 (p.1, v) hvQ).2.2, hC₀]
        _ = p.2 * (4 * C₀) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ ≤ A_max := by rw [hA_max]; nlinarith only [hp.2.2, hC₀]
    have htri : ‖cpds u p‖ ≤ ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ + |a p| := by
      calc ‖cpds u p‖ = ‖(cpds u p - Complex.I * (a p : ℂ) * u p) + Complex.I * (a p : ℂ) * u p‖ := by ring_nf
        _ ≤ _ + ‖Complex.I * (a p : ℂ) * u p‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl (by
            simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (hub_Q1 p hp).1)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have ha2 : |a p| ^ 2 ≤ A_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_bd 2
    nlinarith only [hsq, ha2, sq_nonneg (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ - |a p|), sq_nonneg ‖cpdt u p‖]
  have hgrad_c : Continuous (fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) :=
    ((cpds_cd hu_cd).continuous.norm.pow 2).add ((cpdt_cd hu_cd).continuous.norm.pow 2)
  have hD2_c : Continuous (fun p => ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) :=
    (hD_c.norm.pow 2).add ((cpdt_cd hu_cd).continuous.norm.pow 2)
  have heq_int : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, (‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2) =
      ∫ p in Q₁, (‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) := by
    have hae_s : (Set.Ioc (-3 : ℝ) 3 ×ˢ Set.Ioc (0 : ℝ) 11 : Set (ℝ × ℝ)) =ᵐ[volume] Q₁ := by
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self), measure_empty], by
        have : Q₁ \ (Set.Ioc (-3 : ℝ) 3 ×ˢ Set.Ioc (0 : ℝ) 11) ⊆
            ({(-3 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 11) ∪ (Set.Icc (-3 : ℝ) 3 ×ˢ {(0 : ℝ)}) := by
          intro p hp; by_contra h; apply hp.2; constructor
          · exact ⟨lt_of_le_of_ne hp.1.1.1 fun he => h (Or.inl ⟨he.symm, hp.1.2⟩), hp.1.1.2⟩
          · exact ⟨lt_of_le_of_ne hp.1.2.1 fun he => h (Or.inr ⟨hp.1.1, he.symm⟩), hp.1.2.2⟩
        refine measure_mono_null this (measure_union_null ?_ ?_)
        · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_singleton, zero_mul]
        · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_singleton, mul_zero]⟩
    rw [← setIntegral_congr_set hae_s, intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 11)]
    exact (MeasureTheory.setIntegral_prod _ ((hgrad_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))).symm
  rw [heq_int]
  have hvol_Q1 : (volume Q₁).toReal = 66 := by
    rw [show volume Q₁ = volume (Set.Icc (-3 : ℝ) 3) * volume (Set.Icc (0 : ℝ) 11) from Measure.prod_prod _ _,
        Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hgi : IntegrableOn (fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) Q₁ volume :=
    hgrad_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hdi : IntegrableOn (fun p => ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) Q₁ volume :=
    hD2_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hci : IntegrableOn (fun _ : ℝ × ℝ => 2 * A_max ^ 2) Q₁ volume :=
    integrableOn_const (by rw [show volume Q₁ = volume (Set.Icc (-3 : ℝ) 3) * volume (Set.Icc (0 : ℝ) 11) from Measure.prod_prod _ _, Real.volume_Icc, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hm : ∫ p in Q₁, (‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) ≤
      ∫ p in Q₁, (2 * (‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) + 2 * A_max ^ 2) :=
    setIntegral_mono_on hgi ((hdi.const_mul 2).add hci) (measurableSet_Icc.prod measurableSet_Icc) hpt_u
  rw [integral_add (μ := volume.restrict Q₁) (hdi.const_mul 2) hci, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, hvol_Q1] at hm
  rw [hC₁]; linarith only [hm, hcov_Q1]

lemma fermi_hpde {u : ℝ × ℝ → ℂ} {α_K a : ℝ × ℝ → ℝ}
    (hu_cd : ContDiff ℝ smTop u) (hα_K_cd : ContDiff ℝ smTop α_K) (ha_cd : ContDiff ℝ smTop a)
    (hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16)
    {p : ℝ × ℝ}
    (h0 : -((cpds (fun q => ((1 / α_K q : ℝ) : ℂ) * (cpds u q - Complex.I * (a q : ℂ) * u q)) p -
        Complex.I * (a p : ℂ) * (((1 / α_K p : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p)))) -
      cpdt (fun q => (α_K q : ℂ) * cpdt u q) p - (((α_K p / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p) = 0) :
    let γ := (α_K p)⁻¹; let γ_s := -γ ^ 2 * pds α_K p
    (γ ^ 2 : ℂ) * cpds (cpds u) p + cpdt (cpdt u) p =
      -((γ * γ_s : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
      2 * Complex.I * ((γ ^ 2 * a p : ℝ) : ℂ) * cpds u p +
      (Complex.I * ((γ ^ 2 * pds a p : ℝ) : ℂ) + ((γ ^ 2 * a p ^ 2 : ℝ) : ℂ)) * u p -
      ((γ * pdt α_K p : ℝ) : ℂ) * cpdt u p -
      ((1 / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p := by
  intro γ γ_s
  let G1 : ℝ × ℝ → ℂ := fun q => ((1 / α_K q : ℝ) : ℂ) * (cpds u q - Complex.I * (a q : ℂ) * u q)
  let G2 : ℝ × ℝ → ℂ := fun q => (α_K q : ℂ) * cpdt u q
  change -(cpds G1 p - Complex.I * (a p : ℂ) * G1 p) - cpdt G2 p - (((α_K p / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p) = 0 at h0
  have hαp : α_K p ≠ 0 := by linarith only [(hα_pos p).1]
  have hγ_d : HasDerivAt (fun σ => 1 / α_K (σ, p.2)) γ_s p.1 := by
    have ha_d := (hα_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hda : fderiv ℝ α_K p (1, 0) = pds α_K p :=
      (((hα_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv).symm
    have h1 : HasDerivAt (fun σ => (α_K (σ, p.2))⁻¹) γ_s p.1 :=
      (ha_d.inv hαp).congr_deriv (by rw [hda]; dsimp [γ_s, γ]; ring)
    simpa only [one_div] using h1
  have hD_d : HasDerivAt (fun σ => cpds u (σ, p.2) - Complex.I * (a (σ, p.2) : ℂ) * u (σ, p.2))
      (cpds (cpds u) p - Complex.I * ((pds a p : ℝ) : ℂ) * u p - Complex.I * (a p : ℂ) * cpds u p) p.1 := by
    have h1 := ((cpds_cd hu_cd).differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h2 := ((ha_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).ofReal_comp
    have h3 := (hu_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    refine (h1.sub ((h2.const_mul Complex.I).mul h3)).congr_deriv ?_
    have e1 : fderiv ℝ (cpds u) p (1, 0) = cpds (cpds u) p := h1.deriv.symm
    have e2 : fderiv ℝ a p (1, 0) = pds a p :=
      (((ha_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv).symm
    have e3 : fderiv ℝ u p (1, 0) = cpds u p := h3.deriv.symm
    dsimp only [Function.comp_apply, id_eq]; rw [e1, e2, e3]; ring
  have hG1_d : cpds G1 p = (γ_s : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
      (γ : ℂ) * (cpds (cpds u) p - Complex.I * ((pds a p : ℝ) : ℂ) * u p - Complex.I * (a p : ℂ) * cpds u p) := by
    have := ((hγ_d.ofReal_comp).mul hD_d).deriv
    change cpds G1 p = _ at this; simpa only [γ, one_div] using this
  have hG2_d : cpdt G2 p = ((pdt α_K p : ℝ) : ℂ) * cpdt u p + (α_K p : ℂ) * cpdt (cpdt u) p := by
    have h1 := (hα_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have h2 := (cpdt_cd hu_cd).differentiable smTop_ne_zero p |>.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    refine ((h1.ofReal_comp).mul h2).deriv.trans ?_
    have e1 : fderiv ℝ α_K p (0, 1) = pdt α_K p := h1.deriv.symm
    have e2 : fderiv ℝ (cpdt u) p (0, 1) = cpdt (cpdt u) p := h2.deriv.symm
    dsimp only [Function.comp_apply, id_eq]; rw [e1, e2]
  rw [hG1_d, hG2_d] at h0
  dsimp only [G1] at h0
  have hαc : (α_K p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hαp
  have hdiv := congrArg ((γ : ℂ) * ·) h0
  rw [mul_zero] at hdiv
  dsimp only [γ] at hdiv ⊢
  push_cast at hdiv ⊢
  field_simp [hαc] at hdiv ⊢
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -hdiv - 2 * (a p : ℂ) ^ 2 * u p * hI2


lemma fermi_pde_and_neumann {u : ℝ × ℝ → ℂ} {α_K a : ℝ × ℝ → ℝ}
    (hu_cd : ContDiff ℝ smTop u) (hα_K_cd : ContDiff ℝ smTop α_K) (ha_cd : ContDiff ℝ smTop a)
    (hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16)
    (hweak_rect : ∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ smTop ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 →
      ∫ p in Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (0 : ℝ) 12,
        ((1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
          α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
          (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) = 0) :
    (∀ s ∈ Set.Icc (-3 : ℝ) 3, cpdt u (s, 0) = 0) ∧
    (∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
      let γ := (α_K p)⁻¹; let γ_s := -γ ^ 2 * pds α_K p
      (γ ^ 2 : ℂ) * cpds (cpds u) p + cpdt (cpdt u) p =
        -((γ * γ_s : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
        2 * Complex.I * ((γ ^ 2 * a p : ℝ) : ℂ) * cpds u p +
        (Complex.I * ((γ ^ 2 * pds a p : ℝ) : ℂ) + ((γ ^ 2 * a p ^ 2 : ℝ) : ℂ)) * u p -
        ((γ * pdt α_K p : ℝ) : ℂ) * cpdt u p -
        ((1 / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p) := by
  let U₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12
  let R₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (0 : ℝ) 12
  let Q₁ : Set (ℝ × ℝ) := Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11
  have hR0_U0 : R₀ ⊆ U₀ := fun p hp => ⟨hp.1, ⟨by linarith only [hp.2.1], hp.2.2⟩⟩
  have hQ1_clR0 : Q₁ ⊆ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12 := fun p hp =>
    ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
  let G1 : ℝ × ℝ → ℂ := fun p => ((1 / α_K p : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p)
  let G2 : ℝ × ℝ → ℂ := fun p => (α_K p : ℂ) * cpdt u p
  have hG1_cd : ContDiff ℝ smTop G1 :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.div hα_K_cd fun p => by linarith only [(hα_pos p).1])).mul
      ((cpds_cd hu_cd).sub ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ha_cd)).mul hu_cd))
  have hG2_cd : ContDiff ℝ smTop G2 :=
    (Complex.ofRealCLM.contDiff.comp hα_K_cd).mul (cpdt_cd hu_cd)
  let E_pde : ℝ × ℝ → ℂ := fun p =>
    -(cpds G1 p - Complex.I * (a p : ℂ) * G1 p) - cpdt G2 p - (((α_K p / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p)
  have hE_c : Continuous E_pde := by
    have hns : Continuous (fun p => ‖u p‖ ^ 2) := hu_cd.continuous.norm.pow 2
    exact ((((cpds_cd hG1_cd).continuous.sub ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ha_cd.continuous)).mul hG1_cd.continuous)).neg).sub
      (cpdt_cd hG2_cd).continuous).sub ((Complex.ofRealCLM.continuous.comp ((hα_K_cd.continuous.div_const 2).mul (continuous_const.sub hns))).mul hu_cd.continuous)
  have h_ibp : ∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ smTop ψ → HasCompactSupport ψ → tsupport ψ ⊆ U₀ →
      ∫ p in R₀, (E_pde p * starRingEnd ℂ (ψ p)).re = ∫ s in (-4 : ℝ)..4, (G2 (s, 0) * starRingEnd ℂ (ψ (s, 0))).re := by
    intro ψ hψ_cd hψ_cs hψ_sub
    have hψ_lr : ∀ t ∈ Set.Icc (0 : ℝ) 12, ψ (-4, t) = 0 ∧ ψ (4, t) = 0 := fun t _ =>
      ⟨image_eq_zero_of_notMem_tsupport fun h => by linarith only [(hψ_sub h).1.1],
       image_eq_zero_of_notMem_tsupport fun h => by linarith only [(hψ_sub h).1.2]⟩
    have hψ_top : ∀ s ∈ Set.Icc (-4 : ℝ) 4, ψ (s, 12) = 0 := fun s _ =>
      image_eq_zero_of_notMem_tsupport fun h => by linarith only [(hψ_sub h).2.2]
    have hR0_eq : ∀ {f : ℝ × ℝ → ℝ}, Continuous f →
        ∫ p in R₀, f p = ∫ s in (-4 : ℝ)..4, ∫ t in (0 : ℝ)..12, f (s, t) := fun {f} hf => by
      have hae : (Set.Ioc (-4 : ℝ) 4 ×ˢ Set.Ioc (0 : ℝ) 12 : Set (ℝ × ℝ)) =ᵐ[volume] R₀ :=
        MeasureTheory.ae_eq_set.mpr ⟨by
          have : (Set.Ioc (-4 : ℝ) 4 ×ˢ Set.Ioc (0 : ℝ) 12) \ R₀ ⊆
              ({(4 : ℝ)} ×ˢ Set.Icc (0 : ℝ) 12) ∪ (Set.Icc (-4 : ℝ) 4 ×ˢ {(12 : ℝ)}) := by
            intro p hp; by_contra h; apply hp.2; constructor
            · exact ⟨hp.1.1.1, lt_of_le_of_ne hp.1.1.2 fun he => h (Or.inl ⟨he, Set.Ioc_subset_Icc_self hp.1.2⟩)⟩
            · exact ⟨hp.1.2.1, lt_of_le_of_ne hp.1.2.2 fun he => h (Or.inr ⟨Set.Ioc_subset_Icc_self hp.1.1, he⟩)⟩
          refine measure_mono_null this (measure_union_null ?_ ?_)
          · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_singleton, zero_mul]
          · rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod, Real.volume_singleton, mul_zero], by
          have : R₀ \ (Set.Ioc (-4 : ℝ) 4 ×ˢ Set.Ioc (0 : ℝ) 12) = ∅ := Set.sdiff_eq_empty.mpr (Set.prod_mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self)
          rw [this, measure_empty]⟩
      rw [← setIntegral_congr_set hae, intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 12)]
      exact MeasureTheory.setIntegral_prod _ ((hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
    let f1 : ℝ × ℝ → ℝ := fun p => ((cpds G1 p - Complex.I * (a p : ℂ) * G1 p) * starRingEnd ℂ (ψ p)).re +
      (G1 p * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re
    let f2 : ℝ × ℝ → ℝ := fun p => (cpdt G2 p * starRingEnd ℂ (ψ p)).re + (G2 p * starRingEnd ℂ (cpdt ψ p)).re
    have hf1_c : Continuous f1 :=
      (Complex.continuous_re.comp (((cpds_cd hG1_cd).continuous.sub ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ha_cd.continuous)).mul hG1_cd.continuous)).mul (Complex.continuous_conj.comp hψ_cd.continuous))).add
      (Complex.continuous_re.comp (hG1_cd.continuous.mul (Complex.continuous_conj.comp ((cpds_cd hψ_cd).continuous.sub ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ha_cd.continuous)).mul hψ_cd.continuous)))))
    have hf2_c : Continuous f2 :=
      (Complex.continuous_re.comp ((cpdt_cd hG2_cd).continuous.mul (Complex.continuous_conj.comp hψ_cd.continuous))).add
      (Complex.continuous_re.comp (hG2_cd.continuous.mul (Complex.continuous_conj.comp (cpdt_cd hψ_cd).continuous)))
    have hI1 : ∫ p in R₀, f1 p = 0 := by
      rw [hR0_eq hf1_c]
      have hsw : ∫ s in (-4 : ℝ)..4, ∫ t in (0 : ℝ)..12, f1 (s, t) = ∫ t in (0 : ℝ)..12, ∫ s in (-4 : ℝ)..4, f1 (s, t) := by
        have hI : Integrable f1 ((volume.restrict (Set.Ioc (-4 : ℝ) 4)).prod (volume.restrict (Set.Ioc (0 : ℝ) 12))) := by
          rw [Measure.prod_restrict]; exact (hf1_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        simpa only [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4), intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 12)] using MeasureTheory.integral_integral_swap (f := fun s t => f1 (s, t)) hI
      rw [hsw]
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans intervalIntegral.integral_zero
      have ht' : t ∈ Set.Icc (0 : ℝ) 12 := by rwa [Set.uIcc_of_le (by norm_num)] at ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -4) (b := 4)
        (f := fun s => (G1 (s, t) * starRingEnd ℂ (ψ (s, t))).re) (f' := fun s => f1 (s, t))
        (fun s _ => by
          have hg := (hG1_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
          have hp := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s ((hψ_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))
          have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hg.mul hp)
          refine h1.congr_deriv ?_
          have hdg : fderiv ℝ G1 (s, t) (1, 0) = cpds G1 (s, t) :=
            (((hG1_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv).symm
          have hdp : fderiv ℝ ψ (s, t) (1, 0) = cpds ψ (s, t) :=
            (((hψ_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv).symm
          dsimp [f1]; rw [hdg, hdp]
          simp only [map_sub, map_mul, Complex.reCLM_apply, Complex.conjCLE_apply, Complex.conj_I, Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]; ring)
        ((hf1_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-4) 4)
      rw [hftc, (hψ_lr t ht').1, (hψ_lr t ht').2]; simp
    have hI2 : ∫ p in R₀, f2 p = -∫ s in (-4 : ℝ)..4, (G2 (s, 0) * starRingEnd ℂ (ψ (s, 0))).re := by
      rw [hR0_eq hf2_c]
      have hin : ∀ s ∈ Set.uIcc (-4 : ℝ) 4, ∫ t in (0 : ℝ)..12, f2 (s, t) = -(G2 (s, 0) * starRingEnd ℂ (ψ (s, 0))).re := fun s hs => by
        have hs' : s ∈ Set.Icc (-4 : ℝ) 4 := by rwa [Set.uIcc_of_le (by norm_num)] at hs
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 12)
          (f := fun t => (G2 (s, t) * starRingEnd ℂ (ψ (s, t))).re) (f' := fun t => f2 (s, t))
          (fun t _ => by
            have hg := (hG2_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
            have hp := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t ((hψ_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
            have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg.mul hp)
            refine h1.congr_deriv ?_
            have hdg : fderiv ℝ G2 (s, t) (0, 1) = cpdt G2 (s, t) :=
              (((hG2_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv).symm
            have hdp : fderiv ℝ ψ (s, t) (0, 1) = cpdt ψ (s, t) :=
              (((hψ_cd.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv).symm
            dsimp [f2]; rw [hdg, hdp])
          ((hf2_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 12)
        rw [hftc, hψ_top s hs']; simp
      rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_neg]
    have hpt_eq : ∀ p, (E_pde p * starRingEnd ℂ (ψ p)).re =
        ((1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
         α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
         (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) - (f1 p + f2 p) := fun p => by
      have h1 : (G1 p * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re =
          (1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re := by
        dsimp only [G1]; rw [mul_assoc, Complex.re_ofReal_mul]
      have h2 : (G2 p * starRingEnd ℂ (cpdt ψ p)).re = α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re := by
        dsimp only [G2]; rw [mul_assoc, Complex.re_ofReal_mul]
      dsimp only [E_pde, f1, f2]
      rw [sub_mul, sub_mul, neg_mul, mul_assoc (((α_K p / 2 * (1 - ‖u p‖ ^ 2)) : ℝ) : ℂ), Complex.sub_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul, h1, h2]; ring
    have hw_i : IntegrableOn (fun p => (1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
        α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
        (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) R₀ := by
      have hγc : Continuous (fun p => 1 / α_K p) := continuous_const.div hα_K_cd.continuous fun p => by linarith only [(hα_pos p).1]
      have hD_c : Continuous (fun p => cpds u p - Complex.I * (a p : ℂ) * u p) :=
        (cpds_cd hu_cd).continuous.sub ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ha_cd.continuous)).mul hu_cd.continuous)
      have hDψ_c : Continuous (fun p => cpds ψ p - Complex.I * (a p : ℂ) * ψ p) :=
        (cpds_cd hψ_cd).continuous.sub ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ha_cd.continuous)).mul hψ_cd.continuous)
      have h1_c : Continuous (fun p => (1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re) :=
        hγc.mul (Complex.continuous_re.comp (hD_c.mul (Complex.continuous_conj.comp hDψ_c)))
      have h2_c : Continuous (fun p => α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re) :=
        hα_K_cd.continuous.mul (Complex.continuous_re.comp ((cpdt_cd hu_cd).continuous.mul (Complex.continuous_conj.comp (cpdt_cd hψ_cd).continuous)))
      have h3_c : Continuous (fun p => (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) :=
        ((hα_K_cd.continuous.div_const 2).mul (continuous_const.sub (hu_cd.continuous.norm.pow 2))).mul (Complex.continuous_re.comp (hu_cd.continuous.mul (Complex.continuous_conj.comp hψ_cd.continuous)))
      have hc := (h1_c.add h2_c).sub h3_c
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hf1_i : IntegrableOn f1 R₀ := (hf1_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hf2_i : IntegrableOn f2 R₀ := (hf2_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    simp_rw [hpt_eq]
    rw [integral_sub (μ := volume.restrict R₀) (g := fun p => f1 p + f2 p) hw_i (hf1_i.add hf2_i), integral_add (μ := volume.restrict R₀) hf1_i hf2_i, hweak_rect ψ hψ_cd hψ_cs hψ_sub, hI1, hI2]; ring
  have hE_zero : ∀ p ∈ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12, E_pde p = 0 := by
    have hre0 := fund_lemma_2d (by norm_num : (-4 : ℝ) < 4) (by norm_num : (0 : ℝ) < 12) (Complex.continuous_re.comp hE_c)
      fun φ hφ_cd hφ_cs hφ_sub => by
        have h1 := h_ibp (fun p => (φ p : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ_cd)
          (HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun p hp => by by_contra hn; exact hp (by simp [image_eq_zero_of_notMem_tsupport hn]))
          ((closure_minimal (fun p hp => by by_contra hn; exact hp (by simp [image_eq_zero_of_notMem_tsupport hn])) isClosed_closure).trans (hφ_sub.trans hR0_U0))
        have h0s : ∀ s ∈ Set.uIcc (-4 : ℝ) 4, (G2 (s, 0) * starRingEnd ℂ ((φ (s, 0) : ℂ))).re = 0 := fun s _ => by
          have : φ (s, 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith only [(hφ_sub h).2.1]
          simp [this]
        rw [intervalIntegral.integral_congr h0s, intervalIntegral.integral_zero] at h1
        simpa only [Function.comp_apply, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h1
    have him0 := fund_lemma_2d (by norm_num : (-4 : ℝ) < 4) (by norm_num : (0 : ℝ) < 12) (Complex.continuous_im.comp hE_c)
      fun φ hφ_cd hφ_cs hφ_sub => by
        have h1 := h_ibp (fun p => Complex.I * (φ p : ℂ)) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd))
          (HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun p hp => by by_contra hn; exact hp (by simp [image_eq_zero_of_notMem_tsupport hn]))
          ((closure_minimal (fun p hp => by by_contra hn; exact hp (by simp [image_eq_zero_of_notMem_tsupport hn])) isClosed_closure).trans (hφ_sub.trans hR0_U0))
        have h0s : ∀ s ∈ Set.uIcc (-4 : ℝ) 4, (G2 (s, 0) * starRingEnd ℂ (Complex.I * (φ (s, 0) : ℂ))).re = 0 := fun s _ => by
          have : φ (s, 0) = 0 := image_eq_zero_of_notMem_tsupport fun h => by linarith only [(hφ_sub h).2.1]
          simp [this]
        rw [intervalIntegral.integral_congr h0s, intervalIntegral.integral_zero] at h1
        simpa only [Function.comp_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero, mul_neg, neg_mul, neg_neg, one_mul] using h1
    intro p hp; exact Complex.ext (hre0 p hp) (him0 p hp)
  refine ⟨?_, ?_⟩
  ·
      let bt : ℝ → ℝ := fun t => ramp ((t + 1 / 4) * 8) * ramp (1 - t)
      have hbt_cd : ContDiff ℝ smTop bt :=
        (contDiff_ramp.comp ((contDiff_id.add contDiff_const).mul contDiff_const)).mul (contDiff_ramp.comp (contDiff_const.sub contDiff_id))
      have hbt_0 : bt 0 = 1 := by dsimp [bt]; rw [ramp_one_of_ge_one (by norm_num), ramp_one_of_ge_one (by norm_num), mul_one]
      have hbt_ts : tsupport bt ⊆ Set.Icc (-1 / 4 : ℝ) 1 := closure_minimal (fun t ht => by
        by_contra hn; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with h | h
        · have hz : ramp ((t + 1 / 4) * 8) = 0 := ramp_zero_of_nonpos (by linarith only [h])
          exact ht (by dsimp [bt]; rw [hz]; ring)
        · have hz : ramp (1 - t) = 0 := ramp_zero_of_nonpos (by linarith only [h])
          exact ht (by dsimp [bt]; rw [hz]; ring)) isClosed_Icc
      have htest : ∀ (c0 : ℂ) (φ : ℝ → ℝ), ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (-4 : ℝ) 4 →
          ∫ s in (-4 : ℝ)..4, (G2 (s, 0) * starRingEnd ℂ c0).re * φ s = 0 := fun c0 φ hφ_cd hφ_cs hφ_sub => by
        let ψ : ℝ × ℝ → ℂ := fun p => ((φ p.1 * bt p.2 : ℝ) : ℂ) * c0
        have hψ_cd : ContDiff ℝ smTop ψ := (Complex.ofRealCLM.contDiff.comp ((hφ_cd.comp contDiff_fst).mul (hbt_cd.comp contDiff_snd))).mul contDiff_const
        have hψ_ts : tsupport ψ ⊆ tsupport φ ×ˢ Set.Icc (-1 / 4 : ℝ) 1 := closure_minimal (fun p hp => by
          by_contra hn; rw [Set.mem_prod, not_and_or] at hn
          rcases hn with h | h
          · exact hp (by simp [ψ, image_eq_zero_of_notMem_tsupport h])
          · exact hp (by simp [ψ, image_eq_zero_of_notMem_tsupport (fun hm => h (hbt_ts hm))])) (isClosed_tsupport φ |>.prod isClosed_Icc)
        have hψ_sub : tsupport ψ ⊆ U₀ := hψ_ts.trans fun p hp => ⟨hφ_sub hp.1, ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
        have hψ_cs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.prod isCompact_Icc) ((subset_tsupport ψ).trans hψ_ts)
        have h1 := h_ibp ψ hψ_cd hψ_cs hψ_sub
        have hbulk : ∫ p in R₀, (E_pde p * starRingEnd ℂ (ψ p)).re = 0 := by
          calc _ = ∫ _p in R₀, (0 : ℝ) := setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => by
                rw [hE_zero p ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩]; simp
            _ = 0 := MeasureTheory.integral_zero _ _
        rw [hbulk] at h1
        simpa only [ψ, hbt_0, mul_one, map_mul, Complex.conj_ofReal, show ∀ z w : ℂ, ∀ r : ℝ, (z * ((r : ℂ) * w)).re = (z * w).re * r by
          intro z w r; rw [show z * ((r : ℂ) * w) = (r : ℂ) * (z * w) by ring, Complex.re_ofReal_mul]; ring] using h1.symm
      have hG2_c : Continuous (fun s => G2 (s, 0)) := hG2_cd.continuous.comp (continuous_id.prodMk continuous_const)
      have hre0 := fund_lemma_1d (by norm_num : (-4 : ℝ) < 4) (Complex.continuous_re.comp hG2_c)
        fun φ h1 h2 h3 => by simpa using htest 1 φ h1 h2 h3
      have him0 := fund_lemma_1d (by norm_num : (-4 : ℝ) < 4) (Complex.continuous_im.comp hG2_c)
        fun φ h1 h2 h3 => by
          simpa only [Function.comp_apply, Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
            mul_zero, zero_mul, sub_zero, zero_sub, neg_zero, mul_neg, mul_one, neg_mul, neg_neg, one_mul] using htest Complex.I φ h1 h2 h3
      intro s hs
      have h0 : G2 (s, 0) = 0 := Complex.ext (hre0 s ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
        (him0 s ⟨by linarith only [hs.1], by linarith only [hs.2]⟩)
      dsimp [G2] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith only [(hα_pos (s, 0)).1]))
  · exact fun p hp => fermi_hpde hu_cd hα_K_cd ha_cd hα_pos (hE_zero p (hQ1_clR0 hp))

lemma fermi_hΨ_ds {Ω : Set ℂ} (c : GoodFermiChart Ω) {K s₀ : ℝ}
    {s_fn t_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {α_K : ℝ × ℝ → ℝ}
    (hs_oo : ∀ σ, s_fn σ ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ))
    (hs_eq : ∀ {σ}, |σ| ≤ 5 → s_fn σ = s₀ + σ / K)
    (ht_eq : ∀ {t}, -1 ≤ t → t ≤ 12 → t_fn t = t / K)
    (hΨ_K_cd : ContDiff ℝ smTop Ψ_K)
    (hα_def : ∀ p, α_K p = c.alpha (s_fn p.1, t_fn p.2))
    (hΨ_eq_loc : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → Ψ_K p = c.Psi (s₀ + p.1 / K, p.2 / K))
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    fderiv ℝ Ψ_K p (1, 0) = ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1) := by
  have hs_eq' : s_fn p.1 = s₀ + p.1 / K := hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)
  have ht_eq' : t_fn p.2 = p.2 / K := ht_eq (by linarith only [hp.2.1]) hp.2.2.le
  have hd := ((hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hcomp : HasDerivAt (fun σ => c.Psi (s₀ + σ / K, p.2 / K))
      (((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1)) p.1 := by
    have hs_d : HasDerivAt (fun σ => s₀ + σ / K) (1 / K) p.1 := ((hasDerivAt_id p.1).div_const K).const_add s₀
    have hfd_c : HasFDerivAt c.Psi (fderiv ℝ c.Psi (s_fn p.1, t_fn p.2)) (s₀ + p.1 / K, p.2 / K) := by
      rw [← hs_eq', ← ht_eq']
      exact ((c.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_oo p.1, Set.mem_univ _⟩)).differentiableAt smTop_ne_zero).hasFDerivAt
    have h1 := hfd_c.comp_hasDerivAt p.1 (hs_d.prodMk (hasDerivAt_const p.1 (p.2 / K)))
    have hps : fderiv ℝ c.Psi (s_fn p.1, t_fn p.2) (1, 0) = (α_K p : ℂ) * c.tauVec (s_fn p.1) := by
      have h := ((c.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_oo p.1, Set.mem_univ _⟩)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt
        (s_fn p.1) ((hasDerivAt_id (s_fn p.1)).prodMk (hasDerivAt_const (s_fn p.1) (t_fn p.2)))
      have hs0 := c.hasDerivAt_psi_s (p := (s_fn p.1, t_fn p.2)) (hs_oo p.1)
      rw [hα_def p]; exact h.unique hs0
    refine h1.congr_deriv ?_
    have hsm : ((1 / K : ℝ), (0 : ℝ)) = (1 / K) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, hps, Complex.real_smul]; push_cast; ring
  have hev : (fun σ => Ψ_K (σ, p.2)) =ᶠ[𝓝 p.1] fun σ => c.Psi (s₀ + σ / K, p.2 / K) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun σ hσ => hΨ_eq_loc ⟨hσ, hp.2⟩
  exact hd.symm.trans (hev.deriv_eq.trans hcomp.deriv)

lemma fermi_hΨ_dt {Ω : Set ℂ} (c : GoodFermiChart Ω) {K s₀ : ℝ}
    {s_fn t_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ}
    (hs_oo : ∀ σ, s_fn σ ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ))
    (hs_eq : ∀ {σ}, |σ| ≤ 5 → s_fn σ = s₀ + σ / K)
    (ht_eq : ∀ {t}, -1 ≤ t → t ≤ 12 → t_fn t = t / K)
    (hΨ_K_cd : ContDiff ℝ smTop Ψ_K)
    (hΨ_eq_loc : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → Ψ_K p = c.Psi (s₀ + p.1 / K, p.2 / K))
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    fderiv ℝ Ψ_K p (0, 1) = ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1) := by
  have hs_eq' : s_fn p.1 = s₀ + p.1 / K := hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)
  have ht_eq' : t_fn p.2 = p.2 / K := ht_eq (by linarith only [hp.2.1]) hp.2.2.le
  have hd := ((hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hcomp : HasDerivAt (fun t => c.Psi (s₀ + p.1 / K, t / K)) (((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1)) p.2 := by
    have ht_d : HasDerivAt (fun t => t / K) (1 / K) p.2 := (hasDerivAt_id p.2).div_const K
    have hfd_c : HasFDerivAt c.Psi (fderiv ℝ c.Psi (s_fn p.1, t_fn p.2)) (s₀ + p.1 / K, p.2 / K) := by
      rw [← hs_eq', ← ht_eq']
      exact ((c.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_oo p.1, Set.mem_univ _⟩)).differentiableAt smTop_ne_zero).hasFDerivAt
    have h1 := hfd_c.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 (s₀ + p.1 / K)).prodMk ht_d)
    have hpt : fderiv ℝ c.Psi (s_fn p.1, t_fn p.2) (0, 1) = c.nu (s_fn p.1) := by
      have h := ((c.psi_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_oo p.1, Set.mem_univ _⟩)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt
        (t_fn p.2) ((hasDerivAt_const (t_fn p.2) (s_fn p.1)).prodMk (hasDerivAt_id (t_fn p.2)))
      have ht0 := c.hasDerivAt_psi_tau (p := (s_fn p.1, t_fn p.2))
      exact h.unique ht0
    refine h1.congr_deriv ?_
    have hsm : ((0 : ℝ), (1 / K : ℝ)) = (1 / K) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, hpt, Complex.real_smul]
  have hev : (fun t => Ψ_K (p.1, t)) =ᶠ[𝓝 p.2] fun t => c.Psi (s₀ + p.1 / K, t / K) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.2) fun t ht => hΨ_eq_loc ⟨hp.1, ht⟩
  exact hd.symm.trans (hev.deriv_eq.trans hcomp.deriv)


end GeoMovingDisc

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
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2FermiPDEAux

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

lemma fermi_hcurl_K {Ω : Set ℂ} (c : GoodFermiChart Ω)
    {K h s₀ : ℝ} {U : Field} (hK_pos : 0 < K) (hm : hMin Ω K h U)
    {s_fn t_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {α_K b At_K An_K : ℝ × ℝ → ℝ}
    (hs_oo : ∀ σ, s_fn σ ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ))
    (hs_eq : ∀ {σ}, |σ| ≤ 5 → s_fn σ = s₀ + σ / K)
    (ht_eq : ∀ {t}, -1 ≤ t → t ≤ 12 → t_fn t = t / K)
    (hAt_def : ∀ p, At_K p = (α_K p / K) * ((c.tauVec (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.tauVec (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hAn_def : ∀ p, An_K p = (1 / K) * ((c.nu (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.nu (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hα_def : ∀ p, α_K p = c.alpha (s_fn p.1, t_fn p.2))
    (hΨ_def : ∀ p, Ψ_K p = c.Psi (s_fn p.1, t_fn p.2))
    (hb_def : ∀ p, b p = B U (Ψ_K p) / K ^ 2)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    pdt At_K p - pds An_K p = α_K p * b p := by
  have h1 := c.pull_curl_eq hm.1 (p := (s₀ + p.1 / K, p.2 / K))
    (by rw [← hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)]; exact hs_oo p.1)
  dsimp only at h1
  have hs_eq' : s_fn p.1 = s₀ + p.1 / K := hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)
  have ht_eq' : t_fn p.2 = p.2 / K := ht_eq (by linarith only [hp.2.1]) hp.2.2.le
  let At0 : ℝ × ℝ → ℝ := fun q => c.alpha q * ((c.tauVec q.1).re * U.2.1 (c.Psi q) + (c.tauVec q.1).im * U.2.2 (c.Psi q))
  let An0 : ℝ × ℝ → ℝ := fun q => (c.nu q.1).re * U.2.1 (c.Psi q) + (c.nu q.1).im * U.2.2 (c.Psi q)
  have hAt_ev : (fun t => At_K (p.1, t)) =ᶠ[𝓝 p.2] fun t => At0 (s₀ + p.1 / K, t / K) / K :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.2) fun t ht => by
      dsimp only; rw [hAt_def (p.1, t), hα_def (p.1, t), hΨ_def (p.1, t), hs_eq', ht_eq (by linarith only [ht.1]) ht.2.le]; dsimp only [At0]; ring
  have hAn_ev : (fun σ => An_K (σ, p.2)) =ᶠ[𝓝 p.1] fun σ => An0 (s₀ + σ / K, p.2 / K) / K :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun σ hσ => by
      dsimp only; rw [hAn_def (σ, p.2), hΨ_def (σ, p.2), hs_eq (abs_le.mpr ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩), ht_eq']; dsimp only [An0]; ring
  let S₀ : Set (ℝ × ℝ) := Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.univ
  have hAt0_cd : ContDiffAt ℝ smTop (fun t => At0 (s₀ + p.1 / K, t)) (p.2 / K) := by
    have htv_on : ContDiffOn ℝ smTop (fun q : ℝ × ℝ => c.tauVec q.1) S₀ :=
      contDiffOn_const.mul (c.nu_cd.comp contDiffOn_fst fun _ h => h.1)
    have hcd : ContDiffOn ℝ smTop At0 S₀ :=
      c.alpha_cd.mul (((Complex.reCLM.contDiff.comp_contDiffOn htv_on).mul
        (hm.1.2.1.comp_contDiffOn c.psi_cd)).add
        ((Complex.imCLM.contDiff.comp_contDiffOn htv_on).mul
        (hm.1.2.2.comp_contDiffOn c.psi_cd)))
    exact (hcd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨by rw [← hs_eq']; exact hs_oo p.1, Set.mem_univ _⟩)).comp (p.2 / K)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hAn0_cd : ContDiffAt ℝ smTop (fun s => An0 (s, p.2 / K)) (s₀ + p.1 / K) := by
    have hnu_on : ContDiffOn ℝ smTop (fun q : ℝ × ℝ => c.nu q.1) S₀ :=
      c.nu_cd.comp contDiffOn_fst fun _ h => h.1
    have hcd : ContDiffOn ℝ smTop An0 S₀ :=
      ((Complex.reCLM.contDiff.comp_contDiffOn hnu_on).mul
        (hm.1.2.1.comp_contDiffOn c.psi_cd)).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hnu_on).mul
        (hm.1.2.2.comp_contDiffOn c.psi_cd))
    exact (hcd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨by rw [← hs_eq']; exact hs_oo p.1, Set.mem_univ _⟩)).comp (s₀ + p.1 / K)
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd1 : pdt At_K p = deriv (fun t => At0 (s₀ + p.1 / K, t)) (p.2 / K) / K ^ 2 := by
    change deriv (fun t => At_K (p.1, t)) p.2 = _; rw [hAt_ev.deriv_eq]
    have h_d := ((hAt0_cd.differentiableAt smTop_ne_zero).hasDerivAt.comp p.2 ((hasDerivAt_id p.2).div_const K)).div_const K
    exact (h_d.congr_deriv (by ring)).deriv
  have hd2 : pds An_K p = deriv (fun s => An0 (s, p.2 / K)) (s₀ + p.1 / K) / K ^ 2 := by
    change deriv (fun σ => An_K (σ, p.2)) p.1 = _; rw [hAn_ev.deriv_eq]
    have h_d := ((hAn0_cd.differentiableAt smTop_ne_zero).hasDerivAt.comp p.1 (((hasDerivAt_id p.1).div_const K).const_add s₀)).div_const K
    exact (h_d.congr_deriv (by ring)).deriv
  rw [hd1, hd2, ← sub_div, h1, hα_def p, hb_def p, hΨ_def p, hs_eq', ht_eq']; field_simp [hK_pos.ne']

private lemma fermi_hαd_Q1 {Ω : Set ℂ} (c : GoodFermiChart Ω) {K s₀ : ℝ}
    {s_fn t_fn : ℝ → ℝ} {α_K : ℝ × ℝ → ℝ}
    (hK1 : 1 ≤ K) (hK_pos : 0 < K) (hK_α : 384 * c.hM_α ≤ K)
    (hs_in_ρ : ∀ σ, s_fn σ ∈ Set.Icc (-c.ρ) c.ρ)
    (ht_in_δ : ∀ t, t_fn t ∈ Set.Icc (-c.δ) c.δ)
    (hs_oo : ∀ σ, s_fn σ ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ))
    (hs_eq : ∀ {σ}, |σ| ≤ 5 → s_fn σ = s₀ + σ / K)
    (ht_eq : ∀ {t}, -1 ≤ t → t ≤ 12 → t_fn t = t / K)
    (hα_def : ∀ p, α_K p = c.alpha (s_fn p.1, t_fn p.2))
    (p : ℝ × ℝ) (hp : p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11) :
    |pds α_K p| ≤ 1 ∧ |pdt α_K p| ≤ 1 ∧ |pds (pds α_K) p| ≤ 1 ∧ |pds (pdt α_K) p| ≤ 1 := by
  let U₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12
  have hpU : p ∈ U₀ := ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
  have hs_eq' : s_fn p.1 = s₀ + p.1 / K := hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)
  have ht_eq' : t_fn p.2 = p.2 / K := ht_eq (by linarith only [hp.2.1]) (by linarith only [hp.2.2])
  have hα_bd := c.hα_d (s_fn p.1, t_fn p.2) ⟨hs_in_ρ p.1, ht_in_δ p.2⟩
  have hK_M : c.hM_α ≤ K := by linarith only [hK_α, c.hhM_α]
  have hα_at : ∀ q ∈ U₀, α_K q = c.alpha (s₀ + q.1 / K, q.2 / K) := fun q hq => by
    rw [hα_def q]; rw [hs_eq (abs_le.mpr ⟨by linarith only [hq.1.1], by linarith only [hq.1.2]⟩),
      ht_eq (by linarith only [hq.2.1]) hq.2.2.le]
  have hpds_eq : ∀ q ∈ U₀, pds α_K q = deriv (fun s => c.alpha (s, t_fn q.2)) (s_fn q.1) / K := fun q hq => by
    have hev : (fun σ => α_K (σ, q.2)) =ᶠ[𝓝 q.1] fun σ => c.alpha (s₀ + σ / K, q.2 / K) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq.1) fun σ hσ => hα_at (σ, q.2) ⟨hσ, hq.2⟩
    have hsq : s_fn q.1 = s₀ + q.1 / K := hs_eq (abs_le.mpr ⟨by linarith only [hq.1.1], by linarith only [hq.1.2]⟩)
    have htq : t_fn q.2 = q.2 / K := ht_eq (by linarith only [hq.2.1]) hq.2.2.le
    have hca : ContDiffAt ℝ smTop (fun s => c.alpha (s, t_fn q.2)) (s₀ + q.1 / K) := by
      rw [← hsq]
      exact (c.alpha_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_oo q.1, Set.mem_univ _⟩)).comp (s_fn q.1) (contDiffAt_id.prodMk contDiffAt_const)
    dsimp [pds]; rw [hev.deriv_eq]
    have h_d := (hca.differentiableAt smTop_ne_zero).hasDerivAt.comp q.1 (((hasDerivAt_id q.1).div_const K).const_add s₀)
    have h_d' : HasDerivAt (fun σ => c.alpha (s₀ + σ / K, q.2 / K)) (deriv (fun s => c.alpha (s, t_fn q.2)) (s_fn q.1) / K) q.1 := by
      simpa only [Function.comp_def, id_eq, ← htq] using h_d.congr_deriv (by rw [← hsq]; ring)
    exact h_d'.deriv
  have hpdt_eq : ∀ q ∈ U₀, pdt α_K q = deriv (fun t => c.alpha (s_fn q.1, t)) (t_fn q.2) / K := fun q hq => by
    have hev : (fun t => α_K (q.1, t)) =ᶠ[𝓝 q.2] fun t => c.alpha (s₀ + q.1 / K, t / K) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq.2) fun t ht => hα_at (q.1, t) ⟨hq.1, ht⟩
    have hsq : s_fn q.1 = s₀ + q.1 / K := hs_eq (abs_le.mpr ⟨by linarith only [hq.1.1], by linarith only [hq.1.2]⟩)
    have htq : t_fn q.2 = q.2 / K := ht_eq (by linarith only [hq.2.1]) hq.2.2.le
    have hca : ContDiffAt ℝ smTop (fun t => c.alpha (s_fn q.1, t)) (q.2 / K) := by
      rw [← htq]
      exact (c.alpha_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs_oo q.1, Set.mem_univ _⟩)).comp (t_fn q.2) (contDiffAt_const.prodMk contDiffAt_id)
    dsimp [pdt]; rw [hev.deriv_eq]
    have h_d := (hca.differentiableAt smTop_ne_zero).hasDerivAt.comp q.2 ((hasDerivAt_id q.2).div_const K)
    have h_d' : HasDerivAt (fun t => c.alpha (s₀ + q.1 / K, t / K)) (deriv (fun t => c.alpha (s_fn q.1, t)) (t_fn q.2) / K) q.2 := by
      simpa only [Function.comp_def, id_eq, ← hsq] using h_d.congr_deriv (by rw [← htq]; ring)
    exact h_d'.deriv
  have hsm : smTop + 1 = smTop := by change WithTop.some (⊤ : WithTop ℕ) + 1 = WithTop.some (⊤ : WithTop ℕ); rfl
  have hss : pds (pds α_K) p = deriv (fun s => deriv (fun r => c.alpha (r, t_fn p.2)) s) (s_fn p.1) / K ^ 2 := by
    have hev : (fun σ => pds α_K (σ, p.2)) =ᶠ[𝓝 p.1] fun σ => deriv (fun r => c.alpha (r, t_fn p.2)) (s₀ + σ / K) / K :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hpU.1) fun σ hσ => by
        dsimp only; rw [hpds_eq (σ, p.2) ⟨hσ, hpU.2⟩, hs_eq (abs_le.mpr ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩)]
    have hcd : ContDiffOn ℝ smTop (fun s => deriv (fun r => c.alpha (r, t_fn p.2)) s) (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
        (c.alpha_cd.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by rw [hsm]) |>.comp
          (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => ⟨hs, Set.mem_univ _⟩)).congr fun s hs => by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply] using
          (((c.alpha_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ _⟩)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s (t_fn p.2)))).deriv
    change deriv (fun σ => pds α_K (σ, p.2)) p.1 = _; rw [hev.deriv_eq]
    have hca : ContDiffAt ℝ smTop (fun s => deriv (fun r => c.alpha (r, t_fn p.2)) s) (s₀ + p.1 / K) := by
      rw [← hs_eq']; exact hcd.contDiffAt (isOpen_Ioo.mem_nhds (hs_oo p.1))
    have h_d := ((hca.differentiableAt smTop_ne_zero).hasDerivAt.comp p.1 (((hasDerivAt_id p.1).div_const K).const_add s₀)).div_const K
    exact (h_d.congr_deriv (by rw [← hs_eq']; ring)).deriv
  have hst : pds (pdt α_K) p = deriv (fun s => deriv (fun t => c.alpha (s, t)) (t_fn p.2)) (s_fn p.1) / K ^ 2 := by
    have hev : (fun σ => pdt α_K (σ, p.2)) =ᶠ[𝓝 p.1] fun σ => deriv (fun t => c.alpha (s₀ + σ / K, t)) (t_fn p.2) / K :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hpU.1) fun σ hσ => by
        dsimp only; rw [hpdt_eq (σ, p.2) ⟨hσ, hpU.2⟩, hs_eq (abs_le.mpr ⟨by linarith only [hσ.1], by linarith only [hσ.2]⟩)]
    have hcd : ContDiffOn ℝ smTop (fun s => deriv (fun t => c.alpha (s, t)) (t_fn p.2)) (Set.Ioo (-2 * c.ρ) (2 * c.ρ)) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
        (c.alpha_cd.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by rw [hsm]) |>.comp
          (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => ⟨hs, Set.mem_univ _⟩)).congr fun s hs => by
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.apply_apply] using
          (((c.alpha_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, Set.mem_univ _⟩)).differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt (t_fn p.2)
            ((hasDerivAt_const (t_fn p.2) s).prodMk (hasDerivAt_id (t_fn p.2)))).deriv
    change deriv (fun σ => pdt α_K (σ, p.2)) p.1 = _; rw [hev.deriv_eq]
    have hca : ContDiffAt ℝ smTop (fun s => deriv (fun t => c.alpha (s, t)) (t_fn p.2)) (s₀ + p.1 / K) := by
      rw [← hs_eq']; exact hcd.contDiffAt (isOpen_Ioo.mem_nhds (hs_oo p.1))
    have h_d := ((hca.differentiableAt smTop_ne_zero).hasDerivAt.comp p.1 (((hasDerivAt_id p.1).div_const K).const_add s₀)).div_const K
    exact (h_d.congr_deriv (by rw [← hs_eq']; ring)).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpds_eq p hpU, abs_div, abs_of_pos hK_pos]; exact (div_le_one hK_pos).mpr (hα_bd.1.trans hK_M)
  · rw [hpdt_eq p hpU, abs_div, abs_of_pos hK_pos]; exact (div_le_one hK_pos).mpr (hα_bd.2.1.trans hK_M)
  · rw [hss, abs_div, abs_of_pos (sq_pos_of_pos hK_pos)]
    exact (div_le_one (sq_pos_of_pos hK_pos)).mpr (hα_bd.2.2.1.trans (by nlinarith only [hK_M, hK1]))
  · rw [hst, abs_div, abs_of_pos (sq_pos_of_pos hK_pos)]
    exact (div_le_one (sq_pos_of_pos hK_pos)).mpr (hα_bd.2.2.2.trans (by nlinarith only [hK_M, hK1]))

private lemma fermi_hb_s_Q1 {Ω : Set ℂ} (hΩ : SmoothDom Ω) (c : GoodFermiChart Ω)
    {K h : ℝ} {U : Field} (hK_pos : 0 < K) (hm : hMin Ω K h U)
    {s_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {α_K φ b : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hΨ_K_cd : ContDiff ℝ smTop Ψ_K)
    (hb_def : ∀ p, b p = B U (Ψ_K p) / K ^ 2)
    (hu_def : ∀ p, u p = Complex.exp (-Complex.I * (φ p : ℂ)) * U.1 (Ψ_K p))
    (hΨ_mem_cl : ∀ {p : ℝ × ℝ}, p ∈ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12 → Ψ_K p ∈ closure Ω)
    (hΨ_ds : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (1, 0) = ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1))
    (hcov_u_t : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 →
      cpdt u p = ((1 / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
        (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)))
    (p : ℝ × ℝ) (hp : p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11) :
    pds b p = (1 / K ^ 2) * (α_K p * (starRingEnd ℂ (u p) * cpdt u p).im) := by
  let U₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12
  have hpU : p ∈ U₀ := ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
  have hcl : Ψ_K p ∈ closure Ω := hΨ_mem_cl ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
  have hB_cd : ContDiff ℝ smTop (B U) := by
    have h1 : ContDiff ℝ smTop (dx U.2.2) := by
      rw [show dx U.2.2 = fun z => fderiv ℝ U.2.2 z 1 from funext fun z => dx_eq_fderiv (hm.1.2.2.differentiable smTop_ne_zero z)]
      exact (hm.1.2.2.fderiv_right (by rfl)).clm_apply contDiff_const
    have h2 : ContDiff ℝ smTop (dy U.2.1) := by
      rw [show dy U.2.1 = fun z => fderiv ℝ U.2.1 z Complex.I from funext fun z => dy_eq_fderiv (hm.1.2.1.differentiable smTop_ne_zero z)]
      exact (hm.1.2.1.fderiv_right (by rfl)).clm_apply contDiff_const
    exact h1.sub h2
  have hfd_b := (((hB_cd.differentiable smTop_ne_zero (Ψ_K p)).hasFDerivAt.comp_hasDerivAt p.1
    ((hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))).div_const (K ^ 2)).deriv
  have hds_eq : pds b p = fderiv ℝ (B U) (Ψ_K p) (fderiv ℝ Ψ_K p (1, 0)) / K ^ 2 := by
      change deriv (fun σ => b (σ, p.2)) p.1 = _; simp_rw [hb_def]; exact hfd_b
  rw [hds_eq, hΨ_ds hpU, show ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1) = (α_K p / K) • c.tauVec (s_fn p.1) from (Complex.real_smul ..).symm,
      map_smul, smul_eq_mul]
  have hdir : fderiv ℝ (B U) (Ψ_K p) (c.tauVec (s_fn p.1)) =
      (c.tauVec (s_fn p.1)).re * dx (B U) (Ψ_K p) + (c.tauVec (s_fn p.1)).im * dy (B U) (Ψ_K p) := by
    have h1 : c.tauVec (s_fn p.1) = (c.tauVec (s_fn p.1)).re • (1 : ℂ) + (c.tauVec (s_fn p.1)).im • Complex.I := by simp [Complex.real_smul]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← dx_eq_fderiv (hB_cd.differentiable smTop_ne_zero _), ← dy_eq_fderiv (hB_cd.differentiable smTop_ne_zero _)]
  rw [hdir, hdx_B hΩ hK_pos hm _ hcl, hdy_B hΩ hK_pos hm _ hcl]
  have htr : (c.tauVec (s_fn p.1)).re = -(c.nu (s_fn p.1)).im := by change (Complex.I * c.nu (s_fn p.1)).re = _; simp
  have hti : (c.tauVec (s_fn p.1)).im = (c.nu (s_fn p.1)).re := by change (Complex.I * c.nu (s_fn p.1)).im = _; simp
  have hcu : (starRingEnd ℂ (u p) * cpdt u p).im =
      (1 / K) * ((starRingEnd ℂ (U.1 (Ψ_K p)) *
        (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p))).im) := by
    rw [hcov_u_t hpU]; rw [hu_def p]
    have h1 : starRingEnd ℂ (Complex.exp (-Complex.I * (φ p : ℂ))) * Complex.exp (-Complex.I * (φ p : ℂ)) = 1 := by
      rw [← Complex.exp_conj]; simp [← Complex.exp_add]
    rw [map_mul, show starRingEnd ℂ (Complex.exp (-Complex.I * (φ p : ℂ))) * starRingEnd ℂ (U.1 (Ψ_K p)) *
      (((1 / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
        (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p))) =
      ((1 / K : ℝ) : ℂ) * (starRingEnd ℂ (Complex.exp (-Complex.I * (φ p : ℂ))) * Complex.exp (-Complex.I * (φ p : ℂ))) *
      (starRingEnd ℂ (U.1 (Ψ_K p)) *
        (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p))) by ring,
      h1, mul_one, Complex.im_ofReal_mul]
  rw [hcu, htr, hti]; simp only [mul_add, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]; field_simp [hK_pos.ne']; ring

private lemma fermi_hdet_K {Ω : Set ℂ} (c : GoodFermiChart Ω) {K : ℝ} (hK_pos : 0 < K)
    {s_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {α_K : ℝ × ℝ → ℝ}
    (hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16)
    (hΨ_ds : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (1, 0) = ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1))
    (hΨ_dt : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (0, 1) = ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1))
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    |((Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ Ψ_K p)).toLinearMap).det| = α_K p / K ^ 2 := by
  have hαp : 0 < α_K p := by linarith only [(hα_pos p).1]
  have hν := c.nu_norm (s_fn p.1)
  let ν := c.nu (s_fn p.1); let tv := c.tauVec (s_fn p.1)
  have htr : tv.re = -ν.im := by change (Complex.I * ν).re = -ν.im; simp
  have hti : tv.im = ν.re := by change (Complex.I * ν).im = ν.re; simp
  have hns : ν.re ^ 2 + ν.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hν]; norm_num
  let L := (Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ Ψ_K p)).toLinearMap
  let bm := Module.Basis.finTwoProd ℝ
  have hdet : L.det = -(α_K p / K ^ 2) := by
    rw [← LinearMap.det_toMatrix bm L, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix bm bm L 0 0 = -(α_K p / K) * ν.im := by
      change (L (1, 0)).1 = _; dsimp [L]; rw [hΨ_ds hp]; simp [Complex.equivRealProdCLM_apply, tv, htr]
    have h10 : LinearMap.toMatrix bm bm L 1 0 = (α_K p / K) * ν.re := by
      change (L (1, 0)).2 = _; dsimp [L]; rw [hΨ_ds hp]; simp [Complex.equivRealProdCLM_apply, tv, hti]
    have h01 : LinearMap.toMatrix bm bm L 0 1 = (1 / K) * ν.re := by
      change (L (0, 1)).1 = _; dsimp [L]; rw [hΨ_dt hp]; simp [Complex.equivRealProdCLM_apply, ν]
    have h11 : LinearMap.toMatrix bm bm L 1 1 = (1 / K) * ν.im := by
      change (L (0, 1)).2 = _; dsimp [L]; rw [hΨ_dt hp]; simp [Complex.equivRealProdCLM_apply, ν]
    rw [h00, h01, h10, h11]; linear_combination -(α_K p / K ^ 2) * hns
  rw [hdet, abs_neg, abs_of_pos (div_pos hαp (sq_pos_of_pos hK_pos))]

private lemma fermi_hΨ_equiv {Ω : Set ℂ} (c : GoodFermiChart Ω) {K : ℝ} (hK_pos : 0 < K)
    {s_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {α_K : ℝ × ℝ → ℝ}
    (hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16)
    (hΨ_ds : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (1, 0) = ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1))
    (hΨ_dt : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (0, 1) = ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1))
    (p : ℝ × ℝ) (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
      ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ, (L : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ Ψ_K p := by
  let ν := c.nu (s_fn p.1); let tv := c.tauVec (s_fn p.1)
  have hαp : 0 < α_K p := by linarith only [(hα_pos p).1]
  have htr : tv.re = -ν.im := by change (Complex.I * ν).re = -ν.im; simp
  have hti : tv.im = ν.re := by change (Complex.I * ν).im = ν.re; simp
  have hns : ν.re ^ 2 + ν.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, c.nu_norm (s_fn p.1)]; norm_num
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => ((q.1 * (α_K p / K) : ℝ) : ℂ) * tv + ((q.2 / K : ℝ) : ℂ) * ν
      invFun := fun z => (K / α_K p * (z * starRingEnd ℂ tv).re, K * (z * starRingEnd ℂ ν).re)
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
      map_smul' := fun r a => by simp [Complex.real_smul]; ring
      left_inv := fun q => by
        ext
        · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
            zero_mul, sub_zero, add_zero]
          calc K / α_K p * ((q.1 * (α_K p / K) * tv.re + q.2 / K * ν.re) * tv.re -
                  (q.1 * (α_K p / K) * tv.im + q.2 / K * ν.im) * -tv.im)
              = q.1 * (ν.re ^ 2 + ν.im ^ 2) := by rw [htr, hti]; field_simp [hαp.ne', hK_pos.ne']; ring
            _ = q.1 := by rw [hns, mul_one]
        · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
            zero_mul, sub_zero, add_zero]
          calc K * ((q.1 * (α_K p / K) * tv.re + q.2 / K * ν.re) * ν.re -
                  (q.1 * (α_K p / K) * tv.im + q.2 / K * ν.im) * -ν.im)
              = q.2 * (ν.re ^ 2 + ν.im ^ 2) := by rw [htr, hti]; field_simp [hK_pos.ne']; ring
            _ = q.2 := by rw [hns, mul_one]
      right_inv := fun z => by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
            zero_mul, sub_zero]
          calc K / α_K p * (z.re * tv.re - z.im * -tv.im) * (α_K p / K) * tv.re +
                  K * (z.re * ν.re - z.im * -ν.im) / K * ν.re
              = z.re * (ν.re ^ 2 + ν.im ^ 2) := by rw [htr, hti]; field_simp [hαp.ne', hK_pos.ne']; ring
            _ = z.re := by rw [hns, mul_one]
        · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
            zero_mul, add_zero]
          calc K / α_K p * (z.re * tv.re - z.im * -tv.im) * (α_K p / K) * tv.im +
                  K * (z.re * ν.re - z.im * -ν.im) / K * ν.im
              = z.im * (ν.re ^ 2 + ν.im ^ 2) := by rw [htr, hti]; field_simp [hαp.ne', hK_pos.ne']; ring
            _ = z.im := by rw [hns, mul_one] }
  refine ⟨L, ContinuousLinearMap.ext fun q => ?_⟩
  have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hq, map_add, map_smul, map_smul, hΨ_ds hp, hΨ_dt hp]
  simp only [L, Complex.real_smul]; change ((q.1 * (α_K p / K) : ℝ) : ℂ) * tv + ((q.2 / K : ℝ) : ℂ) * ν = _
  push_cast; ring


private lemma fermi_hAt_sub_φ {α_K At_K An_K φ b a : ℝ × ℝ → ℝ}
    (hAt_cd : ContDiff ℝ smTop At_K) (hAn_cd : ContDiff ℝ smTop An_K)
    (hφ_def : ∀ p, φ p = (∫ r in (0 : ℝ)..p.1, At_K (r, 0)) + ∫ v in (0 : ℝ)..p.2, An_K (p.1, v))
    (ha_def : ∀ p, a p = ∫ v in (0 : ℝ)..p.2, α_K (p.1, v) * b (p.1, v))
    (hcurl_K : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → pdt At_K p - pds An_K p = α_K p * b p)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    At_K p - pds φ p = a p := by
  have hpds_φ : pds φ p = At_K (p.1, 0) + ∫ v in (0 : ℝ)..p.2, pds An_K (p.1, v) := by
    have hd1 : HasDerivAt (fun σ => ∫ r in (0 : ℝ)..σ, At_K (r, 0)) (At_K (p.1, 0)) p.1 :=
      intervalIntegral.integral_hasDerivAt_right ((hAt_cd.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 p.1)
        ((hAt_cd.continuous.comp (continuous_id.prodMk continuous_const)).stronglyMeasurableAtFilter volume (𝓝 p.1))
        (hAt_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    change deriv (fun σ => φ (σ, p.2)) p.1 = _; simp_rw [hφ_def]
    exact (hd1.add (hasDerivAt_int0_s hAn_cd p.1 p.2)).deriv
  have hftc : At_K p - At_K (p.1, 0) = ∫ v in (0 : ℝ)..p.2, pdt At_K (p.1, v) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v _ => ((hAt_cd.differentiable smTop_ne_zero (p.1, v)).hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v p.1).prodMk (hasDerivAt_id v))).congr_deriv
        (((hAt_cd.differentiable smTop_ne_zero (p.1, v)).hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v p.1).prodMk (hasDerivAt_id v))).deriv.symm))
      (((pdt_cd hAt_cd).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.2)).symm
  rw [hpds_φ, show At_K p - (At_K (p.1, 0) + ∫ v in (0 : ℝ)..p.2, pds An_K (p.1, v)) =
      (At_K p - At_K (p.1, 0)) - ∫ v in (0 : ℝ)..p.2, pds An_K (p.1, v) by ring, hftc,
      ← intervalIntegral.integral_sub (μ := volume) (f := fun v => pdt At_K (p.1, v)) (g := fun v => pds An_K (p.1, v))
        (((pdt_cd hAt_cd).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.2)
        (((pds_cd hAn_cd).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 p.2)]
  rw [ha_def p]; refine intervalIntegral.integral_congr fun v hv => hcurl_K ⟨hp.1, ?_⟩
  rcases le_or_gt 0 p.2 with h0 | h0
  · rw [Set.uIcc_of_le h0] at hv; exact ⟨by linarith only [hv.1], lt_of_le_of_lt hv.2 hp.2.2⟩
  · rw [Set.uIcc_of_ge h0.le] at hv; exact ⟨lt_of_lt_of_le hp.2.1 hv.1, by linarith only [hv.2]⟩

private lemma fermi_hcov_u_s {Ω : Set ℂ} (c : GoodFermiChart Ω) {K h : ℝ} {U : Field}
    (hm : hMin Ω K h U) {s_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {α_K At_K φ a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hΨ_K_cd : ContDiff ℝ smTop Ψ_K) (hφ_cd : ContDiff ℝ smTop φ)
    (hAt_def : ∀ p, At_K p = (α_K p / K) * ((c.tauVec (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.tauVec (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hu_def : ∀ p, u p = Complex.exp (-Complex.I * (φ p : ℂ)) * U.1 (Ψ_K p))
    (hΨ_ds : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (1, 0) = ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1))
    (hAt_sub_φ : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → At_K p - pds φ p = a p)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    cpds u p - Complex.I * (a p : ℂ) * u p =
      ((α_K p / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
        (((c.tauVec (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.tauVec (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) := by
  have hd_φ : HasDerivAt (fun σ => φ (σ, p.2)) (pds φ p) p.1 := by
    have h0 := (hφ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h0.congr_deriv h0.deriv.symm
  have hd_e := (((hd_φ.ofReal_comp).const_mul (-Complex.I)).cexp)
  have hd_P := (hm.1.1.differentiable smTop_ne_zero (Ψ_K p)).hasFDerivAt.comp_hasDerivAt p.1
    ((hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))
  have hdu : cpds u p = (-Complex.I * (pds φ p : ℂ)) * u p + Complex.exp (-Complex.I * (φ p : ℂ)) * fderiv ℝ U.1 (Ψ_K p) (fderiv ℝ Ψ_K p (1, 0)) := by
    have h0 := (hd_e.mul hd_P).deriv
    change deriv (fun σ => Complex.exp (-Complex.I * (φ (σ, p.2) : ℂ)) * U.1 (Ψ_K (σ, p.2))) p.1 = _ at h0
    change deriv (fun σ => u (σ, p.2)) p.1 = _; simp_rw [hu_def]; rw [h0]; dsimp only [Function.comp_apply, id_eq]; ring
  rw [hdu, hΨ_ds hp, FermiChart.cov_dir_eq hm.1 (Ψ_K p) (c.tauVec (s_fn p.1))]
  rw [show ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1) = (α_K p / K) • c.tauVec (s_fn p.1) from (Complex.real_smul ..).symm,
      map_smul, Complex.real_smul]
  have ha_eq' : (a p : ℂ) = (At_K p : ℂ) - (pds φ p : ℂ) := by exact_mod_cast (hAt_sub_φ hp).symm
  rw [ha_eq', hu_def p, hAt_def p]; push_cast; ring

private lemma fermi_hcov_u_t {Ω : Set ℂ} (c : GoodFermiChart Ω) {K h : ℝ} {U : Field}
    (hm : hMin Ω K h U) {s_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ} {An_K φ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hΨ_K_cd : ContDiff ℝ smTop Ψ_K) (hφ_cd : ContDiff ℝ smTop φ)
    (hAn_def : ∀ p, An_K p = (1 / K) * ((c.nu (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.nu (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hpdt_φ : ∀ p : ℝ × ℝ, pdt φ p = An_K p)
    (hu_def : ∀ p, u p = Complex.exp (-Complex.I * (φ p : ℂ)) * U.1 (Ψ_K p))
    (hΨ_dt : ∀ {p : ℝ × ℝ}, p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12 → fderiv ℝ Ψ_K p (0, 1) = ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1))
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12) :
    cpdt u p = ((1 / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
      (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) := by
  have hd_φ : HasDerivAt (fun t => φ (p.1, t)) (An_K p) p.2 := by
    have h0 := (hφ_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact h0.congr_deriv (h0.deriv.symm.trans (hpdt_φ p))
  have hd_e := (((hd_φ.ofReal_comp).const_mul (-Complex.I)).cexp)
  have hd_P := (hm.1.1.differentiable smTop_ne_zero (Ψ_K p)).hasFDerivAt.comp_hasDerivAt p.2
    ((hΨ_K_cd.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))
  have hdu : cpdt u p = (-Complex.I * (An_K p : ℂ)) * u p + Complex.exp (-Complex.I * (φ p : ℂ)) * fderiv ℝ U.1 (Ψ_K p) (fderiv ℝ Ψ_K p (0, 1)) := by
    have h0 := (hd_e.mul hd_P).deriv
    change deriv (fun t => Complex.exp (-Complex.I * (φ (p.1, t) : ℂ)) * U.1 (Ψ_K (p.1, t))) p.2 = _ at h0
    change deriv (fun t => u (p.1, t)) p.2 = _; simp_rw [hu_def]; rw [h0]; dsimp only [Function.comp_apply, id_eq]; ring
  rw [hdu, hΨ_dt hp, FermiChart.cov_dir_eq hm.1 (Ψ_K p) (c.nu (s_fn p.1))]
  rw [show ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1) = (1 / K) • c.nu (s_fn p.1) from (Complex.real_smul ..).symm,
      map_smul, Complex.real_smul]
  rw [hu_def p, hAn_def p]; push_cast; ring

private lemma fermi_finish_bdy {a b c d d' K C_boot A_max C_bdy : ℝ}
    (hC_boot_pos : 0 < C_boot) (hC_bdy : C_bdy = Real.sqrt (4 * C_boot + 4 * A_max ^ 2) + 1)
    (hp : a = b + c) (hb : b ≤ 4 * K ^ 2 * (d + A_max ^ 2)) (hc : c = K ^ 2 * (d' ^ 2))
    (hl : d + d' ^ 2 ≤ C_boot) : a ≤ (C_bdy * K) ^ 2 := by
  have htot : a ≤ (4 * C_boot + 4 * A_max ^ 2) * K ^ 2 := by
    nlinarith only [hp, hb, hc, hl, sq_nonneg K, sq_nonneg d']
  have hsq : 4 * C_boot + 4 * A_max ^ 2 ≤ C_bdy ^ 2 := by
    rw [hC_bdy]
    have h := Real.sq_sqrt (by nlinarith only [hC_boot_pos, sq_nonneg A_max] : 0 ≤ 4 * C_boot + 4 * A_max ^ 2)
    nlinarith only [h, Real.sqrt_nonneg (4 * C_boot + 4 * A_max ^ 2)]
  nlinarith only [htot, hsq, sq_nonneg K]

private lemma mp2_fermi_chart_bound_step {Ω : Set ℂ} (hΩ : SmoothDom Ω) (c : GoodFermiChart Ω)
    {C₀ C_r A_max C₁ C_boot C_bdy K h s₀ τ : ℝ}
    {U : Field} {s_fn t_fn : ℝ → ℝ} {Ψ_K : ℝ × ℝ → ℂ}
    {α_K At_K An_K φ b a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hC₀ : 0 < C₀) (hC_boot_pos : 0 < C_boot) (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hA_max : A_max = 44 * C₀)
    (hC₁ : C₁ = 2 * (4 * (5 / 2) * (2 * (3 * C_r) ^ 2 * 96) + 4 * (17 / 32) * 96) + 2 * 66 * A_max ^ 2)
    (hC_bdy : C_bdy = Real.sqrt (4 * C_boot + 4 * A_max ^ 2) + 1)
    (hK1 : 1 ≤ K) (hK_pos : 0 < K) (hK_α : 384 * c.hM_α ≤ K)
    (hh : 0 < h) (hh_le : h ≤ C₀ * K ^ 2) (hm : hMin Ω K h U)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 9)
    (hs_in_ρ : ∀ σ, s_fn σ ∈ Set.Icc (-c.ρ) c.ρ)
    (ht_in_δ : ∀ t, t_fn t ∈ Set.Icc (-c.δ) c.δ)
    (hs_oo : ∀ σ, s_fn σ ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ))
    (ht_oo : ∀ t, t_fn t ∈ Set.Ioo (-2 * c.δ) (2 * c.δ))
    (hs_eq : ∀ {σ}, |σ| ≤ 5 → s_fn σ = s₀ + σ / K)
    (ht_eq : ∀ {t}, -1 ≤ t → t ≤ 12 → t_fn t = t / K)
    (hΨ_def : ∀ p, Ψ_K p = c.Psi (s_fn p.1, t_fn p.2))
    (hα_def : ∀ p, α_K p = c.alpha (s_fn p.1, t_fn p.2))
    (hAt_def : ∀ p, At_K p = (α_K p / K) * ((c.tauVec (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.tauVec (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hAn_def : ∀ p, An_K p = (1 / K) * ((c.nu (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.nu (s_fn p.1)).im * U.2.2 (Ψ_K p)))
    (hφ_def : ∀ p, φ p = (∫ r in (0 : ℝ)..p.1, At_K (r, 0)) + ∫ v in (0 : ℝ)..p.2, An_K (p.1, v))
    (hu_def : ∀ p, u p = Complex.exp (-Complex.I * (φ p : ℂ)) * U.1 (Ψ_K p))
    (hb_def : ∀ p, b p = B U (Ψ_K p) / K ^ 2)
    (ha_def : ∀ p, a p = ∫ v in (0 : ℝ)..p.2, α_K (p.1, v) * b (p.1, v))
    (hΨ_K_cd : ContDiff ℝ smTop Ψ_K) (hα_K_cd : ContDiff ℝ smTop α_K)
    (hAt_cd : ContDiff ℝ smTop At_K) (hAn_cd : ContDiff ℝ smTop An_K)
    (hφ_cd : ContDiff ℝ smTop φ) (hu_cd : ContDiff ℝ smTop u)
    (hb_cd : ContDiff ℝ smTop b) (ha_cd : ContDiff ℝ smTop a)
    (hα_16 : ∀ p, |α_K p - 1| ≤ 1 / 16)
    (hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16)
    (hboot : ∀ {u : ℝ × ℝ → ℂ} {α a b : ℝ × ℝ → ℝ} {μ : ℝ},
        ContDiff ℝ smTop u → ContDiff ℝ smTop α → ContDiff ℝ smTop a → ContDiff ℝ smTop b →
        0 ≤ μ → μ ≤ 1 →
        (∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, ‖u p‖ ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 2 * C₀) →
        (∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, |α p - 1| ≤ 1 / 16) →
        (∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
          |pds α p| ≤ 1 ∧ |pdt α p| ≤ 1 ∧ |pds (pds α) p| ≤ 1 ∧ |pds (pdt α) p| ≤ 1) →
        (∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
          a p = ∫ v in (0 : ℝ)..p.2, α (p.1, v) * b (p.1, v)) →
        (∀ s ∈ Set.Icc (-3 : ℝ) 3, cpdt u (s, 0) = 0) →
        (∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
          pds b p = β * (α p * (starRingEnd ℂ (u p) * cpdt u p).im)) →
        (∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
          let γ := (α p)⁻¹; let γ_s := -γ ^ 2 * pds α p
          (γ ^ 2 : ℂ) * cpds (cpds u) p + cpdt (cpdt u) p =
            -((γ * γ_s : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
            2 * Complex.I * ((γ ^ 2 * a p : ℝ) : ℂ) * cpds u p +
            (Complex.I * ((γ ^ 2 * pds a p : ℝ) : ℂ) + ((γ ^ 2 * a p ^ 2 : ℝ) : ℂ)) * u p -
            ((γ * pdt α p : ℝ) : ℂ) * cpdt u p -
            ((μ / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p) →
        (∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, (‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2)) ≤ C₁ →
        ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 9,
          ‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2 ≤ C_boot) :
    ‖covX U (c.Psi (s₀, τ / K))‖ ^ 2 + ‖covY U (c.Psi (s₀, τ / K))‖ ^ 2 ≤ (C_bdy * K) ^ 2 := by
  let U₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (-1 / 2 : ℝ) 12
  let R₀ : Set (ℝ × ℝ) := Set.Ioo (-4 : ℝ) 4 ×ˢ Set.Ioo (0 : ℝ) 12
  let Q₁ : Set (ℝ × ℝ) := Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11
  have hQ1_U0 : Q₁ ⊆ U₀ := fun p hp =>
    ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨by linarith only [hp.2.1], by linarith only [hp.2.2]⟩⟩
  have hR0_U0 : R₀ ⊆ U₀ := fun p hp => ⟨hp.1, ⟨by linarith only [hp.2.1], hp.2.2⟩⟩
  have hQ1_clR0 : Q₁ ⊆ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12 := fun p hp =>
    ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
  have hΨ_eq_loc : ∀ {p : ℝ × ℝ}, p ∈ U₀ → Ψ_K p = c.Psi (s₀ + p.1 / K, p.2 / K) := fun {p} hp => by
    rw [hΨ_def p, hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩),
      ht_eq (by linarith only [hp.2.1]) hp.2.2.le]
  have hΨ_mem_cl : ∀ {p : ℝ × ℝ}, p ∈ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12 → Ψ_K p ∈ closure Ω := fun {p} hp => by
    have hpe : Ψ_K p = c.Psi (s₀ + p.1 / K, p.2 / K) := by
      rw [hΨ_def p, hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩),
        ht_eq (by linarith only [hp.2.1]) hp.2.2]
    rw [hpe]
    have hs' : s₀ + p.1 / K ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) := by
      rw [← hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)]; exact hs_oo p.1
    have ht' : p.2 / K ∈ Set.Ioo (-2 * c.δ) (2 * c.δ) := by
      rw [← ht_eq (by linarith only [hp.2.1]) hp.2.2]; exact ht_oo p.2
    rcases hp.2.1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_div]
      have hs_c : s₀ + p.1 / K ∈ Set.Icc (-c.ρ) c.ρ := by
        rw [← hs_eq (abs_le.mpr ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩)]; exact hs_in_ρ p.1
      exact (c.hmem_fr _ hs_c).1
    · exact subset_closure ((c.hmem_Ω _ ⟨hs', ht'⟩).mpr (div_pos hpos hK_pos))
  have hΨ_ds : ∀ {p : ℝ × ℝ}, p ∈ U₀ → fderiv ℝ Ψ_K p (1, 0) = ((α_K p / K : ℝ) : ℂ) * c.tauVec (s_fn p.1) := fun hp =>
    fermi_hΨ_ds c hs_oo hs_eq ht_eq hΨ_K_cd hα_def hΨ_eq_loc hp
  have hΨ_dt : ∀ {p : ℝ × ℝ}, p ∈ U₀ → fderiv ℝ Ψ_K p (0, 1) = ((1 / K : ℝ) : ℂ) * c.nu (s_fn p.1) := fun hp =>
    fermi_hΨ_dt c hs_oo hs_eq ht_eq hΨ_K_cd hΨ_eq_loc hp
  have hdet_K : ∀ {p : ℝ × ℝ}, p ∈ U₀ →
      |((Complex.equivRealProdCLM.toContinuousLinearMap.comp (fderiv ℝ Ψ_K p)).toLinearMap).det| = α_K p / K ^ 2 :=
    fun hp => fermi_hdet_K c hK_pos hα_pos hΨ_ds hΨ_dt hp
  have hΨ_inj : Set.InjOn Ψ_K U₀ := fun p₁ hp₁ p₂ hp₂ heq => by
    rw [hΨ_eq_loc hp₁, hΨ_eq_loc hp₂] at heq
    have h1 : (s₀ + p₁.1 / K, p₁.2 / K) ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.Ioo (-2 * c.δ) (2 * c.δ) :=
      ⟨by rw [← hs_eq (abs_le.mpr ⟨by linarith only [hp₁.1.1], by linarith only [hp₁.1.2]⟩)]; exact hs_oo p₁.1,
       by rw [← ht_eq (by linarith only [hp₁.2.1]) hp₁.2.2.le]; exact ht_oo p₁.2⟩
    have h2 : (s₀ + p₂.1 / K, p₂.2 / K) ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) ×ˢ Set.Ioo (-2 * c.δ) (2 * c.δ) :=
      ⟨by rw [← hs_eq (abs_le.mpr ⟨by linarith only [hp₂.1.1], by linarith only [hp₂.1.2]⟩)]; exact hs_oo p₂.1,
       by rw [← ht_eq (by linarith only [hp₂.2.1]) hp₂.2.2.le]; exact ht_oo p₂.2⟩
    have hpe := c.hinj h1 h2 heq
    have hs1 : p₁.1 / K = p₂.1 / K := by linarith only [congrArg Prod.fst hpe]
    have ht1 : p₁.2 / K = p₂.2 / K := congrArg Prod.snd hpe
    exact Prod.ext ((div_left_inj₀ hK_pos.ne').mp hs1) ((div_left_inj₀ hK_pos.ne').mp ht1)
  have hΨ_equiv : ∀ p ∈ U₀, ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ, (L : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ Ψ_K p :=
    fun p hp => fermi_hΨ_equiv c hK_pos hα_pos hΨ_ds hΨ_dt p hp
  have hcurl_K : ∀ {p : ℝ × ℝ}, p ∈ U₀ → pdt At_K p - pds An_K p = α_K p * b p := fun hp =>
    fermi_hcurl_K c hK_pos hm hs_oo hs_eq ht_eq hAt_def hAn_def hα_def hΨ_def hb_def hp
  have hAt_sub_φ : ∀ {p : ℝ × ℝ}, p ∈ U₀ → At_K p - pds φ p = a p :=
    fun hp => fermi_hAt_sub_φ hAt_cd hAn_cd hφ_def ha_def hcurl_K hp
  have hpdt_φ : ∀ p : ℝ × ℝ, pdt φ p = An_K p := fun p => by
    change deriv (fun t => φ (p.1, t)) p.2 = _; simp_rw [hφ_def]
    exact ((hasDerivAt_const p.2 (∫ r in (0 : ℝ)..p.1, At_K (r, 0))).add (hasDerivAt_int0_t hAn_cd.continuous p.1 p.2)).deriv.trans (zero_add _)
  have hcov_u_s : ∀ {p : ℝ × ℝ}, p ∈ U₀ →
      cpds u p - Complex.I * (a p : ℂ) * u p =
        ((α_K p / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
          (((c.tauVec (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.tauVec (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) :=
    fun hp => fermi_hcov_u_s c hm hΨ_K_cd hφ_cd hAt_def hu_def hΨ_ds hAt_sub_φ hp
  have hcov_u_t : ∀ {p : ℝ × ℝ}, p ∈ U₀ →
      cpdt u p = ((1 / K : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ p : ℂ)) *
        (((c.nu (s_fn p.1)).re : ℂ) * covX U (Ψ_K p) + ((c.nu (s_fn p.1)).im : ℂ) * covY U (Ψ_K p)) :=
    fun hp => fermi_hcov_u_t c hm hΨ_K_cd hφ_cd hAn_def hpdt_φ hu_def hΨ_dt hp
  have hnorm_e : ∀ r : ℝ, ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := fun r => by
    rw [Complex.norm_exp]; simp
  have hweak_rect : ∀ ψ : ℝ × ℝ → ℂ, ContDiff ℝ smTop ψ → HasCompactSupport ψ → tsupport ψ ⊆ U₀ →
      ∫ p in R₀, ((1 / α_K p) * ((cpds u p - Complex.I * (a p : ℂ) * u p) * starRingEnd ℂ (cpds ψ p - Complex.I * (a p : ℂ) * ψ p)).re +
        α_K p * (cpdt u p * starRingEnd ℂ (cpdt ψ p)).re -
        (α_K p / 2) * (1 - ‖u p‖ ^ 2) * (u p * starRingEnd ℂ (ψ p)).re) = 0 :=
    fun _ hψ_cd hψ_cs hψ_sub =>
      fermi_hweak_rect hΩ c hK_pos hm hs_oo ht_oo hs_eq ht_eq hΨ_K_cd hφ_cd hα_pos
        hΨ_eq_loc hΨ_ds hΨ_dt hdet_K hΨ_inj hΨ_equiv hAt_def hAn_def
        hAt_sub_φ hpdt_φ hu_def hcov_u_s hcov_u_t hnorm_e hψ_cd hψ_cs hψ_sub
  have hub_Q1 : ∀ p ∈ Q₁, ‖u p‖ ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 2 * C₀ := fun p hp => by
    have hcl := hΨ_mem_cl (hQ1_clR0 hp)
    have h1 : ‖u p‖ ≤ 1 := by rw [hu_def p, norm_mul, hnorm_e, one_mul]; exact hP_norm_le_one hΩ hK_pos hm _ hcl
    have hB := hB_bounds hΩ hK_pos hh hm _ hcl
    refine ⟨h1, by rw [hb_def p]; exact div_nonneg hB.1 (sq_nonneg K), ?_⟩
    rw [hb_def p, div_le_iff₀ (sq_pos_of_pos hK_pos)]; linarith only [hB.2, hh_le]
  have hαd_Q1 : ∀ p ∈ Q₁, |pds α_K p| ≤ 1 ∧ |pdt α_K p| ≤ 1 ∧ |pds (pds α_K) p| ≤ 1 ∧ |pds (pdt α_K) p| ≤ 1 :=
    fun p hp => fermi_hαd_Q1 c hK1 hK_pos hK_α hs_in_ρ ht_in_δ hs_oo hs_eq ht_eq hα_def p hp
  have hb_s_Q1 : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ ∀ p ∈ Q₁, pds b p = β * (α_K p * (starRingEnd ℂ (u p) * cpdt u p).im) :=
    ⟨1 / K ^ 2, by positivity, (div_le_one (sq_pos_of_pos hK_pos)).mpr (by nlinarith only [hK1]),
      fun p hp => fermi_hb_s_Q1 hΩ c hK_pos hm hΨ_K_cd hb_def hu_def hΨ_mem_cl hΨ_ds hcov_u_t p hp⟩
  have hu_clR0 : ∀ p ∈ Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (0 : ℝ) 12, ‖u p‖ ≤ 1 := fun p hp => by
    rw [hu_def p, norm_mul, hnorm_e, one_mul]; exact hP_norm_le_one hΩ hK_pos hm _ (hΨ_mem_cl hp)
  have hH1 : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, (‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2) ≤ C₁ :=
    fermi_hH1 hC₀ hCr_pos hCr rfl hA_max rfl hC₁ hu_cd hα_K_cd ha_cd hb_cd hα_pos hu_clR0 hub_Q1 ha_def hweak_rect
  obtain ⟨hneu, hpde⟩ := fermi_pde_and_neumann hu_cd hα_K_cd ha_cd hα_pos hweak_rect
  have hlinf := hboot hu_cd hα_K_cd ha_cd hb_cd (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    hub_Q1 (fun p _ => hα_16 p) hαd_Q1 (fun p _ => ha_def p) hneu hb_s_Q1 hpde hH1
    0 ⟨by norm_num, by norm_num⟩ τ hτ
  have h0τ_U0 : ((0 : ℝ), τ) ∈ U₀ := ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩⟩
  have h0τ_Q1 : ((0 : ℝ), τ) ∈ Q₁ := ⟨⟨by norm_num, by norm_num⟩, ⟨hτ.1, by linarith only [hτ.2]⟩⟩
  have hΨ_0τ : Ψ_K (0, τ) = c.Psi (s₀, τ / K) := by rw [hΨ_eq_loc h0τ_U0]; simp
  have ha_0τ : |a (0, τ)| ≤ A_max := by
    rw [ha_def (0, τ)]
    calc |∫ v in (0 : ℝ)..τ, α_K (0, v) * b (0, v)|
        ≤ ∫ v in (0 : ℝ)..τ, |α_K (0, v) * b (0, v)| := intervalIntegral.abs_integral_le_integral_abs hτ.1
      _ ≤ ∫ _v in (0 : ℝ)..τ, 4 * C₀ :=
          intervalIntegral.integral_mono_on (μ := volume) hτ.1
            ((hα_K_cd.continuous.mul hb_cd.continuous).abs.comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 τ)
            intervalIntegrable_const fun v hv => by
              have hvQ : ((0 : ℝ), v) ∈ Q₁ := ⟨⟨by norm_num, by norm_num⟩, ⟨hv.1, by linarith only [hv.2, hτ.2]⟩⟩
              rw [abs_mul, abs_of_pos (by linarith only [(hα_pos (0, v)).1]), abs_of_nonneg (hub_Q1 (0, v) hvQ).2.1]
              nlinarith only [(hα_pos (0, v)).2, (hub_Q1 (0, v) hvQ).2.1, (hub_Q1 (0, v) hvQ).2.2, hC₀]
      _ = τ * (4 * C₀) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ A_max := by rw [hA_max]; nlinarith only [hτ.2, hC₀]
  have hparseval := FermiChart.cov_norm_sq_frame hm.1 (Ψ_K (0, τ)) (c.nu_norm (s_fn 0))
  rw [show Complex.I * c.nu (s_fn 0) = c.tauVec (s_fn 0) from rfl] at hparseval
  have hcov_t_n : ‖((c.tauVec (s_fn 0)).re : ℂ) * covX U (Ψ_K (0, τ)) + ((c.tauVec (s_fn 0)).im : ℂ) * covY U (Ψ_K (0, τ))‖ ^ 2 ≤
      4 * K ^ 2 * (‖cpds u (0, τ)‖ ^ 2 + A_max ^ 2) := by
    have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hcov_u_s h0τ_U0)
    dsimp only at h1
    rw [norm_mul, norm_mul, hnorm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith only [(hα_pos (0, τ)).1]) hK_pos), mul_pow] at h1
    have hα_lo : (1 / 2 : ℝ) ≤ α_K (0, τ) ^ 2 := by nlinarith only [(hα_pos (0, τ)).1]
    have htri : ‖cpds u (0, τ) - Complex.I * (a (0, τ) : ℂ) * u (0, τ)‖ ^ 2 ≤ 2 * (‖cpds u (0, τ)‖ ^ 2 + A_max ^ 2) := by
      have ht : ‖cpds u (0, τ) - Complex.I * (a (0, τ) : ℂ) * u (0, τ)‖ ≤ ‖cpds u (0, τ)‖ + |a (0, τ)| :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hub_Q1 _ h0τ_Q1).1))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
      have ha2 : |a (0, τ)| ^ 2 ≤ A_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha_0τ 2
      nlinarith only [hsq, ha2, sq_nonneg (‖cpds u (0, τ)‖ - |a (0, τ)|)]
    have hmul : (α_K (0, τ) / K) ^ 2 * ‖((c.tauVec (s_fn 0)).re : ℂ) * covX U (Ψ_K (0, τ)) + ((c.tauVec (s_fn 0)).im : ℂ) * covY U (Ψ_K (0, τ))‖ ^ 2 ≤
        2 * (‖cpds u (0, τ)‖ ^ 2 + A_max ^ 2) := by linarith only [h1, htri]
    have hK2 : K ^ 2 / α_K (0, τ) ^ 2 ≤ 2 * K ^ 2 := by
      rw [div_le_iff₀ (by linarith only [hα_lo] : 0 < α_K (0, τ) ^ 2)]; nlinarith only [hα_lo, sq_nonneg K]
    have hdiv := mul_le_mul_of_nonneg_left hmul (div_nonneg (sq_nonneg K) (by linarith only [hα_lo] : 0 < α_K (0, τ) ^ 2).le)
    have hcancel : K ^ 2 / α_K (0, τ) ^ 2 * ((α_K (0, τ) / K) ^ 2 * ‖((c.tauVec (s_fn 0)).re : ℂ) * covX U (Ψ_K (0, τ)) + ((c.tauVec (s_fn 0)).im : ℂ) * covY U (Ψ_K (0, τ))‖ ^ 2) =
        ‖((c.tauVec (s_fn 0)).re : ℂ) * covX U (Ψ_K (0, τ)) + ((c.tauVec (s_fn 0)).im : ℂ) * covY U (Ψ_K (0, τ))‖ ^ 2 := by
      field_simp [hK_pos.ne', (show α_K (0, τ) ≠ 0 by linarith only [(hα_pos (0, τ)).1])]
    rw [hcancel] at hdiv
    nlinarith only [hdiv, hK2, sq_nonneg ‖cpds u (0, τ)‖, sq_nonneg A_max]
  have hcov_n_n : ‖((c.nu (s_fn 0)).re : ℂ) * covX U (Ψ_K (0, τ)) + ((c.nu (s_fn 0)).im : ℂ) * covY U (Ψ_K (0, τ))‖ ^ 2 =
      K ^ 2 * ‖cpdt u (0, τ)‖ ^ 2 := by
    have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hcov_u_t h0τ_U0)
    dsimp only at h1
    rw [norm_mul, norm_mul, hnorm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos hK_pos), mul_pow, one_div, inv_pow] at h1
    have := congrArg (K ^ 2 * ·) h1
    field_simp [hK_pos.ne'] at this; linarith only [this]
  rw [← hΨ_0τ]
  exact fermi_finish_bdy hC_boot_pos hC_bdy (hparseval.symm.trans (add_comm _ _)) hcov_t_n hcov_n_n hlinf

/-- Complete uniform boundary gradient bound on any single `GoodFermiChart` for all
    `s₀ ∈ [-c.ρ / 2, c.ρ / 2]` and `K ≥ K₀(c)`. -/
lemma mp2_fermi_chart_bound {Ω : Set ℂ} (hΩ : SmoothDom Ω) (c : GoodFermiChart Ω)
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (K₀ C_bdy : ℝ), 1 ≤ K₀ ∧ 0 < C_bdy ∧
      ∀ {K h s₀ : ℝ} {U : Field},
        K₀ ≤ K → 0 < h → h ≤ C₀ * K ^ 2 → hMin Ω K h U →
        s₀ ∈ Set.Icc (-c.ρ / 2) (c.ρ / 2) →
        ∀ τ ∈ Set.Icc (0 : ℝ) 9,
          ‖covX U (c.Psi (s₀, τ / K))‖ ^ 2 + ‖covY U (c.Psi (s₀, τ / K))‖ ^ 2 ≤ (C_bdy * K) ^ 2 := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_ramp_deriv_bound
  let M₀ : ℝ := 3 * C_r
  let A_max : ℝ := 44 * C₀
  let C_cov : ℝ := 4 * (5 / 2) * (2 * M₀ ^ 2 * 96) + 4 * (17 / 32) * 96
  let C₁ : ℝ := 2 * C_cov + 2 * 66 * A_max ^ 2
  obtain ⟨C_boot, hC_boot_pos, hboot⟩ := mp2_bdy_rect_linf hC₀ (by positivity : 0 < C₁)
  let K₀ : ℝ := max 1 (max (12 / c.ρ) (max (26 / c.δ) (384 * c.hM_α)))
  let C_bdy : ℝ := Real.sqrt (4 * C_boot + 4 * A_max ^ 2) + 1
  refine ⟨K₀, C_bdy, le_max_left _ _, by positivity, ?_⟩
  intro K h s₀ U hK hh hh_le hm hs₀ τ hτ
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hK_pos : 0 < K := by linarith only [hK1]
  have hK_ρ : 12 / c.ρ ≤ K := ((le_max_right 1 _).trans hK).trans' (le_max_left _ _)
  have hK_δ : 26 / c.δ ≤ K := ((le_max_right 1 _).trans hK).trans' ((le_max_left _ _).trans (le_max_right _ _))
  have hK_α : 384 * c.hM_α ≤ K := ((le_max_right 1 _).trans hK).trans' ((le_max_right _ _).trans (le_max_right _ _))
  have h6K : 6 / K ≤ c.ρ / 2 := by
    rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_le_iff₀ c.hρ).mp hK_ρ; linarith only [this]
  have h13K : 13 / K ≤ c.δ / 2 := by
    rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_le_iff₀ c.hδ).mp hK_δ; linarith only [this]
  let s_fn : ℝ → ℝ := fun σ => s₀ + cut6 σ / K
  let t_fn : ℝ → ℝ := fun t => cutT t / K
  have hs_fn_cd : ContDiff ℝ smTop s_fn := contDiff_const.add (cut6_cd.div_const K)
  have ht_fn_cd : ContDiff ℝ smTop t_fn := cutT_cd.div_const K
  have hs_in_ρ : ∀ σ, s_fn σ ∈ Set.Icc (-c.ρ) c.ρ := fun σ => by
    have h1 : |cut6 σ / K| ≤ c.ρ / 2 := by rw [abs_div, abs_of_pos hK_pos]; exact (div_le_div_of_nonneg_right (cut6_abs_le σ) hK_pos.le).trans h6K
    have h2 := abs_le.mp h1
    exact ⟨by linarith only [hs₀.1, h2.1], by linarith only [hs₀.2, h2.2]⟩
  have ht_in_δ : ∀ t, t_fn t ∈ Set.Icc (-c.δ) c.δ := fun t => by
    have h1 : |cutT t / K| ≤ c.δ / 2 := by rw [abs_div, abs_of_pos hK_pos]; exact (div_le_div_of_nonneg_right (cutT_abs_le t) hK_pos.le).trans h13K
    have h2 := abs_le.mp h1
    exact ⟨by linarith only [h2.1, c.hδ], by linarith only [h2.2, c.hδ]⟩
  have hs_oo : ∀ σ, s_fn σ ∈ Set.Ioo (-2 * c.ρ) (2 * c.ρ) := fun σ =>
    ⟨by linarith only [(hs_in_ρ σ).1, c.hρ], by linarith only [(hs_in_ρ σ).2, c.hρ]⟩
  have ht_oo : ∀ t, t_fn t ∈ Set.Ioo (-2 * c.δ) (2 * c.δ) := fun t =>
    ⟨by linarith only [(ht_in_δ t).1, c.hδ], by linarith only [(ht_in_δ t).2, c.hδ]⟩
  have hs_eq : ∀ {σ}, |σ| ≤ 5 → s_fn σ = s₀ + σ / K := fun hσ => by dsimp [s_fn]; rw [cut6_eq hσ]
  have ht_eq : ∀ {t}, -1 ≤ t → t ≤ 12 → t_fn t = t / K := fun h1 h2 => by dsimp [t_fn]; rw [cutT_eq h1 h2]
  let Ψ_K : ℝ × ℝ → ℂ := fun p => c.Psi (s_fn p.1, t_fn p.2)
  let α_K : ℝ × ℝ → ℝ := fun p => c.alpha (s_fn p.1, t_fn p.2)
  have hΨ_K_cd : ContDiff ℝ smTop Ψ_K :=
    c.psi_cd.comp_contDiff ((hs_fn_cd.comp contDiff_fst).prodMk (ht_fn_cd.comp contDiff_snd)) fun p => ⟨hs_oo p.1, Set.mem_univ _⟩
  have hα_K_cd : ContDiff ℝ smTop α_K :=
    c.alpha_cd.comp_contDiff ((hs_fn_cd.comp contDiff_fst).prodMk (ht_fn_cd.comp contDiff_snd)) fun p => ⟨hs_oo p.1, Set.mem_univ _⟩
  have hα_16 : ∀ p, |α_K p - 1| ≤ 1 / 16 := fun p => by
    have hs' := hs_in_ρ p.1; have ht' := ht_in_δ p.2
    have hκ : |c.kappa (s_fn p.1)| ≤ c.hM_α := c.hκ_bd _ hs'
    have htk : |t_fn p.2 * c.kappa (s_fn p.1)| ≤ 13 / 384 := by
      rw [abs_mul]
      have ht1 : |t_fn p.2| ≤ 13 / K := by rw [abs_div, abs_of_pos hK_pos]; exact div_le_div_of_nonneg_right (cutT_abs_le p.2) hK_pos.le
      calc |t_fn p.2| * |c.kappa (s_fn p.1)| ≤ (13 / K) * c.hM_α := mul_le_mul ht1 hκ (abs_nonneg _) (by positivity)
        _ = 13 * c.hM_α / K := by ring
        _ ≤ 13 / 384 := by rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 384)]; linarith only [hK_α]
    have hv1 : 1 ≤ c.v (s_fn p.1) := c.v_ge_one _
    have hv2 : c.v (s_fn p.1) ≤ 1 + 1 / 100 := by
      have hsl := c.hg_slope _ hs'
      have hsq : deriv c.g (s_fn p.1) ^ 2 ≤ 1 / 10000 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hsl 2).trans (by norm_num)
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hsq]⟩
    have hlo := (abs_le.mp htk).1; have hhi := (abs_le.mp htk).2
    dsimp [α_K, FermiChart.alpha]; rw [abs_le]; constructor <;> nlinarith only [hv1, hv2, hlo, hhi]
  have hα_pos : ∀ p, 15 / 16 ≤ α_K p ∧ α_K p ≤ 17 / 16 := fun p => by
    have := abs_le.mp (hα_16 p); exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  let At_K : ℝ × ℝ → ℝ := fun p => (α_K p / K) * ((c.tauVec (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.tauVec (s_fn p.1)).im * U.2.2 (Ψ_K p))
  let An_K : ℝ × ℝ → ℝ := fun p => (1 / K) * ((c.nu (s_fn p.1)).re * U.2.1 (Ψ_K p) + (c.nu (s_fn p.1)).im * U.2.2 (Ψ_K p))
  have hnu_cd' : ContDiff ℝ smTop (fun σ => c.nu (s_fn σ)) := c.nu_cd.comp_contDiff hs_fn_cd hs_oo
  have htv_cd' : ContDiff ℝ smTop (fun σ => c.tauVec (s_fn σ)) := contDiff_const.mul hnu_cd'
  have hAt_cd : ContDiff ℝ smTop At_K :=
    (hα_K_cd.div_const K).mul (((Complex.reCLM.contDiff.comp (htv_cd'.comp contDiff_fst)).mul (hm.1.2.1.comp hΨ_K_cd)).add
      ((Complex.imCLM.contDiff.comp (htv_cd'.comp contDiff_fst)).mul (hm.1.2.2.comp hΨ_K_cd)))
  have hAn_cd : ContDiff ℝ smTop An_K :=
    contDiff_const.mul (((Complex.reCLM.contDiff.comp (hnu_cd'.comp contDiff_fst)).mul (hm.1.2.1.comp hΨ_K_cd)).add
      ((Complex.imCLM.contDiff.comp (hnu_cd'.comp contDiff_fst)).mul (hm.1.2.2.comp hΨ_K_cd)))
  let φ : ℝ × ℝ → ℝ := fun p => (∫ r in (0 : ℝ)..p.1, At_K (r, 0)) + ∫ v in (0 : ℝ)..p.2, An_K (p.1, v)
  have hφ_cd : ContDiff ℝ smTop φ := contDiff_phi_smTop hAt_cd hAn_cd
  let u : ℝ × ℝ → ℂ := fun p => Complex.exp (-Complex.I * (φ p : ℂ)) * U.1 (Ψ_K p)
  have hu_cd : ContDiff ℝ smTop u :=
    (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd))).mul (hm.1.1.comp hΨ_K_cd)
  let b : ℝ × ℝ → ℝ := fun p => B U (Ψ_K p) / K ^ 2
  have hb_cd : ContDiff ℝ smTop b := by
    have hB_cd : ContDiff ℝ smTop (B U) := by
      have h1 : ContDiff ℝ smTop (dx U.2.2) := by
        rw [show dx U.2.2 = fun z => fderiv ℝ U.2.2 z 1 from funext fun z => dx_eq_fderiv (hm.1.2.2.differentiable smTop_ne_zero z)]
        exact (hm.1.2.2.fderiv_right (by rfl)).clm_apply contDiff_const
      have h2 : ContDiff ℝ smTop (dy U.2.1) := by
        rw [show dy U.2.1 = fun z => fderiv ℝ U.2.1 z Complex.I from funext fun z => dy_eq_fderiv (hm.1.2.1.differentiable smTop_ne_zero z)]
        exact (hm.1.2.1.fderiv_right (by rfl)).clm_apply contDiff_const
      exact h1.sub h2
    exact (hB_cd.comp hΨ_K_cd).div_const (K ^ 2)
  let a : ℝ × ℝ → ℝ := fun p => ∫ v in (0 : ℝ)..p.2, α_K (p.1, v) * b (p.1, v)
  have ha_cd : ContDiff ℝ smTop a := contDiff_param_int_smTop (hα_K_cd.mul hb_cd)
  exact mp2_fermi_chart_bound_step hΩ c hC₀ hC_boot_pos hCr_pos hCr rfl rfl rfl
    hK1 hK_pos hK_α hh hh_le hm hτ
    hs_in_ρ ht_in_δ hs_oo ht_oo hs_eq ht_eq (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hΨ_K_cd hα_K_cd hAt_cd hAn_cd hφ_cd hu_cd hb_cd ha_cd hα_16 hα_pos hboot

end GeoMovingDisc

import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Sobolev
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2BdyBoot
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2BdyHelper

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

private lemma cnorm_sq_sum2 (z₁ z₂ : ℂ) : ‖z₁ + z₂‖ ^ 2 ≤ 2 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  have h := norm_add_le z₁ z₂
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hs, sq_nonneg (‖z₁‖ - ‖z₂‖)]

private lemma hasDerivAt_s_real {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) (s t : ℝ) :
    HasDerivAt (fun r => f (r, t)) (pds f (s, t)) s := by
  have hd := (hf.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact hd.congr_deriv hd.deriv.symm

private lemma hasDerivAt_s_cplx {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (s t : ℝ) :
    HasDerivAt (fun r => f (r, t)) (cpds f (s, t)) s := by
  have hd := (hf.differentiable smTop_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact hd.congr_deriv hd.deriv.symm

private lemma bdy_hbss_L2 {C₀ C₁ C_H2 C_L4 : ℝ} {u : ℝ × ℝ → ℂ} {α b : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ smTop u) (hα : ContDiff ℝ smTop α) (hb : ContDiff ℝ smTop b)
    (hub : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, ‖u p‖ ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 2 * C₀)
    (hα_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, 15 / 16 ≤ α p ∧ α p ≤ 17 / 16)
    (hαd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
      |pds α p| ≤ 1 ∧ |pdt α p| ≤ 1 ∧ |pds (pds α) p| ≤ 1 ∧ |pds (pdt α) p| ≤ 1)
    (hb_s : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, pds b p = β * (α p * ((starRingEnd ℂ) (u p) * cpdt u p).im))
    (hcomm_u : ∀ p, cpds (cpdt u) p = cpdt (cpds u) p)
    (hL2_t_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt u (s, t)‖ ^ 2 ≤ C₁)
    (hL4_s : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds u (s, t)‖ ^ 4 ≤ C_L4)
    (hL4_t : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt u (s, t)‖ ^ 4 ≤ C_L4)
    (hL2_st_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt (cpds u) (s, t)‖ ^ 2 ≤ C_H2) :
    ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds (pds b) (s, t) ^ 2 ≤ 3 * (4 * C₁ + 16 * C_L4 + 4 * C_H2) := by
  have hpds_conj : ∀ p, cpds (fun q => starRingEnd ℂ (u q)) p = starRingEnd ℂ (cpds u p) := fun p => by
    have hd := (hu.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h1 : fderiv ℝ u p (1, 0) = cpds u p := hd.deriv.symm
    have h2 := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv
    change cpds (fun q => starRingEnd ℂ (u q)) p = starRingEnd ℂ (fderiv ℝ u p (1, 0)) at h2
    rwa [h1] at h2
  have hpt : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 10,
      pds (pds b) (s, t) ^ 2 ≤ 3 * (4 * ‖cpdt u (s, t)‖ ^ 2 +
        8 * (‖cpds u (s, t)‖ ^ 4 + ‖cpdt u (s, t)‖ ^ 4) + 4 * ‖cpdt (cpds u) (s, t)‖ ^ 2) := fun s hs t ht => by
    have hp1 : (s, t) ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11 :=
      ⟨⟨by linarith only [hs.1], by linarith only [hs.2]⟩, ⟨ht.1, by linarith only [ht.2]⟩⟩
    obtain ⟨β, hβ0, hβ1, hβeq⟩ := hb_s
    have hev : (fun r => pds b (r, t)) =ᶠ[𝓝 s] fun r => β * (α (r, t) * (starRingEnd ℂ (u (r, t)) * cpdt u (r, t)).im) := by
      have hs' : s ∈ Set.Ioo (-3 : ℝ) 3 := ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      exact Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs') fun r hr => hβeq (r, t) ⟨Set.Ioo_subset_Icc_self hr, hp1.2⟩
    have him_d : HasDerivAt (fun r => (starRingEnd ℂ (u (r, t)) * cpdt u (r, t)).im)
        ((starRingEnd ℂ (cpds u (s, t)) * cpdt u (s, t) + starRingEnd ℂ (u (s, t)) * cpds (cpdt u) (s, t)).im) s := by
      have hc_cd : ContDiff ℝ smTop (fun q => starRingEnd ℂ (u q)) := Complex.conjCLE.contDiff.comp hu
      have hc_d : HasDerivAt (fun r => starRingEnd ℂ (u (r, t))) (cpds (fun q => starRingEnd ℂ (u q)) (s, t)) s :=
        hasDerivAt_s_cplx hc_cd s t
      have hct_d : HasDerivAt (fun r => cpdt u (r, t)) (cpds (cpdt u) (s, t)) s :=
        hasDerivAt_s_cplx (cpdt_cd hu) s t
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hc_d.mul hct_d)
      refine h1.congr_deriv ?_
      change (cpds (fun q => starRingEnd ℂ (u q)) (s, t) * cpdt u (s, t) +
        starRingEnd ℂ (u (s, t)) * cpds (cpdt u) (s, t)).im = _
      rw [hpds_conj (s, t)]
    have hα_d' : HasDerivAt (fun r => α (r, t)) (pds α (s, t)) s :=
      hasDerivAt_s_real hα s t
    have heq : pds (pds b) (s, t) = β * (
        pds α (s, t) * (starRingEnd ℂ (u (s, t)) * cpdt u (s, t)).im +
        α (s, t) * (starRingEnd ℂ (cpds u (s, t)) * cpdt u (s, t)).im +
        α (s, t) * (starRingEnd ℂ (u (s, t)) * cpdt (cpds u) (s, t)).im) := by
      change deriv (fun r => pds b (r, t)) s = _
      have hmd := ((hα_d'.mul him_d).const_mul β).deriv
      change deriv (fun r => β * (α (r, t) * (starRingEnd ℂ (u (r, t)) * cpdt u (r, t)).im)) s = _ at hmd
      rw [hev.deriv_eq, hmd, hcomm_u (s, t), Complex.add_im]; ring
    rw [heq, mul_pow]
    have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
    refine (mul_le_of_le_one_left (sq_nonneg _) hβ2).trans ((sq_sum3 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    have hα2 : α (s, t) ^ 2 ≤ 4 := by nlinarith only [(hα_bd _ hp1).1, (hα_bd _ hp1).2]
    have hαs2 : pds α (s, t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hαd _ hp1).1 2).trans_eq (by norm_num)
    have t1 : (pds α (s, t) * (starRingEnd ℂ (u (s, t)) * cpdt u (s, t)).im) ^ 2 ≤ 4 * ‖cpdt u (s, t)‖ ^ 2 := by
      rw [mul_pow]
      have hi : (starRingEnd ℂ (u (s, t)) * cpdt u (s, t)).im ^ 2 ≤ ‖cpdt u (s, t)‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (by
          rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) (hub _ hp1).1)) 2
      nlinarith only [hαs2, hi, sq_nonneg ‖cpdt u (s, t)‖]
    have t2 : (α (s, t) * (starRingEnd ℂ (cpds u (s, t)) * cpdt u (s, t)).im) ^ 2 ≤ 8 * (‖cpds u (s, t)‖ ^ 4 + ‖cpdt u (s, t)‖ ^ 4) := by
      rw [mul_pow]
      have hi : (starRingEnd ℂ (cpds u (s, t)) * cpdt u (s, t)).im ^ 2 ≤ ‖cpds u (s, t)‖ ^ 2 * ‖cpdt u (s, t)‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (by
          rw [norm_mul, Complex.norm_conj])) 2
      nlinarith only [hα2, hi, sq_nonneg (‖cpds u (s, t)‖ ^ 2 - ‖cpdt u (s, t)‖ ^ 2)]
    have t3 : (α (s, t) * (starRingEnd ℂ (u (s, t)) * cpdt (cpds u) (s, t)).im) ^ 2 ≤ 4 * ‖cpdt (cpds u) (s, t)‖ ^ 2 := by
      rw [mul_pow]
      have hi : (starRingEnd ℂ (u (s, t)) * cpdt (cpds u) (s, t)).im ^ 2 ≤ ‖cpdt (cpds u) (s, t)‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (by
          rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) (hub _ hp1).1)) 2
      nlinarith only [hα2, hi, sq_nonneg ‖cpdt (cpds u) (s, t)‖]
    linarith only [t1, t2, t3]
  have hc_t : Continuous (fun p => ‖cpdt u p‖ ^ 2) := (cpdt_cd hu).continuous.norm.pow 2
  have hc_s4 : Continuous (fun p => ‖cpds u p‖ ^ 4) := (cpds_cd hu).continuous.norm.pow 4
  have hc_t4 : Continuous (fun p => ‖cpdt u p‖ ^ 4) := (cpdt_cd hu).continuous.norm.pow 4
  have hc_st : Continuous (fun p => ‖cpdt (cpds u) p‖ ^ 2) := (cpdt_cd (cpds_cd hu)).continuous.norm.pow 2
  have hm := dbl_mono (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 10)
    (f := fun p => pds (pds b) p ^ 2)
    (g := fun p => 3 * (4 * ‖cpdt u p‖ ^ 2 + 8 * (‖cpds u p‖ ^ 4 + ‖cpdt u p‖ ^ 4) + 4 * ‖cpdt (cpds u) p‖ ^ 2))
    ((pds_cd (pds_cd hb)).continuous.pow 2)
    ((((hc_t.const_mul 4).add ((hc_s4.add hc_t4).const_mul 8)).add (hc_st.const_mul 4)).const_mul 3) hpt
  rw [dbl_cmul (c := 3) (f := fun p => 4 * ‖cpdt u p‖ ^ 2 + 8 * (‖cpds u p‖ ^ 4 + ‖cpdt u p‖ ^ 4) + 4 * ‖cpdt (cpds u) p‖ ^ 2),
      dbl_add (by norm_num) (f := fun p => 4 * ‖cpdt u p‖ ^ 2 + 8 * (‖cpds u p‖ ^ 4 + ‖cpdt u p‖ ^ 4)) (g := fun p => 4 * ‖cpdt (cpds u) p‖ ^ 2)
        ((hc_t.const_mul 4).add ((hc_s4.add hc_t4).const_mul 8)) (hc_st.const_mul 4),
      dbl_add (by norm_num) (f := fun p => 4 * ‖cpdt u p‖ ^ 2) (g := fun p => 8 * (‖cpds u p‖ ^ 4 + ‖cpdt u p‖ ^ 4))
        (hc_t.const_mul 4) ((hc_s4.add hc_t4).const_mul 8),
      dbl_cmul (c := 4) (f := fun p => ‖cpdt u p‖ ^ 2),
      dbl_cmul (c := 8) (f := fun p => ‖cpds u p‖ ^ 4 + ‖cpdt u p‖ ^ 4),
      dbl_add (by norm_num) (f := fun p => ‖cpds u p‖ ^ 4) (g := fun p => ‖cpdt u p‖ ^ 4) hc_s4 hc_t4,
      dbl_cmul (c := 4) (f := fun p => ‖cpdt (cpds u) p‖ ^ 2)] at hm
  nlinarith only [hm, hL2_t_Q2, hL4_s, hL4_t, hL2_st_Q2]

private lemma bdy_hass_L2 {C₀ C₁ C_bss2 : ℝ} {u : ℝ × ℝ → ℂ} {α a b : ℝ × ℝ → ℝ}
    (hα : ContDiff ℝ smTop α) (ha : ContDiff ℝ smTop a) (hb : ContDiff ℝ smTop b) (hu : ContDiff ℝ smTop u)
    (hub : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, ‖u p‖ ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 2 * C₀)
    (hα_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, 15 / 16 ≤ α p ∧ α p ≤ 17 / 16)
    (hαd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
      |pds α p| ≤ 1 ∧ |pdt α p| ≤ 1 ∧ |pds (pds α) p| ≤ 1 ∧ |pds (pdt α) p| ≤ 1)
    (hpa_ss : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
      pds (pds a) p = ∫ v in (0 : ℝ)..p.2, pds (pds (fun x => α x * b x)) (p.1, v))
    (hbs_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, |pds b p| ≤ 2 * ‖cpdt u p‖)
    (hL2_t_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt u (s, t)‖ ^ 2 ≤ C₁)
    (hbss_L2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds (pds b) (s, t) ^ 2 ≤ C_bss2) :
    ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds (pds a) (s, t) ^ 2 ≤ 100 * (12 * C₀ ^ 2 * 40 + 192 * C₁ + 12 * C_bss2) := by
  have h1 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds (pds a) (s, t) ^ 2 =
      ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, (∫ v in (0 : ℝ)..t, pds (pds (fun q => α q * b q)) (s, v)) ^ 2 :=
    intervalIntegral.integral_congr (μ := volume) fun s hs =>
      intervalIntegral.integral_congr (μ := volume) fun t ht => by
        have hp : (s, t) ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11 := by
          rw [Set.uIcc_of_le (by norm_num)] at hs ht
          exact ⟨⟨by linarith only [hs.1], by linarith only [hs.2]⟩, ⟨ht.1, by linarith only [ht.2]⟩⟩
        rw [hpa_ss (s, t) hp]
  rw [h1]
  refine (dbl_int_cs (by norm_num) (by norm_num) (pds_cd (pds_cd (hα.mul hb))).continuous).trans ?_
  have hpt : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 10,
      pds (pds (fun q => α q * b q)) (s, t) ^ 2 ≤
        12 * C₀ ^ 2 + 192 * ‖cpdt u (s, t)‖ ^ 2 + 12 * pds (pds b) (s, t) ^ 2 := fun s hs t ht => by
    have hp : (s, t) ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11 :=
      ⟨⟨by linarith only [hs.1], by linarith only [hs.2]⟩, ⟨ht.1, by linarith only [ht.2]⟩⟩
    have heq : pds (pds (fun q => α q * b q)) (s, t) =
        pds (pds α) (s, t) * b (s, t) + 2 * pds α (s, t) * pds b (s, t) + α (s, t) * pds (pds b) (s, t) := by
      rw [show pds (fun q => α q * b q) = fun q => pds α q * b q + α q * pds b q from funext (pds_mul_eq hα hb)]
      have hda : pds (fun q => pds α q * b q + α q * pds b q) (s, t) =
          pds (fun q => pds α q * b q) (s, t) + pds (fun q => α q * pds b q) (s, t) :=
        ((hasDerivAt_s_real ((pds_cd hα).mul hb) s t).add (hasDerivAt_s_real (hα.mul (pds_cd hb)) s t)).deriv
      rw [hda, pds_mul_eq (pds_cd hα) hb, pds_mul_eq hα (pds_cd hb)]; ring
    rw [heq]
    have hss1 : pds (pds α) (s, t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hαd _ hp).2.2.1 2).trans_eq (by norm_num)
    have hs1 : pds α (s, t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hαd _ hp).1 2).trans_eq (by norm_num)
    have ha2 : α (s, t) ^ 2 ≤ 4 := by nlinarith only [(hα_bd _ hp).1, (hα_bd _ hp).2]
    have hb2 : b (s, t) ^ 2 ≤ 4 * C₀ ^ 2 := (pow_le_pow_left₀ (hub _ hp).2.1 (hub _ hp).2.2 2).trans_eq (by ring)
    have hbs2 : pds b (s, t) ^ 2 ≤ 4 * ‖cpdt u (s, t)‖ ^ 2 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hbs_bd _ hp) 2).trans_eq (by ring)
    have t1 : (pds (pds α) (s, t) * b (s, t)) ^ 2 ≤ 4 * C₀ ^ 2 := by rw [mul_pow]; nlinarith only [hss1, hb2, sq_nonneg (b (s, t))]
    have t2 : (2 * pds α (s, t) * pds b (s, t)) ^ 2 ≤ 16 * ‖cpdt u (s, t)‖ ^ 2 := by
      rw [show (2 * pds α (s, t) * pds b (s, t)) ^ 2 = 4 * pds α (s, t) ^ 2 * pds b (s, t) ^ 2 by ring]
      nlinarith only [hs1, hbs2, sq_nonneg (pds b (s, t)), sq_nonneg ‖cpdt u (s, t)‖]
    have t3 : (α (s, t) * pds (pds b) (s, t)) ^ 2 ≤ 4 * pds (pds b) (s, t) ^ 2 := by rw [mul_pow]; nlinarith only [ha2, sq_nonneg (pds (pds b) (s, t))]
    nlinarith only [sq_sum3 (pds (pds α) (s, t) * b (s, t)) (2 * pds α (s, t) * pds b (s, t)) (α (s, t) * pds (pds b) (s, t)), t1, t2, t3]
  have hc_t2 : Continuous (fun p => ‖cpdt u p‖ ^ 2) := (cpdt_cd hu).continuous.norm.pow 2
  have hc_bss2 : Continuous (fun p => pds (pds b) p ^ 2) := (pds_cd (pds_cd hb)).continuous.pow 2
  have hm := dbl_mono (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 10)
    (f := fun p => pds (pds (fun q => α q * b q)) p ^ 2)
    (g := fun p => 12 * C₀ ^ 2 + 192 * ‖cpdt u p‖ ^ 2 + 12 * pds (pds b) p ^ 2)
    ((pds_cd (pds_cd (hα.mul hb))).continuous.pow 2)
    ((continuous_const.add (hc_t2.const_mul 192)).add (hc_bss2.const_mul 12)) hpt
  rw [dbl_add (by norm_num) (f := fun p => 12 * C₀ ^ 2 + 192 * ‖cpdt u p‖ ^ 2) (g := fun p => 12 * pds (pds b) p ^ 2)
        (continuous_const.add (hc_t2.const_mul 192)) (hc_bss2.const_mul 12),
      dbl_add (by norm_num) (f := fun _ => 12 * C₀ ^ 2) (g := fun p => 192 * ‖cpdt u p‖ ^ 2)
        continuous_const (hc_t2.const_mul 192),
      dbl_const, dbl_cmul (c := 192) (f := fun p => ‖cpdt u p‖ ^ 2), dbl_cmul (c := 12) (f := fun p => pds (pds b) p ^ 2)] at hm
  nlinarith only [hm, hL2_t_Q2, hbss_L2]

private lemma bdy_hcpds_F0_bd {C₀ A_max μ : ℝ} {u : ℝ × ℝ → ℂ} {α a b : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ smTop u) (hα : ContDiff ℝ smTop α) (ha : ContDiff ℝ smTop a)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hub : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, ‖u p‖ ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 2 * C₀)
    (hα_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, 15 / 16 ≤ α p ∧ α p ≤ 17 / 16)
    (hαd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
      |pds α p| ≤ 1 ∧ |pdt α p| ≤ 1 ∧ |pds (pds α) p| ≤ 1 ∧ |pds (pdt α) p| ≤ 1)
    (ha_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, |a p| ≤ A_max)
    (hcomm_u : ∀ p, cpds (cpdt u) p = cpdt (cpds u) p)
    {p : ℝ × ℝ} (hp1 : p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11) :
    let γ0 : ℝ × ℝ → ℝ := fun q => (α q)⁻¹
    let γ0s : ℝ × ℝ → ℝ := fun q => -(γ0 q ^ 2) * pds α q
    let F0 : ℝ × ℝ → ℂ := fun q =>
      -((γ0 q * γ0s q : ℝ) : ℂ) * (cpds u q - Complex.I * (a q : ℂ) * u q) +
      2 * Complex.I * ((γ0 q ^ 2 * a q : ℝ) : ℂ) * cpds u q +
      (Complex.I * ((γ0 q ^ 2 * pds a q : ℝ) : ℂ) + ((γ0 q ^ 2 * a q ^ 2 : ℝ) : ℂ)) * u q -
      ((γ0 q * pdt α q : ℝ) : ℂ) * cpdt u q -
      ((μ / 2 * (1 - ‖u q‖ ^ 2) : ℝ) : ℂ) * u q
    ‖cpds F0 p‖ ^ 2 ≤ 5 * (
      (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
      (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
      (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
        256 * (pds a p ^ 2 + A_max ^ 4)) +
      (72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) +
      (8 * (1 + ‖cpds u p‖ ^ 2))) := by
  intro γ0 γ0s F0
  have hα_pos : 15 / 16 ≤ α p := (hα_bd p hp1).1
  have hpds_γ0 : HasDerivAt (fun r => γ0 (r, p.2)) (γ0s p) p.1 := by
    have ha1 := hasDerivAt_s_real hα p.1 p.2
    refine (ha1.inv (by change α (p.1, p.2) ≠ 0; linarith only [hα_pos])).congr_deriv ?_
    dsimp [γ0s, γ0]; ring
  have hpds_γ0s : HasDerivAt (fun r => γ0s (r, p.2)) (2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p) p.1 := by
    refine (((hpds_γ0.pow 2).neg).mul (hasDerivAt_s_real (pds_cd hα) p.1 p.2)).congr_deriv ?_
    dsimp [γ0s]; ring
  have hγlo : 0 < γ0 p := inv_pos.mpr (by linarith only [hα_pos])
  have hγ1 : γ0 p ≤ 16 / 15 := by
    dsimp [γ0]; rw [inv_le_comm₀ (by linarith only [hα_pos]) (by norm_num : (0 : ℝ) < 16 / 15)]; linarith only [hα_pos]
  have hγ2 : γ0 p ^ 2 ≤ 2 := by nlinarith only [hγlo, hγ1]
  have hγ3 : γ0 p ^ 3 ≤ 4 := by nlinarith only [hγ1, hγ2, hγlo]
  have hγ4 : γ0 p ^ 4 ≤ 4 := by nlinarith only [hγ2, sq_nonneg (γ0 p)]
  have hαs : |pds α p| ≤ 1 := (hαd p hp1).1
  have hαt : |pdt α p| ≤ 1 := (hαd p hp1).2.1
  have hαss : |pds (pds α) p| ≤ 1 := (hαd p hp1).2.2.1
  have hαst : |pds (pdt α) p| ≤ 1 := (hαd p hp1).2.2.2
  have hA : |a p| ≤ A_max := ha_bd p hp1
  have hAsq : a p ^ 2 ≤ A_max ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hA4 : a p ^ 4 ≤ A_max ^ 4 := by nlinarith only [hAsq, sq_nonneg (a p), sq_nonneg A_max]
  have hU : ‖u p‖ ≤ 1 := (hub p hp1).1
  have hU2 : ‖u p‖ ^ 2 ≤ 1 := by nlinarith only [hU, norm_nonneg (u p)]
  have hγs_bd : |γ0s p| ≤ 2 := by
    dsimp [γ0s]; rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [hγ2, hαs, abs_nonneg (pds α p)]
  have hγs_d := hpds_γ0s
  have hγ_d := hpds_γ0
  have hγ_γs_d : HasDerivAt (fun r => γ0 (r, p.2) * γ0s (r, p.2))
      (γ0s p ^ 2 + γ0 p * (2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p)) p.1 :=
    (hγ_d.mul hγs_d).congr_deriv (by ring)
  have hγ2_d : HasDerivAt (fun r => γ0 (r, p.2) ^ 2) (2 * γ0 p * γ0s p) p.1 :=
    (hγ_d.pow 2).congr_deriv (by ring)
  have hd_of : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ smTop f → HasDerivAt (fun r => f (r, p.2)) (pds f p) p.1 := fun {f} hf =>
    hasDerivAt_s_real hf p.1 p.2
  have hcd_of : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ smTop f → HasDerivAt (fun r => f (r, p.2)) (cpds f p) p.1 := fun {f} hf =>
    hasDerivAt_s_cplx hf p.1 p.2
  have hd_f1 : HasDerivAt (fun r => -((γ0 (r, p.2) * γ0s (r, p.2) : ℝ) : ℂ) * (cpds u (r, p.2) - Complex.I * (a (r, p.2) : ℂ) * u (r, p.2)))
      (-((γ0s p ^ 2 + γ0 p * (2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p) : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) -
       ((γ0 p * γ0s p : ℝ) : ℂ) * (cpds (cpds u) p - Complex.I * ((pds a p : ℝ) : ℂ) * u p - Complex.I * (a p : ℂ) * cpds u p)) p.1 :=
    (hγ_γs_d.ofReal_comp.neg.mul ((hcd_of (cpds_cd hu)).sub (((hd_of ha).ofReal_comp.const_mul Complex.I).mul (hcd_of hu)))).congr_deriv (by dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]; push_cast; ring)
  have hd_f2 : HasDerivAt (fun r => 2 * Complex.I * ((γ0 (r, p.2) ^ 2 * a (r, p.2) : ℝ) : ℂ) * cpds u (r, p.2))
      (2 * Complex.I * ((2 * γ0 p * γ0s p * a p + γ0 p ^ 2 * pds a p : ℝ) : ℂ) * cpds u p +
       2 * Complex.I * ((γ0 p ^ 2 * a p : ℝ) : ℂ) * cpds (cpds u) p) p.1 :=
    ((((hγ2_d.mul (hd_of ha)).ofReal_comp.const_mul (2 * Complex.I)).mul (hcd_of (cpds_cd hu)))).congr_deriv (by dsimp only [Pi.mul_apply])
  have hd_f3 : HasDerivAt (fun r => (Complex.I * ((γ0 (r, p.2) ^ 2 * pds a (r, p.2) : ℝ) : ℂ) + ((γ0 (r, p.2) ^ 2 * a (r, p.2) ^ 2 : ℝ) : ℂ)) * u (r, p.2))
      ((Complex.I * ((2 * γ0 p * γ0s p * pds a p + γ0 p ^ 2 * pds (pds a) p : ℝ) : ℂ) +
        ((2 * γ0 p * γ0s p * a p ^ 2 + 2 * γ0 p ^ 2 * a p * pds a p : ℝ) : ℂ)) * u p +
       (Complex.I * ((γ0 p ^ 2 * pds a p : ℝ) : ℂ) + ((γ0 p ^ 2 * a p ^ 2 : ℝ) : ℂ)) * cpds u p) p.1 :=
    ((((((hγ2_d.mul (hd_of (pds_cd ha))).ofReal_comp.const_mul Complex.I).add
        ((hγ2_d.mul ((hd_of ha).pow 2)).ofReal_comp))).mul (hcd_of hu))).congr_deriv (by dsimp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply]; push_cast; ring)
  have hd_f4 : HasDerivAt (fun r => ((γ0 (r, p.2) * pdt α (r, p.2) : ℝ) : ℂ) * cpdt u (r, p.2))
      (((γ0s p * pdt α p + γ0 p * pds (pdt α) p : ℝ) : ℂ) * cpdt u p +
       ((γ0 p * pdt α p : ℝ) : ℂ) * cpdt (cpds u) p) p.1 :=
    (((hγ_d.mul (hd_of (pdt_cd hα))).ofReal_comp.mul (hcd_of (cpdt_cd hu)))).congr_deriv (by rw [hcomm_u p]; dsimp only [Pi.mul_apply])
  have hns_d : HasDerivAt (fun r => ‖u (r, p.2)‖ ^ 2) (2 * ((u p).re * (cpds u p).re + (u p).im * (cpds u p).im)) p.1 := by
    rw [show (fun r => ‖u (r, p.2)‖ ^ 2) = fun r => (u (r, p.2)).re ^ 2 + (u (r, p.2)).im ^ 2 from funext fun r => cnorm_sq_eq _]
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 (hcd_of hu)
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 (hcd_of hu)
    exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by simp; ring)
  have hd_f5 : HasDerivAt (fun r => ((μ / 2 * (1 - ‖u (r, p.2)‖ ^ 2) : ℝ) : ℂ) * u (r, p.2))
      (((-(μ * ((u p).re * (cpds u p).re + (u p).im * (cpds u p).im)) : ℝ) : ℂ) * u p +
       ((μ / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * cpds u p) p.1 :=
    ((((hns_d.const_sub 1).const_mul (μ / 2)).ofReal_comp).mul (hcd_of hu)).congr_deriv (by push_cast; ring)
  have hF0_d := (((hd_f1.add hd_f2).add hd_f3).sub hd_f4).sub hd_f5
  have hcpds_eq : cpds F0 p = _ := hF0_d.deriv
  rw [hcpds_eq]
  have hre5 : ∀ z1 z2 z3 z4 z5 : ℂ, z1 + z2 + z3 - z4 - z5 = z1 + z2 + z3 + (-z4) + (-z5) := fun _ _ _ _ _ => by ring
  rw [hre5]; refine (cnorm_sq_sum5 _ _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have ht1 : ‖-((γ0s p ^ 2 + γ0 p * (2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p) : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) -
      ((γ0 p * γ0s p : ℝ) : ℂ) * (cpds (cpds u) p - Complex.I * ((pds a p : ℝ) : ℂ) * u p - Complex.I * (a p : ℂ) * cpds u p)‖ ^ 2 ≤
      512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
      3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2) := by
    have hc1 : |γ0s p ^ 2 + γ0 p * (2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p)| ≤ 16 := by
      have h1 : γ0s p ^ 2 ≤ 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hγs_bd 2).trans_eq (by norm_num)
      have h2 : pds α p ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hαs 2).trans_eq (by norm_num)
      have h3 : |2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p| ≤ 10 := by
        calc _ ≤ |2 * γ0 p ^ 3 * pds α p ^ 2| + |γ0 p ^ 2 * pds (pds α) p| := abs_sub _ _
          _ = 2 * γ0 p ^ 3 * pds α p ^ 2 + γ0 p ^ 2 * |pds (pds α) p| := by
              rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg _)]
          _ ≤ 2 * 4 * 1 + 2 * 1 := by nlinarith only [hγ3, h2, hγ2, hαss, show 0 ≤ γ0 p ^ 3 by positivity]
          _ = 10 := by norm_num
      rw [abs_le]; constructor
      · have := (abs_le.mp h3).1; nlinarith only [h1, hγlo, hγ1, this, sq_nonneg (γ0s p)]
      · have := (abs_le.mp h3).2; nlinarith only [h1, hγlo, hγ1, this]
    have hc1_sq : (γ0s p ^ 2 + γ0 p * (2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p)) ^ 2 ≤ 256 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hc1 2).trans_eq (by norm_num)
    have hc2_sq : (γ0 p * γ0s p) ^ 2 ≤ 16 := by
      rw [mul_pow]; have h1 : γ0s p ^ 2 ≤ 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hγs_bd 2).trans_eq (by norm_num)
      nlinarith only [hγ2, h1, sq_nonneg (γ0s p)]
    have hna : ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ^ 2 ≤ 2 * (‖cpds u p‖ ^ 2 + A_max ^ 2) := by
      have htri : ‖cpds u p - Complex.I * (a p : ℂ) * u p‖ ≤ ‖cpds u p‖ + |a p| :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) hU))
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_sum2 ‖cpds u p‖ |a p|, hAsq, sq_abs (a p)]
    have hnb : ‖cpds (cpds u) p - Complex.I * ((pds a p : ℝ) : ℂ) * u p - Complex.I * (a p : ℂ) * cpds u p‖ ^ 2 ≤
        3 * (‖cpds (cpds u) p‖ ^ 2 + pds a p ^ 2 + A_max ^ 2 * ‖cpds u p‖ ^ 2) := by
      have htri : ‖cpds (cpds u) p - Complex.I * ((pds a p : ℝ) : ℂ) * u p - Complex.I * (a p : ℂ) * cpds u p‖ ≤
          ‖cpds (cpds u) p‖ + |pds a p| + |a p| * ‖cpds u p‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) hU))) (by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl))
      have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_sum3 _ _ _)
      rw [mul_pow, sq_abs, sq_abs] at hsq
      nlinarith only [hsq, hAsq, sq_nonneg ‖cpds u p‖]
    have h2s := cnorm_sq_sum2
      (-((γ0s p ^ 2 + γ0 p * (2 * γ0 p ^ 3 * pds α p ^ 2 - γ0 p ^ 2 * pds (pds α) p) : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p))
      (-(((γ0 p * γ0s p : ℝ) : ℂ) * (cpds (cpds u) p - Complex.I * ((pds a p : ℝ) : ℂ) * u p - Complex.I * (a p : ℂ) * cpds u p)))
    rw [sub_eq_add_neg]
    refine h2s.trans ?_
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith only [hc1_sq, hna, hc2_sq, hnb, sq_nonneg ‖cpds u p‖, sq_nonneg A_max, sq_nonneg ‖cpds (cpds u) p‖, sq_nonneg (pds a p)]
  have ht2 : ‖2 * Complex.I * ((2 * γ0 p * γ0s p * a p + γ0 p ^ 2 * pds a p : ℝ) : ℂ) * cpds u p +
      2 * Complex.I * ((γ0 p ^ 2 * a p : ℝ) : ℂ) * cpds (cpds u) p‖ ^ 2 ≤
      128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2 := by
    refine (cnorm_sq_sum2 _ _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hγs2 : γ0s p ^ 2 ≤ 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hγs_bd 2).trans_eq (by norm_num)
    have ha_s : (2 * γ0 p * γ0s p * a p + γ0 p ^ 2 * pds a p) ^ 2 ≤ 64 * A_max ^ 2 + 8 * pds a p ^ 2 := by
      have h1 := sq_sum2 (2 * γ0 p * γ0s p * a p) (γ0 p ^ 2 * pds a p)
      have h2 : (2 * γ0 p * γ0s p * a p) ^ 2 ≤ 32 * A_max ^ 2 := by
        have hgg : γ0 p ^ 2 * γ0s p ^ 2 ≤ 8 := by nlinarith only [hγ2, hγs2, sq_nonneg (γ0s p)]
        rw [show (2 * γ0 p * γ0s p * a p) ^ 2 = 4 * (γ0 p ^ 2 * γ0s p ^ 2) * a p ^ 2 by ring]
        nlinarith only [hgg, hAsq, sq_nonneg (a p)]
      have h3 : (γ0 p ^ 2 * pds a p) ^ 2 ≤ 4 * pds a p ^ 2 := by rw [mul_pow]; nlinarith only [hγ4, sq_nonneg (pds a p)]
      nlinarith only [h1, h2, h3]
    have hb_s : (γ0 p ^ 2 * a p) ^ 2 ≤ 4 * A_max ^ 2 := by rw [mul_pow]; nlinarith only [hγ4, hAsq, sq_nonneg (a p)]
    nlinarith only [ha_s, hb_s, sq_nonneg (pds a p ^ 2 - ‖cpds u p‖ ^ 2), sq_nonneg ‖cpds u p‖, sq_nonneg ‖cpds (cpds u) p‖, sq_nonneg A_max]
  have ht3 : ‖(Complex.I * ((2 * γ0 p * γ0s p * pds a p + γ0 p ^ 2 * pds (pds a) p : ℝ) : ℂ) +
        ((2 * γ0 p * γ0s p * a p ^ 2 + 2 * γ0 p ^ 2 * a p * pds a p : ℝ) : ℂ)) * u p +
       (Complex.I * ((γ0 p ^ 2 * pds a p : ℝ) : ℂ) + ((γ0 p ^ 2 * a p ^ 2 : ℝ) : ℂ)) * cpds u p‖ ^ 2 ≤
      64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
      256 * (pds a p ^ 2 + A_max ^ 4) := by
    refine (cnorm_sq_sum2 _ _).trans ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have hre_im1 : ‖Complex.I * ((2 * γ0 p * γ0s p * pds a p + γ0 p ^ 2 * pds (pds a) p : ℝ) : ℂ) +
        ((2 * γ0 p * γ0s p * a p ^ 2 + 2 * γ0 p ^ 2 * a p * pds a p : ℝ) : ℂ)‖ ^ 2 =
        (2 * γ0 p * γ0s p * pds a p + γ0 p ^ 2 * pds (pds a) p) ^ 2 +
        (2 * γ0 p * γ0s p * a p ^ 2 + 2 * γ0 p ^ 2 * a p * pds a p) ^ 2 := by rw [cnorm_sq_eq]; simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hre_im2 : ‖Complex.I * ((γ0 p ^ 2 * pds a p : ℝ) : ℂ) + ((γ0 p ^ 2 * a p ^ 2 : ℝ) : ℂ)‖ ^ 2 =
        γ0 p ^ 4 * pds a p ^ 2 + γ0 p ^ 4 * a p ^ 4 := by rw [cnorm_sq_eq]; simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre_im1, hre_im2]
    have hγs2 : γ0s p ^ 2 ≤ 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hγs_bd 2).trans_eq (by norm_num)
    have hgg : γ0 p ^ 2 * γ0s p ^ 2 ≤ 8 := by nlinarith only [hγ2, hγs2, sq_nonneg (γ0s p)]
    have ha1 : (2 * γ0 p * γ0s p * pds a p + γ0 p ^ 2 * pds (pds a) p) ^ 2 ≤ 64 * pds a p ^ 2 + 8 * pds (pds a) p ^ 2 := by
      have h1 := sq_sum2 (2 * γ0 p * γ0s p * pds a p) (γ0 p ^ 2 * pds (pds a) p)
      have h2 : (2 * γ0 p * γ0s p * pds a p) ^ 2 ≤ 32 * pds a p ^ 2 := by
        rw [show (2 * γ0 p * γ0s p * pds a p) ^ 2 = 4 * (γ0 p ^ 2 * γ0s p ^ 2) * pds a p ^ 2 by ring]
        nlinarith only [hgg, sq_nonneg (pds a p)]
      have h3 : (γ0 p ^ 2 * pds (pds a) p) ^ 2 ≤ 4 * pds (pds a) p ^ 2 := by rw [mul_pow]; nlinarith only [hγ4, sq_nonneg (pds (pds a) p)]
      nlinarith only [h1, h2, h3]
    have ha2 : (2 * γ0 p * γ0s p * a p ^ 2 + 2 * γ0 p ^ 2 * a p * pds a p) ^ 2 ≤ 64 * A_max ^ 4 + 32 * A_max ^ 2 * pds a p ^ 2 := by
      have h1 := sq_sum2 (2 * γ0 p * γ0s p * a p ^ 2) (2 * γ0 p ^ 2 * a p * pds a p)
      have h2 : (2 * γ0 p * γ0s p * a p ^ 2) ^ 2 ≤ 32 * A_max ^ 4 := by
        rw [show (2 * γ0 p * γ0s p * a p ^ 2) ^ 2 = 4 * (γ0 p ^ 2 * γ0s p ^ 2) * a p ^ 4 by ring]
        nlinarith only [hgg, hA4, sq_nonneg (a p ^ 2)]
      have h3 : (2 * γ0 p ^ 2 * a p * pds a p) ^ 2 ≤ 16 * A_max ^ 2 * pds a p ^ 2 := by
        have hga : γ0 p ^ 4 * a p ^ 2 ≤ 4 * A_max ^ 2 := by nlinarith only [hγ4, hAsq, sq_nonneg (a p)]
        rw [show (2 * γ0 p ^ 2 * a p * pds a p) ^ 2 = 4 * (γ0 p ^ 4 * a p ^ 2) * pds a p ^ 2 by ring]
        nlinarith only [hga, sq_nonneg (pds a p)]
      nlinarith only [h1, h2, h3]
    have h1u : ((2 * γ0 p * γ0s p * pds a p + γ0 p ^ 2 * pds (pds a) p) ^ 2 +
        (2 * γ0 p * γ0s p * a p ^ 2 + 2 * γ0 p ^ 2 * a p * pds a p) ^ 2) * ‖u p‖ ^ 2 ≤
        64 * pds a p ^ 2 + 8 * pds (pds a) p ^ 2 + 64 * A_max ^ 4 + 32 * A_max ^ 2 * pds a p ^ 2 :=
      (mul_le_of_le_one_right (by positivity) hU2).trans (by linarith only [ha1, ha2])
    have h2u : (γ0 p ^ 4 * pds a p ^ 2 + γ0 p ^ 4 * a p ^ 4) * ‖cpds u p‖ ^ 2 ≤
        2 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4) + 4 * A_max ^ 4 * ‖cpds u p‖ ^ 2 := by
      have ha_p : γ0 p ^ 4 * pds a p ^ 2 ≤ 4 * pds a p ^ 2 := mul_le_mul_of_nonneg_right hγ4 (sq_nonneg _)
      have ha_4 : γ0 p ^ 4 * a p ^ 4 ≤ 4 * A_max ^ 4 := by nlinarith only [hγ4, hA4, sq_nonneg (a p ^ 2)]
      have h1' : (γ0 p ^ 4 * pds a p ^ 2) * ‖cpds u p‖ ^ 2 ≤ 4 * (pds a p ^ 2 * ‖cpds u p‖ ^ 2) := by
        nlinarith only [ha_p, sq_nonneg ‖cpds u p‖]
      have h2' : 4 * (pds a p ^ 2 * ‖cpds u p‖ ^ 2) ≤ 2 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4) := by
        nlinarith only [sq_nonneg (pds a p ^ 2 - ‖cpds u p‖ ^ 2)]
      have h3' : (γ0 p ^ 4 * a p ^ 4) * ‖cpds u p‖ ^ 2 ≤ 4 * A_max ^ 4 * ‖cpds u p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ha_4 (sq_nonneg _)
      linarith only [h1', h2', h3']
    nlinarith only [h1u, h2u, sq_nonneg (pds (pds a) p), sq_nonneg (pds a p), sq_nonneg (pds a p ^ 2),
      sq_nonneg (‖cpds u p‖ ^ 2), sq_nonneg A_max, sq_nonneg (A_max ^ 2)]
  have ht4 : ‖-(((γ0s p * pdt α p + γ0 p * pds (pdt α) p : ℝ) : ℂ) * cpdt u p +
      ((γ0 p * pdt α p : ℝ) : ℂ) * cpdt (cpds u) p)‖ ^ 2 ≤
      72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2) := by
    rw [norm_neg]; refine (cnorm_sq_sum2 _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc1 : |γ0s p * pdt α p + γ0 p * pds (pdt α) p| ≤ 4 := by
      calc _ ≤ |γ0s p * pdt α p| + |γ0 p * pds (pdt α) p| := abs_add_le _ _
        _ = |γ0s p| * |pdt α p| + γ0 p * |pds (pdt α) p| := by rw [abs_mul (γ0s p), abs_mul (γ0 p), abs_of_pos hγlo]
        _ ≤ 2 * 1 + 2 * 1 := add_le_add (mul_le_mul hγs_bd hαt (abs_nonneg _) (by norm_num))
            (mul_le_mul (hγ1.trans (by norm_num)) hαst (abs_nonneg _) (by norm_num))
        _ = 4 := by norm_num
    have hc1s : (γ0s p * pdt α p + γ0 p * pds (pdt α) p) ^ 2 ≤ 16 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hc1 2).trans_eq (by norm_num)
    have hc2s : (γ0 p * pdt α p) ^ 2 ≤ 4 := by
      rw [mul_pow]; have ht : pdt α p ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hαt 2).trans_eq (by norm_num)
      nlinarith only [hγ2, ht, sq_nonneg (pdt α p)]
    nlinarith only [hc1s, hc2s, sq_nonneg ‖cpdt u p‖, sq_nonneg ‖cpdt (cpds u) p‖]
  have ht5 : ‖-(((-(μ * ((u p).re * (cpds u p).re + (u p).im * (cpds u p).im)) : ℝ) : ℂ) * u p +
      ((μ / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * cpds u p)‖ ^ 2 ≤ 8 * (1 + ‖cpds u p‖ ^ 2) := by
    rw [norm_neg]; refine (cnorm_sq_sum2 _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcs : ((u p).re * (cpds u p).re + (u p).im * (cpds u p).im) ^ 2 ≤ ‖u p‖ ^ 2 * ‖cpds u p‖ ^ 2 := by
      rw [cnorm_sq_eq, cnorm_sq_eq]; nlinarith only [sq_nonneg ((u p).re * (cpds u p).im - (u p).im * (cpds u p).re)]
    have hm1 : (-(μ * ((u p).re * (cpds u p).re + (u p).im * (cpds u p).im))) ^ 2 * ‖u p‖ ^ 2 ≤ ‖cpds u p‖ ^ 2 := by
      rw [neg_sq, mul_pow]
      have hμs : μ ^ 2 ≤ 1 := by nlinarith only [hμ0, hμ1]
      have h1 : μ ^ 2 * ((u p).re * (cpds u p).re + (u p).im * (cpds u p).im) ^ 2 ≤ ‖cpds u p‖ ^ 2 := by
        nlinarith only [hμs, hcs, hU2, sq_nonneg ‖cpds u p‖, sq_nonneg ((u p).re * (cpds u p).re + (u p).im * (cpds u p).im)]
      exact (mul_le_of_le_one_right (by positivity) hU2).trans h1
    have hm2 : (μ / 2 * (1 - ‖u p‖ ^ 2)) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ μ / 2 * (1 - ‖u p‖ ^ 2) := mul_nonneg (by linarith only [hμ0]) (by linarith only [hU2])
      have h2 : μ / 2 * (1 - ‖u p‖ ^ 2) ≤ 1 := by nlinarith only [hμ0, hμ1, hU2, sq_nonneg ‖u p‖]
      nlinarith only [h1, h2]
    nlinarith only [hm1, hm2, sq_nonneg ‖cpds u p‖]
  linarith only [ht1, ht2, ht3, ht4, ht5]

private lemma bdy_contOn_snd {a b c d : ℝ} (hcd : c ≤ d) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun s => ∫ t in c..d, g (s, t)) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact continuousOn_of_dominated (μ := volume.restrict (Set.Ioc c d)) (bound := fun _ => M)
    (fun s hs => (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨hs, Set.Ioc_subset_Icc_self ht⟩).aestronglyMeasurable measurableSet_Ioc)
    (fun s hs => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hM (s, t) ⟨hs, Set.Ioc_subset_Icc_self ht⟩)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      hg.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs, Set.Ioc_subset_Icc_self ht⟩)

private lemma bdy_hw_pde_and_cont {μ : ℝ} {u : ℝ × ℝ → ℂ} {α a : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ smTop u) (hα : ContDiff ℝ smTop α) (ha : ContDiff ℝ smTop a)
    (hα_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, 15 / 16 ≤ α p ∧ α p ≤ 17 / 16)
    (hcomm_u : ∀ p, cpds (cpdt u) p = cpdt (cpds u) p)
    (hpde : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
      let γ := (α p)⁻¹; let γ_s := -γ ^ 2 * pds α p;
      (γ ^ 2 : ℂ) * cpds (cpds u) p + cpdt (cpdt u) p =
        -((γ * γ_s : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
        2 * Complex.I * ((γ ^ 2 * a p : ℝ) : ℂ) * cpds u p +
        (Complex.I * ((γ ^ 2 * pds a p : ℝ) : ℂ) + ((γ ^ 2 * a p ^ 2 : ℝ) : ℂ)) * u p -
        ((γ * pdt α p : ℝ) : ℂ) * cpdt u p -
        ((μ / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p) :
    let γ0 : ℝ × ℝ → ℝ := fun p => (α p)⁻¹
    let γ0s : ℝ × ℝ → ℝ := fun p => -(γ0 p ^ 2) * pds α p
    let F0 : ℝ × ℝ → ℂ := fun p =>
      -((γ0 p * γ0s p : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
      2 * Complex.I * ((γ0 p ^ 2 * a p : ℝ) : ℂ) * cpds u p +
      (Complex.I * ((γ0 p ^ 2 * pds a p : ℝ) : ℂ) + ((γ0 p ^ 2 * a p ^ 2 : ℝ) : ℂ)) * u p -
      ((γ0 p * pdt α p : ℝ) : ℂ) * cpdt u p -
      ((μ / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p
    (∀ p ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10,
      ((γ0 p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p =
        cpds F0 p - ((2 * γ0 p * γ0s p : ℝ) : ℂ) * cpds (cpds u) p) ∧
    ContinuousOn (fun p => ‖cpds F0 p‖ ^ 2) (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10) := by
  intro γ0 γ0s F0
  constructor
  · intro p hp
    have hp1 : p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11 :=
      ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
    have hs' : p.1 ∈ Set.Ioo (-3 : ℝ) 3 := ⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩
    have hev : (fun r => ((γ0 (r, p.2) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (r, p.2) + cpdt (cpdt u) (r, p.2)) =ᶠ[𝓝 p.1]
        fun r => F0 (r, p.2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs') fun r hr => by
        simpa [γ0, γ0s, F0] using hpde (r, p.2) ⟨Set.Ioo_subset_Icc_self hr, hp1.2⟩
    have hγ0_d : HasDerivAt (fun r => γ0 (r, p.2)) (γ0s p) p.1 := by
      refine ((hasDerivAt_s_real hα p.1 p.2).inv (by have := (hα_bd p hp1).1; change α (p.1, p.2) ≠ 0; linarith only [this])).congr_deriv ?_
      dsimp [γ0s, γ0]; ring
    have hγ2_d := (hγ0_d.pow 2).ofReal_comp
    have huss_d := hasDerivAt_s_cplx (cpds_cd (cpds_cd hu)) p.1 p.2
    have hutt_d : HasDerivAt (fun r => cpdt (cpdt u) (r, p.2)) (cpdt (cpdt (cpds u)) p) p.1 := by
      refine (hasDerivAt_s_cplx (cpdt_cd (cpdt_cd hu)) p.1 p.2).congr_deriv ?_
      have hcm1 : cpds (cpdt (cpdt u)) p = cpdt (cpds (cpdt u)) p := by
        apply Complex.ext
        · rw [cpds_re (cpdt_cd (cpdt_cd hu)), cpdt_re (cpds_cd (cpdt_cd hu)),
              show (fun r => (cpdt (cpdt u) r).re) = pdt (fun r => (cpdt u r).re) from funext (cpdt_re (cpdt_cd hu)),
              show (fun r => (cpds (cpdt u) r).re) = pds (fun r => (cpdt u r).re) from funext (cpds_re (cpdt_cd hu))]
          exact pds_pdt_comm (Complex.reCLM.contDiff.comp (cpdt_cd hu)) p
        · rw [cpds_im (cpdt_cd (cpdt_cd hu)), cpdt_im (cpds_cd (cpdt_cd hu)),
              show (fun r => (cpdt (cpdt u) r).im) = pdt (fun r => (cpdt u r).im) from funext (cpdt_im (cpdt_cd hu)),
              show (fun r => (cpds (cpdt u) r).im) = pds (fun r => (cpdt u r).im) from funext (cpds_im (cpdt_cd hu))]
          exact pds_pdt_comm (Complex.imCLM.contDiff.comp (cpdt_cd hu)) p
      rw [hcm1, show cpds (cpdt u) = cpdt (cpds u) from funext hcomm_u]
    have hdeq : deriv (fun r => ((γ0 (r, p.2) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (r, p.2) + cpdt (cpdt u) (r, p.2)) p.1 = cpds F0 p := hev.deriv_eq
    have hmul_d : HasDerivAt (fun r => ((γ0 (r, p.2) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (r, p.2))
        (((2 * γ0 p ^ 1 * γ0s p : ℝ) : ℂ) * cpds (cpds u) p + ((γ0 p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p) p.1 :=
      hγ2_d.mul huss_d
    have hLd : deriv (fun r => ((γ0 (r, p.2) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (r, p.2) + cpdt (cpdt u) (r, p.2)) p.1 =
        ((2 * γ0 p * γ0s p : ℝ) : ℂ) * cpds (cpds u) p + ((γ0 p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p +
          cpdt (cpdt (cpds u)) p := by
      have hsum_d := (hmul_d.add hutt_d).deriv
      change deriv (fun r => ((γ0 (r, p.2) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (r, p.2) + cpdt (cpdt u) (r, p.2)) p.1 = _ at hsum_d
      rw [hsum_d, pow_one]
    rw [hLd] at hdeq
    linear_combination hdeq
  · have hcd_at : ∀ p : ℝ × ℝ, α p ≠ 0 → ContDiffAt ℝ smTop F0 p := fun p hαp => by
      have hg0 : ContDiffAt ℝ smTop γ0 p := hα.contDiffAt.inv hαp
      have hgs0 : ContDiffAt ℝ smTop γ0s p := (hg0.pow 2).neg.mul (pds_cd hα).contDiffAt
      have hc0 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffAt ℝ smTop f p → ContDiffAt ℝ smTop (fun q => (f q : ℂ)) p :=
        fun hf => Complex.ofRealCLM.contDiff.contDiffAt.comp p hf
      have hns : ContDiffAt ℝ smTop (fun q => ‖u q‖ ^ 2) p := by
        rw [show (fun q => ‖u q‖ ^ 2) = fun q => (u q).re ^ 2 + (u q).im ^ 2 from funext fun q => cnorm_sq_eq _]
        exact ((Complex.reCLM.contDiff.comp hu).contDiffAt.pow 2).add ((Complex.imCLM.contDiff.comp hu).contDiffAt.pow 2)
      have t1 : ContDiffAt ℝ smTop (fun q => -((γ0 q * γ0s q : ℝ) : ℂ) * (cpds u q - Complex.I * (a q : ℂ) * u q)) p :=
        (hc0 (hg0.mul hgs0)).neg.mul ((cpds_cd hu).contDiffAt.sub ((contDiffAt_const.mul (hc0 ha.contDiffAt)).mul hu.contDiffAt))
      have t2 : ContDiffAt ℝ smTop (fun q => 2 * Complex.I * ((γ0 q ^ 2 * a q : ℝ) : ℂ) * cpds u q) p :=
        (contDiffAt_const.mul (hc0 ((hg0.pow 2).mul ha.contDiffAt))).mul (cpds_cd hu).contDiffAt
      have t3 : ContDiffAt ℝ smTop (fun q => (Complex.I * ((γ0 q ^ 2 * pds a q : ℝ) : ℂ) + ((γ0 q ^ 2 * a q ^ 2 : ℝ) : ℂ)) * u q) p :=
        ((contDiffAt_const.mul (hc0 ((hg0.pow 2).mul (pds_cd ha).contDiffAt))).add (hc0 ((hg0.pow 2).mul (ha.contDiffAt.pow 2)))).mul hu.contDiffAt
      have t4 : ContDiffAt ℝ smTop (fun q => ((γ0 q * pdt α q : ℝ) : ℂ) * cpdt u q) p :=
        (hc0 (hg0.mul (pdt_cd hα).contDiffAt)).mul (cpdt_cd hu).contDiffAt
      have t5 : ContDiffAt ℝ smTop (fun q => ((μ / 2 * (1 - ‖u q‖ ^ 2) : ℝ) : ℂ) * u q) p :=
        (hc0 (contDiffAt_const.mul (contDiffAt_const.sub hns))).mul hu.contDiffAt
      exact (((t1.add t2).add t3).sub t4).sub t5
    have hf_c : ContinuousOn (cpds F0) (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10) := fun p hp => by
      have hp1 : p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11 :=
        ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
      have hαp : α p ≠ 0 := by linarith only [(hα_bd p hp1).1]
      have hmem : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ smTop F0 q :=
        (hα.continuous.continuousAt.eventually (isOpen_ne.mem_nhds hαp)).mono hcd_at
      exact (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p
        ((hcd_at p hαp).fderiv_right (by change smTop + 1 ≤ smTop; rfl))).congr_of_eventuallyEq
        (hmem.mono fun q hq => by
          simpa only [cpds, Function.comp_def, id_eq, ContinuousLinearMap.apply_apply] using
            ((hq.differentiableAt smTop_ne_zero).hasFDerivAt.comp_hasDerivAt q.1
              ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv)).continuousAt.continuousWithinAt
    exact hf_c.norm.pow 2

private lemma bdy_hQ2_dF {C₁ C_H2 L4s C_as2 C_as4 C_ass2 A_max : ℝ} {u : ℝ × ℝ → ℂ} {a : ℝ × ℝ → ℝ} {F0 : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ smTop u) (ha : ContDiff ℝ smTop a)
    (hF0_cont : ContinuousOn (fun p => ‖cpds F0 p‖ ^ 2) (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10))
    (hL2_s_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds u (s, t)‖ ^ 2 ≤ C₁)
    (hL2_t_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt u (s, t)‖ ^ 2 ≤ C₁)
    (hL2_ss_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2 ≤ C_H2)
    (hL2_st_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt (cpds u) (s, t)‖ ^ 2 ≤ C_H2)
    (hL4_s : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds u (s, t)‖ ^ 4 ≤ L4s)
    (has_L2_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds a (s, t) ^ 2 ≤ C_as2)
    (has_L4 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds a (s, t) ^ 4 ≤ C_as4)
    (hass_L2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds (pds a) (s, t) ^ 2 ≤ C_ass2)
    (hcpds_F0_bd : ∀ p ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10, ‖cpds F0 p‖ ^ 2 ≤ 5 * (
      (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
      (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
      (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
        256 * (pds a p ^ 2 + A_max ^ 4)) +
      (72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) +
      (8 * (1 + ‖cpds u p‖ ^ 2)))) :
    ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2 ≤
      5 * ((512 * (C₁ + A_max ^ 2 * 40) + 512 * (C_H2 + 2 * C_as2 + 2 * A_max ^ 2 * C₁) + 3200 * (C₁ + A_max ^ 2 * 40)) +
        (128 * (C_as4 + L4s + A_max ^ 2 * C_H2) + 1024 * A_max ^ 2 * C₁) +
        (64 * (C_ass2 + C_as4 + L4s + A_max ^ 2 * C_as2 + A_max ^ 4 * C₁) + 256 * (C_as2 + A_max ^ 4 * 40)) +
        (72 * (C₁ + C_H2)) + (8 * (40 + C₁))) := by
  have hc_us : Continuous (fun p => ‖cpds u p‖ ^ 2) := (cpds_cd hu).continuous.norm.pow 2
  have hc_ut : Continuous (fun p => ‖cpdt u p‖ ^ 2) := (cpdt_cd hu).continuous.norm.pow 2
  have hc_uss : Continuous (fun p => ‖cpds (cpds u) p‖ ^ 2) := (cpds_cd (cpds_cd hu)).continuous.norm.pow 2
  have hc_ust : Continuous (fun p => ‖cpdt (cpds u) p‖ ^ 2) := (cpdt_cd (cpds_cd hu)).continuous.norm.pow 2
  have hc_as : Continuous (fun p => pds a p ^ 2) := (pds_cd ha).continuous.pow 2
  have hc_ass : Continuous (fun p => pds (pds a) p ^ 2) := (pds_cd (pds_cd ha)).continuous.pow 2
  have hc_as4 : Continuous (fun p => pds a p ^ 4) := (pds_cd ha).continuous.pow 4
  have hc_us4 : Continuous (fun p => ‖cpds u p‖ ^ 4) := (cpds_cd hu).continuous.norm.pow 4
  have h1c : Continuous (fun p => 512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) + 3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) :=
    (((hc_us.add continuous_const).const_mul _).add (((hc_uss.add (hc_as.const_mul _)).add (hc_us.const_mul _)).const_mul _)).add ((hc_us.add continuous_const).const_mul _)
  have h2c : Continuous (fun p => 128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) :=
    (((hc_as4.add hc_us4).add (hc_uss.const_mul _)).const_mul _).add (hc_us.const_mul _)
  have h3c : Continuous (fun p => 64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) + 256 * (pds a p ^ 2 + A_max ^ 4)) :=
    (((((hc_ass.add hc_as4).add hc_us4).add (hc_as.const_mul _)).add (hc_us.const_mul _)).const_mul _).add ((hc_as.add continuous_const).const_mul _)
  have h4c : Continuous (fun p => 72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) := (hc_ut.add hc_ust).const_mul _
  have h5c : Continuous (fun p => 8 * (1 + ‖cpds u p‖ ^ 2)) := (continuous_const.add hc_us).const_mul _
  let I : (ℝ × ℝ → ℝ) → ℝ := fun f => ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, f (s, t)
  have hI_add : ∀ {f g : ℝ × ℝ → ℝ}, Continuous f → Continuous g → I (fun p => f p + g p) = I f + I g := fun {f g} hf hg => by
    dsimp only [I]
    have hin : ∀ s, ∫ t in (0 : ℝ)..10, (f (s, t) + g (s, t)) =
        (∫ t in (0 : ℝ)..10, f (s, t)) + ∫ t in (0 : ℝ)..10, g (s, t) := fun s =>
      intervalIntegral.integral_add (μ := volume)
        ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 10)
        ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 10)
    simp_rw [hin]
    exact intervalIntegral.integral_add (μ := volume)
      ((cont_slice_int (by norm_num) hf).intervalIntegrable (-2) 2)
      ((cont_slice_int (by norm_num) hg).intervalIntegrable (-2) 2)
  have hI_cmul : ∀ (c : ℝ) {f : ℝ × ℝ → ℝ}, I (fun p => c * f p) = c * I f := fun c {f} => by
    dsimp only [I]
    have hin : ∀ s, ∫ t in (0 : ℝ)..10, c * f (s, t) = c * ∫ t in (0 : ℝ)..10, f (s, t) := fun s =>
      intervalIntegral.integral_const_mul (μ := volume) c (fun t => f (s, t))
    simp_rw [hin]
    exact intervalIntegral.integral_const_mul (μ := volume) c _
  have hI_const : ∀ (c : ℝ), I (fun _ => c) = 40 * c := fun c => by
    dsimp only [I]; rw [dbl_const]; ring
  have hGr_c : Continuous (fun p => 5 * (
      (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
      (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
      (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
        256 * (pds a p ^ 2 + A_max ^ 4)) +
      (72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) +
      (8 * (1 + ‖cpds u p‖ ^ 2)))) := (((h1c.add h2c).add h3c).add h4c).add h5c |>.const_mul 5
  have hm : I (fun p => ‖cpds F0 p‖ ^ 2) ≤
      I (fun p => 5 * (
        (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
          3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
        (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
          256 * (pds a p ^ 2 + A_max ^ 4)) +
        (72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) +
        (8 * (1 + ‖cpds u p‖ ^ 2)))) :=
    intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-2 : ℝ) ≤ 2)
      ((bdy_contOn_snd (by norm_num : (0 : ℝ) ≤ 10) hF0_cont).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      ((cont_slice_int (by norm_num) hGr_c).intervalIntegrable (-2) 2)
      fun s hs => intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 10)
        ((hF0_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
        ((hGr_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 10)
        fun t ht => hcpds_F0_bd (s, t) ⟨hs, ht⟩
  have h1_bd : I (fun p => 512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) + 3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) ≤
      512 * (C₁ + 40 * A_max ^ 2) + 512 * (C_H2 + 2 * C_as2 + 2 * A_max ^ 2 * C₁) + 3200 * (C₁ + 40 * A_max ^ 2) := by
    rw [hI_add (f := fun p => 512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2)) (g := fun p => 3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2))
          (((hc_us.add continuous_const).const_mul _).add (((hc_uss.add (hc_as.const_mul _)).add (hc_us.const_mul _)).const_mul _)) ((hc_us.add continuous_const).const_mul _),
        hI_add (f := fun p => 512 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) (g := fun p => 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2))
          ((hc_us.add continuous_const).const_mul _) (((hc_uss.add (hc_as.const_mul _)).add (hc_us.const_mul _)).const_mul _),
        hI_cmul 512 (f := fun p => ‖cpds u p‖ ^ 2 + A_max ^ 2),
        hI_cmul 512 (f := fun p => ‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2),
        hI_cmul 3200 (f := fun p => ‖cpds u p‖ ^ 2 + A_max ^ 2),
        hI_add (f := fun p => ‖cpds u p‖ ^ 2) (g := fun _ => A_max ^ 2) hc_us continuous_const,
        hI_add (f := fun p => ‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2) (g := fun p => 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) (hc_uss.add (hc_as.const_mul _)) (hc_us.const_mul _),
        hI_add (f := fun p => ‖cpds (cpds u) p‖ ^ 2) (g := fun p => 2 * pds a p ^ 2) hc_uss (hc_as.const_mul _),
        hI_cmul 2 (f := fun p => pds a p ^ 2),
        hI_cmul (2 * A_max ^ 2) (f := fun p => ‖cpds u p‖ ^ 2), hI_const]
    nlinarith only [hL2_s_Q2, hL2_ss_Q2, has_L2_Q2, sq_nonneg A_max]
  have h2_bd : I (fun p => 128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) ≤
      128 * (C_as4 + L4s + A_max ^ 2 * C_H2) + 1024 * A_max ^ 2 * C₁ := by
    rw [hI_add (f := fun p => 128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2)) (g := fun p => 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2)
          (((hc_as4.add hc_us4).add (hc_uss.const_mul _)).const_mul _) (hc_us.const_mul _),
        hI_cmul 128 (f := fun p => pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2),
        hI_cmul (1024 * A_max ^ 2) (f := fun p => ‖cpds u p‖ ^ 2),
        hI_add (f := fun p => pds a p ^ 4 + ‖cpds u p‖ ^ 4) (g := fun p => A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) (hc_as4.add hc_us4) (hc_uss.const_mul _),
        hI_add (f := fun p => pds a p ^ 4) (g := fun p => ‖cpds u p‖ ^ 4) hc_as4 hc_us4,
        hI_cmul (A_max ^ 2) (f := fun p => ‖cpds (cpds u) p‖ ^ 2)]
    nlinarith only [has_L4, hL4_s, hL2_ss_Q2, hL2_s_Q2, sq_nonneg A_max]
  have h3_bd : I (fun p => 64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) + 256 * (pds a p ^ 2 + A_max ^ 4)) ≤
      64 * (C_ass2 + C_as4 + L4s + A_max ^ 2 * C_as2 + A_max ^ 4 * C₁) + 256 * (C_as2 + 40 * A_max ^ 4) := by
    rw [hI_add (f := fun p => 64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2)) (g := fun p => 256 * (pds a p ^ 2 + A_max ^ 4))
          (((((hc_ass.add hc_as4).add hc_us4).add (hc_as.const_mul _)).add (hc_us.const_mul _)).const_mul _) ((hc_as.add continuous_const).const_mul _),
        hI_cmul 64 (f := fun p => pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2),
        hI_cmul 256 (f := fun p => pds a p ^ 2 + A_max ^ 4),
        hI_add (f := fun p => pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2) (g := fun p => A_max ^ 4 * ‖cpds u p‖ ^ 2)
          ((((hc_ass.add hc_as4).add hc_us4).add (hc_as.const_mul _))) (hc_us.const_mul _),
        hI_add (f := fun p => pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4) (g := fun p => A_max ^ 2 * pds a p ^ 2)
          (((hc_ass.add hc_as4).add hc_us4)) (hc_as.const_mul _),
        hI_add (f := fun p => pds (pds a) p ^ 2 + pds a p ^ 4) (g := fun p => ‖cpds u p‖ ^ 4) (hc_ass.add hc_as4) hc_us4,
        hI_add (f := fun p => pds (pds a) p ^ 2) (g := fun p => pds a p ^ 4) hc_ass hc_as4,
        hI_add (f := fun p => pds a p ^ 2) (g := fun _ => A_max ^ 4) hc_as continuous_const,
        hI_cmul (A_max ^ 4) (f := fun p => ‖cpds u p‖ ^ 2),
        hI_cmul (A_max ^ 2) (f := fun p => pds a p ^ 2), hI_const]
    nlinarith only [hass_L2, has_L4, hL4_s, has_L2_Q2, hL2_s_Q2, sq_nonneg A_max, sq_nonneg (A_max ^ 2)]
  have h4_bd : I (fun p => 72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) ≤ 72 * (C₁ + C_H2) := by
    rw [hI_cmul 72 (f := fun p => ‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2),
        hI_add (f := fun p => ‖cpdt u p‖ ^ 2) (g := fun p => ‖cpdt (cpds u) p‖ ^ 2) hc_ut hc_ust]
    linarith only [hL2_t_Q2, hL2_st_Q2]
  have h5_bd : I (fun p => 8 * (1 + ‖cpds u p‖ ^ 2)) ≤ 8 * (40 + C₁) := by
    rw [hI_cmul 8 (f := fun p => 1 + ‖cpds u p‖ ^ 2),
        hI_add (f := fun _ => (1 : ℝ)) (g := fun p => ‖cpds u p‖ ^ 2) continuous_const hc_us, hI_const]
    linarith only [hL2_s_Q2]
  refine hm.trans ?_
  rw [hI_cmul 5 (f := fun p =>
        (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
          3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
        (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
          256 * (pds a p ^ 2 + A_max ^ 4)) +
        (72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) +
        (8 * (1 + ‖cpds u p‖ ^ 2))),
      hI_add (f := fun p =>
        (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
          3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
        (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
          256 * (pds a p ^ 2 + A_max ^ 4)) +
        (72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)))
        (g := fun p => 8 * (1 + ‖cpds u p‖ ^ 2)) (((h1c.add h2c).add h3c).add h4c) h5c,
      hI_add (f := fun p =>
        (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
          3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
        (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
          256 * (pds a p ^ 2 + A_max ^ 4)))
        (g := fun p => 72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) ((h1c.add h2c).add h3c) h4c,
      hI_add (f := fun p =>
        (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
          3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
        (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2))
        (g := fun p => 64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
          256 * (pds a p ^ 2 + A_max ^ 4)) (h1c.add h2c) h3c,
      hI_add (f := fun p => 512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
          3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2))
        (g := fun p => 128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) h1c h2c]
  linarith only [h1_bd, h2_bd, h3_bd, h4_bd, h5_bd]

private lemma bdy_hsobo_c {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ smTop v) {B0 Bx By Bxy : ℝ}
    (h0 : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖v (s, t)‖ ^ 2 ≤ B0)
    (hx : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpds v (s, t)‖ ^ 2 ≤ Bx)
    (hy : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt v (s, t)‖ ^ 2 ≤ By)
    (hxy : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt (cpds v) (s, t)‖ ^ 2 ≤ Bxy)
    (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 9) :
    ‖v (s, t)‖ ^ 2 ≤ 4 * B0 + 2 * By + 2 * Bx + Bxy := by
  have h1 : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ smTop g →
      g (s, t) ^ 2 ≤
        4 * (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, g (u, w) ^ 2) +
        2 * (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, pdt g (u, w) ^ 2) +
        2 * (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, pds g (u, w) ^ 2) +
        (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, pdt (pds g) (u, w) ^ 2) := fun {g} hg =>
    rect_sobolev_linf (a := -1) (b := 1) (c := 0) (d := 9) (by norm_num) (by norm_num)
      hg.continuous.continuousOn (pds_cd hg).continuous.continuousOn (pdt_cd hg).continuous.continuousOn (pdt_cd (pds_cd hg)).continuous.continuousOn
      (fun x _ y _ => ((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).congr_deriv
        (((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv.symm))
      (fun x _ y _ => ((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).congr_deriv
        (((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv.symm))
      (fun x _ y _ => (((pds_cd hg).differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).congr_deriv
        ((((pds_cd hg).differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv.symm))
      s hs t ht
  have hre := h1 (Complex.reCLM.contDiff.comp hv)
  have him := h1 (Complex.imCLM.contDiff.comp hv)
  have hsr : ∀ p, pds (fun q => (v q).re) p = (cpds v p).re := fun p => (cpds_re hv p).symm
  have hsi : ∀ p, pds (fun q => (v q).im) p = (cpds v p).im := fun p => (cpds_im hv p).symm
  have htr : ∀ p, pdt (fun q => (v q).re) p = (cpdt v p).re := fun p => (cpdt_re hv p).symm
  have hti : ∀ p, pdt (fun q => (v q).im) p = (cpdt v p).im := fun p => (cpdt_im hv p).symm
  have hstr : ∀ p, pdt (pds (fun q => (v q).re)) p = (cpdt (cpds v) p).re := fun p => by
    rw [show pds (fun q => (v q).re) = fun q => (cpds v q).re from funext hsr]; exact (cpdt_re (cpds_cd hv) p).symm
  have hsti : ∀ p, pdt (pds (fun q => (v q).im)) p = (cpdt (cpds v) p).im := fun p => by
    rw [show pds (fun q => (v q).im) = fun q => (cpds v q).im from funext hsi]; exact (cpdt_im (cpds_cd hv) p).symm
  dsimp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  simp_rw [hsr, htr, hstr] at hre; simp_rw [hsi, hti, hsti] at him
  have hsum0 : (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (v (u, w)).re ^ 2) + (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (v (u, w)).im ^ 2) =
      ∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, ‖v (u, w)‖ ^ 2 := by
    rw [← dbl_add (by norm_num) (f := fun p => (v p).re ^ 2) (g := fun p => (v p).im ^ 2)
          ((Complex.reCLM.contDiff.comp hv).continuous.pow 2) ((Complex.imCLM.contDiff.comp hv).continuous.pow 2)]
    simp_rw [← cnorm_sq_eq]
  have hsumx : (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (cpds v (u, w)).re ^ 2) + (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (cpds v (u, w)).im ^ 2) =
      ∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, ‖cpds v (u, w)‖ ^ 2 := by
    rw [← dbl_add (by norm_num) (f := fun p => (cpds v p).re ^ 2) (g := fun p => (cpds v p).im ^ 2)
          ((Complex.reCLM.contDiff.comp (cpds_cd hv)).continuous.pow 2) ((Complex.imCLM.contDiff.comp (cpds_cd hv)).continuous.pow 2)]
    simp_rw [← cnorm_sq_eq]
  have hsumy : (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (cpdt v (u, w)).re ^ 2) + (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (cpdt v (u, w)).im ^ 2) =
      ∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, ‖cpdt v (u, w)‖ ^ 2 := by
    rw [← dbl_add (by norm_num) (f := fun p => (cpdt v p).re ^ 2) (g := fun p => (cpdt v p).im ^ 2)
          ((Complex.reCLM.contDiff.comp (cpdt_cd hv)).continuous.pow 2) ((Complex.imCLM.contDiff.comp (cpdt_cd hv)).continuous.pow 2)]
    simp_rw [← cnorm_sq_eq]
  have hsumxy : (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (cpdt (cpds v) (u, w)).re ^ 2) + (∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, (cpdt (cpds v) (u, w)).im ^ 2) =
      ∫ u in (-1 : ℝ)..1, ∫ w in (0 : ℝ)..9, ‖cpdt (cpds v) (u, w)‖ ^ 2 := by
    rw [← dbl_add (by norm_num) (f := fun p => (cpdt (cpds v) p).re ^ 2) (g := fun p => (cpdt (cpds v) p).im ^ 2)
          ((Complex.reCLM.contDiff.comp (cpdt_cd (cpds_cd hv))).continuous.pow 2) ((Complex.imCLM.contDiff.comp (cpdt_cd (cpds_cd hv))).continuous.pow 2)]
    simp_rw [← cnorm_sq_eq]
  rw [cnorm_sq_eq]; linarith only [hre, him, hsum0, hsumx, hsumy, hsumxy, h0, hx, hy, hxy]

private lemma bdy_hQ2_w_rhs {C_dF C_H2 : ℝ} {u : ℝ × ℝ → ℂ} {α γg γ0s : ℝ × ℝ → ℝ} {F0 : ℝ × ℝ → ℂ}
    (hu : ContDiff ℝ smTop u) (hγg_c : Continuous γg)
    (hγ_eq : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, γg p = (α p)⁻¹)
    (hγ_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, γg p ^ 2 ≤ 2 ∧ γg p ^ 4 ≤ 4)
    (hαd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, |pds α p| ≤ 1)
    (hγ0s_eq : ∀ p, γ0s p = -((α p)⁻¹ ^ 2) * pds α p)
    (hw_pde : ∀ p ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10,
      ((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p =
        cpds F0 p - ((2 * γg p * γ0s p : ℝ) : ℂ) * cpds (cpds u) p)
    (hF0_cont : ContinuousOn (fun p => ‖cpds F0 p‖ ^ 2) (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10))
    (hQ2_dF : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2 ≤ C_dF)
    (hL2_ss_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2 ≤ C_H2) :
    ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10,
      ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t) + cpdt (cpdt (cpds u)) (s, t)‖ ^ 2 ≤
      2 * C_dF + 128 * C_H2 := by
  have hQ21 : Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10 ⊆ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11 :=
    fun p hp => ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
  have hpt : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 10,
      ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t) + cpdt (cpdt (cpds u)) (s, t)‖ ^ 2 ≤
        2 * ‖cpds F0 (s, t)‖ ^ 2 + 128 * ‖cpds (cpds u) (s, t)‖ ^ 2 := fun s hs t ht => by
    have hp : (s, t) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10 := ⟨hs, ht⟩
    have hp1 := hQ21 hp
    rw [hw_pde (s, t) hp, sub_eq_add_neg]
    refine (cnorm_sq_sum2 _ _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hγ2 : γg (s, t) ^ 2 ≤ 2 := (hγ_bd _ hp1).1
    have hγs2 : γ0s (s, t) ^ 2 ≤ 4 := by
      rw [hγ0s_eq (s, t), ← hγ_eq _ hp1, mul_pow, neg_sq,
        show (γg (s, t) ^ 2) ^ 2 = γg (s, t) ^ 4 by ring]
      have hs1 : pds α (s, t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hαd _ hp1) 2).trans_eq (by norm_num)
      nlinarith only [(hγ_bd _ hp1).2, hs1, sq_nonneg (pds α (s, t))]
    have hc : (2 * γg (s, t) * γ0s (s, t)) ^ 2 ≤ 64 := by
      rw [show (2 * γg (s, t) * γ0s (s, t)) ^ 2 = 4 * γg (s, t) ^ 2 * γ0s (s, t) ^ 2 by ring]
      nlinarith only [hγ2, hγs2, sq_nonneg (γ0s (s, t))]
    nlinarith only [hc, sq_nonneg ‖cpds (cpds u) (s, t)‖]
  have hLc : Continuous (fun p => ‖((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p‖ ^ 2) :=
    ((((Complex.ofRealCLM.continuous.comp (hγg_c.pow 2)).mul (cpds_cd (cpds_cd (cpds_cd hu))).continuous).add
      (cpdt_cd (cpdt_cd (cpds_cd hu))).continuous).norm.pow 2)
  have hRc_on : ContinuousOn (fun p => 2 * ‖cpds F0 p‖ ^ 2 + 128 * ‖cpds (cpds u) p‖ ^ 2) (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10) :=
    (hF0_cont.const_mul 2).add (((cpds_cd (cpds_cd hu)).continuous.norm.pow 2).const_mul 128).continuousOn
  have hle := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-2 : ℝ) ≤ 2)
    ((cont_slice_int (by norm_num) hLc).intervalIntegrable (-2) 2)
    ((bdy_contOn_snd (by norm_num : (0 : ℝ) ≤ 10) hRc_on).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    fun s hs => intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 10)
      ((hLc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 10)
      ((hRc_on.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      fun t ht => hpt s hs t ht
  have hsp : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, (2 * ‖cpds F0 (s, t)‖ ^ 2 + 128 * ‖cpds (cpds u) (s, t)‖ ^ 2) =
      2 * (∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2) +
      128 * (∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2) := by
    have hin : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∫ t in (0 : ℝ)..10, (2 * ‖cpds F0 (s, t)‖ ^ 2 + 128 * ‖cpds (cpds u) (s, t)‖ ^ 2) =
        2 * (∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2) + 128 * (∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2) := fun s hs => by
      rw [intervalIntegral.integral_add (μ := volume) (f := fun t => 2 * ‖cpds F0 (s, t)‖ ^ 2) (g := fun t => 128 * ‖cpds (cpds u) (s, t)‖ ^ 2)
            ((hF0_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩).intervalIntegrable_of_Icc (μ := volume) (by norm_num) |>.const_mul 2)
            ((((cpds_cd (cpds_cd hu)).continuous.norm.pow 2).const_mul 128).comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 10),
          intervalIntegral.integral_const_mul (μ := volume), intervalIntegral.integral_const_mul (μ := volume)]
    have h1_int : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2) volume (-2) 2 :=
      (bdy_contOn_snd (by norm_num : (0 : ℝ) ≤ 10) hF0_cont).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have h2_int : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2) volume (-2) 2 :=
      (cont_slice_int (by norm_num) ((cpds_cd (cpds_cd hu)).continuous.norm.pow 2)).intervalIntegrable (-2) 2
    rw [intervalIntegral.integral_congr (μ := volume) fun s hs => hin s (by rwa [Set.uIcc_of_le (by norm_num)] at hs),
        intervalIntegral.integral_add (μ := volume) (f := fun s => 2 * ∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2)
          (g := fun s => 128 * ∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2)
          (h1_int.const_mul 2) (h2_int.const_mul 128),
        intervalIntegral.integral_const_mul (μ := volume) 2 (fun s => ∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2),
        intervalIntegral.integral_const_mul (μ := volume) 128 (fun s => ∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2)]
  linarith only [hle, hsp, hQ2_dF, hL2_ss_Q2]

private lemma bdy_hF_bd {C₁ C_as1 A_max μ : ℝ} {u : ℝ × ℝ → ℂ} {α a γg : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ smTop u) (ha : ContDiff ℝ smTop a) (hγg_c : Continuous γg)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hub : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, ‖u p‖ ≤ 1)
    (hαd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, |pds α p| ≤ 1 ∧ |pdt α p| ≤ 1)
    (ha_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, |a p| ≤ A_max)
    (hγ_eq : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, γg p = (α p)⁻¹)
    (hγ_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, γg p ^ 2 ≤ 2 ∧ γg p ^ 4 ≤ 4)
    (hpde : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11,
      let γ := (α p)⁻¹; let γ_s := -γ ^ 2 * pds α p;
      (γ ^ 2 : ℂ) * cpds (cpds u) p + cpdt (cpdt u) p =
        -((γ * γ_s : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
        2 * Complex.I * ((γ ^ 2 * a p : ℝ) : ℂ) * cpds u p +
        (Complex.I * ((γ ^ 2 * pds a p : ℝ) : ℂ) + ((γ ^ 2 * a p ^ 2 : ℝ) : ℂ)) * u p -
        ((γ * pdt α p : ℝ) : ℂ) * cpdt u p -
        ((μ / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p)
    (hH1 : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, (‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2) ≤ C₁)
    (has_L2 : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, pds a (s, t) ^ 2 ≤ C_as1) :
    ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11,
      ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (s, t) + cpdt (cpdt u) (s, t)‖ ^ 2 ≤
      5 * (128 * (C₁ + 66 * A_max ^ 2) + 64 * A_max ^ 2 * C₁ + 32 * C_as1 + 32 * 66 * A_max ^ 4 + 4 * C₁ + 66) := by
  let Q1 := Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11
  have hF_pt : ∀ s ∈ Set.Icc (-3 : ℝ) 3, ∀ t ∈ Set.Icc (0 : ℝ) 11,
      ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (s, t) + cpdt (cpdt u) (s, t)‖ ^ 2 ≤
      5 * (128 * (‖cpds u (s, t)‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u (s, t)‖ ^ 2 +
        32 * pds a (s, t) ^ 2 + 32 * A_max ^ 4 + 4 * ‖cpdt u (s, t)‖ ^ 2 + 1) := fun s hs t ht => by
    have hp : (s, t) ∈ Q1 := ⟨hs, ht⟩
    obtain ⟨hγ2, hγ4⟩ := hγ_bd (s, t) hp
    have hge := hγ_eq (s, t) hp
    rw [hge, Complex.ofReal_pow, hpde (s, t) hp]
    have hA := ha_bd (s, t) hp
    have hAsq : a (s, t) ^ 2 ≤ A_max ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
    have hAp4 : a (s, t) ^ 4 ≤ A_max ^ 4 := by nlinarith only [hAsq, sq_nonneg (a (s, t)), sq_nonneg A_max]
    have hU2 : ‖u (s, t)‖ ^ 2 ≤ 1 := by nlinarith only [(hub _ hp), norm_nonneg (u (s, t))]
    have hαs2 : pds α (s, t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hαd _ hp).1 2).trans_eq (by norm_num)
    have hαt2 : pdt α (s, t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hαd _ hp).2 2).trans_eq (by norm_num)
    rw [← hge]
    have hs5 := cnorm_sq_sum5
      (-(((γg (s, t) * (-(γg (s, t) ^ 2) * pds α (s, t)) : ℝ) : ℂ) * (cpds u (s, t) - Complex.I * (a (s, t) : ℂ) * u (s, t))))
      (2 * Complex.I * ((γg (s, t) ^ 2 * a (s, t) : ℝ) : ℂ) * cpds u (s, t))
      ((Complex.I * ((γg (s, t) ^ 2 * pds a (s, t) : ℝ) : ℂ) + ((γg (s, t) ^ 2 * a (s, t) ^ 2 : ℝ) : ℂ)) * u (s, t))
      (-(((γg (s, t) * pdt α (s, t) : ℝ) : ℂ) * cpdt u (s, t)))
      (-((((μ / 2 * (1 - ‖u (s, t)‖ ^ 2) : ℝ) : ℂ) * u (s, t))))
    have heq_f : -((γg (s, t) * (-(γg (s, t) ^ 2) * pds α (s, t)) : ℝ) : ℂ) * (cpds u (s, t) - Complex.I * (a (s, t) : ℂ) * u (s, t)) +
        2 * Complex.I * ((γg (s, t) ^ 2 * a (s, t) : ℝ) : ℂ) * cpds u (s, t) +
        (Complex.I * ((γg (s, t) ^ 2 * pds a (s, t) : ℝ) : ℂ) + ((γg (s, t) ^ 2 * a (s, t) ^ 2 : ℝ) : ℂ)) * u (s, t) -
        ((γg (s, t) * pdt α (s, t) : ℝ) : ℂ) * cpdt u (s, t) -
        ((μ / 2 * (1 - ‖u (s, t)‖ ^ 2) : ℝ) : ℂ) * u (s, t) =
        -(((γg (s, t) * (-(γg (s, t) ^ 2) * pds α (s, t)) : ℝ) : ℂ) * (cpds u (s, t) - Complex.I * (a (s, t) : ℂ) * u (s, t))) +
        2 * Complex.I * ((γg (s, t) ^ 2 * a (s, t) : ℝ) : ℂ) * cpds u (s, t) +
        (Complex.I * ((γg (s, t) ^ 2 * pds a (s, t) : ℝ) : ℂ) + ((γg (s, t) ^ 2 * a (s, t) ^ 2 : ℝ) : ℂ)) * u (s, t) +
        -(((γg (s, t) * pdt α (s, t) : ℝ) : ℂ) * cpdt u (s, t)) +
        -((((μ / 2 * (1 - ‖u (s, t)‖ ^ 2) : ℝ) : ℂ) * u (s, t))) := by ring
    rw [heq_f]; refine hs5.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have t1 : ‖-(((γg (s, t) * (-(γg (s, t) ^ 2) * pds α (s, t)) : ℝ) : ℂ) * (cpds u (s, t) - Complex.I * (a (s, t) : ℂ) * u (s, t)))‖ ^ 2 ≤
        128 * (‖cpds u (s, t)‖ ^ 2 + A_max ^ 2) := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hc : (γg (s, t) * (-(γg (s, t) ^ 2) * pds α (s, t))) ^ 2 ≤ 64 := by
        have : (γg (s, t) * (-(γg (s, t) ^ 2) * pds α (s, t))) ^ 2 = (γg (s, t) ^ 2 * γg (s, t) ^ 4) * pds α (s, t) ^ 2 := by ring
        rw [this]
        have h6 : γg (s, t) ^ 2 * γg (s, t) ^ 4 ≤ 8 :=
          (mul_le_mul hγ2 hγ4 (by positivity) (by norm_num)).trans_eq (by norm_num)
        exact (mul_le_mul h6 hαs2 (sq_nonneg _) (by norm_num)).trans (by norm_num)
      have hd : ‖cpds u (s, t) - Complex.I * (a (s, t) : ℂ) * u (s, t)‖ ^ 2 ≤ 2 * (‖cpds u (s, t)‖ ^ 2 + A_max ^ 2) := by
        have htri : ‖cpds u (s, t) - Complex.I * (a (s, t) : ℂ) * u (s, t)‖ ≤ ‖cpds u (s, t)‖ + |a (s, t)| := by
          calc _ ≤ ‖cpds u (s, t)‖ + ‖Complex.I * (a (s, t) : ℂ) * u (s, t)‖ := norm_sub_le _ _
            _ = ‖cpds u (s, t)‖ + |a (s, t)| * ‖u (s, t)‖ := by simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (hub _ hp))
        have hsq' := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hsq', sq_sum2 ‖cpds u (s, t)‖ |a (s, t)|, hAsq, sq_abs (a (s, t))]
      nlinarith only [hc, hd, sq_nonneg ‖cpds u (s, t)‖, sq_nonneg A_max]
    have t2 : ‖2 * Complex.I * ((γg (s, t) ^ 2 * a (s, t) : ℝ) : ℂ) * cpds u (s, t)‖ ^ 2 ≤ 64 * A_max ^ 2 * ‖cpds u (s, t)‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hga : (γg (s, t) ^ 2) ^ 2 * a (s, t) ^ 2 ≤ 4 * A_max ^ 2 :=
        mul_le_mul (by nlinarith only [hγ4]) hAsq (sq_nonneg _) (by norm_num)
      calc (2 : ℝ) ^ 2 * ((γg (s, t) ^ 2) ^ 2 * a (s, t) ^ 2) * ‖cpds u (s, t)‖ ^ 2
          ≤ 4 * (4 * A_max ^ 2) * ‖cpds u (s, t)‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hga]) (sq_nonneg _)
        _ ≤ 64 * A_max ^ 2 * ‖cpds u (s, t)‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg A_max]) (sq_nonneg _)
    have t3 : ‖(Complex.I * ((γg (s, t) ^ 2 * pds a (s, t) : ℝ) : ℂ) + ((γg (s, t) ^ 2 * a (s, t) ^ 2 : ℝ) : ℂ)) * u (s, t)‖ ^ 2 ≤
        32 * pds a (s, t) ^ 2 + 32 * A_max ^ 4 := by
      rw [norm_mul, mul_pow]
      have hre_im : ‖Complex.I * ((γg (s, t) ^ 2 * pds a (s, t) : ℝ) : ℂ) + ((γg (s, t) ^ 2 * a (s, t) ^ 2 : ℝ) : ℂ)‖ ^ 2 =
          γg (s, t) ^ 4 * pds a (s, t) ^ 2 + γg (s, t) ^ 4 * a (s, t) ^ 4 := by
        rw [cnorm_sq_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, mul_one, zero_mul, one_mul, sub_zero, add_zero, zero_add]
        ring
      rw [hre_im]
      have hle1 : (γg (s, t) ^ 4 * pds a (s, t) ^ 2 + γg (s, t) ^ 4 * a (s, t) ^ 4) * ‖u (s, t)‖ ^ 2 ≤
          γg (s, t) ^ 4 * pds a (s, t) ^ 2 + γg (s, t) ^ 4 * a (s, t) ^ 4 := mul_le_of_le_one_right (by positivity) hU2
      have h1 : γg (s, t) ^ 4 * pds a (s, t) ^ 2 ≤ 4 * pds a (s, t) ^ 2 := mul_le_mul_of_nonneg_right hγ4 (sq_nonneg _)
      have h2 : γg (s, t) ^ 4 * a (s, t) ^ 4 ≤ 4 * A_max ^ 4 := mul_le_mul hγ4 hAp4 (by positivity) (by norm_num)
      linarith only [hle1, h1, h2, sq_nonneg (pds a (s, t)), pow_nonneg (sq_nonneg A_max) 2]
    have t4 : ‖-(((γg (s, t) * pdt α (s, t) : ℝ) : ℂ) * cpdt u (s, t))‖ ^ 2 ≤ 4 * ‖cpdt u (s, t)‖ ^ 2 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      have h1 : γg (s, t) ^ 2 * pdt α (s, t) ^ 2 ≤ 2 :=
        (mul_le_mul hγ2 hαt2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
      calc γg (s, t) ^ 2 * pdt α (s, t) ^ 2 * ‖cpdt u (s, t)‖ ^ 2
          ≤ 2 * ‖cpdt u (s, t)‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ 4 * ‖cpdt u (s, t)‖ ^ 2 := by linarith only [sq_nonneg ‖cpdt u (s, t)‖]
    have t5 : ‖-((((μ / 2 * (1 - ‖u (s, t)‖ ^ 2) : ℝ) : ℂ) * u (s, t)))‖ ^ 2 ≤ 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hm1 : |μ / 2 * (1 - ‖u (s, t)‖ ^ 2)| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (by linarith only [hμ0]) (by linarith only [hU2]))]
        nlinarith only [hμ0, hμ1, hU2, sq_nonneg ‖u (s, t)‖]
      have hm2 : (μ / 2 * (1 - ‖u (s, t)‖ ^ 2)) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hm1 2).trans_eq (by norm_num)
      nlinarith only [hm2, hU2, sq_nonneg ‖u (s, t)‖]
    linarith only [t1, t2, t3, t4, t5, sq_nonneg ‖cpds u (s, t)‖, sq_nonneg ‖cpdt u (s, t)‖, sq_nonneg A_max, sq_nonneg (pds a (s, t))]
  have hc_us : Continuous (fun p => ‖cpds u p‖ ^ 2) := (cpds_cd hu).continuous.norm.pow 2
  have hc_ut : Continuous (fun p => ‖cpdt u p‖ ^ 2) := (cpdt_cd hu).continuous.norm.pow 2
  have hc_as : Continuous (fun p => pds a p ^ 2) := (pds_cd ha).continuous.pow 2
  have hF_rhs_c : Continuous (fun p =>
      5 * (128 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u p‖ ^ 2 +
        32 * pds a p ^ 2 + 32 * A_max ^ 4 + 4 * ‖cpdt u p‖ ^ 2 + 1)) := by
    have h1 : Continuous (fun p => 128 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) := (hc_us.add continuous_const).const_mul 128
    have h2 : Continuous (fun p => 64 * A_max ^ 2 * ‖cpds u p‖ ^ 2) := hc_us.const_mul (64 * A_max ^ 2)
    have h3 : Continuous (fun p => 32 * pds a p ^ 2 + 32 * A_max ^ 4) := (hc_as.const_mul 32).add continuous_const
    have h4 : Continuous (fun p => 4 * ‖cpdt u p‖ ^ 2 + 1) := (hc_ut.const_mul 4).add continuous_const
    exact (((h1.add h2).add h3).add h4).const_mul 5 |>.congr fun p => by dsimp only [Pi.add_apply]; ring
  have hFi := dbl_mono (by norm_num : (-3 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 11)
    (f := fun p => ‖((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds u) p + cpdt (cpdt u) p‖ ^ 2)
    (g := fun p => 5 * (128 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u p‖ ^ 2 +
        32 * pds a p ^ 2 + 32 * A_max ^ 4 + 4 * ‖cpdt u p‖ ^ 2 + 1))
    ((((Complex.ofRealCLM.continuous.comp (hγg_c.pow 2)).mul (cpds_cd (cpds_cd hu)).continuous).add (cpdt_cd (cpdt_cd hu)).continuous).norm.pow 2)
    hF_rhs_c hF_pt
  have hcs : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, ‖cpds u (s, t)‖ ^ 2 ≤ C₁ :=
    (dbl_mono (by norm_num) (by norm_num)
      (f := fun p => ‖cpds u p‖ ^ 2) (g := fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)
      ((cpds_cd hu).continuous.norm.pow 2)
      (((cpds_cd hu).continuous.norm.pow 2).add ((cpdt_cd hu).continuous.norm.pow 2))
      fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _)).trans hH1
  have hct : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, ‖cpdt u (s, t)‖ ^ 2 ≤ C₁ :=
    (dbl_mono (by norm_num) (by norm_num)
      (f := fun p => ‖cpdt u p‖ ^ 2) (g := fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)
      ((cpdt_cd hu).continuous.norm.pow 2)
      (((cpds_cd hu).continuous.norm.pow 2).add ((cpdt_cd hu).continuous.norm.pow 2))
      fun _ _ _ _ => le_add_of_nonneg_left (sq_nonneg _)).trans hH1
  rw [dbl_cmul (c := 5) (f := fun p => 128 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u p‖ ^ 2 + 32 * pds a p ^ 2 + 32 * A_max ^ 4 + 4 * ‖cpdt u p‖ ^ 2 + 1)] at hFi
  have heq_f : ∀ s t, 128 * (‖cpds u (s, t)‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u (s, t)‖ ^ 2 + 32 * pds a (s, t) ^ 2 + 32 * A_max ^ 4 + 4 * ‖cpdt u (s, t)‖ ^ 2 + 1 =
        (128 * (‖cpds u (s, t)‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u (s, t)‖ ^ 2 + 32 * pds a (s, t) ^ 2 + 32 * A_max ^ 4) + (4 * ‖cpdt u (s, t)‖ ^ 2 + 1) := fun _ _ => by ring
  have heq_f2 : ∀ s t, 128 * (‖cpds u (s, t)‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u (s, t)‖ ^ 2 + 32 * pds a (s, t) ^ 2 + 32 * A_max ^ 4 =
        (128 * (‖cpds u (s, t)‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u (s, t)‖ ^ 2) + (32 * pds a (s, t) ^ 2 + 32 * A_max ^ 4) := fun _ _ => by ring
  simp_rw [heq_f] at hFi
  rw [dbl_add (by norm_num)
        (f := fun p => 128 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u p‖ ^ 2 + 32 * pds a p ^ 2 + 32 * A_max ^ 4)
        (g := fun p => 4 * ‖cpdt u p‖ ^ 2 + 1)
        (((((hc_us.add continuous_const).const_mul 128).add (hc_us.const_mul (64 * A_max ^ 2))).add (hc_as.const_mul 32)).add continuous_const)
        ((hc_ut.const_mul 4).add continuous_const)] at hFi
  simp_rw [heq_f2] at hFi
  rw [dbl_add (by norm_num)
        (f := fun p => 128 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 64 * A_max ^ 2 * ‖cpds u p‖ ^ 2)
        (g := fun p => 32 * pds a p ^ 2 + 32 * A_max ^ 4)
        (((hc_us.add continuous_const).const_mul 128).add (hc_us.const_mul (64 * A_max ^ 2)))
        ((hc_as.const_mul 32).add continuous_const)] at hFi
  rw [dbl_add (by norm_num) (f := fun p => 128 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) (g := fun p => 64 * A_max ^ 2 * ‖cpds u p‖ ^ 2)
        ((hc_us.add continuous_const).const_mul 128) (hc_us.const_mul (64 * A_max ^ 2)),
      dbl_add (by norm_num) (f := fun p => 32 * pds a p ^ 2) (g := fun _ => 32 * A_max ^ 4)
        (hc_as.const_mul 32) continuous_const,
      dbl_add (by norm_num) (f := fun p => 4 * ‖cpdt u p‖ ^ 2) (g := fun _ => 1)
        (hc_ut.const_mul 4) continuous_const,
      dbl_cmul (c := 128) (f := fun p => ‖cpds u p‖ ^ 2 + A_max ^ 2),
      dbl_add (by norm_num) (f := fun p => ‖cpds u p‖ ^ 2) (g := fun _ => A_max ^ 2) hc_us continuous_const,
      dbl_cmul (c := 64 * A_max ^ 2) (f := fun p => ‖cpds u p‖ ^ 2),
      dbl_cmul (c := 32) (f := fun p => pds a p ^ 2),
      dbl_cmul (c := 4) (f := fun p => ‖cpdt u p‖ ^ 2),
      dbl_const, dbl_const, dbl_const] at hFi
  nlinarith only [hFi, hcs, hct, has_L2, sq_nonneg A_max, sq_nonneg (A_max ^ 2)]

private lemma bdy_hQ3_tts {C_dF C_H2 C_H3 : ℝ} {u : ℝ × ℝ → ℂ} {γg : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ smTop u) (hγg_c : Continuous γg)
    (hcomm_u : ∀ p, cpds (cpdt u) p = cpdt (cpds u) p)
    (hγ_bd : ∀ p ∈ Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11, γg p ^ 4 ≤ 4)
    (hQ2_w_rhs : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10,
      ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t) + cpdt (cpdt (cpds u)) (s, t)‖ ^ 2 ≤ 2 * C_dF + 128 * C_H2)
    (hQ3_sss : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpds (cpds (cpds u)) (s, t)‖ ^ 2 ≤ C_H3) :
    ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt (cpds (cpdt u)) (s, t)‖ ^ 2 ≤ 4 * C_dF + 256 * C_H2 + 8 * C_H3 := by
  have hpt : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 9,
      ‖cpdt (cpds (cpdt u)) (s, t)‖ ^ 2 ≤
        2 * ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t) + cpdt (cpdt (cpds u)) (s, t)‖ ^ 2 +
        8 * ‖cpds (cpds (cpds u)) (s, t)‖ ^ 2 := fun s hs t ht => by
    have hcomm1 : cpdt (cpds (cpdt u)) (s, t) = cpdt (cpdt (cpds u)) (s, t) := by
      rw [show cpds (cpdt u) = cpdt (cpds u) from funext hcomm_u]
    rw [hcomm1]
    have htri := cnorm_sq_sum2
      (((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t) + cpdt (cpdt (cpds u)) (s, t))
      (-(((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t)))
    have heq : ((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t) + cpdt (cpdt (cpds u)) (s, t) +
        -(((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t)) = cpdt (cpdt (cpds u)) (s, t) := by ring
    rw [heq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at htri
    have hγ4 : γg (s, t) ^ 4 ≤ 4 := hγ_bd (s, t) ⟨⟨by linarith only [hs.1], by linarith only [hs.2]⟩,
      ⟨ht.1, by linarith only [ht.2]⟩⟩
    nlinarith only [htri, hγ4, sq_nonneg ‖cpds (cpds (cpds u)) (s, t)‖]
  have hLc : Continuous (fun p => ‖cpdt (cpds (cpdt u)) p‖ ^ 2) := (cpdt_cd (cpds_cd (cpdt_cd hu))).continuous.norm.pow 2
  have hW_c : Continuous (fun p => ‖((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p‖ ^ 2) :=
    ((((Complex.ofRealCLM.continuous.comp (hγg_c.pow 2)).mul (cpds_cd (cpds_cd (cpds_cd hu))).continuous).add
      (cpdt_cd (cpdt_cd (cpds_cd hu))).continuous).norm.pow 2)
  have hS_c : Continuous (fun p => ‖cpds (cpds (cpds u)) p‖ ^ 2) := (cpds_cd (cpds_cd (cpds_cd hu))).continuous.norm.pow 2
  have hm := dbl_mono (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 9)
    (f := fun p => ‖cpdt (cpds (cpdt u)) p‖ ^ 2)
    (g := fun p => 2 * ‖((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p‖ ^ 2 +
      8 * ‖cpds (cpds (cpds u)) p‖ ^ 2)
    hLc ((hW_c.const_mul 2).add (hS_c.const_mul 8)) hpt
  rw [dbl_add (by norm_num)
        (f := fun p => 2 * ‖((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p‖ ^ 2)
        (g := fun p => 8 * ‖cpds (cpds (cpds u)) p‖ ^ 2)
        (hW_c.const_mul 2) (hS_c.const_mul 8),
      dbl_cmul (c := 2) (f := fun p => ‖((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p‖ ^ 2),
      dbl_cmul (c := 8) (f := fun p => ‖cpds (cpds (cpds u)) p‖ ^ 2)] at hm
  have hW_sub := (dbl_sub (a₁ := -1) (b₁ := 1) (d₁ := 9) (a₂ := -2) (b₂ := 2) (d₂ := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (f := fun p => ‖((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p‖ ^ 2)
    hW_c (fun _ => sq_nonneg _)).trans hQ2_w_rhs
  linarith only [hm, hW_sub, hQ3_sss]

private lemma bdy_hlady_c {C₁ C_H2 : ℝ} (hC₁ : 0 < C₁) (hC_H2_nn : 0 ≤ C_H2)
    {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ smTop v)
    (h0 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖v (s, t)‖ ^ 2 ≤ C₁)
    (hs : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds v (s, t)‖ ^ 2 ≤ C_H2)
    (ht : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt v (s, t)‖ ^ 2 ≤ C_H2) :
    ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖v (s, t)‖ ^ 4 ≤ 4 * (2 * C₁ + C_H2) ^ 2 := by
  let vr := fun p => (v p).re; let vi := fun p => (v p).im
  have hvr : ContDiff ℝ smTop vr := Complex.reCLM.contDiff.comp hv
  have hvi : ContDiff ℝ smTop vi := Complex.imCLM.contDiff.comp hv
  have hcomp_bd : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ smTop g →
      (∀ p, g p ^ 2 ≤ ‖v p‖ ^ 2) → (∀ p, pds g p ^ 2 ≤ ‖cpds v p‖ ^ 2) → (∀ p, pdt g p ^ 2 ≤ ‖cpdt v p‖ ^ 2) →
      ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, g (s, t) ^ 4 ≤ (2 * C₁ + C_H2) ^ 2 := fun {g} hg hg0 hgs hgt => by
    have hl := rect_ladyzhenskaya (a := -2) (b := 2) (c := 0) (d := 10) (by norm_num) (by norm_num)
      hg.continuous.continuousOn (pds_cd hg).continuous.continuousOn (pdt_cd hg).continuous.continuousOn
      (fun x _ y _ => ((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).congr_deriv
        (((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv.symm))
      (fun x _ y _ => ((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).congr_deriv
        (((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv.symm))
    have i0 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, g (s, t) ^ 2 ≤ C₁ :=
      (dbl_mono (by norm_num) (by norm_num) (f := fun p => g p ^ 2) (g := fun p => ‖v p‖ ^ 2) (hg.continuous.pow 2) (hv.continuous.norm.pow 2) fun _ _ _ _ => hg0 _).trans h0
    have is : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds g (s, t) ^ 2 ≤ C_H2 :=
      (dbl_mono (by norm_num) (by norm_num) (f := fun p => pds g p ^ 2) (g := fun p => ‖cpds v p‖ ^ 2) ((pds_cd hg).continuous.pow 2) ((cpds_cd hv).continuous.norm.pow 2) fun _ _ _ _ => hgs _).trans hs
    have it : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pdt g (s, t) ^ 2 ≤ C_H2 :=
      (dbl_mono (by norm_num) (by norm_num) (f := fun p => pdt g p ^ 2) (g := fun p => ‖cpdt v p‖ ^ 2) ((pdt_cd hg).continuous.pow 2) ((cpdt_cd hv).continuous.norm.pow 2) fun _ _ _ _ => hgt _).trans ht
    have hnn0 := dbl_nn (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 10) fun p => sq_nonneg (g p)
    have hnnt := dbl_nn (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 10) fun p => sq_nonneg (pdt g p)
    calc ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, g (s, t) ^ 4
        ≤ ((2 * ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, g (s, t) ^ 2) +
            ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds g (s, t) ^ 2) *
          ((2 * ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, g (s, t) ^ 2) +
            ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pdt g (s, t) ^ 2) := by
          have := hl; norm_num at this; exact this
      _ ≤ (2 * C₁ + C_H2) * (2 * C₁ + C_H2) :=
          mul_le_mul (by linarith only [i0, is]) (by linarith only [i0, it]) (by linarith only [hnn0, hnnt]) (by linarith only [hC₁, hC_H2_nn])
      _ = (2 * C₁ + C_H2) ^ 2 := by ring
  have hre4 := hcomp_bd hvr (fun p => by rw [cnorm_sq_eq]; linarith only [sq_nonneg (v p).im])
    (fun p => by rw [cnorm_sq_eq, cpds_re hv]; linarith only [sq_nonneg (cpds v p).im])
    (fun p => by rw [cnorm_sq_eq, cpdt_re hv]; linarith only [sq_nonneg (cpdt v p).im])
  have him4 := hcomp_bd hvi (fun p => by rw [cnorm_sq_eq]; linarith only [sq_nonneg (v p).re])
    (fun p => by rw [cnorm_sq_eq, cpds_im hv]; linarith only [sq_nonneg (cpds v p).re])
    (fun p => by rw [cnorm_sq_eq, cpdt_im hv]; linarith only [sq_nonneg (cpdt v p).re])
  have hpt : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 10,
      ‖v (s, t)‖ ^ 4 ≤ 2 * (vr (s, t) ^ 4 + vi (s, t) ^ 4) := fun s _ t _ => by
    have : ‖v (s, t)‖ ^ 4 = (vr (s, t) ^ 2 + vi (s, t) ^ 2) ^ 2 := by rw [show ‖v (s, t)‖ ^ 4 = (‖v (s, t)‖ ^ 2) ^ 2 by ring, cnorm_sq_eq]
    rw [this]; nlinarith only [sq_nonneg (vr (s, t) ^ 2 - vi (s, t) ^ 2)]
  have hm := dbl_mono (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 10)
    (f := fun p => ‖v p‖ ^ 4) (g := fun p => 2 * (vr p ^ 4 + vi p ^ 4))
    (hv.continuous.norm.pow 4)
    (((hvr.continuous.pow 4).add (hvi.continuous.pow 4)).const_mul 2) hpt
  rw [dbl_cmul (c := 2) (f := fun p => vr p ^ 4 + vi p ^ 4),
      dbl_add (by norm_num) (f := fun p => vr p ^ 4) (g := fun p => vi p ^ 4) (hvr.continuous.pow 4) (hvi.continuous.pow 4)] at hm
  linarith only [hm, hre4, him4]

private lemma mp2_bdy_rect_linf_core {C₀ C₁ M₁ M₂ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    {χ₁ χ₂ : ℝ × ℝ → ℝ}
    (hχ₁_cd : ContDiff ℝ smTop χ₁) (hχ₁_r : ∀ p, 0 ≤ χ₁ p ∧ χ₁ p ≤ 1)
    (hχ₁_1 : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 10, χ₁ (x, y) = 1)
    (hχ₁_lr : ∀ y ∈ Set.Icc (0 : ℝ) 11, χ₁ (-3, y) = 0 ∧ χ₁ (3, y) = 0)
    (hχ₁_top : ∀ x ∈ Set.Icc (-3 : ℝ) 3, χ₁ (x, 11) = 0)
    (hχ₁_neu : ∀ x ∈ Set.Icc (-3 : ℝ) 3, pdt χ₁ (x, 0) = 0)
    (hχ₁_d : ∀ p : ℝ × ℝ, |pds χ₁ p| ≤ M₁ ∧ |pdt χ₁ p| ≤ M₁ ∧ |pds (pds χ₁) p| ≤ M₁ ∧ |pdt (pdt χ₁) p| ≤ M₁)
    (hχ₂_cd : ContDiff ℝ smTop χ₂) (hχ₂_r : ∀ p, 0 ≤ χ₂ p ∧ χ₂ p ≤ 1)
    (hχ₂_1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 9, χ₂ (x, y) = 1)
    (hχ₂_lr : ∀ y ∈ Set.Icc (0 : ℝ) 10, χ₂ (-2, y) = 0 ∧ χ₂ (2, y) = 0)
    (hχ₂_top : ∀ x ∈ Set.Icc (-2 : ℝ) 2, χ₂ (x, 10) = 0)
    (hχ₂_neu : ∀ x ∈ Set.Icc (-2 : ℝ) 2, pdt χ₂ (x, 0) = 0)
    (hχ₂_d : ∀ p : ℝ × ℝ, |pds χ₂ p| ≤ M₂ ∧ |pdt χ₂ p| ≤ M₂ ∧ |pds (pds χ₂) p| ≤ M₂ ∧ |pdt (pdt χ₂) p| ≤ M₂)
    (A_max C_as1 C_F C_H2 C_L4 C_as4 C_bss2 C_ass2 C_dF C_H3 C_boot : ℝ)
    (hA_max : A_max = 44 * C₀)
    (hC_as1 : C_as1 = 121 * (8 * C₀ ^ 2 * 66 + 32 * C₁))
    (hC_F : C_F = 5 * (128 * (C₁ + A_max ^ 2 * 66) + 64 * A_max ^ 2 * C₁ + 32 * C_as1 +
      32 * A_max ^ 4 * 66 + 4 * C₁ + 66))
    (hC_H2 : C_H2 = 20 * C_F + 20 * (16 * M₁ ^ 2) * (C₁ + 66))
    (hC_L4 : C_L4 = 4 * (2 * C₁ + C_H2) ^ 2)
    (hC_as4 : C_as4 = 10000 * (128 * C₀ ^ 4 * 40 + 2048 * C_L4))
    (hC_bss2 : C_bss2 = 3 * (4 * C₁ + 16 * C_L4 + 4 * C_H2))
    (hC_ass2 : C_ass2 = 100 * (12 * C₀ ^ 2 * 40 + 192 * C₁ + 12 * C_bss2))
    (hC_dF : C_dF = 5 * (
      (512 * (C₁ + A_max ^ 2 * 40) + 512 * (C_H2 + 2 * C_as1 + 2 * A_max ^ 2 * C₁) + 3200 * (C₁ + A_max ^ 2 * 40)) +
      (128 * (C_as4 + C_L4 + A_max ^ 2 * C_H2) + 1024 * A_max ^ 2 * C₁) +
      (64 * (C_ass2 + C_as4 + C_L4 + A_max ^ 2 * C_as1 + A_max ^ 4 * C₁) +
        256 * (C_as1 + A_max ^ 4 * 40)) +
      (72 * (C₁ + C_H2)) +
      (8 * (40 + C₁))))
    (hC_H3 : C_H3 = 20 * (2 * C_dF + 128 * C_H2) + 20 * (16 * M₂ ^ 2) * (2 * C_H2 + C₁))
    (hC_boot : C_boot = 8 * C₁ + 264 * C_H2 + 4 * C_dF + 9 * C_H3 + 1)
    (hC_H2_nn : 0 ≤ C_H2) :
    ∀ {u : ℝ × ℝ → ℂ} {α a b : ℝ × ℝ → ℝ} {μ : ℝ},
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
        ‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2 ≤ C_boot := by
  intro u α a b μ hu hα ha hb hμ0 hμ1 hub hα1 hαd ha_eq hneu hb_s hpde hH1
  let Q1 := Set.Icc (-3 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 11
  let Q2 := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 10
  have hQ21 : Q2 ⊆ Q1 := fun p hp => ⟨⟨by linarith only [hp.1.1], by linarith only [hp.1.2]⟩, ⟨hp.2.1, by linarith only [hp.2.2]⟩⟩
  let γg : ℝ × ℝ → ℝ := fun p => (max (15 / 16) (α p))⁻¹
  have hγg_c : Continuous γg := (continuous_const.max hα.continuous).inv₀ fun p => by
    have : 15 / 16 ≤ max (15 / 16) (α p) := le_max_left _ _; linarith only [this]
  have hα_bd : ∀ p ∈ Q1, 15 / 16 ≤ α p ∧ α p ≤ 17 / 16 := fun p hp => by
    have := abs_le.mp (hα1 p hp); constructor <;> linarith only [this.1, this.2]
  have hγ_eq : ∀ p ∈ Q1, γg p = (α p)⁻¹ := fun p hp => by dsimp [γg]; rw [max_eq_right (hα_bd p hp).1]
  have hγ_bd : ∀ p ∈ Q1, 1 / 2 ≤ γg p ∧ γg p ≤ 2 ∧ |1 - γg p ^ 2| ≤ 1 / 4 ∧ γg p ^ 2 ≤ 2 ∧ γg p ^ 4 ≤ 4 := fun p hp => by
    rw [hγ_eq p hp]
    obtain ⟨hlo, hhi⟩ := hα_bd p hp
    have hα_pos : 0 < α p := by linarith only [hlo]
    have hg_lo : 16 / 17 ≤ (α p)⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 16 / 17) hα_pos).mpr (by linarith only [hhi])
    have hg_hi : (α p)⁻¹ ≤ 16 / 15 := (inv_le_comm₀ hα_pos (by norm_num : (0 : ℝ) < 16 / 15)).mpr (by linarith only [hlo])
    have hgsq_lo : (16 / 17 : ℝ) ^ 2 ≤ (α p)⁻¹ ^ 2 := pow_le_pow_left₀ (by norm_num) hg_lo 2
    have hgsq_hi : (α p)⁻¹ ^ 2 ≤ (16 / 15 : ℝ) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hα_pos.le) hg_hi 2
    exact ⟨by linarith only [hg_lo], by linarith only [hg_hi],
      abs_le.mpr ⟨by linarith only [hgsq_hi], by linarith only [hgsq_lo]⟩, by linarith only [hgsq_hi], by nlinarith only [hgsq_hi, sq_nonneg (α p)⁻¹]⟩
  have hpa_s := pds_param_eq_on_rect (by norm_num : (-3 : ℝ) < 3) ha (hα.mul hb) ha_eq
  have hpa_ss := pds_param_eq_on_rect (by norm_num : (-3 : ℝ) < 3) (pds_cd ha) (pds_cd (hα.mul hb)) hpa_s
  have ha_bd : ∀ p ∈ Q1, |a p| ≤ A_max := fun p hp => by
    rw [ha_eq p hp]
    calc |∫ v in (0 : ℝ)..p.2, α (p.1, v) * b (p.1, v)|
        ≤ ∫ v in (0 : ℝ)..p.2, |α (p.1, v) * b (p.1, v)| := intervalIntegral.abs_integral_le_integral_abs hp.2.1
      _ ≤ ∫ _v in (0 : ℝ)..p.2, 4 * C₀ :=
          intervalIntegral.integral_mono_on (μ := volume) hp.2.1
            ((hα.continuous.mul hb.continuous).abs.comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 p.2)
            intervalIntegrable_const fun v hv => by
              have hvQ : (p.1, v) ∈ Q1 := ⟨hp.1, ⟨hv.1, hv.2.trans hp.2.2⟩⟩
              rw [abs_mul, abs_of_pos (by linarith only [(hα_bd _ hvQ).1]), abs_of_nonneg (hub _ hvQ).2.1]
              calc α (p.1, v) * b (p.1, v) ≤ 2 * (2 * C₀) :=
                    mul_le_mul (by linarith only [(hα_bd _ hvQ).2]) (hub _ hvQ).2.2 (hub _ hvQ).2.1 (by norm_num)
                _ = 4 * C₀ := by ring
      _ = p.2 * (4 * C₀) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ A_max := by rw [hA_max]; nlinarith only [hp.2.2, hC₀]
  have hbs_bd : ∀ p ∈ Q1, |pds b p| ≤ 2 * ‖cpdt u p‖ := fun p hp => by
    obtain ⟨β, hβ0, hβ1, hβeq⟩ := hb_s
    rw [hβeq p hp, abs_mul, abs_of_nonneg hβ0, abs_mul, abs_of_pos (by linarith only [(hα_bd p hp).1])]
    have h1 : |(starRingEnd ℂ (u p) * cpdt u p).im| ≤ ‖cpdt u p‖ :=
      (Complex.abs_im_le_norm _).trans (by
        rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) (hub p hp).1)
    exact (mul_le_of_le_one_left (mul_nonneg (by linarith only [(hα_bd p hp).1]) (abs_nonneg _)) hβ1).trans
      (mul_le_mul (by linarith only [(hα_bd p hp).2]) h1 (abs_nonneg _) (by norm_num))
  -- Bound `∫_{Q₁} (pds a)² ≤ C_as1`.
  have has_L2 : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, pds a (s, t) ^ 2 ≤ C_as1 := by
    have h1 : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, pds a (s, t) ^ 2 =
        ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, (∫ v in (0 : ℝ)..t, pds (fun q => α q * b q) (s, v)) ^ 2 :=
      intervalIntegral.integral_congr (μ := volume) fun s hs =>
        intervalIntegral.integral_congr (μ := volume) fun t ht => by
          rw [hpa_s (s, t) ⟨by rwa [Set.uIcc_of_le (by norm_num)] at hs, by rwa [Set.uIcc_of_le (by norm_num)] at ht⟩]
    rw [h1]
    refine (dbl_int_cs (by norm_num) (by norm_num) (pds_cd (hα.mul hb)).continuous).trans ?_
    have hpt : ∀ s ∈ Set.Icc (-3 : ℝ) 3, ∀ t ∈ Set.Icc (0 : ℝ) 11,
        pds (fun q => α q * b q) (s, t) ^ 2 ≤ 8 * C₀ ^ 2 + 32 * (‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2) := fun s hs t ht => by
      have hp : (s, t) ∈ Q1 := ⟨hs, ht⟩
      rw [pds_mul_eq hα hb (s, t)]
      have hsq := sq_sum2 (pds α (s, t) * b (s, t)) (α (s, t) * pds b (s, t))
      have t1 : (pds α (s, t) * b (s, t)) ^ 2 ≤ 4 * C₀ ^ 2 := by
        rw [mul_pow]; have ha1 : pds α (s, t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hαd _ hp).1 2).trans_eq (by norm_num)
        have hb1 : b (s, t) ^ 2 ≤ 4 * C₀ ^ 2 := by rw [← sq_abs, abs_of_nonneg (hub _ hp).2.1]; exact (pow_le_pow_left₀ (hub _ hp).2.1 (hub _ hp).2.2 2).trans_eq (by ring)
        nlinarith only [ha1, hb1, sq_nonneg (b (s, t))]
      have t2 : (α (s, t) * pds b (s, t)) ^ 2 ≤ 16 * ‖cpdt u (s, t)‖ ^ 2 := by
        rw [mul_pow]
        have ha1 : α (s, t) ^ 2 ≤ 4 := by nlinarith only [(hα_bd _ hp).1, (hα_bd _ hp).2]
        have hb1 : pds b (s, t) ^ 2 ≤ 4 * ‖cpdt u (s, t)‖ ^ 2 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hbs_bd _ hp) 2).trans_eq (by ring)
        nlinarith only [ha1, hb1, sq_nonneg (pds b (s, t)), sq_nonneg ‖cpdt u (s, t)‖]
      linarith only [hsq, t1, t2, sq_nonneg ‖cpds u (s, t)‖]
    have hm := dbl_mono (by norm_num : (-3 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 11)
      (f := fun p => pds (fun q => α q * b q) p ^ 2)
      (g := fun p => 8 * C₀ ^ 2 + 32 * (‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2))
      ((pds_cd (hα.mul hb)).continuous.pow 2)
      (continuous_const.add ((((cpds_cd hu).continuous.norm.pow 2).add ((cpdt_cd hu).continuous.norm.pow 2)).const_mul 32)) hpt
    rw [dbl_add (by norm_num) (f := fun _ => 8 * C₀ ^ 2) (g := fun p => 32 * (‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)) continuous_const
          ((((cpds_cd hu).continuous.norm.pow 2).add ((cpdt_cd hu).continuous.norm.pow 2)).const_mul 32), dbl_const,
        dbl_cmul (c := 32) (f := fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)] at hm
    rw [hC_as1]; nlinarith only [hm, hH1]
  -- Step 1: `∫_{Q₂} (‖u_ss‖² + ‖u_st‖² + ‖u_tt‖²) ≤ C_H2`.
  have hH2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, (‖cpds (cpds u) (s, t)‖ ^ 2 + ‖cpdt (cpds u) (s, t)‖ ^ 2 + ‖cpdt (cpdt u) (s, t)‖ ^ 2) ≤ C_H2 := by
    have hcut := rect_cut_h2_cplx (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) < 11) hχ₁_cd hγg_c hu hχ₁_r hχ₁_1 hχ₁_lr hχ₁_top hχ₁_neu hχ₁_d
      (fun x hx y hy => (hγ_bd (x, y) ⟨hx, hy⟩).2.2.1) hneu
    have hF_bd : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11,
        ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (s, t) + cpdt (cpdt u) (s, t)‖ ^ 2 ≤ C_F := by
      have h0 := bdy_hF_bd hu ha hγg_c hμ0 hμ1 (fun p hp => (hub p hp).1) (fun p hp => ⟨(hαd p hp).1, (hαd p hp).2.1⟩)
        ha_bd hγ_eq (fun p hp => ⟨(hγ_bd p hp).2.2.2.1, (hγ_bd p hp).2.2.2.2⟩) hpde hH1 has_L2
      rw [hC_F]; linarith only [h0]
    have hlo_bd : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, (‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2 + ‖u (s, t)‖ ^ 2) ≤ C₁ + 66 := by
      rw [dbl_add (by norm_num) (f := fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2) (g := fun p => ‖u p‖ ^ 2)
            (((cpds_cd hu).continuous.norm.pow 2).add ((cpdt_cd hu).continuous.norm.pow 2)) (hu.continuous.norm.pow 2)]
      have hu1 : ∫ s in (-3 : ℝ)..3, ∫ t in (0 : ℝ)..11, ‖u (s, t)‖ ^ 2 ≤ 66 :=
        (dbl_mono (by norm_num) (by norm_num) (f := fun p => ‖u p‖ ^ 2) (g := fun _ => (1 : ℝ))
          (hu.continuous.norm.pow 2) continuous_const fun s hs t ht => by
            nlinarith only [(hub (s, t) ⟨hs, ht⟩).1, norm_nonneg (u (s, t))]).trans_eq (by rw [dbl_const]; norm_num)
      linarith only [hH1, hu1]
    rw [hC_H2]; nlinarith only [hcut, hF_bd, hlo_bd, sq_nonneg M₁]
  -- Step 2: `L⁴` bounds on `Q₂`, `pds a ∈ L⁴`, `pds² b, pds² a ∈ L²`, and `H³` bound for `w = cpds u` on `Q₃`.
  have hL2_s_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds u (s, t)‖ ^ 2 ≤ C₁ :=
    (dbl_sub (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (f := fun p => ‖cpds u p‖ ^ 2) ((cpds_cd hu).continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans
      ((dbl_mono (by norm_num) (by norm_num)
        (f := fun p => ‖cpds u p‖ ^ 2) (g := fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)
        ((cpds_cd hu).continuous.norm.pow 2)
        (((cpds_cd hu).continuous.norm.pow 2).add ((cpdt_cd hu).continuous.norm.pow 2))
        fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _)).trans hH1)
  have hL2_t_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt u (s, t)‖ ^ 2 ≤ C₁ :=
    (dbl_sub (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (f := fun p => ‖cpdt u p‖ ^ 2) ((cpdt_cd hu).continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans
      ((dbl_mono (by norm_num) (by norm_num)
        (f := fun p => ‖cpdt u p‖ ^ 2) (g := fun p => ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2)
        ((cpdt_cd hu).continuous.norm.pow 2)
        (((cpds_cd hu).continuous.norm.pow 2).add ((cpdt_cd hu).continuous.norm.pow 2))
        fun _ _ _ _ => le_add_of_nonneg_left (sq_nonneg _)).trans hH1)
  have hL2_ss_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds (cpds u) (s, t)‖ ^ 2 ≤ C_H2 :=
    (dbl_mono (by norm_num) (by norm_num)
      (f := fun p => ‖cpds (cpds u) p‖ ^ 2)
      (g := fun p => ‖cpds (cpds u) p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2 + ‖cpdt (cpdt u) p‖ ^ 2)
      ((cpds_cd (cpds_cd hu)).continuous.norm.pow 2)
      ((((cpds_cd (cpds_cd hu)).continuous.norm.pow 2).add ((cpdt_cd (cpds_cd hu)).continuous.norm.pow 2)).add ((cpdt_cd (cpdt_cd hu)).continuous.norm.pow 2))
      fun s _ t _ => by linarith only [sq_nonneg ‖cpdt (cpds u) (s, t)‖, sq_nonneg ‖cpdt (cpdt u) (s, t)‖]).trans hH2
  have hL2_st_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt (cpds u) (s, t)‖ ^ 2 ≤ C_H2 :=
    (dbl_mono (by norm_num) (by norm_num)
      (f := fun p => ‖cpdt (cpds u) p‖ ^ 2)
      (g := fun p => ‖cpds (cpds u) p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2 + ‖cpdt (cpdt u) p‖ ^ 2)
      ((cpdt_cd (cpds_cd hu)).continuous.norm.pow 2)
      ((((cpds_cd (cpds_cd hu)).continuous.norm.pow 2).add ((cpdt_cd (cpds_cd hu)).continuous.norm.pow 2)).add ((cpdt_cd (cpdt_cd hu)).continuous.norm.pow 2))
      fun s _ t _ => by linarith only [sq_nonneg ‖cpds (cpds u) (s, t)‖, sq_nonneg ‖cpdt (cpdt u) (s, t)‖]).trans hH2
  have hL2_tt_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt (cpdt u) (s, t)‖ ^ 2 ≤ C_H2 :=
    (dbl_mono (by norm_num) (by norm_num)
      (f := fun p => ‖cpdt (cpdt u) p‖ ^ 2)
      (g := fun p => ‖cpds (cpds u) p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2 + ‖cpdt (cpdt u) p‖ ^ 2)
      ((cpdt_cd (cpdt_cd hu)).continuous.norm.pow 2)
      ((((cpds_cd (cpds_cd hu)).continuous.norm.pow 2).add ((cpdt_cd (cpds_cd hu)).continuous.norm.pow 2)).add ((cpdt_cd (cpdt_cd hu)).continuous.norm.pow 2))
      fun s _ t _ => by linarith only [sq_nonneg ‖cpds (cpds u) (s, t)‖, sq_nonneg ‖cpdt (cpds u) (s, t)‖]).trans hH2
  have hcomm_u : ∀ p, cpds (cpdt u) p = cpdt (cpds u) p := fun p => by
    apply Complex.ext
    · rw [cpds_re (cpdt_cd hu), cpdt_re (cpds_cd hu),
          show (fun q => (cpdt u q).re) = pdt (fun q => (u q).re) from funext (cpdt_re hu),
          show (fun q => (cpds u q).re) = pds (fun q => (u q).re) from funext (cpds_re hu)]
      exact pds_pdt_comm (Complex.reCLM.contDiff.comp hu) p
    · rw [cpds_im (cpdt_cd hu), cpdt_im (cpds_cd hu),
          show (fun q => (cpdt u q).im) = pdt (fun q => (u q).im) from funext (cpdt_im hu),
          show (fun q => (cpds u q).im) = pds (fun q => (u q).im) from funext (cpds_im hu)]
      exact pds_pdt_comm (Complex.imCLM.contDiff.comp hu) p
  have hL4_s : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds u (s, t)‖ ^ 4 ≤ C_L4 := by
    rw [hC_L4]; exact bdy_hlady_c hC₁ hC_H2_nn (cpds_cd hu) hL2_s_Q2 hL2_ss_Q2 hL2_st_Q2
  have hL4_t : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpdt u (s, t)‖ ^ 4 ≤ C_L4 := by
    rw [hC_L4]; exact bdy_hlady_c hC₁ hC_H2_nn (cpdt_cd hu) hL2_t_Q2 (by simpa only [hcomm_u] using hL2_st_Q2) hL2_tt_Q2
  have has_L4 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds a (s, t) ^ 4 ≤ C_as4 := by
    have h1 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds a (s, t) ^ 4 =
        ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, (∫ v in (0 : ℝ)..t, pds (fun q => α q * b q) (s, v)) ^ 4 :=
      intervalIntegral.integral_congr (μ := volume) fun s hs =>
        intervalIntegral.integral_congr (μ := volume) fun t ht => by
          have hp : (s, t) ∈ Q2 := ⟨by rwa [Set.uIcc_of_le (by norm_num)] at hs, by rwa [Set.uIcc_of_le (by norm_num)] at ht⟩
          rw [hpa_s (s, t) (hQ21 hp)]
    rw [h1]
    refine (dbl_int_p4 (by norm_num) (by norm_num) (pds_cd (hα.mul hb)).continuous).trans ?_
    have hpt : ∀ s ∈ Set.Icc (-2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 10,
        pds (fun q => α q * b q) (s, t) ^ 4 ≤ 128 * C₀ ^ 4 + 2048 * ‖cpdt u (s, t)‖ ^ 4 := fun s hs t ht => by
      have hp : (s, t) ∈ Q1 := hQ21 ⟨hs, ht⟩
      rw [pds_mul_eq hα hb (s, t)]
      have hsum4 : ∀ x y : ℝ, (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := fun x y => by
        have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := sq_sum2 x y
        have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        nlinarith only [h2, sq_nonneg (x ^ 2 - y ^ 2)]
      have t1 : (pds α (s, t) * b (s, t)) ^ 4 ≤ 16 * C₀ ^ 4 := by
        rw [mul_pow]
        have ha1 : pds α (s, t) ^ 4 ≤ 1 := by
          have : |pds α (s, t)| ≤ 1 := (hαd _ hp).1
          rw [show pds α (s, t) ^ 4 = |pds α (s, t)| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          exact (pow_le_pow_left₀ (abs_nonneg _) this 4).trans_eq (by norm_num)
        have hb1 : b (s, t) ^ 4 ≤ 16 * C₀ ^ 4 := by
          exact (pow_le_pow_left₀ (hub _ hp).2.1 (hub _ hp).2.2 4).trans_eq (by ring)
        nlinarith only [ha1, hb1, show 0 ≤ b (s, t) ^ 4 by positivity]
      have t2 : (α (s, t) * pds b (s, t)) ^ 4 ≤ 256 * ‖cpdt u (s, t)‖ ^ 4 := by
        rw [mul_pow]
        have ha1 : α (s, t) ^ 4 ≤ 16 :=
          (pow_le_pow_left₀ (by linarith only [(hα_bd _ hp).1]) (by linarith only [(hα_bd _ hp).2] : α (s, t) ≤ 2) 4).trans_eq (by norm_num)
        have hb1 : pds b (s, t) ^ 4 ≤ 16 * ‖cpdt u (s, t)‖ ^ 4 := by
          rw [show pds b (s, t) ^ 4 = |pds b (s, t)| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hbs_bd _ hp) 4).trans_eq (by ring)
        nlinarith only [ha1, hb1, show 0 ≤ pds b (s, t) ^ 4 by positivity, show 0 ≤ ‖cpdt u (s, t)‖ ^ 4 by positivity]
      nlinarith only [hsum4 (pds α (s, t) * b (s, t)) (α (s, t) * pds b (s, t)), t1, t2]
    have hm := dbl_mono (by norm_num : (-2 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 10)
      (f := fun p => pds (fun q => α q * b q) p ^ 4) (g := fun p => 128 * C₀ ^ 4 + 2048 * ‖cpdt u p‖ ^ 4)
      ((pds_cd (hα.mul hb)).continuous.pow 4)
      (continuous_const.add (((cpdt_cd hu).continuous.norm.pow 4).const_mul 2048)) hpt
    rw [dbl_add (by norm_num) (f := fun _ => 128 * C₀ ^ 4) (g := fun p => 2048 * ‖cpdt u p‖ ^ 4)
          continuous_const (((cpdt_cd hu).continuous.norm.pow 4).const_mul 2048), dbl_const, dbl_cmul (c := 2048) (f := fun p => ‖cpdt u p‖ ^ 4)] at hm
    rw [hC_as4]; nlinarith only [hm, hL4_t]
  have has_L2_Q2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds a (s, t) ^ 2 ≤ C_as1 :=
    (dbl_sub (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((pds_cd ha).continuous.pow 2) (fun _ => sq_nonneg _)).trans has_L2
  have hbss_L2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds (pds b) (s, t) ^ 2 ≤ C_bss2 := by
    rw [hC_bss2]; exact bdy_hbss_L2 hu hα hb hub hα_bd hαd hb_s hcomm_u hL2_t_Q2 hL4_s hL4_t hL2_st_Q2
  have hass_L2 : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, pds (pds a) (s, t) ^ 2 ≤ C_ass2 := by
    rw [hC_ass2]; exact bdy_hass_L2 hα ha hb hu hub hα_bd hαd hpa_ss hbs_bd hL2_t_Q2 hbss_L2
  -- `γ0 p = (α p)⁻¹` is smooth near every point of `Q₁`, so compute `cpds F0` directly on `Q₂`.
  let γ0 : ℝ × ℝ → ℝ := fun p => (α p)⁻¹
  let γ0s : ℝ × ℝ → ℝ := fun p => -(γ0 p ^ 2) * pds α p
  let F0 : ℝ × ℝ → ℂ := fun p =>
    -((γ0 p * γ0s p : ℝ) : ℂ) * (cpds u p - Complex.I * (a p : ℂ) * u p) +
    2 * Complex.I * ((γ0 p ^ 2 * a p : ℝ) : ℂ) * cpds u p +
    (Complex.I * ((γ0 p ^ 2 * pds a p : ℝ) : ℂ) + ((γ0 p ^ 2 * a p ^ 2 : ℝ) : ℂ)) * u p -
    ((γ0 p * pdt α p : ℝ) : ℂ) * cpdt u p -
    ((μ / 2 * (1 - ‖u p‖ ^ 2) : ℝ) : ℂ) * u p
  have hcpds_F0_bd : ∀ p ∈ Q2, ‖cpds F0 p‖ ^ 2 ≤ 5 * (
      (512 * (‖cpds u p‖ ^ 2 + A_max ^ 2) + 512 * (‖cpds (cpds u) p‖ ^ 2 + 2 * pds a p ^ 2 + 2 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
        3200 * (‖cpds u p‖ ^ 2 + A_max ^ 2)) +
      (128 * (pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * ‖cpds (cpds u) p‖ ^ 2) + 1024 * A_max ^ 2 * ‖cpds u p‖ ^ 2) +
      (64 * (pds (pds a) p ^ 2 + pds a p ^ 4 + ‖cpds u p‖ ^ 4 + A_max ^ 2 * pds a p ^ 2 + A_max ^ 4 * ‖cpds u p‖ ^ 2) +
        256 * (pds a p ^ 2 + A_max ^ 4)) +
      (72 * (‖cpdt u p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2)) +
      (8 * (1 + ‖cpds u p‖ ^ 2))) := fun p hp =>
    bdy_hcpds_F0_bd hu hα ha hμ0 hμ1 hub hα_bd hαd ha_bd hcomm_u (hQ21 hp)
  -- Wait: `w = cpds u` satisfies Neumann BC `cpdt w (s, 0) = cpds (cpdt u) (s, 0) = 0`!
  have hw_neu : ∀ s ∈ Set.Icc (-2 : ℝ) 2, cpdt (cpds u) (s, 0) = 0 := fun s hs => by
    rw [← hcomm_u (s, 0)]
    have hs' : s ∈ Set.Ioo (-3 : ℝ) 3 := ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hev : (fun r => cpdt u (r, 0)) =ᶠ[𝓝 s] fun _ => 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs') fun r hr => hneu r (Set.Ioo_subset_Icc_self hr)
    dsimp [cpds]; rw [hev.deriv_eq, deriv_const]
  -- `cpds u` PDE on `Q₂`: `γ² w_ss + w_tt = cpds F0 - 2 γ γs u_ss`!
  have hw_pc := bdy_hw_pde_and_cont hu hα ha hα_bd hcomm_u hpde
  have hw_pde : ∀ p ∈ Q2, ((γg p ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) p + cpdt (cpdt (cpds u)) p =
      cpds F0 p - ((2 * γg p * γ0s p : ℝ) : ℂ) * cpds (cpds u) p := fun p hp => by
    rw [hγ_eq p (hQ21 hp)]; exact hw_pc.1 p hp
  have hF0_cont : ContinuousOn (fun p => ‖cpds F0 p‖ ^ 2) Q2 := hw_pc.2
  have hQ2_dF : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, ‖cpds F0 (s, t)‖ ^ 2 ≤ C_dF := by
    rw [hC_dF]
    exact bdy_hQ2_dF hu ha hF0_cont hL2_s_Q2 hL2_t_Q2 hL2_ss_Q2 hL2_st_Q2 hL4_s has_L2_Q2 has_L4 hass_L2 hcpds_F0_bd
  have hQ2_w_rhs : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10,
      ‖((γg (s, t) ^ 2 : ℝ) : ℂ) * cpds (cpds (cpds u)) (s, t) + cpdt (cpdt (cpds u)) (s, t)‖ ^ 2 ≤
      2 * C_dF + 128 * C_H2 :=
    bdy_hQ2_w_rhs hu hγg_c hγ_eq (fun p hp => ⟨(hγ_bd p hp).2.2.2.1, (hγ_bd p hp).2.2.2.2⟩) (fun p hp => (hαd p hp).1) (fun _ => rfl) hw_pde hF0_cont hQ2_dF hL2_ss_Q2
  have hH3 : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9,
      (‖cpds (cpds (cpds u)) (s, t)‖ ^ 2 + ‖cpdt (cpds (cpds u)) (s, t)‖ ^ 2 + ‖cpdt (cpdt (cpds u)) (s, t)‖ ^ 2) ≤ C_H3 := by
    have hcut := rect_cut_h2_cplx (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 9) (by norm_num : (9 : ℝ) < 10) hχ₂_cd hγg_c (cpds_cd hu) hχ₂_r hχ₂_1 hχ₂_lr hχ₂_top hχ₂_neu hχ₂_d
      (fun x hx y hy => (hγ_bd (x, y) (hQ21 ⟨hx, hy⟩)).2.2.1) hw_neu
    have hlo : ∫ s in (-2 : ℝ)..2, ∫ t in (0 : ℝ)..10, (‖cpds (cpds u) (s, t)‖ ^ 2 + ‖cpdt (cpds u) (s, t)‖ ^ 2 + ‖cpds u (s, t)‖ ^ 2) ≤
        2 * C_H2 + C₁ := by
      rw [dbl_add (by norm_num : (0 : ℝ) ≤ 10) (f := fun p => ‖cpds (cpds u) p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2) (g := fun p => ‖cpds u p‖ ^ 2)
            (((cpds_cd (cpds_cd hu)).continuous.norm.pow 2).add ((cpdt_cd (cpds_cd hu)).continuous.norm.pow 2)) ((cpds_cd hu).continuous.norm.pow 2),
          dbl_add (by norm_num : (0 : ℝ) ≤ 10) (f := fun p => ‖cpds (cpds u) p‖ ^ 2) (g := fun p => ‖cpdt (cpds u) p‖ ^ 2)
            ((cpds_cd (cpds_cd hu)).continuous.norm.pow 2) ((cpdt_cd (cpds_cd hu)).continuous.norm.pow 2)]
      linarith only [hL2_ss_Q2, hL2_st_Q2, hL2_s_Q2]
    rw [hC_H3]; nlinarith only [hcut, hQ2_w_rhs, hlo, sq_nonneg M₂]
  have hQ3_s : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpds u (s, t)‖ ^ 2 ≤ C₁ :=
    (dbl_sub (a₁ := -1) (b₁ := 1) (d₁ := 9) (a₂ := -2) (b₂ := 2) (d₂ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (f := fun p => ‖cpds u p‖ ^ 2) ((cpds_cd hu).continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hL2_s_Q2
  have hQ3_t : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt u (s, t)‖ ^ 2 ≤ C₁ :=
    (dbl_sub (a₁ := -1) (b₁ := 1) (d₁ := 9) (a₂ := -2) (b₂ := 2) (d₂ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (f := fun p => ‖cpdt u p‖ ^ 2) ((cpdt_cd hu).continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hL2_t_Q2
  have hQ3_ss : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpds (cpds u) (s, t)‖ ^ 2 ≤ C_H2 :=
    (dbl_sub (a₁ := -1) (b₁ := 1) (d₁ := 9) (a₂ := -2) (b₂ := 2) (d₂ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (f := fun p => ‖cpds (cpds u) p‖ ^ 2) ((cpds_cd (cpds_cd hu)).continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hL2_ss_Q2
  have hQ3_st : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt (cpds u) (s, t)‖ ^ 2 ≤ C_H2 :=
    (dbl_sub (a₁ := -1) (b₁ := 1) (d₁ := 9) (a₂ := -2) (b₂ := 2) (d₂ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (f := fun p => ‖cpdt (cpds u) p‖ ^ 2) ((cpdt_cd (cpds_cd hu)).continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hL2_st_Q2
  have hQ3_tt : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt (cpdt u) (s, t)‖ ^ 2 ≤ C_H2 :=
    (dbl_sub (a₁ := -1) (b₁ := 1) (d₁ := 9) (a₂ := -2) (b₂ := 2) (d₂ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (f := fun p => ‖cpdt (cpdt u) p‖ ^ 2) ((cpdt_cd (cpdt_cd hu)).continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hL2_tt_Q2
  have hQ3_sss : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpds (cpds (cpds u)) (s, t)‖ ^ 2 ≤ C_H3 :=
    (dbl_mono (by norm_num) (by norm_num) (f := fun p => ‖cpds (cpds (cpds u)) p‖ ^ 2)
      (g := fun p => ‖cpds (cpds (cpds u)) p‖ ^ 2 + ‖cpdt (cpds (cpds u)) p‖ ^ 2 + ‖cpdt (cpdt (cpds u)) p‖ ^ 2)
      ((cpds_cd (cpds_cd (cpds_cd hu))).continuous.norm.pow 2)
      ((((cpds_cd (cpds_cd (cpds_cd hu))).continuous.norm.pow 2).add ((cpdt_cd (cpds_cd (cpds_cd hu))).continuous.norm.pow 2)).add ((cpdt_cd (cpdt_cd (cpds_cd hu))).continuous.norm.pow 2))
      fun s _ t _ => by linarith only [sq_nonneg ‖cpdt (cpds (cpds u)) (s, t)‖, sq_nonneg ‖cpdt (cpdt (cpds u)) (s, t)‖]).trans hH3
  have hQ3_sst : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt (cpds (cpds u)) (s, t)‖ ^ 2 ≤ C_H3 :=
    (dbl_mono (by norm_num) (by norm_num) (f := fun p => ‖cpdt (cpds (cpds u)) p‖ ^ 2)
      (g := fun p => ‖cpds (cpds (cpds u)) p‖ ^ 2 + ‖cpdt (cpds (cpds u)) p‖ ^ 2 + ‖cpdt (cpdt (cpds u)) p‖ ^ 2)
      ((cpdt_cd (cpds_cd (cpds_cd hu))).continuous.norm.pow 2)
      ((((cpds_cd (cpds_cd (cpds_cd hu))).continuous.norm.pow 2).add ((cpdt_cd (cpds_cd (cpds_cd hu))).continuous.norm.pow 2)).add ((cpdt_cd (cpdt_cd (cpds_cd hu))).continuous.norm.pow 2))
      fun s _ t _ => by linarith only [sq_nonneg ‖cpds (cpds (cpds u)) (s, t)‖, sq_nonneg ‖cpdt (cpdt (cpds u)) (s, t)‖]).trans hH3
  have hQ3_tts : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..9, ‖cpdt (cpds (cpdt u)) (s, t)‖ ^ 2 ≤ 4 * C_dF + 256 * C_H2 + 8 * C_H3 :=
    bdy_hQ3_tts hu hγg_c hcomm_u (fun p hp => (hγ_bd p hp).2.2.2.2) hQ2_w_rhs hQ3_sss
  intro s hs t ht
  have h1 := bdy_hsobo_c (cpds_cd hu) hQ3_s hQ3_ss hQ3_st hQ3_sst s hs t ht
  have h2 := bdy_hsobo_c (cpdt_cd hu) hQ3_t (by simpa only [hcomm_u] using hQ3_st) hQ3_tt hQ3_tts s hs t ht
  rw [hC_boot]; linarith only [h1, h2]

/-- Full 2-step Neumann boundary bootstrap `L² → H² → L⁴ → H³ → L^∞` on `Q₁ = [-3, 3] × [0, 11]`. -/
lemma mp2_bdy_rect_linf {C₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) :
    ∃ C_boot : ℝ, 0 < C_boot ∧
      ∀ {u : ℝ × ℝ → ℂ} {α a b : ℝ × ℝ → ℝ} {μ : ℝ},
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
          ‖cpds u (s, t)‖ ^ 2 + ‖cpdt u (s, t)‖ ^ 2 ≤ C_boot := by
  obtain ⟨χ₁, M₁, hχ₁_cd, _, hχ₁_r, hχ₁_1, hχ₁_lr, hχ₁_top, hχ₁_neu, hχ₁_d⟩ :=
    exists_neumann_rect_cutoff (r₁ := 2) (r₂ := 3) (d₁ := 10) (d₂ := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨χ₂, M₂, hχ₂_cd, _, hχ₂_r, hχ₂_1, hχ₂_lr, hχ₂_top, hχ₂_neu, hχ₂_d⟩ :=
    exists_neumann_rect_cutoff (r₁ := 1) (r₂ := 2) (d₁ := 9) (d₂ := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let A_max : ℝ := 44 * C₀
  let C_as1 : ℝ := 121 * (8 * C₀ ^ 2 * 66 + 32 * C₁)
  let C_F : ℝ := 5 * (128 * (C₁ + A_max ^ 2 * 66) + 64 * A_max ^ 2 * C₁ + 32 * C_as1 +
    32 * A_max ^ 4 * 66 + 4 * C₁ + 66)
  let C_H2 : ℝ := 20 * C_F + 20 * (16 * M₁ ^ 2) * (C₁ + 66)
  let C_L4 : ℝ := 4 * (2 * C₁ + C_H2) ^ 2
  let C_as4 : ℝ := 10000 * (128 * C₀ ^ 4 * 40 + 2048 * C_L4)
  let C_bss2 : ℝ := 3 * (4 * C₁ + 16 * C_L4 + 4 * C_H2)
  let C_ass2 : ℝ := 100 * (12 * C₀ ^ 2 * 40 + 192 * C₁ + 12 * C_bss2)
  let C_dF : ℝ := 5 * (
    (512 * (C₁ + A_max ^ 2 * 40) + 512 * (C_H2 + 2 * C_as1 + 2 * A_max ^ 2 * C₁) + 3200 * (C₁ + A_max ^ 2 * 40)) +
    (128 * (C_as4 + C_L4 + A_max ^ 2 * C_H2) + 1024 * A_max ^ 2 * C₁) +
    (64 * (C_ass2 + C_as4 + C_L4 + A_max ^ 2 * C_as1 + A_max ^ 4 * C₁) +
      256 * (C_as1 + A_max ^ 4 * 40)) +
    (72 * (C₁ + C_H2)) +
    (8 * (40 + C₁)))
  let C_H3 : ℝ := 20 * (2 * C_dF + 128 * C_H2) + 20 * (16 * M₂ ^ 2) * (2 * C_H2 + C₁)
  let C_boot : ℝ := 8 * C₁ + 264 * C_H2 + 4 * C_dF + 9 * C_H3 + 1
  exact ⟨C_boot, by positivity, mp2_bdy_rect_linf_core hC₀ hC₁ hχ₁_cd hχ₁_r hχ₁_1 hχ₁_lr hχ₁_top hχ₁_neu hχ₁_d
    hχ₂_cd hχ₂_r hχ₂_1 hχ₂_lr hχ₂_top hχ₂_neu hχ₂_d
    A_max C_as1 C_F C_H2 C_L4 C_as4 C_bss2 C_ass2 C_dF C_H3 C_boot
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by positivity)⟩

end GeoMovingDisc

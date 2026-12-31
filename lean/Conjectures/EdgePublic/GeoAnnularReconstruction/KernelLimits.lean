import Mathlib
import Conjectures.EdgePublic.GeoAnnularReconstruction.KernelDeriv

open Finset Filter Topology Set Real
open scoped Classical

noncomputable section

namespace GeoAnnular

/-! ### Two-point rescaled potential `Ψ(α, ζ, ξ)` for matched-pair & `R → ∞` limits -/

def twoSqDist (α : ℝ) (ζ ξ : ℂ) : ℝ :=
  ‖ζ - ξ‖ ^ 2 + (baseLift α 0 ζ 2 - baseLift α 0 ξ 2) ^ 2

private abbrev TwoParam := ℝ × ℂ × ℂ

private def twoOpenU : Set TwoParam :=
  {p | p.1 ^ 2 * ‖p.2.1‖ ^ 2 < 1 ∧ p.1 ^ 2 * ‖p.2.2‖ ^ 2 < 1 ∧ 0 < twoSqDist p.1 p.2.1 p.2.2}

private lemma twoSqDist_ge_norm_sq (α : ℝ) (ζ ξ : ℂ) :
    ‖ζ - ξ‖ ^ 2 ≤ twoSqDist α ζ ξ := by
  unfold twoSqDist
  linarith [sq_nonneg (baseLift α 0 ζ 2 - baseLift α 0 ξ 2)]

private lemma twoSqDist_zero (ζ ξ : ℂ) : twoSqDist 0 ζ ξ = ‖ζ - ξ‖ ^ 2 := by
  simp [twoSqDist, baseLift]

private lemma twoSqDist_eq_scaled {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {z u : ℂ}
    (hz : ‖z‖ ≤ R / 2) (hu : ‖u‖ ≤ R / 2) :
    r ^ 2 * twoSqDist (r / R) (z / (r : ℂ)) (u / (r : ℂ)) = (R * chord (lift R z) (lift R u)) ^ 2 := by
  have hz' : ‖r • (z / (r : ℂ))‖ ≤ R / 2 := by
    rw [Complex.real_smul, mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
    exact hz
  have hu' : ‖r • (u / (r : ℂ))‖ ≤ R / 2 := by
    rw [Complex.real_smul, mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
    exact hu
  have hsqrt_eq : ∀ w : ℂ, ‖w‖ ≤ R / 2 →
      r * baseLift (r / R) 0 (w / (r : ℂ)) 2 = Real.sqrt (R ^ 2 - ‖w‖ ^ 2) - R := by
    intro w hw
    dsimp [baseLift]
    have hnorm : ‖((r / R : ℝ) : ℂ) * (w / (r : ℂ))‖ = ‖w‖ / R := by
      have heq : ((r / R : ℝ) : ℂ) * (w / (r : ℂ)) = w / (R : ℂ) := by
        push_cast; field_simp [hr.ne', hR.ne']
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 : 1 - ‖(0 : ℂ) + ((r / R : ℝ) : ℂ) * (w / (r : ℂ))‖ ^ 2 = (R ^ 2 - ‖w‖ ^ 2) / R ^ 2 := by
      rw [zero_add, hnorm, div_pow]; field_simp [hR.ne']
    have hR2_pos : 0 < R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hrt : Real.sqrt ((R ^ 2 - ‖w‖ ^ 2) / R ^ 2) = Real.sqrt (R ^ 2 - ‖w‖ ^ 2) / R := by
      rw [Real.sqrt_div hR2_pos.le, Real.sqrt_sq hR.le]
    have hden_pos : 0 < Real.sqrt (R ^ 2 - ‖w‖ ^ 2) + R := add_pos (Real.sqrt_pos.mpr hR2_pos) hR
    have hdiff_sq : (Real.sqrt (R ^ 2 - ‖w‖ ^ 2) - R) * (Real.sqrt (R ^ 2 - ‖w‖ ^ 2) + R) = -‖w‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hR2_pos.le]
    have hwnorm : ‖w / (r : ℂ)‖ ^ 2 = ‖w‖ ^ 2 / r ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
    simp only [zero_mul, add_zero, norm_zero, zero_pow two_ne_zero,
      sub_zero, Real.sqrt_one]
    rw [h1, hrt, hwnorm]
    have hden2 : Real.sqrt (R ^ 2 - ‖w‖ ^ 2) / R + 1 = (Real.sqrt (R ^ 2 - ‖w‖ ^ 2) + R) / R := by
      field_simp [hR.ne']
    rw [hden2]
    field_simp [hr.ne', hR.ne', hden_pos.ne']
    linarith
  rw [lift_chord_eq hR (by linarith) (by linarith), Real.sq_sqrt (by positivity)]
  unfold twoSqDist
  have hsub : ‖z / (r : ℂ) - u / (r : ℂ)‖ ^ 2 = ‖z - u‖ ^ 2 / r ^ 2 := by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
  rw [mul_add, hsub, mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  congr 1
  have h2 : r ^ 2 * (baseLift (r / R) 0 (z / (r : ℂ)) 2 - baseLift (r / R) 0 (u / (r : ℂ)) 2) ^ 2 =
      (r * baseLift (r / R) 0 (z / (r : ℂ)) 2 - r * baseLift (r / R) 0 (u / (r : ℂ)) 2) ^ 2 := by ring
  rw [h2, hsqrt_eq z hz, hsqrt_eq u hu]
  ring

private lemma baseLift_zero_contDiffAt (p : TwoParam) (hp : p.1 ^ 2 * ‖p.2.1‖ ^ 2 < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => baseLift x.1 0 x.2.1 2) p := by
  have heq : (fun x : TwoParam => baseLift x.1 0 x.2.1 2) =
      fun x => -(x.1 * ((Complex.reCLM x.2.1) ^ 2 + (Complex.imCLM x.2.1) ^ 2)) /
        (Real.sqrt (1 - x.1 ^ 2 * ((Complex.reCLM x.2.1) ^ 2 + (Complex.imCLM x.2.1) ^ 2)) + 1) := by
    ext x
    dsimp [baseLift]
    have hnsq : ‖x.2.1‖ ^ 2 = (Complex.reCLM x.2.1) ^ 2 + (Complex.imCLM x.2.1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hmul : ‖(x.1 : ℂ) * x.2.1‖ ^ 2 = x.1 ^ 2 * ‖x.2.1‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [zero_mul, mul_zero, add_zero, zero_add, norm_zero, zero_pow two_ne_zero,
      sub_zero, Real.sqrt_one, hmul, hnsq, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [heq]
  have hfst : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => x.1) p := contDiffAt_fst
  have hζ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => x.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hnsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => (Complex.reCLM x.2.1) ^ 2 + (Complex.imCLM x.2.1) ^ 2) p :=
    ((Complex.reCLM.contDiff.contDiffAt.comp p hζ).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp p hζ).pow 2)
  have harg : 1 - p.1 ^ 2 * ((Complex.reCLM p.2.1) ^ 2 + (Complex.imCLM p.2.1) ^ 2) ≠ 0 := by
    have hns : (Complex.reCLM p.2.1) ^ 2 + (Complex.imCLM p.2.1) ^ 2 = ‖p.2.1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [hns]
    linarith
  have hrt : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam =>
      Real.sqrt (1 - x.1 ^ 2 * ((Complex.reCLM x.2.1) ^ 2 + (Complex.imCLM x.2.1) ^ 2))) p :=
    (Real.contDiffAt_sqrt harg).comp p (contDiffAt_const.sub ((hfst.pow 2).mul hnsq))
  have hden_ne : Real.sqrt (1 - p.1 ^ 2 * ((Complex.reCLM p.2.1) ^ 2 + (Complex.imCLM p.2.1) ^ 2)) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne'
  exact (hfst.mul hnsq).neg.div (hrt.add contDiffAt_const) hden_ne

private def twoPhi (s : ℝ) (p : TwoParam) : ℝ :=
  kerSq s (twoSqDist p.1 p.2.1 p.2.2)

private lemma twoPhi_contDiffAt (s : ℝ) {p : TwoParam} (hp : p ∈ twoOpenU) :
    ContDiffAt ℝ (⊤ : ℕ∞) (twoPhi s) p := by
  rcases hp with ⟨h1, h2, h3⟩
  have hζ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => x.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
  have hξ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => x.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
  have hsub : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => ‖x.2.1 - x.2.2‖ ^ 2) p := by
    have heq : (fun x : TwoParam => ‖x.2.1 - x.2.2‖ ^ 2) =
        fun x => (Complex.reCLM (x.2.1 - x.2.2)) ^ 2 + (Complex.imCLM (x.2.1 - x.2.2)) ^ 2 := by
      ext x; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [heq]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp p (hζ.sub hξ)).pow 2).add
      ((Complex.imCLM.contDiff.contDiffAt.comp p (hζ.sub hξ)).pow 2)
  have hb1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => baseLift x.1 0 x.2.1 2) p :=
    baseLift_zero_contDiffAt p h1
  have hb2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => baseLift x.1 0 x.2.2 2) p := by
    let sw : TwoParam → TwoParam := fun x => (x.1, x.2.2, x.2.1)
    have hsw : ContDiffAt ℝ (⊤ : ℕ∞) sw p :=
      contDiffAt_fst.prodMk (hξ.prodMk hζ)
    exact (baseLift_zero_contDiffAt (sw p) h2).comp p hsw
  have hsq : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => twoSqDist x.1 x.2.1 x.2.2) p :=
    hsub.add ((hb1.sub hb2).pow 2)
  exact (contDiffAt_kerSq s h3).comp p hsq

private lemma twoOpenU_isOpen : IsOpen twoOpenU := by
  have hc1 : Continuous (fun p : TwoParam => p.1 ^ 2 * ‖p.2.1‖ ^ 2) :=
    (continuous_fst.pow 2).mul ((continuous_fst.comp continuous_snd).norm.pow 2)
  have hc2 : Continuous (fun p : TwoParam => p.1 ^ 2 * ‖p.2.2‖ ^ 2) :=
    (continuous_fst.pow 2).mul ((continuous_snd.comp continuous_snd).norm.pow 2)
  have h12 : IsOpen ({p : TwoParam | p.1 ^ 2 * ‖p.2.1‖ ^ 2 < 1} ∩
      {p : TwoParam | p.1 ^ 2 * ‖p.2.2‖ ^ 2 < 1}) :=
    (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
  have hcont : ContinuousOn (fun p : TwoParam => twoSqDist p.1 p.2.1 p.2.2)
      ({p : TwoParam | p.1 ^ 2 * ‖p.2.1‖ ^ 2 < 1} ∩ {p : TwoParam | p.1 ^ 2 * ‖p.2.2‖ ^ 2 < 1}) := by
    intro p ⟨hp1, hp2⟩
    have hζ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => x.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
    have hξ : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => x.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
    have hsub : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => ‖x.2.1 - x.2.2‖ ^ 2) p := by
      have heq : (fun x : TwoParam => ‖x.2.1 - x.2.2‖ ^ 2) =
          fun x => (Complex.reCLM (x.2.1 - x.2.2)) ^ 2 + (Complex.imCLM (x.2.1 - x.2.2)) ^ 2 := by
        ext x; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [heq]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp p (hζ.sub hξ)).pow 2).add
        ((Complex.imCLM.contDiff.contDiffAt.comp p (hζ.sub hξ)).pow 2)
    have hb1 := baseLift_zero_contDiffAt p hp1
    have hb2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : TwoParam => baseLift x.1 0 x.2.2 2) p := by
      let sw : TwoParam → TwoParam := fun x => (x.1, x.2.2, x.2.1)
      exact (baseLift_zero_contDiffAt (sw p) hp2).comp p (contDiffAt_fst.prodMk (hξ.prodMk hζ))
    exact (hsub.add ((hb1.sub hb2).pow 2)).continuousAt.continuousWithinAt
  have h3 := hcont.isOpen_inter_preimage h12 (isOpen_Ioi (a := (0 : ℝ)))
  convert h3 using 1
  ext p; simp [twoOpenU, and_assoc]

/-- The `ζ`-gradient of `twoPhi s (α, ζ, ξ)` as a smooth function of `(α, ζ, ξ) ∈ twoOpenU`. -/
def twoGrad (s : ℝ) (p : TwoParam) : ℂ :=
  gradC (fun ζ => twoPhi s (p.1, ζ, p.2.2)) p.2.1

private lemma twoGrad_eq_fderiv (s : ℝ) {p : TwoParam} (hp : p ∈ twoOpenU) :
    twoGrad s p = gradCLM ((fderiv ℝ (twoPhi s) p).comp
      ((0 : ℂ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)))) := by
  let incl : ℂ →L[ℝ] TwoParam :=
    (0 : ℂ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ))
  have htr : (fun ζ => twoPhi s (p.1, ζ, p.2.2)) =
      (fun x => twoPhi s ((p.1, (0 : ℂ), p.2.2) + x)) ∘ incl := by
    ext ζ
    simp only [Function.comp_apply, incl, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
    change twoPhi s (p.1, ζ, p.2.2) = twoPhi s (p.1 + 0, 0 + ζ, p.2.2 + 0)
    simp
  have hdiff : DifferentiableAt ℝ (twoPhi s) p :=
    (twoPhi_contDiffAt s hp).differentiableAt (by simp)
  have hfd_add : HasFDerivAt (fun x : TwoParam => twoPhi s ((p.1, (0 : ℂ), p.2.2) + x))
      (fderiv ℝ (twoPhi s) p) (incl p.2.1) := by
    have hpt : (p.1, (0 : ℂ), p.2.2) + incl p.2.1 = p := by
      simp only [incl, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
      change (p.1 + 0, 0 + p.2.1, p.2.2 + 0) = p
      simp
    have h1 := hdiff.hasFDerivAt
    rw [← hpt] at h1
    have hadd : HasFDerivAt (fun x : TwoParam => (p.1, (0 : ℂ), p.2.2) + x)
        ((0 : TwoParam →L[ℝ] TwoParam) + ContinuousLinearMap.id ℝ TwoParam) (incl p.2.1) :=
      (hasFDerivAt_const (p.1, (0 : ℂ), p.2.2) (incl p.2.1)).add (hasFDerivAt_id (incl p.2.1))
    rw [zero_add] at hadd
    have h2 : HasFDerivAt (twoPhi s ∘ fun x => (p.1, (0 : ℂ), p.2.2) + x)
        ((fderiv ℝ (twoPhi s) ((p.1, (0 : ℂ), p.2.2) + incl p.2.1)).comp (ContinuousLinearMap.id ℝ TwoParam))
        (incl p.2.1) :=
      h1.comp (incl p.2.1) hadd
    rw [hpt, ContinuousLinearMap.comp_id] at h2
    exact h2
  unfold twoGrad gradC
  rw [htr, (hfd_add.comp p.2.1 incl.hasFDerivAt).fderiv]

private lemma twoGrad_contDiffAt (s : ℝ) {p : TwoParam} (hp : p ∈ twoOpenU) :
    ContDiffAt ℝ (⊤ : ℕ∞) (twoGrad s) p := by
  let incl : ℂ →L[ℝ] TwoParam :=
    (0 : ℂ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ))
  have hev : twoGrad s =ᶠ[𝓝 p] fun x => gradCLM ((fderiv ℝ (twoPhi s) x).comp incl) := by
    filter_upwards [twoOpenU_isOpen.mem_nhds hp] with x hx
    exact twoGrad_eq_fderiv s hx
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  let post : (TwoParam →L[ℝ] ℝ) →L[ℝ] ℂ :=
    gradCLM.comp (ContinuousLinearMap.precomp ℝ incl)
  have hcd_fd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (twoPhi s)) p :=
    (twoPhi_contDiffAt s hp).fderiv_right (by simp)
  exact post.contDiff.contDiffAt.comp p hcd_fd

lemma twoGrad_zero (s : ℝ) {z u : ℂ} (hzu : z ≠ u) :
    twoGrad s (0, z, u) = euclGrad s u z := by
  have hev : (fun ζ => twoPhi s (0, ζ, u)) =ᶠ[𝓝 z] euclPot s u := by
    filter_upwards [isOpen_ne.mem_nhds hzu] with ζ hζ
    unfold twoPhi euclPot
    rw [twoSqDist_zero, kerSq_sq s (norm_pos_iff.mpr (sub_ne_zero.mpr hζ))]
  unfold twoGrad euclGrad gradC
  rw [hev.fderiv_eq]

lemma pairGrad_eq_twoGrad (s : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {z u : ℂ}
    (hz : ‖z‖ < R / 2) (hu : ‖u‖ ≤ R / 2) (hzu : z ≠ u) :
    pairGrad s R (lift R u) z = (r ^ (-s - 1) : ℝ) • twoGrad s (r / R, z / (r : ℂ), u / (r : ℂ)) := by
  let c0 : ℝ := if s = 0 then -Real.log r else 0
  have hev : pairPot s R (lift R u) =ᶠ[𝓝 z] fun w => c0 + r ^ (-s) * twoPhi s (r / R, w / (r : ℂ), u / (r : ℂ)) := by
    have hopen : ∀ᶠ w in 𝓝 z, ‖w‖ < R / 2 ∧ w ≠ u :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).and (isOpen_ne.mem_nhds hzu)
    filter_upwards [hopen] with w ⟨hw, hwu⟩
    have hsq := twoSqDist_eq_scaled hR hr hw.le hu
    have hpos_t : 0 < twoSqDist (r / R) (w / (r : ℂ)) (u / (r : ℂ)) := by
      have h1 : 0 < ‖w / (r : ℂ) - u / (r : ℂ)‖ ^ 2 := by
        rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact sq_pos_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwu)) hr)
      linarith [twoSqDist_ge_norm_sq (r / R) (w / (r : ℂ)) (u / (r : ℂ))]
    have hpos_d : 0 < R * chord (lift R w) (lift R u) := by
      have hsq_pos : 0 < (R * chord (lift R w) (lift R u)) ^ 2 := by rw [← hsq]; positivity
      nlinarith [mul_nonneg hR.le (chord_nonneg (lift R w) (lift R u))]
    unfold pairPot twoPhi
    rw [← kerSq_sq s hpos_d, ← hsq]
    dsimp [c0]
    unfold kerSq
    by_cases hs1 : 0 < s
    · have hs0 : s ≠ 0 := hs1.ne'
      simp only [hs1, hs0, ite_true, ite_false, zero_add]
      rw [Real.mul_rpow (sq_nonneg r) hpos_t.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 2; push_cast; ring
    · by_cases hs2 : s = 0
      · subst hs2
        simp only [lt_irrefl, ite_false, ite_true, neg_zero, Real.rpow_zero, one_mul]
        rw [Real.log_mul (sq_pos_of_pos hr).ne' hpos_t.ne', Real.log_pow]
        push_cast; ring
      · simp only [hs1, hs2, ite_false, zero_add]
        rw [Real.mul_rpow (sq_nonneg r) hpos_t.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
        have : ((2 : ℕ) : ℝ) * (-s / 2) = -s := by push_cast; ring
        rw [this]; ring
  have hp_mem : (r / R, z / (r : ℂ), u / (r : ℂ)) ∈ twoOpenU := by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hrew : (r / R) ^ 2 * (‖z‖ / r) ^ 2 = (‖z‖ / R) ^ 2 := by field_simp [hr.ne', hR.ne']
      rw [hrew]
      have : ‖z‖ / R < 1 / 2 := (div_lt_iff₀ hR).mpr (by linarith)
      nlinarith [div_nonneg (norm_nonneg z) hR.le]
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hrew : (r / R) ^ 2 * (‖u‖ / r) ^ 2 = (‖u‖ / R) ^ 2 := by field_simp [hr.ne', hR.ne']
      rw [hrew]
      have : ‖u‖ / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
      nlinarith [div_nonneg (norm_nonneg u) hR.le]
    · have h1 : 0 < ‖z / (r : ℂ) - u / (r : ℂ)‖ ^ 2 := by
        rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact sq_pos_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzu)) hr)
      linarith [twoSqDist_ge_norm_sq (r / R) (z / (r : ℂ)) (u / (r : ℂ))]
  have hdiff_ζ : DifferentiableAt ℝ (fun ζ => twoPhi s (r / R, ζ, u / (r : ℂ))) (z / (r : ℂ)) := by
    have h1 : DifferentiableAt ℝ (twoPhi s) (r / R, z / (r : ℂ), u / (r : ℂ)) :=
      (twoPhi_contDiffAt s hp_mem).differentiableAt (by simp)
    let incl : ℂ → TwoParam := fun ζ => (r / R, ζ, u / (r : ℂ))
    have hi : DifferentiableAt ℝ incl (z / (r : ℂ)) :=
      (differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _))
    exact h1.comp (f := incl) (z / (r : ℂ)) hi
  let Lr : ℂ →L[ℝ] ℂ := (r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hLr : ∀ w : ℂ, Lr w = w / (r : ℂ) := fun w => by
    simp [Lr, Complex.real_smul, div_eq_inv_mul]
  have hfd_comp : HasFDerivAt (fun w => twoPhi s (r / R, w / (r : ℂ), u / (r : ℂ)))
      ((fderiv ℝ (fun ζ => twoPhi s (r / R, ζ, u / (r : ℂ))) (z / (r : ℂ))).comp Lr) z := by
    have heq : (fun w => twoPhi s (r / R, w / (r : ℂ), u / (r : ℂ))) =
        (fun ζ => twoPhi s (r / R, ζ, u / (r : ℂ))) ∘ Lr := by ext w; simp [hLr]
    rw [heq]
    have h0 := hdiff_ζ.hasFDerivAt
    have hcomp := (show HasFDerivAt (fun ζ => twoPhi s (r / R, ζ, u / (r : ℂ)))
      (fderiv ℝ (fun ζ => twoPhi s (r / R, ζ, u / (r : ℂ))) (z / (r : ℂ))) (Lr z) by
      rw [hLr z]; exact h0).comp z Lr.hasFDerivAt
    exact hcomp
  unfold pairGrad gradC
  rw [hev.fderiv_eq, fderiv_const_add, fderiv_const_mul hfd_comp.differentiableAt, hfd_comp.fderiv]
  have hcomp_smul : (fderiv ℝ (fun ζ => twoPhi s (r / R, ζ, u / (r : ℂ))) (z / (r : ℂ))).comp Lr =
      (r⁻¹ : ℝ) • fderiv ℝ (fun ζ => twoPhi s (r / R, ζ, u / (r : ℂ))) (z / (r : ℂ)) := by
    ext v; simp [Lr]
  rw [hcomp_smul, map_smul, map_smul, smul_smul]
  have hexp : r ^ (-s) * r⁻¹ = r ^ (-s - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one]
  rw [hexp]
  rfl

/-! ### 1. Matched far pairs derivative bound (`O(‖u - u'‖ * ‖u‖^(-s-j-2))`) -/

theorem norm_pairGrad_sub_matched_iteratedFDeriv_le (s : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 0 < R → ∀ {u u' : ℂ}, 0 < ‖u‖ → ‖u‖ ≤ R / 3 → ‖u'‖ ≤ R / 3 →
        ‖u - u'‖ ≤ ‖u‖ / 4 → ∀ {z : ℂ}, ‖z‖ ≤ ‖u‖ / 4 →
        ‖iteratedFDeriv ℝ j (fun w => pairGrad s R (lift R u) w - pairGrad s R (lift R u') w) z‖ ≤
          C * ‖u - u'‖ * ‖u‖ ^ (-s - (j : ℝ) - 2) := by
  let K : Set TwoParam :=
    Set.Icc (0 : ℝ) (1 / 3) ×ˢ (Metric.closedBall (0 : ℂ) (1 / 4) ×ˢ
      {ξ : ℂ | 3 / 4 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 5 / 4})
  have hK_comp : IsCompact K := by
    refine isCompact_Icc.prod ((isCompact_closedBall _ _).prod ?_)
    refine (isCompact_closedBall (0 : ℂ) (5 / 4)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · intro ξ hξ; simpa [Metric.mem_closedBall, dist_zero_right] using hξ.2
  have hK_sub : K ⊆ twoOpenU := by
    intro p ⟨⟨hα0, hα3⟩, hζ, hξ1, hξ2⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    refine ⟨?_, ?_, ?_⟩
    · have h1 : p.1 * ‖p.2.1‖ ≤ 1 / 12 := by nlinarith [norm_nonneg p.2.1]
      have h2 : (p.1 * ‖p.2.1‖) ^ 2 < 1 := by nlinarith [mul_nonneg hα0 (norm_nonneg p.2.1)]
      nlinarith
    · have h1 : p.1 * ‖p.2.2‖ ≤ 5 / 12 := by nlinarith [norm_nonneg p.2.2]
      have h2 : (p.1 * ‖p.2.2‖) ^ 2 < 1 := by nlinarith [mul_nonneg hα0 (norm_nonneg p.2.2)]
      nlinarith
    · have hdist : 1 / 2 ≤ ‖p.2.1 - p.2.2‖ := by
        have := norm_sub_norm_le p.2.2 p.2.1
        rw [norm_sub_rev] at this
        linarith
      have hpos : 0 < ‖p.2.1 - p.2.2‖ ^ 2 := by nlinarith
      linarith [twoSqDist_ge_norm_sq p.1 p.2.1 p.2.2]
  have hcont : ContinuousOn (fun p : TwoParam => ‖iteratedFDeriv ℝ (j + 1) (twoGrad s) p‖) K := by
    intro p hp
    exact ((twoGrad_contDiffAt s (hK_sub hp)).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro R hR u u' hu_pos huR hu'R huu' z hz
  set r := ‖u‖
  have hr : 0 < r := hu_pos
  have hα_le : r / R ≤ 1 / 3 := (div_le_iff₀ hR).mpr (by linarith)
  have hα_nn : 0 ≤ r / R := div_nonneg hr.le hR.le
  -- Write `pairGrad s R (lift R v) w = r^(-s-1) • twoGrad s (r/R, w/r, v/r)` near `z` for all `v` on segment `[u', u]`.
  let inclZ : ℂ →L[ℝ] TwoParam :=
    (0 : ℂ →L[ℝ] ℝ).prod (((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ))
  have hinclZ_norm : ‖inclZ‖ ≤ r⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le) fun v => ?_
    change ‖((0 : ℝ), (r⁻¹ : ℝ) • v, (0 : ℂ))‖ ≤ _
    simp only [Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    simp [max_eq_right (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg v)),
      max_eq_left (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg v))]
  have hseg_K : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let v := u' + t • (u - u')
      (r / R, z / (r : ℂ), v / (r : ℂ)) ∈ K := by
    intro t ht
    dsimp only [K]
    refine ⟨⟨hα_nn, hα_le⟩, ?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (div_le_iff₀ hr).mpr (by linarith)
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, le_div_iff₀ hr]
      have hvu : ‖u' + t • (u - u') - u‖ ≤ r / 4 := by
        have : u' + t • (u - u') - u = (t - 1) • (u - u') := by rw [sub_smul, one_smul]; ring
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
        nlinarith [ht.1, norm_nonneg (u - u')]
      have := norm_sub_norm_le u (u' + t • (u - u'))
      rw [norm_sub_rev] at this
      linarith
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
      have hvu : ‖u' + t • (u - u') - u‖ ≤ r / 4 := by
        have : u' + t • (u - u') - u = (t - 1) • (u - u') := by rw [sub_smul, one_smul]; ring
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
        nlinarith [ht.1, norm_nonneg (u - u')]
      have := norm_add_le u (u' + t • (u - u') - u)
      simpa using this.trans (by linarith)
  -- Express `iteratedFDeriv ℝ j (pairGrad s R (lift R v)) z` via `iteratedFDeriv ℝ j (twoGrad s)`.
  have hiter_eq : ∀ v : ℂ, ‖v‖ ≤ R / 2 → (r / R, z / (r : ℂ), v / (r : ℂ)) ∈ twoOpenU →
      iteratedFDeriv ℝ j (pairGrad s R (lift R v)) z =
        (r ^ (-s - 1) : ℝ) •
          (iteratedFDeriv ℝ j (twoGrad s) (r / R, z / (r : ℂ), v / (r : ℂ))).compContinuousLinearMap (fun _ => inclZ) := by
    intro v hvR hpv
    have hzv : z ≠ v := by
      intro h; subst h
      have hpos := hpv.2.2
      simp [twoSqDist] at hpos
    have hzR : ‖z‖ < R / 2 := by linarith
    have hev : pairGrad s R (lift R v) =ᶠ[𝓝 z] fun w => (r ^ (-s - 1) : ℝ) • twoGrad s (r / R, w / (r : ℂ), v / (r : ℂ)) := by
      have hopen : ∀ᶠ w in 𝓝 z, ‖w‖ < R / 2 ∧ w ≠ v :=
        (continuous_norm.continuousAt.eventually (gt_mem_nhds hzR)).and (isOpen_ne.mem_nhds hzv)
      filter_upwards [hopen] with w ⟨hwR, hwv⟩
      exact pairGrad_eq_twoGrad s hR hr hwR hvR hwv
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
    let gV : TwoParam → ℂ := fun x => twoGrad s ((r / R, (0 : ℂ), v / (r : ℂ)) + x)
    have hcomp_eq : (fun w => twoGrad s (r / R, w / (r : ℂ), v / (r : ℂ))) = gV ∘ inclZ := by
      ext w
      change twoGrad s (r / R, w / (r : ℂ), v / (r : ℂ)) =
        twoGrad s (r / R + 0, 0 + (r⁻¹ : ℝ) • w, v / (r : ℂ) + 0)
      simp [Complex.real_smul, div_eq_inv_mul]
    have hgV_cd : ContDiffAt ℝ (j : ℕ) gV (inclZ z) := by
      have hbase : (r / R, (0 : ℂ), v / (r : ℂ)) + inclZ z = (r / R, z / (r : ℂ), v / (r : ℂ)) := by
        change (r / R + 0, 0 + (r⁻¹ : ℝ) • z, v / (r : ℂ) + 0) = _
        simp [Complex.real_smul, div_eq_inv_mul]
      have h1 : ContDiffAt ℝ (j : ℕ) (twoGrad s) ((r / R, (0 : ℂ), v / (r : ℂ)) + inclZ z) := by
        rw [hbase]; exact (twoGrad_contDiffAt s hpv).of_le (by exact_mod_cast le_top)
      exact h1.comp (inclZ z) (contDiffAt_const.add contDiffAt_id)
    have hcd_w : ContDiffAt ℝ (j : ℕ) (fun w => twoGrad s (r / R, w / (r : ℂ), v / (r : ℂ))) z := by
      rw [hcomp_eq]; exact hgV_cd.comp z inclZ.contDiff.contDiffAt
    change iteratedFDeriv ℝ j ((r ^ (-s - 1) : ℝ) • fun w => twoGrad s (r / R, w / (r : ℂ), v / (r : ℂ))) z = _
    rw [iteratedFDeriv_const_smul_apply hcd_w, hcomp_eq, iteratedFDeriv_comp_clm_right_at j inclZ hgV_cd]
    refine congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin j => TwoParam) ℂ =>
      (r ^ (-s - 1) : ℝ) • M.compContinuousLinearMap (fun _ => inclZ)) ?_
    dsimp [gV]
    rw [iteratedFDeriv_comp_add_left]
    congr 1
    change (r / R + 0, 0 + (r⁻¹ : ℝ) • z, v / (r : ℂ) + 0) = _
    simp [Complex.real_smul, div_eq_inv_mul]
  have hpu : (r / R, z / (r : ℂ), u / (r : ℂ)) ∈ twoOpenU := by
    have h1 := hseg_K 1 ⟨zero_le_one, le_rfl⟩
    dsimp only at h1
    have heq : (r / R, z / (r : ℂ), (u' + (1 : ℝ) • (u - u')) / (r : ℂ)) = (r / R, z / (r : ℂ), u / (r : ℂ)) := by
      simp
    rw [heq] at h1
    exact hK_sub h1
  have hpu' : (r / R, z / (r : ℂ), u' / (r : ℂ)) ∈ twoOpenU := by
    have h1 := hseg_K 0 ⟨le_rfl, zero_le_one⟩
    dsimp only at h1
    have heq : (r / R, z / (r : ℂ), (u' + (0 : ℝ) • (u - u')) / (r : ℂ)) = (r / R, z / (r : ℂ), u' / (r : ℂ)) := by
      simp
    rw [heq] at h1
    exact hK_sub h1
  have hcd_u : ContDiffAt ℝ (j : ℕ) (pairGrad s R (lift R u)) z := by
    have hzR : ‖z‖ < R / 2 := by linarith
    have hzu : z ≠ u := fun h => by subst h; have := hpu.2.2; simp [twoSqDist] at this
    have hev : pairGrad s R (lift R u) =ᶠ[𝓝 z] fun w => (r ^ (-s - 1) : ℝ) • twoGrad s (r / R, w / (r : ℂ), u / (r : ℂ)) := by
      filter_upwards [(continuous_norm.continuousAt.eventually (gt_mem_nhds hzR)).and (isOpen_ne.mem_nhds hzu)] with w ⟨hwR, hwu⟩
      exact pairGrad_eq_twoGrad s hR hr hwR (by linarith) hwu
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (r / R, w / (r : ℂ), u / (r : ℂ))) z :=
      contDiffAt_const.prodMk ((contDiffAt_id.div_const (r : ℂ)).prodMk contDiffAt_const)
    have hcd_rhs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (r ^ (-s - 1) : ℝ) • twoGrad s (r / R, w / (r : ℂ), u / (r : ℂ))) z :=
      ((twoGrad_contDiffAt s hpu).comp z harg).const_smul (r ^ (-s - 1) : ℝ)
    exact (hcd_rhs.congr_of_eventuallyEq hev).of_le (by exact_mod_cast le_top)
  have hcd_u' : ContDiffAt ℝ (j : ℕ) (pairGrad s R (lift R u')) z := by
    have hzR : ‖z‖ < R / 2 := by linarith
    have hzu' : z ≠ u' := fun h => by subst h; have := hpu'.2.2; simp [twoSqDist] at this
    have hev : pairGrad s R (lift R u') =ᶠ[𝓝 z] fun w => (r ^ (-s - 1) : ℝ) • twoGrad s (r / R, w / (r : ℂ), u' / (r : ℂ)) := by
      filter_upwards [(continuous_norm.continuousAt.eventually (gt_mem_nhds hzR)).and (isOpen_ne.mem_nhds hzu')] with w ⟨hwR, hwu'⟩
      exact pairGrad_eq_twoGrad s hR hr hwR (by linarith) hwu'
    have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => (r / R, w / (r : ℂ), u' / (r : ℂ))) z :=
      contDiffAt_const.prodMk ((contDiffAt_id.div_const (r : ℂ)).prodMk contDiffAt_const)
    have hcd_rhs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (r ^ (-s - 1) : ℝ) • twoGrad s (r / R, w / (r : ℂ), u' / (r : ℂ))) z :=
      ((twoGrad_contDiffAt s hpu').comp z harg).const_smul (r ^ (-s - 1) : ℝ)
    exact (hcd_rhs.congr_of_eventuallyEq hev).of_le (by exact_mod_cast le_top)
  rw [show (fun w => pairGrad s R (lift R u) w - pairGrad s R (lift R u') w) =
      pairGrad s R (lift R u) - pairGrad s R (lift R u') from rfl,
    iteratedFDeriv_sub_apply hcd_u hcd_u',
    hiter_eq u (by linarith) hpu, hiter_eq u' (by linarith) hpu',
    ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  -- Use MVT on `γ(t) = iteratedFDeriv ℝ j (twoGrad s) (r/R, z/r, (u' + t • (u - u')) / r)`.
  let γ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin j => TwoParam) ℂ :=
    fun t => iteratedFDeriv ℝ j (twoGrad s) (r / R, z / (r : ℂ), (u' + t • (u - u')) / (r : ℂ))
  let δv : TwoParam := (0, 0, (u - u') / (r : ℂ))
  have hδv_norm : ‖δv‖ ≤ ‖u - u'‖ / r := by
    simp only [δv, Prod.norm_def, norm_zero, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    simp [max_eq_right (div_nonneg (norm_nonneg (u - u')) hr.le)]
  have hγ_mvt : ‖γ 1 - γ 0‖ ≤ (max M 1 * (‖u - u'‖ / r)) * ‖(1 : ℝ) - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le ?_ ?_ (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · intro t ht
      have hpK := hseg_K t ht
      have hcd_p := twoGrad_contDiffAt s (hK_sub hpK)
      have hdiff_p : DifferentiableAt ℝ (iteratedFDeriv ℝ j (twoGrad s)) (r / R, z / (r : ℂ), (u' + t • (u - u')) / (r : ℂ)) :=
        hcd_p.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
      have hpath : HasDerivAt (fun τ : ℝ => (r / R, z / (r : ℂ), (u' + τ • (u - u')) / (r : ℂ))) δv t := by
        have h1 : HasDerivAt (fun τ : ℝ => u' + τ • (u - u')) (0 + (1 : ℝ) • (u - u')) t :=
          (hasDerivAt_const t u').add ((hasDerivAt_id t).smul_const (u - u'))
        rw [zero_add, one_smul] at h1
        have h2 : HasDerivAt (fun τ : ℝ => (u' + τ • (u - u')) / (r : ℂ)) ((u - u') / (r : ℂ)) t :=
          h1.div_const (r : ℂ)
        exact (hasDerivAt_const t (r / R)).prodMk ((hasDerivAt_const t (z / (r : ℂ))).prodMk h2)
      exact (HasFDerivAt.comp_hasDerivAt t hdiff_p.hasFDerivAt hpath).differentiableAt
    · intro t ht
      set pt : TwoParam := (r / R, z / (r : ℂ), (u' + t • (u - u')) / (r : ℂ))
      have hpK : pt ∈ K := hseg_K t ht
      have hcd_p := twoGrad_contDiffAt s (hK_sub hpK)
      have hdiff_p : DifferentiableAt ℝ (iteratedFDeriv ℝ j (twoGrad s)) pt :=
        hcd_p.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
      have hpath : HasDerivAt (fun τ : ℝ => (r / R, z / (r : ℂ), (u' + τ • (u - u')) / (r : ℂ))) δv t := by
        have h1 : HasDerivAt (fun τ : ℝ => u' + τ • (u - u')) (0 + (1 : ℝ) • (u - u')) t :=
          (hasDerivAt_const t u').add ((hasDerivAt_id t).smul_const (u - u'))
        rw [zero_add, one_smul] at h1
        have h2 : HasDerivAt (fun τ : ℝ => (u' + τ • (u - u')) / (r : ℂ)) ((u - u') / (r : ℂ)) t :=
          h1.div_const (r : ℂ)
        exact (hasDerivAt_const t (r / R)).prodMk ((hasDerivAt_const t (z / (r : ℂ))).prodMk h2)
      have hdγ := HasFDerivAt.comp_hasDerivAt t hdiff_p.hasFDerivAt hpath
      have hdγ' : HasDerivAt γ (fderiv ℝ (iteratedFDeriv ℝ j (twoGrad s)) pt δv) t := hdγ
      rw [hdγ'.deriv]
      have hnorm_fd : ‖fderiv ℝ (iteratedFDeriv ℝ j (twoGrad s)) pt‖ =
          ‖iteratedFDeriv ℝ (j + 1) (twoGrad s) pt‖ :=
        norm_fderiv_iteratedFDeriv
      have hM_bd : ‖iteratedFDeriv ℝ (j + 1) (twoGrad s) pt‖ ≤ max M 1 := by
        have h1 := hM pt hpK
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      calc ‖(fderiv ℝ (iteratedFDeriv ℝ j (twoGrad s)) pt) δv‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ j (twoGrad s)) pt‖ * ‖δv‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (j + 1) (twoGrad s) pt‖ * ‖δv‖ := by rw [hnorm_fd]
        _ ≤ max M 1 * (‖u - u'‖ / r) :=
            mul_le_mul hM_bd hδv_norm (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))
  have hsub_clm : ((γ 1).compContinuousLinearMap (fun _ => inclZ) - (γ 0).compContinuousLinearMap (fun _ => inclZ)) =
      (γ 1 - γ 0).compContinuousLinearMap (fun _ => inclZ) := by
    ext m; simp
  have hγ1 : γ 1 = iteratedFDeriv ℝ j (twoGrad s) (r / R, z / (r : ℂ), u / (r : ℂ)) := by
    simp [γ]
  have hγ0 : γ 0 = iteratedFDeriv ℝ j (twoGrad s) (r / R, z / (r : ℂ), u' / (r : ℂ)) := by
    simp [γ]
  rw [← hγ1, ← hγ0, hsub_clm]
  have hcomp_bd : ‖(γ 1 - γ 0).compContinuousLinearMap (fun _ => inclZ)‖ ≤ ‖γ 1 - γ 0‖ * r⁻¹ ^ j := by
    calc ‖(γ 1 - γ 0).compContinuousLinearMap (fun _ => inclZ)‖
        ≤ ‖γ 1 - γ 0‖ * ∏ _i : Fin j, ‖inclZ‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖γ 1 - γ 0‖ * ‖inclZ‖ ^ j := by simp
      _ ≤ ‖γ 1 - γ 0‖ * (r⁻¹) ^ j := by gcongr
  calc r ^ (-s - 1) * ‖(γ 1 - γ 0).compContinuousLinearMap (fun _ => inclZ)‖
      ≤ r ^ (-s - 1) * (‖γ 1 - γ 0‖ * r⁻¹ ^ j) := by gcongr
    _ ≤ r ^ (-s - 1) * ((max M 1 * (‖u - u'‖ / r)) * ‖(1 : ℝ) - 0‖ * r⁻¹ ^ j) := by gcongr
    _ = max M 1 * ‖u - u'‖ * (r ^ (-s - 1) * r⁻¹ * r⁻¹ ^ j) := by norm_num; ring
    _ = max M 1 * ‖u - u'‖ * r ^ (-s - (j : ℝ) - 2) := by
        congr 1
        have h1 : r⁻¹ = r ^ (-1 : ℝ) := (Real.rpow_neg_one r).symm
        have h2 : r⁻¹ ^ j = r ^ (-(j : ℝ)) := by
          rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
        rw [h2, h1, ← Real.rpow_add hr, ← Real.rpow_add hr]
        congr 1; ring

/-! ### 2. Near matched pairs Lipschitz bound (`O(‖u - u'‖)`) -/

theorem norm_pairGrad_sub_near_le (s : ℝ) {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R : ℝ}, 10 * H ≤ R → ∀ {z u u' : ℂ}, ‖z‖ ≤ H → ‖u‖ ≤ 4 * H → ‖u'‖ ≤ 4 * H →
        δ ≤ ‖z - u‖ → ‖u - u'‖ ≤ δ / 2 →
        ‖pairGrad s R (lift R u) z - pairGrad s R (lift R u') z‖ ≤ C * ‖u - u'‖ := by
  let K : Set TwoParam :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ 1 / (10 * H) ∧ ‖p.2.1‖ ≤ H ∧ ‖p.2.2‖ ≤ 4 * H ∧ δ / 2 ≤ ‖p.2.1 - p.2.2‖}
  have hK_comp : IsCompact K := by
    have hbox : IsCompact (Set.Icc (0 : ℝ) (1 / (10 * H)) ×ˢ
        (Metric.closedBall (0 : ℂ) H ×ˢ Metric.closedBall (0 : ℂ) (4 * H))) :=
      isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    refine hbox.of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le (continuous_fst.comp continuous_snd).norm continuous_const).inter
            ((isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const).inter
              (isClosed_le continuous_const ((continuous_fst.comp continuous_snd).sub
                (continuous_snd.comp continuous_snd)).norm))))
    · intro p ⟨h1, h2, h3, h4, _⟩
      exact ⟨⟨h1, h2⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using h3,
        by simpa [Metric.mem_closedBall, dist_zero_right] using h4⟩
  have hK_sub : K ⊆ twoOpenU := by
    intro p ⟨h1, h2, h3, h4, h5⟩
    have hαH : p.1 * H ≤ 1 / 10 := by
      have : p.1 * (10 * H) ≤ 1 := (le_div_iff₀ (by positivity)).mp h2
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have : p.1 * ‖p.2.1‖ ≤ 1 / 10 := (mul_le_mul_of_nonneg_left h3 h1).trans hαH
      nlinarith [mul_nonneg h1 (norm_nonneg p.2.1)]
    · have : p.1 * ‖p.2.2‖ ≤ 4 / 10 := by
        have := mul_le_mul_of_nonneg_left h4 h1
        linarith
      nlinarith [mul_nonneg h1 (norm_nonneg p.2.2)]
    · have hpos : 0 < ‖p.2.1 - p.2.2‖ ^ 2 := by nlinarith
      linarith [twoSqDist_ge_norm_sq p.1 p.2.1 p.2.2]
  have hcont : ContinuousOn (fun p : TwoParam => ‖fderiv ℝ (twoGrad s) p‖) K := by
    intro p hp
    exact ((twoGrad_contDiffAt s (hK_sub hp)).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro R hR z u u' hz hu hu' hzu huu'
  have hRpos : 0 < R := by linarith
  have hzu' : δ / 2 ≤ ‖z - u'‖ := by
    have := norm_sub_le (z - u) (u' - u)
    have heq : (z - u) - (u' - u) = z - u' := by ring
    rw [heq, norm_sub_rev u' u] at this
    have htri := norm_add_le (z - u') (u' - u)
    have heq2 : (z - u') + (u' - u) = z - u := by ring
    rw [heq2, norm_sub_rev u' u] at htri
    linarith
  have h1 := pairGrad_eq_twoGrad s hRpos one_pos (by linarith : ‖z‖ < R / 2) (by linarith : ‖u‖ ≤ R / 2)
    (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
  have h2 := pairGrad_eq_twoGrad s hRpos one_pos (by linarith : ‖z‖ < R / 2) (by linarith : ‖u'‖ ≤ R / 2)
    (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
  simp only [Real.one_rpow, one_smul, Complex.ofReal_one, div_one] at h1 h2
  rw [h1, h2]
  let γ : ℝ → ℂ := fun t => twoGrad s (1 / R, z, u' + t • (u - u'))
  have hseg_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / R, z, u' + t • (u - u')) ∈ K := by
    intro t ht
    refine ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by positivity) hR, hz, ?_, ?_⟩
    · have : u' + t • (u - u') = (1 - t) • u' + t • u := by rw [sub_smul, one_smul, smul_sub]; ring
      rw [this]
      calc ‖(1 - t) • u' + t • u‖
          ≤ ‖(1 - t) • u'‖ + ‖t • u‖ := norm_add_le _ _
        _ = (1 - t) * ‖u'‖ + t * ‖u‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * (4 * H) + t * (4 * H) := by nlinarith [ht.1, ht.2]
        _ = 4 * H := by ring
    · have htri := norm_add_le (z - (u' + t • (u - u'))) ((u' + t • (u - u')) - u)
      have heq : (z - (u' + t • (u - u'))) + ((u' + t • (u - u')) - u) = z - u := by ring
      rw [heq] at htri
      have hvu : ‖(u' + t • (u - u')) - u‖ ≤ δ / 2 := by
        have : (u' + t • (u - u')) - u = (t - 1) • (u - u') := by rw [sub_smul, one_smul]; ring
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
        nlinarith [ht.1, norm_nonneg (u - u')]
      linarith
  have hmvt : ‖γ 1 - γ 0‖ ≤ (max M 1 * ‖u - u'‖) * ‖(1 : ℝ) - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le ?_ ?_ (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · intro t ht
      have hdiff := (twoGrad_contDiffAt s (hK_sub (hseg_K t ht))).differentiableAt (by simp)
      have hpath : HasDerivAt (fun τ : ℝ => (1 / R, z, u' + τ • (u - u'))) (0, 0, u - u') t := by
        have h1 : HasDerivAt (fun τ : ℝ => u' + τ • (u - u')) (0 + (1 : ℝ) • (u - u')) t :=
          (hasDerivAt_const t u').add ((hasDerivAt_id t).smul_const (u - u'))
        rw [zero_add, one_smul] at h1
        exact (hasDerivAt_const t (1 / R)).prodMk ((hasDerivAt_const t z).prodMk h1)
      exact (hdiff.hasFDerivAt.comp_hasDerivAt t hpath).differentiableAt
    · intro t ht
      have hpK := hseg_K t ht
      have hdiff := (twoGrad_contDiffAt s (hK_sub hpK)).differentiableAt (by simp)
      have hpath : HasDerivAt (fun τ : ℝ => (1 / R, z, u' + τ • (u - u'))) (0, 0, u - u') t := by
        have h1 : HasDerivAt (fun τ : ℝ => u' + τ • (u - u')) (0 + (1 : ℝ) • (u - u')) t :=
          (hasDerivAt_const t u').add ((hasDerivAt_id t).smul_const (u - u'))
        rw [zero_add, one_smul] at h1
        exact (hasDerivAt_const t (1 / R)).prodMk ((hasDerivAt_const t z).prodMk h1)
      have hdγ := hdiff.hasFDerivAt.comp_hasDerivAt t hpath
      have hdγ' : HasDerivAt γ (fderiv ℝ (twoGrad s) (1 / R, z, u' + t • (u - u')) (0, 0, u - u')) t := hdγ
      rw [hdγ'.deriv]
      have hM_bd : ‖fderiv ℝ (twoGrad s) (1 / R, z, u' + t • (u - u'))‖ ≤ max M 1 := by
        have h1 := hM _ hpK
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      have hdn : ‖((0 : ℝ), (0 : ℂ), u - u')‖ = ‖u - u'‖ := by
        simp [Prod.norm_def]
      calc ‖fderiv ℝ (twoGrad s) _ (0, 0, u - u')‖
          ≤ ‖fderiv ℝ (twoGrad s) _‖ * ‖((0 : ℝ), (0 : ℂ), u - u')‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (twoGrad s) _‖ * ‖u - u'‖ := by rw [hdn]
        _ ≤ max M 1 * ‖u - u'‖ := by gcongr
  simpa [γ] using hmvt

/-! ### 3. Sequential convergence of `pairGrad` and difference quotients as `R → ∞` (for R2) -/

theorem pairGrad_tendsto_euclGrad (s : ℝ) {R : ℕ → ℝ} {z u : ℕ → ℂ} {z₀ u₀ : ℂ}
    (hR : Tendsto R atTop atTop) (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 u₀))
    (hne : z₀ ≠ u₀) :
    Tendsto (fun k => pairGrad s (R k) (lift (R k) (u k)) (z k)) atTop (𝓝 (euclGrad s u₀ z₀)) := by
  have hp0 : ((0 : ℝ), z₀, u₀) ∈ twoOpenU := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [twoSqDist_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hcont : ContinuousAt (twoGrad s) (0, z₀, u₀) :=
    (twoGrad_contDiffAt s hp0).continuousAt
  have hinv : Tendsto (fun k => 1 / R k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hR
  have hlim : Tendsto (fun k => twoGrad s (1 / R k, z k, u k)) atTop (𝓝 (twoGrad s (0, z₀, u₀))) :=
    hcont.tendsto.comp (hinv.prodMk_nhds (hz.prodMk_nhds hu))
  rw [twoGrad_zero s hne] at hlim
  refine hlim.congr' ?_
  have hev_R : ∀ᶠ k in atTop, 0 < R k := hR.eventually (eventually_gt_atTop 0)
  have hev_z : ∀ᶠ k in atTop, ‖z k‖ < ‖z₀‖ + 1 :=
    (continuous_norm.continuousAt.tendsto.comp hz).eventually (gt_mem_nhds (by linarith))
  have hev_u : ∀ᶠ k in atTop, ‖u k‖ < ‖u₀‖ + 1 :=
    (continuous_norm.continuousAt.tendsto.comp hu).eventually (gt_mem_nhds (by linarith))
  have hev_Rbig : ∀ᶠ k in atTop, 2 * (max ‖z₀‖ ‖u₀‖ + 1) < R k :=
    hR.eventually (eventually_gt_atTop _)
  have hev_ne : ∀ᶠ k in atTop, z k ≠ u k :=
    (hz.sub hu).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)) |>.mono fun _ h => sub_ne_zero.mp h
  filter_upwards [hev_R, hev_z, hev_u, hev_Rbig, hev_ne] with k hRk hzk huk hRb hnek
  have h1 := pairGrad_eq_twoGrad s hRk one_pos
    (by linarith [le_max_left ‖z₀‖ ‖u₀‖] : ‖z k‖ < R k / 2)
    (by linarith [le_max_right ‖z₀‖ ‖u₀‖] : ‖u k‖ ≤ R k / 2) hnek
  simpa using h1.symm

theorem pairGrad_diff_tendsto_euclDipole (s : ℝ) {R d : ℕ → ℝ} {z u v : ℕ → ℂ} {z₀ u₀ w₀ : ℂ}
    (hR : Tendsto R atTop atTop) (hd_pos : ∀ᶠ k in atTop, 0 < d k) (_hd0 : Tendsto d atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 u₀))
    (hw : Tendsto (fun k => (d k)⁻¹ • (u k - v k)) atTop (𝓝 w₀)) (hne : z₀ ≠ u₀) :
    Tendsto (fun k => (d k)⁻¹ • (pairGrad s (R k) (lift (R k) (u k)) (z k) -
      pairGrad s (R k) (lift (R k) (v k)) (z k))) atTop (𝓝 (euclDipole s u₀ w₀ z₀)) := by
  have hp0 : ((0 : ℝ), z₀, u₀) ∈ twoOpenU := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [twoSqDist_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  -- Identify `fderiv ℝ (twoGrad s) (0, z₀, u₀) (0, 0, w₀)` with `euclDipole s u₀ w₀ z₀`.
  have hdip_eq : fderiv ℝ (twoGrad s) (0, z₀, u₀) (0, 0, w₀) = euclDipole s u₀ w₀ z₀ := by
    let inclU : ℂ →L[ℝ] TwoParam :=
      (0 : ℂ →L[ℝ] ℝ).prod ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ))
    have hfd_p : HasFDerivAt (twoGrad s) (fderiv ℝ (twoGrad s) (0, z₀, u₀)) (0, z₀, u₀) :=
      ((twoGrad_contDiffAt s hp0).differentiableAt (by simp)).hasFDerivAt
    have hpath : HasFDerivAt (fun w : ℂ => ((0 : ℝ), z₀, w)) inclU u₀ := by
      have h1 : HasFDerivAt (fun w : ℂ => ((0 : ℝ), z₀, (0 : ℂ)) + inclU w) ((0 : ℂ →L[ℝ] TwoParam) + inclU) u₀ :=
        (hasFDerivAt_const ((0 : ℝ), z₀, (0 : ℂ)) u₀).add inclU.hasFDerivAt
      rw [zero_add] at h1
      have heq : (fun w : ℂ => ((0 : ℝ), z₀, (0 : ℂ)) + inclU w) = fun w => ((0 : ℝ), z₀, w) := by
        ext w <;> simp [inclU]
      rwa [heq] at h1
    have hcomp : HasFDerivAt (fun w : ℂ => twoGrad s (0, z₀, w)) ((fderiv ℝ (twoGrad s) (0, z₀, u₀)).comp inclU) u₀ := by
      simpa [Function.comp_def] using HasFDerivAt.comp u₀ hfd_p hpath
    have hev : (fun w => twoGrad s (0, z₀, w)) =ᶠ[𝓝 u₀] fun w => euclGrad s w z₀ := by
      filter_upwards [Filter.Eventually.mono (isOpen_ne.mem_nhds hne.symm) fun _ h => h.symm] with w hw
      exact twoGrad_zero s hw
    unfold euclDipole
    rw [← hev.fderiv_eq, hcomp.fderiv]
    simp [inclU]
  -- Now prove convergence using uniform continuity of `fderiv ℝ (twoGrad s)` near `(0, z₀, u₀)`.
  rw [← hdip_eq, Metric.tendsto_nhds]
  intro ε hε
  have hcont_fd : ContinuousAt (fderiv ℝ (twoGrad s)) (0, z₀, u₀) :=
    (twoGrad_contDiffAt s hp0).continuousAt_fderiv (by simp)
  set M_w := ‖w₀‖ + 1
  have hMw : 0 < M_w := by positivity
  -- Choose `δ₁ > 0` so `ball (0, z₀, u₀) δ₁ ⊆ twoOpenU` and `‖fderiv (twoGrad s) q - fderiv (twoGrad s) p0‖ < ε / (2 * M_w)`.
  obtain ⟨δ₁, hδ₁, hball_U⟩ := Metric.isOpen_iff.mp twoOpenU_isOpen (0, z₀, u₀) hp0
  obtain ⟨δ₂, hδ₂, hball_fd⟩ := Metric.continuousAt_iff.mp hcont_fd (ε / (4 * M_w)) (by positivity)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hinv : Tendsto (fun k => 1 / R k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hR
  have hev_R : ∀ᶠ k in atTop, 0 < R k := hR.eventually (eventually_gt_atTop 0)
  have hev_Rb : ∀ᶠ k in atTop, 2 * (max ‖z₀‖ ‖u₀‖ + 2) < R k := hR.eventually (eventually_gt_atTop _)
  have hev_α : ∀ᶠ k in atTop, dist (1 / R k) 0 < δ := hinv.eventually (Metric.ball_mem_nhds 0 hδ)
  have hev_z : ∀ᶠ k in atTop, dist (z k) z₀ < min δ 1 := hz.eventually (Metric.ball_mem_nhds z₀ (lt_min hδ one_pos))
  have hev_u : ∀ᶠ k in atTop, dist (u k) u₀ < min δ 1 := hu.eventually (Metric.ball_mem_nhds u₀ (lt_min hδ one_pos))
  have hev_v : ∀ᶠ k in atTop, dist (v k) u₀ < min δ 1 := hv.eventually (Metric.ball_mem_nhds u₀ (lt_min hδ one_pos))
  have hev_w : ∀ᶠ k in atTop, ‖(d k)⁻¹ • (u k - v k) - w₀‖ < min 1 (ε / (4 * (‖fderiv ℝ (twoGrad s) (0, z₀, u₀)‖ + 1))) := by
    have hpos : 0 < min 1 (ε / (4 * (‖fderiv ℝ (twoGrad s) (0, z₀, u₀)‖ + 1))) := by positivity
    exact (Metric.tendsto_nhds.mp hw _ hpos).mono fun _ h => by simpa [dist_eq_norm] using h
  have hev_ne_u : ∀ᶠ k in atTop, z k ≠ u k :=
    (hz.sub hu).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)) |>.mono fun _ h => sub_ne_zero.mp h
  have hev_ne_v : ∀ᶠ k in atTop, z k ≠ v k :=
    (hz.sub hv).eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne)) |>.mono fun _ h => sub_ne_zero.mp h
  filter_upwards [hd_pos, hev_R, hev_Rb, hev_α, hev_z, hev_u, hev_v, hev_w, hev_ne_u, hev_ne_v] with
    k hdk hRk hRb hαk hzk huk hvk hwk hneu hnev
  have hzk_n : ‖z k‖ < R k / 2 := by
    have h1 : ‖z k - z₀‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le hzk (min_le_right _ _)
    have h2 : ‖z k‖ ≤ ‖z₀‖ + ‖z k - z₀‖ := by
      have := norm_add_le z₀ (z k - z₀); rwa [add_sub_cancel] at this
    linarith [le_max_left ‖z₀‖ ‖u₀‖]
  have huk_n : ‖u k‖ ≤ R k / 2 := by
    have h1 : ‖u k - u₀‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le huk (min_le_right _ _)
    have h2 : ‖u k‖ ≤ ‖u₀‖ + ‖u k - u₀‖ := by
      have := norm_add_le u₀ (u k - u₀); rwa [add_sub_cancel] at this
    linarith [le_max_right ‖z₀‖ ‖u₀‖]
  have hvk_n : ‖v k‖ ≤ R k / 2 := by
    have h1 : ‖v k - u₀‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le hvk (min_le_right _ _)
    have h2 : ‖v k‖ ≤ ‖u₀‖ + ‖v k - u₀‖ := by
      have := norm_add_le u₀ (v k - u₀); rwa [add_sub_cancel] at this
    linarith [le_max_right ‖z₀‖ ‖u₀‖]
  have hp1 := pairGrad_eq_twoGrad s hRk one_pos hzk_n huk_n hneu
  have hp2 := pairGrad_eq_twoGrad s hRk one_pos hzk_n hvk_n hnev
  simp only [Real.one_rpow, one_smul, Complex.ofReal_one, div_one] at hp1 hp2
  rw [hp1, hp2, dist_eq_norm]
  let A := fderiv ℝ (twoGrad s) (0, z₀, u₀)
  let g : ℝ → ℂ := fun t =>
    twoGrad s (1 / R k, z k, v k + t • (u k - v k)) - t • A (0, 0, u k - v k)
  have hseg_dist : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (1 / R k, z k, v k + t • (u k - v k)) (0, z₀, u₀) < δ := by
    intro t ht
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt hαk (max_lt (lt_of_lt_of_le hzk (min_le_left _ _)) ?_)
    have hcvx : v k + t • (u k - v k) - u₀ = (1 - t) • (v k - u₀) + t • (u k - u₀) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [dist_eq_norm, hcvx]
    have hv1 : ‖v k - u₀‖ < δ := by simpa [dist_eq_norm] using lt_of_lt_of_le hvk (min_le_left _ _)
    have hu1 : ‖u k - u₀‖ < δ := by simpa [dist_eq_norm] using lt_of_lt_of_le huk (min_le_left _ _)
    calc ‖(1 - t) • (v k - u₀) + t • (u k - u₀)‖
        ≤ ‖(1 - t) • (v k - u₀)‖ + ‖t • (u k - u₀)‖ := norm_add_le _ _
      _ = (1 - t) * ‖v k - u₀‖ + t * ‖u k - u₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
      _ < (1 - t) * δ + t * δ := by
          by_cases ht0 : t = 0
          · subst ht0; linarith
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            nlinarith [ht.2]
      _ = δ := by ring
  have hmvt : ‖g 1 - g 0‖ ≤ (ε / (4 * M_w) * ‖u k - v k‖) * ‖(1 : ℝ) - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le ?_ ?_ (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    · intro t ht
      have hdt := hseg_dist t ht
      have hmem : (1 / R k, z k, v k + t • (u k - v k)) ∈ twoOpenU :=
        hball_U (lt_of_lt_of_le hdt (min_le_left _ _))
      have hdiff := (twoGrad_contDiffAt s hmem).differentiableAt (by simp)
      have hpath : HasDerivAt (fun τ : ℝ => (1 / R k, z k, v k + τ • (u k - v k))) (0, 0, u k - v k) t := by
        have h1 : HasDerivAt (fun τ : ℝ => v k + τ • (u k - v k)) (0 + (1 : ℝ) • (u k - v k)) t :=
          (hasDerivAt_const t (v k)).add ((hasDerivAt_id t).smul_const (u k - v k))
        rw [zero_add, one_smul] at h1
        exact (hasDerivAt_const t (1 / R k)).prodMk ((hasDerivAt_const t (z k)).prodMk h1)
      have hlin : HasDerivAt (fun τ : ℝ => τ • A (0, 0, u k - v k)) ((1 : ℝ) • A (0, 0, u k - v k)) t :=
        (hasDerivAt_id t).smul_const (A (0, 0, u k - v k))
      rw [one_smul] at hlin
      exact ((hdiff.hasFDerivAt.comp_hasDerivAt t hpath).sub hlin).differentiableAt
    · intro t ht
      have hdt := hseg_dist t ht
      have hmem : (1 / R k, z k, v k + t • (u k - v k)) ∈ twoOpenU :=
        hball_U (lt_of_lt_of_le hdt (min_le_left _ _))
      have hdiff := (twoGrad_contDiffAt s hmem).differentiableAt (by simp)
      have hpath : HasDerivAt (fun τ : ℝ => (1 / R k, z k, v k + τ • (u k - v k))) (0, 0, u k - v k) t := by
        have h1 : HasDerivAt (fun τ : ℝ => v k + τ • (u k - v k)) (0 + (1 : ℝ) • (u k - v k)) t :=
          (hasDerivAt_const t (v k)).add ((hasDerivAt_id t).smul_const (u k - v k))
        rw [zero_add, one_smul] at h1
        exact (hasDerivAt_const t (1 / R k)).prodMk ((hasDerivAt_const t (z k)).prodMk h1)
      have hlin : HasDerivAt (fun τ : ℝ => τ • A (0, 0, u k - v k)) ((1 : ℝ) • A (0, 0, u k - v k)) t :=
        (hasDerivAt_id t).smul_const (A (0, 0, u k - v k))
      rw [one_smul] at hlin
      have hdg := (hdiff.hasFDerivAt.comp_hasDerivAt t hpath).sub hlin
      have hdg' : HasDerivAt g (fderiv ℝ (twoGrad s) (1 / R k, z k, v k + t • (u k - v k)) (0, 0, u k - v k) -
          A (0, 0, u k - v k)) t := hdg
      rw [hdg'.deriv]
      have hfd_close : ‖fderiv ℝ (twoGrad s) (1 / R k, z k, v k + t • (u k - v k)) - A‖ < ε / (4 * M_w) := by
        simpa [dist_eq_norm, A] using hball_fd (lt_of_lt_of_le hdt (min_le_right _ _))
      have hdn : ‖((0 : ℝ), (0 : ℂ), u k - v k)‖ = ‖u k - v k‖ := by
        simp [Prod.norm_def]
      calc ‖(fderiv ℝ (twoGrad s) _ - A) (0, 0, u k - v k)‖
          ≤ ‖fderiv ℝ (twoGrad s) _ - A‖ * ‖((0 : ℝ), (0 : ℂ), u k - v k)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (twoGrad s) _ - A‖ * ‖u k - v k‖ := by rw [hdn]
        _ ≤ ε / (4 * M_w) * ‖u k - v k‖ := by gcongr
  have hg_eq : g 1 - g 0 = (twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k)) -
      A (0, 0, u k - v k) := by
    simp only [g, one_smul, zero_smul, sub_zero, add_zero, add_sub_cancel]
    ring
  rw [hg_eq] at hmvt
  have hwk_n : ‖(d k)⁻¹ • (u k - v k)‖ ≤ M_w := by
    have h1 : ‖(d k)⁻¹ • (u k - v k) - w₀‖ < 1 := lt_of_lt_of_le hwk (min_le_left _ _)
    have h2 := norm_add_le w₀ ((d k)⁻¹ • (u k - v k) - w₀)
    have heq : w₀ + ((d k)⁻¹ • (u k - v k) - w₀) = (d k)⁻¹ • (u k - v k) := by ring
    rw [heq] at h2
    linarith
  have hterm1 : ‖(d k)⁻¹ • (twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k)) -
      A (0, 0, (d k)⁻¹ • (u k - v k))‖ ≤ ε / 4 := by
    have hsm : (d k)⁻¹ • ((twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k)) - A (0, 0, u k - v k)) =
        (d k)⁻¹ • (twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k)) -
          A (0, 0, (d k)⁻¹ • (u k - v k)) := by
      rw [smul_sub, ← A.map_smul]; simp
    rw [← hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdk.le)]
    have hnorm_uv : (d k)⁻¹ * ‖u k - v k‖ = ‖(d k)⁻¹ • (u k - v k)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdk.le)]
    calc (d k)⁻¹ * ‖twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k) - A (0, 0, u k - v k)‖
        ≤ (d k)⁻¹ * (ε / (4 * M_w) * ‖u k - v k‖ * ‖(1 : ℝ) - 0‖) := by gcongr
      _ = ε / (4 * M_w) * ((d k)⁻¹ * ‖u k - v k‖) := by norm_num; ring
      _ = ε / (4 * M_w) * ‖(d k)⁻¹ • (u k - v k)‖ := by rw [hnorm_uv]
      _ ≤ ε / (4 * M_w) * M_w := by gcongr
      _ = ε / 4 := by field_simp [hMw.ne']
  have hterm2 : ‖A (0, 0, (d k)⁻¹ • (u k - v k)) - A (0, 0, w₀)‖ < ε / 4 := by
    rw [← A.map_sub]
    have hsub_p : ((0 : ℝ), (0 : ℂ), (d k)⁻¹ • (u k - v k)) - (0, 0, w₀) =
        (0, 0, (d k)⁻¹ • (u k - v k) - w₀) := by simp
    rw [hsub_p]
    have hdn : ‖((0 : ℝ), (0 : ℂ), (d k)⁻¹ • (u k - v k) - w₀)‖ = ‖(d k)⁻¹ • (u k - v k) - w₀‖ := by
      simp [Prod.norm_def]
    have hwk2 : ‖(d k)⁻¹ • (u k - v k) - w₀‖ < ε / (4 * (‖A‖ + 1)) :=
      lt_of_lt_of_le hwk (min_le_right _ _)
    calc ‖A (0, 0, (d k)⁻¹ • (u k - v k) - w₀)‖
        ≤ ‖A‖ * ‖((0 : ℝ), (0 : ℂ), (d k)⁻¹ • (u k - v k) - w₀)‖ := A.le_opNorm _
      _ = ‖A‖ * ‖(d k)⁻¹ • (u k - v k) - w₀‖ := by rw [hdn]
      _ ≤ (‖A‖ + 1) * ‖(d k)⁻¹ • (u k - v k) - w₀‖ := by nlinarith [norm_nonneg ((d k)⁻¹ • (u k - v k) - w₀)]
      _ < (‖A‖ + 1) * (ε / (4 * (‖A‖ + 1))) := by gcongr
      _ = ε / 4 := by field_simp [show ‖A‖ + 1 ≠ 0 by positivity]
  have htri := norm_add_le
    ((d k)⁻¹ • (twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k)) - A (0, 0, (d k)⁻¹ • (u k - v k)))
    (A (0, 0, (d k)⁻¹ • (u k - v k)) - A (0, 0, w₀))
  have heq_f : ((d k)⁻¹ • (twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k)) - A (0, 0, (d k)⁻¹ • (u k - v k))) +
      (A (0, 0, (d k)⁻¹ • (u k - v k)) - A (0, 0, w₀)) =
      (d k)⁻¹ • (twoGrad s (1 / R k, z k, u k) - twoGrad s (1 / R k, z k, v k)) - A (0, 0, w₀) := by ring
  rw [heq_f] at htri
  linarith

end GeoAnnular
end

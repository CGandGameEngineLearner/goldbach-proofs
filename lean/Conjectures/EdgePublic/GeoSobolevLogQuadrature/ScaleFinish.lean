import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleGreen
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleLocal

noncomputable section
namespace GSQ
open Filter Topology
open scoped ContDiff

namespace EllScale

variable {L s W T t C M : ℝ} {ξ p q d : ℂ} {f : ℂ → ℝ}

lemma decay_of_scale (hC : 0 < C) (hM : 16*C ≤ M) (hL : 0 < L) (ht : 1 ≤ t)
    {u : ℝ} (hu : t^4 * |u| ≤ C * amp L t) :
    |u| ≤ M/L^2 * (1+t)^(-(3:ℝ)) := by
  have htp : 0 < t := by linarith
  have hb : 0 < 1+t := by linarith
  have h1 : (1+t)^4 ≤ 16*t^4 := by
    have h2 := pow_le_pow_left₀ hb.le (by linarith : 1+t ≤ 2*t) 4
    norm_num [mul_pow] at h2
    exact h2
  have h2 : C*(1+t)^4 ≤ M*t^4 := by
    calc
      _ ≤ C*(16*t^4) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = 16*C*t^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos htp 4)
  refine hu.trans ?_
  rw [amp, Real.rpow_neg hb.le, Real.rpow_ofNat]
  field_simp
  nlinarith only [h2]

lemma micro_amp (hC : 0 < C) (hM : 3*C ≤ M) (hL : 0 < L) (ht : t < 2) :
    amp L t * C ≤ M/L^2 := by
  rw [amp, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity : 0 < L^2)]
  nlinarith

lemma micro_bound (hf : ContDiff ℝ ∞ f) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    (h : Ok L s W T ξ) (hC : 0 < C) (hM : 3*C ≤ M)
    (hb : ∀ a ∈ box, |raw ξ f ((0,0),a)| ≤ C)
    (hne : p ≠ q) (hr : ‖p-q‖ < 2) :
    |ellErr s ξ W T f p q| ≤ M/L^2 := by
  by_cases hp : 8*T ≤ ‖p‖
  · rw [err_out h hsup (by linarith [h.tp] : 7*T ≤ ‖p‖), abs_zero]
    exact div_nonneg (by linarith) (sq_nonneg _)
  let t := ‖q-p‖
  let d := ellDir (q-p)
  have hd0 := sub_ne_zero.mpr hne.symm
  have ht : 0 < t := norm_pos_iff.mpr hd0
  have hd : ‖d‖ = 1 := ellDir_unit hd0
  have ht2 : t < 2 := by rw [norm_sub_rev] at hr; exact hr
  have htw : t ≤ 5*W := by linarith [h.large,h.ww]
  have hpack := pack_mem h ht htw (le_of_not_ge hp) hd
  have he : p + t*d = q := by
    unfold t d
    rw [ellDir_mul hd0, add_sub_cancel]
  have hv1 : 1/2 ≤ ‖d + (0:ℂ) - 0‖ := by simp [hd]; norm_num
  have hv2 : ‖d + (0:ℂ) - 0‖ ≤ 2 := by simp [hd]
  have hu := err_identity h hf ht htw p d (0,0) hv1 hv2
  simp only [he, smul_zero, add_zero] at hu
  rw [hu, abs_mul, abs_of_pos (amp_pos h.lp ht)]
  exact (mul_le_mul_of_nonneg_left (hb _ hpack) (amp_pos h.lp ht).le).trans
    (micro_amp hC hM h.lp ht2)

lemma lap_bound (hf : ContDiff ℝ ∞ f) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    (h : Ok L s W T ξ) (hC : 0 < C) (hM : 16*C ≤ M)
    (hb : ∀ a ∈ box, ∀ (H : ℂ → ℂ → ℝ) (p q : ℂ) (t A : ℝ),
      (∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), H (p + t • z.1) (q + t • z.2) = A * trim ξ f (z,a)) →
      t^4 * |lapPair H p q| ≤ C * |A|)
    (p q : ℂ) :
    |lapPair (ellCutErr s ξ W T f) p q| ≤ (M/L^2) * (1+‖p-q‖)^(-(3:ℝ)) := by
  have hMp : 0 < M := by linarith
  rw [norm_sub_rev]
  by_cases hp : 8*T ≤ ‖p‖
  · rw [cut_pair_out h hsup hp, abs_zero]
    positivity
  by_cases hq : 5*W < ‖q-p‖
  · rw [cut_pair_far h hf hq, abs_zero]
    positivity
  by_cases hr : ‖q-p‖ < 1
  · rw [cut_pair_micro s ξ W T f hr, abs_zero]
    positivity
  let t := ‖q-p‖
  let d := ellDir (q-p)
  have ht1 : 1 ≤ t := le_of_not_gt hr
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have htW : t ≤ 5*W := le_of_not_gt hq
  have hn : q-p ≠ 0 := norm_pos_iff.mp ht
  have hd : ‖d‖ = 1 := ellDir_unit hn
  have hpack := pack_mem h ht htW (le_of_not_ge hp) hd
  have hu := hb _ hpack _ _ _ _ _ (cut_rescale h hf ht htW p hd)
  have he : p + t*d = q := by
    unfold t d
    rw [ellDir_mul hn, add_sub_cancel]
  rw [he, abs_of_pos (amp_pos h.lp ht)] at hu
  exact decay_of_scale hC hM h.lp ht1 hu

end EllScale

theorem ellScale {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hsup : ∀ u, 4 < ‖u‖ → f u = 0)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∃ M U : ℝ, 0 < M ∧ 1 ≤ U ∧
      ∀ L s : ℝ, U ≤ L → |s| = 1/L →
      let J := ellErr s ξ (L^4) (L^16) f
      let H := ellCutErr s ξ (L^4) (L^16) f
      GreenPairData H 0 (128*L^16) ∧
      (∀ p q, p ≠ q → ‖p-q‖ < 2 → |J p q| ≤ M/L^2) ∧
      (∀ p q, |lapPair H p q| ≤ (M/L^2) * (1+‖p-q‖)^(-(3:ℝ))) := by
  obtain ⟨C,hC,hc⟩ := EllScale.raw_bound hf hξ
  obtain ⟨D,hD,hd⟩ := EllScale.trim_bound hf hξ
  refine ⟨max (3*C) (16*D),4,by positivity,by norm_num,?_⟩
  intro L s hL hs
  have h := EllScale.ok_large hL hs hξ
  exact ⟨EllScale.scale_green h hf hsup,
    fun _ _ => EllScale.micro_bound hf hsup h hC (le_max_left _ _) hc,
    EllScale.lap_bound hf hsup h hD (le_max_right _ _) hd⟩

end GSQ

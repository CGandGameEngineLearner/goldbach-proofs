import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ShearGain
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ResidualTarget
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.MoveFinal
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleFinish

noncomputable section
namespace GSQ
open MeasureTheory
open scoped ContDiff

variable {n : ℕ} {D C R L T W : ℝ} {ξ : ℂ} {f g : ℂ → ℝ}

lemma spinRate_profile (hc : Competition) (hs : ScaleLaw) (hD : 0 < D) (hC : 0 < C)
    (hξ : ‖ξ‖ = 1) {H : ℂ → ℝ} (hd : ContDiff ℝ ∞ H) :
    SpinRate D C ξ (fun R T z => T^2 * (deriv (profile R T) (‖z‖^2) * H z)) := by
  obtain ⟨hf0,hf1,hf2⟩ := spinF_smooth hd
  have h0 := spinRate_fixed hc hs hD hC hξ hf0 (fun z hz => (spinF_support H z hz).1)
  have h1 := spinRate_fixed hc hs hD hC hξ hf1 (fun z hz => (spinF_support H z hz).2.1)
  have h2 := spinRate_fixed hc hs hD hC hξ hf2 (fun z hz => (spinF_support H z hz).2.2)
  obtain ⟨A,U,hA,hU,h⟩ := (h0.add (h1.factor smallParam smallParam_le)).add
    (h2.factor (fun R T => smallParam R T ^ 2) smallParam_sq)
  refine ⟨A,U,hA,hU,?_⟩
  intro n x R hx L hl hr
  have hp : 0 < L := by linarith
  dsimp only
  simp only [spinF_identity (R := R) (pow_pos hp 16) H]
  exact h x R hx L hl hr

lemma spinRate_re (hc : Competition) (hs : ScaleLaw) (hD : 0 < D) (hC : 0 < C) :
    SpinRate D C 1 (fun R T z => T^2 * (spinCoef R T z).re) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => (z^2).re) :=
    Complex.reCLM.contDiff.comp (contDiff_id.pow 2)
  simpa only [spinCoef,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    using spinRate_profile hc hs hD hC norm_one h

lemma spinRate_im (hc : Competition) (hs : ScaleLaw) (hD : 0 < D) (hC : 0 < C) :
    SpinRate D C Complex.I (fun R T z => T^2 * (spinCoef R T z).im) := by
  have h : ContDiff ℝ ∞ (fun z : ℂ => (z^2).im) :=
    Complex.imCLM.contDiff.comp (contDiff_id.pow 2)
  simpa only [spinCoef,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    using spinRate_profile hc hs hD hC Complex.norm_I h

lemma spinCut_scale (ξ : ℂ) (a W T : ℝ) (f : ℂ → ℝ) :
    spinCut ξ W T (fun z => a * f z) = fun p q => a * spinCut ξ W T f p q := by
  funext p q
  simp only [spinCut,mul_assoc]

lemma scaled_twist (R W : ℝ) (ht : 0 < T) :
    (fun p q => T^2 * twist R T W p q) =
      fun p q =>
        spinCut 1 W T (fun z => T^2 * (spinCoef R T z).re) p q +
        spinCut Complex.I W T (fun z => T^2 * (spinCoef R T z).im) p q := by
  funext p q
  rw [twist,← neg_sub q p,EllScale.win_neg,spinV_split R W ht,mul_add,spinCut_scale,
    spinCut_scale (ξ := Complex.I)]

lemma pair_unscale {H : ℂ → ℂ → ℝ} (ht : 0 < T)
    (h : PairOK R (fun p q => T^2 * H p q)) : PairOK R H := by
  have h' := h.scale (T^2)⁻¹
  simpa only [inv_mul_cancel_left₀ (pow_ne_zero 2 ht.ne')] using h'

lemma shear_from_spin
    (ha : SpinRate D C 1 (fun R T z => T^2 * (spinCoef R T z).re))
    (hb : SpinRate D C Complex.I (fun R T z => T^2 * (spinCoef R T z).im)) :
    ∃ A U : ℝ, 0 < A ∧ 1 ≤ U ∧
    ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R 64 D C →
    ∀ L : ℝ, U ≤ L → L^16 ≤ R/8 →
      PairOK R (twist R (L^16) (L^4)) ∧ |pairVal x R (twist R (L^16) (L^4))| ≤ A/L := by
  obtain ⟨A,U,hA,hU,h1⟩ := ha
  obtain ⟨B,V,hB,_,h2⟩ := hb
  have hu : 1 ≤ max U V := le_max_of_le_left (by linarith)
  refine ⟨A+B,max U V,by positivity, hu,?_⟩
  intro n x R hx L hl hr
  have hL := zero_lt_one.trans_le (hu.trans hl)
  have ht := pow_pos hL 16
  obtain ⟨hK, hc⟩ := h1 x R hx L ((le_max_left _ _).trans hl) hr
  obtain ⟨hJ, hd⟩ := h2 x R hx L ((le_max_right _ _).trans hl) hr
  constructor
  · apply pair_unscale ht
    rw [scaled_twist R _ ht]
    exact hK.add hJ
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
    rw [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul, ← pair_scale,
      scaled_twist R _ ht,pair_add x hK hJ,abs_of_pos (sq_pos_of_pos ht)]
    exact ((abs_add_le _ _).trans (add_le_add hc hd)).trans_eq (by ring)

theorem shear_from_comparison (hc : Competition) (hs : ScaleLaw) : ShearEstimate 64 := by
  intro D C hD hC
  exact shear_from_spin (spinRate_re hc hs hD hC) (spinRate_im hc hs hD hC)

theorem shear_proof : ShearEstimate 64 :=
  shear_from_comparison competitor (fun {_} hf hu {_} hξ => ellScale hf hu hξ)

end GSQ

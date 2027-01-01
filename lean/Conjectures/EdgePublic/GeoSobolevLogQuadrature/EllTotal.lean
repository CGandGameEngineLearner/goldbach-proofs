import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllFar

noncomputable section
namespace GSQ
open MeasureTheory Set

lemma ellInt_both_cross {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (p q : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellInt η T f (fun y => ellBoth η W y p q) ∧
    ellInt η T f (ellCrossTerm η W p q) ∧
    ellInt η T f (fun y => ellOnly η W y p q * |ellX η y p q|) := by
  have he' : ‖η‖ < 1 := by linarith
  by_cases hq : 5*W ≤ ‖q-p‖
  · refine ⟨?_, (ellFar_cross he hW hq T hf continuous_id).1,
      (ellFar_cross he hW hq T hf continuous_abs).1⟩
    simp [ellInt, ellBoth_zero he hW (by linarith : 4*W ≤ ‖q-p‖)]
  by_cases heq : q = p
  · subst q
    have hi := ellInt_weight he' hW p T hf
    simp [ellBoth, ellCrossTerm, ellOnly, ellInt] at hi ⊢
    exact hi
  have hh : q-p ≠ 0 := sub_ne_zero.mpr heq
  have hs : |ellShift η (q-p) (1/W)| ≤ 64 := by
    rw [ellShift, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
      div_mul_eq_mul_div, div_le_iff₀ hW]
    linarith [ellB_norm_le he (q-p)]
  have h1 := (ellBoth_mean he' hh hW zero_lt_one hs p T hf).1
  have h2 := (ellCross_mean he' hh hW zero_lt_one hs p T hf).1
  have h3 := (ellInt_cross he' hh hW zero_lt_one p T f abs).mpr
    (ellCross_abs he' hh (div_pos zero_lt_one hW) hs (p/T) (W/T) hf).1
  simpa only [Complex.ofReal_one, one_mul, add_sub_cancel] using And.intro h1 (And.intro h2 h3)

lemma ellInt_layer {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (p q : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellInt η T f (fun y => ellLayer η W y p q) ∧
    ellInt η T f (fun y => ellAbsLayer η W y p q) := by
  obtain ⟨hb,hc,ha⟩ := ellInt_both_cross he hW p q T hf
  obtain ⟨_,hc',ha'⟩ := ellInt_both_cross he hW q p T hf
  exact ⟨ellInt_add (ellInt_add (ellInt_mul_const hb _) hc) hc',
    ellInt_add (ellInt_add (ellInt_mul_const hb _) ha) ha'⟩

lemma ellL_flip (η p q : ℂ) : ellL η (p-q) = ellL η (q-p) := by
  rw [ellL, ellL, norm_sub_rev p q, ← neg_sub q p, map_neg, norm_neg]

lemma ellBoth_flip (η : ℂ) (W : ℝ) (p q : ℂ) :
    (fun y => ellBoth η W y p q) = (fun y => ellBoth η W y q p) := by
  ext y
  exact min_comm _ _

lemma ellAvg_layer {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (p q : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    ellAvg η W T f (fun y => ellLayer η W y p q) =
      (ellPair η W T f p q + ellPair η W T f q p) / 2 := by
  obtain ⟨hb,hc,_⟩ := ellInt_both_cross he hW p q T hf
  have hc' := (ellInt_both_cross he hW q p T hf).2.1
  have h1 := ellInt_mul_const hb (ellL η (q-p))
  change ellAvg η W T f (fun y => ellBoth η W y p q * ellL η (q-p) +
    ellCrossTerm η W p q y + ellCrossTerm η W q p y) = _
  rw [ellAvg_add W (ellInt_add h1 hc) hc', ellAvg_add W h1 hc, ellAvg_mul_const,
    ellPair, ellPair, ellBoth_flip η W q p, ellL_flip η p q]
  ring

lemma ellPair_diag (η : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p : ℂ) :
    ellPair η W T f p p = 0 := by
  simp [ellPair, ellAvg, ellL, ellCrossTerm, ellOnly]

lemma ellAvg_delta {η : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (p q : ℂ) (T : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    (W ^ 2)⁻¹ * (∫ z : ℂ, f (ellA η z / T) *
      (∫ l in Icc (0 : ℝ) 1, ellDelta η W (ellA η z) l p q)) =
    (ellPair η W T f p q + ellPair η W T f q p) / 2 := by
  simp only [ellDelta_integral]
  exact ellAvg_layer he hW p q T hf

end GSQ

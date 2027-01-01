import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllLayer

noncomputable section
namespace GSQ
open MeasureTheory

def ellEquiv {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y : ℂ) (l : ℝ) : ℂ ≃ᵐ ℂ where
  toFun := ellMap η W y l
  invFun := ellRev η W y l
  left_inv := ellRev_map he W y l
  right_inv := ellMap_rev he W y l
  measurable_toFun := ellMap_measurable η W y l
  measurable_invFun := ellRev_measurable η W y l

lemma ellEquiv_preserving {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y : ℂ) (l : ℝ) :
    MeasurePreserving (ellEquiv he W y l) volume volume :=
  ellMap_preserving he W y l

lemma ellRev_preserving {η : ℂ} (he : ‖η‖ < 1) (W : ℝ) (y : ℂ) (l : ℝ) :
    MeasurePreserving (ellRev η W y l) volume volume :=
  MeasurePreserving.symm (ellEquiv he W y l) (ellEquiv_preserving he W y l)

lemma ellG_norm_lt {v : ℂ} (hv : ellG v ≠ 0) : ‖v‖ < 3/2 := by
  have h : ‖v‖ ^ 2 < 2 := lt_of_not_ge (fun h => hv (ellG_zero h))
  nlinarith

lemma ellWeight_local {η y p : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hp : ellWeight η W y p ≠ 0) : ‖p-y‖ < 2*W := by
  have hb := ellG_norm_lt hp
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW, div_lt_iff₀ hW] at hb
  have hu := ellA_norm_le he (ellB η (p-y))
  rw [ellAB (by linarith : ‖η‖ < 1)] at hu
  linarith

lemma ellMap_local {η y p : ℂ} {W l : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hl : 0 ≤ l) (hp : ellMap η W y l p ≠ p) :
    ‖p-y‖ < 2*W ∧ ‖ellMap η W y l p-y‖ < 2*W := by
  have h : l < ellWeight η W y p := by
    by_contra hn
    exact hp (ite_eq_right hn)
  have h0 := (hl.trans_lt h).ne'
  refine ⟨ellWeight_local he hW h0, ellWeight_local he hW ?_⟩
  rw [ellMap, ite_eq_left h, ellWeight_rot (by linarith : ‖η‖ < 1)]
  exact h0

lemma ellRev_local {η y p : ℂ} {W l : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hl : 0 ≤ l) (hp : ellRev η W y l p ≠ p) :
    ‖p-y‖ < 2*W ∧ ‖ellRev η W y l p-y‖ < 2*W := by
  have h : l < ellWeight η W y p := by
    by_contra hn
    exact hp (ite_eq_right hn)
  have h0 := (hl.trans_lt h).ne'
  refine ⟨ellWeight_local he hW h0, ellWeight_local he hW ?_⟩
  rw [ellRev, ite_eq_left h, ellWeight_revRot (by linarith : ‖η‖ < 1)]
  exact h0

lemma ellBoth_local {η y p q : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hp : ellBoth η W y p q ≠ 0) : ‖q-p‖ < 4*W := by
  have h : 0 < ellBoth η W y p q := lt_of_le_of_ne
    (le_min (ellWeight_mem _ _ _ _).1 (ellWeight_mem _ _ _ _).1) hp.symm
  have h1 := ellWeight_local he hW (h.trans_le (min_le_left _ _)).ne'
  have h2 := ellWeight_local he hW (h.trans_le (min_le_right _ _)).ne'
  have h3 := dist_triangle q y p
  simp only [dist_eq_norm] at h3
  linarith [norm_sub_rev p y]

lemma ellOnly_weight {η y p q : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (hq : 4*W ≤ ‖q-p‖) : ellOnly η W y p q = ellWeight η W y p := by
  have hb : ellBoth η W y p q = 0 := by
    by_contra h
    exact not_lt.mpr hq (ellBoth_local he hW h)
  rw [ellBoth_sub_only] at hb
  exact (sub_eq_zero.mp hb).symm

lemma ellOnly_local {η y p q : ℂ} {W : ℝ} (he : ‖η‖ ≤ 1/4) (hW : 0 < W)
    (h : ellOnly η W y p q ≠ 0) : ‖p-y‖ < 2*W := by
  apply ellWeight_local he hW
  intro h0
  apply h
  rw [ellOnly, h0, zero_sub, max_eq_right (neg_nonpos.mpr (ellWeight_mem _ _ _ _).1)]

end GSQ

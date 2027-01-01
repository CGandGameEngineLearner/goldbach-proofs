import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ShearMean
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ScaleBase

noncomputable section
namespace GSQ
open MeasureTheory Metric Filter
open scoped ContDiff

variable {n : ℕ} {s W R L T : ℝ} {ξ : ℂ} {f : ℂ → ℝ}

lemma PairOK.factor {H : ℂ → ℂ → ℝ} (h : PairOK R H)
    {a : ℂ → ℂ → ℝ} (ha : Measurable a.uncurry) {B : ℝ} (hb : ∀ p q, |a p q| ≤ B) :
    PairOK R (fun p q => a p q * H p q) := by
  constructor
  · intro p
    have hm : Measurable (a p) := ha.comp (measurable_const.prodMk measurable_id)
    simpa only [mul_assoc] using (h.row p).bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ fun q => (Real.norm_eq_abs _).le.trans (hb p q))
  · intro q
    have hm : Measurable (fun p => a p q) := ha.comp (measurable_id.prodMk measurable_const)
    simpa only [mul_assoc] using (h.col q).bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hb p q))
  · simpa only [mul_assoc, Function.uncurry] using h.prod.bdd_mul ha.aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hb z.1 z.2))

lemma PairOK.scale {H : ℂ → ℂ → ℝ} (h : PairOK R H) (d : ℝ) :
    PairOK R (fun p q => d * H p q) :=
  h.factor (a := fun _ _ => d) measurable_const (B := |d|) fun _ _ => le_rfl

lemma pair_scale (x : Fin n → ℂ) (R : ℝ) (d : ℝ) (H : ℂ → ℂ → ℝ) :
    pairVal x R (fun p q => d * H p q) = d * pairVal x R H := by
  simp only [pairVal,Green.nu_const_mul]

lemma pair_sub (x : Fin n → ℂ) {H J : ℂ → ℂ → ℝ} (h : PairOK R H) (j : PairOK R J) :
    pairVal x R (fun p q => H p q - J p q) = pairVal x R H - pairVal x R J := by
  rw [eq_sub_iff_add_eq, ← pair_add x (h.sub j) j]
  simp only [sub_add_cancel]

lemma ellErr_diag (s : ℝ) (ξ : ℂ) (W T : ℝ) (f : ℂ → ℝ) (p : ℂ) :
    ellErr s ξ W T f p p = 0 := by
  rw [ellErr,ellPair_diag,spinCut_diag,mul_zero,sub_zero]

lemma ellCutErr_ok (hk : PairOK R (ellErr s ξ W T f)) : PairOK R (ellCutErr s ξ W T f) := by
  apply hk.factor (a := fun p q => 1-window 1 (p-q)) (B := 1)
  · exact measurable_const.sub ((smooth_window 1).continuous.measurable.comp
      (measurable_fst.sub measurable_snd))
  intro p q
  have h0 : 0 ≤ window 1 (p-q) := bump_nonneg _
  have h1 : window 1 (p-q) ≤ 1 := bump_le_one _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma spinCut_regular (hR : 0 < R) (ξ : ℂ) (W T : ℝ) (hf : Continuous f)
    (hs : ∀ u, 4 < ‖u‖ → f u = 0) : PairOK R (spinCut ξ W T f) := by
  obtain ⟨_,_,hb⟩ := bound4 hf hs
  exact spinCut_ok hR ξ W T hf.measurable hb

lemma ellErr_ok (hR : 0 < R) (h : EllScale.Ok L s W T ξ) (hf : Continuous f)
    (hs : ∀ u, 4 < ‖u‖ → f u = 0) : PairOK R (ellErr s ξ W T f) :=
  (ellPair_ok h.eta h.wp h.tp hR hf (compact4 hs)).sub
    ((spinCut_regular hR ξ W T hf hs).scale (2*s*ellMassG))

def ScaleBound (ξ : ℂ) (f : ℂ → ℝ) : Prop :=
  ∃ M U : ℝ, 0 < M ∧ 1 ≤ U ∧
    ∀ L s : ℝ, U ≤ L → |s| = 1/L →
    let J := ellErr s ξ (L^4) (L^16) f
    let H := ellCutErr s ξ (L^4) (L^16) f
    GreenPairData H 0 (128*L^16) ∧
    (∀ p q, p ≠ q → ‖p-q‖ < 2 → |J p q| ≤ M/L^2) ∧
    (∀ p q, |lapPair H p q| ≤ (M/L^2) * (1+‖p-q‖)^(-(3:ℝ)))

def ScaleLaw : Prop :=
  ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → (∀ u, 4 < ‖u‖ → f u = 0) →
    ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ScaleBound ξ f

lemma ellScale_recover {D C : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hf : Continuous f) (hs : ∀ u, 4 < ‖u‖ → f u = 0) (hξ : ‖ξ‖ = 1)
    (hh : ScaleBound ξ f) :
    ∃ Q U : ℝ, 0 < Q ∧ 4 ≤ U ∧
    ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R 64 D C →
    ∀ L s : ℝ, U ≤ L → L^16 ≤ R/8 → |s| = 1/L →
      |pairVal x R (ellErr s ξ (L^4) (L^16) f)| ≤ Q * (L^16)^2/L^2 := by
  obtain ⟨M,U,hM,_,h⟩ := hh
  have hp := pairConvCost_pos
  refine ⟨36*D^2*128^2*M + M*(pairConvCost*C*128^2/(2*Real.pi)^2), max 4 U,
    by positivity,le_max_left _ _,?_⟩
  intro n x R hx L s hL hR hδ
  obtain ⟨h4, hU⟩ := max_le_iff.mp hL
  have a := EllScale.ok_large h4 hδ hξ
  have h1 := one_le_pow₀ a.one (n := 16)
  obtain ⟨hg,hm,hl⟩ := h L s hU hδ
  have hk := ellErr_ok hx.hR a hf hs
  let E := (M/L^2)*(L^16)^2
  have hE : 0 ≤ E := by have hpos := a.lp; unfold E; positivity
  have he : E / (L^16)^2 = M/L^2 := mul_div_cancel_right₀ _ (pow_ne_zero 2 a.tp.ne')
  have hbound := hx.recover hD.le (B := 128) (by norm_num) (by norm_num) h1 hR hE hE
    hk (ellCutErr_ok hk)
    (fun p q hfar => by
      rw [ellCutErr, EllScale.win_outer zero_lt_one (by simpa using hfar : 2*1 ≤ ‖p-q‖),
        sub_zero,one_mul])
    (fun p q hout _ => by
      rw [mem_ball_zero_iff,not_lt] at hout
      rw [ellCutErr,EllScale.err_out a hs (by linarith) q,mul_zero])
    (fun p q hne hsmall => by
      rw [ellCutErr,show ∀ b w : ℝ, b-(1-w)*b = w*b from fun b w => by ring, abs_mul, he]
      apply le_trans _ (hm p q hne hsmall)
      rw [abs_of_nonneg (show 0 ≤ window 1 (p-q) from bump_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (bump_le_one _))
    hg (by rw [he]; exact hl)
  simp only [ellCutErr,ellErr_diag,mul_zero,sub_zero,Finset.sum_const_zero] at hbound
  exact hbound.trans_eq (by unfold E; ring)

end GSQ

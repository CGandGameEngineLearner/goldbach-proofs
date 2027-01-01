import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ShearScale

noncomputable section
namespace GSQ
open MeasureTheory Metric Filter
open scoped ContDiff

def SpinRate (D C : ℝ) (ξ : ℂ) (F : ℝ → ℝ → ℂ → ℝ) : Prop :=
  ∃ A U : ℝ, 0 < A ∧ 4 ≤ U ∧
    ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R 64 D C →
      ∀ L : ℝ, U ≤ L → L^16 ≤ R/8 →
      let J := spinCut ξ (L^4) (L^16) (F R (L^16))
      PairOK R J ∧ |pairVal x R J| ≤ A*(L^16)^2 / L

variable {n : ℕ} {D C R L s W T : ℝ} {ξ : ℂ} {f : ℂ → ℝ}
  {F G : ℝ → ℝ → ℂ → ℝ}

lemma ellErr_pair (hR : 0 < R) (x : Fin n → ℂ) (h : EllScale.Ok L s W T ξ)
    (hf : Continuous f) (hs : ∀ u, 4 < ‖u‖ → f u = 0) :
    pairVal x R (ellErr s ξ W T f) = pairVal x R (ellPair (s * ξ) W T f) -
      2*s*ellMassG * pairVal x R (spinCut ξ W T f) := by
  have hi := ellPair_ok h.eta h.wp h.tp hR hf (compact4 hs)
  have hj := spinCut_regular hR ξ W T hf hs
  unfold ellErr
  rw [pair_sub x hi (hj.scale _), pair_scale]

lemma signed_sandwich {P Q T L a : ℝ} (hL : 0 < L)
    (h : ∀ s : ℝ, |s| = 1/L → -((P+Q)*T^2/L^2) ≤ 2*s*ellMassG*a) :
    |a| ≤ (P+Q)/(2*ellMassG) * T^2/L := by
  have he := ellMassG_pos
  have hp := h (1/L) (abs_of_pos (by positivity))
  have hn := h (-(1/L)) (by rw [abs_neg,abs_of_pos (by positivity)])
  have hb : |2*(1/L)*ellMassG*a| ≤ (P+Q)*T^2/L^2 :=
    abs_le.mpr ⟨hp,by linarith⟩
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)*(1/L)*ellMassG)] at hb
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)*(1/L)*ellMassG)).mp
  exact hb.trans_eq (by field_simp)

theorem spinRate_nonneg (hc : Competition) (hb : ScaleLaw)
    (hD : 0 < D) (hC : 0 < C) (hξ : ‖ξ‖ = 1) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ u, 4 < ‖u‖ → f u = 0) (h0 : ∀ z, 0 ≤ f z) :
    SpinRate D C ξ (fun _ _ => f) := by
  obtain ⟨P,hP,hp⟩ := comparison_lower hc hD hC hf.continuous hs h0
  obtain ⟨Q,U,hQ,hU,hq⟩ := ellScale_recover hD hC hf.continuous hs hξ (hb hf hs hξ)
  have hm := ellMassG_pos
  refine ⟨(P+Q)/(2*ellMassG),U,by positivity,hU,?_⟩
  intro n x R hx L hl hr
  have hL := hU.trans hl
  refine ⟨spinCut_regular hx.hR _ _ _ hf.continuous hs, ?_⟩
  apply signed_sandwich (by linarith : 0 < L)
  intro s hδ
  have ha := EllScale.ok_large hL hδ hξ
  have h1 := hp x R hx L ha.one hr _ ha.eta
  have h2 := (abs_le.mp (hq x R hx L s hl hr hδ)).2
  rw [ellErr_pair hx.hR x ha hf.continuous hs] at h2
  dsimp only
  rw [add_mul,add_div]
  linarith only [h1,h2]

lemma SpinRate.add (hF : SpinRate D C ξ F) (hG : SpinRate D C ξ G) :
    SpinRate D C ξ (fun R T z => F R T z + G R T z) := by
  obtain ⟨A,U,hA,hU,hf⟩ := hF
  obtain ⟨B,V,hB,_,hg⟩ := hG
  refine ⟨A+B,max U V,by positivity,le_max_of_le_left hU,?_⟩
  intro n x R hx L hL hr
  obtain ⟨hu,hv⟩ := max_le_iff.mp hL
  obtain ⟨ha,ha'⟩ := hf x R hx L hu hr
  obtain ⟨hb,hb'⟩ := hg x R hx L hv hr
  have eq : spinCut ξ (L^4) (L^16) (fun z => F R (L^16) z + G R (L^16) z) =
      fun p q => spinCut ξ (L^4) (L^16) (F R (L^16)) p q +
        spinCut ξ (L^4) (L^16) (G R (L^16)) p q := by
    funext p q
    simp only [spinCut,add_mul]
  dsimp only
  rw [eq]
  refine ⟨ha.add hb,?_⟩
  rw [pair_add x ha hb]
  exact ((abs_add_le _ _).trans (add_le_add ha' hb')).trans_eq (by ring)

lemma SpinRate.factor (hF : SpinRate D C ξ F)
    (a : ℝ → ℝ → ℝ) (ha : ∀ r t : ℝ, 0 < t → t ≤ r/8 → |a r t| ≤ 1) :
    SpinRate D C ξ (fun R T z => a R T * F R T z) := by
  obtain ⟨A,U,hA,hU,hf⟩ := hF
  refine ⟨A,U,hA,hU,?_⟩
  intro n x R hx L hL hr
  have hl : 0 < L := by linarith
  obtain ⟨hk,hb⟩ := hf x R hx L hL hr
  have eq : spinCut ξ (L^4) (L^16) (fun z => a R (L^16) * F R (L^16) z) =
      fun p q => a R (L^16) * spinCut ξ (L^4) (L^16) (F R (L^16)) p q := by
    funext p q
    simp only [spinCut,mul_assoc]
  dsimp only
  rw [eq]
  refine ⟨hk.scale _,?_⟩
  rw [pair_scale,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _ _ (by positivity) hr)).trans hb

lemma SpinRate.sub (hF : SpinRate D C ξ F) (hG : SpinRate D C ξ G) :
    SpinRate D C ξ (fun R T z => F R T z - G R T z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    hF.add (hG.factor (fun _ _ => -1) (by intros;norm_num))


lemma spinRate_fixed (hc : Competition) (hb : ScaleLaw)
    (hD : 0 < D) (hC : 0 < C) (hξ : ‖ξ‖ = 1) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ u, 2 < ‖u‖ → f u = 0) :
    SpinRate D C ξ (fun _ _ => f) := by
  have hs' : ∀ u, 4 < ‖u‖ → f u = 0 := fun u hu => hs u (by linarith)
  obtain ⟨B,hB,h⟩ := bound4 hf.continuous hs'
  let g : ℂ → ℝ := fun z => B * window 2 z
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (smooth_window _)
  have hg0 (z : ℂ) : 0 ≤ g z := mul_nonneg hB.le (bump_nonneg _)
  have hsG (z : ℂ) (hz : 4 < ‖z‖) : g z = 0 := by
    dsimp only [g]
    rw [EllScale.win_outer (by norm_num)
      (show 2*2 ≤ ‖z‖ by linarith),mul_zero]
  have hsFG (z : ℂ) (hz : 4 < ‖z‖) : f z + g z = 0 := by rw [hs' z hz,hsG z hz,zero_add]
  have hfg (z : ℂ) : 0 ≤ f z + g z := by
    rcases lt_or_ge 2 ‖z‖ with hz|hz
    · rw [hs z hz,zero_add]
      exact hg0 z
    have hw : window 2 z = 1 := bump_eq_one ((div_le_one (by norm_num : 0 < (2:ℝ)^2)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) hz 2))
    dsimp [g]
    rw [hw,mul_one]
    linarith [(abs_le.mp (h z)).1]
  have h1 := spinRate_nonneg hc hb hD hC hξ (f := fun z => f z + g z) (hf.add hg) hsFG hfg
  have h2 := spinRate_nonneg hc hb hD hC hξ hg hsG hg0
  simpa only [add_sub_cancel_right] using h1.sub h2

def smallParam (R T : ℝ) := T^2/(4*R^2)

lemma smallParam_le (R T : ℝ) (ht : 0 < T) (hr : T ≤ R/8) : |smallParam R T| ≤ 1 := by
  have hR : 0 < R := by linarith
  rw [smallParam,abs_of_pos (by positivity),div_le_one (by positivity)]
  nlinarith [pow_le_pow_left₀ ht.le (show T ≤ R by linarith) 2]

lemma smallParam_sq (R T : ℝ) (ht : 0 < T) (hr : T ≤ R/8) : |smallParam R T ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (smallParam_le R T ht hr)

def spinF0 (H : ℂ → ℝ) (z : ℂ) :=
  8 * Real.pi * deriv (deriv bump) (‖z‖^2) * H z

def spinF1 (H : ℂ → ℝ) (z : ℂ) :=
  16 * Real.pi * (deriv bump (‖z‖^2) + ‖z‖^2 * deriv (deriv bump) (‖z‖^2)) * H z

def spinF2 (H : ℂ → ℝ) (z : ℂ) :=
  8 * Real.pi * (2*‖z‖^2 * deriv bump (‖z‖^2) + (‖z‖^2)^2 * deriv (deriv bump) (‖z‖^2)) * H z

lemma bump_second_zero {s : ℝ} (hs : 4 < s) : deriv (deriv bump) s = 0 := by
  have he : deriv bump =ᶠ[nhds s] fun _ => (0:ℝ) :=
    (lt_mem_nhds hs).mono fun _ h => bump_deriv_zero h
  rw [he.deriv_eq,deriv_const]

lemma spinF_smooth {H : ℂ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (spinF0 H) ∧ ContDiff ℝ ∞ (spinF1 H) ∧ ContDiff ℝ ∞ (spinF2 H) := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := contDiff_norm_sq ℝ
  have hd := (contDiff_infty_iff_deriv.mp smooth_bump).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have h1 := hd.comp hn
  have h2 := he.comp hn
  exact ⟨(contDiff_const.mul h2).mul hH,
    (contDiff_const.mul (h1.add (hn.mul h2))).mul hH,
    (contDiff_const.mul (((contDiff_const.mul hn).mul h1).add ((hn.pow 2).mul h2))).mul hH⟩

lemma spinF_support (H : ℂ → ℝ) (z : ℂ) (hz : 2 < ‖z‖) :
    spinF0 H z = 0 ∧ spinF1 H z = 0 ∧ spinF2 H z = 0 := by
  have h : 4 < ‖z‖^2 := by nlinarith
  simp [spinF0,spinF1,spinF2,bump_deriv_zero h,bump_second_zero h]

lemma spinF_identity {R T : ℝ} (ht : 0 < T) (H : ℂ → ℝ) (z : ℂ) :
    T^2 * (deriv (profile R T) (‖z‖^2) * H z) =
    spinF0 H z + smallParam R T * spinF1 H z + smallParam R T^2 * spinF2 H z := by
  rw [profile_deriv]
  unfold spinF0 spinF1 spinF2 smallParam
  simp only [div_eq_mul_inv]
  have hT : T^2 * (T^2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  generalize (T^2)⁻¹ = v at *
  linear_combination
    8 * Real.pi * H z * (2 * (1 + T^2*‖z‖^2*(4*R^2)⁻¹) * (T^2*(4*R^2)⁻¹) *
    deriv bump (‖z‖^2) + (1+T^2*‖z‖^2*(4*R^2)⁻¹)^2 * deriv (deriv bump) (‖z‖^2)) * hT

end GSQ

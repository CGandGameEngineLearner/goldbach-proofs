import Conjectures.EdgePublic.GeoLandauZeroCapCount.Spinor

noncomputable section
namespace LC
open MeasureTheory Set Metric

/- Choose the larger of the two radii as the integration radius. This keeps
   the other point inside the closed disk, including for equal latitudes. -/
private lemma circle_radii {A B : ℝ} (hA : 0 ≤ A) (θ : ℝ) :
    let R := Real.sqrt (max A B)
    let z := circleMap 0 (Real.sqrt (min A B)) θ
    IntervalIntegrable (fun t => Real.log ‖circleMap 0 R t - z‖) volume 0 (2*Real.pi) ∧
    (∫ t in (0:ℝ)..(2*Real.pi), Real.log ‖circleMap 0 R t - z‖) =
      2*Real.pi*((1/2:ℝ)*Real.log (max A B)) := by
  intro R z
  have hmax : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hz : z ∈ closedBall (0:ℂ) |R| := by
    unfold z R
    rw [mem_closedBall, dist_zero_right, norm_circleMap_zero,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((min_le_left _ _).trans (le_max_left _ _))
  refine ⟨circleIntegrable_log_norm_sub_const (a := z) (c := 0) R, ?_⟩
  have h := circleAverage_log_norm_sub_const_of_mem_closedBall hz
  have hr : Real.log R = (1/2:ℝ)*Real.log (max A B) := by
    rw [Real.log_sqrt hmax]
    ring
  rw [Real.circleAverage_def, smul_eq_mul, hr] at h
  rw [← h, mul_inv_cancel_left₀ (by positivity : 2*Real.pi ≠ 0)]

private lemma circle_dist {w a : ℝ} (hw : w ∈ Icc (-1:ℝ) 1) (ha : a ∈ Icc (-1:ℝ) 1)
    (t θ : ℝ) :
    let A := (1+w)*(1-a)
    let B := (1-w)*(1+a)
    dist (point w t) (point a θ) =
      ‖circleMap 0 (Real.sqrt (max A B)) t - circleMap 0 (Real.sqrt (min A B)) θ‖ := by
  intro A B
  have hA : 0 ≤ A := mul_nonneg (by linarith [hw.1]) (sub_nonneg.mpr ha.2)
  have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr hw.2) (by linarith [ha.1])
  have hm : 0 ≤ max A B := hA.trans (le_max_left _ _)
  have hn : 0 ≤ min A B := le_min hA hB
  have hs : max A B + min A B = 2 - 2*a*w := by
    rcases le_total A B with h|h
    · rw [max_eq_right h, min_eq_left h]
      unfold A B
      ring
    · rw [max_eq_left h, min_eq_right h]
      unfold A B
      ring
  have hp : Real.sqrt (max A B) * Real.sqrt (min A B) =
      Real.sqrt (1-a^2) * Real.sqrt (1-w^2) := by
    rw [← Real.sqrt_mul hm, ← Real.sqrt_mul (by nlinarith [ha.1, ha.2] : 0 ≤ 1-a^2)]
    congr 1
    rcases le_total A B with h|h
    · rw [max_eq_right h, min_eq_left h]
      unfold A B
      ring
    · rw [max_eq_left h, min_eq_right h]
      unfold A B
      ring
  have hd := dot_dist (point a θ) (point w t)
  rw [dot_points ha hw, dist_comm] at hd
  apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
  rw [norm_circleMap_sub_circleMap_sq, Real.sq_sqrt hm, Real.sq_sqrt hn, hs,
    mul_assoc (2:ℝ) (Real.sqrt (max A B)), hp]
  linarith only [hd]

lemma circle_log (x : Y) {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    (IntervalIntegrable (fun t => Real.log (dist (point w t) x)) volume 0 (2*Real.pi)) ∧
    (∫ t in (0:ℝ)..(2*Real.pi), Real.log (dist (point w t) x)) =
      2*Real.pi*((1/2:ℝ)*Real.log
        (max ((1+w)*(1-dot north x)) ((1-w)*(1+dot north x)))) := by
  obtain ⟨θ,hθ⟩ := polar x
  have ha := dot_range north x
  let A := (1+w)*(1-dot north x)
  let B := (1-w)*(1+dot north x)
  have hA : 0 ≤ A := mul_nonneg (by linarith [hw.1]) (sub_nonneg.mpr ha.2)
  have hd (t : ℝ) : dist (point w t) x =
      ‖circleMap 0 (Real.sqrt (max A B)) t - circleMap 0 (Real.sqrt (min A B)) θ‖ := by
    conv_lhs => rw [hθ]
    exact circle_dist (Ioo_subset_Icc_self hw) ha t θ
  simp_rw [hd]
  exact circle_radii (B := B) hA θ

def q (w a : ℝ) := max ((1+w)*(1-a)) ((1-w)*(1+a))

lemma q_pos {a w : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) (hw : w ∈ Ioo (-1:ℝ) 1) :
    0 < q w a := by
  rcases lt_or_eq_of_le ha.2 with h|h
  · exact lt_of_lt_of_le (mul_pos (by linarith [hw.1] : 0 < 1+w) (sub_pos.mpr h))
      (le_max_left _ _)
  · exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hw.2) (by linarith : 0 < 1+a))
      (le_max_right _ _)

lemma U_cont {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Icc (-1:ℝ) 1) (c : ℝ) :
    ContinuousOn (U a c) (Ioo (-1:ℝ) 1) := by
  let f (i : Fin n) (w : ℝ) := (1/2:ℝ)*Real.log (q w (a i))
  have hf (i : Fin n) (_ : i ∈ Finset.univ) : ContinuousOn (f i) (Ioo (-1:ℝ) 1) := by
    have hq : Continuous (fun w => q w (a i)) := by unfold q; fun_prop
    exact continuousOn_const.mul (hq.continuousOn.log fun _ hw => (q_pos (ha i) hw).ne')
  have h : ContinuousOn (fun _ => Real.log c) (Ioo (-1:ℝ) 1) := continuousOn_const
  exact h.add (continuousOn_finsetSum Finset.univ hf)

end LC
end

noncomputable section
namespace LC
open MeasureTheory Set Filter Topology Metric

variable {n : ℕ}

def deficit (x : Fin n → Y) (c B : ℝ) (y : Y) :=
  B - (Real.log c + ∑ i, Real.log (dist y (x i)))

lemma log_int (x : Y) : Integrable (fun y => Real.log (dist y x)) μ := by
  let f (z : ℝ) := Real.log (2-2*z)
  have h : Measurable f := by unfold f; fun_prop
  have hi : Integrable f (μ.map (dot x)) := by
    rw [dot_map]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    have ha : AnalyticOnNhd ℝ (fun z : ℝ => 2-2*z) (uIcc (-1:ℝ) 1) := by
      intro z _
      fun_prop
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr ha.meromorphicOn.intervalIntegrable_log.1
  have he (y : Y) : Real.log (dist y x) = f (dot x y) / 2 := by
    unfold f
    rw [dot_dist, show 2-2*(1-dist x y ^ 2/2) = dist x y ^ 2 by ring, Real.log_pow, dist_comm]
    norm_num
  simp_rw [he]
  exact ((integrable_map_measure h.aestronglyMeasurable
    (dot_cont x).measurable.aemeasurable).mp hi).div_const _

lemma deficit_int (x : Fin n → Y) (c B : ℝ) : Integrable (deficit x c B) μ :=
  (integrable_const B).sub ((integrable_const (Real.log c)).add
    (integrable_finsetSum Finset.univ fun i _ => log_int (x i)))

lemma deficit_nn {x : Fin n → Y} {c M : ℝ} (hc : 0 < c)
    (hu : ∀ y, c * amp x y ≤ M) (y : Y) (hy : ∀ i, y ≠ x i) :
    0 ≤ deficit x c (Real.log M) y := by
  have hd (i : Fin n) : 0 < dist y (x i) := dist_pos.mpr (hy i)
  have h : 0 < amp x y := Finset.prod_pos fun i _ => hd i
  have e := Real.log_le_log (mul_pos hc h) (hu y)
  rw [Real.log_mul hc.ne' h.ne', amp, Real.log_prod (fun i _ => (hd i).ne')] at e
  exact sub_nonneg.mpr e

lemma deficit_circle (x : Fin n → Y) (c B : ℝ) {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    (∫ t in (0:ℝ)..(2*Real.pi), deficit x c B (point w t)) =
      2*Real.pi*(B - U (fun i => dot north (x i)) c w) := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := (circle_log (x i) hw).1
  have hs : IntervalIntegrable (fun t => ∑ i, Real.log (dist (point w t) (x i)))
      volume 0 (2*Real.pi) := by
    have e : (fun t => ∑ i, Real.log (dist (point w t) (x i))) =
        ∑ i, (fun t => Real.log (dist (point w t) (x i))) := by
      funext t
      rw [Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum Finset.univ hi
  unfold deficit U
  rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegrable_const.add hs),
    intervalIntegral.integral_add intervalIntegrable_const hs,
    intervalIntegral.integral_finsetSum hi]
  simp_rw [(circle_log _ hw).2, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    ← Finset.mul_sum]
  ring

lemma point_z {w : ℝ} (hw : w ∈ Icc (-1:ℝ) 1) (t : ℝ) : dot north (point w t) = w := by
  rw [dot_north, point_apply hw]
  rfl

lemma U_upper_north {x : Fin n → Y} {c M : ℝ} (hc : 0 < c)
    (hu : ∀ y, c * amp x y ≤ M) {w : ℝ} (hw : w ∈ Ioo (-1:ℝ) 1) :
    U (fun i => dot north (x i)) c w ≤ Real.log M := by
  have ht := (U_cont (fun i => dot north (x i)) (fun i => dot_range _ _) c).continuousAt
    (isOpen_Ioo.mem_nhds hw)
  apply le_of_tendsto (ht.continuousWithinAt (s := {w}ᶜ))
  have e (i : Fin n) : ∀ᶠ v in 𝓝[≠] w, v ≠ dot north (x i) := by
    by_cases he : w = dot north (x i)
    · rw [← he]
      exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin he
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hw),
    eventually_all.mpr e] with v hv hne
  have h : 0 ≤ ∫ t in (0:ℝ)..2*Real.pi, deficit x c (Real.log M) (point v t) := by
    apply intervalIntegral.integral_nonneg (by positivity)
    intro t _
    apply deficit_nn hc hu
    intro i hi
    exact hne i ((point_z (Ioo_subset_Icc_self hv) t).symm.trans (congrArg (dot north) hi))
  rw [deficit_circle x c _ hv] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

lemma dist_iso (T : E 2 ≃ₗᵢ[ℝ] E 2) (x y : Y) :
    dist (sphereIsoEquiv T x) (sphereIsoEquiv T y) = dist x y :=
  T.isometry.dist_eq x.val y.val

lemma U_upper {x : Fin n → Y} {c M : ℝ} (hc : 0 < c) (hu : ∀ y, c * amp x y ≤ M)
    (z : Y) (w : ℝ) (hw : w ∈ Ioo (-1:ℝ) 1) :
    U (fun i => dot z (x i)) c w ≤ Real.log M := by
  obtain ⟨T, rfl⟩ := transitive north z
  let v := (sphereIsoEquiv T).symm ∘ x
  have e (i : Fin n) : x i = sphereIsoEquiv T (v i) :=
    ((sphereIsoEquiv T).apply_symm_apply _).symm
  simp_rw [e, dot_iso]
  apply U_upper_north hc _ hw
  intro y
  have h := hu (sphereIsoEquiv T y)
  simp_rw [amp,e,dist_iso] at h
  exact h

lemma deficit_polar (x : Fin n → Y) (c B : ℝ) {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) :
    (∫ y in {y | dot north y ∈ Icc a b}, deficit x c B y ∂μ) =
      (∫ w in a..b, B - U (fun i => dot north (x i)) c w) / 2 := by
  let s := {y | dot north y ∈ Icc a b}
  let f := s.indicator (deficit x c B)
  have hs : MeasurableSet s := (dot_cont north).measurable measurableSet_Icc
  have hm : Measurable (deficit x c B) := by unfold deficit; fun_prop
  have h := polar_int (hm.indicator hs) ((deficit_int x c B).indicator hs)
  rw [integral_indicator hs] at h
  rw [h]
  let g := fun w => 2*Real.pi * (B - U (fun i => dot north (x i)) c w)
  have he : (∫ w in (-1:ℝ)..1, ∫ t in (0:ℝ)..2*Real.pi, f (point w t)) =
      ∫ w in (-1:ℝ)..1, (Icc a b).indicator g w := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (1:ℝ)] with w hw1 hw
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hw
    have hp (t : ℝ) : point w t ∈ s ↔ w ∈ Icc a b := by
      change dot north (point w t) ∈ Icc a b ↔ _
      rw [point_z (Ioc_subset_Icc_self hw)]
    simp only [f, indicator, hp]
    split_ifs with hw'
    · exact deficit_circle x c B ⟨hw.1, lt_of_le_of_ne hw.2 hw1⟩
    simp
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1) (f := (Icc a b).indicator g),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr (Icc_subset_Icc ha hb), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab] at he
  change (∫ w in (-1:ℝ)..1, ∫ t in (0:ℝ)..2*Real.pi, f (point w t)) / _ = _
  rw [he]
  unfold g
  rw [intervalIntegral.integral_const_mul]
  field_simp
  ring

lemma polar_band (x : Fin n → Y) (c B : ℝ) (z : Y) {a b : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫ y in {y | dot z y ∈ Icc a b}, deficit x c B y ∂μ) =
      (∫ w in a..b, B - U (fun i => dot z (x i)) c w) / 2 := by
  obtain ⟨T,rfl⟩ := transitive north z
  let v := (sphereIsoEquiv T).symm ∘ x
  have e (i : Fin n) : x i = sphereIsoEquiv T (v i) :=
    ((sphereIsoEquiv T).apply_symm_apply _).symm
  have hs : MeasurableSet {y | dot (sphereIsoEquiv T north) y ∈ Icc a b} :=
    (dot_cont _).measurable measurableSet_Icc
  rw [← integral_indicator hs, ← (invariant T).integral_comp']
  have h (y : Y) :
      {u | dot (sphereIsoEquiv T north) u ∈ Icc a b}.indicator (deficit x c B)
        (sphereIsoEquiv T y) = {u | dot north u ∈ Icc a b}.indicator (deficit v c B) y := by
    simp only [indicator, mem_ofPred_eq, dot_iso, deficit, e, dist_iso]
    by_cases ht : dot north y ∈ Icc a b <;> simp [ht]
  simp_rw [h]
  have hs0 : MeasurableSet {u | dot north u ∈ Icc a b} := (dot_cont north).measurable measurableSet_Icc
  rw [integral_indicator hs0,
    deficit_polar v c B ha hb hab]
  simp_rw [e, dot_iso]

lemma q_lower (z x : Y) {w : ℝ} (_hw : w ∈ Icc (0:ℝ) 1) :
    (1+w)/2 * dist z x ^ 2 ≤ q w (dot z x) := by
  unfold q
  apply le_max_of_le_left
  rw [dot_dist]
  linarith

lemma factor_lower (z x : Y) (hz : z ≠ x) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    Real.log (dist z x) - (1-w) ≤ 1/2 * Real.log (q w (dot z x)) := by
  have hp := dist_pos.mpr hz
  have hp' : 0 < (1+w)/2 := by linarith [hw.1]
  have hi : ((1+w)/2)⁻¹ ≤ 2-w := by
    rw [inv_eq_one_div, div_le_iff₀ hp']
    nlinarith [hw.1,hw.2]
  have e := Real.log_le_log (mul_pos hp' (pow_pos hp 2)) (q_lower z x hw)
  rw [Real.log_mul hp'.ne' (by positivity), Real.log_pow] at e
  push_cast at e
  linarith [Real.one_sub_inv_le_log_of_pos hp', hw.2]

lemma U_lower (x : Fin n → Y) (z : Y) {c : ℝ} (hc : 0 < c)
    (h : 1/2 ≤ c * amp x z) {w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) :
    Real.log (1/2) - n*(1-w) ≤ U (fun i => dot z (x i)) c w := by
  have hz (i : Fin n) : z ≠ x i := by
    intro he
    have e : amp x z = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (dist_eq_zero.mpr he)
    rw [e, mul_zero] at h
    norm_num at h
  have hp : 0 < amp x z := Finset.prod_pos fun i _ => dist_pos.mpr (hz i)
  have e := Real.log_le_log (by norm_num) h
  rw [Real.log_mul hc.ne' hp.ne', amp,
    Real.log_prod (fun i _ => (dist_pos.mpr (hz i)).ne')] at e
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => factor_lower z (x i) (hz i) hw
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  unfold U
  unfold q at s
  linarith only [e,s]

def ballConst (M R : ℝ) := R^2 * (Real.log M - Real.log (1/2) + R^2)

lemma ballConst_pos {M R : ℝ} (hM : 1 ≤ M) (hR : 0 < R) : 0 < ballConst M R := by
  apply mul_pos (sq_pos_of_pos hR)
  linarith [Real.log_nonneg hM, Real.log_nonpos (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
    sq_pos_of_pos hR]

lemma good_ball (x : Fin n → Y) {M R c : ℝ} (hM : 1 ≤ M) (hR : 0 < R)
    (hn : R^2 ≤ (n:ℝ)) (hc : 0 < c) (z : Y) (h : 1/2 ≤ c * amp x z) :
    (∫ y in closedBall z (R/Real.sqrt n), deficit x c (Real.log M) y ∂μ) ≤ ballConst M R / n := by
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (sq_pos_of_pos hR) hn
  let a := 1 - R^2/n/2
  have ha : 0 ≤ a := by
    have he : R^2/n ≤ 1 := (div_le_one hn').mpr hn
    unfold a
    linarith
  have hb : a ≤ 1 := sub_le_self _ (by positivity)
  rw [ball_eq z (by positivity : 0 ≤ R/Real.sqrt n), div_pow, Real.sq_sqrt hn'.le,
    polar_band x c _ z (by linarith) le_rfl hb]
  let f := fun w => Real.log M - U (fun i => dot z (x i)) c w
  let A := Real.log M - Real.log (1/2) + R^2
  have hp := ballConst_pos hM hR
  have hf (w : ℝ) (hw : w ∈ Icc a 1) : f w ≤ A := by
    have he := U_lower x z hc h (show w ∈ Icc (0:ℝ) 1 from ⟨ha.trans hw.1,hw.2⟩)
    have ht := mul_le_mul_of_nonneg_left hw.1 hn'.le
    have he' : (n:ℝ)*a = n - R^2/2 := by unfold a; field_simp
    unfold f A
    linarith [sq_nonneg R]
  change (∫ w in a..1, f w)/2 ≤ _
  by_cases hi : IntervalIntegrable f volume a 1
  · have H := intervalIntegral.integral_mono_on hb hi (intervalIntegrable_const (c := A)) hf
    rw [intervalIntegral.integral_const, smul_eq_mul] at H
    have e : (1-a)*A = ballConst M R / n / 2 := by
      unfold a A ballConst
      ring
    rw [e] at H
    linarith [div_pos hp hn']
  rw [intervalIntegral.integral_undef hi, zero_div]
  exact (div_pos hp hn').le

def loss (x : Fin n → Y) (c M : ℝ) (y : Y) := max (deficit x c (Real.log M) y) 0

lemma loss_eq {x : Fin n → Y} {c M : ℝ} (hc : 0 < c)
    (hu : ∀ y, c * amp x y ≤ M) : loss x c M =ᵐ[μ] deficit x c (Real.log M) := by
  filter_upwards [ae_all_iff.mpr (fun i => μ.ae_ne (x i))] with y hy
  exact max_eq_left (deficit_nn hc hu y hy)

lemma local_loss (x : Fin n → Y) {M L c : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hn : (1+L)^2 ≤ (n:ℝ)) (hc : 0 < c) (hu : ∀ y, c * amp x y ≤ M)
    (hl : ∀ z, ∃ y, Real.sqrt n * dist z y ≤ L ∧ 1/2 ≤ c * amp x y) (z : Y) :
    (∫ y in closedBall z (1/Real.sqrt n), loss x c M y ∂μ) ≤ ballConst M (1+L) / n := by
  have hR : 0 < 1+L := by linarith
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (sq_pos_of_pos hR) hn
  obtain ⟨u,hd,he⟩ := hl z
  have sub : closedBall z (1/Real.sqrt n) ⊆ closedBall u ((1+L)/Real.sqrt n) := by
    intro y hy
    rw [mem_closedBall, add_div]
    apply (dist_triangle y z u).trans
    exact add_le_add (mem_closedBall.mp hy)
      ((le_div_iff₀ (by positivity : 0 < Real.sqrt n)).mpr (by rw [mul_comm]; exact hd))
  have hi := (deficit_int x c (Real.log M)).congr (loss_eq hc hu).symm
  have hn0 : 0 ≤ᵐ[μ] loss x c M := .of_forall fun y => le_max_right _ _
  apply (setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hn0)
    (Filter.Eventually.of_forall fun _ hy => sub hy)).trans
  rw [integral_congr_ae (ae_restrict_of_ae (loss_eq hc hu))]
  exact good_ball x hM hR hn hc u he

end LC
end

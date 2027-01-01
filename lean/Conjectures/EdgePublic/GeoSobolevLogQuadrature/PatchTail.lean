import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PatchRay

noncomputable section
namespace GSQ.Patch
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

variable {R T W : ℝ} {p q : ℂ}

lemma trace_smooth (R T : ℝ) : ContDiff ℝ ∞ (traceV R T) := by
  have h := smooth_profile R T
  exact (h.comp (smooth_rad T)).add ((smooth_rad T).mul
    ((contDiff_infty_iff_deriv.mp h).2.comp (smooth_rad T)))

lemma patched_inner (R T W : ℝ) (h : ‖p-q‖ ≤ 1) :
    patched R T W p q = traceV R T p := by
  have he : window 1 (p-q) = 1 := bump_eq_one (by nlinarith [norm_nonneg (p-q)])
  simp [patched,he]

lemma patched_smooth (R T W : ℝ) : ContDiff ℝ ∞ (Function.uncurry (patched R T W)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨p,q⟩
  have hd : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 - z.2) (p,q) := by fun_prop
  have ht : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => traceV R T z.1) (p,q) :=
    (trace_smooth R T).contDiffAt.comp _ contDiffAt_fst
  by_cases hp : p = q
  · apply ht.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖(p,q).1 - (p,q).2‖ < 1 by simp [hp]))] with z hz
    exact patched_inner R T W hz.le
  have hv := smooth_field R T
  have hm : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => fieldV R T z.1 - fieldV R T z.2) (p,q) :=
    (hv.contDiffAt.comp _ contDiffAt_fst).sub (hv.contDiffAt.comp _ contDiffAt_snd)
  have ha : ContDiffAt ℝ ∞ (Function.uncurry (stress (fieldV R T))) (p,q) :=
    (hd.inner ℝ hm).div ((hd.norm ℝ (sub_ne_zero.mpr hp)).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)))
  have hb : ContDiffAt ℝ ∞ (Function.uncurry (spinV R T)) (p,q) := by
    have hs := (contDiff_infty_iff_deriv.mp (smooth_profile R T)).2.comp (smooth_rad T)
    exact ((hs.contDiffAt.comp _ contDiffAt_fst).div_const (T^2)).mul
      (spin_diff (contDiffAt_fst.pow 2) hd (sub_ne_zero.mpr hp))
  have hz := (smooth_window 1).contDiffAt.comp (p,q) hd
  have hw := (smooth_window W).contDiffAt.comp (p,q) hd
  exact (hz.mul ht).add ((contDiffAt_const.sub hz).mul (ha.sub (hw.mul hb)))

lemma field_out (R : ℝ) (ht : 0 < T) (hp : 3*T ≤ ‖p‖) :
    fieldV R T p = 0 ∧ traceV R T p = 0 ∧ deriv (profile R T) (rad T p) = 0 := by
  have h := rad_large ht (p := p) (by simpa only [mem_ball_zero_iff,not_lt])
  have he : profile R T =ᶠ[𝓝 (rad T p)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h] with s hs
    simp [profile,bump_deriv_zero hs]
  simp [fieldV,traceV,he.eq_of_nhds,he.deriv_eq]

lemma window_out {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : 2*t ≤ ‖z‖) :
    window t z = 0 := by
  apply bump_eq_zero
  rw [le_div_iff₀ (by positivity : 0 < t^2)]
  nlinarith

lemma far_aux (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T)
    (h : 64*T < ‖p‖ ∨ 64*T < ‖q‖) :
    patched R T W p q = stress (fieldV R T) p q ∧
    (2*T ≤ ‖p-q‖ ∨ 3*T ≤ ‖p‖ ∧ 3*T ≤ ‖q‖) := by
  by_cases hd : 2*T ≤ ‖p-q‖
  · refine ⟨?_,.inl hd⟩
    rw [← patched_eq R T W (by linarith),residual,twist,window_out hw (by linarith),zero_mul,sub_zero]
  have hpq : ‖p‖ ≤ ‖p-q‖ + ‖q‖ := by simpa only [dist_eq_norm,sub_zero] using dist_triangle p q 0
  have hqp : ‖q‖ ≤ ‖p-q‖ + ‖p‖ := by simpa only [dist_eq_norm,sub_zero,norm_sub_rev q p] using dist_triangle q p 0
  have hp : 3*T ≤ ‖p‖ := by rcases h with h|h <;> linarith
  have hq : 3*T ≤ ‖q‖ := by rcases h with h|h <;> linarith
  obtain ⟨h1,h2,h3⟩ := field_out R (by linarith : 0 < T) hp
  have h4 := (field_out R (by linarith : 0 < T) hq).1
  refine ⟨?_,.inr ⟨hp,hq⟩⟩
  simp [patched,residual,stress,twist,spinV,h1,h2,h3,h4]

lemma row_formula (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T) (p : ℂ)
    (hq : 64*T < ‖q‖) : patched R T W p q = (fieldV R T p * cauchy q p).re := by
  rw [(far_aux R ht hw hw' (.inr hq)).1,stress_complex,
    (field_out R (by linarith : 0 < T) (by linarith : 3*T ≤ ‖q‖)).1, sub_zero]
  rfl

lemma col_formula (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T)
    (hp : 64*T < ‖p‖) (q : ℂ) : patched R T W p q = (fieldV R T q * cauchy p q).re := by
  rw [(far_aux R ht hw hw' (.inl hp)).1,stress_complex,
    (field_out R (by linarith : 0 < T) (by linarith : 3*T ≤ ‖p‖)).1, zero_sub,
    ← neg_sub q p,inv_neg,neg_mul_neg]
  rfl

lemma col_jet (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T)
    (hp : 64*T < ‖p‖) (h : p ≠ q) :
    lapY (patched R T W) p q = (jet (fieldV R T) q (cauchy p q)).re := by
  rw [lapY,show patched R T W p = _ from funext (col_formula R ht hw hw' hp)]
  exact lap_kernel (smooth_field R T) h.symm

lemma row_cut (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T) (p : ℂ)
    (hq : q ∉ ball 0 (128*T)) : lapY (patched R T W) p q = 0 := by
  rw [mem_ball_zero_iff,not_lt] at hq
  have he : patched R T W p =ᶠ[𝓝 q] fun z => (fieldV R T p * cauchy z p).re := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds
      (show 64*T < ‖q‖ by linarith))] with z hz
    exact row_formula R ht hw hw' p hz
  rw [lapY, Green.lap_congr he]
  by_cases h : q = p
  · subst p
    rw [(field_out R (by linarith : 0 < T) (by linarith : 3*T ≤ ‖q‖)).1]
    simp [lap]
  exact cauchy_lap _ h

lemma col_cut (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T) (q : ℂ)
    (hp : p ∉ ball 0 (128*T)) : lapPair (patched R T W) p q = 0 := by
  by_cases h : p = q
  · subst q
    have he := funext (fun z => row_cut R ht hw hw' z hp)
    rw [lapPair,he]
    simp [lap]
  rw [mem_ball_zero_iff,not_lt] at hp
  have he : (fun z => lapY (patched R T W) z q) =ᶠ[𝓝 p]
      fun z => (jet (fieldV R T) q (cauchy z q)).re := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds
      (show 64*T < ‖p‖ by linarith)),isOpen_ne.mem_nhds h] with z hz hne
    exact col_jet R ht hw hw' hz hne
  rw [lapPair, Green.lap_congr he]
  exact jet_lap _ h

lemma green_data (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T) :
    GreenPairData (patched R T W) 0 (128*T) := by
  have ht' := zero_lt_one.trans_le ht
  refine GreenPairData.of_harmonic (by positivity) ((patched_smooth R T W).of_le (by simp))
    ?_ (fun p _ => row_cut R ht hw hw' p) ?_ (fun _ q => col_cut R ht hw hw' q)
  · intro p
    refine (cauchy_decay p (fieldV R T p)).congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (64*T))] with z hz
    exact (row_formula R ht hw hw' p hz).symm
  · intro q
    refine (jet_decay (fieldV R T) q).congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (64*T)),
      (isCompact_singleton (x := q)).compl_mem_cocompact] with z hz hne
    exact (col_jet R ht hw hw' hz hne).symm

lemma field_bdd (R : ℝ) (ht : 1 ≤ T) : ∃ B : ℝ, ∀ p, ‖fieldV R T p‖ ≤ B := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) (3*T)).exists_bound_of_continuousOn
    (smooth_field R T).continuous.continuousOn
  refine ⟨max 0 A,fun p => ?_⟩
  by_cases h : p ∈ ball 0 (3*T)
  · exact (hA p (ball_subset_closedBall h)).trans (le_max_right _ _)
  rw [mem_ball_zero_iff,not_lt] at h
  rw [(field_out R (by linarith : 0 < T) h).1,norm_zero]
  exact le_max_left _ _

lemma patch_ok (hR : 0 < R) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T) :
    PairOK R (patched R T W) := by
  have hc := (patched_smooth R T W).continuous
  have hk := isCompact_closedBall (0:ℂ) (64*T)
  obtain ⟨A,hA⟩ := (hk.prod hk).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B,hB⟩ := field_bdd R ht
  refine PairOK.of_bounded_measurable hR hc.measurable (M := max A (B+B)) ?_
  intro p q
  by_cases h : 64*T < ‖p‖ ∨ 64*T < ‖q‖
  · apply le_max_of_le_right
    obtain ⟨he,hd⟩ := far_aux R ht hw hw' h
    rw [he,stress_complex]
    apply (Complex.abs_re_le_norm _).trans
    rcases hd with hd | ⟨hp,hq⟩
    · rw [norm_mul,norm_inv]
      refine (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀
        (by linarith : 1 ≤ ‖p-q‖))).trans ?_
      exact (norm_sub_le _ _).trans (add_le_add (hB p) (hB q))
    have ht' := zero_lt_one.trans_le ht
    rw [(field_out R ht' hp).1,(field_out R ht' hq).1,sub_self,zero_mul,norm_zero]
    exact add_nonneg ((norm_nonneg _).trans (hB p)) ((norm_nonneg _).trans (hB q))
  push Not at h
  rw [← Real.norm_eq_abs]
  exact (hA (p,q) ⟨mem_closedBall_zero_iff.mpr h.1,mem_closedBall_zero_iff.mpr h.2⟩).trans (le_max_left _ _)

end GSQ.Patch

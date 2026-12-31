import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Spinor

/- Average one phase at a time. Integrability of the negative part follows from the circle identity and a common upper bound on the integrand. -/
noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def ν : Measure ℝ := ENNReal.ofReal (2*π)⁻¹ • volume.restrict (Ioc 0 (2*π))
instance : IsProbabilityMeasure ν where
  measure_univ := by
    rw [ν, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

def e (t : ℝ) := circleMap 0 1 t
lemma en (t : ℝ) : ‖e t‖ = 1 := by simp [e]
lemma em : Measurable e := by unfold e; fun_prop
lemma av {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℂ → G) :
    (∫ t, f (e t) ∂ν) = Real.circleAverage f 0 1 := by
  rw [ν, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Real.circleAverage_def,
    intervalIntegral.integral_of_le (by positivity)]
  rfl

lemma eneq (a : ℂ) : ∀ᵐ t ∂ν, e t ≠ a := by
  apply Measure.ae_smul_measure
  have hi : InjOn e (Ioc 0 (2*π)) := by
    rw [← uIoc_of_le (by positivity : 0 ≤ 2*π)]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp [abs_of_pos Real.pi_pos])
  by_cases h : ∃ t ∈ Ioc 0 (2*π), e t = a
  · obtain ⟨u,hu,rfl⟩ := h
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne u)]
      with t ht hn using fun he => hn (hi ht hu he)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using fun he => h ⟨t,ht,he⟩

def mix (a b : ℂ) (t : ℝ) := a + e t * b

lemma mixlog (a b : ℂ) (h : 0 < max ‖a‖ ‖b‖) :
    (∀ᵐ t ∂ν, 0 < ‖mix a b t‖) ∧ Integrable (fun t => Real.log ‖mix a b t‖) ν ∧
    (∫ t, Real.log ‖mix a b t‖ ∂ν) = Real.log (max ‖a‖ ‖b‖) := by
  by_cases hb : b = 0
  · simp [hb, mix] at h ⊢
    exact h
  let c := -(a/b)
  have hb' := norm_pos_iff.mpr hb
  have eq (t : ℝ) : mix a b t = (e t - c)*b := by
    unfold mix c
    field_simp
    ring
  have hn : ∀ᵐ t ∂ν, e t - c ≠ 0 := (eneq c).mono fun _ ht => sub_ne_zero.mpr ht
  have hi : Integrable (fun t => Real.log ‖e t - c‖) ν := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    have hc : IntervalIntegrable (fun t => Real.log ‖circleMap 0 1 t - c‖) volume 0 (2*π) :=
      circleIntegrable_log_norm_sub_const (a := c) (c := 0) 1
    exact hc.1
  have he : (fun t => Real.log ‖mix a b t‖) =ᵐ[ν] fun t =>
      Real.log ‖e t - c‖ + Real.log ‖b‖ := by
    filter_upwards [hn] with t ht
    rw [eq, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr ht) hb'.ne']
  refine ⟨hn.mono fun t ht => by rw [eq]; exact norm_pos_iff.mpr (mul_ne_zero ht hb),
    (hi.add (integrable_const _)).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hi (integrable_const _), integral_const,
    probReal_univ, one_smul, av (fun z => Real.log ‖z-c‖),
    circleAverage_log_norm_sub_const_eq_posLog, Real.posLog, show ‖c‖ = ‖a‖ / ‖b‖ by
      rw [show c = -(a/b) from rfl, norm_neg, norm_div]]
  rcases le_total ‖a‖ ‖b‖ with hab|hab
  · rw [max_eq_right hab, max_eq_left (Real.log_nonpos (by positivity) ((div_le_one hb').mpr hab)),
      zero_add]
  rw [max_eq_left hab, max_eq_right (Real.log_nonneg ((one_le_div hb').mpr hab)),
    Real.log_div (hb'.trans_le hab).ne' hb'.ne', sub_add_cancel]

lemma phase_ae {f g : Y → ℂ} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ y ∂μ, 0 < max ‖f y‖ ‖g y‖) :
    ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, 0 < ‖mix (f y) (g y) t‖ := by
  have hm : Measurable (fun r : Y × ℝ => mix (f r.1) (g r.1) r.2) :=
    (hf.comp measurable_fst).add ((em.comp measurable_snd).mul (hg.comp measurable_fst))
  have ha : ∀ᵐ r ∂μ.prod ν, 0 < ‖mix (f r.1) (g r.1) r.2‖ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hm.norm)).mpr
      (h.mono fun _ hy => (mixlog _ _ hy).1)
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae ha)

lemma logMono {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ M) :
    Real.log a ≤ Real.log b ∧ Real.log b ≤ M :=
  ⟨Real.log_le_log ha hab, by linarith [Real.log_le_sub_one_of_pos (ha.trans_le hab)]⟩

lemma phase_floor (a b : ℂ) (r : ℝ) (h : 0 < max ‖a‖ ‖b‖) :
    Integrable (fun t => Real.log (max ‖mix a b t‖ r)) ν ∧
    Real.log (max (max ‖a‖ ‖b‖) r) ≤ ∫ t, Real.log (max ‖mix a b t‖ r) ∂ν := by
  obtain ⟨ha,hi,he⟩ := mixlog a b h
  by_cases hr : 0 < r
  · have eq : (fun t => Real.log (max ‖mix a b t‖ r)) =ᵐ[ν]
        fun t => max (Real.log ‖mix a b t‖) (Real.log r) := by
      filter_upwards [ha] with t ht
      rcases le_total ‖mix a b t‖ r with hh|hh
      · rw [max_eq_right hh, max_eq_right (Real.log_le_log ht hh)]
      rw [max_eq_left hh, max_eq_left (Real.log_le_log hr hh)]
    have hj := (hi.sup (integrable_const (Real.log r))).congr eq.symm
    refine ⟨hj, ?_⟩
    rcases le_total (max ‖a‖ ‖b‖) r with hh|hh
    · rw [max_eq_right hh, ← show (∫ _ : ℝ, Real.log r ∂ν) = Real.log r by simp]
      exact integral_mono_ae (integrable_const _) hj (ha.mono fun _ _ =>
        Real.log_le_log hr (le_max_right _ _))
    rw [max_eq_left hh, ← he]
    exact integral_mono_ae hi hj (ha.mono fun _ ht => Real.log_le_log ht (le_max_left _ _))
  simp only [max_eq_left (le_trans (le_of_not_gt hr) (norm_nonneg _)),
    max_eq_left (le_trans (le_of_not_gt hr) h.le)]
  exact ⟨hi,he.ge⟩

lemma phase_prod {f g : Y → ℂ} {r L : Y → ℝ} {M : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hr : Measurable r)
    (hb : ∀ y, ‖f y‖ + ‖g y‖ ≤ M) (hrb : ∀ y, r y ≤ M)
    (h : ∀ᵐ y ∂μ, 0 < max ‖f y‖ ‖g y‖)
    (hi : Integrable L μ) (hl : ∀ᵐ y ∂μ, L y ≤ Real.log (max (max ‖f y‖ ‖g y‖) (r y))) :
    Integrable (fun v : Y × ℝ => Real.log (max ‖mix (f v.1) (g v.1) v.2‖ (r v.1))) (μ.prod ν) := by
  let H (v : Y × ℝ) := Real.log (max ‖mix (f v.1) (g v.1) v.2‖ (r v.1))
  have hm : Measurable H :=
    (((hf.comp measurable_fst).add ((em.comp measurable_snd).mul
      (hg.comp measurable_fst))).norm.max (hr.comp measurable_fst)).log
  have h0 : Integrable (fun v => M - H v) (μ.prod ν) := by
    have hm' : AEStronglyMeasurable (fun v => M - H v) (μ.prod ν) :=
      (measurable_const.sub hm).aestronglyMeasurable
    refine (integrable_prod_iff hm').mpr ⟨?_,?_⟩
    · exact h.mono fun y hy => (integrable_const M).sub (phase_floor _ _ (r y) hy).1
    refine ((integrable_const M).sub hi).mono' hm'.norm.integral_prod_right' ?_
    filter_upwards [h,hl] with y hy hy'
    have hh : ∀ᵐ t ∂ν, ‖M - H (y,t)‖ = M - H (y,t) := by
      filter_upwards [(mixlog _ _ hy).1] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg]
      apply sub_nonneg.mpr
      apply (logMono ht (le_max_left _ _) (max_le _ (hrb y))).2
      exact (norm_add_le _ _).trans (by rw [norm_mul,en,one_mul]; exact hb y)
    obtain ⟨hj,hk⟩ := phase_floor _ _ (r y) hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      integral_congr_ae hh, integral_sub (integrable_const M) hj, integral_const, probReal_univ,
      one_smul]
    exact sub_le_sub_left (hy'.trans hk) _
  have h1 := (integrable_const M).sub h0
  change Integrable (fun v => M - (M - H v)) _ at h1
  simpa only [sub_sub_cancel] using h1

lemma select_phase {f g : Y → ℂ} {r L : Y → ℝ} {M : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hr : Measurable r)
    (hb : ∀ y, ‖f y‖ + ‖g y‖ ≤ M) (hrb : ∀ y, r y ≤ M)
    (h : ∀ᵐ y ∂μ, 0 < max ‖f y‖ ‖g y‖)
    (hi : Integrable L μ) (hl : ∀ᵐ y ∂μ, L y ≤ Real.log (max (max ‖f y‖ ‖g y‖) (r y))) :
    ∃ t : ℝ, (∀ᵐ y ∂μ, 0 < ‖mix (f y) (g y) t‖) ∧
      Integrable (fun y => Real.log (max ‖mix (f y) (g y) t‖ (r y))) μ ∧
      (∫ y, L y ∂μ) ≤ ∫ y, Real.log (max ‖mix (f y) (g y) t‖ (r y)) ∂μ := by
  have hj := phase_prod hf hg hr hb hrb h hi hl
  have hn := (phase_ae hf hg h).and ((integrable_prod_iff' hj.aestronglyMeasurable).mp hj).1
  obtain ⟨t,ht,he⟩ := exists_notMem_null_integral_le hj.integral_prod_right (ae_iff.mp hn)
  have ht' := (not_not.mp ht)
  refine ⟨t,ht'.1,ht'.2,le_trans ?_ he⟩
  rw [← integral_prod_symm _ hj, integral_prod _ hj]
  exact integral_mono_ae hi hj.integral_prod_left ((h.and hl).mono fun y ⟨hy,hy'⟩ =>
    hy'.trans (phase_floor _ _ (r y) hy).2)

end GLim
end

/- Scaled distance, radial estimates and disjoint cap packing. A maximal separated set covers the sphere. -/
noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

def scaled (n : ℕ) (x y : Y) := Real.sqrt n * dist x y
def weight (k : ℝ) (n : ℕ) (x y : Y) := Real.exp (-scaled n x y / k)
def gauss (n : ℕ) (x y : Y) := ((n : ℝ) + 1) * Real.exp (-scaled n x y ^ 2 / 16)

lemma scaled_nn (n : ℕ) (x y : Y) : 0 ≤ scaled n x y := by
  unfold scaled
  positivity

lemma scaled_sq (n : ℕ) (x y : Y) : scaled n x y ^ 2 = 2 * (n : ℝ) * (1 - dot x y) := by
  rw [scaled, mul_pow, Real.sq_sqrt (by positivity), dot_dist]
  ring

lemma weight_pos (k : ℝ) (n : ℕ) (x y : Y) : 0 < weight k n x y := Real.exp_pos _

lemma gauss_pos (n : ℕ) (x y : Y) : 0 < gauss n x y := by
  unfold gauss
  positivity

lemma weight_cont (k : ℝ) (n : ℕ) (x : Y) : Continuous (weight k n x) := by
  unfold weight scaled
  fun_prop

lemma gauss_cont (n : ℕ) (x : Y) : Continuous (gauss n x) := by
  unfold gauss scaled
  fun_prop

lemma finite_double {f : Y × Y → ℝ} (h : Continuous f) : Integrable f (μ.prod μ) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma gauss_mass (hn : 1 ≤ n) (x : Y) : (∫ y, gauss n x y ∂μ) ≤ 8 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let f := fun z : ℝ => ((n : ℝ) + 1) * Real.exp (-(2 * (n:ℝ) * (1-z)) / 16)
  have hf : Continuous f := by unfold f; fun_prop
  have eq : gauss n x = fun y => f (dot x y) := by
    funext y
    rw [gauss, scaled_sq]
  rw [eq, radial x hf.continuousOn]
  let F := fun z : ℝ =>
    (8 * ((n : ℝ)+1) / n) * Real.exp (-(2 * (n:ℝ) * (1-z)) / 16)
  have hF (z : ℝ) (_ : z ∈ uIcc (-1:ℝ) 1) : HasDerivAt F (f z) z := by
    have d := (((((hasDerivAt_id' z).const_sub 1).const_mul (2 * (n:ℝ))).neg.div_const
      16).exp.const_mul (8 * ((n : ℝ)+1) / n))
    unfold F f
    convert d using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hf.intervalIntegrable _ _)]
  have h0 : 0 ≤ F (-1) := by unfold F; positivity
  have h1 : F 1 ≤ 16 := by
    simp only [F, sub_self, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [div_le_iff₀ hn0]
    linarith
  linarith

lemma weight_mass {k : ℝ} (hk : 0 < k) (hn : 1 ≤ n) (x : Y) :
    (∫ y, weight k n x y ∂μ) ≤ k^2 / (n:ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.succ_le_iff.mp hn
  let u := fun z : ℝ => Real.sqrt (2 * (n:ℝ) * (1 - z))
  let f := fun z : ℝ => Real.exp (-u z / k)
  have hf : Continuous f := by unfold f u; fun_prop
  have eq : weight k n x = fun y => f (dot x y) := by
    funext y
    unfold f u
    rw [← scaled_sq, Real.sqrt_sq (scaled_nn _ _ _)]
    rfl
  rw [eq, radial x hf.continuousOn]
  let F := fun z : ℝ => (k / (n : ℝ)) * ((u z + k) * f z)
  have hF : Continuous F := by unfold F f u; fun_prop
  have hd (z : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) : HasDerivAt F (f z) z := by
    have hz0 : 0 < 2 * (n:ℝ) * (1-z) :=
      mul_pos (by positivity) (sub_pos.mpr hz.2)
    have hu0 : 0 < u z := Real.sqrt_pos.mpr hz0
    have du : HasDerivAt u (2 * (n:ℝ) * (-1) / (2 * u z)) z :=
      (((hasDerivAt_id' z).const_sub 1).const_mul (2 * (n:ℝ))).sqrt hz0.ne'
    have d := ((du.add_const k).mul (du.neg.div_const k).exp).const_mul
      (k / (n : ℝ))
    unfold F f
    convert d using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    hF.continuousOn hd (hf.intervalIntegrable _ _)]
  have h0 : 0 ≤ F (-1) := by unfold F f u; positivity
  have h1 : F 1 = k^2 / (n:ℝ) := by
    simp only [F, f, u, sub_self, mul_zero, Real.sqrt_zero, zero_add, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    ring
  linarith [show 0 ≤ k^2 / (n:ℝ) by positivity]

lemma decay (n : ℕ) (x y : Y) :
    ‖ker n x y‖ ≤ ((n:ℝ)+1) * Real.exp (-scaled n x y ^ 2 / 8) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [ker_norm, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hp : 0 ≤ (1 + dot x y)/2 := by linarith [(dot_range x y).1]
  have hb : (1 + dot x y)/2 ≤ Real.exp (-(1 - dot x y)/2) := by
    linarith [Real.add_one_le_exp (-(1 - dot x y)/2)]
  refine (pow_le_pow_left₀ hp hb n).trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, scaled_sq]
  congr 1
  push_cast
  ring

lemma rn (hn : 1 ≤ n) : (1:ℝ) ≤ n := by exact_mod_cast hn
lemma np (hn : 1 ≤ n) : (0:ℝ) < n := by linarith [rn hn]
lemma rootp (hn : 1 ≤ n) : 0 < Real.sqrt n := Real.sqrt_pos.mpr (np hn)
lemma sc (n : ℕ) (x y : Y) : scaled n x y = scaled n y x := by simp [scaled,dist_comm]
lemma st (n : ℕ) (x y z : Y) : scaled n x z ≤ scaled n x y + scaled n y z := by
  unfold scaled
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (Real.sqrt_nonneg _)
lemma wle {k : ℝ} (hk : 0 < k) (n : ℕ) (x y : Y) : weight k n x y ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (scaled_nn _ _ _)) hk.le)

def cap (n : ℕ) (z : Y) (r : ℝ) := closedBall z (r / Real.sqrt n)
lemma cap_m (n : ℕ) (z : Y) (r : ℝ) : MeasurableSet (cap n z r) := measurableSet_closedBall
lemma cap_mem (hn : 1 ≤ n) (z y : Y) (r : ℝ) : y ∈ cap n z r ↔ scaled n z y ≤ r := by
  rw [cap, mem_closedBall, le_div_iff₀ (rootp hn), mul_comm, dist_comm,scaled]
lemma cap_vol (hn : 1 ≤ n) (z : Y) {r : ℝ} (hr : 0 ≤ r) (hr' : r^2 ≤ 4*(n:ℝ)) :
    μ.real (cap n z r) = r^2 / (4*n) := by
  have := rootp hn
  rw [cap,ball_measure _ (by positivity) ((div_le_iff₀ this).mpr (by
    nlinarith [Real.sq_sqrt (np hn).le])), div_pow, Real.sq_sqrt (np hn).le]
  ring

lemma cap_lower (hn : 1 ≤ n) (z : Y) {r c : ℝ} (hr : 0 ≤ r) (hr' : r^2 ≤ 4*(n:ℝ))
    {f : Y → ℝ} (hi : Integrable f μ) (hf : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hb : ∀ᵐ y ∂μ, scaled n z y ≤ r → c ≤ f y) :
    r^2 / (4*n) * c ≤ ∫ y, f y ∂μ := by
  rw [← cap_vol hn z hr hr', ← smul_eq_mul, ← setIntegral_const]
  refine (integral_mono_ae (integrable_const _) hi.integrableOn ?_).trans
    (setIntegral_le_integral hi hf)
  filter_upwards [ae_restrict_mem (cap_m n z r),ae_restrict_of_ae hb] with y hy h
  exact h ((cap_mem hn _ _ _).mp hy)

def Sep (n : ℕ) (s : Finset Y) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 1 < scaled n a b

lemma pack_cap {s : Finset Y} (hn : 1 ≤ n) (hs : Sep n s)
    {f : Y → ℝ} (hi : Integrable f μ) (hf : ∀ y, 0 ≤ f y)
    (g : Y → ℝ) (hg : ∀ y t, scaled n y t ≤ 1/2 → g y ≤ f t) :
    (∑ y ∈ s, g y) ≤ 16*n*(∫ t, f t ∂μ) := by
  let C y := cap n y (1/2)
  have hd : Set.Pairwise (↑s) (fun a b => Disjoint (C a) (C b)) := by
    intro a ha b hb ne
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have h1 := (cap_mem hn a t (1/2)).mp ht
    have h2 := (cap_mem hn b t (1/2)).mp ht'
    linarith [st n a t b, sc n t b, hs a ha b hb ne]
  have h0 := np hn
  calc
    _ ≤ ∑ y ∈ s, 16*n*(∫ t in C y, f t ∂μ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have h : (∫ _t in C y, g y ∂μ) ≤ ∫ t in C y, f t ∂μ :=
        setIntegral_mono_on (integrable_const _) hi.integrableOn (cap_m _ _ _)
          fun t ht => hg y t ((cap_mem hn _ _ _).mp ht)
      rw [setIntegral_const, smul_eq_mul, cap_vol hn _ (by norm_num) (by linarith [rn hn])] at h
      field_simp at h
      linarith
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← integral_biUnion_finset s (fun i _ => cap_m n i (1/2))
        hd (fun _ _ => hi.integrableOn)]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (.of_forall hf)) (by positivity)

lemma net (hn : 1 ≤ n) : ∃ s : Finset Y, Sep n s ∧ ∀ z, ∃ y ∈ s, scaled n z y ≤ 1 := by
  classical
  let V := {m : ℕ | ∃ s : Finset Y, Sep n s ∧ s.card = m}
  have h0 : V.Nonempty := ⟨0,∅,by simp [Sep],rfl⟩
  have hb : BddAbove V := by
    refine ⟨16*n, ?_⟩
    rintro m ⟨s,hs,rfl⟩
    have h := pack_cap hn hs (integrable_const (1:ℝ)) (fun _ => zero_le_one)
      (fun _ => 1) (fun _ _ _ => le_rfl)
    simp at h
    exact_mod_cast h
  obtain ⟨s,hs,he⟩ := Nat.sSup_mem h0 hb
  refine ⟨s,hs,fun z => ?_⟩
  by_contra! h
  have hz : z ∉ s := fun hz => by have hh := h z hz; norm_num [scaled] at hh
  have hi : Sep n (insert z s) := by
    intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl|ha1 <;> rcases Finset.mem_insert.mp hb with rfl|hb1
    · contradiction
    · exact h _ hb1
    · rw [sc]; exact h _ ha1
    exact hs _ ha1 _ hb1 ne
  have ht := le_csSup hb (show (insert z s).card ∈ V from ⟨_,hi,rfl⟩)
  rw [Finset.card_insert_of_notMem hz, he] at ht
  omega

def peak (n : ℕ) (z y : Y) := ((n:ℂ)+1)⁻¹ * ker n y z
lemma peak_chart (n : ℕ) (z : Y) : Chart n (peak n z) := Chart.smul (kernel_chart n z) _
lemma peak_meas (n : ℕ) (z : Y) : Measurable (peak n z) :=
  by
    have h : Measurable (fun y : Y => ker n y z) := by
      have hpair : Measurable (fun y : Y => (y,z)) := measurable_id.prodMk measurable_const
      have ht := (ker_meas n).comp hpair
      simp only [Function.comp_def, Function.uncurry_apply_pair] at ht
      exact ht
    exact measurable_const.mul h
lemma peak_norm (n : ℕ) (z y : Y) : ‖peak n z y‖ = ‖ker n y z‖ / (n+1:ℝ) := by
  rw [peak,norm_mul,norm_inv,show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
    exact_mod_cast (Complex.norm_real ((n:ℝ)+1)).trans (Real.norm_of_nonneg (by positivity))]
  ring
lemma peak_le (n : ℕ) (z y : Y) : ‖peak n z y‖ ≤ Real.exp (-scaled n z y ^ 2 / 8) := by
  rw [peak_norm, div_le_iff₀ (by positivity : (0:ℝ) < n+1), mul_comm, sc n z y]
  exact decay _ _ _
lemma peak_sq (n : ℕ) (z y : Y) : ‖peak n z y‖^2 = ((1+dot z y)/2)^n := by
  rw [peak_norm, div_pow, ker_norm, dot_comm]
  field_simp
lemma peak_near (_hn : 1 ≤ n) {z y : Y} (h : scaled n z y ≤ 1) : 1/2 ≤ ‖peak n z y‖ := by
  have hd := (dot_range z y).1
  have h1 := one_add_mul_le_pow (show -2 ≤ (dot z y - 1)/2 by linarith) n
  rw [show 1+(dot z y-1)/2 = (1+dot z y)/2 by ring, ← peak_sq n z y] at h1
  have h2 : scaled n z y ^ 2 ≤ 1 := by nlinarith [scaled_nn n z y]
  rw [scaled_sq] at h2
  nlinarith [norm_nonneg (peak n z y)]
lemma peak_ae (n : ℕ) (z : Y) : ∀ᵐ y ∂μ, 0 < ‖peak n z y‖ := by
  have hn : μ {y | dot z y ∈ Icc (-1:ℝ) (-1)} = 0 := by
    have h := band_measure z (le_refl (-1)) (by norm_num : (-1:ℝ) ≤ 1) le_rfl
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using h
  have ha : ∀ᵐ y ∂μ, -1 < dot z y := by
    rw [ae_iff]
    refine measure_mono_null ?_ hn
    intro y hy
    exact ⟨(dot_range z y).1,le_of_not_gt hy⟩
  filter_upwards [ha] with y hy
  have h : 0 < ‖peak n z y‖^2 := by rw [peak_sq]; exact pow_pos (by linarith) _
  exact lt_of_le_of_ne (norm_nonneg _) (by intro he; rw [← he] at h; norm_num at h)
end GLim
end

/- Keep the remaining peaks as a pointwise lower threshold while selecting successive phases. A sum over disjoint caps controls the total norm. -/
noncomputable section
namespace GLim
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real
variable {n : ℕ} {p : ℝ} {x : Fin n → Y}

lemma bounded {f : Y → ℝ} (h : Continuous f) : ∃ M : ℝ, ∀ y, f y ≤ M := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set Y).Nonempty from ⟨north,mem_univ _⟩) h.continuousOn
  exact ⟨f z,fun y => hz (mem_univ y)⟩

lemma many (s : Finset Y) (g : Y → Y → ℂ)
    (hg : ∀ z, Chart n (g z)) (hm : ∀ z, BddM (g z))
    (hp : ∀ z, ∀ᵐ y ∂μ, 0 < ‖g z y‖)
    (f : Y → ℂ) (hf : Chart n f) (hb : BddM f)
    (L : Y → ℝ) (hi : Integrable L μ) (hl : Measurable L)
    (h : ∀ᵐ y ∂μ, Real.exp (L y) ≤ ‖f y‖ ∨ ∃ z ∈ s, Real.exp (L y) ≤ ‖g z y‖) :
    ∃ S : Y → ℂ, Chart n S ∧ BddM S ∧ (∀ᵐ y ∂μ, 0 < ‖S y‖) ∧
      (∫ y, L y ∂μ) ≤ (∫ y, Real.log ‖S y‖ ∂μ) ∧
      ∀ y, ‖S y‖ ≤ ‖f y‖ + ∑ z ∈ s, ‖g z y‖ := by
  classical
  induction s using Finset.induction_on generalizing f L with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, or_false] at h
    have hn := h.mono fun y hy => (Real.exp_pos _).trans_le hy
    refine ⟨f,hf,hb,hn,?_,by simp⟩
    obtain ⟨M,hM⟩ := hb.2
    have he := (hn.and h).mono fun y ⟨hy,hy'⟩ => (Real.le_log_iff_exp_le hy).mpr hy'
    have hj : Integrable (fun y => Real.log ‖f y‖) μ := by
      refine (hi.norm.add (integrable_const |M|)).mono' hb.1.norm.log.aestronglyMeasurable ?_
      filter_upwards [he,hn] with y hy hy'
      simp only [Pi.add_apply, Real.norm_eq_abs,abs_le]
      constructor <;> linarith [Real.log_le_sub_one_of_pos hy',hM y,le_abs_self M,
        neg_le_abs (L y),abs_nonneg M,abs_nonneg (L y)]
    exact integral_mono_ae hi hj he
  | @insert z s hz ih =>
    let D := {y | ∃ u ∈ s, Real.exp (L y) ≤ ‖g u y‖}
    have hd : MeasurableSet D := by
      rw [show D = ⋃ u ∈ s, {y | Real.exp (L y) ≤ ‖g u y‖} by ext; simp [D]]
      exact s.finite_toSet.measurableSet_biUnion fun u _ => measurableSet_le hl.exp (hm u).1.norm
    let r := D.indicator (fun y => Real.exp (L y))
    have hr : Measurable r := hl.exp.indicator hd
    choose m hM using fun u => (hm u).2
    obtain ⟨M,hMf⟩ := hb.2
    let N := max (M + m z) (∑ u ∈ s, |m u|)
    have hrb (y : Y) : r y ≤ N := by
      refine le_max_of_le_right ?_
      unfold r
      rw [indicator]
      split_ifs with hy
      · obtain ⟨u,hu,he⟩ := hy
        exact he.trans ((hM u y).trans ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun u => |m u|) (fun _ _ => abs_nonneg _) hu)))
      positivity
    have hfg := (hp z).mono fun y hy => hy.trans_le (le_max_right ‖f y‖ _)
    have he : ∀ᵐ y ∂μ, L y ≤ Real.log (max (max ‖f y‖ ‖g z y‖) (r y)) := by
      filter_upwards [h,hfg] with y hy hy'
      rw [Real.le_log_iff_exp_le (hy'.trans_le (le_max_left _ _))]
      rcases hy with hy|⟨u,hu,hu'⟩
      · exact le_max_of_le_left (le_max_of_le_left hy)
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact le_max_of_le_left (le_max_of_le_right hu')
      exact le_max_of_le_right (by rw [show r y = _ from indicator_of_mem (show y ∈ D from
        ⟨u,hu,hu'⟩) (fun t => Real.exp (L t))])
    obtain ⟨t,ht,ht',ht''⟩ := select_phase hb.1 (hm z).1 hr
      (fun y => le_max_of_le_left (add_le_add (hMf y) (hM z y))) hrb hfg hi he
    let a y := mix (f y) (g z y) t
    have am : Measurable a := hb.1.add (measurable_const.mul (hm z).1)
    have ab y : ‖a y‖ ≤ ‖f y‖ + ‖g z y‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul,en,one_mul])
    have ba : BddM a := ⟨am,M+m z,fun y => (ab y).trans (add_le_add (hMf y) (hM z y))⟩
    have aa : Chart n a := hf.add ((hg z).smul (e t))
    obtain ⟨S,hs,bs,ps,hs',hs''⟩ := ih a aa ba _ ht' (am.norm.max hr).log (by
      filter_upwards [ht] with y hy
      change Real.exp (Real.log (max ‖a y‖ (r y))) ≤ _ ∨ _
      rw [Real.exp_log ((show 0 < ‖a y‖ from hy).trans_le (le_max_left _ _))]
      rcases le_total (r y) ‖a y‖ with hh|hh
      · exact Or.inl (max_eq_left hh).le
      rw [max_eq_right hh]
      by_cases hD : y ∈ D
      · rw [show r y = _ from indicator_of_mem hD (fun t => Real.exp (L t))]
        exact Or.inr hD
      rw [show r y = 0 from indicator_of_notMem hD _]
      exact Or.inl (norm_nonneg _))
    refine ⟨S,hs,bs,ps,ht''.trans hs',fun y => ?_⟩
    rw [Finset.sum_insert hz,← add_assoc]
    exact (hs'' y).trans (add_le_add_left (ab y) _)

def Z := 16 * Real.exp 22
lemma Zp : 0 < Z := by unfold Z; positivity

lemma peak_net (hn : 1 ≤ n) (b : Y → ℝ) (bp : ∀ y, 0 < b y)
    (bl : ∀ y z, b y ≤ Real.exp (2*scaled n y z) * b z)
    (f : Y → ℂ) (hf : Chart n f) (hb : BddM f)
    (L : Y → ℝ) (hi : Integrable L μ) (hl : Measurable L)
    (h : ∀ᵐ y ∂μ, Real.exp (L y) ≤ max ‖f y‖ (b y)) :
    ∃ S : Y → ℂ, Chart n S ∧ BddM S ∧ (∀ᵐ y ∂μ, 0 < ‖S y‖) ∧
      (∫ y, L y ∂μ) ≤ (∫ y, Real.log ‖S y‖ ∂μ) ∧ ∀ y, ‖S y‖ ≤ ‖f y‖ + Z*b y := by
  obtain ⟨s,hs,hc⟩ := net hn
  let g (z y : Y) := ((2*Real.exp 2*b z : ℝ) : ℂ) * peak n z y
  have gn (z y : Y) : ‖g z y‖ = 2*Real.exp 2*b z*‖peak n z y‖ := by
    have := bp z
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have gb (z : Y) : BddM (g z) := by
    refine ⟨measurable_const.mul (peak_meas n z),2*Real.exp 2*b z,fun y => ?_⟩
    rw [gn]
    exact mul_le_of_le_one_right (by have := bp z; positivity)
      ((peak_le _ _ _).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (scaled n z y)])))
  have gp (z : Y) : ∀ᵐ y ∂μ, 0 < ‖g z y‖ := (peak_ae n z).mono fun y hy => by
    have := bp z
    rw [gn]
    positivity
  obtain ⟨S,hS,hbS,hpS,hL,hg⟩ := many s g (fun z => (peak_chart n z).smul _) gb gp f hf hb L hi hl
    (by
      filter_upwards [h] with y hy
      rcases le_max_iff.mp hy with hh|hh
      · exact Or.inl hh
      obtain ⟨z,hz,hzy⟩ := hc y
      refine Or.inr ⟨z,hz,hh.trans ?_⟩
      rw [gn]
      have ht := peak_near hn (show scaled n z y ≤ 1 by rw [sc]; exact hzy)
      have hu := (bl y z).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (show 2*scaled n y z ≤ 2 by linarith)) (bp z).le)
      nlinarith [mul_le_mul_of_nonneg_left ht (by have := bp z; positivity :
        0 ≤ Real.exp 2*b z)])
  refine ⟨S,hS,hbS,hpS,hL,fun y => (hg y).trans (add_le_add_right ?_ _)⟩
  have byp := bp y
  have hi' := (ci (weight_cont 1 n y)).const_mul (Real.exp 22 * b y)
  have ht := pack_cap hn hs hi' (fun t => mul_nonneg (by positivity)
    (weight_pos _ _ _ _).le) (fun z => ‖g z y‖) (by
      intro z t hzt
      rw [gn]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (bl z y) (by positivity)) (peak_le n z y)
        (norm_nonneg _) (by positivity)).trans ?_
      rw [weight]
      calc
        _ = 2 * Real.exp (2+2*scaled n z y + -scaled n z y^2/8)*b y := by
          rw [Real.exp_add,Real.exp_add]; ring
        _ ≤ Real.exp 1 * Real.exp (2+2*scaled n z y + -scaled n z y^2/8)*b y := by
          gcongr
          linarith [Real.add_one_le_exp 1]
        _ ≤ Real.exp 22*b y*Real.exp (-scaled n y t / 1) := by
          rw [mul_right_comm (Real.exp 22), ← Real.exp_add, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_right _ byp.le
          rw [Real.exp_le_exp]
          nlinarith [st n y z t,sc n y z,sq_nonneg (scaled n z y-12)])
  rw [integral_const_mul] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (weight_mass (by norm_num : (0:ℝ) < 1) hn y) (by positivity)) (by positivity)).trans_eq ?_)
  have := np hn
  unfold Z
  field_simp

lemma bp (hp : 0 < p) (x : Fin n → Y) : 0 < B p x := zero_lt_one.trans_le (B_one hp x)
lemma cost_int (hp : 0 < p) {f : Y → ℂ} (h : BddM f) :
    Integrable (fun y => ‖f y‖ ^ p) μ := by
  obtain ⟨hm,M,hM⟩ := h
  apply Integrable.of_bound (hm.norm.pow_const _).aestronglyMeasurable (M ^ p)
  exact .of_forall fun y => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hM _) hp.le

lemma B_bound (hp : 0 < p) (hn : 1 ≤ n) (hx : Min p x) : B p x ≤ Z ^ p := by
  obtain ⟨S,hS,hb,hz,hl,hu⟩ := peak_net hn (fun _ => 1) (fun _ => zero_lt_one)
    (fun y z => by rw [mul_one]; exact Real.one_le_exp (by linarith [scaled_nn n y z]))
    _ Chart.zero ⟨measurable_const,0,by simp⟩ (fun _ => 0) (integrable_const _) measurable_const
    (.of_forall fun y => by simp)
  have h := variation hp hx hS hz
  simp only [integral_zero] at hl
  have h0 : 0 ≤ p * B p x * (∫ y, Real.log ‖S y‖ ∂μ) :=
    mul_nonneg (mul_pos hp (bp hp x)).le hl
  refine ((le_add_of_nonneg_right h0).trans h).trans ?_
  calc
    _ ≤ ∫ _y : Y, Z ^ p ∂μ := integral_mono (cost_int hp hb) (integrable_const _) fun y =>
      Real.rpow_le_rpow (norm_nonneg _) (by simpa using hu y) hp.le
    _ = _ := by simp

end GLim
end

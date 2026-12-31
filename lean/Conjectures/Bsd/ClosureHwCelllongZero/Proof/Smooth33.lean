import Conjectures.Bsd.ClosureHwCelllongZero.Proof.ZeroExplicit33

noncomputable section
namespace FlipHarm.Conductor.ZeroSquare
open MeasureTheory Topology Filter Set ContinuousLinearMap GaussianFoundations.Zeros
open scoped ContDiff ComplexConjugate Convolution Pointwise
open Conjectures.Bsd.SeedEc (Env)

def wave (t x : ℝ) := Complex.exp ((t:ℂ)*Complex.I*x)
def modulate (h : ℝ → ℝ) (t x : ℝ) := (h x : ℂ)*wave t x
def damp (h : ℝ → ℝ) (x : ℝ) := Real.exp (-(x/2))*h x

lemma wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  simp [wave,Complex.norm_exp]

lemma damp_tilde (h : ℝ → ℝ) (t : ℝ) :
    tilde (damp h) t = ∫ x, modulate h t x := by
  unfold tilde
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [damp,modulate,wave,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma wave_product (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    (∫ x, modulate (f ⋆[lsmul ℝ ℝ, volume] g) t x) =
      (∫ x, modulate f t x) * ∫ x, modulate g t x := by
  have good (u : ℝ → ℝ) (hu : Integrable u) : Integrable (modulate u t) := by
    refine hu.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
      (show Continuous (wave t) by unfold wave; fun_prop).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by simp [modulate,norm_mul,wave_norm]
  have eq : modulate (f ⋆[lsmul ℝ ℝ, volume] g) t =
      modulate f t ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] modulate g t := by
    funext x
    unfold modulate convolution
    rw [← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [lsmul_apply,smul_eq_mul,ContinuousLinearMap.mul_apply',Complex.ofReal_mul]
    have hw : wave t y * wave t (x-y) = wave t x := by
      unfold wave
      rw [← Complex.exp_add,Complex.ofReal_sub]
      congr 1
      ring
    rw [mul_mul_mul_comm (f y:ℂ) (wave t y),hw]
  rw [eq]
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℂ) (good f hf) (good g hg)

private def bump33 (k : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨(1 / ((k:ℝ)+1))/2,1 / ((k:ℝ)+1),by positivity,by
    have : 0 < 1 / ((k:ℝ)+1) := by positivity
    linarith⟩

private def avg33 (h : ℝ → ℝ) (k : ℕ) :=
  (bump33 k).normed volume ⋆[lsmul ℝ ℝ, volume] h

private lemma avg_smooth {h : ℝ → ℝ} (hc : Continuous h) (k : ℕ) :
    ContDiff ℝ ∞ (avg33 h k) :=
  ((bump33 k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (lsmul ℝ ℝ)
    (bump33 k).contDiff_normed hc.locallyIntegrable

private lemma avg_support {h : ℝ → ℝ} {B : ℝ}
    (hs : Function.support h ⊆ Icc 2 B) (k : ℕ) :
    Function.support (avg33 h k) ⊆ Icc 1 (B+1) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := support_convolution_subset (lsmul ℝ ℝ)
    (f := (bump33 k).normed volume) (g := h) (μ := volume) hx
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at ha
  have h1 : (bump33 k).rOut ≤ 1 := by
    change 1/((k:ℝ)+1) ≤ 1
    exact div_le_self zero_le_one (by simp)
  obtain ⟨hl,hu⟩ := abs_lt.mp (ha.trans_le h1)
  obtain ⟨h2,h3⟩ := hs hb
  exact ⟨by linarith,by linarith⟩

private lemma avg_limit {h : ℝ → ℝ} {B : ℝ}
    (hc : Continuous h) (hs : Function.support h ⊆ Icc 2 B)
    {μ : Measure ℝ} (hμ : μ (Icc 1 (B+1)) < ⊤)
    {a : ℝ → ℂ} (ha : Measurable a) {d : ℝ} (hd : 0 ≤ d)
    (hda : ∀ x ∈ Icc 1 (B+1), ‖a x‖ ≤ d) :
    Tendsto (fun k => ∫ x, (avg33 h k x:ℂ)*a x ∂μ)
      atTop (𝓝 (∫ x, (h x:ℂ)*a x ∂μ)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (2:ℝ)) (b := B)).exists_bound_of_continuousOn hc.continuousOn
  have bh (x : ℝ) : ‖h x‖ ≤ |C| := by
    by_cases hx : h x = 0
    · simp [hx]
    exact (hC x (hs hx)).trans (le_abs_self _)
  have ba (k : ℕ) (x : ℝ) : ‖avg33 h k x‖ ≤ |C| := by
    rw [← dist_zero_right]
    exact dist_convolution_le (μ := volume) (g := h) (abs_nonneg _) (bump33 k).support_normed_eq.subset
      (bump33 k).nonneg_normed (bump33 k).integral_normed hc.aestronglyMeasurable
      (fun y _ => by simpa using bh y)
  refine tendsto_integral_of_dominated_convergence
    ((Icc 1 (B+1)).indicator (fun _ => |C| * d)) ?_ ?_ ?_ ?_
  · exact fun k => (((Complex.continuous_ofReal.comp
      (avg_smooth hc k).continuous).measurable).mul ha).aestronglyMeasurable
  · refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact integrableOn_const hμ.ne
  · intro k
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Icc 1 (B+1)
    · simp only [indicator_of_mem hx,norm_mul,Complex.norm_real]
      exact mul_le_mul (ba k x) (hda x hx) (norm_nonneg _) (abs_nonneg _)
    have he : avg33 h k x = 0 := by
      by_contra hh
      exact hx (avg_support hs k hh)
    simp [he,indicator_of_notMem hx]
  · refine Eventually.of_forall fun x => ?_
    have lim : Tendsto (fun k => avg33 h k x) atTop (𝓝 (h x)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous
        (φ := bump33) tendsto_one_div_add_atTop_nhds_zero_nat hc x
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).mul tendsto_const_nhds

variable {e : Env} (H : Family e) {n : ℕ} {h : ℝ → ℝ} {B : ℝ}

lemma action_integrable (hn : Odd n) (hc : Continuous h)
    (hs : Function.support h ⊆ Icc 2 B) :
    Integrable (fun x => (damp h x:ℂ)*H.a n x) primeMeasure := by
  have hd : Continuous (damp h) := by unfold damp; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (2:ℝ)) (b := B)).exists_bound_of_continuousOn hd.continuousOn
  have hm : primeMeasure (Icc 2 B) < ⊤ :=
    primeMeasure_lt_top isCompact_Icc (fun x hx => (by norm_num : (0:ℝ)<2).trans_le hx.1)
  have hi : Integrable ((Icc 2 B).indicator (fun _ => |C| * ((n:ℝ)+1))) primeMeasure :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const hm.ne)
  refine hi.mono' (((Complex.continuous_ofReal.comp hd).measurable.mul
    (H.obeys n hn).measurable).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc 2 B
  · simp only [indicator_of_mem hx,norm_mul,Complex.norm_real]
    exact mul_le_mul ((hC x hx).trans (le_abs_self _)) ((H.obeys n hn).bound x)
      (norm_nonneg _) (abs_nonneg _)
  have he : h x = 0 := by
    by_contra hh
    exact hx (hs hh)
  simp [damp,he,indicator_of_notMem hx]

theorem matches_of_wave (hn : Odd n) (hc : Continuous h)
    (hs : Function.support h ⊆ Icc 2 B) {u v : ℝ → ℂ}
    (he : ∀ t, (∫ x, modulate h t x).re = (u t * conj (v t)).re)
    (hb : ∃ D : ℝ, ∀ t, ‖∫ x, modulate h t x‖ ≤ D/(1+t^2)) :
    Matches H u v (action H n (damp h)) n := by
  refine ⟨fun k => damp (avg33 h k),?_,?_,?_,?_⟩
  · intro k
    have hs' : tsupport (damp (avg33 h k)) ⊆ Icc 1 (B+1) := by
      refine closure_minimal ?_ isClosed_Icc
      intro x hx
      apply avg_support hs k
      intro hz
      exact hx (by simp [damp,hz])
    exact ⟨(show ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-(x/2))) by fun_prop).mul
      (avg_smooth hc k),isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs',
      fun x hx => zero_lt_one.trans_le (hs' hx).1⟩
  · intro t
    simp_rw [damp_tilde,← he t]
    have lim := avg_limit hc hs (μ := volume) isCompact_Icc.measure_lt_top
      (a := wave t) (by unfold wave; fun_prop) zero_le_one (fun x _ => (wave_norm t x).le)
    exact (Complex.continuous_re.tendsto _).comp lim
  · obtain ⟨D,hD⟩ := hb
    refine ⟨D,fun k t => ?_⟩
    rw [damp_tilde]
    have hk : HasCompactSupport h :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs isClosed_Icc)
    unfold avg33
    rw [wave_product _ _ (bump33 k).integrable_normed
      (hc.integrable_of_hasCompactSupport hk)]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have h1 : ‖∫ x, modulate ((bump33 k).normed volume) t x‖ ≤ 1 := by
      apply (norm_integral_le_integral_norm _).trans
      simp only [modulate,norm_mul,wave_norm,mul_one,Complex.norm_real,
        Real.norm_of_nonneg ((bump33 k).nonneg_normed _)]
      exact (bump33 k).integral_normed.le
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hD t)
  · let a := fun x : ℝ => (Real.exp (-(x/2)):ℂ)*H.a n x
    have hm : primeMeasure (Icc 1 (B+1)) < ⊤ :=
      primeMeasure_lt_top isCompact_Icc (fun x hx => zero_lt_one.trans_le hx.1)
    have ha : Measurable a :=
      (show Measurable (fun x : ℝ => (Real.exp (-(x/2)):ℂ)) by fun_prop).mul
        (H.obeys n hn).measurable
    have lim := avg_limit hc hs hm ha (d := (n:ℝ)+1) (by positivity) (by
      intro x hx
      have hx1 := hx.1
      unfold a
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith))).trans ((H.obeys n hn).bound _))
    have act (g : ℝ → ℝ) : action H n (damp g) =
        (∫ x, (g x:ℂ)*a x ∂primeMeasure).re := by
      unfold action
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [damp,a,Complex.ofReal_mul]
      ring
    simp_rw [act]
    exact (Complex.continuous_re.tendsto _).comp lim

end FlipHarm.Conductor.ZeroSquare
end

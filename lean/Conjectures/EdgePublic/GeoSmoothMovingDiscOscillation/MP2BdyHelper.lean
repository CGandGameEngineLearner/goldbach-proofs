import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2Sobolev
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MP2BdyBoot

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

lemma interval_sq_le_cs {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hf : Continuous f) :
    (∫ v in (0 : ℝ)..τ, f v) ^ 2 ≤ τ * ∫ v in (0 : ℝ)..τ, f v ^ 2 := by
  by_cases h0 : τ = 0
  · subst h0; simp
  have hpos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm h0)
  let m := (∫ v in (0 : ℝ)..τ, f v) / τ
  have hnn : 0 ≤ ∫ v in (0 : ℝ)..τ, (f v - m) ^ 2 :=
    intervalIntegral.integral_nonneg hτ fun _ _ => sq_nonneg _
  have hexp : ∫ v in (0 : ℝ)..τ, (f v - m) ^ 2 =
      (∫ v in (0 : ℝ)..τ, f v ^ 2) - 2 * m * (∫ v in (0 : ℝ)..τ, f v) + τ * m ^ 2 := by
    have h1 : (fun v => (f v - m) ^ 2) = fun v => (f v ^ 2 - 2 * m * f v) + m ^ 2 := funext fun v => by ring
    rw [h1, intervalIntegral.integral_add (μ := volume)
          (f := fun v => f v ^ 2 - 2 * m * f v) (g := fun _ => m ^ 2)
          ((show Continuous (fun v => f v ^ 2 - 2 * m * f v) from (hf.pow 2).sub (hf.const_mul (2 * m))).intervalIntegrable 0 τ)
          intervalIntegrable_const,
        intervalIntegral.integral_sub (μ := volume)
          (f := fun v => f v ^ 2) (g := fun v => 2 * m * f v)
          ((show Continuous (fun v => f v ^ 2) from hf.pow 2).intervalIntegrable 0 τ)
          ((show Continuous (fun v => 2 * m * f v) from hf.const_mul (2 * m)).intervalIntegrable 0 τ),
        intervalIntegral.integral_const_mul (μ := volume), intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hm_eq : τ * m = ∫ v in (0 : ℝ)..τ, f v := mul_div_cancel₀ _ hpos.ne'
  have hcalc := mul_le_mul_of_nonneg_left hnn hτ
  nlinarith only [hcalc, hm_eq]

lemma interval_pow4_le_cs {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hf : Continuous f) :
    (∫ v in (0 : ℝ)..τ, f v) ^ 4 ≤ τ ^ 3 * ∫ v in (0 : ℝ)..τ, f v ^ 4 := by
  have h1 := interval_sq_le_cs hτ hf
  have h2 := interval_sq_le_cs (f := fun v => f v ^ 2) hτ (hf.pow 2)
  have h1_sq := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 : (∫ v in (0 : ℝ)..τ, (f v ^ 2) ^ 2) = ∫ v in (0 : ℝ)..τ, f v ^ 4 := by
    congr 1; ext v; ring
  rw [h4] at h2
  calc (∫ v in (0 : ℝ)..τ, f v) ^ 4
      = ((∫ v in (0 : ℝ)..τ, f v) ^ 2) ^ 2 := by ring
    _ ≤ (τ * ∫ v in (0 : ℝ)..τ, f v ^ 2) ^ 2 := h1_sq
    _ = τ ^ 2 * (∫ v in (0 : ℝ)..τ, f v ^ 2) ^ 2 := by ring
    _ ≤ τ ^ 2 * (τ * ∫ v in (0 : ℝ)..τ, f v ^ 4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)
    _ = τ ^ 3 * ∫ v in (0 : ℝ)..τ, f v ^ 4 := by ring

lemma hasDerivAt_param_int {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) {s₀ τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s => ∫ v in (0 : ℝ)..τ, f (s, v)) (∫ v in (0 : ℝ)..τ, pds f (s₀, v)) s₀ := by
  have hfc : Continuous (pds f) := (pds_cd hf).continuous
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := τ))).exists_bound_of_continuousOn hfc.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s v => f (s, v)) (F' := fun s v => pds f (s, v))
    (s := Metric.ball s₀ 1) (x₀ := s₀) (a := 0) (b := τ) (bound := fun _ => M)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s => (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hf.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 τ)
    ((hfc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun v hv s hs => by
      have hv' : v ∈ Set.Icc (0 : ℝ) τ := by rw [Set.uIoc_of_le hτ] at hv; exact Set.Ioc_subset_Icc_self hv
      have hs' : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
        have hd : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        exact ⟨by linarith only [(abs_lt.mp hd).1], by linarith only [(abs_lt.mp hd).2]⟩
      exact hM (s, v) ⟨hs', hv'⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun v _ s _ =>
      ((hf.differentiable smTop_ne_zero (s, v)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s v))).congr_deriv
        (((hf.differentiable smTop_ne_zero (s, v)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s v))).deriv.symm))
  exact h.2

lemma cont_param_int {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..p.2, g (p.1, v)) := by
  have heq : (fun p : ℝ × ℝ => ∫ v in (0 : ℝ)..p.2, g (p.1, v)) =
      fun p => ∫ u in (0 : ℝ)..1, p.2 * g (p.1, u * p.2) := funext fun p => by
    by_cases h0 : p.2 = 0
    · simp [h0]
    · have := intervalIntegral.integral_comp_mul_right (fun v => g (p.1, v)) (a := 0) (b := 1) h0
      simp only [zero_mul, one_mul, smul_eq_mul] at this
      rw [intervalIntegral.integral_const_mul (μ := volume), this, mul_inv_cancel_left₀ h0]
  rw [heq, continuous_iff_continuousAt]; intro p₀
  obtain ⟨M, hM⟩ := (((isCompact_Icc (a := p₀.1 - 1) (b := p₀.1 + 1)).prod
    (isCompact_Icc (a := p₀.2 - 1) (b := p₀.2 + 1))).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    ((continuous_snd.comp continuous_fst).mul (hg.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.mul (continuous_snd.comp continuous_fst))))).continuousOn
  exact intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (bound := fun _ => M)
    (Eventually.of_forall fun p => (continuous_const.mul (hg.comp (continuous_const.prodMk (continuous_id.mul continuous_const)))).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ one_pos) fun p hp =>
      Eventually.of_forall fun u hu => hM (p, u) (by
        have hp1 : |p.1 - p₀.1| < 1 := lt_of_le_of_lt (le_max_left _ _) (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp)
        have hp2 : |p.2 - p₀.2| < 1 := lt_of_le_of_lt (le_max_right _ _) (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hp)
        rw [Set.uIoc_of_le zero_le_one] at hu
        exact ⟨⟨⟨by linarith only [(abs_lt.mp hp1).1], by linarith only [(abs_lt.mp hp1).2]⟩,
                ⟨by linarith only [(abs_lt.mp hp2).1], by linarith only [(abs_lt.mp hp2).2]⟩⟩,
              Set.Ioc_subset_Icc_self hu⟩))
    intervalIntegrable_const
    (Eventually.of_forall fun u _ => (continuous_snd.mul (hg.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).continuousAt)

lemma pds_param_eq_on_rect {a b d : ℝ} (hab : a < b) {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    (heq : ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) d, f p = ∫ v in (0 : ℝ)..p.2, g (p.1, v)) :
    ∀ p ∈ Set.Icc a b ×ˢ Set.Icc (0 : ℝ) d, pds f p = ∫ v in (0 : ℝ)..p.2, pds g (p.1, v) := by
  have hopen : ∀ p ∈ Set.Ioo a b ×ˢ Set.Icc (0 : ℝ) d, pds f p = ∫ v in (0 : ℝ)..p.2, pds g (p.1, v) := fun p hp => by
    have hev : (fun s => f (s, p.2)) =ᶠ[𝓝 p.1] fun s => ∫ v in (0 : ℝ)..p.2, g (s, v) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun s hs => heq (s, p.2) ⟨Set.Ioo_subset_Icc_self hs, hp.2⟩
    exact hev.deriv_eq.trans (hasDerivAt_param_int hg hp.2.1).deriv
  have hc : Continuous (fun p : ℝ × ℝ => pds f p - ∫ v in (0 : ℝ)..p.2, pds g (p.1, v)) :=
    (pds_cd hf).continuous.sub (cont_param_int (pds_cd hg).continuous)
  intro p hp
  have hmem : p ∈ closure (Set.Ioo a b ×ˢ Set.Icc (0 : ℝ) d) := by
    rw [closure_prod_eq, closure_Ioo hab.ne, isClosed_Icc.closure_eq]; exact hp
  exact sub_eq_zero.mp (closure_minimal (fun q hq => by dsimp; rw [hopen q hq, sub_self])
    (isClosed_eq hc continuous_const) hmem)

lemma cont_slice_int {d : ℝ} (hd : 0 ≤ d) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun s => ∫ t in (0 : ℝ)..d, f (s, t)) := by
  rw [continuous_iff_continuousAt]; intro s₀
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := d))).exists_bound_of_continuousOn hf.continuousOn
  exact intervalIntegral.continuousAt_of_dominated_interval (μ := volume) (bound := fun _ => M)
    (Eventually.of_forall fun s => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ one_pos) fun s hs =>
      Eventually.of_forall fun t ht => hM (s, t) (by
        have hs1 : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        rw [Set.uIoc_of_le hd] at ht
        exact ⟨⟨by linarith only [(abs_lt.mp hs1).1], by linarith only [(abs_lt.mp hs1).2]⟩, Set.Ioc_subset_Icc_self ht⟩))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ => (hf.comp (continuous_id.prodMk continuous_const)).continuousAt)

lemma dbl_add {a b d : ℝ} (hd : 0 ≤ d) {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ s in a..b, ∫ t in (0 : ℝ)..d, (f (s, t) + g (s, t)) =
      (∫ s in a..b, ∫ t in (0 : ℝ)..d, f (s, t)) + ∫ s in a..b, ∫ t in (0 : ℝ)..d, g (s, t) := by
  have hi : ∀ s, ∫ t in (0 : ℝ)..d, (f (s, t) + g (s, t)) =
      (∫ t in (0 : ℝ)..d, f (s, t)) + ∫ t in (0 : ℝ)..d, g (s, t) := fun s =>
    intervalIntegral.integral_add (μ := volume)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
  simp_rw [hi]
  exact intervalIntegral.integral_add (μ := volume)
    ((cont_slice_int hd hf).intervalIntegrable a b) ((cont_slice_int hd hg).intervalIntegrable a b)

lemma dbl_cmul {a b d c : ℝ} {f : ℝ × ℝ → ℝ} :
    ∫ s in a..b, ∫ t in (0 : ℝ)..d, c * f (s, t) = c * ∫ s in a..b, ∫ t in (0 : ℝ)..d, f (s, t) := by
  simp_rw [intervalIntegral.integral_const_mul (μ := volume)]

lemma dbl_mono {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) d, f (s, t) ≤ g (s, t)) :
    ∫ s in a..b, ∫ t in (0 : ℝ)..d, f (s, t) ≤ ∫ s in a..b, ∫ t in (0 : ℝ)..d, g (s, t) :=
  intervalIntegral.integral_mono_on (μ := volume) hab
    ((cont_slice_int hd hf).intervalIntegrable a b) ((cont_slice_int hd hg).intervalIntegrable a b)
    fun s hs => intervalIntegral.integral_mono_on (μ := volume) hd
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
      ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 d)
      fun t ht => hle s hs t ht

lemma dbl_sub {a₁ b₁ d₁ a₂ b₂ d₂ : ℝ}
    (ha : a₂ ≤ a₁) (h1 : a₁ ≤ b₁) (hb : b₁ ≤ b₂) (hd1 : 0 ≤ d₁) (hd : d₁ ≤ d₂)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hnn : ∀ p, 0 ≤ f p) :
    ∫ s in a₁..b₁, ∫ t in (0 : ℝ)..d₁, f (s, t) ≤ ∫ s in a₂..b₂, ∫ t in (0 : ℝ)..d₂, f (s, t) := by
  have hinner : ∀ s, ∫ t in (0 : ℝ)..d₁, f (s, t) ≤ ∫ t in (0 : ℝ)..d₂, f (s, t) := fun s => by
    rw [intervalIntegral.integral_of_le hd1, intervalIntegral.integral_of_le (hd1.trans hd)]
    exact setIntegral_mono_set
      ((hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun t => hnn (s, t)) (Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hd⟩)
  rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le (ha.trans (h1.trans hb))]
  have hc1 := cont_slice_int hd1 hf; have hc2 := cont_slice_int (hd1.trans hd) hf
  exact (setIntegral_mono_on (hc1.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hc2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun s _ => hinner s).trans
    (setIntegral_mono_set (hc2.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun s => intervalIntegral.integral_nonneg (hd1.trans hd) fun t _ => hnn (s, t))
      (Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt ha hs.1, hs.2.trans hb⟩))

lemma dbl_const (a b d c : ℝ) :
    ∫ _s in a..b, ∫ _t in (0 : ℝ)..d, c = (b - a) * d * c := by
  simp_rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma dbl_nn {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) {f : ℝ × ℝ → ℝ} (hnn : ∀ p, 0 ≤ f p) :
    0 ≤ ∫ s in a..b, ∫ t in (0 : ℝ)..d, f (s, t) :=
  intervalIntegral.integral_nonneg hab fun s _ => intervalIntegral.integral_nonneg hd fun t _ => hnn (s, t)

lemma dbl_int_cs {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ s in a..b, ∫ t in (0 : ℝ)..d, (∫ v in (0 : ℝ)..t, g (s, v)) ^ 2 ≤
      d ^ 2 * ∫ s in a..b, ∫ t in (0 : ℝ)..d, g (s, t) ^ 2 := by
  have hbound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) d,
      (∫ v in (0 : ℝ)..t, g (s, v)) ^ 2 ≤ d * ∫ v in (0 : ℝ)..d, g (s, v) ^ 2 := fun s _ t ht => by
    have h1 := interval_sq_le_cs (f := fun v => g (s, v)) ht.1 (hg.comp (continuous_const.prodMk continuous_id))
    have h2 : ∫ v in (0 : ℝ)..t, g (s, v) ^ 2 ≤ ∫ v in (0 : ℝ)..d, g (s, v) ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hd]
      exact setIntegral_mono_set
        (((hg.pow 2).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun v hv => ⟨hv.1, hv.2.trans ht.2⟩)
    exact h1.trans (mul_le_mul ht.2 h2 (intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _) hd)
  refine (dbl_mono hab hd ((cont_param_int hg).pow 2) (((cont_slice_int hd (hg.pow 2)).comp continuous_fst).const_mul d) hbound).trans_eq ?_
  calc ∫ s in a..b, ∫ _t in (0 : ℝ)..d, d * ∫ v in (0 : ℝ)..d, g (s, v) ^ 2
      = ∫ s in a..b, d ^ 2 * ∫ v in (0 : ℝ)..d, g (s, v) ^ 2 :=
        intervalIntegral.integral_congr fun s _ => by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = d ^ 2 * ∫ s in a..b, ∫ v in (0 : ℝ)..d, g (s, v) ^ 2 := intervalIntegral.integral_const_mul (μ := volume) _ _

lemma dbl_int_p4 {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ s in a..b, ∫ t in (0 : ℝ)..d, (∫ v in (0 : ℝ)..t, g (s, v)) ^ 4 ≤
      d ^ 4 * ∫ s in a..b, ∫ t in (0 : ℝ)..d, g (s, t) ^ 4 := by
  have hbound : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) d,
      (∫ v in (0 : ℝ)..t, g (s, v)) ^ 4 ≤ d ^ 3 * ∫ v in (0 : ℝ)..d, g (s, v) ^ 4 := fun s _ t ht => by
    have h1 := interval_pow4_le_cs (f := fun v => g (s, v)) ht.1 (hg.comp (continuous_const.prodMk continuous_id))
    have h2 : ∫ v in (0 : ℝ)..t, g (s, v) ^ 4 ≤ ∫ v in (0 : ℝ)..d, g (s, v) ^ 4 := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hd]
      exact setIntegral_mono_set
        (((hg.pow 4).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun v hv => ⟨hv.1, hv.2.trans ht.2⟩)
    exact h1.trans (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 3) h2 (intervalIntegral.integral_nonneg ht.1 fun _ _ => by positivity) (pow_nonneg hd 3))
  refine (dbl_mono hab hd ((cont_param_int hg).pow 4) (((cont_slice_int hd (hg.pow 4)).comp continuous_fst).const_mul (d ^ 3)) hbound).trans_eq ?_
  calc ∫ s in a..b, ∫ _t in (0 : ℝ)..d, d ^ 3 * ∫ v in (0 : ℝ)..d, g (s, v) ^ 4
      = ∫ s in a..b, d ^ 4 * ∫ v in (0 : ℝ)..d, g (s, v) ^ 4 :=
        intervalIntegral.integral_congr fun s _ => by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = d ^ 4 * ∫ s in a..b, ∫ v in (0 : ℝ)..d, g (s, v) ^ 4 := intervalIntegral.integral_const_mul (μ := volume) _ _

lemma cnorm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma cpds_re {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ smTop u) (p : ℝ × ℝ) :
    (cpds u p).re = pds (fun q => (u q).re) p := by
  have hd := (hu.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h1 : fderiv ℝ u p (1, 0) = cpds u p := hd.deriv.symm
  have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv.symm
  change Complex.reCLM (fderiv ℝ u p (1, 0)) = pds (fun q => (u q).re) p at h2
  rwa [h1] at h2

lemma cpds_im {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ smTop u) (p : ℝ × ℝ) :
    (cpds u p).im = pds (fun q => (u q).im) p := by
  have hd := (hu.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h1 : fderiv ℝ u p (1, 0) = cpds u p := hd.deriv.symm
  have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 hd).deriv.symm
  change Complex.imCLM (fderiv ℝ u p (1, 0)) = pds (fun q => (u q).im) p at h2
  rwa [h1] at h2

lemma cpdt_re {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ smTop u) (p : ℝ × ℝ) :
    (cpdt u p).re = pdt (fun q => (u q).re) p := by
  have hd := (hu.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h1 : fderiv ℝ u p (0, 1) = cpdt u p := hd.deriv.symm
  have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv.symm
  change Complex.reCLM (fderiv ℝ u p (0, 1)) = pdt (fun q => (u q).re) p at h2
  rwa [h1] at h2

lemma cpdt_im {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ smTop u) (p : ℝ × ℝ) :
    (cpdt u p).im = pdt (fun q => (u q).im) p := by
  have hd := (hu.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h1 : fderiv ℝ u p (0, 1) = cpdt u p := hd.deriv.symm
  have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv.symm
  change Complex.imCLM (fderiv ℝ u p (0, 1)) = pdt (fun q => (u q).im) p at h2
  rwa [h1] at h2

lemma pds_mul_eq {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (p : ℝ × ℝ) :
    pds (fun q => f q * g q) p = pds f p * g p + f p * pds g p := by
  have hd1 := (hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hd2 := (hg.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h1 : fderiv ℝ f p (1, 0) = pds f p := hd1.deriv.symm
  have h2 : fderiv ℝ g p (1, 0) = pds g p := hd2.deriv.symm
  rw [← h1, ← h2]
  exact (hd1.mul hd2).deriv

lemma pdt_mul_eq {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (p : ℝ × ℝ) :
    pdt (fun q => f q * g q) p = pdt f p * g p + f p * pdt g p := by
  have hd1 := (hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hd2 := (hg.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h1 : fderiv ℝ f p (0, 1) = pdt f p := hd1.deriv.symm
  have h2 : fderiv ℝ g p (0, 1) = pdt g p := hd2.deriv.symm
  rw [← h1, ← h2]
  exact (hd1.mul hd2).deriv

lemma cpds_mul_eq {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g) (p : ℝ × ℝ) :
    cpds (fun q => f q * g q) p = cpds f p * g p + f p * cpds g p := by
  have hd1 := (hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hd2 := (hg.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h1 : fderiv ℝ f p (1, 0) = cpds f p := hd1.deriv.symm
  have h2 : fderiv ℝ g p (1, 0) = cpds g p := hd2.deriv.symm
  rw [← h1, ← h2]
  exact (hd1.mul hd2).deriv

lemma cpds_ofReal {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ smTop f) (p : ℝ × ℝ) :
    cpds (fun q => (f q : ℂ)) p = (pds f p : ℂ) := by
  have hd := (hf.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h1 : fderiv ℝ f p (1, 0) = pds f p := hd.deriv.symm
  rw [← h1]
  exact hd.ofReal_comp.deriv

lemma sq_sum2 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith only [sq_nonneg (a - b)]

lemma sq_sum3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

lemma sq_sum5 (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
    sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]

lemma cnorm_sq_sum5 (z₁ z₂ z₃ z₄ z₅ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅‖ ^ 2 ≤ 5 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2) := by
  simp only [cnorm_sq_eq, Complex.add_re, Complex.add_im]
  linarith only [sq_sum5 z₁.re z₂.re z₃.re z₄.re z₅.re, sq_sum5 z₁.im z₂.im z₃.im z₄.im z₅.im]

lemma cut_pde_eq {χ γ w : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ smTop χ) (hw : ContDiff ℝ smTop w) (p : ℝ × ℝ) :
    γ p ^ 2 * pds (pds (fun q => χ q * w q)) p + pdt (pdt (fun q => χ q * w q)) p =
      χ p * (γ p ^ 2 * pds (pds w) p + pdt (pdt w) p) +
      2 * γ p ^ 2 * pds χ p * pds w p + γ p ^ 2 * pds (pds χ) p * w p +
      2 * pdt χ p * pdt w p + pdt (pdt χ) p * w p := by
  have h2s : pds (pds (fun r => χ r * w r)) p = pds (pds χ) p * w p + 2 * pds χ p * pds w p + χ p * pds (pds w) p := by
    have hfn : (fun s => pds (fun r => χ r * w r) (s, p.2)) = fun s => pds χ (s, p.2) * w (s, p.2) + χ (s, p.2) * pds w (s, p.2) :=
      funext fun s => pds_mul_eq hχ hw (s, p.2)
    have h1 := pds_mul_eq (pds_cd hχ) hw p
    have h2 := pds_mul_eq hχ (pds_cd hw) p
    have ha := (((pds_cd hχ).mul hw).differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hb := ((hχ.mul (pds_cd hw)).differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hs := (ha.add hb).deriv
    change deriv (fun s => pds χ (s, p.2) * w (s, p.2) + χ (s, p.2) * pds w (s, p.2)) p.1 =
      fderiv ℝ (fun x => pds χ x * w x) p (1, 0) + fderiv ℝ (fun x => χ x * pds w x) p (1, 0) at hs
    change deriv (fun s => pds (fun r => χ r * w r) (s, p.2)) p.1 = _
    rw [hfn, hs, show fderiv ℝ (fun x => pds χ x * w x) p (1, 0) = pds (fun r => pds χ r * w r) p from ha.deriv.symm,
        show fderiv ℝ (fun x => χ x * pds w x) p (1, 0) = pds (fun r => χ r * pds w r) p from hb.deriv.symm, h1, h2]; ring
  have h2t : pdt (pdt (fun r => χ r * w r)) p = pdt (pdt χ) p * w p + 2 * pdt χ p * pdt w p + χ p * pdt (pdt w) p := by
    have hfn : (fun t => pdt (fun r => χ r * w r) (p.1, t)) = fun t => pdt χ (p.1, t) * w (p.1, t) + χ (p.1, t) * pdt w (p.1, t) :=
      funext fun t => pdt_mul_eq hχ hw (p.1, t)
    have h1 := pdt_mul_eq (pdt_cd hχ) hw p
    have h2 := pdt_mul_eq hχ (pdt_cd hw) p
    have ha := (((pdt_cd hχ).mul hw).differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have hb := ((hχ.mul (pdt_cd hw)).differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    have ht := (ha.add hb).deriv
    change deriv (fun t => pdt χ (p.1, t) * w (p.1, t) + χ (p.1, t) * pdt w (p.1, t)) p.2 =
      fderiv ℝ (fun x => pdt χ x * w x) p (0, 1) + fderiv ℝ (fun x => χ x * pdt w x) p (0, 1) at ht
    change deriv (fun t => pdt (fun r => χ r * w r) (p.1, t)) p.2 = _
    rw [hfn, ht, show fderiv ℝ (fun x => pdt χ x * w x) p (0, 1) = pdt (fun r => pdt χ r * w r) p from ha.deriv.symm,
        show fderiv ℝ (fun x => χ x * pdt w x) p (0, 1) = pdt (fun r => χ r * pdt w r) p from hb.deriv.symm, h1, h2]; ring
  rw [h2s, h2t]; ring

lemma rect_cut_h2 {r₁ r₂ d₁ d₂ M : ℝ} {χ γ w : ℝ × ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hχ : ContDiff ℝ smTop χ) (hγc : Continuous γ) (hw : ContDiff ℝ smTop w)
    (hχ_r : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (hχ_1 : ∀ x ∈ Set.Icc (-r₁) r₁, ∀ y ∈ Set.Icc (0 : ℝ) d₁, χ (x, y) = 1)
    (hχ_lr : ∀ y ∈ Set.Icc (0 : ℝ) d₂, χ (-r₂, y) = 0 ∧ χ (r₂, y) = 0)
    (hχ_top : ∀ x ∈ Set.Icc (-r₂) r₂, χ (x, d₂) = 0)
    (hχ_neu : ∀ x ∈ Set.Icc (-r₂) r₂, pdt χ (x, 0) = 0)
    (hχ_d : ∀ p, |pds χ p| ≤ M ∧ |pdt χ p| ≤ M ∧ |pds (pds χ) p| ≤ M ∧ |pdt (pdt χ) p| ≤ M)
    (hγ1 : ∀ x ∈ Set.Icc (-r₂) r₂, ∀ y ∈ Set.Icc (0 : ℝ) d₂, |1 - γ (x, y) ^ 2| ≤ 1 / 4)
    (hw_neu : ∀ x ∈ Set.Icc (-r₂) r₂, pdt w (x, 0) = 0) :
    ∫ x in (-r₁)..r₁, ∫ y in (0 : ℝ)..d₁, (pds (pds w) (x, y) ^ 2 + pdt (pds w) (x, y) ^ 2 + pdt (pdt w) (x, y) ^ 2) ≤
      20 * (∫ x in (-r₂)..r₂, ∫ y in (0 : ℝ)..d₂, (γ (x, y) ^ 2 * pds (pds w) (x, y) + pdt (pdt w) (x, y)) ^ 2) +
      20 * (16 * M ^ 2) * (∫ x in (-r₂)..r₂, ∫ y in (0 : ℝ)..d₂, (pds w (x, y) ^ 2 + pdt w (x, y) ^ 2 + w (x, y) ^ 2)) := by
  let v : ℝ × ℝ → ℝ := fun p => χ p * w p
  have hv_cd : ContDiff ℝ smTop v := hχ.mul hw
  have hsub : ∫ x in (-r₁)..r₁, ∫ y in (0 : ℝ)..d₁, (pds (pds w) (x, y) ^ 2 + pdt (pds w) (x, y) ^ 2 + pdt (pdt w) (x, y) ^ 2) ≤
      ∫ x in (-r₂)..r₂, ∫ y in (0 : ℝ)..d₂, (pds (pds v) (x, y) ^ 2 + 2 * pdt (pds v) (x, y) ^ 2 + pdt (pdt v) (x, y) ^ 2) := by
    have hcongr : ∀ x ∈ Set.Icc (-r₁) r₁, ∀ y ∈ Set.Icc (0 : ℝ) d₁,
        pds (pds w) (x, y) ^ 2 + pdt (pds w) (x, y) ^ 2 + pdt (pdt w) (x, y) ^ 2 ≤
        pds (pds v) (x, y) ^ 2 + 2 * pdt (pds v) (x, y) ^ 2 + pdt (pdt v) (x, y) ^ 2 := fun x hx y hy => by
      have hev : ∀ q ∈ Set.Ioo (-r₁) r₁ ×ˢ Set.Ioo (0 : ℝ) d₁, v q = w q := fun q hq => by
        dsimp [v]; rw [hχ_1 q.1 (Set.Ioo_subset_Icc_self hq.1) q.2 (Set.Ioo_subset_Icc_self hq.2), one_mul]
      have hmem : (x, y) ∈ closure (Set.Ioo (-r₁) r₁ ×ˢ Set.Ioo (0 : ℝ) d₁) := by
        rw [closure_prod_eq, closure_Ioo (by linarith only [hr₁]), closure_Ioo hd₁.ne]; exact ⟨hx, hy⟩
      have hss : pds (pds v) (x, y) = pds (pds w) (x, y) := sub_eq_zero.mp (closure_minimal (fun q hq => by
        have h1 : (fun s => pds v (s, q.2)) =ᶠ[𝓝 q.1] fun s => pds w (s, q.2) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq.1) fun s hs =>
            Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr => hev (r, q.2) ⟨hr, hq.2⟩)
        change deriv (fun s => pds v (s, q.2)) q.1 - deriv (fun s => pds w (s, q.2)) q.1 = 0
        rw [h1.deriv_eq, sub_self])
        (isClosed_eq ((pds_cd (pds_cd hv_cd)).continuous.sub (pds_cd (pds_cd hw)).continuous) continuous_const) hmem)
      have hst : pdt (pds v) (x, y) = pdt (pds w) (x, y) := sub_eq_zero.mp (closure_minimal (fun q hq => by
        have h1 : (fun t => pds v (q.1, t)) =ᶠ[𝓝 q.2] fun t => pds w (q.1, t) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq.2) fun t ht =>
            Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq.1) fun r hr => hev (r, t) ⟨hr, ht⟩)
        change deriv (fun t => pds v (q.1, t)) q.2 - deriv (fun t => pds w (q.1, t)) q.2 = 0
        rw [h1.deriv_eq, sub_self])
        (isClosed_eq ((pdt_cd (pds_cd hv_cd)).continuous.sub (pdt_cd (pds_cd hw)).continuous) continuous_const) hmem)
      have htt : pdt (pdt v) (x, y) = pdt (pdt w) (x, y) := sub_eq_zero.mp (closure_minimal (fun q hq => by
        have h1 : (fun t => pdt v (q.1, t)) =ᶠ[𝓝 q.2] fun t => pdt w (q.1, t) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq.2) fun t ht =>
            Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr => hev (q.1, r) ⟨hq.1, hr⟩)
        change deriv (fun t => pdt v (q.1, t)) q.2 - deriv (fun t => pdt w (q.1, t)) q.2 = 0
        rw [h1.deriv_eq, sub_self])
        (isClosed_eq ((pdt_cd (pdt_cd hv_cd)).continuous.sub (pdt_cd (pdt_cd hw)).continuous) continuous_const) hmem)
      rw [hss, hst, htt]; linarith only [sq_nonneg (pdt (pds w) (x, y))]
    exact (dbl_mono (by linarith only [hr₁] : -r₁ ≤ r₁) hd₁.le
      ((((pds_cd (pds_cd hw)).continuous.pow 2).add ((pdt_cd (pds_cd hw)).continuous.pow 2)).add ((pdt_cd (pdt_cd hw)).continuous.pow 2))
      ((((pds_cd (pds_cd hv_cd)).continuous.pow 2).add (((pdt_cd (pds_cd hv_cd)).continuous.pow 2).const_mul 2)).add ((pdt_cd (pdt_cd hv_cd)).continuous.pow 2))
      hcongr).trans (dbl_sub (by linarith only [hr]) (by linarith only [hr₁]) hr.le hd₁.le hd.le
      ((((pds_cd (pds_cd hv_cd)).continuous.pow 2).add (((pdt_cd (pds_cd hv_cd)).continuous.pow 2).const_mul 2)).add ((pdt_cd (pdt_cd hv_cd)).continuous.pow 2))
      fun _ => add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))) (sq_nonneg _))
  have hneu_v : ∀ x ∈ Set.Icc (-r₂) r₂, pdt v (x, 0) = 0 := fun x hx => by
    have := pdt_mul_eq hχ hw (x, 0); change pdt v (x, 0) = _ at this
    rw [this, hχ_neu x hx, hw_neu x hx, zero_mul, mul_zero, add_zero]
  have hh2 := rect_neumann_h2 (by linarith only [hr₁, hr] : -r₂ ≤ r₂) (hd₁.trans hd).le hγc hγ1 hv_cd
    (fun y hy => by dsimp [v]; rw [(hχ_lr y hy).1, zero_mul])
    (fun y hy => by dsimp [v]; rw [(hχ_lr y hy).2, zero_mul])
    (fun x hx => by dsimp [v]; rw [hχ_top x hx, zero_mul]) hneu_v
  have hpt : ∀ x ∈ Set.Icc (-r₂) r₂, ∀ y ∈ Set.Icc (0 : ℝ) d₂,
      (γ (x, y) ^ 2 * pds (pds v) (x, y) + pdt (pdt v) (x, y)) ^ 2 ≤
        5 * (γ (x, y) ^ 2 * pds (pds w) (x, y) + pdt (pdt w) (x, y)) ^ 2 +
        5 * (16 * M ^ 2) * (pds w (x, y) ^ 2 + pdt w (x, y) ^ 2 + w (x, y) ^ 2) := fun x hx y hy => by
    rw [cut_pde_eq hχ hw (x, y)]
    have hγ2 : γ (x, y) ^ 2 ≤ 2 := by linarith only [(abs_le.mp (hγ1 x hx y hy)).1]
    have hχ2 : χ (x, y) ^ 2 ≤ 1 := by have hm := hχ_r (x, y); nlinarith only [hm.1, hm.2]
    obtain ⟨ds_m, dt_m, dss_m, dtt_m⟩ := hχ_d (x, y)
    have hds2 : pds χ (x, y) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ds_m 2
    have hdt2 : pdt χ (x, y) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) dt_m 2
    have hdss2 : pds (pds χ) (x, y) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) dss_m 2
    have hdtt2 : pdt (pdt χ) (x, y) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) dtt_m 2
    have hγ4 : γ (x, y) ^ 4 ≤ 4 := by nlinarith only [hγ2, sq_nonneg (γ (x, y))]
    have hs := sq_sum5 (χ (x, y) * (γ (x, y) ^ 2 * pds (pds w) (x, y) + pdt (pdt w) (x, y)))
      (2 * γ (x, y) ^ 2 * pds χ (x, y) * pds w (x, y)) (γ (x, y) ^ 2 * pds (pds χ) (x, y) * w (x, y))
      (2 * pdt χ (x, y) * pdt w (x, y)) (pdt (pdt χ) (x, y) * w (x, y))
    have t1 : (χ (x, y) * (γ (x, y) ^ 2 * pds (pds w) (x, y) + pdt (pdt w) (x, y))) ^ 2 ≤
        (γ (x, y) ^ 2 * pds (pds w) (x, y) + pdt (pdt w) (x, y)) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hχ2
    have t2 : (2 * γ (x, y) ^ 2 * pds χ (x, y) * pds w (x, y)) ^ 2 ≤ 16 * M ^ 2 * pds w (x, y) ^ 2 := by
      have : (2 * γ (x, y) ^ 2 * pds χ (x, y) * pds w (x, y)) ^ 2 = 4 * (γ (x, y) ^ 4 * pds χ (x, y) ^ 2) * pds w (x, y) ^ 2 := by ring
      rw [this]
      have hgp : γ (x, y) ^ 4 * pds χ (x, y) ^ 2 ≤ 4 * M ^ 2 :=
        mul_le_mul hγ4 hds2 (sq_nonneg _) (by norm_num)
      nlinarith only [hgp, sq_nonneg (pds w (x, y))]
    have t3 : (γ (x, y) ^ 2 * pds (pds χ) (x, y) * w (x, y)) ^ 2 ≤ 4 * M ^ 2 * w (x, y) ^ 2 := by
      have : (γ (x, y) ^ 2 * pds (pds χ) (x, y) * w (x, y)) ^ 2 = (γ (x, y) ^ 4 * pds (pds χ) (x, y) ^ 2) * w (x, y) ^ 2 := by ring
      rw [this]
      have hgp : γ (x, y) ^ 4 * pds (pds χ) (x, y) ^ 2 ≤ 4 * M ^ 2 :=
        mul_le_mul hγ4 hdss2 (sq_nonneg _) (by norm_num)
      nlinarith only [hgp, sq_nonneg (w (x, y))]
    have t4 : (2 * pdt χ (x, y) * pdt w (x, y)) ^ 2 ≤ 4 * M ^ 2 * pdt w (x, y) ^ 2 := by
      have : (2 * pdt χ (x, y) * pdt w (x, y)) ^ 2 = 4 * pdt χ (x, y) ^ 2 * pdt w (x, y) ^ 2 := by ring
      rw [this]; nlinarith only [hdt2, sq_nonneg (pdt w (x, y))]
    have t5 : (pdt (pdt χ) (x, y) * w (x, y)) ^ 2 ≤ M ^ 2 * w (x, y) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hdtt2 (sq_nonneg _)
    nlinarith only [hs, t1, t2, t3, t4, t5, sq_nonneg M, sq_nonneg (pds w (x, y)), sq_nonneg (pdt w (x, y)), sq_nonneg (w (x, y))]
  have hm := dbl_mono (by linarith only [hr₁, hr] : -r₂ ≤ r₂) (hd₁.trans hd).le
    (f := fun p => (γ p ^ 2 * pds (pds v) p + pdt (pdt v) p) ^ 2)
    (g := fun p => 5 * (γ p ^ 2 * pds (pds w) p + pdt (pdt w) p) ^ 2 + 5 * (16 * M ^ 2) * (pds w p ^ 2 + pdt w p ^ 2 + w p ^ 2))
    ((((hγc.pow 2).mul (pds_cd (pds_cd hv_cd)).continuous).add (pdt_cd (pdt_cd hv_cd)).continuous).pow 2)
    ((((((hγc.pow 2).mul (pds_cd (pds_cd hw)).continuous).add (pdt_cd (pdt_cd hw)).continuous).pow 2).const_mul 5).add
      ((((((pds_cd hw).continuous.pow 2).add ((pdt_cd hw).continuous.pow 2)).add (hw.continuous.pow 2))).const_mul (5 * (16 * M ^ 2))))
    hpt
  rw [dbl_add (hd₁.trans hd).le
        (f := fun p => 5 * (γ p ^ 2 * pds (pds w) p + pdt (pdt w) p) ^ 2)
        (g := fun p => 5 * (16 * M ^ 2) * (pds w p ^ 2 + pdt w p ^ 2 + w p ^ 2))
        (((((hγc.pow 2).mul (pds_cd (pds_cd hw)).continuous).add (pdt_cd (pdt_cd hw)).continuous).pow 2).const_mul 5)
        ((((((pds_cd hw).continuous.pow 2).add ((pdt_cd hw).continuous.pow 2)).add (hw.continuous.pow 2))).const_mul (5 * (16 * M ^ 2))),
      dbl_cmul (c := 5) (f := fun p => (γ p ^ 2 * pds (pds w) p + pdt (pdt w) p) ^ 2),
      dbl_cmul (c := 5 * (16 * M ^ 2)) (f := fun p => pds w p ^ 2 + pdt w p ^ 2 + w p ^ 2)] at hm
  have h4m := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)
  rw [mul_add, ← mul_assoc, ← mul_assoc] at h4m
  rw [show 4 * 5 = (20 : ℝ) by norm_num, show 4 * (5 * (16 * M ^ 2)) = 20 * (16 * M ^ 2) by ring] at h4m
  exact (hsub.trans hh2).trans h4m

lemma rect_cut_h2_cplx {r₁ r₂ d₁ d₂ M : ℝ} {χ γ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hχ : ContDiff ℝ smTop χ) (hγc : Continuous γ) (hu : ContDiff ℝ smTop u)
    (hχ_r : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1)
    (hχ_1 : ∀ x ∈ Set.Icc (-r₁) r₁, ∀ y ∈ Set.Icc (0 : ℝ) d₁, χ (x, y) = 1)
    (hχ_lr : ∀ y ∈ Set.Icc (0 : ℝ) d₂, χ (-r₂, y) = 0 ∧ χ (r₂, y) = 0)
    (hχ_top : ∀ x ∈ Set.Icc (-r₂) r₂, χ (x, d₂) = 0)
    (hχ_neu : ∀ x ∈ Set.Icc (-r₂) r₂, pdt χ (x, 0) = 0)
    (hχ_d : ∀ p, |pds χ p| ≤ M ∧ |pdt χ p| ≤ M ∧ |pds (pds χ) p| ≤ M ∧ |pdt (pdt χ) p| ≤ M)
    (hγ1 : ∀ x ∈ Set.Icc (-r₂) r₂, ∀ y ∈ Set.Icc (0 : ℝ) d₂, |1 - γ (x, y) ^ 2| ≤ 1 / 4)
    (hu_neu : ∀ x ∈ Set.Icc (-r₂) r₂, cpdt u (x, 0) = 0) :
    ∫ x in (-r₁)..r₁, ∫ y in (0 : ℝ)..d₁, (‖cpds (cpds u) (x, y)‖ ^ 2 + ‖cpdt (cpds u) (x, y)‖ ^ 2 + ‖cpdt (cpdt u) (x, y)‖ ^ 2) ≤
      20 * (∫ x in (-r₂)..r₂, ∫ y in (0 : ℝ)..d₂, ‖((γ (x, y) ^ 2 : ℝ) : ℂ) * cpds (cpds u) (x, y) + cpdt (cpdt u) (x, y)‖ ^ 2) +
      20 * (16 * M ^ 2) * (∫ x in (-r₂)..r₂, ∫ y in (0 : ℝ)..d₂, (‖cpds u (x, y)‖ ^ 2 + ‖cpdt u (x, y)‖ ^ 2 + ‖u (x, y)‖ ^ 2)) := by
  let ur : ℝ × ℝ → ℝ := fun p => (u p).re
  let ui : ℝ × ℝ → ℝ := fun p => (u p).im
  have hur : ContDiff ℝ smTop ur := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ smTop ui := Complex.imCLM.contDiff.comp hu
  have h1 := rect_cut_h2 hr₁ hr hd₁ hd hχ hγc hur hχ_r hχ_1 hχ_lr hχ_top hχ_neu hχ_d hγ1
    fun x hx => by rw [← cpdt_re hu, hu_neu x hx]; rfl
  have h2 := rect_cut_h2 hr₁ hr hd₁ hd hχ hγc hui hχ_r hχ_1 hχ_lr hχ_top hχ_neu hχ_d hγ1
    fun x hx => by rw [← cpdt_im hu, hu_neu x hx]; rfl
  have hcr : ∀ p, ‖cpds (cpds u) p‖ ^ 2 = pds (pds ur) p ^ 2 + pds (pds ui) p ^ 2 := fun p => by
    rw [cnorm_sq_eq, cpds_re (cpds_cd hu), cpds_im (cpds_cd hu),
        show (fun q => (cpds u q).re) = pds ur from funext (cpds_re hu),
        show (fun q => (cpds u q).im) = pds ui from funext (cpds_im hu)]
  have hct : ∀ p, ‖cpdt (cpds u) p‖ ^ 2 = pdt (pds ur) p ^ 2 + pdt (pds ui) p ^ 2 := fun p => by
    rw [cnorm_sq_eq, cpdt_re (cpds_cd hu), cpdt_im (cpds_cd hu),
        show (fun q => (cpds u q).re) = pds ur from funext (cpds_re hu),
        show (fun q => (cpds u q).im) = pds ui from funext (cpds_im hu)]
  have htt : ∀ p, ‖cpdt (cpdt u) p‖ ^ 2 = pdt (pdt ur) p ^ 2 + pdt (pdt ui) p ^ 2 := fun p => by
    rw [cnorm_sq_eq, cpdt_re (cpdt_cd hu), cpdt_im (cpdt_cd hu),
        show (fun q => (cpdt u q).re) = pdt ur from funext (cpdt_re hu),
        show (fun q => (cpdt u q).im) = pdt ui from funext (cpdt_im hu)]
  have hpde_n : ∀ p, ‖((γ p ^ 2 : ℝ) : ℂ) * cpds (cpds u) p + cpdt (cpdt u) p‖ ^ 2 =
      (γ p ^ 2 * pds (pds ur) p + pdt (pdt ur) p) ^ 2 + (γ p ^ 2 * pds (pds ui) p + pdt (pdt ui) p) ^ 2 := fun p => by
    rw [cnorm_sq_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    rw [cpds_re (cpds_cd hu), cpds_im (cpds_cd hu), cpdt_re (cpdt_cd hu), cpdt_im (cpdt_cd hu),
        show (fun q => (cpds u q).re) = pds ur from funext (cpds_re hu),
        show (fun q => (cpds u q).im) = pds ui from funext (cpds_im hu),
        show (fun q => (cpdt u q).re) = pdt ur from funext (cpdt_re hu),
        show (fun q => (cpdt u q).im) = pdt ui from funext (cpdt_im hu)]
  have hlo_n : ∀ p, ‖cpds u p‖ ^ 2 + ‖cpdt u p‖ ^ 2 + ‖u p‖ ^ 2 =
      (pds ur p ^ 2 + pdt ur p ^ 2 + ur p ^ 2) + (pds ui p ^ 2 + pdt ui p ^ 2 + ui p ^ 2) := fun p => by
    rw [cnorm_sq_eq, cnorm_sq_eq, cnorm_sq_eq, cpds_re hu, cpds_im hu, cpdt_re hu, cpdt_im hu]; ring
  have hL : ∀ p, ‖cpds (cpds u) p‖ ^ 2 + ‖cpdt (cpds u) p‖ ^ 2 + ‖cpdt (cpdt u) p‖ ^ 2 =
      (pds (pds ur) p ^ 2 + pdt (pds ur) p ^ 2 + pdt (pdt ur) p ^ 2) +
      (pds (pds ui) p ^ 2 + pdt (pds ui) p ^ 2 + pdt (pdt ui) p ^ 2) := fun p => by
    rw [hcr, hct, htt]; ring
  have hI1_eq :
      ∫ s in (-r₁)..r₁, ∫ t in (0 : ℝ)..d₁,
        ((pds (pds ur) (s, t) ^ 2 + pdt (pds ur) (s, t) ^ 2 + pdt (pdt ur) (s, t) ^ 2) +
         (pds (pds ui) (s, t) ^ 2 + pdt (pds ui) (s, t) ^ 2 + pdt (pdt ui) (s, t) ^ 2)) =
      (∫ s in (-r₁)..r₁, ∫ t in (0 : ℝ)..d₁, (pds (pds ur) (s, t) ^ 2 + pdt (pds ur) (s, t) ^ 2 + pdt (pdt ur) (s, t) ^ 2)) +
      (∫ s in (-r₁)..r₁, ∫ t in (0 : ℝ)..d₁, (pds (pds ui) (s, t) ^ 2 + pdt (pds ui) (s, t) ^ 2 + pdt (pdt ui) (s, t) ^ 2)) :=
    dbl_add hd₁.le
      (f := fun p => pds (pds ur) p ^ 2 + pdt (pds ur) p ^ 2 + pdt (pdt ur) p ^ 2)
      (g := fun p => pds (pds ui) p ^ 2 + pdt (pds ui) p ^ 2 + pdt (pdt ui) p ^ 2)
      ((((pds_cd (pds_cd hur)).continuous.pow 2).add ((pdt_cd (pds_cd hur)).continuous.pow 2)).add ((pdt_cd (pdt_cd hur)).continuous.pow 2))
      ((((pds_cd (pds_cd hui)).continuous.pow 2).add ((pdt_cd (pds_cd hui)).continuous.pow 2)).add ((pdt_cd (pdt_cd hui)).continuous.pow 2))
  have hI2_eq :
      ∫ s in (-r₂)..r₂, ∫ t in (0 : ℝ)..d₂,
        ((γ (s, t) ^ 2 * pds (pds ur) (s, t) + pdt (pdt ur) (s, t)) ^ 2 +
         (γ (s, t) ^ 2 * pds (pds ui) (s, t) + pdt (pdt ui) (s, t)) ^ 2) =
      (∫ s in (-r₂)..r₂, ∫ t in (0 : ℝ)..d₂, (γ (s, t) ^ 2 * pds (pds ur) (s, t) + pdt (pdt ur) (s, t)) ^ 2) +
      (∫ s in (-r₂)..r₂, ∫ t in (0 : ℝ)..d₂, (γ (s, t) ^ 2 * pds (pds ui) (s, t) + pdt (pdt ui) (s, t)) ^ 2) :=
    dbl_add (hd₁.trans hd).le
      (f := fun p => (γ p ^ 2 * pds (pds ur) p + pdt (pdt ur) p) ^ 2)
      (g := fun p => (γ p ^ 2 * pds (pds ui) p + pdt (pdt ui) p) ^ 2)
      ((((hγc.pow 2).mul (pds_cd (pds_cd hur)).continuous).add (pdt_cd (pdt_cd hur)).continuous).pow 2)
      ((((hγc.pow 2).mul (pds_cd (pds_cd hui)).continuous).add (pdt_cd (pdt_cd hui)).continuous).pow 2)
  have hI3_eq :
      ∫ s in (-r₂)..r₂, ∫ t in (0 : ℝ)..d₂,
        ((pds ur (s, t) ^ 2 + pdt ur (s, t) ^ 2 + ur (s, t) ^ 2) +
         (pds ui (s, t) ^ 2 + pdt ui (s, t) ^ 2 + ui (s, t) ^ 2)) =
      (∫ s in (-r₂)..r₂, ∫ t in (0 : ℝ)..d₂, (pds ur (s, t) ^ 2 + pdt ur (s, t) ^ 2 + ur (s, t) ^ 2)) +
      (∫ s in (-r₂)..r₂, ∫ t in (0 : ℝ)..d₂, (pds ui (s, t) ^ 2 + pdt ui (s, t) ^ 2 + ui (s, t) ^ 2)) :=
    dbl_add (hd₁.trans hd).le
      (f := fun p => pds ur p ^ 2 + pdt ur p ^ 2 + ur p ^ 2)
      (g := fun p => pds ui p ^ 2 + pdt ui p ^ 2 + ui p ^ 2)
      ((((pds_cd hur).continuous.pow 2).add ((pdt_cd hur).continuous.pow 2)).add (hur.continuous.pow 2))
      ((((pds_cd hui).continuous.pow 2).add ((pdt_cd hui).continuous.pow 2)).add (hui.continuous.pow 2))
  simp_rw [hL, hpde_n, hlo_n]
  rw [hI1_eq, hI2_eq, hI3_eq]
  linarith only [h1, h2]


end GeoMovingDisc

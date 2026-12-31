import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity
import Conjectures.EdgePublic.TothAdditiveCorrelation
import Conjectures.EdgePublic.TothSpectralMultiplicity

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped Classical BigOperators RealInnerProductSpace

namespace TothUnitaryModel

abbrev lam2 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 2)

lemma cleanDens_spec {w : ℝ → ℝ} (hw_nn : ∀ s, 0 ≤ w s)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)) :
    ∃ w' : ℝ → ℝ, Measurable w' ∧ (∀ s, 0 ≤ w' s) ∧ IntegrableOn w' (Set.Icc (0 : ℝ) 2) ∧
      w' =ᵐ[lam2] w := by
  let g := hw_int.aestronglyMeasurable.mk w
  have hgm : Measurable g := hw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgae : w =ᵐ[lam2] g := hw_int.aestronglyMeasurable.ae_eq_mk
  refine ⟨fun s => max 0 (g s), measurable_const.max hgm, fun s => le_max_left _ _, ?_, ?_⟩
  · refine hw_int.congr_fun_ae ?_
    filter_upwards [hgae] with s hs
    exact hs.trans (max_eq_right (hs ▸ hw_nn s)).symm
  · filter_upwards [hgae] with s hs
    exact (max_eq_right (hs ▸ hw_nn s)).trans hs.symm

def μDens (w : ℝ → ℝ) : Measure ℝ :=
  lam2.withDensity (fun s => ENNReal.ofReal (w s))

lemma isFiniteMeasure_μDens (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)) :
    IsFiniteMeasure (μDens w) := by
  refine ⟨?_⟩
  unfold μDens
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lt_of_le_of_lt
    (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (le_abs_self (w s)))
    (by
      have h := hw_int.hasFiniteIntegral
      simp only [HasFiniteIntegral, Real.norm_eq_abs, ← ofReal_norm] at h
      exact h)

lemma μDens_Icc_compl (w : ℝ → ℝ) : μDens w (Set.Icc (0 : ℝ) 2)ᶜ = 0 := by
  unfold μDens
  rw [withDensity_apply _ measurableSet_Icc.compl]
  have h0 : lam2 (Set.Icc (0 : ℝ) 2)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  simp [Measure.restrict_eq_zero.mpr h0]

lemma memLp_polyEval (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)) (p : ℝ[X]) :
    MemLp (fun s => p.eval s) 2 (μDens w) := by
  haveI : IsFiniteMeasure (μDens w) := isFiniteMeasure_μDens w hw_int
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 2, ‖p.eval s‖ ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (2 : ℝ) ^ i := by
    intro s hs
    rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_pow, abs_of_nonneg hs.1]
    gcongr
    · exact hs.1
    · exact hs.2
  exact MemLp.of_bound p.continuous.aestronglyMeasurable _
    (by
      rw [ae_iff]
      exact measure_mono_null (fun s hs => fun hI => hs (hbd s hI)) (μDens_Icc_compl w))

def polyToLp (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)) :
    ℝ[X] →ₗ[ℝ] Lp ℝ 2 (μDens w) where
  toFun p := (memLp_polyEval w hw_int p).toLp (fun s => p.eval s)
  map_add' p q := by
    apply Lp.ext
    filter_upwards [(memLp_polyEval w hw_int (p + q)).coeFn_toLp,
      (memLp_polyEval w hw_int p).coeFn_toLp,
      (memLp_polyEval w hw_int q).coeFn_toLp,
      Lp.coeFn_add ((memLp_polyEval w hw_int p).toLp _) ((memLp_polyEval w hw_int q).toLp _)] with s h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, Polynomial.eval_add]
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [(memLp_polyEval w hw_int (c • p)).coeFn_toLp,
      (memLp_polyEval w hw_int p).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_polyEval w hw_int p).toLp _)] with s h1 h2 h3
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h2, Polynomial.eval_smul, smul_eq_mul]

lemma polyToLp_coeFn (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)) (p : ℝ[X]) :
    (polyToLp w hw_int p : ℝ → ℝ) =ᵐ[μDens w] fun s => p.eval s :=
  (memLp_polyEval w hw_int p).coeFn_toLp

lemma polyToLp_dense (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)) :
    Dense (Set.range (polyToLp w hw_int)) := by
  haveI : IsFiniteMeasure (μDens w) := isFiniteMeasure_μDens w hw_int
  rw [Metric.dense_iff]
  intro f ε hε
  have hε2_pos : 0 < ε / 2 := by linarith
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  obtain ⟨g, _, hg_dist, hg_cont, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_mem : MemLp g 2 (μDens w) :=
    MemLp.of_bound hg_cont.aestronglyMeasurable M (by
      rw [ae_iff]
      exact measure_mono_null (fun s hs => fun hI => hs (hM s hI)) (μDens_Icc_compl w))
  have hdist1 : ‖hg_mem.toLp g - f‖ ≤ ε / 2 := by
    rw [Lp.norm_def]
    have hae : ((hg_mem.toLp g - f : Lp ℝ 2 (μDens w)) : ℝ → ℝ) =ᵐ[μDens w] -(fun s => f s - g s) := by
      filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) f, hg_mem.coeFn_toLp] with s h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.neg_apply]; ring
    rw [eLpNorm_congr_ae hae, eLpNorm_neg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist).trans_eq (ENNReal.toReal_ofReal hε2_pos.le)
  set C : ℝ := 1 + (μDens w Set.univ).toReal ^ ((1 : ℝ) / 2)
  have hC_pos : 0 < C := by positivity
  set δ : ℝ := ε / (4 * C)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 2 g hg_cont.continuousOn δ hδ_pos
  refine ⟨polyToLp w hw_int p, ?_, ⟨p, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdist2 : ‖polyToLp w hw_int p - hg_mem.toLp g‖ < ε / 2 := by
    rw [Lp.norm_def]
    have hbd : ∀ᵐ s ∂(μDens w), ‖((polyToLp w hw_int p - hg_mem.toLp g : Lp ℝ 2 (μDens w)) : ℝ → ℝ) s‖ ≤ δ := by
      have hae : ((polyToLp w hw_int p - hg_mem.toLp g : Lp ℝ 2 (μDens w)) : ℝ → ℝ) =ᵐ[μDens w]
          fun s => p.eval s - g s := by
        filter_upwards [Lp.coeFn_sub (polyToLp w hw_int p) (hg_mem.toLp g),
          polyToLp_coeFn w hw_int p, hg_mem.coeFn_toLp] with s h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      filter_upwards [hae, ae_iff.mpr (μDens_Icc_compl w)] with s hs hI
      rw [hs, Real.norm_eq_abs]
      exact (hp s hI).le
    have hle := eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hbd (p := 2)
    have hto : (eLpNorm ((polyToLp w hw_int p - hg_mem.toLp g : Lp ℝ 2 (μDens w)) : ℝ → ℝ) 2 (μDens w)).toReal ≤
        δ * (μDens w Set.univ).toReal ^ ((1 : ℝ) / 2) := by
      have hne : (μDens w Set.univ) ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal δ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)) ENNReal.ofReal_ne_top
      have htr := ENNReal.toReal_mono hne hle
      simpa [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hδ_pos.le, mul_comm] using htr
    have hlt : δ * (μDens w Set.univ).toReal ^ ((1 : ℝ) / 2) < ε / 2 := by
      have hsq : (μDens w Set.univ).toReal ^ ((1 : ℝ) / 2) < C := by dsimp only [C]; linarith
      calc δ * (μDens w Set.univ).toReal ^ ((1 : ℝ) / 2)
          < δ * C := mul_lt_mul_of_pos_left hsq hδ_pos
        _ = ε / 4 := by dsimp only [δ]; field_simp [hC_pos.ne']
        _ < ε / 2 := by linarith
    exact lt_of_le_of_lt hto hlt
  have htri : ‖polyToLp w hw_int p - f‖ ≤
      ‖polyToLp w hw_int p - hg_mem.toLp g‖ + ‖hg_mem.toLp g - f‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (polyToLp w hw_int p - hg_mem.toLp g) (hg_mem.toLp g - f)
  linarith

lemma memLp_mulS {μ : Measure ℝ} (hsupp : μ (Set.Icc (0 : ℝ) 2)ᶜ = 0) (f : Lp ℝ 2 μ) :
    MemLp (fun s => s * (f : ℝ → ℝ) s) 2 μ := by
  refine MemLp.mono' (((Lp.memLp f).const_mul 2).norm)
    (measurable_id.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  rw [ae_iff]
  refine measure_mono_null (fun s hs => fun hI => hs ?_) hsupp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hI.1, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right hI.2 (abs_nonneg _)

def mulSLin (μ : Measure ℝ) (hsupp : μ (Set.Icc (0 : ℝ) 2)ᶜ = 0) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mulS hsupp f).toLp (fun s => s * (f : ℝ → ℝ) s)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_mulS hsupp (f + g)).coeFn_toLp,
          (memLp_mulS hsupp f).coeFn_toLp, (memLp_mulS hsupp g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mulS hsupp f).toLp _) ((memLp_mulS hsupp g).toLp _)] with s h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]; ring
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_mulS hsupp (c • f)).coeFn_toLp,
          (memLp_mulS hsupp f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mulS hsupp f).toLp _)] with s h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul]
        ring }
    2
    (fun f => by
      change ‖(memLp_mulS hsupp f).toLp (fun s => s * (f : ℝ → ℝ) s)‖ ≤ 2 * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have h1 : eLpNorm (((memLp_mulS hsupp f).toLp (fun s => s * (f : ℝ → ℝ) s) : Lp ℝ 2 μ) : ℝ → ℝ) 2 μ ≤
          ENNReal.ofReal 2 * eLpNorm (f : ℝ → ℝ) 2 μ := by
        rw [eLpNorm_congr_ae (memLp_mulS hsupp f).coeFn_toLp]
        have hle : eLpNorm (fun s => s * (f : ℝ → ℝ) s) 2 μ ≤
            eLpNorm (fun s => (2 : ℝ) * (f : ℝ → ℝ) s) 2 μ := by
          have hae : ∀ᵐ s ∂μ, ‖s * (f : ℝ → ℝ) s‖ ≤ ‖(2 : ℝ) * (f : ℝ → ℝ) s‖ := by
            rw [ae_iff]
            refine measure_mono_null (fun s hs => fun hI => hs ?_) hsupp
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hI.1, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_right hI.2 (abs_nonneg _)
          exact eLpNorm_mono_ae (memLp_mulS hsupp f).aestronglyMeasurable hae
        refine hle.trans ?_
        change eLpNorm ((2 : ℝ) • (f : ℝ → ℝ)) 2 μ ≤ ENNReal.ofReal 2 * eLpNorm (f : ℝ → ℝ) 2 μ
        rw [eLpNorm_const_smul]
        rw [show ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 from Real.eNorm_eq_ofReal (by norm_num)]
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) h1
      simpa [ENNReal.toReal_mul] using h2)

lemma mulSLin_coeFn (μ : Measure ℝ) (hsupp : μ (Set.Icc (0 : ℝ) 2)ᶜ = 0) (f : Lp ℝ 2 μ) :
    (mulSLin μ hsupp f : ℝ → ℝ) =ᵐ[μ] fun s => s * (f : ℝ → ℝ) s :=
  (memLp_mulS hsupp f).coeFn_toLp

lemma polyToLp_mul_X (w : ℝ → ℝ) (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)) (p : ℝ[X]) :
    polyToLp w hw_int (X * p) = mulSLin (μDens w) (μDens_Icc_compl w) (polyToLp w hw_int p) := by
  apply Lp.ext
  filter_upwards [polyToLp_coeFn w hw_int (X * p),
    mulSLin_coeFn (μDens w) (μDens_Icc_compl w) (polyToLp w hw_int p),
    polyToLp_coeFn w hw_int p] with s h1 h2 h3
  rw [h1, h2, h3, Polynomial.eval_mul, Polynomial.eval_X]

def posSupp (w : ℝ → ℝ) : Set ℝ := Set.Icc (0 : ℝ) 2 ∩ {s | 0 < w s}

lemma measurableSet_posSupp {w : ℝ → ℝ} (hw_m : Measurable w) : MeasurableSet (posSupp w) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const hw_m)

lemma restrict_posSupp_compl {w : ℝ → ℝ} (_hw_m : Measurable w) :
    (volume.restrict (posSupp w)) (Set.Icc (0 : ℝ) 2)ᶜ = 0 := by
  rw [Measure.restrict_apply measurableSet_Icc.compl]
  have hemp : (Set.Icc (0 : ℝ) 2)ᶜ ∩ posSupp w = ∅ := by
    ext s; simp only [posSupp, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    tauto
  rw [hemp, measure_empty]

lemma eLpNorm_mul_sqrt_eq {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
    {φ : ℝ → ℝ} (hφ_m : AEStronglyMeasurable φ (μDens w)) :
    eLpNorm (fun s => φ s * Real.sqrt (w s)) 2 (volume.restrict (posSupp w)) =
      eLpNorm φ 2 (μDens w) := by
  have hac : volume.restrict (posSupp w) ≪ μDens w := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.restrict_apply hA]
    unfold μDens at h0
    rw [withDensity_apply _ hA] at h0
    have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hw_m)).mp h0
    change ∀ᵐ s ∂(lam2.restrict A), ENNReal.ofReal (w s) = 0 at hae0
    rw [ae_restrict_iff' hA] at hae0
    have hsub : A ∩ posSupp w ⊆ {s | ¬(s ∈ A → ENNReal.ofReal (w s) = 0)} ∩ Set.Icc (0 : ℝ) 2 := by
      rintro s ⟨hsA, hI, hp⟩
      exact ⟨fun h => (ENNReal.ofReal_pos.mpr hp).ne' (h hsA), hI⟩
    refine measure_mono_null hsub ?_
    have := ae_iff.mp hae0
    rwa [Measure.restrict_apply' measurableSet_Icc] at this
  have hmul_m : AEStronglyMeasurable (fun s => φ s * Real.sqrt (w s)) (volume.restrict (posSupp w)) :=
    (hφ_m.mono_ac hac).mul (Real.continuous_sqrt.measurable.comp hw_m).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmul_m,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hφ_m]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  unfold μDens
  rw [show lam2.withDensity (fun s => ENNReal.ofReal (w s)) = lam2.withDensity (ENNReal.ofReal ∘ w) from rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ENNReal.measurable_ofReal.comp hw_m) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← lintegral_indicator (measurableSet_posSupp hw_m)]
  unfold lam2
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  by_cases hI : s ∈ Set.Icc (0 : ℝ) 2
  · by_cases hp : 0 < w s
    · have hS : s ∈ posSupp w := ⟨hI, hp⟩
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hI, Pi.mul_apply, Function.comp_apply]
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : ‖Real.sqrt (w s)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (w s) := by
        rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hw_nn s)]
      rw [hsq, mul_comm]
    · have hw0 : w s = 0 := le_antisymm (le_of_not_gt hp) (hw_nn s)
      have hS : s ∉ posSupp w := fun h => hp h.2
      rw [Set.indicator_of_notMem hS, Set.indicator_of_mem hI, Pi.mul_apply, Function.comp_apply,
        hw0, ENNReal.ofReal_zero, zero_mul]
  · have hS : s ∉ posSupp w := fun h => hI h.1
    rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hI]

lemma ac_posSupp_μDens {w : ℝ → ℝ} (hw_m : Measurable w) :
    volume.restrict (posSupp w) ≪ μDens w := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.restrict_apply hA]
  unfold μDens at h0
  rw [withDensity_apply _ hA] at h0
  have hae0 := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hw_m)).mp h0
  change ∀ᵐ s ∂(lam2.restrict A), ENNReal.ofReal (w s) = 0 at hae0
  rw [ae_restrict_iff' hA] at hae0
  have hsub : A ∩ posSupp w ⊆ {s | ¬(s ∈ A → ENNReal.ofReal (w s) = 0)} ∩ Set.Icc (0 : ℝ) 2 := by
    rintro s ⟨hsA, hI, hp⟩
    exact ⟨fun h => (ENNReal.ofReal_pos.mpr hp).ne' (h hsA), hI⟩
  refine measure_mono_null hsub ?_
  have := ae_iff.mp hae0
  rwa [Measure.restrict_apply' measurableSet_Icc] at this

lemma ac_μDens_posSupp {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s) :
    μDens w ≪ volume.restrict (posSupp w) := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  unfold μDens
  rw [withDensity_apply _ hA]
  rw [Measure.restrict_apply hA] at h0
  have hpos0 : ∫⁻ s in A ∩ Set.Icc (0 : ℝ) 2, ENNReal.ofReal (w s) = 0 := by
    rw [← lintegral_indicator (hA.inter measurableSet_Icc)]
    have hle : (A ∩ Set.Icc (0 : ℝ) 2).indicator (fun s => ENNReal.ofReal (w s)) =ᵐ[volume]
        (A ∩ posSupp w).indicator (fun s => ENNReal.ofReal (w s)) := by
      refine Eventually.of_forall fun s => ?_
      by_cases hs : s ∈ A ∩ Set.Icc (0 : ℝ) 2
      · by_cases hp : 0 < w s
        · have hmem : s ∈ A ∩ posSupp w := ⟨hs.1, hs.2, hp⟩
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
        · have hnmem : s ∉ A ∩ posSupp w := fun h => hp h.2.2
          rw [Set.indicator_of_mem hs, Set.indicator_of_notMem hnmem,
            le_antisymm (le_of_not_gt hp) (hw_nn s), ENNReal.ofReal_zero]
      · have hnmem : s ∉ A ∩ posSupp w := fun h => hs ⟨h.1, h.2.1⟩
        rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hnmem]
    rw [lintegral_congr_ae hle, lintegral_indicator (hA.inter (measurableSet_posSupp hw_m)),
      Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  simpa [lam2, Measure.restrict_restrict hA] using hpos0

lemma memLp_div_sqrt {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
    (ψ : Lp ℝ 2 (volume.restrict (posSupp w))) :
    MemLp (fun s => (ψ : ℝ → ℝ) s / Real.sqrt (w s)) 2 (μDens w) := by
  have hm : AEStronglyMeasurable (fun s => (ψ : ℝ → ℝ) s / Real.sqrt (w s)) (μDens w) :=
    ((Lp.aestronglyMeasurable ψ).mono_ac (ac_μDens_posSupp hw_m hw_nn)).aemeasurable.div
      (Real.continuous_sqrt.measurable.comp hw_m).aemeasurable |>.aestronglyMeasurable
  have heq := eLpNorm_mul_sqrt_eq hw_m hw_nn hm
  have hdiv : eLpNorm (fun s => (ψ : ℝ → ℝ) s / Real.sqrt (w s) * Real.sqrt (w s)) 2
      (volume.restrict (posSupp w)) = eLpNorm (ψ : ℝ → ℝ) 2 (volume.restrict (posSupp w)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_posSupp hw_m)] with s hs
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs.2).ne']
  show eLpNorm _ 2 (μDens w) < ⊤
  rw [← heq, hdiv]
  exact (Lp.memLp ψ).eLpNorm_lt_top

lemma memLp_mul_sqrt {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
    (φ : Lp ℝ 2 (μDens w)) :
    MemLp (fun s => (φ : ℝ → ℝ) s * Real.sqrt (w s)) 2 (volume.restrict (posSupp w)) := by
  show eLpNorm _ 2 _ < ⊤
  rw [eLpNorm_mul_sqrt_eq hw_m hw_nn (Lp.aestronglyMeasurable φ)]
  exact (Lp.memLp φ).eLpNorm_lt_top

def rescaleIsom {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s) :
    Lp ℝ 2 (volume.restrict (posSupp w)) ≃ₗᵢ[ℝ] Lp ℝ 2 (μDens w) where
  toFun ψ := (memLp_div_sqrt hw_m hw_nn ψ).toLp _
  invFun φ := (memLp_mul_sqrt hw_m hw_nn φ).toLp _
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [(memLp_div_sqrt hw_m hw_nn (ψ₁ + ψ₂)).coeFn_toLp,
      (memLp_div_sqrt hw_m hw_nn ψ₁).coeFn_toLp,
      (memLp_div_sqrt hw_m hw_nn ψ₂).coeFn_toLp,
      (ac_μDens_posSupp hw_m hw_nn).ae_eq (Lp.coeFn_add ψ₁ ψ₂),
      Lp.coeFn_add ((memLp_div_sqrt hw_m hw_nn ψ₁).toLp _) ((memLp_div_sqrt hw_m hw_nn ψ₂).toLp _)] with s h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, add_div]
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [(memLp_div_sqrt hw_m hw_nn (c • ψ)).coeFn_toLp,
      (memLp_div_sqrt hw_m hw_nn ψ).coeFn_toLp,
      (ac_μDens_posSupp hw_m hw_nn).ae_eq (Lp.coeFn_smul c ψ),
      Lp.coeFn_smul c ((memLp_div_sqrt hw_m hw_nn ψ).toLp _)] with s h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  left_inv ψ := by
    apply Lp.ext
    have h2 : (((memLp_div_sqrt hw_m hw_nn ψ).toLp _ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[volume.restrict (posSupp w)]
        fun s => (ψ : ℝ → ℝ) s / Real.sqrt (w s) :=
      (ac_posSupp_μDens hw_m).ae_eq (memLp_div_sqrt hw_m hw_nn ψ).coeFn_toLp
    filter_upwards [(memLp_mul_sqrt hw_m hw_nn _).coeFn_toLp, h2,
      ae_restrict_mem (measurableSet_posSupp hw_m)] with s h1 h2 hs
    rw [h1, h2, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs.2).ne']
  right_inv φ := by
    apply Lp.ext
    have hae_pos : ∀ᵐ s ∂(μDens w), 0 < w s := by
      rw [ae_iff]
      unfold μDens
      have hms : MeasurableSet {a : ℝ | ¬0 < w a} := ((measurableSet_Ioi (a := (0 : ℝ))).preimage hw_m).compl
      rw [withDensity_apply _ hms]
      refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hw_m)).mpr ?_
      filter_upwards [ae_restrict_mem hms] with s hs
      have h0 : w s = 0 := le_antisymm (le_of_not_gt hs) (hw_nn s)
      simp [h0]
    have h2 : (((memLp_mul_sqrt hw_m hw_nn φ).toLp _ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[μDens w]
        fun s => (φ : ℝ → ℝ) s * Real.sqrt (w s) :=
      (ac_μDens_posSupp hw_m hw_nn).ae_eq (memLp_mul_sqrt hw_m hw_nn φ).coeFn_toLp
    filter_upwards [(memLp_div_sqrt hw_m hw_nn _).coeFn_toLp, h2, hae_pos] with s h1 h2 hs
    rw [h1, h2, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hs).ne']
  norm_map' ψ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    change eLpNorm (((memLp_div_sqrt hw_m hw_nn ψ).toLp _ : Lp ℝ 2 (μDens w)) : ℝ → ℝ) 2 (μDens w) = _
    rw [eLpNorm_congr_ae (memLp_div_sqrt hw_m hw_nn ψ).coeFn_toLp]
    rw [← eLpNorm_mul_sqrt_eq hw_m hw_nn
      ((memLp_div_sqrt hw_m hw_nn ψ).aestronglyMeasurable)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_posSupp hw_m)] with s hs
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hs.2).ne']

lemma rescaleIsom_mulSLin {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
    (ψ : Lp ℝ 2 (volume.restrict (posSupp w))) :
    rescaleIsom hw_m hw_nn (mulSLin (volume.restrict (posSupp w)) (restrict_posSupp_compl hw_m) ψ) =
      mulSLin (μDens w) (μDens_Icc_compl w) (rescaleIsom hw_m hw_nn ψ) := by
  apply Lp.ext
  have h1 : ((mulSLin (volume.restrict (posSupp w)) (restrict_posSupp_compl hw_m) ψ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[μDens w]
      fun s => s * (ψ : ℝ → ℝ) s :=
    (ac_μDens_posSupp hw_m hw_nn).ae_eq (mulSLin_coeFn _ _ ψ)
  have h2 : ((rescaleIsom hw_m hw_nn ψ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[μDens w]
      fun s => (ψ : ℝ → ℝ) s / Real.sqrt (w s) := (memLp_div_sqrt hw_m hw_nn ψ).coeFn_toLp
  have h0 : ((rescaleIsom hw_m hw_nn (mulSLin (volume.restrict (posSupp w)) (restrict_posSupp_compl hw_m) ψ) : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[μDens w]
      fun s => (mulSLin (volume.restrict (posSupp w)) (restrict_posSupp_compl hw_m) ψ : ℝ → ℝ) s / Real.sqrt (w s) :=
    (memLp_div_sqrt hw_m hw_nn _).coeFn_toLp
  filter_upwards [h0, mulSLin_coeFn (μDens w) (μDens_Icc_compl w) _, h1, h2] with s hs1 hs2 hs3 hs4
  rw [hs1, hs2, hs3, hs4, mul_div_assoc]

lemma aeval_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (p : ℝ[X]) (x y : H) :
    ⟪x, (Polynomial.aeval A p) y⟫ = ⟪(Polynomial.aeval A p) x, y⟫ := by
  have hpow : ∀ (n : ℕ) (a b : H), ⟪a, (A ^ n) b⟫ = ⟪(A ^ n) a, b⟫ := by
    intro n
    induction n with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b
      calc ⟪a, (A ^ (n + 1)) b⟫ = ⟪a, A ((A ^ n) b)⟫ := by rw [pow_succ']; rfl
        _ = ⟪A a, (A ^ n) b⟫ := hAsymm _ _
        _ = ⟪(A ^ n) (A a), b⟫ := ih _ _
        _ = ⟪(A ^ (n + 1)) a, b⟫ := by rw [pow_succ]; rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, ContinuousLinearMap.add_apply, inner_add_right, inner_add_left, hp, hq]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    rw [hpow]

lemma aeval_inner_eq_integral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (u : H) (w : ℝ → ℝ) (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2))
    (hmom : ∀ n : ℕ, ⟪u, (A ^ n) u⟫ = ∫ s in (0 : ℝ)..2, s ^ n * w s)
    (p : ℝ[X]) :
    ⟪u, (Polynomial.aeval A p) u⟫ = ∫ s, p.eval s ∂(μDens w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp_int : Integrable (fun s => p.eval s) (μDens w) := by
      haveI := isFiniteMeasure_μDens w hw_int
      exact ((Lp.memLp (polyToLp w hw_int p)).integrable one_le_two).congr (polyToLp_coeFn w hw_int p)
    have hq_int : Integrable (fun s => q.eval s) (μDens w) := by
      haveI := isFiniteMeasure_μDens w hw_int
      exact ((Lp.memLp (polyToLp w hw_int q)).integrable one_le_two).congr (polyToLp_coeFn w hw_int q)
    simp only [map_add, ContinuousLinearMap.add_apply, inner_add_right, hp, hq,
      Polynomial.eval_add]
    exact (integral_add hp_int hq_int).symm
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_smul_right, hmom n, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← integral_Icc_eq_integral_Ioc]
    unfold μDens
    rw [show lam2.withDensity (fun s => ENNReal.ofReal (w s)) = lam2.withDensity (ENNReal.ofReal ∘ w) from rfl,
      integral_withDensity_eq_integral_toReal_smul (ENNReal.measurable_ofReal.comp hw_m)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp [ENNReal.toReal_ofReal (hw_nn s), mul_comm]

lemma aeval_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (u : H) (w : ℝ → ℝ) (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2))
    (hmom : ∀ n : ℕ, ⟪u, (A ^ n) u⟫ = ∫ s in (0 : ℝ)..2, s ^ n * w s)
    (p : ℝ[X]) :
    ‖(Polynomial.aeval A p) u‖ = ‖polyToLp w hw_int p‖ := by
  have hsq : ‖(Polynomial.aeval A p) u‖ ^ 2 = ‖polyToLp w hw_int p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← aeval_symm A hAsymm p, ← ContinuousLinearMap.mul_apply, ← map_mul,
      aeval_inner_eq_integral A u w hw_m hw_nn hw_int hmom (p * p), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [polyToLp_coeFn w hw_int p] with s hs
    simp only [RCLike.inner_apply, conj_trivial, hs, Polynomial.eval_mul]
  nlinarith [norm_nonneg ((Polynomial.aeval A p) u), norm_nonneg (polyToLp w hw_int p)]

theorem cyclic_subspace_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : H →L[ℝ] H) (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (u : H) (w : ℝ → ℝ) (hw_nn : ∀ s, 0 ≤ w s)
    (hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2))
    (hmom : ∀ n : ℕ, ⟪u, (A ^ n) u⟫ = ∫ s in (0 : ℝ)..2, s ^ n * w s) :
    ∃ (w' : ℝ → ℝ) (hw'_m : Measurable w'), (∀ s, 0 ≤ w' s) ∧ IntegrableOn w' (Set.Icc (0 : ℝ) 2) ∧
      ∃ E : Lp ℝ 2 (volume.restrict (posSupp w')) →ₗᵢ[ℝ] H,
        (∀ ψ, A (E ψ) = E (mulSLin (volume.restrict (posSupp w')) (restrict_posSupp_compl hw'_m) ψ)) ∧
        u ∈ LinearMap.range E.toLinearMap ∧
        (∀ n : ℕ, (A ^ n) u ∈ LinearMap.range E.toLinearMap) ∧
        LinearMap.range E.toLinearMap ≤ (Submodule.span ℝ (Set.range fun n : ℕ => (A ^ n) u)).topologicalClosure := by
  obtain ⟨w', hw'_m, hw'_nn, hw'_int, hw'_ae⟩ := cleanDens_spec hw_nn hw_int
  have hmom' : ∀ n : ℕ, ⟪u, (A ^ n) u⟫ = ∫ s in (0 : ℝ)..2, s ^ n * w' s := fun n => by
    rw [hmom n, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hw'_ae] with s hs
    rw [hs]
  let P := polyToLp w' hw'_int
  have hnorm : ∀ p : ℝ[X], ‖(Polynomial.aeval A p) u‖ = ‖P p‖ :=
    aeval_norm_sq A hAsymm u w' hw'_m hw'_nn hw'_int hmom'
  have hwelldef : ∀ p q : ℝ[X], P p = P q → (Polynomial.aeval A p) u = (Polynomial.aeval A q) u := by
    intro p q hpq
    have h0 : ‖(Polynomial.aeval A (p - q)) u‖ = 0 := by rw [hnorm, map_sub, hpq, sub_self, norm_zero]
    rw [norm_eq_zero, map_sub, ContinuousLinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  let D : Submodule ℝ (Lp ℝ 2 (μDens w')) := LinearMap.range P
  let Jfun : D → H := fun d => (Polynomial.aeval A (Classical.choose d.2)) u
  have hJfun_eq : ∀ p : ℝ[X], Jfun ⟨P p, p, rfl⟩ = (Polynomial.aeval A p) u := fun p =>
    hwelldef _ p (Classical.choose_spec (⟨p, rfl⟩ : P p ∈ D))
  let J : D →ₗᵢ[ℝ] H :=
    { toFun := Jfun
      map_add' := fun d₁ d₂ => by
        obtain ⟨p, hp⟩ := d₁.2
        obtain ⟨q, hq⟩ := d₂.2
        have h1 : d₁ = ⟨P p, p, rfl⟩ := Subtype.ext hp.symm
        have h2 : d₂ = ⟨P q, q, rfl⟩ := Subtype.ext hq.symm
        have h12 : d₁ + d₂ = ⟨P (p + q), p + q, rfl⟩ := Subtype.ext (by simp [map_add, hp, hq])
        rw [h12, h1, h2, hJfun_eq, hJfun_eq, hJfun_eq, map_add, ContinuousLinearMap.add_apply]
      map_smul' := fun c d => by
        obtain ⟨p, hp⟩ := d.2
        have h1 : d = ⟨P p, p, rfl⟩ := Subtype.ext hp.symm
        have h2 : c • d = ⟨P (c • p), c • p, rfl⟩ := Subtype.ext (by simp [map_smul, hp])
        rw [h2, h1, hJfun_eq, hJfun_eq, map_smul, ContinuousLinearMap.smul_apply, RingHom.id_apply]
      norm_map' := fun d => by
        obtain ⟨p, hp⟩ := d.2
        have h1 : d = ⟨P p, p, rfl⟩ := Subtype.ext hp.symm
        rw [h1]
        change ‖Jfun ⟨P p, p, rfl⟩‖ = ‖P p‖
        rw [hJfun_eq, hnorm] }
  have hD_dense : Dense (D : Set (Lp ℝ 2 (μDens w'))) := polyToLp_dense w' hw'_int
  let seqOf (φ : Lp ℝ 2 (μDens w')) : ℕ → D := fun n =>
    ⟨_, (Metric.dense_iff.mp hD_dense φ (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec.2⟩
  have hseq_tendsto : ∀ φ : Lp ℝ 2 (μDens w'), Tendsto (fun n => (seqOf φ n : Lp ℝ 2 (μDens w'))) atTop (𝓝 φ) := by
    intro φ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have hd : dist (seqOf φ n : Lp ℝ 2 (μDens w')) φ < 1 / ((n : ℝ) + 1) := by
      have h := (Metric.dense_iff.mp hD_dense φ (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec.1
      rw [Metric.mem_ball] at h
      exact h
    refine lt_of_lt_of_le hd ?_
    exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
      (by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)).trans hN.le
  have hJ_cauchy : ∀ φ : Lp ℝ 2 (μDens w'), CauchySeq (fun n => J (seqOf φ n)) := by
    intro φ
    have hcs : CauchySeq (fun n => (seqOf φ n : Lp ℝ 2 (μDens w'))) := (hseq_tendsto φ).cauchySeq
    rw [Metric.cauchySeq_iff] at hcs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : dist (J (seqOf φ m)) (J (seqOf φ n)) =
        dist (seqOf φ m : Lp ℝ 2 (μDens w')) (seqOf φ n : Lp ℝ 2 (μDens w')) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, J.norm_map]; rfl
    rw [hdist]
    exact hN m hm n hn
  let Ifun (φ : Lp ℝ 2 (μDens w')) : H := (cauchySeq_tendsto_of_complete (hJ_cauchy φ)).choose
  have hIfun_tendsto : ∀ φ : Lp ℝ 2 (μDens w'), Tendsto (fun n => J (seqOf φ n)) atTop (𝓝 (Ifun φ)) :=
    fun φ => (cauchySeq_tendsto_of_complete (hJ_cauchy φ)).choose_spec
  have hIfun_eq_of_tendsto : ∀ (φ : Lp ℝ 2 (μDens w')) (s : ℕ → D),
      Tendsto (fun n => (s n : Lp ℝ 2 (μDens w'))) atTop (𝓝 φ) →
      Tendsto (fun n => J (s n)) atTop (𝓝 (Ifun φ)) := by
    intro φ s hs
    have hdiff : Tendsto (fun n => ‖J (s n) - J (seqOf φ n)‖) atTop (𝓝 0) := by
      have heq : (fun n => ‖J (s n) - J (seqOf φ n)‖) = fun n => ‖(s n : Lp ℝ 2 (μDens w')) - (seqOf φ n : Lp ℝ 2 (μDens w'))‖ := by
        funext n; rw [← map_sub, J.norm_map]; rfl
      rw [heq]
      simpa [sub_self, norm_zero] using (hs.sub (hseq_tendsto φ)).norm
    have hsub : Tendsto (fun n => J (s n) - J (seqOf φ n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff
    simpa [sub_add_cancel] using hsub.add (hIfun_tendsto φ)
  have hIfun_J : ∀ d : D, Ifun d.1 = J d := fun d =>
    tendsto_nhds_unique (hIfun_eq_of_tendsto d.1 (fun _ => d) tendsto_const_nhds) tendsto_const_nhds
  let I : Lp ℝ 2 (μDens w') →ₗᵢ[ℝ] H :=
    { toFun := Ifun
      map_add' := fun φ₁ φ₂ =>
        tendsto_nhds_unique
          (hIfun_eq_of_tendsto (φ₁ + φ₂) (fun n => seqOf φ₁ n + seqOf φ₂ n)
            ((hseq_tendsto φ₁).add (hseq_tendsto φ₂)))
          (by simpa [map_add] using (hIfun_tendsto φ₁).add (hIfun_tendsto φ₂))
      map_smul' := fun c φ =>
        tendsto_nhds_unique
          (hIfun_eq_of_tendsto (c • φ) (fun n => c • seqOf φ n)
            ((hseq_tendsto φ).const_smul c))
          (by simpa [map_smul] using (hIfun_tendsto φ).const_smul c)
      norm_map' := fun φ =>
        tendsto_nhds_unique (hIfun_tendsto φ).norm
          (by
            have heq : (fun n => ‖J (seqOf φ n)‖) = fun n => ‖(seqOf φ n : Lp ℝ 2 (μDens w'))‖ := by
              funext n; exact J.norm_map _
            rw [heq]
            exact (hseq_tendsto φ).norm) }
  have hI_poly : ∀ p : ℝ[X], I (P p) = (Polynomial.aeval A p) u := fun p => by
    change Ifun (P p) = _; rw [hIfun_J ⟨P p, p, rfl⟩]; exact hJfun_eq p
  let R := rescaleIsom hw'_m hw'_nn
  let E : Lp ℝ 2 (volume.restrict (posSupp w')) →ₗᵢ[ℝ] H := I.comp R.toLinearIsometry
  refine ⟨w', hw'_m, hw'_nn, hw'_int, E, ?_, ?_, ?_, ?_⟩
  · intro ψ
    have hI_mul : ∀ φ : Lp ℝ 2 (μDens w'), A (I φ) = I (mulSLin (μDens w') (μDens_Icc_compl w') φ) := by
      intro φ
      refine tendsto_nhds_unique
        ((A.continuous.tendsto (I φ)).comp (hIfun_tendsto φ)) ?_
      have hmul_tendsto : Tendsto (fun n => mulSLin (μDens w') (μDens_Icc_compl w') (seqOf φ n : Lp ℝ 2 (μDens w')))
          atTop (𝓝 (mulSLin (μDens w') (μDens_Icc_compl w') φ)) :=
        ((mulSLin (μDens w') (μDens_Icc_compl w')).continuous.tendsto φ).comp (hseq_tendsto φ)
      have hI_cont : Tendsto (fun n => I (mulSLin (μDens w') (μDens_Icc_compl w') (seqOf φ n : Lp ℝ 2 (μDens w'))))
          atTop (𝓝 (I (mulSLin (μDens w') (μDens_Icc_compl w') φ))) :=
        (I.continuous.tendsto _).comp hmul_tendsto
      refine hI_cont.congr fun n => ?_
      dsimp only [Function.comp_apply]
      obtain ⟨p, hp⟩ := (seqOf φ n).2
      rw [← hp, ← polyToLp_mul_X, hI_poly, show J (seqOf φ n) = I (seqOf φ n : Lp ℝ 2 (μDens w')) from (hIfun_J _).symm,
        ← hp, hI_poly, map_mul, Polynomial.aeval_X, ContinuousLinearMap.mul_apply]
    change A (I (R ψ)) = I (R (mulSLin _ _ ψ))
    rw [hI_mul, rescaleIsom_mulSLin]
  · refine ⟨R.symm (P 1), ?_⟩
    change I (R (R.symm (P 1))) = u
    rw [R.apply_symm_apply, hI_poly, map_one, ContinuousLinearMap.one_apply]
  · intro n
    refine ⟨R.symm (P (X ^ n)), ?_⟩
    change I (R (R.symm (P (X ^ n)))) = (A ^ n) u
    rw [R.apply_symm_apply, hI_poly, map_pow, Polynomial.aeval_X]
  · rintro _ ⟨ψ, rfl⟩
    change I (R ψ) ∈ _
    refine mem_closure_of_tendsto (hIfun_tendsto (R ψ)) (Eventually.of_forall fun n => ?_)
    obtain ⟨p, hseqp⟩ := (seqOf (R ψ) n).2
    have heq : J (seqOf (R ψ) n) = (Polynomial.aeval A p) u := by
      have : seqOf (R ψ) n = ⟨P p, p, rfl⟩ := Subtype.ext hseqp.symm
      rw [this]; exact hJfun_eq p
    rw [heq]
    clear hseqp heq
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, ContinuousLinearMap.add_apply]
      have hpair : ∀ i : Fin 2, (![(Polynomial.aeval A p) u, (Polynomial.aeval A q) u] i) ∈
          Submodule.span ℝ (Set.range fun n : ℕ => (A ^ n) u) := by
        intro i; fin_cases i; exact hp; exact hq
      have hsum := Submodule.sum_mem _ fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => hpair i
      simpa [Fin.sum_univ_two] using hsum
    | monomial k c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
        smul_apply, one_apply_eq_self]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)

lemma orth_invariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (V : Submodule ℝ H) (hV : ∀ x ∈ V, A x ∈ V) :
    ∀ y ∈ Vᗮ, A y ∈ Vᗮ := by
  intro y hy x hx
  rw [hAsymm x y]
  exact hy (A x) (hV x hx)

lemma pow_mem_of_mem_invariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (V : Submodule ℝ H) (hV : ∀ x ∈ V, A x ∈ V)
    {u : H} (hu : u ∈ V) (n : ℕ) : (A ^ n) u ∈ V := by
  induction n with
  | zero => simpa using hu
  | succ n ih => rw [pow_succ']; exact hV _ ih

lemma closed_submodule_invariant_of_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (u : H) (V : Submodule ℝ H) (hV_closed : IsClosed (V : Set H))
    (hV_inv : ∀ x ∈ V, A x ∈ V) (hu : u ∈ V) :
    (Submodule.span ℝ (Set.range fun n : ℕ => (A ^ n) u)).topologicalClosure ≤ V := by
  have hsub : Submodule.span ℝ (Set.range fun n : ℕ => (A ^ n) u) ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact pow_mem_of_mem_invariant A V hV_inv hu n
  exact closure_minimal hsub hV_closed

lemma isClosed_range_isometry {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : E →ₗᵢ[ℝ] H) : IsClosed (LinearMap.range f.toLinearMap : Set H) := by
  have hcomp : IsComplete (Set.range f) := f.isometry.isUniformInducing.isComplete_range
  exact hcomp.isClosed

def rangeSubmodule {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : E →ₗᵢ[ℝ] H) : Submodule ℝ H :=
  LinearMap.range f.toLinearMap

instance instCompleteSpace_rangeSubmodule {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (f : E →ₗᵢ[ℝ] H) : CompleteSpace (rangeSubmodule f) :=
  (isClosed_range_isometry f).completeSpace_coe

lemma isometry_eq_top_of_orth_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {V : Submodule ℝ H} [CompleteSpace V] (h : ∀ x : H, x ∈ Vᗮ → x = 0) :
    V = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have horth : x - V.starProjection x ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
  have h0 : x - V.starProjection x = 0 := h _ horth
  rw [sub_eq_zero] at h0
  rw [h0]
  exact (V.orthogonalProjectionOnto x).2

structure CyclicStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : H →L[ℝ] H) where
  w : ℝ → ℝ
  hw_m : Measurable w
  hw_nn : ∀ s, 0 ≤ w s
  hw_int : IntegrableOn w (Set.Icc (0 : ℝ) 2)
  E : Lp ℝ 2 (volume.restrict (posSupp w)) →ₗᵢ[ℝ] H
  intertwine : ∀ ψ, A (E ψ) = E (mulSLin (volume.restrict (posSupp w)) (restrict_posSupp_compl hw_m) ψ)

def GreedyState (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) :=
  { V : Submodule ℝ H // IsClosed (V : Set H) ∧ ∀ x ∈ V, A x ∈ V }

lemma greedy_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (hspec : ∀ u : H, ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ n : ℕ, ⟪u, (A ^ n) u⟫ = ∫ s in (0 : ℝ)..2, s ^ n * w s)
    (st : GreedyState H A) (dk : H) :
    ∃ (cs : CyclicStep A) (st' : GreedyState H A),
      st.1 ≤ st'.1 ∧
      dk ∈ st'.1 ∧
      LinearMap.range cs.E.toLinearMap ≤ st.1ᗮ ∧
      LinearMap.range cs.E.toLinearMap ≤ st'.1 ∧
      (∀ x : H, x ∈ st.1ᗮ → x ∈ (LinearMap.range cs.E.toLinearMap)ᗮ → x ∈ st'.1ᗮ) := by
  haveI : CompleteSpace st.1 := st.2.1.completeSpace_coe
  let u : H := dk - st.1.starProjection dk
  have hu_orth : u ∈ st.1ᗮ := st.1.sub_starProjection_mem_orthogonal dk
  obtain ⟨w, hw_nn, hw_int, hmom⟩ := hspec u
  obtain ⟨w', hw'_m, hw'_nn, hw'_int, E, hE_int, hu_mem, _, hE_le⟩ :=
    cyclic_subspace_isometry A hAsymm u w hw_nn hw_int hmom
  let C : Submodule ℝ H := LinearMap.range E.toLinearMap
  have hC_orth : C ≤ st.1ᗮ :=
    hE_le.trans (closed_submodule_invariant_of_range A u st.1ᗮ
      (Submodule.isClosed_orthogonal st.1) (orth_invariant A hAsymm st.1 st.2.2) hu_orth)
  have hC_inv : ∀ x ∈ C, A x ∈ C := by
    rintro _ ⟨ψ, rfl⟩; exact ⟨mulSLin _ _ ψ, (hE_int ψ).symm⟩
  let V' : Submodule ℝ H := (st.1 ⊔ C).topologicalClosure
  have hV'_inv : ∀ x ∈ V', A x ∈ V' := by
    intro x hx
    have hsup_inv : ∀ y ∈ st.1 ⊔ C, A y ∈ st.1 ⊔ C := by
      intro y hy
      rw [Submodule.mem_sup] at hy
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨A a, st.2.2 a ha, A b, hC_inv b hb, rfl⟩
    have hpre : IsClosed (A ⁻¹' (V' : Set H)) := (isClosed_closure).preimage A.continuous
    have hsub : ((st.1 ⊔ C : Submodule ℝ H) : Set H) ⊆ A ⁻¹' (V' : Set H) :=
      fun y hy => subset_closure (hsup_inv y hy)
    exact closure_minimal hsub hpre hx
  refine ⟨⟨w', hw'_m, hw'_nn, hw'_int, E, hE_int⟩, ⟨V', isClosed_closure, hV'_inv⟩,
    fun x hx => subset_closure (Submodule.mem_sup_left hx), ?_, hC_orth,
    fun x hx => subset_closure (Submodule.mem_sup_right hx), ?_⟩
  · have hsum : st.1.starProjection dk + u = dk := by dsimp only [u]; abel
    rw [← hsum]
    exact subset_closure (Submodule.mem_sup.mpr ⟨st.1.starProjection dk, (st.1.orthogonalProjectionOnto dk).2, u, hu_mem, rfl⟩)
  · intro x hxs hxc y hy
    have hsub : ((st.1 ⊔ C : Submodule ℝ H) : Set H) ⊆ (Submodule.span ℝ {x})ᗮ := by
      intro z hz
      change z ∈ st.1 ⊔ C at hz
      rw [Submodule.mem_sup] at hz
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [real_inner_comm, inner_smul_right, inner_add_left,
        hxs a ha, hxc b hb, zero_add, mul_zero]
    have hmem := closure_minimal hsub (Submodule.isClosed_orthogonal _) hy
    have := hmem x (Submodule.mem_span_singleton_self x)
    rwa [real_inner_comm] at this

theorem greedy_cyclic_decomposition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : H →L[ℝ] H) (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫)
    (hspec : ∀ u : H, ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ n : ℕ, ⟪u, (A ^ n) u⟫ = ∫ s in (0 : ℝ)..2, s ^ n * w s)
    (d : ℕ → H) (hd : Dense (Set.range d)) :
    ∃ cs : ℕ → CyclicStep A,
      (∀ j k : ℕ, j ≠ k → ∀ ψ₁ ψ₂, ⟪(cs j).E ψ₁, (cs k).E ψ₂⟫ = 0) ∧
      (∀ x : H, (∀ k ψ, ⟪x, (cs k).E ψ⟫ = 0) → x = 0) := by
  let st0 : GreedyState H A := ⟨⊥, isClosed_singleton, fun x hx => by simp [(Submodule.mem_bot ℝ).mp hx]⟩
  let seq : ℕ → GreedyState H A :=
    Nat.rec st0 fun k st => (greedy_step A hAsymm hspec st (d k)).choose_spec.choose
  let cs : ℕ → CyclicStep A :=
    fun k => (greedy_step A hAsymm hspec (seq k) (d k)).choose
  have hstep : ∀ k : ℕ,
      (seq k).1 ≤ (seq (k + 1)).1 ∧
      d k ∈ (seq (k + 1)).1 ∧
      LinearMap.range (cs k).E.toLinearMap ≤ (seq k).1ᗮ ∧
      LinearMap.range (cs k).E.toLinearMap ≤ (seq (k + 1)).1 ∧
      (∀ x : H, x ∈ (seq k).1ᗮ → x ∈ (LinearMap.range (cs k).E.toLinearMap)ᗮ → x ∈ (seq (k + 1)).1ᗮ) :=
    fun k => (greedy_step A hAsymm hspec (seq k) (d k)).choose_spec.choose_spec
  have hmono : ∀ {j k : ℕ}, j ≤ k → (seq j).1 ≤ (seq k).1 := by
    intro j k hjk
    induction hjk with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hstep _).1
  refine ⟨cs, ?_, ?_⟩
  · have hlt : ∀ {j k : ℕ}, j < k → ∀ ψ₁ ψ₂, ⟪(cs j).E ψ₁, (cs k).E ψ₂⟫ = 0 := by
      intro j k hjk ψ₁ ψ₂
      have hmem1 : (cs j).E ψ₁ ∈ (seq k).1 := hmono (Nat.succ_le_of_lt hjk) ((hstep j).2.2.2.1 ⟨ψ₁, rfl⟩)
      have hmem2 : (cs k).E ψ₂ ∈ (seq k).1ᗮ := (hstep k).2.2.1 ⟨ψ₂, rfl⟩
      exact hmem2 _ hmem1
    intro j k hne ψ₁ ψ₂
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt h ψ₁ ψ₂
    · rw [real_inner_comm]; exact hlt h ψ₂ ψ₁
  · intro x hx
    have hV_orth : ∀ k : ℕ, x ∈ (seq k).1ᗮ := by
      intro k
      induction k with
      | zero => intro y hy; simp [show y = 0 from (Submodule.mem_bot ℝ).mp hy]
      | succ k ih =>
        refine (hstep k).2.2.2.2 x ih ?_
        rintro _ ⟨ψ, rfl⟩
        rw [real_inner_comm]; exact hx k ψ
    have hd_orth : ∀ k : ℕ, ⟪x, d k⟫ = 0 := fun k => by
      rw [real_inner_comm]; exact hV_orth (k + 1) (d k) (hstep k).2.1
    have hzero : ⟪x, x⟫ = 0 := by
      have hcont : Continuous (fun y : H => ⟪x, y⟫) := continuous_const.inner continuous_id
      have hmem : ∀ y ∈ closure (Set.range d), ⟪x, y⟫ = 0 :=
        fun y hy => closure_minimal (by rintro _ ⟨k, rfl⟩; exact hd_orth k)
          (isClosed_singleton.preimage hcont) hy
      exact hmem x (hd x)
    exact inner_self_eq_zero.mp hzero

def cyclicEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (c : CyclicStep A) :
    Lp ℝ 2 (volume.restrict (posSupp c.w)) ≃ₗᵢ[ℝ] rangeSubmodule c.E :=
  let Esub : Lp ℝ 2 (volume.restrict (posSupp c.w)) →ₗᵢ[ℝ] rangeSubmodule c.E :=
    { toFun := fun ψ => ⟨c.E ψ, ψ, rfl⟩
      map_add' := fun ψ₁ ψ₂ => Subtype.ext (map_add c.E ψ₁ ψ₂)
      map_smul' := fun r ψ => Subtype.ext (map_smul c.E r ψ)
      norm_map' := fun ψ => c.E.norm_map ψ }
  LinearIsometryEquiv.ofSurjective Esub (fun ⟨_, ψ, hψ⟩ => ⟨ψ, Subtype.ext hψ⟩)

def cyclicProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (c : CyclicStep A) :
    H →L[ℝ] Lp ℝ 2 (volume.restrict (posSupp c.w)) :=
  (cyclicEquiv c).symm.toLinearIsometry.toContinuousLinearMap.comp
    (rangeSubmodule c.E).orthogonalProjectionOnto

lemma cyclicProj_apply_E {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (c : CyclicStep A) (ψ : Lp ℝ 2 (volume.restrict (posSupp c.w))) :
    c.E (cyclicProj c (c.E ψ)) = c.E ψ := by
  have hmem : c.E ψ ∈ rangeSubmodule c.E := ⟨ψ, rfl⟩
  have hproj : (rangeSubmodule c.E).orthogonalProjectionOnto (c.E ψ) = ⟨c.E ψ, hmem⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)
  change c.E ((cyclicEquiv c).symm ((rangeSubmodule c.E).orthogonalProjectionOnto (c.E ψ))) = c.E ψ
  rw [hproj]
  exact congrArg Subtype.val ((cyclicEquiv c).apply_symm_apply ⟨c.E ψ, hmem⟩)

lemma cyclicProj_E_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (c : CyclicStep A) (ψ : Lp ℝ 2 (volume.restrict (posSupp c.w))) :
    cyclicProj c (c.E ψ) = ψ :=
  c.E.injective (cyclicProj_apply_E c ψ)

lemma cyclicProj_sub_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (c : CyclicStep A) (x : H) :
    x - c.E (cyclicProj c x) ∈ (rangeSubmodule c.E)ᗮ := by
  have heq : c.E (cyclicProj c x) = (rangeSubmodule c.E).starProjection x :=
    congrArg Subtype.val ((cyclicEquiv c).apply_symm_apply ((rangeSubmodule c.E).orthogonalProjectionOnto x))
  rw [heq]
  exact (rangeSubmodule c.E).sub_starProjection_mem_orthogonal x

lemma cyclicProj_of_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (c : CyclicStep A) {y : H} (hy : y ∈ (rangeSubmodule c.E)ᗮ) :
    cyclicProj c y = 0 := by
  have hsp : (rangeSubmodule c.E).orthogonalProjectionOnto y = 0 :=
    Subtype.ext ((rangeSubmodule c.E).eq_starProjection_of_mem_of_inner_eq_zero (u := y) (v := 0)
      (Submodule.zero_mem _) (fun w hw => by rw [sub_zero, real_inner_comm]; exact hy w hw))
  change (cyclicEquiv c).symm ((rangeSubmodule c.E).orthogonalProjectionOnto y) = 0
  rw [hsp, map_zero]

lemma cyclicProj_intertwine {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (hAsymm : ∀ x y : H, ⟪x, A y⟫ = ⟪A x, y⟫) (c : CyclicStep A) (x : H) :
    cyclicProj c (A x) = mulSLin (volume.restrict (posSupp c.w)) (restrict_posSupp_compl c.hw_m) (cyclicProj c x) := by
  have hC_inv : ∀ y ∈ rangeSubmodule c.E, A y ∈ rangeSubmodule c.E := by
    rintro _ ⟨ψ, rfl⟩; exact ⟨mulSLin _ _ ψ, (c.intertwine ψ).symm⟩
  have hsplit : x = c.E (cyclicProj c x) + (x - c.E (cyclicProj c x)) := by abel
  have horth_A : A (x - c.E (cyclicProj c x)) ∈ (rangeSubmodule c.E)ᗮ :=
    orth_invariant A hAsymm (rangeSubmodule c.E) hC_inv _ (cyclicProj_sub_orth c x)
  have hproj0 : cyclicProj c (A (x - c.E (cyclicProj c x))) = 0 :=
    cyclicProj_of_orth c horth_A
  conv_lhs => rw [hsplit, map_add, map_add, hproj0, add_zero, c.intertwine, cyclicProj_E_self]

lemma summable_of_orth_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (p : ℕ → H) (hp_orth : ∀ j k, j ≠ k → ⟪p j, p k⟫ = 0)
    (hs_p : Summable (fun k => ‖p k‖ ^ 2)) : Summable p := by
  have hsq : ∀ s : Finset ℕ, ‖∑ j ∈ s, p j‖ ^ 2 = ∑ j ∈ s, ‖p j‖ ^ 2 := by
    intro s
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hjs => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · exact real_inner_self_eq_norm_sq (p j)
    · intro k _ hkj; exact hp_orth j k hkj.symm
    · intro hj; exact (hj hjs).elim
  refine summable_iff_cauchySeq_finset.mpr ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc := summable_iff_cauchySeq_finset.mp hs_p
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨s₀, hs₀⟩ := hc (ε ^ 2 / 2) (by positivity)
  refine ⟨s₀, fun s hs t ht => ?_⟩
  rw [dist_eq_norm]
  have hdiff_sq : ‖∑ j ∈ s, p j - ∑ j ∈ t, p j‖ ^ 2 = ∑ j ∈ s \ t, ‖p j‖ ^ 2 + ∑ j ∈ t \ s, ‖p j‖ ^ 2 := by
    have heq : ∑ j ∈ s, p j - ∑ j ∈ t, p j = ∑ j ∈ s \ t, p j - ∑ j ∈ t \ s, p j := by
      have hs1 : ∑ j ∈ s \ t, p j + ∑ j ∈ s ∩ t, p j = ∑ j ∈ s, p j := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]
      have ht1 : ∑ j ∈ t \ s, p j + ∑ j ∈ s ∩ t, p j = ∑ j ∈ t, p j := by
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.sdiff_union_inter]
      rw [← hs1, ← ht1]
      abel
    have hor : ⟪∑ j ∈ s \ t, p j, ∑ j ∈ t \ s, p j⟫ = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun j hj => ?_
      rw [inner_sum]; refine Finset.sum_eq_zero fun k hk => ?_
      exact hp_orth j k (fun h => (Finset.mem_sdiff.mp hk).2 (h ▸ (Finset.mem_sdiff.mp hj).1))
    rw [heq, norm_sub_sq_real, hor, mul_zero, sub_zero, hsq (s \ t), hsq (t \ s)]
  have hlt1 : ∑ j ∈ s \ t, ‖p j‖ ^ 2 < ε ^ 2 / 2 := by
    have h := hs₀ (s ∪ t) (hs.trans Finset.subset_union_left) t ht
    rw [Real.dist_eq] at h
    have hsub : ∑ j ∈ s \ t, ‖p j‖ ^ 2 = ∑ j ∈ s ∪ t, ‖p j‖ ^ 2 - ∑ j ∈ t, ‖p j‖ ^ 2 := by
      have hu : ∑ j ∈ s \ t, ‖p j‖ ^ 2 + ∑ j ∈ t, ‖p j‖ ^ 2 = ∑ j ∈ s ∪ t, ‖p j‖ ^ 2 := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
      linarith
    rw [hsub]
    exact (le_abs_self _).trans_lt h
  have hlt2 : ∑ j ∈ t \ s, ‖p j‖ ^ 2 < ε ^ 2 / 2 := by
    have h := hs₀ (t ∪ s) (ht.trans Finset.subset_union_left) s hs
    rw [Real.dist_eq] at h
    have hsub : ∑ j ∈ t \ s, ‖p j‖ ^ 2 = ∑ j ∈ t ∪ s, ‖p j‖ ^ 2 - ∑ j ∈ s, ‖p j‖ ^ 2 := by
      have hu : ∑ j ∈ t \ s, ‖p j‖ ^ 2 + ∑ j ∈ s, ‖p j‖ ^ 2 = ∑ j ∈ t ∪ s, ‖p j‖ ^ 2 := by
        rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
      linarith
    rw [hsub]
    exact (le_abs_self _).trans_lt h
  nlinarith [norm_nonneg (∑ j ∈ s, p j - ∑ j ∈ t, p j)]

lemma cyclic_bessel_and_parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (cs : ℕ → CyclicStep A)
    (horth : ∀ j k : ℕ, j ≠ k → ∀ ψ₁ ψ₂, ⟪(cs j).E ψ₁, (cs k).E ψ₂⟫ = 0)
    (htot : ∀ x : H, (∀ k ψ, ⟪x, (cs k).E ψ⟫ = 0) → x = 0) (x : H) :
    Summable (fun k => ‖cyclicProj (cs k) x‖ ^ 2) ∧
    (∑' k, ‖cyclicProj (cs k) x‖ ^ 2) = ‖x‖ ^ 2 ∧
    HasSum (fun k => (cs k).E (cyclicProj (cs k) x)) x := by
  let p : ℕ → H := fun k => (cs k).E (cyclicProj (cs k) x)
  have hpn : ∀ k, ‖p k‖ = ‖cyclicProj (cs k) x‖ := fun k => (cs k).E.norm_map _
  have hp_orth : ∀ j k, j ≠ k → ⟪p j, p k⟫ = 0 := fun j k hjk => horth j k hjk _ _
  have hrem_orth : ∀ (s : Finset ℕ) (k : ℕ), k ∈ s → ⟪x - ∑ j ∈ s, p j, p k⟫ = 0 := by
    intro s k hks
    rw [inner_sub_left, sum_inner, Finset.sum_eq_single k]
    · have h0 := cyclicProj_sub_orth (cs k) x (p k) ⟨cyclicProj (cs k) x, rfl⟩
      rw [real_inner_comm] at h0
      rw [inner_sub_left] at h0
      exact h0
    · intro j _ hjk; exact hp_orth j k hjk
    · intro hk; exact (hk hks).elim
  have hpyth : ∀ s : Finset ℕ, ‖x - ∑ j ∈ s, p j‖ ^ 2 + ∑ j ∈ s, ‖p j‖ ^ 2 = ‖x‖ ^ 2 := by
    intro s
    have hsum_sq : ‖∑ j ∈ s, p j‖ ^ 2 = ∑ j ∈ s, ‖p j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j hjs => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · exact real_inner_self_eq_norm_sq (p j)
      · intro k _ hkj; exact hp_orth j k hkj.symm
      · intro hj; exact (hj hjs).elim
    have hxo : ⟪x - ∑ j ∈ s, p j, ∑ j ∈ s, p j⟫ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun k hks => hrem_orth s k hks
    have hsplit : x = (x - ∑ j ∈ s, p j) + ∑ j ∈ s, p j := by abel
    have hnorm := norm_add_sq_real (x - ∑ j ∈ s, p j) (∑ j ∈ s, p j)
    rw [← hsplit, hxo, mul_zero, add_zero, hsum_sq] at hnorm
    linarith
  have hs_p : Summable (fun k => ‖p k‖ ^ 2) :=
    summable_of_sum_le (c := ‖x‖ ^ 2) (fun k => sq_nonneg _) fun s => by linarith [hpyth s, sq_nonneg ‖x - ∑ j ∈ s, p j‖]
  have hs_hasSum : HasSum p (∑' k, p k) := (summable_of_orth_norm_sq p hp_orth hs_p).hasSum
  have hx_eq : x = ∑' k, p k := by
    have hsub0 : x - ∑' k, p k = 0 := by
      refine htot _ fun k ψ => ?_
      rw [inner_sub_left]
      have ht := (hs_hasSum.map (innerSL ℝ ((cs k).E ψ)) (innerSL ℝ _).continuous)
      have hsum_inner : ⟪∑' j, p j, (cs k).E ψ⟫ = ⟪p k, (cs k).E ψ⟫ := by
        rw [real_inner_comm]
        have heq : ⟪(cs k).E ψ, ∑' j, p j⟫ = ∑' j, ⟪(cs k).E ψ, p j⟫ := by
          simpa using ht.tsum_eq.symm
        rw [heq, tsum_eq_single k (fun j hjk => by rw [real_inner_comm]; exact horth j k hjk _ _),
          real_inner_comm]
      rw [hsum_inner, ← inner_sub_left, real_inner_comm]
      exact cyclicProj_sub_orth (cs k) x ((cs k).E ψ) ⟨ψ, rfl⟩
    exact sub_eq_zero.mp hsub0
  have hhasSum : HasSum p x := hx_eq ▸ hs_hasSum
  have hsum_eq : (∑' k, ‖p k‖ ^ 2) = ‖x‖ ^ 2 := by
    have hlim : Tendsto (fun s : Finset ℕ => ‖x - ∑ j ∈ s, p j‖ ^ 2 + ∑ j ∈ s, ‖p j‖ ^ 2) atTop
        (𝓝 (0 + ∑' k, ‖p k‖ ^ 2)) := by
      refine Tendsto.add ?_ hs_p.hasSum
      have h0 : Tendsto (fun s : Finset ℕ => x - ∑ j ∈ s, p j) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := x)).sub hhasSum
      simpa [norm_zero] using (h0.norm).pow 2
    rw [zero_add] at hlim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun s => (hpyth s).symm)
  exact ⟨by simpa [hpn] using hs_p, by simpa [hpn] using hsum_eq, hhasSum⟩

lemma cyclic_surj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (cs : ℕ → CyclicStep A)
    (horth : ∀ j k : ℕ, j ≠ k → ∀ ψ₁ ψ₂, ⟪(cs j).E ψ₁, (cs k).E ψ₂⟫ = 0)
    (g : ∀ k : ℕ, Lp ℝ 2 (volume.restrict (posSupp (cs k).w)))
    (hg : Summable (fun k => ‖g k‖ ^ 2)) :
    ∃ x : H, ∀ k : ℕ, cyclicProj (cs k) x = g k := by
  let p : ℕ → H := fun k => (cs k).E (g k)
  have hsum : Summable p :=
    summable_of_orth_norm_sq p (fun j k hjk => horth j k hjk _ _)
      (by simpa [p, (cs _).E.norm_map] using hg)
  refine ⟨∑' k, p k, fun k => ?_⟩
  have hcont : Continuous (cyclicProj (cs k)) := (cyclicProj (cs k)).continuous
  have hmap := hsum.hasSum.map (cyclicProj (cs k)) hcont
  have hterm : (fun j => cyclicProj (cs k) (p j)) = fun j => if j = k then g k else 0 := by
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [p, cyclicProj_E_self]
    · rw [ite_eq_right hjk]
      refine cyclicProj_of_orth (cs k) ?_
      rintro _ ⟨ψ, rfl⟩
      exact horth k j (Ne.symm hjk) ψ (g j)
  dsimp only [Function.comp_def] at hmap
  rw [hterm] at hmap
  exact hmap.unique (hasSum_ite_eq k (g k))

lemma cyclic_parseval_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →L[ℝ] H} (cs : ℕ → CyclicStep A)
    (horth : ∀ j k : ℕ, j ≠ k → ∀ ψ₁ ψ₂, ⟪(cs j).E ψ₁, (cs k).E ψ₂⟫ = 0)
    (htot : ∀ x : H, (∀ k ψ, ⟪x, (cs k).E ψ⟫ = 0) → x = 0) (x y : H) :
    HasSum (fun k => ⟪cyclicProj (cs k) x, cyclicProj (cs k) y⟫) ⟪x, y⟫ := by
  have hx := cyclic_bessel_and_parseval cs horth htot x
  have hcont := (innerSL ℝ y).continuous
  have hmap := hx.2.2.map (innerSL ℝ y) hcont
  have hconv : (fun k => ⟪y, (cs k).E (cyclicProj (cs k) x)⟫) =
      fun k => ⟪cyclicProj (cs k) x, cyclicProj (cs k) y⟫ := by
    funext k
    have hor : ⟪y - (cs k).E (cyclicProj (cs k) y), (cs k).E (cyclicProj (cs k) x)⟫ = 0 :=
      cyclicProj_sub_orth (cs k) y _ ⟨_, rfl⟩ |> fun h => by rwa [real_inner_comm]
    rw [inner_sub_left, sub_eq_zero] at hor
    rw [hor, (cs k).E.inner_map_map, real_inner_comm]
  change HasSum (fun k => ⟪y, (cs k).E (cyclicProj (cs k) x)⟫) ⟪y, x⟫ at hmap
  rw [hconv] at hmap
  simpa [real_inner_comm] using hmap

end TothUnitaryModel

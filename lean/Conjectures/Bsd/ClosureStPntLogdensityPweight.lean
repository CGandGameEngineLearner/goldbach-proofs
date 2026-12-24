import Mathlib
import Conjectures.Bsd.ClosureExportRadcomStFoundation

/-!
The vague convergence and exponential tilt lemmas adapt the files
BSD/RADCOM/ST/Vague.lean and PNT.lean in lean/OAI/NumberTheory from
OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0. See lean/LICENSE in that repository.
The transfer from general cumulative weights and the specialization to
Chebyshev's theta function use the approved log window directly.
-/

noncomputable section
open MeasureTheory Function Filter Topology Set
open scoped ENNReal
open Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.SeedC07

namespace VagueTendsto

open CompactlySupported

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ι : Type*} {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}

lemma mono {l' : Filter ι} (h : VagueTendsto μ l ν) (hl : l' ≤ l) :
    VagueTendsto μ l' ν :=
  fun f hc hs ↦ (h f hc hs).mono_left hl

lemma comp {α : Type*} {u : α → ι} {l' : Filter α} (h : VagueTendsto μ l ν)
    (hu : Tendsto u l' l) :
    VagueTendsto (fun i ↦ μ (u i)) l' ν :=
  fun f hc hs ↦ (h f hc hs).comp hu

lemma of_ultrafilter
    (h : ∀ U : Ultrafilter ι, U.toFilter ≤ l → VagueTendsto μ U ν) :
    VagueTendsto μ l ν :=
  fun f hc hs ↦ (tendsto_iff_ultrafilter _ _ _).mpr fun U hU ↦ h U hU f hc hs

variable [ProperSpace X] [BorelSpace X]

lemma unique {ν' : Measure X} [l.NeBot] [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts ν'] (h : VagueTendsto μ l ν) (h' : VagueTendsto μ l ν') :
    ν = ν' :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
    tendsto_nhds_unique (h f f.continuous f.hasCompactSupport)
      (h' f f.continuous f.hasCompactSupport)

omit [ProperSpace X] [BorelSpace X] in
private lemma bounded_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C)
    (f : C_c(X, ℝ)) :
    ∃ r : ℝ, Tendsto (fun i ↦ ∫ x, f x ∂μ i) U (𝓝 r) := by
  have hf : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨C,hC⟩ := hb _ hf
  obtain ⟨D,hD⟩ := hf.bddAbove_image f.continuous.norm.continuousOn
  suffices hp : (U.map (fun i ↦ ∫ x, f x ∂μ i)).toFilter ≤ 𝓟 (Metric.closedBall 0 (|D| * C)) by
    obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hp
    exact ⟨r, hr⟩
  · refine le_principal_iff.mpr (hC.mono ?_)
    intro i hi
    rw [Metric.mem_closedBall, dist_zero_right]
    beta_reduce
    rw [
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
        (fun _ h ↦ image_eq_zero_of_notMem_tsupport h)]
    exact (norm_setIntegral_le_of_norm_le_const hf.measure_lt_top
      (fun x hx ↦ (hD ⟨x,hx,rfl⟩).trans (le_abs_self D))).trans
      (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

lemma exists_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C) :
    ∃ ν, IsFiniteMeasureOnCompacts ν ∧ VagueTendsto μ U ν := by
  choose I hI using bounded_limit U hb
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := I
      map_add' := fun f g ↦ tendsto_nhds_unique (hI _) <|
        ((hI f).add (hI g)).congr fun i ↦ (integral_add f.integrable g.integrable).symm
      map_smul' := fun c f ↦ tendsto_nhds_unique (hI _) <|
        ((hI f).const_smul c).congr fun _ ↦ (integral_smul _ _).symm
      monotone' := fun f g hfg ↦ le_of_tendsto_of_tendsto'
        (hI f) (hI g) (fun _ ↦ integral_mono f.integrable g.integrable hfg) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hc hs ↦ ?_⟩
  let g : C_c(X, ℝ) := ⟨⟨f, hc⟩, hs⟩
  change Tendsto _ _ (𝓝 (∫ x, g x ∂_))
  rw [RealRMK.integral_rieszMeasure]
  exact hI g

lemma open_lower [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {O : Set X} (hO : IsOpen O) {c : ℝ≥0∞} (hc : c < ν O) :
    ∀ᶠ i in l, c < μ i O := by
  obtain ⟨K,hKO,hK,hcK⟩ := hO.exists_lt_isCompact hc
  obtain ⟨f,h1,h0,hs,hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (lt_mem_nhds (hcK.trans_le ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge))))
  exact hf.mono fun _ hi ↦ hi.trans_le
    (integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le))

lemma compact_upper [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {K : Set X} (hK : IsCompact K) {c : ℝ≥0∞} (hc : ν K < c) :
    ∀ᶠ i in l, μ i K < c := by
  obtain ⟨O,hKO,hO,hcO⟩ := K.exists_isOpen_lt_of_lt _ hc
  obtain ⟨f,h1,h0,hs,hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (gt_mem_nhds ((integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le)).trans_lt hcO))
  exact hf.mono fun _ hi ↦ lt_of_le_of_lt
    ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge)) hi

lemma measure [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ μ i s) l (𝓝 (ν s)) := by
  have hci : ν (closure s) ≤ ν (interior s) := by
    rw [← union_sdiff_cancel (interior_subset.trans subset_closure)]
    exact (measure_union_le (μ := ν) (interior s) (frontier s)).trans_eq (by rw [h0, add_zero])
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact (h.open_lower isOpen_interior (hc.trans_le
      ((measure_mono subset_closure).trans hci))).mono
      (fun _ hi ↦ hi.trans_le (measure_mono interior_subset))
  · exact (h.compact_upper hb.isCompact_closure
      ((hci.trans (measure_mono interior_subset)).trans_lt hc)).mono
      (fun _ hi ↦ lt_of_le_of_lt (measure_mono subset_closure) hi)

lemma real [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s)) :=
  (ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp (h.measure hb h0)

omit [ProperSpace X] in
lemma withDensity (h : VagueTendsto μ l ν) {f : X → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    VagueTendsto (fun i ↦ (μ i).withDensity (fun x ↦ ENNReal.ofReal (f x))) l
      (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  intro g hg hs
  simp_rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hn _)]
  exact h _ (hc.mul hg) hs.mul_left

omit [ProperSpace X] in
lemma finite_withDensity [IsFiniteMeasureOnCompacts ν] {f : X → ℝ}
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    IsFiniteMeasureOnCompacts (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) where
  lt_top_of_isCompact K hK := by
    rw [withDensity_apply _ hK.measurableSet, ← ofReal_integral_eq_lintegral_ofReal
      (hc.continuousOn.integrableOn_compact hK) (Eventually.of_forall hn)]
    exact ENNReal.ofReal_lt_top

lemma setIntegral [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : ν (frontier s) = 0) {f : X → ℝ} (hc : Continuous f) :
    Tendsto (fun i ↦ ∫ x in s, f x ∂μ i) l (𝓝 (∫ x in s, f x ∂ν)) := by
  have pos (g : X → ℝ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
      Tendsto (fun i ↦ ∫ x in s, g x ∂μ i) l (𝓝 (∫ x in s, g x ∂ν)) := by
    have := finite_withDensity (ν := ν) hg hn
    have fin (i : ι) := finite_withDensity (ν := μ i) hg hn
    simpa only [Measure.real, withDensity_apply _ hm,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hg.aestronglyMeasurable]
      using (h.withDensity hg hn).real hb (withDensity_absolutelyContinuous ν _ h0)
  have cp : Continuous (fun x ↦ max (f x) 0) := hc.max continuous_const
  have cn : Continuous (fun x ↦ max (-f x) 0) := hc.neg.max continuous_const
  have sub (m : Measure X) [IsFiniteMeasureOnCompacts m] :
      (∫ x in s, max (f x) 0 ∂m) - (∫ x in s, max (-f x) 0 ∂m) = ∫ x in s, f x ∂m := by
    have ip := cp.continuousOn.integrableOn_compact (μ := m) hb.isCompact_closure
    have in_ := cn.continuousOn.integrableOn_compact (μ := m) hb.isCompact_closure
    rw [← integral_sub (ip.mono_set subset_closure) (in_.mono_set subset_closure)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ posPart_sub_negPart _)
  simpa only [sub] using (pos _ cp fun _ ↦ le_max_right ..).sub
    (pos _ cn fun _ ↦ le_max_right ..)

lemma restrict [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : ν (frontier s) = 0) :
    VagueTendsto (fun i ↦ (μ i).restrict s) l (ν.restrict s) :=
  fun _ hc _ ↦ h.setIntegral hm hb h0 hc

lemma ae_closed [IsFiniteMeasureOnCompacts ν] [l.NeBot] (h : VagueTendsto μ l ν)
    {s : Set X} (hs : IsClosed s) (hμ : ∀ᶠ i in l, s ∈ ae (μ i)) :
    s ∈ ae ν := by
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := (hμ.and (h.open_lower hs.isOpen_compl (pos_iff_ne_zero.mpr hn))).exists
  exact hi'.ne' hi

lemma near_support [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {x : X} (hx : x ∈ ν.support) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ENNReal.ofReal c ≤ μ i s := by
  have hpos := (Measure.mem_support_iff_forall _).mp hx _ (interior_mem_nhds.mpr hs)
  obtain ⟨b,hb0,hb⟩ := exists_between hpos
  have hbt := hb.trans_le le_top
  refine ⟨b.toReal, ENNReal.toReal_pos hb0.ne' hbt.ne, ?_⟩
  rw [ENNReal.ofReal_toReal hbt.ne]
  exact (h.open_lower isOpen_interior hb).mono fun _ hi ↦ hi.le.trans (measure_mono interior_subset)

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}

omit [ProperSpace X] in
lemma map (h : VagueTendsto μ l ν) (hf : IsProperMap f) :
    VagueTendsto (fun i ↦ Measure.map f (μ i)) l (Measure.map f ν) := by
  intro g hc hs
  simp_rw [integral_map hf.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  exact h _ (hc.comp hf.continuous) (.of_support_subset_isCompact
    (hf.isCompact_preimage hs) (fun _ hx ↦ subset_closure hx))

omit [ProperSpace X] in
lemma finite_map [IsFiniteMeasureOnCompacts ν] (hf : IsProperMap f) :
    IsFiniteMeasureOnCompacts (Measure.map f ν) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top

lemma of_Ioc {μ : ι → Measure ℝ} {ν : Measure ℝ}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    [NullSingletonClass ν]
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun i ↦ (μ i).real (Ioc a b)) l (𝓝 (ν.real (Ioc a b)))) :
    VagueTendsto μ l ν := by
  refine of_ultrafilter fun U hU ↦ ?_
  obtain ⟨m,fm,hm⟩ : ∃ m, IsFiniteMeasureOnCompacts m ∧ VagueTendsto μ U m := by
    refine exists_limit U fun K hK ↦ ?_
    obtain ⟨x,hx⟩ := hK.bddBelow
    obtain ⟨y,hy⟩ := hK.bddAbove
    obtain ⟨a,ha⟩ := exists_lt x
    let b := max y x
    have hab : a < b := ha.trans_le (le_max_right _ _)
    obtain ⟨c,hc⟩ := exists_gt (ν.real (Ioc a b))
    refine ⟨c, ?_⟩
    filter_upwards [((h hab).mono_left hU).eventually (gt_mem_nhds hc)] with i hi
    exact (measureReal_mono
      (show K ⊆ Ioc a b from fun _ hz ↦ ⟨ha.trans_le (hx hz), (hy hz).trans (le_max_left _ _)⟩)
      measure_Ioc_lt_top.ne).trans hi.le
  have ht {a b : ℝ} (hab : a < b) :
      Tendsto (fun i ↦ μ i (Ioc a b)) U.toFilter (𝓝 (ν (Ioc a b))) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.ofReal_toReal measure_Ioc_lt_top.ne]
      using (ENNReal.continuous_ofReal.tendsto _).comp ((h hab).mono_left hU)
  have : NullSingletonClass m := by
    constructor
    intro x
    by_contra hx
    obtain ⟨c,hc,hcm⟩ := exists_between (pos_iff_ne_zero.mpr hx)
    obtain ⟨s,hxs,ho,hs⟩ := ({x} : Set ℝ).exists_isOpen_lt_of_lt (μ := ν) c (by simpa)
    obtain ⟨a,b,hx',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (ho.mem_nhds (singleton_subset_iff.mp hxs))
    obtain ⟨y,hxy,hyb⟩ := exists_between hx'.2
    have hm' : c < m (Ioo a y) :=
      hcm.trans_le (measure_mono (singleton_subset_iff.mpr ⟨hx'.1,hxy⟩))
    have hn : ν (Ioc a y) < c :=
      lt_of_le_of_lt (measure_mono (fun _ hz ↦ hab ⟨hz.1,lt_of_le_of_lt hz.2 hyb⟩)) hs
    obtain ⟨i, hi, hi'⟩ := ((hm.open_lower isOpen_Ioo hm').and
      ((ht (hx'.1.trans hxy)).eventually (gt_mem_nhds hn))).exists
    exact hi.not_ge ((measure_mono Ioo_subset_Ioc_self).trans hi'.le)
  have heq := m.ext_of_Ioc ν fun a b hab ↦ tendsto_nhds_unique
    (hm.measure (Metric.isBounded_Ioc _ _)
      (by rw [frontier_Ioc hab]; exact ((finite_singleton b).insert a).measure_zero _))
    (ht hab)
  exact heq ▸ hm

end VagueTendsto
end Conjectures.Bsd.SeedC07

namespace Conjectures.Bsd.RadcomSt

open Real

lemma mem_logWindow {s : Set ℝ} {n : ℝ} {p : Nat.Primes} (hb : BddAbove s) :
    p ∈ logWindow n s ↔ logPrime p - n ∈ s := by
  simp [logWindow, hb]

def raw (w : Nat.Primes → ℝ) (n : ℝ) : Measure ℝ :=
  Measure.sum fun p ↦ ENNReal.ofReal (w p) • Measure.dirac (logPrime p - n)

lemma raw_apply (w : Nat.Primes → ℝ) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    raw w n s = ∑ p ∈ logWindow n s, ENNReal.ofReal (w p) := by
  rw [raw, Measure.sum_apply_of_countable, tsum_eq_sum (s := logWindow n s)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [((mem_logWindow hb).mp hp)]
  · intro p hp
    rw [mem_logWindow hb] at hp
    simp [hp]

private instance (w : Nat.Primes → ℝ) (n : ℝ) : IsFiniteMeasureOnCompacts (raw w n) where
  lt_top_of_isCompact K hK := by
    rw [raw_apply _ _ hK.bddAbove]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma raw_real {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    (raw w n).real s = ∑ p ∈ logWindow n s, w p := by
  rw [Measure.real, raw_apply _ _ hb, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_ofReal (hw p)

def tilt (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (exp x))

private instance (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (tilt μ) :=
  VagueTendsto.finite_withDensity continuous_exp (fun _ ↦ (exp_pos _).le)

lemma tilt_raw (w : Nat.Primes → ℝ) (n : ℝ) :
    tilt (raw w n) = raw (fun p ↦ exp (logPrime p - n) * w p) n := by
  simp_rw [tilt, raw, withDensity_sum, withDensity_smul_measure, dirac_withDensity,
    smul_smul, ENNReal.ofReal_mul (exp_pos _).le, mul_comm (ENNReal.ofReal (exp _))]

lemma tilt_volume {a b : ℝ} (hab : a < b) :
    (tilt volume).real (Ioc a b) = exp b - exp a := by
  rw [← integral_exp, intervalIntegral.integral_of_le hab.le, Measure.real, tilt,
    withDensity_apply _ measurableSet_Ioc]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (exp_pos x).le) continuous_exp.aestronglyMeasurable).symm

private instance : NullSingletonClass (tilt volume) where
  measure_singleton _ := withDensity_absolutelyContinuous _ _ (measure_singleton _)

lemma integral_tilt (μ : Measure ℝ) (f : ℝ → ℝ) :
    ∫ x, (exp x)⁻¹ * f x ∂tilt μ = ∫ x, f x ∂μ := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul
    continuous_exp.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul,
    mul_inv_cancel_left₀ (exp_pos _).ne']

lemma logDensity_of_tilt {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * w p)
        atTop (𝓝 (exp b - exp a))) :
    LogDensity w 1 := by
  have ht : VagueTendsto (fun n ↦ tilt (raw w n)) atTop (tilt volume) := by
    refine VagueTendsto.of_Ioc fun a b hab ↦ ?_
    simpa only [tilt_raw, raw_real (fun _ ↦ mul_nonneg (exp_pos _).le (hw _)) _ bddAbove_Ioc,
      tilt_volume hab] using h hab
  have hv : VagueTendsto (raw w) atTop volume := by
    intro f hc hs
    simpa only [integral_tilt] using
      ht (fun x ↦ (exp x)⁻¹ * f x) ((continuous_exp.inv₀ exp_ne_zero).mul hc) hs.mul_left
  intro s _ hb h0
  simpa only [raw_real hw _ hb.bddAbove, mul_one] using hv.real hb h0

/- The normalization by exp n cancels the translation in a tilted log window. -/
def cumulative (w : Nat.Primes → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ logWindow 0 (Iic t), exp (logPrime p) * w p

lemma mem_initial {p : Nat.Primes} {t : ℝ} :
    p ∈ logWindow 0 (Iic t) ↔ logPrime p ≤ t := by
  rw [mem_logWindow bddAbove_Iic, sub_zero, mem_Iic]

lemma shifted_weight (w : Nat.Primes → ℝ) (n : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * w p) =
      cumulative w (n+b) / exp n - cumulative w (n+a) / exp n := by
  have sub : logWindow 0 (Iic (n+a)) ⊆ logWindow 0 (Iic (n+b)) :=
    fun _ hp => mem_initial.mpr ((mem_initial.mp hp).trans (by gcongr))
  have hwin : logWindow n (Ioc a b) =
      logWindow 0 (Iic (n+b)) \ logWindow 0 (Iic (n+a)) := by
    ext p
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc, Finset.mem_sdiff, mem_initial, mem_initial]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h,k⟩
      exact ⟨by linarith, by linarith⟩
  rw [cumulative, cumulative, ← sub_div, ← Finset.sum_sdiff_eq_sub sub, Finset.sum_div, hwin]
  exact Finset.sum_congr rfl fun p _ => by rw [exp_sub, div_mul_eq_mul_div]

/-- A single asymptotic for the cumulative tilted mass controls every bounded
    log window whose boundary has volume zero. -/
theorem logDensity_of_cumulative {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    (h : Tendsto (fun t => cumulative w t / exp t) atTop (𝓝 1)) : LogDensity w 1 := by
  have shift (a : ℝ) : Tendsto (fun n => cumulative w (n+a) / exp n) atTop (𝓝 (exp a)) := by
    have ht := (h.comp (tendsto_atTop_add_const_right _ a tendsto_id)).mul_const (exp a)
    rw [one_mul] at ht
    refine ht.congr fun n => ?_
    change cumulative w (n+a) / exp (n+a) * exp a = _
    rw [exp_add]
    field_simp
  refine logDensity_of_tilt hw fun a b hab => ?_
  exact ((shift b).sub (shift a)).congr fun n =>
    (shifted_weight w n hab.le).symm

lemma cumulative_pWeight (t : ℝ) : cumulative pWeight t = Chebyshev.theta (exp t) := by
  rw [Chebyshev.theta_eq_theta_coe_floor, Chebyshev.theta_eq_sum_primesLE_log, cumulative]
  have mem (p : Nat.Primes) :
      p ∈ logWindow 0 (Iic t) ↔ p.val ∈ Nat.primesLE ⌊exp t⌋₊ := by
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    rw [mem_initial, logPrime, log_le_iff_le_exp hp, Nat.mem_primesLE,
      Nat.le_floor_iff (exp_pos _).le, and_iff_left p.property]
  apply Finset.sum_bij (fun p _ => p.val) (fun p hp => (mem p).mp hp)
    (fun _ _ _ _ he => Subtype.ext he)
  · intro q hq
    let p : Nat.Primes := ⟨q,(Nat.mem_primesLE.mp hq).2⟩
    exact ⟨p,(mem p).mpr hq,rfl⟩
  · intro p _
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    rw [pWeight, logPrime, exp_log hp]
    field_simp

end Conjectures.Bsd.RadcomSt
end

theorem Conjectures.Bsd.ClosureStPntLogdensityPweight : (Conjectures.Bsd.RadcomSt.LogDensity Conjectures.Bsd.SeedC07.pWeight 1) := by
  apply Conjectures.Bsd.RadcomSt.logDensity_of_cumulative (fun p => (Conjectures.Bsd.SeedC07.pWeight_pos p).le)
  simp_rw [Conjectures.Bsd.RadcomSt.cumulative_pWeight]
  exact Chebyshev.tendsto_theta_div_atTop.comp Real.tendsto_exp_atTop

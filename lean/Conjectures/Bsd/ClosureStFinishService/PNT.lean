import Conjectures.Bsd.ClosureExportRadcomStServices

/-!
PNT in bounded log windows (adapted from ClosureStPntLogdensityPweight,
source openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0,
and Mathlib WeakPNT Chebyshev.tendsto_theta_div_atTop).
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.PNT

open MeasureTheory Function Filter Topology Set Real
open scoped ENNReal
open Conjectures.Bsd.SeedC07

lemma finite_logPrime_le (B : ℝ) : {p : Nat.Primes | logPrime p ≤ B}.Finite := by
  refine ((Set.finite_Iic (Nat.floor (exp B))).preimage
    (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective).injOn).subset ?_
  intro p hp
  exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp)

open Classical in
def logWindow (n : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  if h : BddAbove s then
    have hf : {p : Nat.Primes | logPrime p - n ∈ s}.Finite :=
      (finite_logPrime_le (h.choose + n)).subset fun _ hp ↦
        sub_le_iff_le_add.mp (h.choose_spec hp)
    hf.toFinset
  else ∅

def LogDensity (w : Nat.Primes → ℝ) (d : ℝ) : Prop :=
  ∀ ⦃s : Set ℝ⦄, MeasurableSet s → Bornology.IsBounded s → volume (frontier s) = 0 →
    Tendsto (fun n ↦ ∑ p ∈ logWindow n s, w p) atTop (𝓝 (volume.real s * d))

def VagueTendsto {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ι → Measure X) (l : Filter ι) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν))

lemma mem_logWindow {n : ℝ} {s : Set ℝ} {p : Nat.Primes} (hs : BddAbove s) :
    p ∈ logWindow n s ↔ logPrime p - n ∈ s := by
  rw [logWindow, dite_eq_left hs]
  exact Set.Finite.mem_toFinset _

lemma vague_of_ultrafilter {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}
    (h : ∀ U : Ultrafilter ι, U.toFilter ≤ l → VagueTendsto μ U ν) :
    VagueTendsto μ l ν :=
  fun f hc hs ↦ (tendsto_iff_ultrafilter _ _ _).mpr fun U hU ↦ h U hU f hc hs

open CompactlySupported in
private lemma vague_bounded_limit {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : ι → Measure X} [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C)
    (f : C_c(X, ℝ)) :
    ∃ r : ℝ, Tendsto (fun i ↦ ∫ x, f x ∂μ i) U (𝓝 r) := by
  have hf : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨C, hC⟩ := hb _ hf
  obtain ⟨D, hD⟩ := hf.bddAbove_image f.continuous.norm.continuousOn
  suffices hp : (U.map (fun i ↦ ∫ x, f x ∂μ i)).toFilter ≤ 𝓟 (Metric.closedBall 0 (|D| * C)) by
    obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hp
    exact ⟨r, hr⟩
  refine le_principal_iff.mpr (hC.mono ?_)
  intro i hi
  rw [Metric.mem_closedBall, dist_zero_right]
  beta_reduce
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
    (fun _ h ↦ image_eq_zero_of_notMem_tsupport h)]
  exact (norm_setIntegral_le_of_norm_le_const hf.measure_lt_top
    (fun x hx ↦ (hD ⟨x, hx, rfl⟩).trans (le_abs_self D))).trans
    (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

open CompactlySupported in
lemma vague_exists_limit {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [ProperSpace X] [BorelSpace X]
    {μ : ι → Measure X} [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C) :
    ∃ ν, IsFiniteMeasureOnCompacts ν ∧ VagueTendsto μ U ν := by
  choose I hI using vague_bounded_limit U hb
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

lemma vague_open_lower {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [ProperSpace X] [BorelSpace X]
    {μ : ι → Measure X} {l : Filter ι} {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {O : Set X} (hO : IsOpen O) {c : ℝ≥0∞} (hc : c < ν O) :
    ∀ᶠ i in l, c < μ i O := by
  obtain ⟨K, hKO, hK, hcK⟩ := hO.exists_lt_isCompact hc
  obtain ⟨f, h1, h0, hs, hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (lt_mem_nhds (hcK.trans_le ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge))))
  exact hf.mono fun _ hi ↦ hi.trans_le
    (integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le))

lemma vague_compact_upper {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [ProperSpace X] [BorelSpace X]
    {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {K : Set X} (hK : IsCompact K) {c : ℝ≥0∞} (hc : ν K < c) :
    ∀ᶠ i in l, μ i K < c := by
  obtain ⟨O, hKO, hO, hcO⟩ := K.exists_isOpen_lt_of_lt _ hc
  obtain ⟨f, h1, h0, hs, hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (gt_mem_nhds ((integral_le_measure (fun x _ ↦ (hb x).2) (fun _ hx ↦ (h0 hx).le)).trans_lt hcO))
  exact hf.mono fun _ hi ↦ lt_of_le_of_lt
    ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x ↦ (hb x).1) (fun _ hx ↦ (h1 hx).ge)) hi

lemma vague_measure {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [ProperSpace X] [BorelSpace X]
    {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ μ i s) l (𝓝 (ν s)) := by
  have hci : ν (closure s) ≤ ν (interior s) := by
    rw [← union_sdiff_cancel (interior_subset.trans subset_closure)]
    exact (measure_union_le (μ := ν) (interior s) (frontier s)).trans_eq (by rw [h0, add_zero])
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · exact (vague_open_lower h isOpen_interior (hc.trans_le
      ((measure_mono subset_closure).trans hci))).mono
      (fun _ hi ↦ hi.trans_le (measure_mono interior_subset))
  · exact (vague_compact_upper h hb.isCompact_closure
      ((hci.trans (measure_mono interior_subset)).trans_lt hc)).mono
      (fun _ hi ↦ lt_of_le_of_lt (measure_mono subset_closure) hi)

lemma vague_real {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [ProperSpace X] [BorelSpace X]
    {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i ↦ (μ i).real s) l (𝓝 (ν.real s)) :=
  (ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp (vague_measure h hb h0)

lemma vague_of_Ioc {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ} {ν : Measure ℝ}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    [NullSingletonClass ν]
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun i ↦ (μ i).real (Ioc a b)) l (𝓝 (ν.real (Ioc a b)))) :
    VagueTendsto μ l ν := by
  refine vague_of_ultrafilter fun U hU ↦ ?_
  obtain ⟨m, fm, hm⟩ : ∃ m, IsFiniteMeasureOnCompacts m ∧ VagueTendsto μ U m := by
    refine vague_exists_limit U fun K hK ↦ ?_
    obtain ⟨x, hx⟩ := hK.bddBelow
    obtain ⟨y, hy⟩ := hK.bddAbove
    obtain ⟨a, ha⟩ := exists_lt x
    let b := max y x
    have hab : a < b := ha.trans_le (le_max_right _ _)
    obtain ⟨c, hc⟩ := exists_gt (ν.real (Ioc a b))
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
    obtain ⟨c, hc, hcm⟩ := exists_between (pos_iff_ne_zero.mpr hx)
    obtain ⟨s, hxs, ho, hs⟩ := ({x} : Set ℝ).exists_isOpen_lt_of_lt (μ := ν) c (by simpa)
    obtain ⟨a, b, hx', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (ho.mem_nhds (singleton_subset_iff.mp hxs))
    obtain ⟨y, hxy, hyb⟩ := exists_between hx'.2
    have hm' : c < m (Ioo a y) :=
      hcm.trans_le (measure_mono (singleton_subset_iff.mpr ⟨hx'.1, hxy⟩))
    have hn : ν (Ioc a y) < c :=
      lt_of_le_of_lt (measure_mono (fun _ hz ↦ hab ⟨hz.1, lt_of_le_of_lt hz.2 hyb⟩)) hs
    obtain ⟨i, hi, hi'⟩ := ((vague_open_lower hm isOpen_Ioo hm').and
      ((ht (hx'.1.trans hxy)).eventually (gt_mem_nhds hn))).exists
    exact hi.not_ge ((measure_mono Ioo_subset_Ioc_self).trans hi'.le)
  have heq := m.ext_of_Ioc ν fun a b hab ↦ tendsto_nhds_unique
    (vague_measure hm (Metric.isBounded_Ioc _ _)
      (by rw [frontier_Ioc hab]; exact ((finite_singleton b).insert a).measure_zero _))
    (ht hab)
  exact heq ▸ hm

private def raw (w : Nat.Primes → ℝ) (n : ℝ) : Measure ℝ :=
  Measure.sum fun p ↦ ENNReal.ofReal (w p) • Measure.dirac (logPrime p - n)

private lemma raw_apply (w : Nat.Primes → ℝ) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    raw w n s = ∑ p ∈ logWindow n s, ENNReal.ofReal (w p) := by
  rw [raw, Measure.sum_apply_of_countable, tsum_eq_sum (s := logWindow n s)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [(mem_logWindow hb).mp hp]
  · intro p hp
    rw [mem_logWindow hb] at hp
    simp [hp]

private lemma isFinite_raw (w : Nat.Primes → ℝ) (n : ℝ) :
    IsFiniteMeasureOnCompacts (raw w n) where
  lt_top_of_isCompact K hK := by
    rw [raw_apply _ _ hK.bddAbove]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

private lemma raw_real {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p) (n : ℝ) {s : Set ℝ}
    (hb : BddAbove s) :
    (raw w n).real s = ∑ p ∈ logWindow n s, w p := by
  rw [Measure.real, raw_apply _ _ hb, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_ofReal (hw p)

private def tilt (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (exp x))

private lemma isFinite_tilt (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (tilt μ) where
  lt_top_of_isCompact K hK := by
    rw [tilt, withDensity_apply _ hK.measurableSet, ← ofReal_integral_eq_lintegral_ofReal
      (continuous_exp.continuousOn.integrableOn_compact hK)
      (Eventually.of_forall fun _ ↦ (exp_pos _).le)]
    exact ENNReal.ofReal_lt_top

private lemma tilt_raw (w : Nat.Primes → ℝ) (n : ℝ) :
    tilt (raw w n) = raw (fun p ↦ exp (logPrime p - n) * w p) n := by
  simp_rw [tilt, raw, withDensity_sum, withDensity_smul_measure, dirac_withDensity,
    smul_smul, ENNReal.ofReal_mul (exp_pos _).le, mul_comm (ENNReal.ofReal (exp _))]

private lemma tilt_volume {a b : ℝ} (hab : a < b) :
    (tilt volume).real (Ioc a b) = exp b - exp a := by
  rw [← integral_exp, intervalIntegral.integral_of_le hab.le, Measure.real, tilt,
    withDensity_apply _ measurableSet_Ioc]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (exp_pos x).le) continuous_exp.aestronglyMeasurable).symm

private lemma integral_tilt (μ : Measure ℝ) (f : ℝ → ℝ) :
    ∫ x, (exp x)⁻¹ * f x ∂tilt μ = ∫ x, f x ∂μ := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul
    continuous_exp.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul,
    mul_inv_cancel_left₀ (exp_pos _).ne']

private lemma logDensity_of_tilt {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * w p)
        atTop (𝓝 (exp b - exp a))) :
    LogDensity w 1 := by
  have : ∀ n, IsFiniteMeasureOnCompacts (raw w n) := isFinite_raw w
  have : ∀ n, IsFiniteMeasureOnCompacts (tilt (raw w n)) := fun n ↦ isFinite_tilt (raw w n)
  have : IsFiniteMeasureOnCompacts (tilt volume) := isFinite_tilt volume
  have : NullSingletonClass (tilt volume) :=
    ⟨fun _ ↦ withDensity_absolutelyContinuous _ _ (measure_singleton _)⟩
  have ht : VagueTendsto (fun n ↦ tilt (raw w n)) atTop (tilt volume) := by
    refine vague_of_Ioc fun a b hab ↦ ?_
    simpa only [tilt_raw, raw_real (fun _ ↦ mul_nonneg (exp_pos _).le (hw _)) _ bddAbove_Ioc,
      tilt_volume hab] using h hab
  have hv : VagueTendsto (raw w) atTop volume := by
    intro f hc hs
    simpa only [integral_tilt] using
      ht (fun x ↦ (exp x)⁻¹ * f x) ((continuous_exp.inv₀ exp_ne_zero).mul hc) hs.mul_left
  intro s _ hb h0
  simpa only [raw_real hw _ hb.bddAbove, mul_one] using vague_real hv hb h0

private lemma theta_sub_eq_sum_logWindow (n a b : ℝ) (hab : a ≤ b) :
    Chebyshev.theta (exp (n + b)) - Chebyshev.theta (exp (n + a)) =
      ∑ p ∈ logWindow n (Ioc a b), Real.log p.val := by
  have hxy : exp (n + a) ≤ exp (n + b) := exp_le_exp.mpr (by linarith)
  have hfl : ⌊exp (n + a)⌋₊ ≤ ⌊exp (n + b)⌋₊ := Nat.floor_mono hxy
  have hsub :
      (Finset.Ioc 0 ⌊exp (n + a)⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊exp (n + b)⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfl)
  rw [Chebyshev.theta, Chebyshev.theta, ← Finset.sum_sdiff_eq_sub hsub]
  refine (Finset.sum_bij (fun (p : Nat.Primes) _ ↦ (p.val : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc] at hp
    have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hp' : a < Real.log p.val - n ∧ Real.log p.val - n ≤ b := hp
    have h1 : exp (n + a) < (p.val : ℝ) :=
      (Real.lt_log_iff_exp_lt hpos).mp (by linarith [hp'.1])
    have h2 : (p.val : ℝ) ≤ exp (n + b) :=
      (Real.log_le_iff_le_exp hpos).mp (by linarith [hp'.2])
    have h1' : ⌊exp (n + a)⌋₊ < p.val := (Nat.floor_lt (exp_pos _).le).mpr h1
    have h2' : p.val ≤ ⌊exp (n + b)⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr h2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos, h2'⟩,
      p.property⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
    intro hle _
    exact not_lt_of_ge hle.2 h1'
  · intro p₁ _ p₂ _ heq
    exact Subtype.ext heq
  · intro q hq
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_filter,
      Finset.mem_Ioc] at hq
    let p : Nat.Primes := ⟨q, hq.1.2⟩
    refine ⟨p, ?_, rfl⟩
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc]
    have hgt : ⌊exp (n + a)⌋₊ < q := by
      by_contra hle
      exact hq.2 ⟨⟨hq.1.1.1, not_lt.mp hle⟩, hq.1.2⟩
    have hpos : (0 : ℝ) < q := by exact_mod_cast hq.1.2.pos
    have h1 : exp (n + a) < (q : ℝ) := (Nat.floor_lt (exp_pos _).le).mp hgt
    have h2 : (q : ℝ) ≤ exp (n + b) := (Nat.le_floor_iff (exp_pos _).le).mp hq.1.1.2
    have hl1 : n + a < Real.log q := (Real.lt_log_iff_exp_lt hpos).mpr h1
    have hl2 : Real.log q ≤ n + b := (Real.log_le_iff_le_exp hpos).mpr h2
    change a < Real.log q - n ∧ Real.log q - n ≤ b
    exact ⟨by linarith, by linarith⟩
  · intro _ _
    rfl

private lemma tendsto_theta_window (a b : ℝ) :
    Tendsto (fun n : ℝ ↦ (Chebyshev.theta (exp (n + b)) - Chebyshev.theta (exp (n + a))) / exp n)
      atTop (𝓝 (exp b - exp a)) := by
  have hlim (c : ℝ) :
      Tendsto (fun n : ℝ ↦ (Chebyshev.theta (exp (n + c)) / exp (n + c)) * exp c)
        atTop (𝓝 (exp c)) := by
    have hshift : Tendsto (fun n : ℝ ↦ exp (n + c)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [one_mul, Function.comp_def] using
      (Chebyshev.tendsto_theta_div_atTop.comp hshift).mul_const (exp c)
  refine ((hlim b).sub (hlim a)).congr fun n ↦ ?_
  rw [exp_add n b, exp_add n a]
  have hn : exp n ≠ 0 := exp_ne_zero n
  have ha : exp a ≠ 0 := exp_ne_zero a
  have hb : exp b ≠ 0 := exp_ne_zero b
  field_simp



/-- Prime weight `pWeight p = log p / p` has asymptotic log density `1`. -/
theorem logDensity_pWeight : LogDensity pWeight 1 := by
  refine logDensity_of_tilt
    (fun p ↦ (Conjectures.Bsd.SeedC07.pWeight_pos p).le) fun a b hab ↦ ?_
  refine (tendsto_theta_window a b).congr
    fun n ↦ ?_
  rw [theta_sub_eq_sum_logWindow n a b hab.le,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.exp_sub, Conjectures.Bsd.SeedC07.pWeight, Conjectures.Bsd.SeedC07.logPrime]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [Real.exp_log (by exact_mod_cast p.property.pos)]
  field_simp

lemma eventually_logWindow {s : Set ℝ} (hs : BddBelow s)
    {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ n in atTop, ∀ p ∈ logWindow n s, P p := by
  by_cases hs' : BddAbove s
  · obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ((eventually_cofinite.mp h).image logPrime).bddAbove
    filter_upwards [eventually_gt_atTop (b - a)] with n hn p hp
    by_contra hp'
    exact not_le.mpr hn <| by
      linarith [ha ((mem_logWindow hs').mp hp), show logPrime p ≤ b from hb ⟨p, hp', rfl⟩]
  · simp [logWindow, hs']

lemma null_frontier_interval {a b : ℝ} {s : Set ℝ}
    (hl : Ioo a b ⊆ s) (hr : s ⊆ Icc a b) :
    volume (frontier s) = 0 := by
  refine measure_mono_null (t := {a, b}) ?_ (((finite_singleton b).insert a).measure_zero _)
  intro x hx
  have h₁ : x ∈ Icc a b := closure_minimal hr isClosed_Icc hx.1
  have h₂ : x ∉ Ioo a b := fun h ↦ hx.2 (interior_maximal hl isOpen_Ioo h)
  rcases h₁.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  exact Or.inr (h₁.2.eq_or_lt.resolve_right fun hx ↦ h₂ ⟨h, hx⟩)

lemma LogDensity.tendsto_interval {w : Nat.Primes → ℝ} {d : ℝ} (h : LogDensity w d)
    {a b : ℝ} (hab : a ≤ b) {s : Set ℝ} (hm : MeasurableSet s)
    (hl : Ioo a b ⊆ s) (hr : s ⊆ Icc a b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n s, w p) atTop (𝓝 ((b - a) * d)) := by
  have hv : volume s = volume (Icc a b) := by
    refine (measure_mono hr).antisymm ?_
    simpa only [Real.volume_Icc, Real.volume_Ioo] using (measure_mono (μ := volume) hl)
  have hv' : volume.real s = b - a := by
    rw [Measure.real, hv, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simpa only [hv'] using h hm ((Metric.isBounded_Icc a b).subset hr)
    (null_frontier_interval hl hr)

lemma LogDensity.tendsto_Icc {w : Nat.Primes → ℝ} {d : ℝ} (h : LogDensity w d)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n (Icc a b), w p) atTop (𝓝 ((b - a) * d)) :=
  h.tendsto_interval hab measurableSet_Icc Ioo_subset_Icc_self Subset.rfl

end Conjectures.Bsd.ClosureStFinishService.PNT

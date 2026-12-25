import Conjectures.Bsd.ClosureStFinishService.PNT
import Conjectures.Bsd.ClosureStFinishService.CosetTopo

/-!
Prime window measures, vague ultralimit `rotSigma`, and excess locus openness.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
ST/RotationFacts.lean and ST/Sigma.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.Sigma

open MeasureTheory Function Filter Topology Set
open scoped ENNReal
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.ClosureStFinishService.PNT
open Conjectures.Bsd.ClosureStFinishService.CosetTopo

/-! ### EvalBase measurability and integration -/

lemma measurableSet_site_iff (B : EvalBase) {s : Set B.Site} :
    MeasurableSet s ↔ ∀ p, MeasurableSet (Sigma.mk p ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

lemma measurableEmbedding_site_mk (B : EvalBase) (p) :
    MeasurableEmbedding (Sigma.mk p : B.Ω p → B.Site) := by
  have inj : Injective (Sigma.mk p : B.Ω p → B.Site) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  refine ⟨inj, fun _ hs ↦ (measurableSet_site_iff B).mp hs p, fun s hs ↦ ?_⟩
  rw [measurableSet_site_iff]
  intro q
  by_cases hpq : p = q
  · subst q; rwa [preimage_image_eq s inj]
  · have : Sigma.mk q ⁻¹' (Sigma.mk p '' s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h⟩ ↦ hpq (Sigma.mk.inj h).1
    rw [this]
    exact .empty

lemma measurable_site_iff (B : EvalBase) {X : Type*} [MeasurableSpace X] {f : B.Site → X} :
    Measurable f ↔ ∀ p, Measurable fun ω ↦ f ⟨p, ω⟩ :=
  ⟨fun h p ↦ h.comp (measurableEmbedding_site_mk B p).measurable,
    fun h _ hs ↦ (measurableSet_site_iff B).mpr fun p ↦ h p hs⟩

lemma β_apply (B : EvalBase) (s : Set B.Site) :
    B.β s = ∑' p, ENNReal.ofReal (pWeight p.val) * B.μ p (Sigma.mk p ⁻¹' s) := by
  simp_rw [EvalBase.β, Measure.sum_apply_of_countable, smul_apply,
    (measurableEmbedding_site_mk B _).map_apply, smul_eq_mul]

lemma hasSum_integral_β (B : EvalBase) {f : B.Site → ℝ} (hf : Integrable f B.β) :
    HasSum (fun p ↦ pWeight p.val * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p)) (∫ x, f x ∂B.β) := by
  unfold EvalBase.β at hf ⊢
  simpa only [integral_smul_measure, (measurableEmbedding_site_mk B _).integral_map, smul_eq_mul,
    ENNReal.toReal_ofReal (pWeight_pos _).le] using hasSum_integral_measure hf

def evalBandPrimes (B : EvalBase) (n a b : ℝ) : Finset B.good :=
  have h : {p : B.good | logPrime p - n ∈ Icc a b}.Finite :=
    ((finite_logPrime_le (b + n)).preimage Subtype.val_injective.injOn).subset
      (fun _ hp ↦ sub_le_iff_le_add.mp hp.2)
  h.toFinset

lemma mem_evalBandPrimes (B : EvalBase) {n a b : ℝ} {p} :
    p ∈ evalBandPrimes B n a b ↔ logPrime p - n ∈ Icc a b := Set.Finite.mem_toFinset _

def evalBand (B : EvalBase) (n a b : ℝ) : Set B.Site :=
  {x | logPrime x.1 - n ∈ Icc a b}

lemma β_evalBand (B : EvalBase) (n a b : ℝ) :
    B.β (evalBand B n a b) = ∑ p ∈ evalBandPrimes B n a b, ENNReal.ofReal (pWeight p) := by
  rw [β_apply, tsum_eq_sum (s := evalBandPrimes B n a b)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_evalBandPrimes] at hp
    simp [evalBand, hp, -mem_Icc]
  · intro p hp
    rw [mem_evalBandPrimes] at hp
    simp [evalBand, hp, -mem_Icc]

lemma β_evalBand_lt_top (B : EvalBase) (n a b : ℝ) : B.β (evalBand B n a b) < ∞ := by
  rw [β_evalBand]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-! ### Rotation window measures -/

variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

lemma α_t (x) : (R.α x).t = logPrime x.1 := rfl
lemma α_g (x) : (R.α x).g = R.h x.1 x.2 := rfl
lemma θ_t (n x) : (R.θ n x).t = logPrime x.1 - n := rfl
lemma θ_g (n x) : (R.θ n x).g = R.h x.1 x.2 := rfl

lemma measurable_α : Measurable R.α :=
  (measurable_site_iff B).mpr fun p ↦
    z_measurable_mk (measurable_const (a := logPrime p)) (R.measurable p)

lemma measurable_θ (n : ℝ) : Measurable (R.θ n) :=
  (measurable_site_iff B).mpr fun p ↦
    z_measurable_mk (measurable_const (a := logPrime p - n)) (R.measurable p)

lemma preserve_window (n : ℝ) : MeasurePreserving (R.θ n) B.β (R.window n) :=
  ⟨measurable_θ R n, rfl⟩

instance isFiniteOnCompacts_window (n : ℝ) : IsFiniteMeasureOnCompacts (R.window n) where
  lt_top_of_isCompact K hK := by
    obtain ⟨a, ha⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image Z.continuous_t.continuousOn
    rw [← (preserve_window R n).measure_preimage hK.measurableSet.nullMeasurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (β_evalBand_lt_top B n a b)
    intro x hx
    have ht : logPrime x.1 - n ∈ Z.t '' K := ⟨R.θ n x, hx, rfl⟩
    exact ⟨ha ht, hb ht⟩

instance isFiniteOnCompacts_rotSigma (U : Ultrafilter ℝ) :
    IsFiniteMeasureOnCompacts (rotSigma R U) := by
  unfold rotSigma
  split
  · next h => exact h.choose_spec.1
  · infer_instance

private lemma window_logWindow {s : Set ℝ} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) :
    ∀ᶠ n in atTop, (R.window n).real (Z.t ⁻¹' s) = ∑ p ∈ logWindow n s, pWeight p := by
  classical
  filter_upwards [eventually_logWindow hb.bddBelow
    (show ∀ᶠ p in cofinite, p ∈ B.good from B.cofinite)] with n hn
  have step :
      R.window n (Z.t ⁻¹' s) =
      ∑' p : B.good, if p.val ∈ logWindow n s then ENNReal.ofReal (pWeight p) else 0 := by
    rw [Rotation.window, Measure.map_apply (measurable_θ R n) (Z.measurable_t hm), β_apply]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : logPrime p - n ∈ s
    · have : Sigma.mk p ⁻¹' (R.θ n ⁻¹' (Z.t ⁻¹' s)) = Set.univ := by
        ext x; simp [θ_t, hp]
      rw [this, measure_univ, mul_one, ite_eq_left ((mem_logWindow hb.bddAbove).mpr hp)]
    · have : Sigma.mk p ⁻¹' (R.θ n ⁻¹' (Z.t ⁻¹' s)) = ∅ := by
        ext x; simp [θ_t, hp]
      rw [this, measure_empty, mul_zero, ite_eq_right (by rwa [mem_logWindow hb.bddAbove])]
  let f (p : Nat.Primes) := if p ∈ logWindow n s then ENNReal.ofReal (pWeight p) else 0
  have supp : support f ⊆ B.good := fun p hp ↦ hn p (by_contra fun hp' ↦ hp (ite_eq_right hp'))
  rw [Measure.real, step, tsum_subtype_eq_of_support_subset supp,
    tsum_eq_sum (s := logWindow n s) (fun _ hp ↦ ite_eq_right hp)]
  rw [Finset.sum_congr (g := fun p ↦ ENNReal.ofReal (pWeight p)) rfl (fun _ hp ↦ ite_eq_left hp),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (pWeight_pos _).le]

lemma tendsto_window_time {s : Set ℝ} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : volume (frontier s) = 0) :
    Tendsto (fun n ↦ (R.window n).real (Z.t ⁻¹' s)) atTop (𝓝 (volume.real s)) := by
  have h := logDensity_pWeight hm hb h0
  rw [mul_one] at h
  exact h.congr' ((window_logWindow R hm hb).mono (fun _ ↦ Eq.symm))

private lemma vague_finite_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {g : X → Y} (hg : IsProperMap g) :
    IsFiniteMeasureOnCompacts (Measure.map g ν) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hg.continuous.measurable hK.measurableSet]
    exact (hg.isCompact_preimage hK).measure_lt_top

private lemma vague_map {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}
    (h : SeedC07.VagueTendsto μ l ν) {g : X → Y} (hg : IsProperMap g) :
    SeedC07.VagueTendsto (fun i => Measure.map g (μ i)) l (Measure.map g ν) := by
  intro f hc hs
  have hcomp : Continuous (f ∘ g) := hc.comp hg.continuous
  have hsupp : HasCompactSupport (f ∘ g) :=
    HasCompactSupport.of_support_subset_isCompact (hg.isCompact_preimage hs)
      (fun _ hx => subset_closure hx)
  simp_rw [integral_map hg.continuous.aemeasurable hc.aestronglyMeasurable]
  exact h (f ∘ g) hcomp hsupp

private lemma vague_mono {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : ι → Measure X} {l l' : Filter ι} {ν : Measure X}
    (h : SeedC07.VagueTendsto μ l ν) (hle : l' ≤ l) :
    SeedC07.VagueTendsto μ l' ν :=
  fun f hc hs => (h f hc hs).mono_left hle

private lemma vague_unique_real {ι : Type*}
    {μ : ι → Measure ℝ} {l : Filter ι} [l.NeBot] {ν ν' : Measure ℝ}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts ν'] [NullSingletonClass ν']
    (h : SeedC07.VagueTendsto μ l ν) (h' : SeedC07.VagueTendsto μ l ν') : ν = ν' := by
  have hno : ∀ x : ℝ, ν {x} = 0 := by
    intro x
    by_contra hx
    obtain ⟨c, hc, hcm⟩ := exists_between (pos_iff_ne_zero.mpr hx)
    obtain ⟨s, hxs, ho, hs⟩ := ({x} : Set ℝ).exists_isOpen_lt_of_lt (μ := ν') c (by simpa)
    obtain ⟨p, q, hx', hpq⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (ho.mem_nhds (singleton_subset_iff.mp hxs))
    obtain ⟨y₁, hpy₁, hy₁x⟩ := exists_between hx'.1
    obtain ⟨y₂, hxy₂, hy₂q⟩ := exists_between hx'.2
    have hlo : c < ν (Ioo y₁ y₂) :=
      hcm.trans_le (measure_mono (singleton_subset_iff.mpr ⟨hy₁x, hxy₂⟩))
    have hhi : ν' (Icc y₁ y₂) < c :=
      lt_of_le_of_lt (measure_mono fun _ hz =>
        hpq ⟨hpy₁.trans_le hz.1, hz.2.trans_lt hy₂q⟩) hs
    have h1 := vague_open_lower h isOpen_Ioo hlo
    have h2 := vague_compact_upper h' isCompact_Icc hhi
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    exact hi1.not_ge ((measure_mono Ioo_subset_Icc_self).trans hi2.le)
  have : NullSingletonClass ν := ⟨hno⟩
  refine ν.ext_of_Ioc ν' fun a b hab => ?_
  have hb0 : ν (frontier (Ioc a b)) = 0 := by
    rw [frontier_Ioc hab]
    exact ((finite_singleton b).insert a).measure_zero _
  have hb0' : ν' (frontier (Ioc a b)) = 0 := by
    rw [frontier_Ioc hab]
    exact ((finite_singleton b).insert a).measure_zero _
  exact tendsto_nhds_unique (vague_measure h (Metric.isBounded_Ioc a b) hb0)
    (vague_measure h' (Metric.isBounded_Ioc a b) hb0')

private lemma vague_ae_closed {X ι : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : ι → Measure X} {l : Filter ι} [l.NeBot] {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν]
    (h : SeedC07.VagueTendsto μ l ν) {s : Set X} (hs : IsClosed s)
    (hae : ∀ᶠ i in l, s ∈ ae (μ i)) : s ∈ ae ν := by
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := (hae.and (vague_open_lower h hs.isOpen_compl (pos_iff_ne_zero.mpr hn))).exists
  exact hi'.ne' hi

lemma vague_window_time :
    SeedC07.VagueTendsto (fun n ↦ Measure.map Z.t (R.window n)) atTop volume := by
  haveI : ∀ n, IsFiniteMeasureOnCompacts (Measure.map Z.t (R.window n)) :=
    fun n => vague_finite_map (ν := R.window n) z_isProperMap_t
  refine vague_of_Ioc fun a b hab ↦ ?_
  simpa only [Measure.real, Measure.map_apply Z.measurable_t measurableSet_Ioc]
    using tendsto_window_time R measurableSet_Ioc (Metric.isBounded_Ioc a b)
      (null_frontier_interval Ioo_subset_Ioc_self Ioc_subset_Icc_self)

lemma vague_rotSigma {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) :
    SeedC07.VagueTendsto R.window U (rotSigma R U) := by
  have hx : ∃ μ, IsFiniteMeasureOnCompacts μ ∧ SeedC07.VagueTendsto R.window U μ := by
    refine vague_exists_limit U fun K hK ↦ ?_
    obtain ⟨a, ha⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image Z.continuous_t.continuousOn
    have ht := tendsto_window_time R measurableSet_Icc (Metric.isBounded_Icc a b)
      (null_frontier_interval Ioo_subset_Icc_self Subset.rfl)
    obtain ⟨c, hc⟩ := exists_gt (volume.real (Icc a b))
    exact ⟨c, ((ht.mono_left hU).eventually (gt_mem_nhds hc)).mono fun _ hi ↦ le_trans
      (measureReal_mono (show K ⊆ Z.t ⁻¹' Icc a b from fun _ hx ↦ ⟨ha ⟨_, hx, rfl⟩, hb ⟨_, hx, rfl⟩⟩)
        (z_isCompact_t isCompact_Icc).measure_lt_top.ne) hi.le⟩
  rw [rotSigma, dite_eq_left hx]
  exact hx.choose_spec.2

lemma rotSigma_time {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) :
    MeasurePreserving Z.t (rotSigma R U) volume := by
  haveI : ∀ n, IsFiniteMeasureOnCompacts (Measure.map Z.t (R.window n)) :=
    fun n => vague_finite_map (ν := R.window n) z_isProperMap_t
  have := vague_finite_map (ν := rotSigma R U) z_isProperMap_t
  exact ⟨Z.measurable_t, vague_unique_real (vague_map (vague_rotSigma R hU) z_isProperMap_t)
    (vague_mono (vague_window_time R) hU)⟩

lemma support_rotSigma_phase {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
    {s : Set G} (hs : IsClosed s) (hh : ∀ p ω, R.h p ω ∈ s) :
    (rotSigma R U).support ⊆ Z.g ⁻¹' s := by
  have hc := hs.preimage Z.continuous_g
  refine Measure.support_subset_of_isClosed hc
    (vague_ae_closed (vague_rotSigma R hU) hc (Eventually.of_forall fun n ↦ ?_))
  rw [mem_ae_iff, Rotation.window, Measure.map_apply (measurable_θ R _) hc.measurableSet.compl]
  simp [Set.preimage, θ_g, hh]

lemma continuous_integral_div (U : Ultrafilter ℝ) {P : Profile G} (hc : Continuous P) :
    Continuous (fun z ↦ ∫ y, P (z / y) ∂(rotSigma R U)) := by
  have : IsTopologicalGroup (Z G) := z_isTopologicalGroup G
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  obtain ⟨K, hK, hz⟩ := exists_compact_mem_nhds z
  have hL := (P.hasCompactSupport.prod hK).image (continuous_fst.inv.mul continuous_snd)
  refine ContinuousOn.continuousAt (continuousOn_integral_of_compact_support
    hL ((hc.comp (continuous_fst.div' continuous_snd)).continuousOn) ?_) hz
  intro p x hp hx
  by_contra h
  exact hx ⟨(p / x, p), ⟨subset_closure h, hp⟩, by simp⟩

def rotExcess (U : Ultrafilter ℝ) (w : ℝ) (P : Profile G) : Set (Z G) :=
  {z | w < ∫ y, P (z / y) ∂(rotSigma R U)}

lemma isOpen_rotExcess (U : Ultrafilter ℝ) (w : ℝ) {P : Profile G} (hc : Continuous P) :
    IsOpen (rotExcess R U w P) :=
  isOpen_lt continuous_const (continuous_integral_div R U hc)

def rotCheap (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G), Continuous P →
    ∀ (b : Profile G), (∀ z, b z ≤ 1) → closure b.support ⊆ rotExcess R U w P →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in U.toFilter,
      r P - r (P ⊔ (b.scale h).rt (Z.tau n)) ≤ ε * h

end Conjectures.Bsd.ClosureStFinishService.Sigma

import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure

/-!
Auto-ported bundle `M06_SlopeTopo` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail --- -/
namespace Conjectures.Bsd.SeedC03.SLaw
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

lemma Ici_antitone : Antitone (fun t ↦ a.μ.real (Ici t)) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
lemma Ioi_antitone : Antitone (fun t ↦ a.μ.real (Ioi t)) :=
  fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
lemma Ioi_le_Ici (t) : a.μ.real (Ioi t) ≤ a.μ.real (Ici t) :=
  measureReal_mono Ioi_subset_Ici_self
lemma Ici_le_Ioi (h : s < t) : a.μ.real (Ici t) ≤ a.μ.real (Ioi s) :=
  measureReal_mono (Ici_subset_Ioi.mpr h)

private lemma real_tendsto {ι : Type*} {S : ι → Set ℝ} {T : Set ℝ}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hS : ∀ i, MeasurableSet (S i)) (hT : MeasurableSet T)
    (h : ∀ x, ∀ᶠ i in l, x ∈ S i ↔ x ∈ T) :
    Tendsto (fun i ↦ a.μ.real (S i)) l (𝓝 (a.μ.real T)) := by
  classical
  suffices Tendsto (fun i ↦ ∫ x, (S i).indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)
      l (𝓝 (∫ x, T.indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)) by
    simpa only [integral_indicator_const _ (hS _), integral_indicator_const _ hT,
      smul_eq_mul, mul_one] using this
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun i ↦ aestronglyMeasurable_const.indicator (hS i))
    _ (integrable_const _)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [h x] with i hi
    simp only [indicator_apply, hi]
  · filter_upwards with i
    filter_upwards with x
    rw [indicator_apply]
    split <;> simp

lemma Ici_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ici) measurableSet_Ici
  intro x
  rcases lt_or_ge x t with h|h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h)] with s hs
    exact iff_of_false hs.not_ge h.not_ge
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_true (le_trans (le_of_lt hs) h) h

lemma Ioi_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (a.Ici_left t)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)
    (.of_forall a.Ioi_le_Ici)

lemma Ioi_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ioi) measurableSet_Ioi
  intro x
  rcases lt_or_ge t x with h|h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h)] with s hs
    exact iff_of_true hs h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (lt_of_le_of_lt h hs).not_gt h.not_gt

lemma Ici_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ioi_right t) tendsto_const_nhds
    (.of_forall a.Ioi_le_Ici)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)

lemma call_secant_right (t) :
    Tendsto (fun s ↦ (a.call t - a.call s) / (s - t)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ici_right t) tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).1)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).2)

lemma Ici_atTop : Tendsto (fun s ↦ a.μ.real (Ici s)) atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := a.μ)]
  apply a.real_tendsto (fun _ ↦ measurableSet_Ici) MeasurableSet.empty
  intro x
  filter_upwards [eventually_gt_atTop x] with t ht
  exact iff_of_false ht.not_ge (notMem_empty _)

lemma Ioi_atBot : Tendsto (fun s ↦ a.μ.real (Ioi s)) atBot (𝓝 a.mass) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ioi) MeasurableSet.univ
  intro x
  filter_upwards [eventually_lt_atBot x] with t ht
  exact iff_of_true ht (mem_univ _)

lemma Ioi_atTop : Tendsto (fun s ↦ a.μ.real (Ioi s)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a.Ici_atTop
    (fun _ ↦ measureReal_nonneg) a.Ioi_le_Ici
lemma Ici_atBot : Tendsto (fun s ↦ a.μ.real (Ici s)) atBot (𝓝 a.mass) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le a.Ioi_atBot tendsto_const_nhds
    a.Ioi_le_Ici (fun _ ↦ a.measureReal_le_mass _)

lemma Ici_eq_Ioi_iff (t) : a.μ.real (Ici t) = a.μ.real (Ioi t) ↔ a.μ {t} = 0 := by
  rw [← sub_eq_zero, ← measureReal_sdiff Ioi_subset_Ici_self measurableSet_Ioi,
    measureReal_eq_zero_iff, show Ici t \ Ioi t = {t} by ext; simp]

lemma countable_atoms : {t | a.μ {t} ≠ 0}.Countable := by
  simp only [← pos_iff_ne_zero]
  apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
  intro s t h
  exact disjoint_singleton.mpr h

lemma dense_no_atom : Dense {t | a.μ {t} = 0} := by
  exact Measure.dense_of_ae (μ := volume) (ae_iff.mpr (a.countable_atoms.measure_zero volume))

lemma Iic_eq (t) : a.μ.real (Iic t) = a.mass - a.μ.real (Ioi t) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]; rfl
lemma Iio_eq (t) : a.μ.real (Iio t) = a.mass - a.μ.real (Ici t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]; rfl

lemma Ici_reflect (t) : a.reflect.μ.real (Ici t) = a.mass - a.μ.real (Ioi (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ici, ← Iic_eq]
  simp [Measure.real]
lemma Ioi_reflect (t) : a.reflect.μ.real (Ioi t) = a.mass - a.μ.real (Ici (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, ← Iio_eq]
  simp [Measure.real]

lemma upper_iff_Ioi (t) : a.Upper t ↔ a.μ.real (Ioi t) = 0 := by
  rw [Upper, ae_iff, measureReal_eq_zero_iff]; simp [Ioi]
lemma lower_iff_Ici (t) : a.Lower t ↔ a.μ.real (Ici t) = a.mass := by
  rw [eq_comm, ← sub_eq_zero, ← Iio_eq, measureReal_eq_zero_iff, Lower, ae_iff]; simp [Iio]

lemma Ici_shift (s t) : (a.shift s).μ.real (Ici t) = a.μ.real (Ici (t - s)) := by
  rw [μ_shift, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  simp [Measure.real]
lemma Ioi_shift (s t) : (a.shift s).μ.real (Ioi t) = a.μ.real (Ioi (t - s)) := by
  rw [μ_shift, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  simp [Measure.real]

 

variable {r : ℝ}

lemma le_quant_iff (hr : r ∈ Ioo 0 a.mass) :
    t ≤ a.quant r ↔ r ≤ a.μ.real (Ici t) := by
  rw [quant, ite_eq_left (mem_Ioo.mp hr)]
  let S := {t | r ≤ a.μ.real (Ici t)}
  have hne : S.Nonempty := by
    obtain ⟨t,h⟩ := (a.Ici_atBot.eventually (eventually_gt_nhds hr.2)).exists
    exact ⟨t,h.le⟩
  have hb : BddAbove S := by
    obtain ⟨t,h⟩ := (a.Ici_atTop.eventually (eventually_lt_nhds hr.1)).exists
    exact ⟨t, fun _ hs ↦ le_of_not_ge fun h' ↦ h.not_ge (le_trans hs (a.Ici_antitone h'))⟩
  refine ⟨fun ht ↦ ?_, fun ht ↦ le_csSup hb ht⟩
  apply ge_of_tendsto (a.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hs ht)
  exact le_trans hu (a.Ici_antitone hsu.le)

lemma quant_lt_iff (hr : r ∈ Ioo 0 a.mass) :
    a.quant r < t ↔ a.μ.real (Ici t) < r := by
  rw [← not_le, a.le_quant_iff hr, not_le]

lemma quant_antitone : AntitoneOn a.quant (Ioo 0 a.mass) :=
  fun _ hr _ hs hrs ↦ (a.le_quant_iff hr).mpr (hrs.trans ((a.le_quant_iff hs).mp le_rfl))

lemma quant_mem (hr : r ∈ Ioo 0 a.mass) :
    r ∈ Icc (a.μ.real (Ioi (a.quant r))) (a.μ.real (Ici (a.quant r))) := by
  refine ⟨le_of_tendsto (a.Ici_right _) ?_, (a.le_quant_iff hr).mp le_rfl⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((a.quant_lt_iff hr).mp hs).le

lemma quant_of_notMem (hr : r ∉ Ioo 0 a.mass) : a.quant r = 0 :=
  ite_eq_right (mt mem_Ioo.mpr hr)

lemma quant_left (hr : r ∈ Ioo 0 a.mass) :
    Tendsto a.quant (𝓝[<] r) (𝓝 (a.quant r)) := by
  have ev : Ioo 0 a.mass ∈ 𝓝[<] r := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [ev, self_mem_nhdsWithin] with s hs hsr
    exact hb.trans_le (a.quant_antitone hs hr (le_of_lt hsr))
  · intro b hb
    have h := eventually_gt_nhds ((a.quant_lt_iff hr).mp hb)
    filter_upwards [ev, eventually_nhdsWithin_of_eventually_nhds h] with s hs hs'
    exact (a.quant_lt_iff hs).mpr hs'

lemma quant_measurable : Measurable a.quant := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioo 0 a.mass) measurableSet_Ioo
  · exact Antitone.measurable (fun x y ↦ a.quant_antitone x.property y.property)
  · rw [show (Ioo 0 a.mass)ᶜ.domRestrict a.quant = (fun _ ↦ 0)
        from funext fun x ↦ a.quant_of_notMem x.property]
    exact measurable_const

lemma map_quant : (volume.restrict (Ioo 0 a.mass)).map a.quant = a.μ := by
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply a.quant_measurable measurableSet_Ici,
    Measure.restrict_apply (a.quant_measurable measurableSet_Ici)]
  calc
    _ = volume (Ioc 0 (a.μ.real (Ici t))) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := a.mass)] with r hr
      refine ⟨fun h ↦ ⟨h.2.1,(a.le_quant_iff h.2).mp h.1⟩, fun h ↦ ?_⟩
      have hr' : r ∈ Ioo 0 a.mass := hr.mpr ⟨h.1,h.2.trans (a.measureReal_le_mass _)⟩
      exact ⟨(a.le_quant_iff hr').mpr h.2,hr'⟩
    _ = _ := by rw [Real.volume_Ioc, sub_zero, ofReal_measureReal]

lemma integral_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    (∫ r in Ioo 0 a.mass, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← integral_map a.quant_measurable.aemeasurable _, map_quant]
  rw [map_quant]; exact hf.1

lemma integrable_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    Integrable (fun r ↦ f (a.quant r)) (volume.restrict (Ioo 0 a.mass)) := by
  rw [← a.map_quant] at hf
  exact (integrable_map_measure hf.1 a.quant_measurable.aemeasurable).mp hf

lemma quant_int_on : Integrable a.quant (volume.restrict (Ioo 0 a.mass)) :=
  a.integrable_quant a.integrable

lemma quant_int : Integrable a.quant volume := by
  have h : (Ioo 0 a.mass).indicator a.quant = a.quant := by
    funext r; by_cases hr : r ∈ Ioo 0 a.mass
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr, a.quant_of_notMem hr]
  rw [← h]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr a.quant_int_on

lemma integral_quant_full {f : ℝ → ℝ} (hf : Integrable f a.μ) (h0 : f 0 = 0) :
    (∫ r, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← a.integral_quant hf]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr; rw [a.quant_of_notMem hr, h0]

lemma integral_quant_eq : (∫ r, a.quant r) = a.moment :=
  a.integral_quant_full (f := id) a.integrable rfl

lemma integral_abs_quant_eq : (∫ r, |a.quant r|) = a.dev 0 := by
  rw [a.integral_quant_full a.integrable.abs (by simp)]
  simp [dev]

lemma quant_shift (hr : r ∈ Ioo 0 a.mass) (t) :
    (a.shift t).quant r = a.quant r + t := by
  apply eq_of_forall_le_iff
  intro x
  rw [(a.shift t).le_quant_iff (by simpa), Ici_shift,
    ← a.le_quant_iff hr, sub_le_iff_le_add]

variable {a b}

lemma Upper.quant (h : a.Upper t) (hr : r ∈ Ioo 0 a.mass) : a.quant r ≤ t := by
  by_contra! hh
  have hle := (a.quant_mem hr).2.trans (a.Ici_le_Ioi hh)
  rw [(a.upper_iff_Ioi _).mp h] at hle
  exact hr.1.not_ge hle
lemma Lower.quant (h : a.Lower t) (hr : r ∈ Ioo 0 a.mass) : t ≤ a.quant r := by
  rw [a.le_quant_iff hr, (a.lower_iff_Ici _).mp h]
  exact hr.2.le

lemma TailLE.mass (h : a.TailLE b) : a.mass ≤ b.mass :=
  le_of_tendsto_of_tendsto' a.Ici_atBot b.Ici_atBot h
lemma TailLE.Ioi (h : a.TailLE b) (t) : a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  le_of_tendsto_of_tendsto' (a.Ici_right t) (b.Ici_right t) h
lemma tailLE_iff_Ioi : a.TailLE b ↔ ∀ t, a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  ⟨TailLE.Ioi, fun h t ↦ le_of_tendsto_of_tendsto' (a.Ioi_left t) (b.Ioi_left t) h⟩

lemma tailLE_of_lt
    (h : ∀ s t, s < t → a.μ.real (Ioi t) ≤ b.μ.real (Ici s)) : a.TailLE b := by
  intro t
  apply ge_of_tendsto (b.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hu'⟩ := exists_between (show s < t from hs)
  exact (a.Ici_le_Ioi hu').trans (h s u hu)

lemma TailLE.quant (h : a.TailLE b) (hr : r ∈ Ioo 0 a.mass) : a.quant r ≤ b.quant r :=
  (b.le_quant_iff ⟨hr.1,hr.2.trans_le h.mass⟩).mpr ((a.quant_mem hr).2.trans (h _))

lemma tailLE_of_quant (hm : a.mass ≤ b.mass)
    (h : ∀ r ∈ Ioo 0 a.mass, a.quant r ≤ b.quant r) : a.TailLE b := by
  intro t
  by_contra! hh
  obtain ⟨r, hr, hr'⟩ := exists_between hh
  have hra : r ∈ Ioo 0 a.mass :=
    ⟨measureReal_nonneg.trans_lt hr, hr'.trans_le (a.measureReal_le_mass _)⟩
  apply hr.not_ge
  rw [← b.le_quant_iff ⟨hra.1,hra.2.trans_le hm⟩]
  exact ((a.le_quant_iff hra).mpr hr'.le).trans (h r hra)

lemma TailLE.reflect (h : a.TailLE b) (hm : a.mass = b.mass) :
    b.reflect.TailLE a.reflect := by
  intro t; rw [Ici_reflect, Ici_reflect, hm]; exact sub_le_sub_left (h.Ioi _) _

lemma TailLE.shift (h : a.TailLE b) (hst : s ≤ t) :
    (a.shift s).TailLE (b.shift t) := by
  intro x; rw [Ici_shift, Ici_shift]
  exact (h _).trans (b.Ici_antitone (sub_le_sub_left hst _))

lemma TailLE.integral_nonneg_test (h : a.TailLE b) {f : ℝ → ℝ} (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x) (ha : Integrable f a.μ) (hb : Integrable f b.μ) :
    ∫ x, f x ∂a.μ ≤ ∫ x, f x ∂b.μ := by
  have hsub : Ioo 0 a.mass ⊆ Ioo 0 b.mass := Ioo_subset_Ioo le_rfl h.mass
  rw [← a.integral_quant ha, ← b.integral_quant hb]
  refine le_trans ?_ (setIntegral_mono_set (b.integrable_quant hb)
    (.of_forall fun _ ↦ hn _) (Eventually.of_forall hsub))
  exact setIntegral_mono_on (a.integrable_quant ha)
    (IntegrableOn.mono_set (b.integrable_quant hb) hsub) measurableSet_Ioo
    (fun _ hr ↦ hf (h.quant hr))

lemma TailLE.integral_test (h : a.TailLE b) (hm : a.mass = b.mass)
    {f : ℝ → ℝ} (hf : Monotone f) (ha : Integrable f a.μ) (hb : Integrable f b.μ) :
    ∫ x, f x ∂a.μ ≤ ∫ x, f x ∂b.μ := by
  rw [← a.integral_quant ha, ← b.integral_quant hb, ← hm]
  refine setIntegral_mono_on (a.integrable_quant ha) ?_ measurableSet_Ioo
    (fun _ hr ↦ hf (h.quant hr))
  rw [hm]; exact b.integrable_quant hb

lemma TailLE.callLE (h : a.TailLE b) : a.CallLE b := fun t ↦
  h.integral_nonneg_test (fun _ _ he ↦ max_le_max (sub_le_sub_right he _) le_rfl)
    (fun _ ↦ le_max_right ..) (a.call_int t) (b.call_int t)

lemma TailLE.putLE (h : a.TailLE b) (hm : a.mass = b.mass) : b.PutLE a := by
  simpa using (h.reflect hm).callLE.reflect

lemma TailLE.moment (h : a.TailLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment :=
  h.callLE.moment hm

lemma TailLE.eq (h : a.TailLE b) (hm : a.mass = b.mass)
    (hM : a.moment = b.moment) : a = b :=
  h.callLE.antisymm ((callLE_iff_putLE hm.symm hM.symm).mpr (h.putLE hm))

lemma TailLE.rfl : a.TailLE a := fun _ ↦ le_rfl
lemma TailLE.trans {c : SLaw} (h : a.TailLE b) (k : b.TailLE c) : a.TailLE c :=
  fun _ ↦ le_trans (h _) (k _)
lemma TailLE.antisymm (h : a.TailLE b) (k : b.TailLE a) : a = b :=
  h.callLE.antisymm k.callLE

lemma TailLE.call_sub (h : a.TailLE b) (hst : s ≤ t) :
    a.call s - a.call t ≤ b.call s - b.call t := by
  rw [call, call, call, call, ← integral_sub (a.call_int _) (a.call_int _),
    ← integral_sub (b.call_int _) (b.call_int _)]
  refine h.integral_nonneg_test ?_ ?_
    ((a.call_int _).sub (a.call_int _)) ((b.call_int _).sub (b.call_int _))
  · intro x y hxy; grind
  · intro x; exact sub_nonneg.mpr (max_le_max (sub_le_sub_left hst x) le_rfl)

lemma tailLE_iff_call_sub : a.TailLE b ↔
    ∀ s t, s ≤ t → a.call s - a.call t ≤ b.call s - b.call t := by
  refine ⟨fun h _ _ ↦ h.call_sub, fun h t ↦ ?_⟩
  apply le_of_tendsto_of_tendsto (a.call_secant_left t) (b.call_secant_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (h _ _ (le_of_lt hs)) (sub_nonneg.mpr (le_of_lt hs))

lemma TailLE.add {c d : SLaw} (h : a.TailLE b) (k : c.TailLE d) :
    (a + c).TailLE (b + d) := by
  intro t
  simp only [μ_add, Measure.real, add_apply, ENNReal.toReal_add
    (measure_ne_top _ _) (measure_ne_top _ _)]
  exact add_le_add (h t) (k t)

lemma TailLE.smul (h : a.TailLE b) (c : ℝ≥0) : (c • a).TailLE (c • b) := by
  intro t
  simp only [μ_smul, measureReal_nnreal_smul_apply]
  exact mul_le_mul_of_nonneg_left (h t) c.coe_nonneg

lemma TailLE.mul_left (h : a.TailLE b) (c : SLaw) : (c * a).TailLE (c * b) := by
  rw [tailLE_iff_call_sub]
  intro s t hst
  rw [call_mul, call_mul, call_mul, call_mul,
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..),
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..)]
  exact integral_mono ((c.call_mul_int ..).sub (c.call_mul_int ..))
    ((c.call_mul_int ..).sub (c.call_mul_int ..))
    (fun _ ↦ h.call_sub (sub_le_sub_right hst _))

lemma TailLE.mul_right (h : a.TailLE b) (c : SLaw) : (a * c).TailLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left c
lemma TailLE.mul {c d : SLaw} (h : a.TailLE b) (k : c.TailLE d) :
    (a * c).TailLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)

variable (a b)
lemma real_mul {S : Set ℝ} (hS : MeasurableSet S) :
    (a * b).μ.real S = ∫ x, b.μ.real ((x + ·) ⁻¹' S) ∂a.μ := by
  classical
  have hi := (integrable_const (μ := (a * b).μ) (1 : ℝ)).indicator hS
  have H (x : ℝ) : (∫ y, S.indicator (fun _ ↦ (1 : ℝ)) (x + y) ∂b.μ) =
      b.μ.real ((x + ·) ⁻¹' S) := by
    simp only [show ∀ y, S.indicator (fun _ ↦ (1 : ℝ)) (x + y) =
        ((x + ·) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) y by simp [indicator_apply]]
    rw [integral_indicator_const _ (hS.preimage (by fun_prop)), smul_eq_mul, mul_one]
  have E := a.integral_mul_iter b hi
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one] at E
  simpa only [H] using E

lemma Ici_mul (t) : (a * b).μ.real (Ici t) = ∫ x, b.μ.real (Ici (t - x)) ∂a.μ := by
  rw [real_mul _ _ measurableSet_Ici]; simp
lemma Ioi_mul (t) : (a * b).μ.real (Ioi t) = ∫ x, b.μ.real (Ioi (t - x)) ∂a.μ := by
  rw [real_mul _ _ measurableSet_Ioi]; simp

lemma restrict_add (S) : (a + b).restrict S = a.restrict S + b.restrict S :=
  ext (Measure.restrict_add ..)

lemma restrict_eq_self {S} (h : ∀ᵐ x ∂a.μ, x ∈ S) : a.restrict S = a :=
  ext (Measure.restrict_eq_self_of_ae_mem h)

variable {a b}

lemma restrict_Ici_add (ha : a.Lower t)
    (hm : (a + b).μ.real (Ici t) ≤ a.mass) : (a + b).restrict (Ici t) = a := by
  rw [← mass_restrict, restrict_add, a.restrict_eq_self (S := Ici t) ha, mass_add] at hm
  have hz : b.restrict (Ici t) = 0 := (mass_eq_zero _).mp
    (le_antisymm (by linarith) (mass_nonneg _))
  rw [restrict_add, a.restrict_eq_self (S := Ici t) ha, hz, add_zero]

lemma restrict_Ioi_add (hb : b.Upper t)
    (hm : a.mass ≤ (a + b).μ.real (Ioi t)) : (a + b).restrict (Ioi t) = a := by
  have hz : b.restrict (Ioi t) = 0 := by rwa [← mass_eq_zero, mass_restrict, ← upper_iff_Ioi]
  rw [← mass_restrict, restrict_add, hz, add_zero] at hm
  rw [restrict_add, hz, add_zero]
  have e := a.restrict_add_compl (S := Ioi t) measurableSet_Ioi
  rw [← congrArg mass e, mass_add] at hm
  have hz' : a.restrict (Ioi t)ᶜ = 0 := (mass_eq_zero _).mp
    (le_antisymm (by linarith) (mass_nonneg _))
  rwa [hz', add_zero] at e

lemma Lower.mass_le_Ici_add (ha : a.Lower t) (b : SLaw) :
    a.mass ≤ (a + b).μ.real (Ici t) := by
  rw [← mass_restrict, restrict_add, a.restrict_eq_self (S := Ici t) ha, mass_add]
  exact le_add_of_nonneg_right (mass_nonneg _)

lemma Upper.Ioi_add_le_mass (hb : b.Upper t) (a : SLaw) :
    (a + b).μ.real (Ioi t) ≤ a.mass := by
  rw [← mass_restrict, restrict_add, mass_add, mass_restrict, mass_restrict,
    (b.upper_iff_Ioi _).mp hb, add_zero]
  exact a.measureReal_le_mass _

end Conjectures.Bsd.SeedC03.SLaw

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter

variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable {D E : Deg L ℝ} [MetricSpace L] [DistRank L] [IicComplete L]
variable {u v : L}

namespace FullOn
variable (h : D.FullOn u)
include h

theorem Ici (t) : D.slope.μ.real (Ici t) = len (D.hi t) :=
  tendsto_nhds_unique (D.slope.call_secant_left t)
    (by simp only [h.call]; exact h.H_secant_left t)

theorem Ioi (t) : D.slope.μ.real (Ioi t) = len (D.lo t) :=
  tendsto_nhds_unique (D.slope.call_secant_right t)
    (by simp only [h.call]; exact h.H_secant_right t)

theorem upper_iff_lo {t} : D.slope.Upper t ↔ D.lo t = ⊥ := by
  rw [SLaw.upper_iff, h.call, h.H_zero_iff]

theorem lower_iff_hi {t} : D.slope.Lower t ↔ D.hi t = u := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, h.H_eq_score_iff]

end FullOn

theorem Increment.tail {a b : ℝ} (i : D.Increment E a b)
    (h : D.FullOn u) (k : E.FullOn v) :
    (D.slope.shift a).TailLE E.slope ∧ E.slope.TailLE (D.slope.shift b) := by
  constructor
  · intro t; rw [SLaw.Ici_shift, h.Ici, k.Ici]
    exact len_mono (by simpa using (i.hi h.toGood k.toGood (t - a)).1)
  · intro t; rw [SLaw.Ici_shift, h.Ici, k.Ici]
    exact len_mono (by simpa using (i.hi h.toGood k.toGood (t - b)).2)

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {L : Type*} [ValLat L] {a b : L}

namespace Deg.Segment

scoped instance (priority := low) : ValLat (Icc a b) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := by
    rw [sub_add_sub_comm]
    change len (x.val ⊓ y.val) + len (x.val ⊔ y.val) - _ = _
    rw [len_val, ← sub_add_sub_comm]

lemma len_icc (x : Icc a b) : len x = len x.val - len a := rfl

scoped instance (priority := low) [Fact (a ≤ b)] : LenZero (Icc a b) :=
  ⟨sub_self _⟩

lemma gap_icc (x y : Icc a b) : gap x y = gap x.val y.val :=
  sub_sub_sub_cancel_right ..

scoped instance (priority := low) [PseudoMetricSpace L] [DistRank L] :
    DistRank (Icc a b) where
  eq x y := by rw [Subtype.dist_eq, DistRank.eq, d1, d1, gap_icc, gap_icc]

end Deg.Segment

namespace Deg
open scoped Segment

section
variable (D : Deg L ℝ) (a b : L)

abbrev seg : SLaw := (D.interval a b).slope

abbrev onSeg := D.restrict (· ∈ Icc a b)

lemma score_interval (t : ℝ) (x : Icc a b) :
    (D.interval a b).score t x = D.score t x - D.score t a := by
  simp only [score, deg_interval, Segment.len_icc]
  ring

end

structure Segment [OrderBot L] [TopologicalSpace L] (D : Deg L ℝ) (a b : L) : Prop where
  good : D.Good
  left : D.Reg a
  right : D.Reg b
  le : a ≤ b

variable [OrderBot L]
variable {D : Deg L ℝ} {c x u : L} {s t : ℝ}

section
variable [TopologicalSpace L]

lemma Good.segment (h : D.Good) (ha : D.Reg a) (hb : D.Reg b) (le : a ≤ b) :
    D.Segment a b := ⟨h, ha, hb, le⟩

lemma Good.left (h : D.Good) (ha : D.Reg a) : D.Segment ⊥ a := h.segment h.bot ha bot_le

lemma FullOn.right (h : D.FullOn u) (ha : D.Reg a) : D.Segment a u :=
  h.segment ha h.top (h.le ha)

lemma FullOn.whole (h : D.FullOn u) : D.Segment ⊥ u := h.left h.top

lemma FullOn.onSeg (h : D.FullOn u) : (D.onSeg ⊥ u).Same D where
  iff _ := ⟨And.left, fun hx => ⟨hx, bot_le, h.le hx⟩⟩
  eq _ := rfl

namespace Segment
variable (h : D.Segment a b)
include h

lemma trans (k : D.Segment b c) : D.Segment a c :=
  h.good.segment h.left k.right (h.le.trans k.le)

lemma pre (hx : (D.onSeg a b).Reg x) : D.Segment a x :=
  h.good.segment h.left hx.1 hx.2.1

lemma post (hx : (D.onSeg a b).Reg x) : D.Segment x b :=
  h.good.segment hx.1 h.right hx.2.2

lemma fact : Fact (a ≤ b) := ⟨h.le⟩

lemma full [Fact (a ≤ b)] : (D.interval a b).Full :=
  h.good.full_interval h.left h.right

lemma left' : (D.onSeg a b).Reg a := ⟨h.left, le_rfl, h.le⟩
lemma right' : (D.onSeg a b).Reg b := ⟨h.right, h.le, le_rfl⟩

lemma sortable : (D.onSeg a b).Sortable :=
  h.good.sortable.restrict_Icc ⟨_, h.left'⟩

lemma feasible : (D.onSeg a b).Feasible := h.sortable.toFeasible

lemma closedLaw [OrderClosedTopology L] : (D.onSeg a b).ClosedLaw :=
  h.good.closedLaw.restrict_Icc ⟨_, h.left'⟩

variable [LenZero L]

lemma score_le (hx : (D.onSeg a b).Reg x) (t) :
    D.score t x ≤ (D.onSeg a b).H t := h.feasible.score_le_H t hx

lemma H_le_iff {z} : (D.onSeg a b).H t ≤ z ↔
    ∀ x, (D.onSeg a b).Reg x → D.score t x ≤ z := h.feasible.H_le_iff

lemma H_interval (t) :
    (D.interval a b).H t = (D.onSeg a b).H t - D.score t a := by
  have := h.fact
  apply le_antisymm
  · rw [h.full.H_le_iff]
    intro x hx
    rw [score_interval]
    exact sub_le_sub (h.score_le ⟨hx, x.prop⟩ t) le_rfl
  · rw [sub_le_iff_le_add, h.H_le_iff]
    intro x hx
    rw [← sub_le_iff_le_add, ← score_interval D a b t ⟨x,hx.2⟩]
    exact h.full.score_le_H t hx.1

lemma opt_interval (x : Icc a b) :
    (D.interval a b).Opt t x ↔ (D.onSeg a b).Opt t x := by
  rw [Opt, Opt, reg_interval, h.H_interval, score_interval, sub_left_inj]
  simp only [onSeg, reg_restrict, x.prop, and_true]
  rfl

lemma opt_of_subset {a' b' : L} (k : D.Segment a' b') (l : a' ≤ a) (r : b ≤ b')
    (o : (D.onSeg a' b').Opt t x) (hx : x ∈ Icc a b) : (D.onSeg a b).Opt t x := by
  rw [h.feasible.opt_iff]
  rw [k.feasible.opt_iff] at o
  exact ⟨⟨o.1.1, hx⟩, fun y hy => o.2 y ⟨hy.1, l.trans hy.2.1, hy.2.2.trans r⟩⟩

lemma opt (o : D.Opt t x) (hx : x ∈ Icc a b) : (D.onSeg a b).Opt t x := by
  rw [h.feasible.opt_iff]
  rw [h.good.opt_iff] at o
  exact ⟨⟨o.1, hx⟩, fun y hy => o.2 y hy.1⟩

variable (k : D.Segment b c)
include k

lemma H_le (t) :
    (D.onSeg a c).H t ≤ (D.onSeg a b).H t + (D.onSeg b c).H t - D.score t b := by
  rw [(h.trans k).H_le_iff]
  rintro x ⟨hx, l, r⟩
  rw [le_sub_iff_add_le]
  have w := h.good.score_supermod hx h.right t
  rw [add_comm _ (D.score t (x ⊓ b))] at w
  exact w.trans
    (add_le_add
      (h.score_le ⟨h.good.inf hx h.right, le_inf l h.le, inf_le_right⟩ _)
      (k.score_le ⟨h.good.sup hx h.right, le_sup_right, sup_le r k.le⟩ _))

lemma H_mono_left (t) : (D.onSeg a b).H t ≤ (D.onSeg a c).H t := by
  rw [h.H_le_iff]
  rintro x ⟨hx, l, r⟩
  exact (h.trans k).score_le ⟨hx, l, r.trans k.le⟩ _

lemma H_mono_right (t) : (D.onSeg b c).H t ≤ (D.onSeg a c).H t := by
  rw [k.H_le_iff]
  rintro x ⟨hx, l, r⟩
  exact (h.trans k).score_le ⟨hx, h.le.trans l, r⟩ _

lemma opt_split : (D.onSeg a c).Opt t b ↔
    (D.onSeg a b).Opt t b ∧ (D.onSeg b c).Opt t b := by
  refine ⟨fun o => ⟨h.opt_of_subset (h.trans k) le_rfl k.le o h.right'.2,
    k.opt_of_subset (h.trans k) h.le le_rfl o k.left'.2⟩, ?_⟩
  rintro ⟨⟨-,hl⟩,⟨-,hr⟩⟩
  change D.score _ _ = _ at hl hr
  have x : (D.onSeg a c).Reg b := ⟨h.right, h.le, k.le⟩
  refine ⟨x, ((h.trans k).score_le x t).antisymm ((h.H_le k t).trans ?_)⟩
  rw [← hl, ← hr, add_sub_cancel_right]

end Segment

lemma FullOn.seg [LenZero L] (h : D.FullOn u) : D.seg ⊥ u = D.slope :=
  slope_congr fun t => by
    rw [h.whole.H_interval, h.onSeg.H]
    simp [score, h.deg_bot, LenZero.len_bot]

end

variable [LenZero L] [PseudoMetricSpace L] [DistRank L]

namespace Segment
variable (h : D.Segment a b)
include h

omit [LenZero L] in
lemma mass : (D.seg a b).mass = len b - len a :=
  have := h.fact
  h.full.mass

omit [LenZero L] in
lemma moment : (D.seg a b).moment = D.deg b - D.deg a :=
  have := h.fact
  h.full.moment

lemma call (t) : (D.seg a b).call t = (D.onSeg a b).H t - D.score t a := by
  have := h.fact
  rw [seg, h.full.call, h.H_interval]

lemma put (t) : (D.seg a b).put t = (D.onSeg a b).H t - D.score t b := by
  have := h.fact
  rw [seg, h.full.put, h.H_interval, score_interval, sub_sub_sub_cancel_right]
  rfl

lemma upper : (D.seg a b).Upper t ↔ (D.onSeg a b).Opt t a := by
  rw [SLaw.upper_iff, h.call, sub_eq_zero, eq_comm, Opt, and_iff_right h.left']
  rfl

lemma lower : (D.seg a b).Lower t ↔ (D.onSeg a b).Opt t b := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, eq_comm, Opt, and_iff_right h.right']
  rfl

lemma upper_iff : (D.seg a b).Upper t ↔
    ∀ x, D.Reg x → x ∈ Icc a b → D.score t x ≤ D.score t a := by
  rw [h.upper, h.feasible.opt_iff, and_iff_right h.left']
  simp only [onSeg, reg_restrict, and_imp]
  rfl

lemma lower_iff : (D.seg a b).Lower t ↔
    ∀ x, D.Reg x → x ∈ Icc a b → D.score t x ≤ D.score t b := by
  rw [h.lower, h.feasible.opt_iff, and_iff_right h.right']
  simp only [onSeg, reg_restrict, and_imp]
  rfl

lemma lower_of_opt (o : D.Opt t b) : (D.seg a b).Lower t :=
  h.lower.mpr (h.opt o h.right'.2)

lemma upper_of_opt (o : D.Opt t a) : (D.seg a b).Upper t :=
  h.upper.mpr (h.opt o h.left'.2)

variable (k : D.Segment b c)
include k

lemma call_subadd (t) :
    (D.seg a c).call t ≤ (D.seg a b).call t + (D.seg b c).call t := by
  rw [(h.trans k).call, h.call, k.call]
  linarith [h.H_le k t]

lemma put_subadd (t) :
    (D.seg a c).put t ≤ (D.seg a b).put t + (D.seg b c).put t := by
  rw [(h.trans k).put, h.put, k.put]
  linarith [h.H_le k t]

lemma call_mono (t) : (D.seg a b).call t ≤ (D.seg a c).call t := by
  rw [h.call, (h.trans k).call]
  exact sub_le_sub (h.H_mono_left k t) le_rfl

lemma put_mono (t) : (D.seg b c).put t ≤ (D.seg a c).put t := by
  rw [k.put, (h.trans k).put]
  exact sub_le_sub (h.H_mono_right k t) le_rfl

lemma opt_iff : (D.onSeg a c).Opt t b ↔
    (D.seg a b).Lower t ∧ (D.seg b c).Upper t := by
  rw [h.opt_split k, h.lower, k.upper]

lemma H_add (o : (D.onSeg a c).Opt s b) (t) :
    (D.onSeg a c).H t = (D.onSeg a b).H t + (D.onSeg b c).H t - D.score t b := by
  apply (h.H_le k t).antisymm
  obtain ⟨l,r⟩ := (h.opt_iff k).mp o
  rcases le_total s t with st|ts
  · have z := (r.mono st).call
    rw [k.call] at z
    linarith [h.H_mono_left k t]
  · have z := (l.mono ts).put
    rw [h.put] at z
    linarith [h.H_mono_right k t]

lemma add (o : (D.onSeg a c).Opt t b) :
    D.seg a c = D.seg a b + D.seg b c := by
  refine SLaw.call_ext fun s => ?_
  rw [SLaw.call_add, (h.trans k).call, h.H_add k o, h.call, k.call]
  ring

lemma add_of_opt (o : D.Opt t b) : D.seg a c = D.seg a b + D.seg b c :=
  h.add k ((h.trans k).opt o ⟨h.le,k.le⟩)

end Segment

omit [LenZero L] in
lemma Good.seg_self (h : D.Good) (ha : D.Reg a) : D.seg a a = 0 := by
  rw [← SLaw.mass_eq_zero, (h.segment ha ha le_rfl).mass, sub_self]

lemma FullOn.split_iff (h : D.FullOn u) (hx : D.Reg x) :
    D.Opt t x ↔ (D.seg ⊥ x).Lower t ∧ (D.seg x u).Upper t := by
  rw [← (h.left hx).opt_iff (h.right hx), h.onSeg.opt]

lemma FullOn.split (h : D.FullOn u) (hx : D.Opt t x) :
    D.slope = D.seg ⊥ x + D.seg x u :=
  h.seg.symm.trans ((h.left hx.1).add_of_opt (h.right hx.1) hx)

end Deg
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology --- -/
namespace Conjectures.Bsd.SeedC03.SLaw
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι : Type*} {l : Filter ι} {f : ι → SLaw} {a b}
open Topology

lemma tendsto_iff : Tendsto f l (𝓝 a) ↔
    (∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t))) ∧
    (∀ t, Tendsto (fun i ↦ (f i).put t) l (𝓝 (a.put t))) := by
  have he : IsInducing (fun a : SLaw ↦ (a.call, a.put)) := ⟨rfl⟩
  rw [he.tendsto_nhds_iff]
  exact ⟨fun h ↦ ⟨tendsto_pi_nhds.mp (h.fst_nhds : _), tendsto_pi_nhds.mp (h.snd_nhds : _)⟩,
    fun h ↦ (tendsto_pi_nhds.mpr h.1).prodMk_nhds (tendsto_pi_nhds.mpr h.2)⟩

lemma slCall (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t)) :=
  (tendsto_iff.mp h).1 t
lemma slPut (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).put t) l (𝓝 (a.put t)) :=
  (tendsto_iff.mp h).2 t
lemma slDev (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).dev t) l (𝓝 (a.dev t)) := by
  simpa only [call_add_put] using (slCall h t).add (slPut h t)

lemma slMoment (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).moment) l (𝓝 a.moment) := by
  simpa only [← moment_eq] using (slCall h 0).sub (slPut h 0)

lemma slMass (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass) := by
  simpa only [parity, mul_one, sub_sub_cancel] using (slMoment h).sub ((slCall h 1).sub (slPut h 1))

lemma tendsto_of_call (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass))
    (hM : Tendsto (fun i ↦ (f i).moment) l (𝓝 a.moment))
    (hc : ∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t))) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_iff.mpr ⟨hc, fun t ↦ ?_⟩
  simp only [put_eq]
  exact (hc t).sub (hM.sub (hm.mul_const t))

lemma continuous_mass : Continuous mass :=
  continuous_iff_continuousAt.mpr fun _ ↦ slMass tendsto_id
lemma continuous_moment : Continuous moment :=
  continuous_iff_continuousAt.mpr fun _ ↦ slMoment tendsto_id

lemma slCall₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).call (g i)) l (𝓝 (a.call t)) := by
  apply (slCall h t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).call_lip t (g i)) ?_
  simpa using (slMass h).mul ((tendsto_const_nhds (x := t)).sub hg).abs

lemma continuous_call (t) : Continuous (fun a : SLaw ↦ a.call t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ slCall tendsto_id t

lemma continuous_call₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).call (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ slCall₂ (hf.tendsto x) (hg.tendsto x)

lemma slPut₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).put (g i)) l (𝓝 (a.put t)) := by
  apply (slPut h t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).put_lip t (g i)) ?_
  simpa using (slMass h).mul ((tendsto_const_nhds (x := t)).sub hg).abs

lemma continuous_put (t) : Continuous (fun a : SLaw ↦ a.put t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ slPut tendsto_id t

lemma continuous_put₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).put (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ slPut₂ (hf.tendsto x) (hg.tendsto x)

lemma slDev₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).dev (g i)) l (𝓝 (a.dev t)) := by
  apply (slDev h t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).dev_lip t (g i)) ?_
  simpa using (slMass h).mul ((tendsto_const_nhds (x := t)).sub hg).abs

lemma continuous_dev (t) : Continuous (fun a : SLaw ↦ a.dev t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ slDev tendsto_id t

lemma continuous_dev₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).dev (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ slDev₂ (hf.tendsto x) (hg.tendsto x)

lemma tendsto_of_dense_antitone {g : ι → ℝ → ℝ} {G : ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ i, Antitone (g i)) (hs : Dense s)
    (ht : ContinuousAt G t)
    (h : ∀ r ∈ s, Tendsto (fun i ↦ g i r) l (𝓝 (G r))) :
    Tendsto (fun i ↦ g i t) l (𝓝 (G t)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨U,hU,ho,htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_gt_nhds hb))
    obtain ⟨x,hxS,hxU,hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Ioi (a := t)))
      (((frequently_gt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2,hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_gt_nhds (hU hxU))] with i hi
    exact hi.trans_le (hg i (le_of_lt hx))
  · intro b hb
    obtain ⟨U,hU,ho,htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_lt_nhds hb))
    obtain ⟨x,hxS,hxU,hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Iio (a := t)))
      (((frequently_lt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2,hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_lt_nhds (hU hxU))] with i hi
    exact (hg i (le_of_lt hx)).trans_lt hi

lemma tendsto_call_of_dense {s : Set ℝ} (hs : Dense s)
    (h : ∀ r ∈ s, Tendsto (fun i ↦ (f i).call r) l (𝓝 (a.call r))) (t) :
    Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t)) :=
  tendsto_of_dense_antitone (fun i ↦ (f i).call_antitone) hs a.call_continuous.continuousAt h

lemma tendsto_of_dense {s : Set ℝ} (hs : Dense s)
    (hc : ∀ r ∈ s, Tendsto (fun i ↦ (f i).call r) l (𝓝 (a.call r)))
    (hp : ∀ r ∈ s, Tendsto (fun i ↦ (f i).put r) l (𝓝 (a.put r))) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_iff.mpr ⟨tendsto_call_of_dense hs hc, fun t ↦ ?_⟩
  have H := tendsto_of_dense_antitone (g := fun i x ↦ -(f i).put x) (G := fun x ↦ -a.put x)
    (fun i _ _ h ↦ neg_le_neg ((f i).put_monotone h)) hs
    (a.put_continuous.neg.continuousAt (x := t)) (fun r hr ↦ (hp r hr).neg)
  simpa using H.neg

lemma isEmbedding_rat :
    IsEmbedding (fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)) := by
  let F := fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)
  change IsEmbedding F
  constructor
  · rw [isInducing_iff_nhds]
    intro a
    apply le_antisymm
    · exact map_le_iff_le_comap.mp (show Tendsto F (𝓝 a) _ from
        tendsto_pi_nhds.mpr fun q ↦ (slCall tendsto_id q).prodMk_nhds (slPut tendsto_id q))
    · rw [← tendsto_id']
      have h : Tendsto F (comap F (𝓝 (F a))) (𝓝 (F a)) := tendsto_comap
      apply tendsto_of_dense Rat.denseRange_cast
      · rintro _ ⟨q,rfl⟩; exact ((tendsto_pi_nhds.mp h q).fst_nhds : _)
      · rintro _ ⟨q,rfl⟩; exact ((tendsto_pi_nhds.mp h q).snd_nhds : _)
  · intro a b h
    apply call_ext
    exact congrFun (Rat.denseRange_cast.equalizer a.call_continuous b.call_continuous
      (funext (fun q ↦ congrArg Prod.fst (congrFun h q))))

instance : SecondCountableTopology SLaw := isEmbedding_rat.secondCountableTopology
instance : TopologicalSpace.MetrizableSpace SLaw := isEmbedding_rat.metrizableSpace

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → SLaw} :
    Continuous f ↔ (∀ t, Continuous (fun x ↦ (f x).call t)) ∧
      (∀ t, Continuous (fun x ↦ (f x).put t)) :=
  ⟨fun h ↦ ⟨fun _ ↦ (continuous_call _).comp h, fun _ ↦ (continuous_put _).comp h⟩,
    fun h ↦ continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff.mpr
      ⟨fun t ↦ (h.1 t).tendsto x, fun t ↦ (h.2 t).tendsto x⟩⟩

instance : ContinuousAdd SLaw where
  continuous_add := by
    rw [continuous_iff]
    simp only [call_add, put_add]
    exact ⟨fun t => ((continuous_call t).comp continuous_fst).add ((continuous_call t).comp continuous_snd),
      fun t => ((continuous_put t).comp continuous_fst).add ((continuous_put t).comp continuous_snd)⟩

instance : ContinuousSMul ℝ≥0 SLaw where
  continuous_smul := by
    rw [continuous_iff]
    simp only [call_smul, put_smul]
    exact ⟨fun t => (NNReal.continuous_coe.comp continuous_fst).mul ((continuous_call t).comp continuous_snd),
      fun t => (NNReal.continuous_coe.comp continuous_fst).mul ((continuous_put t).comp continuous_snd)⟩

lemma continuous_dirac : Continuous dirac := by
  rw [continuous_iff]
  simp only [call_dirac, put_dirac]
  exact ⟨fun t => (continuous_id.sub continuous_const).max continuous_const,
    fun t => (continuous_const.sub continuous_id).max continuous_const⟩

lemma continuous_reflect : Continuous reflect := by
  rw [continuous_iff]
  simp only [call_reflect, put_reflect]
  exact ⟨fun _ ↦ continuous_put _, fun _ ↦ continuous_call _⟩

lemma continuous_shift {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).shift (g x)) := by
  rw [continuous_iff]
  simp only [call_shift, put_shift]
  exact ⟨fun t => continuous_call₂ hf (continuous_const.sub hg), fun t => continuous_put₂ hf (continuous_const.sub hg)⟩

lemma continuous_scale {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).scale (g x)) :=
  (continuous_real_toNNReal.comp hg).smul hf

lemma slShift (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) : Tendsto (fun i ↦ (f i).shift (g i)) l (𝓝 (a.shift t)) := by
  rw [tendsto_iff]
  simp only [call_shift, put_shift]
  exact ⟨fun s ↦ slCall₂ h (tendsto_const_nhds.sub hg), fun s ↦ slPut₂ h (tendsto_const_nhds.sub hg)⟩
lemma slScale (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) : Tendsto (fun i ↦ (f i).scale (g i)) l (𝓝 (a.scale t)) := by
  have ht : Tendsto (fun i ↦ (g i).toNNReal) l (𝓝 t.toNNReal) :=
    (continuous_real_toNNReal.tendsto t).comp hg
  exact ht.smul h
lemma slNormalize (h : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun i ↦ (f i).normalize) l (𝓝 a.normalize) :=
  slScale h ((slMass h).inv₀ (a.mass_pos.mpr ha).ne')

section
variable {X : Type*} [TopologicalSpace X] {f g : X → SLaw} {u : X → ℝ}

lemma isClosed_upper (hf : Continuous f) (hu : Continuous u) :
    IsClosed {x | (f x).Upper (u x)} := by
  simp only [upper_iff]; exact isClosed_eq (continuous_call₂ hf hu) continuous_const
lemma isClosed_lower (hf : Continuous f) (hu : Continuous u) :
    IsClosed {x | (f x).Lower (u x)} := by
  simp only [lower_iff]; exact isClosed_eq (continuous_put₂ hf hu) continuous_const

lemma isClosed_callLE (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | (f x).CallLE (g x)} := by
  simp only [CallLE, ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le ((continuous_call t).comp hf)
    ((continuous_call t).comp hg)

lemma isClosed_putLE (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | (f x).PutLE (g x)} := by
  simp only [PutLE, ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le ((continuous_put t).comp hf)
    ((continuous_put t).comp hg)

lemma isClosed_tailLE (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | (f x).TailLE (g x)} := by
  simp only [tailLE_iff_call_sub, ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (((continuous_call _).comp hf).sub ((continuous_call _).comp hf)) (((continuous_call _).comp hg).sub ((continuous_call _).comp hg))
end

section
variable [l.NeBot] {g : ι → SLaw} {u : ι → ℝ}

lemma upper_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto u l (𝓝 t))
    (h : ∀ᶠ i in l, (f i).Upper (u i)) : a.Upper t :=
  (isClosed_upper continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma lower_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto u l (𝓝 t))
    (h : ∀ᶠ i in l, (f i).Lower (u i)) : a.Lower t :=
  (isClosed_lower continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma tailLE_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, (f i).TailLE (g i)) : a.TailLE b :=
  (isClosed_tailLE continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma callLE_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, (f i).CallLE (g i)) : a.CallLE b :=
  (isClosed_callLE continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma putLE_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, (f i).PutLE (g i)) : a.PutLE b :=
  (isClosed_putLE continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h
end

lemma eventually_Ici_lt (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) {r : ℝ} (hr : a.μ.real (Ici t) < r) :
    ∀ᶠ i in l, (f i).μ.real (Ici (g i)) < r := by
  obtain ⟨s, hsr, hst⟩ := (((a.call_secant_left t).eventually (eventually_lt_nhds hr)).and
    (eventually_mem_nhdsWithin)).exists
  have hst' : s < t := hst
  have hsec := ((slCall h s).sub (slCall₂ h hg)).div (hg.sub_const s) (sub_pos.mpr hst').ne'
  filter_upwards [hsec.eventually (eventually_lt_nhds hsr),
    hg.eventually (eventually_gt_nhds hst')] with i hi hi'
  exact ((f i).call_secant hi').1.trans_lt hi

lemma eventually_lt_Ioi (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) {r : ℝ} (hr : r < a.μ.real (Ioi t)) :
    ∀ᶠ i in l, r < (f i).μ.real (Ioi (g i)) := by
  obtain ⟨s, hsr, hts⟩ := (((a.call_secant_right t).eventually (eventually_gt_nhds hr)).and
    (eventually_mem_nhdsWithin)).exists
  have hts' : t < s := hts
  have hsec := ((slCall₂ h hg).sub (slCall h s)).div (hg.const_sub s) (sub_pos.mpr hts').ne'
  filter_upwards [hsec.eventually (eventually_gt_nhds hsr),
    hg.eventually (eventually_lt_nhds hts')] with i hi hi'
  exact hi.trans_le ((f i).call_secant hi').2

lemma tendsto_Ici (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).μ.real (Ici (g i))) l (𝓝 (a.μ.real (Ici t))) := by
  refine tendsto_order.mpr ⟨fun r hr ↦ ?_, fun _ ↦ eventually_Ici_lt h hg⟩
  rw [(a.Ici_eq_Ioi_iff _).mpr ht] at hr
  filter_upwards [eventually_lt_Ioi h hg hr] with i hi
  exact hi.trans_le ((f i).Ioi_le_Ici _)

lemma tendsto_Ioi (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).μ.real (Ioi (g i))) l (𝓝 (a.μ.real (Ioi t))) := by
  refine tendsto_order.mpr ⟨fun _ ↦ eventually_lt_Ioi h hg, fun r hr ↦ ?_⟩
  rw [← (a.Ici_eq_Ioi_iff _).mpr ht] at hr
  filter_upwards [eventually_Ici_lt h hg hr] with i hi
  exact ((f i).Ioi_le_Ici _).trans_lt hi

 

lemma call_restrict_Ici (a : SLaw) (t s : ℝ) :
    (a.restrict (Ici t)).call s = a.call (max s t) + a.μ.real (Ici t) * max (t - s) 0 := by
  rw [call, μ_restrict, ← integral_indicator measurableSet_Ici,
    call, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici,
    ← integral_add (a.call_int _) ((integrable_const _).indicator measurableSet_Ici)]
  congr 1; funext; simp [indicator_apply]; grind

lemma moment_restrict_Ici (a : SLaw) (t : ℝ) :
    (a.restrict (Ici t)).moment = a.call t + a.μ.real (Ici t) * t := by
  have := (a.restrict (Ici t)).parity t
  rw [(a.lower_restrict_Ici t).put, call_restrict_Ici, mass_restrict] at this
  simp only [max_self, sub_self, mul_zero, add_zero, sub_zero] at this
  linarith

lemma tendsto_restrict_Ici (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Ici (g i))) l (𝓝 (a.restrict (Ici t))) := by
  have hm := tendsto_Ici h hg ht
  apply tendsto_of_call
  · simpa only [mass_restrict]
  · simp only [moment_restrict_Ici]
    exact (slCall₂ h hg).add (hm.mul hg)
  · intro s
    simp only [call_restrict_Ici]
    exact (slCall₂ h (tendsto_const_nhds.max hg)).add
      (hm.mul ((hg.sub_const s).max tendsto_const_nhds))

lemma call_restrict_Ioi (a : SLaw) (t s : ℝ) :
    (a.restrict (Ioi t)).call s = a.call (max s t) + a.μ.real (Ioi t) * max (t - s) 0 := by
  rw [call, μ_restrict, ← integral_indicator measurableSet_Ioi,
    call, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi,
    ← integral_add (a.call_int _) ((integrable_const _).indicator measurableSet_Ioi)]
  congr 1; funext; simp [indicator_apply]; grind

lemma moment_restrict_Ioi (a : SLaw) (t : ℝ) :
    (a.restrict (Ioi t)).moment = a.call t + a.μ.real (Ioi t) * t := by
  have := (a.restrict (Ioi t)).parity t
  rw [(show (a.restrict (Ioi t)).Lower t from
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ hx ↦ le_of_lt hx)).put, call_restrict_Ioi, mass_restrict] at this
  simp only [max_self, sub_self, mul_zero, add_zero, sub_zero] at this
  linarith

lemma tendsto_restrict_Ioi (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Ioi (g i))) l (𝓝 (a.restrict (Ioi t))) := by
  have hm := tendsto_Ioi h hg ht
  apply tendsto_of_call
  · simpa only [mass_restrict]
  · simp only [moment_restrict_Ioi]
    exact (slCall₂ h hg).add (hm.mul hg)
  · intro s
    simp only [call_restrict_Ioi]
    exact (slCall₂ h (tendsto_const_nhds.max hg)).add
      (hm.mul ((hg.sub_const s).max tendsto_const_nhds))

lemma tendsto_add_cancel_left {g : ι → SLaw} (h : Tendsto f l (𝓝 a))
    (h' : Tendsto (fun i ↦ f i + g i) l (𝓝 (a + b))) : Tendsto g l (𝓝 b) := by
  rw [tendsto_iff]
  constructor
  · intro t; simpa using (slCall h' t).sub (slCall h t)
  · intro t; simpa using (slPut h' t).sub (slPut h t)

lemma tendsto_restrict_compl {S : ι → Set ℝ} {s : Set ℝ}
    (h : Tendsto f l (𝓝 a)) (hS : ∀ i, MeasurableSet (S i)) (hs : MeasurableSet s)
    (h' : Tendsto (fun i ↦ (f i).restrict (S i)) l (𝓝 (a.restrict s))) :
    Tendsto (fun i ↦ (f i).restrict (S i)ᶜ) l (𝓝 (a.restrict sᶜ)) :=
  tendsto_add_cancel_left h' (by
    simpa only [restrict_add_compl _ (hS _), restrict_add_compl _ hs])

lemma tendsto_restrict_Iic (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Iic (g i))) l (𝓝 (a.restrict (Iic t))) := by
  simpa using tendsto_restrict_compl h (fun _ ↦ measurableSet_Ioi) measurableSet_Ioi
    (tendsto_restrict_Ioi h hg ht)

lemma tendsto_restrict_Iio (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Iio (g i))) l (𝓝 (a.restrict (Iio t))) := by
  simpa using tendsto_restrict_compl h (fun _ ↦ measurableSet_Ici) measurableSet_Ici
    (tendsto_restrict_Ici h hg ht)

lemma call_error (a : SLaw) (s t) :
    |a.call s - a.mass * max (t - s) 0| ≤ a.dev t := by
  rw [call, mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub (a.call_int _) (integrable_const _), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm ..).trans
  refine integral_mono ((a.call_int _).sub (integrable_const _)).norm (a.dev_int _) ?_
  intro x
  simp only [Real.norm_eq_abs]
  exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])

lemma tendsto_dirac_scale {m : ℝ} (hm : 0 ≤ m)
    (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 m))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 ((dirac t).scale m)) := by
  apply tendsto_of_call
  · simpa [mass_scale _ hm]
  · rw [moment_scale _ hm, moment_dirac]
    apply (h.mul_const t).congr_dist
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hd
    intro i
    rw [dist_comm, Real.dist_eq]
    exact (f i).le_dev t
  · intro s
    rw [call_scale _ hm, call_dirac]
    apply (h.mul_const _).congr_dist
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hd
    intro i
    rw [dist_comm, Real.dist_eq]
    exact (f i).call_error s t

lemma tendsto_zero (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 0))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by simpa [scale] using tendsto_dirac_scale le_rfl h hd

lemma tendsto_dirac (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 1))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 (dirac t)) := by simpa [scale] using tendsto_dirac_scale zero_le_one h hd

end Conjectures.Bsd.SeedC03.SLaw

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawWasserstein --- -/
namespace Conjectures.Bsd.SeedC03.SLaw
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι : Type*} {l : Filter ι} {f : ι → SLaw}

 
def qdist : ℝ := ∫ r, |a.quant r - b.quant r|

lemma qdist_nonneg : 0 ≤ a.qdist b := integral_nonneg (fun _ ↦ abs_nonneg _)
lemma qdist_comm : a.qdist b = b.qdist a := by
  unfold qdist; congr 1; funext; exact abs_sub_comm ..
@[simp] lemma qdist_self : a.qdist a = 0 := by simp [qdist]

lemma qdist_int : Integrable (fun r ↦ |a.quant r - b.quant r|) volume :=
  (a.quant_int.sub b.quant_int).abs

lemma qdist_triangle (c : SLaw) : a.qdist c ≤ a.qdist b + b.qdist c := by
  rw [qdist, qdist, qdist, ← integral_add (a.qdist_int b) (b.qdist_int c)]
  exact integral_mono (a.qdist_int c) ((a.qdist_int b).add (b.qdist_int c))
    (fun r ↦ abs_sub_le _ (b.quant r) _)

lemma qdist_four (c d : SLaw) : |a.qdist b - c.qdist d| ≤ a.qdist c + b.qdist d := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [a.qdist_triangle c b, c.qdist_triangle d b, b.qdist_comm d]
  · linarith [c.qdist_triangle a d, a.qdist_triangle b d, c.qdist_comm a]

lemma TailLE.qdist {a b : SLaw} (h : a.TailLE b) (hm : a.mass = b.mass) :
    a.qdist b = b.moment - a.moment := by
  rw [SLaw.qdist, ← a.integral_quant_eq, ← b.integral_quant_eq,
    ← integral_sub b.quant_int a.quant_int]
  congr 1; funext r
  rw [abs_sub_comm]
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact abs_of_nonneg (sub_nonneg.mpr (h.quant hr))
  · rw [a.quant_of_notMem hr, b.quant_of_notMem (hm ▸ hr), sub_self, abs_zero]

lemma moment_qdist : |a.moment - b.moment| ≤ a.qdist b := by
  rw [← a.integral_quant_eq, ← b.integral_quant_eq, ← integral_sub a.quant_int b.quant_int]
  exact abs_integral_le_integral_abs

lemma integral_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    (∫ r, φ (a.quant r) - φ 0) = (∫ x, φ x ∂a.μ) - a.mass * φ 0 := by
  rw [mass, ← smul_eq_mul, ← integral_const, ← integral_sub hφ (integrable_const _)]
  exact a.integral_quant_full (f := fun x ↦ φ x - φ 0) (hφ.sub (integrable_const _)) (by simp)

lemma integrable_quant_full {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) (h0 : φ 0 = 0) :
    Integrable (fun r ↦ φ (a.quant r)) volume := by
  have h := (integrable_indicator_iff measurableSet_Ioo).mpr (a.integrable_quant hφ)
  refine h.congr (.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact indicator_of_mem hr _
  · dsimp only
    rw [indicator_of_notMem hr, a.quant_of_notMem hr, h0]

lemma integrable_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    Integrable (fun r ↦ φ (a.quant r) - φ 0) volume :=
  a.integrable_quant_full (φ := fun x ↦ φ x - φ 0) (hφ.sub (integrable_const _)) (by simp)

lemma lipschitz_qdist_center {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |((∫ x, φ x ∂a.μ) - a.mass * φ 0) - ((∫ x, φ x ∂b.μ) - b.mass * φ 0)| ≤ K * a.qdist b := by
  rw [← a.integral_quant_center ha, ← b.integral_quant_center hb,
    ← integral_sub (a.integrable_quant_center ha) (b.integrable_quant_center hb),
    qdist, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono ((a.integrable_quant_center ha).sub (b.integrable_quant_center hb)).abs
    ((a.qdist_int b).const_mul K) ?_
  intro r; simpa using h (a.quant r) (b.quant r)

lemma lipschitz_qdist {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |(∫ x, φ x ∂a.μ) - (∫ x, φ x ∂b.μ)| ≤
      K * a.qdist b + |a.mass - b.mass| * |φ 0| := by
  rw [← abs_mul]
  apply (abs_sub_le _ ((∫ x, φ x ∂b.μ) + (a.mass - b.mass) * φ 0) _).trans
  rw [add_sub_cancel_left]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (congrArg abs (by ring))) (a.lipschitz_qdist_center b h ha hb)

lemma call_qdist (t) :
    |a.call t - b.call t| ≤ a.qdist b + |a.mass - b.mass| * max (-t) 0 := by
  have h : ∀ x y, |max (x - t) 0 - max (y - t) 0| ≤ 1 * |x - y| := by
    intro x y; rw [one_mul]
    exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])
  simpa only [call, one_mul, zero_sub, abs_of_nonneg (le_max_right (-t) 0)]
    using a.lipschitz_qdist b h (a.call_int t) (b.call_int t)

lemma call_mul_qdist (c : SLaw) (t) :
    |(a * c).call t - (b * c).call t| ≤ c.mass * a.qdist b + |a.mass - b.mass| * c.call t := by
  rw [call_mul, call_mul]
  have h : ∀ x y, |c.call (t - x) - c.call (t - y)| ≤ c.mass * |x - y| := by
    intro x y; exact (c.call_lip _ _).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
  simpa only [sub_zero, abs_of_nonneg (c.call_nonneg t)]
    using a.lipschitz_qdist b h (a.call_mul_int c t) (b.call_mul_int c t)

variable {a b}

lemma quant_tendsto (h : Tendsto f l (𝓝 a)) {r : ℝ}
    (hr : r ≠ a.mass) (hrq : ∀ q : ℚ, r ≠ a.μ.real (Ici (q : ℝ))) :
    Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  rcases le_or_gt r 0 with hr0|hr0
  · apply tendsto_const_nhds.congr
    intro i
    exact (a.quant_of_notMem (fun he ↦ hr0.not_gt he.1)).trans
      ((f i).quant_of_notMem (fun he ↦ hr0.not_gt he.1)).symm
  rcases hr.lt_or_gt with hr'|hr'
  · have hra : r ∈ Ioo 0 a.mass := ⟨hr0,hr'⟩
    have hrf : ∀ᶠ i in l, r ∈ Ioo 0 (f i).mass := by
      filter_upwards [(slMass h).eventually (eventually_gt_nhds hr')] with i hi
      exact ⟨hr0,hi⟩
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx
      have hlt := ((a.le_quant_iff hra).mp hq.le).lt_of_ne (hrq q)
      obtain ⟨y,hxy,hyq⟩ := exists_between hxq
      have hy := hlt.trans_le (a.Ici_le_Ioi hyq)
      filter_upwards [hrf, eventually_lt_Ioi h tendsto_const_nhds hy] with i hi hi'
      exact hxy.trans_le (((f i).le_quant_iff hi).mpr (hi'.le.trans ((f i).Ioi_le_Ici _)))
    · intro x hx
      have hx' := (a.quant_lt_iff hra).mp hx
      filter_upwards [hrf, eventually_Ici_lt h tendsto_const_nhds hx'] with i hi hi'
      exact ((f i).quant_lt_iff hi).mpr hi'
  · apply tendsto_const_nhds.congr'
    filter_upwards [(slMass h).eventually (eventually_lt_nhds hr')] with i hi
    exact (a.quant_of_notMem (fun he ↦ hr'.not_gt he.2)).trans
      ((f i).quant_of_notMem (fun he ↦ hi.not_gt he.2)).symm

lemma ae_quant_tendsto (h : Tendsto f l (𝓝 a)) :
    ∀ᵐ r ∂volume, Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  have hne (x : ℝ) : ∀ᵐ r ∂volume, r ≠ x := by simp [ae_iff]
  filter_upwards [hne a.mass, ae_all_iff.mpr (fun q : ℚ ↦ hne (a.μ.real (Ici (q : ℝ))))]
    with r hr hrq
  exact quant_tendsto h hr hrq

lemma qdist_lim (a : SLaw) : Tendsto (fun b ↦ b.qdist a) (𝓝 a) (𝓝 0) := by
  have h₁ := slDev tendsto_id (a := a) 0
  have h₂ : Tendsto (fun b : SLaw ↦ ∫ r, |b.quant r| - |b.quant r - a.quant r|) (𝓝 a)
      (𝓝 (∫ r, |a.quant r|)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun r ↦ |a.quant r|)
      (.of_forall fun b ↦ (b.quant_int.abs.sub (b.qdist_int a)).1) _ a.quant_int.abs
    · filter_upwards [ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa using hr.abs.sub (hr.sub_const (a.quant r)).abs
    · filter_upwards with b
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub ..).trans_eq (by rw [sub_sub_cancel])
  rw [integral_abs_quant_eq] at h₂
  rw [← sub_self (a.dev 0)]
  refine (h₁.sub h₂).congr fun b ↦ ?_
  rw [integral_sub b.quant_int.abs (b.qdist_int a), integral_abs_quant_eq, id_eq, sub_sub_cancel]
  rfl

lemma slQdist (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).qdist a) l (𝓝 0) :=
  (qdist_lim a).comp h

lemma tendsto_of_qdist (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass))
    (hq : Tendsto (fun i ↦ (f i).qdist a) l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  apply tendsto_of_call hm
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ moment_qdist ..) hq
  · intro t
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ call_qdist ..) ?_
    simpa using hq.add ((hm.sub_const a.mass).abs.mul_const (max (-t) 0))

lemma continuous_qdist {X : Type*} [TopologicalSpace X] {f g : X → SLaw}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ (f x).qdist (g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ qdist_four ..) ?_
  simpa using (slQdist (hf.tendsto x)).add (slQdist (hg.tendsto x))

lemma qdist_eq_zero_iff (hm : a.mass = b.mass) : a.qdist b = 0 ↔ a = b := by
  refine ⟨fun h ↦ call_ext fun t ↦ ?_, by rintro rfl; simp⟩
  have := a.call_qdist b t
  rwa [h, hm, sub_self, abs_zero, zero_mul, add_zero, abs_nonpos_iff, sub_eq_zero] at this

lemma tendsto_mul (h : Tendsto f l (𝓝 a)) {g : ι → SLaw} (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ f i * g i) l (𝓝 (a * b)) := by
  apply tendsto_of_call
  · simpa only [mass_mul] using (slMass h).mul (slMass k)
  · simpa only [moment_mul] using ((slMoment h).mul (slMass k)).add ((slMass h).mul (slMoment k))
  intro t
  have h₂ : Tendsto (fun i ↦ (a * g i).call t) l (𝓝 ((a * b).call t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, mul_comm a]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ call_mul_qdist ..) ?_
    simpa using ((slQdist k).const_mul a.mass).add
      (((slMass k).sub_const b.mass).abs.mul_const (a.call t))
  apply h₂.congr_dist
  apply squeeze_zero (fun _ ↦ dist_nonneg)
    (fun i ↦ (show dist _ _ = |(f i * g i).call t - (a * g i).call t| by
        rw [dist_comm, Real.dist_eq]).trans_le ((f i).call_mul_qdist a (g i) t))
  simpa using ((slMass k).mul (slQdist h)).add (((slMass h).sub_const a.mass).abs.mul (slCall k t))

instance : ContinuousMul SLaw where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_mul (continuous_fst.tendsto _) (continuous_snd.tendsto _)

instance : IsTopologicalSemiring SLaw where

private lemma tendsto_dilate_pos (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  apply tendsto_of_call
  · simpa using slMass h
  · simpa using hg.mul (slMoment h)
  intro t
  have e : (a.dilate c).call t = c * a.call (t / c) := by
    rw [← call_dilate _ hc.le, mul_div_cancel₀ _ hc.ne']
  rw [e]
  refine (hg.mul (slCall₂ h (tendsto_const_nhds.div hg hc.ne'))).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_nhds hc)] with i hi
  rw [← call_dilate _ hi.le, Pi.div_apply, mul_div_cancel₀ _ hi.ne']

@[simp] lemma dilate_zero (a : SLaw) : a.dilate 0 = (dirac 0).scale a.mass := by
  have hd : (a.dilate 0).dev 0 = 0 := by simpa using a.dev_dilate 0 0
  rw [dev_eq_zero] at hd
  simpa using eq_dirac hd.2 hd.1

lemma slDilate (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  rcases lt_trichotomy 0 c with hc|hc|hc
  · exact tendsto_dilate_pos h hg hc
  · subst c
    rw [dilate_zero]
    apply tendsto_dirac_scale a.mass_nonneg
    · simpa only [mass_dilate] using slMass h
    · have hd (a : SLaw) (c : ℝ) : (a.dilate c).dev 0 = |c| * a.dev 0 := by
        simpa only [mul_zero] using a.dev_dilate c 0
      simpa only [hd, abs_zero, zero_mul] using hg.abs.mul (slDev h 0)
  · have hd := tendsto_dilate_pos h hg.neg (neg_pos.mpr hc)
    simpa only [Function.comp_def, dilate_neg, reflect_reflect]
      using (continuous_reflect.tendsto _).comp hd

lemma continuous_dilate {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).dilate (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ slDilate (hf.tendsto x) (hg.tendsto x)

lemma integrable_of_growth (a : SLaw) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) : Integrable φ a.μ :=
  ((integrable_const A).add (a.integrable.abs.const_mul B)).mono' hφ.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h x)

lemma continuous_integral_of_growth {φ : ℝ → ℝ} (hφ : Continuous φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) :
    Continuous (fun a : SLaw ↦ ∫ x, φ x ∂a.μ) := by
  have hi (a : SLaw) := a.integrable_of_growth hφ.measurable h
  have ha : 0 ≤ A := (abs_nonneg (φ 0)).trans (by simpa using h 0)
  have hb : 0 ≤ |B| := abs_nonneg _
  have hdiff (x y : ℝ) :
      |φ x - φ y| ≤ (2 * A + (2 * |B|) * |y|) + |B| * |x - y| := by
    have h' (z : ℝ) : |φ z| ≤ A + |B| * |z| :=
      (h z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
    apply (abs_sub _ _).trans
    have hxy : |x| ≤ |x - y| + |y| := by simpa using abs_sub_le x y 0
    linarith [h' x, h' y, mul_le_mul_of_nonneg_left hxy hb]
  apply continuous_iff_continuousAt.mpr
  intro a
  let F (b : SLaw) (r : ℝ) := φ (b.quant r) - φ (a.quant r)
  have iF (b) : Integrable (F b) volume :=
    ((b.integrable_quant_center (hi b)).sub (a.integrable_quant_center (hi a))).congr
      (.of_forall fun r ↦ sub_sub_sub_cancel_right ..)
  have eF (b) : (∫ r, F b r) =
      ((∫ x, φ x ∂b.μ) - b.mass * φ 0) - ((∫ x, φ x ∂a.μ) - a.mass * φ 0) := by
    rw [← b.integral_quant_center (hi b), ← a.integral_quant_center (hi a),
      ← integral_sub (b.integrable_quant_center (hi b)) (a.integrable_quant_center (hi a))]
    congr 1; funext; exact (sub_sub_sub_cancel_right ..).symm
  let G (b : SLaw) (r : ℝ) := max (|F b r| - |B| * |b.quant r - a.quant r|) 0
  have iG (b) : Integrable (G b) volume :=
    ((iF b).abs.sub ((b.qdist_int a).const_mul |B|)).sup (integrable_zero ..)
  have hG : Tendsto (fun b ↦ ∫ r, G b r) (𝓝 a) (𝓝 0) := by
    classical
    rw [← integral_zero ℝ ℝ (μ := volume)]
    let S := Ioo 0 (a.mass + 1)
    apply tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ S.indicator (fun _ ↦ 2 * A) r + (2 * |B|) * |a.quant r|)
      (.of_forall fun b ↦ (iG b).1)
    · filter_upwards [(continuous_mass.tendsto a).eventually
        (eventually_lt_nhds (lt_add_one _))] with b hm
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G b r from le_max_right ..)]
      by_cases hr : r ∈ S
      · rw [indicator_of_mem hr]
        exact max_le (sub_le_iff_le_add.mpr (hdiff ..)) (by positivity)
      · have qa : a.quant r = 0 :=
          a.quant_of_notMem fun h ↦ hr ⟨h.1, h.2.trans (lt_add_one _)⟩
        have qb : b.quant r = 0 :=
          b.quant_of_notMem fun h ↦ hr ⟨h.1, h.2.trans hm⟩
        simp [G, F, qa, qb, hr]
    · refine Integrable.add ?_ (a.quant_int.abs.const_mul _)
      exact (integrable_indicator_iff measurableSet_Ioo).mpr (integrable_const _)
    · filter_upwards [ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa [G, F, Function.comp_def] using
        ((((hφ.tendsto _).comp hr).sub_const (φ (a.quant r))).abs.sub
          ((hr.sub_const (a.quant r)).abs.const_mul |B|)).max (tendsto_const_nhds (x := 0))
  have hF : Tendsto (fun b ↦ ∫ r, F b r) (𝓝 a) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun b ↦ (∫ r, G b r) + |B| * b.qdist a) (𝓝 a) (𝓝 0) := by
      simpa using hG.add ((qdist_lim a).const_mul |B|)
    refine squeeze_zero (fun _ ↦ dist_nonneg) ?_ ht
    intro b
    rw [Real.dist_eq, sub_zero, qdist, ← integral_const_mul,
      ← integral_add (iG b) ((b.qdist_int a).const_mul _)]
    exact abs_integral_le_integral_abs.trans (integral_mono (iF b).abs
      ((iG b).add ((b.qdist_int a).const_mul _))
      (fun _ ↦ sub_le_iff_le_add.mp (le_max_left ..)))
  have ht := (hF.add_const ((∫ x, φ x ∂a.μ) - a.mass * φ 0)).add
    ((continuous_mass.tendsto a).mul_const (φ 0))
  simpa only [ContinuousAt, eF, zero_add, sub_add_cancel] using ht

lemma continuous_map_of_growth {φ : ℝ → ℝ} (hφ : Continuous φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) :
    Continuous (fun a : SLaw ↦ a.map φ (a.integrable_of_growth hφ.measurable h)) := by
  rw [continuous_iff]
  constructor
  · intro t; simp only [call_map]
    apply continuous_integral_of_growth (A := A + |t|) (B := B) ((hφ.sub continuous_const).max continuous_const)
    intro x
    change |max (φ x - t) 0| ≤ A + |t| + B * |x|
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith [h x, le_abs_self (φ x), neg_le_abs t])
      (by linarith [h x, abs_nonneg (φ x), abs_nonneg t])
  · intro t; simp only [put_map]
    apply continuous_integral_of_growth (A := A + |t|) (B := B) ((continuous_const.sub hφ).max continuous_const)
    intro x
    change |max (t - φ x) 0| ≤ A + |t| + B * |x|
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith [h x, neg_le_abs (φ x), le_abs_self t])
      (by linarith [h x, abs_nonneg (φ x), abs_nonneg t])

end Conjectures.Bsd.SeedC03.SLaw

end

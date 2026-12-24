import Conjectures.Bsd.ClosureExportRadcomC08Spine

/-!
Measure theory on `EvalBase`, `Rotation`, `Germ`, vague convergence, and
`Coh.Map.measurePreserving_site` for `Conjectures.Bsd.ClosureC08Persistence`.
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
ST/{Vague,RotationFacts,Germ}.lean, C07/E/Rotation.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC08PersistenceAux

open Filter Set Topology MeasureTheory Function
open scoped ENNReal Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC08Spine

/-! ### Phase space `Z G` helpers -/

section ZHelpers
variable {G : QGroup}

lemma z_ext {z w : Z G} (ht : z.t = w.t) (hg : z.g = w.g) : z = w := by
  cases z; cases w; cases ht; cases hg; rfl

lemma z_t_one : (1 : Z G).t = 0 := rfl
lemma z_g_one : (1 : Z G).g = 1 := rfl
lemma z_t_mul (z w : Z G) : (z * w).t = z.t + w.t := rfl
lemma z_g_mul (z w : Z G) : (z * w).g = z.g * w.g := rfl
lemma z_t_inv (z : Z G) : z⁻¹.t = -z.t := rfl
lemma z_g_inv (z : Z G) : z⁻¹.g = z.g⁻¹ := rfl
lemma z_t_div (z w : Z G) : (z / w).t = z.t - w.t := by
  change z.t + (-w.t) = z.t - w.t; ring
lemma z_g_div (z w : Z G) : (z / w).g = z.g / w.g := rfl
lemma z_tau_t (r : ℝ) : (Z.tau r : Z G).t = r := rfl
lemma z_tau_g (r : ℝ) : (Z.tau r : Z G).g = 1 := rfl

lemma z_continuous_t : Continuous (Z.t : Z G → ℝ) :=
  continuous_fst.comp (Z.equivProd (G := G)).continuous

lemma z_continuous_g : Continuous (Z.g : Z G → G) :=
  continuous_snd.comp (Z.equivProd (G := G)).continuous

lemma z_measurable_t : Measurable (Z.t : Z G → ℝ) := z_continuous_t.measurable

lemma z_measurable_mk {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → G}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => Z.mk (f x) (g x)) :=
  (Z.equivProd (G := G)).symm.toHomeomorph.measurable.comp (hf.prodMk hg)

lemma z_div_const_measurable {α : Type*} [MeasurableSpace α] {f : α → Z G} (hf : Measurable f)
    (c : Z G) : Measurable (fun x => f x / c) :=
  z_measurable_mk ((z_measurable_t.comp hf).sub measurable_const)
    ((z_continuous_g.measurable.comp hf).div measurable_const)

lemma z_R_pos (z : Z G) : 0 < z.R := Real.exp_pos _
lemma z_R_one : (1 : Z G).R = 1 := Real.exp_zero
lemma z_R_mul (z w : Z G) : (z * w).R = z.R * w.R := Real.exp_add _ _

lemma z_dist_eq (z w : Z G) : dist z w = max (dist z.t w.t) (dist z.g w.g) := rfl

lemma z_dist_mul_right (z w u : Z G) : dist (z * u) (w * u) = dist z w := by
  have hg : dist (z.g * u.g) (w.g * u.g) = dist z.g w.g := by
    change dist ((z.g : ℍ) * (u.g : ℍ)) ((w.g : ℍ) * (u.g : ℍ)) = dist (z.g : ℍ) (w.g : ℍ)
    rw [dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul, QGroup.norm_coe, mul_one]
  rw [z_dist_eq, z_dist_eq, z_t_mul, z_t_mul, z_g_mul, z_g_mul, Real.dist_eq, Real.dist_eq,
    show z.t + u.t - (w.t + u.t) = z.t - w.t by ring, hg]

lemma z_inv_mul_tau_neg_self (z : Z G) (n : ℝ) :
    z * z⁻¹ * Z.tau (-n) = Z.tau (-n) := by
  rw [mul_inv_cancel, one_mul]

lemma z_mul_inv_cancel_eq (z : Z G) (n : ℝ) :
    (1 : Z G) * z⁻¹ * Z.tau (-n) = z⁻¹ * Z.tau (-n) := by
  rw [one_mul]

lemma kappa_isOpenPos : (kappa G).IsOpenPosMeasure := by
  unfold kappa
  let e := (Z.equivProd (G := G)).symm.toHomeomorph
  haveI : (volume : Measure ℝ).IsOpenPosMeasure := inferInstance
  haveI : (QGroup.haar G).IsOpenPosMeasure := inferInstance
  haveI : ((volume : Measure ℝ).prod (QGroup.haar G)).IsOpenPosMeasure :=
    Measure.prod.instIsOpenPosMeasure
  exact ⟨fun U hU hne => by
    have hm : Measurable (Z.equivProd (G := G)).symm := e.measurable
    rw [Measure.map_apply hm hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero _ (hne.preimage e.surjective)⟩

lemma kappa_support_univ : (kappa G).support = Set.univ := by
  have := kappa_isOpenPos (G := G)
  exact Measure.support_eq_univ

lemma finite_logPrime_le (c : ℝ) : {p : Nat.Primes | logPrime p ≤ c}.Finite := by
  have hsub : {p : Nat.Primes | logPrime p ≤ c} ⊆
      Subtype.val ⁻¹' Set.Iic ⌊Real.exp c⌋₊ := by
    intro p hp
    change p.val ≤ ⌊Real.exp c⌋₊
    rw [Nat.le_floor_iff (Real.exp_pos c).le]
    exact (Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp
  exact ((Set.finite_Iic ⌊Real.exp c⌋₊).preimage Subtype.val_injective.injOn).subset hsub

end ZHelpers

/-! ### Vague convergence helpers -/

section VagueHelpers
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [ProperSpace X] [BorelSpace X]
  {ι : Type*} {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}

lemma vague_mono {l' : Filter ι} (h : VagueTendsto μ l ν) (hl : l' ≤ l) :
    VagueTendsto μ l' ν :=
  fun f hc hs => (h f hc hs).mono_left hl

lemma vague_open_lower [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {O : Set X} (hO : IsOpen O) {c : ℝ≥0∞} (hc : c < ν O) :
    ∀ᶠ i in l, c < μ i O := by
  obtain ⟨K, hKO, hK, hcK⟩ := hO.exists_lt_isCompact hc
  obtain ⟨f, h1, h0, hs, hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (lt_mem_nhds (hcK.trans_le ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x => (hb x).1) (fun _ hx => (h1 hx).ge))))
  exact hf.mono fun _ hi => hi.trans_le
    (integral_le_measure (fun x _ => (hb x).2) (fun _ hx => (h0 hx).le))

lemma vague_near_support [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {x : X} (hx : x ∈ ν.support) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ENNReal.ofReal c ≤ μ i s := by
  have hpos := (Measure.mem_support_iff_forall _).mp hx _ (interior_mem_nhds.mpr hs)
  obtain ⟨b, hb0, hb⟩ := exists_between hpos
  have hbt := hb.trans_le le_top
  refine ⟨b.toReal, ENNReal.toReal_pos hb0.ne' hbt.ne, ?_⟩
  rw [ENNReal.ofReal_toReal hbt.ne]
  exact (vague_open_lower h isOpen_interior hb).mono fun _ hi =>
    hi.le.trans (measure_mono interior_subset)

end VagueHelpers

/-! ### `EvalBase` and `Rotation` measure facts -/

section EvalBaseFacts
variable (B : EvalBase)

lemma eb_measurableSet_iff {s : Set B.Site} :
    MeasurableSet s ↔ ∀ p, MeasurableSet (Sigma.mk p ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

lemma eb_measurableEmbedding_mk (p : B.good) :
    MeasurableEmbedding (Sigma.mk p : B.Ω p → B.Site) := by
  have inj : Injective (Sigma.mk p : B.Ω p → B.Site) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  refine ⟨inj, fun _ hs => (eb_measurableSet_iff B).mp hs p, fun s hs => ?_⟩
  rw [eb_measurableSet_iff]
  intro q
  by_cases hpq : p = q
  · subst q; rwa [preimage_image_eq s inj]
  · have : Sigma.mk q ⁻¹' (Sigma.mk p '' s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h⟩ => hpq (Sigma.mk.inj h).1
    rw [this]; exact .empty

lemma eb_measurable_iff {X : Type*} [MeasurableSpace X] {f : B.Site → X} :
    Measurable f ↔ ∀ p, Measurable fun ω => f ⟨p, ω⟩ :=
  ⟨fun h p => h.comp (eb_measurableEmbedding_mk B p).measurable,
   fun h _ hs => (eb_measurableSet_iff B).mpr fun p => h p hs⟩

lemma eb_β_apply (s : Set B.Site) :
    B.β s = ∑' p, ENNReal.ofReal (pWeight p.val) * B.μ p (Sigma.mk p ⁻¹' s) := by
  simp_rw [EvalBase.β, Measure.sum_apply_of_countable, Measure.smul_apply,
    (eb_measurableEmbedding_mk B _).map_apply, smul_eq_mul]

lemma eb_hasSum_integral {f : B.Site → ℝ} (hf : Integrable f B.β) :
    HasSum (fun p => pWeight p.val * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p)) (∫ x, f x ∂B.β) := by
  unfold EvalBase.β at hf ⊢
  simpa only [integral_smul_measure, (eb_measurableEmbedding_mk B _).integral_map, smul_eq_mul,
    ENNReal.toReal_ofReal (pWeight_pos _).le] using hasSum_integral_measure hf

lemma eb_integrable {f : B.Site → ℝ}
    (hf : ∀ p, Integrable (fun ω => f ⟨p, ω⟩) (B.μ p))
    (hs : Summable fun p => pWeight p.val * ∫ ω, ‖f ⟨p, ω⟩‖ ∂(B.μ p)) :
    Integrable f B.β := by
  unfold EvalBase.β
  refine integrable_sum_measure ?_ ?_
  · exact fun p => ((eb_measurableEmbedding_mk B p).integrable_map_iff.mpr
      (hf p)).smul_measure ENNReal.ofReal_ne_top
  · simpa only [integral_smul_measure, (eb_measurableEmbedding_mk B _).integral_map, smul_eq_mul,
      ENNReal.toReal_ofReal (pWeight_pos _).le]

lemma eb_integral_le (f : B.Site → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hi : ∀ p, Integrable (fun ω => f ⟨p, ω⟩) (B.μ p)) {r : ℝ}
    (h : ∀ s : Finset B.good, ∑ p ∈ s, pWeight p * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p) ≤ r) :
    Integrable f B.β ∧ ∫ x, f x ∂B.β ≤ r := by
  have hf : Integrable f B.β := by
    apply eb_integrable B hi
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact summable_of_sum_le
      (fun p => mul_nonneg (pWeight_pos _).le (integral_nonneg fun _ => hn _)) h
  exact ⟨hf, le_of_tendsto' (eb_hasSum_integral B hf) h⟩

def ebBand (n a b : ℝ) : Set B.Site :=
  {x | logPrime x.1 - n ∈ Icc a b}

lemma eb_measurableSet_band (n a b : ℝ) : MeasurableSet (ebBand B n a b) :=
  show MeasurableSet ((fun x : B.Site => logPrime x.1 - n) ⁻¹' Icc a b) from
    ((eb_measurable_iff B).mpr fun p => measurable_const (a := logPrime p - n)) measurableSet_Icc

lemma eb_tendsto_integral_band (a b : ℝ) {f : B.Site → ℝ} (hf : Integrable f B.β) :
    Tendsto (fun n => ∫ x in ebBand B n a b, f x ∂B.β) atTop (𝓝 0) := by
  rw [← integral_zero B.Site ℝ (μ := B.β)]
  simp only [← integral_indicator (eb_measurableSet_band B _ a b)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (hf.indicator (eb_measurableSet_band B n a b)).aestronglyMeasurable)
    (.of_forall fun _ => .of_forall fun _ => norm_indicator_le_norm_self ..)
    hf.norm (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (logPrime x.1 - a)] with n hn
  exact (indicator_of_notMem (fun (hx : x ∈ ebBand B n a b) =>
    not_le_of_gt (sub_lt_comm.mp hn) hx.1) _).symm

def ebFull (U : Ultrafilter ℝ) : Filter (ℝ × B.Site) where
  sets := {s | Tendsto (fun n => B.β {x | (n, x) ∉ s}) U (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) (fun _ => measure_mono fun _ => mt (@hst _))
  inter_sets := by
    rintro s t (hs : Tendsto _ _ _) (ht : Tendsto _ _ _)
    have h := hs.add ht
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun n => le_trans (measure_mono ?_) (measure_union_le ..)
    exact fun _ hx => not_and_or.mp hx

lemma eb_full_time (U : Ultrafilter ℝ) : Tendsto Prod.fst (ebFull B U) U := by
  intro s hs
  change Tendsto (fun n => B.β {x : B.Site | n ∉ s}) U (𝓝 0)
  exact tendsto_const_nhds.congr' (mem_of_superset hs fun n hn => by simp [hn])

end EvalBaseFacts

section RotationGermFacts
variable {B : EvalBase} {G : QGroup} {R : Rotation B G}

lemma rot_measurable_θ (R : Rotation B G) (n : ℝ) : Measurable (R.θ n) := by
  have he : R.θ n = fun x => (Z.mk (logPrime x.1) (R.h x.1 x.2)) / Z.tau n := by
    funext x; apply z_ext <;> simp [Rotation.θ, z_t_div, z_g_div, z_tau_t, z_tau_g]
  rw [he]
  exact z_div_const_measurable
    ((eb_measurable_iff B).mpr fun p => z_measurable_mk (measurable_const (a := logPrime p.val)) (R.measurable p)) _

def germU (g : Germ R) : Ultrafilter ℝ := g.u.map Prod.fst

lemma germ_tendsto_U (g : Germ R) : Tendsto Prod.fst g.u.toFilter (germU g).toFilter := le_rfl
lemma germ_U_le (g : Germ R) : (germU g).toFilter ≤ atTop := g.time

lemma germ_tendsto_t (g : Germ R) :
    Tendsto (fun i => logPrime i.2.1 - i.1) g.u.toFilter (𝓝 g.z.t) :=
  (z_continuous_t.tendsto _).comp g.tendsto

lemma germ_eventually_band (g : Germ R) {a b : ℝ} (h : g.z.t ∈ Ioo a b) :
    ∀ᶠ i in g.u.toFilter, i.2 ∈ ebBand B i.1 a b :=
  (germ_tendsto_t g) (Icc_mem_nhds h.1 h.2)

lemma germ_tendsto_zero (g : Germ R) {a b : ℝ} (hz : g.z.t ∈ Ioo a b)
    {obs : ℝ → B.Site → ℝ}
    (hi : ∀ᶠ n in (germU g).toFilter, IntegrableOn (obs n) (ebBand B n a b) B.β)
    (ht : Tendsto (fun n => ∫ x in ebBand B n a b, |obs n x| ∂B.β) (germU g).toFilter (𝓝 0)) :
    Tendsto (fun i => obs i.1 i.2) g.u.toFilter (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let A (n) := {x | ε ≤ |obs n x|} ∩ ebBand B n a b
  have ht' := ENNReal.tendsto_ofReal (ht.div_const ε)
  rw [zero_div, ENNReal.ofReal_zero] at ht'
  have hA : Tendsto (fun n => B.β (A n)) (germU g).toFilter (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (.of_forall fun _ => zero_le) (hi.mono fun n hn => ?_)
    dsimp only [A]
    rw [← Measure.restrict_apply' (eb_measurableSet_band B n a b),
      ← ENNReal.ofReal_toReal (hn.abs.measure_ge_lt_top hε).ne]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hε).mpr
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) hn.abs ε))
  filter_upwards [germ_eventually_band g hz, g.avoid A hA] with i hi h
  rw [Real.dist_0_eq_abs]
  exact not_le.mp fun h' => h ⟨h', hi⟩

lemma germ_tendsto_zero_fixed (g : Germ R) {obs : B.Site → ℝ} (hi : Integrable obs B.β) :
    Tendsto (fun i => obs i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_lt g.z.t
  obtain ⟨b, hb⟩ := exists_gt g.z.t
  exact germ_tendsto_zero g (obs := fun _ => obs) ⟨ha, hb⟩
    (.of_forall fun _ => hi.integrableOn)
    ((eb_tendsto_integral_band B a b hi.abs).mono_left (germ_U_le g))

lemma germ_tendsto_zero_of_integral (g : Germ R)
    (obs : ℝ → B.Site → ℝ) (hn : ∀ n i, 0 ≤ obs n i) (hi : ∀ n, Integrable (obs n) B.β)
    (h : Tendsto (fun n => ∫ i, obs n i ∂B.β) (germU g).toFilter (𝓝 0)) :
    Tendsto (fun i => obs i.1 i.2) g.u.toFilter (𝓝 0) := by
  obtain ⟨a, ha⟩ := exists_lt g.z.t
  obtain ⟨b, hb⟩ := exists_gt g.z.t
  apply germ_tendsto_zero g ⟨ha, hb⟩ (.of_forall fun n => (hi n).integrableOn)
  simp only [abs_of_nonneg (hn _ _)]
  exact squeeze_zero (fun n => integral_nonneg (hn n))
    (fun n => setIntegral_le_integral (hi n) (.of_forall (hn n))) h

lemma haar_exists_germ (H : R.Haar) {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) (z : Z G) :
    ∃ g : Germ R, germU g = U ∧ g.z = z := by
  have hv : VagueTendsto R.window U.toFilter (kappa G) := vague_mono H hU
  have hx : z ∈ (kappa G).support := by rw [kappa_support_univ]; trivial
  let l := ebFull B U ⊓ comap (uncurry R.θ) (𝓝 z)
  haveI : l.NeBot := by
    refine inf_neBot_iff.mpr ?_
    rintro s (hs : Tendsto _ _ _) t ⟨w, hw, ht⟩
    obtain ⟨c, hc', hc⟩ := vague_near_support hv hx (interior_mem_nhds.mpr hw)
    obtain ⟨n, hnc, hns⟩ := (hc.and (hs.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hc')))).exists
    rw [Rotation.window, Measure.map_apply (rot_measurable_θ R n) isOpen_interior.measurableSet] at hnc
    by_contra hf
    apply hns.not_ge (hnc.trans (measure_mono ?_))
    exact fun i hi his => hf ⟨(n, i), his, ht (show R.θ n i ∈ w from interior_subset hi)⟩
  let u := Ultrafilter.of l
  have hf : u.toFilter ≤ ebFull B U := (Ultrafilter.of_le l).trans inf_le_left
  have ht := (eb_full_time B U).mono_left hf
  have he : u.map Prod.fst = U := Ultrafilter.eq_of_le ht
  have hF : Tendsto (uncurry R.θ) u.toFilter (𝓝 z) :=
    tendsto_iff_comap.mpr ((Ultrafilter.of_le l).trans inf_le_right)
  refine ⟨⟨u, z, ht.mono_right hU, hF, ?_⟩, he, rfl⟩
  intro A hA
  rw [he] at hA
  apply hf
  change Tendsto (fun n => B.β {i | ¬ i ∉ A n}) _ _
  simpa using hA

end RotationGermFacts

/-! ### Site restriction along strong maps -/

section MapSite
variable [EvalTheory] {W V : Coh} [W.Here] [V.Here] {P : GoodSet}

def mapSite (F : W.Map V) [F.Here] (i : (Coh.evalBase V P).Site) :
    (Coh.evalBase W P).Site :=
  ⟨i.1, F.eval (some i.1.val) i.2⟩

lemma map_measurable_site (F : W.Map V) [F.Here] :
    Measurable (mapSite (P := P) F) :=
  (eb_measurable_iff (Coh.evalBase V P)).mpr fun p =>
    (eb_measurableEmbedding_mk (Coh.evalBase W P) p).measurable.comp (F.measurable_eval _)

lemma map_map_site (F : W.Map V) [F.Here] :
    (Coh.evalBase V P).β.map (mapSite F) = (Coh.evalBase W P).β := by
  ext s hs
  rw [Measure.map_apply (map_measurable_site F) hs, eb_β_apply, eb_β_apply]
  refine tsum_congr fun p => congrArg (_ * ·) ?_
  let t := Sigma.mk p ⁻¹' s
  have ht : MeasurableSet t := (eb_measurableSet_iff (Coh.evalBase W P)).mp hs p
  exact (Measure.map_apply (F.measurable_eval (some p.val)) ht).symm.trans
    (congrArg (fun μ => μ t) (F.map_eval _))

lemma map_measurePreserving_site (F : W.Map V) [F.Here] :
    MeasurePreserving (mapSite (P := P) F) (Coh.evalBase V P).β (Coh.evalBase W P).β :=
  ⟨map_measurable_site F, map_map_site F⟩

end MapSite

end Conjectures.Bsd.ClosureC08PersistenceAux

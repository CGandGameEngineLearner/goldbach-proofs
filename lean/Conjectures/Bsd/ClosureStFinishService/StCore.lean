import Conjectures.Bsd.ClosureExportRadcomStServices

/-!
Core `Z`, `QGroup`, `EvalBase`, `Rotation`, `VagueTendsto`, and `rotSigma`
lemmas for `Conjectures.Bsd.ClosureStFinishService`.

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/ST/{QScalar,QGroupOrder,ZFacts,RotationFacts,Vague,Sigma}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.StFinishCore

open MeasureTheory Function Filter Topology Set
open scoped ENNReal Quaternion RealInnerProductSpace
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomSt

/-! ### Quaternion real-part bound -/

lemma qRe_inner (p : ℍ) : ⟪p, (1 : ℍ)⟫ = p.re := by
  simp [Quaternion.inner_def]

lemma qRe_le (p : ℍ) : |p.re| ≤ ‖p‖ := by
  simpa [qRe_inner] using abs_real_inner_le_norm p 1

/-! ### `Z` topological and proper-map lemmas -/

lemma z_ext {G : QGroup} {z w : Z G} (ht : z.t = w.t) (hg : z.g = w.g) : z = w := by
  cases z; cases w; congr

lemma z_t_inv {G : QGroup} (z : Z G) : z⁻¹.t = -z.t := rfl
lemma z_g_inv {G : QGroup} (z : Z G) : z⁻¹.g = z.g⁻¹ := rfl

lemma continuous_z_mk {G : QGroup} {ι : Type*} [TopologicalSpace ι]
    {t : ι → ℝ} {g : ι → G} (ht : Continuous t) (hg : Continuous g) :
    Continuous (fun x => (Z.mk (t x) (g x) : Z G)) :=
  (Z.equivProd (G := G)).symm.continuous.comp (ht.prodMk hg)

lemma isTopologicalGroup_Z (G : QGroup) : IsTopologicalGroup (Z G) where
  continuous_mul := continuous_z_mk
    ((Z.continuous_t.comp continuous_fst).add (Z.continuous_t.comp continuous_snd))
    ((Z.continuous_g.comp continuous_fst).mul (Z.continuous_g.comp continuous_snd))
  continuous_inv := continuous_z_mk Z.continuous_t.neg Z.continuous_g.inv

lemma z_isProperMap_t {G : QGroup} : IsProperMap (Z.t : Z G → ℝ) :=
  isProperMap_fst_of_compactSpace.comp (Z.equivProd (G := G)).toHomeomorph.isProperMap

lemma z_isCompact_t {G : QGroup} {s : Set ℝ} (hs : IsCompact s) :
    IsCompact ({z : Z G | z.t ∈ s}) :=
  z_isProperMap_t.isCompact_preimage hs

lemma z_t_div {G : QGroup} (z w : Z G) : (z / w).t = z.t - w.t := by
  rw [div_eq_mul_inv, Z.t_mul, z_t_inv, sub_eq_add_neg]

lemma z_g_div {G : QGroup} (z w : Z G) : (z / w).g = z.g / w.g := rfl

lemma z_tau_zero {G : QGroup} : (Z.tau 0 : Z G) = 1 := rfl

lemma z_tau_t {G : QGroup} (r : ℝ) : (Z.tau r : Z G).t = r := rfl
lemma z_tau_g {G : QGroup} (r : ℝ) : (Z.tau r : Z G).g = 1 := rfl

lemma z_tau_add {G : QGroup} (r s : ℝ) : (Z.tau (r + s) : Z G) = Z.tau r * Z.tau s :=
  z_ext (by simp [z_tau_t, Z.t_mul]) (by simp [z_tau_g, Z.g_mul])

lemma z_tau_neg {G : QGroup} (r : ℝ) : (Z.tau (-r) : Z G) = (Z.tau r)⁻¹ :=
  z_ext (by simp [z_tau_t, z_t_inv]) (by simp [z_tau_g, z_g_inv])

lemma z_tau_mul_comm {G : QGroup} (r : ℝ) (z : Z G) : Z.tau r * z = z * Z.tau r :=
  z_ext (by simp [z_tau_t, Z.t_mul, add_comm]) (by simp [z_tau_g, Z.g_mul])

lemma z_dist_eq {G : QGroup} (z w : Z G) : dist z w = max (dist z.t w.t) (dist z.g w.g) := rfl

lemma z_dist_trans {G : QGroup} (x y : Z G) : dist (x⁻¹ * y) 1 = dist y x := by
  have ht : dist (x⁻¹ * y).t (1 : Z G).t = dist y.t x.t := by
    rw [Z.t_mul, z_t_inv, show (1 : Z G).t = 0 from rfl, Real.dist_eq, Real.dist_eq,
      sub_zero, add_comm, ← sub_eq_add_neg]
  have hg : dist (x⁻¹ * y).g (1 : Z G).g = dist y.g x.g := by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Z.g_mul, z_g_inv,
      show (1 : Z G).g = 1 from rfl]
    have hmul : (x.g : ℍ) * ((x.g⁻¹ * y.g : G) - (1 : G) : ℍ) = (y.g : ℍ) - (x.g : ℍ) := by
      have hne : (x.g : ℍ) ≠ 0 := fun h0 => by
        have := QGroup.norm_coe x.g
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      change (x.g : ℍ) * ((x.g : ℍ)⁻¹ * (y.g : ℍ) - 1) = (y.g : ℍ) - (x.g : ℍ)
      rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [← hmul, norm_mul, QGroup.norm_coe, one_mul]
  rw [z_dist_eq, z_dist_eq, ht, hg]

lemma z_continuous_R {G : QGroup} : Continuous (Z.R : Z G → ℝ) :=
  Real.continuous_exp.comp Z.continuous_t

/-! ### `QGroup` closed subgroups -/

def qgroup_ofClosed {G : QGroup} (K : Subgroup G) (hK : IsClosed (K : Set G)) : QGroup where
  carrier := Subtype.val '' (K : Set G)
  norm_eq_one' := by rintro _ ⟨q, -, rfl⟩; simp
  isClosed' := (hK.isCompact.image continuous_subtype_val).isClosed
  one_mem' := ⟨1, K.one_mem, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, K.mul_mem hp hq, rfl⟩
  inv_mem' := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p⁻¹, K.inv_mem hp, rfl⟩

lemma qgroup_coe_mem_ofClosed {G : QGroup} (K : Subgroup G) (hK : IsClosed (K : Set G)) (q : G) :
    (q : ℍ) ∈ qgroup_ofClosed K hK ↔ q ∈ K :=
  Subtype.val_injective.mem_set_image

/-! ### `EvalBase` and `Rotation` window facts -/

lemma evalBase_measurableSet_iff (B : EvalBase) {s : Set B.Site} :
    MeasurableSet s ↔ ∀ p, MeasurableSet (Sigma.mk p ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

lemma evalBase_measurableEmbedding_mk (B : EvalBase) (p : B.good) :
    MeasurableEmbedding (Sigma.mk p : B.Ω p → B.Site) := by
  have inj : Injective (Sigma.mk p : B.Ω p → B.Site) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  refine ⟨inj, fun _ hs => (evalBase_measurableSet_iff B).mp hs p, fun s hs => ?_⟩
  rw [evalBase_measurableSet_iff B]
  intro q
  by_cases hpq : p = q
  · subst q; rwa [preimage_image_eq s inj]
  · have : Sigma.mk q ⁻¹' (Sigma.mk p '' s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h⟩ => hpq (Sigma.mk.inj h).1
    rw [this]
    exact .empty

lemma evalBase_measurable_iff (B : EvalBase) {X : Type*} [MeasurableSpace X]
    {f : B.Site → X} :
    Measurable f ↔ ∀ p, Measurable (fun ω => f ⟨p, ω⟩) :=
  ⟨fun h p => h.comp (evalBase_measurableEmbedding_mk B p).measurable,
    fun h _ hs => (evalBase_measurableSet_iff B).mpr fun p => h p hs⟩

lemma evalBase_beta_apply (B : EvalBase) (s : Set B.Site) :
    B.β s = ∑' p, ENNReal.ofReal (pWeight p.val) * B.μ p (Sigma.mk p ⁻¹' s) := by
  simp_rw [EvalBase.β, Measure.sum_apply_of_countable, smul_apply,
    (evalBase_measurableEmbedding_mk B _).map_apply, smul_eq_mul]

private lemma finite_logPrime_le' (c : ℝ) : {p : Nat.Primes | logPrime p ≤ c}.Finite := by
  refine ((Set.finite_Iic ⌊Real.exp c⌋₊).preimage Subtype.val_injective.injOn).subset ?_
  intro p hp
  have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  exact (Nat.le_floor_iff (Real.exp_pos c).le).mpr ((Real.log_le_iff_le_exp hpos).mp hp)

def evalBase_bandPrimes (B : EvalBase) (n a b : ℝ) : Finset B.good :=
  have h : {p : B.good | logPrime p - n ∈ Icc a b}.Finite :=
    ((finite_logPrime_le' (b + n)).preimage Subtype.val_injective.injOn).subset
      (fun _ hp => sub_le_iff_le_add.mp hp.2)
  h.toFinset

lemma mem_evalBase_bandPrimes (B : EvalBase) {n a b : ℝ} {p : B.good} :
    p ∈ evalBase_bandPrimes B n a b ↔ logPrime p - n ∈ Icc a b :=
  Set.Finite.mem_toFinset _

def evalBase_band (B : EvalBase) (n a b : ℝ) : Set B.Site :=
  {x | logPrime x.1 - n ∈ Icc a b}

lemma evalBase_beta_band (B : EvalBase) (n a b : ℝ) :
    B.β (evalBase_band B n a b) =
      ∑ p ∈ evalBase_bandPrimes B n a b, ENNReal.ofReal (pWeight p) := by
  rw [evalBase_beta_apply, tsum_eq_sum (s := evalBase_bandPrimes B n a b)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_evalBase_bandPrimes] at hp
    have heq : Sigma.mk p ⁻¹' evalBase_band B n a b = univ :=
      eq_univ_of_forall fun _ => hp
    rw [heq, measure_univ, mul_one]
  · intro p hp
    rw [mem_evalBase_bandPrimes] at hp
    have heq : Sigma.mk p ⁻¹' evalBase_band B n a b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => hp h
    rw [heq, measure_empty, mul_zero]

lemma evalBase_beta_band_lt_top (B : EvalBase) (n a b : ℝ) :
    B.β (evalBase_band B n a b) < ∞ := by
  rw [evalBase_beta_band]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

lemma rot_θ_eq {B : EvalBase} {G : QGroup} (R : Rotation B G) (n : ℝ) (x : B.Site) :
    R.θ n x = R.α x / Z.tau n :=
  z_ext (by simp [Rotation.θ, Rotation.α, z_t_div, z_tau_t])
    (by simp [Rotation.θ, Rotation.α, z_g_div, z_tau_g])

lemma rot_mul_θ {B : EvalBase} {G : QGroup} (R : Rotation B G) (m n : ℝ) (x : B.Site) :
    Z.tau m * R.θ n x = R.θ (n - m) x := by
  apply z_ext
  · simp only [Z.t_mul, z_tau_t, Rotation.θ]
    abel
  · simp [Z.g_mul, z_tau_g, Rotation.θ]

lemma rot_measurable_α {B : EvalBase} {G : QGroup} (R : Rotation B G) :
    Measurable R.α :=
  (evalBase_measurable_iff B).mpr fun p =>
    (Z.equivProd (G := G)).symm.continuous.measurable.comp
      ((measurable_const (a := logPrime p)).prodMk (R.measurable p))

lemma rot_measurable_θ {B : EvalBase} {G : QGroup} (R : Rotation B G) (n : ℝ) :
    Measurable (R.θ n) := by
  let := isTopologicalGroup_Z G
  rw [funext (rot_θ_eq R n)]
  exact (rot_measurable_α R).div_const _

lemma rot_preserve_window {B : EvalBase} {G : QGroup} (R : Rotation B G) (n : ℝ) :
    MeasurePreserving (R.θ n) B.β (R.window n) :=
  ⟨rot_measurable_θ R n, rfl⟩

lemma rot_preserve_mul_window {B : EvalBase} {G : QGroup} (R : Rotation B G) (m n : ℝ) :
    MeasurePreserving (Z.tau m * ·) (R.window n) (R.window (n - m)) := by
  let := isTopologicalGroup_Z G
  have hm : Measurable (fun z : Z G => Z.tau m * z) :=
    (continuous_const.mul continuous_id).measurable
  refine ⟨hm, ?_⟩
  rw [Rotation.window, Measure.map_map hm (rot_measurable_θ R n),
    Function.comp_def, funext (rot_mul_θ R m n)]
  rfl

lemma rot_window_isFiniteMeasureOnCompacts {B : EvalBase} {G : QGroup}
    (R : Rotation B G) (n : ℝ) :
    IsFiniteMeasureOnCompacts (R.window n) where
  lt_top_of_isCompact K hK := by
    obtain ⟨a, ha⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image Z.continuous_t.continuousOn
    rw [← (rot_preserve_window R n).measure_preimage hK.measurableSet.nullMeasurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (evalBase_beta_band_lt_top B n a b)
    intro x hx
    have ht : logPrime x.1 - n ∈ Z.t '' K := ⟨R.θ n x, hx, rfl⟩
    exact ⟨ha ht, hb ht⟩

/-! ### Vague convergence -/

section Vague
open CompactlySupported

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ι : Type*} {μ : ι → Measure X} {l : Filter ι} {ν : Measure X}

lemma vague_mono {l' : Filter ι} (h : VagueTendsto μ l ν) (hl : l' ≤ l) :
    VagueTendsto μ l' ν :=
  fun f hc hs => (h f hc hs).mono_left hl

lemma vague_of_ultrafilter
    (h : ∀ U : Ultrafilter ι, U.toFilter ≤ l → VagueTendsto μ U ν) :
    VagueTendsto μ l ν :=
  fun f hc hs => (tendsto_iff_ultrafilter _ _ _).mpr fun U hU => h U hU f hc hs

variable [ProperSpace X] [BorelSpace X]

lemma vague_unique {ν' : Measure X} [l.NeBot] [IsFiniteMeasureOnCompacts ν]
    [IsFiniteMeasureOnCompacts ν'] (h : VagueTendsto μ l ν) (h' : VagueTendsto μ l ν') :
    ν = ν' :=
  Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    tendsto_nhds_unique (h f f.continuous f.hasCompactSupport)
      (h' f f.continuous f.hasCompactSupport)

omit [ProperSpace X] [BorelSpace X] in
private lemma vague_bounded_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C)
    (f : C_c(X, ℝ)) :
    ∃ r : ℝ, Tendsto (fun i => ∫ x, f x ∂μ i) U (𝓝 r) := by
  have hf : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨C, hC⟩ := hb _ hf
  obtain ⟨D, hD⟩ := hf.bddAbove_image f.continuous.norm.continuousOn
  suffices hp : (U.map (fun i => ∫ x, f x ∂μ i)).toFilter ≤ 𝓟 (Metric.closedBall 0 (|D| * C)) by
    obtain ⟨r, _, hr⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hp
    exact ⟨r, hr⟩
  refine le_principal_iff.mpr (hC.mono ?_)
  intro i hi
  rw [Metric.mem_closedBall, dist_zero_right]
  beta_reduce
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
    (fun _ h => image_eq_zero_of_notMem_tsupport h)]
  exact (norm_setIntegral_le_of_norm_le_const hf.measure_lt_top
    (fun x hx => (hD ⟨x, hx, rfl⟩).trans (le_abs_self D))).trans
    (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

lemma vague_exists_limit [∀ i, IsFiniteMeasureOnCompacts (μ i)] (U : Ultrafilter ι)
    (hb : ∀ K, IsCompact K → ∃ C, ∀ᶠ i in U.toFilter, (μ i).real K ≤ C) :
    ∃ ν, IsFiniteMeasureOnCompacts ν ∧ VagueTendsto μ U ν := by
  choose I hI using vague_bounded_limit U hb
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := I
      map_add' := fun f g => tendsto_nhds_unique (hI _) <|
        ((hI f).add (hI g)).congr fun i => (integral_add f.integrable g.integrable).symm
      map_smul' := fun c f => tendsto_nhds_unique (hI _) <|
        ((hI f).const_smul c).congr fun _ => (integral_smul _ _).symm
      monotone' := fun f g hfg => le_of_tendsto_of_tendsto'
        (hI f) (hI g) (fun _ => integral_mono f.integrable g.integrable hfg) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hc hs => ?_⟩
  let g : C_c(X, ℝ) := ⟨⟨f, hc⟩, hs⟩
  change Tendsto _ _ (𝓝 (∫ x, g x ∂_))
  rw [RealRMK.integral_rieszMeasure]
  exact hI g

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

lemma vague_compact_upper [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {K : Set X} (hK : IsCompact K) {c : ℝ≥0∞} (hc : ν K < c) :
    ∀ᶠ i in l, μ i K < c := by
  obtain ⟨O, hKO, hO, hcO⟩ := K.exists_isOpen_lt_of_lt _ hc
  obtain ⟨f, h1, h0, hs, hb⟩ := exists_continuous_one_zero_of_isCompact
    hK hO.isClosed_compl (disjoint_compl_right.mono_left hKO)
  have hf := ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hs)).eventually
    (gt_mem_nhds ((integral_le_measure (fun x _ => (hb x).2) (fun _ hx => (h0 hx).le)).trans_lt hcO))
  exact hf.mono fun _ hi => lt_of_le_of_lt
    ((f.continuous.integrable_of_hasCompactSupport hs).measure_le_integral
      (Eventually.of_forall fun x => (hb x).1) (fun _ hx => (h1 hx).ge)) hi

lemma vague_measure [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    (h : VagueTendsto μ l ν) {s : Set X} (hb : Bornology.IsBounded s)
    (h0 : ν (frontier s) = 0) :
    Tendsto (fun i => μ i s) l (𝓝 (ν s)) := by
  have hci : ν (closure s) ≤ ν (interior s) := by
    rw [← union_sdiff_cancel (interior_subset.trans subset_closure)]
    exact (measure_union_le (μ := ν) (interior s) (frontier s)).trans_eq (by rw [h0, add_zero])
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · exact (vague_open_lower h isOpen_interior (hc.trans_le
      ((measure_mono subset_closure).trans hci))).mono
      (fun _ hi => hi.trans_le (measure_mono interior_subset))
  · exact (vague_compact_upper h hb.isCompact_closure
      ((hci.trans (measure_mono interior_subset)).trans_lt hc)).mono
      (fun _ hi => lt_of_le_of_lt (measure_mono subset_closure) hi)

lemma vague_near_support [IsFiniteMeasureOnCompacts ν] (h : VagueTendsto μ l ν)
    {x : X} (hx : x ∈ ν.support) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, ENNReal.ofReal c ≤ μ i s := by
  have hpos := (Measure.mem_support_iff_forall _).mp hx _ (interior_mem_nhds.mpr hs)
  obtain ⟨b, hb0, hb⟩ := exists_between hpos
  have hbt := hb.trans_le le_top
  refine ⟨b.toReal, ENNReal.toReal_pos hb0.ne' hbt.ne, ?_⟩
  rw [ENNReal.ofReal_toReal hbt.ne]
  exact (vague_open_lower h isOpen_interior hb).mono fun _ hi => hi.le.trans (measure_mono interior_subset)

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y}

omit [ProperSpace X] in
lemma vague_map (h : VagueTendsto μ l ν) (hf : IsProperMap f) :
    VagueTendsto (fun i => Measure.map f (μ i)) l (Measure.map f ν) := by
  intro g hc hs
  simp_rw [integral_map hf.continuous.measurable.aemeasurable hc.aestronglyMeasurable]
  exact h _ (hc.comp hf.continuous) (.of_support_subset_isCompact
    (hf.isCompact_preimage hs) (fun _ hx => subset_closure hx))

omit [ProperSpace X] in
lemma vague_finite_map [IsFiniteMeasureOnCompacts ν] (hf : IsProperMap f) :
    IsFiniteMeasureOnCompacts (Measure.map f ν) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top

lemma vague_of_Ioc {μ : ι → Measure ℝ} {ν : Measure ℝ}
    [∀ i, IsFiniteMeasureOnCompacts (μ i)] [IsFiniteMeasureOnCompacts ν]
    [NullSingletonClass ν]
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun i => (μ i).real (Ioc a b)) l (𝓝 (ν.real (Ioc a b)))) :
    VagueTendsto μ l ν := by
  refine vague_of_ultrafilter fun U hU => ?_
  obtain ⟨m, fm, hm⟩ : ∃ m, IsFiniteMeasureOnCompacts m ∧ VagueTendsto μ U m := by
    refine vague_exists_limit U fun K hK => ?_
    obtain ⟨x, hx⟩ := hK.bddBelow
    obtain ⟨y, hy⟩ := hK.bddAbove
    obtain ⟨a, ha⟩ := exists_lt x
    let b := max y x
    have hab : a < b := ha.trans_le (le_max_right _ _)
    obtain ⟨c, hc⟩ := exists_gt (ν.real (Ioc a b))
    refine ⟨c, ?_⟩
    filter_upwards [((h hab).mono_left hU).eventually (gt_mem_nhds hc)] with i hi
    exact (measureReal_mono
      (show K ⊆ Ioc a b from fun _ hz => ⟨ha.trans_le (hx hz), (hy hz).trans (le_max_left _ _)⟩)
      measure_Ioc_lt_top.ne).trans hi.le
  have ht {a b : ℝ} (hab : a < b) :
      Tendsto (fun i => μ i (Ioc a b)) U.toFilter (𝓝 (ν (Ioc a b))) := by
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
      lt_of_le_of_lt (measure_mono (fun _ hz => hab ⟨hz.1, lt_of_le_of_lt hz.2 hyb⟩)) hs
    obtain ⟨i, hi, hi'⟩ := ((vague_open_lower hm isOpen_Ioo hm').and
      ((ht (hx'.1.trans hxy)).eventually (gt_mem_nhds hn))).exists
    exact hi.not_ge ((measure_mono Ioo_subset_Ioc_self).trans hi'.le)
  have heq := m.ext_of_Ioc ν fun a b hab => tendsto_nhds_unique
    (vague_measure hm (Metric.isBounded_Ioc _ _)
      (by rw [frontier_Ioc hab]; exact ((finite_singleton b).insert a).measure_zero _))
    (ht hab)
  exact heq ▸ hm

end Vague

/-! ### Sigma limits and excess locus -/

lemma null_frontier_interval {s : Set ℝ} {a b : ℝ} (h₁ : Ioo a b ⊆ s) (h₂ : s ⊆ Icc a b) :
    volume (frontier s) = 0 := by
  refine measure_mono_null (show frontier s ⊆ {a, b} from fun x hx => ?_)
    (((finite_singleton b).insert a).measure_zero volume)
  have hcl : x ∈ Icc a b := (isClosed_Icc.closure_subset_iff.mpr h₂) hx.1
  have hni : x ∉ Ioo a b := fun h => hx.2 (interior_maximal h₁ isOpen_Ioo h)
  rcases eq_or_lt_of_le hcl.1 with rfl | ha
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hcl.2 with rfl | hb
    · exact Or.inr rfl
    · exact (hni ⟨ha, hb⟩).elim

lemma rotSigma_isFiniteMeasureOnCompacts {B : EvalBase} {G : QGroup}
    (R : Rotation B G) (U : Ultrafilter ℝ) :
    IsFiniteMeasureOnCompacts (rotSigma R U) := by
  unfold rotSigma
  split
  · next h => exact h.choose_spec.1
  · infer_instance

open Classical in
def logWindow (n : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  if h : BddAbove s then
    have hf : {p : Nat.Primes | logPrime p - n ∈ s}.Finite :=
      (finite_logPrime_le' (h.choose + n)).subset fun _ hp =>
        sub_le_iff_le_add.mp (h.choose_spec hp)
    hf.toFinset
  else ∅

lemma mem_logWindow {n : ℝ} {s : Set ℝ} {p : Nat.Primes} (hs : BddAbove s) :
    p ∈ logWindow n s ↔ logPrime p - n ∈ s := by
  rw [logWindow, dite_eq_left hs]
  exact Set.Finite.mem_toFinset _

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

def rotExcess {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (U : Ultrafilter ℝ) (w : ℝ) (P : Profile G) : Set (Z G) :=
  {z | w < ∫ y, P (z / y) ∂(rotSigma R U)}

lemma rot_window_logWindow {B : EvalBase} {G : QGroup} (R : Rotation B G)
    {s : Set ℝ} (hm : MeasurableSet s) (hb : Bornology.IsBounded s) :
    ∀ᶠ n in atTop, (R.window n).real (Z.t ⁻¹' s) = ∑ p ∈ logWindow n s, pWeight p := by
  classical
  filter_upwards [eventually_logWindow hb.bddBelow
    (show ∀ᶠ p in cofinite, p ∈ B.good from B.cofinite)] with n hn
  have step :
      R.window n (Z.t ⁻¹' s) =
      ∑' p : B.good, if p.val ∈ logWindow n s then ENNReal.ofReal (pWeight p) else 0 := by
    rw [Rotation.window, Measure.map_apply (rot_measurable_θ R n) (Z.measurable_t hm),
      evalBase_beta_apply]
    refine tsum_congr fun p => ?_
    have hmem : p.val ∈ logWindow n s ↔ logPrime p.val - n ∈ s := by
      rw [logWindow, dite_eq_left hb.bddAbove]
      exact Set.Finite.mem_toFinset _
    by_cases hp : logPrime p.val - n ∈ s <;>
      simp [Set.preimage, hmem, hp, Rotation.θ]
  let f (p : Nat.Primes) := if p ∈ logWindow n s then ENNReal.ofReal (pWeight p) else 0
  have supp : support f ⊆ B.good := fun p hp => hn p (by_contra fun hp' => hp (ite_eq_right hp'))
  rw [Measure.real, step, tsum_subtype_eq_of_support_subset supp,
    tsum_eq_sum (s := logWindow n s) (fun _ hp => ite_eq_right hp)]
  rw [Finset.sum_congr (g := fun p => ENNReal.ofReal (pWeight p)) rfl (fun _ hp => ite_eq_left hp),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (pWeight_pos _).le]

lemma rot_tendsto_window_time {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (hpnt : ∀ {s : Set ℝ}, MeasurableSet s → Bornology.IsBounded s →
      volume (frontier s) = 0 →
      Tendsto (fun n => ∑ p ∈ logWindow n s, pWeight p) atTop (𝓝 (volume.real s)))
    {s : Set ℝ} (hm : MeasurableSet s) (hb : Bornology.IsBounded s) (h0 : volume (frontier s) = 0) :
    Tendsto (fun n => (R.window n).real (Z.t ⁻¹' s)) atTop (𝓝 (volume.real s)) :=
  (hpnt hm hb h0).congr' ((rot_window_logWindow R hm hb).mono fun _ => Eq.symm)

lemma rot_vague_window_time {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (hpnt : ∀ {s : Set ℝ}, MeasurableSet s → Bornology.IsBounded s →
      volume (frontier s) = 0 →
      Tendsto (fun n => ∑ p ∈ logWindow n s, pWeight p) atTop (𝓝 (volume.real s))) :
    VagueTendsto (fun n => Measure.map Z.t (R.window n)) atTop volume := by
  have fin (n : ℝ) : IsFiniteMeasureOnCompacts (Measure.map Z.t (R.window n)) := by
    let := rot_window_isFiniteMeasureOnCompacts R n
    exact vague_finite_map z_isProperMap_t
  refine vague_of_Ioc fun a b hab => ?_
  simpa only [Measure.real, Measure.map_apply Z.measurable_t measurableSet_Ioc]
    using rot_tendsto_window_time R hpnt measurableSet_Ioc (Metric.isBounded_Ioc a b)
      (null_frontier_interval Ioo_subset_Ioc_self Ioc_subset_Icc_self)

lemma rot_vague_sigma {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (hpnt : ∀ {s : Set ℝ}, MeasurableSet s → Bornology.IsBounded s →
      volume (frontier s) = 0 →
      Tendsto (fun n => ∑ p ∈ logWindow n s, pWeight p) atTop (𝓝 (volume.real s)))
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) :
    VagueTendsto R.window U (rotSigma R U) := by
  have _ (n : ℝ) := rot_window_isFiniteMeasureOnCompacts R n
  have hx : ∃ μ, IsFiniteMeasureOnCompacts μ ∧ VagueTendsto R.window U μ := by
    refine vague_exists_limit U fun K hK => ?_
    obtain ⟨a, ha⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image Z.continuous_t.continuousOn
    have ht := rot_tendsto_window_time R hpnt measurableSet_Icc (Metric.isBounded_Icc a b)
      (null_frontier_interval Ioo_subset_Icc_self Subset.rfl)
    obtain ⟨c, hc⟩ := exists_gt (volume.real (Icc a b))
    exact ⟨c, ((ht.mono_left hU).eventually (gt_mem_nhds hc)).mono fun _ hi => le_trans
      (measureReal_mono (show K ⊆ Z.t ⁻¹' Icc a b from fun _ hx => ⟨ha ⟨_, hx, rfl⟩, hb ⟨_, hx, rfl⟩⟩)
        (z_isCompact_t isCompact_Icc).measure_lt_top.ne) hi.le⟩
  rw [rotSigma, dite_eq_left hx]
  exact hx.choose_spec.2

lemma rot_sigma_time {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (hpnt : ∀ {s : Set ℝ}, MeasurableSet s → Bornology.IsBounded s →
      volume (frontier s) = 0 →
      Tendsto (fun n => ∑ p ∈ logWindow n s, pWeight p) atTop (𝓝 (volume.real s)))
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) :
    MeasurePreserving Z.t (rotSigma R U) volume := by
  have _ (n : ℝ) := rot_window_isFiniteMeasureOnCompacts R n
  have _ := rotSigma_isFiniteMeasureOnCompacts R U
  have _ : IsFiniteMeasureOnCompacts (Measure.map Z.t (rotSigma R U)) :=
    vague_finite_map z_isProperMap_t
  have _ (n : ℝ) : IsFiniteMeasureOnCompacts (Measure.map Z.t (R.window n)) :=
    vague_finite_map z_isProperMap_t
  exact ⟨Z.measurable_t, vague_unique
    (vague_map (rot_vague_sigma R hpnt hU) z_isProperMap_t)
    (vague_mono (rot_vague_window_time R hpnt) hU)⟩

lemma rot_haar_iff {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (hpnt : ∀ {s : Set ℝ}, MeasurableSet s → Bornology.IsBounded s →
      volume (frontier s) = 0 →
      Tendsto (fun n => ∑ p ∈ logWindow n s, pWeight p) atTop (𝓝 (volume.real s))) :
    R.Haar ↔ ∀ U : Ultrafilter ℝ, U.toFilter ≤ atTop → rotSigma R U = kappa G := by
  have _ (n : ℝ) := rot_window_isFiniteMeasureOnCompacts R n
  have _ : IsFiniteMeasureOnCompacts (kappa G) := inferInstance
  constructor
  · intro h U hU
    have _ := rotSigma_isFiniteMeasureOnCompacts R U
    exact vague_unique (rot_vague_sigma R hpnt hU) (vague_mono h hU)
  · intro h
    exact vague_of_ultrafilter fun U hU => h U hU ▸ rot_vague_sigma R hpnt hU

lemma support_time {G : QGroup} {μ : Measure (Z G)}
    (marginal : MeasurePreserving Z.t μ volume) (s : ℝ) :
    ∃ z ∈ μ.support, Z.t z = s := by
  have hct : IsClosedMap (Z.t : Z G → ℝ) :=
    isClosedMap_fst_of_compactSpace.comp (Z.equivProd (G := G)).toHomeomorph.isClosedMap
  have hc := hct _ μ.isClosed_support
  change s ∈ Z.t '' μ.support
  apply Measure.support_subset_of_isClosed (μ := volume) hc
  · rw [← marginal.map_eq, mem_ae_map_iff marginal.measurable.aemeasurable hc.measurableSet]
    exact mem_of_superset Measure.support_mem_ae (subset_preimage_image ..)
  · rw [Measure.support_eq_univ]
    exact mem_univ _

lemma integrable_div_rotSigma {B : EvalBase} {G : QGroup}
    (R : Rotation B G) (U : Ultrafilter ℝ) (P : Profile G) (z : Z G) :
    Integrable (fun y => P (z / y)) (rotSigma R U) := by
  have _ := rotSigma_isFiniteMeasureOnCompacts R U
  let e : Z G ≃ₜ Z G :=
    let := isTopologicalGroup_Z G
    Homeomorph.divLeft z
  let Q : Profile G :=
    { toFun := fun y => P (e y)
      nonneg := fun _ => P.nonneg _
      measurable := P.measurable.comp e.continuous.measurable
      bddAbove := Profile.bddAbove_of_le P.height (fun _ => P.le_height _)
      hasCompactSupport := P.hasCompactSupport.comp_homeomorph e }
  exact Q.integrable' _

lemma rotExcess_mono {B : EvalBase} {G : QGroup} (R : Rotation B G)
    {U : Ultrafilter ℝ} {w : ℝ} {P Q : Profile G} (h : P ≤ Q) :
    rotExcess R U w P ⊆ rotExcess R U w Q :=
  fun z hz => lt_of_lt_of_le hz
    (integral_mono (integrable_div_rotSigma R U P z) (integrable_div_rotSigma R U Q z)
      (fun _ => h _))

lemma continuous_integral_div_rotSigma {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (U : Ultrafilter ℝ) {P : Profile G} (hc : Continuous P) :
    Continuous (fun z => ∫ y, P (z / y) ∂(rotSigma R U)) := by
  let := isTopologicalGroup_Z G
  have _ := rotSigma_isFiniteMeasureOnCompacts R U
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨K, hK, hz⟩ := exists_compact_mem_nhds z
  have hL := (P.hasCompactSupport.prod hK).image (continuous_fst.inv.mul continuous_snd)
  refine ContinuousOn.continuousAt (continuousOn_integral_of_compact_support
    hL ((hc.comp (continuous_fst.div' continuous_snd)).continuousOn) ?_) hz
  intro p x hp hx
  by_contra h
  exact hx ⟨(p / x, p), ⟨subset_closure h, hp⟩, by simp⟩

lemma isOpen_rotExcess {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (U : Ultrafilter ℝ) (w : ℝ) {P : Profile G} (hc : Continuous P) :
    IsOpen (rotExcess R U w P) :=
  isOpen_lt continuous_const (continuous_integral_div_rotSigma R U hc)

end Conjectures.Bsd.StFinishCore

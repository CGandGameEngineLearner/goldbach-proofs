import Mathlib.Geometry.Manifold.PartitionOfUnity
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Projection
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Splines
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith

/-!
# Absolute continuity of the transverse measure on the raw filtration

At a fixed label history, the rotation correction may survive where the
spatial weight vanishes. We approximate the weight by smooth terms in smaller
disks whose closures stay in its positive set. The approximation error is
estimated exclusively on the prelimit side, using the first moment bound.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Manifold

namespace Peres.Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ContDiff in
/-- A smooth weight for a rotation on a smaller disk. Its *closed disk*, not
just the support of the weight, is contained in the positive set of `w`. -/
structure DiskTest (w : E → ℝ) where
  center : E
  radius : ℝ
  pos : 0 < radius
  inside : closedBall center radius ⊆ {x | 0 < w x}
  weight : E → ℝ
  smooth : ContDiff ℝ ∞ weight
  compact : HasCompactSupport weight
  supported : tsupport weight ⊆ ball center radius

section Approximation

variable [FiniteDimensional ℝ E]

/-- On the compact superlevel set we interpolate the values of `w` at the
centers by a smooth partition of unity. Elsewhere the partition sums to at
most one and `w` is small. Even the original weight need only be continuous. -/
theorem exists_disk_approximation {w : E → ℝ} (hw : Continuous w)
    (hc : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (f : Fin n → DiskTest w), ∀ x, |w x - ∑ i, (f i).weight x| ≤ ε := by
  classical
  let K := {x | ε ≤ w x}
  have hk : IsCompact K := hc.isCompact.of_isClosed_subset (isClosed_le continuous_const hw)
    (fun x hx => subset_tsupport w (ne_of_gt (lt_of_lt_of_le hε hx)))
  have disk (x : K) : ∃ r : ℝ, 0 < r ∧
      closedBall x.val r ⊆ {y | 0 < w y ∧ |w y - w x.val| < ε} := by
    have ho : IsOpen {y | 0 < w y ∧ |w y - w x.val| < ε} :=
      (isOpen_lt (continuous_const (y := (0 : ℝ))) hw).inter
        (isOpen_lt (hw.sub (continuous_const (y := w x.val))).abs (continuous_const (y := ε)))
    exact nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds
      ⟨hε.trans_le x.property, by simpa using hε⟩)
  choose r hr hr' using disk
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩)
  let e := (Fintype.equivFin t).symm
  let c (i : Fin (Fintype.card t)) := (e i).val.val
  let R (i : Fin (Fintype.card t)) := r (e i).val
  have cover : K ⊆ ⋃ i, ball (c i) (R i) := by
    intro x hx
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.mp (ht hx)
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact mem_iUnion.mpr ⟨i, by simpa [c, R, hi] using hy'⟩
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, E) hk.isClosed (fun i => ball (c i) (R i)) (fun _ => isOpen_ball) cover
  have hsub (i : Fin (Fintype.card t)) : tsupport (fun x => w (c i) * p i x) ⊆ ball (c i) (R i) :=
    tsupport_mul_subset_right.trans (hp i)
  let f (i : Fin (Fintype.card t)) : DiskTest w :=
    { center := c i
      radius := R i
      pos := hr (e i).val
      inside := fun _ hy => (hr' (e i).val hy).1
      weight := fun x => w (c i) * p i x
      smooth := contDiff_const.mul (contMDiff_iff_contDiff.mp (p i).contMDiff)
      compact := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        ((hsub i).trans ball_subset_closedBall)
      supported := hsub i }
  refine ⟨(Fintype.card t), f, ?_⟩
  intro x
  change |w x - ∑ i, w (c i) * p i x| ≤ ε
  have hclose (i : Fin (Fintype.card t)) (hi : p i x ≠ 0) : |w x - w (c i)| < ε :=
    (hr' (e i).val (ball_subset_closedBall (hp i (subset_tsupport _ hi)))).2
  have hupper : ∑ i, w (c i) * p i x ≤ w x + ε := by
    calc
      _ ≤ ∑ i, (w x + ε) * p i x := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : p i x = 0
        · simp [hi]
        exact mul_le_mul_of_nonneg_right
          (by linarith only [(abs_sub_lt_iff.mp (hclose i hi)).2]) (p.nonneg i x)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (add_nonneg (hn x) hε.le)
          (by simpa only [finsum_eq_sum_of_fintype] using p.sum_le_one x)
  have hlower : w x - ε ≤ ∑ i, w (c i) * p i x := by
    by_cases hx : x ∈ K
    · have hp1 : ∑ i, p i x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one hx
      calc
        _ = ∑ i, (w x - ε) * p i x := by rw [← Finset.mul_sum, hp1, mul_one]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : p i x = 0
          · simp [hi]
          exact mul_le_mul_of_nonneg_right
            (by linarith only [(abs_sub_lt_iff.mp (hclose i hi)).1]) (p.nonneg i x)
    · exact (sub_nonpos.mpr (le_of_not_ge hx)).trans
        (Finset.sum_nonneg fun i _ => mul_nonneg (hn _) (p.nonneg i x))
  exact abs_sub_le_iff.mpr ⟨by linarith only [hlower], by linarith only [hupper]⟩

end Approximation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private theorem integrable_weight {ν : Measure Ω} {X : Ω → E} {w : E → ℝ}
    {M : Ω → ℝ} (hX : Measurable X) (hw : Continuous w) (hc : HasCompactSupport w)
    (hM : Integrable M ν) :
    Integrable (fun ω => w (X ω) * M ω) ν := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hw
  exact hM.bdd_mul (hw.measurable.comp hX).aestronglyMeasurable
    (ae_of_all _ fun ω => hC (X ω))

/-- Uniform approximation error before taking any limit in the mesh index. -/
theorem compare_integrals {ν : Measure Ω} {X : Ω → E} {w : E → ℝ}
    {M : Ω → ℝ} (hX : Measurable X) (hw : Continuous w) (hc : HasCompactSupport w)
    (hM : Integrable M ν) {k : ℕ} (f : Fin k → DiskTest w) {δ : ℝ}
    (hf : ∀ x, |w x - ∑ i, (f i).weight x| ≤ δ) :
    dist (∫ ω, w (X ω) * M ω ∂ν) (∑ i, ∫ ω, (f i).weight (X ω) * M ω ∂ν)
      ≤ δ * ∫ ω, |M ω| ∂ν := by
  have hi (i : Fin k) (_ : i ∈ (Finset.univ : Finset (Fin k))) :
      Integrable (fun ω => (f i).weight (X ω) * M ω) ν :=
    integrable_weight hX (f i).smooth.continuous (f i).compact hM
  rw [dist_eq_norm, ← integral_finsetSum _ hi,
    ← integral_sub (integrable_weight hX hw hc hM) (integrable_finsetSum _ hi),
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hM.abs.const_mul δ)
  refine ae_of_all _ fun ω => ?_
  rw [← Finset.sum_mul, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)

/-- A bounded first moment suffices to extend vanishing from all small-disk
rotations to a fixed spatial weight. The measures may vary with the mesh. -/
theorem tendsto_zero_of_disk_tests [FiniteDimensional ℝ E]
    {νn : ℕ → Measure Ω} {M : ℕ → Ω → ℝ} {X : Ω → E} {w : E → ℝ} {C : ℝ}
    (hX : Measurable X) (hw : Continuous w) (hc : HasCompactSupport w)
    (hn : ∀ x, 0 ≤ w x) (hM : ∀ n, Integrable (M n) (νn n))
    (hC : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C)
    (hsmall : ∀ f : DiskTest w, Tendsto
      (fun n => ∫ ω, f.weight (X ω) * M n ω ∂νn n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, w (X ω) * M n ω ∂νn n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim : Tendsto (fun δ : ℝ => δ * C) (𝓝[>] 0) (𝓝 (0 * C)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const C)
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * C < ε / 2 :=
    (eventually_mem_nhdsWithin.and
      (hlim.eventually_lt_const (by simpa using half_pos hε))).exists
  obtain ⟨k, f, hf⟩ := exists_disk_approximation hw hc hn hδ
  have hsum : Tendsto (fun n => ∑ i, ∫ ω, (f i).weight (X ω) * M n ω ∂νn n)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => hsmall (f i)))
  filter_upwards [Metric.tendsto_nhds.mp hsum _ (half_pos hε)] with n hnear
  have hcmp := (compare_integrals hX hw hc (hM n) f hf).trans
    (mul_le_mul_of_nonneg_left (hC n) hδ.le)
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hcmp.trans_lt hδC) hnear).trans_eq (add_halves ε))

/-- Rotation identity on one disk for bounded exterior tests. The expression
`value` includes the correction, and no factor of `w` is assumed in it. -/
structure RotationLaw (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) (exterior : MeasurableSpace Ω) (w : E → ℝ) where
  value : Ω → ℝ
  integrable : Integrable value ν
  limit : ∀ Y : Ω → ℝ, Measurable[exterior] Y → (∃ A, ∀ ω, |Y ω| ≤ A) →
    Tendsto (fun n => ∫ ω, w (X ω) * (Y ω * M n ω) ∂νn n) atTop
      (𝓝 (∫ ω, Y ω * value ω ∂ν))

/-- The finer exterior must provide a single bounded version of the coarse
test for all the laws. A version valid just under the limiting law would
not suffice on the left of the rotation identity. -/
def Recovers (ν : Measure Ω) (νn : ℕ → Measure Ω)
    (coarse fine : MeasurableSpace Ω) : Prop :=
  ∀ Y : Ω → ℝ, Measurable[coarse] Y → (∃ A, ∀ ω, |Y ω| ≤ A) →
    ∃ Z : Ω → ℝ, Measurable[fine] Z ∧ (∃ A, ∀ ω, |Z ω| ≤ A) ∧
      Y =ᵐ[ν] Z ∧ ∀ n, Y =ᵐ[νn n] Z

namespace Recovers

variable {ν : Measure Ω} {νn : ℕ → Measure Ω} {coarse fine : MeasurableSpace Ω}

theorem of_le (h : coarse ≤ fine) : Recovers ν νn coarse fine :=
  fun Y hY hb => ⟨Y, hY.mono h le_rfl, hb, EventuallyEq.rfl, fun _ => EventuallyEq.rfl⟩

/-- A measurable representative of the coarse observation under each law
suffices. After factorization we enforce the original bound also off the
range of the coarse observation. -/
theorem of_observation {S : Type*} [mS : MeasurableSpace S] {x y : Ω → S}
    (hgen : coarse ≤ mS.comap x) (hread : Measurable[fine] y)
    (he : x =ᵐ[ν] y) (hen : ∀ n, x =ᵐ[νn n] y) : Recovers ν νn coarse fine := by
  intro Y hY hb
  obtain ⟨A, hA⟩ := hb
  obtain ⟨g, hg, rfl⟩ := (hY.mono hgen le_rfl).exists_eq_measurable_comp
  let G (s : S) := if |g s| ≤ A then g s else 0
  have hG : Measurable G :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hg) measurable_const) hg measurable_const
  have hGx : g ∘ x = G ∘ x := by
    funext ω
    exact (ite_eq_left (hA ω)).symm
  refine ⟨G ∘ y, hG.comp hread, ⟨|A|, fun ω => ?_⟩, ?_, ?_⟩
  · change |G (y ω)| ≤ |A|
    unfold G
    split
    · exact le_trans (by assumption) (le_abs_self _)
    · exact abs_zero.trans_le (abs_nonneg _)
  · rw [hGx]
    exact he.fun_comp G
  · intro n
    rw [hGx]
    exact (hen n).fun_comp G

/-- In the marked setting the nested projection identity only needs to hold
under the common dominating base law. No exceptional set uniform over
uncountably many disks is required. -/
theorem of_dominated {B S : Type*} [MeasurableSpace B] [mS : MeasurableSpace S]
    {base : Ω → B} {ρ : Measure B} {x y : B → S}
    (hb : Measurable[mΩ] base) (hdom : @Measure.map Ω B mΩ _ base ν ≤ ρ)
    (hdomn : ∀ n, @Measure.map Ω B mΩ _ base (νn n) ≤ ρ)
    (hgen : coarse ≤ mS.comap (x ∘ base)) (hread : Measurable[fine] (y ∘ base))
    (he : x =ᵐ[ρ] y) : Recovers ν νn coarse fine :=
  of_observation hgen hread (ae_eq_comp hb.aemeasurable (he.filter_mono (ae_mono hdom)))
    (fun n => ae_eq_comp hb.aemeasurable (he.filter_mono (ae_mono (hdomn n))))

theorem trans {middle : MeasurableSpace Ω} (h : Recovers ν νn coarse middle)
    (k : Recovers ν νn middle fine) : Recovers ν νn coarse fine := by
  intro Y hY hb
  obtain ⟨U, hU, hbU, h₁, h₁n⟩ := h Y hY hb
  obtain ⟨Z, hZ, hbZ, h₂, h₂n⟩ := k U hU hbU
  exact ⟨Z, hZ, hbZ, h₁.trans h₂, fun n => (h₁n n).trans (h₂n n)⟩

/-- Events admitting one fine-measurable version simultaneously under
the limit and all approximants form a σ-field. -/
private abbrev events (ν : Measure[mΩ] Ω) (νn : ℕ → Measure[mΩ] Ω)
    (fine : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t : Set Ω, MeasurableSet[fine] t ∧
    s =ᵐ[ν] t ∧ ∀ n, s =ᵐ[νn n] t
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω fine, by rfl,
    fun _ => by rfl⟩
  measurableSet_compl := by
    rintro _ ⟨t, ht, he, hen⟩
    exact ⟨tᶜ, ht.compl, he.compl, fun n => (hen n).compl⟩
  measurableSet_iUnion := by
    intro s hs
    choose t ht he hen using hs
    have hu (ρ : Measure[mΩ] Ω) (h : ∀ i, s i =ᵐ[ρ] t i) :
        (⋃ i, s i) =ᵐ[ρ] ⋃ i, t i := by
      filter_upwards [ae_all_iff.mpr h] with ω hω
      simp only [mem_iUnion]
      exact exists_congr hω
    exact ⟨⋃ i, t i, MeasurableSet.iUnion ht, hu ν he, fun n => hu (νn n) (fun i => hen i n)⟩

private theorem le_events (h : Recovers ν νn coarse fine) :
    coarse ≤ events ν νn fine := by
  intro s hs
  have hb : ∃ A, ∀ ω, |s.indicator (fun _ => (1 : ℝ)) ω| ≤ A := by
    refine ⟨1, fun ω => ?_⟩
    by_cases hω : ω ∈ s <;> simp [hω]
  obtain ⟨Y, hY, _, he, hen⟩ := h _ (measurable_const.indicator hs) hb
  have hh (ρ : Measure[mΩ] Ω) (h : s.indicator (fun _ => (1 : ℝ)) =ᵐ[ρ] Y) :
      s =ᵐ[ρ] Y ⁻¹' {1} := by
    filter_upwards [h] with ω hω
    by_cases hw : ω ∈ s <;> simp [← hω, hw]
  exact ⟨_, hY (measurableSet_singleton 1), hh _ he, fun n => hh _ (hen n)⟩

private theorem version (h : coarse ≤ events ν νn fine) (Y : Ω → ℝ)
    (hm : StronglyMeasurable[coarse] Y) :
    ∃ Z : Ω → ℝ, StronglyMeasurable[fine] Z ∧ Y =ᵐ[ν] Z ∧ ∀ n, Y =ᵐ[νn n] Z := by
  classical
  induction Y, hm using StronglyMeasurable.induction' with
  | const z => exact ⟨fun _ => z, stronglyMeasurable_const, EventuallyEq.rfl,
      fun _ => EventuallyEq.rfl⟩
  | @pcw f g s _ _ hs hf hg =>
    obtain ⟨t, ht, hst, hstn⟩ := h _ hs
    obtain ⟨a, ha, hfa, hfan⟩ := hf
    obtain ⟨b, hb, hgb, hgbn⟩ := hg
    have he (ρ : Measure[mΩ] Ω) (hs : s =ᵐ[ρ] t) (hf : f =ᵐ[ρ] a) (hg : g =ᵐ[ρ] b) :
        s.piecewise f g =ᵐ[ρ] t.piecewise a b := by
      filter_upwards [hs, hf, hg] with ω hsω hfω hgω
      simp only [Set.piecewise, hsω, hfω, hgω]
    exact ⟨_, ha.piecewise ht hb, he _ hst hfa hgb,
      fun n => he _ (hstn n) (hfan n) (hgbn n)⟩
  | @lim f g _ _ ih ht =>
    choose Z hZ he hen using ih
    have eq (ρ : Measure[mΩ] Ω) (h : ∀ k, f k =ᵐ[ρ] Z k) :
        g =ᵐ[ρ] (fun ω => limUnder atTop (Z · ω)) := by
      filter_upwards [ae_all_iff.mpr h] with ω hω
      exact ((ht ω).congr' (Eventually.of_forall hω)).limUnder_eq.symm
    exact ⟨_, StronglyMeasurable.limUnder hZ, eq _ he, fun n => eq _ (fun k => hen k n)⟩

/-- Earlier exterior data can be retained explicitly. A joint version
exists for every test of the joined σ-field, even if nested projection
identities hold only almost surely for each pair of disks. -/
theorem iSup {ι : Sort*} {m : ι → MeasurableSpace Ω}
    (h : ∀ i, Recovers ν νn (m i) fine) : Recovers ν νn (⨆ i, m i) fine := by
  intro Y hY hb
  obtain ⟨Z, hZ, he, hen⟩ := version (iSup_le fun i => (h i).le_events) Y hY.stronglyMeasurable
  have hr : Recovers ν νn ((inferInstance : MeasurableSpace ℝ).comap Y) fine :=
    of_observation le_rfl hZ.measurable he hen
  exact hr Y (comap_measurable Y) hb

end Recovers

/-- Transfer a fixed-disk formula to the original exterior σ-field using
versions valid for the entire sequence. -/
def RotationLaw.transfer {ν : Measure Ω} {νn : ℕ → Measure Ω} {X : Ω → E}
    {M : ℕ → Ω → ℝ} {coarse fine : MeasurableSpace Ω} {w : E → ℝ}
    (D : RotationLaw ν νn X M fine w) (h : Recovers ν νn coarse fine) :
    RotationLaw ν νn X M coarse w where
  value := D.value
  integrable := D.integrable
  limit := by
    intro Y hY hb
    obtain ⟨Z, hZ, hZb, he, hen⟩ := h Y hY hb
    have hr : (∫ ω, Y ω * D.value ω ∂ν) = ∫ ω, Z ω * D.value ω ∂ν :=
      integral_congr_ae (he.mul EventuallyEq.rfl)
    rw [hr]
    refine (D.limit Z hZ hZb).congr' (Eventually.of_forall fun n => integral_congr_ae ?_)
    filter_upwards [hen n] with ω hω
    rw [hω]

/-- Input at one label. The exterior of every smaller disk determines the
original exterior tests. The small-disk expression may be nonzero throughout
the closed disk, even off the support of the smooth test. -/
structure Branch (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) where
  exterior : MeasurableSpace Ω
  le : exterior ≤ mΩ
  weight : E → ℝ
  continuous : Continuous weight
  compact : HasCompactSupport weight
  nonneg : ∀ x, 0 ≤ weight x
  whole : RotationLaw ν νn X M exterior weight
  smaller : E → ℝ → MeasurableSpace Ω
  nested : ∀ c r, 0 < r → closedBall c r ⊆ {x | 0 < weight x} →
    Recovers ν νn exterior (smaller c r)
  localLaw : ∀ f : DiskTest weight,
    RotationLaw ν νn X M (smaller f.center f.radius) f.weight
  outside : ∀ f : DiskTest weight, ∀ᵐ ω ∂ν,
    X ω ∉ closedBall f.center f.radius → (localLaw f).value ω = 0

variable {ν : Measure Ω} {νn : ℕ → Measure Ω} {X : Ω → E} {M : ℕ → Ω → ℝ} {C : ℝ}

namespace Branch

variable (b : Branch ν νn X M)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The right-hand side for every smaller rotation vanishes on a test which
is zero on the positive-weight region of the original label. -/
theorem tendsto_zero_on_disk (f : DiskTest b.weight) {Y : Ω → ℝ}
    (hY : Measurable[b.exterior] Y) (hbound : ∃ A, ∀ ω, |Y ω| ≤ A)
    (hzero : ∀ᵐ ω ∂ν, 0 < b.weight (X ω) → Y ω = 0) :
    Tendsto (fun n => ∫ ω, f.weight (X ω) * (Y ω * M n ω) ∂νn n) atTop (𝓝 0) := by
  have hm := b.nested f.center f.radius f.pos f.inside
  have hz : (∫ ω, Y ω * (b.localLaw f).value ω ∂ν) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [b.outside f, hzero] with ω hout hy
    by_cases hx : X ω ∈ closedBall f.center f.radius
    · exact mul_eq_zero_of_left (hy (f.inside hx)) _
    · exact mul_eq_zero_of_right _ (hout hx)
  rw [← hz]
  exact ((b.localLaw f).transfer hm).limit Y hY hbound

/-- No uniform integrability of `M` is needed. Only the error in the
prelimit integral uses the first moment, with the fixed bound on `Y`. -/
theorem null_test [FiniteDimensional ℝ E] (hX : Measurable X)
    (hM : ∀ n, Integrable (M n) (νn n)) (hC : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C)
    {Y : Ω → ℝ} (hY : Measurable[b.exterior] Y) (hbound : ∃ A, ∀ ω, |Y ω| ≤ A)
    (hzero : ∀ᵐ ω ∂ν, 0 < b.weight (X ω) → Y ω = 0) :
    (∫ ω, Y ω * b.whole.value ω ∂ν) = 0 := by
  refine tendsto_nhds_unique (b.whole.limit Y hY hbound) ?_
  obtain ⟨A, hA⟩ := hbound
  have hm (n) : Integrable (fun ω => Y ω * M n ω) (νn n) :=
    (hM n).bdd_mul (hY.mono b.le le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hA ω))
  have hb (n) : ∫ ω, |Y ω * M n ω| ∂νn n ≤ |A| * C := by
    calc
      _ ≤ ∫ ω, |A| * |M n ω| ∂νn n := by
        apply integral_mono (hm n).abs ((hM n).abs.const_mul _)
        intro ω
        simp only [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hA ω).trans (le_abs_self _)) (abs_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)
  exact tendsto_zero_of_disk_tests hX b.continuous b.compact b.nonneg hm hb
    (fun f => b.tendsto_zero_on_disk f hY ⟨A, hA⟩ hzero)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem indicator_test {s : Set Ω} (hs : MeasurableSet[b.exterior] s) :
    Measurable[b.exterior] (s.indicator (fun _ => (1 : ℝ))) ∧
    ∃ A, ∀ ω, |s.indicator (fun _ => (1 : ℝ)) ω| ≤ A := by
  refine ⟨measurable_const.indicator hs, 1, ?_⟩
  intro ω
  by_cases h : ω ∈ s <;> simp [h]

private theorem integral_indicator_test {s : Set Ω} (hs : MeasurableSet s)
    (ρ : Measure Ω) (F : Ω → ℝ) :
    (∫ ω, s.indicator (fun _ => (1 : ℝ)) ω * F ω ∂ρ) = ∫ ω in s, F ω ∂ρ := by
  simp only [← Set.indicator_mul_left, one_mul, integral_indicator hs]

omit [MeasurableSpace E] [BorelSpace E] in
theorem event_limit {s : Set Ω} (hs : MeasurableSet[b.exterior] s) :
    Tendsto (fun n => ∫ ω in s, b.weight (X ω) * M n ω ∂νn n) atTop
      (𝓝 (∫ ω in s, b.whole.value ω ∂ν)) := by
  obtain ⟨hm, hb⟩ := b.indicator_test hs
  have h := b.whole.limit _ hm hb
  have hs' := b.le s hs
  rw [integral_indicator_test hs'] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp_rw [mul_left_comm (b.weight _)]
  exact integral_indicator_test hs' (νn n) _

/-- Every raw exterior event of zero spatial mass has zero signed mass.
The unrestricted signed density itself need not vanish pointwise there. -/
theorem null_event [FiniteDimensional ℝ E] [IsFiniteMeasure ν] (hX : Measurable X)
    (hM : ∀ n, Integrable (M n) (νn n)) (hC : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C)
    {s : Set Ω} (hs : MeasurableSet[b.exterior] s)
    (hz : (∫ ω in s, b.weight (X ω) ∂ν) = 0) :
    (∫ ω in s, b.whole.value ω ∂ν) = 0 := by
  have hi : Integrable (fun ω => b.weight (X ω)) ν := by
    simpa only [mul_one] using integrable_weight hX b.continuous b.compact
      (integrable_const (μ := ν) (1 : ℝ))
  have hvan := (integral_eq_zero_iff_of_nonneg (fun ω => b.nonneg (X ω))
    hi.integrableOn).mp hz
  obtain ⟨hm, hb⟩ := b.indicator_test hs
  rw [← integral_indicator_test (b.le _ hs)]
  apply b.null_test hX hM hC hm hb
  filter_upwards [(ae_restrict_iff' (b.le _ hs)).mp hvan] with ω hω
  intro hp
  exact Set.indicator_of_notMem (fun h => hp.ne' (hω h)) _

/-- Record additional past observations whenever the terminal exterior
recovers them under all laws. This keeps the σ-fields literally nested
without forcing pointwise identities between versions of projections. -/
def observe (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (h : Recovers ν νn m b.exterior) : Branch ν νn X M where
  exterior := m
  le := hm
  weight := b.weight
  continuous := b.continuous
  compact := b.compact
  nonneg := b.nonneg
  whole := b.whole.transfer h
  smaller := b.smaller
  nested := fun c r hr hs => h.trans (b.nested c r hr hs)
  localLaw := b.localLaw
  outside := b.outside

end Branch

/-- The fixed-disk weak identity with the auxiliary slope set to zero.
The correction `R` is zero-extended outside the disk. It is not multiplied
by the spatial weight. The scalar test convention matches the left side of
the localized rotation formula. -/
structure DiskRotation (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) (p : Ω → ℝ) (exterior : MeasurableSpace Ω)
    (c : E) (r : ℝ) (w : E → ℝ) where
  h : Ω → ℝ
  g : Ω → ℝ
  R : Ω → ℝ
  outside : ∀ᵐ ω ∂ν, X ω ∉ closedBall c r → R ω = 0
  integrable : Integrable (fun ω => w (X ω) * (g ω - p ω * h ω) + p ω * R ω) ν
  limit : ∀ Y : Ω → ℝ, Measurable[exterior] Y → (∃ A, ∀ ω, |Y ω| ≤ A) →
    Tendsto (fun n => ∫ ω, Y ω * w (X ω) * M n ω ∂νn n) atTop
      (𝓝 (∫ ω, Y ω * (w (X ω) * (g ω - p ω * h ω) + p ω * R ω) ∂ν))

namespace DiskRotation

variable {p : Ω → ℝ} {ext : MeasurableSpace Ω} {c : E} {r : ℝ} {w : E → ℝ}
    (D : DiskRotation ν νn X M p ext c r w)

def law : RotationLaw ν νn X M ext w where
  value := fun ω => w (X ω) * (D.g ω - p ω * D.h ω) + p ω * D.R ω
  integrable := D.integrable
  limit := by
    intro Y hY hbound
    refine (D.limit Y hY hbound).congr' (Eventually.of_forall fun n => ?_)
    simp only [mul_comm (Y _) (w _), mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] in
theorem law_outside (hs : tsupport w ⊆ ball c r) :
    ∀ᵐ ω ∂ν, X ω ∉ closedBall c r → D.law.value ω = 0 := by
  filter_upwards [D.outside] with ω hR hx
  have hw : w (X ω) = 0 := by
    by_contra h
    exact hx (ball_subset_closedBall (hs (subset_tsupport w h)))
  simp only [law, hw, hR hx, zero_mul, mul_zero, add_zero]

end DiskRotation

/-- Exterior data and fixed-weight rotation laws for disks compactly
contained in a domain. Nestedness concerns the disks themselves and
makes no reference to the support of any label. -/
structure DiskFamily (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) (p : Ω → ℝ) (domain : Set E) where
  exterior : E → ℝ → MeasurableSpace Ω
  le : ∀ c r, exterior c r ≤ mΩ
  nested : ∀ c r d s, 0 < r → closedBall c r ⊆ domain → 0 < s →
    closedBall d s ⊆ ball c r → Recovers ν νn (exterior c r) (exterior d s)
  rotate : ∀ c r, 0 < r → closedBall c r ⊆ domain →
    ∀ w, ContDiff ℝ 3 w → HasCompactSupport w → tsupport w ⊆ ball c r →
      DiskRotation ν νn X M p (exterior c r) c r w

/-- Construct a branch for any nonnegative compactly supported C³ weight.
Every disk used in the approximation lies inside the original rotation disk,
so both the exterior measurability and the vanishing off the smaller disk
follow from the common family. -/
def DiskFamily.branch {p : Ω → ℝ} {domain : Set E}
    (F : DiskFamily ν νn X M p domain) {c : E} {r : ℝ}
    (hr : 0 < r) (hd : closedBall c r ⊆ domain) {w : E → ℝ}
    (hw : ContDiff ℝ 3 w) (hc : HasCompactSupport w) (hn : ∀ x, 0 ≤ w x)
    (hs : tsupport w ⊆ ball c r) : Branch ν νn X M := by
  have hpos : {x | 0 < w x} ⊆ ball c r :=
    fun x hx => hs (subset_tsupport w (ne_of_gt hx))
  let sub (f : DiskTest w) := F.rotate f.center f.radius f.pos
    (f.inside.trans (hpos.trans (ball_subset_closedBall.trans hd))) f.weight
    (f.smooth.of_le (by norm_num)) f.compact f.supported
  exact
    { exterior := F.exterior c r
      le := F.le c r
      weight := w
      continuous := hw.continuous
      compact := hc
      nonneg := hn
      whole := (F.rotate c r hr hd w hw hc hs).law
      smaller := F.exterior
      nested := fun d s hs' hsub => F.nested c r d s hr hd hs' (hsub.trans hpos)
      localLaw := fun f => (sub f).law
      outside := fun f => (sub f).law_outside f.supported }

variable {Γ : Type*}

/-- A fixed history is inserted into a marked sample by `tag`. The preimage
of every raw event is therefore an exterior event. The coefficient represents
the product of the backward transition probabilities and may be zero. -/
structure History (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) (raw : MeasurableSpace Γ) where
  branch : Branch ν νn X M
  coeff : ℝ
  coeff_nonneg : 0 ≤ coeff
  tag : Ω → Γ
  measurable_tag : Measurable[branch.exterior, raw] tag

namespace History

variable {raw : MeasurableSpace Γ} (h : History ν νn X M raw)

/-- Unsigned mass of a raw event contributed by this history. -/
def mass (s : Set Γ) : ℝ :=
  h.coeff * ∫ ω in h.tag ⁻¹' s, h.branch.weight (X ω) ∂ν

/-- The same history's prelimit signed integral. -/
def pre (s : Set Γ) (n : ℕ) : ℝ :=
  h.coeff * ∫ ω in h.tag ⁻¹' s, h.branch.weight (X ω) * M n ω ∂νn n

/-- Pushforward of the entire integrable rotation expression. -/
def signed : @SignedMeasure Γ raw :=
  h.coeff • (ν.withDensityᵥ h.branch.whole.value).map h.tag

omit [MeasurableSpace E] [BorelSpace E] in
theorem mass_nonneg (s : Set Γ) : 0 ≤ h.mass s :=
  mul_nonneg h.coeff_nonneg (integral_nonneg (fun ω => h.branch.nonneg (X ω)))

omit [MeasurableSpace E] [BorelSpace E] in
theorem signed_apply {s : Set Γ} (hs : MeasurableSet[raw] s) :
    h.signed s = h.coeff * ∫ ω in h.tag ⁻¹' s, h.branch.whole.value ω ∂ν := by
  have hm := h.measurable_tag.mono h.branch.le le_rfl
  rw [signed, smul_apply, VectorMeasure.map_apply _ hm hs,
    withDensityᵥ_apply h.branch.whole.integrable (hm hs), smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tendsto_signed {s : Set Γ} (hs : MeasurableSet[raw] s) :
    Tendsto (h.pre s) atTop (𝓝 (h.signed s)) := by
  rw [h.signed_apply hs]
  exact (h.branch.event_limit (h.measurable_tag hs)).const_mul h.coeff

/-- Absolute continuity within one history, including zero transition weights. -/
theorem signed_zero [FiniteDimensional ℝ E] [IsFiniteMeasure ν] (hX : Measurable X)
    (hM : ∀ n, Integrable (M n) (νn n)) (hC : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C)
    {s : Set Γ} (hs : MeasurableSet[raw] s) (hz : h.mass s = 0) :
    h.signed s = 0 := by
  rw [h.signed_apply hs]
  rcases mul_eq_zero.mp hz with hcoeff | hmass
  · exact mul_eq_zero_of_left hcoeff _
  · exact mul_eq_zero_of_right _ (h.branch.null_event hX hM hC (h.measurable_tag hs) hmass)

/-- Probability of this history conditional on the unlabelled sample. -/
def probability (ω : Ω) : ℝ := h.coeff * h.branch.weight (X ω)

omit [MeasurableSpace E] [BorelSpace E] in
theorem probability_nonneg (ω : Ω) : 0 ≤ h.probability ω :=
  mul_nonneg h.coeff_nonneg (h.branch.nonneg _)

theorem measurable_probability (hX : Measurable X) : Measurable h.probability :=
  (h.branch.continuous.measurable.comp hX).const_mul h.coeff

/-- Unlabelled marginal associated with a raw event `s` and this history. -/
def weighted (ρ : Measure Ω) (s : Set Γ) : Measure Ω :=
  (ρ.restrict (h.tag ⁻¹' s)).withDensity (fun ω => ENNReal.ofReal (h.probability ω))

theorem integrable_weighted (hX : Measurable X) {ρ : Measure Ω} (s : Set Γ)
    {F : Ω → ℝ} (hF : Integrable F ρ) : Integrable F (h.weighted ρ s) := by
  rw [weighted, integrable_withDensity_iff_integrable_smul'
    (h.measurable_probability hX).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.probability_nonneg _), smul_eq_mul, probability, mul_assoc]
  exact ((integrable_weight hX h.branch.continuous h.branch.compact hF).const_mul _).integrableOn

theorem integral_weighted (hX : Measurable X) (ρ : Measure Ω) (s : Set Γ)
    (F : Ω → ℝ) :
    (∫ ω, F ω ∂h.weighted ρ s) =
      h.coeff * ∫ ω in h.tag ⁻¹' s, h.branch.weight (X ω) * F ω ∂ρ := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul
    (h.measurable_probability hX).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.probability_nonneg _), smul_eq_mul, probability, mul_assoc]
  exact integral_const_mul _ _

end History

variable {raw : MeasurableSpace Γ} {mΓ : MeasurableSpace Γ}
variable {μ : Measure[mΓ] Γ} {μn : ℕ → Measure[mΓ] Γ} {π : Γ → Ω}

/-- The finite histories at one resolution. Only finitely many last labels
can occur in a bounded window, each with finitely many ancestors. -/
structure Level (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E) (M : ℕ → Ω → ℝ)
    (raw : MeasurableSpace Γ) where
  count : ℕ
  entry : Fin count → History ν νn X M raw

namespace Level

variable (L : Level ν νn X M raw)

/-- The history kernel identity for unsigned laws, where `π` forgets the
labels. This is required for the limit and for each prelimit. In particular
it makes no assertion about integrals of the transverse observable. -/
structure Law (π : Γ → Ω) (μ : Measure[mΓ] Γ) (ρ : Measure Ω) : Prop where
  measurable : Measurable[mΓ] π
  normalized : ∀ᵐ ω ∂ρ, ∑ i, (L.entry i).probability ω = 1
  split : ∀ s, MeasurableSet[raw] s →
    (μ.restrict s).map π = ∑ i, (L.entry i).weighted ρ s

/-- Summing the kernel recovers the original law, including all ordinary
unlabelled observables such as the absolute first moment. -/
theorem map_eq (hX : Measurable X) {ρ : Measure Ω} (hlaw : L.Law π μ ρ) :
    μ.map π = ρ := by
  have h := hlaw.split univ MeasurableSet.univ
  simp only [Measure.restrict_univ, History.weighted, preimage_univ] at h
  rw [h]
  ext s hs
  rw [sum_apply]
  simp only [withDensity_apply _ hs]
  have hm (i : Fin L.count) (_ : i ∈ (Finset.univ : Finset (Fin L.count))) :=
    ((L.entry i).measurable_probability hX).ennreal_ofReal
  rw [← lintegral_finsetSum _ hm, ← setLIntegral_one (μ := ρ) s]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hlaw.normalized] with ω hω
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (L.entry i).probability_nonneg ω),
    hω, ENNReal.ofReal_one]

theorem setIntegral (hX : Measurable X) {ρ : Measure Ω} (hlaw : L.Law π μ ρ)
    {s : Set Γ} (hs : MeasurableSet[raw] s) {F : Ω → ℝ} (hF : Integrable F ρ) :
    (∫ γ in s, F (π γ) ∂μ) =
      ∑ i, (L.entry i).coeff * ∫ ω in (L.entry i).tag ⁻¹' s,
        (L.entry i).branch.weight (X ω) * F ω ∂ρ := by
  have hi : Integrable F ((μ.restrict s).map π) :=
    hF.mono_measure ((Measure.map_mono Measure.restrict_le_self hlaw.measurable).trans_eq
      (L.map_eq hX hlaw))
  rw [← integral_map hlaw.measurable.aemeasurable hi.aestronglyMeasurable, hlaw.split s hs]
  rw [integral_finsetSum_measure (fun i _ => (L.entry i).integrable_weighted hX s hF)]
  exact Finset.sum_congr rfl fun i _ => (L.entry i).integral_weighted hX ρ s F

theorem mass_eq [IsFiniteMeasure ν] (hX : Measurable X) (hlaw : L.Law π μ ν)
    {s : Set Γ} (hs : MeasurableSet[raw] s) :
    μ.real s = ∑ i, (L.entry i).mass s := by
  simpa only [History.mass, setIntegral_const, smul_eq_mul, mul_one] using
    L.setIntegral hX hlaw hs (integrable_const (1 : ℝ))

/-- The finite sum of pushforwards is a countably additive signed measure
on the raw σ-field. -/
def signed : @SignedMeasure Γ raw := ∑ i, (L.entry i).signed

theorem tendsto_signed (hX : Measurable X) (hM : ∀ n, Integrable (M n) (νn n))
    (hlaw : ∀ n, L.Law π (μn n) (νn n)) (s : Set Γ) (hs : MeasurableSet[raw] s) :
    Tendsto (fun n => ∫ γ in s, M n (π γ) ∂μn n) atTop (𝓝 (L.signed s)) := by
  rw [signed, sum_apply]
  refine (tendsto_finsetSum Finset.univ (fun i _ => (L.entry i).tendsto_signed hs)).congr'
    (Eventually.of_forall fun n => ?_)
  exact (L.setIntegral hX (hlaw n) hs (hM n)).symm

/-- Absolute continuity on the raw σ-field. Positivity of the *unsigned*
history masses forces them to vanish individually on any null event. -/
theorem absolutelyContinuous [FiniteDimensional ℝ E] [IsFiniteMeasure ν] (hle : raw ≤ mΓ)
    (hX : Measurable X) (hM : ∀ n, Integrable (M n) (νn n))
    (hC : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C) (hlaw : L.Law π μ ν) :
    L.signed ≪ᵥ (μ.trim hle).toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun s hs hnull => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs, trim_measurableSet_eq hle hs] at hnull
  have hsum : ∑ i, (L.entry i).mass s = 0 := by
    rw [← L.mass_eq hX hlaw hs, measureReal_def, hnull, ENNReal.toReal_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (L.entry i).mass_nonneg s)).mp hsum
  rw [signed, sum_apply]
  exact Finset.sum_eq_zero fun i hi => (L.entry i).signed_zero hX hM hC hs (hz i hi)

/-- Reading the finite history is part of the raw information. Inserting a
fixed history reads back that same history. -/
structure Coding where
  read : Γ → Fin L.count
  visible : ∀ i, MeasurableSet[raw] {γ | read γ = i}
  identifies : ∀ i ω, read ((L.entry i).tag ω) = i

namespace Coding

variable {L : Level ν νn X M raw} (D : L.Coding)

def atom (i : Fin L.count) : Set Γ := {γ | D.read γ = i}

omit [MeasurableSpace E] [BorelSpace E] in
theorem tag_same (i : Fin L.count) : (L.entry i).tag ⁻¹' D.atom i = univ :=
  Set.eq_univ_of_forall fun ω => D.identifies i ω

omit [MeasurableSpace E] [BorelSpace E] in
theorem tag_other {i k : Fin L.count} (hne : k ≠ i) :
    (L.entry k).tag ⁻¹' D.atom i = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun ω hω => hne ((D.identifies k ω).symm.trans hω)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Derive the history law from the usual probabilities of the individual
histories over the base. The raw event need only be determined almost surely
by the unlabelled sample and the history. -/
theorem law_of_atoms (hle : raw ≤ mΓ) {ρ : Measure Ω} (hπ : Measurable[mΓ] π)
    (hprob : ∀ᵐ ω ∂ρ, ∑ i, (L.entry i).probability ω = 1)
    (hatom : ∀ i, (μ.restrict (D.atom i)).map π =
      ρ.withDensity (fun ω => ENNReal.ofReal ((L.entry i).probability ω)))
    (hread : ∀ s, MeasurableSet[raw] s →
      ∀ᵐ γ ∂μ, γ ∈ s ↔ (L.entry (D.read γ)).tag (π γ) ∈ s) :
    L.Law π μ ρ := by
  refine ⟨hπ, hprob, fun s hs => ?_⟩
  have hpart : s = ⋃ i, s ∩ D.atom i := by
    ext γ
    exact ⟨fun h => mem_iUnion.mpr ⟨D.read γ, h, rfl⟩,
      fun h => (mem_iUnion.mp h).elim fun _ hi => hi.1⟩
  have hd : Pairwise (Function.onFun Disjoint (fun i => s ∩ D.atom i)) := by
    intro i k hne
    refine Set.disjoint_left.mpr fun γ hi hk => ?_
    exact hne ((show D.read γ = i from hi.2).symm.trans hk.2)
  have hm (i) : MeasurableSet[mΓ] (s ∩ D.atom i) :=
    (hle s hs).inter (hle _ (D.visible i))
  conv_lhs => rw [hpart, Measure.restrict_iUnion hd hm, Measure.map_sum hπ.aemeasurable,
    Measure.sum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := (L.entry i).branch.le _ ((L.entry i).measurable_tag hs)
  have he : s ∩ D.atom i =ᵐ[μ] π ⁻¹' ((L.entry i).tag ⁻¹' s) ∩ D.atom i := by
    filter_upwards [hread s hs] with γ hγ
    by_cases hi : D.read γ = i
    · rw [hi] at hγ
      exact and_congr hγ Iff.rfl
    · exact iff_of_false (fun h => hi h.2) (fun h => hi h.2)
  rw [Measure.restrict_congr_set he, ← Measure.restrict_restrict (hπ ht),
    ← Measure.restrict_map hπ ht, hatom i, restrict_withDensity ht]
  rfl

/-- Restricting to a particular history isolates a single term of the mass. -/
theorem mass_on_atom [IsFiniteMeasure ν] (hX : Measurable X) (hlaw : L.Law π μ ν)
    (i : Fin L.count) (s : Set Γ) (hs : MeasurableSet[raw] s) :
    μ.real (s ∩ D.atom i) =
      ∫ ω in (L.entry i).tag ⁻¹' s, (L.entry i).probability ω ∂ν := by
  have hs' : MeasurableSet[raw] (s ∩ D.atom i) := hs.inter (D.visible i)
  rw [L.mass_eq hX hlaw hs', Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [History.mass, preimage_inter, D.tag_same, inter_univ, ← integral_const_mul]
    rfl
  · intro k _ hki
    rw [History.mass, preimage_inter, D.tag_other hki, inter_empty, setIntegral_empty, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The corresponding signed identity includes the entire rotation expression. -/
theorem signed_on_atom (i : Fin L.count) (s : Set Γ) (hs : MeasurableSet[raw] s) :
    L.signed (s ∩ D.atom i) =
      ∫ ω in (L.entry i).tag ⁻¹' s,
        (L.entry i).coeff * (L.entry i).branch.whole.value ω ∂ν := by
  have hs' : MeasurableSet[raw] (s ∩ D.atom i) := hs.inter (D.visible i)
  rw [signed, sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [(L.entry i).signed_apply hs', preimage_inter, D.tag_same, inter_univ, integral_const_mul]
  · intro k _ hki
    rw [(L.entry k).signed_apply hs', preimage_inter, D.tag_other hki, inter_empty,
      setIntegral_empty, mul_zero]

end Coding

end Level

variable {ℱ : Filtration ℕ mΓ}

/-- External inputs across resolutions. These are the unlabelled first moment
estimate, the ordinary unsigned history laws, and the fixed-disk rotation
identities in each branch. No signed consistency or absolute continuity
assumption is made. -/
structure ObservationSystem (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) (μ : Measure[mΓ] Γ) (μn : ℕ → Measure[mΓ] Γ)
    (ℱ : Filtration ℕ mΓ) where
  forget : Γ → Ω
  level : ∀ j, Level ν νn X M (ℱ j)
  law : ∀ j, (level j).Law forget μ ν
  prelaw : ∀ j n, (level j).Law forget (μn n) (νn n)
  measurableX : Measurable X
  integrableM : ∀ n, Integrable (M n) (νn n)
  C : ℝ
  bound : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C

namespace ObservationSystem

variable (T : ObservationSystem ν νn X M μ μn ℱ)

/-- The original transverse observable, now on the extended space. -/
def lifted (n : ℕ) (γ : Γ) : ℝ := M n (T.forget γ)

theorem integrable (n : ℕ) : Integrable (T.lifted n) (μn n) := by
  have h : Integrable (M n) ((μn n).map T.forget) := by
    rw [(T.level 0).map_eq T.measurableX (T.prelaw 0 n)]
    exact T.integrableM n
  exact h.comp_measurable (T.prelaw 0 n).measurable

theorem first_moment (n : ℕ) : ∫ γ, |T.lifted n γ| ∂μn n ≤ T.C := by
  have h : Integrable (fun ω => |M n ω|) ((μn n).map T.forget) := by
    rw [(T.level 0).map_eq T.measurableX (T.prelaw 0 n)]
    exact (T.integrableM n).abs
  have he := integral_map (T.prelaw 0 n).measurable.aemeasurable h.aestronglyMeasurable
  rw [(T.level 0).map_eq T.measurableX (T.prelaw 0 n)] at he
  exact he.symm.trans_le (T.bound n)

theorem event_limit (j : ℕ) (s : Set Γ) (hs : MeasurableSet[ℱ j] s) :
    Tendsto (fun n => ∫ γ in s, T.lifted n γ ∂μn n) atTop (𝓝 ((T.level j).signed s)) :=
  (T.level j).tendsto_signed T.measurableX T.integrableM (T.prelaw j) s hs

theorem consistent (i j : ℕ) (hij : i ≤ j) (s : Set Γ) (hs : MeasurableSet[ℱ i] s) :
    (T.level i).signed s = (T.level j).signed s :=
  tendsto_nhds_unique (T.event_limit i s hs) (T.event_limit j s (ℱ.mono hij _ hs))

theorem variation_le (j : ℕ) :
    @SignedMeasure.totalVariation Γ (ℱ j) (T.level j).signed univ ≤ ENNReal.ofReal T.C :=
  variation_le_of_setIntegral_limit (ℱ.le j) _ μn T.lifted T.integrable T.first_moment
    (T.event_limit j)

variable [FiniteDimensional ℝ E] [IsFiniteMeasure ν]

/-- Full input for the Radon–Nikodym and martingale construction in
`Peres.Projection`, obtained by summing the individual histories. -/
def data : TransverseData μ ℱ where
  signed := fun j => (T.level j).signed
  ac := fun j => (T.level j).absolutelyContinuous (ℱ.le j) T.measurableX T.integrableM
    T.bound (T.law j)
  consistent := T.consistent
  bounded := (iSup_le T.variation_le).trans_lt ENNReal.ofReal_lt_top

/-- Compatibility with the alternative common-reference description of the
rotation correction in `TransverseTests`. -/
theorem nullTests (A : TransverseTests ℱ) (he : A.ν = μn) (hm : A.M = T.lifted) :
    A.NullTests μ := by
  intro j s hs hnull
  rw [he, hm]
  have hz : (T.level j).signed s = 0 := by
    apply T.data.ac j
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs,
      trim_measurableSet_eq (ℱ.le j) hs, hnull]
  exact hz ▸ T.event_limit j s hs

variable [IsFiniteMeasure μ]

/-- The event limits extend to all bounded raw tests with the same
martingale at every level, as required by Lemma 10. -/
theorem tendsto_test (j : ℕ) {Y : Γ → ℝ} {K : ℝ}
    (hY : Measurable[ℱ j] Y) (hK : ∀ γ, |Y γ| ≤ K) :
    Tendsto (fun n => ∫ γ, Y γ * T.lifted n γ ∂μn n) atTop
      (𝓝 (∫ γ, Y γ * T.data.density j γ ∂μ)) := by
  refine tendsto_integral_test_of_setIntegral (ℱ.le j) T.integrable (T.data.integrable j)
    T.first_moment ?_ hY hK
  intro s hs
  rw [T.data.setIntegral_eq j hs]
  exact T.event_limit j s hs

/-- The first moment of the transverse martingale uses the same constant
as the unlabelled first moments. -/
theorem density_norm_le (j : ℕ) :
    eLpNorm (T.data.density j) 1 μ ≤ ENNReal.ofReal T.C := by
  rw [T.data.norm_eq_variation]
  exact T.variation_le j

open scoped ProbabilityTheory in
/-- The conditional ratio on a history with positive backward probability.
The backward coefficient cancels, leaving just the terminal spatial weight.
This also proves that the numerator vanishes at zero denominator under the
original unlabelled law. -/
theorem history_ratio (j : ℕ) (D : (T.level j).Coding) (i : Fin (T.level j).count)
    (hc : 0 < ((T.level j).entry i).coeff) :
    let a := (T.level j).entry i
    let ζ := (ℱ j).comap a.tag
    let w := a.branch.weight ∘ X
    let B := a.branch.whole.value
    (∀ᵐ ω ∂ν, ν[w | ζ] ω = 0 → ν[B | ζ] ω = 0) ∧
      (∀ᵐ ω ∂ν.withDensity (fun x => ENNReal.ofReal (w x)),
        0 < ν[w | ζ] ω ∧ T.data.density j (a.tag ω) = ν[B | ζ] ω / ν[w | ζ] ω) := by
  let a := (T.level j).entry i
  let ζ := (ℱ j).comap a.tag
  let w := a.branch.weight ∘ X
  let B := a.branch.whole.value
  have hw : Integrable w ν := by
    simpa only [w, Function.comp_def, mul_one] using integrable_weight T.measurableX a.branch.continuous
      a.branch.compact (integrable_const (μ := ν) (1 : ℝ))
  have hw' : Integrable a.probability ν := hw.const_mul a.coeff
  have hB' := a.branch.whole.integrable.const_mul a.coeff
  obtain ⟨hz, he⟩ := T.data.history_ratio j (D.visible i)
    (a.measurable_tag.mono a.branch.le le_rfl) hw'
    (ae_of_all _ a.probability_nonneg) hB' (D.mass_on_atom T.measurableX (T.law j) i)
    (D.signed_on_atom i)
  have h₁ : ν[a.probability | ζ] =ᵐ[ν] (fun ω => a.coeff * ν[w | ζ] ω) :=
    condExp_smul a.coeff w ζ
  have h₂ : ν[fun ω => a.coeff * B ω | ζ] =ᵐ[ν] (fun ω => a.coeff * ν[B | ζ] ω) :=
    condExp_smul a.coeff B ζ
  constructor
  · filter_upwards [hz, h₁, h₂] with ω hzω h₁ω h₂ω hden
    apply (mul_eq_zero_iff_left hc.ne').mp
    exact h₂ω.symm.trans (hzω (h₁ω.trans (by rw [hden, mul_zero])))
  · have hr := (ae_withDensity_iff (a.measurable_probability T.measurableX).ennreal_ofReal).mp he
    rw [ae_withDensity_iff (a.branch.continuous.measurable.comp T.measurableX).ennreal_ofReal]
    filter_upwards [hr, h₁, h₂] with ω hrω h₁ω h₂ω hp
    have hp' : 0 < a.probability ω :=
      mul_pos hc (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hp))
    obtain ⟨hd, hq⟩ := hrω (ENNReal.ofReal_pos.mpr hp').ne'
    refine ⟨pos_of_mul_pos_right (hd.trans_eq h₁ω) hc.le, hq.trans ?_⟩
    exact (congrArg₂ (· / ·) h₂ω h₁ω).trans (mul_div_mul_left _ _ hc.ne')

end ObservationSystem

/-!
## Raw observations on the marked product

Let Λ carry an infinite record of auxiliary labels. At a fixed resolution
we read a finite history from Λ and observe only its exterior data on Ω.
The raw σ-field is defined by its measurable slices. The sole distributional
input for the extension is the probability of each history under the label
kernel conditional on the original sample.
-/

open ProbabilityTheory

variable {Λ : Type*} [MeasurableSpace Λ]

/-- One finite history observation with a representative record for each
possible history. The representative beyond the observed initial segment is arbitrary. -/
structure Observation (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) (Λ : Type*) [MeasurableSpace Λ] where
  count : ℕ
  read : Λ → Fin count
  visible : ∀ i, MeasurableSet {l | read l = i}
  representative : Fin count → Λ
  read_rep : ∀ i, read (representative i) = i
  branch : Fin count → Branch ν νn X M
  coeff : Fin count → ℝ
  nonneg : ∀ i, 0 ≤ coeff i

namespace Observation

variable (R : Observation ν νn X M Λ)

/-- A raw event is a collection of exterior events indexed by the history. -/
abbrev field : MeasurableSpace (Ω × Λ) where
  MeasurableSet' s := ∃ t : Fin R.count → Set Ω,
    (∀ i, MeasurableSet[(R.branch i).exterior] (t i)) ∧
      ∀ ω l, (ω, l) ∈ s ↔ ω ∈ t (R.read l)
  measurableSet_empty := ⟨fun _ => ∅, fun i => @MeasurableSet.empty Ω (R.branch i).exterior,
    fun _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro s ⟨t, ht, he⟩
    exact ⟨fun i => (t i)ᶜ, fun i => (ht i).compl, fun ω l => not_congr (he ω l)⟩
  measurableSet_iUnion := by
    intro f hf
    choose t ht he using hf
    refine ⟨fun i => ⋃ n, t n i, fun i => MeasurableSet.iUnion fun n => ht n i, ?_⟩
    intro ω l
    simp only [mem_iUnion, he]

omit [MeasurableSpace E] [BorelSpace E] in
theorem raw_le : R.field ≤ (inferInstance : MeasurableSpace (Ω × Λ)) := by
  rintro s ⟨t, ht, he⟩
  have h : s = ⋃ i, (t i) ×ˢ {l | R.read l = i} := by
    ext ⟨ω, l⟩
    rw [he, mem_iUnion]
    exact ⟨fun h => ⟨R.read l, h, rfl⟩, fun h => by
      obtain ⟨i, hi, (hread : R.read l = i)⟩ := h
      rwa [hread]⟩
  rw [h]
  exact MeasurableSet.iUnion fun i =>
    ((R.branch i).le _ (ht i)).prod (R.visible i)

/-- The preimage on a fixed history sees precisely that history's exterior
σ-field. This uses no completion by null sets. -/
def tag (i : Fin R.count) (ω : Ω) : Ω × Λ := (ω, R.representative i)

omit [MeasurableSpace E] [BorelSpace E] in
theorem measurable_tag (i : Fin R.count) :
    Measurable[(R.branch i).exterior, R.field] (R.tag i) := by
  rintro s ⟨t, ht, he⟩
  have h : R.tag i ⁻¹' s = t i := by
    ext ω
    exact (he ω _).trans (by rw [R.read_rep])
  rw [h]
  exact ht i

omit [MeasurableSpace E] [BorelSpace E] in
theorem comap_tag (i : Fin R.count) : R.field.comap (R.tag i) = (R.branch i).exterior := by
  refine le_antisymm (R.measurable_tag i).comap_le ?_
  intro t ht
  let s := t ×ˢ {l | R.read l = i}
  have hs : MeasurableSet[R.field] s := by
    refine ⟨fun k => if k = i then t else ∅, ?_, ?_⟩
    · intro k
      by_cases h : k = i
      · subst k
        simpa using ht
      · simp [h]
    · intro ω l
      by_cases h : R.read l = i <;> simp [s, h]
  exact MeasurableSpace.measurableSet_comap.mpr
    ⟨s, hs, by ext ω; simp [s, tag, R.read_rep]⟩

def level : Level ν νn X M R.field where
  count := R.count
  entry i :=
    { branch := R.branch i
      coeff := R.coeff i
      coeff_nonneg := R.nonneg i
      tag := R.tag i
      measurable_tag := R.measurable_tag i }

def coding : R.level.Coding where
  read γ := R.read γ.2
  visible := by
    intro i
    change Fin R.count at i
    refine ⟨fun k => if k = i then univ else ∅, ?_, ?_⟩
    · intro k
      by_cases h : k = i <;> simp [h]
    · intro ω l
      change (R.read l = i) ↔ ω ∈ (if R.read l = i then univ else (∅ : Set Ω))
      by_cases h : R.read l = i <;> simp [h]
  identifies := fun i _ => R.read_rep i

omit [MeasurableSpace E] [BorelSpace E] in
/-- Successive histories need only agree under deletion of the final label,
and their exterior σ-fields must increase along each history. -/
theorem raw_mono (S : Observation ν νn X M Λ) (parent : Fin S.count → Fin R.count)
    (hread : ∀ l, R.read l = parent (S.read l))
    (hnest : ∀ i, (R.branch (parent i)).exterior ≤ (S.branch i).exterior) :
    R.field ≤ S.field := by
  rintro s ⟨t, ht, he⟩
  refine ⟨t ∘ parent, fun i => hnest i _ (ht _), ?_⟩
  intro ω l
  rw [he, hread]
  rfl

/-- The only probabilistic condition on the full label kernel is its value
on finite histories. The argument applies to every finite input law. -/
def Probabilities (κ : Kernel Ω Λ) (ρ : Measure Ω) : Prop :=
  ∀ i, ∀ᵐ ω ∂ρ, κ ω {l | R.read l = i} =
    ENNReal.ofReal (R.coeff i * (R.branch i).weight (X ω))

omit [MeasurableSpace E] [BorelSpace E] in
theorem law {κ : Kernel Ω Λ} [IsMarkovKernel κ] {ρ : Measure Ω} [SFinite ρ]
    (hp : R.Probabilities κ ρ) : R.level.Law Prod.fst (ρ ⊗ₘ κ) ρ := by
  refine R.coding.law_of_atoms R.raw_le measurable_fst ?_ ?_ ?_
  · have hd : Pairwise (Function.onFun Disjoint (fun i => {l | R.read l = i})) := by
      intro i k hik
      exact Set.disjoint_left.mpr fun l hi hk => hik ((show R.read l = i from hi).symm.trans hk)
    have hu : ⋃ i, {l | R.read l = i} = univ :=
      iUnion_eq_univ_iff.mpr fun l => ⟨R.read l, rfl⟩
    filter_upwards [ae_all_iff.mpr hp] with ω hω
    have hsum := measure_iUnion (μ := κ ω) hd R.visible
    rw [hu, measure_univ, tsum_fintype] at hsum
    rw [← ENNReal.ofReal_eq_one, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => (R.level.entry i).probability_nonneg ω)]
    exact (Finset.sum_congr rfl (fun i _ => (hω i).symm)).trans hsum.symm
  · intro i
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      withDensity_apply _ hs]
    change (ρ ⊗ₘ κ) (s ×ˢ {l | R.read l = i}) = _
    rw [Measure.compProd_apply_prod hs (R.visible i)]
    exact lintegral_congr_ae (ae_restrict_of_ae (hp i))
  · rintro s ⟨t, ht, he⟩
    refine ae_of_all _ ?_
    rintro ⟨ω, l⟩
    change (ω, l) ∈ s ↔ (ω, R.representative (R.read l)) ∈ s
    rw [he, he, R.read_rep]

end Observation

/-- A single label kernel is used for all the marked laws. Prefix
consistency and nesting of exterior information are checked at consecutive
levels. Each history probability is the product of its backward coefficient
and its terminal spatial weight. -/
structure Nested (ν : Measure Ω) (νn : ℕ → Measure Ω) (X : Ω → E)
    (M : ℕ → Ω → ℝ) (κ : Kernel Ω Λ) where
  view : ℕ → Observation ν νn X M Λ
  parent : ∀ j, Fin (view (j + 1)).count → Fin (view j).count
  prefix_eq : ∀ j l, (view j).read l = parent j ((view (j + 1)).read l)
  increasing : ∀ j i, ((view j).branch (parent j i)).exterior ≤
    ((view (j + 1)).branch i).exterior
  probabilities : ∀ j, (view j).Probabilities κ ν
  preprobabilities : ∀ j n, (view j).Probabilities κ (νn n)
  measurableX : Measurable X
  integrableM : ∀ n, Integrable (M n) (νn n)
  C : ℝ
  bound : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C

namespace Nested

variable {κ : Kernel Ω Λ} (N : Nested ν νn X M κ)

/-- The actual filtration on the product with the label record. -/
def filtration : Filtration ℕ (inferInstance : MeasurableSpace (Ω × Λ)) where
  seq j := (N.view j).field
  mono' := monotone_nat_of_le_succ fun j =>
    (N.view j).raw_mono _ (N.parent j) (N.prefix_eq j) (N.increasing j)
  le' j := (N.view j).raw_le

variable [IsMarkovKernel κ] [IsFiniteMeasure ν] [∀ n, SFinite (νn n)]

def system : ObservationSystem ν νn X M (ν ⊗ₘ κ) (fun n => νn n ⊗ₘ κ) N.filtration where
  forget := Prod.fst
  level j := (N.view j).level
  law j := (N.view j).law (N.probabilities j)
  prelaw j n := (N.view j).law (N.preprobabilities j n)
  measurableX := N.measurableX
  integrableM := N.integrableM
  C := N.C
  bound := N.bound

variable [FiniteDimensional ℝ E]

/-- Lemma 10 on a labelled product. All three conclusions use the same
transverse martingale. The bound is the unlabelled first-moment constant. -/
theorem exists_martingale :
    ∃ m : ℕ → Ω × Λ → ℝ, Martingale m N.filtration (ν ⊗ₘ κ) ∧
      (∀ j, eLpNorm (m j) 1 (ν ⊗ₘ κ) ≤ ENNReal.ofReal N.C) ∧
      (∀ j (Y : Ω × Λ → ℝ), Measurable[N.filtration j] Y →
        (∃ K, ∀ γ, |Y γ| ≤ K) →
        Tendsto (fun n => ∫ γ, Y γ * M n γ.1 ∂(νn n ⊗ₘ κ)) atTop
          (𝓝 (∫ γ, Y γ * m j γ ∂(ν ⊗ₘ κ)))) ∧
      (∃ Z : Ω × Λ → ℝ, Integrable Z (ν ⊗ₘ κ) ∧
        ∀ᵐ γ ∂(ν ⊗ₘ κ), Tendsto (fun j => m j γ) atTop (𝓝 (Z γ))) := by
  refine ⟨N.system.data.density, N.system.data.martingale, N.system.density_norm_le, ?_,
    N.system.data.limit, N.system.data.integrable_limit, N.system.data.ae_tendsto⟩
  rintro j Y hY ⟨K, hK⟩
  exact N.system.tendsto_test j hY hK

/-- On a positive-probability history the quotient conditions on the
terminal exterior. The backward coefficient has disappeared. -/
theorem history_ratio (j : ℕ) (i : Fin (N.view j).count) (hc : 0 < (N.view j).coeff i) :
    let b := (N.view j).branch i
    let w := b.weight ∘ X
    let B := b.whole.value
    (∀ᵐ ω ∂ν, ν[w | b.exterior] ω = 0 → ν[B | b.exterior] ω = 0) ∧
      (∀ᵐ ω ∂ν.withDensity (fun x => ENNReal.ofReal (w x)),
        0 < ν[w | b.exterior] ω ∧ N.system.data.density j ((N.view j).tag i ω) =
          ν[B | b.exterior] ω / ν[w | b.exterior] ω) := by
  have h := N.system.history_ratio j (N.view j).coding i hc
  have hm : (N.filtration j).comap ((N.system.level j).entry i).tag =
      ((N.view j).branch i).exterior := (N.view j).comap_tag i
  dsimp only at h
  rw [hm] at h
  exact h

omit [FiniteDimensional ℝ E] [∀ n, SFinite (νn n)] in
/-- The finite label kernel only reads the position. Adding the labels
therefore preserves the terminal slope, once the exterior observations
recover the position and the countable family generating the base. -/
theorem slopeLimit_eq {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (hX : Measurable[G] X) (hfield : ∀ j i, ((N.view j).branch i).exterior ≤ G)
    {Q : Ω → ℝ} (hQ : Integrable Q ν) {ι : Type*} [Countable ι]
    (U : Ω → ι → ℝ) (Y : ι → ℕ → Ω × Λ → ℝ)
    (ha : ∀ i, StronglyAdapted N.filtration (Y i))
    (ht : ∀ i, TendstoInMeasure (ν ⊗ₘ κ) (Y i) atTop (fun γ => U γ.1 i))
    (hgen : G ≤ (inferInstance : MeasurableSpace (ι → ℝ)).comap U) :
    slopeLimit (ν ⊗ₘ κ) N.filtration (Q ∘ Prod.fst) =ᵐ[ν ⊗ₘ κ] (ν[Q | G]) ∘ Prod.fst := by
  let P : ∀ j, Fin (N.view j).count → Ω → ℝ :=
    fun j i ω => (N.view j).coeff i * ((N.view j).branch i).weight (X ω)
  have hm (j) (i : Fin (N.view j).count) : StronglyMeasurable[G] (P j i) :=
    ((((N.view j).branch i).continuous.measurable.comp hX).const_mul _).stronglyMeasurable
  have hraw (j : ℕ) (s : Set (Ω × Λ)) (hs : MeasurableSet[N.filtration j] s) :
      ∃ t : Fin (N.view j).count → Set Ω, (∀ i, MeasurableSet[G] (t i)) ∧
        ∀ ω l, (ω,l) ∈ s ↔ ω ∈ t ((N.view j).read l) := by
    obtain ⟨t, ht, he⟩ := hs
    exact ⟨t, fun i => hfield j i _ (ht i), he⟩
  let A := LabelObservation.of_kernel (mΞ := mΩ) (ℱ := N.filtration) (ν := ν) (κ := κ)
    (ι := fun j => Fin (N.view j).count) hG (fun j => (N.view j).read) P
    (fun j => (N.view j).visible) hraw
    (fun j i ω => mul_nonneg ((N.view j).nonneg i) (((N.view j).branch i).nonneg (X ω)))
    hm N.probabilities
  exact A.slopeLimit_eq_fst (mΞ := mΩ) hG hQ U Y ha ht hgen

end Nested

end Peres.Localization
end

noncomputable section
open MeasureTheory Filter Set Metric ProbabilityTheory
open scoped Topology Manifold
namespace Peres.Localization

/-!
## Application to the planar spline histories

The σ-field below is exactly `Splines.Scheme.raw`, used also for the
transverse estimates. No completion or modification of the label path
is needed. Invalid finite histories remain visible but have zero mass
for every measure in question.
-/

namespace SplineScheme

open Peres.Splines

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω}
  {νn : ℕ → Measure Ω} {X : Ω → ℂ} {M : ℕ → Ω → ℝ} {p : Ω → ℝ}
  {U : Set ℂ} {A : ℝ} {F : DiskFamily ν νn X M p U} {D : Scheme Ω}

/-- The exterior of each label is readable under all measures from the
rotation disk of the same label. The disk itself lies in the domain. -/
structure Compatible (F : DiskFamily ν νn X M p U) (D : Scheme Ω) (A : ℝ) : Prop where
  large : 8 < A
  inside : ∀ j, D.start ≤ j → ∀ k ∈ D.K j, closedBall (center j k) (A / 2^j) ⊆ U
  readable : ∀ j, D.start ≤ j → ∀ k ∈ D.K j,
    Recovers ν νn (D.ext j k) (F.exterior (center j k) (A / 2^j))

namespace Compatible

variable (H : Compatible F D A)

def piece (j : ℕ) (hj : D.start ≤ j) (k : Label) (hk : k ∈ D.K j) :
    Branch ν νn X M :=
  let h : 0 < A := lt_trans (by norm_num) H.large
  let b := F.branch (div_pos h (by positivity)) (H.inside j hj k hk)
    (weight_contDiff j k) (weight_compactSupport j k) (weight_nonneg j k)
    (weight_tsupport_disk H.large j k)
  b.observe (D.ext j k) ((D.ext_le _ _).trans D.base_le) (H.readable j hj k hk)

def history (j : ℕ) (hj : D.start ≤ j) (q : histories D.K j) :
    History ν νn X M (D.raw j) where
  branch := H.piece j hj (fill j q j) ((valid_fill q.property).1 j le_rfl)
  coeff := backMass j (fill j q)
  coeff_nonneg := backMass_nonneg _ _
  tag := tag (fill j q)
  measurable_tag := D.tag_measurable (valid_fill q.property)

def numbering (K : ℕ → Finset Label) (j : ℕ) :=
  (Fintype.equivFin (histories K j)).symm

def level (j : ℕ) (hj : D.start ≤ j) : Level ν νn X M (D.raw j) where
  count := Fintype.card (histories D.K j)
  entry i := H.history j hj (numbering D.K j i)

/-- The unsigned disintegration of a raw event is a theorem of the
spline kernel for every input law with the stated support. -/
theorem law (j : ℕ) (hj : D.start ≤ j) {ρ : Measure Ω} [IsFiniteMeasure ρ]
    (hX : Measurable X) (hc : ∀ᵐ ω ∂ρ, Covers D.K (X ω)) :
    (H.level j hj).Law Prod.fst (extend ρ hX) ρ := by
  refine ⟨measurable_fst, ?_, ?_⟩
  · filter_upwards [hc] with ω hω
    exact (Equiv.sum_comp (numbering D.K j) (fun q => probability j q (X ω))).trans
      (normalized hω j)
  · intro s hs
    rw [D.split ρ hX hc j hs]
    exact (Equiv.sum_comp (numbering D.K j)
      (fun q => (H.history j hj q).weighted ρ s)).symm


variable [IsFiniteMeasure ν] [∀ n, IsFiniteMeasure (νn n)]

def system (hX : Measurable X) (hc : ∀ᵐ ω ∂ν, Covers D.K (X ω))
    (hcn : ∀ n, ∀ᵐ ω ∂νn n, Covers D.K (X ω))
    (hM : ∀ n, Integrable (M n) (νn n)) {C : ℝ} (hC : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C) :
    ObservationSystem ν νn X M (extend ν hX) (fun n => extend (νn n) hX) D.filtration where
  forget := Prod.fst
  level j := H.level (D.start + j) (Nat.le_add_right _ _)
  law j := H.law (D.start + j) (Nat.le_add_right _ _) hX hc
  prelaw j n := H.law (D.start + j) (Nat.le_add_right _ _) hX (hcn n)
  measurableX := hX
  integrableM := hM
  C := C
  bound := hC

include H in
theorem exists_martingale (hX : Measurable X) (hc : ∀ᵐ ω ∂ν, Covers D.K (X ω))
    (hcn : ∀ n, ∀ᵐ ω ∂νn n, Covers D.K (X ω))
    (hM : ∀ n, Integrable (M n) (νn n)) {C : ℝ} (hC : ∀ n, ∫ ω, |M n ω| ∂νn n ≤ C) :
    ∃ m : ℕ → Augmented Ω → ℝ, Martingale m D.filtration (extend ν hX) ∧
      (∀ j, eLpNorm (m j) 1 (extend ν hX) ≤ ENNReal.ofReal C) ∧
      (∀ j (Y : Augmented Ω → ℝ), Measurable[D.filtration j] Y →
        (∃ K, ∀ γ, |Y γ| ≤ K) →
        Tendsto (fun n => ∫ γ, Y γ * M n γ.1 ∂extend (νn n) hX) atTop
          (𝓝 (∫ γ, Y γ * m j γ ∂extend ν hX))) ∧
      (∃ Z : Augmented Ω → ℝ, Integrable Z (extend ν hX) ∧
        ∀ᵐ γ ∂extend ν hX, Tendsto (fun j => m j γ) atTop (𝓝 (Z γ))) := by
  let T := H.system hX hc hcn hM hC
  refine ⟨T.data.density, T.data.martingale, T.density_norm_le, ?_,
    T.data.limit, T.data.integrable_limit, T.data.ae_tendsto⟩
  rintro j Y hY ⟨K, hK⟩
  exact T.tendsto_test j hY hK


end Compatible

/-- Keep every containing disk's exterior in the raw observation. Thus
the observation fields are literally nested, while each is readable
from its own rotation disk only up to common null sets. -/
abbrev seen (F : DiskFamily ν νn X M p U) (x : ℂ) (t : ℝ) : MeasurableSpace Ω :=
  ⨆ c : ℂ, ⨆ r : ℝ, ⨆ _ : 0 < r ∧ closedBall c r ⊆ U ∧
    ((c = x ∧ r = t) ∨ closedBall x t ⊆ ball c r), F.exterior c r

theorem exterior_le_seen (F : DiskFamily ν νn X M p U) {x : ℂ} {t : ℝ}
    (ht : 0 < t) (hi : closedBall x t ⊆ U) : F.exterior x t ≤ seen F x t :=
  le_iSup_of_le x (le_iSup_of_le t (le_iSup_of_le ⟨ht, hi, Or.inl ⟨rfl, rfl⟩⟩ le_rfl))

theorem seen_monotone (F : DiskFamily ν νn X M p U) {x y : ℂ} {t s : ℝ}
    (h : closedBall y s ⊆ ball x t) : seen F x t ≤ seen F y s := by
  refine iSup_le fun c => iSup_le fun r => iSup_le fun ⟨hr, hi, hc⟩ => ?_
  have hsub : closedBall y s ⊆ ball c r := by
    rcases hc with ⟨rfl, rfl⟩ | hs
    · exact h
    · exact h.trans (ball_subset_closedBall.trans hs)
  exact le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le ⟨hr, hi, Or.inr hsub⟩ le_rfl))

theorem seen_readable (F : DiskFamily ν νn X M p U) {x : ℂ} {t : ℝ}
    (ht : 0 < t) : Recovers ν νn (seen F x t) (F.exterior x t) := by
  refine Recovers.iSup fun c => Recovers.iSup fun r =>
    Recovers.iSup fun ⟨hr, hi, hc⟩ => ?_
  rcases hc with ⟨rfl, rfl⟩ | hsub
  · exact Recovers.of_le le_rfl
  · exact F.nested _ _ _ _ hr hi ht hsub

/-- Spatial window, starting resolution and common base information.
Only the admissible disks, those with closure inside the domain, have
to be observable from the base. -/
structure Window (F : DiskFamily ν νn X M p U) where
  region : Set ℂ
  bounded : Bornology.IsBounded region
  A : ℝ
  large : 8 < A
  start : ℕ
  inside : ∀ j, start ≤ j → ∀ k ∈ relevant bounded A j,
    closedBall (center j k) (A / 2^j) ⊆ U
  base : MeasurableSpace Ω
  base_le : base ≤ mΩ
  observable : ∀ c r, 0 < r → closedBall c r ⊆ U → F.exterior c r ≤ base

namespace Window

variable (W : Window F)

def scheme : Scheme Ω where
  K := relevant W.bounded W.A
  start := W.start
  base := W.base
  ext j k := seen F (center j k) (W.A / 2^j)
  base_le := W.base_le
  ext_le := fun _ _ => iSup_le fun c => iSup_le fun r => iSup_le fun h =>
    W.observable c r h.1 h.2.1
  deeper := fun j _ _ _ _ _ hp => seen_monotone F (nested W.large j hp)

theorem compatible : Compatible F W.scheme W.A where
  large := W.large
  inside := W.inside
  readable := by
    intro j hj k hk
    have h : 0 < W.A := lt_trans (by norm_num) W.large
    exact seen_readable F (div_pos h (by positivity))

theorem covers {z : ℂ} (hz : z ∈ W.region) : Covers W.scheme.K z :=
  fun _ _ hw => relevant_of_pos W.bounded W.large hz hw

theorem current_le {j : ℕ} (hj : W.start ≤ j) {k : Label} (hk : k ∈ W.scheme.K j) :
    F.exterior (center j k) (W.A / 2^j) ≤ W.scheme.ext j k := by
  have h : 0 < W.A := lt_trans (by norm_num) W.large
  exact exterior_le_seen F (div_pos h (by positivity)) (W.inside j hj k hk)

end Window

end SplineScheme
end Peres.Localization
end

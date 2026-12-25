import Conjectures.Cuts.Refute79862646144ed6bb44188e94.MarkedLaw
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Residual
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The aperture argument for a finite crossing problem

A family contains the vertex sets of the admissible paths. Their order and any
multiplicity are immaterial to the max-min threshold. This representation
allows arbitrary finite source-to-source path families, including ties.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace Peres

/-- A nonempty finite collection of nonempty vertex sets. -/
structure PathFamily (V : Type*) where
  paths : Finset {p : Finset V // p.Nonempty}
  nonempty : paths.Nonempty

/-- Near a fixed parameter, a continuous selection from finitely many
continuous functions can use only branches active at that parameter. -/
private theorem eventually_active_branch {X V : Type*} [TopologicalSpace X] [Finite V]
    (F : X → ℝ) (s : V → X → ℝ) (hF : Continuous F) (hs : ∀ i, Continuous (s i))
    (x : X) : ∀ᶠ y in 𝓝 x, ∀ i, F y = s i y → F x = s i x := by
  refine Filter.eventually_all.mpr fun i => ?_
  by_cases hi : F x = s i x
  · exact Eventually.of_forall (fun _ _ => hi)
  filter_upwards [((hF.sub (hs i)).continuousAt (x := x)).eventually_ne
    (sub_ne_zero.mpr hi)] with y hy h
  exact (hy (sub_eq_zero.mpr h)).elim

def apertureScore {V : Type*} (h g : V → ℝ) (b : ℝ) (v : V) : ℝ := h v - b * |g v|

/-- Uniform aperture, independent of any subsequent choice of fields. -/
def apertureLaw : Measure ℝ :=
  (4 : ℝ≥0∞) • volume.restrict (Icc (1 / 4 : ℝ) (1 / 2))

/-- The compact coordinate for the signed tilt of the selected vertex. -/
abbrev ApertureTilt := ↥(Icc (-1 : ℝ) 1)

/-- Field sample and aperture, marked with the location and signed tilt. -/
abbrev ApertureSample (Ω X : Type*) := (Ω × ℝ) × (X × ApertureTilt)

instance : IsProbabilityMeasure apertureLaw where
  measure_univ := by
    unfold apertureLaw
    rw [smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num

instance : NullSingletonClass apertureLaw where
  measure_singleton b := by
    rw [apertureLaw, smul_apply, measure_singleton, smul_zero]

theorem ae_mem_aperture : ∀ᵐ b ∂apertureLaw, b ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  rw [ae_iff, apertureLaw, smul_apply]
  change (4 : ℝ≥0∞) * volume.restrict (Icc (1 / 4 : ℝ) (1 / 2))
    (Icc (1 / 4 : ℝ) (1 / 2))ᶜ = 0
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero]

theorem integral_apertureLaw (f : ℝ → ℝ) :
    (∫ b, f b ∂apertureLaw) = 4 * ∫ b in (1 / 4 : ℝ)..1 / 2, f b := by
  unfold apertureLaw
  rw [integral_smul_measure, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
  norm_num

theorem measurable_apertureScore {Ω V : Type*} [MeasurableSpace Ω] {h g : Ω → V → ℝ}
    {b : Ω → ℝ} (hh : Measurable h) (hg : Measurable g) (hb : Measurable b) :
    Measurable fun ω => apertureScore (h ω) (g ω) (b ω) := by
  refine Measurable.of_eval fun v => ?_
  exact (hh.eval (a := v)).sub (hb.mul (continuous_abs.measurable.comp (hg.eval (a := v))))

/-- Distinct vertex values of the first field suffice for almost sure
uniqueness after independent randomization of the aperture. No independence
between the fields is needed. -/
theorem ae_apertureScore_injective {Ω V : Type*} [MeasurableSpace Ω] [Finite V]
    (μ : Measure Ω) {h g : Ω → V → ℝ} (hh : Measurable h) (hg : Measurable g)
    (hsep : ∀ v w : V, v ≠ w → ∀ᵐ ω ∂μ, h ω v ≠ h ω w) :
    ∀ᵐ z ∂μ.prod apertureLaw, Function.Injective (apertureScore (h z.1) (g z.1) z.2) := by
  have hm : Measurable fun z : Ω × ℝ => apertureScore (h z.1) (g z.1) z.2 :=
    measurable_apertureScore (hh.comp measurable_fst) (hg.comp measurable_fst) measurable_snd
  have hall : ∀ᵐ z ∂μ.prod apertureLaw, ∀ v w : V, v ≠ w →
      apertureScore (h z.1) (g z.1) z.2 v ≠ apertureScore (h z.1) (g z.1) z.2 w := by
    refine ae_all_iff.mpr fun v => ae_all_iff.mpr fun w => ?_
    by_cases hvw : v = w
    · exact Eventually.of_forall fun _ hn => (hn hvw).elim
    have hp : ∀ᵐ z ∂μ.prod apertureLaw,
        apertureScore (h z.1) (g z.1) z.2 v ≠ apertureScore (h z.1) (g z.1) z.2 w := by
      refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
      · exact (measurableSet_eq_fun (hm.eval (a := v)) (hm.eval (a := w))).compl
      filter_upwards [hsep v w hvw] with ω hω
      have havoid : ∀ᵐ b ∂apertureLaw,
          b ≠ (h ω v - h ω w) / (|g ω v| - |g ω w|) := by
        rw [ae_iff]
        simp
      filter_upwards [havoid] with b hb he
      change h ω v - b * |g ω v| = h ω w - b * |g ω w| at he
      by_cases hsame : |g ω v| = |g ω w|
      · rw [hsame] at he
        exact hω (by linarith)
      apply hb
      rw [eq_div_iff (sub_ne_zero.mpr hsame), mul_sub]
      linarith
    exact hp.mono fun _ hz _ => hz
  filter_upwards [hall] with z hz v w he
  exact by_contra fun hn => hz v w hn he

/-- A diffuse difference law, in particular a nondegenerate Gaussian law,
gives the separation hypothesis in the preceding result. -/
theorem ae_apertureScore_injective_of_diffuse {Ω V : Type*} [MeasurableSpace Ω] [Finite V]
    (μ : Measure Ω) {h g : Ω → V → ℝ} (hh : Measurable h) (hg : Measurable g)
    (hd : ∀ v w : V, v ≠ w → NullSingletonClass (μ.map (fun ω => h ω v - h ω w))) :
    ∀ᵐ z ∂μ.prod apertureLaw, Function.Injective (apertureScore (h z.1) (g z.1) z.2) := by
  apply ae_apertureScore_injective μ hh hg
  intro v w hvw
  have := hd v w hvw
  have hz : μ.map (fun ω => h ω v - h ω w) {0} = 0 := measure_singleton _
  have hm : Measurable fun ω => h ω v - h ω w := (hh.eval (a := v)).sub (hh.eval (a := w))
  rw [Measure.map_apply hm (measurableSet_singleton _)] at hz
  rw [ae_iff]
  simpa only [preimage, Set.mem_singleton_iff, sub_eq_zero, not_ne_iff] using hz

/-- The pairwise Gaussian hypothesis needed for the vertex assertion is
only nondegeneracy of each difference, with arbitrary means and covariances. -/
theorem ae_apertureScore_injective_of_gaussian {Ω V : Type*} [MeasurableSpace Ω] [Finite V]
    (μ : Measure Ω) {h g : Ω → V → ℝ} (hh : Measurable h) (hg : Measurable g)
    (hd : ∀ v w : V, v ≠ w → ∃ m : ℝ, ∃ t : ℝ≥0, t ≠ 0 ∧
      μ.map (fun ω => h ω v - h ω w) = ProbabilityTheory.gaussianReal m t) :
    ∀ᵐ z ∂μ.prod apertureLaw, Function.Injective (apertureScore (h z.1) (g z.1) z.2) := by
  apply ae_apertureScore_injective_of_diffuse μ hh hg
  intro v w hvw
  obtain ⟨m, t, ht, he⟩ := hd v w hvw
  rw [he]
  exact ProbabilityTheory.nullSingletonClass_gaussianReal ht

/-- A continuous selection among finitely many affine functions locally
agrees with each active branch outside the finite set of intersections
of lines with distinct slopes. Identical branches cause no exception. -/
private theorem ae_hasDerivAt_selection {I : Type*} [Finite I]
    (F : ℝ → ℝ) (a d : I → ℝ) (hF : Continuous F)
    (hsel : ∀ b, ∃ i, F b = a i - b * d i) :
    ∀ᵐ b : ℝ, ∀ i, F b = a i - b * d i → HasDerivAt F (-(d i)) b := by
  have hav : ∀ᵐ b : ℝ, ∀ i j, b ≠ (a i - a j) / (d i - d j) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    rw [ae_iff]
    simp
  filter_upwards [hav] with b hb i hi
  have hder : HasDerivAt (fun y => a i - y * d i) (-(d i)) b := by
    simpa only [one_mul] using ((hasDerivAt_id' b).mul_const (d i)).const_sub (a i)
  apply hder.congr_of_eventuallyEq
  filter_upwards [eventually_active_branch F (fun j y => a j - y * d j) hF
    (fun j => continuous_const.sub (continuous_id.mul continuous_const)) b] with y hy
  obtain ⟨j, hj⟩ := hsel y
  have he := hy j hj
  have hs : d i = d j := by
    by_contra hn
    apply hb i j
    rw [eq_div_iff (sub_ne_zero.mpr hn), mul_sub]
    linarith
  have ha : a i = a j := by rw [hs] at hi; linarith
  simpa only [ha, hs] using hj

namespace PathFamily

variable {V : Type*} (P : PathFamily V)

/-- The minimum vertex value of a path. -/
def floorValue (p : {p : Finset V // p.Nonempty}) (f : V → ℝ) : ℝ :=
  p.val.inf' p.property f

/-- Crossing threshold for a vertex score. -/
def level (f : V → ℝ) : ℝ :=
  P.paths.sup' P.nonempty (fun p => floorValue p f)

theorem floorValue_le {p : {p : Finset V // p.Nonempty}} (f : V → ℝ) {v : V}
    (hv : v ∈ p.val) : floorValue p f ≤ f v := Finset.inf'_le f hv

theorem floorValue_le_level {p : {p : Finset V // p.Nonempty}} (f : V → ℝ)
    (hp : p ∈ P.paths) : floorValue p f ≤ P.level f :=
  Finset.le_sup' (fun q => floorValue q f) hp

theorem exists_floorValue (p : {p : Finset V // p.Nonempty}) (f : V → ℝ) :
    ∃ v ∈ p.val, floorValue p f = f v := Finset.exists_mem_eq_inf' p.property f

theorem exists_maximizer (f : V → ℝ) :
    ∃ p ∈ P.paths, P.level f = floorValue p f :=
  Finset.exists_mem_eq_sup' P.nonempty (fun p => floorValue p f)

/-- A true bottleneck on at least one maximizing path. -/
def isBottleneck (f : V → ℝ) (v : V) : Prop :=
  P.level f = f v ∧ ∃ p : ↥P.paths, v ∈ p.val.val ∧ P.level f = floorValue p.val f

theorem exists_bottleneck (f : V → ℝ) : ∃ v, P.isBottleneck f v := by
  obtain ⟨p, hp, he⟩ := P.exists_maximizer f
  obtain ⟨v, hv, hv'⟩ := exists_floorValue p f
  exact ⟨v, he.trans hv', ⟨p, hp⟩, hv, he⟩

/-- A fixed choice on subsets of the vertex space breaks ties using only
the set of admissible bottlenecks. -/
def pivot (f : V → ℝ) : V := (P.exists_bottleneck f).choose

theorem pivot_spec (f : V → ℝ) : P.isBottleneck f (P.pivot f) :=
  (P.exists_bottleneck f).choose_spec

theorem level_eq_pivot (f : V → ℝ) : P.level f = f (P.pivot f) :=
  (P.pivot_spec f).1

theorem pivot_mem_maximizer (f : V → ℝ) (hf : Function.Injective f)
    {p : {p : Finset V // p.Nonempty}} (hp : P.level f = floorValue p f) :
    P.pivot f ∈ p.val := by
  obtain ⟨v, hv, he⟩ := exists_floorValue p f
  rwa [hf ((P.level_eq_pivot f).symm.trans (hp.trans he))]

theorem level_le_add {f g : V → ℝ} {c : ℝ} (h : ∀ v, f v ≤ g v + c) :
    P.level f ≤ P.level g + c := by
  obtain ⟨p, hp, hmax⟩ := P.exists_maximizer f
  obtain ⟨v, hv, hmin⟩ := exists_floorValue p g
  calc
    P.level f = floorValue p f := hmax
    _ ≤ f v := floorValue_le f hv
    _ ≤ g v + c := h v
    _ = floorValue p g + c := by rw [hmin]
    _ ≤ P.level g + c := add_le_add_left (P.floorValue_le_level g hp) c

theorem level_mono : Monotone P.level := by
  intro f g h
  simpa only [add_zero] using P.level_le_add (f := f) (g := g) (c := 0)
    (fun v => by simpa only [add_zero] using h v)

theorem continuous_floorValue (p : {p : Finset V // p.Nonempty}) :
    Continuous (floorValue p) :=
  Continuous.finset_inf'_apply (f := fun v (f : V → ℝ) => f v) p.property
    (fun v _ => continuous_apply v)

theorem continuous_level : Continuous P.level :=
  Continuous.finset_sup'_apply (f := floorValue) P.nonempty (fun p _ => continuous_floorValue p)

def threshold (h g : V → ℝ) (b : ℝ) : ℝ := P.level (apertureScore h g b)

def critical (h g : V → ℝ) (b : ℝ) : V := P.pivot (apertureScore h g b)

def tilt (h g : V → ℝ) (b : ℝ) : ℝ := -b * Real.sign (g (P.critical h g b))

def transverse (h g : V → ℝ) (b : ℝ) : ℝ :=
  g (P.critical h g b) - P.tilt h g b * h (P.critical h g b)

theorem threshold_eq_critical (h g : V → ℝ) (b : ℝ) :
    P.threshold h g b = h (P.critical h g b) - b * |g (P.critical h g b)| :=
  P.level_eq_pivot (apertureScore h g b)

theorem threshold_antitone (h g : V → ℝ) : Antitone (P.threshold h g) := by
  intro a b hab
  apply P.level_mono
  exact fun v => sub_le_sub_left (mul_le_mul_of_nonneg_right hab (abs_nonneg (g v))) (h v)

/-- The three discrete estimates used for localization. It suffices to
verify the lower bound at the widest aperture and the upper bounds at
the narrowest one. The paths and witnesses can depend on the fields. -/
def frameBounds (h g : V → ℝ) (R : Set V) (L : ℝ) : Prop :=
  (∃ p ∈ P.paths, ∀ v ∈ p.val, -L - 1 ≤ apertureScore h g (1 / 2) v) ∧
  (∀ p ∈ P.paths, ∃ v ∈ p.val, apertureScore h g (1 / 4) v ≤ L + 1) ∧
  (∀ p ∈ P.paths, (∃ v ∈ p.val, v ∉ R) →
    ∃ v ∈ p.val, apertureScore h g (1 / 4) v ≤ -2 * L - 9)

theorem localized_of_frameBounds {h g : V → ℝ} {R : Set V} {L b : ℝ} (hL : 0 ≤ L)
    (hf : P.frameBounds h g R L) (hb : b ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    |P.threshold h g b| ≤ L + 2 ∧ P.critical h g b ∈ R := by
  obtain ⟨⟨p, hp, hpos⟩, hinner, houter⟩ := hf
  have hlo : -L - 1 ≤ P.threshold h g b := by
    refine le_trans ?_ (P.threshold_antitone h g hb.2)
    exact le_trans (Finset.le_inf' p.property _ hpos)
      (P.floorValue_le_level (apertureScore h g (1 / 2)) hp)
  have hhi : P.threshold h g b ≤ L + 1 := by
    refine le_trans (P.threshold_antitone h g hb.1) ?_
    obtain ⟨q, hq, he⟩ := P.exists_maximizer (apertureScore h g (1 / 4))
    obtain ⟨v, hv, hlow⟩ := hinner q hq
    exact le_trans he.le ((floorValue_le _ hv).trans hlow)
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  by_contra hout
  obtain ⟨q, hv, he⟩ := (P.pivot_spec (apertureScore h g b)).2
  obtain ⟨v, hv', hlow⟩ := houter q.val q.property ⟨P.critical h g b, hv, hout⟩
  have hfar : P.threshold h g b ≤ -2 * L - 9 := by
    refine he.le.trans ((floorValue_le _ hv').trans (le_trans ?_ hlow))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hb.1 (abs_nonneg (g v))) (h v)
  linarith

/-- The localization event on the product of field and aperture spaces. -/
def localizedEvent {Ω : Type*} (h g : Ω → V → ℝ) (R : Set V) (K : ℝ) : Set (Ω × ℝ) :=
  {z | |P.threshold (h z.1) (g z.1) z.2| ≤ K ∧ P.critical (h z.1) (g z.1) z.2 ∈ R}

def inBand {Ω : Type*} (h g : Ω → V → ℝ) (K : ℝ) : Set (Ω × ℝ) :=
  {z | |P.threshold (h z.1) (g z.1) z.2| ≤ K}

/-- Projection only extends the definition outside the sampled aperture
interval. On the support of the law the second mark is precisely the tilt. -/
def criticalMark {Ω X : Type*} (loc : V → X) (h g : Ω → V → ℝ)
    (z : Ω × ℝ) : X × ApertureTilt :=
  (loc (P.critical (h z.1) (g z.1) z.2),
    Set.projIcc (-1) 1 (by norm_num) (P.tilt (h z.1) (g z.1) z.2))

variable [Fintype V]

theorem level_lipschitz : LipschitzWith 1 P.level := by
  have aux (f g : V → ℝ) : P.level f ≤ P.level g + dist f g := by
    refine P.level_le_add (fun v => ?_)
    have hv := dist_le_pi_dist f g v
    rw [Real.dist_eq] at hv
    linarith [(abs_le.mp hv).2]
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have hg := aux g f
  rw [dist_comm g f] at hg
  constructor <;> linarith [aux f g]

theorem eventually_pivot_eq (f : V → ℝ) (hf : Function.Injective f) :
    ∀ᶠ g in 𝓝 f, P.pivot g = P.pivot f := by
  filter_upwards [eventually_active_branch P.level (fun v g => g v) P.continuous_level
    continuous_apply f] with g hg
  exact hf ((hg (P.pivot g) (P.level_eq_pivot g)).symm.trans (P.level_eq_pivot f))

theorem eventually_level_eq_apply (f : V → ℝ) (hf : Function.Injective f) :
    ∀ᶠ g in 𝓝 f, P.level g = g (P.pivot f) := by
  filter_upwards [P.eventually_pivot_eq f hf] with g hg
  exact (P.level_eq_pivot g).trans (congrArg g hg)

theorem measurable_pivot [MeasurableSpace V] : Measurable P.pivot := by
  classical
  let candidates (f : V → ℝ) : {s : V → Prop // ∃ v, s v} :=
    ⟨P.isBottleneck f, P.exists_bottleneck f⟩
  let pick (s : {s : V → Prop // ∃ v, s v}) : V := s.property.choose
  suffices hm : Measurable candidates from (measurable_of_countable pick).comp hm
  suffices hm : Measurable P.isBottleneck from hm.subtype_mk
  refine Measurable.of_eval fun v => ?_
  apply measurableSet_setOfPred.mp
  change MeasurableSet {f | P.level f = f v ∧
      ∃ p : ↥P.paths, v ∈ p.val.val ∧ P.level f = floorValue p.val f}
  rw [Set.ofPred_and, Set.ofPred_exists]
  refine (measurableSet_eq_fun P.continuous_level.measurable (measurable_pi_apply v)).inter
    (MeasurableSet.iUnion fun p => ?_)
  by_cases hv : v ∈ p.val.val
  · simpa only [hv, true_and] using
      measurableSet_eq_fun P.continuous_level.measurable (continuous_floorValue p.val).measurable
  · simp [hv]

/-- The Lipschitz constant in aperture is at most the maximum transverse
coordinate over all vertices. -/
theorem threshold_lipschitz (h g : V → ℝ) : LipschitzWith ‖g‖₊ (P.threshold h g) := by
  have hs : LipschitzWith ‖g‖₊ (apertureScore h g) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr fun v => ?_
    have hv : |g v| ≤ ‖g‖ := by
      simpa only [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] using
        dist_le_pi_dist g 0 v
    rw [Real.dist_eq, Real.dist_eq, apertureScore, apertureScore]
    rw [show h v - x * |g v| - (h v - y * |g v|) = |g v| * (y - x) by ring,
      abs_mul, abs_abs, abs_sub_comm y x]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  change LipschitzWith ‖g‖₊ (P.level ∘ apertureScore h g)
  simpa only [one_mul] using P.level_lipschitz.comp hs

theorem ae_hasDerivAt_threshold (h g : V → ℝ) :
    ∀ᵐ b : ℝ, HasDerivAt (P.threshold h g) (-|g (P.critical h g b)|) b := by
  filter_upwards [ae_hasDerivAt_selection (P.threshold h g) h (fun v => |g v|)
    (P.threshold_lipschitz h g).continuous
    (fun b => ⟨P.critical h g b, P.threshold_eq_critical h g b⟩)] with b hb
  exact hb _ (P.threshold_eq_critical h g b)

/-- The threshold truncated to the retained band. -/
def clipped (h g : V → ℝ) (K b : ℝ) : ℝ :=
  max (-K) (min K (P.threshold h g b))

/-- Magnitude of the aperture slope on the retained band, zero outside. -/
def retainedSlope (h g : V → ℝ) (K b : ℝ) : ℝ :=
  if |P.threshold h g b| ≤ K then |g (P.critical h g b)| else 0

omit [Fintype V] in
private theorem clipped_selection (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) (b : ℝ) :
    ∃ i : V ⊕ Bool,
      P.clipped h g K b =
        Sum.elim h (fun c => if c then K else -K) i -
          b * Sum.elim (fun v => |g v|) (fun _ => (0 : ℝ)) i ∧
      P.retainedSlope h g K b = Sum.elim (fun v => |g v|) (fun _ => (0 : ℝ)) i := by
  unfold clipped retainedSlope
  by_cases hb : |P.threshold h g b| ≤ K
  · refine ⟨Sum.inl (P.critical h g b), ?_, ?_⟩
    · rw [min_eq_right (abs_le.mp hb).2, max_eq_right (abs_le.mp hb).1]
      exact P.threshold_eq_critical h g b
    · rw [ite_eq_left hb]; rfl
  rw [ite_eq_right hb]
  rw [abs_le] at hb
  rcases not_and_or.mp hb with hlo | hhi
  · refine ⟨Sum.inr false, ?_, rfl⟩
    rw [max_eq_left ((min_le_right _ _).trans (le_of_not_ge hlo))]
    simp
  · refine ⟨Sum.inr true, ?_, rfl⟩
    rw [min_eq_left (le_of_not_ge hhi), max_eq_right (by linarith : -K ≤ K)]
    simp

/-- Clipping adds the two constant branches. The formula includes both
endpoints of the band, even when the threshold is constant on a subinterval. -/
theorem ae_hasDerivAt_clipped (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᵐ b : ℝ, HasDerivAt (P.clipped h g K) (-P.retainedSlope h g K b) b := by
  have hc : Continuous (P.clipped h g K) :=
    continuous_const.max (continuous_const.min (P.threshold_lipschitz h g).continuous)
  filter_upwards [ae_hasDerivAt_selection (P.clipped h g K)
    (Sum.elim h (fun c : Bool => if c then K else -K))
    (Sum.elim (fun v => |g v|) (fun _ => (0 : ℝ))) hc
    (fun b => (P.clipped_selection h g hK b).imp fun _ hi => hi.1)] with b hb
  obtain ⟨i, hi, hs⟩ := P.clipped_selection h g hK b
  rw [hs]
  exact hb i hi

theorem clipped_absolutelyContinuous (h g : V → ℝ) (K a c : ℝ) :
    AbsolutelyContinuousOnInterval (P.clipped h g K) a c :=
  ((LipschitzWith.const (-K)).max
    ((LipschitzWith.const K).min (P.threshold_lipschitz h g))).lipschitzOnWith
      |>.absolutelyContinuousOnInterval

theorem retainedSlope_integrable (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) (a c : ℝ) :
    IntervalIntegrable (P.retainedSlope h g K) volume a c := by
  have he : deriv (P.clipped h g K) =ᵐ[volume] fun b => -P.retainedSlope h g K b :=
    (P.ae_hasDerivAt_clipped h g hK).mono fun _ hb => hb.deriv
  have hi := (P.clipped_absolutelyContinuous h g K a c).intervalIntegrable_deriv
  have hn : IntervalIntegrable (-P.retainedSlope h g K) volume a c :=
    hi.congr_ae (ae_restrict_of_ae he)
  simpa only [neg_neg] using hn.neg

/-- Exact variation formula on an arbitrary aperture interval. -/
theorem integral_retainedSlope (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) (a c : ℝ) :
    (∫ b in a..c, P.retainedSlope h g K b) = P.clipped h g K a - P.clipped h g K c := by
  have he : deriv (P.clipped h g K) =ᵐ[volume] fun b => -P.retainedSlope h g K b :=
    (P.ae_hasDerivAt_clipped h g hK).mono fun _ hb => hb.deriv
  have heq := intervalIntegral.integral_congr_ae (a := a) (b := c)
    (f := deriv (P.clipped h g K)) (g := fun b => -P.retainedSlope h g K b)
    (he.mono fun _ hb _ => hb)
  rw [intervalIntegral.integral_neg,
    (P.clipped_absolutelyContinuous h g K a c).integral_deriv_eq_sub] at heq
  linarith

theorem integral_retainedSlope_le (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) (a c : ℝ) :
    (∫ b in a..c, P.retainedSlope h g K b) ≤ 2 * K := by
  rw [P.integral_retainedSlope h g hK]
  have hu : P.clipped h g K a ≤ K := max_le (by linarith) (min_le_left _ _)
  have hl : -K ≤ P.clipped h g K c := le_max_left _ _
  linarith

/-- Absolute transverse value multiplied by the indicator of the retained band. -/
def retainedMoment (h g : V → ℝ) (K b : ℝ) : ℝ :=
  if |P.threshold h g b| ≤ K then |P.transverse h g b| else 0

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {h g : Ω → V → ℝ} {b : Ω → ℝ}

theorem measurable_critical [MeasurableSpace V]
    (hh : Measurable h) (hg : Measurable g) (hb : Measurable b) :
    Measurable fun ω => P.critical (h ω) (g ω) (b ω) :=
  P.measurable_pivot.comp (measurable_apertureScore hh hg hb)

theorem measurable_threshold (hh : Measurable h) (hg : Measurable g) (hb : Measurable b) :
    Measurable fun ω => P.threshold (h ω) (g ω) (b ω) :=
  P.continuous_level.measurable.comp (measurable_apertureScore hh hg hb)

theorem measurableSet_localizedEvent (hh : Measurable h) (hg : Measurable g) (R : Set V)
    (K : ℝ) : MeasurableSet (P.localizedEvent h g R K) := by
  let : MeasurableSpace V := ⊤
  have hs := P.measurable_threshold (hh.comp measurable_fst) (hg.comp measurable_fst)
    (measurable_snd (α := Ω) (β := ℝ))
  have hc := P.measurable_critical (hh.comp measurable_fst) (hg.comp measurable_fst)
    (measurable_snd (α := Ω) (β := ℝ))
  exact (measurableSet_le (continuous_abs.measurable.comp hs)
    (measurable_const (a := K))).inter (hc (MeasurableSpace.measurableSet_top (s := R)))

theorem measurable_at_critical {f : Ω → V → ℝ} (hf : Measurable f)
    (hh : Measurable h) (hg : Measurable g) (hb : Measurable b) :
    Measurable fun ω => f ω (P.critical (h ω) (g ω) (b ω)) := by
  let : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have he : Measurable fun p : (V → ℝ) × V => p.1 p.2 :=
    measurable_from_prod_countable_left fun v => measurable_pi_apply v
  exact he.comp (hf.prodMk (P.measurable_critical hh hg hb))

theorem measurable_tilt (hh : Measurable h) (hg : Measurable g) (hb : Measurable b) :
    Measurable fun ω => P.tilt (h ω) (g ω) (b ω) := by
  have hs : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  exact hb.neg.mul (hs.comp (P.measurable_at_critical hg hh hg hb))

theorem measurableSet_inBand (hh : Measurable h) (hg : Measurable g) (K : ℝ) :
    MeasurableSet (P.inBand h g K) :=
  measurableSet_le (continuous_abs.measurable.comp
    (P.measurable_threshold (hh.comp measurable_fst) (hg.comp measurable_fst)
      measurable_snd)) measurable_const

theorem measurable_criticalMark {X : Type*} [MeasurableSpace X] (loc : V → X)
    (hh : Measurable h) (hg : Measurable g) : Measurable (P.criticalMark loc h g) := by
  let : MeasurableSpace V := ⊤
  have : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hx := (measurable_of_countable loc).comp
    (P.measurable_critical (hh.comp measurable_fst) (hg.comp measurable_fst)
      (measurable_snd (α := Ω) (β := ℝ)))
  have hq := P.measurable_tilt (hh.comp measurable_fst) (hg.comp measurable_fst)
    (measurable_snd (α := Ω) (β := ℝ))
  exact hx.prodMk (continuous_projIcc.measurable.comp hq)

theorem measurable_transverse (hh : Measurable h) (hg : Measurable g) (hb : Measurable b) :
    Measurable fun ω => P.transverse (h ω) (g ω) (b ω) :=
  (P.measurable_at_critical hg hh hg hb).sub
    ((P.measurable_tilt hh hg hb).mul (P.measurable_at_critical hh hh hg hb))

theorem measurable_retainedMoment (hh : Measurable h) (hg : Measurable g) (hb : Measurable b)
    (K : ℝ) : Measurable fun ω => P.retainedMoment (h ω) (g ω) K (b ω) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp
    (P.measurable_threshold hh hg hb)) measurable_const)
    (continuous_abs.measurable.comp (P.measurable_transverse hh hg hb)) measurable_const

end Measurability

omit [Fintype V] in
theorem abs_tilt_le (h g : V → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    |P.tilt h g b| ≤ b := by
  rw [tilt, abs_mul, abs_neg, abs_of_nonneg hb]
  rcases Real.sign_apply_eq (g (P.critical h g b)) with hs | hs | hs <;> simp [hs, hb]

omit [Fintype V] in
theorem criticalMark_tilt_eq {Ω X : Type*} (loc : V → X) (h g : Ω → V → ℝ)
    (z : Ω × ℝ) (hb : z.2 ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    ((P.criticalMark loc h g z).2 : ℝ) = P.tilt (h z.1) (g z.1) z.2 := by
  have hq := P.abs_tilt_le (h z.1) (g z.1) (le_trans (by norm_num) hb.1)
  have hm : P.tilt (h z.1) (g z.1) z.2 ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp (hq.trans (hb.2.trans (by norm_num)))
  simp only [criticalMark, Set.projIcc_of_mem _ hm]

omit [Fintype V] in
theorem retainedMoment_nonneg (h g : V → ℝ) (K b : ℝ) :
    0 ≤ P.retainedMoment h g K b := by
  unfold retainedMoment
  split
  · exact abs_nonneg _
  · exact le_rfl

omit [Fintype V] in
theorem retainedMoment_le (h g : V → ℝ) {K b : ℝ} (hK : 0 ≤ K)
    (hb : b ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    P.retainedMoment h g K b ≤ 5 / 4 * P.retainedSlope h g K b + K / 2 := by
  have hb₀ : 0 ≤ b := le_trans (by norm_num) hb.1
  unfold retainedMoment retainedSlope
  by_cases ht : |P.threshold h g b| ≤ K
  · rw [ite_eq_left ht, ite_eq_left ht, transverse]
    let v := P.critical h g b
    have he : h v = P.threshold h g b + b * |g v| := by
      rw [P.threshold_eq_critical]
      exact (sub_add_cancel _ _).symm
    have hbound : |h v| ≤ K + 1 / 2 * |g v| := by
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add ht ?_)
      rw [abs_mul, abs_of_nonneg hb₀, abs_abs]
      exact mul_le_mul_of_nonneg_right hb.2 (abs_nonneg _)
    refine (abs_sub (g v) (P.tilt h g b * h v)).trans ?_
    rw [abs_mul]
    have hq := mul_le_mul ((P.abs_tilt_le h g hb₀).trans hb.2) hbound
      (abs_nonneg _) (by norm_num)
    change |g v| + |P.tilt h g b| * |h v| ≤ 5 / 4 * |g v| + K / 2
    linarith
  · rw [ite_eq_right ht, ite_eq_right ht]
    linarith

theorem retainedMoment_intervalIntegrable (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    IntervalIntegrable (P.retainedMoment h g K) volume (1 / 4) (1 / 2) := by
  have hm : Measurable (P.retainedMoment h g K) :=
    P.measurable_retainedMoment (measurable_const (a := h)) (measurable_const (a := g))
      measurable_id K
  have hi := ((P.retainedSlope_integrable h g hK (1 / 4) (1 / 2)).const_mul (5 / 4)).add
    (intervalIntegrable_const (c := K / 2))
  refine hi.mono_fun' hm.aestronglyMeasurable ?_
  rw [uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (P.retainedMoment_nonneg h g K b)]
  exact P.retainedMoment_le h g hK (Ioc_subset_Icc_self hb)

theorem retainedMoment_integrable (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (P.retainedMoment h g K) apertureLaw := by
  have hi := P.retainedMoment_intervalIntegrable h g hK
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hi
  exact hi.smul_measure (by norm_num)

/-- The factor of four is the normalizing density of the uniform aperture.
The bound is independent of the number of vertices and of the field values. -/
theorem integral_retainedMoment_le (h g : V → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    (∫ b, P.retainedMoment h g K b ∂apertureLaw) ≤ 21 / 2 * K := by
  have hi := (P.retainedSlope_integrable h g hK (1 / 4) (1 / 2)).const_mul (5 / 4)
  have hc : IntervalIntegrable (fun _ => K / 2) volume (1 / 4) (1 / 2) :=
    intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    (P.retainedMoment_intervalIntegrable h g hK) (hi.add hc)
    (fun _ hb => P.retainedMoment_le h g hK hb)
  change (∫ b in (1 / 4 : ℝ)..1 / 2, P.retainedMoment h g K b) ≤
    ∫ b in (1 / 4 : ℝ)..1 / 2, 5 / 4 * P.retainedSlope h g K b + K / 2 at hle
  rw [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [integral_apertureLaw]
  linarith [P.integral_retainedSlope_le h g hK (1 / 4) (1 / 2)]

/-- The second assertion of the critical-point law on the product of a
probability space of fields with the independent uniform aperture. No
integrability of either field is assumed. -/
theorem aperture_first_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {h g : Ω → V → ℝ}
    (hh : Measurable h) (hg : Measurable g) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun z : Ω × ℝ => P.retainedMoment (h z.1) (g z.1) K z.2)
        (μ.prod apertureLaw) ∧
    (∫ z : Ω × ℝ, P.retainedMoment (h z.1) (g z.1) K z.2 ∂μ.prod apertureLaw) ≤
      21 / 2 * K := by
  let F (z : Ω × ℝ) := P.retainedMoment (h z.1) (g z.1) K z.2
  have hm : AEStronglyMeasurable F (μ.prod apertureLaw) :=
    (P.measurable_retainedMoment (hh.comp measurable_fst) (hg.comp measurable_fst)
      measurable_snd K).aestronglyMeasurable
  have hnonneg (z : Ω × ℝ) : 0 ≤ F z := P.retainedMoment_nonneg _ _ _ _
  have hbound (ω : Ω) : (∫ b, F (ω, b) ∂apertureLaw) ≤ 21 / 2 * K :=
    P.integral_retainedMoment_le (h ω) (g ω) hK
  have hi : Integrable (fun ω => ∫ b, F (ω, b) ∂apertureLaw) μ := by
    refine (integrable_const (21 / 2 * K)).mono' hm.integral_prod_right'
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun b => hnonneg (ω, b)))]
    exact hbound ω
  have hiF : Integrable F (μ.prod apertureLaw) := by
    refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall (fun ω =>
      P.retainedMoment_integrable (h ω) (g ω) hK), ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hi
  refine ⟨hiF, ?_⟩
  change (∫ z, F z ∂μ.prod apertureLaw) ≤ 21 / 2 * K
  rw [integral_prod F hiF]
  have hle := integral_mono hi (integrable_const (21 / 2 * K)) hbound
  simpa only [integral_const, probReal_univ, one_smul] using hle

section Marks

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (loc : V → X) {h g : Ω → V → ℝ}

/-- The actual unnormalized marked measure for a finite grid. -/
def marked (h g : Ω → V → ℝ) (K : ℝ) : FiniteMeasure (ApertureSample Ω X) :=
  MarkedLaw.graph (μ.prod apertureLaw) (P.inBand h g K) (P.criticalMark loc h g)

theorem marked_dominated (hh : Measurable h) (hg : Measurable g) (K : ℝ) :
    (P.marked μ loc h g K : Measure (ApertureSample Ω X)).map Prod.fst ≤ μ.prod apertureLaw :=
  MarkedLaw.graph_dominated (P.measurable_criticalMark loc hh hg)

theorem marked_localized (hh : Measurable h) (hg : Measurable g) (K : ℝ)
    {R : Set X} (hR : MeasurableSet R) :
    (P.marked μ loc h g K : Measure (ApertureSample Ω X)) {z | z.2.1 ∈ R} =
      μ.prod apertureLaw (P.localizedEvent h g (loc ⁻¹' R) K) :=
  MarkedLaw.graph_mark_event (π := μ.prod apertureLaw) (A := P.inBand h g K)
    (P.measurable_criticalMark loc hh hg) (hR.preimage measurable_fst)

/-- Signed observable on the common marked space for all finite meshes. -/
def markedTransverse (h g : Ω → V → ℝ) (z : ApertureSample Ω X) : ℝ :=
  P.transverse (h z.1.1) (g z.1.1) z.1.2

/-- Uniform first moment under the unnormalized marked law, now without
an indicator. The transverse observable itself is integrable. -/
theorem marked_first_moment (hh : Measurable h) (hg : Measurable g) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (P.markedTransverse h g) (P.marked μ loc h g K : Measure (ApertureSample Ω X)) ∧
    (∫ z, |P.markedTransverse h g z| ∂(P.marked μ loc h g K : Measure (ApertureSample Ω X)))
      ≤ 21 / 2 * K := by
  let U (z : Ω × ℝ) := P.transverse (h z.1) (g z.1) z.2
  have hm : Measurable U :=
    P.measurable_transverse (hh.comp measurable_fst) (hg.comp measurable_fst) measurable_snd
  have hind : (fun z : Ω × ℝ => P.retainedMoment (h z.1) (g z.1) K z.2) =
      (P.inBand h g K).indicator (fun z => |U z|) := by
    funext z
    by_cases hz : |P.threshold (h z.1) (g z.1) z.2| ≤ K <;>
      simp [retainedMoment, inBand, U, hz]
  have hband := P.measurableSet_inBand hh hg K
  obtain ⟨hi, hle⟩ := P.aperture_first_moment μ hh hg hK
  rw [hind, integrable_indicator_iff hband] at hi
  rw [hind, integral_indicator hband] at hle
  have hu : Integrable U ((μ.prod apertureLaw).restrict (P.inBand h g K)) :=
    hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => (Real.norm_eq_abs (U z)).le)
  let f (z : Ω × ℝ) := (z, P.criticalMark loc h g z)
  have hf : Measurable f := measurable_id.prodMk (P.measurable_criticalMark loc hh hg)
  have ht : Measurable (P.markedTransverse (X := X) h g) := hm.comp measurable_fst
  change Integrable _ (((μ.prod apertureLaw).restrict (P.inBand h g K)).map f) ∧
    (∫ z, |P.markedTransverse h g z| ∂((μ.prod apertureLaw).restrict (P.inBand h g K)).map f)
      ≤ 21 / 2 * K
  refine ⟨(integrable_map_measure ht.aestronglyMeasurable hf.aemeasurable).mpr hu, ?_⟩
  exact (integral_map hf.aemeasurable
    (continuous_abs.measurable.comp ht).aestronglyMeasurable).trans_le hle

/-- The finite marked measure lives on the graph of the actual tilt and
retains the aperture bounds. -/
theorem ae_marked_spec [MeasurableEq X] (hh : Measurable h) (hg : Measurable g) (K : ℝ) :
    ∀ᵐ z ∂(P.marked μ loc h g K : Measure (ApertureSample Ω X)),
      z.1.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧
      z.2.1 = loc (P.critical (h z.1.1) (g z.1.1) z.1.2) ∧
      (z.2.2 : ℝ) = P.tilt (h z.1.1) (g z.1.1) z.1.2 ∧
      |(z.2.2 : ℝ)| ≤ z.1.2 ∧ |P.threshold (h z.1.1) (g z.1.1) z.1.2| ≤ K := by
  let f (x : Ω × ℝ) := (x, P.criticalMark loc h g x)
  have hm : Measurable f := measurable_id.prodMk (P.measurable_criticalMark loc hh hg)
  have he : ∀ᵐ z ∂(μ.prod apertureLaw), z.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) :=
    Measure.quasiMeasurePreserving_snd.ae ae_mem_aperture
  have hr : ∀ᵐ z ∂(P.marked μ loc h g K : Measure (ApertureSample Ω X)),
      z.1.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ z.1 ∈ P.inBand h g K ∧
      z.2.1 = (P.criticalMark loc h g z.1).1 ∧ z.2.2 = (P.criticalMark loc h g z.1).2 := by
    refine (ae_map_iff (μ := (μ.prod apertureLaw).restrict (P.inBand h g K))
      hm.aemeasurable ?_).mpr ?_
    · rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
      have hm' : Measurable (fun z : ApertureSample Ω X => P.criticalMark loc h g z.1) :=
        (P.measurable_criticalMark loc hh hg).comp measurable_fst
      exact (measurableSet_Icc.preimage (measurable_snd.comp measurable_fst)).inter
        (((P.measurableSet_inBand hh hg K).preimage measurable_fst).inter
          ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) hm'.fst).inter
            (measurableSet_eq_fun (measurable_snd.comp measurable_snd) hm'.snd)))
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (P.measurableSet_inBand hh hg K)]
      with z hb hK
    exact ⟨hb, hK, rfl, rfl⟩
  filter_upwards [hr] with z hz
  obtain ⟨hb, hK, hx, hmark⟩ := hz
  have hq := P.criticalMark_tilt_eq loc h g z.1 hb
  rw [hmark]
  refine ⟨hb, hx, hq, ?_, hK⟩
  rw [hq]
  exact P.abs_tilt_le _ _ (le_trans (by norm_num) hb.1)

/-- When the vertex fields are sampled from spatial processes, the signed
observable can be evaluated at the marked location and tilt. This statement
uses only measurability at the sampled vertices. -/
theorem marked_field_first_moment [MeasurableEq X] (hh : Measurable h) (hg : Measurable g)
    {H G : Ω → X → ℝ} (he : ∀ ω v, h ω v = H ω (loc v)) (ge : ∀ ω v, g ω v = G ω (loc v))
    {K : ℝ} (hK : 0 ≤ K) :
    let ν := (P.marked μ loc h g K : Measure (ApertureSample Ω X))
    let M := fun z : ApertureSample Ω X => G z.1.1 z.2.1 - (z.2.2 : ℝ) * H z.1.1 z.2.1
    Integrable M ν ∧ (∫ z, |M z| ∂ν) ≤ 21 / 2 * K := by
  intro ν M
  have hEq : P.markedTransverse h g =ᵐ[ν] M := by
    filter_upwards [P.ae_marked_spec μ loc hh hg K] with z hz
    unfold markedTransverse transverse
    dsimp only [M]
    rw [hz.2.1, hz.2.2.1, he, ge]
  obtain ⟨hi, hu⟩ := P.marked_first_moment μ loc hh hg hK
  refine ⟨hi.congr hEq, ?_⟩
  exact (integral_congr_ae (hEq.mono fun _ hx => congrArg abs hx.symm)).trans_le hu

end Marks

end PathFamily

/-- The joint constraint on aperture and tilt survives weak convergence.
It is closed in the base and mark coordinates together. -/
private theorem ae_tilt_limit {Ω X : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [PolishSpace Ω] [BorelSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    [PolishSpace X] [BorelSpace X]
    {ρ : ℕ → FiniteMeasure (ApertureSample Ω X)} {ν : FiniteMeasure (ApertureSample Ω X)}
    (ht : Tendsto ρ atTop (𝓝 ν))
    (hs : ∀ n, ∀ᵐ z ∂(ρ n : Measure (ApertureSample Ω X)),
      z.1.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ |(z.2.2 : ℝ)| ≤ z.1.2) :
    ∀ᵐ z ∂(ν : Measure (ApertureSample Ω X)),
      z.1.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ |(z.2.2 : ℝ)| ≤ z.1.2 := by
  let C := {z : ApertureSample Ω X |
    z.1.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ |(z.2.2 : ℝ)| ≤ z.1.2}
  have hc : IsClosed C := by
    have hb : Continuous (fun z : ApertureSample Ω X => z.1.2) :=
      continuous_snd.comp continuous_fst
    have hq : Continuous (fun z : ApertureSample Ω X => (z.2.2 : ℝ)) :=
      (continuous_snd.comp continuous_snd).subtype_val
    exact (isClosed_Icc.preimage hb).inter (isClosed_le hq.abs hb)
  have hzero : ∀ᶠ n in atTop, (ρ n) Cᶜ ≤ 0 := by
    refine Eventually.of_forall fun n => ?_
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero]
    exact (ae_iff.mp (hs n)).le
  have h := FiniteMeasure.apply_le_of_tendsto_of_isOpen ht hc.isOpen_compl hzero
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero] at h
  exact ae_iff.mpr (le_antisymm h bot_le)

section Sequence

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Only a sample-dependent onset is required. The lower estimate is as
large as the measure of the event where the hypotheses hold eventually. -/
private theorem measure_le_liminf_of_ae_eventually {s : Set Ω} {t : ℕ → Set Ω}
    (he : ∀ᵐ ω ∂μ, ω ∈ s → ∀ᶠ n in atTop, ω ∈ t n) :
    μ s ≤ liminf (fun n => μ (t n)) atTop := by
  have hsub : s ≤ᵐ[μ] liminf t atTop := by
    filter_upwards [he] with ω hω hmem
    exact mem_liminf_iff_eventually_mem.mpr (hω hmem)
  refine (measure_mono_ae hsub).trans ?_
  have hm : Monotone fun n : ℕ => ⋂ i ≥ n, t i := by
    intro n m hnm ω hω
    refine mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_
    exact mem_iInter.mp (mem_iInter.mp hω i) (hnm.trans hi)
  simp only [liminf_eq_iSup_iInf_of_nat, Set.iSup_eq_iUnion, Set.iInf_eq_iInter]
  rw [hm.measure_iUnion]
  exact iSup_mono fun n => le_iInf fun i => le_iInf fun hi =>
    measure_mono (iInter₂_subset i hi)

variable {W : ℕ → Type*} (P : ∀ n, PathFamily (W n))
    {h g : ∀ n, Ω → W n → ℝ} {R : ∀ n, Set (W n)}

/-- Localization on varying grids. The field event is independent of
aperture, and its measure transfers unchanged to the product law. -/
theorem aperture_localization_liminf {L : ℝ} (hL : 0 ≤ L)
    {S : Set Ω} (hframe : ∀ᵐ ω ∂μ, ω ∈ S → ∀ᶠ n in atTop,
      (P n).frameBounds (h n ω) (g n ω) (R n) L) :
    μ S ≤ liminf (fun n => μ.prod apertureLaw
      ((P n).localizedEvent (h n) (g n) (R n) (L + 2))) atTop := by
  have hmass : (μ.prod apertureLaw) (S ×ˢ univ) = μ S := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  rw [← hmass]
  apply measure_le_liminf_of_ae_eventually
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hframe,
    Measure.quasiMeasurePreserving_snd.ae ae_mem_aperture] with z hz hb hmem
  filter_upwards [hz hmem.1] with n hn
  exact (P n).localized_of_frameBounds hL hn hb

variable [∀ n, Fintype (W n)] [IsProbabilityMeasure μ]

/-- The critical-point law, conditional only on the three discrete path
estimates holding eventually on an event of positive field probability.
The meshes and vertex sets may change at every index. -/
theorem aperture_critical_law
    (hh : ∀ n, Measurable (h n)) (hg : ∀ n, Measurable (g n))
    {L : ℝ} (hL : 0 ≤ L) {S : Set Ω} (hS : 0 < μ S)
    (hframe : ∀ᵐ ω ∂μ, ω ∈ S → ∀ᶠ n in atTop,
      (P n).frameBounds (h n ω) (g n ω) (R n) L) :
    0 < liminf (fun n => μ.prod apertureLaw
      ((P n).localizedEvent (h n) (g n) (R n) (L + 2))) atTop ∧
    (∀ n, Integrable (fun z : Ω × ℝ =>
      (P n).retainedMoment (h n z.1) (g n z.1) (L + 2) z.2) (μ.prod apertureLaw)) ∧
    (⨆ n, ∫ z : Ω × ℝ, (P n).retainedMoment (h n z.1) (g n z.1) (L + 2) z.2
      ∂μ.prod apertureLaw) ≤ 21 / 2 * (L + 2) := by
  have hm (n : ℕ) :=
    (P n).aperture_first_moment μ (hh n) (hg n) (K := L + 2) (by linarith)
  exact ⟨hS.trans_le (aperture_localization_liminf μ P hL hframe),
    fun n => (hm n).1, ciSup_le fun n => (hm n).2⟩

/-- One weakly convergent subsequence works for every integrable test
continuous in the mark. Its limit retains the original positive event,
the base marginal domination, and the joint tilt constraint. -/
theorem aperture_marked_subsequence [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]
    [CompactSpace X] (loc : ∀ n, W n → X)
    (hh : ∀ n, Measurable (h n)) (hg : ∀ n, Measurable (g n))
    {D : Set X} (hD : IsClosed D) {L : ℝ} (hL : 0 ≤ L) {S : Set Ω} (hS : 0 < μ S)
    (hframe : ∀ᵐ ω ∂μ, ω ∈ S → ∀ᶠ n in atTop,
      (P n).frameBounds (h n ω) (g n ω) (loc n ⁻¹' D) L) :
    let ρ := fun n => (P n).marked μ (loc n) (h n) (g n) (L + 2)
    ∃ ν : FiniteMeasure (ApertureSample Ω X), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ρ ∘ φ) atTop (𝓝 ν) ∧
      (ν : Measure (ApertureSample Ω X)).map Prod.fst ≤ μ.prod apertureLaw ∧
      0 < (ν : Measure (ApertureSample Ω X)) {z | z.2.1 ∈ D} ∧
      (∀ᵐ z ∂(ν : Measure (ApertureSample Ω X)),
        z.1.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) ∧ |(z.2.2 : ℝ)| ≤ z.1.2) ∧
      ∀ f : (Ω × ℝ) → C(X × ApertureTilt, ℝ), Integrable f (μ.prod apertureLaw) →
        Tendsto (fun n => ∫ z, f z.1 z.2 ∂(ρ (φ n) : Measure (ApertureSample Ω X))) atTop
          (𝓝 (∫ z, f z.1 z.2 ∂(ν : Measure (ApertureSample Ω X)))) := by
  intro ρ
  let F := {z : ApertureSample Ω X | z.2.1 ∈ D}
  have hc : IsClosed F := hD.preimage (continuous_fst.comp continuous_snd)
  have hd (n : ℕ) :
      (ρ n : Measure (ApertureSample Ω X)).map Prod.fst ≤ μ.prod apertureLaw :=
    (P n).marked_dominated μ (loc n) (hh n) (hg n) (L + 2)
  have he : (fun n => (ρ n : Measure (ApertureSample Ω X)) F) =
      (fun n => μ.prod apertureLaw
        ((P n).localizedEvent (h n) (g n) (loc n ⁻¹' D) (L + 2))) :=
    funext fun n => (P n).marked_localized μ (loc n) (hh n) (hg n) (L + 2) hD.measurableSet
  have hp : 0 < liminf (fun n => (ρ n : Measure (ApertureSample Ω X)) F) atTop := by
    rw [he]
    exact hS.trans_le (aperture_localization_liminf μ P hL hframe)
  obtain ⟨ν, φ, hφ, ht, hdom, hpos, htest⟩ := MarkedLaw.exists_marked_limit hd hc hp
  refine ⟨ν, φ, hφ, ht, hdom, hpos, ae_tilt_limit ht ?_, htest⟩
  intro n
  filter_upwards [(P (φ n)).ae_marked_spec μ (loc (φ n))
    (hh (φ n)) (hg (φ n)) (L + 2)] with z hz
  exact ⟨hz.1, hz.2.2.2.1⟩

end Sequence

section Translation

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Every linear observation has a covariance vector in the original
Banach space. Fernique integrability makes the Bochner integral finite. -/
theorem gaussian_covariance_direction (μ : Measure E) [IsGaussian μ] (L : E →L[ℝ] ℝ) :
    ∃ u : E, ∀ F : E →L[ℝ] ℝ, cov[⇑F, ⇑L; μ] = F u := by
  let m := ∫ x : E, x ∂μ
  let r := ∫ x, L x ∂μ
  have hL : MemLp (fun x => L x - r) 2 μ :=
    (IsGaussian.memLp_dual μ L 2 (by simp)).sub (memLp_const r)
  have hE : MemLp (fun x => x - m) 2 μ :=
    IsGaussian.memLp_two_id.sub (memLp_const m)
  have hi : Integrable (fun x => (L x - r) • (x - m)) μ := by
    refine (hL.norm.integrable_mul hE.norm).mono'
      (hL.aestronglyMeasurable.smul hE.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => (norm_smul (L x - r) (x - m)).le
  refine ⟨∫ x, (L x - r) • (x - m) ∂μ, fun F => ?_⟩
  have hm : (∫ x, F x ∂μ) = F m := F.integral_comp_comm IsGaussian.integrable_id
  rw [← F.integral_comp_comm hi, covariance_comm, covariance, hm]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    change (L x - r) * (F x - F m) = F ((L x - r) • (x - m))
    rw [F.map_smul, F.map_sub, smul_eq_mul])

/-- Translation in a covariance direction of a Gaussian field. In a field
model the smooth shift u can be identified by testing against the linear
functional L. Subtracting the regression on L leaves an independent
residual, so only a one-dimensional Gaussian translation is needed. -/
theorem gaussian_shift_quasiMeasurePreserving (μ : Measure E) [IsGaussian μ]
    (L : E →L[ℝ] ℝ) (u : E)
    (hc : ∀ F : E →L[ℝ] ℝ, cov[⇑F, ⇑L; μ] = F u) (t : ℝ) :
    QuasiMeasurePreserving (fun x : E => x - t • u) μ μ := by
  have hv : Var[⇑L; μ] = L u :=
    (covariance_self L.continuous.measurable.aemeasurable).symm.trans (hc L)
  rcases eq_or_ne (L u) 0 with hz | hu
  · have hae := ae_eq_integral_of_variance_eq_zero (IsGaussian.memLp_dual μ L 2 (by simp))
      (hv.trans hz)
    obtain ⟨F, _, hF⟩ := exists_dual_vector'' ℝ u
    have hnorm : ‖u‖ = 0 := by
      change F u = ‖u‖ at hF
      rw [← hF, ← hc, covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      simp only [hx, sub_self, mul_zero, Pi.zero_apply]
    rw [norm_eq_zero.mp hnorm]
    simp only [smul_zero, sub_zero]
    exact QuasiMeasurePreserving.id μ
  let d := (L u)⁻¹ • u
  have hd : L u • d = u := smul_inv_smul₀ hu u
  let R := ContinuousLinearMap.id ℝ E - L.smulRight d
  have hr : R u = 0 := by
    change u - L u • d = 0
    rw [hd, sub_self]
  let f := fun x : E => (R x, L x)
  have hf : Measurable f := R.continuous.measurable.prodMk L.continuous.measurable
  have hj : HasGaussianLaw (fun x => (R x, L x)) μ :=
    IsGaussian.hasGaussianLaw_id.map_fun (R.prod L)
  have hi : IndepFun R L μ := by
    refine hj.indepFun_of_covariance_strongDual fun F G => ?_
    have hF : cov[⇑F ∘ ⇑R, ⇑L; μ] = 0 := by
      change cov[⇑(F.comp R), ⇑L; μ] = 0
      rw [hc, ContinuousLinearMap.comp_apply, hr, map_zero]
    have hG : ⇑G ∘ ⇑L = fun x => L x * G 1 := by
      funext x
      change G (L x) = L x • G 1
      rw [← G.map_smul, smul_eq_mul, mul_one]
    rw [hG, covariance_mul_const_right, hF, zero_mul]
  have hp : μ.map f = (μ.map R).prod (μ.map L) :=
    hi.map_prod_eq_prod_map_map R.continuous.measurable.aemeasurable
      L.continuous.measurable.aemeasurable
  let T := fun y : ℝ => y - t * L u
  have hmT : Measurable T := measurable_id.sub measurable_const
  have hT : QuasiMeasurePreserving T (μ.map L) (μ.map L) := by
    have hne : Var[⇑L; μ].toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) (hv.trans_ne hu).symm)).ne'
    refine ⟨hmT.aemeasurable, ?_⟩
    dsimp [T]
    rw [IsGaussian.map_eq_gaussianReal L, gaussianReal_map_sub_const]
    exact (gaussianReal_absolutelyContinuous _ hne).trans
      (gaussianReal_absolutelyContinuous' _ hne)
  have hQ := (QuasiMeasurePreserving.id (μ.map R)).prodMap hT
  let recover := fun p : E × ℝ => p.1 + p.2 • d
  have hm : Measurable recover :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have h0 : recover ∘ f = id := by
    funext x
    exact sub_add_cancel _ _
  have h1 : recover ∘ (Prod.map id T ∘ f) = fun x => x - t • u := by
    funext x
    change x - L x • d + (L x - t * L u) • d = x - t • u
    rw [sub_smul, mul_smul, hd, ← add_sub_assoc, sub_add_cancel]
  have hac := hQ.absolutelyContinuous.map hm
  have hmQ : Measurable (Prod.map (id : E → E) T) := measurable_id.prodMap hmT
  rw [← hp, Measure.map_map hmQ hf, Measure.map_map hm (hmQ.comp hf),
    Measure.map_map hm hf, h0, h1, Measure.map_id] at hac
  exact ⟨(continuous_id.sub continuous_const).measurable.aemeasurable, hac⟩

/-- Apply the shift only to the first of two independent fields. -/
theorem gaussian_first_shift (μ : Measure E) [IsGaussian μ]
    (L : E →L[ℝ] ℝ) (u : E) (hc : ∀ F : E →L[ℝ] ℝ, cov[⇑F, ⇑L; μ] = F u) (t : ℝ) :
    QuasiMeasurePreserving (fun p : E × E => (p.1 - t • u, p.2)) (μ.prod μ) (μ.prod μ) :=
  (gaussian_shift_quasiMeasurePreserving μ L u hc t).prodMap (QuasiMeasurePreserving.id μ)

/-- For linear regularizations, it suffices to check the values zero and
one of the regularized deterministic shift on the two respective regions. -/
theorem gaussian_observation_shift (μ : Measure E) [IsGaussian μ]
    (L : E →L[ℝ] ℝ) (u : E) (hc : ∀ F : E →L[ℝ] ℝ, cov[⇑F, ⇑L; μ] = F u)
    {X : Type*} (A : ℕ → X → E →L[ℝ] ℝ) {C O : Set X}
    (hC : ∀ᶠ n in atTop, ∀ x ∈ C, A n x u = 0)
    (hO : ∀ᶠ n in atTop, ∀ x ∈ O, A n x u = 1) (t : ℝ) :
    ∃ T : E × E → E × E, Measurable T ∧ (μ.prod μ).map T ≪ μ.prod μ ∧
      ∀ᵐ ω ∂μ.prod μ, ∀ᶠ n in atTop, (fun x => A n x (T ω).2) = (fun x => A n x ω.2) ∧
        (∀ x ∈ C, A n x (T ω).1 = A n x ω.1) ∧
        (∀ x ∈ O, A n x (T ω).1 = A n x ω.1 - t) := by
  refine ⟨fun p => (p.1 - t • u, p.2), ?_,
    (gaussian_first_shift μ L u hc t).absolutelyContinuous, Eventually.of_forall fun ω => ?_⟩
  · exact ((continuous_fst.sub continuous_const).prodMk continuous_snd).measurable
  filter_upwards [hC, hO] with n hnC hnO
  refine ⟨rfl, fun x hx => ?_, fun x hx => ?_⟩
  · simp [map_sub, map_smul, hnC x hx]
  · simp [map_sub, map_smul, hnO x hx]

/-- A covariance profile at just the observed points suffices to supply
the deterministic change of field on the two prescribed regions. -/
theorem gaussian_observation_shift_of_covariance (μ : Measure E) [IsGaussian μ]
    (L : E →L[ℝ] ℝ) {X : Type*} (A : ℕ → X → E →L[ℝ] ℝ) {C O : Set X}
    (hC : ∀ᶠ n in atTop, ∀ x ∈ C, cov[⇑(A n x), ⇑L; μ] = 0)
    (hO : ∀ᶠ n in atTop, ∀ x ∈ O, cov[⇑(A n x), ⇑L; μ] = 1) (t : ℝ) :
    ∃ T : E × E → E × E, Measurable T ∧ (μ.prod μ).map T ≪ μ.prod μ ∧
      ∀ᵐ ω ∂μ.prod μ, ∀ᶠ n in atTop, (fun x => A n x (T ω).2) = (fun x => A n x ω.2) ∧
        (∀ x ∈ C, A n x (T ω).1 = A n x ω.1) ∧
        (∀ x ∈ O, A n x (T ω).1 = A n x ω.1 - t) := by
  obtain ⟨u, hu⟩ := gaussian_covariance_direction μ L
  refine gaussian_observation_shift μ L u hu A ?_ ?_ t
  · exact hC.mono fun n hn x hx => (hu _).symm.trans (hn x hx)
  · exact hO.mono fun n hn x hx => (hu _).symm.trans (hn x hx)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- A nondegenerate linear observation of the first field is diffuse. -/
theorem gaussian_first_diffuse (μ : Measure E) [IsGaussian μ]
    (F : E →L[ℝ] ℝ) (hvar : 0 < Var[⇑F; μ]) :
    NullSingletonClass ((μ.prod μ).map (fun z => F z.1)) := by
  have hf : (μ.prod μ).map Prod.fst = μ := measurePreserving_fst.map_eq
  have hm : (μ.prod μ).map (fun z => F z.1) = μ.map F :=
    (Measure.map_map F.continuous.measurable measurable_fst).symm.trans
      (congrArg (Measure.map F) hf)
  rw [hm, IsGaussian.map_eq_gaussianReal F]
  exact nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hvar).ne'

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Any linear probe distinguishing two covariance profiles certifies that
the difference of the two vertex observations is diffuse. -/
theorem gaussian_difference_diffuse (μ : Measure E) [IsGaussian μ]
    (F G L : E →L[ℝ] ℝ) (hsep : cov[⇑F, ⇑L; μ] ≠ cov[⇑G, ⇑L; μ]) :
    NullSingletonClass ((μ.prod μ).map (fun z => F z.1 - G z.1)) := by
  have he : (fun z : E × E => F z.1 - G z.1) = (fun z => (F - G) z.1) := rfl
  rw [he]
  apply gaussian_first_diffuse
  refine lt_of_le_of_ne (variance_nonneg _ _) fun hz => ?_
  have hae := ae_eq_integral_of_variance_eq_zero (IsGaussian.memLp_dual μ (F - G) 2 (by simp))
    hz.symm
  apply sub_ne_zero.mpr hsep
  rw [← covariance_sub_left (IsGaussian.memLp_dual μ F 2 (by simp))
    (IsGaussian.memLp_dual μ G 2 (by simp)) (IsGaussian.memLp_dual μ L 2 (by simp))]
  change cov[⇑(F - G), ⇑L; μ] = 0
  rw [covariance]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with x hx
  simp only [hx, sub_self, zero_mul, Pi.zero_apply]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Independent Gaussian fields with nondegenerate differences of the
linear observations give a unique vertex value at every finite mesh. -/
theorem ae_gaussian_linear_scores (μ : Measure E) [IsGaussian μ]
    {V : Type*} [Finite V] (A : V → E →L[ℝ] ℝ)
    (hvar : ∀ v w, v ≠ w → 0 < Var[⇑(A v - A w); μ]) :
    ∀ᵐ z ∂(μ.prod μ).prod apertureLaw,
      Function.Injective (apertureScore (fun v => A v z.1.1) (fun v => A v z.1.2) z.2) := by
  have hh : Measurable (fun p : E × E => fun v => A v p.1) :=
    Measurable.of_eval fun v => (A v).continuous.measurable.comp measurable_fst
  have hg : Measurable (fun p : E × E => fun v => A v p.2) :=
    Measurable.of_eval fun v => (A v).continuous.measurable.comp measurable_snd
  apply ae_apertureScore_injective_of_diffuse (μ.prod μ) hh hg
  intro v w hvw
  have he : (fun z : E × E => A v z.1 - A w z.1) = (fun z => (A v - A w) z.1) := rfl
  rw [he]
  exact gaussian_first_diffuse μ (A v - A w) (hvar v w hvw)

end Translation

section WindowTranslation

open Metric ProbabilityTheory Residual
open scoped ContDiff

variable {φ : ℂ → ℝ} {M : ℝ} {n : ℕ}

/-- An explicit normalized smooth radial density in the unit disk. -/
theorem exists_radial_mollifier :
    ∃ (φ : ℂ → ℝ) (M : ℝ), Mollifier φ M ∧ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z w : ℂ, ‖z‖ = ‖w‖ → φ z = φ w) ∧ Function.support φ = ball 0 1 := by
  let f := fun z : ℂ => Real.smoothTransition (1 - ‖z‖ ^ 2)
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hs : Function.support f = ball 0 1 := by
    ext z
    simp only [Function.mem_support, f, ne_eq, Real.smoothTransition.zero_iff_nonpos,
      not_le, mem_ball, dist_zero_right]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have hc : HasCompactSupport f := by
    rw [HasCompactSupport, tsupport, hs, closure_ball _ (by norm_num)]
    exact isCompact_closedBall _ _
  have hmass : 0 < ∫ z, f z := by
    refine (integral_pos_iff_support_of_nonneg (fun z => Real.smoothTransition.nonneg _)
      (hf.continuous.integrable_of_hasCompactSupport hc)).mpr ?_
    rw [hs]
    exact measure_ball_pos volume _ (by norm_num)
  let ψ := fun z => f z / ∫ z, f z
  have hs' : Function.support ψ = ball 0 1 := by
    ext z
    rw [← hs]
    simp only [Function.mem_support, ψ, ne_eq, div_eq_zero_iff, hmass.ne', or_false]
  refine ⟨ψ, 1 / ∫ z, f z, ⟨?_, ?_, ?_, ?_⟩, hf.div_const _, ?_, ?_, hs'⟩
  · exact fun z => div_nonneg (Real.smoothTransition.nonneg _) hmass.le
  · exact fun z => div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) hmass.le
  · unfold ψ
    rw [integral_div, div_self hmass.ne']
  · intro z hz
    have hmem : z ∈ Function.support ψ := hz
    rw [hs', mem_ball, dist_zero_right] at hmem
    exact hmem.le
  · rw [HasCompactSupport, tsupport, hs', closure_ball _ (by norm_num)]
    exact isCompact_closedBall _ _
  · intro z w he
    simp only [ψ, f, he]

/-- The unshifted average has unit mass at every positive window length. -/
theorem windowKernel_mass (hm : Mollifier φ M) (hn : 0 < n) (x : ℂ) :
    (∫ z, windowKernel φ n 0 x z) = 1 := by
  let k := fun i : ℕ => scaled φ x (firstRadius n 0 * (1/2) ^ i)
  have hmass (i : ℕ) : (∫ z, k i z) = 1 := by
    apply hm.scaled_mass
    unfold firstRadius
    positivity
  have hint (i : ℕ) : Integrable (k i) :=
    Integrable.of_integral_ne_zero ((hmass i).trans_ne one_ne_zero)
  change (∫ z, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, k i z) = 1
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
  simp [hmass, inv_mul_cancel₀ (show (n : ℝ) ≠ 0 by positivity)]

/-- No point farther than the largest radius can affect this average. -/
theorem windowKernel_support (hm : Mollifier φ M) {x z : ℂ}
    (hz : windowKernel φ n 0 x z ≠ 0) : dist z x ≤ (1/2 : ℝ) ^ n := by
  by_contra h
  apply hz
  unfold windowKernel Residual.average
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  let r := firstRadius n 0 * (1/2) ^ i
  have hr : 0 < r := by unfold r firstRadius; positivity
  have hle : r ≤ (1/2 : ℝ) ^ n := by
    simp only [r, firstRadius, sub_zero, Int.toNat_natCast, ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  change φ (r⁻¹ • (x - z)) / r ^ 2 = 0
  suffices φ (r⁻¹ • (x - z)) = 0 from by rw [this, zero_div]
  by_contra hne
  have hnorm := hm.support _ hne
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr,
    mul_one, norm_sub_rev, ← dist_eq_norm] at hnorm
  exact h (hnorm.trans hle)

theorem windowKernel_constant (hm : Mollifier φ M) (hn : 0 < n)
    {x : ℂ} {c : ℝ} {f : ℂ → ℝ} (hf : ∀ z, dist z x ≤ (1/2 : ℝ) ^ n → f z = c) :
    (∫ z, f z * windowKernel φ n 0 x z) = c := by
  calc
    _ = ∫ z, c * windowKernel φ n 0 x z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : windowKernel φ n 0 x z = 0
      · simp only [hz, mul_zero]
      · simp only [hf z (windowKernel_support hm hz)]
    _ = c := by rw [integral_const_mul, windowKernel_mass hm hn, mul_one]

/-- The same translated kernel integrates the difference of two linear
tests exactly. No symmetry or centering of the mollifier is required. -/
theorem windowKernel_linear_difference (hm : Mollifier φ M) (hn : 0 < n)
    {x y : ℂ} (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6)
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (F : ℂ →L[ℝ] ℝ) (he : ∀ z, ‖z‖ ≤ 7 → f z = F z) :
    (∫ z, f z * windowKernel φ n 0 x z) - (∫ z, f z * windowKernel φ n 0 y z) =
      F (x - y) := by
  let k := windowKernel φ n 0 0
  have hk : Integrable k :=
    Integrable.of_integral_ne_zero ((windowKernel_mass hm hn 0).trans_ne one_ne_zero)
  have shift (a : ℂ) : (∫ z, f z * windowKernel φ n 0 a z) = ∫ z, f (a + z) * k z := by
    rw [← integral_add_left_eq_self (fun z => f z * windowKernel φ n 0 a z) a]
    simp only [k, windowKernel, Residual.average, scaled, show ∀ z : ℂ, a - (a + z) = 0 - z
      from fun z => by abel]
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf
  have hint (a : ℂ) : Integrable (fun z => f (a + z) * k z) :=
    hk.bdd_mul (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => hC (a + z))
  rw [shift x, shift y, ← integral_sub (hint x) (hint y)]
  calc
    _ = ∫ z, F (x-y) * k z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : k z = 0
      · simp only [hz, mul_zero, sub_zero]
      have hz' := windowKernel_support hm hz
      rw [dist_zero_right] at hz'
      have h1 : (1/2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp only
      rw [he (x + z) ((norm_add_le _ _).trans (by linarith)),
        he (y + z) ((norm_add_le _ _).trans (by linarith)), ← sub_mul, ← map_sub, add_sub_add_right_eq_sub]
    _ = _ := by rw [integral_const_mul, windowKernel_mass hm hn, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A test-function covariance identity. For a Gaussian free field the
linear observation corresponding to a smooth compactly supported test
is its Dirichlet pairing with the field. Here only the unshifted windows
and observations with centers in the radius-six ball are used. -/
def WindowCovariance (μ : Measure E) (A : ℕ → ℂ → E →L[ℝ] ℝ) (φ : ℂ → ℝ) : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 (15/2 : ℝ) →
    ∃ L : E →L[ℝ] ℝ, ∀ n : ℕ, 0 < n → ∀ x : ℂ, ‖x‖ ≤ 6 →
      cov[⇑(A n x), ⇑L; μ] = ∫ z, f z * windowKernel φ n 0 x z

variable {μ : Measure E} [IsGaussian μ] {A : ℕ → ℂ → E →L[ℝ] ℝ}

/-- Averaging the continuous linear observations at single radii. -/
def linearWindow (B : ℝ → ℂ → E →L[ℝ] ℝ) (n : ℕ) (t : ℤ) (x : ℂ) : E →L[ℝ] ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, B (firstRadius n t * (1/2) ^ i) x

omit [MeasurableSpace E] [BorelSpace E] in
theorem linearWindow_apply (B : ℝ → ℂ → E →L[ℝ] ℝ) (n : ℕ) (t : ℤ) (x : ℂ) (p : E) :
    linearWindow B n t x p = smoothed (fun r z => ⇑(B r z)) n t x p := by
  simp only [linearWindow, ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply, smoothed]

/-- One covariance identity per smooth test suffices. It is only required
for individual convolutions, without hypotheses on averaged covariances. -/
def MollifierCovariance (μ : Measure E) (B : ℝ → ℂ → E →L[ℝ] ℝ) (φ : ℂ → ℝ) : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 (15/2 : ℝ) →
    ∃ L : E →L[ℝ] ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : ℂ, ‖x‖ ≤ 6 →
      cov[⇑(B r x), ⇑L; μ] = ∫ z, f z * scaled φ x r z

/-- Weak Green identity on interior tests. The observation indexed by
the negative Laplacian of the test supplies its Cameron–Martin probe. -/
def GreenTestCovariance (μ : Measure E) (D : (ℂ → ℝ) → E →L[ℝ] ℝ) : Prop :=
  ∀ f k : ℂ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ closedBall 0 (15/2 : ℝ) →
    ContDiff ℝ ∞ k → tsupport k ⊆ closedBall 0 (15/2 : ℝ) →
      cov[⇑(D k), ⇑(D (-(Laplacian.laplacian f))); μ] = ∫ z, f z * k z

omit [IsGaussian μ] [BorelSpace E] in
theorem GreenTestCovariance.mollifiers {D : (ℂ → ℝ) → E →L[ℝ] ℝ}
    (hd : GreenTestCovariance μ D) (hm : Mollifier φ M) (hφ : ContDiff ℝ ∞ φ) :
    MollifierCovariance μ (fun r x => D (scaled φ x r)) φ := by
  intro f hf hs
  refine ⟨D (-(Laplacian.laplacian f)), fun r hr h1 x hx => hd f _ hf hs ?_ ?_⟩
  · have htr : ContDiff ℝ ∞ (fun z : ℂ => r⁻¹ • (x - z)) := by fun_prop
    exact (hφ.comp htr).div_const _
  · refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have hne : φ (r⁻¹ • (x - z)) ≠ 0 := by
      intro h
      exact hz (by simp only [scaled, h, zero_div])
    have hnorm := hm.support _ hne
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr,
      mul_one, norm_sub_rev] at hnorm
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_sub_norm_le z x]

theorem MollifierCovariance.window {B : ℝ → ℂ → E →L[ℝ] ℝ}
    (hc : MollifierCovariance μ B φ) (hm : Mollifier φ M) :
    WindowCovariance μ (fun n => linearWindow B n 0) φ := by
  intro f hf hs
  obtain ⟨L, hL⟩ := hc f hf hs
  refine ⟨L, fun n _ x hx => ?_⟩
  let r (i : ℕ) := firstRadius n 0 * (1/2 : ℝ) ^ i
  have hr (i : ℕ) : 0 < r i ∧ r i ≤ 1 := by
    unfold r
    rw [firstRadius, ← pow_add]
    exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hcompact : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuous hf.continuous
  have hi (i : ℕ) (_ : i ∈ Finset.range n) :
      Integrable (fun z => f z * scaled φ x (r i) z) := by
    have hint : Integrable (scaled φ x (r i)) :=
      Integrable.of_integral_ne_zero ((hm.scaled_mass (hr i).1 x).trans_ne one_ne_zero)
    exact hint.bdd_mul hf.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have he (z : ℂ) : f z * windowKernel φ n 0 x z =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f z * scaled φ x (r i) z := by
    rw [windowKernel, Residual.average, mul_left_comm, Finset.mul_sum]
  have hId : ⇑(linearWindow B n 0 x) =
      fun p => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, B (r i) x p :=
    funext (linearWindow_apply B n 0 x)
  have hmem (i : ℕ) (_ : i ∈ Finset.range n) : MemLp (⇑(B (r i) x)) 2 μ :=
    IsGaussian.memLp_dual μ _ 2 (by simp)
  simp_rw [he]
  rw [hId, covariance_const_mul_left, covariance_fun_sum_left' hmem
    (IsGaussian.memLp_dual μ L 2 (by simp)), integral_const_mul, integral_finsetSum _ hi]
  exact congrArg (fun a : ℝ => (n : ℝ)⁻¹ * a)
    (Finset.sum_congr rfl fun i _ => hL (r i) (hr i).1 (hr i).2 x hx)

/-- Smooth, compactly supported linear tests distinguish any two centers.
The conclusion also covers centers much closer than the smoothing radius. -/
theorem WindowCovariance.diffuse (hc : WindowCovariance μ A φ) (hm : Mollifier φ M)
    (hn : 0 < n) {x y : ℂ} (hx : ‖x‖ ≤ 6) (hy : ‖y‖ ≤ 6) (hne : x ≠ y) :
    NullSingletonClass ((μ.prod μ).map (fun z => A n x z.1 - A n y z.1)) := by
  have hnorm : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨F, _, hF⟩ := exists_dual_vector ℝ (x - y) hnorm
  let β : ContDiffBump (0 : ℂ) := ⟨7, 15/2, by norm_num, by norm_num⟩
  let f := fun z => β z * F z
  have hf : ContDiff ℝ ∞ f := β.contDiff.mul F.contDiff
  have hs : tsupport f ⊆ closedBall 0 (15/2 : ℝ) :=
    tsupport_mul_subset_left.trans (by rw [β.tsupport_eq])
  have hcompact : HasCompactSupport f :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have he (z : ℂ) (hz : ‖z‖ ≤ 7) : f z = F z := by
    rw [show f z = β z * F z from rfl, β.one_of_mem_closedBall, one_mul]
    simpa only [mem_closedBall, dist_zero_right] using hz
  obtain ⟨L, hL⟩ := hc f hf hs
  apply gaussian_difference_diffuse μ (A n x) (A n y) L
  rw [hL n hn x hx, hL n hn y hy, ← sub_ne_zero,
    windowKernel_linear_difference hm hn hx hy hf.continuous hcompact F he, hF]
  exact hnorm

/-- Diffuse observations on the square of half-width four. -/
theorem WindowCovariance.diffuse_of_square (hc : WindowCovariance μ A φ) (hm : Mollifier φ M)
    (hn : 0 < n) {x y : ℂ} (hx : |x.re| ≤ 4 ∧ |x.im| ≤ 4)
    (hy : |y.re| ≤ 4 ∧ |y.im| ≤ 4) (hne : x ≠ y) :
    NullSingletonClass ((μ.prod μ).map (fun z => A n x z.1 - A n y z.1)) := by
  have bound (z : ℂ) (hz : |z.re| ≤ 4 ∧ |z.im| ≤ 4) : ‖z‖ ≤ 6 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hz.1 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hz.2 2
    rw [sq_abs] at h₁ h₂
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith
  exact hc.diffuse hm hn (bound x hx) (bound y hy) hne

variable [CompleteSpace E] [SecondCountableTopology E]

/-- A single smooth test vanishes near the central and inner pieces and
is one near the entire outer annulus. Every window of length at least
three sees the exact prescribed value. -/
theorem WindowCovariance.shift (hc : WindowCovariance μ A φ) (hm : Mollifier φ M)
    (t : ℝ) :
    ∃ T : E × E → E × E, Measurable T ∧ (μ.prod μ).map T ≪ μ.prod μ ∧
      ∀ᵐ p ∂μ.prod μ, ∀ᶠ n in atTop, (fun x => A n x (T p).2) = (fun x => A n x p.2) ∧
        (∀ x ∈ closedBall (0 : ℂ) 2, A n x (T p).1 = A n x p.1) ∧
        (∀ x ∈ closedBall (0 : ℂ) 3 \ ball 0 (5/2),
          A n x (T p).1 = A n x p.1 - t) := by
  let α : ContDiffBump (0 : ℂ) := ⟨13/4, 7/2, by norm_num, by norm_num⟩
  let β : ContDiffBump (0 : ℂ) := ⟨17/8, 19/8, by norm_num, by norm_num⟩
  let f := fun z => α z - β z
  have hf : ContDiff ℝ ∞ f := α.contDiff.sub β.contDiff
  have hs : tsupport f ⊆ closedBall 0 (15/2 : ℝ) := by
    refine (tsupport_sub α β).trans ?_
    rw [α.tsupport_eq, β.tsupport_eq]
    exact union_subset (closedBall_subset_closedBall (by norm_num [α]))
      (closedBall_subset_closedBall (by norm_num [β]))
  obtain ⟨L, hL⟩ := hc f hf hs
  have hr (n : ℕ) (hn : 3 ≤ n) : (1/2 : ℝ) ^ n ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans (by norm_num)
  refine gaussian_observation_shift_of_covariance μ L A ?_ ?_ t
  · filter_upwards [eventually_ge_atTop 3] with n hn x hx
    rw [mem_closedBall, dist_zero_right] at hx
    rw [hL n (by omega) x (by linarith)]
    refine windowKernel_constant hm (by omega) fun z hz => ?_
    have ht := dist_triangle z x 0
    rw [dist_zero_right x] at ht
    have h1 : z ∈ closedBall 0 α.rIn := mem_closedBall.mpr (by
      change dist z 0 ≤ 13/4
      linarith [hr n hn])
    have h2 : z ∈ closedBall 0 β.rIn := mem_closedBall.mpr (by
      change dist z 0 ≤ 17/8
      linarith [hr n hn])
    simp only [f, α.one_of_mem_closedBall h1, β.one_of_mem_closedBall h2, sub_self]
  · filter_upwards [eventually_ge_atTop 3] with n hn x hx
    obtain ⟨h3, h5⟩ := hx
    rw [mem_closedBall, dist_zero_right] at h3
    rw [mem_ball, dist_zero_right, not_lt] at h5
    rw [hL n (by omega) x (by linarith)]
    refine windowKernel_constant hm (by omega) fun z hz => ?_
    have ht := dist_triangle z x 0
    have ht' := dist_triangle_left x 0 z
    rw [dist_zero_right x] at ht ht'
    have h1 : z ∈ closedBall 0 α.rIn := mem_closedBall.mpr (by
      change dist z 0 ≤ 13/4
      linarith [hr n hn])
    have h2 : β.rOut ≤ dist z 0 := by
      change 19/8 ≤ dist z 0
      linarith [hr n hn]
    simp only [f, α.one_of_mem_closedBall h1, β.zero_of_le_dist h2, sub_zero]

end WindowTranslation

end Peres
end

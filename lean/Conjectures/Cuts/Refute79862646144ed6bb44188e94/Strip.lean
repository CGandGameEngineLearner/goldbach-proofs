import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Uniform exclusion of narrow strips

The spatial index `X` may be uncountable. We count finite collections of specified
levels, slopes, intercepts and spatial grid points before applying Borel–Cantelli.
The first argument isolates the fixed-set small-ball and spatial estimates.
The remaining arguments derive both from Gaussian covariance and regularity
assumptions, and construct the spatial nets on the closed observation disk.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace Peres

/-- For every sufficiently large window, every allowed line misses more than
half the levels. Equality at the tolerance counts as a hit. -/
def StripExclusion (τ : ℝ) (h g : ℕ → ℝ) : Prop :=
  ∀ᶠ J : ℕ in atTop, ∀ v w : ℝ, |v| ≤ 1 → |w| ≤ (J : ℝ) ^ 2 →
    2 * ((Finset.Ico J (2 * J)).filter (fun j => |g j - v * h j - w| ≤ τ)).card < J

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {h g : Ω → X → ℕ → ℝ} {τ : ℝ}

/-- The event of hits at a specified finite set of levels at a deterministic point. -/
def stripHits (h g : Ω → X → ℕ → ℝ) (x : X) (t v w : ℝ) (s : Finset ℕ) : Set Ω :=
  {ω | ∀ j ∈ s, |g ω x j - v * h ω x j - w| ≤ t}

/-- A spatial grid approximates both fields with vanishing error, uniformly in
the window, and the first field on the grid grows at most linearly. -/
def StripInterpolation (μ : Measure Ω) (points : ℕ → Finset X)
    (h g : Ω → X → ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ L : ℝ, 0 ≤ L ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ J : ℕ in atTop, ∀ x : X, ∃ y ∈ points J, ∀ j ∈ Finset.Ico J (2 * J),
      |g ω x j - g ω y j| ≤ ε ∧ |h ω x j - h ω y j| ≤ ε ∧ |h ω y j| ≤ L * J

/-- Exponential spatial grid size and a bound on a specified set of hits.
The factor `C` allows for the first level, which need have no innovation.
The parameter `r` is the square root of the per-level bound. -/
def StripNet (μ : Measure Ω) (τ : ℝ) (h g : Ω → X → ℕ → ℝ) : Prop :=
  IsFiniteMeasure μ ∧
  ∃ (points : ℕ → Finset X) (K r C : ℝ),
    1 ≤ K ∧ 0 < r ∧ 2 * K * r < 1 ∧ 0 ≤ C ∧
    StripInterpolation μ points h g ∧
    ∀ᶠ J : ℕ in atTop, ((points J).card : ℝ) ≤ K ^ J ∧
      ∀ x ∈ points J, ∀ v w : ℝ, ∀ s ⊆ Finset.Ico J (2 * J),
        μ.real (stripHits h g x (2 * τ) v w s) ≤ C * (r ^ 2) ^ s.card

namespace Strip

/-- Mesh `1 / d` on the interval `[-N,N]`. -/
def mesh (N d : ℕ) : Finset ℝ :=
  (Finset.range (2 * N * d + 1)).image (fun i : ℕ => (i : ℝ) / d - N)

theorem mesh_card (N d : ℕ) :
    ((mesh N d).card : ℝ) ≤ 2 * (N : ℝ) * d + 1 := by
  have h : (mesh N d).card ≤ 2 * N * d + 1 :=
    Finset.card_image_le.trans (Finset.card_range _).le
  exact_mod_cast h

theorem exists_mesh (N d : ℕ) (hd : 0 < d) {u : ℝ} (hu : |u| ≤ N) :
    ∃ u' ∈ mesh N d, |u - u'| ≤ 1 / (d : ℝ) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  let a := (u + N) * d
  have ha : 0 ≤ a := mul_nonneg (by linarith) hd'.le
  have hb : a ≤ ((2 * N * d : ℕ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hd'.le
  refine ⟨(⌊a⌋₊ : ℝ) / d - N, Finset.mem_image.mpr ⟨⌊a⌋₊,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le hb)), rfl⟩, ?_⟩
  rw [le_div_iff₀ hd']
  have he : (u - ((⌊a⌋₊ : ℝ) / d - N)) * d = a - (⌊a⌋₊ : ℝ) := by
    dsimp [a]
    field_simp
    ring
  have ht : |(u - ((⌊a⌋₊ : ℝ) / d - N)) * d| ≤ 1 := by
    rw [he]
    exact Nat.abs_sub_floor_le ha
  simpa only [abs_mul, abs_of_pos hd'] using ht

/-- All sets of levels containing at least half of the window. -/
def choices (J : ℕ) : Finset (Finset ℕ) :=
  (Finset.Ico J (2 * J)).powerset.filter (fun s => J ≤ 2 * s.card)

theorem choices_card (J : ℕ) : ((choices J).card : ℝ) ≤ 2 ^ J := by
  have h : (choices J).card ≤ 2 ^ J := by
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_powerset, Nat.card_Ico, show 2 * J - J = J by omega]
  exact_mod_cast h

/-- A finite union estimate with a real-valued upper bound on the number of choices. -/
theorem union_bound {ι : Type*} {s : Finset ι} {f : ι → Set Ω} {N b : ℝ}
    (hs : (s.card : ℝ) ≤ N) (hb : 0 ≤ b) (hf : ∀ i ∈ s, μ.real (f i) ≤ b) :
    μ.real (⋃ i ∈ s, f i) ≤ N * b := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ b hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hb

/-- The bad event is a finite union. No measurability of a supremum over
all possible positions or lines is needed. -/
def bad (points : ℕ → Finset X) (h g : Ω → X → ℕ → ℝ) (τ : ℝ) (J : ℕ) : Set Ω :=
  ⋃ x ∈ points J, ⋃ v ∈ mesh 1 (J ^ 2), ⋃ w ∈ mesh (J ^ 2) (J ^ 2),
    ⋃ s ∈ choices J, stripHits h g x (2 * τ) v w s

theorem bad_bound {points : ℕ → Finset X} {K r C : ℝ} {J : ℕ}
    (hJ : 1 ≤ J) (hr : 0 < r) (hr' : r ≤ 1) (hC : 0 ≤ C)
    (hn : ((points J).card : ℝ) ≤ K ^ J)
    (hs : ∀ x ∈ points J, ∀ v w : ℝ, ∀ s ⊆ Finset.Ico J (2 * J),
       μ.real (stripHits h g x (2 * τ) v w s) ≤ C * (r ^ 2) ^ s.card) :
    μ.real (bad points h g τ J) ≤ (9 * C) * ((J : ℝ) ^ 6 * (2 * K * r) ^ J) := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hv : ((mesh 1 (J ^ 2)).card : ℝ) ≤ 3 * (J : ℝ) ^ 2 := by
    apply (mesh_card _ _).trans
    push_cast
    linarith [one_le_pow₀ (n := 2) hJ']
  have hw : ((mesh (J ^ 2) (J ^ 2)).card : ℝ) ≤ 3 * (J : ℝ) ^ 4 := by
    apply (mesh_card _ _).trans
    push_cast
    linarith [one_le_pow₀ (n := 4) hJ']
  calc
    _ ≤ K ^ J * (3 * (J : ℝ) ^ 2 * (3 * (J : ℝ) ^ 4 * (2 ^ J * (C * r ^ J)))) := by
      unfold bad
      refine union_bound hn (by positivity) fun x hx => ?_
      refine union_bound hv (by positivity) fun v _ => ?_
      refine union_bound hw (by positivity) fun w _ => ?_
      refine union_bound (choices_card J) (by positivity) fun s hsel => ?_
      obtain ⟨hsub, hsize⟩ := Finset.mem_filter.mp hsel
      refine (hs x hx v w s (Finset.mem_powerset.mp hsub)).trans ?_
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hsize) hC
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- The finite-exception summability step works for arbitrary finite measures. -/
theorem ae_avoid [IsFiniteMeasure μ] {s : ℕ → Set Ω} {f : ℕ → ℝ}
    (hs : Summable f) (hu : ∀ᶠ J in atTop, μ.real (s J) ≤ f J) :
    ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ω ∉ s J := by
  have ha : Summable (fun J => μ.real (s J)) := by
    apply hs.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using hu
  apply ae_eventually_notMem
  simpa only [fun S => ofReal_measureReal (measure_ne_top μ S)] using ha.tsum_ofReal_ne_top

theorem ae_avoid_bad [IsFiniteMeasure μ] {points : ℕ → Finset X} {K r C : ℝ}
    (hK : 1 ≤ K) (hr : 0 < r) (hdec : 2 * K * r < 1) (hC : 0 ≤ C)
    (hs : ∀ᶠ J : ℕ in atTop, ((points J).card : ℝ) ≤ K ^ J ∧
      ∀ x ∈ points J, ∀ v w : ℝ, ∀ s ⊆ Finset.Ico J (2 * J),
        μ.real (stripHits h g x (2 * τ) v w s) ≤ C * (r ^ 2) ^ s.card) :
    ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ω ∉ bad points h g τ J := by
  have hd : ‖2 * K * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * K * r)]
    exact hdec
  have hr' : r ≤ 1 := by nlinarith
  apply ae_avoid ((summable_pow_mul_geometric_of_norm_lt_one 6 hd).mul_left (9 * C))
  filter_upwards [eventually_ge_atTop 1, hs] with J hJ hdata
  exact bad_bound hJ hr hr' hC hdata.1 hdata.2

/-- Joint interpolation in the two fields, slope and intercept. -/
theorem transfer_hit {a a' b b' v v' w w' t ε δ M : ℝ}
    (h : |b - v * a - w| ≤ t) (hv : |v| ≤ 1) (ha : |a - a'| ≤ ε)
    (hb : |b - b'| ≤ ε) (ha' : |a'| ≤ M)
    (hv' : |v - v'| ≤ δ) (hw' : |w - w'| ≤ δ) :
    |b' - v' * a' - w'| ≤ t + ε + ε + δ * M + δ := by
  have h₁ : |b' - b| ≤ ε := by rwa [abs_sub_comm]
  have h₂ : |v * (a - a')| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans (by simpa using ha)
  have h₃ : |(v - v') * a'| ≤ δ * M := by
    rw [abs_mul]
    exact mul_le_mul hv' ha' (abs_nonneg _) ((abs_nonneg _).trans hv')
  rw [show b' - v' * a' - w' =
    (b - v * a - w) + (b' - b) + v * (a - a') + (v - v') * a' + (w - w') by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ hw')
  refine (abs_add_le _ _).trans (add_le_add ?_ h₃)
  refine (abs_add_le _ _).trans (add_le_add ?_ h₂)
  exact (abs_add_le _ _).trans (add_le_add h h₁)

theorem mesh_cost {L : ℝ} (hτ : 0 < τ) :
    ∀ᶠ J : ℕ in atTop,
      τ + τ / 4 + τ / 4 + (1 / (J : ℝ) ^ 2) * (L * J) + 1 / (J : ℝ) ^ 2 ≤ 2 * τ := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * (L + 1) / τ))]
    with J hJ h
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : 0 < (J : ℝ) := by linarith
  have h' : 2 * (L + 1) ≤ (J : ℝ) * τ := (div_le_iff₀ hτ).mp h
  field_simp
  linarith [mul_le_mul_of_nonneg_right h' hJ0.le]

omit [MeasurableSpace Ω] in
theorem mem_bad_of_many {points : ℕ → Finset X} {ω : Ω} {L v w : ℝ} {x : X} {J : ℕ}
    (hJ : 1 ≤ J)
    (hc : τ + τ / 4 + τ / 4 + (1 / (J : ℝ) ^ 2) * (L * J) + 1 / (J : ℝ) ^ 2 ≤ 2 * τ)
    (hx : ∃ y ∈ points J, ∀ j ∈ Finset.Ico J (2 * J),
      |g ω x j - g ω y j| ≤ τ / 4 ∧ |h ω x j - h ω y j| ≤ τ / 4 ∧ |h ω y j| ≤ L * J)
    (hv : |v| ≤ 1) (hw : |w| ≤ (J : ℝ) ^ 2)
    (hmany : J ≤ 2 *
      ((Finset.Ico J (2 * J)).filter (fun j => |g ω x j - v * h ω x j - w| ≤ τ)).card) :
    ω ∈ bad points h g τ J := by
  obtain ⟨y, hy, hnear⟩ := hx
  have hd : 0 < J ^ 2 := by positivity
  obtain ⟨v', hv', hvd⟩ := exists_mesh 1 (J ^ 2) hd (u := v) (by simpa using hv)
  obtain ⟨w', hw', hwd⟩ := exists_mesh (J ^ 2) (J ^ 2) hd (u := w) (by simpa using hw)
  rw [Nat.cast_pow] at hvd hwd
  let s := (Finset.Ico J (2 * J)).filter (fun j => |g ω x j - v * h ω x j - w| ≤ τ)
  have hs : s ∈ choices J :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hmany⟩
  unfold bad
  refine Set.mem_iUnion₂.mpr ⟨y, hy, Set.mem_iUnion₂.mpr ⟨v', hv',
    Set.mem_iUnion₂.mpr ⟨w', hw', Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩⟩⟩⟩
  intro j hj
  obtain ⟨hj', hhit⟩ := Finset.mem_filter.mp hj
  obtain ⟨hgb, hha, hbound⟩ := hnear j hj'
  exact (transfer_hit hhit hv hha hgb hbound hvd hwd).trans hc

end Strip

/-- A single random onset works simultaneously for every spatial point,
including a point selected using the entire sample. -/
theorem stripExclusion_uniform_ae (hτ : 0 < τ) (A : StripNet μ τ h g) :
    ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ (x : X) (v w : ℝ), |v| ≤ 1 → |w| ≤ (J : ℝ) ^ 2 →
      2 * ((Finset.Ico J (2 * J)).filter
        (fun j => |g ω x j - v * h ω x j - w| ≤ τ)).card < J := by
  obtain ⟨hμ, points, K, r, C, hK, hr, hdec, hC, hint, hs⟩ := A
  filter_upwards [hint, Strip.ae_avoid_bad hK hr hdec hC hs] with ω hi hb
  obtain ⟨L, _, hL⟩ := hi
  filter_upwards [hb, hL (τ / 4) (by positivity), Strip.mesh_cost (L := L) hτ,
    eventually_ge_atTop 1] with J hbad hi' hc hJ
  intro x v w hv hw
  exact lt_of_not_ge fun hm => hbad (Strip.mem_bad_of_many hJ hc (hi' x) hv hw hm)

theorem stripExclusion_ae (hτ : 0 < τ) (A : StripNet μ τ h g) :
    ∀ᵐ ω ∂μ, ∀ x, StripExclusion τ (h ω x) (g ω x) := by
  filter_upwards [stripExclusion_uniform_ae hτ A] with ω hu
  exact fun x => hu.mono fun _ hx => hx x

theorem stripExclusion_selected_ae (hτ : 0 < τ) (A : StripNet μ τ h g) (x : Ω → X) :
    ∀ᵐ ω ∂μ, StripExclusion τ (h ω (x ω)) (g ω (x ω)) := by
  filter_upwards [stripExclusion_ae hτ A] with ω hu using hu (x ω)

/-- Domination of the base marginal suffices, even for arbitrary choices of
the observation point on the marked space. -/
theorem stripExclusion_marked_ae {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    {base : Ξ → Ω} (hbase : AEMeasurable base ν) (hdom : ν.map base ≤ μ)
    (hτ : 0 < τ) (A : StripNet μ τ h g) (x : Ξ → X) :
    ∀ᵐ ξ ∂ν, StripExclusion τ (h (base ξ) (x ξ)) (g (base ξ) (x ξ)) := by
  have he := (stripExclusion_ae hτ A).filter_mono (ae_mono hdom)
  filter_upwards [ae_of_ae_map hbase he] with ξ hu using hu (x ξ)

/-- Intersect the full-measure events over the countably many shifts. -/
theorem stripExclusion_shifts_ae {ι : Type*} [Countable ι]
    {H G : ι → Ω → X → ℕ → ℝ}
    (hτ : 0 < τ) (A : ∀ i, StripNet μ τ (H i) (G i)) :
    ∀ᵐ ω ∂μ, ∀ i x, StripExclusion τ (H i ω x) (G i ω x) :=
  ae_all_iff.mpr fun i => stripExclusion_ae hτ (A i)

end Peres
end

/-! ## Deriving the fixed-set estimate and grid growth from Gaussian covariances -/

noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Real
namespace Peres
variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {h g : Ω → X → ℕ → ℝ} {τ : ℝ}

namespace Strip

/-- Upper bound for the mass of an interval of radius twice the tolerance,
divided by the tolerance. Here σ is a lower bound on the variance. -/
def densityFactor (σ : ℝ) : ℝ := 4 * (√(2 * π * σ))⁻¹

theorem densityFactor_pos {σ : ℝ} (hσ : 0 < σ) : 0 < densityFactor σ := by
  unfold densityFactor
  positivity

theorem gaussian_interval {σ : ℝ} {V : ℝ≥0} (hσ : 0 < σ) (hV : σ ≤ V)
    (m a w τ : ℝ) :
    gaussianReal m V {z | |a + z - w| ≤ 2 * τ} ≤ ENNReal.ofReal (densityFactor σ * τ) := by
  have hV' : V ≠ 0 := NNReal.coe_ne_zero.mp (hσ.trans_le hV).ne'
  have hpdf : ∀ z, gaussianPDF m V z ≤ ENNReal.ofReal ((√(2 * π * σ))⁻¹) := by
    intro z
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    have he : Real.exp (-(z - m) ^ 2 / (2 * V)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    refine (mul_le_of_le_one_right (by positivity) he).trans ?_
    exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hV (by positivity)))
  calc
    _ ≤ gaussianReal m V (Set.Icc (w - a - 2 * τ) (w - a + 2 * τ)) := by
      apply measure_mono
      intro z hz
      change |a + z - w| ≤ 2 * τ at hz
      obtain ⟨hl, hu⟩ := abs_le.mp hz
      exact ⟨by linarith, by linarith⟩
    _ ≤ ∫⁻ _ in Set.Icc (w - a - 2 * τ) (w - a + 2 * τ),
        ENNReal.ofReal ((√(2 * π * σ))⁻¹) := by
      rw [gaussianReal_apply m hV']
      exact lintegral_mono hpdf
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold densityFactor
      ring

/-- Integrate the independent Gaussian innovation over each possible past.
The centre of the interval may be any measurable function of that past. -/
theorem independent_interval {Y : Type*} [MeasurableSpace Y] {past : Ω → Y}
    {A : Set Y} {u : Y → ℝ} {Z : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hp : AEMeasurable past μ) (hA : MeasurableSet A) (hu : Measurable u)
    (hZ : HasGaussianLaw Z μ) (hV : σ ≤ Var[Z; μ]) (hi : IndepFun past Z μ) (w : ℝ) :
    μ.real {ω | past ω ∈ A ∧ |u (past ω) + Z ω - w| ≤ 2 * τ} ≤
      densityFactor σ * τ * μ.real (past ⁻¹' A) := by
  have := hZ.isProbabilityMeasure
  let T : Set (Y × ℝ) := {p | p.1 ∈ A ∧ |u p.1 + p.2 - w| ≤ 2 * τ}
  have hT : MeasurableSet T :=
    (hA.preimage measurable_fst).inter
      (measurableSet_le (f := fun p : Y × ℝ => |u p.1 + p.2 - w|) (by fun_prop)
        (measurable_const (a := 2 * τ)))
  have hV' : σ ≤ (Var[Z; μ].toNNReal : ℝ) := by
    rwa [Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hb : μ ((fun ω => (past ω, Z ω)) ⁻¹' T) ≤
      ENNReal.ofReal (densityFactor σ * τ) * μ (past ⁻¹' A) := by
    rw [← Measure.map_apply_of_aemeasurable (hp.prodMk hZ.aemeasurable) hT,
      hi.map_prod_eq_prod_map_map hp hZ.aemeasurable, hZ.map_eq_gaussianReal,
      Measure.prod_apply hT, ← Measure.map_apply_of_aemeasurable hp hA,
      ← lintegral_indicator_const hA]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      refine le_trans (measure_mono ?_) (gaussian_interval hσ hV' _ (u y) w τ)
      exact fun _ hz => hz.2
    · simp [T, Set.preimage, hy]
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos (densityFactor_pos hσ) hτ).le] at ht
  exact ht

/-- Covariance of a random walk on the given window, with an unrestricted
offset and a variance slope bounded from below. -/
def WalkCov (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (I : Finset ℕ) (σ : ℝ) : Prop :=
  ∃ a b : ℝ, σ ≤ b ∧
    ∀ i ∈ I, ∀ j ∈ I, i ≤ j → cov[Y i, Y j; μ] = a + b * i

variable {Y : ℕ → Ω → ℝ} {σ : ℝ} {I s : Finset ℕ} {k : ℕ}

/-- The covariance gives independence from the entire vector of earlier
observations together with a variance bound at the next specified level. -/
theorem gaussian_innovation (hY : IsGaussianProcess Y μ) (hc : WalkCov μ Y I σ)
    (hσ : 0 < σ) (hs : s ⊆ I) (hne : s.Nonempty) (hk : k ∈ I) (hlt : ∀ j ∈ s, j < k) :
    IndepFun (fun ω (i : s) => Y i ω) (Y k - Y (s.max' hne)) μ ∧
    σ ≤ Var[Y k - Y (s.max' hne); μ] := by
  have := hY.isProbabilityMeasure
  obtain ⟨a, b, hb, hcov⟩ := hc
  let m := s.max' hne
  have hm : m ∈ s := s.max'_mem hne
  have hmk : m < k := hlt m hm
  have hL (j : ℕ) := (hY.hasGaussianLaw_eval j).memLp_two
  constructor
  · let U := fun i : s => Y i
    let V := fun _ : Unit => Y k - Y m
    have hUV : IsGaussianProcess (Sum.elim U V) μ := by
      apply hY.of_isGaussianProcess
      rintro (i | _)
      · exact ⟨{i.val},
          { toFun x := x ⟨i.val, by simp⟩
            map_add' _ _ := by simp
            map_smul' _ _ := by simp }, by simp [U]⟩
      · exact ⟨{k, m},
          { toFun x := x ⟨k, by simp⟩ - x ⟨m, by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }, by simp [V]⟩
    have hind := hUV.indepFun_of_covariance_eq_zero
      (fun i => hY.aemeasurable i) (fun _ => (hY.aemeasurable k).sub (hY.aemeasurable m))
      (fun i _ => by
        change cov[Y i, Y k - Y m; μ] = 0
        rw [covariance_sub_right (hL _) (hL _) (hL _),
          hcov i (hs i.property) k hk (hlt _ i.property).le,
          hcov i (hs i.property) m (hs hm) (s.le_max' i i.property), sub_self])
    exact hind.comp measurable_id (measurable_pi_apply ())
  · have hk' := hcov k hk k hk le_rfl
    have hm' := hcov m (hs hm) m (hs hm) le_rfl
    rw [covariance_self (hY.aemeasurable _)] at hk' hm'
    change σ ≤ Var[Y k - Y m; μ]
    rw [variance_sub (hL _) (hL _), covariance_comm, hcov m (hs hm) k hk hmk.le, hk', hm']
    have hmk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
    linarith [mul_le_mul_of_nonneg_left hmk' (hσ.le.trans hb)]

theorem gaussian_next_hit (hY : IsGaussianProcess Y μ) (hc : WalkCov μ Y I σ)
    (hσ : 0 < σ) (hτ : 0 < τ) (hs : s ⊆ I) (hne : s.Nonempty)
    (hk : k ∈ I) (hlt : ∀ j ∈ s, j < k) (w : ℝ) :
    μ.real {ω | ∀ j ∈ insert k s, |Y j ω - w| ≤ 2 * τ} ≤
      densityFactor σ * τ * μ.real {ω | ∀ j ∈ s, |Y j ω - w| ≤ 2 * τ} := by
  have := hY.isProbabilityMeasure
  obtain ⟨hi, hV⟩ := gaussian_innovation hY hc hσ hs hne hk hlt
  let A := ⋂ i : s, {z : s → ℝ | |z i - w| ≤ 2 * τ}
  let past := fun ω (i : s) => Y i ω
  have hp : AEMeasurable past μ := .of_eval fun i => hY.aemeasurable i
  have hA : MeasurableSet A :=
    MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have he : {ω | ∀ j ∈ s, |Y j ω - w| ≤ 2 * τ} = past ⁻¹' A := by
    ext ω
    simp [past, A]
  let m : s := ⟨s.max' hne, s.max'_mem hne⟩
  rw [he]
  refine le_trans (measureReal_mono ?_)
    (independent_interval hσ hτ hp hA (measurable_pi_apply m)
      hY.hasGaussianLaw_sub hV hi w)
  intro ω hω
  refine ⟨Set.mem_iInter.mpr (fun i => hω i (Finset.mem_insert_of_mem i.property)), ?_⟩
  change |Y m ω + (Y k ω - Y m ω) - w| ≤ 2 * τ
  rw [show Y m ω + (Y k ω - Y m ω) = Y k ω by ring]
  exact hω k (Finset.mem_insert_self _ _)

/-- Induction in increasing level order charges no factor for the first hit. -/
theorem gaussian_specified_hits (hY : IsGaussianProcess Y μ) (hc : WalkCov μ Y I σ)
    (hσ : 0 < σ) (hτ : 0 < τ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hb : densityFactor σ * τ ≤ q) (w : ℝ) (hs : s ⊆ I) :
    μ.real {ω | ∀ j ∈ s, |Y j ω - w| ≤ 2 * τ} ≤ q⁻¹ * q ^ s.card := by
  have := hY.isProbabilityMeasure
  induction s using Finset.induction_on_max with
  | empty =>
    rw [Finset.card_empty, pow_zero, mul_one]
    exact measureReal_le_one.trans ((one_le_inv₀ hq).mpr hq')
  | insert k s hlt ih =>
    obtain ⟨hk, hs'⟩ := Finset.insert_subset_iff.mp hs
    have hks : k ∉ s := fun h => (hlt k h).false
    rw [Finset.card_insert_of_notMem hks, pow_succ]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.card_empty, pow_zero, one_mul, inv_mul_cancel₀ hq.ne']
      exact measureReal_le_one
    · refine (gaussian_next_hit hY hc hσ hτ hs' hne hk hlt w).trans ?_
      exact (mul_le_mul hb (ih hs') measureReal_nonneg hq.le).trans_eq (by ring)

/-- A Gaussian tail estimate at an arbitrary positive scaling. -/
theorem gaussian_tail {Z : Ω → ℝ} (hZ : HasGaussianLaw Z μ) (hm : μ[Z] = 0)
    {t d K : ℝ} {J : ℕ} (ht : 0 < t)
    (hd : K * J + Var[Z; μ] * t ^ 2 / 2 ≤ t * d) :
    μ.real {ω | d ≤ |Z ω|} ≤ 2 * Real.exp (-K) ^ J := by
  have := hZ.isProbabilityMeasure
  have hlaw : HasLaw Z (gaussianReal 0 Var[Z; μ].toNNReal) μ :=
    ⟨hZ.aemeasurable, by rw [hZ.map_eq_gaussianReal, hm]⟩
  have hu := measure_ge_le_exp_mul_mgf (X := Z) d ht.le
    (hlaw.integrable_comp (integrable_exp_mul_gaussianReal _))
  have hl := measure_le_le_exp_mul_mgf (X := Z) (-d) (neg_nonpos.mpr ht.le)
    (hlaw.integrable_comp (integrable_exp_mul_gaussianReal _))
  rw [mgf_gaussianReal hlaw, Real.coe_toNNReal _ (variance_nonneg _ _),
    ← Real.exp_add] at hu hl
  rw [two_mul, ← Real.exp_nat_mul]
  have he : {ω | d ≤ |Z ω|} ⊆ {ω | d ≤ Z ω} ∪ {ω | Z ω ≤ -d} := by
    intro ω hω
    change d ≤ |Z ω| at hω
    rcases le_total 0 (Z ω) with h | h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hω)
    · rw [abs_of_nonpos h] at hω
      exact Or.inr (show Z ω ≤ -d by linarith)
  refine (measureReal_mono he).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add (hu.trans <| Real.exp_le_exp.mpr (by linarith))
    (hl.trans <| Real.exp_le_exp.mpr (by linarith))

/-- The data needed at a single point for the two field coordinates.
The last bound is required only for the field multiplied by the slope. -/
structure CirclePair (μ : Measure Ω) (H G : ℕ → Ω → ℝ) (I : Finset ℕ)
    (σ M : ℝ) : Prop where
  joint : IsGaussianProcess (Sum.elim H G) μ
  first : WalkCov μ H I σ
  second : WalkCov μ G I σ
  cross : ∀ i ∈ I, ∀ j ∈ I, cov[H i, G j; μ] = 0
  size : ∀ j ∈ I, μ[H j] = 0 ∧ Var[H j; μ] ≤ M

variable {H G : ℕ → Ω → ℝ} {M : ℝ}

theorem CirclePair.first_gaussian (h : CirclePair μ H G I σ M) (i : ℕ) :
    HasGaussianLaw (H i) μ :=
  h.joint.hasGaussianLaw_eval (.inl i)

/-- A line of any deterministic slope has at least the second coordinate's
innovation variance. -/
theorem CirclePair.transverse (h : CirclePair μ H G I σ M) (hσ : 0 < σ) (v : ℝ) :
    IsGaussianProcess (fun j ω => G j ω - v * H j ω) μ ∧
    WalkCov μ (fun j ω => G j ω - v * H j ω) I σ := by
  have := h.joint.isProbabilityMeasure
  constructor
  · apply h.joint.of_isGaussianProcess
    intro j
    exact ⟨{Sum.inl j, Sum.inr j},
      { toFun x := x ⟨Sum.inr j, by simp⟩ - v * x ⟨Sum.inl j, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, by simp⟩
  · obtain ⟨a, b, hb, hcov⟩ := h.first
    obtain ⟨a', b', hb', hcov'⟩ := h.second
    refine ⟨a' + v ^ 2 * a, b' + v ^ 2 * b,
      hb'.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hσ.le.trans hb))), ?_⟩
    intro i hi j hj hij
    have hH (k : ℕ) := (h.first_gaussian k).memLp_two.const_mul v
    have hG (k : ℕ) : MemLp (G k) 2 μ :=
      (h.joint.hasGaussianLaw_eval (.inr k)).memLp_two
    rw [covariance_fun_sub_fun_sub (hG i) (hH i) (hG j) (hH j),
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, covariance_comm (G i) (H j),
      h.cross j hj i hi, h.cross i hi j hj, hcov i hi j hj hij, hcov' i hi j hj hij]
    ring

/-- A uniform Gaussian bound over exponentially many choices and linearly
many levels. No independence between different choices is used. -/
theorem ae_gaussian_lists [IsFiniteMeasure μ] {ι : Type*} (T : ℕ → Finset ι)
    (F : ℕ → ι → Ω → ℝ) (t d : ℕ → ℝ) {B K : ℝ} (hK : 1 ≤ K)
    (hdata : ∀ᶠ J : ℕ in atTop,
      ((T J).card : ℝ) ≤ B * J * K ^ J ∧ 0 < t J ∧
      ∀ i ∈ T J, HasGaussianLaw (F J i) μ ∧ μ[F J i] = 0 ∧
        K * J + Var[F J i; μ] * (t J) ^ 2 / 2 ≤ t J * d J) :
    ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ i ∈ T J, |F J i ω| ≤ d J := by
  let E (J : ℕ) := ⋃ i ∈ T J, {ω | d J ≤ |F J i ω|}
  have hdec : ‖K * Real.exp (-K)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < K * Real.exp (-K)),
      Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K]
  have ha : ∀ᵐ ω ∂μ, ∀ᶠ J in atTop, ω ∉ E J := by
    apply ae_avoid ((summable_pow_mul_geometric_of_norm_lt_one 1 hdec).mul_left (2 * B))
    filter_upwards [hdata] with J hd
    obtain ⟨hN, ht, hf⟩ := hd
    calc
      _ ≤ B * J * K ^ J * (2 * Real.exp (-K) ^ J) := by
        unfold E
        refine union_bound hN (by positivity) fun i hi => ?_
        obtain ⟨hz, hm, hs⟩ := hf i hi
        exact gaussian_tail hz hm ht hs
      _ = _ := by rw [mul_pow]; ring
  filter_upwards [ha] with ω hω
  filter_upwards [hω] with J hJ
  exact fun i hi => le_of_not_ge fun hgt => hJ (Set.mem_iUnion₂.mpr ⟨i, hi, hgt⟩)

def GridLaws (μ : Measure Ω) (points : ℕ → Finset X) (h g : Ω → X → ℕ → ℝ)
    (K σ D : ℝ) : Prop :=
  ∀ᶠ J : ℕ in atTop, ((points J).card : ℝ) ≤ K ^ J ∧
    ∀ x ∈ points J, CirclePair μ (fun j ω => h ω x j) (fun j ω => g ω x j)
      (Finset.Ico J (2 * J)) σ (D * J)

variable {points : ℕ → Finset X} {K D : ℝ}

theorem ae_grid_growth [IsFiniteMeasure μ] (hK : 1 ≤ K)
    (hl : GridLaws μ points h g K σ D) :
    ∀ᵐ ω ∂μ, ∀ᶠ J : ℕ in atTop, ∀ x ∈ points J, ∀ j ∈ Finset.Ico J (2 * J),
      |h ω x j| ≤ (K + D / 2) * J := by
  let T (J : ℕ) := points J ×ˢ Finset.Ico J (2 * J)
  let F := fun (_ : ℕ) (i : X × ℕ) ω => h ω i.1 i.2
  have hd : ∀ᶠ J : ℕ in atTop,
      ((T J).card : ℝ) ≤ 1 * (J : ℝ) * K ^ J ∧ (0 : ℝ) < 1 ∧
      ∀ i ∈ T J, HasGaussianLaw (F J i) μ ∧ μ[F J i] = 0 ∧
        K * J + Var[F J i; μ] * 1 ^ 2 / 2 ≤ 1 * ((K + D / 2) * J) := by
    filter_upwards [hl] with J hJ
    refine ⟨?_, zero_lt_one, ?_⟩
    · unfold T
      rw [Finset.card_product, Nat.card_Ico, show 2 * J - J = J by omega,
        Nat.cast_mul, one_mul, mul_comm (J : ℝ)]
      exact mul_le_mul_of_nonneg_right hJ.1 (by positivity)
    · rintro ⟨x, j⟩ hij
      obtain ⟨hx, hj⟩ := Finset.mem_product.mp hij
      have hp := hJ.2 x hx
      have hm := hp.size j hj
      refine ⟨hp.first_gaussian j, hm.1, ?_⟩
      have hv : Var[F J (x, j); μ] ≤ D * J := hm.2
      linarith
  have ha := ae_gaussian_lists T F (fun _ => 1) (fun J => (K + D / 2) * J)
    hK hd
  filter_upwards [ha] with ω hω
  filter_upwards [hω] with J hJ
  exact fun x hx j hj => hJ (x, j) (Finset.mem_product.mpr ⟨hx, hj⟩)

/-- Uniform spatial approximation before discretizing the two line parameters. -/
def Oscillation (μ : Measure Ω) (points : ℕ → Finset X) (h g : Ω → X → ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ J : ℕ in atTop, ∀ x : X, ∃ y ∈ points J, ∀ j ∈ Finset.Ico J (2 * J),
      |g ω x j - g ω y j| ≤ ε ∧ |h ω x j - h ω y j| ≤ ε

theorem interpolation_of_oscillation [IsFiniteMeasure μ] (hK : 1 ≤ K) (hD : 0 ≤ D)
    (hl : GridLaws μ points h g K σ D) (ho : Oscillation μ points h g) :
    StripInterpolation μ points h g := by
  filter_upwards [ae_grid_growth hK hl, ho] with ω hb hx
  refine ⟨K + D / 2, by positivity, ?_⟩
  intro ε hε
  filter_upwards [hb, hx ε hε] with J hJ hnear
  intro x
  obtain ⟨y, hy, hxy⟩ := hnear x
  exact ⟨y, hy, fun j hj => ⟨(hxy j hj).1, (hxy j hj).2, hJ y hy j hj⟩⟩

/-- One choice for the tolerance works for every shift with the same
spatial entropy rate and lower bound on the innovation variance. -/
def tolerance (K σ : ℝ) : ℝ := ((2 * K + 1)⁻¹) ^ 2 / densityFactor σ

theorem tolerance_pos (hK : 1 ≤ K) (hσ : 0 < σ) : 0 < tolerance K σ :=
  div_pos (by positivity) (densityFactor_pos hσ)

theorem net_of_grid [IsFiniteMeasure μ] (hK : 1 ≤ K) (hσ : 0 < σ) (hD : 0 ≤ D)
    (hl : GridLaws μ points h g K σ D) (ho : Oscillation μ points h g) :
    StripNet μ (tolerance K σ) h g := by
  let r := (2 * K + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (inv_le_one₀ (by positivity : 0 < 2 * K + 1)).mpr (by linarith)
  have hdec : 2 * K * r < 1 := by
    unfold r
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity : 0 < 2 * K + 1)]
    linarith
  have hq : r ^ 2 ≤ 1 := by nlinarith
  have hf : densityFactor σ * tolerance K σ ≤ r ^ 2 := by
    unfold tolerance
    rw [mul_div_cancel₀ _ (densityFactor_pos hσ).ne']
  refine ⟨inferInstance, points, K, r, (r ^ 2)⁻¹, hK, hr, hdec, by positivity,
    interpolation_of_oscillation hK hD hl ho, ?_⟩
  filter_upwards [hl] with J hJ
  refine ⟨hJ.1, ?_⟩
  intro x hx v w s hs
  obtain ⟨hy, hc⟩ := (hJ.2 x hx).transverse hσ v
  exact gaussian_specified_hits hy hc hσ (tolerance_pos hK hσ) (by positivity) hq hf w hs

end Strip
end Peres
end

/-! ## Spatial chaining and the observation disk -/

noncomputable section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Real Topology
namespace Peres
variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [PseudoMetricSpace X]
  {h g : Ω → X → ℕ → ℝ} {K σ D C : ℝ} {j₀ : ℕ} {points : ℕ → Finset X}

namespace Strip

/-- The dyadic spatial mesh used at window size J is 2^(-6J). -/
structure Covers (points : ℕ → Finset X) (K : ℝ) : Prop where
  count : ∀ᶠ J : ℕ in atTop, ((points J).card : ℝ) ≤ K ^ J
  cover : ∀ J : ℕ, ∀ x : X, ∃ y ∈ points J, dist x y ≤ 1 / 64 ^ J

/-- Single-coordinate spatial estimate. The optional fixed radius offset
allows a shift of the level indices in either direction. -/
def IncrementLaw (μ : Measure Ω) (h : Ω → X → ℕ → ℝ) (j₀ : ℕ) (C : ℝ) (r : ℕ) : Prop :=
  ∀ j ≥ j₀, ∀ x y : X, dist x y ≤ 1 / 2 ^ (j + r) →
    let Z := fun ω => h ω x j - h ω y j
    HasGaussianLaw Z μ ∧ μ[Z] = 0 ∧ Var[Z; μ] ≤ C * 2 ^ j * dist x y

/-- Only distances up to a fixed fraction of the averaging radius enter
the variance hypothesis. The low levels can be ignored. -/
structure Spatial (μ : Measure Ω) (h : Ω → X → ℕ → ℝ) (j₀ : ℕ) (C : ℝ) : Prop where
  paths : ∀ᵐ ω ∂μ, ∀ j ≥ j₀, Continuous (fun x => h ω x j)
  increments : ∃ r : ℕ, IncrementLaw μ h j₀ C r

def stepCost (K C : ℝ) (n : ℕ) : ℝ := (K ^ 2 * n + C) / 4 ^ n

theorem stepCost_summable (K C : ℝ) : Summable (stepCost K C) := by
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 : ℝ) / 4)
    (by norm_num [Real.norm_eq_abs])).mul_left (K ^ 2)
  have h₂ := (summable_geometric_of_lt_one (r := (1 : ℝ) / 4)
    (by norm_num) (by norm_num)).mul_left C
  refine (h₁.add h₂).congr fun n => ?_
  simp only [stepCost, div_pow, one_pow, pow_one]
  ring

/-- Pairs of neighbouring approximations at consecutive mesh sizes. -/
def links (points : ℕ → Finset X) (j₀ n : ℕ) : Finset ((X × X) × ℕ) :=
  ((points n ×ˢ points (n + 1)).filter (fun p => dist p.1 p.2 ≤ 2 / 64 ^ n)) ×ˢ
    Finset.Ico j₀ (2 * n)

theorem links_card (H : Covers points K) (hK : 1 ≤ K) (j₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((links points j₀ n).card : ℝ) ≤ 2 * K * n * (K ^ 2) ^ n := by
  filter_upwards [H.count, (tendsto_add_atTop_nat 1).eventually H.count] with n hn hn'
  have hc : (((points n ×ˢ points (n + 1)).filter
      (fun p => dist p.1 p.2 ≤ 2 / 64 ^ n)).card : ℝ) ≤ K ^ n * K ^ (n + 1) := by
    refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul hn hn' (by positivity) (by positivity)
  have hi : ((Finset.Ico j₀ (2 * n)).card : ℝ) ≤ 2 * n := by
    rw [Nat.card_Ico]
    exact_mod_cast Nat.sub_le (2 * n) j₀
  unfold links
  rw [Finset.card_product, Nat.cast_mul]
  refine (mul_le_mul hc hi (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ, ← pow_mul, mul_comm 2 n, pow_mul]
  ring

theorem spatial_scale {n j r : ℕ} (hn : r + 1 ≤ n) (hj : j < 2 * n) :
    2 / (64 : ℝ) ^ n ≤ 1 / 2 ^ (j + r) ∧
    (2 : ℝ) ^ j * (2 / 64 ^ n) * (4 ^ n) ^ 2 ≤ 2 := by
  have hpow : (2 : ℝ) ^ j ≤ 4 ^ n := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hj.le
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)).trans_eq ?_
    rw [show (64 : ℝ) = 4 ^ 3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul]
    field_simp

/-- The Gaussian tail estimate at a mesh link uses scaling 4^n. This
compensates for the innovation variance of order 2^(-4n). -/
theorem link_estimate {r : ℕ} (hf : IncrementLaw μ h j₀ C r) (hC : 0 ≤ C) (K : ℝ)
    {n j : ℕ} (hn : r + 1 ≤ n) {x y : X} (he : ((x, y), j) ∈ links points j₀ n) :
    let Z := fun ω => h ω x j - h ω y j
    HasGaussianLaw Z μ ∧ μ[Z] = 0 ∧
      K ^ 2 * n + Var[Z; μ] * (4 ^ n) ^ 2 / 2 ≤ 4 ^ n * stepCost K C n := by
  obtain ⟨hpair, hj⟩ := Finset.mem_product.mp he
  have hd : dist x y ≤ 2 / 64 ^ n := (Finset.mem_filter.mp hpair).2
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
  obtain ⟨hclose, hscale⟩ := spatial_scale hn hhi
  obtain ⟨hg, hm, hv⟩ := hf j hlo x y (hd.trans hclose)
  refine ⟨hg, hm, ?_⟩
  unfold stepCost
  rw [mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ n ≠ 0)]
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_right hv (by positivity)).trans ?_
  have hd' := mul_le_mul_of_nonneg_left hd ((by positivity) : 0 ≤ C * 2 ^ j)
  refine (mul_le_mul_of_nonneg_right hd' (by positivity)).trans ?_
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hscale hC

theorem ae_links [IsFiniteMeasure μ] (H : Covers points K) (hK : 1 ≤ K)
    (hf : Spatial μ h j₀ C) (hC : 0 ≤ C) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ i ∈ links points j₀ n,
      |h ω i.1.1 i.2 - h ω i.1.2 i.2| ≤ stepCost K C n := by
  apply ae_gaussian_lists (links points j₀)
    (fun _ i ω => h ω i.1.1 i.2 - h ω i.1.2 i.2) (fun n => 4 ^ n) (stepCost K C)
    (B := 2 * K) (K := K ^ 2) (one_le_pow₀ hK)
  obtain ⟨r, hr⟩ := hf.increments
  filter_upwards [links_card H hK j₀, eventually_ge_atTop (r + 1)] with n hc hn
  exact ⟨hc, by positivity, fun _ he => link_estimate hr hC K hn he⟩

variable {q : ℕ → X → X}

theorem mesh_limit (hq : ∀ n x, q n x ∈ points n ∧ dist x (q n x) ≤ 1 / 64 ^ n)
    (x : X) : Tendsto (fun n => q n x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun n => (1 / 64 : ℝ) ^ n) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  intro n
  rw [dist_comm, div_pow, one_pow]
  exact (hq n x).2

theorem mesh_link (hq : ∀ n x, q n x ∈ points n ∧ dist x (q n x) ≤ 1 / 64 ^ n)
    (x : X) {j n : ℕ} (hj : j₀ ≤ j) (hj' : j < 2 * n) :
    ((q n x, q (n + 1) x), j) ∈ links points j₀ n := by
  have he := one_div_le_one_div_of_le (by positivity : 0 < (64 : ℝ) ^ n)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨(hq n x).1, (hq (n + 1) x).1⟩, ?_⟩, Finset.mem_Ico.mpr ⟨hj, hj'⟩⟩
  refine (dist_triangle _ x _).trans ?_
  rw [dist_comm _ x]
  exact (add_le_add (hq n x).2 ((hq (n + 1) x).2.trans he)).trans_eq (by ring)

/-- On the event controlling all sufficiently fine links, telescope from
mesh J to the point itself. The tail cost is independent of the point and level. -/
theorem ae_approximation [IsFiniteMeasure μ] (H : Covers points K) (hK : 1 ≤ K)
    (hf : Spatial μ h j₀ C) (hC : 0 ≤ C)
    (hq : ∀ n x, q n x ∈ points n ∧ dist x (q n x) ≤ 1 / 64 ^ n) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ x : X, ∀ j ∈ Finset.Ico J (2 * J),
      |h ω x j - h ω (q J x) j| ≤ ε := by
  filter_upwards [hf.paths, ae_links H hK hf hC] with ω hcont hlinks
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlinks
  intro ε hε
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop j₀,
    (tendsto_sum_nat_add (stepCost K C)).eventually_lt_const hε] with J hJ hJ' htail
  intro x j hj
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
  have hj₀ := hJ'.trans hlo
  let F (n : ℕ) := h ω (q (n + J) x) j
  have hlim : Tendsto F atTop (𝓝 (h ω x j)) :=
    ((hcont j hj₀).tendsto x).comp ((mesh_limit hq x).comp (tendsto_add_atTop_nat J))
  have hstep (n : ℕ) : dist (F n) (F n.succ) ≤ stepCost K C (n + J) := by
    unfold F
    rw [Real.dist_eq, show n.succ + J = n + J + 1 by omega]
    exact hN (n + J) (by omega) _ (mesh_link hq x hj₀ (by omega))
  have hs := (summable_nat_add_iff J).mpr (stepCost_summable K C)
  have ha := dist_le_tsum_of_dist_le_of_tendsto₀ _ hstep hs hlim
  rw [Real.dist_eq, abs_sub_comm] at ha
  simpa only [F, zero_add] using ha.trans htail.le

theorem oscillation_of_spatial [IsFiniteMeasure μ] (H : Covers points K) (hK : 1 ≤ K)
    (hh : Spatial μ h j₀ C) (hg : Spatial μ g j₀ C) (hC : 0 ≤ C) :
    Oscillation μ points h g := by
  choose q hq using H.cover
  filter_upwards [ae_approximation H hK hh hC hq, ae_approximation H hK hg hC hq]
    with ω hu hv
  intro ε hε
  filter_upwards [hu ε hε, hv ε hε] with J hJ hJ'
  exact fun x => ⟨q J x, (hq J x).1, fun j hj => ⟨hJ' x j hj, hJ x j hj⟩⟩

/-- Gaussian covariance and spatial regularity suffice. There is no
probabilistic estimate over sets of levels among the hypotheses. -/
theorem net_of_gaussian [IsFiniteMeasure μ] (H : Covers points K)
    (hK : 1 ≤ K) (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hl : GridLaws μ points h g K σ D)
    (hh : Spatial μ h j₀ C) (hg : Spatial μ g j₀ C) :
    StripNet μ (tolerance K σ) h g :=
  net_of_grid hK hσ hD hl (oscillation_of_spatial H hK hh hg hC)

/-! ### Planar specialization -/

/-- The closed observation disk of radius 3.2. -/
abbrev Disk := {z : ℂ // z ∈ Metric.closedBall (0 : ℂ) (16 / 5)}

def inCell (d : ℕ) (x : Disk) (u : ℝ × ℝ) : Prop :=
  |x.val.re - u.1| ≤ 1 / (d : ℝ) ∧ |x.val.im - u.2| ≤ 1 / (d : ℝ)

theorem cell_diameter {d : ℕ} {x y : Disk} {u : ℝ × ℝ} (hx : inCell d x u)
    (hy : inCell d y u) : dist x y ≤ 4 / (d : ℝ) := by
  rw [Subtype.dist_eq, dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hr := (abs_sub_le x.val.re u.1 y.val.re).trans
    (add_le_add hx.1 ((abs_sub_comm u.1 y.val.re).le.trans hy.1))
  have hi := (abs_sub_le x.val.im u.2 y.val.im).trans
    (add_le_add hx.2 ((abs_sub_comm u.2 y.val.im).le.trans hy.2))
  exact (add_le_add hr hi).trans_eq (by ring)

/-- Build the planar net using a representative inside each nonempty cell.
The selected representatives stay in the observation disk at its boundary. -/
theorem disk_cover_at (n : ℕ) : ∃ P : Finset Disk,
    (P.card : ℝ) ≤ 1089 * 4096 ^ n ∧ ∀ x : Disk, ∃ y ∈ P, dist x y ≤ 1 / 64 ^ n := by
  classical
  let d : ℕ := 4 * 64 ^ n
  have hd : 0 < d := by unfold d; positivity
  let T := mesh 4 d ×ˢ mesh 4 d
  let keys := T.filter (fun u => ∃ x : Disk, inCell d x u)
  have hk : ∀ u : keys, ∃ x : Disk, inCell d x u :=
    fun u => (Finset.mem_filter.mp u.property).2
  choose repr hrepr using hk
  refine ⟨keys.attach.image repr, ?_, ?_⟩
  · have hsize : ((mesh 4 d).card : ℝ) ≤ 33 * 64 ^ n := by
      apply (mesh_card _ _).trans
      unfold d
      push_cast
      linarith [one_le_pow₀ (a := (64 : ℝ)) (n := n) (by norm_num)]
    have he : (keys.attach.image repr).card ≤ T.card := by
      apply Finset.card_image_le.trans
      rw [Finset.card_attach]
      exact Finset.card_filter_le _ _
    refine (Nat.cast_le.mpr he).trans ?_
    unfold T
    rw [Finset.card_product, Nat.cast_mul]
    refine (mul_le_mul hsize hsize (by positivity) (by positivity)).trans_eq ?_
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
    ring
  · intro x
    have hnorm : ‖x.val‖ ≤ 16 / 5 := by
      simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.property
    obtain ⟨a, ha, ha'⟩ := exists_mesh 4 d hd (u := x.val.re)
      ((Complex.abs_re_le_norm _).trans <| hnorm.trans (by norm_num))
    obtain ⟨b, hb, hb'⟩ := exists_mesh 4 d hd (u := x.val.im)
      ((Complex.abs_im_le_norm _).trans <| hnorm.trans (by norm_num))
    have hkey : (a, b) ∈ keys :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, x, ha', hb'⟩
    let u : keys := ⟨(a, b), hkey⟩
    refine ⟨repr u, Finset.mem_image_of_mem repr (Finset.mem_attach _ u), ?_⟩
    refine (cell_diameter (x := x) ⟨ha', hb'⟩ (hrepr u)).trans_eq ?_
    unfold d
    push_cast
    ring

theorem disk_covers : ∃ points : ℕ → Finset Disk, Covers points 8192 := by
  choose points hp using disk_cover_at
  refine ⟨points, ?_, fun J => (hp J).2⟩
  filter_upwards [eventually_ge_atTop 11] with n hn
  have h1089 : (1089 : ℝ) ≤ 2 ^ n :=
    (show (1089 : ℝ) ≤ 2 ^ 11 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hn)
  refine (hp n).1.trans ?_
  rw [show (8192 : ℝ) = 2 * 4096 by norm_num, mul_pow]
  exact mul_le_mul_of_nonneg_right h1089 (by positivity)

def shiftedLevel (a : ℤ) (j : ℕ) : ℕ := ((j : ℤ) - a).toNat

def shifted (a : ℤ) (h : Ω → X → ℕ → ℝ) : Ω → X → ℕ → ℝ :=
  fun ω x j => h ω x (shiftedLevel a j)

@[simp] theorem shiftedLevel_ofNat (a j : ℕ) : shiftedLevel (a : ℤ) j = j - a := by
  unfold shiftedLevel
  omega

omit [MeasurableSpace Ω] [PseudoMetricSpace X] in
theorem shifted_ofNat (a : ℕ) (f : Ω → X → ℕ → ℝ) :
    shifted (a : ℤ) f = fun ω x j => f ω x (j - a) := by
  funext ω x j
  simp only [shifted, shiftedLevel_ofNat]

theorem shifted_level_cast {a : ℤ} {j : ℕ} (hj : a.natAbs ≤ j) :
    (shiftedLevel a j : ℝ) = (j : ℝ) - a := by
  have he : ((shiftedLevel a j : ℕ) : ℤ) = (j : ℤ) - a := by
    unfold shiftedLevel
    omega
  exact_mod_cast he

theorem Spatial.shift (hf : Spatial μ h j₀ C) (hC : 0 ≤ C) (a : ℤ) :
    Spatial μ (shifted a h) (j₀ + a.natAbs) (C * 2 ^ a.natAbs) := by
  constructor
  · filter_upwards [hf.paths] with ω hω
    intro j hj
    exact hω (shiftedLevel a j) (by unfold shiftedLevel; omega)
  · obtain ⟨r, hr⟩ := hf.increments
    refine ⟨a.natAbs + r, ?_⟩
    intro j hj x y hd
    have hshift : shiftedLevel a j ≤ j + a.natAbs := by unfold shiftedLevel; omega
    have hscale : (2 : ℝ) ^ (shiftedLevel a j + r) ≤ 2 ^ (j + (a.natAbs + r)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨hz, hm, hv⟩ := hr (shiftedLevel a j) (by unfold shiftedLevel; omega)
      x y (hd.trans (one_div_le_one_div_of_le (by positivity) hscale))
    refine ⟨hz, hm, hv.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) hC

/-- Circle-average laws at fixed points, uniform in position. Different
points need no spatial independence. The deterministic bound D is only
on the additive constant in the first coordinate's variance. -/
structure CircleLaws (μ : Measure Ω) (h g : Ω → X → ℕ → ℝ)
    (j₀ : ℕ) (σ D : ℝ) : Prop where
  joint : ∀ x, IsGaussianProcess
    (Sum.elim (fun j ω => h ω x j) (fun j ω => g ω x j)) μ
  centered : ∀ x, ∀ i ≥ j₀, μ[fun ω => h ω x i] = 0
  cross : ∀ x, ∀ i ≥ j₀, ∀ j ≥ j₀,
    cov[fun ω => h ω x i, fun ω => g ω x j; μ] = 0
  diagonal : ∀ x, ∃ A B : ℝ, A ≤ D ∧ ∀ i ≥ j₀, ∀ j ≥ i,
    cov[fun ω => h ω x i, fun ω => h ω x j; μ] = A + σ * i ∧
    cov[fun ω => g ω x i, fun ω => g ω x j; μ] = B + σ * i

theorem CircleLaws.grid_shift (hl : CircleLaws μ h g j₀ σ D)
    (hσ : 0 < σ) (hD : 0 ≤ D) (H : Covers points K) (a : ℤ) :
    GridLaws μ points (shifted a h) (shifted a g) K σ (D + 3 * σ) := by
  filter_upwards [H.count, eventually_ge_atTop (j₀ + a.natAbs),
    eventually_ge_atTop 1] with J hN hJ hJ'
  refine ⟨hN, ?_⟩
  intro x _
  obtain ⟨A, B, hA, hdiag⟩ := hl.diagonal x
  have hlarge (i : ℕ) (hi : i ∈ Finset.Ico J (2 * J)) :
      j₀ ≤ shiftedLevel a i ∧ shiftedLevel a i ≤ 3 * J ∧ a.natAbs ≤ i := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    unfold shiftedLevel
    omega
  have hmono (i j : ℕ) (hij : i ≤ j) : shiftedLevel a i ≤ shiftedLevel a j := by
    unfold shiftedLevel
    omega
  constructor
  · let f : ℕ ⊕ ℕ → ℕ ⊕ ℕ := Sum.map (shiftedLevel a) (shiftedLevel a)
    have he : Sum.elim (fun j ω => shifted a h ω x j) (fun j ω => shifted a g ω x j) =
        (Sum.elim (fun j ω => h ω x j) (fun j ω => g ω x j)) ∘ f := by
      funext i
      cases i <;> rfl
    rw [he]
    exact (hl.joint x).comp_right f
  · refine ⟨A - σ * a, σ, le_rfl, ?_⟩
    intro i hi j _ hij
    have ht := (hdiag _ (hlarge i hi).1 _ (hmono i j hij)).1
    rw [shifted_level_cast (hlarge i hi).2.2] at ht
    exact ht.trans (by ring)
  · refine ⟨B - σ * a, σ, le_rfl, ?_⟩
    intro i hi j _ hij
    have ht := (hdiag _ (hlarge i hi).1 _ (hmono i j hij)).2
    rw [shifted_level_cast (hlarge i hi).2.2] at ht
    exact ht.trans (by ring)
  · exact fun i hi j hj => hl.cross x _ (hlarge i hi).1 _ (hlarge j hj).1
  · intro i hi
    obtain ⟨hlo, hhi, _⟩ := hlarge i hi
    refine ⟨hl.centered x _ hlo, ?_⟩
    have ht := (hdiag _ hlo _ le_rfl).1
    have hm : AEMeasurable (fun ω => h ω x (shiftedLevel a i)) μ :=
      (hl.joint x).aemeasurable (.inl (shiftedLevel a i))
    rw [covariance_self hm] at ht
    have hhi' : (shiftedLevel a i : ℝ) ≤ 3 * (J : ℝ) := by exact_mod_cast hhi
    have hJ'' : (1 : ℝ) ≤ J := by exact_mod_cast hJ'
    exact ht.le.trans (by linarith [mul_le_mul_of_nonneg_left hhi' hσ.le,
      mul_le_mul_of_nonneg_left hJ'' hD])

theorem net_of_circle_laws [IsFiniteMeasure μ] (H : Covers points K)
    (hK : 1 ≤ K) (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hl : CircleLaws μ h g j₀ σ D) (hh : Spatial μ h j₀ C) (hg : Spatial μ g j₀ C)
    (a : ℤ) : StripNet μ (tolerance K σ) (shifted a h) (shifted a g) :=
  net_of_gaussian H hK hσ (by positivity) (by positivity)
    (hl.grid_shift hσ hD H a) (hh.shift hC a) (hg.shift hC a)

theorem net_of_disk [IsFiniteMeasure μ] {f l : Ω → Disk → ℕ → ℝ}
    (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hl : CircleLaws μ f l j₀ σ D) (hh : Spatial μ f j₀ C) (hg : Spatial μ l j₀ C)
    (a : ℤ) : StripNet μ (tolerance 8192 σ) (shifted a f) (shifted a l) := by
  obtain ⟨points, H⟩ := disk_covers
  exact net_of_circle_laws H (by norm_num) hσ hD hC hl hh hg a

/-- The two inputs to the final marked argument in its natural-index convention. -/
theorem disk_grids [IsFiniteMeasure μ] {f l : Ω → Disk → ℕ → ℝ}
    (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hl : CircleLaws μ f l j₀ σ D) (hh : Spatial μ f j₀ C) (hg : Spatial μ l j₀ C) :
    ∀ a : ℕ, ∃ (points : ℕ → Finset Disk) (D' : ℝ), 0 ≤ D' ∧
      GridLaws μ points (fun ω x j => f ω x (j - a)) (fun ω x j => l ω x (j - a))
        8192 σ D' ∧
      Oscillation μ points (fun ω x j => f ω x (j - a)) (fun ω x j => l ω x (j - a)) := by
  obtain ⟨points, H⟩ := disk_covers
  intro a
  refine ⟨points, D + 3 * σ, by positivity, ?_, ?_⟩
  · simpa only [shifted_ofNat] using hl.grid_shift hσ hD H a
  · simpa only [shifted_ofNat] using
      oscillation_of_spatial H (by norm_num) (hh.shift hC a) (hg.shift hC a) (by positivity)

end Strip

open Strip

theorem stripExclusion_of_gaussian [IsFiniteMeasure μ] (H : Covers points K)
    (hK : 1 ≤ K) (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hl : CircleLaws μ h g j₀ σ D) (hh : Spatial μ h j₀ C) (hg : Spatial μ g j₀ C) :
    ∀ᵐ ω ∂μ, ∀ (a : ℤ) (x : X),
      StripExclusion (tolerance K σ) (shifted a h ω x) (shifted a g ω x) :=
  stripExclusion_shifts_ae (tolerance_pos hK hσ)
    (net_of_circle_laws H hK hσ hD hC hl hh hg)

/-- Uniform small-ball exclusion on the closed observation disk. One tolerance
and one event work across all integer shifts. For each shift and sample, the
onset in J is uniform in position, slope and intercept. -/
theorem stripExclusion_disk_ae [IsFiniteMeasure μ] {f l : Ω → Disk → ℕ → ℝ}
    (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hl : CircleLaws μ f l j₀ σ D) (hh : Spatial μ f j₀ C) (hg : Spatial μ l j₀ C) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᵐ ω ∂μ, ∀ a : ℤ, ∀ᶠ J : ℕ in atTop,
      ∀ (x : Disk) (v w : ℝ), |v| ≤ 1 → |w| ≤ (J : ℝ) ^ 2 →
      2 * ((Finset.Ico J (2 * J)).filter (fun j =>
        |l ω x (shiftedLevel a j) - v * f ω x (shiftedLevel a j) - w| ≤ τ)).card < J := by
  have hτ := tolerance_pos (K := 8192) (by norm_num) hσ
  exact ⟨_, hτ, ae_all_iff.mpr fun a =>
    stripExclusion_uniform_ae hτ (net_of_disk hσ hD hC hl hh hg a)⟩

/-- Specialization to a sample-dependent disk point under any marked measure
with dominated base law, in the natural-index convention of the final windows. -/
theorem stripExclusion_marked_disk_ae [IsFiniteMeasure μ] {f l : Ω → Disk → ℕ → ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {base : Ξ → Ω}
    (hbase : AEMeasurable base ν) (hdom : ν.map base ≤ μ)
    (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hl : CircleLaws μ f l j₀ σ D) (hh : Spatial μ f j₀ C) (hg : Spatial μ l j₀ C)
    (x : Ξ → Disk) :
    ∀ᵐ ξ ∂ν, ∀ a : ℕ, StripExclusion (tolerance 8192 σ)
      (fun j => f (base ξ) (x ξ) (j - a)) (fun j => l (base ξ) (x ξ) (j - a)) := by
  refine ae_all_iff.mpr fun a => ?_
  have hτ := tolerance_pos (K := 8192) (by norm_num) hσ
  simpa only [shifted_ofNat] using
    stripExclusion_marked_ae hbase hdom hτ (net_of_disk hσ hD hC hl hh hg a) x

end Peres
end

/-! ## Input from two independent circle-average fields -/

noncomputable section
open MeasureTheory Filter ProbabilityTheory
namespace Peres.Strip
variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Two independent Gaussian processes are jointly Gaussian. Only a finite
vector from each process is needed to prove a finite-dimensional law. -/
theorem independent_joint {H G : ℕ → Ω → ℝ}
    (hh : IsGaussianProcess H μ) (hg : IsGaussianProcess G μ)
    (hind : IndepFun (fun ω i => H i ω) (fun ω i => G i ω) μ) :
    IsGaussianProcess (Sum.elim H G) μ where
  hasGaussianLaw I := by
    let index := Sum.elim (id : ℕ → ℕ) (id : ℕ → ℕ)
    let T := I.image index
    let f (i : I) : T := ⟨index i, Finset.mem_image_of_mem index i.property⟩
    let R : (ℕ → ℝ) → T → ℝ := T.restrict
    have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply i.val
    have hp := (hind.comp hR hR).hasGaussianLaw (hh.hasGaussianLaw T) (hg.hasGaussianLaw T)
    let L : ((T → ℝ) × (T → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun z i := Sum.elim (fun _ => z.1 (f i)) (fun _ => z.2 (f i)) i.val
        map_add' x y := by
          funext i
          rcases i with ⟨i, hi⟩
          cases i <;> rfl
        map_smul' c x := by
          funext i
          rcases i with ⟨i, hi⟩
          cases i <;> rfl
        cont := by
          apply continuous_pi
          rintro ⟨i, hi⟩
          cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop }
    have he : (fun ω => I.restrict (fun i => Sum.elim H G i ω)) =
        fun ω => L (R (fun i => H i ω), R (fun i => G i ω)) := by
      funext ω i
      rcases i with ⟨i, hi⟩
      cases i <;> rfl
    rw [he]
    exact hp.map_fun L

variable [PseudoMetricSpace X] {h g : Ω → X → ℕ → ℝ} {j₀ : ℕ} {σ C D : ℝ}

/-- One circle-average field. The short-distance estimate is stated as the
second moment in the paper. These hypotheses involve no spatial net,
supremum over parameters or small-ball estimate. -/
structure CircleField (μ : Measure Ω) (h : Ω → X → ℕ → ℝ)
    (j₀ : ℕ) (σ C D : ℝ) : Prop where
  gaussian : IsGaussianProcess (fun i : X × ℕ => fun ω => h ω i.1 i.2) μ
  centered : ∀ x, ∀ j ≥ j₀, μ[fun ω => h ω x j] = 0
  paths : ∀ᵐ ω ∂μ, ∀ j ≥ j₀, Continuous (fun x => h ω x j)
  covariance : ∀ x, ∃ A : ℝ, A ≤ D ∧ ∀ i ≥ j₀, ∀ j ≥ i,
    cov[fun ω => h ω x i, fun ω => h ω x j; μ] = A + σ * i
  nearby : ∀ j ≥ j₀, ∀ x y, dist x y ≤ 1 / 2 ^ j →
    (∫ ω, (h ω x j - h ω y j) ^ 2 ∂μ) ≤ C * 2 ^ j * dist x y

theorem CircleField.spatial (hf : CircleField μ h j₀ σ C D) : Spatial μ h j₀ C := by
  refine ⟨hf.paths, 0, ?_⟩
  intro j hj x y hd
  have hg : HasGaussianLaw (fun ω => h ω x j - h ω y j) μ :=
    hf.gaussian.hasGaussianLaw_fun_sub (s := (x, j)) (t := (y, j))
  have hm : μ[fun ω => h ω x j - h ω y j] = 0 := by
    have hL (z : X) : Integrable (fun ω => h ω z j) μ :=
      (hf.gaussian.hasGaussianLaw_eval (z, j)).integrable
    rw [integral_sub (hL x) (hL y), hf.centered x _ hj, hf.centered y _ hj, sub_zero]
  exact ⟨hg, hm, (variance_of_integral_eq_zero hg.aemeasurable hm).le.trans
    (hf.nearby j hj x y hd)⟩

theorem CircleField.pair (hh : CircleField μ h j₀ σ C D) (hg : CircleField μ g j₀ σ C D)
    (hind : IndepFun h g μ) : CircleLaws μ h g j₀ σ D := by
  have := hh.gaussian.isProbabilityMeasure
  have hi (x : X) : IndepFun (fun ω => h ω x) (fun ω => g ω x) μ :=
    hind.comp (measurable_pi_apply x) (measurable_pi_apply x)
  refine ⟨?_, hh.centered, ?_, ?_⟩
  · intro x
    exact independent_joint (hh.gaussian.comp_right (fun j => (x, j)))
      (hg.gaussian.comp_right (fun j => (x, j))) (hi x)
  · intro x i _ j _
    exact ((hi x).comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero
      (hh.gaussian.hasGaussianLaw_eval (x, i)).memLp_two
      (hg.gaussian.hasGaussianLaw_eval (x, j)).memLp_two
  · intro x
    obtain ⟨A, hA, ha⟩ := hh.covariance x
    obtain ⟨B, _, hb⟩ := hg.covariance x
    exact ⟨A, B, hA, fun i hi j hj => ⟨ha i hi j hj, hb i hi j hj⟩⟩

/-- Construction of the grid data for every nonnegative shift from two
independent circle-average fields on the closed observation disk. -/
theorem CircleField.grids {f l : Ω → Disk → ℕ → ℝ}
    (hf : CircleField μ f j₀ σ C D) (hl : CircleField μ l j₀ σ C D) (hind : IndepFun f l μ)
    (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    ∀ a : ℕ, ∃ (points : ℕ → Finset Disk) (D' : ℝ), 0 ≤ D' ∧
      GridLaws μ points (fun ω x j => f ω x (j - a)) (fun ω x j => l ω x (j - a))
        8192 σ D' ∧
      Oscillation μ points (fun ω x j => f ω x (j - a)) (fun ω x j => l ω x (j - a)) := by
  have := hf.gaussian.isProbabilityMeasure
  exact disk_grids hσ hD hC (hf.pair hl hind) hf.spatial hl.spatial

/-- Uniform exclusion for two independent fields satisfying the single-field
covariance, continuity and second-moment assumptions. -/
theorem CircleField.exclusion {f l : Ω → Disk → ℕ → ℝ}
    (hf : CircleField μ f j₀ σ C D) (hl : CircleField μ l j₀ σ C D) (hind : IndepFun f l μ)
    (hσ : 0 < σ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    ∀ᵐ ω ∂μ, ∀ a : ℤ, ∀ᶠ J : ℕ in atTop,
      ∀ (x : Disk) (v w : ℝ), |v| ≤ 1 → |w| ≤ (J : ℝ) ^ 2 →
      2 * ((Finset.Ico J (2 * J)).filter (fun j =>
        |l ω x (shiftedLevel a j) - v * f ω x (shiftedLevel a j) - w| ≤
          tolerance 8192 σ)).card < J := by
  have := hf.gaussian.isProbabilityMeasure
  have ht := tolerance_pos (K := 8192) (by norm_num) hσ
  exact ae_all_iff.mpr fun a => stripExclusion_uniform_ae ht
    (net_of_disk hσ hD hC (hf.pair hl hind) hf.spatial hl.spatial a)

end Peres.Strip
end

/-! ## Circle laws from a logarithmic Green kernel -/

noncomputable section
open MeasureTheory ProbabilityTheory Real InnerProductSpace Metric Filter
namespace Peres.Strip

def radius (i : ℕ) : ℝ := ((2 : ℝ) ^ i)⁻¹

theorem radius_pos (i : ℕ) : 0 < radius i := by unfold radius; positivity

theorem radius_anti {i j : ℕ} (hij : i ≤ j) : radius j ≤ radius i :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij)

/-- The potential of normalized arc length of one circle. -/
def logPotential (x : ℂ) (i : ℕ) (w : ℂ) :=
  circleAverage (fun z => log ‖z - w‖) x (radius i)

theorem logPotential_formula (x : ℂ) (i : ℕ) (w : ℂ) :
    logPotential x i w = log (radius i) + log⁺ (2 ^ i * ‖x - w‖) := by
  unfold logPotential
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (radius_pos i).ne']
  simp only [radius, inv_inv]

theorem continuous_logPotential (x : ℂ) (i : ℕ) : Continuous (logPotential x i) := by
  rw [funext (logPotential_formula x i)]
  exact continuous_const.add (continuous_posLog.comp (by fun_prop))

/-- Concentric circles give a covariance proportional to the coarser index.
This includes coincident circles, where the integrand has a logarithmic singularity. -/
theorem concentric_log (x : ℂ) {i j : ℕ} (hij : i ≤ j) :
    circleAverage (logPotential x i) x (radius j) = log (radius i) := by
  apply circleAverage_const_on_circle
  intro w hw
  apply circleAverage_log_norm_sub_const_of_mem_closedBall
  rw [mem_closedBall, mem_sphere.mp hw, abs_of_pos (radius_pos j), abs_of_pos (radius_pos i)]
  exact radius_anti hij

/-- A displacement of the center increases the averaged logarithm by
at most the displacement divided by the radius. -/
theorem displaced_log (x y : ℂ) (i : ℕ) :
    circleAverage (logPotential x i) y (radius i) ≤ log (radius i) + 2 ^ i * dist x y := by
  apply circleAverage_mono_on_of_le_circle (continuous_logPotential x i).continuousOn.circleIntegrable'
  intro w hw
  rw [logPotential_formula, posLog_eq_log_max_one (by positivity)]
  apply add_le_add le_rfl
  refine (log_le_sub_one_of_pos (by positivity)).trans (sub_le_iff_le_add.mpr ?_)
  apply max_le (le_add_of_nonneg_left (by positivity))
  have hw' := mem_sphere.mp hw
  rw [abs_of_pos (radius_pos i), dist_comm] at hw'
  rw [← dist_eq_norm]
  calc
    _ ≤ 2 ^ i * (dist x y + dist y w) :=
      mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (by positivity)
    _ = _ := by rw [hw', mul_add, radius, mul_inv_cancel₀ (by positivity)]

def greenFactor : ℝ := (2 * π)⁻¹

def circleSlope : ℝ := greenFactor * log 2

theorem greenFactor_pos : 0 < greenFactor := inv_pos.mpr two_pi_pos

theorem circleSlope_pos : 0 < circleSlope := mul_pos greenFactor_pos (log_pos (by norm_num))

/-- The compact domain on which the regular part of the Green kernel is used.
It contains every averaging disk around a point of the observation disk. -/
def innerDomain : Set ℂ := closedBall (0 : ℂ) 5

theorem disk_subset (x : Disk) (i : ℕ) :
    closedBall x.val |radius i| ⊆ innerDomain := by
  have hr : radius i ≤ 1 := by simpa [radius] using radius_anti (Nat.zero_le i)
  intro z hz
  have hd := mem_closedBall.mp hz
  rw [abs_of_pos (radius_pos i)] at hd
  have hx := mem_closedBall.mp x.property
  exact mem_closedBall.mpr ((dist_triangle z x.val 0).trans (by linarith))

theorem disk_mem (x : Disk) : x.val ∈ innerDomain :=
  disk_subset x 0 (mem_closedBall_self (abs_nonneg _))

/-- Local assumptions on the regular part of a planar Dirichlet Green kernel. -/
structure RegularPart (R : ℂ → ℂ → ℝ) : Prop where
  left : ∀ w ∈ innerDomain, HarmonicOnNhd (fun z => R z w) innerDomain
  right : ∀ z ∈ innerDomain, HarmonicOnNhd (R z) innerDomain
  smooth : ContDiffOn ℝ 1 (Function.uncurry R) (innerDomain ×ˢ innerDomain)

def kernel (R : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := R z w - greenFactor • log ‖z - w‖

def averagedKernel (R : ℂ → ℂ → ℝ) (x y : Disk) (i j : ℕ) : ℝ :=
  circleAverage (fun w => circleAverage (fun z => kernel R z w) x.val (radius i))
    y.val (radius j)

variable {R : ℂ → ℂ → ℝ}

theorem RegularPart.bounds (hr : RegularPart R) :
    ∃ D L : ℝ, 0 ≤ D ∧ 0 ≤ L ∧ (∀ x : Disk, R x x ≤ D) ∧
      ∀ x y : Disk, R x x - R x y ≤ L * dist x y := by
  have hc : IsCompact innerDomain := isCompact_closedBall _ _
  have hv : Convex ℝ innerDomain := convex_closedBall _ _
  obtain ⟨D, hD⟩ := (hc.prod hc).bddAbove_image hr.smooth.continuousOn
  obtain ⟨L, hL⟩ := hr.smooth.exists_lipschitzOnWith one_ne_zero (hv.prod hv) (hc.prod hc)
  refine ⟨max D 0, L, le_max_right _ _, L.coe_nonneg, ?_, ?_⟩
  · intro x
    exact (hD (Set.mem_image_of_mem _ (show (x.val, x.val) ∈ innerDomain ×ˢ innerDomain
      from ⟨disk_mem x, disk_mem x⟩))).trans (le_max_left _ _)
  · intro x y
    have he := hL.dist_le_mul (x.val, x.val) ⟨disk_mem x, disk_mem x⟩
      (x.val, y.val) ⟨disk_mem x, disk_mem y⟩
    rw [Real.dist_eq, Prod.dist_eq] at he
    simp only [Function.uncurry_apply_pair, dist_self, max_eq_right dist_nonneg] at he
    exact (le_abs_self _).trans he

/-- Two applications of harmonic mean value reduce the double average to
the regular part evaluated at the centers and the averaged logarithmic potential. -/
theorem RegularPart.average (hr : RegularPart R) (x y : Disk) (i j : ℕ) :
    averagedKernel R x y i j =
      R x y - greenFactor * circleAverage (logPotential x i) y (radius j) := by
  let F (w : ℂ) := R x w - greenFactor • logPotential x i w
  calc
    _ = circleAverage F y (radius j) := by
      apply circleAverage_congr_sphere
      intro w hw
      have hw' := disk_subset y j (sphere_subset_closedBall hw)
      have hu := (hr.left w hw').mono (disk_subset x i)
      have h₁ := (hu.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
      have h₂ : CircleIntegrable (fun z => greenFactor • log ‖z - w‖) x (radius i) :=
        (circleIntegrable_log_norm_sub_const (a := w) (c := x) (radius i)).const_smul
          (a := greenFactor)
      dsimp only [kernel, F, logPotential]
      rw [circleAverage_fun_sub h₁ h₂, circleAverage_fun_smul, hu.circleAverage_eq]
    _ = _ := by
      have hu := (hr.right x (disk_mem x)).mono (disk_subset y j)
      have h₁ := (hu.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
      have h₂ : CircleIntegrable (fun w => greenFactor • logPotential x i w) y (radius j) :=
        ((continuous_logPotential x i).continuousOn.circleIntegrable' (c := y)
          (R := radius j)).const_smul (a := greenFactor)
      unfold F
      rw [circleAverage_fun_sub h₁ h₂, circleAverage_fun_smul, hu.circleAverage_eq, smul_eq_mul]

theorem RegularPart.concentric (hr : RegularPart R) (x : Disk) {i j : ℕ} (hij : i ≤ j) :
    averagedKernel R x x i j = R x x + circleSlope * i := by
  rw [hr.average, concentric_log x hij, radius, log_inv, log_pow, circleSlope]
  ring

theorem RegularPart.difference (hr : RegularPart R) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : Disk, R x x - R x y ≤ L * dist x y)
    (x y : Disk) (i : ℕ) :
    averagedKernel R x x i i - averagedKernel R x y i i ≤
      (L + greenFactor) * 2 ^ i * dist x y := by
  rw [hr.average, hr.average, concentric_log x le_rfl]
  have hq := mul_le_mul_of_nonneg_left (displaced_log x y i) greenFactor_pos.le
  have hL' := mul_le_mul_of_nonneg_right (one_le_pow₀ (a := (2 : ℝ)) (n := i) (by norm_num))
    (mul_nonneg hL (dist_nonneg (x := x) (y := y)))
  rw [← Subtype.dist_eq] at hq
  linarith [hlip x y]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f g : Ω → Disk → ℕ → ℝ}

/-- A continuous version of the centered Gaussian field indexed by circles,
with covariance obtained by integrating the planar Green kernel twice. -/
structure GreenField (μ : Measure Ω) (f : Ω → Disk → ℕ → ℝ) (R : ℂ → ℂ → ℝ) : Prop where
  gaussian : IsGaussianProcess (fun i : Disk × ℕ => fun ω => f ω i.1 i.2) μ
  centered : ∀ x j, μ[fun ω => f ω x j] = 0
  paths : ∀ᵐ ω ∂μ, ∀ j, Continuous (fun x => f ω x j)
  covariance : ∀ x y i j,
    cov[fun ω => f ω x i, fun ω => f ω y j; μ] = averagedKernel R x y i j

/-- The spatial second moment estimate follows from the logarithmic singularity
and smoothness of the regular part. This bound holds for all pairs in the disk. -/
theorem GreenField.increment (hf : GreenField μ f R) (hr : RegularPart R)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y : Disk, R x x - R x y ≤ L * dist x y)
    (x y : Disk) (i : ℕ) :
    (∫ ω, (f ω x i - f ω y i) ^ 2 ∂μ) ≤
      (2 * (L + greenFactor)) * 2 ^ i * dist x y := by
  have := hf.gaussian.isProbabilityMeasure
  have hl (z : Disk) : HasGaussianLaw (fun ω => f ω z i) μ :=
    hf.gaussian.hasGaussianLaw_eval (z, i)
  have hm : μ[fun ω => f ω x i - f ω y i] = 0 := by
    rw [integral_sub (hl x).integrable (hl y).integrable,
      hf.centered x i, hf.centered y i, sub_zero]
  have hmeas : AEMeasurable (fun ω => f ω x i - f ω y i) μ :=
    (hl x).aemeasurable.sub (hl y).aemeasurable
  rw [← variance_of_integral_eq_zero hmeas hm, ← covariance_self hmeas,
    covariance_fun_sub_fun_sub (hl x).memLp_two (hl y).memLp_two
      (hl x).memLp_two (hl y).memLp_two]
  simp only [hf.covariance]
  have hxy := hr.difference hL hlip x y i
  have hyx := hr.difference hL hlip y x i
  rw [dist_comm y x] at hyx
  linarith

theorem GreenField.circleField (hf : GreenField μ f R) (hr : RegularPart R)
    {L D : ℝ} (hL : 0 ≤ L) (hD : ∀ x : Disk, R x x ≤ D)
    (hlip : ∀ x y : Disk, R x x - R x y ≤ L * dist x y) :
    CircleField μ f 0 circleSlope (2 * (L + greenFactor)) D where
  gaussian := hf.gaussian
  centered x j _ := hf.centered x j
  paths := hf.paths.mono fun _ hω j _ => hω j
  covariance x := ⟨R x x, hD x, fun i _ j hij =>
    (hf.covariance x x i j).trans (hr.concentric x hij)⟩
  nearby i _ x y _ := hf.increment hr hL hlip x y i

/-- No spatial grids, distributional inequalities or variance estimates are
assumed here. The grid data follow from the law of the field on circles. -/
theorem GreenField.grids (hf : GreenField μ f R) (hg : GreenField μ g R)
    (hr : RegularPart R) (hind : IndepFun f g μ) :
    ∀ a : ℕ, ∃ (points : ℕ → Finset Disk) (D' : ℝ), 0 ≤ D' ∧
      GridLaws μ points (fun ω x j => f ω x (j - a)) (fun ω x j => g ω x (j - a))
        8192 circleSlope D' ∧
      Oscillation μ points (fun ω x j => f ω x (j - a)) (fun ω x j => g ω x (j - a)) := by
  obtain ⟨D, L, hD, hL, hd, hl⟩ := hr.bounds
  exact (hf.circleField hr hL hd hl).grids (hg.circleField hr hL hd hl) hind
    circleSlope_pos hD (mul_nonneg (by norm_num) (add_nonneg hL greenFactor_pos.le))

/-- Uniform small-ball exclusion for independent Green-kernel circle fields.
The constant is explicit and does not depend on the regular part. -/
theorem GreenField.exclusion (hf : GreenField μ f R) (hg : GreenField μ g R)
    (hr : RegularPart R) (hind : IndepFun f g μ) :
    ∀ᵐ ω ∂μ, ∀ a : ℤ, ∀ᶠ J : ℕ in atTop,
      ∀ (x : Disk) (v w : ℝ), |v| ≤ 1 → |w| ≤ (J : ℝ) ^ 2 →
      2 * ((Finset.Ico J (2 * J)).filter (fun j =>
        |g ω x (shiftedLevel a j) - v * f ω x (shiftedLevel a j) - w| ≤
          tolerance 8192 circleSlope)).card < J := by
  obtain ⟨D, L, hD, hL, hd, hl⟩ := hr.bounds
  exact (hf.circleField hr hL hd hl).exclusion (hg.circleField hr hL hd hl) hind
    circleSlope_pos hD (mul_nonneg (by norm_num) (add_nonneg hL greenFactor_pos.le))

end Peres.Strip
end

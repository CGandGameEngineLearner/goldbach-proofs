import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Rotation
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.MarkedLaw

/-! # Localized rotation tests under weak convergence

This file joins the finite-grid cancellation to the marked-law limit. The
intercept and slope coefficient of the limiting test only require measurability
in the base, continuity in the marks, and a common integrable envelope.
-/

noncomputable section
open MeasureTheory Filter Topology

namespace Peres.Rotation

variable {B K : Type*} [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace K] [PolishSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {π : Measure B} [IsFiniteMeasure π]
  {νn : ℕ → FiniteMeasure (B × K)} {ν : FiniteMeasure (B × K)}

/-- An integrable family of continuous functions of the mark. -/
structure Admissible (π : Measure B) (F : B × K → ℝ) : Prop where
  measurable : ∀ k, Measurable (fun x => F (x,k))
  continuous : ∀ x, Continuous (fun k => F (x,k))
  envelope : ∃ b : B → ℝ, Integrable b π ∧ ∀ᵐ x ∂π, ∀ k, |F (x,k)| ≤ b x

namespace Admissible

variable {F G : B × K → ℝ}

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] [IsFiniteMeasure π] in
theorem integrable (h : Admissible π F) {η : Measure (B × K)}
    (hdom : η.map Prod.fst ≤ π) : Integrable F η := by
  obtain ⟨b, hb, hbound⟩ := h.envelope
  let f : B → C(K, ℝ) := fun x => ⟨fun k => F (x,k), h.continuous x⟩
  have hmf : Measurable f := ContinuousMap.measurable_iff_eval.mpr h.measurable
  refine MarkedLaw.integrable_eval (f := f) hdom (hb.mono hmf.aestronglyMeasurable ?_)
  filter_upwards [hbound] with x hx
  exact ((f x).norm_le (norm_nonneg (b x))).mpr fun k =>
    (hx k).trans (le_abs_self _)

theorem tendsto (h : Admissible π F)
    (hdom : ∀ n, (νn n : Measure (B × K)).map Prod.fst ≤ π)
    (hlim : Tendsto νn atTop (𝓝 ν)) :
    Tendsto (fun n => ∫ z, F z ∂(νn n : Measure (B × K))) atTop
      (𝓝 (∫ z, F z ∂(ν : Measure (B × K)))) := by
  obtain ⟨b, hb, hbound⟩ := h.envelope
  exact MarkedLaw.tendsto_integral_of_carathéodory hdom hlim
    (F := fun x k => F (x,k)) h.measurable h.continuous hb hbound

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] [IsFiniteMeasure π]
  [PolishSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem add (hF : Admissible π F) (hG : Admissible π G) :
    Admissible π (fun z => F z + G z) := by
  refine ⟨fun k => (hF.measurable k).add (hG.measurable k),
    fun x => (hF.continuous x).add (hG.continuous x), ?_⟩
  obtain ⟨b, hb, hbound⟩ := hF.envelope
  obtain ⟨c, hc, hbound'⟩ := hG.envelope
  refine ⟨fun x => b x + c x, hb.add hc, ?_⟩
  filter_upwards [hbound, hbound'] with x hx hx' k
  exact (abs_add_le _ _).trans (add_le_add (hx k) (hx' k))

theorem mul_unit (hF : Admissible π F)
    (hm : ∀ k, Measurable (fun x => G (x,k)))
    (hc : ∀ x, Continuous (fun k => G (x,k)))
    (hg : ∀ z, |G z| ≤ 1) : Admissible π (fun z => F z * G z) := by
  refine ⟨fun k => (hF.measurable k).mul (hm k), fun x => (hF.continuous x).mul (hc x), ?_⟩
  obtain ⟨b, hb, hbound⟩ := hF.envelope
  refine ⟨b, hb, ?_⟩
  filter_upwards [hbound] with x hx k
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hx k)

end Admissible

variable {Y w q p d hExt gExt R : B × K → ℝ} {M : ℕ → B × K → ℝ}

/-- The localized identity on an actual weakly converging sequence of marked
laws. No weak convergence of the varying unbounded observable M is required. -/
theorem weak_identity_of_domination
    (hdom : ∀ n, (νn n : Measure (B × K)).map Prod.fst ≤ π)
    (hlim : Tendsto νn atTop (𝓝 ν))
    (A : Approximation (fun n => (νn n : Measure (B × K))) Y w q d hExt gExt R M)
    (m : Set.Iic (inferInstance : MeasurableSpace (B × K)))
    (hp : p =ᵐ[(ν : Measure (B × K))] (ν : Measure (B × K))[q | m.val])
    (hqm : Measurable q) (hqc : ∀ x, Continuous (fun k => q (x,k))) (hq : ∀ z, |q z| ≤ 1)
    (hs : StronglyMeasurable[m.val] (fun z => coefficient (Y z) (w z) (d z) (hExt z) (R z)))
    (ha : Admissible π (fun z => intercept (Y z) (w z) (d z) (gExt z) (R z)))
    (hu : Admissible π (fun z => coefficient (Y z) (w z) (d z) (hExt z) (R z))) :
    Tendsto (fun n => ∫ z, Y z * w z * M n z ∂(νn n : Measure (B × K))) atTop
      (𝓝 (∫ z, test (Y z) (w z) (p z) (d z) (hExt z) (gExt z) (R z)
        ∂(ν : Measure (B × K)))) := by
  have huq := hu.mul_unit (G := q)
    (fun k => hqm.comp (measurable_id.prodMk measurable_const)) hqc hq
  have ht : Admissible π
      (fun z => test (Y z) (w z) (q z) (d z) (hExt z) (gExt z) (R z)) := by
    simp_rw [test_affine]
    exact ha.add huq
  have hν := MarkedLaw.dominated_limit hdom hlim
  have hqi : Integrable q (ν : Measure (B × K)) :=
    Integrable.of_bound hqm.aestronglyMeasurable 1 (ae_of_all _ fun z => hq z)
  exact weak_identity A m.property hp hqi hs (ha.integrable hν) (huq.integrable hν)
    (fun n => ht.integrable (hdom n)) (ht.tendsto hdom hlim)

section FiniteLaw

open ProbabilityTheory

/-- The finite-dimensional joint law includes only the variables actually
needed at a fixed mesh. It records the derivative inputs, not its expectation. -/
inductive Coordinate
  | weight | tilt | slope | h | g | mh | mg | correction | transverse

abbrev Observation := Coordinate → ℝ

def observe (Y q d h g mh mg r M : ℝ) : Observation
  | .weight => Y
  | .tilt => q
  | .slope => d
  | .h => h
  | .g => g
  | .mh => mh
  | .mg => mg
  | .correction => r
  | .transverse => M

def Observation.action (z : Observation) : ℝ :=
  z .weight * smoothedVelocity (z .tilt) (z .slope) (z .mh) (z .mg) (z .correction)

theorem measurable_action : Measurable Observation.action := by
  unfold Observation.action smoothedVelocity
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {H V E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Fintype V] [MeasurableSpace E]

def Sample.observation (S : Sample Ω) (Y q d M : Ω → ℝ) (x : Ω) : Observation :=
  observe (Y x) (q x) (d x) (S.h x) (S.g x) (S.mh x) (S.mg x) (S.r x) (M x)

namespace Mesh

variable (D : Mesh H V)

def observation (e : Exterior V) (Y₀ : ℝ) (x : D.space) : Observation :=
  let v := D.critical e x
  let L := D.observe v
  Rotation.observe Y₀ (D.tilt e x) e.d (D.h e x v) (D.g e x v)
    (L (D.M (fieldH e.d x))) (L (D.M (fieldG e.d x)))
    (L (correction D.M (fieldH e.d x + e.d • fieldG e.d x)))
    (D.paths.transverse (D.h e x) (D.g e x) e.b)

/-- Restriction on the Gaussian product space corresponds to accepting just
the samples whose threshold lies in the clipping interval. -/
def accepted (e : E → Exterior V) : Set (E × D.space) :=
  {z | D.retained (e z.1) z.2}

def readings (e : E → Exterior V) (Y₀ : E → ℝ) (z : E × D.space) : Observation :=
  D.observation (e z.1) (Y₀ z.1) z.2

omit [MeasurableSpace E] [Fintype V] in
theorem action_indicator (e : E → Exterior V) (Y₀ : E → ℝ) :
    (D.accepted e).indicator (Observation.action ∘ D.readings e Y₀) =
      fun z => Y₀ z.1 * D.drift (e z.1) z.2 := by
  funext z
  by_cases hz : D.retained (e z.1) z.2
  · rw [Set.indicator_of_mem (show z ∈ D.accepted e from hz), drift, ite_eq_left hz]
    rfl
  · rw [Set.indicator_of_notMem (show z ∉ D.accepted e from hz), drift, ite_eq_right hz, mul_zero]

omit [Fintype V] in
/-- An observation of either recovered field costs at most the norm of its
test, uniformly over the choice of rotation. -/
theorem obs_bound (e : Exterior V) (i : V) (x : D.space) :
    ‖D.obsH e i x‖ ≤ ‖D.observe i‖ * ‖x‖ ∧ ‖D.obsG e i x‖ ≤ ‖D.observe i‖ * ‖x‖ := by
  have hsq := field_inner e.d (x : Double H) (x : Double H)
  simp only [real_inner_self_eq_norm_sq] at hsq
  have hh : ‖fieldH e.d (x : Double H)‖ ≤ ‖(x : Double H)‖ := by
    nlinarith [norm_nonneg (x : Double H), sq_nonneg ‖fieldG e.d (x : Double H)‖]
  have hg : ‖fieldG e.d (x : Double H)‖ ≤ ‖(x : Double H)‖ := by
    nlinarith [norm_nonneg (x : Double H), sq_nonneg ‖fieldH e.d (x : Double H)‖]
  exact ⟨((D.observe i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)),
    ((D.observe i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))⟩

/-- Uniform in the exterior and the selected vertex at a fixed mesh. -/
theorem velocity_bound (e : Exterior V) (i : V) (x : D.space) {q : ℝ} (hq : |q| ≤ 1) :
    ‖D.velocity e x i q‖ ≤ (2 * ∑ j, ‖D.observe j‖) * ‖D.A x‖ := by
  obtain ⟨hh, hg⟩ := D.obs_bound e i (D.A x)
  have hi : ‖D.observe i‖ ≤ ∑ j, ‖D.observe j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (D.observe j)) (Finset.mem_univ i)
  have hq' : ‖q * D.obsG e i (D.A x)‖ ≤ ‖D.observe i‖ * ‖D.A x‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans hg
  rw [← D.tested_correction, mul_assoc, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact hh.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  · exact hq'.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

variable [MeasurableSpace D.space] [BorelSpace D.space]

/-- A finite-dimensional distributional representation after clipping.
The standard Gaussian input and the exterior sample have product law. -/
structure Represents (ρ : Measure E) (e : E → Exterior V) (Y₀ : E → ℝ)
    (μ : Measure Ω) (S : Sample Ω) (Y q d M : Ω → ℝ) : Prop where
  event : MeasurableSet (D.accepted e)
  marked : AEMeasurable (S.observation Y q d M) μ
  gaussian : AEMeasurable (D.readings e Y₀)
    ((ρ.prod (stdGaussian D.space)).restrict (D.accepted e))
  law : μ.map (S.observation Y q d M) =
    ((ρ.prod (stdGaussian D.space)).restrict (D.accepted e)).map (D.readings e Y₀)

namespace Represents

variable {D} {ρ : Measure E} {e : E → Exterior V} {Y₀ : E → ℝ}
  {μ : Measure Ω} {S : Sample Ω} {Y q d M : Ω → ℝ}

omit [BorelSpace D.space] in
/-- The transverse identity is part of the deterministic choice of the
critical vertex on the finite Gaussian model. -/
theorem transverse (h : D.Represents ρ e Y₀ μ S Y q d M) :
    ∀ᵐ x ∂μ, M x = S.g x - q x * S.h x := by
  let P : Observation → Prop := fun z =>
    z .transverse = z .g - z .tilt * z .h
  have hP : MeasurableSet {z | P z} :=
    measurableSet_eq_fun (measurable_pi_apply Coordinate.transverse) (by fun_prop)
  have hh : ∀ᵐ z ∂μ.map (S.observation Y q d M), P z := by
    rw [h.law, ae_map_iff h.gaussian hP]
    exact ae_of_all _ fun _ => rfl
  exact ae_of_ae_map h.marked hh

/-- Joint integrability follows from the full Gaussian law and the uniform
bounds on the exterior test and on the signed tilt. -/
theorem integrable [IsFiniteMeasure ρ] (h : D.Represents ρ e Y₀ μ S Y q d M)
    {C : ℝ} (hb : ∀ᵐ x ∂μ, |Y x| ≤ C ∧ |q x| ≤ 1) :
    Integrable (S.drift Y q d) μ := by
  let P := fun z : Observation => |z .weight| ≤ C ∧ |z .tilt| ≤ 1
  have hP : MeasurableSet {z | P z} := by
    unfold P
    rw [Set.ofPred_and]
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hL : ∀ᵐ z ∂μ.map (S.observation Y q d M), P z :=
    (ae_map_iff h.marked hP).mpr hb
  rw [h.law, ae_map_iff h.gaussian hP] at hL
  change Integrable (Observation.action ∘ S.observation Y q d M) μ
  rw [← integrable_map_measure measurable_action.aestronglyMeasurable h.marked, h.law,
    integrable_map_measure measurable_action.aestronglyMeasurable h.gaussian]
  have hi : Integrable (fun x : D.space => x) (stdGaussian D.space) :=
    IsGaussian.integrable_fun_id
  have hi' := (((D.A.integrable_comp hi).norm.const_mul
    (2 * ∑ j, ‖D.observe j‖)).const_mul C).comp_snd ρ
  refine hi'.restrict.mono'
    (measurable_action.comp_aemeasurable h.gaussian).aestronglyMeasurable ?_
  filter_upwards [hL] with z hz
  change ‖Y₀ z.1 * D.velocity (e z.1) z.2 (D.critical (e z.1) z.2)
    (D.tilt (e z.1) z.2)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hz.1 (D.velocity_bound _ _ _ hz.2) (norm_nonneg _)
    ((abs_nonneg _).trans hz.1)

variable [SFinite ρ]

/-- Transfer the finite Gaussian cancellation to the marked law by equality
of the joint input distributions. Neither law is normalized after restriction. -/
theorem stationary (h : D.Represents ρ e Y₀ μ S Y q d M)
    (hi : Integrable (S.drift Y q d) μ) :
    (∫ x, S.drift Y q d x ∂μ) = 0 := by
  have hi' : Integrable Observation.action (μ.map (S.observation Y q d M)) :=
    (integrable_map_measure measurable_action.aestronglyMeasurable h.marked).mpr hi
  rw [h.law] at hi'
  have hj := (integrable_map_measure measurable_action.aestronglyMeasurable h.gaussian).mp hi'
  have hk := (integrable_indicator_iff h.event).mpr hj
  rw [D.action_indicator] at hk
  change (∫ x, Observation.action (S.observation Y q d M x) ∂μ) = _
  rw [← integral_map h.marked measurable_action.aestronglyMeasurable, h.law,
    integral_map h.gaussian measurable_action.aestronglyMeasurable]
  change (∫ z in D.accepted e, (Observation.action ∘ D.readings e Y₀) z
    ∂ρ.prod (stdGaussian D.space)) = _
  rw [← integral_indicator h.event, D.action_indicator]
  exact D.tested_stationary e Y₀ hk

end Represents

end Mesh
end FiniteLaw

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {V : ℕ → Type*} [∀ n, Fintype (V n)] [MeasurableSpace E]
  {ρ : Measure E} [IsFiniteMeasure ρ] {e : ∀ n, E → Exterior (V n)} {Y₀ : E → ℝ}
  {η : ℕ → Measure Ω} {Y w q d hExt gExt R : Ω → ℝ} {M : ℕ → Ω → ℝ}

/-- Supply the finite cancellation and transverse identity of an approximation
by a sequence of finite Gaussian representations. The vertex sets and
compression spaces can vary with n. -/
def Approximation.of_mesh (D : ∀ n, Mesh H (V n))
    [∀ n, MeasurableSpace (D n).space] [∀ n, BorelSpace (D n).space]
    (S : ℕ → Sample Ω)
    (hrep : ∀ n, (D n).Represents ρ (e n) Y₀ (η n) (S n) Y q d (M n))
    (C : ℝ) (hb : ∀ n, ∀ᵐ x ∂η n, |Y x| ≤ C ∧ |q x| ≤ 1 ∧ |d x| ≤ 1)
    (hi : ∀ n, Integrable (fun x => Y x * w x * M n x) (η n))
    (her : ∀ n, Integrable ((S n).error w hExt gExt R) (η n))
    (hzero : Tendsto (fun n => ∫ x, (S n).error w hExt gExt R x ∂η n) atTop (𝓝 0)) :
    Approximation η Y w q d hExt gExt R M where
  sample := S
  C := C
  bounds := hb
  transverse := fun n => (hrep n).transverse
  integrable := hi
  drift_integrable := fun n =>
    (hrep n).integrable ((hb n).mono fun _ hx => ⟨hx.1, hx.2.1⟩)
  stationary := fun n => (hrep n).stationary
    ((hrep n).integrable ((hb n).mono fun _ hx => ⟨hx.1, hx.2.1⟩))
  error_integrable := her
  error_zero := hzero

end Assembly

section GaussianErrors

open ProbabilityTheory
open scoped NNReal

variable {X ι : Type*} [Fintype ι]

/-- A sum of exponentials dominates the magnitude of any one selected
coordinate. The maximizing coordinate need not be measurable. -/
def gaussianEnvelope (Z : ι → X → ℝ) (t a : ℝ) (x : X) : ℝ :=
  a + Real.exp (-a) * ∑ i, (Real.exp (t * Z i x) + Real.exp (-t * Z i x))

theorem le_gaussianEnvelope (Z : ι → X → ℝ) (t a : ℝ) (x : X) (i : ι) :
    t * |Z i x| ≤ gaussianEnvelope Z t a x := by
  have h₁ : Real.exp (t * |Z i x|) ≤ Real.exp (t * Z i x) + Real.exp (-t * Z i x) := by
    rcases le_total 0 (Z i x) with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have h₂ := h₁.trans (Finset.single_le_sum
    (f := fun j => Real.exp (t * Z j x) + Real.exp (-t * Z j x))
    (fun _ _ => by positivity) (Finset.mem_univ i))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-a)).le
  rw [← Real.exp_add] at h₃
  unfold gaussianEnvelope
  linarith [Real.add_one_le_exp (-a + t * |Z i x|)]

variable [MeasurableSpace X] {P₀ : Measure X} [IsProbabilityMeasure P₀]

/-- The bound uses only the one-dimensional marginal laws. C bounds the
logarithm of twice the number of vertices and v bounds t² times half
the maximum variance. -/
theorem integral_gaussianEnvelope (Z : ι → X → ℝ) (σ : ι → ℝ≥0)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (σ i)) P₀)
    {C v t : ℝ} (hC : 2 * (Fintype.card ι : ℝ) ≤ Real.exp C)
    (hv : ∀ i, (σ i : ℝ) * t^2 / 2 ≤ v) :
    Integrable (gaussianEnvelope Z t (C + v)) P₀ ∧
      (∫ x, gaussianEnvelope Z t (C + v) x ∂P₀) ≤ C + v + 1 := by
  let f := fun i x => Real.exp (t * Z i x) + Real.exp (-t * Z i x)
  have hi (i : ι) (s : ℝ) : Integrable (fun x => Real.exp (s * Z i x)) P₀ := by
    rw [← mgf_pos_iff, mgf_gaussianReal (hZ i)]
    exact Real.exp_pos _
  have hfi (i : ι) : Integrable (f i) P₀ := (hi i t).add (hi i (-t))
  have hb (i : ι) : (∫ x, f i x ∂P₀) ≤ Real.exp v + Real.exp v := by
    unfold f
    rw [integral_add (hi i t) (hi i (-t))]
    change mgf (Z i) P₀ t + mgf (Z i) P₀ (-t) ≤ _
    rw [mgf_gaussianReal (hZ i), mgf_gaussianReal (hZ i), zero_mul, zero_mul, zero_add,
      zero_add, neg_sq]
    exact add_le_add (Real.exp_le_exp.mpr (hv i)) (Real.exp_le_exp.mpr (hv i))
  have hsum : Integrable (fun x => ∑ i, f i x) P₀ :=
    integrable_finsetSum _ (fun i _ => hfi i)
  have hmul := hsum.const_mul (Real.exp (-(C + v)))
  refine ⟨(integrable_const _).add hmul, ?_⟩
  change (∫ x, (C + v) + Real.exp (-(C + v)) * ∑ i, f i x ∂P₀) ≤ _
  rw [integral_add (integrable_const _) hmul, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum _ (fun i _ => hfi i)]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ Real.exp (-(C + v)) * ∑ _i : ι, (Real.exp v + Real.exp v) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i) (Real.exp_pos _).le
    _ = Real.exp (-(C + v)) * (2 * (Fintype.card ι : ℝ) * Real.exp v) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ Real.exp (-(C + v)) * (Real.exp C * Real.exp v) := by gcongr
    _ = 1 := by rw [← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} {base : Ω → X}

/-- Integrate the envelope using base domination, so an arbitrary marked
location may choose the observed error. -/
theorem integral_selected_gaussian_le (hbase : Measurable base) (hdom : η.map base ≤ P₀)
    (Z : ι → X → ℝ) (σ : ι → ℝ≥0)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (σ i)) P₀)
    {C v t : ℝ} (ht : 0 < t) (hcv : 0 ≤ C + v)
    (hC : 2 * (Fintype.card ι : ℝ) ≤ Real.exp C)
    (hv : ∀ i, (σ i : ℝ) * t^2 / 2 ≤ v)
    {δ : Ω → ℝ} (hδ : ∀ᵐ z ∂η, ∃ i, |δ z| ≤ |Z i (base z)|) :
    (∫ z, |δ z| ∂η) ≤ (C + v + 1) / t := by
  let F := gaussianEnvelope Z t (C + v)
  obtain ⟨hF, hbound⟩ := integral_gaussianEnvelope Z σ hZ hC hv
  have hmap : Integrable F (η.map base) := hF.mono_measure hdom
  rw [le_div_iff₀ ht, mul_comm, ← integral_const_mul]
  calc
    _ ≤ ∫ z, F (base z) ∂η := by
      apply integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg ht.le (abs_nonneg _))
        (hmap.comp_measurable hbase)
      filter_upwards [hδ] with z hz
      obtain ⟨i, hi⟩ := hz
      exact (mul_le_mul_of_nonneg_left hi ht.le).trans (le_gaussianEnvelope Z t (C + v) _ i)
    _ = ∫ x, F x ∂η.map base := (integral_map hbase.aemeasurable hmap.aestronglyMeasurable).symm
    _ ≤ ∫ x, F x ∂P₀ := by
      apply integral_mono_measure hdom _ hF
      filter_upwards with x
      change 0 ≤ gaussianEnvelope Z t (C + v) x
      unfold gaussianEnvelope
      exact add_nonneg hcv (by positivity)
    _ ≤ _ := hbound

/-- Exponentially many vertices are allowed when the marginal variance is
bounded by a constant times (n + 1) / 4^n. This is the expected multiplication
error estimate on the marked sequence. -/
theorem tendsto_selected_gaussian {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {ηn : ℕ → Measure Ω} (hbase : Measurable base)
    (hdom : ∀ n, (ηn n).map base ≤ P₀)
    (Z : ∀ n, V n → X → ℝ) (σ : ∀ n, V n → ℝ≥0)
    (hZ : ∀ n i, HasLaw (Z n i) (gaussianReal 0 (σ n i)) P₀)
    {C v : ℝ} (hc : 0 ≤ C) (hv : 0 ≤ v)
    (hcard : ∀ n, 2 * (Fintype.card (V n) : ℝ) ≤ Real.exp (C * (n + 1)))
    (hvar : ∀ n i, (σ n i : ℝ) * ((2 : ℝ)^n)^2 / 2 ≤ v * (n + 1))
    {δ : ℕ → Ω → ℝ} (hδ : ∀ n, ∀ᵐ z ∂ηn n, ∃ i, |δ n z| ≤ |Z n i (base z)|) :
    Tendsto (fun n => ∫ z, |δ n z| ∂ηn n) atTop (𝓝 0) := by
  have h₀ : 0 ≤ (2 : ℝ)⁻¹ := by norm_num
  have h₁ : (2 : ℝ)⁻¹ < 1 := by norm_num
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁
  have hs := (tendsto_self_mul_const_pow_of_lt_one h₀ h₁).add hp
  have ht := ((hs.const_mul C).add (hs.const_mul v)).add hp
  simp only [zero_add, mul_zero] at ht
  refine squeeze_zero (fun n => integral_nonneg fun z => abs_nonneg _)
    (fun n => integral_selected_gaussian_le hbase (hdom n) (Z n) (σ n) (hZ n)
      (t := (2 : ℝ)^n) (by positivity) (C := C * (n + 1)) (v := v * (n + 1))
      (by positivity) (hcard n) (hvar n) (hδ n)) ?_
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [div_eq_mul_inv, ← inv_pow]
  ring

/-- Variance estimate with the positive Green kernel and both smoothing
densities absorbed in μ. Its total mass is the variance of the smoothed
field without the weight. This lemma isolates the required logarithmic
bound and the covariance formula as hypotheses. -/
theorem commutator_variance {D : Type*} [PseudoMetricSpace D] [MeasurableSpace D]
    {w : D → ℝ} {L : ℝ≥0} (hw : LipschitzWith L w) (x : D) (n : ℕ)
    (μ : Measure (D × D)) [IsFiniteMeasure μ] {G v : ℝ}
    (hmass : μ.real Set.univ ≤ G * (n + 1))
    (hs : ∀ᵐ u ∂μ, dist u.1 x ≤ ((2 : ℝ)^n)⁻¹ ∧ dist u.2 x ≤ ((2 : ℝ)^n)⁻¹)
    (hv : v = ∫ u, (w u.1 - w x) * (w u.2 - w x) ∂μ) :
    v * ((2 : ℝ)^n)^2 / 2 ≤ ((L : ℝ)^2 * G / 2) * (n + 1) := by
  let a := (L : ℝ) * ((2 : ℝ)^n)⁻¹
  have hb (y : D) (hy : dist y x ≤ ((2 : ℝ)^n)⁻¹) : |w y - w x| ≤ a := by
    rw [← Real.dist_eq]
    exact (hw.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy L.coe_nonneg)
  have hu : v ≤ a^2 * μ.real Set.univ := by
    refine (le_abs_self _).trans ?_
    rw [hv, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hs] with u h
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hb _ h.1) (hb _ h.2) (abs_nonneg _) (by unfold a; positivity)
  calc
    _ ≤ a^2 * (G * (n + 1)) * ((2 : ℝ)^n)^2 / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hu.trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg _))) (sq_nonneg _))
        (by norm_num)
    _ = _ := by
      unfold a
      field_simp

end GaussianErrors

section CorrectionSmoothing

variable {D : Type*} [MetricSpace D] [CompactSpace D] [MeasurableSpace D] [BorelSpace D]

/-- A positive local smoother on a compact region, including possible boundary
points. The probability kernel only uses points within the stated radius. -/
structure LocalAverage (D : Type*) [MetricSpace D] [MeasurableSpace D] where
  kernel : ℕ → D → Measure D
  prob : ∀ n x, IsProbabilityMeasure (kernel n x)
  radius : ℕ → ℝ
  shrinking : Tendsto radius atTop (𝓝 0)
  support : ∀ n x, ∀ᵐ y ∂kernel n x, dist y x ≤ radius n

namespace LocalAverage

variable (S : LocalAverage D)

omit [BorelSpace D] in
/-- Supremum-norm control of the averaged correction. -/
theorem norm_le (f g : C(D, ℝ)) {n : ℕ}
    (hg : ∀ x, g x = ∫ y, f y ∂S.kernel n x) : ‖g‖ ≤ ‖f‖ := by
  apply (g.norm_le (norm_nonneg _)).mpr
  intro x
  have := S.prob n x
  rw [hg]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := S.kernel n x) (f := fun y => f y)
      (ae_of_all _ fun y => f.norm_coe_le_norm y)

/-- Uniform convergence of the smoothed version of a fixed continuous field. -/
theorem tendsto_uniform (f : C(D, ℝ)) (g : ℕ → C(D, ℝ))
    (hg : ∀ n x, g n x = ∫ y, f y ∂S.kernel n x) :
    Tendsto g atTop (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  filter_upwards [S.shrinking.eventually_lt_const hδ] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (((g n - f).norm_le (half_pos hε).le).mpr fun x => ?_) (half_lt_self hε)
  have := S.prob n x
  have hi : Integrable (fun y => f y) (S.kernel n x) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  have hd : ‖∫ y, f y - f x ∂S.kernel n x‖ ≤ ε / 2 * (S.kernel n x).real Set.univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [S.support n x] with y hy
    rw [← dist_eq_norm]
    exact (hclose (hy.trans_lt hn)).le
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, mul_one] at hd
  change ‖g n x - f x‖ ≤ _
  rw [hg n x]
  exact hd

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {P₀ : Measure X} {ηn : ℕ → Measure Ω} {base : Ω → X}

/-- Dominated convergence in the supremum norm, with the final evaluation
allowed to depend on the base by an arbitrary choice of spatial mark. -/
theorem tendsto_marked (hbase : Measurable base) (hdom : ∀ n, (ηn n).map base ≤ P₀)
    {f : X → C(D, ℝ)} {g : ℕ → X → C(D, ℝ)}
    (hi : Integrable f P₀) (hm : ∀ n, AEStronglyMeasurable (g n) P₀)
    (hg : ∀ᵐ u ∂P₀, ∀ n x, g n u x = ∫ y, f u y ∂S.kernel n x)
    {δ : ℕ → Ω → ℝ}
    (hδ : ∀ n, ∀ᵐ z ∂ηn n, ∃ x, δ n z = g n (base z) x - f (base z) x) :
    Tendsto (fun n => ∫ z, |δ n z| ∂ηn n) atTop (𝓝 0) := by
  let F := fun n u => ‖g n u - f u‖
  have hmF (n : ℕ) : AEStronglyMeasurable (F n) P₀ :=
    ((hm n).sub hi.aestronglyMeasurable).norm
  have hb (n : ℕ) : ∀ᵐ u ∂P₀, ‖F n u‖ ≤ 2 * ‖f u‖ := by
    filter_upwards [hg] with u hu
    unfold F
    rw [norm_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (S.norm_le _ _ (hu n)) le_rfl)
  have hlim : ∀ᵐ u ∂P₀, Tendsto (fun n => F n u) atTop (𝓝 0) := by
    filter_upwards [hg] with u hu
    exact tendsto_iff_norm_sub_tendsto_zero.mp (S.tendsto_uniform (f u) (fun n => g n u) hu)
  have ht := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun u => 2 * ‖f u‖) hmF (hi.norm.const_mul 2) hb hlim
  rw [integral_zero] at ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ht
  have hFi : Integrable (F n) P₀ := (hi.norm.const_mul 2).mono' (hmF n) (hb n)
  have hFn := hFi.mono_measure (hdom n)
  calc
    _ ≤ ∫ z, F n (base z) ∂ηn n := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (hFn.comp_measurable hbase)
      filter_upwards [hδ n] with z hz
      obtain ⟨x, hx⟩ := hz
      rw [hx, ← Real.norm_eq_abs]
      exact (g n (base z) - f (base z)).norm_coe_le_norm x
    _ = ∫ u, F n u ∂(ηn n).map base :=
      (integral_map hbase.aemeasurable hFn.aestronglyMeasurable).symm
    _ ≤ _ := integral_mono_measure (hdom n) (ae_of_all _ fun _ => norm_nonneg _) hFi

end LocalAverage
end CorrectionSmoothing

section Subsequence

variable {Ω : Type*} [MeasurableSpace Ω] {η : ℕ → Measure Ω}
  {Y w q d hExt gExt R : Ω → ℝ} {M : ℕ → Ω → ℝ}

/-- All error estimates may be proved on the full discretization sequence
before looking for a weakly converging subsequence. -/
def Approximation.subsequence (A : Approximation η Y w q d hExt gExt R M)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Approximation (η ∘ φ) Y w q d hExt gExt R (M ∘ φ) where
  sample := A.sample ∘ φ
  C := A.C
  bounds := fun n => A.bounds (φ n)
  transverse := fun n => A.transverse (φ n)
  integrable := fun n => A.integrable (φ n)
  drift_integrable := fun n => A.drift_integrable (φ n)
  stationary := fun n => A.stationary (φ n)
  error_integrable := fun n => A.error_integrable (φ n)
  error_zero := A.error_zero.comp hφ.tendsto_atTop

end Subsequence

section Aperture

variable {X T H E : Type*} [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace T] [PolishSpace T]
  [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {V : ℕ → Type*} [∀ n, Fintype (V n)] [MeasurableSpace E]
  {ρ : Measure E} [IsFiniteMeasure ρ] {e : ∀ n, E → Exterior (V n)} {Y₀ : E → ℝ}

def readTilt (z : ApertureSample X T) : ℝ := z.2.2.val

/-- The σ-field generated by the unmarked sample, the aperture and the
spatial mark. Only the signed tilt is omitted. -/
def spatialInfo (X T : Type*) [MeasurableSpace X] [MeasurableSpace T] :
    Set.Iic (inferInstance : MeasurableSpace (ApertureSample X T)) :=
  ⟨MeasurableSpace.comap (fun z : ApertureSample X T => (z.1,z.2.1)) inferInstance,
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).comap_le⟩

variable (π₀ : Measure X) [IsProbabilityMeasure π₀] (D : ∀ n, Mesh H (V n))
  (loc : ∀ n, V n → T) (h g : ∀ n, X → V n → ℝ)

def markedSequence (n : ℕ) : FiniteMeasure (ApertureSample X T) :=
  (D n).paths.marked π₀ (loc n) (h n) (g n) (D n).K

def transverseSequence (n : ℕ) : ApertureSample X T → ℝ :=
  (D n).paths.markedTransverse (h n) (g n)

variable [∀ n, MeasurableSpace (D n).space] [∀ n, BorelSpace (D n).space]
  {Y w p d hExt gExt R : ApertureSample X T → ℝ}
  {ν : FiniteMeasure (ApertureSample X T)}

/-- Localized rotation identity for the actual graph law from the aperture
argument. The input laws concern only finite collections of observations
from each grid. Integrability of the signed transverse observable follows
from integration over the independent aperture. -/
theorem marked_rotation
    (hh : ∀ n, Measurable (h n)) (hg : ∀ n, Measurable (g n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (markedSequence π₀ D loc h g ∘ φ) atTop (𝓝 ν))
    (S : ℕ → Sample (ApertureSample X T))
    (hrep : ∀ n, (D n).Represents ρ (e n) Y₀
      (markedSequence π₀ D loc h g n : Measure (ApertureSample X T))
      (S n) Y readTilt d (transverseSequence D h g n))
    {C W : ℝ} (hY : ∀ z, |Y z| ≤ C) (hd : ∀ z, |d z| ≤ 1)
    (hYw : Measurable (fun z => Y z * w z)) (hw : ∀ z, |Y z * w z| ≤ W)
    (her : ∀ n, Integrable ((S n).error w hExt gExt R)
      (markedSequence π₀ D loc h g n : Measure (ApertureSample X T)))
    (hzero : Tendsto (fun n => ∫ z, (S n).error w hExt gExt R z
      ∂(markedSequence π₀ D loc h g n : Measure (ApertureSample X T))) atTop (𝓝 0))
    (hp : p =ᵐ[(ν : Measure (ApertureSample X T))]
      (ν : Measure (ApertureSample X T))[readTilt | (spatialInfo X T).val])
    (hs : StronglyMeasurable[(spatialInfo X T).val]
      (fun z => coefficient (Y z) (w z) (d z) (hExt z) (R z)))
    (ha : Admissible (π₀.prod apertureLaw)
      (fun z => intercept (Y z) (w z) (d z) (gExt z) (R z)))
    (hu : Admissible (π₀.prod apertureLaw)
      (fun z => coefficient (Y z) (w z) (d z) (hExt z) (R z))) :
    Tendsto (fun n => ∫ z, Y z * w z * transverseSequence D h g (φ n) z
      ∂(markedSequence π₀ D loc h g (φ n) : Measure (ApertureSample X T)))
      atTop (𝓝 (∫ z, test (Y z) (w z) (p z) (d z) (hExt z) (gExt z) (R z)
        ∂(ν : Measure (ApertureSample X T)))) := by
  let η := fun n => (markedSequence π₀ D loc h g n : Measure (ApertureSample X T))
  have hdom (n : ℕ) : (η n).map Prod.fst ≤ π₀.prod apertureLaw :=
    (D n).paths.marked_dominated π₀ (loc n) (hh n) (hg n) _
  have hi (n : ℕ) : Integrable
      (fun z => Y z * w z * transverseSequence D h g n z) (η n) := by
    have hM := ((D n).paths.marked_first_moment π₀ (loc n) (hh n) (hg n) (D n).nonneg).1
    exact hM.bdd_mul hYw.aestronglyMeasurable (ae_of_all _ hw)
  have hq (z : ApertureSample X T) : |readTilt z| ≤ 1 := abs_le.mpr z.2.2.property
  have hbound (n : ℕ) : ∀ᵐ z ∂η n, |Y z| ≤ C ∧ |readTilt z| ≤ 1 ∧ |d z| ≤ 1 :=
    ae_of_all _ fun z => ⟨hY z, hq z, hd z⟩
  let A := Approximation.of_mesh D S hrep C hbound hi her hzero
  have hqm : Measurable (readTilt (X := X) (T := T)) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  exact weak_identity_of_domination (νn := markedSequence π₀ D loc h g ∘ φ)
    (fun n => hdom (φ n)) hlim (A.subsequence hφ) (spatialInfo X T) hp hqm
    (fun _ => continuous_subtype_val.comp continuous_snd) hq hs ha hu

end Aperture

section RawGrid

/-- All vertex values needed at a mesh, before any clipping or selection.
The vectors mh and mg are formed by multiplication before smoothing. -/
structure Table (V : Type*) where
  Y : ℝ
  b : ℝ
  d : ℝ
  h : V → ℝ
  g : V → ℝ
  mh : V → ℝ
  mg : V → ℝ
  r : V → ℝ

namespace Table

variable {V : Type*}

def pack (u : Table V) : (ℝ × ℝ × ℝ) × ((V → ℝ) × (V → ℝ)) ×
    ((V → ℝ) × (V → ℝ) × (V → ℝ)) :=
  ((u.Y, u.b, u.d), (u.h, u.g), (u.mh, u.mg, u.r))

instance : MeasurableSpace (Table V) := MeasurableSpace.comap pack inferInstance

theorem measurable_pack : Measurable (pack (V := V)) :=
  measurable_iff_comap_le.mpr le_rfl

theorem measurable_iff {X : Type*} [MeasurableSpace X] {F : X → Table V} :
    Measurable F ↔ Measurable (pack ∘ F) := by
  rw [measurable_iff_comap_le, measurable_iff_comap_le, ← MeasurableSpace.comap_comp]
  rfl

variable (P : PathFamily V)

def band (K : ℝ) : Set (Table V) := {u | |P.threshold u.h u.g u.b| ≤ K}

def selected (u : Table V) (q : ℝ) : Observation :=
  let v := P.critical u.h u.g u.b
  observe u.Y q u.d (u.h v) (u.g v) (u.mh v) (u.mg v) (u.r v)
    (P.transverse u.h u.g u.b)

def atPivot (u : Table V) : Observation := u.selected P (P.tilt u.h u.g u.b)

variable [Fintype V]

theorem measurable_band (K : ℝ) : MeasurableSet (band P K) := by
  have h := measurable_pack (V := V)
  exact measurableSet_le (continuous_abs.measurable.comp
    (P.measurable_threshold h.snd.fst.fst h.snd.fst.snd h.fst.snd.fst)) measurable_const

theorem measurable_selected {X : Type*} [MeasurableSpace X] {F : X → Table V}
    {q : X → ℝ} (hF : Measurable F) (hq : Measurable q) :
    Measurable (fun x => (F x).selected P (q x)) := by
  have h := Table.measurable_iff.mp hF
  have hb : Measurable (fun x => (F x).b) := h.fst.snd.fst
  have hh : Measurable (fun x => (F x).h) := h.snd.fst.fst
  have hg : Measurable (fun x => (F x).g) := h.snd.fst.snd
  apply Measurable.of_eval
  intro i
  cases i
  · exact h.fst.fst
  · exact hq
  · exact h.fst.snd.snd
  · exact P.measurable_at_critical hh hh hg hb
  · exact P.measurable_at_critical hg hh hg hb
  · exact P.measurable_at_critical h.snd.snd.fst hh hg hb
  · exact P.measurable_at_critical h.snd.snd.snd.fst hh hg hb
  · exact P.measurable_at_critical h.snd.snd.snd.snd hh hg hb
  · exact P.measurable_transverse hh hg hb

theorem measurable_atPivot : Measurable (atPivot P) := by
  have h := measurable_pack (V := V)
  exact measurable_selected P measurable_id
    (P.measurable_tilt h.snd.fst.fst h.snd.fst.snd h.fst.snd.fst)

/-- Equality of the raw finite-grid laws implies equality after clipping
and extracting the pivot. -/
theorem selected_law {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ρ : Measure Z} {F : X → Table V} {G : Z → Table V}
    (K : ℝ) (hF : Measurable F) (hG : Measurable G)
    (hlaw : μ.map F = ρ.map G) :
    (μ.restrict (F ⁻¹' band P K)).map (atPivot P ∘ F) =
      (ρ.restrict (G ⁻¹' band P K)).map (atPivot P ∘ G) := by
  rw [← Measure.map_map (measurable_atPivot P) hF, ← Measure.map_map (measurable_atPivot P) hG,
    ← Measure.restrict_map hF (measurable_band P K), ← Measure.restrict_map hG (measurable_band P K),
    hlaw]

end Table
end RawGrid

section RawRepresentation

open ProbabilityTheory

variable {V X T H E : Type*} [Fintype V] [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace E]

/-- Raw table under the original field and aperture law. -/
def inputTable (Y d : X × ℝ → ℝ) (h g : X → V → ℝ) (mh mg r : X × ℝ → V → ℝ)
    (z : X × ℝ) : Table V :=
  ⟨Y z, z.2, d z, h z.1, g z.1, mh z, mg z, r z⟩

/-- The evaluated fields at the selected vertex, viewed on the graph law. -/
def selectedSample (P : PathFamily V) (F : X × ℝ → Table V) : Sample (ApertureSample X T) :=
  let v := fun u : Table V => P.critical u.h u.g u.b
  { h := fun z => (F z.1).h (v (F z.1))
    g := fun z => (F z.1).g (v (F z.1))
    mh := fun z => (F z.1).mh (v (F z.1))
    mg := fun z => (F z.1).mg (v (F z.1))
    r := fun z => (F z.1).r (v (F z.1)) }

/-- The graph construction first records the mark and then reads the tilt.
On the aperture support the same observation is obtained by direct selection. -/
theorem marked_table (P : PathFamily V) (K : ℝ) (π₀ : Measure X) [IsProbabilityMeasure π₀]
    (loc : V → T) {Y d : X × ℝ → ℝ} {h g : X → V → ℝ} {mh mg r : X × ℝ → V → ℝ}
    (hh : Measurable h) (hg : Measurable g) (hF : Measurable (inputTable Y d h g mh mg r)) :
    let F := inputTable Y d h g mh mg r
    let J : ApertureSample X T → Observation := fun z => (F z.1).selected P (readTilt z)
    Measurable J ∧
      (P.marked π₀ loc h g K : Measure (ApertureSample X T)).map J =
        ((π₀.prod apertureLaw).restrict (F ⁻¹' Table.band P K)).map (Table.atPivot P ∘ F) := by
  intro F J
  let f := fun z : X × ℝ => (z, P.criticalMark loc h g z)
  let m := (π₀.prod apertureLaw).restrict (F ⁻¹' Table.band P K)
  have hf : Measurable f := measurable_id.prodMk (P.measurable_criticalMark loc hh hg)
  have hJ : Measurable J := Table.measurable_selected P
    (F := F ∘ Prod.fst) (q := readTilt) (hF.comp measurable_fst)
    (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
  refine ⟨hJ, ?_⟩
  change (m.map f).map J = _
  rw [Measure.map_map hJ hf]
  have hq : ∀ᵐ z ∂π₀.prod apertureLaw, z.2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) :=
    Measure.quasiMeasurePreserving_snd.ae ae_mem_aperture
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_of_ae hq] with z hz
  change (F z).selected P ((P.criticalMark loc h g z).2 : ℝ) = _
  rw [P.criticalMark_tilt_eq loc h g z hz]
  rfl

namespace Mesh

variable (D : Mesh H V)

/-- Corresponding table on the conditional finite-dimensional Gaussian model. -/
def gaussianTable (e : E → Exterior V) (Y₀ : E → ℝ) (z : E × D.space) : Table V :=
  let d := (e z.1).d
  let u := fieldH d (z.2 : Double H)
  let v := fieldG d (z.2 : Double H)
  ⟨Y₀ z.1, (e z.1).b, d, D.h (e z.1) z.2, D.g (e z.1) z.2,
    fun i => D.observe i (D.M u), fun i => D.observe i (D.M v),
    fun i => D.observe i (correction D.M (u + d • v))⟩

omit [MeasurableSpace E] [Fintype V] in
theorem readings_eq_atPivot (e : E → Exterior V) (Y₀ : E → ℝ) :
    D.readings e Y₀ = Table.atPivot D.paths ∘ D.gaussianTable e Y₀ := by
  funext z
  rfl

omit [MeasurableSpace E] [Fintype V] in
theorem accepted_eq_band (e : E → Exterior V) (Y₀ : E → ℝ) :
    D.accepted e = D.gaussianTable e Y₀ ⁻¹' Table.band D.paths D.K := rfl

variable [MeasurableSpace D.space]

/-- A sufficient input for the rotation theorem involving the law of all
observations before choosing the vertex. The probability space of the fields
need not be identified with the product representation. -/
theorem represents_of_table (π₀ : Measure X) [IsProbabilityMeasure π₀]
    (loc : V → T) {ρ : Measure E} {e : E → Exterior V} {Y₀ : E → ℝ}
    {Y d : X × ℝ → ℝ} {h g : X → V → ℝ} {mh mg r : X × ℝ → V → ℝ}
    (hh : Measurable h) (hg : Measurable g)
    (hF : Measurable (inputTable Y d h g mh mg r))
    (hG : Measurable (D.gaussianTable e Y₀))
    (hlaw : (π₀.prod apertureLaw).map (inputTable Y d h g mh mg r) =
      (ρ.prod (stdGaussian D.space)).map (D.gaussianTable e Y₀)) :
    D.Represents ρ e Y₀
      (D.paths.marked π₀ loc h g D.K : Measure (ApertureSample X T))
      (selectedSample D.paths (inputTable Y d h g mh mg r))
      (Y ∘ Prod.fst) readTilt (d ∘ Prod.fst) (D.paths.markedTransverse h g) := by
  let F := inputTable Y d h g mh mg r
  let J := fun z : ApertureSample X T => (F z.1).selected D.paths (readTilt z)
  obtain ⟨hJ, hmap⟩ := marked_table D.paths D.K π₀ loc hh hg hF
  have hj : (selectedSample D.paths F).observation (Y ∘ Prod.fst) readTilt (d ∘ Prod.fst)
      (D.paths.markedTransverse h g) = J := by funext z; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [D.accepted_eq_band e Y₀]
    exact (Table.measurable_band D.paths D.K).preimage hG
  · rw [hj]
    exact hJ.aemeasurable
  · rw [D.readings_eq_atPivot e Y₀]
    exact ((Table.measurable_atPivot D.paths).comp hG).aemeasurable
  · rw [hj, D.accepted_eq_band e Y₀, D.readings_eq_atPivot e Y₀]
    exact hmap.trans (Table.selected_law D.paths D.K hF hG hlaw)

end Mesh
end RawRepresentation

section Isonormal

open ProbabilityTheory
open scoped RealInnerProductSpace InnerProduct

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
  {μ : Measure Ω}

/-- An isonormal process with measurable representatives. Linearity is only
required almost surely for each fixed finite combination of tests. -/
structure Isonormal (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  W : H → Ω → ℝ
  measurable : ∀ x, Measurable (W x)
  linear : ∀ (a : ℝ) (x y : H), ∀ᵐ z ∂μ, W (a • x + y) z = a * W x z + W y z
  law : ∀ x, HasLaw (W x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) μ

namespace Isonormal

variable (I : Isonormal H μ)

theorem linear_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : ι → H) :
    ∀ᵐ z ∂μ, I.W (∑ i ∈ s, a i • x i) z = ∑ i ∈ s, a i * I.W (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [I.linear 1 0 0] with z hz
    simp only [Finset.sum_empty]
    simpa using hz.symm
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [ih, I.linear (a i) (x i) (∑ j ∈ t, a j • x j)] with z hz hz'
    rw [hz', hz, Finset.sum_insert hi]

/-- Restrict an isonormal process to a subspace of its Hilbert space. -/
def restrict (S : Submodule ℝ H) : Isonormal S μ where
  W x := I.W x
  measurable x := I.measurable x
  linear a x y := I.linear a x y
  law x := I.law x

variable [FiniteDimensional ℝ H]

/-- The finite-dimensional vector of basis samples in the original space. -/
def vector (z : Ω) : H :=
  let b := stdOrthonormalBasis ℝ H
  ∑ i, I.W (b i) z • b i

theorem eval_vector (x : H) : (fun z => ⟪I.vector z, x⟫) =ᵐ[μ] I.W x := by
  let b := stdOrthonormalBasis ℝ H
  have h := I.linear_sum Finset.univ (fun i => ⟪b i, x⟫) b
  rw [b.sum_repr' x] at h
  filter_upwards [h] with z hz
  change ⟪∑ i, I.W (b i) z • b i, x⟫ = _
  rw [sum_inner, hz]
  exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).trans (mul_comm _ _)

variable [MeasurableSpace H] [BorelSpace H]

theorem measurable_vector : Measurable I.vector := by
  exact Finset.measurable_sum _ fun i _ => (I.measurable _).smul measurable_const

/-- The full law follows from one-dimensional marginals, with no assumption
of independence for possibly redundant or coinciding observations. -/
theorem law_vector [IsProbabilityMeasure μ] : HasLaw I.vector (stdGaussian H) μ := by
  refine ⟨I.measurable_vector.aemeasurable, Measure.ext_of_charFun ?_⟩
  funext x
  have hx := (I.law x).congr (I.eval_vector x)
  calc
    charFun (μ.map I.vector) x = charFun (μ.map (fun z => ⟪I.vector z, x⟫)) 1 := by
      rw [charFun_apply, charFun_apply_real,
        integral_map I.measurable_vector.aemeasurable (by fun_prop),
        integral_map hx.aemeasurable (by fun_prop)]
      simp
    _ = charFun (stdGaussian H) x := by
      rw [hx.map_eq, charFun_gaussianReal, charFun_stdGaussian]
      simp [Real.coe_toNNReal _ (sq_nonneg _), neg_div]

end Isonormal

namespace Mesh

variable {V E : Type*} [Fintype V] [CompleteSpace H] (D : Mesh H V)
  (I : Isonormal (Double H) μ)

/-- Each raw probe has a Riesz representer in the chosen subspace. -/
def probeVector (i : Option Bool × Bool × V) : D.space :=
  ⟨((D.probes i)†) 1, observation_mem (generator D.M) D.probes i⟩

omit [Fintype V] in
theorem eval_probeVector (i : Option Bool × Bool × V) (x : D.space) :
    ⟪x, D.probeVector i⟫ = D.probes i x := by
  rw [real_inner_comm]
  change ⟪((D.probes i)†) 1, (x : Double H)⟫ = _
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- A single null set works for the whole mesh, including the multiplied
observations and the correction. The interpolation angle can be random. -/
theorem eval_all (I : Isonormal (Double H) μ) :
    ∀ᵐ z ∂μ, ∀ i, I.W (((D.probes i)†) 1) z =
      D.probes i ((I.restrict D.space).vector z) := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(I.restrict D.space).eval_vector (D.probeVector i)] with z hz
  rw [← D.eval_probeVector]
  exact hz.symm

/-- Reconstruction from the unrotated probes. No Hilbert-valued infinite
Gaussian sample is used. -/
def reconstruct (e : Exterior V) (Y₀ : ℝ) (W : Option Bool × Bool × V → ℝ) : Table V :=
  let c := (Real.sqrt (1 + e.d^2))⁻¹
  let h := fun m i => c * (W (m, false, i) - e.d * W (m, true, i))
  let g := fun m i => c * (W (m, true, i) + e.d * W (m, false, i))
  ⟨Y₀, e.b, e.d, fun i => e.h₀ i + h none i, fun i => e.g₀ i + g none i,
    h (some false), g (some false), fun i => h (some true) i + e.d * g (some true) i⟩

omit [Fintype V] in
/-- The real-valued probes are sufficient to reconstruct the table. -/
theorem reconstruct_gaussian (e : E → Exterior V) (Y₀ : E → ℝ) (z : E × D.space) :
    reconstruct (e z.1) (Y₀ z.1) (fun i => D.probes i z.2) = D.gaussianTable e Y₀ z := by
  unfold gaussianTable h g
  simp only [reconstruct, obsH, obsG, probes, operator,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    Submodule.subtypeL_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    Bool.false_eq_true, ↓reduceIte, fieldH_apply, fieldG_apply, map_smul, map_add, map_sub,
    smul_eq_mul]

/-- The unselected mesh obtained from an independent exterior and isonormal
interior. The exterior input includes the aperture. -/
def isonormalTable (e : E → Exterior V) (Y₀ : E → ℝ) (z : E × Ω) : Table V :=
  reconstruct (e z.1) (Y₀ z.1) (fun i => I.W (((D.probes i)†) 1) z.2)

variable [MeasurableSpace E] [MeasurableSpace D.space] [BorelSpace D.space]

/-- Transfer the entire joint law of the observations to a finite-dimensional
standard Gaussian. The same map transports all choices of the exterior data. -/
theorem isonormal_law [IsProbabilityMeasure μ] (ρ : Measure E)
    {e : E → Exterior V} {Y₀ : E → ℝ} (hG : Measurable (D.gaussianTable e Y₀)) :
    (ρ.prod μ).map (D.isonormalTable I e Y₀) =
      (ρ.prod (stdGaussian D.space)).map (D.gaussianTable e Y₀) := by
  let P := I.restrict D.space
  have h : (ρ.prod μ).map (Prod.map id P.vector) = ρ.prod (stdGaussian D.space) := by
    rw [← Measure.map_prod_map ρ μ measurable_id P.measurable_vector, Measure.map_id,
      P.law_vector.map_eq]
  rw [← h, Measure.map_map hG (measurable_id.prodMap P.measurable_vector)]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (D.eval_all I)] with z hz
  change D.isonormalTable I e Y₀ z = D.gaussianTable e Y₀ (z.1, P.vector z.2)
  rw [← D.reconstruct_gaussian]
  exact congrArg (reconstruct (e z.1) (Y₀ z.1)) (funext hz)
omit [Fintype V] in
theorem measurable_gaussianTable {e : E → Exterior V} {Y₀ : E → ℝ}
    (hY : Measurable Y₀) (hb : Measurable (fun x => (e x).b))
    (hd : Measurable (fun x => (e x).d)) (hh : Measurable (fun x => (e x).h₀))
    (hg : Measurable (fun x => (e x).g₀)) :
    Measurable (D.gaussianTable e Y₀) := by
  have h (i) : Measurable (fun z : E × D.space => D.probes i z.2) :=
    ((D.probes i ∘L D.space.subtypeL).measurable.comp measurable_snd)
  have hr : D.gaussianTable e Y₀ = fun z =>
      reconstruct (e z.1) (Y₀ z.1) (fun i => D.probes i z.2) :=
    (funext (D.reconstruct_gaussian e Y₀)).symm
  rw [hr, Table.measurable_iff]
  have hd' : Measurable (fun z : E × D.space => (e z.1).d) := hd.comp measurable_fst
  have hc : Measurable (fun z : E × D.space => (Real.sqrt (1 + (e z.1).d^2))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.add (hd'.pow_const 2))).inv
  have h₁ (m : Option Bool) (i : V) := hc.mul
    ((h (m,false,i)).sub (hd'.mul (h (m,true,i))))
  have h₂ (m : Option Bool) (i : V) := hc.mul
    ((h (m,true,i)).add (hd'.mul (h (m,false,i))))
  refine Measurable.prodMk ?_ (Measurable.prodMk (Measurable.prodMk ?_ ?_)
    (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)))
  · exact (hY.comp measurable_fst).prodMk ((hb.comp measurable_fst).prodMk hd')
  · exact Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp (hh.comp measurable_fst)).add (h₁ none i)
  · exact Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp (hg.comp measurable_fst)).add (h₂ none i)
  · exact Measurable.of_eval (h₁ (some false))
  · exact Measurable.of_eval (h₂ (some false))
  · exact Measurable.of_eval fun i => (h₁ (some true) i).add (hd'.mul (h₂ (some true) i))

/-- A conditional isonormal representation of the fields implies the
finite-grid representation used for the rotation identity. -/
theorem represents_of_isonormal {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [IsProbabilityMeasure μ] (π₀ : Measure X) [IsProbabilityMeasure π₀]
    (loc : V → T) {ρ : Measure E} {e : E → Exterior V} {Y₀ : E → ℝ}
    {Y d : X × ℝ → ℝ} {h g : X → V → ℝ} {mh mg r : X × ℝ → V → ℝ}
    (hh : Measurable h) (hg : Measurable g)
    (hF : Measurable (inputTable Y d h g mh mg r))
    (hY : Measurable Y₀) (hb : Measurable (fun x => (e x).b))
    (hd : Measurable (fun x => (e x).d)) (hh₀ : Measurable (fun x => (e x).h₀))
    (hg₀ : Measurable (fun x => (e x).g₀))
    (hlaw : (π₀.prod apertureLaw).map (inputTable Y d h g mh mg r) =
      (ρ.prod μ).map (D.isonormalTable I e Y₀)) :
    D.Represents ρ e Y₀
      (D.paths.marked π₀ loc h g D.K : Measure (ApertureSample X T))
      (selectedSample D.paths (inputTable Y d h g mh mg r))
      (Y ∘ Prod.fst) readTilt (d ∘ Prod.fst) (D.paths.markedTransverse h g) := by
  have hG := D.measurable_gaussianTable hY hb hd hh₀ hg₀
  exact D.represents_of_table π₀ loc hh hg hF hG (hlaw.trans (D.isonormal_law I ρ hG))

end Mesh

end Isonormal

end Peres.Rotation
end

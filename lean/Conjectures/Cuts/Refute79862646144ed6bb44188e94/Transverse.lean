import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Fatou
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Rotation
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Projection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transverse estimate

For a fixed disk enlargement the coarse slope is used on every fine disk,
including the part of that disk where the fine weight vanishes. Cauchy–Schwarz
controls the nonlocal correction in a whole block of levels. After centering
the exterior fields, conditional expectation projects the slope exactly.
Only the cost of the two changes of location survives in the limit.

`TransverseEstimate.eventually_le` and `TransverseEstimate.limsup_le`
give the two forms of the conclusion starting at the weak test bound.
`Labels.ofSections` constructs the current-label versions of the slopes.
`transverse_estimate` starts earlier, at the separate one-field moments,
the test limits defining the signed measure, and the per-disk smoothing,
stationarity and convergence assumptions of the rotation theorem.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Peres
namespace Transverse

/-- Average over the exact window of the transverse estimate. -/
def block (f : ℕ → ℝ) (J : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico J (2 * J), f j) / (J : ℝ)

theorem block_const (c : ℝ) {J : ℕ} (hJ : 0 < J) :
    block (fun _ => c) J = c := by
  have hc : (Finset.Ico J (2 * J)).card = J := by rw [Nat.card_Ico]; omega
  rw [block, Finset.sum_const, hc, nsmul_eq_mul, div_eq_iff (by positivity : (J : ℝ) ≠ 0)]
  exact mul_comm _ _

theorem block_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (J : ℕ) :
    0 ≤ block f J :=
  div_nonneg (Finset.sum_nonneg fun j _ => hf j) (Nat.cast_nonneg _)

theorem block_mono {f g : ℕ → ℝ} {J : ℕ}
    (h : ∀ j, J ≤ j → f j ≤ g j) : block f J ≤ block g J :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j hj => h j (Finset.mem_Ico.mp hj).1) (Nat.cast_nonneg _)

theorem block_add (f g : ℕ → ℝ) (J : ℕ) :
    block (fun j => f j + g j) J = block f J + block g J := by
  rw [block, block, block, Finset.sum_add_distrib, add_div]

theorem block_const_mul (c : ℝ) (f : ℕ → ℝ) (J : ℕ) :
    block (fun j => c * f j) J = c * block f J := by
  rw [block, block, ← Finset.mul_sum, mul_div_assoc]

theorem tendsto_block {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (block f) atTop (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro u hu
    obtain ⟨v, huv, hva⟩ := exists_between hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_const_lt hva)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with J hNJ hJ
    exact huv.trans_le ((block_const v hJ).symm.le.trans
      (block_mono fun j hj => (hN j (hNJ.trans hj)).le))
  · intro u hu
    obtain ⟨v, hav, hvu⟩ := exists_between hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_lt_const hav)
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with J hNJ hJ
    exact lt_of_le_of_lt (block_mono (g := fun _ => v) fun j hj => (hN j (hNJ.trans hj)).le)
      ((block_const v hJ).trans_lt hvu)

/-- A scaled square inequality that can be summed before optimizing the scale. -/
private theorem scaled_sq (t a b c : ℝ) :
    2 * t * (|a| * (|b| + |c|)) ≤ a ^ 2 + 2 * t ^ 2 * (b ^ 2 + c ^ 2) := by
  rw [← sq_abs a, ← sq_abs b, ← sq_abs c]
  linarith only [sq_nonneg (|a| - t * (|b| + |c|)), sq_nonneg (t * |b| - t * |c|)]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- One term of the scaled inequality, under any restricted measure. -/
private theorem integral_scaled_sq {a b c : Ω → ℝ}
    (ha : Integrable (fun x => a x ^ 2) μ)
    (hb : Integrable (fun x => b x ^ 2 + c x ^ 2) μ) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * (∫ x, |a x| * (|b x| + |c x|) ∂μ) ≤
      (∫ x, a x ^ 2 ∂μ) + 2 * t ^ 2 * (∫ x, b x ^ 2 + c x ^ 2 ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ha (hb.const_mul _)]
  exact integral_mono_of_nonneg (ae_of_all μ fun x => by change 0 ≤ _; positivity)
    (ha.add (hb.const_mul _)) (ae_of_all μ fun x => scaled_sq _ _ _ _)

/-- Cauchy–Schwarz on a block, with a common bound on the second energy.
The scale is optimized after averaging over levels. -/
theorem block_cauchy_schwarz {cross first second : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hn : ∀ j, 0 ≤ cross j)
    (h : ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t →
      2 * t * cross j ≤ first j + 2 * t ^ 2 * second j)
    (hb : ∀ᶠ J in atTop, block second J ≤ B) :
    ∀ᶠ J in atTop, (block cross J) ^ 2 ≤ 2 * B * block first J := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [hb, eventually_ge_atTop N] with J hJ hNJ
  let t := block cross J / (2 * B)
  have ht : 0 ≤ t := div_nonneg (block_nonneg hn J) (by positivity)
  have hsum : block (fun j => 2 * t * cross j) J ≤
      block (fun j => first j + 2 * t ^ 2 * second j) J :=
    block_mono fun j hj => hN j (hNJ.trans hj) t ht
  rw [block_const_mul, block_add, block_const_mul] at hsum
  have hopt := hsum.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 2 * t ^ 2)))
  dsimp [t] at hopt
  field_simp at hopt
  linarith only [hopt]

theorem tendsto_cross {cross first second : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hn : ∀ j, 0 ≤ cross j)
    (h : ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t →
      2 * t * cross j ≤ first j + 2 * t ^ 2 * second j)
    (ha : Tendsto first atTop (𝓝 0)) (hb : ∀ᶠ J in atTop, block second J ≤ B) :
    Tendsto (block cross) atTop (𝓝 0) := by
  have hcs := block_cauchy_schwarz hB hn h hb
  have hl : Tendsto (fun J => 2 * B * block first J) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_block ha).const_mul (2 * B)
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun J => ha.trans_le (block_nonneg hn J), ?_⟩
  intro a ha
  filter_upwards [hcs, hl.eventually_lt_const (pow_pos ha 2)] with J hJ hlJ
  exact (sq_lt_sq₀ (block_nonneg hn J) ha.le).mp (hJ.trans_lt hlJ)

/-- Reindex by coarse labels and charge each at most its fibre cardinality. -/
theorem sum_comp_le {ι κ : Type*} [DecidableEq κ] {S : Finset ι} {T : Finset κ}
    {r : ι → κ} {N : ℕ} (hr : ∀ k ∈ S, r k ∈ T)
    (hN : ∀ l ∈ T, (S.filter fun k => r k = l).card ≤ N)
    {f : κ → ℝ} (hf : ∀ l ∈ T, 0 ≤ f l) :
    (∑ k ∈ S, f (r k)) ≤ (N : ℝ) * ∑ l ∈ T, f l := by
  rw [← Finset.sum_fiberwise_of_maps_to' hr f, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN l hl)) (hf l hl)

variable [IsFiniteMeasure μ]

/-- Exact projection with a possibly unbounded known multiplier. Used both for
the conditional label law and for the harmonic center in the weak test. -/
theorem project_integral {F : MeasurableSpace Ω} (hF : F ≤ mΩ)
    {ψ q r : Ω → ℝ} (hψ : AEStronglyMeasurable[F] ψ μ)
    (hq : Integrable q μ) (hi : Integrable (ψ * q) μ)
    (hr : r =ᵐ[μ] μ[q | F]) :
    (∫ x, ψ x * r x ∂μ) = ∫ x, ψ x * q x ∂μ := by
  calc
    _ = ∫ x, μ[ψ * q | F] x ∂μ :=
      integral_congr_ae ((EventuallyEq.rfl.mul hr).trans
        (condExp_mul_of_aestronglyMeasurable_left hψ hi hq).symm)
    _ = _ := integral_condExp hF

/-- The weights are actual conditional probabilities given the data preceding
the label randomization. The function `d j k` is the bounded version of the
slope if label `k` were used, whether or not that label was selected. -/
structure Labels (μ : Measure Ω) (p : ℕ → Ω → ℝ) (P : Ω → ℝ) where
  ι : Type
  K : ℕ → Finset ι
  pick : ℕ → Ω → ι
  base : MeasurableSpace Ω
  base_le : base ≤ mΩ
  w : ℕ → ι → Ω → ℝ
  d : ℕ → ι → Ω → ℝ
  label_meas : ∀ j k, MeasurableSet[mΩ] {x | pick j x = k}
  w_nonneg : ∀ j k x, 0 ≤ w j k x
  law : ∀ j k, w j k =ᵐ[μ] μ[({x | pick j x = k} : Set Ω).indicator (fun _ => (1 : ℝ)) | base]
  P_meas : AEStronglyMeasurable[base] P μ
  P_bound : ∀ᵐ x ∂μ, |P x| ≤ 1
  d_meas : ∀ j k, AEStronglyMeasurable[base] (d j k) μ
  d_bound : ∀ j k x, |d j k x| ≤ 1
  selected : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, pick j x ∈ K j ∧ p j x = d j (pick j x) x

namespace Labels

variable {p : ℕ → Ω → ℝ} {P : Ω → ℝ} (D : Labels μ p P)

def sqError (j : ℕ) (k : D.ι) (x : Ω) : ℝ := (P x - D.d j k x) ^ 2

def weightedSq (j : ℕ) (k : D.ι) : ℝ := ∫ x, D.sqError j k x * D.w j k x ∂μ

omit [IsFiniteMeasure μ] in
theorem sqError_meas (j : ℕ) (k : D.ι) : AEStronglyMeasurable[D.base] (D.sqError j k) μ :=
  (D.P_meas.sub (D.d_meas j k)).pow 2

omit [IsFiniteMeasure μ] in
theorem sqError_bound (j : ℕ) (k : D.ι) :
    ∀ᵐ x ∂μ, ‖D.sqError j k x‖ ≤ (2 : ℝ) ^ 2 := by
  filter_upwards [D.P_bound] with x hx
  rw [sqError, Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (abs_sub _ _).trans (by linarith only [hx, D.d_bound j k x])

theorem sqError_integrable (j : ℕ) (k : D.ι) : Integrable (D.sqError j k) μ :=
  (integrable_const ((2 : ℝ) ^ 2)).mono' ((D.sqError_meas j k).mono D.base_le)
    (D.sqError_bound j k)

omit [IsFiniteMeasure μ] in
theorem weightedSq_integrable (j : ℕ) (k : D.ι) :
    Integrable (fun x => D.sqError j k x * D.w j k x) μ :=
  (integrable_condExp.congr (D.law j k).symm).bdd_mul
    ((D.sqError_meas j k).mono D.base_le) (D.sqError_bound j k)

omit [IsFiniteMeasure μ] in
theorem weightedSq_nonneg (j : ℕ) (k : D.ι) : 0 ≤ D.weightedSq j k :=
  integral_nonneg fun x => mul_nonneg (sq_nonneg _) (D.w_nonneg j k x)

theorem weightedSq_eq (j : ℕ) (k : D.ι) :
    D.weightedSq j k =
      ∫ x, ({x | D.pick j x = k} : Set Ω).indicator (D.sqError j k) x ∂μ := by
  have hi := (integrable_const (μ := μ) (1 : ℝ)).indicator (D.label_meas j k)
  have hp := project_integral D.base_le (D.sqError_meas j k) hi
    (hi.bdd_mul ((D.sqError_meas j k).mono D.base_le) (D.sqError_bound j k)) (D.law j k)
  refine hp.trans (integral_congr_ae <| ae_of_all μ fun x => ?_)
  by_cases hx : D.pick j x = k <;> simp [Set.indicator, hx]

/-- Summing the coarse-label mixture gives exactly the observed mean-square
error. The weights need not be bounded away from zero on all samples. -/
theorem weightedSq_sum :
    ∀ᶠ j in atTop, (∑ k ∈ D.K j, D.weightedSq j k) = ∫ x, (P x - p j x) ^ 2 ∂μ := by
  filter_upwards [D.selected] with j hj
  let f (k : D.ι) := ({x | D.pick j x = k} : Set Ω).indicator (D.sqError j k)
  have hint (k : D.ι) (_ : k ∈ D.K j) : Integrable (f k) μ :=
    (D.sqError_integrable j k).indicator (D.label_meas j k)
  simp_rw [D.weightedSq_eq]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hj] with x hx
  rw [Finset.sum_eq_single_of_mem (D.pick j x) hx.1]
  · simp [f, sqError, hx.2]
  · intro l _ hl
    exact Set.indicator_of_notMem (show x ∉ {x | D.pick j x = l} from Ne.symm hl) _

/-- Charge the whole fine disk to a coarse weight, including points outside
the support of the fine weight. Here `M` is the reciprocal lower bound. -/
theorem disk_le_weightedSq {j : ℕ} {k : D.ι} {U : Set Ω} {M : ℝ}
    (hU : MeasurableSet U) (hM : 0 ≤ M) (h : ∀ x ∈ U, 1 ≤ M * D.w j k x) :
    (∫ x in U, D.sqError j k x ∂μ) ≤ M * D.weightedSq j k := by
  have hi := (D.weightedSq_integrable j k).const_mul M
  rw [weightedSq, ← integral_const_mul]
  refine le_trans (setIntegral_mono_on (D.sqError_integrable j k).integrableOn
    hi.integrableOn hU ?_) (setIntegral_le_integral hi ?_)
  · intro x hx
    have hq : 0 ≤ D.sqError j k x := sq_nonneg _
    calc
      _ = D.sqError j k x * 1 := (mul_one _).symm
      _ ≤ D.sqError j k x * (M * D.w j k x) := mul_le_mul_of_nonneg_left (h x hx) hq
      _ = _ := mul_left_comm _ _ _
  · exact ae_of_all μ fun x => mul_nonneg hM (mul_nonneg (sq_nonneg _) (D.w_nonneg j k x))

end Labels

open scoped Classical in
/-- With fixed enlargement and lag, every fine disk is assigned a coarse
label. The label sets may vary with the level. The two `R` fields are the
supremum bounds for the corrections in the rotation formula. -/
structure Correction (μ : Measure Ω) (p : ℕ → Ω → ℝ) (P : Ω → ℝ) where
  labels : Labels μ p P
  lag : ℕ
  coarse : ℕ → labels.ι → labels.ι
  disk : ℕ → labels.ι → Set Ω
  disk_meas : ∀ j k, MeasurableSet (disk j k)
  M : ℝ
  M_nonneg : 0 ≤ M
  N : ℕ
  maps : ∀ᶠ j in atTop, ∀ k ∈ labels.K j, coarse j k ∈ labels.K (j - lag)
  fibres : ∀ᶠ j in atTop, ∀ l ∈ labels.K (j - lag),
    ((labels.K j).filter fun k => coarse j k = l).card ≤ N
  cover : ∀ᶠ j in atTop, ∀ k ∈ labels.K j, ∀ x ∈ disk j k,
    1 ≤ M * labels.w (j - lag) (coarse j k) x
  Rh : ℕ → labels.ι → Ω → ℝ
  Rg : ℕ → labels.ι → Ω → ℝ
  square_integrable : ∀ᶠ j in atTop, ∀ k ∈ labels.K j,
    IntegrableOn (fun x => Rh j k x ^ 2 + Rg j k x ^ 2) (disk j k) μ

namespace Correction

variable {p : ℕ → Ω → ℝ} {P : Ω → ℝ} (D : Correction μ p P)

def slopeError (j : ℕ) (k : D.labels.ι) (x : Ω) : ℝ :=
  P x - D.labels.d (j - D.lag) (D.coarse j k) x

def slopeEnergy (j : ℕ) : ℝ :=
  ∑ k ∈ D.labels.K j, ∫ x in D.disk j k, D.slopeError j k x ^ 2 ∂μ

def fieldEnergy (j : ℕ) : ℝ :=
  ∑ k ∈ D.labels.K j, ∫ x in D.disk j k, D.Rh j k x ^ 2 + D.Rg j k x ^ 2 ∂μ

def cost (j : ℕ) : ℝ :=
  ∑ k ∈ D.labels.K j, ∫ x in D.disk j k,
    |D.slopeError j k x| * (|D.Rh j k x| + |D.Rg j k x|) ∂μ

/-- The full coarse-label bound in the paper's equation (15). -/
theorem slopeEnergy_le :
    ∀ᶠ j in atTop, D.slopeEnergy j ≤ (D.M * (D.N : ℝ)) *
      ∫ x, (P x - p (j - D.lag) x) ^ 2 ∂μ := by
  classical
  filter_upwards [D.maps, D.fibres, D.cover,
    (tendsto_sub_atTop_nat D.lag).eventually D.labels.weightedSq_sum] with j hj hf hc hw
  calc
    D.slopeEnergy j ≤ ∑ k ∈ D.labels.K j,
        D.M * D.labels.weightedSq (j - D.lag) (D.coarse j k) :=
      Finset.sum_le_sum fun k hk =>
        D.labels.disk_le_weightedSq (D.disk_meas j k) D.M_nonneg (hc k hk)
    _ = D.M * ∑ k ∈ D.labels.K j, D.labels.weightedSq (j - D.lag) (D.coarse j k) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ D.M * ((D.N : ℝ) * ∑ l ∈ D.labels.K (j - D.lag), D.labels.weightedSq (j - D.lag) l) :=
      mul_le_mul_of_nonneg_left (sum_comp_le hj hf
        (fun l _ => D.labels.weightedSq_nonneg _ l)) D.M_nonneg
    _ = _ := by rw [hw, mul_assoc]

theorem tendsto_slopeEnergy
    (hp : Tendsto (fun j => ∫ x, (P x - p j x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto D.slopeEnergy atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun j =>
    Finset.sum_nonneg fun k _ => integral_nonneg fun x => sq_nonneg _) D.slopeEnergy_le ?_
  simpa only [mul_zero, Function.comp_apply] using
    (hp.comp (tendsto_sub_atTop_nat D.lag)).const_mul (D.M * (D.N : ℝ))

omit [IsFiniteMeasure μ] in
theorem cost_nonneg (j : ℕ) : 0 ≤ D.cost j :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem scaled_cost :
    ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t →
      2 * t * D.cost j ≤ D.slopeEnergy j + 2 * t ^ 2 * D.fieldEnergy j := by
  filter_upwards [D.square_integrable] with j hj
  intro t ht
  rw [cost, slopeEnergy, fieldEnergy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  exact integral_scaled_sq (a := D.slopeError j k) (b := D.Rh j k) (c := D.Rg j k)
    (D.labels.sqError_integrable (j - D.lag) (D.coarse j k)).restrict (hj k hk) ht

/-- The block correction tends to zero for each fixed enlargement. The
bound `B` on the sum of the two energies in (12) may depend on it. -/
theorem tendsto_cost
    (hp : Tendsto (fun j => ∫ x, (P x - p j x) ^ 2 ∂μ) atTop (𝓝 0))
    {B : ℝ} (hB : 0 < B) (hR : ∀ᶠ J in atTop, block D.fieldEnergy J ≤ B) :
    Tendsto (block D.cost) atTop (𝓝 0) :=
  tendsto_cross hB D.cost_nonneg D.scaled_cost (D.tendsto_slopeEnergy hp) hR

end Correction

/-- Changing the two field evaluations at a fixed slope. -/
theorem residual_change {t : ℝ} (ht : |t| ≤ 1) (z a b c d : ℝ) :
    |(z - a + t * b) - (z - c + t * d)| ≤ |a - c| + |b - d| := by
  rw [show (z - a + t * b) - (z - c + t * d) = -(a - c) + t * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_eq (one_mul _))

omit [IsFiniteMeasure μ] in
private theorem test_change {φ a b u : Ω → ℝ}
    (hφ : ∀ x, |φ x| ≤ 1) (ha : Integrable (fun x => φ x * a x) μ)
    (hb : Integrable (fun x => φ x * b x) μ) (hu : Integrable u μ)
    (hd : ∀ᵐ x ∂μ, |b x - a x| ≤ u x) :
    |∫ x, φ x * a x ∂μ| ≤ |∫ x, φ x * b x ∂μ| + ∫ x, u x ∂μ := by
  have hdiff : |(∫ x, φ x * a x ∂μ) - (∫ x, φ x * b x ∂μ)| ≤ ∫ x, u x ∂μ := by
    rw [← integral_sub ha hb]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (ae_of_all μ fun _ => abs_nonneg _) hu ?_)
    filter_upwards [hd] with x hx
    change |φ x * a x - φ x * b x| ≤ u x
    rw [← mul_sub, abs_mul, abs_sub_comm (a x)]
    exact ((mul_le_mul_of_nonneg_right (hφ x) (abs_nonneg _)).trans_eq (one_mul _)).trans hx
  have h := abs_add_le (∫ x, φ x * b x ∂μ)
    ((∫ x, φ x * a x ∂μ) - (∫ x, φ x * b x ∂μ))
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl hdiff)

omit [IsFiniteMeasure μ] in
private theorem split_test {φ m G H q : Ω → ℝ}
    (hu : Integrable (fun x => φ x * (m x - G x)) μ)
    (hv : Integrable (fun x => (φ x * H x) * q x) μ) :
    (∫ x, φ x * (m x - G x + q x * H x) ∂μ) =
      (∫ x, φ x * (m x - G x) ∂μ) + ∫ x, (φ x * H x) * q x ∂μ := by
  rw [← integral_add hu hv]
  refine integral_congr_ae <| ae_of_all μ fun x => ?_
  dsimp
  ring

/-- At level `j`, `z` is the circle average, `center` is the value at the
selected disk center, and `exterior` is the harmonic part evaluated at the mark. -/
structure Field (μ : Measure Ω) (F : MeasurableSpace Ω) (z : Ω → ℝ) where
  center : Ω → ℝ
  exterior : Ω → ℝ
  center_meas : AEStronglyMeasurable[F] center μ
  center_int : Integrable center μ
  exterior_int : Integrable exterior μ
  circle_int : Integrable z μ

/-- Information at one spatial resolution. Only the center and the two
projections need versions measurable in the raw subfield. -/
structure Level (μ : Measure Ω) (m g p h P : Ω → ℝ) where
  F : MeasurableSpace Ω
  le : F ≤ mΩ
  m_meas : AEStronglyMeasurable[F] m μ
  m_int : Integrable m μ
  G : Field μ F g
  H : Field μ F h
  projection : p =ᵐ[μ] μ[P | F]

namespace Level

variable {m g p h P : Ω → ℝ} (D : Level μ m g p h P)

/-- The weak rotation estimate before moving either exterior value. -/
def Weak (b : ℝ) : Prop :=
  ∀ φ : Ω → ℝ, Measurable[D.F] φ → (∀ x, |φ x| ≤ 1) →
    |∫ x, φ x * (m x - D.G.exterior x + P x * D.H.exterior x) ∂μ| ≤ b

def centeringCost : ℝ :=
  ∫ x, |D.G.exterior x - D.G.center x| + |D.H.exterior x - D.H.center x| ∂μ

def circleCost : ℝ :=
  ∫ x, |g x - D.G.center x| + |h x - D.H.center x| ∂μ

def locationCost : ℝ := D.centeringCost + D.circleCost

omit [IsFiniteMeasure μ] in
theorem p_meas : AEStronglyMeasurable[D.F] p μ :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr D.projection.symm

include D

theorem p_bound (hPi : Integrable P μ) (hP : ∀ᵐ x ∂μ, |P x| ≤ 1) :
    ∀ᵐ x ∂μ, |p x| ≤ 1 := by
  have lo := condExp_mono (m := D.F) (integrable_const (-1 : ℝ)) hPi
    (hP.mono fun _ hx => (abs_le.mp hx).1)
  have hi := condExp_mono (m := D.F) hPi (integrable_const (1 : ℝ))
    (hP.mono fun _ hx => (abs_le.mp hx).2)
  rw [condExp_const D.le] at lo hi
  filter_upwards [D.projection, lo, hi] with x hx hl hu
  rw [hx]
  exact abs_le.mpr ⟨hl, hu⟩

/-- With the center `H` and test already known, the slope projects exactly.
No estimate of a product of the convergence error with a growing field is used. -/
theorem project_center (hPi : Integrable P μ) (hP : ∀ᵐ x ∂μ, |P x| ≤ 1)
    {φ : Ω → ℝ} (hm : Measurable[D.F] φ) (hb : ∀ x, |φ x| ≤ 1) :
    (∫ x, φ x * (m x - D.G.center x + p x * D.H.center x) ∂μ) =
      ∫ x, φ x * (m x - D.G.center x + P x * D.H.center x) ∂μ := by
  have hφ : AEStronglyMeasurable[D.F] φ μ := hm.aestronglyMeasurable
  have hφn : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1 := ae_of_all μ fun x => by simpa using hb x
  have hPn : ∀ᵐ x ∂μ, ‖P x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hP
  have hpn : ∀ᵐ x ∂μ, ‖p x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using D.p_bound hPi hP
  have hu := (D.m_int.sub D.G.center_int).bdd_mul (hφ.mono D.le) hφn
  have hv := D.H.center_int.bdd_mul (hφ.mono D.le) hφn
  have hp := hv.mul_bdd (D.p_meas.mono D.le) hpn
  have hQ := hv.mul_bdd hPi.aestronglyMeasurable hPn
  rw [split_test hu hp, split_test hu hQ]
  exact congrArg (_ + ·) (project_integral D.le (hφ.fun_mul D.H.center_meas) hPi hQ D.projection)

/-- Replace the exterior values by their centers and take the raw sign test. -/
theorem center_le (hPi : Integrable P μ) (hP : ∀ᵐ x ∂μ, |P x| ≤ 1)
    {b : ℝ} (htest : D.Weak b) :
    (∫ x, |m x - D.G.center x + p x * D.H.center x| ∂μ) ≤ b + D.centeringCost := by
  have hd := (D.m_meas.fun_sub D.G.center_meas).fun_add (D.p_meas.fun_mul D.H.center_meas)
  refine integral_abs_le_of_subfield_test hd ?_
  intro φ hm hb
  rw [D.project_center hPi hP hm hb]
  have hφ : AEStronglyMeasurable[mΩ] φ μ := (hm.mono D.le le_rfl).aestronglyMeasurable
  have hφn : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1 := ae_of_all μ fun x => by simpa using hb x
  have hPn : ∀ᵐ x ∂μ, ‖P x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hP
  have ha := ((D.m_int.sub D.G.center_int).add
    (D.H.center_int.bdd_mul hPi.aestronglyMeasurable hPn)).bdd_mul hφ hφn
  have he := ((D.m_int.sub D.G.exterior_int).add
    (D.H.exterior_int.bdd_mul hPi.aestronglyMeasurable hPn)).bdd_mul hφ hφn
  have hu := (D.G.exterior_int.sub D.G.center_int).abs.add
    (D.H.exterior_int.sub D.H.center_int).abs
  exact (test_change hb ha he hu
    (hP.mono fun x hx => residual_change hx _ _ _ _ _)).trans
    (add_le_add (htest φ hm hb) le_rfl)

theorem residual_integrable (hPi : Integrable P μ) (hP : ∀ᵐ x ∂μ, |P x| ≤ 1) :
    Integrable (fun x => |m x - g x + p x * h x|) μ := by
  have hpn : ∀ᵐ x ∂μ, ‖p x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using D.p_bound hPi hP
  exact ((D.m_int.sub D.G.circle_int).add
    (D.H.circle_int.bdd_mul (D.p_meas.mono D.le) hpn)).abs

/-- The second change of location, from centers to circle averages. -/
theorem residual_le (hPi : Integrable P μ) (hP : ∀ᵐ x ∂μ, |P x| ≤ 1)
    {b : ℝ} (htest : D.Weak b) :
    (∫ x, |m x - g x + p x * h x| ∂μ) ≤ b + D.locationCost := by
  have hp := D.p_bound hPi hP
  have hpn : ∀ᵐ x ∂μ, ‖p x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hp
  have ha := ((D.m_int.sub D.G.center_int).add
    (D.H.center_int.bdd_mul (D.p_meas.mono D.le) hpn)).abs
  have hu := (D.G.circle_int.sub D.G.center_int).abs.add
    (D.H.circle_int.sub D.H.center_int).abs
  rw [locationCost, ← add_assoc]
  refine le_trans ?_ (add_le_add (D.center_le hPi hP htest) (le_refl D.circleCost))
  refine (integral_mono_ae (D.residual_integrable hPi hP) (ha.add hu) ?_).trans_eq
    (integral_add ha hu)
  filter_upwards [hp] with x hx
  let a := m x - g x + p x * h x
  let b := m x - D.G.center x + p x * D.H.center x
  have htri := abs_add_le b (a - b)
  rw [add_sub_cancel] at htri
  exact htri.trans (add_le_add le_rfl (residual_change hx _ _ _ _ _))

end Level

end Transverse

open Transverse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Inputs from the marked construction at one fixed enlargement. The weak
tests concern the exterior values at the mark and the terminal slope `P`.
The location budget `L` includes both fields in (13). The energy bound `B`
in (12) may grow with the enlargement. -/
structure TransverseEstimate (μ : Measure Ω) (m g p h : ℕ → Ω → ℝ) (L : ℝ) where
  P : Ω → ℝ
  level : ∀ j, Level μ (m j) (g j) (p j) (h j) P
  correction : Correction μ p P
  meanSquare : Tendsto (fun j => ∫ x, (P x - p j x) ^ 2 ∂μ) atTop (𝓝 0)
  B : ℝ
  positive : 0 < B
  energy : ∀ᶠ J in atTop, block correction.fieldEnergy J ≤ B
  weak : ∀ᶠ j in atTop, (level j).Weak (correction.cost j)
  location : ∀ᶠ J in atTop, block (fun j => (level j).locationCost) J ≤ L

namespace TransverseEstimate

variable {μ : Measure Ω} [IsFiniteMeasure μ] {m g p h : ℕ → Ω → ℝ} {L : ℝ}
  (D : TransverseEstimate μ m g p h L)

theorem limit_integrable : Integrable D.P μ :=
  (integrable_const (1 : ℝ)).mono'
    (D.correction.labels.P_meas.mono D.correction.labels.base_le)
    (by simpa only [Real.norm_eq_abs] using D.correction.labels.P_bound)

theorem correction_tendsto : Tendsto (block D.correction.cost) atTop (𝓝 0) :=
  D.correction.tendsto_cost D.meanSquare D.positive D.energy

include D

theorem residual_integrable (j : ℕ) :
    Integrable (fun x => |m j x - g j x + p j x * h j x|) μ :=
  (D.level j).residual_integrable D.limit_integrable D.correction.labels.P_bound

theorem block_integral (J : ℕ) :
    (∫ x, (∑ j ∈ Finset.Ico J (2 * J), |m j x - g j x + p j x * h j x|) / (J : ℝ) ∂μ) =
      block (fun j => ∫ x, |m j x - g j x + p j x * h j x| ∂μ) J := by
  rw [integral_div, integral_finsetSum _ (f := fun j x => |m j x - g j x + p j x * h j x|)
    (fun j _ => D.residual_integrable j)]
  rfl

/-- Proposition 12 in eventual form. The surviving budget can be any
uniform bound on the two location changes, for example `C / √A`. -/
theorem eventually_le {c : ℝ} (hc : L < c) :
    ∀ᶠ J : ℕ in atTop,
      (∫ x, (∑ j ∈ Finset.Ico J (2 * J), |m j x - g j x + p j x * h j x|) / (J : ℝ) ∂μ) ≤ c := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp D.weak
  filter_upwards [D.location, D.correction_tendsto.eventually_lt_const (sub_pos.mpr hc),
    eventually_ge_atTop N] with J hl he hJ
  rw [D.block_integral]
  calc
    _ ≤ block (fun j => D.correction.cost j + (D.level j).locationCost) J :=
      block_mono fun j hj => (D.level j).residual_le D.limit_integrable
        D.correction.labels.P_bound (hN j (hJ.trans hj))
    _ = block D.correction.cost J + block (fun j => (D.level j).locationCost) J :=
      block_add _ _ _
    _ ≤ c := (add_le_add (le_refl _) hl).trans (le_sub_iff_add_le.mp he.le)

/-- The limsup statement (14), with expectations taken before averaging. -/
theorem limsup_le :
    limsup (fun J : ℕ =>
      (∑ j ∈ Finset.Ico J (2 * J), ∫ x, |m j x - g j x + p j x * h j x| ∂μ) / (J : ℝ))
      atTop ≤ L := by
  let e := fun j => ∫ x, |m j x - g j x + p j x * h j x| ∂μ
  have hev (c : ℝ) (hc : L < c) : ∀ᶠ J in atTop, block e J ≤ c := by
    filter_upwards [D.eventually_le hc] with J hJ
    exact (D.block_integral J).symm.le.trans hJ
  have hn : ∀ J, 0 ≤ block e J := block_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  exact (limsup_le_iff' (isCoboundedUnder_le_of_le atTop hn)
    (isBoundedUnder_of_eventually_le (hev (L + 1) (lt_add_one L)))).mpr hev

end TransverseEstimate

end Peres

/-! ## Finite histories and the rotation identity -/

namespace Peres.Transverse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {p : ℕ → Ω → ℝ} {P : Ω → ℝ}

/-- Integrate over the finite partition by terminal label and predecessors.
It suffices that the partition covers the marked measure almost surely. -/
private theorem integral_history_partition {ι η : Type*} {K : Finset ι} {I : ι → Finset η}
    {pick : Ω → ι} {prior : Ω → η}
    (hs : ∀ᵐ x ∂μ, pick x ∈ K ∧ prior x ∈ I (pick x))
    (hm : ∀ k i, MeasurableSet[mΩ] {x | pick x = k ∧ prior x = i})
    {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ k ∈ K, ∑ i ∈ I k, ∫ x in {x | pick x = k ∧ prior x = i}, f x ∂μ := by
  let atom (k : ι) (i : η) := {x | pick x = k ∧ prior x = i}
  let r (k : ι) (i : η) := (atom k i).indicator f
  have hr (k : ι) (i : η) : Integrable (r k i) μ := hf.indicator (hm k i)
  have hsum : f =ᵐ[μ] fun x => ∑ k ∈ K, ∑ i ∈ I k, r k i x := by
    filter_upwards [hs] with x hx
    rw [Finset.sum_eq_single_of_mem (pick x) hx.1]
    · rw [Finset.sum_eq_single_of_mem (prior x) hx.2]
      · exact (Set.indicator_of_mem (show x ∈ atom (pick x) (prior x) from ⟨rfl, rfl⟩) f).symm
      · intro i _ hi
        exact Set.indicator_of_notMem (show x ∉ atom (pick x) i from fun h => hi h.2.symm) f
    · intro k _ hk
      exact Finset.sum_eq_zero fun i _ =>
        Set.indicator_of_notMem (show x ∉ atom k i from fun h => hk h.1.symm) f
  rw [integral_congr_ae hsum, integral_finsetSum _ (f := fun k x => ∑ i ∈ I k, r k i x)
    (fun k _ => integrable_finsetSum _ fun i _ => hr k i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (f := r k) (fun i _ => hr k i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hm k i)

/-- A history is a terminal label and a choice of its predecessors. The
numerical backward probabilities sum to one separately at every label. -/
structure Histories (A : Labels μ p P) (j : ℕ) where
  ι : Type
  I : A.ι → Finset ι
  prior : Ω → ι
  β : A.ι → ι → ℝ
  nonneg : ∀ k ∈ A.K j, ∀ i ∈ I k, 0 ≤ β k i
  total : ∀ k ∈ A.K j, ∑ i ∈ I k, β k i = 1
  measurable : ∀ k i, MeasurableSet[mΩ] {x | A.pick j x = k ∧ prior x = i}

namespace Histories

variable {A : Labels μ p P} {j : ℕ} (H : Histories A j)

def atom (k : A.ι) (i : H.ι) : Set Ω := {x | A.pick j x = k ∧ H.prior x = i}

/-- Conditional history law before revealing labels. The same kernel is
used for each approximating measure and the marked limit measure. -/
structure Law (ρ : Measure Ω) : Prop where
  supported : ∀ᵐ x ∂ρ, A.pick j x ∈ A.K j ∧ H.prior x ∈ H.I (A.pick j x)
  conditional : ∀ k ∈ A.K j, ∀ i ∈ H.I k,
    (fun x => H.β k i * A.w j k x) =ᵐ[ρ]
      ρ[(H.atom k i).indicator (fun _ => (1 : ℝ)) | A.base]

def average (v : A.ι → H.ι → ℝ) : ℝ :=
  ∑ k ∈ A.K j, ∑ i ∈ H.I k, H.β k i * v k i

theorem average_sub (u v : A.ι → H.ι → ℝ) :
    H.average u - H.average v = H.average (fun k i => u k i - v k i) := by
  simp only [average, mul_sub, Finset.sum_sub_distrib]

theorem abs_average_le {v : A.ι → H.ι → ℝ} {b : A.ι → ℝ}
    (hv : ∀ k ∈ A.K j, ∀ i ∈ H.I k, |v k i| ≤ b k) :
    |H.average v| ≤ ∑ k ∈ A.K j, b k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  calc
    _ ≤ ∑ i ∈ H.I k, |H.β k i * v k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ H.I k, H.β k i * b k := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_nonneg (H.nonneg k hk i hi)]
      exact mul_le_mul_of_nonneg_left (hv k hk i hi) (H.nonneg k hk i hi)
    _ = b k := by rw [← Finset.sum_mul, H.total k hk, one_mul]

theorem tendsto_average {u : ℕ → A.ι → H.ι → ℝ} {v : A.ι → H.ι → ℝ}
    (h : ∀ k ∈ A.K j, ∀ i ∈ H.I k, Tendsto (fun n => u n k i) atTop (𝓝 (v k i))) :
    Tendsto (fun n => H.average (u n)) atTop (𝓝 (H.average v)) :=
  tendsto_finsetSum _ fun k hk =>
    tendsto_finsetSum _ fun i hi => (h k hk i hi).const_mul (H.β k i)

variable {ρ : Measure Ω} [IsFiniteMeasure ρ]

private theorem atom_integral (hl : H.Law ρ) {k : A.ι} (hk : k ∈ A.K j)
    {i : H.ι} (hi : i ∈ H.I k) {f Y Q : Ω → ℝ}
    (hf : Integrable f ρ) (hY : AEStronglyMeasurable[A.base] Y ρ)
    (hQ : AEStronglyMeasurable[A.base] Q ρ)
    (he : ∀ᵐ x ∂ρ, x ∈ H.atom k i → f x = Y x * Q x) :
    (∫ x in H.atom k i, f x ∂ρ) =
      H.β k i * ∫ x, Y x * A.w j k x * Q x ∂ρ := by
  have hS : MeasurableSet (H.atom k i) := H.measurable k i
  rw [← integral_indicator hS]
  let u := (H.atom k i).indicator (fun _ => (1 : ℝ))
  have heq : (H.atom k i).indicator f =ᵐ[ρ] (Y * Q) * u := by
    filter_upwards [he] with x hx
    by_cases hs : x ∈ H.atom k i
    · simp [u, hs, hx hs]
    · simp [u, hs]
  have hiu : Integrable u ρ := (integrable_const (1 : ℝ)).indicator hS
  have hip := (hf.indicator hS).congr heq
  have hproj := project_integral A.base_le (hY.mul hQ) hiu hip (hl.conditional k hk i hi)
  refine (integral_congr_ae heq).trans (hproj.symm.trans ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all ρ fun x => ?_)
  simp only [Pi.mul_apply]
  ring

/-- Finite disintegration of a raw test. Only the product on the selected
atom has to be integrable, so no off-atom extension of its integral is used. -/
theorem disintegrate (hl : H.Law ρ) {f : Ω → ℝ}
    {Y : A.ι → H.ι → Ω → ℝ} {Q : A.ι → Ω → ℝ}
    (hf : Integrable f ρ)
    (hY : ∀ k ∈ A.K j, ∀ i ∈ H.I k, AEStronglyMeasurable[A.base] (Y k i) ρ)
    (hQ : ∀ k ∈ A.K j, AEStronglyMeasurable[A.base] (Q k) ρ)
    (he : ∀ᵐ x ∂ρ, f x = Y (A.pick j x) (H.prior x) x * Q (A.pick j x) x) :
    (∫ x, f x ∂ρ) =
      H.average (fun k i => ∫ x, Y k i x * A.w j k x * Q k x ∂ρ) := by
  rw [integral_history_partition hl.supported H.measurable hf]
  refine Finset.sum_congr rfl fun k hk => ?_
  refine Finset.sum_congr rfl fun i hi => H.atom_integral hl hk hi hf (hY k hk i hi) (hQ k hk) ?_
  filter_upwards [he] with x hx hs
  rwa [hs.1, hs.2] at hx

end Histories

section Bounds

variable [IsFiniteMeasure μ]

/-- Integrability on one selected label yields integrability against its
conditional weight, including when that weight has zeros. -/
theorem Labels.weighted_integrable (A : Labels μ p P) {j : ℕ} {k : A.ι}
    {v : Ω → ℝ} {Q : A.ι → Ω → ℝ}
    (hv : Integrable v μ) (hQ : AEStronglyMeasurable[A.base] (Q k) μ)
    (he : ∀ᵐ x ∂μ, v x = Q (A.pick j x) x) :
    Integrable (fun x => A.w j k x * Q k x) μ := by
  let s := {x | A.pick j x = k}
  let u := s.indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet s := A.label_meas j k
  have heq : s.indicator v =ᵐ[μ] Q k * u := by
    filter_upwards [he] with x hx
    by_cases hxk : A.pick j x = k <;> simp [u, s, hxk, hx]
  have hi := (hv.indicator hs).congr heq
  have hu : Integrable u μ := (integrable_const (1 : ℝ)).indicator hs
  have hp := condExp_mul_of_aestronglyMeasurable_left hQ hi hu
  refine integrable_condExp.congr (hp.trans ?_)
  filter_upwards [A.law j k] with x hx
  simp only [Pi.mul_apply, hx]
  exact mul_comm _ _

namespace Correction

variable (D : Correction μ p P) (j : ℕ) (k : D.labels.ι)

def coarseSlope : Ω → ℝ := D.labels.d (j - D.lag) (D.coarse j k)

def normBound (x : Ω) : ℝ := |D.Rh j k x| + |D.Rg j k x|

def productBound (x : Ω) : ℝ := |D.slopeError j k x| * D.normBound j k x

def rotatedError (Y R : Ω → ℝ) (x : Ω) : ℝ :=
  Y x * (D.slopeError j k x / (1 + D.coarseSlope j k x ^ 2) * R x)

omit [IsFiniteMeasure μ] in
theorem rotatedError_le {Y R : Ω → ℝ} (hY : ∀ x, |Y x| ≤ 1)
    (hR : ∀ᵐ x ∂μ, |R x| ≤ (D.disk j k).indicator (D.normBound j k) x) :
    ∀ᵐ x ∂μ, ‖D.rotatedError j k Y R x‖ ≤ (D.disk j k).indicator (D.productBound j k) x := by
  filter_upwards [hR] with x hx
  rw [rotatedError, Real.norm_eq_abs, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hY x)).trans ?_
  rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 + D.coarseSlope j k x ^ 2)]
  have hd : 1 ≤ 1 + D.coarseSlope j k x ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hd) (abs_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_eq
    (Set.indicator_mul_right (D.disk j k) (fun x => |D.slopeError j k x|) (D.normBound j k)).symm

omit [IsFiniteMeasure μ] in
theorem rotatedError_meas {Y R : Ω → ℝ} (hY : AEStronglyMeasurable Y μ)
    (hR : AEStronglyMeasurable R μ) : AEStronglyMeasurable (D.rotatedError j k Y R) μ := by
  have hd : AEMeasurable (D.coarseSlope j k) μ :=
    ((D.labels.d_meas _ _).mono D.labels.base_le).aemeasurable
  have hP := (D.labels.P_meas.mono D.labels.base_le).aemeasurable
  have h := hP.sub hd
  apply AEMeasurable.aestronglyMeasurable
  exact hY.aemeasurable.mul ((h.div (aemeasurable_const.add (hd.pow_const 2))).mul hR.aemeasurable)

theorem productBound_integrable
    (hr : AEStronglyMeasurable (D.normBound j k) (μ.restrict (D.disk j k)))
    (he : IntegrableOn (fun x => D.Rh j k x ^ 2 + D.Rg j k x ^ 2) (D.disk j k) μ) :
    IntegrableOn (D.productBound j k) (D.disk j k) μ := by
  have hs : AEStronglyMeasurable (D.slopeError j k) μ :=
    (D.labels.P_meas.fun_sub (D.labels.d_meas _ _)).mono D.labels.base_le
  have ha : Integrable (fun x => D.slopeError j k x ^ 2) (μ.restrict (D.disk j k)) :=
    (D.labels.sqError_integrable _ _).restrict
  have hm : AEStronglyMeasurable (fun x => |D.slopeError j k x|) μ := by
    simpa only [Real.norm_eq_abs] using hs.norm
  refine (ha.add he).mono' (hm.restrict.fun_mul hr) ?_
  refine ae_of_all _ fun x => ?_
  change ‖|D.slopeError j k x| * (|D.Rh j k x| + |D.Rg j k x|)‖ ≤
    D.slopeError j k x ^ 2 + (D.Rh j k x ^ 2 + D.Rg j k x ^ 2)
  rw [Real.norm_of_nonneg (by positivity)]
  linarith only [scaled_sq (1/2) (D.slopeError j k x) (D.Rh j k x) (D.Rg j k x),
    sq_nonneg (D.Rh j k x), sq_nonneg (D.Rg j k x)]

omit [IsFiniteMeasure μ] in
/-- The exterior part of one rotation and its full-disk correction. -/
theorem test_error_le {Y G H R : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) (hb : ∀ x, |Y x| ≤ 1)
    (hR : AEStronglyMeasurable R μ)
    (hcontrol : ∀ᵐ x ∂μ, |R x| ≤ (D.disk j k).indicator (D.normBound j k) x)
    (hint : IntegrableOn (D.productBound j k) (D.disk j k) μ)
    (hbase : Integrable (fun x => Y x * D.labels.w j k x * (G x - P x * H x)) μ) :
    |(∫ x, Rotation.test (Y x) (D.labels.w j k x) (P x)
      (D.coarseSlope j k x) (H x) (G x) (R x) ∂μ) -
      (∫ x, Y x * D.labels.w j k x * (G x - P x * H x) ∂μ)| ≤
        ∫ x in D.disk j k, D.productBound j k x ∂μ := by
  have hi := hint.integrable_indicator (D.disk_meas j k)
  have hle := D.rotatedError_le j k hb hcontrol
  have he := hi.mono' (D.rotatedError_meas j k hY hR) hle
  have heq : (fun x => Rotation.test (Y x) (D.labels.w j k x) (P x)
      (D.coarseSlope j k x) (H x) (G x) (R x)) =
      fun x => Y x * D.labels.w j k x * (G x - P x * H x) + D.rotatedError j k Y R x := by
    funext x
    unfold Rotation.test rotatedError slopeError coarseSlope
    ring
  rw [heq, integral_add hbase he, add_sub_cancel_left, ← Real.norm_eq_abs,
    ← integral_indicator (D.disk_meas j k)]
  exact norm_integral_le_of_norm_le hi hle

end Correction
end Bounds

variable {m g h : Ω → ℝ}

/-- The label extension at one level, together with exterior evaluations at
each possible final label. The two fine correction evaluations are extended
by zero outside their disk. None of these fields depends on the raw test. -/
structure HistoryExpansion (D : Correction μ p P) (j : ℕ) (E : Level μ m g (p j) h P)
    (ν : ℕ → Measure Ω) (M : ℕ → Ω → ℝ) where
  paths : Histories D.labels j
  markedLaw : paths.Law μ
  prelaw : ∀ n, paths.Law (ν n)
  finite : ∀ n, IsFiniteMeasure (ν n)
  M_meas : ∀ n, AEStronglyMeasurable[D.labels.base] (M n) (ν n)
  M_int : ∀ n, Integrable (M n) (ν n)
  G : D.labels.ι → Ω → ℝ
  H : D.labels.ι → Ω → ℝ
  G_meas : ∀ k ∈ D.labels.K j, AEStronglyMeasurable[D.labels.base] (G k) μ
  H_meas : ∀ k ∈ D.labels.K j, AEStronglyMeasurable[D.labels.base] (H k) μ
  G_eq : ∀ᵐ x ∂μ, E.G.exterior x = G (D.labels.pick j x) x
  H_eq : ∀ᵐ x ∂μ, E.H.exterior x = H (D.labels.pick j x) x
  rG : D.labels.ι → Ω → ℝ
  rH : D.labels.ι → Ω → ℝ
  rG_meas : ∀ k ∈ D.labels.K j, AEStronglyMeasurable (rG k) μ
  rH_meas : ∀ k ∈ D.labels.K j, AEStronglyMeasurable (rH k) μ
  rG_bound : ∀ k ∈ D.labels.K j, ∀ᵐ x ∂μ,
    |rG k x| ≤ (D.disk j k).indicator (fun x => |D.Rg j k x|) x
  rH_bound : ∀ k ∈ D.labels.K j, ∀ᵐ x ∂μ,
    |rH k x| ≤ (D.disk j k).indicator (fun x => |D.Rh j k x|) x
  norm_meas : ∀ k ∈ D.labels.K j,
    AEStronglyMeasurable (D.normBound j k) (μ.restrict (D.disk j k))

namespace HistoryExpansion

variable {D : Correction μ p P} {j : ℕ} {E : Level μ m g (p j) h P}
  {ν : ℕ → Measure Ω} {M : ℕ → Ω → ℝ} (A : HistoryExpansion D j E ν M)

def exterior (k : D.labels.ι) (x : Ω) : ℝ := A.G k x - P x * A.H k x

def R (k : D.labels.ι) (x : Ω) : ℝ := A.rH k x + D.coarseSlope j k x * A.rG k x

theorem exterior_meas (k : D.labels.ι) (hk : k ∈ D.labels.K j) :
    AEStronglyMeasurable[D.labels.base] (A.exterior k) μ :=
  (A.G_meas k hk).fun_sub (D.labels.P_meas.fun_mul (A.H_meas k hk))

theorem exterior_eq :
    ∀ᵐ x ∂μ, E.G.exterior x - P x * E.H.exterior x = A.exterior (D.labels.pick j x) x := by
  filter_upwards [A.G_eq, A.H_eq] with x hx hy
  rw [hx, hy, exterior]

theorem R_meas (k : D.labels.ι) (hk : k ∈ D.labels.K j) :
    AEStronglyMeasurable (A.R k) μ :=
  (A.rH_meas k hk).fun_add
    (((D.labels.d_meas _ _).mono D.labels.base_le).fun_mul (A.rG_meas k hk))

theorem R_bound (k : D.labels.ι) (hk : k ∈ D.labels.K j) :
    ∀ᵐ x ∂μ, |A.R k x| ≤ (D.disk j k).indicator (D.normBound j k) x := by
  filter_upwards [A.rH_bound k hk, A.rG_bound k hk] with x hH hG
  unfold R
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hd : |D.coarseSlope j k x| ≤ 1 := D.labels.d_bound _ _ _
  refine (add_le_add hH ((mul_le_of_le_one_left (abs_nonneg _) hd).trans hG)).trans ?_
  by_cases hx : x ∈ D.disk j k <;> simp [hx, Correction.normBound]

/-- A bounded raw test represented on each history. The last field is the
fixed-disk limit supplied by `Rotation.weak_identity`. The test on the same
history is used under all the approximating measures and the marked law. -/
structure Lift (φ : Ω → ℝ) where
  Y : D.labels.ι → A.paths.ι → Ω → ℝ
  bounded : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k, ∀ x, |Y k i x| ≤ 1
  measurable : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k,
    StronglyMeasurable[D.labels.base] (Y k i)
  marked : ∀ᵐ x ∂μ, φ x = Y (D.labels.pick j x) (A.paths.prior x) x
  approx : ∀ n, ∀ᵐ x ∂ν n, φ x = Y (D.labels.pick j x) (A.paths.prior x) x
  rotation : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k,
    Tendsto (fun n => ∫ x, Y k i x * D.labels.w j k x * M n x ∂ν n) atTop
      (𝓝 (∫ x, Rotation.test (Y k i x) (D.labels.w j k x) (P x)
        (D.coarseSlope j k x) (A.H k x) (A.G k x) (A.R k x) ∂μ))

include D in
theorem exterior_int :
    Integrable (fun x => E.G.exterior x - P x * E.H.exterior x) μ := by
  have hn : ∀ᵐ x ∂μ, ‖P x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using D.labels.P_bound
  exact E.G.exterior_int.sub (E.H.exterior_int.bdd_mul (D.labels.P_meas.mono D.labels.base_le) hn)

namespace Lift

variable {A} {φ : Ω → ℝ} (T : A.Lift φ)

def approxValue (n : ℕ) (k : D.labels.ι) (i : A.paths.ι) : ℝ :=
  ∫ x, T.Y k i x * D.labels.w j k x * M n x ∂ν n

def rotated (k : D.labels.ι) (i : A.paths.ι) : ℝ :=
  ∫ x, Rotation.test (T.Y k i x) (D.labels.w j k x) (P x)
    (D.coarseSlope j k x) (A.H k x) (A.G k x) (A.R k x) ∂μ

def principal (k : D.labels.ι) (i : A.paths.ι) : ℝ :=
  ∫ x, T.Y k i x * D.labels.w j k x * A.exterior k x ∂μ

theorem approx_integral (hm : Measurable[E.F] φ) (hb : ∀ x, |φ x| ≤ 1) (n : ℕ) :
    (∫ x, φ x * M n x ∂ν n) = A.paths.average (T.approxValue n) := by
  let _ := A.finite n
  have hi := (A.M_int n).bdd_mul (hm.mono E.le le_rfl).aestronglyMeasurable
    (ae_of_all (ν n) fun x => by simpa only [Real.norm_eq_abs] using hb x)
  refine A.paths.disintegrate (A.prelaw n) (Y := T.Y) (Q := fun _ => M n) hi
    (fun k hk i hi => (T.measurable k hk i hi).aestronglyMeasurable)
    (fun _ _ => A.M_meas n) ?_
  filter_upwards [T.approx n] with x hx
  exact congrArg (· * M n x) hx

/-- Uniqueness of limits identifies the tested martingale with the sum
of all rotated expressions at this single, fixed resolution. -/
theorem density_integral (hm : Measurable[E.F] φ) (hb : ∀ x, |φ x| ≤ 1)
    (hd : Tendsto (fun n => ∫ x, φ x * M n x ∂ν n) atTop (𝓝 (∫ x, φ x * m x ∂μ))) :
    (∫ x, φ x * m x ∂μ) = A.paths.average T.rotated := by
  have hr := A.paths.tendsto_average (u := T.approxValue) (v := T.rotated) T.rotation
  exact tendsto_nhds_unique hd
    (hr.congr' (Eventually.of_forall fun n => (T.approx_integral hm hb n).symm))

variable [IsFiniteMeasure μ]

theorem principal_integral (hm : Measurable[E.F] φ) (hb : ∀ x, |φ x| ≤ 1) :
    (∫ x, φ x * (E.G.exterior x - P x * E.H.exterior x) ∂μ) =
      A.paths.average T.principal := by
  have hi := (exterior_int (D := D) (E := E)).bdd_mul (hm.mono E.le le_rfl).aestronglyMeasurable
    (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  refine A.paths.disintegrate A.markedLaw (Y := T.Y) (Q := A.exterior) hi
    (fun k hk i hi => (T.measurable k hk i hi).aestronglyMeasurable) A.exterior_meas ?_
  filter_upwards [T.marked, A.exterior_eq] with x hx hy
  exact congrArg₂ (· * ·) hx hy

theorem rotated_sub_principal_le {k : D.labels.ι} (hk : k ∈ D.labels.K j)
    {i : A.paths.ι} (hi : i ∈ A.paths.I k)
    (he : IntegrableOn (fun x => D.Rh j k x ^ 2 + D.Rg j k x ^ 2) (D.disk j k) μ) :
    |T.rotated k i - T.principal k i| ≤ ∫ x in D.disk j k, D.productBound j k x ∂μ := by
  have hY := ((T.measurable k hk i hi).mono D.labels.base_le).aestronglyMeasurable (μ := μ)
  have hb := T.bounded k hk i hi
  have hn : ∀ᵐ x ∂μ, ‖T.Y k i x‖ ≤ 1 := ae_of_all _ fun x => by simpa using hb x
  have hw := D.labels.weighted_integrable (exterior_int (D := D) (E := E))
    (A.exterior_meas k hk) A.exterior_eq
  have hint := D.productBound_integrable j k (A.norm_meas k hk) he
  refine D.test_error_le j k (G := A.G k) (H := A.H k) hY hb (A.R_meas k hk)
    (A.R_bound k hk) hint ?_
  simpa only [exterior, mul_assoc] using hw.bdd_mul hY hn

end Lift

/-- Sum the fixed-disk identities over histories. For a fixed fine label
the absolute correction is independent of its predecessors, whose backward
probabilities sum to one. -/
theorem weak [IsFiniteMeasure μ]
    (he : ∀ k ∈ D.labels.K j,
      IntegrableOn (fun x => D.Rh j k x ^ 2 + D.Rg j k x ^ 2) (D.disk j k) μ)
    (hd : ∀ φ : Ω → ℝ, Measurable[E.F] φ → (∀ x, |φ x| ≤ 1) →
      Tendsto (fun n => ∫ x, φ x * M n x ∂ν n) atTop (𝓝 (∫ x, φ x * m x ∂μ)))
    (hlift : ∀ φ : Ω → ℝ, Measurable[E.F] φ → (∀ x, |φ x| ≤ 1) → Nonempty (A.Lift φ)) :
    E.Weak (D.cost j) := by
  intro φ hm hb
  obtain ⟨T⟩ := hlift φ hm hb
  have hφ := (hm.mono E.le le_rfl).aestronglyMeasurable (μ := μ)
  have hn : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1 := ae_of_all _ fun x => by simpa using hb x
  have hi := E.m_int.bdd_mul hφ hn
  have hv := (exterior_int (D := D) (E := E)).bdd_mul hφ hn
  have heq : (∫ x, φ x * (m x - E.G.exterior x + P x * E.H.exterior x) ∂μ) =
      (∫ x, φ x * m x ∂μ) - ∫ x, φ x * (E.G.exterior x - P x * E.H.exterior x) ∂μ := by
    rw [← integral_sub hi hv]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp
    ring
  rw [heq, T.density_integral hm hb (hd φ hm hb), T.principal_integral hm hb,
    A.paths.average_sub]
  exact A.paths.abs_average_le (b := fun k => ∫ x in D.disk j k, D.productBound j k x ∂μ)
    (fun k hk _ hi => T.rotated_sub_principal_le hk hi (he k hk))

end HistoryExpansion

end Peres.Transverse

namespace Peres.TransverseEstimate

open Transverse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {m g p h : ℕ → Ω → ℝ} {P : Ω → ℝ} {L B : ℝ}

/-- Build the estimate starting at individual rotation limits, the raw
martingale test limit, the slope convergence and the two moment estimates. -/
def ofRotations (E : ∀ j, Level μ (m j) (g j) (p j) (h j) P)
    (D : Correction μ p P) {ν : ℕ → Measure Ω} {M : ℕ → Ω → ℝ}
    (hp : Tendsto (fun j => ∫ x, (P x - p j x) ^ 2 ∂μ) atTop (𝓝 0))
    (hB : 0 < B) (hR : ∀ᶠ J in atTop, block D.fieldEnergy J ≤ B)
    (hl : ∀ᶠ J in atTop, block (fun j => (E j).locationCost) J ≤ L)
    (hd : ∀ᶠ j in atTop, ∀ φ : Ω → ℝ, Measurable[(E j).F] φ → (∀ x, |φ x| ≤ 1) →
      Tendsto (fun n => ∫ x, φ x * M n x ∂ν n) atTop (𝓝 (∫ x, φ x * m j x ∂μ)))
    (hr : ∀ᶠ j in atTop, ∃ A : HistoryExpansion D j (E j) ν M,
      ∀ φ : Ω → ℝ, Measurable[(E j).F] φ → (∀ x, |φ x| ≤ 1) → Nonempty (A.Lift φ)) :
    TransverseEstimate μ m g p h L where
  P := P
  level := E
  correction := D
  meanSquare := hp
  B := B
  positive := hB
  energy := hR
  weak := by
    filter_upwards [D.square_integrable, hd, hr] with j he hm hj
    obtain ⟨A, ha⟩ := hj
    exact A.weak he hm ha
  location := hl

end Peres.TransverseEstimate

/-! ## Raw versions of rotation tests -/

namespace Peres.Transverse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {p : ℕ → Ω → ℝ} {P : Ω → ℝ}

/-- On the atom `a`, every raw observation has a section in `G`. -/
def RawSections (F G : MeasurableSpace Ω) (a : Set Ω) : Prop :=
  ∀ s : Set Ω, MeasurableSet[F] s → ∃ t : Set Ω, MeasurableSet[G] t ∧
    ∀ x ∈ a, (x ∈ s ↔ x ∈ t)

/-- It suffices to check the generators of the raw observation σ-field. -/
theorem RawSections.of_generators {F G : MeasurableSpace Ω} {a : Set Ω}
    {C : Set (Set Ω)} (hF : F ≤ MeasurableSpace.generateFrom C)
    (hc : ∀ s ∈ C, ∃ t : Set Ω, MeasurableSet[G] t ∧ ∀ x ∈ a, (x ∈ s ↔ x ∈ t)) :
    RawSections F G a := by
  let v : a → Ω := Subtype.val
  have hl : F ≤ (G.comap v).map v := by
    refine hF.trans (MeasurableSpace.generateFrom_le fun s hs => ?_)
    obtain ⟨t, ht, he⟩ := hc s hs
    refine ⟨t, ht, ?_⟩
    ext x
    exact (he x x.property).symm
  intro s hs
  obtain ⟨t, ht, he⟩ := hl s hs
  refine ⟨t, ht, fun x hx => ?_⟩
  exact (Set.ext_iff.mp he ⟨x, hx⟩).symm

/-- Doob–Dynkin on the restricted raw σ-field, followed by clipping. This
gives pointwise equality on the atom, even when a later measure changes. -/
theorem RawSections.bounded_test {F G : MeasurableSpace Ω} {a : Set Ω}
    (hs : RawSections F G a) {φ : Ω → ℝ} (hm : Measurable[F] φ)
    (hb : ∀ x, |φ x| ≤ 1) :
    ∃ Y : Ω → ℝ, StronglyMeasurable[G] Y ∧ (∀ x, |Y x| ≤ 1) ∧ Set.EqOn φ Y a := by
  let v : a → Ω := Subtype.val
  have hf : Measurable[G.comap v] (φ ∘ v) := by
    intro s h
    obtain ⟨t, ht, he⟩ := hs _ (hm h)
    refine ⟨t, ht, ?_⟩
    ext x
    exact (he x x.property).symm
  obtain ⟨Y, hY, hy⟩ := hf.stronglyMeasurable.exists_eq_measurable_comp
  refine ⟨fun x => max (-1) (min 1 (Y x)), ?_, ?_, ?_⟩
  · exact (measurable_const.max (measurable_const.min hY.measurable)).stronglyMeasurable
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · intro x hx
    have he : φ x = Y x := congrFun hy ⟨x, hx⟩
    have hv := abs_le.mp (hb x)
    exact (show φ x = max (-1) (min 1 (Y x)) by
      rw [← he, min_eq_right hv.2, max_eq_right hv.1])

namespace HistoryExpansion

variable {D : Correction μ p P} {j : ℕ} {m g h : Ω → ℝ} {E : Level μ m g (p j) h P}
  {ν : ℕ → Measure Ω} {M : ℕ → Ω → ℝ} (A : HistoryExpansion D j E ν M)

/-- Fixed-history inputs of the rotation theorem. The convergence of the
test involving the unprojected mark concerns the exterior and correction
values alone. The selected transverse variable occurs only in the finite
mesh approximation, where stationarity is available. -/
structure RotationInput (k : D.labels.ι) (Y q : Ω → ℝ) (F : MeasurableSpace Ω) where
  smoothing : Rotation.Approximation ν Y (D.labels.w j k) q (D.coarseSlope j k)
    (A.H k) (A.G k) (A.R k) M
  known : StronglyMeasurable[F] (fun x => Rotation.coefficient (Y x)
    (D.labels.w j k x) (D.coarseSlope j k x) (A.H k x) (A.R k x))
  intercept_int : Integrable (fun x => Rotation.intercept (Y x)
    (D.labels.w j k x) (D.coarseSlope j k x) (A.G k x) (A.R k x)) μ
  linear_int : Integrable (fun x => Rotation.coefficient (Y x)
    (D.labels.w j k x) (D.coarseSlope j k x) (A.H k x) (A.R k x) * q x) μ
  test_int : ∀ n, Integrable (fun x => Rotation.test (Y x) (D.labels.w j k x)
    (q x) (D.coarseSlope j k x) (A.H k x) (A.G k x) (A.R k x)) (ν n)
  limit_test : Tendsto (fun n => ∫ x, Rotation.test (Y x) (D.labels.w j k x)
      (q x) (D.coarseSlope j k x) (A.H k x) (A.G k x) (A.R k x) ∂ν n) atTop
    (𝓝 (∫ x, Rotation.test (Y x) (D.labels.w j k x) (q x) (D.coarseSlope j k x)
      (A.H k x) (A.G k x) (A.R k x) ∂μ))

/-- Construct all the history rotation limits by applying the marked
rotation theorem separately to each fixed history. -/
def Lift.ofApproximation {φ q : Ω → ℝ} {F : MeasurableSpace Ω}
    (hF : F ≤ mΩ) (hp : P =ᵐ[μ] μ[q | F]) (hq : Integrable q μ)
    (Y : D.labels.ι → A.paths.ι → Ω → ℝ)
    (hb : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k, ∀ x, |Y k i x| ≤ 1)
    (hm : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k,
      StronglyMeasurable[D.labels.base] (Y k i))
    (he : ∀ᵐ x ∂μ, φ x = Y (D.labels.pick j x) (A.paths.prior x) x)
    (hen : ∀ n, ∀ᵐ x ∂ν n, φ x = Y (D.labels.pick j x) (A.paths.prior x) x)
    (ht : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k, A.RotationInput k (Y k i) q F) :
    A.Lift φ where
  Y := Y
  bounded := hb
  measurable := hm
  marked := he
  approx := hen
  rotation := by
    intro k hk i hi
    let t := ht k hk i hi
    exact Rotation.weak_identity t.smoothing hF hp hq t.known t.intercept_int t.linear_int
      t.test_int t.limit_test

/-- Check the rotation assumptions only on bounded tests of the appropriate
exterior. A single family of raw versions works for both the approximating
laws and the limit, without any common absolute continuity requirement. -/
theorem lift_of_raw_sections {q : Ω → ℝ} {F : MeasurableSpace Ω}
    (hF : F ≤ mΩ) (hp : P =ᵐ[μ] μ[q | F]) (hq : Integrable q μ)
    {G : D.labels.ι → MeasurableSpace Ω} (hG : ∀ k, G k ≤ D.labels.base)
    (hs : ∀ k ∈ D.labels.K j, ∀ i ∈ A.paths.I k, RawSections E.F (G k) (A.paths.atom k i))
    (hr : ∀ k ∈ D.labels.K j, ∀ Y : Ω → ℝ, StronglyMeasurable[G k] Y →
      (∀ x, |Y x| ≤ 1) → Nonempty (A.RotationInput k Y q F))
    (φ : Ω → ℝ) (hm : Measurable[E.F] φ) (hb : ∀ x, |φ x| ≤ 1) :
    Nonempty (A.Lift φ) := by
  classical
  have ex (k : D.labels.ι) (i : A.paths.ι) :
      ∃ Y : Ω → ℝ, StronglyMeasurable[G k] Y ∧ (∀ x, |Y x| ≤ 1) ∧
        (k ∈ D.labels.K j → i ∈ A.paths.I k → Set.EqOn φ Y (A.paths.atom k i)) := by
    by_cases h : k ∈ D.labels.K j ∧ i ∈ A.paths.I k
    · obtain ⟨Y, hy, hbound, he⟩ := (hs k h.1 i h.2).bounded_test hm hb
      exact ⟨Y, hy, hbound, fun _ _ => he⟩
    · exact ⟨fun _ => 0, stronglyMeasurable_const, fun _ => by simp,
        fun hk hi => (h ⟨hk, hi⟩).elim⟩
  choose Y hY hbound he using ex
  have match_test (ρ : @Measure Ω mΩ) (hl : A.paths.Law ρ) :
      ∀ᵐ x ∂ρ, φ x = Y (D.labels.pick j x) (A.paths.prior x) x := by
    filter_upwards [hl.supported] with x hx
    exact he _ _ hx.1 hx.2 ⟨rfl, rfl⟩
  exact ⟨Lift.ofApproximation A hF hp hq Y (fun k _ i _ => hbound k i)
    (fun k _ i _ => (hY k i).mono (hG k)) (match_test μ A.markedLaw)
    (fun n => match_test _ (A.prelaw n))
    (fun k hk i _ => Classical.choice (hr k hk (Y k i) (hY k i) (hbound k i)))⟩

end HistoryExpansion

/-! ## Eliminating the backward history from the slope -/

variable {ι : Type}

/-- The raw information at one level. On a fixed history every event of
`F` has a section in the current exterior σ-field `G k`. Conversely, the
exterior on the selected label is visible in `F`. The label and full history
laws are specified before the label randomization, conditionally on `base`. -/
structure LabelSections (μ : Measure Ω) (F base : MeasurableSpace Ω)
    (K : Finset ι) (pick : Ω → ι) (w : ι → Ω → ℝ) where
  F_le : F ≤ mΩ
  base_le : base ≤ mΩ
  G : ι → MeasurableSpace Ω
  exterior_le : ∀ k, G k ≤ base
  visible : ∀ k, ∀ s : Set Ω, MeasurableSet[G k] s →
    MeasurableSet[F] ({x | pick x = k} ∩ s)
  η : Type
  I : ι → Finset η
  prior : Ω → η
  β : ι → η → ℝ
  nonneg : ∀ k ∈ K, ∀ i ∈ I k, 0 ≤ β k i
  total : ∀ k ∈ K, ∑ i ∈ I k, β k i = 1
  supported : ∀ᵐ x ∂μ, pick x ∈ K ∧ prior x ∈ I (pick x)
  atom_meas : ∀ k i, MeasurableSet[mΩ] {x | pick x = k ∧ prior x = i}
  sections : ∀ s : Set Ω, MeasurableSet[F] s → ∀ k ∈ K, ∀ i ∈ I k,
    ∃ t : Set Ω, MeasurableSet[G k] t ∧
      ∀ x, pick x = k → prior x = i → (x ∈ s ↔ x ∈ t)
  w_nonneg : ∀ k x, 0 ≤ w k x
  label_law : ∀ k, w k =ᵐ[μ] μ[({x | pick x = k} : Set Ω).indicator (fun _ => (1 : ℝ)) | base]
  history_law : ∀ k ∈ K, ∀ i ∈ I k,
    (fun x => β k i * w k x) =ᵐ[μ]
      μ[({x | pick x = k ∧ prior x = i} : Set Ω).indicator (fun _ => (1 : ℝ)) | base]

namespace LabelSections

variable {F base : MeasurableSpace Ω} {K : Finset ι} {pick : Ω → ι} {w : ι → Ω → ℝ}
  (S : LabelSections μ F base K pick w)

def atom (k : ι) (i : S.η) : Set Ω := {x | pick x = k ∧ S.prior x = i}

omit [IsFiniteMeasure μ] in
include S in
theorem label_meas (k : ι) : MeasurableSet[F] {x | pick x = k} := by
  simpa only [Set.inter_univ] using S.visible k Set.univ MeasurableSet.univ

omit [IsFiniteMeasure μ] in
theorem measurable_indicator {k : ι} {d : Ω → ℝ} (hd : Measurable[S.G k] d) :
    Measurable[F] (({x | pick x = k} : Set Ω).indicator d) := by
  intro t ht
  have hv := S.visible k _ (hd ht)
  by_cases hz : (0 : ℝ) ∈ t
  · have h : ({x | pick x = k} : Set Ω).indicator d ⁻¹' t =
        ({x | pick x = k} ∩ d ⁻¹' t) ∪ {x | pick x = k}ᶜ := by
      ext x
      by_cases hx : pick x = k <;> simp [Set.indicator, hx, hz]
    rw [h]
    exact hv.union (S.label_meas k).compl
  · have h : ({x | pick x = k} : Set Ω).indicator d ⁻¹' t = {x | pick x = k} ∩ d ⁻¹' t := by
      ext x
      by_cases hx : pick x = k <;> simp [Set.indicator, hx, hz]
    rw [h]
    exact hv

private theorem weighted_event (hb : base ≤ mΩ) {t : Set Ω} (ht : MeasurableSet[mΩ] t)
    {u f : Ω → ℝ} (hu : u =ᵐ[μ] μ[t.indicator (fun _ => (1 : ℝ)) | base])
    (hf : Integrable f μ) (hm : AEStronglyMeasurable[base] f μ) :
    (∫ x in t, f x ∂μ) = ∫ x, f x * u x ∂μ := by
  have heq : t.indicator f = f * t.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ t <;> simp [hx]
  have hi := (integrable_const (μ := μ) (1 : ℝ)).indicator ht
  have hip := (hf.indicator ht).congr (EventuallyEq.of_eq heq)
  rw [← integral_indicator ht, heq]
  exact (project_integral hb hm hi hip hu).symm

/-- Conditional independence of the predecessors, in integral form. -/
theorem integral_atom (k : ι) (hk : k ∈ K) (i : S.η) (hi : i ∈ S.I k)
    {f : Ω → ℝ} (hf : Integrable f μ) (hm : AEStronglyMeasurable[base] f μ) :
    (∫ x in S.atom k i, f x ∂μ) = S.β k i * ∫ x in {x | pick x = k}, f x ∂μ := by
  have ha : MeasurableSet[mΩ] (S.atom k i) := S.atom_meas k i
  rw [weighted_event S.base_le ha (S.history_law k hk i hi) hf hm,
    weighted_event S.base_le (S.F_le _ (S.label_meas k)) (S.label_law k) hf hm,
    ← integral_const_mul]
  exact integral_congr_ae <| ae_of_all μ fun x => mul_left_comm _ _ _

omit [IsFiniteMeasure μ] in
private theorem partition_integral {f : Ω → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ k ∈ K, ∑ i ∈ S.I k, ∫ x in S.atom k i, f x ∂μ := by
  exact integral_history_partition S.supported S.atom_meas hf

/-- Patch the current-label formulas, using zero outside the finite list. -/
def assemble (K : Finset ι) (pick : Ω → ι) (d : ι → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ k ∈ K, ({y | pick y = k} : Set Ω).indicator (d k) x

theorem assemble_eq {d : ι → Ω → ℝ} {x : Ω} (hx : pick x ∈ K) :
    assemble K pick d x = d (pick x) x := by
  rw [assemble, Finset.sum_eq_single_of_mem (pick x) hx]
  · exact Set.indicator_of_mem (show x ∈ {y | pick y = pick x} from rfl) _
  · intro k _ hk
    exact Set.indicator_of_notMem (show x ∉ {y | pick y = k} from Ne.symm hk) _

omit [IsFiniteMeasure μ] in
theorem assemble_meas {d : ι → Ω → ℝ} (hd : ∀ k, StronglyMeasurable[S.G k] (d k)) :
    Measurable[F] (assemble K pick d) :=
  Finset.measurable_sum K fun k _ => S.measurable_indicator (hd k).measurable

private theorem atom_projection {d : ι → Ω → ℝ}
    (hd : ∀ k, StronglyMeasurable[S.G k] (d k)) (hdi : ∀ k, Integrable (d k) μ)
    (hP : AEStronglyMeasurable[base] P μ) (hPi : Integrable P μ)
    (hmean : ∀ k t, MeasurableSet[S.G k] t →
      (∫ x in t, d k x ∂μ.restrict {x | pick x = k}) =
        ∫ x in t, P x ∂μ.restrict {x | pick x = k})
    {s : Set Ω} (hs : MeasurableSet[F] s) {k : ι} (hk : k ∈ K)
    {i : S.η} (hi : i ∈ S.I k) :
    (∫ x in S.atom k i, s.indicator (assemble K pick d) x ∂μ) =
      ∫ x in S.atom k i, s.indicator P x ∂μ := by
  obtain ⟨t, ht, htsec⟩ := S.sections s hs k hk i hi
  have htb : MeasurableSet[base] t := S.exterior_le k _ ht
  have hta : MeasurableSet[mΩ] t := S.base_le _ htb
  have hdm : StronglyMeasurable[base] (d k) := (hd k).mono (S.exterior_le k)
  have hPm : AEStronglyMeasurable[base] (t.indicator P) μ := by
    refine (hP.stronglyMeasurable_mk.indicator htb).aestronglyMeasurable.congr ?_
    filter_upwards [hP.ae_eq_mk] with x hx
    by_cases hx' : x ∈ t <;> simp [hx', hx]
  have ha : MeasurableSet[mΩ] (S.atom k i) := S.atom_meas k i
  calc
    _ = ∫ x in S.atom k i, t.indicator (d k) x ∂μ := by
      refine setIntegral_congr_fun ha fun x hx => ?_
      have he := htsec x hx.1 hx.2
      have hmem : pick x ∈ K := hx.1.symm ▸ hk
      by_cases hx' : x ∈ t
      · rw [Set.indicator_of_mem (he.mpr hx'), Set.indicator_of_mem hx',
          assemble_eq hmem, hx.1]
      · rw [Set.indicator_of_notMem (mt he.mp hx'), Set.indicator_of_notMem hx']
    _ = S.β k i * ∫ x in {x | pick x = k}, t.indicator (d k) x ∂μ :=
      S.integral_atom k hk i hi ((hdi k).indicator hta) (hdm.indicator htb).aestronglyMeasurable
    _ = S.β k i * ∫ x in {x | pick x = k}, t.indicator P x ∂μ := by
      rw [integral_indicator hta, integral_indicator hta, hmean k t ht]
    _ = ∫ x in S.atom k i, t.indicator P x ∂μ :=
      (S.integral_atom k hk i hi (hPi.indicator hta) hPm).symm
    _ = _ := by
      refine setIntegral_congr_fun ha fun x hx => ?_
      have he := htsec x hx.1 hx.2
      by_cases hx' : x ∈ t
      · rw [Set.indicator_of_mem (he.mpr hx'), Set.indicator_of_mem hx']
      · rw [Set.indicator_of_notMem (mt he.mp hx'), Set.indicator_of_notMem hx']

/-- The conditional mean given the full history equals a bounded raw
function of the current label and its exterior. Each branch is constructed
under the measure restricted to that label, including null labels. -/
theorem exists_selected {v : Ω → ℝ} (hv : v =ᵐ[μ] μ[P | F])
    (hP : AEStronglyMeasurable[base] P μ) (hB : ∀ᵐ x ∂μ, |P x| ≤ 1) :
    ∃ d : ι → Ω → ℝ, (∀ k, StronglyMeasurable[S.G k] (d k)) ∧
      (∀ k x, |d k x| ≤ 1) ∧ (∀ᵐ x ∂μ, pick x ∈ K ∧ v x = d (pick x) x) := by
  have hPi : Integrable P μ :=
    (integrable_const (1 : ℝ)).mono' (hP.mono S.base_le)
      (by simpa only [Real.norm_eq_abs] using hB)
  have ex (k : ι) := exists_bounded_projection (μ := μ.restrict {x | pick x = k})
    ((S.exterior_le k).trans S.base_le) hPi.restrict (ae_restrict_of_ae hB)
  choose d hd hdb hmean using ex
  have hdi (k : ι) : Integrable (d k) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((hd k).mono ((S.exterior_le k).trans S.base_le)).aestronglyMeasurable
      (ae_of_all μ fun x => by simpa only [Real.norm_eq_abs] using hdb k x)
  have hfi : Integrable (assemble K pick d) μ :=
    integrable_finsetSum K fun k _ => (hdi k).indicator (S.F_le _ (S.label_meas k))
  have hproj : assemble K pick d =ᵐ[μ] μ[P | F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq S.F_le hPi (fun _ _ _ => hfi.integrableOn)
      ?_ (S.assemble_meas hd).aestronglyMeasurable
    intro s hs _
    have hsm := S.F_le _ hs
    rw [← integral_indicator hsm, ← integral_indicator hsm,
      S.partition_integral (hfi.indicator hsm), S.partition_integral (hPi.indicator hsm)]
    exact Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi =>
      S.atom_projection hd hdi hP hPi hmean hs hk hi
  refine ⟨d, hd, hdb, ?_⟩
  filter_upwards [hv.trans hproj.symm, S.supported] with x hx hs
  exact ⟨hs.1, hx.trans (assemble_eq hs.1)⟩

end LabelSections

section Assembly

variable {F : ℕ → MeasurableSpace Ω} {base : MeasurableSpace Ω}
    {K : ℕ → Finset ι} {pick : ℕ → Ω → ι} {w : ℕ → ι → Ω → ℝ}
    (S : ∀ j, LabelSections μ (F j) base (K j) (pick j) (w j))
    (hp : ∀ j, p j =ᵐ[μ] μ[P | F j])
    (hP : AEStronglyMeasurable[base] P μ) (hB : ∀ᵐ x ∂μ, |P x| ≤ 1)

/-- Construct slope versions at every level using only the raw sections
of events, the conditional history law and conditional mean identity. -/
def Labels.ofSections : Labels μ p P where
  ι := ι
  K := K
  pick := pick
  base := base
  base_le := (S 0).base_le
  w := w
  d := fun j => ((S j).exists_selected (hp j) hP hB).choose
  label_meas := fun j k => (S j).F_le _ ((S j).label_meas k)
  w_nonneg := fun j => (S j).w_nonneg
  law := fun j => (S j).label_law
  P_meas := hP
  P_bound := hB
  d_meas := fun j k =>
    ((((S j).exists_selected (hp j) hP hB).choose_spec.1 k).mono
      ((S j).exterior_le k)).aestronglyMeasurable
  d_bound := fun j => ((S j).exists_selected (hp j) hP hB).choose_spec.2.1
  selected := Eventually.of_forall fun j =>
    ((S j).exists_selected (hp j) hP hB).choose_spec.2.2

/-- The everywhere bounded versions retain raw exterior measurability. -/
theorem Labels.ofSections_exterior (j : ℕ) (k : ι) :
    StronglyMeasurable[(S j).G k] ((Labels.ofSections S hp hP hB).d j k) :=
  ((S j).exists_selected (hp j) hP hB).choose_spec.1 k

/-- Reuse precisely these histories when testing the rotation formula. -/
def Histories.ofSections (j : ℕ) : Histories (Labels.ofSections S hp hP hB) j where
  ι := (S j).η
  I := (S j).I
  prior := (S j).prior
  β := (S j).β
  nonneg := (S j).nonneg
  total := (S j).total
  measurable := (S j).atom_meas

theorem Histories.ofSections_law (j : ℕ) : (Histories.ofSections S hp hP hB j).Law μ where
  supported := (S j).supported
  conditional := (S j).history_law

theorem Histories.ofSections_raw (j : ℕ) (k : ι) (hk : k ∈ K j)
    (i : (S j).η) (hi : i ∈ (S j).I k) :
    RawSections (F j) ((S j).G k) ((Histories.ofSections S hp hP hB j).atom k i) := by
  intro s hs
  obtain ⟨t, ht, he⟩ := (S j).sections s hs k hk i hi
  exact ⟨t, ht, fun x hx => he x hx.1 hx.2⟩

end Assembly

end Peres.Transverse

/-! ## From individual moment and rotation estimates to Proposition 12 -/

namespace Peres
open Transverse

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ} (T : TransverseTests ℱ) (hn : T.NullTests μ)
  (q : Ω → ℝ) {g h : ℕ → Ω → ℝ}
  (G : ∀ j, Transverse.Field μ (ℱ j) (g j))
  (H : ∀ j, Transverse.Field μ (ℱ j) (h j))

/-- Use the Radon–Nikodym martingale and the actual slope projections
associated with the increasing raw observation filtration. -/
def Transverse.Level.ofTests (j : ℕ) :
    Level μ ((T.data hn).density j) (g j) (slope μ ℱ q j) (h j) (slopeLimit μ ℱ q) where
  F := ℱ j
  le := ℱ.le j
  m_meas := ((T.data hn).adapted j).aestronglyMeasurable
  m_int := (T.data hn).integrable j
  G := G j
  H := H j
  projection := slope_ae_eq_condExp μ ℱ q j

variable (D : Correction μ (slope μ ℱ q) (slopeLimit μ ℱ q))

/-- Raw inputs at one resolution, before taking any rotation limit or
testing against the sign of the centered error. Here `visible` is the
information on which the terminal slope is the projected mark. -/
structure ExteriorRotations (visible : MeasurableSpace Ω) (j : ℕ) where
  data : HistoryExpansion D j (Level.ofTests T hn q G H j) T.ν T.M
  exterior : D.labels.ι → MeasurableSpace Ω
  le_base : ∀ k, exterior k ≤ D.labels.base
  sections : ∀ k ∈ D.labels.K j, ∀ i ∈ data.paths.I k,
    RawSections (ℱ j) (exterior k) (data.paths.atom k i)
  tests : ∀ k ∈ D.labels.K j, ∀ Y : Ω → ℝ, StronglyMeasurable[exterior k] Y →
    (∀ x, |Y x| ≤ 1) → Nonempty (data.RotationInput k Y q visible)

variable {visible : MeasurableSpace Ω} {B L : ℝ}

/-- End-to-end construction of the transverse estimate from the event
tests of the signed measure and the individual smoothing approximations.
The bounded weak test inequality is a conclusion of this construction. -/
def TransverseEstimate.ofTests
    (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, |q x| ≤ 1)
    (hv : visible ≤ mΩ) (hp : slopeLimit μ ℱ q =ᵐ[μ] μ[q | visible])
    (hB : 0 < B) (hR : ∀ᶠ J in atTop, block D.fieldEnergy J ≤ B)
    (hl : ∀ᶠ J in atTop, block (fun j => (Level.ofTests T hn q G H j).locationCost) J ≤ L)
    (hr : ∀ᶠ j in atTop, Nonempty (ExteriorRotations T hn q G H D visible j)) :
    TransverseEstimate μ (T.data hn).density g (slope μ ℱ q) h L := by
  refine TransverseEstimate.ofRotations (Level.ofTests T hn q G H) D (ν := T.ν) (M := T.M)
    (tendsto_integral_sq_slope μ ℱ q zero_le_one hb) hB hR hl ?_ ?_
  · exact Eventually.of_forall fun j _ hm hφ => T.tendsto_test hn j hm hφ
  · filter_upwards [hr] with j hj
    obtain ⟨A⟩ := hj
    exact ⟨A.data, A.data.lift_of_raw_sections hv hp hq A.le_base A.sections A.tests⟩

/-- Equation (14) directly from the individual approximation and
integrability inputs, without a separate assumption of the weak estimate. -/
theorem transverse_limsup_of_tests
    (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, |q x| ≤ 1)
    (hv : visible ≤ mΩ) (hp : slopeLimit μ ℱ q =ᵐ[μ] μ[q | visible])
    (hB : 0 < B) (hR : ∀ᶠ J in atTop, block D.fieldEnergy J ≤ B)
    (hl : ∀ᶠ J in atTop, block (fun j => (Level.ofTests T hn q G H j).locationCost) J ≤ L)
    (hr : ∀ᶠ j in atTop, Nonempty (ExteriorRotations T hn q G H D visible j)) :
    limsup (fun J : ℕ => (∑ j ∈ Finset.Ico J (2 * J),
      ∫ x, |(T.data hn).density j x - g j x + slope μ ℱ q j x * h j x| ∂μ) / (J : ℝ))
      atTop ≤ L :=
  (TransverseEstimate.ofTests T hn q G H D hq hb hv hp hB hR hl hr).limsup_le

namespace Transverse

omit [IsFiniteMeasure μ] in
theorem eventually_block_mono {f g : ℕ → ℝ} (h : ∀ᶠ j in atTop, f j ≤ g j) :
    ∀ᶠ J in atTop, block f J ≤ block g J := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with J hJ
  exact block_mono fun j hj => hN j (hJ.trans hj)

section Moments

variable {p : ℕ → Ω → ℝ} {P : Ω → ℝ}

namespace Correction

variable (C : Correction μ p P)

/-- The one-field expectation in (12), with the sum over disks inside the
integral. Only those disks containing the spatial mark contribute. -/
def moment (R : ℕ → C.labels.ι → Ω → ℝ) (j : ℕ) : ℝ :=
  ∫ x, ∑ k ∈ C.labels.K j, (C.disk j k).indicator (fun y => R j k y ^ 2) x ∂μ

def MomentBound (R : ℕ → C.labels.ι → Ω → ℝ) (b : ℝ) : Prop :=
  (∀ᶠ j in atTop, ∀ k ∈ C.labels.K j, IntegrableOn (fun x => R j k x ^ 2) (C.disk j k) μ) ∧
    ∀ᶠ J in atTop, block (C.moment R) J ≤ b

omit [IsFiniteMeasure μ] in
theorem moment_eq (R : ℕ → C.labels.ι → Ω → ℝ) {j : ℕ}
    (hi : ∀ k ∈ C.labels.K j, IntegrableOn (fun x => R j k x ^ 2) (C.disk j k) μ) :
    C.moment R j = ∑ k ∈ C.labels.K j, ∫ x in C.disk j k, R j k x ^ 2 ∂μ := by
  rw [moment, integral_finsetSum _
    (f := fun k => (C.disk j k).indicator (fun x => R j k x ^ 2))
    (fun k hk => (hi k hk).integrable_indicator (C.disk_meas j k))]
  exact Finset.sum_congr rfl fun k _ => integral_indicator (C.disk_meas j k)

omit [IsFiniteMeasure μ] in
theorem energy_of_moments {b : ℝ} (hh : C.MomentBound C.Rh b) (hg : C.MomentBound C.Rg b) :
    ∀ᶠ J in atTop, block C.fieldEnergy J ≤ 2 * b := by
  have hle : ∀ᶠ j in atTop, C.fieldEnergy j ≤ C.moment C.Rh j + C.moment C.Rg j := by
    filter_upwards [hh.1, hg.1] with j hj gj
    rw [C.moment_eq _ hj, C.moment_eq _ gj, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun k hk => integral_add (hj k hk) (gj k hk)).le
  filter_upwards [eventually_block_mono hle, hh.2, hg.2] with J hJ hH hG
  rw [block_add] at hJ
  exact (hJ.trans (add_le_add hH hG)).trans_eq (two_mul b).symm

end Correction

namespace Field

variable {F : MeasurableSpace Ω} {z : Ω → ℝ} (f : Field μ F z)

/-- The two location costs of (13). The function `u` can be any
integrable majorant of the oscillation on the selected support. -/
def moment (u : Ω → ℝ) : ℝ := ∫ x, |z x - f.center x| + u x ∂μ

def Controls (u : Ω → ℝ) : Prop :=
  Integrable u μ ∧ ∀ᵐ x ∂μ, |f.exterior x - f.center x| ≤ u x

omit [IsFiniteMeasure μ] in
theorem moment_eq {u : Ω → ℝ} (hu : f.Controls u) :
    f.moment u = (∫ x, |z x - f.center x| ∂μ) + ∫ x, u x ∂μ :=
  integral_add (f.circle_int.sub f.center_int).abs hu.1

end Field

def LocationBound {F : ℕ → MeasurableSpace Ω} {z : ℕ → Ω → ℝ}
    (f : ∀ j, Field μ (F j) (z j)) (u : ℕ → Ω → ℝ) (b : ℝ) : Prop :=
  (∀ᶠ j in atTop, (f j).Controls (u j)) ∧
    ∀ᶠ J in atTop, block (fun j => (f j).moment (u j)) J ≤ b

omit [IsFiniteMeasure μ] in
theorem Level.location_le {m g p h P : Ω → ℝ} (E : Level μ m g p h P)
    {u v : Ω → ℝ} (hu : E.G.Controls u) (hv : E.H.Controls v) :
    E.locationCost ≤ E.G.moment u + E.H.moment v := by
  have hcent : E.centeringCost ≤ (∫ x, u x ∂μ) + ∫ x, v x ∂μ := by
    refine (integral_mono_ae ((E.G.exterior_int.sub E.G.center_int).abs.add
      (E.H.exterior_int.sub E.H.center_int).abs) (hu.1.add hv.1) ?_).trans_eq
      (integral_add hu.1 hv.1)
    filter_upwards [hu.2, hv.2] with x hx hy
    exact add_le_add hx hy
  have hcircle : E.circleCost =
      (∫ x, |g x - E.G.center x| ∂μ) + ∫ x, |h x - E.H.center x| ∂μ :=
    integral_add (E.G.circle_int.sub E.G.center_int).abs (E.H.circle_int.sub E.H.center_int).abs
  rw [locationCost, hcircle, E.G.moment_eq hu, E.H.moment_eq hv]
  linarith only [hcent]

omit [IsFiniteMeasure μ] in
theorem location_of_moments {m : ℕ → Ω → ℝ}
    (E : ∀ j, Level μ (m j) (g j) (p j) (h j) P)
    {u v : ℕ → Ω → ℝ} {b : ℝ}
    (hu : LocationBound (fun j => (E j).G) u b)
    (hv : LocationBound (fun j => (E j).H) v b) :
    ∀ᶠ J in atTop, block (fun j => (E j).locationCost) J ≤ 2 * b := by
  have hle : ∀ᶠ j in atTop, (E j).locationCost ≤ (E j).G.moment (u j) + (E j).H.moment (v j) :=
    (hu.1.and hv.1).mono fun j hj => (E j).location_le hj.1 hj.2
  filter_upwards [eventually_block_mono hle, hu.2, hv.2] with J hJ hU hV
  rw [block_add] at hJ
  exact (hJ.trans (add_le_add hU hV)).trans_eq (two_mul b).symm

end Moments
end Transverse

/-- Proposition 12 with the separate one-field bounds (12) and (13).
The radius enlargement `A` is fixed throughout the block limit. If each
field has location budget `C / √A`, the total budget is `2 * C / √A`,
independently of the size of the energy bound `B`. -/
theorem transverse_estimate {A C : ℝ} {u v : ℕ → Ω → ℝ}
    (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, |q x| ≤ 1)
    (hv : visible ≤ mΩ) (hp : slopeLimit μ ℱ q =ᵐ[μ] μ[q | visible])
    (hB : 0 < B) (hRh : D.MomentBound D.Rh B) (hRg : D.MomentBound D.Rg B)
    (hG : LocationBound G u (C / Real.sqrt A)) (hH : LocationBound H v (C / Real.sqrt A))
    (hr : ∀ᶠ j in atTop, Nonempty (ExteriorRotations T hn q G H D visible j)) :
    limsup (fun J : ℕ => (∑ j ∈ Finset.Ico J (2 * J),
      ∫ x, |(T.data hn).density j x - g j x + slope μ ℱ q j x * h j x| ∂μ) / (J : ℝ))
      atTop ≤ 2 * C / Real.sqrt A := by
  rw [mul_div_assoc]
  exact transverse_limsup_of_tests T hn q G H D hq hb hv hp (by positivity : 0 < 2 * B)
    (D.energy_of_moments hRh hRg) (location_of_moments (Level.ofTests T hn q G H) hG hH) hr

end Peres
end

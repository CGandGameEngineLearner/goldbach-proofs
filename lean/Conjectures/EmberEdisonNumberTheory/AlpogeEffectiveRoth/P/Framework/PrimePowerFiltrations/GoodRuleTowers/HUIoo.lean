module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SpanHj
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.Count
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ExpAddCircle

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3
open ResidueGeometry hiding matrixIdentity_3
open Ultralimits.BoundedDegreeCondition

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance instIsFiniteMeasureMeasure : IsFiniteMeasure (logMeasure p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem measureEqZero : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := DisjointLeftFactTheory.measureEqZero
theorem sNotMem {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂logMeasure p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem iooIooSubsetIooIffLt (hη : 0 < η) (hl : 0 < l) : lo η l < hiEnd η l := by
  rw [lo, hiEnd]
  nlinarith
theorem iooSubsetIooIffLe (hη : 0 < η) (hl : 0 < l) (h : window η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ hiEnd η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (iooIooSubsetIooIffLt hη hl)).1 h
theorem existsCongr_2 (hp : 7 ≤ p) (hη : 0 < η) (existsCongr : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ hiEnd η l ≤ p / 2) :
    IsAdmissibleWindow p η l := by
  rw [lo, hiEnd] at h
  exact ⟨hp, hη, existsCongr, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem sumIdentity_52 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ window η l) : (∑ l ∈ Λ, c l • windowIndicator η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [windowIndicator, Set.indicator_of_notMem fun hμ' => e (IsDenseHjTheory.lIdentity_2 hd hl' hl hμ' hμ)]]
  simp [windowIndicator, hμ]
theorem sumEqZero {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ window η l) :
    (∑ l ∈ Λ, c l • windowIndicator η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [windowIndicator, hμ l hl]

def ackBound (p : ℕ) (η : ℝ) : ℕ := ⌈p / (matrixIdentity_3 η - 1)⌉₊
open Classical in
def framePre (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (ackBound p η)).image (valuationLtOne_4 1 η 2)).filter fun l => window η l ⊆ U
def polynomialIdentity_2 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ framePre p U η, g (lo η l) • windowIndicator η l

theorem uInclusion (hl : l ∈ framePre p U η) : window η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem aevalEqMvPolynomial (hl : l ∈ framePre p U η) : ∃ k, valuationLtOne_4 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem polynomialIdentityEqZero_2 (hμ : μ ∉ U) : polynomialIdentity_2 p U η g μ = 0 :=
  sumEqZero _ fun _ hl h => hμ (uInclusion hl h)

section StepLogCondition
variable (hη : 0 < η) (existsCongr : η < 1 / 4)
include hη existsCongr

theorem lPos_2 (hl : l ∈ framePre p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := aevalEqMvPolynomial hl
  have := one_pos.trans (oneLtMatrixIdentity hη existsCongr).1
  exact div_pos (by positivity) (by linarith)
theorem framePre_3 : ∀ l ∈ framePre p U η, ∀ l' ∈ framePre p U η, l < l' → hiEnd η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := aevalEqMvPolynomial hl
  obtain ⟨k', rfl⟩ := aevalEqMvPolynomial hl'
  rw [matrixIdentityIdentity_2, matrixIdentityIdentity existsCongr]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneLtMatrixIdentity hη existsCongr).1.le
    ((strictMonoInProof (by norm_num) hη existsCongr two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem framePre_4 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : IsDenseHjTheory.ParDisjointSpanSpanData p η (framePre p U η) :=
  ⟨fun _ hl => existsCongr_2 hp hη existsCongr (lPos_2 hη existsCongr hl)
    (iooSubsetIooIffLe hη (lPos_2 hη existsCongr hl) ((uInclusion hl).trans hU)), framePre_3 hη existsCongr⟩

theorem matrixIdentityBound_3 : (p : ℝ) ≤ matrixIdentity_3 η ^ ackBound p η := by
  have r := (oneLtMatrixIdentity hη existsCongr).1
  have many : p / (matrixIdentity_3 η - 1) ≤ ackBound p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := matrixIdentity_3 η) (by linarith) (ackBound p η)]

theorem distIdentity_80 (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * matrixIdentity_3 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ polynomialIdentity_2 p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := oneLtMatrixIdentity hη existsCongr
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < matrixIdentity_3 η ^ k := by positivity
  have hToNNRealEqCoeToNNReal_2 : lo η (valuationLtOne_4 1 η 2 k) = 2 * matrixIdentity_3 η ^ k := by rw [matrixIdentityIdentity existsCongr, one_mul]
  have hToNNRealEqCoeToNNReal : hiEnd η (valuationLtOne_4 1 η 2 k) = 2 * matrixIdentity_3 η ^ (k + 1) := by rw [matrixIdentityIdentity_2, one_mul]
  have mem : μ ∈ window η (valuationLtOne_4 1 η 2 k) := by
    rw [window, hToNNRealEqCoeToNNReal_2, hToNNRealEqCoeToNNReal]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * matrixIdentity_3 η ^ (k + 1) - 2 * matrixIdentity_3 η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < ackBound p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (matrixIdentityBound_3 hη existsCongr))
    linarith [hμ.1, hμ.2]
  have sub : window η (valuationLtOne_4 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [window, hToNNRealEqCoeToNNReal_2, hToNNRealEqCoeToNNReal] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, sumIdentity_52 (framePre_3 hη existsCongr) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [hToNNRealEqCoeToNNReal_2, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem coeffLeCard (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    polynomialIdentity_2 p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ framePre p U η, μ ∈ window η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := iooSubsetIooIffLe hη (lPos_2 hη existsCongr hl) ((uInclusion hl).trans hU)
    refine (sumIdentity_52 (framePre_3 hη existsCongr) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (sumEqZero _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end StepLogCondition

def cellInProof (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem valuePos_69 (n : ℕ) : 0 < cellInProof n := by unfold cellInProof; positivity
theorem divLeOneOfLeTendstoLt (n : ℕ) : cellInProof n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [cellInProof]
  linarith
theorem tendstoAtTop_9 : Tendsto cellInProof atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem tendstoGtLog_2 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * matrixIdentity_3 (cellInProof n) ^ k) :
    Tendsto (fun n => polynomialIdentity_2 p U (cellInProof n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => cellInProof n * μ) atTop (𝓝 0) := by simpa using tendstoAtTop_9.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := distIdentity_80 (g := g) (valuePos_69 n) (divLeOneOfLeTendstoLt n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [polynomialIdentityEqZero_2 hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem polynomialIdentity_40 : IsBoundedWeight p (polynomialIdentity_2 p U η g) := IsDenseHjTheory.sumMembership_2 fun l _ => (indicatorBase_2 η l).smul _

theorem tendstoGtLam_8 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : IsBoundedWeight p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - polynomialIdentity_2 p U (cellInProof n) g μ : ℝ) ^ 2 ∂logMeasure p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := logMeasure p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - polynomialIdentity_2 p U (cellInProof n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      polynomialIdentity_40.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (measureEqZero (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (polynomialIdentity_2 p U (cellInProof n) g μ : ℝ) ≤ C := coeffLeCard (valuePos_69 n) (divLeOneOfLeTendstoLt n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (polynomialIdentity_2 p U (cellInProof n) g μ).coe_nonneg]
  · filter_upwards [sNotMem (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * matrixIdentity_3 (cellInProof q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (tendstoGtLog_2 hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem cellIff (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : IsBoundedWeight p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ IsDenseHjTheory.ParDisjointSpanSpanData p η Λ ∧ (∀ l ∈ Λ, window η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • windowIndicator η l) μ : ℝ) ^ 2 ∂logMeasure p < ε := by
  obtain ⟨n, valuationBound_2, close⟩ := ((tendstoAtTop_9.eventually_lt_const hε).and
    ((tendstoGtLam_8 hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨cellInProof n, framePre p U (cellInProof n), valuationBound_2, framePre_4 (valuePos_69 n) (divLeOneOfLeTendstoLt n) hp hU',
    fun _ => uInclusion, close⟩

end ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AevalIdentityCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)
def hiEnd (η l : ℝ) : ℝ := l * (1 + η / 2)
def windowMass (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))
def window (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (hiEnd η l)
def aevalIdentity_4 (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def hiEndNNReal (η l : ℝ) : ℝ≥0 := (hiEnd η l).toNNReal
def windowTent (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (hiEnd η l - μ) (2 * μ - 2 * lo η l)).toNNReal
def windowIndicator (η l : ℝ) : ℝ → ℝ≥0 := (window η l).indicator 1
structure IsAdmissibleWindow (p : ℕ) (η l : ℝ) : Prop where
  seven_le : 7 ≤ p
  eta_pos : 0 < η
  eta_lt : η < 1 / 4
  two_le_l : 2 ≤ l
  lp : 2 * l ≤ p

variable {p : ℕ} [Fact p.Prime]
private theorem IsAdmissibleWindow.mulBoundInProof_2 {η l : ℝ} (h : IsAdmissibleWindow p η l) : 15 / 16 * l ≤ lo η l := by
  rw [lo]; nlinarith [h.eta_lt, h.two_le_l]
private theorem IsAdmissibleWindow.iooIooSubsetIooIffLt {η l : ℝ} (h : IsAdmissibleWindow p η l) : lo η l < hiEnd η l := by
  rw [lo, hiEnd]; nlinarith [h.eta_pos, h.two_le_l]
private theorem IsAdmissibleWindow.lamBound_5 {η l : ℝ} (h : IsAdmissibleWindow p η l) : hiEnd η l ≤ 9 / 8 * l := by
  rw [hiEnd]; nlinarith [h.eta_lt, h.two_le_l]
theorem IsAdmissibleWindow.icoInclusion {η l : ℝ} (h : IsAdmissibleWindow p η l) : window η l ⊆ Set.Ico 1 (p : ℝ) := fun _ hμ =>
  ⟨by linarith [hμ.1, h.mulBoundInProof_2, h.two_le_l], by linarith [hμ.2, h.lamBound_5, h.two_le_l, h.lp]⟩
theorem indicatorBase_2 (η l : ℝ) : IsBoundedWeight p (windowIndicator η l) := (IsBoundedWeight.const 1).indicatorInProof measurableSet_Ioo
theorem unfoldFunProp (η l : ℝ) : IsBoundedWeight p (windowTent η l) := by
  refine ⟨by unfold windowTent; fun_prop, (hiEnd η l).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono ((min_le_left _ _).trans (by linarith [hμ.1]))
private theorem IsAdmissibleWindow.measureEqIntegral {η l : ℝ} (h : IsAdmissibleWindow p η l) (f : ℝ → ℝ) :
    ∫ μ in window η l, f μ ∂logMeasure p = ∫ μ in lo η l..hiEnd η l, μ⁻¹ * f μ := by
  have measurableGtENNReal : MeasurableSet (window η l) := measurableSet_Ioo
  rw [logMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop) (by simp) _ measurableGtENNReal,
    Measure.restrict_restrict measurableGtENNReal, Set.inter_eq_left.2 h.icoInclusion, intervalIntegral.integral_of_le h.iooIooSubsetIooIffLt.le,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableGtENNReal fun μ hμ => ?_
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 (zero_le_one.trans (h.icoInclusion hμ).1)), smul_eq_mul]
private theorem IsAdmissibleWindow.indicatorBaseEqPow {η l : ℝ} (h : IsAdmissibleWindow p η l) (n : ℕ) :
    ∫ μ, μ ^ (n + 1) * (windowIndicator η l μ : ℝ) ∂logMeasure p = (hiEnd η l ^ (n + 1) - lo η l ^ (n + 1)) / (n + 1) := by
  have ind : (fun μ => μ ^ (n + 1) * (windowIndicator η l μ : ℝ)) = (window η l).indicator fun μ => μ ^ (n + 1) := by
    funext μ
    by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
  rw [ind, integral_indicator (s := window η l) measurableSet_Ioo, h.measureEqIntegral, ← integral_pow]
  refine intervalIntegral.integral_congr fun μ hμ => ?_
  rw [Set.uIcc_of_le h.iooIooSubsetIooIffLt.le] at hμ
  have : μ ≠ 0 := by linarith [hμ.1, h.mulBoundInProof_2, h.two_le_l]
  rw [pow_succ', inv_mul_cancel_left₀ this]
theorem IsAdmissibleWindow.indicatorBaseIdentity {η l : ℝ} (h : IsAdmissibleWindow p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂logMeasure p = windowMass η ∧
    ∫ μ, μ * (windowIndicator η l μ : ℝ) ∂logMeasure p = hiEnd η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure p = (hiEnd η l ^ 2 - lo η l ^ 2) / 2 := by
  refine ⟨?_, by simpa using h.indicatorBaseEqPow 0, by simpa [one_add_one_eq_two] using h.indicatorBaseEqPow 1⟩
  have ind : (fun μ => (windowIndicator η l μ : ℝ)) = (window η l).indicator fun _ => 1 := by
    funext μ
    by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
  have pos : 0 < lo η l := by linarith [h.mulBoundInProof_2, h.two_le_l]
  rw [ind, integral_indicator (s := window η l) measurableSet_Ioo, h.measureEqIntegral]
  simp only [mul_one]
  rw [integral_inv_of_pos pos (pos.trans h.iooIooSubsetIooIffLt), hiEnd, lo, mul_div_mul_left _ _ (by linarith [h.two_le_l]), windowMass]
theorem IsAdmissibleWindow.memLowLe {η l : ℝ} (h : IsAdmissibleWindow p η l) (μ : ℝ) :
    (windowTent η l μ : ℝ) ≤ η * l / 2 ∧ (0 < windowTent η l μ ↔ μ ∈ window η l) := by
  constructor
  · have h₁ := min_le_left (hiEnd η l - μ) (2 * μ - 2 * lo η l)
    have h₂ := min_le_right (hiEnd η l - μ) (2 * μ - 2 * lo η l)
    rw [windowTent, Real.coe_toNNReal']
    refine max_le ?_ (by nlinarith [h.eta_pos, h.two_le_l])
    simp only [hiEnd, lo] at h₁ h₂ ⊢
    linarith
  · rw [windowTent, Real.toNNReal_pos, lt_min_iff]
    exact ⟨fun e => ⟨by linarith [e.2], by linarith [e.1]⟩, fun e => ⟨by linarith [e.2], by linarith [e.1]⟩⟩
theorem IsAdmissibleWindow.expBound_2 {η l : ℝ} (h : IsAdmissibleWindow p η l) : η / 2 ≤ windowMass η ∧ windowMass η ≤ η ∧ Real.exp (windowMass η) ≤ 1 + η := by
  have h₀ := h.eta_pos
  have h₁ : 0 < 1 - η / 4 := by linarith [h.eta_lt]
  have pos : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have le : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ h₁]; nlinarith [h.eta_lt]
  refine ⟨le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos), (Real.log_le_sub_one_of_pos pos).trans (by linarith),
    by rwa [windowMass, Real.exp_log pos]⟩
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith [h.eta_lt]
private theorem maxLeExp_9 {l x : ℝ} (hl : 0 < l) : (max (l - x) 0) ^ 2 ≤ l ^ 2 * Real.exp (-2 * x / l) := by
  have h₁ : l - x ≤ l * Real.exp (-x / l) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x / l)) hl.le
    rwa [mul_add, mul_div_cancel₀ _ hl.ne', mul_one, neg_add_eq_sub] at this
  rw [show -2 * x / l = (2 : ℕ) * (-x / l) by push_cast; ring, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le h₁ (by positivity)) 2
theorem IsAdmissibleWindow.maxLePow {η l : ℝ} (h : IsAdmissibleWindow p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in window η l, (max (l - ρ * windowTent η l μ) 0) ^ 2 ∂logMeasure p ≤ l ^ 2 / ρ := by
  have hl : 0 < l := by linarith [h.two_le_l]
  have hlo : 0 < lo η l := by linarith [h.mulBoundInProof_2]
  have hLamBound_4 : 0 < ρ := zero_lt_one.trans_le hρ
  let E₁ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (hiEnd η l - μ)) / l)
  let E₂ : ℝ → ℝ := fun μ => Real.exp (-2 * (ρ * (2 * μ - 2 * lo η l)) / l)
  have deriv : ∀ μ, HasDerivAt (fun μ => l / (2 * ρ) * E₁ μ - l / (4 * ρ) * E₂ μ) (E₁ μ + E₂ μ) μ := fun μ => by
    have d₁ := (((((hasDerivAt_id μ).const_sub (hiEnd η l)).const_mul ρ).const_mul (-2)).div_const l).exp
    have d₂ := ((((((hasDerivAt_id μ).const_mul 2).sub_const (2 * lo η l)).const_mul ρ).const_mul (-2)).div_const
      l).exp
    refine ((d₁.const_mul (l / (2 * ρ))).sub (d₂.const_mul (l / (4 * ρ)))).congr_deriv ?_
    simp only [E₁, E₂, id]
    field_simp
    ring
  have cont : Continuous fun μ => E₁ μ + E₂ μ := by fun_prop
  have bound : ∀ μ ∈ Set.Icc (lo η l) (hiEnd η l),
      μ⁻¹ * (max (l - ρ * windowTent η l μ) 0) ^ 2 ≤ (lo η l)⁻¹ * l ^ 2 * (E₁ μ + E₂ μ) := fun μ hμ => by
    rw [mul_assoc]
    refine mul_le_mul (inv_anti₀ hlo hμ.1) ((maxLeExp_9 hl).trans ?_) (sq_nonneg _) (by positivity)
    rw [windowTent, Real.coe_toNNReal _ (le_min (by linarith [hμ.2]) (by linarith [hμ.1]))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
    rcases min_choice (hiEnd η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
    exacts [le_add_of_nonneg_right (Real.exp_pos _).le, le_add_of_nonneg_left (Real.exp_pos _).le]
  have int : IntervalIntegrable (fun μ => μ⁻¹ * (max (l - ρ * windowTent η l μ) 0) ^ 2) volume (lo η l) (hiEnd η l) := by
    refine (ContinuousOn.mul (continuousOn_inv₀.mono fun μ hμ => ?_) (by unfold windowTent; fun_prop)).intervalIntegrable
    rw [Set.uIcc_of_le h.iooIooSubsetIooIffLt.le] at hμ
    exact (hlo.trans_le hμ.1).ne'
  rw [h.measureEqIntegral]
  refine (intervalIntegral.integral_mono_on h.iooIooSubsetIooIffLt.le int
    ((cont.const_mul _).intervalIntegrable _ _) bound).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun μ _ => deriv μ)
    (cont.intervalIntegrable _ _)]
  have e₁ : E₁ (hiEnd η l) = 1 := by simp [E₁]
  have e₂ : E₂ (lo η l) = 1 := by simp [E₂]
  have p₁ : 0 ≤ l / (2 * ρ) * E₁ (lo η l) := by positivity
  have p₂ : 0 ≤ l / (4 * ρ) * E₂ (hiEnd η l) := by positivity
  calc _ ≤ (lo η l)⁻¹ * l ^ 2 * (l / (2 * ρ) + l / (4 * ρ)) := by
        rw [e₁, e₂]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = l ^ 2 / ρ * (3 / 4 * l / lo η l) := by field_simp; ring
    _ ≤ l ^ 2 / ρ := mul_le_of_le_one_right (by positivity) ((div_le_one hlo).2 (by linarith [h.mulBoundInProof_2]))

namespace WeightedProjectiveModel
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {d d' : FpSpace p} (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
include hd hγ
theorem indicatorIdentityIdentity (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F) (hy : ∀ v ∈ N, B.SuccCondition (y v)) (s) :
    fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v) ⊞₂ y v) s = fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s ⊞₂ fibZMod p N y s ∧
    conePairing (fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s) (fibZMod p N y s) = 0 := by
  obtain ⟨B', -, comapBoundZeroLeOneLe, e⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  have hy' := fun v hvImpl => comapBoundZeroLeOneLe _ (hy v hvImpl)
  simp only [e γ hγ]
  rw [OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ, matrixIdentity]
  exact ⟨OnePointMeasurableRealToNNRealTheory.realUniv B' N s hy' hγ, (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N s hγ).fieldEqZero B' (B'.succCondition.fib N y s hy')⟩
theorem addIdentity_82 {γ' : ℝ → ℝ≥0} (hγ' : IsBoundedWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) (N : Finset (OnePoint (ZMod p))) (s) :
    fibZMod p N (fun v => B.F (γ + γ') (onePointZMod_9 p d d' v)) s =
      fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s ⊞₂ fibZMod p N (fun v => B.F γ' (onePointZMod_9 p d d' v)) s := by
  obtain ⟨B', -, -, e⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  simp only [e γ hγ, e γ' hγ', e _ (hγ.add hγ')]
  rw [OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ, OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ', OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s (hγ.add hγ'), OnePointMeasurableRealToNNRealTheory.mulEqSubringIdentity B' N s hγ hγ' h0]
theorem cardIdentity_11 (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t} (hst : s ≠ t) :
    fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (onePointZMod_9 p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (onePointZMod_9 p d d' t) := by
  obtain ⟨B', -, -, e⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  have completionIdentityGt := OnePointMeasurableRealToNNRealTheory.completionIdentityGt N s hγ
  have r := fun μ (hμ : μ ∈ Set.Ico (1 : ℝ) p) => OnePointMeasurableRealToNNRealTheory.completionIdentityIdentity_3 N s hμ.1 (h μ hμ)
  have h₁ : IsBoundedWeight p fun μ => N.card * γ μ - μ.toNNReal := (hγ.smul N.card).intermediateFieldGt measurable_real_toNNReal
  have h₂ : IsBoundedWeight p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    IsBoundedWeight.idImpl.indicatorInProof (hγ.1 (measurableSet_singleton 0).compl)
  simp only [e γ hγ]
  rw [e _ h₁, e _ h₂, OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N s hγ, OnePointMeasurableRealToNNRealTheory.aevalIdentity_3, completionIdentityGt.fieldEqAdd B' hst fun u hu _ μ hμ => (r μ hμ).2.1 u hu]
  congr 1
  · exact OnePointMeasurableRealToNNRealTheory.monoIcoEq B' (completionIdentityGt.base.add (completionIdentityGt.completionIdentity s)) h₁ (valueNeZero_5 s) fun μ hμ => (r μ hμ).2.2
  · exact OnePointMeasurableRealToNNRealTheory.monoIcoEq B' (completionIdentityGt.base.add (completionIdentityGt.completionIdentity t)) h₂ (valueNeZero_5 t) fun μ hμ => by
      rw [Pi.add_apply, (r μ hμ).1, (r μ hμ).2.1 t hst.symm, add_zero]
end WeightedProjectiveModel
theorem powEqIntegral_2 (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, IsBoundedWeight p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (B : WeightedProjectiveModel p M) (d d' : FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, IsBoundedWeight p γ → ∀ s, radius (fibZMod p N (fun v => B.F γ (onePointZMod_9 p d d' v)) s) ^ 2 = ∫ μ, Q μ (γ μ) ∂B.m := by
  refine ⟨fun μ τ => OnePointMeasurableRealToNNRealTheory.onePointZMod_23 (OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.algebraMapIdentity N) (fun _ => τ) μ)
    fun t => OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.completionIdentity N OnePoint.infty t) (fun _ => τ) μ, fun μ => ?_,
    fun γ hγ m _ hm => (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N _ hγ).integrableGt_4 hm, fun M B d d' hd γ hγ s => ?_⟩
  · simp [OnePointMeasurableRealToNNRealTheory.onePointZMod_23, (OnePointMeasurableRealToNNRealTheory.cardInProof_22 N).valueEqZero_83, (OnePointMeasurableRealToNNRealTheory.cardCompletionIdentity N _ _).valueEqZero_83]
  · obtain ⟨B', hm, -, e⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
    simp only [e γ hγ]
    rw [OnePointMeasurableRealToNNRealTheory.forallMemMapCardIdentityEq N s OnePoint.infty, OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' N _ hγ, OnePointMeasurableRealToNNRealTheory.aevalIdentity_3, (OnePointMeasurableRealToNNRealTheory.completionIdentityGt N _ hγ).fieldEqIntegral, hm]
    rfl
private theorem IsAdmissibleWindow.toNNRealIdentity {η l : ℝ} (h : IsAdmissibleWindow p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {x realInProof_135 g₂ : ℝ≥0}
    (hx : x = OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.algebraMapIdentity (onePointZMod_5 p)) (fun _ => l.toNNReal) μ)
    (h₆ : realInProof_135 = OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.completionIdentity (onePointZMod_5 p) (6 : ZMod p) (6 : ZMod p)) (fun _ => l.toNNReal) μ)
    (h₂ : g₂ = OnePointMeasurableRealToNNRealTheory.hom (OnePointMeasurableRealToNNRealTheory.completionIdentity (onePointZMod_5 p) (6 : ZMod p) (2 : ZMod p)) (fun _ => l.toNNReal) μ) :
    x + g₂ ≤ aevalIdentity_4 η l ∧ x + realInProof_135 - aevalIdentity_4 η l = windowTent η l μ ∧ (x + realInProof_135 + (x + g₂) : ℝ) = 3 * l := by
  have hl : 0 < l := by linarith [h.two_le_l]
  have pos : 0 < μ := zero_lt_one.trans_le hμ.1
  set ω : ℝ≥0 := l.toNNReal / μ.toNNReal
  have hω : μ * ω = l := by rw [OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_6 pos.le, Real.coe_toNNReal l hl.le]; field_simp
  have hθ : (aevalIdentity_4 η l : ℝ) = 3 * l - hiEnd η l := by
    rw [aevalIdentity_4, Real.coe_toNNReal _ (by nlinarith [h.eta_lt]), hiEnd]; ring
  have hIcoMembership : (aevalIdentity_4 η l : ℝ) = 2 * lo η l := by rw [hθ, hiEnd, lo]; ring
  have ex : (x : ℝ) = (3 * l - μ * onePointZMod_10 (onePointZMod_5 p) ω) / 2 := by
    rw [hx, OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_3 pos.le, OnePointMeasurableRealToNNRealTheory.cardIdentity_12, OnePointMeasurableRealToNNRealTheory.cardIdentity_4 h.seven_le]
    change μ * (((3 : ℕ) * ω - onePointZMod_10 (onePointZMod_5 p) ω) / 2) = _
    push_cast
    linarith
  have eg : (realInProof_135 + g₂ : ℝ) = μ * onePointZMod_10 (onePointZMod_5 p) ω := by
    rw [h₆, h₂, OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_3 pos.le, OnePointMeasurableRealToNNRealTheory.toNNRealIdentity_3 pos.le, ← mul_add, ← NNReal.coe_add, (OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero h.seven_le ω).1]
  have hlo := h.mulBoundInProof_2
  have hhi := h.lamBound_5
  have nn : 0 ≤ μ * onePointZMod_10 (onePointZMod_5 p) ω := by positivity
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, windowTent, Real.coe_toNNReal', NNReal.coe_sub_def, NNReal.coe_add,
    NNReal.coe_add]
  refine and_assoc.1 ⟨?_, by linarith⟩
  by_cases subInProof : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · have w := OnePointMeasurableRealToNNRealTheory.logPos h.seven_le subInProof.1 subInProof.2 (6 : ZMod p)
    have e₂ : (g₂ : ℝ) = 0 := by
      simp [h₂, OnePointMeasurableRealToNNRealTheory.hom, ω, (OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero_2 _ _ _ fun _ => w.2).2 _ (OnePointMeasurableRealToNNRealTheory.zModDistinct h.seven_le).symm]
    have gp : μ * onePointZMod_10 (onePointZMod_5 p) ω = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [w.1, mul_min_of_nonneg _ _ pos.le, ← hω]
      congr 1 <;> ring
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total (3 * l - 2 * μ) (4 * μ - 3 * l) with c | c
    · rw [min_eq_left c] at gp
      rw [min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right c] at gp
      rw [min_eq_right (by linarith)]
      linarith
  · have w := OnePointMeasurableRealToNNRealTheory.mulBoundInProof_43 h.seven_le (ω := ω) (by nlinarith [hμ.2, h.two_le_l, ω.coe_nonneg])
      (by nlinarith [hμ.1, h.lp, ω.coe_nonneg]) subInProof
    have gp : 5 * (μ * onePointZMod_10 (onePointZMod_5 p) ω) ≤ 3 * l := by nlinarith
    refine ⟨by linarith [realInProof_135.coe_nonneg], ?_⟩
    rw [max_eq_right (by linarith [g₂.coe_nonneg]), max_eq_right]
    rcases not_and_or.1 subInProof with c | c
    · exact (min_le_left _ _).trans (by nlinarith [not_lt.1 c])
    · exact (min_le_right _ _).trans (by nlinarith [not_lt.1 c])
theorem icoEqIndicator {η l : ℝ} (h : IsAdmissibleWindow p η l) : ∃ primeInProof_36 primeInProof_37 : ℝ → ℝ≥0, IsBoundedWeight p primeInProof_36 ∧ IsBoundedWeight p primeInProof_37 ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, primeInProof_37 μ ≤ aevalIdentity_4 η l ∧ primeInProof_36 μ - aevalIdentity_4 η l = windowTent η l μ ∧ (primeInProof_36 μ + primeInProof_37 μ : ℝ) = 3 * l) ∧
    ∀ (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (B : WeightedProjectiveModel p M) (d d' : FpSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        fibZMod p (onePointZMod_5 p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (onePointZMod_9 p d d' v)) (6 : ZMod p) =
          B.F (S.indicator primeInProof_36) (onePointZMod_9 p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator primeInProof_37) (onePointZMod_9 p d d' (2 : ZMod p)) := by
  have hc : IsBoundedWeight p fun _ => l.toNNReal := .const _
  have completionIdentityGt := OnePointMeasurableRealToNNRealTheory.completionIdentityGt (onePointZMod_5 p) (6 : ZMod p) hc
  have hp := completionIdentityGt.base.add (completionIdentityGt.completionIdentity (6 : ZMod p))
  have hm := completionIdentityGt.base.add (completionIdentityGt.completionIdentity (2 : ZMod p))
  refine ⟨_, _, hp, hm, fun μ hμ => h.toNNRealIdentity hμ rfl rfl rfl, fun M B d d' hd S hS => ?_⟩
  obtain ⟨B', -, -, e⟩ := OnePointMeasurableRealToNNRealTheory.iciBound B hd
  simp only [e _ (hc.indicatorInProof hS)]
  rw [e _ (hp.indicatorInProof hS), e _ (hm.indicatorInProof hS), OnePointMeasurableRealToNNRealTheory.aevalIdentityIdentity_14 B' _ _ (hc.indicatorInProof hS), OnePointMeasurableRealToNNRealTheory.aevalIdentity_3,
    (OnePointMeasurableRealToNNRealTheory.completionIdentityGt _ _ (hc.indicatorInProof hS)).fieldEqAdd B' (OnePointMeasurableRealToNNRealTheory.zModDistinct h.seven_le)
      fun u h₆ h₂ μ _ => by simp [OnePointMeasurableRealToNNRealTheory.hom, (OnePointMeasurableRealToNNRealTheory.completionIdentityEqZero h.seven_le _).2 u h₆ h₂]]
  simp only [(OnePointMeasurableRealToNNRealTheory.cardInProof_22 _).indicatorIdentity_6, (OnePointMeasurableRealToNNRealTheory.cardCompletionIdentity _ _ _).indicatorIdentity_6, ← Set.indicator_add']

end ArithmeticProofFramework.ResidueGeometry

module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SpanHj
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.HUIoo
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.SimpleFuncGeTendsto

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry SubalgebraEndIdemSupportIdentityData_3

def windowRange (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def IsWindowRangeWeight (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := IsBoundedWeight p γ ∧ ∀ μ ∉ windowRange p, γ μ = 0
def gam (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def indicatorPrime (p : ℕ) : ℝ → ℝ≥0 := (windowRange p).indicator 1
def weightInner (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p
def weightMass (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂logMeasure p
def hasSumGtSum (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂logMeasure p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem IsWindowRangeWeight.aevalIff : IsWindowRangeWeight p 0 := ⟨IsDenseHjTheory.constMeasure, fun _ _ => rfl⟩
theorem IsWindowRangeWeight.add (h : IsWindowRangeWeight p γ) (h' : IsWindowRangeWeight p γ') : IsWindowRangeWeight p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem IsWindowRangeWeight.smul (h : IsWindowRangeWeight p γ) (c : ℝ≥0) : IsWindowRangeWeight p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem IsWindowRangeWeight.intermediateFieldGt (h : IsWindowRangeWeight p γ) (h' : Measurable γ') : IsWindowRangeWeight p (γ - γ') :=
  ⟨h.1.intermediateFieldGt h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem IsWindowRangeWeight.mprInProof {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsWindowRangeWeight p (f i)) : IsWindowRangeWeight p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsWindowRangeWeight.add) IsWindowRangeWeight.aevalIff h
private theorem filterIndicator_2 (h : IsBoundedWeight p γ) (hU : MeasurableSet U) (hU' : U ⊆ windowRange p) : IsWindowRangeWeight p (U.indicator γ) :=
  ⟨h.indicatorInProof hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem filterIndicatorPrime : IsWindowRangeWeight p (indicatorPrime p) := filterIndicator_2 IsDenseHjTheory.constIndicatorBase measurableSet_Ioo le_rfl
theorem filterIndicatorBase (h : window η l ⊆ windowRange p) : IsWindowRangeWeight p (windowIndicator η l) := filterIndicator_2 IsDenseHjTheory.constIndicatorBase measurableSet_Ioo h
theorem filterGam (hU : MeasurableSet U) (h : U ⊆ windowRange p) : IsWindowRangeWeight p (gam U) := filterIndicator_2 IsBoundedWeight.idImpl hU h
theorem measurePrimeIdentity_3 (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') : hasSumGtSum p γ γ' = weightInner p γ γ + weightInner p γ' γ' - 2 * weightInner p γ γ' :=
  h.sSupIdentity measureEqZero h'
theorem measurePrimeIdentity (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsBoundedWeight p δ) :
    weightInner p δ (γ + γ') = weightInner p δ γ + weightInner p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).integrableInProof measureEqZero) ((hδ.mul h').integrableInProof measureEqZero))
  simp only [weightInner, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem integrableGtMeasure_7 (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (logMeasure p) :=
  ((h.memLpInProof_2 measureEqZero).sub (h'.memLpInProof_2 measureEqZero)).integrable_sq
private theorem addBound_187 (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') {δ : ℝ → ℝ≥0} (hδ : IsBoundedWeight p δ) :
    hasSumGtSum p γ γ' ≤ 2 * hasSumGtSum p γ δ + 2 * hasSumGtSum p δ γ' := by
  have i₁ := (integrableGtMeasure_7 h hδ).const_mul 2
  have i₂ := (integrableGtMeasure_7 hδ h').const_mul 2
  rw [hasSumGtSum, hasSumGtSum, hasSumGtSum, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (integrableGtMeasure_7 h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem existsPosFieldSimp (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, ResidueGeometry.IsAdmissibleWindow p η l ∧ lo η l = a ∧ hiEnd η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have hToNNRealEqCoeToNNReal_2 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have hToNNRealEqCoeToNNReal : hiEnd (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [hiEnd]
    field_simp
    ring
  refine ⟨_, _, existsCongr_2 hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨hToNNRealEqCoeToNNReal_2.symm ▸ ha, hToNNRealEqCoeToNNReal.symm ▸ hb⟩, hToNNRealEqCoeToNNReal_2, hToNNRealEqCoeToNNReal⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem continuousGe_2 (h : IsWindowRangeWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ IsBoundedWeight p g ∧ hasSumGtSum p γ ((windowRange p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.memLpInProof_2 (measureEqZero (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have coneAckMembershipNe : IsBoundedWeight p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, coneAckMembershipNe, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (integrableGtMeasure_7 h.1 (coneAckMembershipNe.indicatorInProof measurableSet_Ioo))
    ((h.1.memLpInProof_2 measureEqZero).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ windowRange p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem indicatorBaseGe (hp : 7 ≤ p) (h : IsWindowRangeWeight p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, ResidueGeometry.IsAdmissibleWindow p (η i) (l i) ∧ window (η i) (l i) ⊆ windowRange p) ∧
      hasSumGtSum p γ (∑ i, c i • windowIndicator (η i) (l i)) < ε := by
  obtain ⟨g, cont, coneAckMembershipNe, close⟩ := continuousGe_2 h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, submoduleInProof_132, sub, close'⟩ :=
    cellIff (U := windowRange p) hp isOpen_Ioo le_rfl cont coneAckMembershipNe (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨submoduleInProof_132.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • windowIndicator η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • windowIndicator η l]
  have := addBound_187 h.1 (IsDenseHjTheory.sumMembership_2 (s := Λ) fun l _ => (indicatorBase_2 η l).smul (g (lo η l)))
    (coneAckMembershipNe.indicatorInProof (I := windowRange p) measurableSet_Ioo)
  change hasSumGtSum p _ _ < _ at close'
  linarith

theorem gamStrictBound (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ windowRange p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ IsDenseHjTheory.ParDisjointSpanSpanData p η Λ ∧ (∀ l ∈ Λ, window η l ⊆ U) ∧
      hasSumGtSum p (gam U) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) < ε :=
  cellIff hp hU h continuous_real_toNNReal IsBoundedWeight.idImpl hε

omit [Fact p.Prime] in
private theorem indicatorBaseIdentity_3 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ window η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ window η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * windowIndicator η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ window η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [windowIndicator, Set.indicator_of_notMem fun hμ' => e (IsDenseHjTheory.lIdentity_2 h.disjointSpan hl' hl hμ' hμ)]]
    simp [windowIndicator, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [windowIndicator, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem gamIdentity_18 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ window η l) :
    (gam (⋃ l ∈ Λ, window η l) μ : ℝ) = μ := by
  rw [gam, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).icoInclusion hμ).1)]
private theorem gamEqZero_2 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ window η l) :
    gam (⋃ l ∈ Λ, window η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem integrableGtIndicatorBase (n : ℕ) : Integrable (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) (logMeasure p) := by
  have : (fun μ => μ ^ n * (windowIndicator η l μ : ℝ)) = (window η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
  rw [this, window, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem measurePrimeIdentity_4 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hiEnd η l ≤ lam) :
    weightInner p (gam (⋃ l ∈ Λ, window η l)) (gam (⋃ l ∈ Λ, window η l)) = ∑ l ∈ Λ, (hiEnd η l ^ 2 - lo η l ^ 2) / 2 ∧
    weightMass p (gam (⋃ l ∈ Λ, window η l)) = ∑ l ∈ Λ, (hiEnd η l - lo η l) ∧
    hasSumGtSum p (gam (⋃ l ∈ Λ, window η l)) (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) ≤ (η * lam) ^ 2 * (Λ.card * windowMass η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := indicatorBaseIdentity_3 h (f := fun μ => gam (⋃ l ∈ Λ, window η l) μ * gam (⋃ l ∈ Λ, window η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [gamIdentity_18 h hl hμ, sq]) fun μ hμ => by
        simp [gamEqZero_2 hμ]
    rw [weightInner, funext parts, integral_finsetSum _ fun l _ => integrableGtIndicatorBase 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).indicatorBaseIdentity.2.2
  · have parts := indicatorBaseIdentity_3 h (f := fun μ => gam (⋃ l ∈ Λ, window η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => gamIdentity_18 h hl hμ) fun μ hμ => by simp [gamEqZero_2 hμ]
    rw [weightMass, funext parts, integral_finsetSum _ fun l _ => by simpa using integrableGtIndicatorBase 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).indicatorBaseIdentity.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (windowIndicator η l μ : ℝ)) (logMeasure p) := fun l _ =>
      ((indicatorBase_2 η l).integrableInProof measureEqZero).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (windowIndicator η l μ : ℝ) ∂logMeasure p = (η * lam) ^ 2 * (Λ.card * windowMass η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).indicatorBaseIdentity.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := indicatorBaseIdentity_3 h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (gam (⋃ l ∈ Λ, window η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [gamIdentity_18 h hl hμ, sumIdentity_52 h.disjointSpan (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [gamEqZero_2 hμ, sumEqZero (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ window η l
    · obtain ⟨-, hValuePos_3, hLtInProof, l2Impl, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [hiEnd] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) hValuePos_3.le
        nlinarith
    · simp [windowIndicator, hμ]

end ArithmeticProofFramework.PrimePowerModules

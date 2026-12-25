module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.SpanRangeIndicatorBase
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory
open RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def indicatorBaseLow (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
def indicatorBase_4 (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, windowIndicator η l

theorem constMeasure : IsBoundedWeight p 0 := IsBoundedWeight.const 0
theorem constIndicatorBase : IsBoundedWeight p 1 := IsBoundedWeight.const 1
theorem sumMembership_2 {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsBoundedWeight p (γ i)) :
    IsBoundedWeight p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => IsBoundedWeight.add) constMeasure h
theorem lowInProof_2 (l : ℝ) (j i : ℕ) : IsBoundedWeight p (indicatorBaseLow η l j i) := by
  unfold indicatorBaseLow
  split_ifs
  exacts [indicatorBase_2 η l, constMeasure]
theorem indicatorBase_3 : IsBoundedWeight p (indicatorBase_4 η Λ) :=
  constIndicatorBase.intermediateFieldGt (sumMembership_2 (p := p) fun l _ => indicatorBase_2 η l).1

theorem mulIdentity_298 (l μ : ℝ) : windowIndicator η l μ * windowIndicator η l μ = windowIndicator η l μ := by
  by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
theorem indicatorBaseEqZero_2 {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : windowIndicator η l μ * indicatorBase_4 η Λ μ = 0 := by
  by_cases hμ : μ ∈ window η l
  · have : windowIndicator η l μ ≤ ∑ l ∈ Λ, windowIndicator η l μ :=
      Finset.single_le_sum (f := (windowIndicator η · μ)) (fun _ _ => zero_le) hl
    rw [windowIndicator, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [indicatorBase_4, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [windowIndicator, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l')
include hd
theorem lIdentity_2 {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ window η l) (hμ' : μ ∈ window η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem indicatorBaseEqZero_3 {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : windowIndicator η l μ * windowIndicator η l' μ = 0 := by
  by_cases hμ : μ ∈ window η l
  · rw [windowIndicator, windowIndicator, Set.indicator_of_notMem fun hμ' => e (lIdentity_2 hd hl hl' hμ hμ'), mul_zero]
  · rw [windowIndicator, Set.indicator_of_notMem hμ, zero_mul]
theorem indicatorBaseEqOne_2 : ∑ l ∈ Λ, windowIndicator η l + indicatorBase_4 η Λ = 1 := by
  funext μ
  rw [indicatorBase_4, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ window η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (windowIndicator η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (lIdentity_2 hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (windowIndicator η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem zModGt {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) : IsUniformLocal fun ω (q : σ × Fin n) => digitAt p q.2 (E q.1 ω) :=
  hE.comp (uniqueApplySymmApply ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (bijectiveGtZMod (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def spanRange_7 (E : MixedSampleSpace → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, IsBoundedWeight p (γ i)) ∧ y = digitFiltration D n γ E}

theorem spanRangeIdentity_23 : spanRangeIndicatorBase_2 D n η Λ = digitFiltration D n fun _ => indicatorBase_4 η Λ := rfl
theorem spanIdentityMemRangeEq {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : MixedSampleSpace → ZMod (p ^ n)) :
    digitFiltration D n γ E = digitFiltration D n γ' E := spanIdentity fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
include hE
theorem spanRangeIdentity_10 {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedWeight p (γ i)) (c : ℝ≥0) :
    digitFiltration D n (c • γ) E = c • digitFiltration D n γ E := (spanRangeIdentity h h c hE).2.1
theorem valueEqZero_78 : digitFiltration D n 0 E = 0 := by
  simpa using spanRangeIdentity_10 (D := D) hE (γ := 0) (fun _ => constMeasure) 0

theorem spanRange_9 : SmulBoxMatrixInfixlData (spanRange_7 D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => digitAt p i ∘ E)
    (hE.comp (uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveGtZMod (p := p) n))))
  refine flat.elimCone ⟨⟨0, fun _ => constMeasure, (valueEqZero_78 hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (spanRangeIdentity_10 hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (spanRangeIdentity hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.spanMembership fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem spanEqSpanRange {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, IsBoundedWeight p (γ q i)) :
    boxSum s (fun q => digitFiltration D n (γ q) E) = digitFiltration D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [spanEqZero, Finset.sum_empty, valueEqZero_78 hE]
  | insert a s ha ih =>
    rw [spanIdentity_4 (spanRange_9 hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (spanRangeIdentity (h a) (fun i => Finset.sum_apply i s γ ▸ sumMembership_2 fun q _ => h q i) 1 hE).1]

theorem matrixEqMin_2 {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (digitFiltration D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((windowIndicator η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(spanRangeIdentity (lowInProof_2 l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [indicatorBaseLow, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [indicatorBaseLow, Finset.mem_range.1 hi]

omit hE in
theorem indicatorBaseIdentity {l : ℝ} (h : IsAdmissibleWindow p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂D.m = windowMass η := by
  rw [D.measureIdentity_2 (le_trans (by norm_num) h.seven_le), h.indicatorBaseIdentity.1]

theorem matrixEqMul_9 {l : ℝ} (h : IsAdmissibleWindow p η l) {j : ℕ} (hj : j ≤ n) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (entropyFiltration W E) = j * windowMass η := by
  rw [← spanRangeIdentity_2 (D := D) hE, matrixEqMin_2 hE hj fun _ => constIndicatorBase]
  simp [indicatorBaseIdentity h]
theorem matrixEqMul_23 {l : ℝ} (h : IsAdmissibleWindow p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (digitFiltration D n (indicatorBaseLow η l j') E) = j * windowMass η := by
  rw [matrixEqMin_2 hE (hj.trans hj') (lowInProof_2 l j'), Finset.sum_congr rfl fun i hi => by
    rw [indicatorBaseLow, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [mulIdentity_298, indicatorBaseIdentity h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem matrixEqZero_25 {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (spanRangeIndicatorBase_2 D n η Λ E) = 0 := by
  rw [spanRangeIdentity_23, matrixEqMin_2 hE hj fun _ => indicatorBase_3]
  simp [indicatorBaseEqZero_2 hl]
theorem matrixEqMin_3 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    conePairing (digitFiltration D n (indicatorBaseLow η l j) E) (digitFiltration D n (indicatorBaseLow η l' j') E) = 0 := by
  rw [matrixEqMin_2 hE hj (lowInProof_2 l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold indicatorBaseLow
  split_ifs <;> simp [indicatorBaseEqZero_3 hd hl hl' e]

theorem spanIdentity_53 (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd η l ≤ lo η l') :
    boxSum Finset.univ (fun l : Λ => digitFiltration D n (indicatorBaseLow η l n) E) ⊞₂ spanRangeIndicatorBase_2 D n η Λ E = entropyFiltration W E := by
  rw [spanEqSpanRange hE _ fun (l : Λ) => lowInProof_2 l n, spanRangeIdentity_23, ← (spanRangeIdentity (fun i => Finset.sum_apply i _
    (fun l : Λ => indicatorBaseLow η l n) ▸ sumMembership_2 fun l _ => lowInProof_2 l n i) (fun _ => indicatorBase_3) 1 hE).1,
    ← spanRangeIdentity_2 (D := D) hE]
  refine spanIdentityMemRangeEq (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← indicatorBaseEqOne_2 hd, ← Finset.sum_coe_sort Λ]
  simp only [indicatorBaseLow, ite_eq_left hi]

end ArithmeticProofFramework.ResidueGeometry.IsDenseHjTheory

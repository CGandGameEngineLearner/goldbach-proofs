module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.Isomorphic

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.BoundedWeight
variable {p : ℕ}

theorem measurableSetMeasurable (γ : BoundedWeight (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
def on (γ : BoundedWeight (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : BoundedWeight (p := p) := ⟨_, measurableSetMeasurable γ hA⟩
theorem measurableToNNReal_4 : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
protected def idImpl : BoundedWeight (p := p) := ⟨_, measurableToNNReal_4⟩
def idealInclusion (γ : BoundedWeight (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurableSetIdealInclusion (γ : BoundedWeight (p := p)) (n : ℤ) : MeasurableSet (γ.idealInclusion n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem pStrictBound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem tLeMul (ht : 0 < t) (hμ : 0 < μ) : t ≤ logbPrime_2 p t μ ∧ logbPrime_2 p t μ < p * t := by
  rw [logbPrime_2, ite_eq_right ht.ne']
  exact RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ
theorem tLeLogbPrime_2 (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ logbPrime_2 p t μ ∧ logbPrime_2 p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [logbPrime_2]
  · exact ⟨(tLeMul ht hμ).1, (tLeMul ht hμ).2.le⟩
theorem logbPrimeEqPow (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    logbPrime_2 p t μ = μ * (p : ℝ) ^ n := by
  rw [logbPrime_2, ite_eq_right ht.ne', RpowLtRpowOfExponentLtRpowLogbTheory.isomorphicImpl pStrictBound hμ (RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ) h]
theorem logbPrimeIdentity_4 (ht : 0 < t) (hμ : 0 < μ) : logbPrime_2 p (logbPrime_2 p t μ) μ = logbPrime_2 p t μ := by
  have h := ht.trans_le (tLeMul (p := p) ht hμ).1
  rw [logbPrime_2, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [logbPrime_2]
  rw [ite_eq_right ht.ne']
  exact logbPrimeEqPow h hμ ⟨le_rfl, lt_mul_of_one_lt_left h pStrictBound⟩
theorem logbPrimeIdentity_5 {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    logbPrime_2 p t' μ = logbPrime_2 p t μ ∨ logbPrime_2 p t' μ = p * logbPrime_2 p t μ := by
  have hp := pStrictBound (p := p)
  obtain ⟨h₁, h₂⟩ := tLeMul (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, logbPrime_2 p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (logbPrimeEqPow (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((logbPrimeEqPow (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : BoundedWeight (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem logbPrimeIdentity_3 : (γ.primeLogbPrime.1 μ : ℝ) = logbPrime_2 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (tLeLogbPrime_2 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem nNRealCoeLeCoeLe : γ.1 μ ≤ γ.primeLogbPrime.1 μ := by
  rw [← NNReal.coe_le_coe, γ.logbPrimeIdentity_3 hμ]
  exact (tLeLogbPrime_2 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem lamBound_12 : γ.primeLogbPrime.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.logbPrimeIdentity_3 hμ]
  exact (tLeLogbPrime_2 (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem powIdentity_121 : γ.primeLogbPrime.1 μ = 0 ∨ ∃ n : ℤ, γ.primeLogbPrime.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.logbPrimeIdentity_3 hμ, logbPrime_2]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem maxIdentity_60 : (γ.logbPrimeSmul.1 μ : ℝ) = max (logbPrime_2 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.logbPrimeIdentity_3 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem maxIdentity_38 : (γ.smulLogbPrime.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - logbPrime_2 p (γ.1 μ) μ) 0 := by
  rw [← γ.logbPrimeIdentity_3 hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem subEqLogbPrime : (γ.smulLogbPrime.1 μ - γ.logbPrimeSmul.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - logbPrime_2 p (γ.1 μ) μ := by
  rw [γ.maxIdentity_38 hμ, γ.maxIdentity_60 hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem mulEqZero_15 (μ : ℝ) : γ.smulLogbPrime.1 μ * γ.logbPrimeSmul.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.primeLogbPrime.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem powEqLogbPrime_2 : (γ.logbPrimeSmul.1 μ + γ.smulLogbPrime.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - logbPrime_2 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.smulLogbPrime.1 μ * γ.logbPrimeSmul.1 μ : ℝ) = 0 := by exact_mod_cast γ.mulEqZero_15 μ
  rw [← γ.subEqLogbPrime hμ]
  linarith
theorem evalEqUniv_2 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.logbPrimeSmul.1 μ = 2 * γ.primeLogbPrime.1 μ + 2 * γ.smulLogbPrime.1 μ := by
  have h := γ.subEqLogbPrime hμ
  rw [← γ.logbPrimeIdentity_3 hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem mulLeAdd_20 (μ : ℝ) : 2 * γ.logbPrimeSmul.1 μ ≤ ((p : ℝ≥0) + 2) * γ.primeLogbPrime.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem mulLeAdd_12 : 2 * γ.smulLogbPrime.1 μ ≤ ((p : ℝ≥0) + 2) * γ.primeLogbPrime.1 μ :=
  calc 2 * γ.smulLogbPrime.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.nNRealCoeLeCoeLe hμ)

end ArithmeticProofFramework.ResidueGeometry.BoundedWeight

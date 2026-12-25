import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.RangeBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.PrimeWeightedDegrees.RelLeAdd

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

private theorem factorizationBound_2 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {s : ℤ}
    {u G : ℕ} (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h₀ : E.subalgebraMvPolynomial (0, 1))
    (hs' : E.subalgebraMvPolynomial ((s : ℚ), 1)) (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.ringHomBound (0, 1)).step a)
      ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PadicValIntPureTheory.rangeInProof_2 E ℓ := by
  set f : ℤ → ℝ := fun a => AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ ((G : ℝ) * u.factorization ℓ)
    ((E.ringHomBound (0, 1)).step a) ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI₀ : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) E.sumR := by
    have h := E.toData.onePointInfty (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepIdentityUnusedVariablesEq h₀] at h
  have hI₁ : BinaryForms.IsIntegerStepWithin (E.ringHomBound ((s : ℚ), 1)) E.sumR := by
    have h := E.toData.onePointInfty (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepIdentityUnusedVariablesEq hs'] at h
  have hEBound_2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image fun j : ℕ => (E.sumR : ℤ) - j with hI
  have hout : ∀ a ∉ I, f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e₀ : (E.ringHomBound (0, 1)).step (a : ℝ) = ⊤ :=
        top_unique (hI₀.2.1 ▸ (E.ringHomBound (0, 1)).anti hc)
      have e₁ : (E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ :=
        top_unique (hI₁.2.1 ▸ (E.ringHomBound ((s : ℚ), 1)).anti (by linarith))
      simp only [hf, AddNeTopToRealLeAddTheory.relGrpOver_5, e₀,         e₁, ClosedSubmoduleSystem.subInProof]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e₀ : (E.ringHomBound (0, 1)).step (a : ℝ) = ⊥ :=
        le_bot_iff.1 (hI₀.2.2 ▸ (E.ringHomBound (0, 1)).anti hc)
      simp only [hf, AddNeTopToRealLeAddTheory.relGrpOver_5, e₀, ArithmeticGaussianGeometry.subEqBot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hinImpl : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ A.localImageDefect ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) := by
    intro j _
    have h := relLeAdd_3 E ℓ s u j G hk hs hu h₀ hs'
    rw [padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2] at h
    simp only [hf, AddNeTopToRealLeAddTheory.relGrpOver_5, ArithmeticGaussianGeometry.toRealIdentity]
    push_cast
    exact ENNReal.toReal_mono
      (ArithmeticGaussianGeometry.matrixDistinct ℓ (d.summable _ _ (ArithmeticGaussianGeometry.finInProof E.toData E.fin (j + 1)))) h
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ PadicValIntPureTheory.rangeInProof_2 E ℓ := Finset.sum_le_sum hinImpl

theorem stepCondition_23 : StepCondition_10 := by
  intro A d k E s u G L a₀ hk hs hu h₀ hs' hL
  set f : ℤ → ℝ := fun a => AtomToRealNonnegTheory.logFactorization_2 A u G ((E.ringHomBound (0, 1)).step a)
    ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ logInProof_69 d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AddNeTopToRealLeAddTheory.relGrpOver_5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.ringHomBound (0, 1)).step a)
              ((E.ringHomBound ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, AtomToRealNonnegTheory.logFactorization_2, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 u, PadicValIntPureTheory.rangeInProof_2 E ℓ * Real.log ℓ :=
          Finset.sum_le_sum fun ℓ _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (factorizationBound_2 d E hk hs hu h₀ hs' ℓ _)
              (Real.log_natCast_nonneg _)
      _ ≤ logInProof_69 d E := rangeBound_34 d E h₀ _
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + L))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (L : ℝ) * f a)
    (g := fun _ => logInProof_69 d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, hle⟩

end ExplicitBounds.PrimesStepTheory

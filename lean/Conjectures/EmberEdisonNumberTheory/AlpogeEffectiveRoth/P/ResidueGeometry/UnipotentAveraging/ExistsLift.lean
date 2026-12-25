module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ExpectLeExpectMulExpect

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction Finset

theorem integralLeToReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM)

theorem evalIdentityIdentity_27 (s : K) (ξ : L2Filtration L.S) : (L.evalIdentity_14 s ξ).firstMoment = ξ.firstMoment := L2Filtration.measurableSndEq _ _ _ ξ

theorem exists_liftImpl {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : L2Filtration L.S, (∀ s, L.evalIdentity_14 s H = (expMemC hM hc U).fiber (s, 1)) ∧ L.stepSub_2 H ≤ ENNReal.ofReal (expMemC hM hc U).ringHomEqSupport ∧
      ∀ (ξ : L2Filtration L.S) (R : ℝ), 0 ≤ R → StepCondition ξ R → L.stepSub_2 ξ ≠ ∞ →
        ∑ v, conePairing (L2Filtration.ofLatticeElement (U v)) (L.evalIdentity_14 (c v) ξ) - (L.stepSub_2 ξ).toReal ≤ conePairing ξ H := by
  obtain ⟨H, logHeightLeFinrank, torsionPoints, hdegImpl⟩ := L.hn (dataInProof_2 c hc U)
  have ev : ∀ s, L.evalIdentity_14 s H = (expMemC hM hc U).fiber (s, 1) := fun s => L2Filtration.ext (funext (logHeightLeFinrank s))
  refine ⟨H, ev, torsionPoints, fun ξ R hR hξ fin => ?_⟩
  have mean : H.firstMoment = ∑ v, val (U v) := by rw [← evalIdentityIdentity_27 L 0, ev, sumIdentity_76]
  have node : ∀ v, conePairing (L2Filtration.ofLatticeElement (U v)) (L.evalIdentity_14 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 (c v) ξ).step a)) (L2Filtration.ofLatticeElement (U v)) := fun v => by
    have := (L.stepConditionIff (c v)).2 hξ
    rw [matrixIdentity, L2Filtration.matrixIdentity_60 hR this.1 this.2, L2Filtration.matrixIdentityEq]
  have revInProof := fun v => L2Filtration.intervalIntegrableGtMatrix (L.evalIdentity_14 (c v) ξ) (L2Filtration.ofLatticeElement (U v)) (-R) R
  have hIntegrableEqInt := L2Filtration.intervalIntegrableGtMatrix ξ H (-R) R
  have rangeInt : IntervalIntegrable (fun a => ∑ v, conePairing (L2Filtration.ofLatticeElement ((L.evalIdentity_14 (c v) ξ).step a)) (L2Filtration.ofLatticeElement (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => revInProof v).congr fun a _ => by simp
  have key := integralLeToReal (by linarith) (rangeInt.sub hIntegrableEqInt) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hdegImpl U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [L2Filtration.matrixIdentity_29, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub rangeInt hIntegrableEqInt, intervalIntegral.integral_finsetSum fun v _ => revInProof v] at key
  rw [L2Filtration.matrixIdentity_60 hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, SubBoundedLatticeHomData.stepSub_2]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : L2Filtration L.S}

def matrixLab (L : SubBoundedLatticeHomData M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : L2Filtration L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.firstMoment + ϑ * (∑ v, conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (L.evalIdentity_14 (ν (σ v)) ξ) - (L.stepSub_2 ξ).toReal)

theorem matrixLabIdentity (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) (ξ : L2Filtration L.S) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLab L ν ϑ r z ξ σ) = L.matrixEvalIdentity ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (L.evalIdentity_14 (ν (σ v)) ξ)) =
      𝔼 i, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (L.evalIdentity_14 (ν i) ξ) := fun v =>
    updateIdentityEq (fun i => conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (L.evalIdentity_14 (ν i) ξ)) v
  have cellInProof : ∀ i, conePairing (z i) (L.evalIdentity_14 (ν i) ξ) =
      -(r * ϑ) * ξ.firstMoment + ϑ * ∑ v, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (L.evalIdentity_14 (ν i) ξ) := fun i => by
    rw [stepIdentity_18 hValuePos_4 (hz i), evalIdentityIdentity_27]
    rfl
  simp only [matrixLab, SubBoundedLatticeHomData.matrixEvalIdentity, cellInProof, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem matrixLabLePow (hξ : StepCondition ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : matrixLab L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have idealEqLog := rBound_6 L.hOneIdentity_3 h₀ hξ
  have mean := (abs_le.1 ((rBound_5 L.hOneIdentity_3 ξ).trans idealEqLog)).1
  have algebraMapIff := sum_le_card_nsmul univ (fun v => conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (L.evalIdentity_14 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((mulLeOfLeOneLeftOneBoundLe hm _ _).trans ((L.evalIdentityIdentity_11 _ ξ).trans_le idealEqLog))
  rw [card_fin, nsmul_eq_mul] at algebraMapIff
  push_cast at algebraMapIff
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.stepSub_2 ξ).toReal_nonneg).trans algebraMapIff) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [matrixLab]
  linarith

theorem rangeCoeNonneg (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepCondition (z i) (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : StepCondition ξ (r * ϑ) := by
  obtain ⟨finiteIndexInProof, h', range⟩ := L.existsMatrixIsUnit hν (show (0 : ℝ) < ϑ from hValuePos_4) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ finiteIndexInProof ≤ 0 := by simpa using hξ.evalBoundInProof h'
  rwa [dist_le_zero.1 this]

theorem distLeMatrixLab (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (range : StepCondition ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : L2Filtration L.S, (∀ s, L.evalIdentity_14 s Ξ = injectiveData hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ integralIdentityCoeffIdentity hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := by
  obtain ⟨H, logHeightLeFinrank, torsionPoints, hdegImpl⟩ := exists_liftImpl L h (lab ϑ r z σ)
  have ev : ∀ s, L.evalIdentity_14 s ((ϑ • H).shift (-(r * ϑ))) = injectiveData hM ν ϑ r z σ s := fun s => by
    rw [L.evalIdentityIdentity_21, L.evalIdentityIdentity_8, logHeightLeFinrank, injectiveDataEqLab hM h]
  refine ⟨_, ev, ?_⟩
  have topInProof_22 : L.stepSub_2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top torsionPoints
  have hNatAbsEqMul : L.stepSub_2 ((ϑ • H).shift (-(r * ϑ))) = ϑ * L.stepSub_2 H := by rw [L.natAbsIdentity_16, L.mulIdentity_109]
  have up := hξ.finrankBound_22 (ζ := (ϑ • H).shift (-(r * ϑ))) (hNatAbsEqMul ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top topInProof_22)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (valueNonneg_59 _) torsionPoints) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (hdegImpl ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : conePairing ((ϑ • H).shift (-(r * ϑ))) ξ = ϑ * conePairing ξ H + -(r * ϑ) * ξ.firstMoment := by
    rw [L2Filtration.matrixIdentity_33, matrixIdentity_4, matrixIdentity]
  simp only [SubBoundedLatticeHomData.matrixEvalIdentity, ev, hNatAbsEqMul, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [integrableOnEqIoi, integralIdentityCoeffIdentity, ← ev 0, L.evalIdentityIdentity_11, injectiveDataEqLab_2 hM h, matrixLab]
  linarith

theorem distLeErr_2 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalIdentity_14 s ξ) ^ 2 ≤ err σ := by
  have range := rangeCoeNonneg hValuePos_4 hν hπ (fun i => (hz i).2) hξ
  have isOpenMemTarget : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalIdentity_14 s ξ) ^ 2 ≤
      integralIdentityCoeffIdentity hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, powerSeriesCoeff_13⟩ := distLeMatrixLab hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.distBound_40 s Ξ ξ) 2).trans powerSeriesCoeff_13
  refine ⟨fun σ => integralIdentityCoeffIdentity hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * supportLeLog ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [supportLeLog, h] using (sq_nonneg _).trans (isOpenMemTarget σ h 0)
    · have := matrixLabLePow (ν := ν) (z := z) range σ
      simp only [supportLeLog, h, ite_false, valueEqZero_227 hM h]
      linarith [sq_nonneg (radius ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, matrixLabIdentity hValuePos_4 hz,
      hξ.powIdentity_53]
    have h₁ := powBoundInProof_164 hM hValuePos_4 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (powBoundInProof_139 (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [supportLeLog, h] using isOpenMemTarget σ h s

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory

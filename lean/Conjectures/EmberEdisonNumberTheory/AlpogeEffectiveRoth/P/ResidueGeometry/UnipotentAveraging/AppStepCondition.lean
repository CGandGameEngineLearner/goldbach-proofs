module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.InjectiveData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ExistsLift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ExpectSumCommExpectConstTheory
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem injectiveDataNonneg (σ) : 0 ≤ injectiveData_2 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveDataEqLab_2 hM h]
    exact mul_nonneg (sq_nonneg _) (valueNonneg_59 _)
  · rw [injectiveDataEqZero hM h]
omit [Nonempty ι] in
theorem stepConditionInjectiveData (σ s) : StepCondition (injectiveData hM ν ϑ r z σ s) (r * ϑ) := stepConditionInjectiveData_2 hM σ s
omit [Nonempty ι] in
theorem injectiveDataIdentity_2 (σ s s') : radius (injectiveData hM ν ϑ r z σ s) = radius (injectiveData hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (valueNonneg _) (valueNonneg _)]
    simp only [injectiveDataIdentity_3 hM h, injectiveDataEqLab_3 hM h, powIdentity_118]
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h]
omit [Nonempty ι] in
theorem matrixBound_38 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : StepStepConditionCondition z₀ ϑ (r * ϑ)) (hu : ∀ i a, conePairing (L2Filtration.ofLatticeElement ((z i).step a)) u = conePairing (L2Filtration.ofLatticeElement (z₀.step a)) u) (s : K) :
    conePairing z₀ u ≤ conePairing (injectiveData hM ν ϑ r z σ s) u := by
  have pos := BinaryForms.aIdentity (dataInProof_2 _ h (lab ϑ r z σ)) _ (valueNeZero_4 s) u
  rw [stepIdentity_18 hValuePos_4 h₀, matrixIdentity (injectiveData hM ν ϑ r z σ s), matrixIdentity_280 hM h, matrixIdentity u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem injectiveDataIdentity (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : StepStepConditionCondition z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).firstMoment = z₀.firstMoment := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have cellInProof := stepIdentity_18 hValuePos_4 h₀ (L2Filtration.const 1)
  simp only [L2Filtration.cardEqC, matrixIdentity _ (L2Filtration.const 1), L2Filtration.matrixEqMul, L2Filtration.matrixIdentityEq, hm, one_mul, mul_one] at cellInProof
  rw [injectiveDataEqLab_3 hM h, cellInProof]
  simp only [lab, subInProof_72, hu]
  rfl

private theorem uniformBoundsLeCard {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem finrankLeMult {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem injectiveDataLePow (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (radius (injectiveData hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, conePairing (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (powBoundInProof_164 hM hValuePos_4 hν hz).trans (uniformBoundsLeCard (by norm_num) (cardBoundNonneg hν) hπ)
theorem distLeErr (L : SubBoundedLatticeHomData M hM) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) {ξ : L2Filtration L.S} (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalIdentity_14 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := cardBoundNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := distLeErr_2 hValuePos_4 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (uniformBoundsLeCard (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : FiniteMassSubmoduleSystem.{0} K} (hN : N.mass = 1) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)

omit [Infinite K] in
private theorem distIdentity_71 (x y : M.F) : dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) = dist x y :=
  L2Filtration.distIdentity_30 _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem injectiveDataIdentity_4 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hN ν ϑ r (fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) σ s = FiniteMassSubmoduleSystem.mapFiltration φ hφ (injectiveData hM ν ϑ r z σ s) := by
  have hom := BinaryForms.appData φ hφ (dataInProof_2 _ h (lab ϑ r z σ))
    (dataInProof_2 _ h (lab ϑ r (fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [injectiveDataEqLab hN h, injectiveDataEqLab hM h, hom]
    ext1
    funext a
    simp only [FiniteMassSubmoduleSystem.mapFiltration, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hValuePos_4.ne', L2Filtration.stepIdentity_2]
  · ext1
    funext a
    change (L2Filtration.ofLatticeElement (φ.app Unit (lab ϑ r z σ v))).step a = φ.app Unit ((L2Filtration.ofLatticeElement (lab ϑ r z σ v)).step a)
    simp only [L2Filtration.stepEqBot_2]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem jLeFinrank (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := finrankLeMult two_ne_zero (by norm_num) (cardBoundNonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * supportLeLog ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, supportLeLog ν σ) ≤ 1 / 4 := (powBoundInProof_139 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [supportLeLog, h] using hσ⟩
  · simp only [supportLeLog, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem distLeMul_83 (L : SubBoundedLatticeHomData M hM) (L' : SubBoundedLatticeHomData N hN) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ))
    (hz' : ∀ i, StepStepConditionCondition (FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) ϑ (r * ϑ)) {ξ : L2Filtration L.S} {finiteIndexInProof : L2Filtration L'.S} (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCondition ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) finiteIndexInProof) (s : K) :
    dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ)) (L'.evalIdentity_14 s finiteIndexInProof) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := distLeErr hM L hValuePos_4 hν hπ hz hξ
  obtain ⟨e', realInProof_104, e₁', e₂'⟩ := distLeErr hN L' hValuePos_4 hν hπ hz' hAevalIffEval
  obtain ⟨σ, h, hσ⟩ := jLeFinrank hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (realInProof_104 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← distIdentity_71 φ hφ] at h₁
  rw [injectiveDataIdentity_4 hM hN φ hφ hValuePos_4 h] at h₂
  refine (dist_triangle_left _ _ (FiniteMassSubmoduleSystem.mapFiltration φ hφ (injectiveData hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ (injectiveData hM ν ϑ r z σ s)) (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ)) -
    dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ (injectiveData hM ν ϑ r z σ s)) (L'.evalIdentity_14 s finiteIndexInProof))]
end Compare

omit hM in
private theorem inlBoundBound {hM : M.mass = 1} (L : SubBoundedLatticeHomData M hM) (hValuePos_4 : (0 : ℝ) < ϑ) (hν : UnivFilterCondition ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, StepCondition (z i) R) {ξ : L2Filtration L.S}
    (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ) : ∃ ζ, L.StepSubSubalgebraEndCondition ν ϑ (fun i => (z i).discretize ϑ 0 hValuePos_4) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have hπ₀ := cardBoundNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.existsMatrixIsUnit hν hValuePos_4 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (inlBound_4 hValuePos_4 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.evalBoundInProof hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using L2Filtration.distLeMul (θ := 0) hValuePos_4 (z i)

theorem appStepCondition {N : FiniteMassSubmoduleSystem.{0} K} (hN : N.mass = 1) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (L : SubBoundedLatticeHomData M hM) (L' : SubBoundedLatticeHomData N hN)
    (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, StepCondition (z i) R) {ξ : L2Filtration L.S} {finiteIndexInProof : L2Filtration L'.S} (hξ : L.StepSubSubalgebraEndCondition ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCondition ν ϑ (fun i => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) finiteIndexInProof) (s : K) :
    dist (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ)) (L'.evalIdentity_14 s finiteIndexInProof) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, StepCondition (FiniteMassSubmoduleSystem.mapFiltration φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := inlBoundBound L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := inlBoundBound L' pos hν hπ hr' hz' hAevalIffEval
  have cellInProof := distLeMul_83 hM hN φ hφ L L' hValuePos_4 hν hπ (by exact_mod_cast hr₁)
    (fun i => inlBound_4 pos (hz i) hr') (fun i => inlBound_4 pos (hz' i) hr') hζ hζ' s
  have h₁ := (distIdentity_71 φ hφ _ _).trans_le ((L.distBound_40 s ξ ζ).trans d)
  have h₂ := (L'.distBound_40 s finiteIndexInProof ζ').trans d'
  have h₃ := dist_triangle4_right (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ξ)) (L'.evalIdentity_14 s finiteIndexInProof) (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L.evalIdentity_14 s ζ)) (L'.evalIdentity_14 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end ArithmeticProofFramework.ResidueGeometry

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.OutPrime

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 DupNamespaceIsDenseTheory
variable {p : ℕ} [Fact p.Prime]

structure PrimeDigitModel (W : ResidueGaussianGeometry p) where
  weightedFiltration : (ℝ → ℝ≥0) → (MixedSampleSpace → ZMod p) → W.M.F
  eqv : ∀ γ, IsBoundedWeight p γ → Eqv (weightedFiltration γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → WeightedProjectiveModel p W.M
  m_B : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, IsBoundedWeight p γ → d ≠ 0 → (B ι).F γ d = weightedFiltration γ (linearForm p ι d)
  one : ∀ e, IsUniformLocal e → weightedFiltration 1 e = entropyFiltration W e
  H_one : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = entropyFiltration W (kerFormValues ι i φ) ⊞₂ negCoordinateFiltration W (coordIndices p ι i)

private theorem locIdentity_32 {Γ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') :
    ∃ g : mixedRenamingGroup, moveVar g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem algebraMapNeZero_2 (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : ResidueGaussianGeometry p}
theorem nonempty_primeDigitModel [W.IsDense] : Nonempty (PrimeDigitModel W) := ⟨{
  weightedFiltration γ := locInProof_3 (linearForm p (.refl ℕ) (e p 0)) ((outPrime W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (eqvEqY (linearIndependentUniqueIffLinear (algebraMapNeZero_2 0)) (submoduleMatrixOutPrime hγ (algebraMapNeZero_2 0))).1
  m := (outPrime W (.refl ℕ)).m
  B := outPrime W
  m_B ι := outPrimeIdentity W ι _
  link ι _ _ hγ hd := outPrimeEqLoc hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := locIdentity_32 (linearIndependentUniqueIffLinear (ι := .refl ℕ) (algebraMapNeZero_2 0)) hE
    rw [locIdentity_6 (submoduleMatrixOutPrime constIndicatorBase (algebraMapNeZero_2 0)), outPrimeIdentity_2 (algebraMapNeZero_2 0), locIdentity g (locInProof_8 _)]
  H_one _ _ _ h h₀ := outPrimeEqForms h₀ (finsuppEqZero.2 h) }⟩

namespace PrimeDigitModel
variable [W.IsDense] (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
  {e e' : MixedSampleSpace → ZMod p}

section MatrixLinearIndependentCondition
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem moveEqIndicatorIdentity (ι : ℕ ↪ ℕ) (g : mixedRenamingGroup) (hγ : IsBoundedWeight p γ) {d : FpSpace p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.weightedFiltration γ (moveVar g (linearForm p ι d)) := by
  rw [WeightedProjectiveModel.moveIdentity_6, D.link ι γ d hγ hd, D.eqv γ hγ g _ (linearIndependentUniqueIffLinear hd)]
omit [W.IsDense] in
private theorem natDegreeEqAlgebraMap (he : IsUniformLocal e) : ∃ B : WeightedProjectiveModel p W.M, B.m = D.m ∧ ∀ {γ}, IsBoundedWeight p γ →
    D.weightedFiltration γ e = B.F γ (ArithmeticProofFramework.ResidueGeometry.e p 0) := by
  obtain ⟨g, rfl⟩ := locIdentity_32 (linearIndependentUniqueIffLinear (ι := .refl ℕ) (algebraMapNeZero_2 0)) he
  exact ⟨(D.B _).move g, D.m_B _, fun hγ => (D.moveEqIndicatorIdentity _ g hγ (algebraMapNeZero_2 0)).symm⟩
omit [W.IsDense] in
private theorem rangeIdentity_17 {φ : FpDual p} (h₀ : φ ≠ 0) {n : ℕ} (hn : LowStepFtopData (Finset.range n) φ) :
    (D.B ι).H 1 φ = formsInProof_2 W ι (Finset.range n) φ := D.H_one ι φ n (finsuppEqZero.1 hn) h₀

private theorem succCondition_8 {I : Finset MixedAlphabetIndex} (hI : ∀ l, coordIndex p (ι l) ∉ I) {y : W.M.F} (hy : RenamingDisjointCondition I y) :
    (D.B ι).SuccCondition y := by
  refine (D.B ι).succCondition_4 (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d constIndicatorBase hd, D.one _ (linearIndependentUniqueIffLinear hd), matrixIdentity, matrixEqZero_6 (disjointInProof_9 fun l _ => hI l)
      (matrixCondition (locInProof_8 d)) (locRenamingZIdentity subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (atTopRange hφ).exists
    rw [D.rangeIdentity_17 hφ.1 hn, matrixIdentity,
      matrixEqZero_6 (disjointInProof_9 fun l _ => hI l) (matrixConditionForms _ φ) (formsInProof_3 _ φ) hy]
private theorem succCondition_6 (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : IsRenamingInvariant y) : (D.B ι).SuccCondition y :=
  D.succCondition_8 (I := ∅) (by simp) fun g _ _ _ => hy g

private def inlIdentity {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] FpSpace p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end MatrixLinearIndependentCondition

private theorem aevalMemAdjoin_2 : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.m_B (.refl ℕ)]
  exact (D.B _).icoEqZero

include hγ
theorem eqvRefl : IsCenteredEquivariant (D.weightedFiltration γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := locIdentity_32 (linearIndependentUniqueIffLinear (ι := .refl ℕ) (algebraMapNeZero_2 0)) hE
  rw [← D.moveEqIndicatorIdentity _ g hγ (algebraMapNeZero_2 0), WeightedProjectiveModel.moveIdentity_6]
  refine IsPolarToInvariants.g (fun y hy => ?_) g
  rw [matrixIdentity, ((D.succCondition_6 _ hy).coneAckMembershipNe hγ).1 _ (algebraMapNeZero_2 0)]⟩
theorem mvPolynomialIdentity (he : IsUniformLocal e) {c : ZMod p} (hc : c ≠ 0) : D.weightedFiltration γ (fun ω => c * e ω) = D.weightedFiltration γ e := by
  obtain ⟨g, rfl⟩ := locIdentity_32 (linearIndependentUniqueIffLinear (ι := .refl ℕ) (algebraMapNeZero_2 0)) he
  rw [← D.moveEqIndicatorIdentity _ g hγ (algebraMapNeZero_2 0), ← WeightedProjectiveModel.smulEqSmulEq _ hγ hc, D.moveEqIndicatorIdentity _ g hγ (smul_ne_zero hc (algebraMapNeZero_2 0)), mulEqMvPolynomial]
  rfl
theorem smul (he : IsUniformLocal e) (c : ℝ≥0) : D.weightedFiltration (c • γ) e = c • D.weightedFiltration γ e := by
  obtain ⟨B, -, hB⟩ := D.natDegreeEqAlgebraMap he
  rw [hB hγ, hB (hγ.smul c), B.smulEq hγ c (algebraMapNeZero_2 0)]
section Two
include hγ'
theorem add (he : IsUniformLocal e) : D.weightedFiltration (γ + γ') e = D.weightedFiltration γ e ⊞₂ D.weightedFiltration γ' e := by
  obtain ⟨B, -, hB⟩ := D.natDegreeEqAlgebraMap he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.addIdentity_13 hγ hγ' (algebraMapNeZero_2 0)]
theorem lowIdentity (he : IsUniformLocal e) : conePairing (D.weightedFiltration γ e) (D.weightedFiltration γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.natDegreeEqAlgebraMap he
  rw [hB hγ, hB hγ', B.matrixEqIntegral hγ hγ' (algebraMapNeZero_2 0), hm]
theorem congr (he : IsUniformLocal e) (h : γ =ᵐ[D.m] γ') : D.weightedFiltration γ e = D.weightedFiltration γ' e := by
  obtain ⟨B, hm, hB⟩ := D.natDegreeEqAlgebraMap he
  rw [hB hγ, hB hγ', B.monoIcoEq hγ hγ' (hm ▸ h) (algebraMapNeZero_2 0)]
omit hγ' in
private theorem indicatorIdentity_4 : Le (D.weightedFiltration γ) (D.weightedFiltration γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := locIdentity_32 (finTwoArrowEquivLinearIndependent (ι := .refl ℕ) linearIndependentZMod_3) hE
  obtain ⟨rfl, rfl⟩ : moveVar g (linearForm p (.refl ℕ) (ArithmeticProofFramework.ResidueGeometry.e p 0)) = E ∧ moveVar g (linearForm p (.refl ℕ) (ArithmeticProofFramework.ResidueGeometry.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : ArithmeticProofFramework.ResidueGeometry.e p 0 + ArithmeticProofFramework.ResidueGeometry.e p 1 ≠ 0 := fun h => by simpa [ArithmeticProofFramework.ResidueGeometry.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).addIdentity_9 hγ linearIndependentZMod_3
  rwa [D.moveEqIndicatorIdentity _ g hγ (algebraMapNeZero_2 0), D.moveEqIndicatorIdentity _ g hγ (algebraMapNeZero_2 1), D.moveEqIndicatorIdentity _ g hγ ne, formEqSym] at this
private theorem indicatorIdentityIdentity_17 (he : IsUniformLocal e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.weightedFiltration γ e ⊞₂ D.weightedFiltration (γ' - γ) e = D.weightedFiltration γ' e := by
  rw [← D.add hγ (hγ'.intermediateFieldGt hγ.1) he]
  exact D.congr (hγ.add (hγ'.intermediateFieldGt hγ.1)) hγ' he (D.aevalMemAdjoin_2.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le (D.weightedFiltration γ) (D.weightedFiltration γ') := by
  refine valuationIffComap.2 (iffHEIndepIff.2 fun E' hEImpl => ?_)
  rw [← D.indicatorIdentityIdentity_17 hγ hγ' hEImpl h]
  exact IndepDistCondition.box (D.eqvRefl hγ) ((D.eqv γ hγ).aevalEqU hEImpl) ((D.eqv _ (hγ'.intermediateFieldGt hγ.1)).aevalEqU hEImpl)
    (iffHEIndepIff.1 (valuationIffComap.1 (D.indicatorIdentity_4 hγ)) E' hEImpl)
end Two
theorem eNNRealLeMetric (he : IsUniformLocal e) : conePairing (entropyFiltration W e) (D.weightedFiltration γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.lowIdentity constIndicatorBase hγ he
omit hγ in
private theorem indicatorIdentityIdentity_18 (he : IsUniformLocal e) (ϱ : ℝ≥0) : D.weightedFiltration (fun _ => ϱ) e = ϱ • entropyFiltration W e := by
  rw [← D.one e he, ← D.smul constIndicatorBase he]
  exact congrArg (D.weightedFiltration · e) (funext fun _ => (mul_one ϱ).symm)
theorem succHG {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : Le (D.weightedFiltration γ) fun e => ϱ • entropyFiltration W e := fun E E' hE => by
  beta_reduce
  rw [← D.indicatorIdentityIdentity_18 (indepIff.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem aevalIff (he : IsUniformLocal e) : D.weightedFiltration 0 e = 0 := (D.indicatorIdentityIdentity_18 he 0).trans (RadialMetricAction.valueEqZero_3 _)
theorem isFiniteMeasureEqReal : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := linearIndependentUniqueIffLinear (ι := .refl ℕ) (algebraMapNeZero_2 (p := p) 0)
  have mass := D.eNNRealLeMetric constIndicatorBase he
  rw [D.one _ he, matrixEqPow, radius_sq_entropyFiltration_eq_entropy he.1, he.H, ZMod.card] at mass
  exact ⟨D.m_B (.refl ℕ) ▸ inferInstance, D.aevalMemAdjoin_2, by simpa using mass.symm⟩

private theorem spanIdentity_3 {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • boxSum s u = boxSum s fun α => c • u α := by
  unfold boxSum
  induction s.toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons a l ih => exact (boxIdentity c (u a) _).trans (congrArg _ ih)
private theorem spanEqZero_3 {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : boxSum s u = 0 := by
  rw [← RadialMetricAction.valueEqZero_3 (boxSum s u), spanIdentity_3, boxSum, boxSum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), RadialMetricAction.valueEqZero_10])
private theorem spanIdentity_9 {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    boxSum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), spanIdentity_4 (smulBoxIdentityGe (u α) 0) (Finset.notMem_erase α _),
    spanEqZero_3 fun β hβ => h β (Finset.ne_of_mem_erase hβ), boxEqTop]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem constMeasureSmulEq (he : IsUniformLocal e) : SmulBoxSpanDisjointUnionRightData {x | ∃ γ, IsBoundedWeight p γ ∧ x = D.weightedFiltration γ e} where
  zero := ⟨0, .const 0, (D.aevalIff he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem matrixIdentity_173 (he : IsUniformLocal e) {γ₀ γ γ'} (linkInProof_2 : IsBoundedWeight p γ₀) (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration (γ + γ') e) = conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration γ e) + conePairing (D.weightedFiltration γ₀ e) (D.weightedFiltration γ' e) := by
  obtain ⟨B, -, hB⟩ := D.natDegreeEqAlgebraMap he
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatIdentity (fun _ : Unit => ArithmeticProofFramework.ResidueGeometry.e p 0) (fun _ => coordFunctional p 0)
    (fun _ => (finsuppSingleEqOfNe 0).cofiniteEqAtTopEventuallyCofinite fun h => by simpa [coordFunctional] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [ArithmeticProofFramework.ResidueGeometry.e, coordFunctional]
  rw [D.add hγ hγ' he, hB linkInProof_2, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () linkInProof_2).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ γ α, IsBoundedWeight p γ → D.weightedFiltration γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) ∧ x = boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α) := by
  obtain ⟨valuationIdentity_2, indep⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨Z, -, hZImpl⟩ := isRatLeSqrt Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedWeight p (γ α)) (hγ' : ∀ α, IsBoundedWeight p (γ' α)) =>
    matrixConditionEqDist indep hZImpl.symm (fun α => D.constMeasureSmulEq (valuationIdentity_2 α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.eqvRefl hγ).isCentered _ (valuationIdentity_2 α), (D.eqv γ hγ).aevalEqU (valuationIdentity_2 α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (submoduleMatrixIsClosed Z).1.zero (submoduleMatrixIsClosed Z).1.zero
  simp only [boxEqTop, matrixEqZero_2, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) → (∀ α, IsBoundedWeight p (γ' α)) →
      (boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)) ⊞₂ (boxSum Finset.univ fun α => D.weightedFiltration (γ' α) (E α)) =
        boxSum Finset.univ fun α => D.weightedFiltration (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (valuationIdentity_2 _)]
  refine ⟨{x | ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsBoundedWeight p (γ α)) ∧
    x = boxSum Finset.univ (fun α => D.weightedFiltration (γ α) (E α))},
    ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (spanEqZero_3 fun α _ => D.aevalIff (valuationIdentity_2 α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [spanIdentity_3, D.smul (hγ _) (valuationIdentity_2 _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, linkInProof_2, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ linkInProof_2 fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ linkInProof_2 hγ).2.2.1,
      (prod γ₀ γ' linkInProof_2 hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.matrixIdentity_173 (valuationIdentity_2 α) (linkInProof_2 α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [spanIdentity_9 (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.aevalIff (valuationIdentity_2 β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (submoduleMatrixIsClosed _).1.spanInProof fun α _ =>
      ((D.eqv _ (hγ α)).aevalEqU (valuationIdentity_2 α)).mono fun _ _ h => congrFun h α⟩

private theorem diteEqLeftConstEq {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ} (hγ : IsBoundedWeight p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have sumMemSubmodule_2 := (IsBoundedWeight.const (p := p) ϱ).intermediateFieldGt hγ.1
  have sum := hγ.add sumMemSubmodule_2
  have all := (constIndicatorBase (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.icoEqZero).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, B.matrixEqIntegral_3 all all hφ, B.matrixEqIntegral_3 sum sum hφ, B.matrixEqIntegral_3 all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatIdentity (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have topInProof : B.F _ d ⊞₂ B.H _ φ = 0 := B.topInProof sumMemSubmodule_2 hφ (hd ▸ one_ne_zero)
  rw [← B.smulTopEq constIndicatorBase ϱ hφ, congr, B.addIdentity_121 hγ sumMemSubmodule_2 hφ,
    flat.elimInProof (mem _ () hγ).2 (mem _ () sumMemSubmodule_2).2 (mem _ () sumMemSubmodule_2).1, boxMidIdentityEq (B.H _ φ) (B.F _ d), topInProof,
    boxEqTop]

omit [W.IsDense] in
private theorem isIntegralDistinct_2 {n : ℕ} {φ : FpDual p} (hn : LowStepFtopData (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, IsSupportedBelow p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => valueEqZero_129 fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem zModEqSum_3 {n : ℕ} {E : Fin n → MixedSampleSpace → ZMod p} (φ : FpDual p)
    {Z : MixedSampleSpace → hyp (Finset.range n) φ → ZMod p} (hZImpl : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : entropyFiltration W Z =
      entropyFiltration W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, IsSupportedBelow p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine leAntisymmSetoidBoundEq (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [hZImpl, hZImpl]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, inlIdentity Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [inlIdentity, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have hInlIdentityEqMemRange : IsSupportedBelow p n (inlIdentity Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [inlIdentity, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [hZImpl, val] using congrFun h ⟨_, hInlIdentityEqMemRange, by simpa only [apply _ hInlIdentityEqMemRange, val] using a.2⟩

theorem subringDistinct {n : ℕ} {B : FamElimInrDepNilData} {E : Fin n → MixedSampleSpace → ZMod p} (hE : IsUniformLocal fun ω α => E α ω)
    (hB : B.Is fun ω α => E α ω) : ∃ B' : WeightedProjectiveModel p W.M, B'.m = D.m ∧
      (∀ γ (d : FpSpace p), IsBoundedWeight p γ → d ≠ 0 → IsSupportedBelow p n d → B'.F γ d = D.weightedFiltration γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : FpDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        entropyFiltration W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.existsCharZeroIsAlgClosed W) ∧
      ∀ γ (φ : FpDual p), IsBoundedWeight p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        IsPolarToInvariants (B'.H γ φ) ∧ B.subringInProof_3 (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := isUnitLeMul (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : FpSpace p), IsBoundedWeight p γ → d ≠ 0 → IsSupportedBelow p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.weightedFiltration γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.moveEqIndicatorIdentity _ g hγ hd, hg d hn]
  have hH : ∀ φ : FpDual p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      entropyFiltration W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.existsCharZeroIsAlgClosed W := fun φ hn h₀ => by
    rw [WeightedProjectiveModel.moveIdentity_9, D.rangeIdentity_17 h₀ (finsuppEqZero.2 hn), formsEqLoc, neg]
    exact congrArg (· ⊞₂ _) (zModEqSum_3 φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.m_B _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [WeightedProjectiveModel.moveIdentity_9]
    refine IsPolarToInvariants.g (fun y hy => ?_) g
    rw [matrixIdentity, ((D.succCondition_6 _ hy).coneAckMembershipNe hγ).2.1 φ ((finsuppEqZero.2 hn).cofiniteEqAtTopEventuallyCofinite h₀)]
  · obtain ⟨ϱ, hLamBound_3⟩ := hγ.2
    obtain ⟨d, hInlIdentityEqMemRange, hd⟩ := isIntegralDistinct_2 (finsuppEqZero.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have sumMemSubmodule_2 := (IsBoundedWeight.const (p := p) ϱ).intermediateFieldGt hγ.1
    have on : ∀ {Γ : Type} {Z : MixedSampleSpace → Γ}, IsDeterminedBy Z (fun ω α => E α ω) → B.SetoidKerCondition Z := fun h =>
      hB.ge.trans (setoidBound_2 h)
    have sum : ∀ {ω ω' : MixedSampleSpace} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [diteEqLeftConstEq _ hγ (fun μ hμ => hLamBound_3 ⟨μ, hμ, rfl⟩) ((finsuppEqZero.2 hn).cofiniteEqAtTopEventuallyCofinite h₀) hd, hH φ hn h₀, hF _ d sumMemSubmodule_2 d₀ hInlIdentityEqMemRange]
    refine (subringIsClosed B).1.box _ ((subringIsClosed B).1.smul ϱ _ ((subringIsClosed B).1.box _ ?_ _ B.subringTop.2)) _ ?_
    · exact (submoduleMatrix_3 (hE.1.rootSharpMordellConjecture fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ sumMemSubmodule_2).aevalEqU (hg d hInlIdentityEqMemRange ▸ (linearIndependentUniqueIffLinear d₀).locInProof g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem onePointRecEq (ι : ℕ ↪ ℕ) (d d' : FpSpace p) (v : OnePoint (ZMod p)) :
    linearForm p ι (onePointZMod_9 p d d' v) = onePointZMod (linearForm p ι d) (linearForm p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [onePointZMod_9, onePointZMod, formEqSym, mulEqMvPolynomial, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem finsuppNeZero (v : OnePoint (ZMod p)) : onePointZMod_9 p (ArithmeticProofFramework.ResidueGeometry.e p 0) (ArithmeticProofFramework.ResidueGeometry.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact algebraMapNeZero_2 1
  | coe s => exact fun h => by simpa [onePointZMod_9, ArithmeticProofFramework.ResidueGeometry.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem extIffHE {Γ Δ : Type} [Fintype Γ] {E E' : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E')
    (h : Indep E Z) (h' : Indep E' Z) : SameLaw (pairVariables E Z) (pairVariables E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, hEImpl.2]

theorem indicatorIdentityIdentity {Δ : Type} {Z : MixedSampleSpace → Δ} (he : IsUniformLocal (pairVariables e e')) (hZImpl : Indep (pairVariables e e') Z) {γ} (hγ : IsBoundedWeight p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedByStabilizer Z (y v)) (s) :
    fibZMod p N (fun v => D.weightedFiltration γ (onePointZMod e e' v) ⊞₂ y v) s =
      fibZMod p N (fun v => D.weightedFiltration γ (onePointZMod e e' v)) s ⊞₂ fibZMod p N y s := by
  obtain ⟨I, hI⟩ := hZImpl.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (iNotMem_3 (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have signIdentity : ∀ l, coordIndex p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have valuationIdentity_2 := finTwoArrowEquivLinearIndependent (ι := ι) (linearIndependentZMod_3 (p := p))
  have dep : DependsOn (pairVariables (linearForm p ι (ArithmeticProofFramework.ResidueGeometry.e p 0)) (linearForm p ι (ArithmeticProofFramework.ResidueGeometry.e p 1))) (cardLeMul p ι {0, 1} : Set MixedAlphabetIndex) :=
    fun _ _ h => Prod.ext (dependsOnInProof_8 (Finsupp.support_single_subset.trans (by simp)) h)
      (dependsOnInProof_8 (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (valuationIdentity_2.1.evalEqZero ⟨I, hI⟩) (he.1.evalEqZero ⟨I, hI⟩)
    (extIffHE valuationIdentity_2 he (indepInProof dep hI (disjointInProof_9 fun l _ => signIdentity l)) hZImpl)
  obtain ⟨rfl, rfl, fix⟩ : moveVar g (linearForm p ι (ArithmeticProofFramework.ResidueGeometry.e p 0)) = e ∧ moveVar g (linearForm p ι (ArithmeticProofFramework.ResidueGeometry.e p 1)) = e' ∧ moveVar g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (onePointZMod_9 p (ArithmeticProofFramework.ResidueGeometry.e p 0) (ArithmeticProofFramework.ResidueGeometry.e p 1) v) =
      D.weightedFiltration γ (onePointZMod (moveVar g (linearForm p ι (ArithmeticProofFramework.ResidueGeometry.e p 0))) (moveVar g (linearForm p ι (ArithmeticProofFramework.ResidueGeometry.e p 1))) v) := fun v => by
    rw [← WeightedProjectiveModel.moveIdentity_6, D.moveEqIndicatorIdentity ι g hγ (finsuppNeZero v), onePointRecEq]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).indicatorIdentityIdentity linearIndependentZMod_3 hγ N y (fun v hvImpl => D.succCondition_8 signIdentity ((hy v hvImpl).renamingZIdentity hI)) s).1
  simp only [isometrySmulLipschitzWithEq, actSubmoduleGt, line] at this
  rwa [memMapInvFunEq N (fun v hvImpl => hy v hvImpl g fix), memMapInvFunEq N fun v hvImpl => congrArg (_ ⊞₂ ·) (hy v hvImpl g fix)] at this
end PrimeDigitModel

end ArithmeticProofFramework.ResidueGeometry

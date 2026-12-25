module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SubmoduleZMod
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.DistEqZeroBot

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l : ℝ}

theorem indicatorBaseIdentity_2 (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  by_cases h : μ ∈ window η l <;> simp [windowIndicator, h]
theorem indicatorBase_6 (η l : ℝ) : IsBoundedWeight p (1 - windowIndicator η l) := (IsBoundedWeight.const 1).intermediateFieldGt (indicatorBase_2 (p := p) η l).1
omit [Fact p.Prime] in
theorem IsBoundedWeight.computableGt_2 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : IsBoundedWeight p γ) (c : Prop) [Decidable c] :
    IsBoundedWeight p (if c then γ else 0) := by
  split_ifs
  exacts [h, IsBoundedWeight.const 0]
private def indicatorBaseLow (η l : ℝ) (j i : ℕ) : ℝ → ℝ≥0 := if i < j then windowIndicator η l else 0
private def indicatorBaseLow_2 (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  (fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) + fun i => if i = j then γ * windowIndicator η l else 0
private theorem lowInProof_2 (j i : ℕ) : IsBoundedWeight p (indicatorBaseLow η l j i) := (indicatorBase_2 η l).computableGt_2 _
private theorem indicatorBaseComputableGt {γ} (hγ : IsBoundedWeight p γ) (j i : ℕ) : IsBoundedWeight p (indicatorBaseLow_2 η l j γ i) :=
  ((hγ.mul (indicatorBase_6 η l)).computableGt_2 _).add ((hγ.mul (indicatorBase_2 η l)).computableGt_2 _)
private theorem addIdentity_1092 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) :
    liftDigitWeight η l j ϱ γ = indicatorBaseLow_2 η l j γ + ϱ • indicatorBaseLow η l j := by
  funext i
  simp only [liftDigitWeight, indicatorBaseLow_2, indicatorBaseLow, Pi.add_apply, Pi.smul_apply, smul_ite, _root_.smul_zero]
  abel
private theorem addIdentityLtOrGeEq (j : ℕ) (ϱ : ℝ≥0) : liftDigitWeight η l j ϱ 0 = ϱ • indicatorBaseLow η l j := by
  funext i
  simp [addIdentity_1092, indicatorBaseLow_2]
private theorem mulEqZero_73 (j : ℕ) (γ : ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) : indicatorBaseLow η l j i μ * indicatorBaseLow_2 η l j γ i μ = 0 := by
  rcases lt_or_ge i j with h | h
  · simp only [indicatorBaseLow, indicatorBaseLow_2, Pi.add_apply, h, h.ne, ite_true, ite_false]
    rcases indicatorBaseIdentity_2 η l μ with e | e <;> split_ifs <;> simp [e]
  · simp [indicatorBaseLow, h.not_gt]
private theorem addIdentity_1015 (j : ℕ) : (indicatorBaseLow η l j + fun i => 1 - indicatorBaseLow η l j i) = fun _ => 1 := by
  funext i μ
  refine add_tsub_cancel_of_le ?_
  rw [indicatorBaseLow]
  split_ifs
  · rcases indicatorBaseIdentity_2 η l μ with e | e <;> simp [e]
  · exact zero_le_one

variable [W.IsDense]
theorem indicatorIdentityIdentity_2 {n k : ℕ} (hk : k < n) {L : MixedSampleSpace → ZMod (p ^ n)} (hL : IsUniformLocal L) (γ : ℝ → ℝ≥0) :
    digitFiltration D n (fun i => if i = k then γ else 0) L = D.weightedFiltration γ (digitAt p k ∘ L) := by
  have := (smulBoxIdentityGe (D.weightedFiltration γ (digitAt p k ∘ L)) 0).spanIdentity_9
    (u := fun i => D.weightedFiltration (if i = k then γ else 0) (digitAt p i ∘ L)) (Finset.mem_range.2 hk) ⟨1, 0, by simp⟩
    fun i hi ne => by rw [ite_eq_right ne, D.aevalIff (hL.comp (zModZMod (Finset.mem_range.1 hi)))]
  rwa [ite_eq_left rfl] at this

variable {j : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂))
private def submoduleZMod_112 (D : PrimeDigitModel W) (η l : ℝ) (γ : ℝ → ℝ≥0) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) (v : OnePoint (ZMod p)) :
    W.M.F := digitFiltration D _ (indicatorBaseLow_2 η l j γ) (submoduleZMod_52 E₁ E₂ v)
include hE

private theorem submoduleZModEqIndicatorIdentity {γ} (hγ : IsBoundedWeight p γ) (v) : submoduleZMod_112 D η l γ E₁ E₂ v =
    D.weightedFiltration (γ * (1 - windowIndicator η l)) (onePointZMod (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂) v) ⊞₂
      D.weightedFiltration (γ * windowIndicator η l) (onePointZMod (digitAt p j ∘ E₁) (digitAt p j ∘ E₂) v) := by
  have valuationIdentity_2 := (indepIff.1 (submoduleZMod_50 v hE)).1
  rw [submoduleZMod_112, indicatorBaseLow_2, (spanRangeIdentity (fun _ => (hγ.mul (indicatorBase_6 η l)).computableGt_2 _)
    (fun _ => (hγ.mul (indicatorBase_2 η l)).computableGt_2 _) 0 valuationIdentity_2).1, indicatorIdentityIdentity_2 j.succ_pos valuationIdentity_2,
    indicatorIdentityIdentity_2 j.lt_succ_self valuationIdentity_2, zModIdentity_35 _ _ _ j.succ_pos, zModIdentity_35 _ _ _ j.lt_succ_self]

private theorem submoduleZModIdentity_31 (v) : onePointZMod_13 D η l j E₁ E₂ =
    digitFiltration D _ (indicatorBaseLow η l j) (submoduleZMod_52 E₁ E₂ v) ⊞₂ digitFiltration D _ (indicatorBaseLow η l j) (onePointZMod_2 E₁ E₂ v) := by
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hE
  rw [submoduleZModIdentity_3 v hE (lowInProof_2 j), onePointZMod_13, windowDigitFiltration, spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) h₁,
    spanRangeIdentity_5 j.le_succ (fun _ => indicatorBase_2 η l) h₂]
  rfl

private theorem matrixConditionEqZero {γ} (hγ : IsBoundedWeight p γ) : ∃ V', L2Filtration.IsOpposite (onePointZMod_13 D η l j E₁ E₂) V' ∧
    (IsPolarToInvariants (onePointZMod_13 D η l j E₁ E₂) ∧ SubmoduleMatrixSubmoduleSize_2 (onePointZMod_13 D η l j E₁ E₂)) ∧ (IsPolarToInvariants V' ∧ SubmoduleMatrixSubmoduleSize_2 V') ∧
    ∀ v, L2Filtration.PairingsCancelOnSteps (onePointZMod_13 D η l j E₁ E₂) V' (submoduleZMod_112 D η l γ E₁ E₂ v) ∧
      conePairing (onePointZMod_13 D η l j E₁ E₂) (submoduleZMod_112 D η l γ E₁ E₂ v) = 0 := by
  obtain ⟨T, -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have low := lowInProof_2 (p := p) (η := η) (l := l) j
  have compl : ∀ i, IsBoundedWeight p (1 - indicatorBaseLow η l j i) := fun i => (IsBoundedWeight.const 1).intermediateFieldGt (low i).1
  choose 𝒦 spanInProof_19 using fun v => existsFlatIndicatorIdentity D (coordGt_2.2 (submoduleZMod_50 v hE))
  have on : ∀ v, ∀ z ∈ 𝒦 v, IsPolarToInvariants z ∧ B.subringInProof_3 z := fun v z hz => ⟨(spanInProof_19 v).topInProof_2 z hz, (((spanInProof_19 v).fix z hz).mono
    (Z' := pairVariables E₁ E₂) fun ω ω' e => ((submoduleZMod_51 E₁ E₂ v).cardEqLinearMap ω ω').1 (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩))).on hB.ge⟩
  have finsuppEqAdd : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (δ i)) → ∀ v, digitFiltration D _ δ E₁ ⊞₂ digitFiltration D _ δ E₂ ∈ 𝒦 v :=
    fun hδ v => by
      rw [← submoduleZModIdentity_3 v hE hδ]
      exact (spanInProof_19 v).flat.box _ ((spanInProof_19 v).onePointZModMem hδ).1 _ ((spanInProof_19 v).onePointZModMem hδ).2
  have eVImpl : onePointZMod_13 D η l j E₁ E₂ = _ := (submoduleZModIdentity_31 hE OnePoint.infty).trans (submoduleZModIdentity_3 _ hE low)
  have rangeIff_2 : ∀ v, onePointZMod_13 D η l j E₁ E₂ ∈ 𝒦 v := fun v => eVImpl ▸ finsuppEqAdd low v
  have sum : onePointZMod_13 D η l j E₁ E₂ ⊞₂ (digitFiltration D _ (fun i => 1 - indicatorBaseLow η l j i) E₁ ⊞₂
      digitFiltration D _ (fun i => 1 - indicatorBaseLow η l j i) E₂) = B.top W := by
    obtain ⟨starIdentityIsClosed_2, h₀⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 hE)
    rw [eVImpl, h₀.flat.elimBoxEq_2 (h₀.onePointZModMem low).1 (h₀.onePointZModMem low).2 (h₀.onePointZModMem compl).1
      (h₀.onePointZModMem compl).2,
      hB.top, (entropyFiltration_pair_and_orthogonal_of_indep h₁₂).1, ← spanRangeIdentity_2 (D := D) h₁, ← spanRangeIdentity_2 (D := D) h₂, ← addIdentity_1015 (η := η) (l := l),
      (spanRangeIdentity low compl 0 h₁).1, (spanRangeIdentity low compl 0 h₂).1]
  obtain ⟨topInProof, topInProof_2, hcovInProof, comapBound⟩ := aevalIdentity_5 (on _ _ (rangeIff_2 OnePoint.infty)) (on _ _ (finsuppEqAdd compl OnePoint.infty)) sum
  refine ⟨_, topInProof, (on _ _ (rangeIff_2 OnePoint.infty)).imp_right FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft, ⟨topInProof_2, hcovInProof.monoSubsetUnionLeft⟩, fun v => ⟨?_, ?_⟩⟩
  · have idealMvPolynomial : submoduleZMod_112 D η l γ E₁ E₂ v ∈ 𝒦 v := (spanInProof_19 v).spanRange_2 (indicatorBaseComputableGt hγ j) 0
    rw [comapBound _ (on v _ idealMvPolynomial).2, ← sum, (spanInProof_19 v).flat.add _ (rangeIff_2 v) _ (finsuppEqAdd compl v) _ idealMvPolynomial]
  · obtain ⟨u₁, lamSubmodule, u₁₂⟩ := indepIff.1 (submoduleZMod_50 v hE)
    have zero : ∀ i μ, (indicatorBaseLow η l j i μ * indicatorBaseLow_2 η l j γ i μ : ℝ) = 0 := fun i μ => by
      exact_mod_cast mulEqZero_73 j γ i μ
    rw [submoduleZModIdentity_31 hE v, matrixIdentity, submoduleZMod_112, (spanInProof_19 v).flat.add _ ((spanInProof_19 v).onePointZModMem low).1 _ ((spanInProof_19 v).onePointZModMem low).2 _
      ((spanInProof_19 v).onePointZModMem (indicatorBaseComputableGt hγ j)).1, matrixIdentity]
    refine (congrArg₂ (· + ·) (spanRangeIdentity low (indicatorBaseComputableGt hγ j) 0 u₁).2.2 (matrixEqZero_3 u₁₂
      ((spanRange_5 (indicatorBaseComputableGt hγ j)).isCentered _ u₁) ((spanRange_5 (indicatorBaseComputableGt hγ j)).eqv.aevalEqU u₁)
      ((spanRange_5 low).eqv.aevalEqU lamSubmodule))).trans ?_
    simp [zero]

private theorem powEqMul_82 (h : IsAdmissibleWindow p η l) : radius (onePointZMod_13 D η l j E₁ E₂) ^ 2 = 2 * (j * windowMass η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have low := lowInProof_2 (p := p) (η := η) (l := l) j
  have sq : ∀ L, IsUniformLocal L → radius (digitFiltration D (j + 1) (indicatorBaseLow η l j) L) ^ 2 = j * windowMass η := fun L hL => by
    simpa [liftDigitFiltration, addIdentityLtOrGeEq, matrixEqPow] using
      matrixEqMeasure (D := D) h (ϱ := 1) (realInProof_38 := 1) (γ := 0) (γ' := 0) (IsBoundedWeight.const 0) (IsBoundedWeight.const 0) hL
  rw [submoduleZModIdentity_31 hE OnePoint.infty, submoduleZModIdentity_3 _ hE low, powEqMatrix, sq _ h₁, sq _ h₂,
    matrixEqZero_3 h₁₂ ((spanRange_5 low).isCentered _ h₁) ((spanRange_5 low).eqv.aevalEqU h₁) ((spanRange_5 low).eqv.aevalEqU h₂)]
  ring

private theorem submoduleZModEqMatrixCondition {γ} (hγ : IsBoundedWeight p γ) (C : Finset (OnePoint (ZMod p))) (s) :
    fibZMod p C (submoduleZMod_112 D η l γ E₁ E₂) s = indicatorIdentityZMod D η l j γ C E₁ E₂ s ∧ IsPolarToInvariants (indicatorIdentityZMod D η l j γ C E₁ E₂ s) ∧
      radius (indicatorIdentityZMod D η l j γ C E₁ E₂ s) ^ 2 = ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂D.m := by
  have hA := hγ.mul (indicatorBase_2 η l)
  have hC := hγ.mul (indicatorBase_6 η l)
  have first := zMod_31 hE j.succ_pos
  have last := zMod_31 hE j.lt_succ_self
  rw [memMapInvFunEq (fun v _ => submoduleZModEqIndicatorIdentity hE hγ v), indicatorIdentityZMod]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have sum : γ * (1 - windowIndicator η l) + γ * windowIndicator η l = γ := funext fun μ => by
      rcases indicatorBaseIdentity_2 η l μ with e | e <;> simp [e]
    rw [← indicatorIdentityIdentity_5 D first hC C s hA fun μ => by rcases indicatorBaseIdentity_2 η l μ with e | e <;> simp [e],
      memMapInvFunEq fun v _ => (D.add hC hA (indepIff.1 (zModInfty first v).1).1).symm, sum]
    exact ⟨rfl, matrixConditionGtIndicatorIdentity D first hγ C s, indicatorIdentityEqIntegral D first hγ C s⟩
  · have ind : Indep (pairVariables (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂)) (pairVariables (digitAt p j ∘ E₁) (digitAt p j ∘ E₂)) :=
      indepGt_3 (zModGt (coordGt_2.2 hE)) (fun a => a.2 = 0)
        (fun _ _ e => Prod.ext (e (0, 0) rfl) (e (1, 0) rfl)) fun _ _ e =>
          Prod.ext (e (0, Fin.last j) (Fin.ne_of_val_ne hj.ne')) (e (1, Fin.last j) (Fin.ne_of_val_ne hj.ne'))
    have topInProof_2 := matrixConditionGtIndicatorIdentity D first hC C s
    have fix := submoduleMatrixGtIndicatorIdentity_2 D first hC C s
    have fix' := submoduleMatrixGtIndicatorIdentity_2 D last hA C s
    obtain ⟨LatticeSubmoduleCondition, int, -⟩ := (powEqIntegral_2 C).choose_spec
    refine ⟨D.indicatorIdentityIdentity first ind hC C _ (fun v _ => submoduleMatrixIndicatorIdentity D last hA v) s,
      (polynomialIffMatrixCondition ind topInProof_2 fix fix').2 (matrixConditionGtIndicatorIdentity D last hA C s), ?_⟩
    rw [powEqMatrix, matrixEqZero_3 ind topInProof_2 fix fix', indicatorIdentityEqIntegral D first hC, indicatorIdentityEqIntegral D last hA, mul_zero, add_zero,
      ← integral_add (int _ hC _ D.isFiniteMeasureEqReal.1 D.isFiniteMeasureEqReal.2.1) (int _ hA _ D.isFiniteMeasureEqReal.1 D.isFiniteMeasureEqReal.2.1)]
    refine integral_congr_ae (.of_forall fun μ => ?_)
    rcases indicatorBaseIdentity_2 η l μ with e | e <;> simp [e, LatticeSubmoduleCondition]

theorem spanUnivGeMatrixCondition_3 (h : IsAdmissibleWindow p η l) {ϱ : ℝ≥0} {γ} (hγ : IsBoundedWeight p γ) {q y : PrimePowerFiltrationRule W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (instValuationSubringMax : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (q L) (liftDigitFiltration D η l j ϱ γ L))
    (ny : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (y L) (liftDigitFiltration D η l j ϱ 0 L)) (C : Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ≤
        radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (fibZMod p C (lab q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ ⊞₂ indicatorIdentityZMod D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, IsPolarToInvariants (fibZMod p C (lab q y E₁ E₂) s ⊞₂ t • spanUniv_4 W (j + 1) ![E₁, E₂])) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.seven_le
  have low := lowInProof_2 (p := p) (η := η) (l := l) j
  obtain ⟨T, -, ind⟩ := isRatLeSqrt Unit (coordGt_2.2 hE).1
  obtain ⟨B, hB, -⟩ := (coordGt_2.2 hE).rangeIdentity ind.symm
  obtain ⟨hyInProof_2, topInProof, hMatrixConditionIdentity_5, hTopKeep, -, keep⟩ := existsSpanUnivMatrixCondition (W := W) (coordGt_2.2 hE) hB
  obtain ⟨V', hDistLeMulOfLe, nV, hMatrixConditionIdentity_8, singleIdentity_26⟩ := matrixConditionEqZero (D := D) (η := η) (l := l) hE hγ
  obtain ⟨aevalEqAlgebraMap, topInProof_2, hTopInProof_57⟩ := submoduleZModEqMatrixCondition (D := D) (η := η) (l := l) hE hγ C s
  have isOpenMemTarget : ∀ v ∈ C, IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (lab q y E₁ E₂ v)
      (submoduleZMod_112 D η l γ E₁ E₂ v ⊞₂ ϱ • onePointZMod_13 D η l j E₁ E₂) := fun v _ => by
    obtain ⟨u₁, lamSubmodule, -⟩ := indepIff.1 (zModInfty hE v).1
    obtain ⟨w₁, w₂, -⟩ := indepIff.1 (submoduleZMod_50 v hE)
    obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity D (coordGt_2.2 (submoduleZMod_50 v hE))
    have := transcendentalEqAdjoin v hE hp (exactsConst hγ) (exactsConst (γ := 0) (IsBoundedWeight.const 0)) (hq.aevalEqU u₁) (hy.aevalEqU lamSubmodule)
      (instValuationSubringMax _ u₁) (ny _ lamSubmodule)
    rw [addIdentity_1092, addIdentityLtOrGeEq,
      (spanRangeIdentity (γ' := ϱ • indicatorBaseLow η l j) (indicatorBaseComputableGt hγ j) (fun i => (low i).smul ϱ) 0 w₁).1,
      (spanRangeIdentity low low ϱ w₁).2.1, (spanRangeIdentity low low ϱ w₂).2.1] at this
    rwa [submoduleZModIdentity_31 hE v, boxIdentity, ← spanInProof_19.flat.elimInProof (x := submoduleZMod_112 D η l γ E₁ E₂ v) (spanInProof_19.onePointZModMem (indicatorBaseComputableGt hγ j)).1
      (spanInProof_19.flat.smul ϱ _ (spanInProof_19.onePointZModMem low).1) (spanInProof_19.flat.smul ϱ _ (spanInProof_19.onePointZModMem low).2)]
  have cone := (coneSmul W.mass topInProof).cone
  have comapBoundZeroLeOneLe : ∀ v ∈ C, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 (submoduleZMod_112 D η l γ E₁ E₂ v ⊞₂ ϱ • onePointZMod_13 D η l j E₁ E₂) := by
    intro v _
    have pr : ∀ i, IsDeterminedBy (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) fun ω α => digitAt p i (![E₁, E₂] α ω) :=
      fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
    have line : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (δ i)) → ∀ v, digitFiltration D _ δ (submoduleZMod_52 E₁ E₂ v) ∈
        {x | L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 x} := fun hδ v => cone.spanInProof fun i hi => by
      have hi := Finset.mem_range.1 hi
      rw [zModIdentity_35 _ _ _ hi]
      exact keep i hi _ ((submoduleMatrixIndicatorIdentity D (zMod_31 hE hi) (hδ i) v).mono (pr i))
    refine cone.box _ (line (indicatorBaseComputableGt hγ j) v) _ (cone.smul _ _ ?_)
    rw [submoduleZModIdentity_31 hE OnePoint.infty]
    refine cone.box _ (line low _) _ (cone.spanInProof fun i hi => keep i (Finset.mem_range.1 hi) _ ?_)
    exact ((D.eqv _ (low i)).aevalEqU ((indepIff.1 hE).1.comp (zModZMod (Finset.mem_range.1 hi)))).mono
      fun _ _ e => congrFun e 0
  have eq : fibZMod p C (fun v => submoduleZMod_112 D η l γ E₁ E₂ v ⊞₂ ϱ • onePointZMod_13 D η l j E₁ E₂) s =
      indicatorIdentityZMod D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ := by
    rw [cardIdentity_13 hDistLeMulOfLe fun v _ => (singleIdentity_26 v).1, aevalEqAlgebraMap]
  have sq : radius (indicatorIdentityZMod D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p := by
    have supportIdentity : conePairing (indicatorIdentityZMod D η l j γ C E₁ E₂ s) (onePointZMod_13 D η l j E₁ E₂) = 0 := by
      rw [← aevalEqAlgebraMap, matrixIdentity, matrixIdentity_174 hDistLeMulOfLe fun v _ => (singleIdentity_26 v).1]
      exact Finset.sum_eq_zero fun v _ => (singleIdentity_26 v).2
    rw [powEqMatrix, matrixIdentity_2, supportIdentity, hTopInProof_57, valuationIdentity_3, mul_pow, powEqMul_82 hE h, D.measureIdentity_2 hp]
    push_cast
    ring
  obtain ⟨le, valuationIff_2⟩ := cardInProof_25 topInProof C comapBoundZeroLeOneLe isOpenMemTarget s
  have hTopIdentity_54 := cardIdentityCard topInProof comapBoundZeroLeOneLe s
  rw [eq] at le valuationIff_2 hTopIdentity_54
  rw [← sq, boxMidIdentityEq (_ • _)]
  refine ⟨pow_le_pow_left₀ (valueNonneg _) le 2, fun ge h3 hs => ?_⟩
  have hDistEqBy_20 := valuationIff_2 ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 ge) h3 hs
  refine ⟨hDistEqBy_20, hDistEqBy_20.topInProof_2 topInProof hTopIdentity_54 (matrixCondition_5 hDistLeMulOfLe nV hMatrixConditionIdentity_8 topInProof_2 (aevalEqAlgebraMap ▸ cardIdentityCard hDistLeMulOfLe (fun v _ => (singleIdentity_26 v).1) s) _).1
    fun u hu => ?_⟩
  exact (matrixIdentity_97 topInProof (hMatrixConditionIdentity_5.imp_right FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft) (hTopKeep.imp_right FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft) hu).imp_right And.left

end ArithmeticProofFramework.ResidueGeometry

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ZModOnePoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanUnivGeMatrixCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixLeMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem spanUnivIdentity {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : spanUniv_4 W n (fun α => natDegreeNeEval (g α) E) = spanUniv_4 W n E ∧
      spanUniv_4 W n E = boxSum (Finset.range n) fun i => entropyFiltration W fun ω α => lowDigits p i (E α ω) :=
  ⟨(mapSumMapMulGt E hg).subgroupInProof_22 hE, spanUnivEqSpan hE⟩
theorem existsSpanUnivMatrixCondition_2 {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {B : FamElimInrDepNilData}
    (hB : B.Is fun ω α => E α ω) : ∃ hyInProof_2, L2Filtration.IsOpposite (spanUniv_4 W n E) hyInProof_2 ∧ (IsPolarToInvariants (spanUniv_4 W n E) ∧ B.subringInProof_3 (spanUniv_4 W n E)) ∧
      (IsPolarToInvariants hyInProof_2 ∧ B.subringInProof_3 hyInProof_2) ∧ (∀ y, B.subalgebraMvPolynomial W y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y) ∧
      ∀ i < n, ∀ y, IsFixedByStabilizer (fun ω α => digitAt p i (E α ω)) y → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W n E) hyInProof_2 y :=
  existsSpanUnivMatrixCondition hE hB
theorem chartImpl {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, IsBoundedWeight p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, IsFixedByStabilizer (natDegreeNeEval (g α) E) (x α))
    (h : ∀ α, IsAsymptotic (truncEntropySum W (n + 1) (natDegreeNeEval (g α) E)) (x α) (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (g α) E))) (hp : 3 ≤ p) :
    IsAsymptotic (spanUniv_4 W (n + 1) E) (boxSum Finset.univ x) (boxSum Finset.univ fun α =>
      boxSum (Finset.range (n + 1)) fun i => D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E)) := by
  have e : ∀ α, (boxSum (Finset.range (n + 1)) fun i => D.weightedFiltration (γ α i) (submoduleZMod_14 i (g α) E)) =
      digitFiltration D (n + 1) (γ α) (submoduleZMod_33 (g α) E) :=
    fun α => spanIdentity fun i hi => by rw [zModEqSubmoduleZMod _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using spanUnivGtAdd hE hg hγ hx h hp
theorem spanUnivIff {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : IsFixedByStabilizer (fun ω β => E (i β) ω) x) (hy : IsFixedByStabilizer (fun ω β => E (i β) ω) y) :
    IsAsymptotic (spanUniv_4 W n E) x y ↔ IsAsymptotic (spanUniv_4 W n (E ∘ i)) x y := by
  rw [IsAsymptotic, IsAsymptotic, spanUnivIdentity_3 hE i hx hy]
theorem spanUnivGeMatrixCondition_2 (h : IsAdmissibleWindow p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : IsBoundedWeight p γ) {q y : PrimePowerFiltrationRule W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (instValuationSubringMax : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (q L) (liftDigitFiltration D η l j ϱ γ L))
    (ny : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (y L) (liftDigitFiltration D η l j ϱ 0 L)) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hE : IsUniformLocal (pairVariables E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ≤
        radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (fibZMod p C (lab q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ ⊞₂ indicatorIdentityZMod D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, IsPolarToInvariants (fibZMod p C (lab q y E₁ E₂) s ⊞₂ t • spanUniv_4 W (j + 1) ![E₁, E₂])) :=
  spanUnivGeMatrixCondition_3 hE h hγ hq hy instValuationSubringMax ny C s
theorem IsGoodRule.indZModGt (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) {c ϱ : ℝ≥0} (hLamBound_3 : c ≤ ϱ)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : shiftProj W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := isRatLeSqrt (ZMod (p ^ j)) hE.1
  have hEImpl : IsUniformLocal (pairVariables E E') := indepIff.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, hIndepEqInd⟩ := ind.symm.mvPolynomialDvdAeval hE fun a => Equiv.addRight a
  change IsUniformLocal fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at hIndepEqInd
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.isCenteredEquivariant.eqv g E hE]
  have fix := fun L hL => hG.isCenteredEquivariant.eqv.aevalEqU (E := L) hL
  rw [addIdentity_17 eqv c hEImpl]
  obtain ⟨mem, sq, -, -, close⟩ := projIdentity (submoduleMatrixIsClosed E).1 (submoduleMatrixIsClosed E).2 (ϱ • G E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω)
  have upper : radius (projFixedByStabilizer E (ϱ • G E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω)) ^ 2 ≤
      radius (c • G E) * radius (projFixedByStabilizer E (ϱ • G E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.matrixLeMul_3 hEImpl h hLamBound_3 mem
      rwa [boxMidIdentityEq (c • _)] at this
    | zero =>
      have zero : ∀ L, IsUniformLocal L → G L = 0 := fun L hL => iffDistEqZeroDistIdentity.1 (by simpa using hG.powEqFinrank h hL)
      have zero' : entropyFiltration W (fun ω => E ω + E' ω) = 0 := by rw [← spanRangeIdentity_2 (D := D) hL]; exact spanEqZero _
      rw [zero E' h₂, zero E hE, zero', RadialMetricAction.valueEqZero_10, RadialMetricAction.valueEqZero_10, boxEqTop, matrixEqZero_2, valueEqZero_8, zero_mul]
  have lower : radius (c • G E) ^ 2 ≤ conePairing (ϱ • G E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω) (c • G E) := by
    have mulIdentityNatAbs_2 : IsCenteredEquivariant (offWindowDigitFiltration D η l j) := spanRange_5 fun _ => (IsBoundedWeight.const 1).intermediateFieldGt (indicatorBase_2 (p := p) η l).1
    have subalgebraMatrixGt := (submoduleMatrixIsClosed _).1.smul c _ (mulIdentityNatAbs_2.eqv.aevalEqU hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le hLamBound_3, ← addIdentity_28, ← addIdentity_28, ← boxIdentity, ← boxIdentity, hG.flat E E' hEImpl]
    rw [← (hG.injectiveNotMemRange h hL).1, boxIdentity, (distIdentity_3 hIndepEqInd.symm ((hG.isCenteredEquivariant.isCentered _ h₂).smul ϱ)
      ((submoduleMatrixIsClosed _).1.smul ϱ _ (fix _ h₂)) ((submoduleMatrixIsClosed _).1.smul c _ (fix _ hL)) subalgebraMatrixGt).2, boxMidIdentityEq (ϱ • _), flat, matrixIdentity]
    have pos : ∀ u, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (c • G E) u := fun u hu => by
      rw [matrixIdentity_4]
      exact mul_nonneg c.2 (matrixNonneg hG.isCenteredEquivariant hG.flat hE hu)
    have e₁ := matrixBound (c • G E) (c • G E ⊞₂ ϱ • G E') (c • offWindowDigitFiltration D η l j fun ω => E ω + E' ω)
    have e₂ := matrixBound (c • G E) (c • G E) (ϱ • G E')
    rw [matrixEqPow] at e₂
    linarith [pos _ (subalgebraMatrixGt.impMono hL.1), pos _ (((submoduleMatrixIsClosed _).1.smul ϱ _ (fix _ h₂)).impMono h₂.1)]
  have := close _ ((submoduleMatrixIsClosed E).1.smul c _ (fix E hE))
  rw [projFixedByStabilizer] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (radius (c • G E) - radius (proj {y | IsFixedByStabilizer E y} (ϱ • G E' ⊞₂ c • entropyFiltration W fun ω => E ω + E' ω)))]
theorem IsGoodRule.addIdentity_122 (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G) {c ϱ : ℝ≥0} (hLamBound_3 : c ≤ ϱ)
    {E : MixedSampleSpace → ZMod (p ^ (j + 1))} {E' : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal (pairVariables E E')) :
    projFixedByStabilizer E (c • entropyFiltration W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • lowDigitExtension G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hE
  have split : IsUniformLocal (pairVariables (digitAt p 0 ∘ E) (down p j ∘ E)) :=
    h₁.comp (uniqueApplySymmApply (Equiv.ofBijective _ (bijectiveGtZMod_2 j)))
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 split
  have back : IsDeterminedBy E (pairVariables (digitAt p 0 ∘ E) (down p j ∘ E)) := fun _ _ e => (bijectiveGtZMod_2 j).1 e
  have univInProof_6 : IsDeterminedBy (pairVariables (digitAt p 0 ∘ E) (down p j ∘ E)) E := fun _ _ e => by simp [e]
  have hAlgebraicIndependentIdentity_3 : Indep (digitAt p 0 ∘ E) (pairVariables E' (down p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) univInProof_6).elimInProof ind).2
  have hIndepEqMono_15 : Indep (down p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (hIndepEqMono_15.mvPolynomialDvdAeval u₁ fun a => Equiv.addRight a).1
  change IsUniformLocal fun ω => (down p j ∘ E) ω + E' ω at hL
  have low : IsDeterminedBy (fun ω => (down p j ∘ E) ω + E' ω) (pairVariables E' (down p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have iooCarrier : entropyFiltration W (fun ω => E ω + up p j (E' ω)) = entropyFiltration W (digitAt p 0 ∘ E) ⊞₂ entropyFiltration W fun ω => (down p j ∘ E) ω + E' ω := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (hAlgebraicIndependentIdentity_3.mono (fun _ _ e => e) low)).1]
    refine leAntisymmSetoidBoundEq (fun ω ω' e => (bijectiveGtZMod_2 j).1 ?_) fun ω ω' e => ?_
    · simp only [addEqZMod]
      exact e
    · have := congrArg (fun a => (digitAt p 0 a, down p j a)) e
      simp only [addEqZMod] at this
      exact this
  have n₀ := (matrixCondition (W := W) u₀.1).smul c
  have f₀ := (submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 (W := W) u₀.1)
  have fL := (submoduleMatrixIsClosed _).1.smul c _ ((submoduleMatrix_3 (W := W) hL.1).mono low)
  have subgroupInProof_16 := (submoduleMatrixIsClosed (pairVariables E' (down p j ∘ E))).1.smul ϱ _ ((hG.isCenteredEquivariant.eqv.aevalEqU h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.isCenteredEquivariant.eqv g E hE]
  rw [iooCarrier, boxIdentity, ← (distIdentity_3 hAlgebraicIndependentIdentity_3 n₀ f₀ fL subgroupInProof_16).2, projMonoEq back univInProof_6,
    distBoundUIdentityEq hAlgebraicIndependentIdentity_3 (fun _ _ => congrArg Prod.snd) n₀ f₀ ((submoduleMatrixIsClosed _).1.box _ fL _ subgroupInProof_16), boxMidIdentityEq _ (ϱ • _),
    ← addIdentity_17 eqv c (indepIff.2 ⟨u₁, h₂, hIndepEqMono_15⟩), hG.indZModGt h hLamBound_3 u₁, lowDigitExtension, boxIdentity]

end ArithmeticProofFramework.ResidueGeometry

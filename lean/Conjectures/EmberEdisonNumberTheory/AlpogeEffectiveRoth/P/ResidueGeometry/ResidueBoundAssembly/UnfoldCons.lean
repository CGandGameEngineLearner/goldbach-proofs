import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace ArithmeticCondition_77

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem matrixIdentity_15 (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  rw [conePairing, powEqMatrix, distIdentity_4, conePairing]; ring

theorem distIdentity_90 (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [integrableOnEqIoi, integrableOnEqIoi x y, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity (x ⊞₂ y) x, matrixIdentity_15]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type}

theorem distIdentity_65 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : IsPolarToInvariants a) (hb : IsPolarToInvariants b)
    (hab : IsPolarToInvariants (a ⊞₂ b)) (fa : IsFixedByStabilizer Z a) (fb : IsFixedByStabilizer Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' := by
  obtain ⟨B, hB, hB'⟩ := h.rangeIdentity
  have flat := smulBoxIdentityGe a b
  refine (distIdentity_23 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.existsMvPolynomialAeval hB') (hy'.existsMvPolynomialAeval hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨isClosedMatrixCondition ha hb hab (fun q hq => ⟨ha.matrixEqZero_10 (fa.monoSubsetUnionLeft h.1) hq, hb.matrixEqZero_10 (fb.monoSubsetUnionLeft h.1) hq⟩) c d,
    (subringIsClosed B).1.box _ ((subringIsClosed B).1.smul c _ (fa.on hB)) _ ((subringIsClosed B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem submoduleIndepToFunGt_2 {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E₁ E₂)) :
    IsUniformLocal (pairVariables (fun ω => -E₂ ω) (isHomogeneousMemAlgebraMap E₁ E₂ 0)) := by
  have := ExportDependsOnTheory.submoduleIndep h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [isHomogeneousMemAlgebraMap, pairVariables]

theorem lamSubmoduleInd {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (h : IsUniformLocal (pairVariables E₁ E₂)) :
    IsUniformLocal (pairVariables E₂ (isHomogeneousMemAlgebraMap E₁ E₂ (-1))) ∧ IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ 0) (isHomogeneousMemAlgebraMap E₁ E₂ (-1))) := by
  obtain ⟨hComapEqHB, lamSubmodule, ind⟩ := indepIff.1 (SrcSubMembershipConstSrcData.shiftZMod h (-1))
  obtain ⟨powMemMem, indA⟩ := DependsOnIndATheory.shift lamSubmodule ind.symm fun c => c
  have e : (fun ω => E₂ ω + isHomogeneousMemAlgebraMap E₁ E₂ (-1) ω) = isHomogeneousMemAlgebraMap E₁ E₂ 0 := funext fun ω => by simp [isHomogeneousMemAlgebraMap]
  rw [e] at powMemMem indA
  exact ⟨indepIff.2 ⟨lamSubmodule, hComapEqHB, ind.symm⟩, indepIff.2 ⟨powMemMem, hComapEqHB, indA⟩⟩

variable (T : TowerConstantsImpl W n l η)

theorem addIdentity_357 (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : IsCenteredEquivariant fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (hAddGt : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂)) (σ : ℤ) :
    aevalNeIdeal T j E₁ E₂ 0 ⊞₂ aevalNeIdeal T j E₁ E₂ (-1) =
      toNNRealSubmodule_2 η l • ((T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ T.G j (isHomogeneousMemAlgebraMap E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (MixedSampleSpace → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := isHomogeneousMemAlgebraMap E₁ E₂ 0
  set B := isHomogeneousMemAlgebraMap E₁ E₂ (-1)
  obtain ⟨algebraMapInProof_155, hAB⟩ := lamSubmoduleInd hE
  obtain ⟨u₁, lamSubmodule, -⟩ := indepIff.1 hE
  obtain ⟨powMemMem, hComapEqHB, hHBIdentity⟩ := indepIff.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (submoduleIndepToFunGt_2 hE)
    rw [T.hLe_22 j hj.le E₂ lamSubmodule] at this
    rw [boxMidIdentityEq, ← this, boxMidIdentityEq]
    congr 2
    funext ω
    simp [B, isHomogeneousMemAlgebraMap]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ algebraMapInProof_155
    rw [boxMidIdentityEq, ← this, boxMidIdentityEq]
    congr 2
    funext ω
    simp [A, isHomogeneousMemAlgebraMap]
  have h₂ := (distIdentity_2 hHBIdentity ((T.eqvReflSubmoduleMatrix (j + 1) hj).isCentered A powMemMem) ((T.eqvReflSubmoduleMatrix j hj.le).isCentered A powMemMem) (hU.isCentered A powMemMem)
    ((T.eqvReflSubmoduleMatrix (j + 1) hj).eqv.aevalEqU powMemMem) ((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU powMemMem) ((T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU hComapEqHB)
    ((T.eqvReflSubmoduleMatrix (j + 1) hj).eqv.aevalEqU hComapEqHB)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← hAddGt _ _ algebraMapInProof_155]
    congr 2
    funext ω
    simp [A, isHomogeneousMemAlgebraMap]
  have step : ∀ t : ℤ, U (isHomogeneousMemAlgebraMap E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (isHomogeneousMemAlgebraMap E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← hAddGt _ _ (SrcSubMembershipConstSrcData.shiftZMod hE t)]
    congr 2
    funext ω
    simp [isHomogeneousMemAlgebraMap]; ring
  have shift : ∀ m : ℤ, U (isHomogeneousMemAlgebraMap E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [aevalNeIdeal, TranscendentalAevalCondition.lab, TranscendentalAevalCondition.addIdentity_35]
  rw [← boxIdentity, h₀, h₁, boxMidIdentityEq (T.G (j + 1) B), h₂, boxMidIdentityEq (T.G j B)]
  change toNNRealSubmodule_2 η l • (U A ⊞₂ U B) = toNNRealSubmodule_2 η l • (U (isHomogeneousMemAlgebraMap E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, boxMidIdentityEq, hσ]
end Tower

end ArithmeticCondition_77

theorem unfoldCons : ArithmeticCondition_77 := by
  unfold ArithmeticCondition_77 PrimeNeZeroCondition_38
  intro cons p _ _ submoduleInProof_29 n j η l S E₁ E₂ σ hparImpl hToAIdentity hj hE
  obtain ⟨hle, hU, hAddGt⟩ := cons S hparImpl hToAIdentity hj
  obtain ⟨affineInProof, lamSubmodule, iL⟩ := indepIff.1 (SrcSubMembershipConstSrcData.shiftZMod hE σ)
  rw [ArithmeticCondition_77.addIdentity_357 S.T hj hle hU hAddGt hE σ]
  simp only [aevalNeIdeal, TranscendentalAevalCondition.lab, TranscendentalAevalCondition.addIdentity_35]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [hparImpl.eta_lt, hparImpl.two_le_l, hparImpl.eta_pos]
  have hw : 0 ≤ windowMass η := by linarith [hparImpl.expBound_2.1, hparImpl.eta_pos]
  have hN : ((toNNRealSubmodule_2 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have sumLeMul := (S.T.hPowEqMul (j + 1) hj _ affineInProof).1
  have nb := (S.T.hPowEqMul j hj.le _ affineInProof).1
  have n₀ := (S.T.hPowEqMul j hj.le _ lamSubmodule).1
  have n₁ := (S.T.hPowEqMul (j + 1) hj _ lamSubmodule).1
  have hDistIdentity_8 : dist (S.T.G j (isHomogeneousMemAlgebraMap E₁ E₂ σ)) (S.T.G (j + 1) (isHomogeneousMemAlgebraMap E₁ E₂ σ)) ^ 2 = windowMass η := by
    simpa [toNNRealInProof_10] using (S.T.toNNRealEqPow j hj 0 ⟨le_rfl, zero_le_one⟩ _ affineInProof).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = windowMass η := by
    simpa [toNNRealInProof_10] using (S.T.toNNRealEqPow j hj 0 ⟨le_rfl, zero_le_one⟩ _ lamSubmodule).2.2
  have span := fun x x' y y' : S.W.M.F => ArithmeticCondition_77.distIdentity_65 (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.eqvReflSubmoduleMatrix (j + 1) hj).isCentered _ affineInProof) ((S.T.eqvReflSubmoduleMatrix j hj.le).isCentered _ affineInProof)
    (hU.isCentered _ affineInProof) ((S.T.eqvReflSubmoduleMatrix (j + 1) hj).eqv.aevalEqU affineInProof) ((S.T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU affineInProof)
  have f₀ := (S.T.eqvReflSubmoduleMatrix j hj.le).eqv.aevalEqU lamSubmodule
  have fU := hU.eqv.aevalEqU lamSubmodule
  have hq : sumIdentity_16 η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * windowMass η) := by
    rw [sumIdentity_16, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [matrixIdentity_9, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, ArithmeticCondition_77.matrixIdentity_15,
      boxMidIdentityEq (S.T.G (j + 1) E₂), ArithmeticCondition_77.matrixIdentity_15, conePairing, conePairing, hN, hq, sumLeMul, nb, n₀, n₁, dist_comm, hDistIdentity_8, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (toNNRealSubmodule_2 η l), mul_comm (2 : ℝ≥0), ← smul_smul, RadialMetricAction.distIdentity, boxIdentity, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((submoduleMatrixIsClosed E₂).1.smul 2 _ f₀)).1, ArithmeticCondition_77.distIdentity_90,
      boxMidIdentityEq (S.T.G (j + 1) E₂), ArithmeticCondition_77.distIdentity_90, hN, dist_comm, hDistIdentity_8, d₀]
    ring
end Arithmetic.E.WidthExponentTheory

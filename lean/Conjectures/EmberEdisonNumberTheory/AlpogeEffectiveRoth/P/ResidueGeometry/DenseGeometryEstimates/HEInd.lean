import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

private theorem bijectiveIffHasInverseGt {α β : Type} [Fintype α] [Fintype β] {V : MixedSampleSpace → α} (h : IsUniformLocal V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : IsUniformLocal fun ω => f (V ω) :=
  IndepIsDenseTheory.equivOfBijective h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem hyEq {Γ Δ : Type} {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [boxMidIdentityEq y' (x ⊞₂ y), (distIdentity_3 h hN hx hy hy').2]

theorem hEInd : PrimeNeZeroCondition_52 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt (ZMod (p ^ (j + 1))) hE.1
  have u : IsUniformLocal (pairVariables E E') := indepIff.2 ⟨hE, hEImpl, ind.symm⟩
  obtain ⟨κ, hκ⟩ := zModIdentity_20 (p := p) j
  have four : IsUniformLocal fun ω => ((digitAt p 0 (E ω), digitAt p 0 (E' ω)), (down p j (E ω), down p j (E' ω))) :=
    (IndepIsDenseTheory.equivOfBijective u ((bijectiveGtZMod_2 j).prodMap (bijectiveGtZMod_2 j))).comp
      (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _))
  let N : MixedSampleSpace → ZMod p := digitAt p 0 ∘ E
  let N' : MixedSampleSpace → ZMod p := digitAt p 0 ∘ E'
  let L : MixedSampleSpace → ZMod (p ^ j) := down p j ∘ E
  let L' : MixedSampleSpace → ZMod (p ^ j) := down p j ∘ E'
  let S : MixedSampleSpace → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : IsUniformLocal (pairVariables N (pairVariables N' (pairVariables L' S))) := bijectiveIffHasInverseGt four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : IsUniformLocal (pairVariables N' (pairVariables N (pairVariables S L'))) := bijectiveIffHasInverseGt four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : IsUniformLocal (pairVariables N (pairVariables N' (pairVariables L L'))) := bijectiveIffHasInverseGt four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨iccSelf, hA₁, iA⟩ := indepIff.1 hA
  obtain ⟨hIndepIff_12, hA₂, hIndepIdentity_7⟩ := indepIff.1 hA₁
  obtain ⟨hIndepIffIdentity_5, uS, -⟩ := indepIff.1 hA₂
  obtain ⟨-, hB₁, iMemRules⟩ := indepIff.1 hB
  obtain ⟨-, -, iB'⟩ := indepIff.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := indepIff.1 hC
  obtain ⟨-, hMonoIdentity_10, fractionRing_15⟩ := indepIff.1 hC₁
  obtain ⟨hIndepIffAddGt, -, hFilterIdentity_5⟩ := indepIff.1 (IndepIsDenseTheory.addGt_2 u)
  have hAddIdentity_76 : IsDeterminedBy (pairVariables N' fun ω => E ω + E' ω) (pairVariables N' (pairVariables N S)) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (bijectiveGtZMod_2 j).1 ?_⟩
    simp only [Prod.mk.injEq, zModIdentity_5, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have hAddIdentity_95 : IsDeterminedBy (pairVariables N' (pairVariables N S)) (pairVariables N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pairVariables, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (digitAt p 0) e.2
    have h := congrArg (down p j) e.2
    rw [zModIdentity_5, zModIdentity_5, e.1] at d
    have matrixInProof_52 := add_right_cancel d
    rw [hκ, hκ, e.1, matrixInProof_52] at h
    exact ⟨e.1, matrixInProof_52, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (moveVar g E)
    rw [smul_comm, hq.eqv g E hE]
  have hEqvIdentity_2 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (indepIff (E := digitAt p 0 ∘ E) (E' := down p j ∘ E)).1
      (IndepIsDenseTheory.equivOfBijective hE (bijectiveGtZMod_2 j))
    show g • ρ • pre R q E = ρ • pre R q (moveVar g E)
    rw [smul_comm, pre, pre, isometrySmulLipschitzWithEq, smul_comm g R, locIdentity g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := entropyFiltration W N'
  set Q := ρ • q L'
  set F' := l • entropyFiltration W fun ω => E ω + E' ω with hF'
  have sumLeMul : IsPolarToInvariants a := matrixCondition hIndepIff_12.1
  have fa : IsFixedByStabilizer N' a := submoduleMatrix_3 hIndepIff_12.1
  have nb : IsPolarToInvariants (l • entropyFiltration W N) := (matrixCondition iccSelf.1).smul l
  have fb : IsFixedByStabilizer N (l • entropyFiltration W N) := (submoduleMatrixIsClosed N).1.smul l _ (submoduleMatrix_3 iccSelf.1)
  have traceEqZero : IsFixedByStabilizer S (l • entropyFiltration W S) := (submoduleMatrixIsClosed S).1.smul l _ (submoduleMatrix_3 uS.1)
  have mvPolynomialEval_2 : IsFixedByStabilizer L' Q := (submoduleMatrixIsClosed L').1.smul ρ _ (hq.eqv.aevalEqU hIndepIffIdentity_5)
  have hLamEqLamSubmodule : IsPolarToInvariants F' := (matrixCondition hIndepIffAddGt.1).smul l
  have submoduleZMod_2 : IsFixedByStabilizer (fun ω => E ω + E' ω) F' := (submoduleMatrixIsClosed _).1.smul l _ (submoduleMatrix_3 hIndepIffAddGt.1)
  have isBigOInProof : IsDeterminedBy N' E' := fun _ _ e => congrArg (digitAt p 0) e
  have hPre : IsDeterminedBy L' E' := fun _ _ e => congrArg (down p j) e
  have hSubmoduleMatrixEqSmul_5 : ∀ c : ℝ≥0, IsFixedByStabilizer N' (c • a) := fun c => (submoduleMatrixIsClosed N').1.smul c _ fa
  have submoduleZMod_11 : IsFixedByStabilizer E' (Q ⊞₂ s • a) := (submoduleMatrixIsClosed E').1.box _ (mvPolynomialEval_2.mono hPre) _ ((hSubmoduleMatrixEqSmul_5 s).mono isBigOInProof)
  have key : ρ • pre R q E' ⊞₂ F' = l • entropyFiltration W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • entropyFiltration W S)) := by
    have hIndepEqMono_8 : Indep N' (pairVariables N S) := iMemRules.mono (DependsOnIndATheory.submoduleInjectiveSubmodule _) fun _ _ e => by
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • entropyFiltration W N ⊞₂ l • entropyFiltration W S) := by
      rw [hF', ← boxIdentity, ← boxIdentity, ← boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep (hFilterIdentity_5.symm.mono isBigOInProof (DependsOnIndATheory.submoduleInjectiveSubmodule _))).1,
        leAntisymmSetoidBoundEq hAddIdentity_76 hAddIdentity_95, (entropyFiltration_pair_and_orthogonal_of_indep hIndepEqMono_8).1, (entropyFiltration_pair_and_orthogonal_of_indep (iB'.mono (DependsOnIndATheory.submoduleInjectiveSubmodule _) (DependsOnIndATheory.submoduleInjective _ _))).1]
    have o₁ : IsDeterminedBy S (pairVariables N' (pairVariables L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : IsDeterminedBy N' (pairVariables N' (pairVariables L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have curInProof : IsDeterminedBy L' (pairVariables N' (pairVariables L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have hSubmoduleMatrixEqBox_2 : IsFixedByStabilizer (pairVariables N' (pairVariables L' S)) (l • entropyFiltration W S ⊞₂ l • a) := (submoduleMatrixIsClosed _).1.box _ (traceEqZero.mono o₁) _ ((hSubmoduleMatrixEqSmul_5 l).mono o₂)
    have hSubmoduleMatrixEqBox : IsFixedByStabilizer (pairVariables N' (pairVariables L' S)) (Q ⊞₂ s • a) := (submoduleMatrixIsClosed _).1.box _ (mvPolynomialEval_2.mono curInProof) _ ((hSubmoduleMatrixEqSmul_5 s).mono o₂)
    have prod := (distIdentity_2 hIndepIdentity_7 (sumLeMul.smul l) (sumLeMul.smul s) (by rw [addIdentity_5]; exact sumLeMul.smul _) (hSubmoduleMatrixEqSmul_5 l) (hSubmoduleMatrixEqSmul_5 s)
      (traceEqZero.mono (DependsOnIndATheory.submoduleInjective_2 _ _)) (mvPolynomialEval_2.mono (DependsOnIndATheory.submoduleInjective _ _))).2.2
    rw [pre, boxIdentity, smul_smul, boxMidIdentityEq _ Q, ← hs, ← ZeroSmulMetricSpaceTheory.addIdentity_100,
      boxMidIdentityEq (Q ⊞₂ s • a ⊞₂ l • a) F', boxMidIdentityEq (Q ⊞₂ s • a) (l • a),
      ← hyEq hFilterIdentity_5 hLamEqLamSubmodule submoduleZMod_2 ((hSubmoduleMatrixEqSmul_5 l).mono isBigOInProof) submoduleZMod_11, boxMidIdentityEq F' (l • a), split,
      hyEq iA nb fb (traceEqZero.mono o₁) ((hSubmoduleMatrixEqSmul_5 l).mono o₂), hyEq iA nb fb hSubmoduleMatrixEqBox_2 hSubmoduleMatrixEqBox, boxMidIdentityEq (l • entropyFiltration W S) (l • a),
      boxMidIdentityEq Q (s • a), prod, addIdentity_5, add_comm l s, boxMidIdentityEq (l • entropyFiltration W S) Q]

  have fU : IsFixedByStabilizer (pairVariables L L') (Q ⊞₂ l • entropyFiltration W S) := (submoduleMatrixIsClosed _).1.box _ (mvPolynomialEval_2.mono (DependsOnIndATheory.submoduleInjective_2 _ _)) _
    (traceEqZero.mono fun _ _ e => by simp only [pairVariables, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have hPre_5 : IsDeterminedBy E (pairVariables N L) := fun _ _ e => (bijectiveGtZMod_2 j).1 e
  have hPre_4 : IsDeterminedBy (pairVariables N L) E := fun _ _ e => by simp only [pairVariables, N, L, Function.comp, e]
  calc shiftProj W l (fun E => ρ • pre R q E) E = projFixedByStabilizer E (ρ • pre R q E' ⊞₂ F') := addIdentity_17 hEqvIdentity_2 l u
    _ = projFixedByStabilizer (pairVariables N L) (l • entropyFiltration W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • entropyFiltration W S))) := by rw [key, projMonoEq hPre_5 hPre_4]
    _ = l • entropyFiltration W N ⊞₂ projFixedByStabilizer L (Q ⊞₂ l • entropyFiltration W S) :=
      boxMonoEq iC fractionRing_15 (DependsOnIndATheory.submoduleInjective _ _) nb fb (sumLeMul.smul _) (hSubmoduleMatrixEqSmul_5 _) fU
    _ = pre l (shiftProj W l fun E => ρ • q E) E := by rw [pre, addIdentity_17 eqv l hMonoIdentity_10]

end Arithmetic.E.DenseGeometryEstimates

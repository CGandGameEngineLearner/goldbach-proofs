import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.DistConditionInr
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.AtomLeEval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.ForAllDataMemFlatMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.RuleUnfold
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.EvalLeMul

noncomputable section

namespace ExplicitBounds.DepSmallCondition
open ArithmeticProofFramework Arithmetic
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

variable {T : Arithmetic.FinDecDepRulesData} {s : UltrafilterTendstoAtTopRepData} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem relEqZero_4 {𝔏 : Type} [Lattice 𝔏] [RealValuedLattice 𝔏] {a b : 𝔏} (hab : a ≤ b) :
    RealValuedLattice.rel a b = 0 := by
  simp [RealValuedLattice.rel, inf_eq_left.mpr hab]

private theorem NumberFieldOrderReductionCondition.arithmeticCarrierNonpos (L : NumberFieldOrderReductionCondition T s m dp w ε)
    {r : Arithmetic.SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.carrier} (h : S ≤ S') : L.arithmeticCarrier r f S S' ≤ 0 := by
  simpa [relEqZero_4 h] using L.rulesInProof_2 r hr f hf S S'

private theorem ArithmeticPowBoundExpBoundValueData.logBound_2 (h : ArithmeticPowBoundExpBoundValueData T s m) : 1 ≤ m := by
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
  have h1 := h.hOneLeMul
  norm_num [h0] at h1

theorem NumberFieldOrderReductionCondition.atomLeMul (L : NumberFieldOrderReductionCondition T s m dp w ε) (h : ArithmeticPowBoundExpBoundValueData T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : Arithmetic.SubmoduleAtomRulesData T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V) (hf : f ∈ r.pl) :
    L.arithmeticCarrier r f (L.subInProof_57 T true (.atom (.t r.z {f.ϖ} r.θ)))
      (L.subInProof_57 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := h.logBound_2
  have hOneIdentity_26 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : submoduleInProof_6 (DepCarrier T) := G.UltrafilterTendstoAtTopRepData.M T.dep s
  set O : submoduleInProof_6 (DepCarrier T) := G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s
  set Y : submoduleInProof_6 (DepCarrier T) := .atom (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s ((r.z, true) : ExplicitBoundsCarrier_8 T) {f.ϖ}
      r.θ)
  set Y' : submoduleInProof_6 (DepCarrier T) := .atom (G.UltrafilterTendstoAtTopRepData.isOpenMemTarget T.dep s (0 : ExplicitBoundsCarrier_8 T) {f.ϖ} (f.g +
      r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).ForAllDataInProof
      (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T (some r.z) a) :=
    distConditionInr T s m h r.z {f.ϖ} r.θ
      ((ruleHsize T h.valueInProof_2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).ForAllDataInProof
      (fun a => DepCarrier.NatAbsMinCondition T m a ∧ DepCarrier.depCarrier T none a) :=
    distConditionMono T s m h (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
      ⟨((ruleUnfold_2 T h.valueInProof_2 r hr).2 f hf).2, h.valueInProof_2.zero⟩
  have hsZ : subalgebraMvPolynomial_2 (M ⊓ Y) + subalgebraMvPolynomial_2 O ≤ 7 * m ^ 2 * 1 :=
    cardOneLePow T s m h true (.atom (.t r.z {f.ϖ} r.θ))
  have hSMemO : subalgebraMvPolynomial_2 M + subalgebraMvPolynomial_2 Y' + subalgebraMvPolynomial_2 O ≤ 7 * m ^ 2 * 1 :=
    cardOneLePow T s m h false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  have cardBound_14 := L.evalLeMul_3 hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 (by omega)
  have cardBound_43 := L.evalLeMul_3 hε none M Y' hAO.1.1 hAO.1.2 (by omega)
  have isOpenMemTarget : L.arithmeticCarrier r f (Y.eval L.value) (Y'.eval L.value) ≤ ε :=
    L.rulesInProof r hr f hf
  have split := L.hSubmoduleMembership_2 r hr f hf (M ⊓ Y) O
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have meet := L.hSubmoduleMembership r hr f hf M Y' (M.eval L.value ⊓ Y.eval L.value)
  have submoduleMemSupRightMem := L.hSMembership r hr f hf (M.eval L.value ⊓ Y.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value) (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value)
  have mulEqZero_8 := L.hSMembership r hr f hf (M.eval L.value ⊓ Y.eval L.value) (Y.eval L.value)
    (Y'.eval L.value)
  have h1 := L.arithmeticCarrierNonpos hr hf (le_sup_right (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h2 := L.arithmeticCarrierNonpos hr hf (le_sup_left (a := M.eval L.value ⊓ Y'.eval L.value)
    (b := O.eval L.value))
  have h3 := L.arithmeticCarrierNonpos hr hf
    (inf_le_left (a := M.eval L.value) (b := Y.eval L.value))
  have h4 := L.arithmeticCarrierNonpos hr hf
    (inf_le_right (a := M.eval L.value) (b := Y.eval L.value))
  simp only [submoduleInProof_6.evalIdentity_20] at cardBound_14 split
  have hLeTransIdentity_51 : ε ≤ w * ε := by nlinarith
  change L.arithmeticCarrier r f (M.eval L.value ⊓ Y.eval L.value ⊔ O.eval L.value)
    (M.eval L.value ⊓ Y'.eval L.value ⊔ O.eval L.value) ≤ 7 * w * ε
  linarith

theorem NumberFieldOrderReductionCondition.relBound_81 (L : NumberFieldOrderReductionCondition T s m dp w ε) (h : ArithmeticPowBoundExpBoundValueData T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : Arithmetic.SubmoduleAtomRulesData T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic.MatrixSubmoduleArithmeticAction T.ι T.V) (hf : f ∈ r.pl) :
    L.arithmeticCarrier r f (L.subInProof_57 T true r.S) (L.subInProof_57 T false (r.K T.o)) ≤
      dp r.z f.ϖ * (f.g * s.N) * (RealValuedLattice.rel (L.subInProof_57 T true r.S) (L.subInProof_57
          T false f.P) +
        RealValuedLattice.rel (L.subInProof_57 T true r.S) (L.subInProof_57 T true (.atom (.t r.z
            {f.ϖ} r.θ)))) +
        10 * w * ε := by
  set S := L.subInProof_57 T true r.S
  set K := L.subInProof_57 T false (r.K T.o)
  set P := L.subInProof_57 T false f.P
  set O := L.subInProof_57 T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set t := L.subInProof_57 T true (.atom (.t r.z {f.ϖ} r.θ))
  have hm := h.logBound_2
  obtain ⟨hMatrixIdentity_10, hRuleUnfoldValue⟩ := (ruleUnfold_2 T h.valueInProof_2 r hr).2 f hf
  have hLeRflIdentity_9 : subalgebraMvPolynomial_2 f.P ≤ T.k :=
    ((ruleHsize T h.valueInProof_2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP := distConditionMono T s m h f.P hMatrixIdentity_10
  have hO := distConditionMono T s m h (.atom (.t T.o {f.ϖ} (f.g +
      r.θ)))
    ⟨hRuleUnfoldValue, h.valueInProof_2.zero⟩
  have heightLeFinrank : subalgebraMvPolynomial_2 (submoduleDepCarrier T s false f.P) +
      subalgebraMvPolynomial_2 (submoduleDepCarrier T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w :=
              by
    have h1 := cardOneLePow T s m h false f.P
    have h2 := cardOneLePow T s m h false (.atom (.t T.o {f.ϖ} (f.g +
        r.θ)))
    have h3 : 7 * m ^ 2 * subalgebraMvPolynomial_2 f.P ≤ 7 * m ^ 2 * m :=
      Nat.mul_le_mul_left _ (hLeRflIdentity_9.trans h.submoduleMatrixBound)
    have h4 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    simp only [subalgebraMvPolynomial_2] at h2
    nlinarith
  have hValueIdentity_4 : P ⊓ O ≤ K := (atomLeEval T s L.value r).2 f hf
  have e1 := L.hSMembership r hr f hf S (P ⊓ O) K
  have e2 := L.rulesInProof_2 r hr f hf (P ⊓ O) K
  rw [relEqZero_4 hValueIdentity_4, mul_zero] at e2
  have e3Impl := L.hSubmoduleMembership r hr f hf (submoduleDepCarrier T s false f.P)
    (submoduleDepCarrier T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.hSMembership r hr f hf S t O
  have e5 := L.rulesInProof_2 r hr f hf S P
  have e6 := L.rulesInProof_2 r hr f hf S t
  have e7Impl := L.atomLeMul h hε hw r hr f hf
  have e8 := L.evalLeMul_3 hε none _ _ hP hO heightLeFinrank
  change L.arithmeticCarrier r f S (P ⊓ O) ≤ L.arithmeticCarrier r f S P + L.arithmeticCarrier r f S O +
    L.carrierInProof_8 P O at e3Impl
  change L.carrierInProof_8 P O ≤ 3 * w * ε at e8
  rw [mul_add]
  linarith

end ExplicitBounds.DepSmallCondition

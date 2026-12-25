module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.FramePre

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open LevelReduction

theorem dualNumber_3 (h₁ : PermCondition_2) (h₂ : SubmoduleSpanCondition_8) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := existsLogCard h₁ h₂
  obtain ⟨cp, hp⟩ := existsLogInjective_2
  obtain ⟨e', e8, par⟩ := existsMatrixIdentity ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, ofRealIdentity, c3Impl, ofNatCond, xC, W⟩ := restrictImpl_2 e'
  have htFinrankBound : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) e8).trans ofRealIdentity
  obtain ⟨C₁, polynomialMvPolynomial⟩ := maximalIdealIdentity c2 htFinrankBound ofNatCond xC c3Impl W
  obtain ⟨C₂, X⟩ := existsC (c2.trans ((Nat.le_self_pow (by omega) c).trans htFinrankBound)) polynomialMvPolynomial
  obtain ⟨C₃, Y⟩ := totalDegreeEqZero (by omega) c2 ofRealIdentity ofNatCond xC c3Impl W polynomialMvPolynomial
  obtain ⟨n₁, β, K', K0, q⟩ := impIntermediateField h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.x2Impl h.powBoundInProof_2
  obtain ⟨ε⟩ := detIdentityLtSum P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.ratFuncSubmodule h.l1 P.H.succ_pos h.addLePow_2 h.powerSeriesCardLe h.l2Impl
    (le_trans (by omega) h.expLeNorm) h.logLeMul h.addBound_3
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.SubmoduleMatrixCondition × Bool ⊕ Fin P.matrixInProof_10)
    (β := zMod P.T) (by simpa [add_assoc] using h.expLeNorm)
  have c0 : card Val.aevalEqZero_2.matrixInProof_55 = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@MatrixOverCondition Val.aevalEqZero_2) = 6561 := by rw [cardIdentity_33, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := L Val.aevalEqZero_2 P.D₁ 1 (P.l + 1) P.I₁ P.Co P.MatrixSubmoduleMvPolynomialCondition P.no (a * P.I₁ + 1) P.γ₁ P.mvPolynomialInProof_119
    Val.valInProof_9 h.oneMemPow h.powBoundInProof h.oneBound h.mulBoundInProof_4 h.powBoundInProof_18 h.powDivisibility_2 h.mulLePow_13 h.addBound_44 h.oneBound_53 h.powBoundInProof_69 le_rfl (cf ▸ h.addLtMvPolynomial)
  have countablePolynomial : card (P.matrixLst ⟨a, e, K, n₀, cp⟩ ε ψ cn).valuationSubringInProof = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.matrixInProof_10) := by simp
  refine midCells (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.addBound_49)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(unfoldFinsuppLe h.D0Impl h.D1 _).trans (isDedekindDomainHeightOneSpectrum z).1, (isDedekindDomainHeightOneSpectrum z).2⟩) (fun f hf => ?_)
    fun j => framePre h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.powBoundInProof_122 (cf ▸ h.mvPolynomialBound_5) h.addBound_84 h.addBound_77) ε ψ cn j
  exact frameLeCoreCondition (𝓛 := P.matrixLst ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.frameInProof _, P.logCondition_3, 1, 1, P.c₁, P.σ₁⟩)
    (hCardEqCardFin P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.TwoNegCondition))) h.y1Impl
      (countablePolynomial ▸ h.matrixBound_31) rfl h.powBoundInProof_152 h.powBoundInProof_147 h.D1 rfl (frameFlat_2 h) h.powBoundInProof_130 h.smallInProof_2 (countablePolynomial ▸ h.matrixLeCard_3)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.b1Impl h.b2Impl (by positivity) h.b3Impl h.addLePow_2 h.powerSeries h.powerSeriesCardLe
    h.b4Impl h.pointSubmoduleLePow

end
end ArithmeticProofFramework.DyadicCycleBound

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval)

namespace SubringArithmeticCondition_4

theorem powBoundInProof_172 {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)}
    {V : MixedSampleSpace → ℤ} (h : FilterPrimesPrimesCondition s E V) :
    IsUniformLocal (lowDigits p j ∘ E) ∧ eventProbability (fun ω => (lowDigits p j ∘ E) ω ≠ submoduleInProof_2 (p ^ j) V ω) ≤ s.J⁻¹ ^ 4 := by
  refine ⟨h.1.comp (polynomialIdentityZMod hj), (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hNeInProof heq => hNeInProof ?_).trans h.2⟩
  simp only [Function.comp_apply, lowDigits, submoduleInProof_2] at heq ⊢
  rw [heq, ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow p hj)]

end SubringArithmeticCondition_4

set_option maxRecDepth 2048 in
theorem arithmeticLeRfl_3 (resInProof_18 : SubringSubmoduleCondition) (resInProof_19 : SubringBMembershipCondition)
    (resInProof_21 : SubmoduleIndepCondition_2) (resInProof_24 : PrimeNeZeroCondition_35) : SubringArithmeticCondition_4 := by
  intro K A d C n a s _ _ _ 𝒮 Δ k j Q _ Z x v R B ς e δ b Y hA hs hk1Impl _ hj hQ hvImpl hR hB hsrc hY hper
  have ok := hs.ok
  have hL : Arithmetic.ScaleRegime.toAffinePoint_2 s := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.subIff_6 s ok
  obtain ⟨C₁, rfl, prodMulDistribHprod⟩ := Arithmetic.ScaleRegime.dLeIsRat (C₀ := 10) hA le_rfl 2 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨C₂, rfl, hproj⟩ := Arithmetic.ScaleRegime.bLeIsRat (n := n) (C₀ := 10) hA le_rfl 3
    (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  have hcop := Arithmetic.ScaleRegime.iffSubIffSubring.1
    (Arithmetic.ScaleRegime.isRelPrimeBind (n := n) (C₀ := 10) hA le_rfl 3 (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))) s ok
  rw [Arithmetic.ScaleRegime.iffSubIffSubring] at prodMulDistribHprod hproj
  have eqvInProof_55 : ∀ p, Eqv ((Y p).up n) := fun p g E hE => (hY p).1 g _ (hE.comp (polynomialIdentityZMod hj))
  have hJ2 : s.J ≤ s.J ^ 2 := le_self_pow₀ (hL.logBound_2.trans hL.J) two_ne_zero
  have hLamEqDivEqMulInv : s.lam ^ 138 ≤ s.J := (hL.derivIdealSheafIterate_pow_le (by have := K.hBeBound; omega)).trans ok.2.2.1
  have h3 : R + s.lam * sumIffAeval s ^ 2 + 2 ≤ s.lam ^ 3 := by
    linarith [hL.lamBound_10, hL.lamBound_7 (show 2 < 3 by omega), hL.oneLeLam 2]
  have hti : s.tiImpl 3 ≤ s.tiImpl 1 := hL.powLePowOfLeOneInvPosLe_2 (by omega)
  have hToNNRealEqBy_4 := hL.oneBound_14 3
  have key : ∀ V, MatrixPosCardBitsData s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n 10 k) →
      ∃ u, IsRat d u (R + s.lam * sumIffAeval s ^ 2 + 2) (B + s.lam ^ 138) ∧
        Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (ς + 2 * s.tiImpl 1) (e + δ + 4) u (fun p => (Y p).up n) V := by
    intro V elimSym_2 hV
    rcases isEmpty_or_nonempty (submoduleInProof_12 10 s.J) with hP | ⟨⟨p₀⟩⟩
    · exact ⟨v, hvImpl.mono (by linarith only [mul_nonneg hL.lamStrictBound.le (sq_nonneg (sumIffAeval s))]) (by linarith [hL.oneLeLam 138]),
        EvalGtNcardCondition.mono hper (by linarith [hL.valuePos_21 1]) fun p => isEmptyElim p⟩
    have hZImpl := (hsrc p₀).loc
    obtain ⟨g, -, hind⟩ := resInProof_21 (T := fun _ : MixedSampleSpace => ()) (AbsSubLeExpectEqSumDivCardTheory.indepGt hZImpl).symm elimSym_2.1
    set V' := moveVar g V
    have hIndepIdentity_27 : Indep V' Z := AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 hind fun _ _ e => congrArg Prod.fst e
    have hLocIdentity_20 : Loc V' := elimSym_2.1.locInProof g
    have hW : IsUniformLocal (mvPolynomialPolynomial_2 (x ∘ Z) V') := indepEquiv (hsrc p₀).valuationIdentity_2 (AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 hIndepIdentity_27.symm fun _ _ e => congrArg x e)
    have finsuppSingle_53 : Arithmetic.ScaleRegime.MatrixDerivationCondition s Q := by
      have hPowEqLeTrans_16 := (resInProof_19 hs).2.2.2.2.2.2.2
      have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
      have differentiableOnEqExp : Real.log Q ≤ Real.log (size n s 0) := Real.log_le_log hAevalGtElim (by exact_mod_cast hQ)
      have hAlgebraMapNeZero : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hs.order
      unfold Arithmetic.ScaleRegime.MatrixDerivationCondition
      nlinarith only [hPowEqLeTrans_16, differentiableOnEqExp, hAlgebraMapNeZero, hn]
    obtain ⟨v₁, hv₁, -, hZModIdentity_2⟩ := prodMulDistribHprod s ok _ v R B hW finsuppSingle_53 hvImpl (by linarith [hL.oneLeLam 2]) hB
    rw [show 3 * 2 + 11 = 17 from rfl] at hv₁
    obtain ⟨w, hw, -, hZModIdentity⟩ := hproj s ok 𝒮 V' v₁ _ _ (fun p => b p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W (mvPolynomialPolynomial_2 (x ∘ Z) V')) hLocIdentity_20 hv₁
      (by linarith) (by linarith [hL.derivIdealSheafIterate_pow_le (show 17 ≤ 138 by omega)])
    rw [show 30 * 3 + 47 = 137 from rfl] at hw
    have lift : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (ς + 2 * s.tiImpl 1) (e + δ + 4) w (fun p => (Y p).up n) V' := by
      refine EvalGtNcardCondition.mono ((hper.depGt hZModIdentity_2).depGt hZModIdentity) (by linarith) ?_
      rintro p ⟨⟨⟨hpe, hpd⟩, hp₁⟩, hp₂⟩ E hE
      obtain ⟨squarefreeInProof_10, hMaxEqBy⟩ := SubringArithmeticCondition_4.powBoundInProof_172 hj hE
      have isOpenMemTarget := resInProof_24 ((resInProof_18 hs) p).1 hj (hsrc p) (hY p) hpd V' hIndepIdentity_27
        (fun ω => by have := hV (g.1.symm ω); simp only [V', moveVar, Function.comp_apply]; linarith) _ squarefreeInProof_10 hMaxEqBy
      have hMvPolynomialEqK : (𝒮 p).evalEqZero_2 (b p ⊞₂ s.lamIdentity • entropyFiltration (𝒮 p).W (mvPolynomialPolynomial_2 (x ∘ Z) V')) =
          (𝒮 p).evalEqZero_2 (b p) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) (mvPolynomialPolynomial_2 (x ∘ Z) V') := by
        rw [LamDenseIsDenseLamData.coneIdentityMatrixEq, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.rangeStepEq _ hW.1]
      rw [hMvPolynomialEqK] at hp₂
      have hb := distBound (A.reduceFiltration p.1 v) (s.lamIdentity • entropyFiltration (A.res p.1) (mvPolynomialPolynomial_2 (x ∘ Z) V')) ((𝒮 p).evalEqZero_2 (b p))
        (s.lamIdentity • entropyFiltration (A.res p.1) (mvPolynomialPolynomial_2 (x ∘ Z) V'))
      rw [dist_self] at hb
      rw [← (𝒮 p).distIdentity_8] at isOpenMemTarget
      have := dist_triangle (A.reduceFiltration p.1 w) ((𝒮 p).evalEqZero_2 (eqvIndep Z x (b p) s.lamIdentity V')) ((𝒮 p).evalEqZero_2 ((Y p).up n E))
      have := dist_triangle (A.reduceFiltration p.1 v₁) (A.reduceFiltration p.1 v ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) (mvPolynomialPolynomial_2 (x ∘ Z) V'))
        ((𝒮 p).evalEqZero_2 (b p) ⊞₂ s.lamIdentity • entropyFiltration (A.res p.1) (mvPolynomialPolynomial_2 (x ∘ Z) V'))
      change dist _ ((𝒮 p).evalEqZero_2 (eqvIndep Z x (b p) s.lamIdentity V')) ≤ _ at hp₂
      change dist _ ((𝒮 p).evalEqZero_2 ((Y p) (lowDigits p.1 j ∘ E))) ≤ _ at isOpenMemTarget
      change dist _ ((𝒮 p).evalEqZero_2 ((Y p) (lowDigits p.1 j ∘ E))) ≤ _
      linarith
    refine ⟨g⁻¹ • w, (hw.g hA g⁻¹).mono (by linarith) ?_, ?_⟩
    · linarith [hL.lamBound_8 (show 17 < 138 by omega) (show 137 < 138 by omega)]
    · have back : moveVar g⁻¹ V' = V := funext fun ω => congrArg V (g.1.symm_apply_apply ω)
      simpa only [back] using lift.g eqvInProof_55 hLocIdentity_20 g⁻¹
  refine ⟨?_, key⟩
  have : NeZero (s.logHeightLeFinrank_2 n 10 k) := ⟨by have := s.leAddLeftLamIdentityLe n 10 k; omega⟩
  have elimSym_2 := (Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.coordBound (C₀ := 10) n le_rfl)) s ok k 0 hk1Impl
  obtain ⟨u, hu, lift⟩ := key _ elimSym_2 fun ω => by
    have := ZMod.val_lt (coordVar (s.logHeightLeFinrank_2 n 10 k) 0 ω)
    rw [lieLeNorm, abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  choose E₀ distInProof_12 using Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.arithmeticSubIff_6 s ok elimSym_2
  have isRelPrimeBind := hcop 𝒮 u _ _ (fun p => (Y p).up n (E₀ p)) hu h3 (by linarith)
  refine (lift.depGt isRelPrimeBind).mono (by linarith) fun p hp E hE => ?_
  obtain ⟨squarefreeInProof_10, -⟩ := SubringArithmeticCondition_4.powBoundInProof_172 hj (distInProof_12 p)
  obtain ⟨g, rfl⟩ := conj' squarefreeInProof_10.1 hE.1 fun c => (squarefreeInProof_10.2 c).trans (hE.2 c).symm
  rw [← (hY p).1 g _ squarefreeInProof_10, (polynomialIffIdentity g _).1]
  have := hp.1 _ (distInProof_12 p)
  have := hp.2
  linarith

end Arithmetic.E.DenseGeometryEstimates

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl)

private theorem arithmeticEq_12 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l : ℝ}
    (L : GoodRuleTower D η l) (j : ℕ) : logHeightLeFinrank_3 L 0 j = L.G j := by
  cases j <;> rfl

private theorem valueNonneg_31 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ windowMass η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem admRound (resInProof_18 : SubringSubmoduleCondition) (resInProof_19 : SubringBMembershipCondition) (admInProof : PrimeNeZeroCondition_2) :
    SubringArithmeticCondition_2 := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V mulEqCard hV
  have hs : Arithmetic.ScaleRegime.toAffinePoint_2 s := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.subIff_6 s adm.ok
  obtain ⟨hUnitAdm_4, hUnitAdm, -, unit, hUnitAdm_2, hUnitAdm_3, -, -⟩ := resInProof_19 adm
  obtain ⟨y, eqv, isOpenMemTarget, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have hJImpl := hs.J
  have hGLeLamIdentity := hs.lamIdentity
  have hbase : 1 ≤ s.algebraMapIdentity n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V mulEqCard fun ω => (hV ω).trans (by
    exact_mod_cast MvPolynomialReflMoveIntegerCases.prodLeDegree hbase (by unfold ex; omega))
  have hBMembershipIdentity_2 : (1 : ℝ) ≤ bMembership n a s := by exact_mod_cast hUnitAdm_4
  have hΘ : 1 ≤ mvPolynomialInProof_4 a s := by linarith
  have hε0 : 0 < inlEqOne n a s := hs.valuePos_4 _
  have hinv : (sumIffAeval s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hSubMemPow : inlEqOne n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : inlEqOne n a s ≤ √(sumIffAeval s * inlEqOne n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hMvPolynomialEqPowLePowRight : mvPolynomialInProof_4 a s ^ j ≤ mvPolynomialInProof_4 a s ^ n := pow_le_pow_right₀ hΘ hj
  have hClosedBallMembership : 0 ≤ mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s) := by positivity
  have hLogEqBy_41 : mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s) * mvPolynomialInProof_4 a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right hMvPolynomialEqPowLePowRight (Real.sqrt_nonneg (sumIffAeval s * inlEqOne n a s))
    nlinarith
  have hE0 : 0 < erImpl s a := hs.valuePos_4 a
  have hE1 : erImpl s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hEt : sumIffAeval s ^ a * erImpl s a = 1 := by
    rw [Arithmetic.ScaleRegime.erImpl, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : mvPolynomialInProof_4 a s * erImpl s a ^ 2 = sumIffAeval s ^ 2 := by
    calc mvPolynomialInProof_4 a s * erImpl s a ^ 2 = sumIffAeval s ^ 2 * (sumIffAeval s ^ a * erImpl s a) ^ 2 := by rw [mvPolynomialInProof_4]; ring
      _ = sumIffAeval s ^ 2 := by rw [hEt]; ring
  have hXE : mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s) * 10000 ≤ erImpl s a ^ 2 := by
    have : mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s) * sumIffAeval s ^ 2 ≤ erImpl s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have hMvPolynomialEqBy_3 : mvPolynomialInProof_4 a s ^ j * inlEqOne n a s ≤ mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have halImpl : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have hNormLeMul : 100 ≤ erImpl s a * s.lam := by
    have := adm.ok.powLeLam halImpl
    rw [pow_succ] at this
    nlinarith
  have hMvPolynomialEqBy_8 : mvPolynomialInProof_4 a s ^ j ≤ s.lam := by
    rw [mvPolynomialInProof_4, ← pow_mul]
    refine adm.ok.powLeLam ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : submoduleInProof_12 10 s.J, (DistSubmoduleCondition (mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s) * s.lam) (fun E => s.lamIdentity • (T.low p).G j E) (y p) ∧
      (DistSubmoduleCondition (mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s) * s.lam) (y p) fun E => s.lamIdentity • logHeightLeFinrank_3 (T.high p) (j - j) j E) ∧
      ∀ E, IsUniformLocal E → radius (polynomialIff (y p E)) ≤ 2 * (mvPolynomialInProof_4 a s ^ j * inlEqOne n a s * s.lam)) →
      ∀ E, IsUniformLocal E → dist (y p E) (s.lamIdentity • (T.low p).G j E) ≤ 3 / 5 * erImpl s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, arithmeticEq_12] at up
    have hEtaNeLeftNeZeroOfMul : 0 ≤ subringMembership s := by unfold subringMembership; positivity
    have hSubringMembershipEqPowLeOne : subringMembership s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have hbEq : (2 : ℝ) / bMembership n a s ≤ 2 := div_le_self (by norm_num) hBMembershipIdentity_2
    have hupImpl : 0 ≤ windowMass (subringMembershipBMembership n a s) :=
      valueNonneg_31 (add_nonneg hEtaNeLeftNeZeroOfMul (by positivity)) (show subringMembership s + 2 / bMembership n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ sumIffAeval s := (Arithmetic.ScaleRegime.addLeSubring n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hSubringMembershipIdentity_5 : (j : ℝ) * subringMembership s ≤ 1 :=
      calc (j : ℝ) * subringMembership s ≤ sumIffAeval s * (sumIffAeval s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hEtaNeLeftNeZeroOfMul
        _ = (sumIffAeval s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have equivPerm := admInProof (T.high p) (T.low p) (resInProof_18 adm p).2.2.1 (resInProof_18 adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' hupImpl).trans hUnitAdm_3)
      ((mul_le_mul_of_nonneg_left hs.expBound_2 (Nat.cast_nonneg j)).trans hSubringMembershipIdentity_5) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (windowMass (subringMembershipBMembership n a s) - windowMass (subringMembership s)) ≤ erImpl s a ^ 2 / 4 := by
      rcases le_total 0 (windowMass (subringMembershipBMembership n a s) - windowMass (subringMembership s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans hUnitAdm_2
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.lamIdentity • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at equivPerm ⊢
    rw [hGLeLamIdentity] at equivPerm
    set X := mvPolynomialInProof_4 a s ^ j * √(sumIffAeval s * inlEqOne n a s)
    have hAlgebraMapNeZero : 0 ≤ s.lam := by linarith [sq_nonneg (sumIffAeval s)]
    have hν : X * s.lam + 2 * (mvPolynomialInProof_4 a s ^ j * inlEqOne n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right hMvPolynomialEqBy_3 hAlgebraMapNeZero]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) hE0.le hE1]
    have h₂ : (X * s.lam + 2 * (mvPolynomialInProof_4 a s ^ j * inlEqOne n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (mvPolynomialInProof_4 a s ^ j * inlEqOne n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * erImpl s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 hClosedBallMembership]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * erImpl s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * erImpl s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (erImpl s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * erImpl s a ^ 2) := by linarith
        _ ≤ (3 / 5 * erImpl s a * s.lam) ^ 2 := by linarith [sq_nonneg (erImpl s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have hAlgebraMapNeZero : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < sumIffAeval s) (by linarith : (0 : ℝ) < sumIffAeval s)]
  have hLamIdentityNonneg : s.lamIdentity ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at hGLeLamIdentity; linarith
  have leRfl_3 : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (9 * mvPolynomialInProof_4 a s ^ j * inlEqOne n a s + 9 * mvPolynomialInProof_4 a s ^ j * inlEqOne n a s)
      (mvPolynomialInProof_4 a s ^ j * inlEqOne n a s + 3 / 5 * erImpl s a) (s.lamIdentity⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine EvalGtNcardCondition.mono (EvalGtNcardCondition.depGt lift isOpenMemTarget) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (PrimeCharPCondition_3.polynomialIdentity_4 hj hE.1)
    rw [← (𝒮 p).distIdentity_8, LamDenseIsDenseLamData.isometryDistEqEq] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := RadialMetricAction.distIdentity s.lamIdentity (A.reduceFiltration p.1 (s.lamIdentity⁻¹ • u)) ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E))
    rw [ArithmeticGaussianGeometry.resIdentity, smul_smul, mul_inv_cancel₀ hLamIdentityNonneg, one_smul, hGLeLamIdentity, ← ArithmeticGaussianGeometry.resIdentity, T.link p j] at h₃
    show dist _ ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) hAlgebraMapNeZero
  have hE2Impl : erImpl s a ^ 2 ≤ erImpl s a := pow_le_of_le_one hE0.le hE1 two_ne_zero
  have hMulEqAdm : 100 * erImpl s a ≤ 1 := hs.mulLeOne_2 adm.accuracy
  obtain ⟨G, hG, submoduleExpIdentity_7⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.arithmeticSubIff_3 (n := n) hA (le_refl 10) 1
    (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.hPowEqMul _ hj E hE).2, Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.oneBound_15 n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.eqvReflSubmoduleMatrix _ hj).isCentered E hE).eNNRealLeBall⟩) mulEqCard (by linarith) (by linarith) (hu.smul hA s.lamIdentity⁻¹) leRfl_3
  have hti : s.tiImpl 1 * (erImpl s a * s.lam) = erImpl s a := by
    rw [show s.tiImpl 1 * (erImpl s a * s.lam) = erImpl s a * (s.lam * s.tiImpl 1) by ring, hs.lamEqOne, mul_one]
  have hti' := mul_le_mul_of_nonneg_left hNormLeMul (hs.valuePos_21 1).le
  refine ⟨G, hG.mono le_rfl ?_, submoduleExpIdentity_7.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, hGLeLamIdentity]
  calc s.lam⁻¹ * (3 * mvPolynomialInProof_4 a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.factorialBound]
    _ = s.lam ^ 256 := by ring
end Arithmetic.E.DenseGeometryEstimates

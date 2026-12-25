import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ExpectNbijSqrtInv

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership)

private theorem lamInProof_9 {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (hJImpl : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : IsAdmissibleWindow p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have hPolynomialMemJ : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem lamIdentityLeOne {s : Sc} (hl : 2 ≤ s.lam) (hJImpl : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.lamIdentity : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have hJ0Impl : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 hJ0Impl.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hJ0Impl]; nlinarith
  have hH := AbsSubLeExpectEqSumDivCardTheory.binEntropyLeMul (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ hJ0Impl.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have hLamEqDivEqMulInv : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJ0Impl]; exact hJImpl
  rw [Sc.lamIdentity, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : subringInProof] {n a : ℕ} {s : Sc}

private theorem addLeLam_2 [hn : ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) :
    11 * (n : ℝ) + 4 ≤ sumIffAeval s ∧ sumIffAeval s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.algebraMapIdentity n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in ScaleRegime.subIff_2, q s') : q s := ScaleRegime.iffSubIffSubring.1 hq s h.ok
  refine ⟨ev (ScaleRegime.evalEqDep _ (ScaleRegime.xLeSubring_3 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (ScaleRegime.lamBound 768 2 (ScaleRegime.xLeSubring (by norm_num)) (ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))),
    (ev (ScaleRegime.mulLePow_2 n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (ScaleRegime.aevalIdentity_9 1 2 (ScaleRegime.xLeSubring (by norm_num)) (ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)))

private theorem valuePos_88 (h : NatAbsMinCondition n a s) (ht : 4 ≤ sumIffAeval s) :
    0 < subringMembershipBMembership n a s ∧ subringMembershipBMembership n a s < 1 / 4 := by
  have ht1Impl : 1 ≤ sumIffAeval s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have hpowImpl : sumIffAeval s ^ 2 ≤ sumIffAeval s ^ (2 * a) := pow_le_pow_right₀ ht1Impl (by linarith [h.accuracy])
  have hbEq : (bMembership n a s : ℝ) = 8 * n * sumIffAeval s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have ht2Impl : 16 ≤ sumIffAeval s ^ 2 := by nlinarith
  have hA : 8 * sumIffAeval s ^ 2 ≤ (bMembership n a s : ℝ) := by rw [hbEq]; nlinarith
  have hq : 2 / (bMembership n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : subringMembership s = (sumIffAeval s ^ 2)⁻¹ := by rw [ScaleRegime.subringMembership, inv_pow]
  have heImpl : subringMembership s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [subringMembershipBMembership]; linarith

end Bounds

theorem hbaseOrder : SubringSubmoduleCondition := by
  intro _ n a s _ _ h p
  obtain ⟨ht, htlImpl, hJImpl, hbase⟩ := addLeLam_2 h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have idealMembershipAddBound : 4 ≤ sumIffAeval s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, hPowIdentity_10⟩ := valuePos_88 h idealMembershipAddBound
  have he : subringMembership s = (sumIffAeval s ^ 2)⁻¹ := by rw [ScaleRegime.subringMembership, inv_pow]
  have he0 : 0 < subringMembership s := by rw [he]; positivity
  have hBijectiveKerEqSpanEq : subringMembership s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := lamInProof_9 hu0 hPowIdentity_10 hl hJImpl hp1
  have hGLeLamIdentity : (s.lamIdentity : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (toNNRealSubmodule_3 (subringMembershipBMembership n a s) s.lam : ℝ) = s.lam * (2 - subringMembershipBMembership n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (hiN (subringMembershipBMembership n a s) s.lam : ℝ) = s.lam * (1 + subringMembershipBMembership n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [hGLeLamIdentity]
  refine ⟨⟨hP.seven_le, ?_, ?_, ⟨?_, idealMembershipAddBound, ?_⟩, lamIdentityLeOne hl hJImpl⟩, lamInProof_9 he0 hBijectiveKerEqSpanEq hl hJImpl hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, hGLeLamIdentity]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, hGLeLamIdentity]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have differentiableOnEqExp : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * sumIffAeval s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * sumIffAeval s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * sumIffAeval s) := by gcongr
      _ ≤ sumIffAeval s ^ 2 := by nlinarith
  · nlinarith
  · have hZModIdentity_9 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.logHeightLeFinrank_2, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ hZModIdentity_9 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.algebraMapIdentity n 10 := hbase
      _ ≤ (s.algebraMapIdentity n 10 : ℝ) + 2 := by linarith

end Arithmetic.E.DenseGeometryEstimates

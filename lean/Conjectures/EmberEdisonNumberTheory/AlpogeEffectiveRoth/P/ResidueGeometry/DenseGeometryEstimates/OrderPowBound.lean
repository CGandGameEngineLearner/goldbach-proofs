import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueApproximation.NameIsRat

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry
open Arithmetic.ScaleRegime (subringInProof sumIffAeval subringMembership erImpl)

private theorem subBound_39 {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    windowMass η' - windowMass η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold windowMass
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem expBound_2 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : windowMass η ≤ η := by
  have h := subBound_39 le_rfl h0 h1
  simpa [windowMass] using h

section Bounds
variable [K : subringInProof] {n a : ℕ} {s : Sc}

private theorem powBoundInProof_869 [hn : ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ sumIffAeval s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold subringInProof.T
  gcongr

private theorem powBoundInProof_888 [ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ sumIffAeval s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [powBoundInProof_869 h]

private theorem powBoundCastNonnegLe [ScaleRegime.Bd (n : ℝ)] (h : NatAbsMinCondition n a s) : sumIffAeval s ≤ s.J := by
  have ht : 1 ≤ sumIffAeval s := by linarith [powBoundInProof_888 h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have halImpl : K.al ≠ 0 := by have := h.exponent; omega
  have hl : sumIffAeval s ≤ s.lam := (le_self_pow₀ ht halImpl).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.hBeBound; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem bMembershipEqPow (h : 0 ≤ sumIffAeval s) : (bMembership n a s : ℝ) = 8 * n * sumIffAeval s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem powLeAdd_14 (hJImpl : 6 ≤ s.J) (k : ℕ) : 2 * (s.logHeightLeFinrank_2 n 10 k : ℝ) * s.J ^ 45 ≤ s.logHeightLeFinrank_2 n 10 (k + 1) := by
  simp only [Sc.logHeightLeFinrank_2]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.algebraMapIdentity n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.algebraMapIdentity]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have memComplSingletonIff_5 : 6 ≤ s.J ^ 15 := hJImpl.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.algebraMapIdentity n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k * s.algebraMapIdentity n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left memComplSingletonIff_5 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.algebraMapIdentity n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.algebraMapIdentity n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.algebraMapIdentity n 10 : ℝ) ^ k * s.algebraMapIdentity n 10 := by linarith
    _ ≤ (s.algebraMapIdentity n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem cardLePow (hJImpl : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.logHeightLeFinrank_2, Nat.sub_zero]
  push_cast
  have hb : (s.algebraMapIdentity n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.algebraMapIdentity] at *
    nlinarith
  have hb0Impl : (0 : ℝ) ≤ s.algebraMapIdentity n 10 := Nat.cast_nonneg _
  have hp : (s.algebraMapIdentity n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ hb0Impl hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left hJImpl (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem orderPowBound : SubringBMembershipCondition := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have htlImpl := powBoundInProof_888 h
  have ht1Impl : 1 ≤ sumIffAeval s := by linarith
  have ht0Impl : 0 < sumIffAeval s := by linarith
  have hJImpl := powBoundCastNonnegLe h
  have hbEq := bMembershipEqPow (n := n) (a := a) (s := s) ht0Impl.le
  have hpa : 1 ≤ sumIffAeval s ^ (2 * a) := one_le_pow₀ ht1Impl
  have ht2Impl : sumIffAeval s ≤ sumIffAeval s ^ 2 := le_self_pow₀ ht1Impl (by norm_num)
  have hEtaNeLeftNeZeroOfMul : 0 ≤ subringMembership s := by unfold Arithmetic.ScaleRegime.subringMembership; positivity
  have hinv : (sumIffAeval s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ ht0Impl (by norm_num)]; linarith
  have hLe_65 : subringMembership s ≤ 1 / 4 := by
    unfold Arithmetic.ScaleRegime.subringMembership
    calc (sumIffAeval s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 ht0Impl.le) hinv 2
      _ = 1 / 4 := by norm_num
  have hupImpl : n * (subringMembershipBMembership n a s - subringMembership s) = erImpl s a ^ 2 / 4 := by
    rw [subringMembershipBMembership, hbEq]; unfold Arithmetic.ScaleRegime.erImpl; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ subringMembershipBMembership n a s - subringMembership s := by
    rw [subringMembershipBMembership, hbEq]; simp only [add_sub_cancel_left]; positivity
  have torsionPoints_2 : erImpl s a ^ 2 ≤ 1 := by
    unfold Arithmetic.ScaleRegime.erImpl
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hupd : subringMembershipBMembership n a s - subringMembership s ≤ 1 / 4 := by
    have : n * (subringMembershipBMembership n a s - subringMembership s) ≤ 1 / 4 := by rw [hupImpl]; linarith
    nlinarith
  have hn0Impl : (n : ℝ) * subringMembership s ≤ 1 / 2 := by
    unfold Arithmetic.ScaleRegime.subringMembership
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have hWittVectorIdentity_2 : sumIffAeval s * inlEqOne n a s = ((sumIffAeval s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [inlEqOne]; unfold Arithmetic.ScaleRegime.erImpl; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => powLeAdd_14 (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, hbEq]; nlinarith
  · rw [hbEq, mvPolynomialInProof_4, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ sumIffAeval s ^ 2 by linarith)
      (show (0 : ℝ) ≤ sumIffAeval s ^ (2 * a) by positivity)]
  · have hl : sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ ht1Impl h.exponent).trans h.ok.2.1
    have he : sumIffAeval s ^ 6 = inlEqOne n a s ^ 3 * sumIffAeval s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [inlEqOne]; unfold Arithmetic.ScaleRegime.erImpl; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [inlEqOne]; unfold Arithmetic.ScaleRegime.erImpl; positivity)
  · rw [hWittVectorIdentity_2, Real.sqrt_sq (by positivity), mvPolynomialInProof_4, ← pow_mul, ← mul_pow, mul_inv_cancel₀ ht0Impl.ne', one_pow]
  · rw [← hupImpl]
    exact mul_le_mul_of_nonneg_left (subBound_39 hEtaNeLeftNeZeroOfMul (by linarith) (by linarith)) (by linarith)
  · have h1 := expBound_2 (η := subringMembershipBMembership n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := cardLePow (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.leAddLeftLamIdentityLe s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have differentiableOnEqExp := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * sumIffAeval s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM differentiableOnEqExp
    have aevalEqEvalEval : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ sumIffAeval s := by
      have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hn₂ : (0 : ℝ) ≤ (n : ℝ) ^ 2 := pow_nonneg hn₀ _
      have hn₃ : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg hn₀ _
      nlinarith only [powBoundInProof_869 h, hn₀, hn₂, hn₃]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * sumIffAeval s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * sumIffAeval s := by ring
      _ ≤ sumIffAeval s * sumIffAeval s := by gcongr
      _ = sumIffAeval s ^ 2 := by ring

end Arithmetic.E.DenseGeometryEstimates

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PrimesConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardCondition

open scoped NNReal BigOperators
noncomputable section

set_option maxRecDepth 100000
namespace Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

theorem hzCastNonneg : ErrPrimesCondition := by
  intro A d n W j z hz hz'
  have hB := W.containsSpecialLinearLog
  have memComplSingletonIff : (20 : ℝ) ≤ W.t := by
    have := hB.hPowBound_14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : W.t ^ 2 = W.t * W.t := sq _
  have hCt := mul_le_mul_of_nonneg_right hB.hPowBound_14.1 (by linarith : (0 : ℝ) ≤ W.t)
  have hC : (W.C : ℝ) * W.t ≤ z := by linarith
  have hJ0Impl : (0 : ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hz0Impl : 0 ≤ z := by nlinarith
  exact W.logInProof_11.existsErrLog W.hA j hC hz' (ResidueGeometry.submoduleInProof_83 hJ0Impl hz0Impl 0)

theorem powLeJ_2 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have expInProof_148 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right expInProof_148 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

theorem powNonneg_6 {t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < subringMembership t ∧ subringMembership t < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ ResidueGeometry.hiEnd (subringMembership t) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ zilberPinkHeightsIdentity t Λ ∧ zilberPinkHeightsIdentity t Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hValueNonneg_21, hOneBound_22⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ ResidueGeometry.lo (subringMembership t) l ∧ ResidueGeometry.lo (subringMembership t) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold ResidueGeometry.hiEnd at h1
    unfold ResidueGeometry.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hWLeD : 0 ≤ ResidueGeometry.windowMass (subringMembership t) ∧ ResidueGeometry.windowMass (subringMembership t) ≤ 1 := by
    unfold ResidueGeometry.windowMass
    have hpos : 0 < 1 - subringMembership t / 4 := by linarith
    have hr1 : 1 ≤ (1 + subringMembership t / 2) / (1 - subringMembership t / 4) := by
      rw [one_le_div hpos]; linarith
    have hr2Impl : (1 + subringMembership t / 2) / (1 - subringMembership t / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + subringMembership t / 2) / (1 - subringMembership t / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hWLeD.1, ?_⟩
  calc zilberPinkHeightsIdentity t Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hWLeD.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

theorem powBoundInProof_451 {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hJImpl : 20 ≤ J) (hz0Impl : 0 ≤ z)
    (hz : z ≤ 2 * J) (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (hPowLeJ_6 : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h9Impl : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h9Impl
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ hValueNonneg_22 (by positivity)
  have e3Impl := mul_le_mul e2 hz hz0Impl (by positivity)
  have e4 : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left hPowLeJ_6 (by positivity)
  have e5 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e6 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add e4 e5) (by positivity)
  have i1Impl : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have i2Impl : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have k1Impl := mul_le_mul_of_nonneg_right (powLeJ_2 ht hpb (2 * b + 3) (by omega)) hJ0Impl
  have k2Impl := mul_le_mul_of_nonneg_right (powLeJ_2 ht hpb (b + 2) (by omega)) hJ0Impl
  have k3 := powLeJ_2 ht hpb (2 * b + 14) (by omega)
  have hJJ : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

theorem filterLeT (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (PrimesCardCondition_2.logBound_26 P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

theorem cLePow {c J : ℝ} (hJImpl : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

theorem expLePow_7 {J t z : ℝ} {n p : ℕ} (hJImpl : 20 ≤ J) (differentiableOnEqExp : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t)
    (hz : t ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have hJ0Impl : 0 < J := by linarith
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hExpEqExpLog : Real.exp (Real.log J) = J := Real.exp_log hJ0Impl
  have hSumMemRange : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have hZModIdentity_9 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) hZModIdentity_9 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, hExpEqExpLog]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ t * t :=
            mul_le_mul (by linarith) differentiableOnEqExp (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

theorem powBoundInProof_401 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have ht0Impl : 0 < t := by linarith
  have hBernoulliEqBernoulli'EqZeroOfOdd : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have k4 := powLeJ_2 ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have hJImpl : 1 ≤ J := by linarith
  have hJJ : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have hsq1 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [hBernoulliEqBernoulli'EqZeroOfOdd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

open Classical in
theorem hzErr : ErrCondition := by
  intro subringMembership_2 A d n W j z hz hz'
  obtain ⟨y, supportLeLog, err, ⟨fin, lab⟩, sl⟩ := subringMembership_2 W j z hz hz'
  have hB := W.containsSpecialLinearLog
  simp only [PairMemDomUpperData.subringMembership_2, PairMemDomUpperData.subringMembershipCard_2, PairMemDomUpperData.subringMembershipCard, PairMemDomUpperData.subringMembership_7]
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogIdentity_12 : (20 : ℝ) ≤ W.t := by linarith [hB.hPowBound_14.2.1]
  have hJ0Impl : 0 < W.J := by linarith [hB.hJBound]
  have hz0Impl : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ zilberPinkHeightsIdentity W.t W.Λ ∧ zilberPinkHeightsIdentity W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    powNonneg_6 (by linarith) (valueNonneg_19 W.logInProof_11.largeImpl) W.logInProof_11.mem W.logInProof_11.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.hPowBound_14.2.1]
  have hH := powBoundInProof_451 hLogIdentity_12 hB.hBBound_2 hB.hJBound hz0Impl hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.hPowBound_14.2.2
    hB.hPowLeJ_4 hB.hPowLeJ_3
  have hD := d.valueNonneg_4 fin
  have hsum : ∑ P ∈ ExplicitBounds.primesInProof_5 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (ExplicitBounds.primesInProof_5 W.J)]
  have hM2 := cLePow hJ0Impl (filterLeT (ExplicitBounds.primesInProof_5 W.J) err sl.valueNonneg_13 (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((ExplicitBounds.primesInProof_5 W.J).filter fun P : Nat.Primes => P.1 ∈ supportLeLog).card : ℝ) ≤ supportLeLog.card := by
    have hsub : ((ExplicitBounds.primesInProof_5 W.J).filter fun P : Nat.Primes => P.1 ∈ supportLeLog).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        supportLeLog := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (ExplicitBounds.primesInProof_5 W.J).filter fun P => P.1 ∈ supportLeLog ∨ W.J⁻¹ ^ 2 < err P, fin, lab, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have q1Impl : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have q2Impl : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [q1Impl, q2Impl] at h0
    exact h0
  · have hsub : ((ExplicitBounds.primesInProof_5 W.J).filter fun P => P.1 ∈ supportLeLog ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((ExplicitBounds.primesInProof_5 W.J).filter fun P : Nat.Primes => P.1 ∈ supportLeLog) ∪ ((ExplicitBounds.primesInProof_5 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((ExplicitBounds.primesInProof_5 W.J).filter fun P => P.1 ∈ supportLeLog ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((ExplicitBounds.primesInProof_5 W.J).filter fun P : Nat.Primes => P.1 ∈ supportLeLog).card : ℝ) +
          (((ExplicitBounds.primesInProof_5 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.hCardLeLog]
  · intro P hP logHeightInProof_8
    have hnot : ¬ (P.1 ∈ supportLeLog ∨ W.J⁻¹ ^ 2 < err P) := fun h => logHeightInProof_8 (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    have qParamInProof_5 := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 qParamInProof_5.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 qParamInProof_5.2
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, squarefreeInProof_10, hMaxEqBy⟩ := zModLeExp z ((P : ℕ) ^ n)
    have submoduleZMod_124 := (hMaxEqBy hz0Impl).trans (expLePow_7 hB.hJBound hB.logBound_7 hB.hPowBound_14.2.1 hz h2)
    refine ⟨E, by unfold ExplicitBounds.ZModCondition_2; exact ⟨squarefreeInProof_10, submoduleZMod_124⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E squarefreeInProof_10 submoduleZMod_124).trans
      (powBoundInProof_401 hLogIdentity_12 hB.hBBound_2 hB.hPowLeJ_3 (sl.valueNonneg_13 P) hnot.2)

end Arithmetic.E.LeFloorIffPrimesTheory.PairMemDomUpperData

import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.ZModCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PairwiseLeLog

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

def LogScaleScaleCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n)
  (j : Fin n) (z : ℝ), W.logScale_3 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (supportLeLog : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊W.logScale_3 ^ (W.naturalInProof_14 + 5)⌋₊) ∧
    PrimesResSubmoduleErrData d W.rootAck W.naturalInProof_14 W.naturalInProof_19 W.scale
      (zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3) W.matrixNeZero j z (ResidueGeometry.submoduleInProof_60 z 0) y supportLeLog err

def LogScaleScaleCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n)
  (j : Fin n) (z : ℝ), W.logScale_3 ^ 2 ≤ z → z ≤ 2 * W.scale →
  ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y W.hEvenInProof ∧
    d.D y ≤ (1 + W.logScale) * ((j : ℕ) + 1) * zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 * z + W.logScaleRootAck ∧
    (B.card : ℝ) ≤ 2 * W.logScale_3⁻¹ ^ 3 * idealNeZero W.scale + 2 * W.scale ^ 4 ∧
    ∀ P ∈ primesInProof_5 W.scale, P ∉ B →
      ∃ E, ZModCondition_2 ((P : ℕ) ^ n) (fun _ : Unit => ResidueGeometry.submoduleInProof_60 z 0) E (W.scale⁻¹ ^ 4) ∧
        dist (A.reduceFiltration P y) (W.matrixNeZero P E (Pi.single ((), j) 1)) ≤ W.logScale_2

def ScaleCondition : Prop := LogScaleScaleCondition_2 → LogScaleScaleCondition

namespace RootAckScaleLargeScaleData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (W : RootAckScaleLargeScaleData d n)

private theorem addLeLog_29 : 11 * (n : ℝ) + 20 ≤ Real.log W.scale := W.largeImpl.hPowBound_14.2.1

private theorem logBound_524 : 20 ≤ Real.log W.scale := by
  linarith [W.addLeLog_29, (n.cast_nonneg : (0 : ℝ) ≤ n)]

end RootAckScaleLargeScaleData

theorem hzLogBound : LogScaleScaleCondition_2 := by
  intro A d n W j z hz hz'
  have ht := W.logBound_524
  have hC : (W.naturalInProof_19 : ℝ) * Real.log W.scale ≤ z :=
    (mul_le_mul_of_nonneg_right W.largeImpl.hPowBound_14.1 (by linarith)).trans (by rw [← sq]; exact hz)
  exact W.logInProof_11.existsErrLog W.finrankFinrankPos_2 j hC hz'
    (ResidueGeometry.submoduleInProof_83 (by linarith [W.largeImpl.hJBound])
      (le_trans (sq_nonneg _) hz) 0)

private theorem powLeJ_3 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hJImpl : t ^ (10 * (b + 30)) ≤ J)
    (k : ℕ) (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have expInProof_148 : (16 : ℝ) ≤ t ^ 4 :=
    (show (16 : ℝ) ≤ (20 : ℝ) ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) ht 4)
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := by gcongr
    _ = t ^ (k + 4) := by ring
    _ ≤ J := (pow_le_pow_right₀ (by linarith) hk).trans hJImpl

private theorem powNonneg_10 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ}
    (hη : 0 < subringMembership J ∧ subringMembership J < 1 / 4) (hmem : ∀ l ∈ Λ, 0 < l ∧ ResidueGeometry.hiEnd (subringMembership J) l ≤ t ^ b)
    (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ zilberPinkHeightsIdentity J Λ ∧ zilberPinkHeightsIdentity J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hValueNonneg_21, hOneBound_22⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ ResidueGeometry.lo (subringMembership J) l ∧ ResidueGeometry.lo (subringMembership J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold ResidueGeometry.hiEnd at h1
    unfold ResidueGeometry.lo
    exact ⟨mul_nonneg h0.le (by linarith), le_trans (by gcongr; linarith) h1⟩
  have hWLeD : 0 ≤ ResidueGeometry.windowMass (subringMembership J) ∧ ResidueGeometry.windowMass (subringMembership J) ≤ 1 := by
    unfold ResidueGeometry.windowMass
    have hpos : 0 < 1 - subringMembership J / 4 := by linarith
    have hr : 0 < (1 + subringMembership J / 2) / (1 - subringMembership J / 4) := by positivity
    refine ⟨Real.log_nonneg ((one_le_div hpos).2 (by linarith)), ?_⟩
    have h2 : (1 + subringMembership J / 2) / (1 - subringMembership J / 4) ≤ 2 := (div_le_iff₀ hpos).2 (by linarith)
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hWLeD.1, ?_⟩
  calc zilberPinkHeightsIdentity J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hWLeD.2).trans
          (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := by gcongr
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

private theorem powBoundInProof_927 {t J κ z c x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hJImpl : 20 ≤ J)
    (hz0Impl : 0 ≤ z) (hz : z ≤ 2 * J) (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x)
    (hx : x + 1 ≤ t) (hc : c ≤ t ^ 2) (hC : t ^ C ≤ J) (hb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by positivity), show (3 : ℝ) = √(3 ^ 2) by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have e1 : (1 + 3 / √t) * (x + 1) * κ * z ≤ 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) := by
    gcongr
    linarith
  have e2 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) := by
    gcongr
  have k1Impl := powLeJ_3 ht hb (2 * b + 3) (by omega)
  have k2Impl := powLeJ_3 ht hb (b + 2) (by omega)
  have k3 := powLeJ_3 ht hb (2 * b + 14) (by omega)
  have i1Impl : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have i2Impl : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  nlinarith

private theorem expLePow_21 {J z : ℝ} {n p : ℕ} (hJImpl : 20 ≤ J)
    (ht : 11 * (n : ℝ) + 20 ≤ Real.log J) (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * ((p ^ n : ℕ) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have hJ0Impl : 0 < J := by linarith
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp' : ((p ^ n : ℕ) : ℝ) ≤ J ^ (11 * n) := by
    rw [Nat.cast_pow, pow_mul]
    gcongr
    calc (p : ℝ) ≤ 2 * J ^ 10 := hp
      _ ≤ J * J ^ 10 := by gcongr; linarith
      _ = J ^ 11 := by ring
  have hexpImpl : J ^ (11 * n + 5) ≤ Real.exp z := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hJ0Impl, Real.exp_le_exp]
    push_cast
    nlinarith
  rw [div_le_iff₀ (Real.exp_pos z), ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_pow,
    inv_inv]
  calc 2 * ((p ^ n : ℕ) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by gcongr; linarith
    _ = J ^ (11 * n + 5) := by ring
    _ ≤ Real.exp z := hexpImpl

private theorem powBoundInProof_864 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b)
    (hJImpl : t ^ (10 * (b + 30)) ≤ J) (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤
      2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have hBernoulliEqBernoulli'EqZeroOfOdd : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    rw [← Nat.sub_add_cancel (show 5 ≤ b by omega), pow_add, Nat.add_sub_cancel]
    field_simp
  have k := powLeJ_3 ht hJImpl (b + 5) (by omega)
  have ht1 : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 20).trans ht
  have hpow1 : 1 ≤ t ^ (b + 5) := one_le_pow₀ ht1
  have hJ1 : 1 ≤ J := calc
    1 ≤ 16 * t ^ (b + 5) := by linarith only [hpow1]
    _ ≤ J := k
  have h8 : 8 * t ^ (b + 5) ≤ J ^ 2 := calc
    8 * t ^ (b + 5) ≤ 16 * t ^ (b + 5) :=
      mul_le_mul_of_nonneg_right (by norm_num) (le_trans zero_le_one hpow1)
    _ ≤ J := k
    _ ≤ J ^ 2 := by nlinarith only [hJ1, sq_nonneg (J - 1)]
  have hs : 8 * t ^ (b + 5) * e ≤ 1 :=
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 :=
      mul_le_mul h8 he he0 (sq_nonneg J)
      _ = 1 := by field_simp
  have := Real.sqrt_le_one.mpr hs
  rw [hBernoulliEqBernoulli'EqZeroOfOdd]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem filterLeMul_5 (S : Finset Nat.Primes) {f : Nat.Primes → ℝ}
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (h : ∑ P ∈ S, f P * Real.log (P : ℕ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * ε ≤ 2 * T := by
  have differentiableOnEqExp : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P => Real.log_natCast_nonneg _
  calc ((S.filter fun P => ε < f P).card : ℝ) * ε
      = 2 * ((S.filter fun P => ε < f P).card • (ε * (1 / 2))) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log (P : ℕ) := by
        gcongr
        exact Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (PrimesCardCondition_2.logBound_26 P.2) (by norm_num) (hf P)
    _ ≤ 2 * T := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hf P) (differentiableOnEqExp P)).trans h

private theorem powBoundInProof_425 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ primesInProof_5 J) : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem hzErr_2 : ScaleCondition := by
  intro hL A d n W j z hz hz'
  obtain ⟨y, supportLeLog, err, ⟨fin, lab⟩, sl⟩ := hL W j z hz hz'
  have hl := W.largeImpl
  have ht := W.logBound_524
  simp only [RootAckScaleLargeScaleData.logScale, RootAckScaleLargeScaleData.logScaleRootAck, RootAckScaleLargeScaleData.logScale_2,
    RootAckScaleLargeScaleData.logScale_3] at hz ⊢
  have hJ0Impl : 0 < W.scale := by linarith [hl.hJBound]
  have hz0Impl : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ zilberPinkHeightsIdentity W.scale W.subringMembershipScale_3 ∧ _ :=
    powNonneg_10 (valueNonneg_19 W.logInProof_11.largeImpl) W.logInProof_11.mem W.logInProof_11.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.scale := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith [W.addLeLog_29]
  have hH := powBoundInProof_927 ht hl.hJBound hz0Impl hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj
    hl.hPowBound_14.2.2 hl.hPowLeJ_4 hl.hPowLeJ_3
  have hsum := filterLeMul_5 (primesInProof_5 W.scale) sl.valueNonneg_13
    (T := W.scale ^ 2) (ε := W.scale⁻¹ ^ 2)
    (by linarith [sl.height (primesInProof_5 W.scale), d.valueNonneg_4 fin])
  have expInProof_151 : (((primesInProof_5 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) ≤
      2 * W.scale ^ 4 :=
    calc _ = (((primesInProof_5 W.scale).filter fun P => W.scale⁻¹ ^ 2 < err P).card : ℝ) *
          W.scale⁻¹ ^ 2 * W.scale ^ 2 := by field_simp
      _ ≤ 2 * W.scale ^ 2 * W.scale ^ 2 := by gcongr
      _ = 2 * W.scale ^ 4 := by ring
  have hUnivGtGood : (((primesInProof_5 W.scale).filter fun P : Nat.Primes => P.1 ∈ supportLeLog).card : ℝ) ≤
      supportLeLog.card := by
    exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
      (fun P hP => (Finset.mem_filter.1 hP).2) Subtype.val_injective.injOn
  refine ⟨y, (primesInProof_5 W.scale).filter fun P => P.1 ∈ supportLeLog ∨ W.scale⁻¹ ^ 2 < err P, fin, lab,
    ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    convert h0 using 3
    ring
  · rw [Finset.filter_or]
    exact (Nat.cast_le.2 (Finset.card_union_le _ _)).trans
      (by push_cast; exact add_le_add (hUnivGtGood.trans sl.hCardLeLog) expInProof_151)
  · intro P hP logHeightInProof_8
    simp only [Finset.mem_filter, hP, true_and, not_or, not_lt] at logHeightInProof_8
    obtain ⟨h1, h2⟩ := powBoundInProof_425 hP
    obtain ⟨E, hE, hMaxEqBy⟩ := zModLeExp z ((P : ℕ) ^ n)
    have hat := (hMaxEqBy hz0Impl).trans (expLePow_21 hl.hJBound W.addLeLog_29 hz h2)
    exact ⟨E, ⟨hE, hat⟩, (sl.red P h1 h2 logHeightInProof_8.1 E hE hat).trans
      (powBoundInProof_864 ht hl.hBBound_2 hl.hPowLeJ_3 (sl.valueNonneg_13 P) logHeightInProof_8.2)⟩

end ExplicitBounds

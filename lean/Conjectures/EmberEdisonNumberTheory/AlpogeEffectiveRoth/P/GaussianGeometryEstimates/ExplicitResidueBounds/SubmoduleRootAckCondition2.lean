import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleSizesCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleExpCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleMCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleRootAckCondition

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

def SubmoduleRootAckCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → submoduleInProof_63) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    CardRootAckLamSizesData S b J t → LogBoundLogScaleData n b C S.rootAck J t → (∀ α, z α ∈ S.sizes ∧ PosCardLeCardVectorData (Z
        α) (z α) π) →
        π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊t ^ (b + 16)⌋₊ ∧ S.NumberFieldLogHeightCondition_3 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α,
          eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      ExplicitBoundsCondition_2 S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

private lemma powBoundInProof_1493 {J : ℝ} (hJImpl : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have hJ0Impl : 0 < J := by linarith
  set s := J ^ (-1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hJ0Impl.le _
  have hpowImpl (k : ℕ) : s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Impl.le]
  have h6Impl : s ^ 6 = J⁻¹ := by rw [hpowImpl]; norm_num [Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by rw [hpowImpl]; norm_num
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by rw [hpowImpl]; norm_num
  have hExpBound_9 : s ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [h6Impl]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) hJImpl
      _ = (1 / 2) ^ 6 := by norm_num
  rw [← h2, ← h3, ← h6Impl]
  have memComplSingletonIff_2 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hExpBound_9
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_2 (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left hExpBound_9 (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left hExpBound_9 hs0]

private lemma sumIdentity_832 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, eNNRealLeMetric n κ (fun j => a (α, j)) * z α =
      ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma logScaleIdentity {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ :
    Type}
    [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    cardRootAck S z a =
      (1 + S.logScale) * ∑ α, eNNRealLeMetric n S.κ
          (fun j => a (α, j)) * z α + S.logScaleRootAck * ∑ x, (a x : ℝ) +
        Fintype.card (σ × Fin n) * (2 * S.rootAck * (S.dimCondition : ℝ) ^ 2) := by
  simp only [cardRootAck, Ultralimits.eNNRealLeMetric, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma powBoundInProof_1308 {t : ℝ} {K ρ b : ℕ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t ^ 7)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈t ^ 3 * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
  have ht0Impl : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 3 * (ρ : ℝ))
  have h2 : t ^ 3 * (ρ : ℝ) ≤ t ^ (b + 8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈t ^ 3 * ρ⌉₊ + 1) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t ^ (b + 15) + 2 * t ^ 7 := by ring
    _ ≤ t ^ (b + 16) := by
        nlinarith [show t ^ (b + 16) = t * t ^ (b + 15) by ring, pow_nonneg ht0Impl (b + 15)]

private lemma powBoundInProof_1625 {t J : ℝ} {b : ℕ} (ht : 1 ≤ t) (hJImpl : t ^ (10 * (b + 30)) ≤ J) :
    t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans hJImpl
  calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J ^ (1 / 4 : ℝ) := by norm_num

private lemma powLeJ_5 {R : ℕ} {J : ℝ} (hJImpl : 0 ≤ J) (hR : 1 ≤ R)
    (h : (R : ℝ) ≤ J ^ (1 / 4 : ℝ)) : (R : ℝ) ^ 2 ≤ J := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul hJImpl]; norm_num

private lemma powBoundInProof_1463 {t L J reprInProof s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (hJImpl : 0 ≤ J)
    (hALeL : reprInProof ≤ L ^ 2 * J / t ^ 17) (hs0 : 0 ≤ s) (hs : s ≤ t ^ 3) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J) :
    reprInProof * s + K * (2 * c * R ^ 2) ≤ L ^ 2 * J / t ^ 13 := by
  have ht0Impl : 0 < t := by linarith
  set X := L ^ 2 / t ^ 14 with hX
  have hRangeInclusionIdentity_2 : t ^ 26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1 : reprInProof * s ≤ X * J :=
    calc reprInProof * s ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul hALeL hs hs0 (by positivity)
      _ = X * J := by rw [hX]; field_simp
  have hcR : c * R ^ 2 ≤ t ^ 2 * J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 9 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h9Impl : 2 * t ^ 9 ≤ X * (t - 1) := by
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by norm_num : 9 ≤ 26),
      pow_nonneg ht0Impl.le 9]
  have e : L ^ 2 * J / t ^ 13 = X * J + X * (t - 1) * J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right h9Impl hJImpl]

private lemma padicValNatLePow {t L J M h : ℝ} {b : ℕ} (ht : 20 ≤ t) (listHeightLog : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (hL0Impl : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (hJImpl : (t ^ b) ^ 2 * t ^ 7 ≤ J) (hJBound_4 : 400 ≤ J) :
    (1 + h) * M + L ^ 2 * J / t ^ 13 ≤ J ^ 3 / 2 := by
  have ht1Impl : 1 ≤ t := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ ht1Impl)
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have addBound_7 : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have idealMembershipAddBound : 1 ≤ t ^ 4 := one_le_pow₀ ht1Impl
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 1),
      mul_le_mul_of_nonneg_left idealMembershipAddBound hB,
      mul_le_mul_of_nonneg_left addBound_7 (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans hJImpl) hJ0Impl
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
      (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

private lemma numberFieldNonneg {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (4 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (htrImpl : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have ht0Impl : 0 < t := by linarith
  have hL0Impl : 0 ≤ L := (by positivity : (0 : ℝ) ≤ t ^ 12).trans hL
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 / t + (1 / t) ^ 2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 12 = t * t ^ 11 by ring, pow_nonneg ht0Impl.le 11]
  have hAnalyticAtEqFunProp : K * (2 + tr) ≤ 5 * t ^ 7 := by nlinarith
  calc s * (e + f) + K * (2 + tr) ≤ s * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) hAnalyticAtEqFunProp
    _ = 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
    _ ≤ 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 4) + L / t ^ 4 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs hL0Impl))) h2
    _ = L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by ring

set_option maxRecDepth 4096 in
theorem hcardCastNonneg_2 : SubmoduleRootAckCondition := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htrImpl, hCardEqBy⟩ := castNonneg_3 S b C J t hN hB
  have subIff_4 : (n : ℝ) + 1 ≤ t := by linarith [hB.hPowBound_14.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hLogIdentity_12 : 20 ≤ t := by linarith [hB.hPowBound_14.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1Impl : 1 ≤ t := by linarith
  have hPowEqPowLePowRight_55 {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ ht1Impl h
  have hJpow : t ^ (10 * (b + 30)) ≤ J := hB.hPowLeJ_3
  have hb20 : 20 ≤ b := hB.hBBound_2
  have hJBound_4 : 400 ≤ J := by nlinarith [(hPowEqPowLePowRight_55 (by omega : 2 ≤ 10 * (b + 30))).trans hJpow]
  have hJ0Impl : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L : ℝ := (S.lam : ℝ) with hLdef
  have hL1Impl : t ^ b ≤ L := by rw [hLdef, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ b + 1 := by
    rw [hLdef, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x) : ⌈(a x : ℝ) * S.hEvenInProof⌉₊ + 1 ≤ ⌈t ^ 3 * (S.hEvenInProof : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ t ^ 3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := powBoundInProof_1308 hLogIdentity_12 hK hN.hEvenInProof
  have isLtInProof_6 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.hEvenInProof : ℝ)⌉₊ + 1) ≤ S.dimCondition := by
    rw [hN.dimCondition]; exact Nat.le_floor (hKr.trans (powBoundInProof_1625 ht1Impl hJpow))
  have hByIdentity_26 : (S.dimCondition : ℝ) ^ 2 ≤ J := powLeJ_5 hJ0Impl.le S.hOneLeDimCondition
    (by rw [hN.dimCondition]; exact Nat.floor_le (Real.rpow_nonneg hJ0Impl.le _))
  obtain ⟨hTol_4, hTol_3⟩ := powBoundInProof_1493 (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg hJ0Impl.le _)
  have hq0Impl : 0 ≤ S.realInProof_26 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.realInProof_26.1, le_max_right π 0, Real.rpow_nonneg hJ0Impl.le (-1 / 3 : ℝ)]
  have hq1Impl : S.realInProof_26 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.realInProof_26.2]
  obtain ⟨y, onePointData, hCardIdentity_16, hD, hunitInProof_4⟩ := hcardErr S Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr isLtInProof_6 (by linarith)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : cardRootAck S z a ≤
      (1 + 3 / √t) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [logScaleIdentity, hN.logScale, add_assoc]
    gcongr
    exact powBoundInProof_1463 hLogIdentity_12 ((hPowEqPowLePowRight_55 hb20).trans hL1Impl) hJ0Impl.le hN.logScaleRootAck.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.rootAck hByIdentity_26
  have hM : ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [sumIdentity_832]
    calc _ ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.toFunToLex.2.1.trans hN.toFunToLex.2.2.2) S.hValueNonneg_3
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : cardRootAck S z a ≤ J ^ 3 / 2 := by
    have hLbImpl : L ≤ 2 * t ^ b := by linarith [one_le_pow₀ (n := b) ht1Impl]
    have hJb : (t ^ b) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (hPowEqPowLePowRight_55 (by omega)).trans hJpow
    exact hbound.trans (padicValNatLePow hLogIdentity_12 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) hLbImpl hJb hJBound_4)
  refine ⟨y, onePointData, hCardIdentity_16.mono (Nat.le_floor hKr), ⟨onePointData, hCardIdentity_16.mono isLtInProof_6, ?_⟩,
    hD.trans hbound, explicitBounds_54 S Z _ y _ _ _ _ _ _ hunitInProof_4 ?_ le_rfl ?_⟩
  · rw [hN.ackCondition]; linarith [pow_pos hJ0Impl 3]
  · have hPowIdentity_964 : J ^ (-7 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact numberFieldNonneg hLogIdentity_12 ((hPowEqPowLePowRight_55 (by omega)).trans hL1Impl) ha0 (Nat.cast_nonneg _) hK hN.logScale_2
      (hCardEqBy _ hq0Impl hq1Impl)
      (htrImpl.trans (by linarith [hPowIdentity_964]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos hJ0Impl 2]

end ExplicitBounds.SubalgebraDifferentiableOnCondition

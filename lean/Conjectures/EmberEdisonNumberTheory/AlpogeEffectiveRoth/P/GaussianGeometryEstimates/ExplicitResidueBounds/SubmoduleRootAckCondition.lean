import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.CardRootAck
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.MaxConditionCardConditionCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleConditionDisjointCondition

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private lemma powLeExp_28 {P : ℕ} (hP : 0 < P) (n : ℕ) {l : ℝ} (h : Real.log P ≤ l) :
    (P : ℝ) ^ n ≤ Real.exp (n * l) := by
  rw [← Real.exp_log (Nat.cast_pos.2 hP), ← Real.exp_nat_mul]
  gcongr

def SubmoduleExpCondition_6 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (z : σ → ℝ) (π : ℝ),
    LocMeasureCondition_4 Z z π → AddSubmonoidIsOpenIsOpenAnalyticOn S Z (π + ∑ α, 2 * Real.exp (n * S.realInProof_18 - z α)) 0

theorem oneLePowPos : SubmoduleExpCondition_6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hclosedInProof_4, hHasDerivAtEqDifferentiableAt_2, -⟩ := submoduleConditionLocMeasure
  intro A d n S σ _ _ Z z π hZImpl
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  obtain ⟨E, hE⟩ := hHasDerivAtEqDifferentiableAt_2 _ Z _ hZImpl.1 (hclosedInProof_4 Z z π hZImpl _ hq)
  refine ⟨E, hE.1, hE.2.trans ?_⟩
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact powLeExp_28 P.2.pos n (S.hLogBound_17 P hP).2

def SubmoduleExpCondition_9 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        AddSubmonoidIsOpenIsOpenAnalyticOn S (submoduleInProof_131 Z α γ β χ) p (m + 2 * T)

theorem leRfl_26 : SubmoduleExpCondition_9 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, coeUnitOfCoprime, -⟩ := submoduleConditionLocMeasure
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, hAnd, -, -, -, -, hExp_11, -⟩ := maxConditionCardCondition
  intro A d n S σ _ _ Z p m α γ β χ T hZImpl hαγ hβ hT
  refine primesCondition_5 S _ _ _ _ (hAnd S _ _ _ _ hZImpl (hExp_11 S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, coeUnitOfCoprime _ Z E p α γ β χ hE hαγ hu⟩

def SubmoduleMatrixCondition_23 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → submoduleInProof_63) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m →
        S.PrimesCardCondition_2 m'
        (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    AddSubmonoidIsOpenIsOpenAnalyticOn S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

theorem leRflCast : SubmoduleMatrixCondition_23 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstInProof, -⟩ := submoduleConditionLocMeasure
  obtain ⟨-, -, -, -, -, -, -, primesCondition_5, hAnd, -⟩ := maxConditionCardCondition
  intro A d n S σ _ _ τ _ _ Z p m m' M hZImpl hM
  refine primesCondition_5 S _ _ _ _ (hAnd S _ _ _ _ hZImpl hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  let Φ := (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom
  refine ⟨_, hconstInProof _ Z E p _ Φ hE hs fun ω => ?_⟩
  funext β
  simp [Φ, Matrix.mulVec, dotProduct]

private lemma expBound_176 {σ : Type} [Fintype σ] {n : ℕ} {J t : ℝ} {z : σ → ℝ}
    (hJImpl : 20 ≤ J) (differentiableOnEqExp : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hz : ∀ α, t ^ 2 ≤ z α)
    (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * (11 * t) - z α) ≤ J⁻¹ := by
  have hJ0Impl : 0 < J := by linarith
  have hLogIdentity_9 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have htermImpl (α : σ) : 2 * Real.exp (n * (11 * t) - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    rw [← Real.exp_log (pow_pos hJ0Impl 3), ← Real.exp_neg]
    gcongr
    rw [Real.log_pow]
    push_cast
    nlinarith [hz α, mul_nonneg (hLogIdentity_9.trans differentiableOnEqExp) (by linarith : (0 : ℝ) ≤ t - 11 * n - 20)]
  calc ∑ α, 2 * Real.exp (n * (11 * t) - z α)
      ≤ Fintype.card σ * (2 * (J ^ 3)⁻¹) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun α _ => htermImpl α
        rwa [Finset.card_univ, nsmul_eq_mul] at h
    _ ≤ J * (2 * (J ^ 3)⁻¹) := by gcongr
    _ = 2 / J * J⁻¹ := by field_simp
    _ ≤ J⁻¹ := mul_le_of_le_one_left (by positivity) ((div_le_one hJ0Impl).2 (by linarith))

def SubmoduleRootAckCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → submoduleInProof_63) (z : σ → ℝ) (π : ℝ),
    CardRootAckLamSizesData S b J t → LogBoundLogScaleData n b C S.rootAck J t → LocMeasureCondition_4 Z z π → (∀ α, t
        ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    AddSubmonoidIsOpenIsOpenAnalyticOn S Z (π + J⁻¹) 0

theorem hcardExpBound : SubmoduleRootAckCondition_2 := by
  intro A d n S σ _ _ b C J t Z z π hS containsSpecialLinearLog hZImpl hz hcard
  have hsum := expBound_176 containsSpecialLinearLog.hJBound containsSpecialLinearLog.logBound_7 containsSpecialLinearLog.hPowBound_14.2.1 hz hcard
  rw [← hS.realInProof_18] at hsum
  obtain ⟨B, hB, hE⟩ := oneLePowPos S Z z π hZImpl
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ?_⟩
  obtain ⟨E, hE⟩ := hE P hP logHeightInProof_8
  exact ⟨E, hE.1, hE.2.trans (by linarith)⟩

end ExplicitBounds.SubalgebraDifferentiableOnCondition

module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.SuccAddIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound

@[expose] public section

open Filter Topology
open scoped NNReal
namespace ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory
open RadialMetricAction IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' : X} {x : ℕ → X}

theorem evalIffSucc (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, IdealIndRenameBindData n n' (x i)) : IdealIndRenameBindData n n' (succAddIdentity x k) := by
  induction k with
  | zero => exact evalIff_2 n n'
  | succ k ih => exact IdealIndRenameBindData.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem matrixEqZero_76 (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, IdealIndRenameBindData n n' (x i)) (h0 : ∀ i < k, conePairing n (x i) = 0) :
    conePairing n (succAddIdentity x k) = 0 := by
  induction k with
  | zero => exact matrixEqZero n
  | succ k ih =>
    rw [succAddIdentity, IdealIndRenameBindData.matrixIdentity_15 o (evalIffSucc o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem powIdentity_134 {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, radius (x i) = r)
    (h : ∀ i k, i < k → IdealIndRenameBindData (x k) (x' k) (x i) ∧ conePairing (x k) (x i) = 0) (k : ℕ) : radius (succAddIdentity x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [succAddIdentity]
  | succ k ih =>
    rw [succAddIdentity, powEqMatrix, ih, hr, matrixIdentity,
      matrixEqZero_76 (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem succStepConditionGe (o : n ⊞₂ n' = 0) (h : ∀ i, IdealIndRenameBindData n n' (x i)) (k : ℕ) :
    succAddIdentity (fun i => x i ⊞₂ n) k = succAddIdentity x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [succAddIdentity]
  | succ k ih =>
    have comapBoundZeroLeOneLe := evalIffSucc o fun i (_ : i < k) => h i
    rw [succAddIdentity, succAddIdentity, ih, IdealIndRenameBindData.elimBoxEq_2 (valueEqZero_12 o k) o (comapBoundZeroLeOneLe.stepCondition k) ((h k).stepCondition k) comapBoundZeroLeOneLe (h k)
      ((matrixIdentitySmul o).smul k), Nat.cast_succ, ← addIdentity_5, one_smul]

theorem succDivLeOneGt (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : distLimUnder (fun i => c • x i) k = c • distLimUnder x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [distLimUnder, distLimUnder, ih, RadialMetricAction.isometrySmulClosureEq _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem tendstoGtAtTop_52 (o : n ⊞₂ n' = 0) (h : ∀ i, IdealIndRenameBindData n n' (x i)) {C : ℝ}
    (hC : ∀ k, radius (succAddIdentity x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (distLimUnder fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, distLimUnder (fun i => x i ⊞₂ n) k = n ⊞₂ distLimUnder x k := fun k => by
    rw [addIdentity_52, addIdentity_52, ← succAddIdentityEq, ← succAddIdentityEq, succStepConditionGe o h, boxIdentity, boxMidIdentityEq, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have hkjInProof : ∀ k, radius (distLimUnder x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [addIdentity_294, valuationIdentity_3] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (valueNonneg _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (distLimUnder fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, distIdentity_4, hkjInProof]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (succDivLeOneGt c _)]
  exact (RadialMetricAction.continuousGe.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end ArithmeticProofFramework.ResidueGeometry.PairSmulSmulIffPairAddSmulAddSmulTheory

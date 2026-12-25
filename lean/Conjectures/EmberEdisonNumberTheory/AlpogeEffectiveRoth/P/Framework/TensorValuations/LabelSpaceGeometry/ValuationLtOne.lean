module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.TensorValuationSpec

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.PairCondition
variable {g m : ℕ}

theorem distLeAdd_44 (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem addBound_737 {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem addLeMul_51 (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem addBoundLe (s : LamDenseIsDenseLamData g) (i : Fin 2) : |withLpToLp_3 s i| ≤ 2 :=
  addBound_737 (by positivity) (addLeMul_51 (s i))

theorem isLeAddBoundLe (e : MeasureProdCondition g) (i : Fin 2) : |withLpToLp_2 e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [withLpToLp_2]
  split_ifs
  · exact addBound_737 (by positivity) (by linarith)
  · exact addBound_737 (by positivity) (addLeMul_51 e.2.2)

theorem fwdAbsSubComm (s : LamDenseIsDenseLamData g) (l : weierstrassCurveSubmodule) :
    |withLpToLp_3 s 0 - withLpToLp_2 (succCastSucc s l) 0| + |withLpToLp_3 s 1 - withLpToLp_2 (succCastSucc s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [withLpToLp_3, withLpToLp_2, succCastSucc, -one_div, fwd, bwd]

theorem isLeDivLeOfLeMulLe (p : TendstoFinsetSumCondition m) (i : Fin 2) : |withLpToLp p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [withLpToLp]
  rw [abs_le]
  constructor <;> linarith

theorem distBoundIdentity_5 (hm : 0 < m) (a b : Bool) :
    withLpToLp (distBound_6 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [withLpToLp, distBound_6, this] <;> norm_num

def valuationLtOne_4 (m : ℕ) : TendstoFinsetSumCondition m := fun _ => ⟨2 * m, by omega⟩

theorem sizeLePow_14 (hm : 0 < m) {d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ} (hd : DistBoundDistCondition d) (p : TendstoFinsetSumCondition m) : d (valuationLtOne_4 m) p ≤ 4 := by
  have h0 : ∀ i, withLpToLp (valuationLtOne_4 m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [withLpToLp, valuationLtOne_4, this]
  refine (hd _ _ fun a b h => ?_).trans ((distLeAdd_44 _ _).trans ?_)
  · have := congrArg (fun natDegreeEqEval => (natDegreeEqEval.1 0 : ℕ)) h
    cases a <;> simp [valuationLtOne_4, distBound_6] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [isLeDivLeOfLeMulLe p 0, isLeDivLeOfLeMulLe p 1]

private theorem aIdentity_23 (hm : 0 < m) {a b a' b' : Bool} (h : distBound_6 m a b = distBound_6 m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [distBound_6] at h0 h1 ⊢ <;> omega

private theorem distBoundBound (hm : 0 < m) {d : TendstoFinsetSumCondition m → TendstoFinsetSumCondition m → ℝ} (hd : DistBoundDistCondition d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (distBound_6 m a b) (distBound_6 m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((distLeAdd_44 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := aIdentity_23 hm h1
    obtain ⟨rfl, rfl⟩ := aIdentity_23 hm h2
    simp at h
  · rw [distBoundIdentity_5 hm, distBoundIdentity_5 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem mulBoundInProof_78 (hm : 0 < m) (F : TensorValuation (TendstoFinsetSumCondition m)) (hd : DistBoundDistCondition F.d) : distBound_61 F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (distBound_6 m a b) (distBound_6 m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.valueNonneg_14 ..) (distBoundBound hm hd h) 2
  have hq := F.distBound_4 (distBound_6 m true true) (distBound_6 m true false) (distBound_6 m false false) (distBound_6 m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold distBound_61
  generalize F.d (distBound_6 m true true) (distBound_6 m false false) = x at hq ⊢
  generalize F.d (distBound_6 m true false) (distBound_6 m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end GridTensorNetworks.PairCondition

end ArithmeticProofFramework

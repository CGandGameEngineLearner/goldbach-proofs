module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.IsBoundedRangeCons

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : NodePosSigmaData B}
  (t : SignTypeValCondition D Z W)

theorem sumEqLog_3 : ∑ b, t.sumSmallGt b = ∑ b, sinInProof (D.valuationIdentity_11 b) * Real.log (Fintype.card t.FrameCondition) +
    ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) := by
  simp only [SignTypeValCondition.sumSmallGt, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem inlGtIdentity :
    IsRationalTensorRestriction (tensorKroneckerProduct (inlGt (fun _ : B => t.FrameCondition) fun b => inrInProof_4 V fun q : Q D => q.isLeft ∧ mulEqZero D q = b)
      (inlGt (fun _ : D.J => t.TrdegOverCondition) fun j => inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (evalIdentity_2 t V ∅) := by
  rw [inlGt, inlGt, mulIdentity_84]
  refine mulSumSumComm (Equiv.refl _) (fun _ => one_mul _) ?_
  rintro (v | q)
  · exact Loc.locInProof_11 (fun _ => Classical.arbitrary _) fun h _ x => by simp [elimElimCondition, DistCondition_5]
  have hf : ∀ (h : ContinuousDifferentiableCondition t) (k : PriorityBleLeOfBleEqTrueBleClass t), elimElimCondition t V ∅ (.inr q) h (k, Classical.arbitrary _) = adjoinEqTop (k = locInProof_2 t q h) :=
    fun h k => iteEqRightEq t (notElimCondition q) ..
  rcases q with a | j | j
  · exact Loc.locInProof_2 (locInProof_2 t (.inl a)) _ (fun x k => adjoinEqTop (x.1 (D.node a) = k.1)) (fun h _ => hf h)
      fun h _ x => by simp [locInProof_2, mulEqZero, DistCondition_5]
  · exact Loc.locInProof_2 (locInProof_2 t (.inr (.inl j))) _ (fun x k => adjoinEqTop (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [locInProof_2, DistCondition_5]
  · exact Loc.locInProof_2 (locInProof_2 t (.inr (.inr j))) _ (fun x k => adjoinEqTop (x.2 j = k.2)) (fun h _ => hf h)
      fun h _ x => by simp [locInProof_2, DistCondition_5]

theorem evalIdentityNeZero_2 : evalIdentity_2 t V ∅ ≠ 0 :=
  (inlGtIdentity t).lamNeZero (valueNeZero_9 (inlGtNeZero _ _) (inlGtNeZero _ _))

theorem sumLePolynomial (F : Flat) (y : V → EuclideanPlane) :
    ∑ b, t.sumSmallGt b ≤ F.val (labelledTensor (evalIdentity_2 t V ∅) (D.elimPos_2 y)) := by
  have h := F.finrankBound (inlGtIdentity t) (D.elimPos_2 y)
  rw [F.mul _ _ _ (inlGtNeZero _ _) (inlGtNeZero _ _), polynomialEqLog, polynomialEqLog] at h
  simpa only [inrEqXIdentity, xIdentityIdentity, xIdentityIdentity_2, sumEqLog_3] using h

def DifferentiableOnIccCondition (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.hMap_45 j ∈ H
  | q => ¬ElimCondition_4 H q

def inlInr_76 (H : Finset D.C) : V ⊕ Q D → ContinuousDifferentiableCondition t × PostCarrier t → PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => evalEqUniv t (ElimCondition_4 H (.inl a)) (.inl a) (locInProof_2 t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    adjoinEqTop (x.2 j = h.2 j) * if D.hMap_45 j ∈ H then 1 else adjoinEqTop (x.1 = locInProof_2 t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => adjoinEqTop (x.1 = locInProof_2 t (.inr (.inr j)) h.1) *
    if D.hMap_45 j ∈ H then t.η j (h.1.1 (D.nodeDist j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem elimConditionIff {H : Finset D.C} {j : D.J} : ElimCondition_4 H (.inr (.inl j)) ↔ D.hMap_45 j ∈ H := by simp [ElimCondition_4, elimInProof_24]

omit [Fintype B] [DecidableEq B] in
theorem notElimConditionInr {H : Finset D.C} {j : D.J} : ¬ElimCondition_4 H (.inr (.inr j)) := by simp [ElimCondition_4, elimInProof_24]

omit [DecidableEq V] in
theorem matrixEqAdd_12 (H : Finset D.C) : evalIdentity_2 t V H = mvPowerSeriesDvdDiagonal (fun _ => 1) (inlInr_76 t H) := by
  funext x
  simp only [evalIdentity_2, mvPowerSeriesDvdDiagonal, one_mul, Fintype.sum_prod_type (α₁ := ContinuousDifferentiableCondition t)]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_eq_single (fun j => (x (.inr (.inr (.inl j)))).2 j) fun o ho => ?_]
  · simp only [Fintype.prod_sum_type, elimElimCondition, inlInr_76, Sum.elim_inl, Sum.elim_inr, ← prod_mul_distrib]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [iteEqRightEq t notElimConditionInr]
    by_cases hj : D.hMap_45 j ∈ H
    · simp [postIdentity t (elimConditionIff.2 hj), hj, post, locInProof_2, mul_comm]
    · simp [iteEqRightEq t (mt elimConditionIff.1 hj), hj]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j)))) (by simp [inlInr_76, valueEqZero_9 hj.symm])

theorem evalIdentityEqInr (H : Finset D.C) :
    IsRationalTensorRestriction (evalIdentity_2 t V H) (tensorKroneckerProduct (tensorKroneckerProduct (inlGt (fun _ : B => t.FrameCondition) fun b => inrInProof_4 V fun q : Q D => DifferentiableOnIccCondition H q ∧ mulEqZero D q = b)
      (inlGt (fun _ : D.J => t.TrdegOverCondition) fun j => inrInProof_4 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.hMap_45 j ∉ H ∧ q = .inr (.inl j))))
      (inlGt t.Dc fun j => inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ (D.hMap_45 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [matrixEqAdd_12, inlGt, inlGt, inlGt, mulIdentity_84, mulIdentity_84]
  refine mulSumSumComm (Equiv.refl _) (fun _ => by simp) fun p => ?_
  refine Loc.locInProof_19 (equivalenceGt (equivalenceGt (equivalenceDistCondition _ p) (equivalenceDistCondition _ p))
    (equivalenceDistCondition _ p)) id (inlInr_76 t H p) ?_ (fun h _ y => by rw [submoduleEqMul, submoduleEqMul]; rfl) fun _ _ _ => rfl
  rintro h h' ⟨⟨hl, hm⟩, hc⟩
  funext x
  rcases p with v | a | j | j
  · rfl
  · by_cases ha : ElimCondition_4 H (.inl a)
    · simp [inlInr_76, postIdentity t ha, post]
    · simp [inlInr_76, locInProof_2, hl (D.node a) (inrIff.2 ⟨ha, rfl⟩)]
  · have hcj := hc j (by simp)
    by_cases hj : D.hMap_45 j ∈ H
    · simp [inlInr_76, hj, hcj]
    · simp [inlInr_76, locInProof_2, hj, hcj, hm j (by simp [hj]), hl (D.nodeDist j) (inrIff.2 ⟨mt elimConditionIff.1 hj, rfl⟩)]
  · have hmjImpl := hm j (by simp)
    by_cases hj : D.hMap_45 j ∈ H
    · simp [inlInr_76, locInProof_2, hj, hmjImpl, hc j (by simp [hj]), hl (D.nodeDist j) (inrIff.2 ⟨hj, rfl⟩)]
    · simp [inlInr_76, locInProof_2, hj, hmjImpl]

theorem polynomialLeLog_8 (F : Flat) (y : V → EuclideanPlane) (H : Finset D.C) :
    F.val (labelledTensor (evalIdentity_2 t V H) (D.elimPos_2 y)) ≤
      ∑ b, sinInProof (xIdentity_24 D '' {q | DifferentiableOnIccCondition H q ∧ mulEqZero D q = b}) * Real.log (Fintype.card t.FrameCondition) +
        ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) - ∑ j with D.hMap_45 j ∈ H,
          D.lengthInProof j * (Real.log (Fintype.card t.TrdegOverCondition) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.finrankBound (evalIdentityEqInr t H) _).trans ?_
  rw [F.mul _ _ _ (valueNeZero_9 (inlGtNeZero _ _) (inlGtNeZero _ _)) (inlGtNeZero _ _),
    F.mul _ _ _ (inlGtNeZero _ _) (inlGtNeZero _ _), polynomialEqLog, polynomialEqLog, polynomialEqLog, add_assoc, add_sub_assoc,
    sum_filter, ← sum_add_distrib, ← sum_sub_distrib]
  simp only [inrEqXIdentity]
  refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
  by_cases hj : D.hMap_45 j ∈ H
  · simp only [hj, not_true, false_and, or_false, true_and, xIdentityEqZero, xIdentityIdentity_2, ite_true]
    ring
  · simp only [hj, not_false_iff, false_and, or_false, true_and, xIdentityEqZero, or_comm (a := _ = Sum.inr (Sum.inr j)),
      xIdentityIdentity_2, ite_false]
    ring

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include hD

theorem polynomialLeSum (F : Flat) (y : V → EuclideanPlane) :
    F.val (labelledTensor (evalIdentity_2 t V ∅) (D.elimPos_2 y)) ≤ ∑ b, t.sumSmallGt b := by
  refine (polynomialLeLog_8 t F y ∅).trans ?_
  simp only [notMem_empty, filter_false, sum_empty, sub_zero, sumEqLog_3]
  exact add_le_add (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (xIdentityBound hD fun _ h => h.2)
    (Real.log_natCast_nonneg _)) le_rfl

omit [Fintype B] in
theorem subBound_44 (i : D.C) :
    sinInProof (xIdentity_24 D '' {q | DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = D.hMap_27 i}) ≤ sinInProof (D.valuationIdentity_11 (D.hMap_27 i)) - D.filterAffineMap i := by
  refine le_trans (eqEmptyOrNonemptyValueNonnegLe ?_ ((Set.toFinite _).union (Set.toFinite _)).isBounded) (hD.rem i)
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact .inl ⟨a, ⟨hq.2, fun h => hq.1 (elimConditionIffElim.2 h)⟩, rfl⟩
  · exact .inl ⟨D.submatrixEqMul j, ⟨hq.2, fun h => hq.1 (elimConditionIffElim.2 ((hD.hOptionIdentity j).symm.trans h))⟩, rfl⟩
  · exact .inr ⟨j, mem_singleton.1 hq.1, rfl⟩

theorem polynomialLeSum_2 (F : Flat) (y : V → EuclideanPlane) (i : D.C) :
    F.val (labelledTensor (evalIdentity_2 t V {i}) (D.elimPos_2 y)) ≤ ∑ b, t.sumSmallGt b - t.evalNeTop i := by
  refine (polynomialLeLog_8 t F y {i}).trans ?_
  have h : ∑ b, sinInProof (xIdentity_24 D '' {q | DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = b}) ≤ ∑ b, sinInProof (D.valuationIdentity_11 b) - D.filterAffineMap i := by
    rw [← add_sum_erase _ _ (mem_univ (D.hMap_27 i)), ← add_sum_erase _ _ (mem_univ (D.hMap_27 i))]
    have := sum_le_sum (s := univ.erase (D.hMap_27 i)) fun b _ =>
      xIdentityBound (r := fun q => DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = b) hD fun _ h => h.2
    linarith [subBound_44 hD i]
  have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (Fintype.card t.FrameCondition))
  simp only [mem_singleton, sumEqLog_3, SignTypeValCondition.evalNeTop, ← sum_mul]
  linarith

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory

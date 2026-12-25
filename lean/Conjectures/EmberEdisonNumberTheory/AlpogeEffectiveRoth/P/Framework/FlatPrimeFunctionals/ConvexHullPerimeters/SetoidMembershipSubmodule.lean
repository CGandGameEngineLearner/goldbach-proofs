module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ArithmeticAction
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InsertUnionCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀)

def submoduleMembership_2 : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (wt t T T₀ fun _ => univ) (submoduleInProof_167 t (fun _ => True) (ElimCondition_4 univ) fun q z => z (mulEqZero D q))

def zMod_8 : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × ContinuousDifferentiableCondition t) × (Z₀ → ContinuousDifferentiableCondition t) ≃
    PostCarrier_2 Z₀ W₀ X X₀ t × ContinuousDifferentiableCondition t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem arithmeticActionGt :
    IsRationalTensorRestriction (tensorKroneckerProduct (tensorKroneckerProduct (mvPolynomialIffAeval_2 T₀ fun _ => True) (arithmeticActionImpl t T)) (integralInProof (X := fun (_ : Z₀) _ => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) fun _ => evalIdentity_2 t V ∅))
      (tensorKroneckerProduct (evalIdentity_2 t V ∅) (submoduleMembership_2 t T T₀)) := by
  simp only [mvPolynomialIffAeval_2, arithmeticActionImpl, evalIdentity_2, submoduleMembership_2, integralEqProd, mulIdentity_84]
  refine mulSumSumComm ((zMod_8 t).trans (toFunInvFun_5 t fun g b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, toFunInvFun_5, finsuppDomLCongr, zMod_8]
  rintro (v | q)
  · refine Loc.locInProof_11 (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [inlInr_59, inrIdentity, elimElimCondition, submoduleInProof_167, toFunInvFun_5, zMod_8, submoduleEqMul, mul_comm]
  refine Loc.locInProof_11 (fun x : ((Z₀ × W₀) × PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) × (Z₀ → PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [inlInr_59, inrIdentity, elimElimCondition, submoduleInProof_167, gen, cardLeN, Sum.elim_inr, Equiv.trans_apply, toFunInvFun_5, zMod_8,
    Equiv.coe_fn_mk, locEqElim, Option.elim_some, iteEqRightEq t (notElimCondition q), prodIdentity, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (mulEqZero D q)
  · have hk := locEqUpdate t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have hallImpl : adjoinEqTop (∀ ι, (x.2 ι).1 = locInProof_2 t q (h.2 ι)) =
        adjoinEqTop ((x.2 x.1.1.1).1 = locInProof_2 t q (h.2 x.1.1.1)) *
          adjoinEqTop (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = locInProof_2 t q (h.2 ι)) := by
      rw [← submoduleEqMul]
      refine propextExactsEq ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, hallImpl]
    rw [updateInProof_5 t (fun ι => (x.2 ι).1) fun ι => locInProof_2 t q (h.2 ι)]
    ring
  · simp [valueEqZero_9 e]

def setoidMembershipSubmodule {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, setoidMembership Y (fun _ : Q D => submoduleInProof Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem submoduleMembershipUniv (z₀ : B → Z₀) : submoduleMembership_2 t T T₀ = mvPowerSeriesDvdDiagonal (wt t T T₀ fun _ => univ) fun p h x =>
    submoduleInProof_167 t (ValuationConditionConjCondition univ) (ElimCondition_4 univ) (fun q z => z (mulEqZero D q)) p h x *
      adjoinEqTop (∀ b, p ∈ inrInProof_4 V (fun q => mulEqZero D q = b) → setoidMembershipSubmodule t (z₀ b) p x = h.1.2.1 b) := by
  rw [submoduleMembership_2]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [submoduleInProof_167]
  · by_cases e : x.1.1 = h.1.2.1 (mulEqZero D q) <;> simp [submoduleInProof_167, gen, setoidMembershipSubmodule, e]

omit [Fintype B] [DecidableEq B] in
theorem univInl_2 {a : D.A} (ha : D.NodeCondition a) : ValuationConditionConjCondition univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem inrIdentity_40 (b : B) : (inrInProof_4 V fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.subalgebraInProof_35 b).1
  ⟨.inr (.inl a), inrIff.2 ⟨univInl_2 h, ha⟩⟩

theorem xIdentityBound_2 (b : B) : sinInProof (xIdentity_24 D '' {q | mulEqZero D q = b}) - sinInProof (xIdentity_24 D '' {q | ValuationConditionConjCondition univ q ∧ mulEqZero D q = b}) ≤ ε := by
  have h : sinInProof (D.pos '' {a | D.node a = b ∧ D.NodeCondition a}) ≤ sinInProof (xIdentity_24 D '' {q | ValuationConditionConjCondition univ q ∧ mulEqZero D q = b}) := by
    refine eqEmptyOrNonemptyValueNonnegLe ?_ (bornologyIsBounded _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨univInl_2 ha.2, ha.1⟩, rfl⟩
  linarith [(hD.subalgebraInProof_35 b).2, xIdentityBound (r := fun q => mulEqZero D q = b) hD fun _ h => h]

theorem submoduleNePolynomial_2 (z₀ : B → Z₀) (h0 : submoduleMembership_2 t T T₀ ≠ 0) : submoduleInProof_149 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labelledTensor (submoduleMembership_2 t T T₀) (D.elimPos_2 y)) ≤ F.val (labelledTensor (submoduleInProof_149 t T T₀ (fun _ => univ) univ) (D.elimPos_2 y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (inrInProof_4 V fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b) ⊆ inrInProof_4 V fun q => mulEqZero D q = b :=
    fun b => inrInclusion fun _ h => h.2
  have flagInProof : ∀ b, ∀ u ∈ inrInProof_4 V fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b, ∀ (h : PostCarrier_2 Z₀ W₀ X X₀ t) x,
      submoduleInProof_167 t (ValuationConditionConjCondition univ) (ElimCondition_4 univ) (fun q z => z (mulEqZero D q)) u h x ≠ 0 → setoidMembershipSubmodule t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inlNotMemInr v)
    · obtain ⟨hq, rfl⟩ := inrIff.1 hu
      exact equivalenceInProof (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := polynomialIdentity_21 F (D.elimPos_2 y) (wt t T T₀ fun _ => univ) (fun b => setoidMembershipSubmodule t (z₀ b)) (fun b h => h.1.2.1 b)
    (inrIdentity_40 hD) hsub flagInProof
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => xIdentityBound_2 hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← submoduleMembershipUniv t T T₀ z₀, ← submoduleInProof_149] at v1
  simp only [inrEqXIdentity] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨valueNeZero_84 (inrIdentity_40 hD) hsub flagInProof (submoduleMembershipUniv t T T₀ z₀ ▸ h0), by linarith⟩

theorem submoduleNePolynomial (h0 : T₀ ≠ 0) (hact : t.recInProof T ≠ 0) : submoduleInProof_149 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labelledTensor (T₀.inrNode D.node) (Sum.elim y D.pos)) + F.val (labelledTensor (t.recInProof T) (D.elimPos_2 y)) ≤
      F.val (labelledTensor (submoduleInProof_149 t T T₀ (fun _ => univ) univ) (D.elimPos_2 y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.sumSmallGt b := by
  have hc := (pushInl T₀).lamNeZero (pushNeZero (nodeNeZero T₀ hD.gEqInl h0) _)
  have ha := (arithmeticActionInProof_7 t T).lamNeZero hact
  have he := evalIdentityNeZero_2 (V := V) t
  have hp : integralInProof (X := fun (_ : Z₀) _ => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) (fun _ => evalIdentity_2 t V ∅) ≠ 0 := integralNeZero fun _ => he
  have hres := arithmeticActionGt t T T₀
  have hfull : submoduleMembership_2 t T T₀ ≠ 0 := fun h => hres.lamNeZero (valueNeZero_9 (valueNeZero_9 hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := submoduleNePolynomial_2 t T T₀ hD F y (Function.ne_iff.1 h0).choose hfull
  refine ⟨hN, ?_⟩
  have v2 := F.finrankBound hres (D.elimPos_2 y)
  rw [F.mul _ _ _ (valueNeZero_9 hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he hfull, F.integralInProof _ fun _ => he,
    le_antisymm (polynomialLeSum t hD F y) (sumLePolynomial t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.finrankBound (pushInl T₀) (D.elimPos_2 y)
  rw [F.push', show D.elimPos_2 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.finrankBound (arithmeticActionInProof_7 t T) (D.elimPos_2 y)]

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory

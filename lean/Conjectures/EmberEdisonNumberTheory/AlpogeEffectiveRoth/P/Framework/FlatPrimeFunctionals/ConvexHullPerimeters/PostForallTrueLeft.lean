module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def distGt (ι : Z₀) :
    ∀ p, PostCarrier_2 Z₀ W₀ X X₀ t → setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p → ℚ :=
  submoduleInProof_167 t (ValuationConditionConjCondition (insert i H)) (ElimCondition_4 (insert i H)) fun q z => if elimInProof_24 D q = some i then ι else z (mulEqZero D q)

def rangeConditionImage : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun h : PostCarrier_2 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => distGt t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def submoduleInProof_360 (ι : Z₀) : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (wt t T T₀ (drop s (D.hMap_27 i) ι)) (distGt t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem dropEqMul (b : B) (ι : Z₀) (h : PostCarrier_2 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = adjoinEqTop (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (adjoinEqTop (_ ≠ ι)), ← submoduleEqMul]
  congr 1
  refine propextExactsEq ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem insertIffElim {H : Finset D.C} {i : D.C} {q : Q D} :
    ValuationConditionConjCondition (insert i H) q ↔ elimInProof_24 D q = some i ∨ ValuationConditionConjCondition H q := by
  rw [ValuationConditionConjCondition, ValuationConditionConjCondition, elimConditionIffElim_2, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem distGtEqSubmodule (ι : Z₀) {q : Q D} (hq : elimInProof_24 D q ≠ some i) (h : PostCarrier_2 Z₀ W₀ X X₀ t) (x : submoduleInProof Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x = submoduleInProof_167 t (ValuationConditionConjCondition H) (ElimCondition_4 H) (fun q z => z (mulEqZero D q)) (.inr q) h x := by
  simp only [distGt, submoduleInProof_167, insertIffElim, elimConditionIffElim_2, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem locIdentity_26 (ι : Z₀) {q : Q D} (hq : elimInProof_24 D q = some i) (h : PostCarrier_2 Z₀ W₀ X X₀ t) (x : submoduleInProof Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x = adjoinEqTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q)) * adjoinEqTop (x.1.1 = ι) *
      (post t q (locInProof_2 t q (h.2 ι)) x.2.2 * adjoinEqTop (∀ ι', ι' ≠ ι → x.2.1 ι' = locInProof_2 t q (h.2 ι'))) := by
  simp only [distGt, submoduleInProof_167, gen, cardLeN, insertIffElim, elimConditionIffElim_2, hq, true_or, ite_true, postIdentity t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include hD

theorem submoduleIdentity_103 : rangeConditionImage t T T₀ s H i = submoduleInProof_149 t T T₀ s (insert i H) + ∑ ι, submoduleInProof_360 t T T₀ s H i ι := by
  funext x
  simp only [rangeConditionImage, submoduleInProof_149, submoduleInProof_360, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type (α₂ := Z₀), Pi.add_apply, Finset.sum_apply, dropEqMul]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, submoduleInProof_167 t (ValuationConditionConjCondition (insert i H)) (ElimCondition_4 (insert i H)) (fun q z => z (mulEqZero D q)) p h (x p) =
      distGt t H i (h.1.2.1 (D.hMap_27 i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : elimInProof_24 D q = some i <;> simp only [distGt, submoduleInProof_167, hq, ite_true, ite_false]
      rw [elimInProof_59 hD hq]
  simp only [right]
  rw [← sumIdentity_97 (h.1.2.1 (D.hMap_27 i)) fun ι => wt t T T₀ s h * ∏ p, distGt t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.hMap_27 i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem locIdentity_22 {q : Q D} (hq : elimInProof_24 D q = some i) (h : PostCarrier_2 Z₀ W₀ X X₀ t) (x : submoduleInProof Z₀ W₀ t) :
    submoduleInProof_167 t (ValuationConditionConjCondition H) (ElimCondition_4 H) (fun q z => z (mulEqZero D q)) (.inr q) h x =
      adjoinEqTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q)) * adjoinEqTop (x.2.1 = fun ι => locInProof_2 t q (h.2 ι)) := by
  simp only [submoduleInProof_167, gen, exactsEq t (notElimCondition_2 hi hq), notElimFalseNeTrue hD hi hq, IsEmpty.forall_iff,
    oneIdentity_4, mul_one]

theorem submoduleIdentity_191 [Nonempty Z₀] :
    IsRationalTensorRestriction (rangeConditionImage t T T₀ s H i) (tensorKroneckerProduct (submoduleInProof_149 t T T₀ s H) (famBox_2 Z₀ (inrInProof_4 V fun q => elimInProof_24 D q = some i))) := by
  rw [submoduleInProof_149, famBox_2, mulIdentity_84]
  refine mulSumSumComm (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.locInProof_11 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [distGt, submoduleInProof_167]
  by_cases hq : elimInProof_24 D q = some i
  · refine Loc.mprInProof (fun (x : submoduleInProof Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [locIdentity_26 t H i _ hq, locIdentity_22 t hD hi hq, Equiv.refl_apply, inrIff, hq,
      forall_true_left, updateInProof_3]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sumIdentity_95 (locInProof_2 t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.locInProof_11 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [distGtEqSubmodule t H i _ hq, hq]

theorem submoduleEvalIdentity_2 (ι : Z₀) : IsRationalTensorRestriction (tensorKroneckerProduct (submoduleInProof_360 t T T₀ s H i ι) (evalIdentity_2 t V ∅))
    (tensorKroneckerProduct (evalIdentity_2 t V {i}) (submoduleInProof_149 t T T₀ (drop s (D.hMap_27 i) ι) H)) := by
  rw [submoduleInProof_360, evalIdentity_2, evalIdentity_2, submoduleInProof_149, mulIdentity_84, mulIdentity_84]
  refine mulSumSumComm (toFunInvFun_5 t fun _ => only (D.hMap_27 i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, dropEqMul, dropEqMul]
    by_cases e : h.1.1.2.1 (D.hMap_27 i) = ι
    · simp [toFunInvFun_5, e]
    have key : ∀ b, ¬only (D.hMap_27 i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, toFunInvFun_5, finsuppDomLCongr, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.locInProof_11 (fun x => (x.2, x.1)) fun h _ x => by simp [distGt, submoduleInProof_167, elimElimCondition, toFunInvFun_5]
  by_cases hb : mulEqZero D q = D.hMap_27 i
  · refine Loc.subst (fun x : submoduleInProof Z₀ W₀ t × PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t => adjoinEqTop (elimInProof_24 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.hMap_27 i) ι (mulEqZero D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (mulEqZero D q) ≠ ι := by
      rw [mul_one, dropEqMul] at hh
      exact hb ▸ equivalenceInProof (left_ne_zero_of_mul hh)
    by_cases hq : elimInProof_24 D q = some i
    · simp only [locIdentity_26 t H i _ hq, locIdentity_22 t hD hi hq, elimElimCondition, Sum.elim_inr, toFunInvFun_5, Equiv.coe_fn_mk,
        locEqElim, locEqUpdate t _ _ q hc, hc, iteEqRightEq t (notElimCondition q),
        postIdentity t (elimConditionIffElim.2 hq), updateInProof_7, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [distGtEqSubmodule t H i _ hq, submoduleInProof_167, gen, elimElimCondition, Sum.elim_inr, toFunInvFun_5, Equiv.coe_fn_mk,
        locEqElim, locEqUpdate t _ _ q hc, hc, iteEqRightEq t (notElimCondition q),
        iteEqRightEq t (mt elimConditionIffElim.1 hq), hq, IsEmpty.forall_iff, oneIdentity_4, one_mul, Option.elim_some]
      rw [mul_left_comm, updateEqMul t _ q hz fun ι => locInProof_2 t q (h.1.2 ι), mul_assoc]
  · have hq : elimInProof_24 D q ≠ some i := mt (elimInProof_59 hD) hb
    have hc : only (D.hMap_27 i) ι (mulEqZero D q) = none := ite_eq_right hb
    refine Loc.locInProof_11 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [distGtEqSubmodule t H i _ hq, submoduleInProof_167, elimElimCondition, Sum.elim_inr, toFunInvFun_5, Equiv.coe_fn_mk,
      locEqElim, locIdentity_16 t _ _ q hc, hc, iteEqRightEq t (notElimCondition q),
      iteEqRightEq t (mt elimConditionIffElim.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → EuclideanPlane) {U : ℝ}
  (hU : ∀ s, submoduleInProof_149 t T T₀ s H ≠ 0 → F.val (labelledTensor (submoduleInProof_149 t T T₀ s H) (D.elimPos_2 y)) ≤ U)
include hU

theorem polynomialLePos_2 [Nonempty Z₀] (h0 : rangeConditionImage t T T₀ s H i ≠ 0) :
    F.val (labelledTensor (rangeConditionImage t T T₀ s H i) (D.elimPos_2 y)) ≤
      U + sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := submoduleIdentity_191 t T T₀ s hD hi
  have hN : submoduleInProof_149 t T T₀ s H ≠ 0 := fun h => hres.lamNeZero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.finrankBound hres _).trans ((F.mulLeMax ..).trans (add_le_add (hU s hN) ?_))
  rw [polynomialEqLog_3, inrEqXIdentity]
  exact mul_le_mul_of_nonneg_right (xIdentityLePos hD i) (Real.log_natCast_nonneg _)

theorem polynomialLeSub (ι : Z₀) (h0 : submoduleInProof_360 t T T₀ s H i ι ≠ 0) :
    F.val (labelledTensor (submoduleInProof_360 t T T₀ s H i ι) (D.elimPos_2 y)) ≤ U - t.evalNeTop i := by
  have hres := submoduleEvalIdentity_2 t T T₀ s hD hi ι
  have hN : submoduleInProof_149 t T T₀ (drop s (D.hMap_27 i) ι) H ≠ 0 := fun h =>
    hres.lamNeZero (valueNeZero_9 h0 (evalIdentityNeZero_2 t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.finrankBound hres (D.elimPos_2 y)).trans (F.mulLeMax ..)
  rw [F.mul _ _ _ h0 (evalIdentityNeZero_2 t)] at h
  linarith [hU _ hN, sumLePolynomial t F y, polynomialLeSum_2 t hD F y i]

theorem polynomialLePos [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.Vleft (D.elimPos_2 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.evalNeTop i) (h0 : submoduleInProof_149 t T T₀ s (insert i H) ≠ 0) :
    F.val (labelledTensor (submoduleInProof_149 t T T₀ s (insert i H)) (D.elimPos_2 y)) ≤
      U + sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.elimPos_2 y) ≤ G := (F.vleftBound_3 _).trans hG
  have differentiableOnEqExp := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hG2Impl : 0 ≤ G * Real.log 2 := mul_nonneg ((F.valueNonneg_17 _).trans hg) hLogIdentity_3.le
  have hV : 0 ≤ sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (valueNonneg_37 (Set.toFinite _).isBounded) differentiableOnEqExp
  set R := (-1 : ℚ) • ∑ ι, submoduleInProof_360 t T T₀ s H i ι with hR
  have hsum : submoduleInProof_149 t T T₀ s (insert i H) = rangeConditionImage t T T₀ s H i + R := by
    rw [submoduleIdentity_103 t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have hCoeToNNRealIdentity_3 : R ≠ 0 → F.val (labelledTensor R (D.elimPos_2 y)) ≤ U := fun h => by
    have := F.infinitePlaceLeLogHeight _ (D.elimPos_2 y) (polynomialLeSub t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg differentiableOnEqExp]
  rw [hsum] at h0 ⊢
  by_cases hI : rangeConditionImage t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [hCoeToNNRealIdentity_3 h0]
  have hPost := polynomialLePos_2 t T T₀ s hD hi F y hU hI
  by_cases hR0Impl : R = 0
  · rw [hR0Impl, add_zero]
    linarith
  have hunit : F.val (labelledTensor (equalityTensor (A := Bool) univ) (D.elimPos_2 y)) ≤ G * Real.log 2 := (div_le_iff₀ hLogIdentity_3).1 hg
  exact (F.add _ _ _ hI hR0Impl h0).trans (add_le_add (max_le hPost (by linarith [hCoeToNNRealIdentity_3 hR0Impl])) hunit)

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory

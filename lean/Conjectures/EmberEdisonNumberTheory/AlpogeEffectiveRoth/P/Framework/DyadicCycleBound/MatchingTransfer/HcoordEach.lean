module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.ActInrCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.MatchingTransfer.ToRingHomEqFinrank

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : AddMonoidAlgebraData} {J submoduleSubmonoidEnd : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] (A : matrixAddSubgroup x w)

def AddSubgroupElimCondition (D i : ℕ) (p : AddMonoidAlgebraData) : Prop := ∀ (y : Bool → addSubgroupInProof x w → F) t,
  ConstVarSaturationData D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, adjoinEqTop (InlCondition_2 a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev maximalIdealMembership (b : Bool) : matrixInProof_45 x w ⊕ submoduleInProof_7 x w := .inl (.inl (.inl (.inl b)))
def hcoordEach (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (y : J → addSubgroupInProof x w → F) (t : J → Bool × addSubgroupInProof x w → F) (v : J → matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) : submoduleInProof_3 :=
  adjoinEqTop (rangeRenaming c) * (adjoinEqTop (∀ j, v j = v (fderivIdentityInl c j)) *
    ∏ j, existsMatrixTrace A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma sumEqElim_2 {R : Type} {a : Bool ⊕ R → F} (h : hvImpl a ≤ 1) (k : Bool → ℕ) :
    ∑ st : addMonoidAlgebra, adjoinEqTop ((fun c => if st = some c then 1 else 0) = k) * adjoinEqTop (InlCondition_2 a st) =
      (adjoinEqTop ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : submoduleInProof_3) := by
  obtain ⟨s, hs⟩ : ∃ s : addMonoidAlgebra, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [hvImpl, sumIdentity_41, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, InlCondition_2 a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← propextExactsEq (hs c), aIdentity_14]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, pIff]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (adjoinEqTop (_ = s)), sumIdentity_4]

lemma elimIdentity_23 (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) (y y' : addSubgroupInProof x w → F) (t t' : Bool × addSubgroupInProof x w → F) :
    FilterExpCondition_2 D i p 1 0 (fun _ : Unit => adjoinEqTop (y = y') * submoduleInProof_94 t * submoduleInProof_94 t')
      (fun _ (v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * submoduleInProof_94 t'))
      fun _ v c => if v (maximalIdealMembership c) = 1 then 1 else 0 := by
  refine (addGtMul_2 (m' := 0) (FilterExpCondition_2.ackMembership fun _ : Unit => h2 (cond · y' y) t) (fun _ => submoduleInProof_94 t') (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl)
    fun _ => by simpa [submoduleInProof_94] using oneBound_3 _).congr (fun _ => by simp only [submoduleInProof_94, ← mulIdentity_11, cond]; ring) fun _ k => ?_
  simp only [sumEqElim, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset addMonoidAlgebra))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (sumEqElim_2 (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma inlIdentity_78 (t : Bool × addSubgroupInProof x w → F) : FilterExpCondition_2 D i p 1 0 (fun _ : Unit => submoduleInProof_94 t)
    (fun _ (v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) => adjoinEqTop ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * submoduleInProof_94 t)
    fun _ v c => if v (maximalIdealMembership c) = 1 then 1 else 0 := by
  refine ((FilterExpCondition_2.const (f := fun _ : Unit => submoduleInProof_94 t) (m := 0) (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl)
    fun _ => by simpa [submoduleInProof_94] using oneBound_3 _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (adjoinEqTop (_ = (0 : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F))), sumIdentity_4]
  simp

lemma submoduleIdentity_46 (h0 : ElimActCondition A) (h1 : ElimCondition A) (h2 : AddSubgroupElimCondition A D i p) (c : J → Bool ⊕ submoduleSubmonoidEnd → F) (y : J → addSubgroupInProof x w → F)
    (t : J → Bool × addSubgroupInProof x w → F) :
    FilterExpCondition_2 D i p (card J) 0 (fun _ : Unit => adjoinEqTop (rangeRenaming c ∧ ∀ i j, InlInrCondition c i j → ∀ k, y i k = y j k) * ∏ j, submoduleInProof_94 (t j))
      (fun _ => hcoordEach A c y t) fun _ v b => wt fun j => v j (maximalIdealMembership b) * c j (.inl false) := by
  by_cases hvImpl : rangeRenaming c
  swap
  · exact constAevalIff (fun _ => by simp [hvImpl]) fun _ _ => by simp [hcoordEach, hvImpl]
  have h := fderivIdentity_4 c hvImpl
  let f := fun j (v : matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F) => existsMatrixTrace A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => adjoinEqTop (c j (.inl true) = 1 → ∀ k, y j k = y (fderivIdentityInl c j) k) * submoduleInProof_94 (t j)
  have one : ∀ j : {j // InlCondition c j}, FilterExpCondition_2 D i p 1 0 (fun _ : Unit => g j * if fderivIdentityInl c j = j then 1 else g (fderivIdentityInl c j))
      (fun _ v => f j v * if fderivIdentityInl c j = j then 1 else f (fderivIdentityInl c j) v)
      fun _ v b => if v (maximalIdealMembership b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : fderivIdentityInl c j = j
    · simpa only [f, g, existsMatrixTrace, n, inlNeOne h n, ite_true, ite_false, mul_one, false_imp_iff, oneIdentity_4, one_mul]
        using inlIdentity_78 (t j)
    · have k := inlIdentity_16 h n a
      refine (elimIdentity_23 h0 h1 h2 (y j) (y (fderivIdentityInl c j)) (t j) (t (fderivIdentityInl c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (fderivIdentityInl c j) <;> simp [e]
      · simp only [f, existsMatrixTrace, n, k, ite_true, ite_false]
  refine sumCongrExacts (n := fun _ v b => ∑ j : {j // InlCondition c j}, if v j (maximalIdealMembership b) = 1 then 1 else 0)
    (((FilterExpCondition_2.inlMemInr one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [propextExactsEq (and_iff_right hvImpl), iffInl h, ← prodIdentity, ← prod_mul_distrib, prod_pair (inlConditionIff h)]
  · simp only [hcoordEach, hvImpl, oneIdentity_4, one_mul]
    exact prodIdentity_24 (inlConditionIff h) (fun v : {j // InlCondition c j} → matrixInProof_45 x w ⊕ submoduleInProof_7 x w → F =>
      adjoinEqTop ((fun b => ∑ j, if v j (maximalIdealMembership b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (valueEqZero_7 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (InlCondition c)) (by simp) fun j => if v j (maximalIdealMembership b) = 1 then 1 else 0, sum_filter,
      sumIdentity_41]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (maximalIdealMembership b) = 1
    · have := not_not.1 fun o => castEqOne.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, InlCondition, this]
    · simp [castEqOne.1 a]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory

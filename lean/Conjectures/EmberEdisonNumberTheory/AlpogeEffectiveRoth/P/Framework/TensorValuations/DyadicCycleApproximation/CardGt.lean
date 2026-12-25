module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.SubLoc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.LoadPos

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem iffForallFinTwoForallBool {p : weierstrassCurveSubmodule → Prop} : (∀ l, p l) ↔ p (loadInProof_2 0) ∧ p (loadInProof_2 1) ∧ p (loadInProof_2 2) ∧ p (loadInProof_2 3) := by
  simp only [loadInProof_2, Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  tauto

theorem univCard_5 : LogIdentityCondition loadInProof (equalityTensor (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  have h : MaxCondition (equalityTensor (A := Y) univ) (logIdentity (fun i : Fin 3 => loadInProof i.castSucc) fun _ => Y) := by
    refine MaxCondition.sub' (fun _ a _ => a) fun z => ?_
    suffices h : (∀ l ∈ univ, ∀ l' ∈ univ, z l = z l') ↔
        ∀ i : Fin 3, z (loadInProof i.castSucc false) = z (loadInProof i.castSucc true) by
      simp only [equalityTensor, logIdentity, h]
      congr
    refine ⟨fun h e => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
    have h0 : z (loadInProof_2 0) = z (loadInProof_2 1) := h 0
    have h1 : z (loadInProof_2 2) = z (loadInProof_2 3) := h 1
    have h2 : z (loadInProof_2 0) = z (loadInProof_2 3) := h 2
    have h3 : ∀ l, z l = z (loadInProof_2 0) := iffForallFinTwoForallBool.2 ⟨rfl, h0.symm, h1.trans h2.symm, h2.symm⟩
    exact fun l _ l' _ => (h3 l).trans (h3 l').symm
  refine h.trans (logIdentityGt_2 Fin.castSucc fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

theorem cardGt_13 [Nonempty Y] {T : (weierstrassCurveSubmodule → Y) → ℚ} (hT : Integral T) :
    LogIdentityCondition loadInProof T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  have h : MaxCondition T (logIdentity (fun i : Fin 4 => loadInProof (![0, 1, 2, 2] i)) fun _ => Y) := by
    refine MaxCondition.logIdentity_11 loadInProof_2 (fun v x y =>
      ![t fun l => if l.2 then (if l.1 = 0 then y 2 else y 3) else if l.1 = 0 then x else y 0,
        if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] v)
      (fun v x y y' hy => ?_) fun z => ?_
    · fin_cases v
      · simp [hy 0 false rfl, hy 2 false rfl, hy 3 false rfl]
      · simp [hy 0 true rfl]
      · simp [hy 1 false rfl]
      · simp [hy 1 true rfl, hy 2 true rfl, hy 3 true rfl]
    · rw [Fintype.sum_eq_single ![z (loadInProof_2 1), z (loadInProof_2 2), z (loadInProof_2 2), z (loadInProof_2 3)], ht]
      · simp only [Fin.prod_univ_four]
        simp only [Matrix.cons_val, and_self, ite_true, Int.cast_one, mul_one]
        exact congrArg (fun w => (t w : ℚ)) (funext (iffForallFinTwoForallBool.2 ⟨rfl, rfl, rfl, rfl⟩))
      · intro y hy
        by_contra h0
        simp only [Fin.prod_univ_four, Matrix.cons_val, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
          mul_zero, ite_eq_right_iff, Classical.not_imp] at h0
        obtain ⟨⟨h2, h3⟩, h1, h0, -⟩ := h0
        refine hy (funext fun i => ?_)
        fin_cases i
        exacts [h0, h1, h2.trans h1, h3]
  refine h.trans (logIdentityGt_2 _ fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le

end GridTensorNetworks

end ArithmeticProofFramework

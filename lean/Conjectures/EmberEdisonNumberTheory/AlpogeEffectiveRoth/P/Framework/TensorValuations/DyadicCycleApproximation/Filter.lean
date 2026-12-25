module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.EdgeSignType
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.ToFunEn

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def filterInProof_3 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem filterGt_4 (π : Equiv.Perm V) :
    MaxCondition (filterInProof_3 π Y) (logIdentity (fun v b => cond b (π v) v) fun _ => Y) := by
  refine MaxCondition.intermediateFieldGt (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, logIdentity, ite_zero_mul_ite_zero, mul_one, filterInProof_3]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases hvImpl : π v = v
  · simp [hvImpl]
  · simp [hvImpl, Ne.symm hvImpl]

omit [DecidableEq V] [Fintype Y] in
theorem filterIdentity_9 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : tensorPower n (filterInProof_3 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = filterInProof_3 π W x := by
  rw [tensorPower, filterInProof_3]
  simp only [filterInProof_3, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem minBound_4 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v hvImpl => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at hvImpl ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem filterInProof_22 {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (hexpImpl : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    MemExpCondition O (filterInProof_3 π (Fin (2 ^ β))) (edgeInProof en (Fin (2 ^ 4))) := by
  refine MemExpCondition.expBound_12 integralInProof_13 valueNeZero_144 fun F hF => ?_
  refine (F.finrankBound (filterGt_4 π).finrankBound id).trans (le_trans ?_ (F.finrankBound logIdentityGt.finrankBound id))
  have key := sumLeEn h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have differentiableOnEqExp : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.logIdentity, differentiableOnEqExp, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (minBound_4 π S)
    have h2 := hexpImpl S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

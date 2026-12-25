module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.RelativeInequalityAt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.LamEquivCondition
open Finset hPowIdentity_7 Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aevalEqZero_2
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma mulLeAdd_34 (S : J → Prop) (h i : ℕ) : h * subgroupEquivEval (fun j => S j ∧ finrankLeMinpoly S j % h = i) ≤ subgroupEquivEval S + h := by
  have count : #{j | S j ∧ finrankLeMinpoly S j % h = i} ≤ #(range (subgroupEquivEval S / h + 1)) := by
    refine card_le_card_of_injOn (finrankLeMinpoly S · / h) (fun j hj => ?_) fun a ha b hb e => ?_
    · have hS : S j := (mem_filter.1 hj).2.1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (cardLtCardEquivFinLt hS).le))
    · obtain ⟨genSubgroupEquiv, aevalMemSubmodule⟩ := (mem_filter.1 ha).2
      obtain ⟨CoeffConstantZeroCondition, normLeC⟩ := (mem_filter.1 hb).2
      exact iEqJ genSubgroupEquiv CoeffConstantZeroCondition (Nat.ext_div_mod e (aevalMemSubmodule.trans normLeC.symm))
  rw [card_range, ← depIdentity_3] at count
  exact (Nat.mul_le_mul_left _ count).trans (Nat.add_le_add_right (Nat.mul_div_le ..) _)

lemma sumIdentity_272 (S : J → Prop) (b : J → H) : subgroupEquivEval S = ∑ v, subgroupEquivEval fun j => S j ∧ b j = v := by
  simp only [sumIdentity_17]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases S j <;> simp [*]

lemma addIdentity_384 (p : J × Bool → Prop) : subgroupEquivEval p = subgroupEquivEval (fun j => p (j, true)) + subgroupEquivEval fun j => p (j, false) := by
  simp only [sumIdentity_17, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma cardBound_201 (a b : J → H) (u : H) (i : ℕ) :
    card H * subgroupEquivEval (fun j => a j = u ∧ finrankLeMinpoly (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      subgroupEquivEval (a · = u) + card H * card H := by
  rw [sumIdentity_272 _ b, sumIdentity_272 (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (subgroupEquivEval (fun j => a j = u ∧ b j = v) + card H) := by
        refine sum_le_sum fun v _ => (Nat.mul_le_mul_left _ (candLe ?_)).trans (mulLeAdd_34 _ _ i)
        rintro j ⟨⟨rfl, h⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
    _ = _ := by simp [sum_add_distrib]

lemma cardBound_97 [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * subgroupEquivEval (fun e => p e = u ∧ c e.1 = w) ≤ subgroupEquivEval (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨finrankLeMinpoly (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have first := cardBound_201 (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have second := cardBound_201 (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (a := p (_, false) = p (_, false))] at second
  simp only [addIdentity_384, Equiv.symm_apply_eq, Fin.ext_iff, mul_add]
  omega

lemma cardLeN [AddCommGroup H] {r β : ℕ} {p c : E → H} (h : ∀ u w, subgroupEquivEval (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β, (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  let σ : E → Fin r × Fin β := fun e => finProdFinEquiv.symm
    ⟨finrankLeMinpoly (fun i => p i = p e ∧ c i = c e) e, (cardLtCardEquivFinLt ⟨rfl, rfl⟩).trans_le (h ..)⟩
  refine ⟨fun e => (((σ e).1, c e - p e), (σ e).2), fun i j hij => ?_, fun e => add_sub_cancel ..⟩
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := hij
  have hc : c i = c j := by rwa [hp, sub_left_inj] at hc
  have hr := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2 : σ i = σ j))
  simp only [hp, hc] at hr
  exact iEqJ ⟨hp, hc⟩ ⟨rfl, rfl⟩ hr

lemma vLeSum (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  refine ⟨M / (h * β) + 1, ?_, ?_⟩ <;> rw [mul_comm _ β, ← mul_assoc h]
  · exact (Nat.lt_mul_div_succ _ (by positivity)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _

lemma powBoundInProof_360 {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) :=
  calc _ = h * (r * h * (ld * d)) ^ 2 := by ring
    _ ≤ h * (r * h * (C * β)) ^ 2 := by gcongr
    _ = C ^ 2 * (h * (h * (r * β)) ^ 2) := by ring
    _ ≤ C ^ 2 * (h * (2 * (M ^ 2 + t ^ 2))) := by
        gcongr
        exact (Nat.pow_le_pow_left hr 2).trans add_sq_le
    _ = _ := by ring

lemma condLeSum (a b : J → H) : ∑ u, subgroupEquivEval (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, subgroupEquivEval (a · = u) ^ 2 + ∑ u, subgroupEquivEval (b · = u) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [addIdentity_384]
  exact add_sq_le

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.LamEquivCondition

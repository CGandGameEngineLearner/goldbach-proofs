import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Max

section
namespace RankScenarios

open Finset

variable {I J R : Type*}

theorem surviving (events : Finset I) (deleted : Finset J)
    (rows : I → Finset R) (owners : R → Finset J)
    (payment : I → J → ℝ) (charge : I → ℝ) (weight : J → ℝ) (budget : ℝ)
    (pos : ∀ e ∈ events, ∀ j ∈ deleted, 0 ≤ payment e j)
    (caps : ∀ j ∈ deleted, ∑ e ∈ events, payment e j ≤ weight j)
    (cover : ∀ e ∈ events, ∀ i ∈ rows e, charge e ≤ ∑ j ∈ owners i, payment e j)
    (legal : ∑ j ∈ deleted, weight j ≤ budget)
    (large : budget < ∑ e ∈ events, charge e) :
    ∃ e ∈ events, ∀ i ∈ rows e, ¬ owners i ⊆ deleted := by
  classical
  by_contra! bad
  have per : ∀ e ∈ events, charge e ≤ ∑ j ∈ deleted, payment e j := by
    intro e he
    obtain ⟨i, hi, hsub⟩ := bad e he
    exact (cover e he i hi).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => pos e he j hj))
  have total := sum_le_sum per
  rw [sum_comm] at total
  exact large.not_ge (total.trans ((sum_le_sum caps).trans legal))

theorem branch {start final owners : Finset J} [DecidableEq J]
    (h : start ⊆ final) (hrow : owners ⊆ final) :
    start ∪ owners ⊆ final := Finset.union_subset h hrow

theorem preserve (ids : Finset I) (mass direction coeff : I → ℝ) (step : ℝ)
    (h : ∑ i ∈ ids, direction i * coeff i = 0) :
    ∑ i ∈ ids, (mass i + step * direction i) * coeff i =
      ∑ i ∈ ids, mass i * coeff i := by
  simp_rw [add_mul, mul_assoc step]
  rw [sum_add_distrib, ← mul_sum, h, mul_zero, add_zero]

theorem improve (ids : Finset I) (mass direction price : I → ℝ) {step : ℝ}
    (hk : 0 ≤ step) (hc : 0 ≤ ∑ i ∈ ids, direction i * price i) :
    ∑ i ∈ ids, mass i * price i ≤
      ∑ i ∈ ids, (mass i + step * direction i) * price i := by
  simp_rw [add_mul, mul_assoc step]
  rw [sum_add_distrib, ← mul_sum]
  exact le_add_of_nonneg_right (mul_nonneg hk hc)

theorem same_factor {low hi hereUpper factor : ℝ}
    (h : hi ≤ hereUpper) (hlocal : hereUpper ≤ factor * low) :
    hi ≤ factor * low := h.trans hlocal

end RankScenarios
end

section
namespace WeightedRows
open Finset
variable {I J : Type} [Fintype J] (z : J) (V : I → J → ℝ) (c : I → ℝ)

theorem direction (s : Finset I)
    (bad : ¬ LinearIndependent ℝ (fun i : ↥s => V i.val)) :
    ∃ a : I → ℝ, (∑ i ∈ s, a i • V i) = 0 ∧ (∃ i ∈ s, a i ≠ 0) ∧
      (∑ i ∈ s, a i * c i) ≤ 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at bad
  push Not at bad
  obtain ⟨b, h, i, hi⟩ := bad
  let a (u : I) : ℝ := if hu : u ∈ s then b ⟨u, hu⟩ else 0
  have ha : (∑ u ∈ s, a u • V u) = 0 := by
    rw [Finset.sum_subtype s (p := fun u => u ∈ s) (F := inferInstanceAs (Fintype ↥s)) (fun _ => Iff.rfl)]
    simpa [a] using h
  have ne : a i.val ≠ 0 := by simpa [a] using hi
  by_cases sign : (∑ u ∈ s, a u * c u) ≤ 0
  · exact ⟨a, ha, ⟨i.val, i.property, ne⟩, sign⟩
  refine ⟨fun u => -a u, ?_, ⟨i.val, i.property, neg_ne_zero.mpr ne⟩, ?_⟩
  · simp only [neg_smul, Finset.sum_neg_distrib, ha, neg_zero]
  · simp only [neg_mul, Finset.sum_neg_distrib]
    exact neg_nonpos.mpr (le_of_not_ge sign)

theorem compress (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hv : ∀ i ∈ s, 0 < V i z) :
    ∃ (t : Finset I) (u : I → ℝ), t ⊆ s ∧ LinearIndependent ℝ (fun i : ↥t => V i.val) ∧
      t.card ≤ Fintype.card J ∧ (∀ i ∈ t, 0 < u i) ∧
      (∑ i ∈ t, u i • V i) = ∑ i ∈ s, w i • V i ∧
      (∑ i ∈ s, w i * c i) ≤ ∑ i ∈ t, u i * c i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases good : LinearIndependent ℝ (fun i : ↥s => V i.val)
    · refine ⟨s, w, Subset.rfl, good, ?_, hw, rfl, le_rfl⟩
      simpa only [Fintype.card_coe, Module.finrank_pi] using good.fintype_card_le_finrank
    obtain ⟨a, ha, ⟨j, hj, hne⟩, hc⟩ := direction V c s good
    have hp : ∃ i ∈ s, 0 < a i := by
      by_contra! hn
      have h0 := congrFun ha z
      rw [Finset.sum_apply] at h0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      have hl : (∑ i ∈ s, a i * V i z) < ∑ _i ∈ s, (0 : ℝ) :=
        Finset.sum_lt_sum (fun i hi => mul_nonpos_of_nonpos_of_nonneg (hn i hi) (hv i hi).le)
          ⟨j, hj, mul_neg_of_neg_of_pos (lt_of_le_of_ne (hn j hj) hne) (hv j hj)⟩
      rw [h0, Finset.sum_const_zero] at hl
      exact lt_irrefl _ hl
    obtain ⟨i, hi, hip⟩ := hp
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (s.filter fun k => 0 < a k)
      (fun k => w k / a k) ⟨i, mem_filter.mpr ⟨hi, hip⟩⟩
    obtain ⟨hms, hma⟩ := mem_filter.mp hm
    let δ := w m / a m
    have hd : 0 < δ := div_pos (hw m hms) hma
    let b (k : I) := w k - δ * a k
    have hm0 : b m = 0 := by
      unfold b δ
      rw [div_mul_cancel₀ _ hma.ne', sub_self]
    have hn : ∀ k ∈ s, 0 ≤ b k := by
      intro k hk
      apply sub_nonneg.mpr
      by_cases hk' : 0 < a k
      · exact (le_div_iff₀ hk').mp (hmin k (mem_filter.mpr ⟨hk, hk'⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hd.le (le_of_not_gt hk')).trans (hw k hk).le
    let t := s.filter fun k => 0 < b k
    have ht : t ⊆ s := filter_subset _ _
    have hlt : t ⊂ s := by
      refine ⟨ht, fun rev => ?_⟩
      exact (mem_filter.mp (rev hms)).2.ne' hm0
    have gone : ∀ k ∈ s, k ∉ t → b k = 0 := by
      intro k hk hn'
      exact le_antisymm (le_of_not_gt (fun h => hn' (mem_filter.mpr ⟨hk, h⟩))) (hn k hk)
    have hb : (∑ k ∈ t, b k • V k) = ∑ k ∈ s, w k • V k := by
      rw [Finset.sum_subset ht (fun k hk hkt => by rw [gone k hk hkt, zero_smul])]
      simp only [b, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ha,
        smul_zero, sub_zero]
    have hcost : (∑ k ∈ s, w k * c k) ≤ ∑ k ∈ t, b k * c k := by
      rw [Finset.sum_subset ht (fun k hk hkt => by rw [gone k hk hkt, zero_mul])]
      simp only [b, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hc₀ := mul_nonpos_of_nonneg_of_nonpos hd.le hc
      linarith only [hc₀]
    obtain ⟨u, v, hu, li, small, pos, eq, cost⟩ :=
      ih t hlt b (fun k hk => (mem_filter.mp hk).2) (fun k hk => hv k (ht hk))
    exact ⟨u, v, hu.trans ht, li, small, pos, eq.trans hb, hcost.trans cost⟩

end WeightedRows
end

set_option maxHeartbeats 4000000 in
theorem Conjectures.AiFoundations.SparseScenarioWitnesses :
  (by
  classical
  exact ∀ (E I J A : Type) [Fintype J] (z : J) (events : Finset E) (s : E → Finset I)
    (V : E → I → J → ℝ) (c : E → I → ℝ),
    (∀ e ∈ events, ∀ i ∈ s e, 0 < V e i z) →
    ∃ (T : E → Finset I) (w : E → I → ℝ),
      (∀ e ∈ events, T e ⊆ s e ∧ LinearIndependent ℝ (fun i : ↥(T e) => V e i.val) ∧
        (T e).card ≤ Fintype.card J ∧ (∀ i ∈ T e, 0 < w e i) ∧
        (∑ i ∈ T e, w e i • V e i) = ∑ i ∈ s e, V e i ∧
        (∑ i ∈ s e, c e i) ≤ ∑ i ∈ T e, w e i * c e i) ∧
      ∀ (owners : I → Finset A) (x : E → A → ℝ) (y : E → ℝ) (b : A → ℝ) (B : ℝ),
      (∀ e ∈ events, ∀ i ∈ T e, y e ≤ ∑ a ∈ owners i, x e a) →
      B < ∑ e ∈ events, y e →
      ∀ D : Finset A, (∀ e ∈ events, ∀ a ∈ D, 0 ≤ x e a) →
      (∀ a ∈ D, ∑ e ∈ events, x e a ≤ b a) → (∑ a ∈ D, b a) ≤ B →
      ∃ e ∈ events, ∀ i ∈ T e, ¬ owners i ⊆ D) := by
  classical
  intro E I J A _ z events s V c h
  have useOne : ∀ e, ∃ (t : Finset I) (w : I → ℝ), e ∈ events →
      t ⊆ s e ∧ LinearIndependent ℝ (fun i : ↥t => V e i.val) ∧
      t.card ≤ Fintype.card J ∧ (∀ i ∈ t, 0 < w i) ∧
      (∑ i ∈ t, w i • V e i) = ∑ i ∈ s e, V e i ∧
      (∑ i ∈ s e, c e i) ≤ ∑ i ∈ t, w i * c e i := by
    intro e
    by_cases he : e ∈ events
    · obtain ⟨t, w, pack⟩ := WeightedRows.compress z (V e) (c e) (s e) (fun _ => 1)
        (fun _ _ => zero_lt_one) (h e he)
      exact ⟨t, w, fun _ => by simpa only [one_smul, one_mul] using pack⟩
    · exact ⟨∅, fun _ => 0, fun h' => (he h').elim⟩
  choose T w hTw using useOne
  refine ⟨T, w, hTw, ?_⟩
  intro owners x y b B cover large D pos cap legal
  exact RankScenarios.surviving events D T owners x y b B pos cap cover legal large

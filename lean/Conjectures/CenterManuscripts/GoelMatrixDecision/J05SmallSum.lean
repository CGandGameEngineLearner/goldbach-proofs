import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.J03PowerSum

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Recurrence/SmallSum.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Polynomial Complex ComplexConjugate Size

namespace Recurrence

variable {s t : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {τ : GrowthScale} {S : Set ℂ}

theorem coeff_mem_smallPolyRoots (injective : Function.Injective β) (hβ : ∀ i, β i ≠ 0)
    (order_le : ∑ i, ((Q i).natDegree + 1) ≤ τ.dim t) (root_mem : ∀ i, β i ∈ smallPolyRoots (τ t) S)
    (values : ∀ n < ∑ i, ((Q i).natDegree + 1), expPolySum β Q n ∈ smallPolyValues (τ t) S)
    (i l) : (Q i).coeff l ∈ smallPolyRoots (τ (t + 20)) S := by
  obtain le | lt := le_or_gt ((Q i).natDegree + 1) l
  · exact coeff_eq_zero_of_natDegree_lt le ▸ zero_mem_smallPolyRoots

  let μ (i) := (Q i).natDegree + 1
  have entry_mem (x n) :
      confluentVandermonde β μ n x ∈ smallPolyValues (τ (t + 5)) (S ∪ Set.range β) := by
    have row_lt : n.1 < τ.dim t := n.2.trans_le order_le
    have μ_le : μ x.1 ≤ τ.dim t :=
      (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ x.1)).trans order_le
    unfold confluentVandermonde
    simp only [Matrix.of_apply]
    have hn := row_lt.le
    have hx := x.2.isLt.le.trans μ_le
    (focus open Size in ((with_reducible apply mul_mem_smallPolyValues); (with_reducible apply pow_mem_smallPolyValues); (with_reducible apply natCast_mem_smallPolyValues); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible apply pow_mem_smallPolyValues); (refine mem_smallPolyValues_of_mem ?_; solve | assumption | simp [*]); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have value_mem (n) : (confluentVandermonde β μ).mulVec (fun x => toFn _ (Q x.1) x.2) n ∈
      smallPolyValues (τ t) S := by
    simpa only [μ, confluentVandermonde_mulVec, ofFn_comp_toFn_eq_id_of_natDegree_lt (lt_add_one _)]
      using values n n.2

  have unknowns_le : Fintype.card (Σ j, Fin (μ j)) ≤ τ (t + 5) := by
    simpa using order_le.trans (by (focus open Size in ((with_reducible exact GrowthScale.le_size_of_le_dim le_rfl (by omega)))))
  have root : (Q i).coeff l ∈ smallPolyRoots (τ (t + 10)) (S ∪ Set.range β) :=
    mem_smallPolyRoots_of_linearIndependent unknowns_le
      (Matrix.mulVec_injective_iff.1 (confluentVandermonde_injective injective hβ)) entry_mem
      (fun n => smallPolyValues_mono (τ.mono le_self_add) (by simp)
        (Set.mem_of_eq_of_mem (dotProduct_comm ..) (value_mem n))) ⟨i, l, lt⟩

  have s_le : s ≤ τ.dim t := by
    simpa using (Finset.card_nsmul_le_sum _ _ 1 (by simp)).trans order_le
  exact mem_smallPolyRoots_trans_range (by (focus open Size in ((simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]); ((with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))) root
    fun j => mem_smallPolyRoots_of_le (root_mem j) le_self_add

structure IsSmallPowerSum (τ : GrowthScale) (t : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X])
    (S : Set ℂ := ∅) : Prop where
  root_ne_zero : ∀ i, β i ≠ 0

  coeff_ne_zero : ∀ i, Q i ≠ 0

  conj_eq : ∀ m, conj (expPolySum β Q m) = expPolySum β Q m

  eq_of_isOfFinOrder_div : IsNondegenerate β

  order_le : ∑ i, ((Q i).natDegree + 1) ≤ τ.dim t

  root_mem : ∀ i, β i ∈ smallPolyRoots (τ t) S

  coeff_mem : ∀ i l, (Q i).coeff l ∈ smallPolyRoots (τ t) S

namespace IsSmallPowerSum

section Constants

variable (h : IsSmallPowerSum τ t β Q S)
include h

theorem injective : Function.Injective β := fun i j eq =>
  h.eq_of_isOfFinOrder_div i j (by simp [eq, h.root_ne_zero])

theorem exists_conj : ∃ κ : Fin s → Fin s, (∀ i, κ (κ i) = i) ∧
    (∀ i, β (κ i) = conj (β i)) ∧ ∀ i, Q (κ i) = (Q i).map conj := by
  suffices ∀ i, ∃ j, β j = conj (β i) ∧ Q j = (Q i).map conj by
    choose κ root_conj coeff_conj using this
    exact ⟨κ, fun i => h.injective (by simp [root_conj]), root_conj, coeff_conj⟩

  intro i
  have same_sum (m) : expPolySum (conj ∘ β) (fun i => (Q i).map conj) m = expPolySum β Q m := by
    simpa [expPolySum] using h.conj_eq m
  have collected : (Q i).map conj = ∑ j with β j = conj (β i), Q j :=
    eq_sum_filter (star_injective.comp h.injective) (by simpa using h.root_ne_zero) same_sum i
  obtain ⟨j, hj, -⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (collected.symm.trans_ne (by simp [h.coeff_ne_zero]))
  have root_eq : β j = conj (β i) := (Finset.mem_filter.1 hj).2
  exact ⟨j, root_eq, by simp [collected, ← root_eq, h.injective.eq_iff, Finset.sum_filter]⟩

theorem card_le : s ≤ τ.dim t := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 (by simp)).trans h.order_le

theorem natDegree_lt (i : Fin s) : (Q i).natDegree < τ.dim t :=
  (Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (by simp) (Finset.mem_univ i)).trans
    h.order_le

theorem eval_mem_roots (i : Fin s) {x : ℂ} {T : Set ℂ} (hx : x ∈ T) (subset : S ⊆ T) :
    (Q i).eval x ∈ smallPolyRoots (τ (t + 35)) T := by
  rw [eval_eq_sum_range' (h.natDegree_lt i)]
  refine sum_mem_smallPolyRoots (s := t + 24) (by (focus open Size in ((simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]); (with_reducible exact GrowthScale.le_dim_of_level_le le_rfl (by omega))))) fun l hl => ?_
  have l_le : l ≤ τ.dim t := (Finset.mem_range.1 hl).le
  (focus open Size in ((have := smallPolyRoots_mono le_rfl subset (h.coeff_mem i l)); (with_reducible apply mul_mem_smallPolyRoots); ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega); (with_reducible apply pow_mem_smallPolyRoots); (refine mem_smallPolyRoots_of_mem ?_; solve | assumption | simp [*]); ((with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))

end Constants

variable (h : IsSmallPowerSum τ t β Q)
include h

theorem eval_ne_zero {m : ℕ} (hm : 2 ^ τ (t + 20) ≤ m) (i : Fin s) : (Q i).eval ↑m ≠ 0 := by

  intro root
  have ratio_le (l) : ‖(Q i).coeff l / (Q i).leadingCoeff‖₊ ≤ 2 ^ (τ (t + 10) + 1) :=
    norm_le_of_mem_smallPolyRoots (div_mem_smallPolyRoots (h.coeff_mem i l) (h.coeff_mem i _))
  have bound_le : (Q i).cauchyBound ≤ 2 ^ (τ (t + 10) + 1) + 1 := by
    simpa [cauchyBound, NNReal.finset_sup_div] using fun l _ => ratio_le l
  have m_lt : m < 2 ^ (τ (t + 10) + 1) + 1 :=
    mod_cast (IsRoot.norm_lt_cauchyBound (h.coeff_ne_zero i) root).trans_le bound_le
  exact hm.not_gt (m_lt.trans_le (by (focus open Size in ((with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.pow_le_two_pow); ((with_reducible show OfNat.ofNat _ ≤ _); apply GrowthScale.le_two_pow_of_le); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl); ((with_reducible show OfNat.ofNat _ ≤ _); apply GrowthScale.le_two_pow_of_le); (exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)))))

end IsSmallPowerSum

end Recurrence

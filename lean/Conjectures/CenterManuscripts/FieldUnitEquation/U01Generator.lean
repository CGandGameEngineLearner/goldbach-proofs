import Conjectures.CenterManuscripts.FieldUnitEquation.U00Radical
import Conjectures.CenterManuscripts.FieldPowerCanonical
import Conjectures.CenterManuscripts.FieldLocalizedDecision

/-
SPDX-License-Identifier: Apache-2.0
Effective unit solutions via lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Luke Sernau after Alpöge et al.
with Claude, Copyright 2026 Anthropic, PBC. The shared height and radical
results are used through the verified Merel and Serre modules.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
The entry file contains the full Apache 2.0 license and notices.
-/

namespace EffectiveUnits

open NumberField Polynomial Real Module FieldPowerCanonicalAux
variable {K : Type} [Field K] [NumberField K]

def Small (n : ℕ) (v : List ℚ) : Prop :=
  v.length ≤ n ∧ ∀ q ∈ v, q.num.natAbs ≤ n ∧ q.den ≤ n

def Generator (a : K) (v : List ℚ) : Prop :=
  minpoly ℚ a = pol v ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤

def discrCost (n : ℕ) : ℕ := 4 * n ^ 4 * ((n + 1) * n + n + 1)

omit [NumberField K] in
theorem small_coeff {l : List ℚ} {n : ℕ} (h : Small n l) (i : ℕ) :
    absLogHeight₁ ((pol l).coeff i) ≤ n := by
  rw [pol_coeff]
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hh := h.2 _ (List.getElem_mem hi)
    have le : max (l[i].num.natAbs : ℝ) (l[i].den : ℝ) ≤ n :=
      max_le (by exact_mod_cast hh.1) (by exact_mod_cast hh.2)
    have eq := absLogHeight₁_ratCast (K := ℚ) l[i]
    rw [Rat.cast_id] at eq
    rw [eq]
    exact (Real.log_le_self (by positivity)).trans le
  · rw [List.getD_eq_default _ _ (not_lt.mp hi), absLogHeight₁_zero]
    exact Nat.cast_nonneg _

theorem Generator.rank {l : List ℚ} {a : K} (ha : Generator a l)
    {n : ℕ} (h : Small n l) : finrank ℚ K ≤ n := by
  rw [LocalizeAlgebraic.rank a ha.2, ha.1]
  exact (natDegree_le_of_degree_le (pol_degree_lt l).le).trans h.1

theorem Generator.height {l : List ℚ} {a : K} (ha : Generator a l)
    {n : ℕ} (h : Small n l) : absLogHeight₁ a ≤ ((n : ℝ) + 1) * n + n := by
  let P := (pol l).map (algebraMap ℚ K)
  have hp : P ≠ 0 := by
    unfold P
    rw [← ha.1]
    exact Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a))
  have ht : P.IsRoot a := by
    unfold P
    rw [Polynomial.IsRoot.def, eval_map, ← ha.1]
    exact minpoly.aeval ℚ a
  have hd : P.natDegree ≤ n := natDegree_map_le.trans
    ((natDegree_le_of_degree_le (pol_degree_lt l).le).trans h.1)
  have hc (i : Fin (n + 1)) : absLogHeight₁ (P.coeff i) ≤ n := by
    unfold P
    rw [coeff_map, absLogHeight₁_map]
    exact small_coeff h _
  apply (Polynomial.absLogHeight₁_le_of_isRoot hp ht hd).trans
  refine add_le_add ((affineAbsLogHeight_le_sum _).trans ?_) (Real.log_le_self (Nat.cast_nonneg n))
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hc i)

theorem Generator.discriminant {l : List ℚ} {a : K} (ha : Generator a l)
    {n : ℕ} (h : Small n l) : Real.log (rootDiscr K) ≤ discrCost n := by
  have full : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤ := by
    have incl := IntermediateField.algebra_adjoin_le_adjoin ℚ ({a} : Set K)
    rw [ha.2] at incl
    exact top_unique fun x _ ↦ incl (Algebra.mem_top : x ∈ (⊤ : Subalgebra ℚ K))
  have ht := log_abs_discr_le_of_generators_height_le full (absLogHeight₁_nonneg a)
    (by intro z hz; rw [Set.mem_singleton_iff] at hz; subst z; exact le_rfl)
  apply ((log_rootDiscr_le_log_abs_discr K).trans ht).trans
  unfold discrCost
  push_cast
  have hn := ha.rank h
  have he := ha.height h
  have h0 := absLogHeight₁_nonneg a
  gcongr

end EffectiveUnits

import Conjectures.CenterManuscripts.GoelMatrixDecision.L00Vandermonde

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Size Recurrence Polynomial

variable {s t : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {τ : GrowthScale}

theorem shift_values (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (n : ℕ) :
    ∃ c : Slots Q → ℂ,
      (∀ i, (confluentVandermonde β (mults Q)).mulVec c i = expPolySum β Q (n + i.val)) ∧
      (∀ j, c ⟨j, ⟨(Q j).natDegree, lt_add_one _⟩⟩ = (Q j).leadingCoeff * β j ^ n) := by
  let R (j) := taylor (n : ℂ) (Q j) * C (β j ^ n)
  have deg (j) : (R j).natDegree < mults Q j := by
    unfold R mults
    exact (natDegree_mul_C_le ..).trans_lt (by rw [natDegree_taylor]; omega)
  refine ⟨fun x ↦ toFn _ (R x.1) x.2, ?_, ?_⟩
  · intro i
    rw [confluentVandermonde_mulVec]
    apply sum_congr rfl
    intro j _
    change ((ofFn _ (toFn _ (R j))).eval (i.val : ℂ)) * β j ^ i.val = _
    rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (deg j)]
    simp only [R, eval_mul, eval_C, taylor_eval, Nat.cast_add, add_comm (i.val : ℂ), pow_add,
      mul_assoc]
  · intro j
    change (R j).coeff (Q j).natDegree = _
    have lt' := leadingCoeff_taylor (n : ℂ) (Q j)
    rw [leadingCoeff, natDegree_taylor] at lt'
    rw [show R j = _ from rfl, coeff_mul_C, lt']

theorem read_exp (h : IsSmallPowerSum τ t β Q) (j : Fin s) :
    ∃ w : Fin (countTerms Q) → ℂ, (∀ i, w i ∈ smallPolyRoots (τ (t+30)) ∅) ∧
      ∀ n, β j ^ n = ∑ i, w i * expPolySum β Q (n + i.val) := by
  let u : Slots Q := ⟨j, ⟨(Q j).natDegree, lt_add_one _⟩⟩
  obtain ⟨v, hv, left⟩ := inverse_row h u
  have lead : (Q j).leadingCoeff ∈ smallPolyRoots (τ (t+20)) ∅ :=
    mem_smallPolyRoots_of_le (h.coeff_mem j _) le_self_add
  have ne : (Q j).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (h.coeff_ne_zero j)
  refine ⟨fun i ↦ v i / (Q j).leadingCoeff, fun i ↦ div_mem_smallPolyRoots (hv i) lead, ?_⟩
  intro n
  obtain ⟨c, values, target⟩ := shift_values β Q n
  have e : ∑ i, v i * expPolySum β Q (n + i.val) = (Q j).leadingCoeff * β j ^ n := by
    simp_rw [← values]
    exact (left c).trans (target j)
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, e, mul_div_cancel_left₀ _ ne]
end OrbitMeet

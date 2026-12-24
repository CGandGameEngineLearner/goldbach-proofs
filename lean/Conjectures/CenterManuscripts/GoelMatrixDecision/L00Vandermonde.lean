import Conjectures.CenterManuscripts.GoelMatrixDecision.K09Ray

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

abbrev mults (Q : Fin s → ℂ[X]) (i) := (Q i).natDegree + 1
abbrev countTerms (Q : Fin s → ℂ[X]) := ∑ i, mults Q i
abbrev Slots (Q : Fin s → ℂ[X]) := Σ i, Fin (mults Q i)

theorem inverse_row (h : IsSmallPowerSum τ t β Q) (u : Slots Q) :
    ∃ w : Fin (countTerms Q) → ℂ, (∀ i, w i ∈ smallPolyRoots (τ (t+20)) ∅) ∧
      ∀ c : Slots Q → ℂ, ∑ i, w i * (confluentVandermonde β (mults Q)).mulVec c i = c u := by
  classical
  let A := confluentVandermonde β (mults Q)
  have inj : Function.Injective A.mulVecLin :=
    confluentVandermonde_injective h.injective h.root_ne_zero
  let e := LinearEquiv.ofBijective A.mulVecLin
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj⟩
  let v (i : Fin (countTerms Q)) := Pi.single (M := fun _ ↦ ℂ) i 1
  refine ⟨fun i ↦ (e.symm (v i)) u, ?_, ?_⟩
  · intro i
    have ord : countTerms Q ≤ τ.dim t := h.order_le
    have entry (x n) : A n x ∈ smallPolyValues (τ (t+5)) (∅ ∪ Set.range β) := by
      have hn := n.2.le.trans ord
      have hx := x.2.2.le.trans (h.natDegree_lt x.1)
      change (n.val : ℂ) ^ x.2.val * β x.1 ^ n.val ∈ _
      refine mul_mem_smallPolyValues (pow_mem_smallPolyValues
        (natCast_mem_smallPolyValues (GrowthScale.le_size_of_le_dim hn le_self_add))
        (GrowthScale.le_size_of_le_dim hx le_self_add)) (pow_mem_smallPolyValues
          (mem_smallPolyValues_of_mem (by simp)) (GrowthScale.le_size_of_le_dim hn le_self_add))
    have card : Fintype.card (Slots Q) ≤ τ (t+5) := by
      simpa [Slots, countTerms] using GrowthScale.le_size_of_le_dim ord (show t ≤ t+5 from le_self_add)
    have start (n) : A.mulVec (e.symm (v i)) n ∈ smallPolyValues (τ (t+5)) (∅ ∪ Set.range β) := by
      change e (e.symm (v i)) n ∈ _
      rw [e.apply_symm_apply]
      simp only [v, Pi.single_apply]
      split
      · exact one_mem_smallPolyValues
      · exact zero_mem_smallPolyValues
    have row : (e.symm (v i)) u ∈ smallPolyRoots (τ (t+10)) (∅ ∪ Set.range β) :=
      mem_smallPolyRoots_of_linearIndependent card (Matrix.mulVec_injective_iff.1 inj) entry
        (fun n ↦ Set.mem_of_eq_of_mem (dotProduct_comm ..) (start n)) u
    have width : Fintype.card (Fin s) ≤ τ.dim (t+10) := by
      rw [Fintype.card_fin]
      exact GrowthScale.le_dim_of_level_le h.card_le le_self_add
    exact mem_smallPolyRoots_trans_range width row fun j ↦
      mem_smallPolyRoots_of_le (h.root_mem j) le_self_add
  · intro c
    have recover (b : Fin (countTerms Q) → ℂ) : ∑ i, b i • v i = b := by
      ext i
      simp [Finset.sum_apply, v, Pi.single_apply]
    have eq := congrArg (fun z ↦ e.symm z u) (recover (e c))
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.symm_apply_apply] at eq
    rw [← eq]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
end OrbitMeet

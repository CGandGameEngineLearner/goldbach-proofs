import Conjectures.CenterManuscripts.GoelRationalQuotients.G28Extract

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat.Power

open Module Algebra
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
  {d r H : ℕ}

theorem trace_height (x : K) :
    absLogHeight₁ (trace ℚ K x) ≤ finrank ℚ K * (absLogHeight₁ x + 2) := by
  classical
  let E := AlgebraicClosure ℚ
  have h (s : Finset (K →ₐ[ℚ] E)) :
      absLogHeight₁ (∑ σ ∈ s, σ x) ≤ s.card * (absLogHeight₁ x + 2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      refine (absLogHeight₁_add_le _ _).trans ?_
      rw [absLogHeight₁_map]
      linarith only [ih,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  rw [← absLogHeight₁_map (algebraMap ℚ E), trace_eq_sum_embeddings]
  simpa only [card_univ,AlgHom.card] using h univ

def traceCost (r d H : ℕ) := r * (d * (H+2))

theorem descend {x : ι → ℚ} {z : ι → K}
    (sz : Fintype.card ι ≤ r) (deg : finrank ℚ K ≤ d)
    (hne : z ≠ 0) (eq : z ⬝ᵥ (fun i ↦ (x i : K)) = 0)
    (ht : absLogHeight z ≤ H) :
    ∃ u ≠ 0, u ⬝ᵥ x = 0 ∧ absLogHeight u ≤ traceCost r d H := by
  classical
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  change z k ≠ 0 at hk
  let u (i : ι) := trace ℚ K (z i / z k)
  refine ⟨u,?_,?_,?_⟩
  · intro e
    have he : trace ℚ K (z k / z k) = 0 := congrFun e k
    rw [div_self hk,← map_one (algebraMap ℚ K),trace_algebraMap,nsmul_eq_mul,mul_one] at he
    exact (Nat.cast_ne_zero.mpr (finrank_pos (R := ℚ) (M := K)).ne') he
  · have e : ∑ i, x i • (z i / z k) = 0 := by
      have t := congrArg (fun w ↦ w / z k) eq
      simp only [dotProduct,sum_div,zero_div] at t
      rw [← t]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Rat.smul_def]; ring
    have t := congrArg (trace ℚ K) e
    simpa only [map_sum,map_smul,map_zero,smul_eq_mul,mul_comm,dotProduct,u] using t
  · have hu (i) : absLogHeight₁ (u i) ≤ d * ((H:ℝ)+2) := by
      refine (trace_height _).trans ?_
      have h := (absLogHeight₁_div_le_absLogHeight z i k).trans ht
      gcongr
      exact add_nonneg (absLogHeight₁_nonneg _) (by norm_num)
    refine (absLogHeight_le_affineAbsLogHeight _).trans
      ((affineAbsLogHeight_le_mul sz hu).trans_eq ?_)
    simp only [traceCost,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
end SparseRat.Power

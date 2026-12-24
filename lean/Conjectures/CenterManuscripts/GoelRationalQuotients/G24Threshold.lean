import Conjectures.CenterManuscripts.GoelRationalQuotients.G23Places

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
namespace SparseRat
open Subspace PowerSum Module Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ι}
  {x a : ι → ℚ} {B r H T n : ℕ} {S : Finset (Place ℚ)}

def relSize (r H : ℕ) := 4^r * (r+1)^2 * (1+H)
def relAt (r H B T : ℕ) :=
  2 * (subspaceThreshold r 2 1 (2*T) * (1 + H + 2 * B.factorial))

theorem threshold_mono {p q : ℕ} (h : p ≤ q) (t : ℕ) :
    subspaceThreshold p 2 1 t ≤ subspaceThreshold q 2 1 t := by
  unfold subspaceThreshold
  gcongr
  omega

theorem small_relation (hS : SmallPrimes B S) (ha : a k ≠ 0)
    (unit : ∀ w ∉ S, ∀ i ≠ k, w.abs (x i) = 1)
    (size : Fintype.card ι ≤ r) (form : affineAbsLogHeight a ≤ H)
    (height : absLogHeight x ≤ n * (T : ℝ))
    (large : relAt r H B T ≤ n)
    (close :
      ((∀ w ∉ S, w.abs (x k) ≤ 1) ∧
        absLogHeight₁ (x k) + (n : ℝ)/2 ≤ proximityOn S (x k / a ⬝ᵥ x)) ∨
      ((∀ w ∉ S, w.abs (x k) = 1) ∧ (n : ℝ)/2 ≤ proximityOn S (x k / a ⬝ᵥ x))) :
    ∃ z ≠ 0, z ⬝ᵥ x = 0 ∧ absLogHeight z ≤ relSize r H := by
  have h1 : subspaceThreshold (Fintype.card ι) 2 (finrank ℚ ℚ) (2*T) *
      (1 + (H:ℝ) + log |(discr ℚ : ℝ)| + truncatedCount {v | Place.finite v ∈ S}) ≤ (n:ℝ)/2 := by
    simp only [Module.finrank_self,discr_rat,Int.cast_one,abs_one,log_one,add_zero]
    refine (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr ?_
    calc
      _ ≤ (2:ℝ) * (subspaceThreshold r 2 1 (2*T) *
          (1 + (H:ℝ) + 2 * B.factorial)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine (mul_le_mul_of_nonneg_left (add_le_add_right hS.2 _) (Nat.cast_nonneg _)).trans ?_
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (threshold_mono size _)) (by positivity)
      _ ≤ _ := by exact_mod_cast large
  have h2 : absLogHeight x ≤ (((2*T:ℕ):ℝ) + 1) * ((n:ℝ)/2) := by
    push_cast
    linarith only [height, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨z,hz,he,hh⟩ := integral_relation ha unit form h1 h2 close
  refine ⟨z,hz,he,hh.trans ?_⟩
  rw [relSize]
  push_cast
  gcongr
  norm_num
end SparseRat

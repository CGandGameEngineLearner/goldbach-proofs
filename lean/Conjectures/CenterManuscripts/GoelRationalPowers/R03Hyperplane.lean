import Conjectures.CenterManuscripts.GoelRationalPowers.R00Trace
import Conjectures.CenterManuscripts.GoelRationalPowers.R01Field
import Conjectures.CenterManuscripts.GoelRationalPowers.R02Support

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

open Module Real Subspace PowerSum
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι] {k : ι}
  {x : ι → ℚ} {a : ι → K} {B d r H T n U : ℕ} {S : Finset (Place K)}

def fieldAt (r d H B U T : ℕ) :=
  2 * (subspaceThreshold r 2 d (2*T) * (1 + H + discrBound d B + 2 * (U*U)))

theorem threshold_le {p q c d : ℕ} (h : p ≤ q) (hd : c ≤ d) (t : ℕ) :
    subspaceThreshold p 2 c t ≤ subspaceThreshold q 2 d t := by
  unfold subspaceThreshold
  have hlog : Nat.log 2 ((c+1)*(t+1)) ≤ Nat.log 2 ((d+1)*(t+1)) :=
    Nat.log_mono_right (by gcongr)
  gcongr
  omega

theorem field_relation (hS : Cover U S) (ha : a k ≠ 0)
    (unit : ∀ w ∉ S, ∀ i ≠ k, w.abs (x i : K) = 1)
    (size : Fintype.card ι ≤ r) (form : affineAbsLogHeight a ≤ H)
    (hdeg : finrank ℚ K ≤ d) (disc : log |(discr K : ℝ)| ≤ discrBound d B)
    (height : absLogHeight x ≤ n * (T : ℝ))
    (large : fieldAt r d H B U T ≤ n)
    (small : ∀ w ∉ S, w.abs (x k : K) ≤ 1)
    (close : absLogHeight₁ (x k) + (n : ℝ)/2 ≤
      proximityOn S ((x k : K) / a ⬝ᵥ (fun i ↦ (x i : K)))) :
    ∃ z ≠ 0, z ⬝ᵥ x = 0 ∧ absLogHeight z ≤ traceCost r d (relSize r H) := by
  have h1 : subspaceThreshold (Fintype.card ι) 2 (finrank ℚ K) (2*T) *
      (1 + (H:ℝ) + log |(discr K : ℝ)| + truncatedCount {v | Place.finite v ∈ S}) ≤ (n:ℝ)/2 := by
    refine (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mpr ?_
    calc
      _ ≤ (2:ℝ) * (subspaceThreshold r 2 d (2*T) *
          (1 + (H:ℝ) + discrBound d B + 2 * ((U:ℝ)*U))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine (mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add_right disc _) hS.2.2) (Nat.cast_nonneg _)).trans ?_
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (threshold_le size hdeg _))
              (by positivity)
      _ ≤ _ := by exact_mod_cast large
  have hx : absLogHeight (fun i ↦ (x i : K)) = absLogHeight x := by
    simpa only [eq_ratCast] using absLogHeight_map (algebraMap ℚ K) x
  have h2 : absLogHeight (fun i ↦ (x i : K)) ≤ (((2*T:ℕ):ℝ) + 1) * ((n:ℝ)/2) := by
    rw [hx]
    push_cast
    linarith only [height, Nat.cast_nonneg (α := ℝ) n]
  have hq : absLogHeight₁ (x k : K) = absLogHeight₁ (x k) :=
    by rw [← eq_ratCast (algebraMap ℚ K),absLogHeight₁_map]
  obtain ⟨z,hz,he,hh⟩ := integral_relation ha unit form h1 h2
    (Or.inl ⟨small,by rwa [hq]⟩)
  apply descend size hdeg hz he
  refine hh.trans ?_
  rw [relSize]
  push_cast
  gcongr
  norm_num
end SparseRat.Power

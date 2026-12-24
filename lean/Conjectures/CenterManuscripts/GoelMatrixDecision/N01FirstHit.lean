import Conjectures.CenterManuscripts.GoelMatrixDecision.N00Signs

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

open Polynomial

def firstCap (R H B : ℕ) := B + H + (R+1) * H * (H+1)^R + 1

variable {P : ℤ[X]} {H R B k i j : ℕ} {z : ℕ → ℤ} {D : ℤ}

theorem stay_negative (hp : PolyBound H P) (deg : P.natDegree ≤ R)
    (hD : 0 < D) (step : ∀ i, P.eval (z i) = D * (z (i+1) - z i))
    (hi : z i < -(H : ℤ)) (bad : z (i+1) < z i) :
    ∀ l : ℕ, z (i+l) < -(H : ℤ) := by
  have neg : P.eval (z i) < 0 := by rw [step]; exact mul_neg_of_pos_of_neg hD (sub_neg.mpr bad)
  intro l
  induction l with
  | zero => exact hi
  | succ l ih =>
    have h := (hp.sign deg hi ih).2.mp neg
    rw [step] at h
    have h' : z (i+l+1) < z (i+l) := sub_neg.mp (neg_of_mul_neg_right h hD.le)
    exact h'.trans ih

theorem distinct_before (hD : 0 < D) (step : ∀ i, P.eval (z i) = D * (z (i+1) - z i))
    (first : ∀ i < k, z i < 0) (good : 0 ≤ z k)
    (le : i < j) (lt : j < k) (eq : z i = z j) : False := by
  have same (l : ℕ) : z (i+l) = z (j+l) := by
    induction l with
    | zero => exact eq
    | succ l ih =>
      have h : D * (z (i+l+1) - z (i+l)) = D * (z (j+l+1) - z (j+l)) := by
        rw [← step, ← step, ih]
      have h' := mul_left_cancel₀ hD.ne' h
      rw [ih] at h'
      exact sub_left_injective h'
  have e := same (k-j)
  rw [Nat.add_sub_of_le lt.le] at e
  exact (first _ (show i+(k-j) < k by omega)).not_ge (e.symm ▸ good)

theorem first_hit_bound (hp : PolyBound H P) (deg : P.natDegree ≤ R)
    (hD : 0 < D) (step : ∀ i, P.eval (z i) = D * (z (i+1) - z i))
    (initial : (z 0).natAbs ≤ B) (hit : ∃ k, 0 ≤ z k) :
    ∃ k ≤ firstCap R H B, 0 ≤ z k := by
  let k := Nat.find hit
  have good : 0 ≤ z k := Nat.find_spec hit
  have first (i) (hi : i < k) : z i < 0 := lt_of_not_ge (Nat.find_min hit hi)
  let L := (R+1) * H * (H+1)^R
  have bound (i : ℕ) (hi : i < k) : (z i).natAbs < firstCap R H B := by
    induction i with
    | zero => unfold firstCap; omega
    | succ i ih =>
      have lt : i < k := by omega
      have zi := first i lt
      have next := first _ hi
      by_cases small : z i < -(H : ℤ)
      · have inc : z i ≤ z (i+1) := by
          by_contra! bad
          have no := stay_negative hp deg hD step small bad (k-i)
          rw [Nat.add_sub_of_le lt.le] at no
          omega
        exact lt_of_le_of_lt (by omega : (z (i+1)).natAbs ≤ (z i).natAbs) (ih lt)
      · have mid : (P.eval (z i)).natAbs ≤ L := hp.eval deg (by omega)
        rw [step, Int.natAbs_mul] at mid
        have jump : (z (i+1) - z i).natAbs ≤ L := (Nat.le_mul_of_pos_left _ (by omega)).trans mid
        unfold firstCap
        unfold L at jump
        omega
  let f (i : Fin k) : Fin (firstCap R H B) := ⟨(z i.val).natAbs, bound _ i.isLt⟩
  have inj : Function.Injective f := by
    intro a b he
    have same : (z a.val).natAbs = (z b.val).natAbs := congrArg Fin.val he
    have e : z a.val = z b.val := by
      have := first a.val a.isLt
      have := first b.val b.isLt
      omega
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact (distinct_before hD step first good h b.isLt e).elim
    · exact Fin.ext h
    · exact (distinct_before hD step first good h a.isLt e.symm).elim
  exact ⟨k, by simpa using Fintype.card_le_of_injective f inj, good⟩
end OrbitMeet

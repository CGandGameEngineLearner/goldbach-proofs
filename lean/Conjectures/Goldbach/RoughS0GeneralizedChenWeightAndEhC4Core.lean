import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.RoughS0GeneralizedChenWeightAndEhC4Core : (by
  classical
  exact
    (∀ (z z2 y n : ℕ) (w : ℕ → ℝ),
      2 ≤ z → z ≤ z2 → z ≤ y → z2 ^ 2 < n → Squarefree n →
      (∀ p ∈ n.primeFactors, z ≤ p) →
      (∀ p, 0 ≤ w p ∧ w p ≤ 1) →
      (∀ p, z2 ≤ p → w p = 0) →
      (∀ S ⊆ n.primeFactors, S.card = 4 → 1 ≤ ∑ p ∈ S, w p) →
      let P := n.primeFactors
      let W : ℝ :=
        (1 - ∑ p ∈ P, w p) -
        (if h2 : P.card = 2 then
          let q1 := P.min' (Finset.card_pos.mp (by omega))
          if y < q1 then 1 - w q1 else 0
          else 0) -
        (if P.card = 3 then max 0 (1 - ∑ p ∈ P, w p) else 0)
      (n.Prime → W = 1) ∧
      (P.card = 2 → ((∃ p ∈ P, p ≤ y) → 0 ≤ W ∧ W ≤ 1) ∧ ((∀ p ∈ P, y < p) → W = 0)) ∧
      (P.card = 3 → W ≤ 0) ∧
      (4 ≤ P.card → W ≤ 0)) ∧
    (∀ (t : ℝ), 57 / 224 < t → t < 1 / 2 →
      ((1 / t) * (4 / (1 - t) - 2 / (1 / 2 - t)) = -(2 / ((1 - t) * (1 / 2 - t)))) ∧
      ((1 / t) * (4 / (1 - t) - 2 / (1 / 2 - t)) < 0)) ∧
    (let a : Fin 7 → ℚ := ![2 / 15, 179 / 1000, 307 / 1000, 3392 / 10000, 4035 / 10000, 4357 / 10000, 495 / 1000]
      let w : Fin 7 → ℚ := ![1 / 3, 1 / 2, 3 / 8, 1 / 4, 1 / 3, 5 / 12, 0]
      ∀ i j k l : Fin 7, i ≤ j → j ≤ k → k ≤ l →
        a i + a j + a k + a l ≤ 1 → 1 ≤ w i + w j + w k + w l)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro z z2 y n w hz hzz _hy hn hsf _hp hw hzero hfour P W
    have hprod : ∏ p ∈ P, p = n := Nat.prod_primeFactors_of_squarefree hsf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hp
      have hle : z2 ≤ n := by nlinarith
      norm_num [W, P, hp.primeFactors, hzero n hle]
    · intro hc
      let q := P.min' (card_pos.mp (by omega))
      have hq : q ∈ P := min'_mem _ _
      have hmin (p) (hp : p ∈ P) : q ≤ p := min'_le _ _ hp
      have hsum : ∑ p ∈ P, w p = w q := by
        apply sum_eq_single_of_mem q hq
        intro p hp hne
        apply hzero
        by_contra! hlt
        have hsub : ({q,p} : Finset ℕ) ⊆ P := by
          intro r hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact hq
          · exact hp
        have he : ({q,p} : Finset ℕ) = P :=
          eq_of_subset_of_card_le hsub (by simp [hc, hne.symm])
        have heq : q*p = n := by rw [← he] at hprod; simpa [hne.symm] using hprod
        have hh := Nat.mul_le_mul ((hmin p hp).trans hlt.le) hlt.le
        rw [heq, ← pow_two] at hh
        omega
      have hW : W = 1 - w q - (if y < q then 1 - w q else 0) := by
        simp [W, hc, hsum, q]
      constructor
      · rintro ⟨p,hp,hpy⟩
        have hle : ¬ y < q := not_lt.mpr ((hmin p hp).trans hpy)
        rw [hW, ite_eq_right hle]
        constructor <;> linarith [(hw q).1, (hw q).2]
      · intro hall
        rw [hW, ite_eq_left (hall q hq), sub_self]
    · intro hc
      have hW : W = 1 - (∑ p ∈ P, w p) - max 0 (1 - ∑ p ∈ P, w p) := by simp [W,hc]
      rw [hW]
      exact sub_nonpos.mpr (le_max_right _ _)
    · intro hc
      obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq hc
      have hsum : (1:ℝ) ≤ ∑ p ∈ P, w p :=
        (hfour S hS hcard).trans (sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => (hw p).1))
      have hW : W = 1 - ∑ p ∈ P, w p := by
        simp [W, show P.card ≠ 2 by omega, show P.card ≠ 3 by omega]
      rw [hW]
      exact sub_nonpos.mpr hsum
  · intro t hlo hhi
    have ht : 0 < t := by linarith
    have h1 : 0 < 1-t := by linarith
    have h2 : 0 < 1/2-t := by linarith
    have h3 : 0 < 1 - 2*t := by linarith
    have h4 : 0 < 1 - t*2 := by linarith
    have h : (1/t)*(4/(1-t)-2/(1/2-t)) = -(2/((1-t)*(1/2-t))) := by
      field_simp
      ring
    exact ⟨h, h.trans_lt (neg_neg_of_pos (by positivity))⟩
  · decide +kernel

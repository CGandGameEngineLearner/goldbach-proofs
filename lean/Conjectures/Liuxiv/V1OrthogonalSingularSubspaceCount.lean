import Mathlib
import Conjectures.Liuxiv.V1OrthogonalSingularSubspaceCount.Average
import Conjectures.Liuxiv.V1OrthogonalSingularSubspaceCount.Rec

open Module OSCount

theorem Conjectures.Liuxiv.V1OrthogonalSingularSubspaceCount : (∀ (K : Type) [Field K] [Fintype K] (n e : ℕ) (A : QuadraticForm K (Fin e → K)),
  (e = 0 ∨ e = 2) → (∀ z, A z = 0 → z = 0) →
  let q := Fintype.card K
  let V := (Fin n → K) × (Fin n → K) × (Fin e → K)
  let Q := fun v : V => (∑ i, v.1 i * v.2.1 i) + A v.2.2
  let sing := fun U : Submodule K V => ∀ v ∈ U, Q v = 0
  let num := fun j : ℕ => ∑ i ∈ Finset.range j, q ^ i
  (∀ U, sing U →
    ((∀ W, sing W → U ≤ W → U = W) ↔ Module.finrank K U = n)) ∧
  ∀ d : ℕ, d ≤ n →
    Nat.card {U : Submodule K V // sing U ∧ Module.finrank K U = d} *
        (∏ i ∈ Finset.range d, num (i+1)) =
      ∏ i ∈ Finset.range d, num (n-i) * (q ^ (n-i-1+e) + 1)) := by
  intro K _ _ n e A _ ha q V Q sing num
  have h0 : Sing (quad A n) ⊥ := by
    intro x hx
    rw [show x = 0 by simpa using hx, (quad A n).map_zero]
  constructor
  · intro U hu
    have hb := (bound (n := n) A ha (U := U) hu).1
    constructor
    · intro h
      by_contra hne
      have hd := lt_of_le_of_ne hb hne
      have he := ext_count (n := n) A ha _ hd U hu rfl
      have hs : 0 < ∑ i ∈ Finset.range (n-finrank K U), Fintype.card K ^ i := by
        apply Finset.sum_pos (fun i _ => pow_pos Fintype.card_pos _)
        exact ⟨0, Finset.mem_range.mpr (Nat.sub_pos_of_lt hd)⟩
      have hcard : 0 < Nat.card {W : Submodule K (Space K n e) //
          Sing (quad A n) W ∧ finrank K W = finrank K U + 1 ∧ U ≤ W} := by
        rw [he]
        exact Nat.mul_pos hs (Nat.succ_pos _)
      obtain ⟨⟨W,hw,hw',hle⟩⟩ := (Nat.card_pos_iff.mp hcard).1
      have heq := h W hw hle
      rw [← heq] at hw'
      exact (Nat.ne_of_lt (Nat.lt_succ_self _)) hw'
    · intro hd W hw hl
      exact Submodule.eq_of_le_of_finrank_le hl
        ((bound (n := n) A ha (U := W) hw).1.trans hd.ge)
  · exact OSCount.count (Sing (quad A n)) n e h0
      (fun _ _ hw hl x hx => hw x (hl hx)) (ext_count A ha)
import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Coordinates

/-
SPDX-License-Identifier: Apache-2.0
-/

namespace CylinderSpace

/-- In an array of nondecreasing rows with one diverging column, we
can pass to an earlier diverging column and fix the preceding data. -/
theorem thin (a : ℕ → ℕ → ℕ) (ha : ∀ n, Monotone (a n)) (i : ℕ)
    (hi : ∀ n, n < a n i) :
    ∃ (k : ℕ) (θ : ℕ → ℕ), (∀ n, n ≤ θ n) ∧ (∀ n, n < a (θ n) k) ∧
      ∀ n l, l < k → a (θ n) l = a (θ 0) l := by
  induction i generalizing a with
  | zero => exact ⟨0,id,fun _ => le_rfl,hi,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ i ih =>
    by_cases h : ∀ n, ∃ j, n ≤ j ∧ n < a j i
    · choose φ lφ hφ using h
      obtain ⟨k,θ,e,d,c⟩ := ih (fun n => a (φ n)) (fun n => ha (φ n)) hφ
      exact ⟨k,φ ∘ θ,fun n => (e n).trans (lφ (θ n)),d,c⟩
    · push Not at h
      obtain ⟨b,hb⟩ := h
      let v (n : ℕ) (j : Fin (i+1)) : Fin (b+1) :=
        ⟨a (b+n) j, Nat.lt_succ_of_le ((ha _ (Nat.le_of_lt_succ j.isLt)).trans
          (hb _ (Nat.le_add_right _ _)))⟩
      obtain ⟨w,hw⟩ := Finite.exists_infinite_fiber v
      have inf : (v ⁻¹' {w}).Infinite := Set.infinite_coe_iff.mp hw
      choose ψ hψ lψ using fun n => inf.exists_gt n
      refine ⟨i+1,fun n => b + ψ n,fun n => (lψ n).le.trans (Nat.le_add_left _ _),
        fun n => (lψ n).le.trans_lt ((Nat.le_add_left _ _).trans_lt (hi _)),?_⟩
      intro n j hj
      have e (p : ℕ) : v (ψ p) = w := hψ p
      exact congrArg Fin.val (congrFun ((e n).trans (e 0).symm) ⟨j,hj⟩)

end CylinderSpace

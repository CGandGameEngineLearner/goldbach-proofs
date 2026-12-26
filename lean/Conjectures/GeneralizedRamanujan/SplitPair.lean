import Mathlib

theorem Conjectures.GeneralizedRamanujan.SplitPair : (by
  classical
  exact ∀ (X : Type) (S D : Set X) (d : X → ℕ), S.Infinite → D.Finite → (∀ n, {x | d x ≤ n}.Finite) → ∀ n, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∉ D ∧ y ∉ D ∧ n < d x ∧ n < d y) := by
  intro X S D d hS hD hd n
  let T := S \ (D ∪ {x | d x ≤ n})
  have hT : T.Infinite := hS.sdiff (hD.union (hd n))
  obtain ⟨x,hx⟩ := hT.nonempty
  obtain ⟨y,hy⟩ := (hT.sdiff (Set.finite_singleton x)).nonempty
  have hx' : x∈S ∧ x∉D ∧ n<d x := by simpa [T,not_le] using hx
  have hy' : y∈S ∧ y∉D ∧ n<d y := by
    simpa [T,not_le] using hy.1
  exact ⟨x,hx'.1,y,hy'.1,Ne.symm (by simpa using hy.2),hx'.2.1,hy'.2.1,hx'.2.2,hy'.2.2⟩

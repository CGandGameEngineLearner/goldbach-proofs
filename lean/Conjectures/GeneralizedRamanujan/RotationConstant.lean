import Mathlib

theorem Conjectures.GeneralizedRamanujan.RotationConstant : (by
  classical
  exact ∀ (d : ℕ) [NeZero d] (X : Type) (a : ZMod d → X), ((∀ i, a (i+1)=a i) ↔ ∀ i, a i=a 0)) := by
  intro d _ X a
  constructor
  · intro h i
    have aux (n : ℕ) : a (n : ZMod d) = a 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, h, ih]
    simpa using aux i.val
  · exact fun h i => (h _).trans (h i).symm

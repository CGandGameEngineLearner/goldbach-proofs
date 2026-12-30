import Mathlib

theorem Conjectures.Goldbach.RomanovSeparatedBandExponentSplit : (∀ a b c m : ℕ, a ≤ b → b ≤ c →
  ((Finset.Icc a c).filter (fun e => Nat.Prime (m - 2 ^ e))).card =
    ((Finset.Icc a b).filter (fun e => Nat.Prime (m - 2 ^ e))).card +
      ((Finset.Icc (b + 1) c).filter (fun e => Nat.Prime (m - 2 ^ e))).card) := by
  classical
  intro a b c m h k
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_Icc]
    grind
  · rw [Finset.disjoint_left]
    intro i u v
    simp at u v
    omega

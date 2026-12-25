import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

noncomputable section

namespace Conjectures.Bsd.LowerSeedBridgeV1.Models

open Filter Set
open scoped BigOperators Topology

private lemma selector_part :
    ∀ {L : Type*} [SemilatticeInf L] [OrderBot L] (M : LengthModel L)
      (s : Finset L), s.Nonempty →
      ∃ x ∈ s, ∀ y ∈ s, M.len x ≤ M.len y := by
  intro L _ _ M s hs
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image s M.len hs
  exact ⟨x, hx, fun y hy => hmin y hy⟩

private lemma length_gap_part :
    ∀ {L : Type*} [SemilatticeInf L] [OrderBot L] (M : LengthModel L)
      (x y : L), x ≤ y → 0 ≤ M.len y - M.len x := by
  intro L _ _ M x y hxy
  exact sub_nonneg.mpr (M.mono x y hxy)

private lemma finite_glue_part :
    ∀ {α : Type*} (s : Finset α) (c : α → ℕ → Prop),
      (∀ a ∈ s, ∀ m n, m ≤ n → c a m → c a n) →
      (∀ a ∈ s, ∃ n, c a n) →
      ∃ N : ℕ, ∀ a ∈ s, c a N := by
  intro α s c hmono hex
  classical
  by_cases hs : s.Nonempty
  · let n : α → ℕ := fun a => if h : a ∈ s then Classical.choose (hex a h) else 0
    refine ⟨s.sup' hs n, ?_⟩
    intro a ha
    have hspec : c a (n a) := by
      dsimp only [n]
      rw [dif_pos ha]
      exact Classical.choose_spec (hex a ha)
    have hle : n a ≤ s.sup' hs n := Finset.le_sup' (f := n) ha
    exact hmono a ha (n a) (s.sup' hs n) hle hspec
  · refine ⟨0, ?_⟩
    intro a ha
    exact False.elim (hs ⟨a, ha⟩)

private lemma stable_part :
    ∀ {α β : Type*} [LinearOrder α] (f : ℕ → α → β),
      (∀ m n, m ≤ n → ∀ x, f m x = f n x) →
      ∀ m n x, f m x = f n x := by
  intro α β _ f h m n x
  rcases le_total m n with hmn | hnm
  · exact h m n hmn x
  · exact (h n m hnm x).symm

theorem ls_selector_length_glue : LsSelectorLengthGlue := by
  unfold LsSelectorLengthGlue
  exact ⟨selector_part, length_gap_part, finite_glue_part, stable_part⟩

end Conjectures.Bsd.LowerSeedBridgeV1.Models

theorem Conjectures.Bsd.LowerLsSelectorLengthGlue :
    (Conjectures.Bsd.LowerSeedBridgeV1.Models.LsSelectorLengthGlue) :=
  Conjectures.Bsd.LowerSeedBridgeV1.Models.ls_selector_length_glue

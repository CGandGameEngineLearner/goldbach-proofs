import Mathlib
import Conjectures.SampleCompression.PointedSubsetColoring

-- Uses SesamePalette.color from sesame7, W6-G5, PointedSubsetColoring.

namespace GV.Palette

open Finset

theorem color {A E C : Type} [Fintype A] [Fintype C] [Nonempty C] {k : ℕ}
    (events : Finset E) (D : E → Finset A) (f : E → A → C)
    (hk : 1 ≤ k) (hc : Fintype.card C ≤ 2^(22*k))
    (hE : events.card ≤ 2^(2^(48*k)))
    (hs : ∀ e ∈ events, 2^(128*k) ≤ (D e).card) :
    ∃ c : A → C, ∀ e ∈ events, ∃ a ∈ D e, c a = f e a := by
  let α := Fintype.equivFin C
  have hcount : events.card < 2^(2^(48*k) + 1) := by
    exact lt_of_le_of_lt hE (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hsize : Fintype.card C * (2^(48*k) + 1) ≤ 2^(128*k) := calc
    _ ≤ 2^(22*k) * 2^(48*k+1) := Nat.mul_le_mul hc (by
      rw [pow_succ]
      have : 0 < 2^(48*k) := Nat.pow_pos (by decide)
      omega)
    _ ≤ 2^(128*k) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨c, h⟩ := SesamePalette.color events D (fun e a => α (f e a))
    Fintype.card_pos hcount (fun e he => hsize.trans (hs e he))
  refine ⟨fun a => α.symm (c a), ?_⟩
  intro e he
  obtain ⟨a, ha, hca⟩ := h e he
  exact ⟨a, ha, α.symm_apply_eq.mpr hca⟩

end GV.Palette

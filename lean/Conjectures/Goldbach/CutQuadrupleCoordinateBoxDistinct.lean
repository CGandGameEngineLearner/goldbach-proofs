import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter

theorem Conjectures.Goldbach.CutQuadrupleCoordinateBoxDistinct : (∀ X a b c d e f g h : ℕ,
  2 ≤ X → 1 ≤ a → a ≤ X → 1 ≤ b → b ≤ X → 1 ≤ c → c ≤ X → 1 ≤ d → d ≤ X →
  1 ≤ e → e ≤ X → 1 ≤ f → f ≤ X → 1 ≤ g → g ≤ X → 1 ≤ h → h ≤ X →
  a ≠ e → a ≠ f → a ≠ g → a ≠ h → b ≠ e → b ≠ f → b ≠ g → b ≠ h →
  c ≠ e → c ≠ f → c ≠ g → c ≠ h → d ≠ e → d ≠ f → d ≠ g → d ≠ h →
  4 ≤ a + b + c + d ∧ a + b + c + d ≤ 4 * X ∧
  4 ≤ e + f + g + h ∧ e + f + g + h ≤ 4 * X ∧
  8 ≤ a + b + c + d + e + f + g + h ∧ a + b + c + d + e + f + g + h ≤ 8 * X ∧
  a ≠ e ∧ b ≠ f ∧ c ≠ g ∧ d ≠ h) := by
  intro X a b c d e f g h _ ha hax hb hbx hc hcx hd hdx he hex hf hfx hg hgx hh hhx ae _ _ _ _ bf _ _ _ _ cg _ _ _ _ dh
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, ae, bf, cg, dh⟩

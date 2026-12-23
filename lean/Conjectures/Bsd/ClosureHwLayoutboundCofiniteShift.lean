import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwLayoutDropFinite

theorem Conjectures.Bsd.ClosureHwLayoutboundCofiniteShift : (∀ (S T : Set Nat.Primes), T ⊆ S → (S \ T).Finite → ∃ E : ℝ, 0 ≤ E ∧ ∀ (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (spin : Bool) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X U D c ζ g : ℝ), 1 ≤ X → P.cap ≤ 4 * X ^ 4 → 0 ≤ g → (ζ = 1 ∨ ζ = -1) → Conjectures.Bsd.SeedTests.Window.LayoutBound S θ χ spin P X U D c ζ g → Conjectures.Bsd.SeedTests.Window.LayoutBound T θ χ spin P X U (D + E * X ^ 8) c ζ g) := by
  classical
  open Conjectures.Bsd.SeedTests.Window in
    intro S T hsub hf
    let F := hf.toFinset
    let W := ∑ q ∈ F ×ˢ (Finset.univ : Finset Bool), weight q
    have hw : 0 ≤ W := Finset.sum_nonneg fun q _ => (weight_pos q).le
    refine ⟨6 * W * ((10:ℝ)^12 * width), mul_nonneg (by positivity)
      (mul_nonneg (by norm_num) width_pos.le), ?_⟩
    intro θ χ spin P X U D c ζ g hx hc hg hz hl
    have ha : |ζ| ≤ 1 := by rcases hz with h|h <;> simp [h]
    have he : S \ (F : Set Nat.Primes) = T := by
      ext p
      have mem : p ∈ (F : Set Nat.Primes) ↔ p ∈ S ∧ p ∉ T :=
        hf.mem_toFinset
      exact ⟨fun h => by
        by_contra hn
        exact h.2 (mem.mpr ⟨h.1,hn⟩),fun h => ⟨hsub h,fun h' => (mem.mp h').2 h⟩⟩
    have base := Conjectures.Bsd.ClosureHwLayoutDropFinite S F θ χ spin P X U D c ζ g
      hx hc ha hg hl
    rw [he] at base
    change LayoutBound T θ χ spin P X U (D + 6 * W * (10^12 * X^8 * width)) c ζ g at base
    rw [show D + 6 * W * ((10:ℝ)^12 * width) * X ^ 8 =
      D + 6 * W * (10^12 * X^8 * width) by ring]
    exact base

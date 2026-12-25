import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwLayoutboundCofiniteShift

theorem Conjectures.Bsd.ClosureHwCellshortDivert : (∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color), T ⊆ S → (S \ T).Finite → (∀ᶠ X in Filter.atTop, ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X ^ 4 → P.n ≤ Real.exp (2 * X) → ∀ ζ : ℝ, ζ = 1 ∨ ζ = -1 → Conjectures.Bsd.SeedTests.Window.CellBound S θ χ true P X X (X ^ 10 / 2) 0 ζ) → Conjectures.Bsd.SeedTests.Window.CellShort T θ χ) := by
  intro S T θ χ hsub hfin h
  obtain ⟨E, hE, hshift⟩ :=
    Conjectures.Bsd.ClosureHwLayoutboundCofiniteShift S T hsub hfin
  have hmono : ∀ (spin : Bool) (P : Conjectures.Bsd.SeedTests.Window.Palette)
      (X U D D' c ζ g : ℝ), D ≤ D' →
      Conjectures.Bsd.SeedTests.Window.LayoutBound T θ χ spin P X U D c ζ g →
      Conjectures.Bsd.SeedTests.Window.LayoutBound T θ χ spin P X U D' c ζ g := by
    intro spin P X U D D' c ζ g hDD hlay
    obtain ⟨R, hR⟩ := hlay
    refine ⟨R, fun n s x m σ hx hsep hm t a => le_trans
      (hR n s x m σ hx hsep hm t a) ?_⟩
    exact mul_le_mul_of_nonneg_right hDD
      (Finset.sum_nonneg fun i _ => sq_nonneg (m i))
  filter_upwards [h, Filter.eventually_ge_atTop (max 1 (2 * E + 1))]
    with X hX hXge
  intro P hcap hn ζ hζ
  have hX1 : (1:ℝ) ≤ X := le_trans (le_max_left _ _) hXge
  have hXE : 2 * E + 1 ≤ X := le_trans (le_max_right _ _) hXge
  have habs : E * X ^ 8 ≤ X ^ 10 / 2 := by
    have h8 : (0:ℝ) ≤ X ^ 8 := by positivity
    have h2E : 2 * E ≤ X ^ 2 := by nlinarith [hX1, hXE]
    have := mul_le_mul_of_nonneg_right h2E (by positivity : (0:ℝ) ≤ X ^ 8 / 2)
    have hpow : X ^ 2 * (X ^ 8 / 2) = X ^ 10 / 2 := by ring
    linarith [this]
  obtain ⟨T0, δ, hδ, hcell⟩ := hX P hcap hn ζ hζ
  refine ⟨T0, δ, hδ, ?_⟩
  intro p hp hlog k hk hcos
  have hlay := hcell p (hsub hp) hlog k hk hcos
  have hg : (0:ℝ) ≤ 2 * k * Conjectures.Bsd.SeedTests.Window.logp p :=
    mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast hk.le))
      (Conjectures.Bsd.SeedTests.Window.logp_pos p).le
  have hlay2 := hshift θ χ true P X X (X ^ 10 / 2) 0 ζ _ hX1 hcap hg hζ hlay
  exact hmono true P X X (X ^ 10 / 2 + E * X ^ 8) (X ^ 10) 0 ζ _
    (by linarith [habs]) hlay2

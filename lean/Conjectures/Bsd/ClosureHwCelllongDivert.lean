import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureHwLayoutboundCofiniteShift

theorem Conjectures.Bsd.ClosureHwCelllongDivert : (∀ (S T : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Conjectures.Bsd.SeedTests.Window.Color) (r : ℕ), T ⊆ S → (S \ T).Finite → (∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧ ∀ᶠ X in Filter.atTop, ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X ^ 4 → (∀ a : ℝ, 2 * X ^ 4 ≤ P.c a) → P.n = 1 → Conjectures.Bsd.SeedTests.Window.CellBound S θ χ true P X (X ^ (k + 3)) (X ^ 10 / 2) 0 1 ∧ Conjectures.Bsd.SeedTests.Window.CellBound S θ χ false P X (X ^ (k + 3)) (X ^ k / 2) c' 1) → Conjectures.Bsd.SeedTests.Window.CellLong T θ χ r) := by
  intro S T θ χ r hsub hfin h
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
  intro c hc
  obtain ⟨c', hc', k, hk, hev⟩ := h c hc
  refine ⟨c', hc', k, hk, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop (max 1 (2 * E + 1))]
    with X hX hXge
  intro P hcap hclow hn
  have hX1 : (1:ℝ) ≤ X := le_trans (le_max_left _ _) hXge
  have hXE : 2 * E + 1 ≤ X := le_trans (le_max_right _ _) hXge
  have habs : E * X ^ 8 ≤ X ^ 10 / 2 := by
    have h8 : (0:ℝ) ≤ X ^ 8 := by positivity
    have h2E : 2 * E ≤ X ^ 2 := by nlinarith [hX1, hXE]
    have := mul_le_mul_of_nonneg_right h2E (by positivity : (0:ℝ) ≤ X ^ 8 / 2)
    have hpow : X ^ 2 * (X ^ 8 / 2) = X ^ 10 / 2 := by ring
    linarith [this]
  obtain ⟨h1, h2⟩ := hX P hcap hclow hn
  have hXk : X ^ 10 ≤ X ^ k := by
    apply pow_le_pow_right₀ hX1
    omega
  constructor
  · obtain ⟨T0, δ, hδ, hcell⟩ := h1
    refine ⟨T0, δ, hδ, ?_⟩
    intro p hp hlog j hj hcos
    have hlay := hcell p (hsub hp) hlog j hj hcos
    have hg : (0:ℝ) ≤ 2 * j * Conjectures.Bsd.SeedTests.Window.logp p :=
      mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast hj.le))
        (Conjectures.Bsd.SeedTests.Window.logp_pos p).le
    have hlay2 := hshift θ χ true P X (X ^ (k + 3)) (X ^ 10 / 2) 0 1 _
      hX1 hcap hg (Or.inl rfl) hlay
    exact hmono true P X (X ^ (k + 3)) (X ^ 10 / 2 + E * X ^ 8) (X ^ 10) 0 1 _
      (by linarith [habs]) hlay2
  · obtain ⟨T0, δ, hδ, hcell⟩ := h2
    refine ⟨T0, δ, hδ, ?_⟩
    intro p hp hlog j hj hcos
    have hlay := hcell p (hsub hp) hlog j hj hcos
    have hg : (0:ℝ) ≤ 2 * j * Conjectures.Bsd.SeedTests.Window.logp p :=
      mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast hj.le))
        (Conjectures.Bsd.SeedTests.Window.logp_pos p).le
    have hlay2 := hshift θ χ false P X (X ^ (k + 3)) (X ^ k / 2) c' 1 _
      hX1 hcap hg (Or.inl rfl) hlay
    exact hmono false P X (X ^ (k + 3)) (X ^ k / 2 + E * X ^ 8) (X ^ k) c' 1 _
      (by linarith [habs, hXk]) hlay2

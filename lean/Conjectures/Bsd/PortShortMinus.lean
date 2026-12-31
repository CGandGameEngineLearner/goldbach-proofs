import Conjectures.Bsd.PortShortMinus.Proof.S6
import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithEnv
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.PortShortMinus : (by
  classical
  exact ∀ e : Conjectures.Bsd.SeedEc.Env, ∀ᶠ X : ℝ in Filter.atTop, ∀ P : Conjectures.Bsd.SeedTests.Window.Palette, P.cap ≤ 4 * X^4 → (P.n : ℝ) ≤ Real.exp (2*X) → ∀ χ : Conjectures.Bsd.SeedTests.Window.Color, (χ = Conjectures.Bsd.SeedTests.Window.clear ∨ χ = e.flip) → Conjectures.Bsd.SeedTests.Window.CellBound (e.bad : Set Nat.Primes)ᶜ e.θ χ true P X X (X^10 / 2) 0 (-1)) := by
  classical
  intro e
  let S := (e.bad : Set Nat.Primes)ᶜ
  have hg : ∀ p ∈ S, p ∉ e.bad := fun _ hp => hp
  have hs : Sᶜ.Finite := by
    unfold S
    rw [compl_compl]
    exact e.bad.finite_toSet
  obtain ⟨hf,hc⟩ := OddSite28.EC.pair29_site
  have f := hf e S hg hs
  have c := hc e S hg hs
  unfold FlipReduction.HalfShort at f c
  filter_upwards [c, f] with X h₁ h₂ P hp hn χ hχ
  rcases hχ with rfl | rfl
  · exact h₁ P hp hn _ (Or.inr rfl)
  · exact h₂ P hp hn _ (Or.inr rfl)

import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwCellscoreRestrict : (∀ (S T : Set Nat.Primes) (hTS : T ⊆ S) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (R' : Conjectures.Bsd.SeedTests.Window.Tracks T θ), (∀ (p : Nat.Primes) (hp : p ∈ T), R'.rail p hp = R.rail p (hTS hp)) → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color) (P : Conjectures.Bsd.SeedTests.Window.Palette) (X x y i t : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Two), P.cellScore X R χ x y i t a = P.cellScore X R' χ x y i t a + ∑ q ∈ (Conjectures.Bsd.SeedTests.Window.patch S (y-x) \ Conjectures.Bsd.SeedTests.Window.patch T (y-x)), Conjectures.Bsd.SeedTests.Window.weight q * P.reward X R χ q x y i t a) := by
  intro S T hTS θ R R' hR χ P X x y i t a
  have hmem : ∀ (U : Set Nat.Primes) (q : Nat.Primes × Bool), q ∈ Conjectures.Bsd.SeedTests.Window.patch U (y - x) ↔ q.1 ∈ U ∧ |y - x - Conjectures.Bsd.SeedTests.Window.shift q| ≤ 1 := by
    intro U q
    simp [Conjectures.Bsd.SeedTests.Window.patch, Conjectures.Bsd.SeedTests.Window.patch_finite]
  have hsub : Conjectures.Bsd.SeedTests.Window.patch T (y - x) ⊆ Conjectures.Bsd.SeedTests.Window.patch S (y - x) := by
    intro q hq
    rw [hmem] at hq ⊢
    exact ⟨hTS hq.1, hq.2⟩
  have hrw : ∀ q ∈ Conjectures.Bsd.SeedTests.Window.patch T (y - x), P.reward X R χ q x y i t a = P.reward X R' χ q x y i t a := by
    intro q hq
    have hqT : q.1 ∈ T := ((hmem T q).mp hq).1
    simp only [Conjectures.Bsd.SeedTests.Window.Palette.reward, Conjectures.Bsd.SeedTests.Window.Tracks.strip]
    rw [dif_pos hqT, dif_pos (hTS hqT), hR q.1 hqT]
  have hsumT : (∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch T (y - x), Conjectures.Bsd.SeedTests.Window.weight q * P.reward X R χ q x y i t a)
      = ∑ q ∈ Conjectures.Bsd.SeedTests.Window.patch T (y - x), Conjectures.Bsd.SeedTests.Window.weight q * P.reward X R' χ q x y i t a := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hrw q hq]
  have hsplit := Finset.sum_sdiff (f := fun q => Conjectures.Bsd.SeedTests.Window.weight q * P.reward X R χ q x y i t a) hsub
  simp only [Conjectures.Bsd.SeedTests.Window.Palette.cellScore]
  linarith

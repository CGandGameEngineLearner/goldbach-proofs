import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.DoubleCounting
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.GBoxTheorem

theorem Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  exact
    ∀ (d r k p α s : ℕ), 1 ≤ d → 3 ≤ r → Nat.Prime p → 1 ≤ α → 1 ≤ k →
      r = k * p ^ α + s → 2 * s ≤ r - 1 →
      ∀ P : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ),
        p ^ α * (p ^ α) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) ≤
          (α + 1) ^ (((r - 1 - 2 * s) * (d + 1) + 1) / 2) *
          r.factorial * TverbergCount d r P) := by
  exact BlagojevicTverberg.blagojevic_target_of_gbox
    fun d r k p α s _ hd hr hα hk hr_eq hks P h =>
      BlagojevicTverberg.diffComplex_has_tverberg_face d r k p α s hd hr hα hk hr_eq hks P h

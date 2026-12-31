import ResearchSupport.DeltaGln.NativeMain

theorem Conjectures.Goldbach.BlueHeckeSmallModulusSignPrefixes : (
by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      let J := Finset.Icc 1 ((Nat.log 2 N)^8)
      ∃ B : ℕ → ℝ,
        (∀ h ∈ J, 0 ≤ B h) ∧
        (∀ h ∈ J, ∀ a < h, Nat.Coprime a h → ∀ y ≤ N,
          |∑ p ∈ (Finset.Icc 1 y).filter (fun p => p % h = a), w p| ≤ B h) ∧
        (∑ h ∈ J, B h) ≤ C*(N : ℝ)/(Real.log N)^4
) := GoldbachGL.Native.frozen.1

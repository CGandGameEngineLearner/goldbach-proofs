import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup070

/-- A power saving for the exceptional set with the smaller Chen prime between
    the square root and the two-thirds power of the target. -/
theorem Conjectures.Goldbach.ChenMovingAsymmetricBand : (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6=4 ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ p^3≤n^2 ∧ n≤p^2))).card:ℝ)≤C*(X:ℝ)^(1-δ)) :=
  ChenMoving.Bound.conclusion

import ResearchSupport.DeltaGln.NativeMain

theorem Conjectures.Goldbach.BlueHeckeFiberLongDisplacements : (
by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let w := fun p : ℕ =>
      if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0
    let F := fun (n q r : ℕ) => (Finset.range (n+1)).filter (fun k => k%q=r)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n
      let Q := n/L^8
      |∑ q ∈ Finset.Ioc Q (2*Q), ∑ h ∈ Finset.Ioc (L^5) (n/q),
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => k+h*q ≤ n),
          w k * w (k+h*q) / ((F n q (k%q)).card:ℝ)|
        ≤ C * (n:ℝ) * (Q:ℝ) / (Real.log n)^4
) := GoldbachGL.Native.frozen.2.2.1

import Mathlib

/-- Volume 4, S4 (`04-temperedness/paper.md#L236`), the step placing the
countable family of a.e. growth bounds (one per compact coordinate `j : J`,
constant allowed to depend on `j` and on the spectral point `y`) on a single
measurable conull set `S`.  Countability of `J` lets us use
`MeasureTheory.ae_all_iff` to swap the coordinate quantifier and the a.e.
quantifier, and `MeasureTheory.toMeasurable` gives a measurable hull of the
exceptional null set. -/
theorem Conjectures.GeneralizedRamanujan.FiberCommonSet : (by
  classical
  exact ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (J : Type) [Countable J] (d : ℕ) (u : J → (Fin d → ℕ) → Ω → ℝ), (∀ j, ∀ᵐ y ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u j x y| ≤ C*(fun x : Fin d → ℕ => (1+(((fun x : Fin d → ℕ => ∑ i, x i) x):ℝ))^(d+1)) x) → ∃ S : Set Ω, MeasurableSet S ∧ μ Sᶜ=0 ∧ ∀ y ∈ S, ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u j x y| ≤ C*(fun x : Fin d → ℕ => (1+(((fun x : Fin d → ℕ => ∑ i, x i) x):ℝ))^(d+1)) x) := by
  classical
  intro Ω _ μ J _ d u h
  have h1 : ∀ᵐ y ∂μ, ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u j x y| ≤ C*(fun x : Fin d → ℕ => (1+(((fun x : Fin d → ℕ => ∑ i, x i) x):ℝ))^(d+1)) x :=
    MeasureTheory.ae_all_iff.2 h
  set N : Set Ω := {y | ¬ ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u j x y| ≤ C*(fun x : Fin d → ℕ => (1+(((fun x : Fin d → ℕ => ∑ i, x i) x):ℝ))^(d+1)) x} with hN
  have hμN : μ N = 0 := by
    rw [hN]
    exact MeasureTheory.ae_iff.1 h1
  refine ⟨(MeasureTheory.toMeasurable μ N)ᶜ, (MeasureTheory.measurableSet_toMeasurable μ N).compl, ?_, ?_⟩
  · rw [compl_compl, MeasureTheory.measure_toMeasurable]
    exact hμN
  · intro y hy j
    by_contra hj
    exact hy (MeasureTheory.subset_toMeasurable μ N (show y ∈ N from fun hall => hj (hall j)))

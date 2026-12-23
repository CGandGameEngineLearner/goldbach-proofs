import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Reduction

/- Apache-2.0. The arithmetic input is the community QuadDujellaCriterion
by ustc-major. Covering and truncation follow Taoyu Zhu, revision cb90d9b7bb. -/
theorem OrdinaryQ.bridge (crit : OrdinaryQ.Criterion) (hc : OrdinaryQ.Evidence) : (by
  classical
  exact let Q := fun (m : ℕ) (b : ℤ) => ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2); let V := fun m => ∀ z : ℤ, Q m (z^2); ∃ d : ℝ, 0.09085617 < d ∧ d < 0.09085663 ∧ Filter.Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter V).card : ℝ) / X) Filter.atTop (nhds d)) := by
  classical
  intro Q V
  obtain ⟨d,h1,h2,h3⟩ := OrdinaryQ.reduced crit hc
  refine ⟨d,h1,h2,?_⟩
  exact h3

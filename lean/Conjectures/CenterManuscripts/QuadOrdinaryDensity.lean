import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Bridge
import Conjectures.CenterManuscripts.QuadDujellaCriterion

/- Apache-2.0. Uses the community theorem QuadDujellaCriterion by ustc-major.
The ordinary covering chain and truncated density calculation are based on
Taoyu Zhu, Linear Diophantine quadruples for an arithmetic progression,
revision cb90d9b7bb90740d582bab6a845a22676956af96. -/

theorem Conjectures.CenterManuscripts.QuadOrdinaryDensity : (by
  classical
  exact let Q := fun (m : ℕ) (b : ℤ) => ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2); let V := fun m => ∀ z : ℤ, Q m (z^2); ∃ d : ℝ, 0.09085617 < d ∧ d < 0.09085663 ∧ Filter.Tendsto (fun X : ℕ => (((Finset.Icc 1 X).filter V).card : ℝ) / X) Filter.atTop (nhds d)) := by
  have h : OrdinaryQ.Criterion := ⟨fun m b hm =>
    Conjectures.CenterManuscripts.QuadDujellaCriterion m b hm⟩
  exact OrdinaryQ.bridge h OrdinaryQ.checkedEvidence

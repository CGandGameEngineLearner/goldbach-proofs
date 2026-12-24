import Mathlib

theorem Conjectures.CenterManuscripts.PlaneMutualQueries : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; (∃ L : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable L ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (L l)).Nonempty) ∧ ((Z (L l)).Nonempty ↔ (Z (L l)).Infinite) ∧ (0 < D → 3 * (poly (L l)).totalDegree ≤ 16 * D))) → (∃ r : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable r ∧ ∀ l, ((Z l).Nonempty ↔ (Z (r l)).Infinite) ∧ (0 < (poly l).totalDegree → (poly (r l)).totalDegree ≤ (poly l).totalDegree)) → ((∃ L R : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable L ∧ Computable R ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (L l)).Nonempty) ∧ ((Z l).Nonempty ↔ (Z (R l)).Infinite) ∧ (0 < D → 3 * (poly (L l)).totalDegree ≤ 16 * D ∧ (poly (R l)).totalDegree ≤ D))))) := by
  intro poly Z h k
  obtain ⟨L,hl,hL⟩ := h
  obtain ⟨R,hr,hR⟩ := k
  refine ⟨L,R,hl,hr,fun l => ?_⟩
  exact ⟨(hL l).1,(hR l).1,fun h => ⟨(hL l).2.2 h,(hR l).2 h⟩⟩

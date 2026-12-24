import Mathlib

theorem Conjectures.CenterManuscripts.PlaneNegativeReply : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; (∃ T : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable T ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (T l)).Nonempty) ∧ ((Z (T l)).Nonempty ↔ (Z (T l)).Infinite) ∧ (0 < D → (poly (T l)).totalDegree ≤ D * (16 + (D - 1).choose 2)))) → (∃ f : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable f ∧ ∀ l, (Z l).Finite → (f l).Nodup ∧ ∀ u, (u ∈ f l ↔ u ∈ Z l)) → ((∃ T : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), ∃ b : List (ℤ × ℕ × ℕ) → List (ℚ × ℚ), Computable T ∧ Computable b ∧ ∀ l, (let D := (poly l).totalDegree; ((Z (T l)).Nonempty ↔ (Z l).Infinite) ∧ (0 < D → (poly (T l)).totalDegree ≤ D * (16 + (D - 1).choose 2)) ∧ (¬ (Z (T l)).Nonempty → (b l).Nodup ∧ (∀ u, u ∈ b l ↔ u ∈ Z l)))))) := by
  intro poly Z h k
  obtain ⟨T,ht,hT⟩ := h
  obtain ⟨b,hb,hB⟩ := k
  refine ⟨T,b,ht,hb,fun l => ?_⟩
  refine ⟨(hT l).1.symm,(hT l).2.2,fun hn => hB l ?_⟩
  by_contra hi
  exact hn ((hT l).1.mp hi)

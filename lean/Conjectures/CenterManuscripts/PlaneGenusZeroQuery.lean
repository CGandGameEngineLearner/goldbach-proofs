import Conjectures.CenterManuscripts.PlaneGenusZeroOpen
import Mathlib

theorem Conjectures.CenterManuscripts.PlaneGenusZeroQuery : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); ∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, absq l → par l → ∃ w ∈ f l, (poly w).totalDegree ≤ 1 ∧ ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z w).Nonempty ↔ (Z w).Infinite)) := by
  classical
  let pick : Bool → List (ℤ × ℕ × ℕ) := fun b => cond b [] [(1,0,0)]
  have hc : Computable₂ (fun (_ : List (ℤ × ℕ × ℕ)) b => pick b) :=
    Computable.cond Computable.snd (Computable.const _) (Computable.const _)
  have H := Conjectures.CenterManuscripts.PlaneGenusZeroOpen
  dsimp only at H ⊢
  obtain ⟨g, hg, h⟩ := H
  refine ⟨_, hg.map hc, ?_⟩
  intro l ha hp
  obtain ⟨b, hb, _, hbi⟩ := h l ha hp
  refine ⟨pick b, Part.mem_map pick hb, ?_⟩
  rw [← hbi]
  cases b <;> simp [pick, Set.infinite_univ]

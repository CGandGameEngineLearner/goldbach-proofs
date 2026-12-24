import Mathlib

theorem Conjectures.CenterManuscripts.PlaneHighProjective : (by
  classical
  exact let K := AlgebraicClosure ℚ; let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; ∀ l, high l → ∀ (E : WeierstrassCurve K) [E.IsElliptic] (x y : E.toAffine.FunctionField), MvPolynomial.aeval ![x,y] (poly l) = 0 → ∃ a b : K, x = algebraMap K _ a ∧ y = algebraMap K _ b) := by
  intro K poly Z high l hl E _ x y h
  have descend (z : E.toAffine.FunctionField) (hz : IsAlgebraic K z) :
      ∃ a : K, algebraMap K _ a = z := by
    have hz' := mem_algebraicClosure_iff.mpr hz
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E.toAffine.FunctionField), IntermediateField.mem_bot] at hz'
    exact hz'
  obtain ⟨hx, hy⟩ := hl.2 E x y h
  obtain ⟨a, ha⟩ := descend x hx
  obtain ⟨b, hb⟩ := descend y hy
  exact ⟨a, b, ha.symm, hb.symm⟩

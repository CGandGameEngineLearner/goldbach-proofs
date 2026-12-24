import Mathlib

theorem CmalAux.fin (p : Polynomial ℚ) (hp : p ≠ 0) : {m : ℤ | p.eval (m : ℚ) = 0}.Finite :=
  (Polynomial.finite_setOf_isRoot hp).preimage (Int.cast_injective (α := ℚ)).injOn

theorem CmalAux.A (a b : ℚ) : {m : ℤ | 1 + (m : ℚ) * a + (m : ℚ) ^ 2 * b = 0}.Finite := by
  have hp : (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial ℚ => q.coeff 0) h
    simp at this
  refine (CmalAux.fin _ hp).subset ?_
  intro m hm
  simp only [Set.mem_setOf_eq] at hm ⊢
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  linear_combination hm

theorem CmalAux.B (c d : ℚ) (h : c ≠ 0 ∨ d ≠ 0) : {m : ℤ | (m : ℚ) * c + (m : ℚ) ^ 2 * d = 0}.Finite := by
  have hp : (Polynomial.C d * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X : Polynomial ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : Polynomial ℚ => q.coeff 1) h0
    have h2 := congrArg (fun q : Polynomial ℚ => q.coeff 2) h0
    simp at h1 h2
    rcases h with h | h
    · exact h h1
    · exact h h2
  refine (CmalAux.fin _ hp).subset ?_
  intro m hm
  simp only [Set.mem_setOf_eq] at hm ⊢
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hm

theorem CmalAux.Bopt (t : Option ℚ) :
    {m : ℤ | (m : ℚ) * (if t.isSome then 1 else 0) + (m : ℚ) ^ 2 * t.getD 1 = 0}.Finite := by
  apply CmalAux.B
  cases t <;> simp

theorem Conjectures.CenterManuscripts.CubicAvoidanceLine : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; let safe := fun l (m : ℤ) => (∀ u ∈ Z l, 1 + (m : ℚ)*u.1 + (m : ℚ)^2*u.2 ≠ 0) ∧ (∀ t ∈ D l, (m : ℚ)*(if t.isSome then 1 else 0) + (m : ℚ)^2*t.getD 1 ≠ 0); ∀ l, (Z l).Finite → (D l).Finite → {m : ℤ | ¬ safe l m}.Finite) := by
  intro poly Z absq high K par one bad C D safe l hZ hD
  refine ((hZ.biUnion (fun u _ => CmalAux.A u.1 u.2)).union
    (hD.biUnion (fun t _ => CmalAux.Bopt t))).subset ?_
  intro m hm
  simp only [Set.mem_setOf_eq, safe] at hm
  by_contra hc
  apply hm
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hc
  exact ⟨fun u hu h => hc.1 u hu h, fun t ht h => hc.2 t ht h⟩

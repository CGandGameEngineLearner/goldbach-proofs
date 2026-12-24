import Mathlib
import Conjectures.CenterManuscripts.PlaneConicParametrization

/- Uses the verified community conic parametrization theorem, accepted commit
7dcf751b3dc3f2c1cc478c0af4635b5614d1c4cc by weixu-cestbon
(L-center-manuscripts-plane-conic-parametrization). -/

theorem Conjectures.CenterManuscripts.PlaneOneDegree : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; ∀ l, one l → 3 ≤ (poly l).totalDegree) := by
  classical
  intro poly Z absq high K par one l h
  by_contra hn
  have hdeg : (poly l).totalDegree ≤ 2 := by omega
  exact h.2.2 (Conjectures.CenterManuscripts.PlaneConicParametrization l h.1 hdeg)

import Mathlib
import Conjectures.CenterManuscripts.HilbertHeightEnumeration
import Conjectures.CenterManuscripts.PlaneDecisionFromTables
import Conjectures.CenterManuscripts.PlaneCandidateTables
import Conjectures.CenterManuscripts.PlaneInfinityDetector

theorem Conjectures.CenterManuscripts.HilbertRationalClassification : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); let R := ∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l); let ht := fun x : ℚ => Real.log (max (x.num.natAbs : ℝ) (x.den : ℝ)); let H := ∀ l, high l → ∀ u ∈ Z l, (let D : ℝ := (poly l).totalDegree; let C : ℝ := ↑(max 1 ((poly l).support.sup fun i => ((poly l).coeff i).natAbs)); max (ht u.1) (ht u.2) ≤ (15 * D)^(2 * 10^9 : ℕ) * (1 + Real.log C) + (15 * D)^(4 * 10^16 : ℕ)); R → (M ∨ H) → ((∃ a : List (ℤ × ℕ × ℕ) → Option (List (ℚ × ℚ)), Computable a ∧ ∀ l, (a l = none ↔ (Z l).Infinite) ∧ (∀ v, a l = some v → v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l))) ∧ (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ (Z l).Nonempty)))) := by
  intro poly Z W R high M ht H hR hMH
  have hM : M := hMH.elim id Conjectures.CenterManuscripts.HilbertHeightEnumeration
  exact Conjectures.CenterManuscripts.PlaneDecisionFromTables
    (Conjectures.CenterManuscripts.PlaneInfinityDetector hR hM)
    (Conjectures.CenterManuscripts.PlaneCandidateTables hM)

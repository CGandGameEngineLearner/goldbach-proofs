import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision
import Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel

theorem Conjectures.CenterManuscripts.PlaneInfinityDetector : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩ : WeierstrassCurve ℚ); let R := ∃ r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ, Computable r ∧ ∀ a, ∀ [h : (W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let M := ∃ b : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec b ∧ ∀ l, high l → ∃ v ∈ b l, v.Nodup ∧ (∀ u, u ∈ v ↔ u ∈ Z l); R → M → ∃ f : List (ℤ × ℕ × ℕ) → Bool, Computable f ∧ ∀ l, (f l = true ↔ (Z l).Infinite)) := by
  exact Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision.plane_infinity_detector_of_witnesses
    (fun _ => Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel.exists_yesSpec)
    (fun _ => Conjectures.CenterManuscripts.PlaneInfinityDetector.SmoothProjectiveModel.exists_noSpec)

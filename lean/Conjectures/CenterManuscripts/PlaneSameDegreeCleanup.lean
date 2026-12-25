import Mathlib
import Conjectures.CenterManuscripts.ModelSameDegreeExistence
import Conjectures.CenterManuscripts.ModelSearchFromVerification
import Conjectures.CenterManuscripts.ModelCertificateVerifier
import Conjectures.CenterManuscripts.ModelInverseTest
import Conjectures.CenterManuscripts.ModelExceptionalTable
import Conjectures.CenterManuscripts.ModelRationalTransport
import Conjectures.CenterManuscripts.PlaneActualDegree

set_option maxHeartbeats 4200000 in
theorem Conjectures.CenterManuscripts.PlaneSameDegreeCleanup : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → ∃ w ∈ f l, one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = (poly l).totalDegree ∧ ((Z l).Infinite ↔ (Z w).Infinite)) := by
  classical
  intro poly Z absq high K par one bad
  obtain ⟨search, hc, hs⟩ :=
    Conjectures.CenterManuscripts.ModelSearchFromVerification
      (Conjectures.CenterManuscripts.ModelCertificateVerifier
        Conjectures.CenterManuscripts.ModelInverseTest
        Conjectures.CenterManuscripts.ModelExceptionalTable)
      Conjectures.CenterManuscripts.ModelRationalTransport
  let setup := fun l : List (ℤ × ℕ × ℕ) =>
    (l, ([] : List (ℚ × ℚ)), (poly l).totalDegree, false)
  have hsetup : Computable setup :=
    Computable.id.pair ((Computable.const ([] : List (ℚ × ℚ))).pair
      (Conjectures.CenterManuscripts.PlaneActualDegree.to_comp.pair (Computable.const false)))
  refine ⟨fun l => search (setup l), hc.comp hsetup, ?_⟩
  intro l hl
  obtain ⟨w, hw, ho, hclean, hd, hi, _⟩ :=
    hs l [] (poly l).totalDegree false hl
      (Conjectures.CenterManuscripts.ModelSameDegreeExistence l hl)
  exact ⟨w, hw, ho, hclean, hd, hi⟩

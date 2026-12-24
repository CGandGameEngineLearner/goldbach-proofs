import Mathlib
import Conjectures.CenterManuscripts.ModelInverseTest
import Conjectures.CenterManuscripts.ModelExceptionalTable
import Conjectures.CenterManuscripts.ModelCertificateVerifier
import Conjectures.CenterManuscripts.ModelRationalTransport
import Conjectures.CenterManuscripts.ModelSearchFromVerification
import Conjectures.CenterManuscripts.PlaneActualDegree
import Conjectures.CenterManuscripts.ModelOpenExistence

theorem Conjectures.CenterManuscripts.PlanePrescribedOpenModel : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∃ F : List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) →. List (ℤ × ℕ × ℕ), Partrec F ∧ ∀ l B, one l → (∀ u, ¬ bad l u) → B.Nodup → (∀ u ∈ B, u ∈ Z l ∧ ¬ bad l u) → ∃ w ∈ F (l,B), one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = (poly l).totalDegree + B.length ∧ Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B ∧ ¬ bad l u})) := by
  classical
  intro poly Z absq high K par one bad
  obtain ⟨f, hf, hspec⟩ :=
    Conjectures.CenterManuscripts.ModelSearchFromVerification
      (Conjectures.CenterManuscripts.ModelCertificateVerifier
        Conjectures.CenterManuscripts.ModelInverseTest
        Conjectures.CenterManuscripts.ModelExceptionalTable)
      Conjectures.CenterManuscripts.ModelRationalTransport
  have hdeg : Computable (fun l : List (ℤ × ℕ × ℕ) => (poly l).totalDegree) :=
    Conjectures.CenterManuscripts.PlaneActualDegree.to_comp
  let arg : List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) →
      List (ℤ × ℕ × ℕ) × List (ℚ × ℚ) × ℕ × Bool :=
    fun x => (x.1, x.2, (poly x.1).totalDegree + x.2.length, true)
  have harg : Computable arg :=
    Computable.fst.pair
      (Computable.snd.pair
        ((Primrec.nat_add.to_comp.comp
            (hdeg.comp Computable.fst)
            (Primrec.list_length.to_comp.comp Computable.snd)).pair
          (Computable.const true)))
  refine ⟨fun x => f (arg x), hf.comp harg, ?_⟩
  intro l B hl hnbad hnodup hB
  have hex := Conjectures.CenterManuscripts.ModelOpenExistence l B hl hnbad hnodup
    hB
  obtain ⟨w, hw, hw_one, hw_nbad, hw_deg, _, hw_eqv⟩ :=
    hspec l B ((poly l).totalDegree + B.length) true hl hex
  refine ⟨w, hw, hw_one, hw_nbad, hw_deg, ?_⟩
  obtain ⟨e⟩ := hw_eqv rfl
  refine ⟨e.trans (Equiv.subtypeEquivRight fun u => ?_)⟩
  exact ⟨fun h => ⟨h.1, h.2, hnbad u⟩, fun h => ⟨h.1, h.2.1⟩⟩

import Mathlib
import Conjectures.CenterManuscripts.ModelInverseTest
import Conjectures.CenterManuscripts.ModelExceptionalTable
import Conjectures.CenterManuscripts.ModelCertificateVerifier
import Conjectures.CenterManuscripts.ModelRationalTransport
import Conjectures.CenterManuscripts.ModelSearchFromVerification
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VModelPaddedExistence

/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (lean/Conjectures/CenterManuscripts/CubicPaddedDivisor.lean) at d712b11971
with namespace renamed to avoid duplicate declaration collision with ModelMarkedDegrees. -/

theorem Conjectures.CenterManuscripts.PlaneGenusOneModel.vCubicPaddedDivisor : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; let C := fun l => one l ∧ (poly l).totalDegree = 3 ∧ ∀ u, ¬ bad l u; let D := fun l : List (ℤ × ℕ × ℕ) => {v : Option ℚ | let x : ℚ := if v.isSome then 1 else 0; let y : ℚ := v.getD 1; ((l.filter (fun t => t.2.1 + t.2.2 == 3)).map (fun t => (t.1 : ℚ) * x^t.2.1 * y^t.2.2)).sum = 0}; ∃ f : List (ℤ × ℕ × ℕ) × (List (ℚ × ℚ) × List (Option ℚ)) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l B T, C l → B.Nodup → T.Nodup → (∀ u ∈ B, u ∈ Z l) → (∀ t, t ∈ T ↔ t ∈ D l) → 0 < B.length + T.length → ∃ w ∈ f (l,B,T), one w ∧ (∀ v, ¬ bad w v) ∧ (poly w).totalDegree = max 3 (B.length + T.length) ∧ Nonempty (Z w ≃ {u : ℚ × ℚ | u ∈ Z l ∧ u ∉ B})) := by
  classical
  obtain ⟨fS, hfS_rec, hfS_spec⟩ :=
    Conjectures.CenterManuscripts.ModelSearchFromVerification
      (Conjectures.CenterManuscripts.ModelCertificateVerifier
        Conjectures.CenterManuscripts.ModelInverseTest
        Conjectures.CenterManuscripts.ModelExceptionalTable)
      Conjectures.CenterManuscripts.ModelRationalTransport
  refine ⟨fun x => fS (x.1, x.2.1, max 3 (x.2.1.length + x.2.2.length), true), ?_, ?_⟩
  · have harg : Primrec (fun x : List (ℤ × ℕ × ℕ) × (List (ℚ × ℚ) × List (Option ℚ)) =>
        (x.1, x.2.1, max 3 (x.2.1.length + x.2.2.length), true)) :=
      Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.fst.comp Primrec.snd)
          (Primrec.pair
            (Primrec.nat_max.comp (Primrec.const 3)
              (Primrec.nat_add.comp
                (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
                (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))))
            (Primrec.const true)))
    exact hfS_rec.comp harg.to_comp
  · intro l B T hC hBn hTn hBZ hTD hpos
    obtain ⟨w, hw, hw1, hw2, hw3, _, hw5⟩ :=
      hfS_spec l B (max 3 (B.length + T.length)) true hC.1
        (Conjectures.CenterManuscripts.PlaneGenusOneModel.vModelPaddedExistence l B T hC hBn hTn hBZ hTD hpos)
    exact ⟨w, hw, hw1, hw2, hw3, hw5 rfl⟩

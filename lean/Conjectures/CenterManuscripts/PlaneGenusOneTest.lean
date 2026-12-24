import Mathlib
import Conjectures.CenterManuscripts.PlaneAbsoluteDecision
import Conjectures.CenterManuscripts.PlaneHighDecision


theorem Conjectures.CenterManuscripts.PlaneGenusOneTest : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, absq l → (b l = true ↔ par l)) → (∃ b : List (ℤ × ℕ × ℕ) → Bool, Computable b ∧ ∀ l, (b l = true ↔ one l))) := by
  intro poly Z absq high K par one hpar
  obtain ⟨a, ca, ha⟩ := Conjectures.CenterManuscripts.PlaneAbsoluteDecision
  obtain ⟨b, cb, hb⟩ := Conjectures.CenterManuscripts.PlaneHighDecision
  obtain ⟨p, cp, hp⟩ := hpar
  refine ⟨fun l => cond (a l) (cond (b l) false (!(p l))) false, ?_, ?_⟩
  · exact Computable.cond ca (Computable.cond cb (Computable.const false)
      (Primrec.not.to_comp.comp cp)) (Computable.const false)
  intro l
  have aa : a l = true ↔ absq l := ha l
  have bb : b l = true ↔ high l := hb l
  by_cases h : absq l
  · have pp : p l = true ↔ par l := hp l h
    by_cases u : high l
    · simp [one, aa.mpr h, bb.mpr u, u]
    have e := Bool.eq_false_iff.mpr (mt bb.mp u)
    simp [one, aa.mpr h, e, h, u, ← pp]
  · have e := Bool.eq_false_iff.mpr (mt aa.mp h)
    simp [one, e, h]


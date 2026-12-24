import Mathlib
import Conjectures.CenterManuscripts.HighSingularMask
import Conjectures.CenterManuscripts.HighMaskIrreducible
import Conjectures.CenterManuscripts.HighMaskTransfer
import Conjectures.CenterManuscripts.HighMaskSmooth
import Conjectures.CenterManuscripts.HighMaskFiniteRemainder
import Conjectures.CenterManuscripts.PlaneGenusOneTest
import Conjectures.CenterManuscripts.PlaneRationalityDecision
import Conjectures.CenterManuscripts.PlaneLinearFromModel
import Conjectures.CenterManuscripts.PlaneModelFromPointed

open MvPolynomial

namespace SmoothLift

noncomputable def decode (l : List (ℤ × ℕ × ℕ)) : MvPolynomial (Fin 2) ℤ :=
  (l.map fun t => C t.1 * X 0 ^ t.2.1 * X 1 ^ t.2.2).sum

theorem represent (P : MvPolynomial (Fin 2) ℤ) : ∃ l, decode l = P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨[(a,0,0)], by simp [decode]⟩
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u ++ v, by simp [decode]⟩
  | mul_X p i hp =>
    obtain ⟨u,rfl⟩ := hp
    fin_cases i
    · refine ⟨u.map fun t => (t.1,t.2.1+1,t.2.2), ?_⟩
      induction u with
      | nil => simp [decode]
      | cons a u ih =>
        unfold decode at ih ⊢
        simp only [List.map_cons, List.sum_cons, ih, pow_succ, add_mul]
        congr 1
        change C a.1 * (X 0 ^ a.2.1 * X 0) * X 1 ^ a.2.2 = C a.1 * X 0 ^ a.2.1 * X 1 ^ a.2.2 * (X 0 : MvPolynomial (Fin 2) ℤ)
        ring
    · refine ⟨u.map fun t => (t.1,t.2.1,t.2.2+1), ?_⟩
      induction u with
      | nil => simp [decode]
      | cons a u ih =>
        unfold decode at ih ⊢
        simp only [List.map_cons, List.sum_cons, ih, pow_succ, add_mul]
        congr 1
        exact (mul_assoc _ _ _).symm

end SmoothLift

open Conjectures.CenterManuscripts

theorem Conjectures.CenterManuscripts.PlaneLinearFromSmoothAndPointed : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; (∀ l, high l → (∀ x y : AlgebraicClosure ℚ, MvPolynomial.aeval ![x,y] (poly l) = 0 → ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0) → (Z l).Finite) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l, one l → ∃ w ∈ f l, one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = (poly l).totalDegree ∧ ((Z l).Infinite ↔ (Z w).Infinite)) → (∃ f : List (ℤ × ℕ × ℕ) →. List (ℚ × ℚ), Partrec f ∧ ∀ l, one l → ∃ v ∈ f l, v.Nodup ∧ v.length ≤ 16 ∧ (∀ u ∈ v, u ∈ Z l ∧ ¬ bad l u) ∧ ((Z l).Finite → ∀ u ∈ Z l, ¬ bad l u → u ∈ v)) → (∃ f : List (ℤ × ℕ × ℕ) × (ℚ × ℚ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l u, one l → u ∈ Z l → ¬ bad l u → ∃ w ∈ f (l,u), one w ∧ (∀ v, ¬ bad w v) ∧ (3 ≤ (poly w).totalDegree ∧ (poly w).totalDegree ≤ 16) ∧ ((Z l).Infinite ↔ (Z w).Nonempty) ∧ ((Z l).Infinite ↔ (Z w).Infinite)) → (∃ L : List (ℤ × ℕ × ℕ) → List (ℤ × ℕ × ℕ), Computable L ∧ ∀ l, (let D := (poly l).totalDegree; ((Z l).Infinite ↔ (Z (L l)).Nonempty) ∧ ((Z (L l)).Nonempty ↔ (Z (L l)).Infinite) ∧ (0 < D → 3 * (poly (L l)).totalDegree ≤ 16 * D)))) := by
  classical
  intro poly Z absq high K par one bad hfin hclean htable hp
  refine PlaneLinearFromModel (PlaneGenusOneTest PlaneRationalityDecision)
    ?_ (PlaneModelFromPointed hclean htable hp)
  intro l hl
  obtain ⟨h,c,hg⟩ := HighSingularMask l hl
  obtain ⟨w,hw⟩ := SmoothLift.represent
    (bind₁ ![X 0, C c + Polynomial.eval₂ C (X 0) h * X 1] (poly l))
  have hi := HighMaskIrreducible l h c hl hg w hw
  have hh := HighMaskTransfer l h c hl hg w hw hi
  have hs := HighMaskSmooth l h c hg w hw
  exact (HighMaskFiniteRemainder l h c hl hg w hw).mp (hfin w hh hs)

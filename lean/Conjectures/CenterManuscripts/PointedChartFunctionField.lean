import Mathlib
import Conjectures.CenterManuscripts.PointedBirationalGeneric
import Conjectures.CenterManuscripts.PointedBirationalGenus
import Conjectures.CenterManuscripts.PointedBirationalSimple
import Conjectures.CenterManuscripts.PointedBirationalCubic
import Conjectures.CenterManuscripts.PointedBirationalTransport
import Conjectures.CenterManuscripts.FieldPoleCubicGenerators
import Conjectures.CenterManuscripts.PointedChartFunctionField.PrincipalPartsFinite
import Conjectures.CenterManuscripts.PointedChartFunctionField.UniformizerAndPoles

open Conjectures.CenterManuscripts.PointedChartFunctionField

theorem Conjectures.CenterManuscripts.PointedChartFunctionField : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; let Bir := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) (E : WeierstrassCurve K) => let F := E.toAffine.FunctionField; ∃ x y : F, MvPolynomial.aeval ![x,y] (H a p) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) ∧ IntermediateField.adjoin K ({x,y} : Set F) = ⊤; ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → ¬ Hi a p → ¬ Par a p → ∀ x y : A, (val a x,val a y) ∈ Z a p → ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Bir a p E) := by
  classical
  dsimp only
  intro K _ _ a l hvalid p hAbs hSm hNotHi hNotPar x y hxyZ
  obtain ⟨F, hF, hK, hR, hT, hD, hGen, ⟨v₀, hv₀⟩⟩ :=
    Conjectures.CenterManuscripts.PointedBirationalGeneric K a l hvalid p hAbs hSm ⟨_, hxyZ⟩
  letI : Field F := hF
  letI : Algebra K F := hK
  letI : Algebra (RatFunc K) F := hR
  haveI : IsScalarTower K (RatFunc K) F := hT
  haveI : FiniteDimensional (RatFunc K) F := hD
  have hgenus :=
    Conjectures.CenterManuscripts.PointedBirationalGenus K a l hvalid p hAbs hNotHi F hGen ⟨v₀, hv₀⟩
  have hfin := PPF.principalPartsFiniteK K F
  obtain ⟨t, ht⟩ := uniformizerInverseK K F v₀
  have hopt := poleOptionsK K F hfin v₀ t ht hgenus
  have hIso : Nonempty (F ≃ₐ[K] RatFunc K) ∨
      ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (F ≃ₐ[K] E.toAffine.FunctionField) := by
    by_cases h1 : ∃ z : F, Pole v₀ t 1 z
    · exact Or.inl (Conjectures.CenterManuscripts.PointedBirationalSimple K F v₀ hv₀ t ht h1)
    · obtain ⟨X, Y, hX, hY⟩ := hopt.resolve_left h1
      have hCub :=
        Conjectures.CenterManuscripts.FieldPoleCubicGenerators K F v₀ hv₀ t ht h1 X Y hX hY
      exact Conjectures.CenterManuscripts.PointedBirationalCubic K F X Y hCub
  exact (Conjectures.CenterManuscripts.PointedBirationalTransport K a l hvalid p hAbs F hGen
    hIso).resolve_left hNotPar

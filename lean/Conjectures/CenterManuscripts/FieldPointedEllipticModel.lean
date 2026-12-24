import Mathlib
import Conjectures.CenterManuscripts.PointedBirationalGeneric
import Conjectures.CenterManuscripts.PointedBirationalGenus
import Conjectures.CenterManuscripts.FieldPolePrincipalParts
import Conjectures.CenterManuscripts.FieldPoleAlternatives
import Conjectures.CenterManuscripts.FieldPoleCubicGenerators
import Conjectures.CenterManuscripts.PointedBirationalSimple
import Conjectures.CenterManuscripts.PointedBirationalCubic
import Conjectures.CenterManuscripts.PointedBirationalTransport
import Conjectures.CenterManuscripts.PointedChartEncode
import Conjectures.CenterManuscripts.PointedChartVerifier
import Conjectures.CenterManuscripts.PointedChartSearch
import Conjectures.CenterManuscripts.PointedChartTransport

theorem Conjectures.CenterManuscripts.FieldPointedEllipticModel : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; let Abs := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)); let Sm := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => ∀ u ∈ Z a p, ∃ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (H a p)) ≠ 0; let Par := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∃ x y : RatFunc L, MvPolynomial.aeval ![x,y] f = 0 ∧ ¬ (IsAlgebraic L x ∧ IsAlgebraic L y); let Hi := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let L := AlgebraicClosure K; let f := MvPolynomial.map (algebraMap K L) (H a p); ∀ E : WeierstrassCurve L, ∀ [e : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] f = 0 → IsAlgebraic L x ∧ IsAlgebraic L y; ∃ f : A × P × A × A →. (A × A × A × A × A), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Abs a p → Sm a p → ¬ Hi a p → ¬ Par a p → ∀ x y : A, (val a x,val a y) ∈ Z a p → ∃ t ∈ f (l,p,x,y), let E : WeierstrassCurve K := ⟨val a t.1,val a t.2.1,val a t.2.2.1,val a t.2.2.2.1,val a t.2.2.2.2⟩; E.IsElliptic ∧ ((Z a p).Infinite ↔ Infinite E.toAffine.Point)) := by
  classical
  dsimp only
  obtain ⟨g, hg, hgspec⟩ :=
    Conjectures.CenterManuscripts.PointedChartSearch
      Conjectures.CenterManuscripts.PointedChartVerifier
  refine ⟨fun u => (g (u.1, u.2.1)).map Prod.fst, ?_, ?_⟩
  · have hproj : Computable (fun u : List ℚ × List (List ℚ × ℕ × ℕ) × List ℚ × List ℚ => (u.1, u.2.1)) :=
      Computable.fst.pair (Computable.fst.comp Computable.snd)
    exact (hg.comp hproj).map (Computable.fst.comp Computable.snd).to₂
  · intro K _ _ a l hval p hAbs hSm hNotHi hNotPar x y hpt
    obtain ⟨F, hF, hK, hR, hT, hD, hGen, v, hv⟩ :=
      Conjectures.CenterManuscripts.PointedBirationalGeneric K a l hval p hAbs hSm ⟨_, hpt⟩
    letI : Field F := hF
    letI : Algebra K F := hK
    letI : Algebra (RatFunc K) F := hR
    letI : IsScalarTower K (RatFunc K) F := hT
    letI : FiniteDimensional (RatFunc K) F := hD
    have hgen1 :=
      Conjectures.CenterManuscripts.PointedBirationalGenus K a l hval p hAbs hNotHi F hGen ⟨v, hv⟩
    obtain ⟨t, hloc, halt⟩ :=
      Conjectures.CenterManuscripts.FieldPoleAlternatives
        Conjectures.CenterManuscripts.FieldPolePrincipalParts K F v hv hgen1
    have hiso : Nonempty (F ≃ₐ[K] RatFunc K) ∨
        ∃ E : WeierstrassCurve K, E.IsElliptic ∧ Nonempty (F ≃ₐ[K] E.toAffine.FunctionField) := by
      by_cases h1 : ∃ x0 : F,
          (∀ w : {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ z : F, z ∈ v ∨ z⁻¹ ∈ v}, w ≠ v → x0 ∈ w.1) ∧
          x0 / t ^ 1 ∈ v.1 ∧ (x0 = t ^ 1 ∨ (x0 / t ^ 1 - 1)⁻¹ ∉ v.1)
      · exact Or.inl (Conjectures.CenterManuscripts.PointedBirationalSimple K F v hv t hloc h1)
      · rcases halt with h1' | ⟨x0, y0, hx0, hy0⟩
        · exact absurd h1' h1
        · exact Conjectures.CenterManuscripts.PointedBirationalCubic K F x0 y0
            (Conjectures.CenterManuscripts.FieldPoleCubicGenerators K F v hv t hloc h1 x0 y0 hx0 hy0)
    have hbir_or_par :=
      Conjectures.CenterManuscripts.PointedBirationalTransport K a l hval p hAbs F hGen hiso
    rcases hbir_or_par with hpar | ⟨E, hEll, hBir⟩
    · exact absurd hpar hNotPar
    · obtain ⟨w, _, hok⟩ :=
        Conjectures.CenterManuscripts.PointedChartEncode K a l hval p hAbs E hEll hBir
      obtain ⟨w', hw'mem, hw'ok⟩ := hgspec K a l hval p ⟨w, hok⟩
      exact ⟨w'.1, Part.mem_map Prod.fst hw'mem,
        Conjectures.CenterManuscripts.PointedChartTransport K a l hval p hAbs w' hw'ok⟩

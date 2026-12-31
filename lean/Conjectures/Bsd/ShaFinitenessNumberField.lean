import Mathlib
import Conjectures.Bsd.ShaFinitenessNumberField.Part007
import Conjectures.Bsd.ShaFinitenessNumberField.Part092
import Conjectures.Bsd.ShaFinitenessNumberField.Part103
-- SPDX-License-Identifier: Apache-2.0

/-!
# Finiteness of the Tate–Shafarevich group over number fields

The reduction to simple abelian varieties is applied after proving an
obstruction to a finite arena. The obstruction uses the scalar rank
calculus and finite interpolation. The assembly and the final passage
to number fields use only the standard finite data at their interface.

Adapted from OpenAI/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2,
and the verified goldbach-proofs library, under Apache-2.0.
-/

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
theorem Conjectures.Bsd.ShaFinitenessNumberField : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [NumberField K] [DecidableEq K],
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    let h := fun P : E.Point => Filter.atTop.limUnder fun n : ℕ => ((2 ^ n : ℕ) • P).naiveHeight / 4 ^ n
    let B := Quotient.out ∘ Module.finBasis ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)
    let reg := |(Matrix.of fun i j => (h (B i + B j) - h (B i) - h (B j)) / 2).det|
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup K =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure K)).Point →+ (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure K)).Point →L[ℤ] (E.baseChange (AlgebraicClosure K)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.adicCompletion K) rep 1
    let Δmin := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      v.asIdeal ^ (-WithZero.log ((IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) ((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).Δ)).toNat
    let Ω : ℝ := (|(Algebra.norm ℚ E.Δ : ℝ)| / Δmin.absNorm) ^ (1 / 12 : ℝ) *
      ∏ v : NumberField.InfinitePlace K,
        if hv : v.IsReal then
          2 * ∫ x : ℝ, (Real.sqrt ((E.map (NumberField.InfinitePlace.embedding_of_isReal hv)).Ψ₂Sq.eval x))⁻¹
        else 4 * ∫ x : ℂ, ‖(E.map v.embedding).Ψ₂Sq.eval x‖⁻¹
    let factor := fun (R : Type _) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        (F : Type _) [Field F] [Algebra R F] [IsFractionRing R F] (W : WeierstrassCurve.Projective R) =>
      let U : Set (W.baseChange F).toProjective.Point :=
        {P | ∃ q : Fin 3 → R, P.point = ⟦fun i => algebraMap R F (q i)⟧ ∧
          (W.map (IsLocalRing.residue R)).toProjective.Nonsingular (fun i => IsLocalRing.residue R (q i))}
      Nat.card (Set.range fun P : (W.baseChange F).toProjective.Point => Set.image (P + ·) U)
    let T := finprod fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      factor ↥(v.adicCompletionIntegers K) (v.adicCompletion K)
        (((E.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)).integralModel (v.adicCompletionIntegers K)).toProjective
    Finite S) := by
  exact Conjectures.Bsd.ViaFiniteArena.numberField
    (Conjectures.Bsd.ShaAvArenaV2.scalarKits OAI.NumberTheory.RFS.arenaTheory)

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp

/-! # A common Galois number field for finitely many arithmetic open models -/
noncomputable section
namespace ERH.CMReduction

open NumberField IsDedekindDomain IntermediateField

/-- A single finite Galois extension of the base realizes each prescribed
finite extension and a prolongation of each specified prime in it. -/
theorem exists_common_galois_field_for_places {F : Type} [Field F] [NumberField F]
    {ι : Type} [Finite ι] (E : ι → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra F (E i)] (v : ∀ i, HeightOneSpectrum (𝓞 (E i))) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : IsGalois F L),
      ∀ i, ∃ (j : E i →ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)),
        w.asIdeal.comap (RingOfIntegers.mapRingHom j) = (v i).asIdeal := by
  let C := AlgebraicClosure F
  let j (i : ι) : E i →ₐ[F] C := IsAlgClosed.lift
  let M := ⨆ i, (j i).fieldRange
  have (i : ι) : FiniteDimensional F (j i).fieldRange := Module.Finite.equiv (j i).equivFieldRange.toLinearEquiv
  have : FiniteDimensional F M := IntermediateField.finiteDimensional_iSup_of_finite
  let L := normalClosure F M C
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  let _ : NumberField L := ⟨⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,fun i ↦ ?_⟩
  have incl : (j i).fieldRange ≤ L := (le_iSup (fun i ↦ (j i).fieldRange) i).trans M.le_normalClosure
  let f : E i →ₐ[F] L := (j i).codRestrict _ (fun x ↦ incl ⟨x,rfl⟩)
  let _ : Algebra (E i) L := f.toRingHom.toAlgebra
  obtain ⟨Q,hm,hq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) (v i).asIdeal
  exact ⟨f,⟨Q,hm.isPrime,Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField L)⟩,hq.over.symm⟩

end ERH.CMReduction

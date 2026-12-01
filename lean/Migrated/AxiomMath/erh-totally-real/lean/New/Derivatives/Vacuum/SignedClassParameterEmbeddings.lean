import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.FiniteStability
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Complex embeddings for the parameter algebra of the signed class -/

noncomputable section

open Cardinal Module

namespace ERH.VacuumDescent

/-- A field of cardinality at most the continuum embeds into the complex numbers
over any prescribed embedding of its countable coefficient field. -/
theorem exists_complex_embedding {k F : Type} [Field k] [Countable k] [Field F]
    [Algebra k F] [Algebra k ℂ] (size : #F ≤ #ℂ) : Nonempty (F →ₐ[k] ℂ) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k ℂ
  have card := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨inc⟩ := (Cardinal.le_def s t).mp ((Cardinal.mk_set_le s).trans (size.trans_eq card))
  let y : s → ℂ := (fun i : t ↦ (i : ℂ)) ∘ inc
  have hy : AlgebraicIndependent k y := ht.1.comp _ inc.injective
  let A := Algebra.adjoin k (Set.range (fun i : s ↦ (i : F)))
  let q : A →ₐ[k] ℂ := (MvPolynomial.aeval y).comp hs.1.aevalEquiv.symm.toAlgHom
  have inj : Function.Injective q := fun _ _ eq ↦ hs.1.aevalEquiv.symm.injective (hy eq)
  let := q.toRingHom.toAlgebra
  have : IsTorsionFree A ℂ := (isTorsionFree_iff_algebraMap_injective).mpr inj
  have : Algebra.IsAlgebraic A F := hs.isAlgebraic
  let j : F →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨⟨j.toRingHom, fun a ↦ ?_⟩⟩
  exact (j.commutes (algebraMap k A a)).trans (q.commutes a)

open scoped nonZeroDivisors TensorProduct

private theorem countable_fraction {D : Type} [CommRing D] [IsDomain D] [Countable D] :
    Countable (FractionRing D) := by
  apply Function.Surjective.countable (f := fun p : D × D⁰ ↦ IsLocalization.mk' (FractionRing D) p.1 p.2)
  intro z
  obtain ⟨x, y, h⟩ := IsLocalization.exists_mk'_eq D⁰ z
  exact ⟨(x, y), h⟩

/-- Two injections of the parameter algebra into the complex numbers are
related by a field endomorphism over the countable field of definition. -/
theorem exists_complex_endomorphism_between_parameters {k D : Type} [Field k] [Countable k]
    [Algebra k ℂ] [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    (a b : D →ₐ[k] ℂ) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ σ : ℂ →ₐ[k] ℂ, ∀ z, σ (a z) = b z := by
  classical
  obtain ⟨ι, _, f, onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType k D)
  have : Countable D := mk_le_aleph0_iff.mp ((mk_le_of_surjective onto).trans
    (MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl)))
  let F := FractionRing D
  have : Countable F := countable_fraction
  let a' : F →ₐ[k] ℂ := IsFractionRing.liftAlgHom ha
  let b' : F →ₐ[k] ℂ := IsFractionRing.liftAlgHom hb
  obtain ⟨⟨σ, comm⟩⟩ := @exists_complex_embedding F ℂ _ _ _ a'.toRingHom.toAlgebra b'.toRingHom.toAlgebra le_rfl
  change ∀ z : F, σ (a' z) = b' z at comm
  refine ⟨⟨σ, fun x ↦ ?_⟩, fun z ↦ ?_⟩
  · change σ ((algebraMap k ℂ) x) = (algebraMap k ℂ) x
    exact (congrArg σ (a'.commutes x).symm).trans ((comm _).trans (b'.commutes x))
  · exact (congrArg σ (IsFractionRing.lift_algebraMap (K := F) ha z).symm).trans
      ((comm (algebraMap D F z)).trans (IsFractionRing.lift_algebraMap hb z))

/-- A copy of the function field of the complex parameter space embeds in
the complex numbers over the field of algebraic coefficients. -/
theorem exists_complex_embedding_parameter_fraction {k D : Type} [Field k] [Countable k]
    [Algebra k ℂ] [CommRing D] [Algebra k D] [Algebra.FiniteType k D]
    [IsDomain (ℂ ⊗[k] D)] : Nonempty (FractionRing (ℂ ⊗[k] D) →ₐ[k] ℂ) := by
  let R := ℂ ⊗[k] D
  obtain ⟨ι, _, f, onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp
    (inferInstance : Algebra.FiniteType ℂ R)
  have card : ℵ₀ ≤ #ℂ := aleph0_le_mk ℂ
  have cr : #R ≤ #ℂ := (mk_le_of_surjective onto).trans (MvPolynomial.cardinalMk_le_max.trans
    (sup_le (sup_le le_rfl (mk_le_aleph0.trans card)) card))
  let g (p : R × R⁰) := IsLocalization.mk' (FractionRing R) p.1 p.2
  have surj : Function.Surjective g := by
    intro x
    obtain ⟨a, b, h⟩ := IsLocalization.exists_mk'_eq R⁰ x
    exact ⟨(a, b), h⟩
  apply exists_complex_embedding
  refine (mk_le_of_surjective surj).trans ?_
  rw [mk_prod]
  simp only [lift_id]
  exact (mul_le_mul' cr ((mk_subtype_le (· ∈ R⁰)).trans cr)).trans_eq
    ((mul_eq_max card card).trans (max_self _))

end ERH.VacuumDescent

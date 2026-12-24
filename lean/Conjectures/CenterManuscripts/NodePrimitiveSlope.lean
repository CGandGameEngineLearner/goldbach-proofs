import Mathlib

namespace NodeSlopeCertificate

open Polynomial

private theorem chooseSlope (F E : Type) [Field F] [Algebra ℚ F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (x y : E)
    (sep : ∀ φ ψ : E →ₐ[F] AlgebraicClosure F, φ x = ψ x → φ y = ψ y → φ = ψ) :
    ∃ c : ℚ, let t := x + algebraMap F E (algebraMap ℚ F c) * y
             Algebra.adjoin F ({t} : Set E) = ⊤ ∧
              (minpoly F t).natDegree = Module.finrank F E := by
  classical
  let K := AlgebraicClosure F
  let A := E →ₐ[F] K
  let f := fun c : ℚ => algebraMap F K (algebraMap ℚ F c)
  let bad := fun p : A × A => (p.2 x - p.1 x) / (p.1 y - p.2 y)
  have hf : Function.Injective f := (algebraMap F K).injective.comp (algebraMap ℚ F).injective
  obtain ⟨c,hc⟩ := ((Set.finite_range bad).preimage hf.injOn).exists_notMem
  let t := x + algebraMap F E (algebraMap ℚ F c) * y
  have gen : IntermediateField.adjoin F ({t} : Set E) = ⊤ := by
    apply (Field.primitive_element_iff_algHom_eq_of_eval' F K
      (fun _ => IsAlgClosed.splits _) t).mpr
    intro φ ψ he
    change φ t = ψ t at he
    dsimp only [t] at he
    rw [map_add, map_add, map_mul, map_mul, φ.commutes, ψ.commutes] at he
    by_cases eq : φ y = ψ y
    · rw [eq] at he
      exact sep φ ψ (add_right_cancel he) eq
    · exfalso
      apply hc
      refine ⟨(φ,ψ), ?_⟩
      change (ψ x - φ x) / (φ y - ψ y) = algebraMap F K (algebraMap ℚ F c)
      apply (div_eq_iff (sub_ne_zero.mpr eq)).mpr
      linear_combination -he
  refine ⟨c, ?_, (Field.primitive_element_iff_minpoly_natDegree_eq F t).mp gen⟩
  rw [← IntermediateField.adjoin_toSubalgebra, gen]
  rfl

private theorem integralForm (R F : Type) [CommRing R] [IsDomain R] [IsGCDMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (p : Polynomial F) (hp : Irreducible p) :
    ∃ P : Polynomial R, Irreducible P ∧ P.natDegree = p.natDegree ∧
      Associated p (P.map (algebraMap R F)) := by
  classical
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  let Q := IsLocalization.integerNormalization (nonZeroDivisors R) p
  obtain ⟨a,ha,(he : Q.map _ = _)⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
  have hu : IsUnit (C (algebraMap R F a)) :=
    (IsLocalization.map_units F (⟨a,ha⟩ : nonZeroDivisors R)).map C
  have hq : Associated p (Q.map (algebraMap R F)) := by
    rw [he,mul_comm]
    exact associated_mul_unit_right _ _ hu
  have q0 : Q ≠ 0 := by
    intro e
    have := hq.irreducible hp
    exact this.ne_zero (by rw [e,Polynomial.map_zero])
  have hc : IsUnit (C (algebraMap R F Q.content)) := by
    apply IsUnit.map
    rw [isUnit_iff_ne_zero, Ne, IsFractionRing.to_map_eq_zero_iff, content_eq_zero_iff]
    exact q0
  have hass : Associated p (Q.primPart.map (algebraMap R F)) := by
    apply hq.trans
    conv_lhs => rw [Q.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, mul_comm]
    exact associated_mul_unit_left _ _ hc
  have hi := hass.irreducible hp
  refine ⟨Q.primPart, (Q.isPrimitive_primPart.irreducible_iff_irreducible_map_fraction_map
    (K := F)).mpr hi, ?_, hass⟩
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R F) Q.primPart]
  exact le_antisymm (natDegree_le_of_dvd hass.symm.dvd hp.ne_zero)
    (natDegree_le_of_dvd hass.dvd hi.ne_zero)

end NodeSlopeCertificate

theorem Conjectures.CenterManuscripts.NodePrimitiveSlope : (by
  classical
  exact ∀ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ T : Finset (MvPolynomial (Fin 2) R), let J := Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (MvPolynomial (Fin 2) R))); let D := MvPolynomial (Fin 2) F ⧸ J; IsDomain D → FiniteDimensional F D → ∃ (c : ℚ) (P : Polynomial R), Irreducible P ∧ P.natDegree = Module.finrank F D ∧ let t : D := Ideal.Quotient.mk J ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) + MvPolynomial.C (algebraMap ℚ F c) * MvPolynomial.X 1); Algebra.adjoin F ({t} : Set D) = ⊤ ∧ ∀ g : Polynomial F, (Polynomial.aeval t g = 0 ↔ P.map (algebraMap R F) ∣ g)) := by
  classical
  intro m R F T J D hd hf
  let : Field D := fieldOfFiniteDimensional F D
  let q := Ideal.Quotient.mkₐ F J
  let x := q (MvPolynomial.X 0)
  let y := q (MvPolynomial.X 1)
  have sep : ∀ φ ψ : D →ₐ[F] AlgebraicClosure F, φ x = ψ x → φ y = ψ y → φ = ψ := by
    intro φ ψ eqx eqy
    have hc : φ.comp q = ψ.comp q := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · exact eqx
      · exact eqy
    ext1 z
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective F J z
    exact DFunLike.congr_fun hc p
  obtain ⟨c,gen,deg⟩ := NodeSlopeCertificate.chooseSlope F D x y sep
  let t := x + algebraMap F D (algebraMap ℚ F c) * y
  obtain ⟨P,hP,hdeg,hassoc⟩ := NodeSlopeCertificate.integralForm R F
    (minpoly F t) (minpoly.irreducible (IsIntegral.of_finite F t))
  refine ⟨c,P,hP,hdeg.trans deg,?_⟩
  have ht : Ideal.Quotient.mk J ((MvPolynomial.X 0 : MvPolynomial (Fin 2) F) +
      MvPolynomial.C (algebraMap ℚ F c) * MvPolynomial.X 1) = t := by
    change q _ = _
    rw [map_add,map_mul,← MvPolynomial.algebraMap_eq,q.commutes]
  dsimp only
  rw [ht]
  exact ⟨gen, fun g => minpoly.dvd_iff.symm.trans hassoc.dvd_iff_dvd_left⟩

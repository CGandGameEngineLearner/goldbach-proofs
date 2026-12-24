import Mathlib

theorem Conjectures.CenterManuscripts.IncidenceRootField : (by
  classical
  exact ∀ (A : Type) [CommRing A] [Algebra ℚ A] [FiniteDimensional ℚ A] (P : Polynomial ℚ) (z : A), Irreducible P → 2 ≤ P.natDegree → P.natDegree = Module.finrank ℚ A → Polynomial.aeval z P = 0 → IsField A ∧ IsEmpty (A →ₐ[ℚ] ℚ)) := by
  intro A _ _ _ P z hirr h2 hdim hz
  have hP0 : P ≠ 0 := hirr.ne_zero
  have hpos : 0 < Module.finrank ℚ A := by omega
  haveI : Nontrivial A := Module.nontrivial_of_finrank_pos hpos
  refine ⟨?_, ?_⟩
  · haveI : Fact (Irreducible P) := ⟨hirr⟩
    have hz' : P.eval₂ (Algebra.ofId ℚ A : ℚ →+* A) z = 0 := by
      rw [Polynomial.aeval_def] at hz; exact hz
    let φ : AdjoinRoot P →ₐ[ℚ] A := AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ A) z hz'
    have hinj : Function.Injective φ := φ.toRingHom.injective
    have hK : Module.finrank ℚ (AdjoinRoot P) = P.natDegree := by
      rw [(AdjoinRoot.powerBasis hP0).finrank, AdjoinRoot.powerBasis_dim]
    haveI : FiniteDimensional ℚ (AdjoinRoot P) := (AdjoinRoot.powerBasis hP0).finite
    have hsurj : Function.Surjective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
        (by rw [hK, hdim])).mp hinj
    let e : AdjoinRoot P ≃ₐ[ℚ] A := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
    exact MulEquiv.isField (Field.toIsField (AdjoinRoot P)) e.symm.toMulEquiv
  · refine ⟨fun f => ?_⟩
    have hr : Polynomial.IsRoot P (f z) := by
      have h := Polynomial.aeval_algHom_apply f z P
      rw [hz, map_zero] at h
      rw [Polynomial.IsRoot.def, ← Polynomial.coe_aeval_eq_eval]
      exact h
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hr
    have : P.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some h1
    omega

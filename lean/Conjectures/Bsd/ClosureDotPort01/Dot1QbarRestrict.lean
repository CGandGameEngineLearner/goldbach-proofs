import Conjectures.Bsd.ClosureShaGaloisOfConj
noncomputable section
namespace Dot1ShaS2
open Module Cardinal IntermediateField

/- Adapted from Conjectures.Bsd.ClosureShaGaloisOfConj
   (openai/math revision 25d68c071b4859f800ddbe07a3d51f37830104d2),
   Apache-2.0. The arbitrary-base extension argument is specialized
   directly to the rationals; no auxiliary bottom-field algebra is needed. -/
private lemma extend_alg_closed_core {F R L M : Type}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [IsAlgClosed L] [Algebra F L]
    [Field M] [IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap R _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

theorem qbar_aut_extends
    (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (σ : Field.absoluteGaloisGroup ℚ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x : AlgebraicClosure ℚ,
      g (j x) = j (σ.toAlgHom x) := by
  let k : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := j.comp σ.toAlgHom
  have h : Algebra.trdeg ℚ (AlgebraicClosure ℚ) < ℵ₀ := by
    rw [trdeg_eq_zero]
    exact aleph0_pos
  exact extend_alg_closed_core h rfl j k j.injective k.injective

private theorem qbar_restrict_exists
    (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (g : ℂ ≃+* ℂ) :
    ∃ σ : Field.absoluteGaloisGroup ℚ, ∀ x : AlgebraicClosure ℚ,
      j (σ.toAlgHom x) = g (j x) := by
  letI : Algebra (AlgebraicClosure ℚ) ℂ := j.toRingHom.toAlgebra
  letI : IsScalarTower ℚ (AlgebraicClosure ℚ) ℂ :=
    .of_algebraMap_eq fun q => (j.commutes q).symm
  let g' : ℂ ≃ₐ[ℚ] ℂ := by
    refine { g with commutes' := ?_ }
    intro q
    simp
  exact ⟨g'.restrictNormal (AlgebraicClosure ℚ),
    g'.restrictNormal_commutes (AlgebraicClosure ℚ)⟩
def qbar_restrict (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (g : ℂ ≃+* ℂ) :
    Field.absoluteGaloisGroup ℚ := (qbar_restrict_exists j g).choose
theorem qbar_restrict_spec
    (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (g : ℂ ≃+* ℂ)
    (x : AlgebraicClosure ℚ) : j ((qbar_restrict j g).toAlgHom x) = g (j x) :=
  (qbar_restrict_exists j g).choose_spec x
theorem qbar_restrict_surjective (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    Function.Surjective (qbar_restrict j) := by
  intro σ
  obtain ⟨g, hg⟩ := qbar_aut_extends j σ
  refine ⟨g, ?_⟩
  apply AlgEquiv.ext
  intro x
  apply j.injective
  exact (qbar_restrict_spec j g x).trans (hg x)
def qbar_restrictHom (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    (ℂ ≃+* ℂ) →* Field.absoluteGaloisGroup ℚ where
  toFun := qbar_restrict j
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply j.injective
    exact qbar_restrict_spec j 1 x
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    apply j.injective
    exact (qbar_restrict_spec j (g * h) x).trans
      ((congrArg (fun z : ℂ => g z) (qbar_restrict_spec j h x).symm).trans
        (qbar_restrict_spec j g ((qbar_restrict j h).toAlgHom x)).symm)
theorem qbar_restrictHom_surjective (j : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    Function.Surjective (qbar_restrictHom j) := qbar_restrict_surjective j
end Dot1ShaS2

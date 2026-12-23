import Mathlib
import Conjectures.Bsd.ClosureOaiPort01

namespace ClosureShaExtendAlgAmbAux

open Cardinal IntermediateField

private lemma extendCore {F R L M : Type}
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
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R M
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

variable {K : OAI.NumberTheory.ShaFiniteness.Amb}

theorem extendAlg {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i j : L →ₐ[K] ℂ) :
    ∃ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g K ∧ ∀ x, g (i x) = j x := by
  obtain ⟨g, hg⟩ := extendCore (by rw [trdeg_eq_zero]; exact aleph0_pos) rfl i j
    i.injective j.injective
  refine ⟨g, fun z hz => ?_, hg⟩
  simpa using hg (algebraMap K _ ⟨z, hz⟩)

end ClosureShaExtendAlgAmbAux

theorem Conjectures.Bsd.ClosureShaExtendAlgAmb :
    ∀ {K : OAI.NumberTheory.ShaFiniteness.Amb} {L : Type} [Field L] [Algebra K L]
      [Algebra.IsAlgebraic K L] (i j : L →ₐ[K] ℂ),
      ∃ g : OAI.NumberTheory.ShaFiniteness.AutC,
        OAI.NumberTheory.ShaFiniteness.Fixes g K ∧ ∀ x : L, g (i x) = j x := by
  intro K L _ _ _ i j
  exact ClosureShaExtendAlgAmbAux.extendAlg i j

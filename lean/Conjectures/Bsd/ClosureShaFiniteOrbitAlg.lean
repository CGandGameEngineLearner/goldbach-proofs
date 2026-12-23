import Mathlib
import Conjectures.Bsd.ClosureOaiPort01

namespace ClosureShaGaloisAux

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

open Polynomial in
theorem extendTrans {z z' : ℂ}
    (hz : Transcendental K z) (hz' : Transcendental K z') :
    ∃ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g K ∧ g z = z' := by
  obtain ⟨g, hg⟩ := extendCore (by simp) rfl (aeval z) (aeval z')
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp hz')
  refine ⟨g, fun w hw => ?_, by simpa using hg X⟩
  simpa using hg (C ⟨w, hw⟩)

theorem isAlgebraic_of_finite_orbit {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z + n) (by intro m n; simp)
  refine hs.subset ?_
  rintro _ ⟨n, rfl⟩
  change z + n ∈ s
  have hn : IsAlgebraic K (n : ℂ) :=
    mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).natCast_mem n)
  obtain ⟨g, hg, e⟩ := extendTrans hz (z' := z + n) fun he =>
    hz (by simpa using he.sub hn)
  exact e ▸ h _ hg

theorem mem_iff_fixed {z : ℂ} :
    z ∈ K ↔ ∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
      OAI.NumberTheory.ShaFiniteness.Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  let := adjoin.finiteDimensional (isAlgebraic_of_finite_orbit (Set.finite_singleton z) h).isIntegral
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    rintro u (rfl : u = z)
    obtain ⟨g, hg, hj⟩ := extendAlg K⟮u⟯.val j
    exact (hj _).symm.trans (h g hg)
  obtain ⟨x, rfl⟩ := (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))
  exact x.property

end ClosureShaGaloisAux


theorem Conjectures.Bsd.ClosureShaFiniteOrbitAlg :
    (∀ {K : OAI.NumberTheory.ShaFiniteness.Amb} {z : ℂ} {s : Set ℂ},
      s.Finite →
      (∀ g : OAI.NumberTheory.ShaFiniteness.AutC,
        OAI.NumberTheory.ShaFiniteness.Fixes g K → g z ∈ s) →
      IsAlgebraic K z) := by
  intro K z s hs h
  exact ClosureShaGaloisAux.isAlgebraic_of_finite_orbit (K := K) hs h

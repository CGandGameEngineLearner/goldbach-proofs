import New.Derivatives.Divisibility.DivisionSpecialization
import New.Derivatives.Vacuum.MarkedCMTorsion
import Lib.Shimura.HeckeTower.Model

/-! # A common number field for the marked division points

The given complex uniformisation labels the entire kernel of multiplication
by a nonzero level. Its finiteness makes the Galois orbit of each affine
coordinate finite. Adjoining coordinates in affine charts gives a single
number field through which all the scheme points at that level factor.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Variety
open ERH.VacuumDescent
open scoped nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

/-- A finite automorphism orbit over a countable subfield of the complex numbers is algebraic. -/
theorem isIntegral_of_finite_complex_orbit {K : Type} [Field K] [Countable K] [Algebra K ℂ]
    (z : ℂ) (ho : (Set.range fun τ : Gal(ℂ/K) ↦ τ z).Finite) : IsIntegral K z := by
  classical
  by_contra hi
  have hz : Transcendental K z := fun h ↦ hi h.isIntegral
  have : Countable (Polynomial K) := (Polynomial.basisMonomials K).repr.injective.countable
  have hs (n : ℕ) : Transcendental K (z + n) := by
    intro h
    exact hi (by simpa using h.isIntegral.sub (isIntegral_natCast (R := K) n))
  have subset : Set.range (fun n : ℕ ↦ z + (n : ℂ)) ⊆ Set.range fun τ : Gal(ℂ/K) ↦ τ z := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨τ, hτ⟩ := exists_ringEquiv_extend (L := ℂ) rfl
      (Polynomial.aeval z : Polynomial K →ₐ[K] ℂ).toRingHom
      (Polynomial.aeval (z + n) : Polynomial K →ₐ[K] ℂ).toRingHom
      (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp (hs n))
    exact ⟨{ toRingEquiv := τ, commutes' := fun c ↦ by simpa using hτ (Polynomial.C c) },
      by simpa using hτ Polynomial.X⟩
  exact (Set.infinite_range_of_injective (f := fun n : ℕ ↦ z + (n : ℂ))
    (fun _ _ h ↦ Nat.cast_injective (add_left_cancel h))) (ho.subset subset)

private theorem exists_field_of_finite_orbit {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {X : Scheme} (s : X ⟶ Spec (CommRingCat.of ℤ)) [LocallyOfFiniteType s]
    (x : Spec (CommRingCat.of ℂ) ⟶ X)
    (ho : (Set.range fun τ : Gal(ℂ/K) ↦ specMap τ.toRingHom ≫ x).Finite) :
    ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧
      ∃ y : Spec (CommRingCat.of F) ⟶ X, specMap F.val.toRingHom ≫ y = x := by
  classical
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_landsIn x
  let B : CommRingCat := Γ(X, U)
  obtain ⟨α, rfl⟩ : ∃ α : B ⟶ CommRingCat.of ℂ, Spec.map α ≫ hU.fromSpec = x :=
    landsIn_opensRange.1 (by rwa [hU.opensRange_fromSpec])
  let T (τ : Gal(ℂ/K)) : B →+* ℂ := τ.toRingHom.comp α.hom
  have eqn (τ : Gal(ℂ/K)) : specMap (T τ) ≫ hU.fromSpec =
      specMap τ.toRingHom ≫ Spec.map α ≫ hU.fromSpec := by rw [← Spec.map_comp_assoc]; rfl
  have hinj : Function.Injective (fun f : B →+* ℂ ↦ specMap f ≫ hU.fromSpec) := by
    intro a b h
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp ((cancel_mono _).mp h))
  have hfin : (Set.range T).Finite := (ho.preimage hinj.injOn).subset (by
    rintro _ ⟨τ, rfl⟩
    exact ⟨τ, (eqn τ).symm⟩)
  have : Countable K := (Module.finBasis ℚ K).repr.injective.countable
  have hint (b : B) : IsIntegral ℚ (α b) := isIntegral_trans (A := K) _ <| isIntegral_of_finite_complex_orbit (K := K) _ <|
    (hfin.image fun f ↦ f b).subset (by rintro _ ⟨τ, rfl⟩; exact ⟨_, ⟨τ, rfl⟩, rfl⟩)
  have hft : (Spec.preimage (hU.fromSpec ≫ s)).hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
    infer_instance
  have hb : Algebra.FiniteType ℤ B := by
    have eq : (Spec.preimage (hU.fromSpec ≫ s)).hom = algebraMap ℤ B := Subsingleton.elim _ _
    rwa [eq, RingHom.finiteType_algebraMap] at hft
  obtain ⟨b, hb⟩ := hb.out
  let c := b.image α.hom
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (c : Set ℂ)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact hint a
  have contains (a : B) : α a ∈ F := by
    let C : Subalgebra ℤ B := (F.toSubalgebra.restrictScalars ℤ).comap α.hom.toIntAlgHom
    have hc : Algebra.adjoin ℤ (b : Set B) ≤ C := Algebra.adjoin_le fun v hv ↦
      IntermediateField.subset_adjoin ℚ _ (Finset.mem_image_of_mem α.hom hv)
    exact hc (show a ∈ Algebra.adjoin ℤ (b : Set B) by rw [hb]; trivial)
  let β : B →+* F := α.hom.codRestrict F.toSubring contains
  exact ⟨F, {}, specMap β ≫ hU.fromSpec, by rw [← Spec.map_comp_assoc]; rfl⟩

variable {E K : Type} [Field E] [CMType E] [WeilData E] [Field K] [NumberField K]
  {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
  (hL : u.lattice = realLattice E Unit)

include u hL

omit [NumberField K] in
/-- The finite torsion labels exhaust the scheme-theoretic complex points killed by N. -/
theorem finite_marked_kernel {N : ℕ} (hN : N ≠ 0) :
    Finite {x : Over.mk (complexBase σ) ⟶ M.group // N • x = 0} := by
  let m : (𝓞 E)⁰ := ⟨N, by simpa using hN⟩
  let T := Submodule.torsionBy (𝓞 E) (AdelicTorsion E Unit) m.val
  have : Finite T := finite_torsionBy m
  have hkill (t : AdelicTorsion E Unit) : t ∈ T ↔ N • t = 0 := by
    change (N : 𝓞 E) • t = 0 ↔ _
    rw [Nat.cast_smul_eq_nsmul]
  let f (t : T) : {x : Over.mk (complexBase σ) ⟶ M.group // N • x = 0} :=
    ⟨markedTorsionPoint u hL t.val, by rw [← map_nsmul, (hkill _).mp t.property, map_zero]⟩
  exact Finite.of_surjective f fun x ↦ by
    obtain ⟨t, ht, _⟩ := existsUnique_markedTorsionPoint_of_nsmul u hL hN x.val x.property
    exact ⟨⟨t, (hkill _).mpr ht.2⟩, Subtype.ext ht.1⟩

/-- A single number field of definition for every complex scheme point
of the marked abelian fibre killed by N, at all residue characteristics. -/
theorem exists_numberField_of_marked_division {N : ℕ} (hN : N ≠ 0) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧
      ∀ (x : Over.mk (complexBase σ) ⟶ M.group), N • x = 0 →
        ∃ y : Spec (CommRingCat.of F) ⟶ M.X, specMap F.val.toRingHom ≫ y = x.left := by
  classical
  let _ : Algebra K ℂ := σ.toAlgebra
  let I := {x : Over.mk (complexBase σ) ⟶ M.group // N • x = 0}
  have : Finite I := finite_marked_kernel u hL hN
  let s := M.group.hom ≫ specMap (algebraMap ℤ (𝓞 K))
  have : IsFinite (specMap (algebraMap ℤ (𝓞 K))) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have form (x : I) := exists_field_of_finite_orbit (K := K) s x.val.left (by
    apply (Set.finite_range fun i : I ↦ i.val.left).subset
    rintro _ ⟨τ, rfl⟩
    let e : Over.mk (complexBase σ) ⟶ Over.mk (complexBase σ) := Over.homMk (specMap τ.toRingHom) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext a
      exact τ.commutes (a : K))
    exact ⟨⟨e ≫ x.val, by rw [← comp_nsmul, x.property, comp_zero]⟩, rfl⟩)
  choose F hF y hy using form
  let L : IntermediateField ℚ ℂ := ⨆ i, F i
  have (i : I) : FiniteDimensional ℚ (F i) := (hF i).to_finiteDimensional
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨L, {}, fun x hx ↦ ?_⟩
  let i : I := ⟨x, hx⟩
  let inc := IntermediateField.inclusion (le_iSup F i)
  exact ⟨specMap inc.toRingHom ≫ y i, by rw [← Spec.map_comp_assoc]; exact hy i⟩

end ERH.VacuumDescent.CubicalFibreModel

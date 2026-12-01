import Lib.Shimura.AbelianScheme.CMArithmeticSpecialization
import Lib.Shimura.AbelianScheme.LinearModelCoefficients

/-! # Arithmetic specialization of a marked abelian scheme

An integral model over finite type coefficients and a number-field model of
its generic fibre can be compared over an actual arithmetic principal open
after finite extension. The valuation specifies the centre to retain. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open NumberField IsDedekindDomain IsLocalRing

namespace New.ModelDescent

/-- From a finite type integral model and the specified common generic fibre
over a complete discretely valued field, construct a good arithmetic open
containing the prime cut out by that valuation. The comparison with the
number-field group commutes with its full order action. -/
theorem exists_arithmetic_open_model {F Ω V D O : Type} [Field F] [NumberField F]
    [Field Ω] [Algebra F Ω] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CharZero V] [Finite (ResidueField V)]
    [Algebra V Ω] [IsFractionRing V Ω] [CommRing D] [Algebra.FiniteType ℤ D] [Ring O]
    (a : D →+* V) (A : Over (Spec (.of D))) [IsAbelianScheme A] [ModuleObj O A]
    (B : Over (Spec (.of F))) [IsAbelianScheme B] [ModuleObj O B]
    {X : Over (Spec (.of Ω))} [AddObj X] [ModuleObj O X]
    {p : (Over.map (specMap ((algebraMap V Ω).comp a))).obj X ⟶ A}
    {q : (Over.map (specMap (algebraMap F Ω))).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := O) _ p) (hq : IsGroupBaseChange (R := O) _ q) :
    ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L)
      (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) (_ : r ∉ w.asIdeal)
      (U : Subalgebra (𝓞 L) L) (_ : IsLocalization.Away r U) (f : D →+* U)
      (Y : Over (Spec (.of L))) (_ : IsAbelianScheme Y) (_ : ModuleObj O Y)
      (j : (Over.map (specMap (algebraMap F L))).obj Y ⟶ B)
      (v : (Over.map (specMap U.val.toRingHom)).obj Y ⟶ (Over.pullback (specMap f)).obj A),
      IsGroupBaseChange (R := O) _ j ∧ IsGroupBaseChange (R := O) _ v ∧
      ∀ z : 𝓞 L, z ∈ w.asIdeal ↔ ∃ y ∈ maximalIdeal V, algebraMap V Ω y = (z : L) := by
  classical
  let σ := (algebraMap V Ω).comp a
  obtain ⟨s, comparison⟩ := exists_linear_comparison_coefficients σ (algebraMap F Ω) A B hp hq
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℤ) (A := D)
  let support := t.image σ ∪ s
  let R := Algebra.adjoin F (support : Set Ω)
  have : Algebra.FiniteType F R := (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have lands (x : D) : σ x ∈ R := by
    have hx : x ∈ Algebra.adjoin ℤ (t : Set D) := ht ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy))
    | algebraMap z => simp
    | add x y _ _ hx hy => exact map_add σ x y ▸ R.add_mem hx hy
    | mul x y _ _ hx hy => exact map_mul σ x y ▸ R.mul_mem hx hy
  let α := σ.codRestrict R lands
  obtain ⟨e, linear, _⟩ := comparison R R.val.toRingHom α (algebraMap F R) Subtype.val_injective
    rfl rfl (fun x hx ↦ ⟨⟨x, Algebra.subset_adjoin (Finset.mem_union_right _ hx)⟩, rfl⟩)
  obtain ⟨L, fin, φ, w, r, hr, U, away, f, _, commutes, centre⟩ :=
    ERH.CMReduction.exists_arithmetic_open_specialization (V := V) R.val Subtype.val_injective α
      (fun x ↦ ⟨a x, rfl⟩) (one_ne_zero : (1 : R) ≠ 0)
  let H := (Over.pullback (specMap α)).obj A
  let Y := (Over.pullback (specMap φ.toRingHom)).obj H
  have hY := Variety.isGroupBaseChange_counit (A := H) (O := O) (specMap φ.toRingHom)
  obtain ⟨j, hj, _⟩ := compose_linear_base_changes (spMap_comp_eq φ.comp_algebraMap)
    (transport_linear_base_change hY e) (Variety.isGroupBaseChange_counit (A := B) _)
  obtain ⟨m, hm, _⟩ := compose_linear_base_changes (spMap_comp_eq rfl) hY
    (Variety.isGroupBaseChange_counit (A := A) (specMap α))
  obtain ⟨v, hv, _⟩ := factor_linear_base_change (specMap U.val.toRingHom) (specMap f)
    (spMap_comp_eq commutes) hm
  exact ⟨L, fin, w, r, hr, U, away, f, Y, inferInstance, inferInstance, j, v, hj, hv, centre⟩

end New.ModelDescent

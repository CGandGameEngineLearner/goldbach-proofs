import Lib.ClassField.Places.GaloisDefs
import Lib.General.Geometry.LineBundles

/-! # Frobenius specialization over a valuation subring

A point of a proper scheme over a number ring has a unique integral lift
over any valuation ring of its field of definition. For an arithmetic
Frobenius the reduction of its conjugate is the q-power conjugate of its
reduction. The structure map of the point may itself be conjugated.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New IsLocalRing

namespace New.Variety

variable {T : Type} [Field T] {K : Type} [Field K] [NumberField K] {X : Scheme}
  (s : X ⟶ Spec (CommRingCat.of (𝓞 K))) [IsProper s] (A : ValuationSubring T)
  (x : Spec (CommRingCat.of T) ⟶ X)

include s in
/-- A proper point above the number ring extends uniquely over the chosen
valuation ring, even when no base embedding has been fixed in advance. -/
theorem existsUnique_integral_at_closurePlace :
    ∃! v : Spec (CommRingCat.of A) ⟶ X, specMap A.subtype ≫ v = x := by
  let b := (Spec.preimage (x ≫ s)).hom
  have hb (z : 𝓞 K) : b z ∈ A := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff (R := A) (K := T) |>.mp
      (((IsIntegral.of_finite ℤ z).map b.toIntAlgHom).tower_top (A := A))
    exact hy ▸ y.property
  let ρ : 𝓞 K →+* A := b.codRestrict A.toSubring hb
  let sq : ValuativeCommSq s :=
    { R := A, K := T, i₁ := x, i₂ := specMap ρ,
      commSq := ⟨by
        change x ≫ s = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp]
        exact (Spec.map_preimage _).symm⟩ }
  have hex := (UniversallyClosed.eq_valuativeCriterion.le _ _ s inferInstance).1
  obtain ⟨⟨v, hv, _⟩⟩ : sq.commSq.HasLift := hex sq
  refine ⟨v, hv, fun z hz ↦ ?_⟩
  have : IsDominant (specMap A.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)⟩
  have generic : specMap A.subtype ≫ z = specMap A.subtype ≫ v := hz.trans hv.symm
  exact ext_of_isDominant_of_isSeparated s
    (ext_of_isDominant (specMap A.subtype) (by simpa only [← Category.assoc] using generic =≫ s))
    (specMap A.subtype) generic

/-- Reduction of a point of a proper scheme over a valuation subring. -/
def closurePlaceReduction : Spec (CommRingCat.of (ResidueField A)) ⟶ X :=
  specMap (residue A) ≫ (existsUnique_integral_at_closurePlace s A x).choose

variable {A} {F : Type} [Field F] [Algebra F T] {q : ℕ} {h : Gal(T/F)}

/-- One q-power residue endomorphism intertwines Frobenius and reduction
on every point of every proper scheme over a number ring. -/
theorem exists_residue_power_of_isFrob (hf : IsFrob A q h) :
    ∃ r : ResidueField A →+* ResidueField A, (∀ z, r z = z ^ q) ∧
      ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme}
        (p : Y ⟶ Spec (CommRingCat.of (𝓞 L))) [IsProper p] (y : Spec (CommRingCat.of T) ⟶ Y),
        closurePlaceReduction p A (specMap h.toRingHom ≫ y) =
          specMap r ≫ closurePlaceReduction p A y := by
  let f : A →+* A := (h.toRingHom.comp A.subtype).codRestrict A.toSubring fun x ↦
    (mem_decompGroup_iff.mp hf.mem_decompGroup x.val).2 x.property
  have onto : Function.Surjective f := fun x ↦
    ⟨⟨h.symm x.val, (mem_decompGroup_iff.mp hf.mem_decompGroup (h.symm x.val)).mp
      (by change h (h.symm x.val) ∈ A; simp)⟩, Subtype.ext (h.apply_symm_apply _)⟩
  let _ : IsLocalHom f := IsLocalHom.of_surjective f onto
  let r := ResidueField.map f
  refine ⟨r, ?_, fun {L} _ _ {Y} p _ y ↦ ?_⟩
  · refine (residue_surjective (R := A)).forall.mpr fun x ↦ ?_
    change residue A (f x) = residue A x ^ q
    rw [← map_pow]
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    exact (A.valuation_lt_one_iff _).2 (hf.valuation_sub_pow_lt_one (A.valuation_le_one x))
  · let v := (existsUnique_integral_at_closurePlace p A y).choose
    have hv : specMap A.subtype ≫ v = y :=
      (existsUnique_integral_at_closurePlace p A y).choose_spec.1
    have hfv : specMap A.subtype ≫ specMap f ≫ v = specMap h.toRingHom ≫ y := by
      rw [← hv, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      rfl
    have eq := (existsUnique_integral_at_closurePlace p A (specMap h.toRingHom ≫ y)).choose_spec.2 _
      hfv
    unfold closurePlaceReduction
    rw [← eq, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl

end New.Variety

import Mathlib

import Conjectures.CenterManuscripts.PlaceUniformizerInverse

open IsDedekindDomain

namespace FinitePoleCharts

/- Over an affine chart every proper valuation ring is accounted for by
   the integral closure. Its centre must lie in the support of x. -/
theorem overModel (A K : Type) [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {F : Type} [Field F] [Algebra K F] [FiniteDimensional K F]
    [Algebra A F] [IsScalarTower A K F] (x : F) :
    {W : ValuationSubring F | W ≠ ⊤ ∧ (∀ a : A, algebraMap A F a ∈ W) ∧ x ∉ W}.Finite := by
  let C := integralClosure A F
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain A K F C
  have : IsFractionRing C F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K F C
  apply ((HeightOneSpectrum.Support.finite C x).image
    (fun v => (v.valuation F).valuationSubring)).subset
  rintro W ⟨nt, incl, hx⟩
  have extIncl (a : C) : algebraMap C F a ∈ W := by
    let i : A →+* W := (algebraMap A F).codRestrict W incl
    let : Algebra A W := i.toAlgebra
    have : IsScalarTower A W F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hi : IsIntegral W a.val := IsIntegral.tower_top (R := A) a.property
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    change a.val ∈ W
    rw [← hy]
    exact y.property
  obtain ⟨v,hv⟩ := ModelPlace.center C W nt extIncl
  refine ⟨v, ?_, hv.symm⟩
  rw [hv, Valuation.mem_valuationSubring_iff] at hx
  exact lt_of_not_ge hx

theorem overBase (A L : Type) [CommRing A] [IsDedekindDomain A]
    [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L]
    {F : Type} [Field F] [Algebra L F] [FiniteDimensional L F] (x : F) :
    {W : ValuationSubring F | W ≠ ⊤ ∧ (∀ a : A, algebraMap L F (algebraMap A L a) ∈ W)
      ∧ x ∉ W}.Finite := by
  let : Algebra A F := ((algebraMap L F).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact overModel A L x

theorem chart (K L : Type) [Field K] [Field L] [CharZero L] [Algebra K L]
    {F : Type} [Field F] [Algebra L F] [FiniteDimensional L F]
    [Algebra K F] [IsScalarTower K L F]
    (b : L) (gen : IntermediateField.adjoin K ({b} : Set L) = ⊤) (x : F) :
    {W : ValuationSubring F | W ≠ ⊤ ∧ (∀ k : K, algebraMap K F k ∈ W) ∧
      algebraMap L F b ∈ W ∧ x ∉ W}.Finite := by
  let A := Algebra.adjoin K ({b} : Set L)
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := K) b).rangeRestrict_surjective
  have : IsFractionRing A L := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ IntermediateField.adjoin K ({b} : Set L) := by rw [gen]; trivial
    obtain ⟨s,hs,t,ht,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨s,hs⟩,⟨t,ht⟩,e⟩
  apply (overBase A L x).subset
  rintro W ⟨nt, hK, hb, hx⟩
  let R : Subalgebra K F := { W.toSubring with algebraMap_mem' := hK }
  have le : A ≤ R.comap (IsScalarTower.toAlgHom K L F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hb)
  exact ⟨nt, fun a => le a.property, hx⟩

end FinitePoleCharts

theorem Conjectures.CenterManuscripts.FieldPlaceFinitePoles : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F], ∀ x : F, {w : V K F | x ∉ w.1}.Finite) := by
  classical
  intro V K F _ _ _ _ _ _ _ x
  let w : V K F → ValuationSubring F := fun v => ⟨v.1.toSubring, v.2.2⟩
  have inj : Function.Injective w := by
    intro u v h
    apply Subtype.ext
    ext z
    change z ∈ w u ↔ z ∈ w v
    rw [h]
  let X := (RatFunc.X : RatFunc K)
  have gen : IntermediateField.adjoin K ({X} : Set (RatFunc K)) = ⊤ :=
    RatFunc.adjoin_X (K := K)
  have gen' : IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K)) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have h := (IntermediateField.adjoin K ({X⁻¹} : Set (RatFunc K))).inv_mem
      (IntermediateField.mem_adjoin_simple_self K X⁻¹)
    rwa [inv_inv] at h
  apply Set.Finite.of_finite_image (f := w) _ inj.injOn
  apply ((FinitePoleCharts.chart K _ X gen x).union
    (FinitePoleCharts.chart K _ X⁻¹ gen' x)).subset
  rintro _ ⟨v,hx,rfl⟩
  have nt : w v ≠ ⊤ := by
    intro h
    apply v.2.1
    apply top_unique
    intro y _
    change y ∈ w v
    rw [h]
    trivial
  rcases v.2.2 (algebraMap (RatFunc K) F X) with h | h
  · exact Or.inl ⟨nt, v.1.algebraMap_mem, h, hx⟩
  · exact Or.inr ⟨nt, v.1.algebraMap_mem, by rw [map_inv₀]; exact h, hx⟩

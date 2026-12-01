import Lib.ClassField.Places.InertiaFieldResidue
import New.Derivatives.Vacuum.PhysicalCMInertiaField

/-! # The strict local ring and the section counts on the physical generic fibre -/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory New New.Variety NumberField IsLocalRing
namespace ERH.CMReduction

/-- Count the rational torsion of the prescribed base change as division points of
the original group over the same field. -/
theorem card_baseChange_torsion {K L O : Type} [Field K] [Field L] [Algebra K L] [CommRing O]
    (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj O X] (m : ℕ) :
    Nat.card {x : 𝟙_ _ ⟶ (Over.pullback (specMap (algebraMap K L))).obj X // m • x = 0} =
      Nat.card (divisionPoints (O := O) X L m) := by
  let f := specMap (algebraMap K L)
  let Y := (Over.pullback f).obj X
  let e := (isGroupBaseChange_counit (O := O) (A := X) f).pointEquiv (T := 𝟙_ _)
  let i : Over.mk f ≅ (Over.map f).obj (𝟙_ (Over (Spec (.of L)))) := Over.isoMk (Iso.refl _) (by simp)
  let a : (𝟙_ _ ⟶ Y) ≃+ (Over.mk f ⟶ X) := e.toAddEquiv.trans {
    toFun := fun t ↦ i.hom ≫ t, invFun := fun t ↦ i.inv ≫ t,
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ comp_add .. }
  exact Nat.card_congr (a.toEquiv.subtypeEquiv fun x ↦ by
    change m • x = 0 ↔ (m : O) • a x = 0
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, map_eq_zero_iff _ a.injective])

/-- At the selected prolongation of every finite place one finite extension
has an inertia field whose strict Henselian DVR and actual generic group
satisfy the infinitely-many-large-torsion condition. -/
theorem physicalDivision_strictLocal_counts {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hA : IsPlaceOver A v)
    {ℓ : ℕ} (hℓ : 1 < ℓ) (unit : A.valuation (ℓ : Ω) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      let V := A.comap F.val.toRingHom
      let Y := (Over.pullback (specMap (algebraMap K F))).obj X
      IsDiscreteValuationRing V ∧ HenselianLocalRing V ∧ IsAlgClosed (ResidueField V) ∧
      IsFractionRing V F ∧
      {m : ℕ | (m : ResidueField V) ≠ 0 ∧
        Nat.card {x : 𝟙_ _ ⟶ Y // m • x = 0} = m ^ (2 * Fintype.card (InfinitePlace (P.E s)))}.Infinite := by
  obtain ⟨T,fin,count⟩ := physicalDivision_rational_inertiaField P s hp dim hA ℓ (by omega) unit
  have : NumberField T := NumberField.of_module_finite K T
  have : IsGalois K Ω := {}
  obtain ⟨w,hw⟩ := exists_isPlaceOver_of_val_ne_one T (x := (v.q : Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hA.valuation_q_lt_one.ne
  let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
  let V := A.comap F.val.toRingHom
  refine ⟨T,fin,hw.isDiscreteValuationRing_inertiaField,henselianLocalRing_inertiaField (K := T) A,
    hw.isAlgClosed_residue_inertiaField,inferInstance,?_⟩
  have inj : Function.Injective (fun n : ℕ ↦ ℓ ^ (n+1)) := fun _ _ eq ↦ by
    have := (pow_right_injective₀ (by omega : 0 < ℓ) hℓ.ne') eq
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro m ⟨n,rfl⟩
  refine ⟨?_,(card_baseChange_torsion (O := 𝓞 (P.E s)) (L := F) X _).trans (count n).2⟩
  change ((ℓ ^ (n+1) : ℕ) : ResidueField V) ≠ 0
  rw [Nat.cast_pow]
  apply pow_ne_zero
  intro hz
  rw [← map_natCast (residue V), residue_eq_zero_iff, V.valuation_lt_one_iff] at hz
  have small := comap_apply_lt_one_iff.mp hz
  change A.valuation (F.val ((ℓ : V) : F)) < 1 at small
  simp [unit] at small

end ERH.CMReduction

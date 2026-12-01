import Lib.Shimura.AbelianScheme.CMGeometricDivision

/-! # Rational division points over an inertia fixed field

A fixed scheme-valued division point descends as an actual morphism.
The coordinates in the finite kernel algebra land in the fixed field.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory New.ModelDescent
namespace New.Variety

variable {K L O : Type} [Field K] [Field L] [CharZero K] [Algebra K L] [CommRing O]
variable (X : Over (Spec (.of K))) [IsAbelianScheme X] [ModuleObj O X]

/-- Geometric points at a finite division level fixed after restriction to
a subgroup descend along the inclusion of its fixed field. -/
theorem division_fixedField {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom)
    (T : IntermediateField K L) (H : Subgroup Gal(L/T)) (m : ℕ) (hm : 0 < m)
    (x : divisionPoints (O := O) X L m) :
    (∀ σ ∈ H, divisionGalois X m (σ.restrictScalars K) x = x) ↔
      ∃ y, divisionMap X ((IntermediateField.fixedField H).restrictScalars K).val m y = x := by
  let F := (IntermediateField.fixedField H).restrictScalars K
  let j := F.val
  constructor
  · intro fixed
    obtain ⟨_,_⟩ := finiteEtale_nsmul_of_dimension dim (show (m : K) ≠ 0 by exact_mod_cast hm.ne')
    let f := m • 𝟙 X
    obtain ⟨S,i,ker⟩ := exists_finite_kernel_ring (f := f) (inferInstance : IsFinite f.left)
    have : IsClosedImmersion i.left := ker.isClosedImmersion
    have hx : (m : O) • x.1 = 0 := x.property
    obtain ⟨z,hz⟩ := ker.exists_comp_eq x.1 (by
      change x.1 ≫ (m • 𝟙 X) = 0
      rw [comp_nsmul, Category.comp_id, ← Nat.cast_smul_eq_nsmul O]
      exact hx)
    obtain ⟨a,ha⟩ := Spec.map_surjective z.left
    have hval (σ : Gal(L/T)) (hσ : σ ∈ H) : σ.toRingHom.comp a.hom = a.hom := by
      apply_fun (fun u ↦ specMap u) using fun _ _ h ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective h)
      change specMap (σ.toRingHom.comp a.hom) = specMap a.hom
      rw [← spMap_comp_eq (f := a.hom) (g := σ.toRingHom) rfl, show specMap a.hom = z.left from ha]
      apply (cancel_mono i.left).mp
      rw [Category.assoc, ← Over.comp_left, hz]
      exact congrArg (fun y : divisionPoints (O := O) X L m ↦ y.1.left) (fixed σ hσ)
    let b := a.hom.codRestrict F.toSubring fun r ↦ (IntermediateField.mem_fixedField_iff _ _).mpr
      (fun σ hσ ↦ RingHom.congr_fun (hval σ hσ) r)
    have zb : specMap j.toRingHom ≫ specMap b = z.left := (spMap_comp_eq (show j.toRingHom.comp b = a.hom from rfl)).trans ha
    let β := specMap j.toRingHom
    have : Flat β := Flat.SpecMap_iff.mpr (by
      change (algebraMap F L).Flat
      exact RingHom.flat_algebraMap_iff.mpr inferInstance)
    have : Surjective β := ⟨fun y ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
    have : Epi β := Flat.epi_of_flat_of_surjective _
    let t : Over.mk (specMap (algebraMap K F)) ⟶ specOver K S := Over.homMk (specMap b) (by
      apply (cancel_epi β).mp
      rw [← Category.assoc, show β ≫ specMap b = _ from zb, Over.w]
      exact (spMap_algHom_comp j).symm)
    have kill : (t ≫ i) ≫ f = 0 := by rw [Category.assoc, ker.comp_eq_zero, comp_zero]
    have hkill : (m : O) • (t ≫ i) = 0 := by simpa only [f, comp_nsmul, Category.comp_id, Nat.cast_smul_eq_nsmul] using kill
    refine ⟨⟨t ≫ i,hkill⟩, Subtype.ext (Over.OverMorphism.ext ?_)⟩
    change specMap j.toRingHom ≫ specMap b ≫ i.left = x.1.left
    rw [← Category.assoc, zb, ← Over.comp_left, hz]
  · rintro ⟨y,rfl⟩ σ hσ
    have eq : σ.toRingHom.comp j.toRingHom = j.toRingHom := RingHom.ext fun r ↦
      (IntermediateField.mem_fixedField_iff H _).mp r.property σ hσ
    apply Subtype.ext
    apply Over.OverMorphism.ext
    change specMap σ.toRingHom ≫ specMap j.toRingHom ≫ _ = _
    rw [← Category.assoc, spMap_comp_eq eq]
    rfl

end New.Variety

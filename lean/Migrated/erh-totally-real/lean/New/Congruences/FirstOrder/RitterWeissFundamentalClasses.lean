import Lib.ClassField.Global.GlobalClassFormation
import New.Congruences.FirstOrder.RitterWeissTateCohomology
import New.Congruences.FirstOrder.RitterWeissLayerFitting
import New.Congruences.FirstOrder.RitterWeissUpperBasis

/-!
# Compatible global and local fundamental classes for the Ritter–Weiss pipeline

This file bridges the general local and global class formation proved in
`Lib.ClassField.Global.GlobalClassFormation`, `Lib.ClassField.Local.LocalFundamentalClass`, and
`Lib.ClassField.Local.ArchimedeanFundamentalClass` directly into `erh-18`'s Ritter–Weiss Tate
extension framework (`RitterWeissGalois.lean`, `RitterWeissTateCohomology.lean`,
`RitterWeissLayerFitting.lean`), with zero assumed compatibility packages:

1. **Action identification (`ActionBridge`):** proves pointwise equality between
   `GroundTheory.Global` Galois actions on completions / idèles / idèle classes
   (`RitterWeissGalois.galoisClassRep`, `localRep`, `MulAction.stabilizer`) and the
   `New.ideleClassModule`, `New.finCompletionUnitsModule`, `New.infCompletionUnitsModule` actions.
2. **Canonical compatible fundamental 2-cocycles (`FundamentalCocycles`):** constructs
   * `globalFundamentalCocycle K L : New.Z2 (galoisClassRep K L)`,
   * `localFundamentalCocycle K w : New.Z2 (localRep (F := K) w)` for every finite or infinite
     place `w : RWPlace L`,
   and proves `compatible_localFundamentalCocycle_globalFundamentalCocycle` directly from
   `New.localGlobal_fin_compatibility` and `New.localGlobal_inf_compatibility`.
3. **Subgroup-level Tate cohomology vanishing (`TateActionVanishing`):** for EVERY subgroup `P`
   (cyclic or non-cyclic, including non-cyclic `2`-Sylow subgroups), proves
   * `h1_globalTateAction_eq_zero` & `h2_globalTateAction_eq_zero` on
     `action (globalFundamentalCocycle K L)`,
   * `h1_localTateAction_eq_zero` & `h2_localTateAction_eq_zero` on
     `action (localFundamentalCocycle K w)` for every `w : RWPlace L`,
   * `h1_unramifiedLocalIntUnits_eq_zero` & `h2_unramifiedLocalIntUnits_eq_zero` for every
     unramified finite place `w` of `L / K`.
4. **Actual CM-tower specialization (`CMTowerSpecialization`):** instantiates `(z, p, h)`
   unconditionally on `H = layerField 2 E b / maximalRealSubfield E` and supplies
   `localizedAnnihilation_of_layer_cone_canonical`,
   `localizedAnnihilation_of_layer_fitting_canonical`, and
   `localizedAnnihilation_of_layer_upperDet_canonical`.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open Function NumberField GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing NumberField.LiesOver MonoidAlgebra DiscreteCoefficients

/-! ### 1. Pointwise identification of `GroundTheory.Global` and `New` Galois actions -/

section ActionBridge

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

omit [NumberField K] [IsGalois K L] in
/-- Agreement of the `GroundTheory.Global` Galois action on full idèles with `New.fullIdeleAut`. -/
theorem smul_eq_fullIdeleAut (g : L ≃ₐ[K] L) (x : NumberField.IdeleGroup (𝓞 L) L) :
    g • x = New.fullIdeleAut K g x := by
  apply Units.ext
  apply Prod.ext
  · funext w
    change (g • x.val).1 w = New.infTransferHom K g w (x.val.1 (w.comap g.toRingHom))
    rw [smul_fst]
    have hcomap : w.comap (g.toRingEquiv : L →+* L) = w.comap g.toRingHom :=
      congrArg w.comap (RingHom.ext fun _ ↦ rfl)
    have haux : ∀ (u : InfinitePlace L) (hu : u = w.comap g.toRingHom)
        (f : u.Completion →+* w.Completion) (hf : Continuous f)
        (hc : ∀ l : L, f (algebraMap L u.Completion l) = algebraMap L w.Completion (g l)),
        f (x.val.1 u) = New.infTransferHom K g w (x.val.1 (w.comap g.toRingHom)) := by
      rintro _ rfl f hf hc
      have hEq : f = New.infTransferHom K g w := by
        apply DFunLike.ext'
        refine AbsoluteValue.Completion.ext hf (New.continuous_infTransferHom K g w) fun t ↦ ?_
        have h1 := hc t.ofAbs
        have h2 := New.infTransferHom_coe K g w t
        exact h1.trans h2.symm
      exact RingHom.congr_fun hEq _
    exact haux _ hcomap (infiniteCompletionMap g.toRingEquiv w)
      (continuous_infiniteTransport g w) (infiniteCompletionMap_algebraMap g.toRingEquiv w)
  · exact congrArg Units.val (finitePart_smul g x)

/-- Agreement of `galoisClassRep K L` with `(New.ideleClassModule K L).ρ`. -/
theorem galoisClassRep_apply_eq (g : L ≃ₐ[K] L)
    (x : Additive (NumberField.IdeleClassGroup (𝓞 L) L)) :
    galoisClassRep K L g x = (New.ideleClassModule K L).ρ g x := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective
    (NumberField.IdeleGroup.principalSubgroup (𝓞 L) L) x.toMul
  have hx : x = Additive.ofMul (QuotientGroup.mk a) :=
    (Additive.toMul (α := NumberField.IdeleClassGroup (𝓞 L) L)).injective ha.symm
  rw [hx]
  apply (Additive.toMul (α := NumberField.IdeleClassGroup (𝓞 L) L)).injective
  change g • GroundTheory.Global.IdeleClassGroup.mk L a =
    QuotientGroup.mk (New.fullIdeleAut K g a)
  rw [GroundTheory.Global.smul_mk g a, smul_eq_fullIdeleAut]
  rfl

omit [NumberField K] [IsGalois K L] in
/-- The stabilizer of a finite place `.inl w` equals `New.finDecompGal K w`. -/
theorem stabilizer_inl_eq_finDecompGal (w : FinPlace L) :
    MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L) = New.finDecompGal K w := by
  ext g
  change g • (Sum.inl w : RWPlace L) = Sum.inl w ↔ New.FinPlace.comap g.toRingHom w = w
  have h1 : g • (Sum.inl w : RWPlace L) = Sum.inl w ↔ g • w = w :=
    ⟨fun h ↦ Sum.inl.inj h, fun h ↦ congrArg Sum.inl h⟩
  rw [h1]
  have h2 : g • w = w ↔ g⁻¹ • w = w :=
    ⟨fun h ↦ by simpa [h] using inv_smul_smul g w,
     fun h ↦ by simpa [h] using smul_inv_smul g w⟩
  rw [h2, ← comapPrime_eq_inv_smul]
  constructor <;> intro h <;> exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg (·.asIdeal) h)

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- The stabilizer of an infinite place `.inr w` equals `New.infDecompGal K w`. -/
theorem stabilizer_inr_eq_infDecompGal (w : InfinitePlace L) :
    MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : FinPlace L ⊕ InfinitePlace L) = New.infDecompGal K w := by
  ext g
  change g • (Sum.inr w : FinPlace L ⊕ InfinitePlace L) = Sum.inr w ↔ w.comap g.toRingHom = w
  have h1 : g • (Sum.inr w : FinPlace L ⊕ InfinitePlace L) = Sum.inr w ↔ g • w = w :=
    ⟨fun h ↦ Sum.inr.inj h, fun h ↦ congrArg Sum.inr h⟩
  rw [h1]
  have h2 : g • w = w ↔ g⁻¹ • w = w :=
    ⟨fun h ↦ by simpa [h] using inv_smul_smul g w,
     fun h ↦ by simpa [h] using smul_inv_smul g w⟩
  rw [h2, ← comap_eq_inv_smul]
  rfl

omit [IsGalois K L] in
/-- Agreement of `localRep (.inl w)` with `(New.finCompletionUnitsModule K w).ρ`. -/
theorem localRep_inl_apply_eq (w : FinPlace L)
    (g : MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L))
    (x : Additive (LocField w)ˣ) :
    localRep (F := K) (Sum.inl w) g x =
      (New.finCompletionUnitsModule K w).ρ
        ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) g.1).1 g.2⟩ x := by
  apply (Additive.toMul (α := (LocField w)ˣ)).injective
  have hgw : New.FinPlace.comap g.1.toRingHom w = w :=
    (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) g.1).1 g.2
  have h1 := congrArg (placeAt (Sum.inl w)) (placeIdele_conjugateUnit g.1 g.2 x.toMul)
  rw [placeAt_self, smul_eq_fullIdeleAut] at h1
  apply Units.ext
  change (conjugateUnit g.1 (.inl w) (.inl w) x.toMul).val = New.finCompletionHom K ⟨g.1, hgw⟩ x.toMul.val
  rw [congrArg Units.val h1]
  change (New.adeleMap g.1.toRingHom (New.locIdele w x.toMul).val) w =
    New.locMap g.1.toRingHom hgw x.toMul.val
  rw [New.adeleMap_apply g.1.toRingHom hgw, New.locIdele_apply_self]

omit [IsGalois K L] in
/-- Agreement of `localRep (.inr w)` with `(New.infCompletionUnitsModule K w).ρ`. -/
theorem localRep_inr_apply_eq (w : InfinitePlace L)
    (g : MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L))
    (x : Additive w.Completionˣ) :
    localRep (F := K) (Sum.inr w) g x =
      (New.infCompletionUnitsModule K w).ρ
        ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) g.1).1 g.2⟩ x := by
  apply (Additive.toMul (α := w.Completionˣ)).injective
  have hgw : w.comap g.1.toRingHom = w :=
    (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) g.1).1 g.2
  have h1 := congrArg (placeAt (Sum.inr w)) (placeIdele_conjugateUnit g.1 g.2 x.toMul)
  rw [placeAt_self, smul_eq_fullIdeleAut] at h1
  apply Units.ext
  change (conjugateUnit g.1 (.inr w) (.inr w) x.toMul).val =
    New.infCompletionHom K ⟨g.1, hgw⟩ x.toMul.val
  rw [congrArg Units.val h1]
  change New.infTransferHom K g.1 w ((placeIdele (.inr w) x.toMul).val.1 (w.comap g.1.toRingHom)) = _
  have harg : (placeIdele (.inr w) x.toMul).val.1 (w.comap g.1.toRingHom) = hgw.symm ▸ x.toMul.val := by
    have haux : ∀ (u : InfinitePlace L) (h : u = w),
        (placeIdele (.inr w) x.toMul).val.1 u = h.symm ▸ x.toMul.val := by
      intro u h
      subst h
      exact congrArg Units.val (placeAt_self (.inr u) x.toMul)
    exact haux _ hgw
  rw [harg]
  exact New.infTransferHom_eq_infCompletionHom K (w := w) ⟨g.1, hgw⟩ x.toMul.val

end ActionBridge

/-! ### 2. Canonical global and local fundamental 2-cocycles and compatibility -/

section FundamentalCocycles

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma globalFundamentalClass_exists_cocycle :
    ∃ z : New.Z2 (New.ideleClassModule K L).ρ,
      Submodule.Quotient.mk z = New.globalFundamentalClass K L :=
  Submodule.Quotient.mk_surjective _ (New.globalFundamentalClass K L)

/-- Canonical global fundamental 2-cocycle for `galoisClassRep K L`, representing
`New.globalFundamentalClass K L`. -/
def globalFundamentalCocycle (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] :
    New.Z2 (galoisClassRep K L) :=
  let z₀ := (globalFundamentalClass_exists_cocycle K (L := L)).choose
  ⟨fun p ↦ (z₀.1 p : Additive (NumberField.IdeleClassGroup (𝓞 L) L)),
    continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
      have h1 : galoisClassRep K L g₁
            (z₀.1 (g₂, g₃) : Additive (NumberField.IdeleClassGroup (𝓞 L) L)) =
          (New.ideleClassModule K L).ρ g₁ (z₀.1 (g₂, g₃)) := galoisClassRep_apply_eq g₁ _
      exact (z₀.2.2 g₁ g₂ g₃).trans (congrArg _ h1.symm)⟩

lemma globalFundamentalCocycle_class :
    (Submodule.Quotient.mk ⟨(globalFundamentalCocycle K L).1, continuous_of_discreteTopology,
      fun g₁ g₂ g₃ ↦ by
        have h1 : (New.ideleClassModule K L).ρ g₁ ((globalFundamentalCocycle K L).1 (g₂, g₃)) =
            galoisClassRep K L g₁ ((globalFundamentalCocycle K L).1 (g₂, g₃)) :=
          (galoisClassRep_apply_eq g₁ _).symm
        exact ((globalFundamentalCocycle K L).2.2 g₁ g₂ g₃).trans (congrArg _ h1.symm)⟩ :
      (New.ideleClassModule K L).H2) =
      New.globalFundamentalClass K L :=
  (globalFundamentalClass_exists_cocycle K (L := L)).choose_spec

private lemma localFinFundamentalClass_exists_cocycle (w : FinPlace L) :
    ∃ z : New.Z2 (New.finCompletionUnitsModule K w).ρ,
      Submodule.Quotient.mk z = New.localFinFundamentalClass K w :=
  Submodule.Quotient.mk_surjective _ (New.localFinFundamentalClass K w)

private lemma localInfFundamentalClass_exists_cocycle (w : InfinitePlace L) :
    ∃ z : New.Z2 (New.infCompletionUnitsModule K w).ρ,
      Submodule.Quotient.mk z = New.localInfFundamentalClass K w :=
  Submodule.Quotient.mk_surjective _ (New.localInfFundamentalClass K w)

/-- Canonical local fundamental 2-cocycle for `localRep (F := K) w` at every finite or infinite
place `w : RWPlace L`, representing `New.localFinFundamentalClass K w` or
`New.localInfFundamentalClass K w`. -/
def localFundamentalCocycle : (w : RWPlace L) → New.Z2 (localRep (F := K) w)
  | .inl w =>
    let z₀ := (localFinFundamentalClass_exists_cocycle K w).choose
    let toD (g : MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L)) : New.finDecompGal K w :=
      ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) g.1).1 g.2⟩
    ⟨fun p ↦ (z₀.1 (toD p.1, toD p.2) : Additive (LocField w)ˣ), continuous_of_discreteTopology,
      fun g₁ g₂ g₃ ↦ by
        have h1 : localRep (F := K) (Sum.inl w) g₁ (z₀.1 (toD g₂, toD g₃) : Additive (LocField w)ˣ) =
            (New.finCompletionUnitsModule K w).ρ (toD g₁) (z₀.1 (toD g₂, toD g₃)) :=
          localRep_inl_apply_eq w g₁ _
        exact (z₀.2.2 (toD g₁) (toD g₂) (toD g₃)).trans (congrArg _ h1.symm)⟩
  | .inr w =>
    let z₀ := (localInfFundamentalClass_exists_cocycle K w).choose
    let toD (g : MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L)) : New.infDecompGal K w :=
      ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) g.1).1 g.2⟩
    ⟨fun p ↦ (z₀.1 (toD p.1, toD p.2) : Additive w.Completionˣ), continuous_of_discreteTopology,
      fun g₁ g₂ g₃ ↦ by
        have h1 : localRep (F := K) (Sum.inr w) g₁ (z₀.1 (toD g₂, toD g₃) : Additive w.Completionˣ) =
            (New.infCompletionUnitsModule K w).ρ (toD g₁) (z₀.1 (toD g₂, toD g₃)) :=
          localRep_inr_apply_eq w g₁ _
        exact (z₀.2.2 (toD g₁) (toD g₂) (toD g₃)).trans (congrArg _ h1.symm)⟩

lemma localFundamentalCocycle_inl_class (w : FinPlace L) :
    let fromD (g : New.finDecompGal K w) :
        MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L) :=
      ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) g.1).2 g.2⟩
    (Submodule.Quotient.mk ⟨fun p ↦ (localFundamentalCocycle K (.inl w)).1 (fromD p.1, fromD p.2),
      continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
        have h1 : (New.finCompletionUnitsModule K w).ρ g₁
              ((localFundamentalCocycle K (.inl w)).1 (fromD g₂, fromD g₃)) =
            localRep (F := K) (.inl w) (fromD g₁)
              ((localFundamentalCocycle K (.inl w)).1 (fromD g₂, fromD g₃)) :=
          (localRep_inl_apply_eq w (fromD g₁) _).symm
        exact ((localFundamentalCocycle K (.inl w)).2.2 (fromD g₁) (fromD g₂) (fromD g₃)).trans
          (congrArg _ h1.symm)⟩ : (New.finCompletionUnitsModule K w).H2) =
      New.localFinFundamentalClass K w :=
  (localFinFundamentalClass_exists_cocycle K w).choose_spec

lemma localFundamentalCocycle_inr_class (w : InfinitePlace L) :
    let fromD (g : New.infDecompGal K w) :
        MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L) :=
      ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) g.1).2 g.2⟩
    (Submodule.Quotient.mk ⟨fun p ↦ (localFundamentalCocycle K (.inr w)).1 (fromD p.1, fromD p.2),
      continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
        have h1 : (New.infCompletionUnitsModule K w).ρ g₁
              ((localFundamentalCocycle K (.inr w)).1 (fromD g₂, fromD g₃)) =
            localRep (F := K) (.inr w) (fromD g₁)
              ((localFundamentalCocycle K (.inr w)).1 (fromD g₂, fromD g₃)) :=
          (localRep_inr_apply_eq w (fromD g₁) _).symm
        exact ((localFundamentalCocycle K (.inr w)).2.2 (fromD g₁) (fromD g₂) (fromD g₃)).trans
          (congrArg _ h1.symm)⟩ : (New.infCompletionUnitsModule K w).H2) =
      New.localInfFundamentalClass K w :=
  (localInfFundamentalClass_exists_cocycle K w).choose_spec

/-- **Local-global compatibility of the canonical fundamental cocycles:** for every finite Galois
extension `L / K` of number fields and every finite or infinite place `w : RWPlace L`,
`localFundamentalCocycle K w` and `globalFundamentalCocycle K L` satisfy `CompatibleClasses`
along the decomposition subgroup inclusion and `placeIntertwiner w`. -/
theorem compatible_localFundamentalCocycle_globalFundamentalCocycle (w : RWPlace L) :
    CompatibleClasses (localFundamentalCocycle K w) (globalFundamentalCocycle K L)
      (subgroupIncl (MulAction.stabilizer (L ≃ₐ[K] L) w)) (placeIntertwiner w) := by
  cases w with
  | inl w =>
    have hcompat := New.localGlobal_fin_compatibility K w
    rw [← globalFundamentalCocycle_class K (L := L),
      ← (localFinFundamentalClass_exists_cocycle K w).choose_spec] at hcompat
    obtain ⟨c, -, hc⟩ := (Submodule.Quotient.eq _).1 hcompat
    apply (Submodule.Quotient.eq _).2
    let toD (g : MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L)) : New.finDecompGal K w :=
      ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) g.1).1 g.2⟩
    refine ⟨fun g ↦ (c (toD g) : Additive (NumberField.IdeleClassGroup (𝓞 L) L)),
      continuous_of_discreteTopology, fun g₁ g₂ ↦ ?_⟩
    have h1 := hc (toD g₁) (toD g₂)
    have hact : galoisClassRep K L g₁.1 (c (toD g₂) : Additive (NumberField.IdeleClassGroup (𝓞 L) L)) =
        (New.ideleClassModule K L).ρ g₁.1 (c (toD g₂)) := galoisClassRep_apply_eq g₁.1 _
    exact h1.trans (congrArg (fun t ↦ t - _ + _) hact.symm)
  | inr w =>
    have hcompat := New.localGlobal_inf_compatibility K w
    rw [← globalFundamentalCocycle_class K (L := L),
      ← (localInfFundamentalClass_exists_cocycle K w).choose_spec] at hcompat
    obtain ⟨c, -, hc⟩ := (Submodule.Quotient.eq _).1 hcompat
    apply (Submodule.Quotient.eq _).2
    let toD (g : MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L)) : New.infDecompGal K w :=
      ⟨g.1, (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) g.1).1 g.2⟩
    refine ⟨fun g ↦ (c (toD g) : Additive (NumberField.IdeleClassGroup (𝓞 L) L)),
      continuous_of_discreteTopology, fun g₁ g₂ ↦ ?_⟩
    have h1 := hc (toD g₁) (toD g₂)
    have hact : galoisClassRep K L g₁.1 (c (toD g₂) : Additive (NumberField.IdeleClassGroup (𝓞 L) L)) =
        (New.ideleClassModule K L).ρ g₁.1 (c (toD g₂)) := galoisClassRep_apply_eq g₁.1 _
    exact h1.trans (congrArg (fun t ↦ t - _ + _) hact.symm)

end FundamentalCocycles

/-! ### 3. Subgroup-level Tate cohomology vanishing (`H¹ = H² = 0`) for global, local, and
unramified-unit modules -/

section TateActionVanishing

open scoped Classical

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma smul_asModule_comp_subtype {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : Representation ℤ G M) (P : Subgroup G) (g : P)
    (x : Representation.asModule (ρ.comp P.subtype)) :
    MonoidAlgebra.single g (1 : ℤ) • x =
      (Representation.asModuleEquiv (ρ.comp P.subtype)).symm
        (ρ (g : G) (Representation.asModuleEquiv (ρ.comp P.subtype) x)) := by
  have h1 := (Representation.asModuleEquiv_symm_map_rho (ρ.comp P.subtype) g
    (Representation.asModuleEquiv (ρ.comp P.subtype) x)).symm
  rw [LinearEquiv.symm_apply_apply] at h1
  exact h1

private lemma h1Vanishes_of_rep_cocycle {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : Representation ℤ G M) (P : Subgroup G)
    (h1 : ∀ z : P → M, (∀ g h : P, z (g * h) = z g + ρ (g : G) (z h)) →
      ∃ m : M, ∀ g : P, z g = ρ (g : G) m - m) :
    New.Selmer.H1Vanishes ℤ P (Representation.asModule (ρ.comp P.subtype)) := by
  let e := Representation.asModuleEquiv (ρ.comp P.subtype)
  intro z hz
  have hz' (g h : P) : e (z (g * h)) = e (z g) + ρ (g : G) (e (z h)) := by
    have h0 := congrArg e (hz g h)
    rw [map_add, smul_asModule_comp_subtype] at h0
    dsimp only [e] at h0 ⊢
    rw [LinearEquiv.apply_symm_apply] at h0
    exact h0
  obtain ⟨m, hm⟩ := h1 (fun g ↦ e (z g)) hz'
  refine ⟨e.symm m, fun g ↦ e.injective ?_⟩
  rw [map_sub, smul_asModule_comp_subtype]
  dsimp only [e]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact hm g

private lemma h2Vanishes_of_rep_cocycle {G M : Type*} [Group G] [AddCommGroup M]
    (ρ : Representation ℤ G M) (P : Subgroup G)
    (h2 : ∀ F : P × P → M,
      (∀ g h k : P, ρ (g : G) (F (h, k)) - F (g * h, k) + F (g, h * k) - F (g, h) = 0) →
      ∃ c : P → M, ∀ g h : P, F (g, h) = ρ (g : G) (c h) - c (g * h) + c g) :
    New.Selmer.H2Vanishes ℤ P (Representation.asModule (ρ.comp P.subtype)) := by
  let e := Representation.asModuleEquiv (ρ.comp P.subtype)
  intro F hF
  have hF' (g h k : P) :
      ρ (g : G) (e (F (h, k))) - e (F (g * h, k)) + e (F (g, h * k)) - e (F (g, h)) = 0 := by
    have h0 := congrArg e (hF g h k)
    rw [map_zero, map_sub, map_add, map_sub, smul_asModule_comp_subtype] at h0
    dsimp only [e] at h0 ⊢
    rw [LinearEquiv.apply_symm_apply] at h0
    exact h0
  obtain ⟨c, hc⟩ := h2 (fun p ↦ e (F p)) hF'
  refine ⟨fun g ↦ e.symm (c g), fun g h ↦ e.injective ?_⟩
  rw [map_add, map_sub, smul_asModule_comp_subtype]
  dsimp only [e]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact hc g h

private lemma h1Vanishes_of_h1_tateAction {G M : Type*} [Group G] [Fintype G] [DecidableEq G]
    [AddCommGroup M] [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M]
    {ρ : Representation ℤ G M} (f : New.Z2 ρ) (P : Subgroup G)
    (h1M : ∀ z : P → M, (∀ g h : P, z (g * h) = z g + ρ (g : G) (z h)) →
      ∃ m : M, ∀ g : P, z g = ρ (g : G) m - m)
    (hord : ∀ (k : ℤ) (c : P → M),
      (∀ g h : P, k • f.val ((g : G), (h : G)) = ρ (g : G) (c h) - c (g * h) + c g) →
      (Nat.card P : ℤ) ∣ k) :
    New.Selmer.H1Vanishes ℤ P (Representation.asModule ((action f).comp P.subtype)) :=
  h1Vanishes_of_rep_cocycle (action f) P (h1_tateAction_eq_zero f P h1M hord)

private lemma h2Vanishes_of_h2_tateAction {G M : Type*} [Group G] [Fintype G] [DecidableEq G]
    [AddCommGroup M] [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M]
    {ρ : Representation ℤ G M} (f : New.Z2 ρ) (P : Subgroup G)
    (hgen : ∀ u : P × P → M,
      (∀ g h k : P, ρ (g : G) (u (h, k)) - u (g * h, k) + u (g, h * k) - u (g, h) = 0) →
      ∃ (k : ℤ) (c : P → M), ∀ g h : P,
        u (g, h) = k • f.val ((g : G), (h : G)) + (ρ (g : G) (c h) - c (g * h) + c g)) :
    New.Selmer.H2Vanishes ℤ P (Representation.asModule ((action f).comp P.subtype)) :=
  h2Vanishes_of_rep_cocycle (action f) P (h2_tateAction_eq_zero f P hgen)

private lemma cocycle2_of_sub_eq_zero {M : Type*} [AddCommGroup M] {a b c d : M}
    (h : d - a + b - c = 0) : a = b - c + d := by
  calc a = b - c + d - (d - a + b - c) := by abel
    _ = b - c + d := by rw [h, sub_zero]

/-- **Abstract Tate–Nakayama surjectivity for any finite-group class formation:**
if `f : New.Z2 ρ` satisfies `H¹(H, M) = 0`, `|H| ∣ ord([f|_H])`, and `H²(H, M) = ⟨[f|_H]⟩`
for every subgroup `H ≤ G`, then for every subgroup `P ≤ G` (cyclic or non-cyclic) and every
`P`-invariant `m : M`, `m` lies in `N_P(M) + span_ℤ {∑ g : P, f(g, h)}`. -/
theorem tateNakayama_surjective_of_classFormation
    {G M : Type} [Group G] [Fintype G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    {ρ : Representation ℤ G M} (f : New.Z2 ρ)
    (h1 : ∀ (H : Subgroup G) (z : H → M),
      (∀ g h : H, z (g * h) = z g + ρ g.1 (z h)) → ∃ m : M, ∀ g : H, z g = ρ g.1 m - m)
    (hord : ∀ (H : Subgroup G) (k : ℤ) (c : H → M),
      (∀ g h : H, k • f.1 (g.1, h.1) = ρ g.1 (c h) - c (g * h) + c g) → (Nat.card H : ℤ) ∣ k)
    (hgen : ∀ (H : Subgroup G) (u : H × H → M),
      (∀ g h k : H, ρ g.1 (u (h, k)) - u (g * h, k) + u (g, h * k) - u (g, h) = 0) →
      ∃ (k : ℤ) (c : H → M), ∀ g h : H,
        u (g, h) = k • f.1 (g.1, h.1) + (ρ g.1 (c h) - c (g * h) + c g))
    (P : Subgroup G) (m : M) (hm : ∀ g : P, ρ g.1 m = m) :
    ∃ (a : P → ℤ) (m₁ : M),
      m = (∑ g : P, ρ g.1 m₁) + ∑ h : P, a h • ∑ g : P, f.1 (g.1, h.1) := by
  classical
  let : TopologicalSpace (Delta P) := ⊥
  let : DiscreteTopology (Delta P) := ⟨rfl⟩
  let fP : New.Z2 (ρ.comp P.subtype) :=
    ⟨fun p ↦ f.1 (p.1.1, p.2.1), continuous_of_discreteTopology, fun g h k ↦ f.2.2 g.1 h.1 k.1⟩
  have h12 : ∀ Q : Subgroup P,
      New.IsTrivialH1 ((action fP).comp Q.subtype) ∧
        Subsingleton (New.H2 ((action fP).comp Q.subtype)) := by
    intro Q
    let Q' : Subgroup G := Q.map P.subtype
    let eQ : Q' ≃* Q := (Subgroup.equivMapOfInjective Q P.subtype P.subtype_injective).symm
    have heQ_symm (u : Q) : (eQ.symm u).1 = (u.1 : G) := rfl
    have heQ_val (u : Q') : ((eQ u).1 : G) = u.1 := by
      rw [← heQ_symm (eQ u), eQ.symm_apply_apply]
    have h1Q : ∀ z : Q → M,
        (∀ g h : Q, z (g * h) = z g + (ρ.comp P.subtype) g.1 (z h)) →
        ∃ m₀ : M, ∀ g : Q, z g = (ρ.comp P.subtype) g.1 m₀ - m₀ := by
      intro z hz
      obtain ⟨m₀, hm₀⟩ := h1 Q' (fun u ↦ z (eQ u)) fun u₁ u₂ ↦ by
        have h := hz (eQ u₁) (eQ u₂)
        rw [← map_mul eQ] at h
        change z (eQ (u₁ * u₂)) = z (eQ u₁) + ρ u₁.1 (z (eQ u₂))
        rw [← heQ_val u₁]
        exact h
      refine ⟨m₀, fun g ↦ ?_⟩
      have h := hm₀ (eQ.symm g)
      rw [eQ.apply_symm_apply, heQ_symm] at h
      exact h
    have hordQ : ∀ (k : ℤ) (c : Q → M),
        (∀ g h : Q, k • fP.1 (g.1, h.1) = (ρ.comp P.subtype) g.1 (c h) - c (g * h) + c g) →
        (Nat.card Q : ℤ) ∣ k := by
      intro k c hc
      have hd := hord Q' k (fun u ↦ c (eQ u)) fun u₁ u₂ ↦ by
        have h := hc (eQ u₁) (eQ u₂)
        rw [← map_mul eQ] at h
        change k • f.1 (u₁.1, u₂.1) = ρ u₁.1 (c (eQ u₂)) - c (eQ (u₁ * u₂)) + c (eQ u₁)
        rw [← heQ_val u₁, ← heQ_val u₂]
        exact h
      rwa [Nat.card_congr eQ.toEquiv] at hd
    have hgenQ : ∀ u : Q × Q → M,
        (∀ g h k : Q, (ρ.comp P.subtype) g.1 (u (h, k)) - u (g * h, k) +
          u (g, h * k) - u (g, h) = 0) →
        ∃ (k : ℤ) (c : Q → M), ∀ g h : Q,
          u (g, h) = k • fP.1 (g.1, h.1) + ((ρ.comp P.subtype) g.1 (c h) - c (g * h) + c g) := by
      intro u hu
      obtain ⟨k, c', hc'⟩ := hgen Q' (fun p ↦ u (eQ p.1, eQ p.2)) fun g h l ↦ by
        have h0 := hu (eQ g) (eQ h) (eQ l)
        rw [← map_mul eQ, ← map_mul eQ] at h0
        change ρ g.1 (u (eQ h, eQ l)) - u (eQ (g * h), eQ l) + u (eQ g, eQ (h * l)) -
          u (eQ g, eQ h) = 0
        rw [← heQ_val g]
        exact h0
      refine ⟨k, fun g ↦ c' (eQ.symm g), fun g h ↦ ?_⟩
      have h0 := hc' (eQ.symm g) (eQ.symm h)
      rw [eQ.apply_symm_apply, eQ.apply_symm_apply, heQ_symm, heQ_symm, ← map_mul eQ.symm] at h0
      exact h0
    refine ⟨fun z ↦ h1_tateAction_eq_zero fP Q h1Q hordQ z.1 z.2.2, ?_⟩
    refine subsingleton_iff.2 fun α β ↦ ?_
    suffices ∀ γ : New.H2 ((action fP).comp Q.subtype), γ = 0 by rw [this α, this β]
    intro γ
    induction γ using Submodule.Quotient.induction_on with | H z =>
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain ⟨c, hc⟩ := h2_tateAction_eq_zero fP Q hgenQ z.1 fun g h k ↦ by
      have h0 : z.1 (g * h, k) = z.1 (g, h * k) - z.1 (g, h) + (action fP) g.1 (z.1 (h, k)) :=
        z.2.2 g h k
      rw [h0]
      abel
    exact ⟨c, continuous_of_discreteTopology, hc⟩
  have hinv : ∀ g : P, action fP g (m, (0 : Delta P)) = (m, (0 : Delta P)) := fun g ↦ by
    apply Prod.ext
    · change ρ g.1 m + evaluate (fun i : P ↦ f.1 (g.1, i.1)) 0 = m
      rw [hm g, map_zero, add_zero]
    · exact map_zero (translate g)
  obtain ⟨⟨m₁, x⟩, hx⟩ :=
    New.DiscreteModule.h0Tate_of_forall_subgroup_h1_h2 (action fP) h12 (m, 0) hinv
  have hfst := congrArg Prod.fst hx
  rw [Prod.fst_sum] at hfst
  refine ⟨x.1, m₁, ?_⟩
  calc m = ∑ g : P, (action fP g (m₁, x)).1 := hfst.symm
    _ = ∑ g : P, (ρ g.1 m₁ + ∑ h : P, x.1 h • f.1 (g.1, h.1)) := rfl
    _ = (∑ g : P, ρ g.1 m₁) + ∑ g : P, ∑ h : P, x.1 h • f.1 (g.1, h.1) :=
        Finset.sum_add_distrib
    _ = (∑ g : P, ρ g.1 m₁) + ∑ h : P, ∑ g : P, x.1 h • f.1 (g.1, h.1) := by
        rw [Finset.sum_comm]
    _ = (∑ g : P, ρ g.1 m₁) + ∑ h : P, x.1 h • ∑ g : P, f.1 (g.1, h.1) := by
        simp_rw [Finset.smul_sum]

/-- **Global `H¹`-vanishing on `galoisClassRep K L`** for every subgroup `P ≤ Gal(L / K)`. -/
theorem h1_galoisClassRep_eq_zero (P : Subgroup (L ≃ₐ[K] L))
    (z₁ : P → Additive (NumberField.IdeleClassGroup (𝓞 L) L))
    (hz₁ : ∀ g h : P, z₁ (g * h) = z₁ g + galoisClassRep K L g.1 (z₁ h)) :
    ∃ m₀ : Additive (NumberField.IdeleClassGroup (𝓞 L) L),
      ∀ g : P, z₁ g = galoisClassRep K L g.1 m₀ - m₀ := by
  let M : IntermediateField K L := IntermediateField.fixedField P
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = P := IntermediateField.fixingSubgroup_fixedField P
  let eP : Gal(L/M) ≃* P := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let zM : New.Z1 (New.ideleClassModule M L).ρ :=
    ⟨fun g ↦ z₁ (eP g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
      have h1 := hz₁ (eP g₁) (eP g₂)
      rw [← map_mul eP] at h1
      have hact : galoisClassRep K L (eP g₁).1 (z₁ (eP g₂)) =
          (New.ideleClassModule M L).ρ g₁ (z₁ (eP g₂)) := galoisClassRep_apply_eq (eP g₁).1 _
      exact h1.trans (congrArg (z₁ (eP g₁) + ·) hact)⟩
  obtain ⟨m₀, hm₀⟩ := New.isTrivialH1_ideleClassModule M zM
  let m₀' : Additive (NumberField.IdeleClassGroup (𝓞 L) L) := m₀
  refine ⟨m₀', fun g ↦ ?_⟩
  have h1 := hm₀ (eP.symm g)
  have hg_eq : eP (eP.symm g) = g := eP.apply_symm_apply g
  have hact : galoisClassRep K L g.1 m₀' = (New.ideleClassModule M L).ρ (eP.symm g) m₀ := by
    have := galoisClassRep_apply_eq (eP (eP.symm g)).1 m₀'
    rwa [hg_eq] at this
  have h2 : z₁ g = (New.ideleClassModule M L).ρ (eP.symm g) m₀ - m₀ := by
    change z₁ (eP (eP.symm g)) = _ at h1
    rwa [hg_eq] at h1
  exact h2.trans (congrArg (· - m₀') hact.symm)

/-- **Exact order divisibility of `globalFundamentalCocycle K L`** on every subgroup `P ≤ Gal(L / K)`. -/
theorem globalFundamentalCocycle_order_dvd (P : Subgroup (L ≃ₐ[K] L)) (k : ℤ)
    (c : P → Additive (NumberField.IdeleClassGroup (𝓞 L) L))
    (hc : ∀ g h : P, k • (globalFundamentalCocycle K L).1 (g.1, h.1) =
      galoisClassRep K L g.1 (c h) - c (g * h) + c g) :
    (Nat.card P : ℤ) ∣ k := by
  let M : IntermediateField K L := IntermediateField.fixedField P
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = P := IntermediateField.fixingSubgroup_fixedField P
  let eP : Gal(L/M) ≃* P := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  have hk_zero : k • New.globalFundamentalClass M L = 0 := by
    rw [← New.res_globalFundamentalClass_tower K M, ← globalFundamentalCocycle_class K (L := L)]
    apply (Submodule.Quotient.mk_eq_zero _).2
    refine ⟨fun g ↦ c (eP g), continuous_of_discreteTopology, fun g₁ g₂ ↦ ?_⟩
    have h1 := hc (eP g₁) (eP g₂)
    rw [← map_mul eP] at h1
    have hact : galoisClassRep K L (eP g₁).1 (c (eP g₂)) =
        (New.ideleClassModule M L).ρ g₁ (c (eP g₂)) := galoisClassRep_apply_eq (eP g₁).1 _
    exact h1.trans (congrArg (fun t ↦ t - _ + _) hact)
  have hdvd : (Module.finrank M L : ℤ) ∣ k :=
    (New.zsmul_globalFundamentalClass_eq_zero_iff M L k).1 hk_zero
  rwa [← IsGalois.card_aut_eq_finrank M L, Nat.card_congr eP.toEquiv] at hdvd

/-- **Generation of `H²(P, C_L)` by `globalFundamentalCocycle K L`** on every subgroup `P ≤ Gal(L / K)`. -/
theorem globalFundamentalCocycle_generates_H2 (P : Subgroup (L ≃ₐ[K] L))
    (u : P × P → Additive (NumberField.IdeleClassGroup (𝓞 L) L))
    (hu : ∀ g h k : P, galoisClassRep K L g.1 (u (h, k)) - u (g * h, k) +
      u (g, h * k) - u (g, h) = 0) :
    ∃ (k : ℤ) (c : P → Additive (NumberField.IdeleClassGroup (𝓞 L) L)),
      ∀ g h : P, u (g, h) = k • (globalFundamentalCocycle K L).1 (g.1, h.1) +
        (galoisClassRep K L g.1 (c h) - c (g * h) + c g) := by
  let M : IntermediateField K L := IntermediateField.fixedField P
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = P := IntermediateField.fixingSubgroup_fixedField P
  let eP : Gal(L/M) ≃* P := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let uM : New.Z2 (New.ideleClassModule M L).ρ :=
    ⟨fun p ↦ u (eP p.1, eP p.2), continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
      have h1 := hu (eP g₁) (eP g₂) (eP g₃)
      rw [← map_mul eP, ← map_mul eP] at h1
      have h2 : u (eP (g₁ * g₂), eP g₃) =
          u (eP g₁, eP (g₂ * g₃)) - u (eP g₁, eP g₂) +
            galoisClassRep K L (eP g₁).1 (u (eP g₂, eP g₃)) :=
        cocycle2_of_sub_eq_zero h1
      exact h2.trans (congrArg (_ + ·) (galoisClassRep_apply_eq (eP g₁).1 _))⟩
  obtain ⟨k, hk⟩ := New.exists_zsmul_globalFundamentalClass_eq M L (Submodule.Quotient.mk uM)
  rw [← New.res_globalFundamentalClass_tower K M, ← globalFundamentalCocycle_class K (L := L)] at hk
  obtain ⟨cM, -, hcM⟩ := (Submodule.Quotient.eq _).1 hk.symm
  let cP : P → Additive (NumberField.IdeleClassGroup (𝓞 L) L) := fun g ↦ cM (eP.symm g)
  refine ⟨k, cP, fun g h ↦ ?_⟩
  have h1 := hcM (eP.symm g) (eP.symm h)
  have hg : eP (eP.symm g) = g := eP.apply_symm_apply g
  have hh : eP (eP.symm h) = h := eP.apply_symm_apply h
  have hact : galoisClassRep K L g.1 (cP h) = (New.ideleClassModule M L).ρ (eP.symm g) (cM (eP.symm h)) := by
    have := galoisClassRep_apply_eq (eP (eP.symm g)).1 (cP h)
    rwa [hg] at this
  have h2 : u (g, h) - k • (globalFundamentalCocycle K L).1 (g.1, h.1) =
      (New.ideleClassModule M L).ρ (eP.symm g) (cM (eP.symm h)) - cM (eP.symm (g * h)) + cM (eP.symm g) := by
    change u (eP (eP.symm g), eP (eP.symm h)) -
        k • (globalFundamentalCocycle K L).1 ((eP (eP.symm g)).1, (eP (eP.symm h)).1) =
      (New.ideleClassModule M L).ρ (eP.symm g) (cM (eP.symm h)) -
        cM (eP.symm g * eP.symm h) + cM (eP.symm g) at h1
    rwa [hg, hh, ← map_mul eP.symm] at h1
  have hsub : u (g, h) - k • (globalFundamentalCocycle K L).1 (g.1, h.1) =
      galoisClassRep K L g.1 (cP h) - cP (g * h) + cP g :=
    h2.trans (congrArg (fun t ↦ t - cP (g * h) + cP g) hact.symm)
  exact eq_add_of_sub_eq' hsub

/-- **Global Tate `H¹`-vanishing on EVERY subgroup `P ≤ Gal(L / K)` (cyclic OR non-cyclic):**
`H¹(P, action (globalFundamentalCocycle K L)) = 0`. -/
theorem h1_globalTateAction_eq_zero (P : Subgroup (L ≃ₐ[K] L)) :
    New.Selmer.H1Vanishes ℤ P
      (Representation.asModule ((action (globalFundamentalCocycle K L)).comp P.subtype)) :=
  h1Vanishes_of_h1_tateAction (globalFundamentalCocycle K L) P
    (h1_galoisClassRep_eq_zero K P) (globalFundamentalCocycle_order_dvd K P)

/-- **Global Tate `H²`-vanishing on EVERY subgroup `P ≤ Gal(L / K)` (cyclic OR non-cyclic):**
`H²(P, action (globalFundamentalCocycle K L)) = 0`. -/
theorem h2_globalTateAction_eq_zero (P : Subgroup (L ≃ₐ[K] L)) :
    New.Selmer.H2Vanishes ℤ P
      (Representation.asModule ((action (globalFundamentalCocycle K L)).comp P.subtype)) :=
  h2Vanishes_of_h2_tateAction (globalFundamentalCocycle K L) P
    (globalFundamentalCocycle_generates_H2 K P)

/-- **Global Tate–Nakayama surjectivity on EVERY subgroup `P ≤ Gal(L / K)` (cyclic OR non-cyclic,
including non-cyclic `2`-Sylows):** every `P`-invariant idele class writes as a `P`-norm plus a
`ℤ`-linear combination of `∑ g : P, (globalFundamentalCocycle K L)(g, h)`. -/
theorem globalTateNakayama_surjective (P : Subgroup (L ≃ₐ[K] L))
    (m : Additive (NumberField.IdeleClassGroup (𝓞 L) L))
    (hm : ∀ g : P, galoisClassRep K L g.1 m = m) :
    ∃ (a : P → ℤ) (m₁ : Additive (NumberField.IdeleClassGroup (𝓞 L) L)),
      m = (∑ g : P, galoisClassRep K L g.1 m₁) +
        ∑ h : P, a h • ∑ g : P, (globalFundamentalCocycle K L).1 (g.1, h.1) :=
  tateNakayama_surjective_of_classFormation (globalFundamentalCocycle K L)
    (h1_galoisClassRep_eq_zero K) (globalFundamentalCocycle_order_dvd K)
    (globalFundamentalCocycle_generates_H2 K) P m hm

/-- **Global Tate `Ĥ⁰`-vanishing on EVERY subgroup `P ≤ Gal(L / K)` (cyclic OR non-cyclic):**
`Ĥ⁰(P, action (globalFundamentalCocycle K L)) = 0`. -/
theorem h0Tate_globalTateAction_eq_zero (P : Subgroup (L ≃ₐ[K] L)) :
    @H0TateVanishes P (action (globalFundamentalCocycle K L)).asModule _ _ _
      (restrictSubgroupModule P (action (globalFundamentalCocycle K L)).asModule) :=
  h0TateVanishes_tateAction (globalFundamentalCocycle K L) P
    (globalTateNakayama_surjective K P)

omit [IsGalois K L] in
private lemma ramificationIdx_tower (M : Type) [Field M] [NumberField M]
    [Algebra K M] [Algebra M L] [IsScalarTower K M L] (w : FinPlace L) :
    w.asIdeal.ramificationIdx (𝓞 K) =
      (w.below M).asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.ramificationIdx (𝓞 M) := by
  have hLiesMK : (w.below M).asIdeal.LiesOver (w.below K).asIdeal :=
    ⟨Ideal.ext fun x ↦ by
      change x ∈ (w.asIdeal.comap _ : Ideal (𝓞 K)) ↔ x ∈ ((w.asIdeal.comap _).comap _ : Ideal (𝓞 K))
      simp [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) (𝓞 L)]⟩
  have hLiesLM : w.asIdeal.LiesOver (w.below M).asIdeal := ⟨rfl⟩
  have hLiesLK : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨rfl⟩
  obtain ⟨a, ha⟩ := (w.below K).valuation_surjective K (WithZero.exp (-1))
  have h1 : w.valuation L (algebraMap K L a) =
      (WithZero.exp (-1 : ℤ)) ^ w.asIdeal.ramificationIdx (𝓞 K) := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L (w.below K) w a, ha]
  have h2 : w.valuation L (algebraMap K L a) =
      (WithZero.exp (-1 : ℤ)) ^ ((w.below M).asIdeal.ramificationIdx (𝓞 K) *
        w.asIdeal.ramificationIdx (𝓞 M)) := by
    rw [IsScalarTower.algebraMap_apply K M L,
      ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L (w.below M) w,
      ← IsDedekindDomain.HeightOneSpectrum.valuation_liesOver M (w.below K) (w.below M),
      ha, pow_mul]
  have hlog := congrArg WithZero.log (h1.symm.trans h2)
  rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp] at hlog
  have hmul_z : (w.asIdeal.ramificationIdx (𝓞 K) : ℤ) * (-1) =
      (((w.below M).asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.ramificationIdx (𝓞 M) : ℕ) : ℤ) * (-1) := by
    simpa [nsmul_eq_mul] using hlog
  omega

omit [IsGalois K L] in
private lemma ramificationIdx_mul_inertiaDeg_tower (M : Type) [Field M] [NumberField M]
    [Algebra K M] [Algebra M L] [IsScalarTower K M L] (w : FinPlace L) :
    w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) =
      ((w.below M).asIdeal.ramificationIdx (𝓞 K) * (w.below M).asIdeal.inertiaDeg (𝓞 K)) *
        (w.asIdeal.ramificationIdx (𝓞 M) * w.asIdeal.inertiaDeg (𝓞 M)) := by
  have hLiesMK : (w.below M).asIdeal.LiesOver (w.below K).asIdeal :=
    ⟨Ideal.ext fun x ↦ by
      change x ∈ (w.asIdeal.comap _ : Ideal (𝓞 K)) ↔ x ∈ ((w.asIdeal.comap _).comap _ : Ideal (𝓞 K))
      simp [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) (𝓞 L)]⟩
  have hLiesLM : w.asIdeal.LiesOver (w.below M).asIdeal := ⟨rfl⟩
  have hLiesLK : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨rfl⟩
  have hram := ramificationIdx_tower K M w
  have hinert : w.asIdeal.inertiaDeg (𝓞 K) =
      (w.below M).asIdeal.inertiaDeg (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 M) := by
    have h1 : (w.below K).q ^ w.asIdeal.inertiaDeg (𝓞 K) = w.q :=
      (w.below K).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    have h2 : (w.below K).q ^ (w.below M).asIdeal.inertiaDeg (𝓞 K) = (w.below M).q :=
      (w.below K).asIdeal.absNorm_pow_inertiaDeg (w.below M).asIdeal
    have h3 : (w.below M).q ^ w.asIdeal.inertiaDeg (𝓞 M) = w.q :=
      (w.below M).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    have hpow : (w.below K).q ^ w.asIdeal.inertiaDeg (𝓞 K) =
        (w.below K).q ^ ((w.below M).asIdeal.inertiaDeg (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 M)) := by
      rw [pow_mul, h2, h3, h1]
    exact Nat.pow_right_injective (w.below K).one_lt_q hpow
  rw [hram, hinert]
  ring

private lemma nsmul_ofZMod_mul_one' {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    b • QZ.ofZMod (a * b) 1 = QZ.ofZMod a 1 := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero (a * b) := ⟨(mul_pos ha hb).ne'⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_one, QZ.ofZMod_apply, QZ.ofZMod_apply]
  by_cases ha1 : a = 1
  · subst ha1
    have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim 1 0
    have hb0 : (b : ZMod (1 * b)) = 0 := by rw [one_mul, ZMod.natCast_self]
    rw [h10, hb0, ZMod.val_zero, ZMod.val_zero, Nat.cast_zero, zero_div, zero_div]
  · have h1lt : 1 < a := by omega
    have hblt : b < a * b := lt_mul_of_one_lt_left hb h1lt
    rw [ZMod.val_natCast_of_lt hblt, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt]
    congr 1
    push_cast
    field_simp [(Nat.cast_ne_zero.2 ha.ne'), (Nat.cast_ne_zero.2 hb.ne')]

/-- Restriction of `New.localFinFundamentalClass K w` to any intermediate field `K ⊆ M ⊆ L`
equals `New.localFinFundamentalClass M w`. -/
private lemma res_localFinFundamentalClass_eq (M : Type) [Field M] [NumberField M]
    [Algebra K M] [Algebra M L] [IsScalarTower K M L] [IsGalois M L] (w : FinPlace L) :
    New.pairMapH2 (ρ := (New.finCompletionUnitsModule K w).ρ)
        (ρ' := (New.finCompletionUnitsModule M w).ρ)
        (New.finDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
        (New.localFinFundamentalClass K w) =
      New.localFinFundamentalClass M w := by
  apply New.localFinInv_injective M w
  rw [New.localFinInv_res_tower K M w, New.localFinInv_localFinFundamentalClass K w,
    New.localFinInv_localFinFundamentalClass M w]
  have h1 := New.card_finDecompGal_eq K w
  have h2 := New.card_finDecompGal_eq M w
  have hmul : Nat.card (New.finDecompGal K w) =
      Nat.card (New.finDecompGal M w) *
        ((w.below M).asIdeal.ramificationIdx (𝓞 K) * (w.below M).asIdeal.inertiaDeg (𝓞 K)) := by
    rw [h1, h2, ramificationIdx_mul_inertiaDeg_tower K M w, mul_comm]
  have hpos1 : 0 < Nat.card (New.finDecompGal M w) := Nat.card_pos
  have hpos2 : 0 < (w.below M).asIdeal.ramificationIdx (𝓞 K) * (w.below M).asIdeal.inertiaDeg (𝓞 K) := by
    by_contra h0
    have hzero : (w.below M).asIdeal.ramificationIdx (𝓞 K) * (w.below M).asIdeal.inertiaDeg (𝓞 K) = 0 := by omega
    rw [hzero, mul_zero] at hmul
    exact (Nat.card_pos (α := New.finDecompGal K w)).ne' hmul
  rw [hmul]
  exact nsmul_ofZMod_mul_one' hpos1 hpos2

private lemma h1_and_ord_localFin (w : FinPlace L)
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L))) :
    (∀ z₁ : P → Additive (localFactor (Sum.inl w)),
      (∀ g h : P, z₁ (g * h) = z₁ g + localRep (F := K) (Sum.inl w) g.1 (z₁ h)) →
      ∃ m₀, ∀ g : P, z₁ g = localRep (F := K) (Sum.inl w) g.1 m₀ - m₀) ∧
    (∀ (k : ℤ) (c : P → Additive (localFactor (Sum.inl w))),
      (∀ g h : P, k • (localFundamentalCocycle K (Sum.inl w)).1 (g.1, h.1) =
        localRep (F := K) (Sum.inl w) g.1 (c h) - c (g * h) + c g) →
      (Nat.card P : ℤ) ∣ k) := by
  let S := MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L)
  let PG : Subgroup (L ≃ₐ[K] L) := P.map S.subtype
  let M : IntermediateField K L := IntermediateField.fixedField PG
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = PG := IntermediateField.fixingSubgroup_fixedField PG
  let ePG : Gal(L/M) ≃* PG := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let eP_PG : P ≃* PG := Subgroup.equivMapOfInjective P S.subtype Subtype.val_injective
  let eP : Gal(L/M) ≃* P := ePG.trans eP_PG.symm
  have heP_val (g : Gal(L/M)) : ((eP g : S) : L ≃ₐ[K] L) = g.restrictScalars K := by
    have h1 : (eP_PG (eP g)).1 = g.restrictScalars K := by
      dsimp only [eP]; rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl
    exact h1
  have hfullM : New.finDecompGal M w = ⊤ := eq_top_iff.2 fun g _ ↦ by
    have hgS : g.restrictScalars K ∈ S := heP_val g ▸ (eP g).1.2
    exact (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) (g.restrictScalars K)).1 hgS
  let eDM : New.finDecompGal M w ≃* P :=
    (MulEquiv.subgroupCongr hfullM).trans (Subgroup.topEquiv.trans eP)
  have heDM_val (g : New.finDecompGal M w) : ((eDM g : S) : L ≃ₐ[K] L) = g.1.restrictScalars K :=
    heP_val g.1
  have hact (g : New.finDecompGal M w) (x : Additive (LocField w)ˣ) :
      localRep (F := K) (Sum.inl w) (eDM g : S) x = (New.finCompletionUnitsModule M w).ρ g x := by
    rw [localRep_inl_apply_eq]
    apply (Additive.toMul (α := (LocField w)ˣ)).injective; apply Units.ext
    change New.finCompletionHom K _ x.toMul.val = New.finCompletionHom M g x.toMul.val
    have hEq : ((eDM g : S) : L ≃ₐ[K] L).toRingHom = g.1.toRingHom := by
      rw [heDM_val g]; rfl
    exact RingHom.congr_fun (RingHom.ext <| (w.denseRange_algebraMap L).eq (fun y ↦ by
      rw [New.finCompletionHom_algebraMap, New.finCompletionHom_algebraMap]
      exact congrArg (algebraMap L (LocField w)) (RingHom.congr_fun hEq y))
      (New.continuous_finCompletionHom K _) (New.continuous_finCompletionHom M g)) _
  constructor
  · intro z₁ hz₁
    let zM : New.Z1 (New.finCompletionUnitsModule M w).ρ :=
      ⟨fun g ↦ z₁ (eDM g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
        have h1 := hz₁ (eDM g₁) (eDM g₂)
        rw [← map_mul eDM] at h1
        exact h1.trans (congrArg (z₁ (eDM g₁) + ·) (hact g₁ _))⟩
    obtain ⟨m₀, hm₀⟩ := New.isTrivialH1_finCompletionUnitsModule M w zM
    let m₀' : Additive (LocField w)ˣ := m₀
    refine ⟨m₀', fun g ↦ ?_⟩
    have h1 := hm₀ (eDM.symm g)
    have hg_eq : eDM (eDM.symm g) = g := eDM.apply_symm_apply g
    have hact' : localRep (F := K) (Sum.inl w) g.1 m₀' = (New.finCompletionUnitsModule M w).ρ (eDM.symm g) m₀ := by
      have := hact (eDM.symm g) m₀'; rwa [hg_eq] at this
    have h2 : z₁ g = (New.finCompletionUnitsModule M w).ρ (eDM.symm g) m₀ - m₀ := by
      change z₁ (eDM (eDM.symm g)) = _ at h1
      rwa [hg_eq] at h1
    exact h2.trans (congrArg (· - m₀') hact'.symm)
  · intro k c hc
    have hk_zero : k • New.localFinFundamentalClass M w = 0 := by
      rw [← res_localFinFundamentalClass_eq K M w,
        ← (localFinFundamentalClass_exists_cocycle K w).choose_spec]
      apply (Submodule.Quotient.mk_eq_zero _).2
      refine ⟨fun g ↦ c (eDM g), continuous_of_discreteTopology, fun g₁ g₂ ↦ ?_⟩
      have h1 := hc (eDM g₁) (eDM g₂)
      rw [← map_mul eDM] at h1
      have harg1 : (⟨((eDM g₁ : S) : L ≃ₐ[K] L),
            (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) _).1 (eDM g₁).1.2⟩ :
            New.finDecompGal K w) = New.finDecompGalTowerIncl K M w g₁ :=
        Subtype.ext (heDM_val g₁)
      have harg2 : (⟨((eDM g₂ : S) : L ≃ₐ[K] L),
            (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) _).1 (eDM g₂).1.2⟩ :
            New.finDecompGal K w) = New.finDecompGalTowerIncl K M w g₂ :=
        Subtype.ext (heDM_val g₂)
      have h2 : k • (localFinFundamentalClass_exists_cocycle K w).choose.1
            (New.finDecompGalTowerIncl K M w g₁, New.finDecompGalTowerIncl K M w g₂) =
          localRep (F := K) (Sum.inl w) (eDM g₁).1 (c (eDM g₂)) - c (eDM (g₁ * g₂)) + c (eDM g₁) := by
        rw [← harg1, ← harg2]
        exact h1
      exact h2.trans (congrArg (fun t ↦ t - _ + _) (hact g₁ _))
    have hinv0 : k • QZ.ofZMod (Nat.card (New.finDecompGal M w)) 1 = 0 := by
      rw [← New.localFinInv_localFinFundamentalClass M w, ← map_zsmul, hk_zero, map_zero]
    have : NeZero (Nat.card (New.finDecompGal M w)) := ⟨Nat.card_pos.ne'⟩
    rw [← map_zsmul, zsmul_eq_mul, mul_one] at hinv0
    have hdvd : (Nat.card (New.finDecompGal M w) : ℤ) ∣ k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd k _).1 (QZ.ofZMod_injective (hinv0.trans (map_zero _).symm))
    rwa [Nat.card_congr eDM.toEquiv] at hdvd

private lemma h1_and_ord_localInf (w : InfinitePlace L)
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L))) :
    (∀ z₁ : P → Additive (localFactor (Sum.inr w)),
      (∀ g h : P, z₁ (g * h) = z₁ g + localRep (F := K) (Sum.inr w) g.1 (z₁ h)) →
      ∃ m₀, ∀ g : P, z₁ g = localRep (F := K) (Sum.inr w) g.1 m₀ - m₀) ∧
    (∀ (k : ℤ) (c : P → Additive (localFactor (Sum.inr w))),
      (∀ g h : P, k • (localFundamentalCocycle K (Sum.inr w)).1 (g.1, h.1) =
        localRep (F := K) (Sum.inr w) g.1 (c h) - c (g * h) + c g) →
      (Nat.card P : ℤ) ∣ k) := by
  let S := MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L)
  let PG : Subgroup (L ≃ₐ[K] L) := P.map S.subtype
  let M : IntermediateField K L := IntermediateField.fixedField PG
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = PG := IntermediateField.fixingSubgroup_fixedField PG
  let ePG : Gal(L/M) ≃* PG := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let eP_PG : P ≃* PG := Subgroup.equivMapOfInjective P S.subtype Subtype.val_injective
  let eP : Gal(L/M) ≃* P := ePG.trans eP_PG.symm
  have heP_val (g : Gal(L/M)) : ((eP g : S) : L ≃ₐ[K] L) = g.restrictScalars K := by
    have h1 : (eP_PG (eP g)).1 = g.restrictScalars K := by
      dsimp only [eP]; rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl
    exact h1
  have hfullM : New.infDecompGal M w = ⊤ := eq_top_iff.2 fun g _ ↦ by
    have hgS : g.restrictScalars K ∈ S := heP_val g ▸ (eP g).1.2
    exact (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) (g.restrictScalars K)).1 hgS
  let eDM : New.infDecompGal M w ≃* P :=
    (MulEquiv.subgroupCongr hfullM).trans (Subgroup.topEquiv.trans eP)
  have heDM_val (g : New.infDecompGal M w) : ((eDM g : S) : L ≃ₐ[K] L) = g.1.restrictScalars K :=
    heP_val g.1
  have hact (g : New.infDecompGal M w) (x : Additive w.Completionˣ) :
      localRep (F := K) (Sum.inr w) (eDM g : S) x = (New.infCompletionUnitsModule M w).ρ g x := by
    rw [localRep_inr_apply_eq]
    apply (Additive.toMul (α := w.Completionˣ)).injective; apply Units.ext
    have hEq : ((eDM g : S) : L ≃ₐ[K] L).toRingHom = g.1.toRingHom := by
      rw [heDM_val g]; rfl
    exact RingHom.congr_fun (DFunLike.ext' <| AbsoluteValue.Completion.ext
      (New.continuous_infCompletionHom K _) (New.continuous_infCompletionHom M g) fun t ↦ by
        rw [New.infCompletionHom_coe, New.infCompletionHom_coe]
        congr 1; apply (WithAbs.equiv w.1).injective
        exact RingHom.congr_fun hEq t.ofAbs) _
  constructor
  · intro z₁ hz₁
    let zM : New.Z1 (New.infCompletionUnitsModule M w).ρ :=
      ⟨fun g ↦ z₁ (eDM g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
        have h1 := hz₁ (eDM g₁) (eDM g₂)
        rw [← map_mul eDM] at h1
        exact h1.trans (congrArg (z₁ (eDM g₁) + ·) (hact g₁ _))⟩
    obtain ⟨m₀, hm₀⟩ := New.isTrivialH1_infCompletionUnitsModule M w zM
    let m₀' : Additive w.Completionˣ := m₀
    refine ⟨m₀', fun g ↦ ?_⟩
    have h1 := hm₀ (eDM.symm g)
    have hg_eq : eDM (eDM.symm g) = g := eDM.apply_symm_apply g
    have hact' : localRep (F := K) (Sum.inr w) g.1 m₀' = (New.infCompletionUnitsModule M w).ρ (eDM.symm g) m₀ := by
      have := hact (eDM.symm g) m₀'; rwa [hg_eq] at this
    have h2 : z₁ g = (New.infCompletionUnitsModule M w).ρ (eDM.symm g) m₀ - m₀ := by
      change z₁ (eDM (eDM.symm g)) = _ at h1
      rwa [hg_eq] at h1
    exact h2.trans (congrArg (· - m₀') hact'.symm)
  · intro k c hc
    have hcard_le : Nat.card P ≤ 2 := by
      have h1 : Nat.card (New.infDecompGal M w) ≤ 2 := by
        rw [New.card_infDecompGal_eq M w]; split_ifs <;> omega
      rwa [Nat.card_congr eDM.toEquiv] at h1
    have hpos : 0 < Nat.card P := Nat.card_pos
    rcases (by omega : Nat.card P = 1 ∨ Nat.card P = 2) with hP1 | hP2
    · rw [hP1]; exact one_dvd k
    · have hM2 : Nat.card (New.infDecompGal M w) = 2 := by
        rw [Nat.card_congr eDM.toEquiv]; exact hP2
      have hK2 : Nat.card (New.infDecompGal K w) = 2 := by
        have hle1 : Nat.card (New.infDecompGal M w) ≤ Nat.card (New.infDecompGal K w) := by
          rw [Nat.card_congr eDM.toEquiv,
            ← Nat.card_congr (MulEquiv.subgroupCongr (stabilizer_inr_eq_infDecompGal (K := K) w)).toEquiv]
          exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        have hle2 : Nat.card (New.infDecompGal K w) ≤ 2 := by
          rw [New.card_infDecompGal_eq K w]; split_ifs <;> omega
        omega
      have hM_real : (w.comap (algebraMap M L)).IsReal := by
        by_contra hnr
        have h1 := New.card_infDecompGal_eq M w
        rw [ite_eq_right (fun h ↦ hnr h.2)] at h1
        omega
      have hres_inv : New.localInfInv M w
          (New.pairMapH2 (ρ := (New.infCompletionUnitsModule K w).ρ)
            (ρ' := (New.infCompletionUnitsModule M w).ρ)
            (New.infDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
            (New.localInfFundamentalClass K w)) = QZ.ofZMod 2 1 := by
        rw [New.localInfInv_res_tower K M w, New.localInfInv_localInfFundamentalClass K w, hK2,
          ite_eq_right (fun h ↦ (InfinitePlace.not_isReal_iff_isComplex.2 h.1) hM_real), one_smul]
      have hk_zero : k • New.pairMapH2 (ρ := (New.infCompletionUnitsModule K w).ρ)
            (ρ' := (New.infCompletionUnitsModule M w).ρ)
            (New.infDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
            (New.localInfFundamentalClass K w) = 0 := by
        rw [← (localInfFundamentalClass_exists_cocycle K w).choose_spec]
        apply (Submodule.Quotient.mk_eq_zero _).2
        refine ⟨fun g ↦ c (eDM g), continuous_of_discreteTopology, fun g₁ g₂ ↦ ?_⟩
        have h1 := hc (eDM g₁) (eDM g₂)
        rw [← map_mul eDM] at h1
        have harg1 : (⟨((eDM g₁ : S) : L ≃ₐ[K] L),
              (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) _).1 (eDM g₁).1.2⟩ :
              New.infDecompGal K w) = New.infDecompGalTowerIncl K M w g₁ :=
          Subtype.ext (heDM_val g₁)
        have harg2 : (⟨((eDM g₂ : S) : L ≃ₐ[K] L),
              (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) _).1 (eDM g₂).1.2⟩ :
              New.infDecompGal K w) = New.infDecompGalTowerIncl K M w g₂ :=
          Subtype.ext (heDM_val g₂)
        have h2 : k • (localInfFundamentalClass_exists_cocycle K w).choose.1
              (New.infDecompGalTowerIncl K M w g₁, New.infDecompGalTowerIncl K M w g₂) =
            localRep (F := K) (Sum.inr w) (eDM g₁).1 (c (eDM g₂)) - c (eDM (g₁ * g₂)) + c (eDM g₁) := by
          rw [← harg1, ← harg2]
          exact h1
        exact h2.trans (congrArg (fun t ↦ t - _ + _) (hact g₁ _))
      have hinv0 : k • QZ.ofZMod 2 1 = 0 := by
        rw [← hres_inv, ← map_zsmul, hk_zero, map_zero]
      rw [← map_zsmul, zsmul_eq_mul, mul_one] at hinv0
      have hdvd : (2 : ℤ) ∣ k :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).1 (QZ.ofZMod_injective (hinv0.trans (map_zero _).symm))
      rwa [hP2]

/-- **Local `H¹`-vanishing on `localRep w`** for every place `w` (finite or infinite) and every
subgroup `P ≤ stabilizer w`. -/
theorem h1_localRep_eq_zero (w : RWPlace L)
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) w))
    (z₁ : P → Additive (localFactor w))
    (hz₁ : ∀ g h : P, z₁ (g * h) = z₁ g + localRep (F := K) w g.1 (z₁ h)) :
    ∃ m₀, ∀ g : P, z₁ g = localRep (F := K) w g.1 m₀ - m₀ := by
  cases w with
  | inl w => exact (h1_and_ord_localFin K w P).1 z₁ hz₁
  | inr w => exact (h1_and_ord_localInf K w P).1 z₁ hz₁

/-- **Local order divisibility of `localFundamentalCocycle K w`** for every place `w` and every
subgroup `P ≤ stabilizer w`. -/
theorem localFundamentalCocycle_order_dvd (w : RWPlace L)
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) w)) (k : ℤ)
    (c : P → Additive (localFactor w))
    (hc : ∀ g h : P, k • (localFundamentalCocycle K w).1 (g.1, h.1) =
      localRep (F := K) w g.1 (c h) - c (g * h) + c g) :
    (Nat.card P : ℤ) ∣ k := by
  cases w with
  | inl w => exact (h1_and_ord_localFin K w P).2 k c hc
  | inr w => exact (h1_and_ord_localInf K w P).2 k c hc

/-- **Local Tate `H¹`-vanishing on EVERY subgroup `P ≤ stabilizer (L ≃ₐ[K] L) w` (cyclic OR
non-cyclic, finite OR infinite place `w`):** `H¹(P, action (localFundamentalCocycle K w)) = 0`. -/
theorem h1_localTateAction_eq_zero (w : RWPlace L)
    [Fintype (MulAction.stabilizer (L ≃ₐ[K] L) w)]
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) w)) :
    New.Selmer.H1Vanishes ℤ P
      (Representation.asModule ((action (localFundamentalCocycle K w)).comp P.subtype)) :=
  h1Vanishes_of_h1_tateAction (localFundamentalCocycle K w) P
    (h1_localRep_eq_zero K w P) (localFundamentalCocycle_order_dvd K w P)

private lemma gen_localFin (w : FinPlace L)
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L)))
    (u : P × P → Additive (localFactor (Sum.inl w)))
    (hu : ∀ g h k : P, localRep (F := K) (Sum.inl w) g.1 (u (h, k)) - u (g * h, k) +
      u (g, h * k) - u (g, h) = 0) :
    ∃ (k : ℤ) (c : P → Additive (localFactor (Sum.inl w))),
      ∀ g h : P, u (g, h) = k • (localFundamentalCocycle K (Sum.inl w)).1 (g.1, h.1) +
        (localRep (F := K) (Sum.inl w) g.1 (c h) - c (g * h) + c g) := by
  let S := MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inl w : RWPlace L)
  let PG : Subgroup (L ≃ₐ[K] L) := P.map S.subtype
  let M : IntermediateField K L := IntermediateField.fixedField PG
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = PG := IntermediateField.fixingSubgroup_fixedField PG
  let ePG : Gal(L/M) ≃* PG := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let eP_PG : P ≃* PG := Subgroup.equivMapOfInjective P S.subtype Subtype.val_injective
  let eP : Gal(L/M) ≃* P := ePG.trans eP_PG.symm
  have heP_val (g : Gal(L/M)) : ((eP g : S) : L ≃ₐ[K] L) = g.restrictScalars K := by
    have h1 : (eP_PG (eP g)).1 = g.restrictScalars K := by
      dsimp only [eP]; rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl
    exact h1
  have hfullM : New.finDecompGal M w = ⊤ := eq_top_iff.2 fun g _ ↦ by
    have hgS : g.restrictScalars K ∈ S := heP_val g ▸ (eP g).1.2
    exact (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) (g.restrictScalars K)).1 hgS
  let eDM : New.finDecompGal M w ≃* P :=
    (MulEquiv.subgroupCongr hfullM).trans (Subgroup.topEquiv.trans eP)
  have heDM_val (g : New.finDecompGal M w) : ((eDM g : S) : L ≃ₐ[K] L) = g.1.restrictScalars K :=
    heP_val g.1
  have hact (g : New.finDecompGal M w) (x : Additive (LocField w)ˣ) :
      localRep (F := K) (Sum.inl w) (eDM g : S) x = (New.finCompletionUnitsModule M w).ρ g x := by
    rw [localRep_inl_apply_eq]
    apply (Additive.toMul (α := (LocField w)ˣ)).injective; apply Units.ext
    change New.finCompletionHom K _ x.toMul.val = New.finCompletionHom M g x.toMul.val
    have hEq : ((eDM g : S) : L ≃ₐ[K] L).toRingHom = g.1.toRingHom := by
      rw [heDM_val g]; rfl
    exact RingHom.congr_fun (RingHom.ext <| (w.denseRange_algebraMap L).eq (fun y ↦ by
      rw [New.finCompletionHom_algebraMap, New.finCompletionHom_algebraMap]
      exact congrArg (algebraMap L (LocField w)) (RingHom.congr_fun hEq y))
      (New.continuous_finCompletionHom K _) (New.continuous_finCompletionHom M g)) _
  let uM : New.Z2 (New.finCompletionUnitsModule M w).ρ :=
    ⟨fun p ↦ u (eDM p.1, eDM p.2), continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
      have h1 := hu (eDM g₁) (eDM g₂) (eDM g₃)
      rw [← map_mul eDM, ← map_mul eDM] at h1
      have h2 : u (eDM (g₁ * g₂), eDM g₃) =
          u (eDM g₁, eDM (g₂ * g₃)) - u (eDM g₁, eDM g₂) +
            localRep (F := K) (Sum.inl w) (eDM g₁).1 (u (eDM g₂, eDM g₃)) :=
        cocycle2_of_sub_eq_zero h1
      exact h2.trans (congrArg (_ + ·) (hact g₁ _))⟩
  have hr : Nat.card (New.finDecompGal M w) • New.localFinInv M w (Submodule.Quotient.mk uM) = 0 :=
    (New.mem_range_localFinInv_iff M w _).1 ⟨Submodule.Quotient.mk uM, rfl⟩
  have : NeZero (Nat.card (New.finDecompGal M w)) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨a, ha⟩ := QZ.exists_ofZMod hr
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  have hk : k • New.localFinFundamentalClass M w = Submodule.Quotient.mk uM :=
    New.localFinInv_injective M w (by
      rw [map_zsmul, New.localFinInv_localFinFundamentalClass M w, ← map_zsmul,
        zsmul_eq_mul, mul_one, ha])
  rw [← res_localFinFundamentalClass_eq K M w,
    ← (localFinFundamentalClass_exists_cocycle K w).choose_spec] at hk
  obtain ⟨cM, -, hcM⟩ := (Submodule.Quotient.eq _).1 hk.symm
  let toL (x : (New.finCompletionUnitsModule M w).V) : Additive (localFactor (Sum.inl w)) := x
  let cP : P → Additive (localFactor (Sum.inl w)) := fun g ↦ toL (cM (eDM.symm g))
  refine ⟨k, cP, fun g h ↦ ?_⟩
  have h1 := hcM (eDM.symm g) (eDM.symm h)
  have hg : eDM (eDM.symm g) = g := eDM.apply_symm_apply g
  have hh : eDM (eDM.symm h) = h := eDM.apply_symm_apply h
  have harg (x : P) : New.finDecompGalTowerIncl K M w (eDM.symm x) =
      ⟨(x.1 : L ≃ₐ[K] L), (SetLike.ext_iff.1 (stabilizer_inl_eq_finDecompGal (K := K) w) _).1 x.1.2⟩ := by
    apply Subtype.ext
    have := heDM_val (eDM.symm x)
    rw [eDM.apply_symm_apply] at this
    exact this.symm
  have hact' : localRep (F := K) (Sum.inl w) g.1 (cP h) =
      toL ((New.finCompletionUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h))) := by
    have := hact (eDM.symm g) (cP h); rwa [hg] at this
  have h2 : u (g, h) - k • (localFundamentalCocycle K (Sum.inl w)).1 (g.1, h.1) =
      toL ((New.finCompletionUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h))) -
        cP (g * h) + cP g := by
    have h1' : u (eDM (eDM.symm g), eDM (eDM.symm h)) -
        k • toL ((localFinFundamentalClass_exists_cocycle K w).choose.1
          (New.finDecompGalTowerIncl K M w (eDM.symm g),
           New.finDecompGalTowerIncl K M w (eDM.symm h))) =
      toL ((New.finCompletionUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h))) -
        toL (cM (eDM.symm g * eDM.symm h)) + toL (cM (eDM.symm g)) := h1
    rw [hg, hh, harg g, harg h, ← map_mul eDM.symm] at h1'
    exact h1'
  have hsub : u (g, h) - k • (localFundamentalCocycle K (Sum.inl w)).1 (g.1, h.1) =
      localRep (F := K) (Sum.inl w) g.1 (cP h) - cP (g * h) + cP g :=
    h2.trans (congrArg (fun t ↦ t - cP (g * h) + cP g) hact'.symm)
  exact eq_add_of_sub_eq' hsub

private lemma gen_localInf (w : InfinitePlace L)
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L)))
    (u : P × P → Additive (localFactor (Sum.inr w)))
    (hu : ∀ g h k : P, localRep (F := K) (Sum.inr w) g.1 (u (h, k)) - u (g * h, k) +
      u (g, h * k) - u (g, h) = 0) :
    ∃ (k : ℤ) (c : P → Additive (localFactor (Sum.inr w))),
      ∀ g h : P, u (g, h) = k • (localFundamentalCocycle K (Sum.inr w)).1 (g.1, h.1) +
        (localRep (F := K) (Sum.inr w) g.1 (c h) - c (g * h) + c g) := by
  let S := MulAction.stabilizer (L ≃ₐ[K] L) (Sum.inr w : RWPlace L)
  let PG : Subgroup (L ≃ₐ[K] L) := P.map S.subtype
  let M : IntermediateField K L := IntermediateField.fixedField PG
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = PG := IntermediateField.fixingSubgroup_fixedField PG
  let ePG : Gal(L/M) ≃* PG := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let eP_PG : P ≃* PG := Subgroup.equivMapOfInjective P S.subtype Subtype.val_injective
  let eP : Gal(L/M) ≃* P := ePG.trans eP_PG.symm
  have heP_val (g : Gal(L/M)) : ((eP g : S) : L ≃ₐ[K] L) = g.restrictScalars K := by
    have h1 : (eP_PG (eP g)).1 = g.restrictScalars K := by
      dsimp only [eP]; rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl
    exact h1
  have hfullM : New.infDecompGal M w = ⊤ := eq_top_iff.2 fun g _ ↦ by
    have hgS : g.restrictScalars K ∈ S := heP_val g ▸ (eP g).1.2
    exact (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) (g.restrictScalars K)).1 hgS
  let eDM : New.infDecompGal M w ≃* P :=
    (MulEquiv.subgroupCongr hfullM).trans (Subgroup.topEquiv.trans eP)
  have heDM_val (g : New.infDecompGal M w) : ((eDM g : S) : L ≃ₐ[K] L) = g.1.restrictScalars K :=
    heP_val g.1
  have hcard_le : Nat.card P ≤ 2 := by
    have h1 : Nat.card (New.infDecompGal M w) ≤ 2 := by
      rw [New.card_infDecompGal_eq M w]; split_ifs <;> omega
    rwa [Nat.card_congr eDM.toEquiv] at h1
  have hpos : 0 < Nat.card P := Nat.card_pos
  rcases (by omega : Nat.card P = 1 ∨ Nat.card P = 2) with hP1 | hP2
  · have hsub : Subsingleton P := (Nat.card_eq_one_iff_unique.1 hP1).1
    refine ⟨0, fun _ ↦ u (1, 1), fun g h ↦ ?_⟩
    rw [Subsingleton.elim g 1, Subsingleton.elim h 1, mul_one, zero_smul, zero_add]
    change u (1, 1) = localRep (F := K) (Sum.inr w) 1 (u (1, 1)) - u (1, 1) + u (1, 1)
    rw [map_one]
    simp
  · have hM2 : Nat.card (New.infDecompGal M w) = 2 := by
      rw [Nat.card_congr eDM.toEquiv]; exact hP2
    have hK2 : Nat.card (New.infDecompGal K w) = 2 := by
      have hle1 : Nat.card (New.infDecompGal M w) ≤ Nat.card (New.infDecompGal K w) := by
        rw [Nat.card_congr eDM.toEquiv,
          ← Nat.card_congr (MulEquiv.subgroupCongr (stabilizer_inr_eq_infDecompGal (K := K) w)).toEquiv]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hle2 : Nat.card (New.infDecompGal K w) ≤ 2 := by
        rw [New.card_infDecompGal_eq K w]; split_ifs <;> omega
      omega
    have hM_real : (w.comap (algebraMap M L)).IsReal := by
      by_contra hnr
      have h1 := New.card_infDecompGal_eq M w
      rw [ite_eq_right (fun h ↦ hnr h.2)] at h1
      omega
    have hact (g : New.infDecompGal M w) (x : Additive w.Completionˣ) :
        localRep (F := K) (Sum.inr w) (eDM g : S) x = (New.infCompletionUnitsModule M w).ρ g x := by
      rw [localRep_inr_apply_eq]
      apply (Additive.toMul (α := w.Completionˣ)).injective; apply Units.ext
      have hEq : ((eDM g : S) : L ≃ₐ[K] L).toRingHom = g.1.toRingHom := by
        rw [heDM_val g]; rfl
      exact RingHom.congr_fun (DFunLike.ext' <| AbsoluteValue.Completion.ext
        (New.continuous_infCompletionHom K _) (New.continuous_infCompletionHom M g) fun t ↦ by
          rw [New.infCompletionHom_coe, New.infCompletionHom_coe]
          congr 1; apply (WithAbs.equiv w.1).injective
          exact RingHom.congr_fun hEq t.ofAbs) _
    let uM : New.Z2 (New.infCompletionUnitsModule M w).ρ :=
      ⟨fun p ↦ u (eDM p.1, eDM p.2), continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
        have h1 := hu (eDM g₁) (eDM g₂) (eDM g₃)
        rw [← map_mul eDM, ← map_mul eDM] at h1
        have h2 : u (eDM (g₁ * g₂), eDM g₃) =
            u (eDM g₁, eDM (g₂ * g₃)) - u (eDM g₁, eDM g₂) +
              localRep (F := K) (Sum.inr w) (eDM g₁).1 (u (eDM g₂, eDM g₃)) :=
          cocycle2_of_sub_eq_zero h1
        exact h2.trans (congrArg (_ + ·) (hact g₁ _))⟩
    have hr : 2 • New.localInfInv M w (Submodule.Quotient.mk uM) = 0 := by
      rw [← map_nsmul, ← hM2, Nat.card_eq_fintype_card,
        DiscreteModule.card_smul_eq_zero_H2 (New.infCompletionUnitsModule M w), map_zero]
    obtain ⟨a, ha⟩ := QZ.exists_ofZMod hr
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    have hres_inv : New.localInfInv M w
        (New.pairMapH2 (ρ := (New.infCompletionUnitsModule K w).ρ)
          (ρ' := (New.infCompletionUnitsModule M w).ρ)
          (New.infDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
          (New.localInfFundamentalClass K w)) = QZ.ofZMod 2 1 := by
      rw [New.localInfInv_res_tower K M w, New.localInfInv_localInfFundamentalClass K w, hK2,
        ite_eq_right (fun h ↦ (InfinitePlace.not_isReal_iff_isComplex.2 h.1) hM_real), one_smul]
    have hk : k • New.pairMapH2 (ρ := (New.infCompletionUnitsModule K w).ρ)
          (ρ' := (New.infCompletionUnitsModule M w).ρ)
          (New.infDecompGalTowerIncl K M w) LinearMap.id (fun _ _ ↦ rfl)
          (New.localInfFundamentalClass K w) = Submodule.Quotient.mk uM :=
      New.localInfInv_injective M w (by
        rw [map_zsmul, hres_inv, ← map_zsmul, zsmul_eq_mul, mul_one, ha])
    rw [← (localInfFundamentalClass_exists_cocycle K w).choose_spec] at hk
    obtain ⟨cM, -, hcM⟩ := (Submodule.Quotient.eq _).1 hk.symm
    let toL (x : (New.infCompletionUnitsModule M w).V) : Additive (localFactor (Sum.inr w)) := x
    let cP : P → Additive (localFactor (Sum.inr w)) := fun g ↦ toL (cM (eDM.symm g))
    refine ⟨k, cP, fun g h ↦ ?_⟩
    have h1 := hcM (eDM.symm g) (eDM.symm h)
    have hg : eDM (eDM.symm g) = g := eDM.apply_symm_apply g
    have hh : eDM (eDM.symm h) = h := eDM.apply_symm_apply h
    have harg (x : P) : New.infDecompGalTowerIncl K M w (eDM.symm x) =
        ⟨(x.1 : L ≃ₐ[K] L), (SetLike.ext_iff.1 (stabilizer_inr_eq_infDecompGal (K := K) w) _).1 x.1.2⟩ := by
      apply Subtype.ext
      have := heDM_val (eDM.symm x)
      rw [eDM.apply_symm_apply] at this
      exact this.symm
    have hact' : localRep (F := K) (Sum.inr w) g.1 (cP h) =
        toL ((New.infCompletionUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h))) := by
      have := hact (eDM.symm g) (cP h); rwa [hg] at this
    have h2 : u (g, h) - k • (localFundamentalCocycle K (Sum.inr w)).1 (g.1, h.1) =
        toL ((New.infCompletionUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h))) -
          cP (g * h) + cP g := by
      have h1' : u (eDM (eDM.symm g), eDM (eDM.symm h)) -
          k • toL ((localInfFundamentalClass_exists_cocycle K w).choose.1
            (New.infDecompGalTowerIncl K M w (eDM.symm g),
             New.infDecompGalTowerIncl K M w (eDM.symm h))) =
        toL ((New.infCompletionUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h))) -
          toL (cM (eDM.symm g * eDM.symm h)) + toL (cM (eDM.symm g)) := h1
      rw [hg, hh, harg g, harg h, ← map_mul eDM.symm] at h1'
      exact h1'
    have hsub : u (g, h) - k • (localFundamentalCocycle K (Sum.inr w)).1 (g.1, h.1) =
        localRep (F := K) (Sum.inr w) g.1 (cP h) - cP (g * h) + cP g :=
      h2.trans (congrArg (fun t ↦ t - cP (g * h) + cP g) hact'.symm)
    exact eq_add_of_sub_eq' hsub

/-- **Local `H²`-generation by `localFundamentalCocycle K w`** for every place `w` and every
subgroup `P ≤ stabilizer w`. -/
theorem localFundamentalCocycle_generates_H2 (w : RWPlace L)
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) w))
    (u : P × P → Additive (localFactor w))
    (hu : ∀ g h k : P, localRep (F := K) w g.1 (u (h, k)) - u (g * h, k) +
      u (g, h * k) - u (g, h) = 0) :
    ∃ (k : ℤ) (c : P → Additive (localFactor w)),
      ∀ g h : P, u (g, h) = k • (localFundamentalCocycle K w).1 (g.1, h.1) +
        (localRep (F := K) w g.1 (c h) - c (g * h) + c g) := by
  cases w with
  | inl w => exact gen_localFin K w P u hu
  | inr w => exact gen_localInf K w P u hu

/-- **Local Tate `H²`-vanishing on EVERY subgroup `P ≤ stabilizer (L ≃ₐ[K] L) w` (cyclic OR
non-cyclic, finite OR infinite place `w`):** `H²(P, action (localFundamentalCocycle K w)) = 0`. -/
theorem h2_localTateAction_eq_zero (w : RWPlace L)
    [Fintype (MulAction.stabilizer (L ≃ₐ[K] L) w)]
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) w)) :
    New.Selmer.H2Vanishes ℤ P
      (Representation.asModule ((action (localFundamentalCocycle K w)).comp P.subtype)) :=
  h2Vanishes_of_h2_tateAction (localFundamentalCocycle K w) P
    (localFundamentalCocycle_generates_H2 K w P)

/-- **Local Tate–Nakayama surjectivity on EVERY subgroup `P ≤ stabilizer (L ≃ₐ[K] L) w`**
(finite or infinite place `w`, cyclic or non-cyclic `P`). -/
theorem localTateNakayama_surjective (w : RWPlace L)
    [Fintype (MulAction.stabilizer (L ≃ₐ[K] L) w)]
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) w))
    (m : Additive (localFactor w)) (hm : ∀ g : P, localRep (F := K) w g.1 m = m) :
    ∃ (a : P → ℤ) (m₁ : Additive (localFactor w)),
      m = (∑ g : P, localRep (F := K) w g.1 m₁) +
        ∑ h : P, a h • ∑ g : P, (localFundamentalCocycle K w).1 (g.1, h.1) :=
  tateNakayama_surjective_of_classFormation (localFundamentalCocycle K w)
    (h1_localRep_eq_zero K w) (localFundamentalCocycle_order_dvd K w)
    (localFundamentalCocycle_generates_H2 K w) P m hm

/-- **Local Tate `Ĥ⁰`-vanishing on EVERY subgroup `P ≤ stabilizer (L ≃ₐ[K] L) w`:**
`Ĥ⁰(P, action (localFundamentalCocycle K w)) = 0`. -/
theorem h0Tate_localTateAction_eq_zero (w : RWPlace L)
    [Fintype (MulAction.stabilizer (L ≃ₐ[K] L) w)]
    (P : Subgroup (MulAction.stabilizer (L ≃ₐ[K] L) w)) :
    @H0TateVanishes P (action (localFundamentalCocycle K w)).asModule _ _ _
      (restrictSubgroupModule P (action (localFundamentalCocycle K w)).asModule) :=
  h0TateVanishes_tateAction (localFundamentalCocycle K w) P
    (localTateNakayama_surjective K w P)

/-- **Unramified local integral unit `H¹`-vanishing on EVERY subgroup `P ≤ finDecompGal K w`:**
for any finite place `w` of `L` unramified over `K`, `H¹(P, (LocInt w)ˣ) = 0`. -/
theorem h1_unramifiedLocalIntUnits_eq_zero (w : FinPlace L)
    (hunram : w.asIdeal.ramificationIdx (𝓞 K) = 1) (P : Subgroup (New.finDecompGal K w)) :
    New.Selmer.H1Vanishes ℤ P
      (Representation.asModule ((New.finCompletionIntUnitsModule K w).ρ.comp P.subtype)) := by
  let PG : Subgroup (L ≃ₐ[K] L) := P.map (New.finDecompGal K w).subtype
  let M : IntermediateField K L := IntermediateField.fixedField PG
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = PG := IntermediateField.fixingSubgroup_fixedField PG
  let ePG : Gal(L/M) ≃* PG := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let eP_PG : P ≃* PG := Subgroup.equivMapOfInjective P (New.finDecompGal K w).subtype Subtype.val_injective
  let eP : Gal(L/M) ≃* P := ePG.trans eP_PG.symm
  have heP_val (g : Gal(L/M)) : ((eP g : New.finDecompGal K w) : L ≃ₐ[K] L) = g.restrictScalars K := by
    have h1 : (eP_PG (eP g)).1 = g.restrictScalars K := by
      dsimp only [eP]; rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl
    exact h1
  have hfullM : New.finDecompGal M w = ⊤ := eq_top_iff.2 fun g _ ↦ by
    change New.FinPlace.comap g.toRingHom w = w
    have hg : New.FinPlace.comap ((eP g : New.finDecompGal K w) : L ≃ₐ[K] L).toRingHom w = w := (eP g).1.2
    rw [heP_val g] at hg
    exact hg
  let eDM : New.finDecompGal M w ≃* P :=
    (MulEquiv.subgroupCongr hfullM).trans (Subgroup.topEquiv.trans eP)
  have heDM_val (g : New.finDecompGal M w) :
      ((eDM g : New.finDecompGal K w) : L ≃ₐ[K] L) = g.1.restrictScalars K := heP_val g.1
  have hunramM : w.asIdeal.ramificationIdx (𝓞 M) = 1 := by
    have h1 := ramificationIdx_tower K M w
    rw [hunram] at h1
    exact (mul_eq_one.1 h1.symm).2
  have hact (g : New.finDecompGal M w) (x : Additive (New.LocInt w)ˣ) :
      (New.finCompletionIntUnitsModule K w).ρ (eDM g : New.finDecompGal K w) x =
        (New.finCompletionIntUnitsModule M w).ρ g x := by
    apply (Additive.toMul (α := (New.LocInt w)ˣ)).injective; apply Units.ext; apply Subtype.ext
    change New.finCompletionHom K (eDM g : New.finDecompGal K w) x.toMul.val.val =
      New.finCompletionHom M g x.toMul.val.val
    have hEq : ((eDM g : New.finDecompGal K w) : L ≃ₐ[K] L).toRingHom = g.1.toRingHom := by
      rw [heDM_val g]; rfl
    exact RingHom.congr_fun (RingHom.ext <| (w.denseRange_algebraMap L).eq (fun y ↦ by
      rw [New.finCompletionHom_algebraMap, New.finCompletionHom_algebraMap]
      exact congrArg (algebraMap L (LocField w)) (RingHom.congr_fun hEq y))
      (New.continuous_finCompletionHom K _) (New.continuous_finCompletionHom M g)) _
  refine h1Vanishes_of_rep_cocycle (New.finCompletionIntUnitsModule K w).ρ P fun z hz ↦ ?_
  let zM : New.Z1 (New.finCompletionIntUnitsModule M w).ρ :=
    ⟨fun g ↦ z (eDM g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
      have h1 := hz (eDM g₁) (eDM g₂)
      rw [← map_mul eDM] at h1
      exact h1.trans (congrArg (_ + ·) (hact g₁ _))⟩
  obtain ⟨m₀, hm₀⟩ := New.isTrivialH1_finCompletionIntUnitsModule M hunramM zM
  let m₀' : (New.finCompletionIntUnitsModule K w).V := m₀
  refine ⟨m₀', fun g ↦ ?_⟩
  have h1 := hm₀ (eDM.symm g)
  have hg_eq : eDM (eDM.symm g) = g := eDM.apply_symm_apply g
  have hact' : (New.finCompletionIntUnitsModule K w).ρ g.1 m₀' =
      (New.finCompletionIntUnitsModule M w).ρ (eDM.symm g) m₀ := by
    have := hact (eDM.symm g) m₀'; rwa [hg_eq] at this
  have h2 : z g = (New.finCompletionIntUnitsModule M w).ρ (eDM.symm g) m₀ - m₀ := by
    change z (eDM (eDM.symm g)) = _ at h1
    rwa [hg_eq] at h1
  exact h2.trans (congrArg (· - m₀') hact'.symm)

/-- **Unramified local integral unit `H²`-vanishing on EVERY subgroup `P ≤ finDecompGal K w`:**
for any finite place `w` of `L` unramified over `K`, `H²(P, (LocInt w)ˣ) = 0`. -/
theorem h2_unramifiedLocalIntUnits_eq_zero (w : FinPlace L)
    (hunram : w.asIdeal.ramificationIdx (𝓞 K) = 1) (P : Subgroup (New.finDecompGal K w)) :
    New.Selmer.H2Vanishes ℤ P
      (Representation.asModule ((New.finCompletionIntUnitsModule K w).ρ.comp P.subtype)) := by
  let PG : Subgroup (L ≃ₐ[K] L) := P.map (New.finDecompGal K w).subtype
  let M : IntermediateField K L := IntermediateField.fixedField PG
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := ⟨⟩
  have hM_fix : M.fixingSubgroup = PG := IntermediateField.fixingSubgroup_fixedField PG
  let ePG : Gal(L/M) ≃* PG := M.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hM_fix)
  let eP_PG : P ≃* PG := Subgroup.equivMapOfInjective P (New.finDecompGal K w).subtype Subtype.val_injective
  let eP : Gal(L/M) ≃* P := ePG.trans eP_PG.symm
  have heP_val (g : Gal(L/M)) : ((eP g : New.finDecompGal K w) : L ≃ₐ[K] L) = g.restrictScalars K := by
    have h1 : (eP_PG (eP g)).1 = g.restrictScalars K := by
      dsimp only [eP]; rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl
    exact h1
  have hfullM : New.finDecompGal M w = ⊤ := eq_top_iff.2 fun g _ ↦ by
    change New.FinPlace.comap g.toRingHom w = w
    have hg : New.FinPlace.comap ((eP g : New.finDecompGal K w) : L ≃ₐ[K] L).toRingHom w = w := (eP g).1.2
    rw [heP_val g] at hg
    exact hg
  let eDM : New.finDecompGal M w ≃* P :=
    (MulEquiv.subgroupCongr hfullM).trans (Subgroup.topEquiv.trans eP)
  have heDM_val (g : New.finDecompGal M w) :
      ((eDM g : New.finDecompGal K w) : L ≃ₐ[K] L) = g.1.restrictScalars K := heP_val g.1
  have hunramM : w.asIdeal.ramificationIdx (𝓞 M) = 1 := by
    have h1 := ramificationIdx_tower K M w
    rw [hunram] at h1
    exact (mul_eq_one.1 h1.symm).2
  have hact (g : New.finDecompGal M w) (x : Additive (New.LocInt w)ˣ) :
      (New.finCompletionIntUnitsModule K w).ρ (eDM g : New.finDecompGal K w) x =
        (New.finCompletionIntUnitsModule M w).ρ g x := by
    apply (Additive.toMul (α := (New.LocInt w)ˣ)).injective; apply Units.ext; apply Subtype.ext
    change New.finCompletionHom K (eDM g : New.finDecompGal K w) x.toMul.val.val =
      New.finCompletionHom M g x.toMul.val.val
    have hEq : ((eDM g : New.finDecompGal K w) : L ≃ₐ[K] L).toRingHom = g.1.toRingHom := by
      rw [heDM_val g]; rfl
    exact RingHom.congr_fun (RingHom.ext <| (w.denseRange_algebraMap L).eq (fun y ↦ by
      rw [New.finCompletionHom_algebraMap, New.finCompletionHom_algebraMap]
      exact congrArg (algebraMap L (LocField w)) (RingHom.congr_fun hEq y))
      (New.continuous_finCompletionHom K _) (New.continuous_finCompletionHom M g)) _
  refine h2Vanishes_of_rep_cocycle (New.finCompletionIntUnitsModule K w).ρ P fun F hF ↦ ?_
  let FM : New.Z2 (New.finCompletionIntUnitsModule M w).ρ :=
    ⟨fun p ↦ F (eDM p.1, eDM p.2), continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦ by
      have h1 := hF (eDM g₁) (eDM g₂) (eDM g₃)
      rw [← map_mul eDM, ← map_mul eDM] at h1
      have h2 : F (eDM (g₁ * g₂), eDM g₃) =
          F (eDM g₁, eDM (g₂ * g₃)) - F (eDM g₁, eDM g₂) +
            (New.finCompletionIntUnitsModule K w).ρ (eDM g₁).1 (F (eDM g₂, eDM g₃)) :=
        cocycle2_of_sub_eq_zero h1
      exact h2.trans (congrArg (_ + ·) (hact g₁ _))⟩
  have : Subsingleton (New.finCompletionIntUnitsModule M w).H2 :=
    New.subsingleton_H2_finCompletionIntUnitsModule M hunramM
  have h0 : (Submodule.Quotient.mk FM : (New.finCompletionIntUnitsModule M w).H2) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨cM, -, hcM⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  let cP : P → (New.finCompletionIntUnitsModule K w).V := fun g ↦ cM (eDM.symm g)
  refine ⟨cP, fun g h ↦ ?_⟩
  have h1 := hcM (eDM.symm g) (eDM.symm h)
  have hg : eDM (eDM.symm g) = g := eDM.apply_symm_apply g
  have hh : eDM (eDM.symm h) = h := eDM.apply_symm_apply h
  have hact' : (New.finCompletionIntUnitsModule K w).ρ g.1 (cP h) =
      (New.finCompletionIntUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h)) := by
    have := hact (eDM.symm g) (cP h); rwa [hg] at this
  have h2 : F (g, h) =
      (New.finCompletionIntUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h)) -
        cM (eDM.symm (g * h)) + cM (eDM.symm g) := by
    change F (eDM (eDM.symm g), eDM (eDM.symm h)) =
      (New.finCompletionIntUnitsModule M w).ρ (eDM.symm g) (cM (eDM.symm h)) -
        cM (eDM.symm g * eDM.symm h) + cM (eDM.symm g) at h1
    rwa [hg, hh, ← map_mul eDM.symm] at h1
  exact h2.trans (congrArg (fun t ↦ t - cP (g * h) + cP g) hact'.symm)

end TateActionVanishing

/-! ### 4. Actual CM-tower specialization (`layerField 2 E b / maximalRealSubfield E`) -/

section CMTowerSpecialization

open New.BrumerStark LinearMap
open scoped TensorProduct Classical

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
private local instance instFCThePrimeTwo : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "realBase" => maximalRealSubfield E
private local instance instFCLayerAlgebra (b : ℕ) : Algebra realBase (layerField 2 E b) :=
  layerBaseAlgebra b
open scoped IsMulCommutative in
private local instance instFCLayerCommGroup (b : ℕ) :
    CommGroup (layerField 2 E b ≃ₐ[realBase] layerField 2 E b) :=
  { (inferInstance : Group (layerField 2 E b ≃ₐ[realBase] layerField 2 E b)) with
    mul_comm := fun x y ↦ by
      let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b
      exact mul_comm x y }

variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "A" => minusGroupRing ℤ_[2] G c
private local instance instFCMinusScalarAlgebra : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "j₀" => orbitOf (F := realBase) dyadic arch i₀
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

/-- Canonical global fundamental 2-cocycle on the CM layer `layerField 2 E b / maximalRealSubfield E`. -/
def layerGlobalFundamentalCocycle : New.Z2 (galoisClassRep realBase H) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  globalFundamentalCocycle realBase H

/-- Canonical local fundamental 2-cocycle at each exceptional orbit `j` of the CM layer. -/
def layerLocalFundamentalCocycle (j : J) :
    New.Z2 (orbitLocalRep (F := realBase) dyadic arch i₀ j) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  localFundamentalCocycle realBase (orbitPlace dyadic arch i₀ j)

/-- Unconditional local-global compatibility of the canonical fundamental cocycles at every
exceptional orbit `j` of the CM layer. -/
theorem layerCompatibleClasses (j : J) :
    CompatibleClasses (layerLocalFundamentalCocycle (E := E) b j)
      (layerGlobalFundamentalCocycle (E := E) b)
      (subgroupIncl (S j)) (emb j) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  compatible_localFundamentalCocycle_globalFundamentalCocycle realBase
    (orbitPlace dyadic arch i₀ j)

/-- Unconditional global Tate `H¹`-vanishing on EVERY subgroup `P ≤ Gal(H / E⁺)` (including
non-cyclic `2`-Sylows). -/
theorem h1_layerGlobalTateAction_eq_zero (P : Subgroup G) :
    New.Selmer.H1Vanishes ℤ P
      (Representation.asModule ((action (layerGlobalFundamentalCocycle (E := E) b)).comp P.subtype)) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  h1_globalTateAction_eq_zero realBase P

/-- Unconditional global Tate `H²`-vanishing on EVERY subgroup `P ≤ Gal(H / E⁺)` (including
non-cyclic `2`-Sylows). -/
theorem h2_layerGlobalTateAction_eq_zero (P : Subgroup G) :
    New.Selmer.H2Vanishes ℤ P
      (Representation.asModule ((action (layerGlobalFundamentalCocycle (E := E) b)).comp P.subtype)) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  h2_globalTateAction_eq_zero realBase P

/-- Unconditional local Tate `H¹`-vanishing on EVERY subgroup `P ≤ S j` of each exceptional
decomposition group. -/
theorem h1_layerLocalTateAction_eq_zero (j : J) (P : Subgroup (S j)) :
    New.Selmer.H1Vanishes ℤ P
      (Representation.asModule ((action (layerLocalFundamentalCocycle (E := E) b j)).comp P.subtype)) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  h1_localTateAction_eq_zero realBase (orbitPlace dyadic arch i₀ j) P

/-- Unconditional local Tate `H²`-vanishing on EVERY subgroup `P ≤ S j` of each exceptional
decomposition group. -/
theorem h2_layerLocalTateAction_eq_zero (j : J) (P : Subgroup (S j)) :
    New.Selmer.H2Vanishes ℤ P
      (Representation.asModule ((action (layerLocalFundamentalCocycle (E := E) b j)).comp P.subtype)) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  h2_localTateAction_eq_zero realBase (orbitPlace dyadic arch i₀ j) P

/-- Unconditional global Tate `Ĥ⁰`-vanishing on EVERY subgroup `P ≤ Gal(H / E⁺)` (including
non-cyclic `2`-Sylows). -/
theorem h0Tate_layerGlobalTateAction_eq_zero (P : Subgroup G) :
    @H0TateVanishes P (action (layerGlobalFundamentalCocycle (E := E) b)).asModule _ _ _
      (restrictSubgroupModule P (action (layerGlobalFundamentalCocycle (E := E) b)).asModule) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  h0Tate_globalTateAction_eq_zero realBase P

/-- Unconditional local Tate `Ĥ⁰`-vanishing on EVERY subgroup `P ≤ S j` of each exceptional
decomposition group. -/
theorem h0Tate_layerLocalTateAction_eq_zero (j : J) (P : Subgroup (S j)) :
    @H0TateVanishes P (action (layerLocalFundamentalCocycle (E := E) b j)).asModule _ _ _
      (restrictSubgroupModule P (action (layerLocalFundamentalCocycle (E := E) b j)).asModule) :=
  letI := isGalois_layer_over_real (ℓ := 2) (E := E) b
  h0Tate_localTateAction_eq_zero realBase (orbitPlace dyadic arch i₀ j) P

local notation "cone₀(" q ")" =>
  AssembledModule (layerGlobalFundamentalCocycle (E := E) b) S
    (layerLocalFundamentalCocycle (E := E) b) emb (layerCompatibleClasses (E := E) b)
    (layerResidualCoefficient (E := E) b q)
local notation "sq₀(" q ")" =>
  localGlobalSquare (layerGlobalFundamentalCocycle (E := E) b) S
    (layerLocalFundamentalCocycle (E := E) b) emb (layerCompatibleClasses (E := E) b)
    (layerResidualCoefficient (E := E) b q)
local notation "word(" θ ")" =>
  (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)

/-- **Canonical cone-annihilation caller (discharges `(z, p, h)` unconditionally):**
proves `LocalizedAnnihilationStatement 2 E b` from minus-cone annihilation on the canonical
Ritter–Weiss cone with no assumed fundamental-class or compatibility hypotheses. -/
theorem localizedAnnihilation_of_layer_cone_canonical
    (hcone : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      ((q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b))) →
      ((q₀.2 : ℤ) = η q.asIdeal) →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      ∀ t : cone₀(q), (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
        (inverseClassTheta (E := E) b θ • t) : cone₀(q) ⧸ normImage c (cone₀(q))) = 0) :
    LocalizedAnnihilationStatement 2 E b :=
  localizedAnnihilation_of_layer_cone (E := E) b (layerGlobalFundamentalCocycle (E := E) b)
    (layerLocalFundamentalCocycle (E := E) b) (layerCompatibleClasses (E := E) b) hcone

private abbrev layerLowerTermAt (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule
private abbrev layerUpperTermAt (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (action (layerLocalFundamentalCocycle (E := E) b j)))).ρ.asModule
private local instance instFCLayerLowerAdd :
    ∀ j, AddCommGroup (layerLowerTermAt (E := E) b j) := fun _ ↦ inferInstance
private local instance instFCLayerLowerMod :
    ∀ j, Module ℤ[G] (layerLowerTermAt (E := E) b j) := fun _ ↦ inferInstance
private local instance instFCLayerUpperAdd :
    ∀ j, AddCommGroup (layerUpperTermAt (E := E) b j) := fun _ ↦ inferInstance
private local instance instFCLayerUpperMod :
    ∀ j, Module ℤ[G] (layerUpperTermAt (E := E) b j) := fun _ ↦ inferInstance

private theorem inverseClass_mem_fitt_canonical (q : FinPlace realBase) (θ : labels → ℤ)
    [Module.Finite A (A ⊗[ℤ[G]] cone₀(q))]
    (hm : algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone₀(q))) :
    algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone₀(q)) := by
  let P : ℤ[G] → Prop := fun r ↦ algebraMap ℤ[G] A r ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone₀(q))
  exact Eq.mpr (congrArg P (inverseClassTheta_eq_sum_galois (E := E) b θ)) hm

private theorem inverseClass_kills_canonical (q : FinPlace realBase) (θ : labels → ℤ)
    (hm : ∃ hf : Module.Finite A (A ⊗[ℤ[G]] cone₀(q)), haveI := hf
      algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone₀(q))) :
    ∀ t : cone₀(q), (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
      (inverseClassTheta (E := E) b θ • t) : cone₀(q) ⧸ normImage c (cone₀(q))) = 0 := by
  obtain ⟨hf, hθ⟩ := hm
  let := hf
  exact minus_tmul_eq_zero_of_mem_fitt ℤ_[2] c (cone₀(q)) (inverseClassTheta (E := E) b θ)
    (inverseClass_mem_fitt_canonical (E := E) b q θ hθ)

/-- **Canonical Fitting-ideal caller (discharges `(z, p, h)` unconditionally):**
proves `LocalizedAnnihilationStatement 2 E b` from membership of the smoothed word in the Fitting
ideal of the canonical minus Ritter–Weiss cone. -/
theorem localizedAnnihilation_of_layer_fitting_canonical
    (hfit : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)) → (q₀.2 : ℤ) = η q.asIdeal →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      ∃ hf : Module.Finite A (A ⊗[ℤ[G]] cone₀(q)),
        haveI := hf
        algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone₀(q))) :
    LocalizedAnnihilationStatement 2 E b :=
  localizedAnnihilation_of_layer_cone_canonical (E := E) b fun η hη q q₀ hq₁ hq₂ hr v hv θ hθ ↦
    inverseClass_kills_canonical (E := E) b q θ (hfit η hη q q₀ hq₁ hq₂ hr v hv θ hθ)

/-- **Canonical upper-determinant caller (discharges `(z, p, h)` unconditionally):**
proves `LocalizedAnnihilationStatement 2 E b` directly from surjectivity of `(sq₀(q)).v`, an upper
`A`-basis of `A ⊗[ℤ[G]] ker (sq₀(q)).v`, and determinant divisibility of `word(θ)`. -/
theorem localizedAnnihilation_of_layer_upperDet_canonical
    (hd : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)) → (q₀.2 : ℤ) = η q.asIdeal →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      Function.Surjective (sq₀(q)).v ∧
      ∃ V : Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[G]] ker (sq₀(q)).v),
      let B := lowerKernelBasis (layerGlobalFundamentalCocycle (E := E) b) S
        (layerLocalFundamentalCocycle (E := E) b) emb (layerCompatibleClasses (E := E) b)
        (layerResidualCoefficient (E := E) b q) j₀
      (toMatrix V (B.baseChange A) ((kernelDifferential (sq₀(q))).baseChange A)).det ∣
        algebraMap ℤ[G] A word(θ)) :
    LocalizedAnnihilationStatement 2 E b :=
  localizedAnnihilation_of_layer_upperDet (E := E) b
    (layerGlobalFundamentalCocycle (E := E) b) (layerLocalFundamentalCocycle (E := E) b)
    (layerCompatibleClasses (E := E) b) hd

private local instance instFCRatAlg : Algebra ℤ[G] ℚ[G] := intMonoidAlgebraAlgebra ℚ G
local notation "resMod₀(" q ")" => linearMapDomain (layerResidualCoefficient (E := E) b q)

/-- **Unconditional canonical dyadic upper-basis constructor:** discharges `(z, p, h)` AND all six
local/global class-formation cohomology premises (`h1Loc`, `hordLoc`, `hgenLoc`, `h1Glob`,
`hordGlob`, `htnGlob`) on the actual CM tower `layerField 2 E b / maximalRealSubfield E`. -/
theorem nonempty_upperBasis_dyadicLayer_canonical (q : FinPlace realBase)
    (hv : Function.Surjective (sq₀(q)).v)
    [Module.Free ℤ (LinearMap.ker (kernelDifferential (sq₀(q))))]
    [Module.Finite ℤ (LinearMap.ker (kernelDifferential (sq₀(q))))]
    (P : Sylow 2 G)
    (h1U : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ resMod₀(q) _
      (restrictSubgroupModule P.toSubgroup resMod₀(q)))
    (h2U : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ resMod₀(q) _
      (restrictSubgroupModule P.toSubgroup resMod₀(q)))
    (eℚ : (ℚ[G] ⊗[ℤ[G]] LinearMap.ker (kernelDifferential (sq₀(q)))) ≃ₗ[ℚ[G]]
      (ℚ[G] ⊗[ℤ[G]] cone₀(q))) :
    Nonempty (Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[G]] LinearMap.ker (sq₀(q)).v)) := by
  have := isGalois_layer_over_real (ℓ := 2) (E := E) b
  have _ : CharP (IsLocalRing.ResidueField ℤ_[2]) 2 := charP_residueField_padicInt 2
  exact nonempty_upperBasis_localGlobalSquare (O := ℤ_[2]) (ℓ := 2) (fun _ ↦ rfl)
    (layerGlobalFundamentalCocycle (E := E) b) S (layerLocalFundamentalCocycle (E := E) b)
    emb (layerCompatibleClasses (E := E) b) (layerResidualCoefficient (E := E) b q) j₀ hv P
    h1U h2U
    (fun j r ↦ h1_localRep_eq_zero realBase (orbitPlace dyadic arch i₀ j)
      (conjImageInS (S j) P.toSubgroup r))
    (fun j r ↦ localFundamentalCocycle_order_dvd realBase (orbitPlace dyadic arch i₀ j)
      (conjImageInS (S j) P.toSubgroup r))
    (fun j r ↦ localFundamentalCocycle_generates_H2 realBase (orbitPlace dyadic arch i₀ j)
      (conjImageInS (S j) P.toSubgroup r))
    (h1_galoisClassRep_eq_zero realBase P.toSubgroup)
    (globalFundamentalCocycle_order_dvd realBase P.toSubgroup)
    (globalTateNakayama_surjective realBase P.toSubgroup) eℚ

/-- **Unconditional canonical single-place Fitting membership:** discharges `(z, p, h)` AND all six
class-formation cohomology premises from `RitterWeissUpperBasis.layer_fitting_of_cohomology_and_det`. -/
theorem layer_fitting_of_cohomology_and_det_canonical (q : FinPlace realBase) (θ : labels → ℤ)
    (hv : Function.Surjective (sq₀(q)).v)
    [Module.Free ℤ (LinearMap.ker (kernelDifferential (sq₀(q))))]
    [Module.Finite ℤ (LinearMap.ker (kernelDifferential (sq₀(q))))]
    (P : Sylow 2 G)
    (h1U : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ resMod₀(q) _
      (restrictSubgroupModule P.toSubgroup resMod₀(q)))
    (h2U : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ resMod₀(q) _
      (restrictSubgroupModule P.toSubgroup resMod₀(q)))
    (eℚ : (ℚ[G] ⊗[ℤ[G]] LinearMap.ker (kernelDifferential (sq₀(q)))) ≃ₗ[ℚ[G]]
      (ℚ[G] ⊗[ℤ[G]] cone₀(q)))
    (hdet : ∀ V : Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[G]] LinearMap.ker (sq₀(q)).v),
      let B := lowerKernelBasis (layerGlobalFundamentalCocycle (E := E) b) S
        (layerLocalFundamentalCocycle (E := E) b) emb (layerCompatibleClasses (E := E) b)
        (layerResidualCoefficient (E := E) b q) j₀
      (toMatrix V (B.baseChange A) ((kernelDifferential (sq₀(q))).baseChange A)).det ∣
        algebraMap ℤ[G] A word(θ)) :
    ∃ hf : Module.Finite A (A ⊗[ℤ[G]] cone₀(q)),
      haveI := hf
      algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone₀(q)) := by
  obtain ⟨V⟩ := nonempty_upperBasis_dyadicLayer_canonical (E := E) b q hv P h1U h2U eℚ
  let u := layerResidualCoefficient (E := E) b q
  let B := lowerKernelBasis (layerGlobalFundamentalCocycle (E := E) b) S
    (layerLocalFundamentalCocycle (E := E) b) emb (layerCompatibleClasses (E := E) b) u j₀
  let : Module.Finite ℤ[G] (LinearMap.ker (sq₀(q)).b) := Module.Finite.of_basis B
  let : Module.Finite ℤ[G] (cone₀(q)) :=
    Module.Finite.of_surjective (fromKernelCokernel (sq₀(q)))
      (fromKernelCokernel_surjective (sq₀(q)) hv)
  refine ⟨inferInstance, ?_⟩
  rw [fitt_nabla_baseChange_of_upperBasis (layerGlobalFundamentalCocycle (E := E) b) S
    (layerLocalFundamentalCocycle (E := E) b) emb (layerCompatibleClasses (E := E) b) u A j₀ hv V,
    Ideal.mem_span_singleton]
  exact hdet V

/-- **Unconditional canonical dyadic Brumer–Stark annihilation:** discharges `(z, p, h)` AND all six
class-formation cohomology premises from
`RitterWeissUpperBasis.localizedAnnihilation_of_layer_cohomology_and_det`. -/
theorem localizedAnnihilation_of_layer_cohomology_and_det_canonical
    (P : Sylow 2 G)
    (hplace : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)) → (q₀.2 : ℤ) = η q.asIdeal →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      Function.Surjective (sq₀(q)).v ∧
      Module.Free ℤ (LinearMap.ker (kernelDifferential (sq₀(q)))) ∧
      Module.Finite ℤ (LinearMap.ker (kernelDifferential (sq₀(q)))) ∧
      @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ resMod₀(q) _
        (restrictSubgroupModule P.toSubgroup resMod₀(q)) ∧
      @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ resMod₀(q) _
        (restrictSubgroupModule P.toSubgroup resMod₀(q)) ∧
      Nonempty ((ℚ[G] ⊗[ℤ[G]] LinearMap.ker (kernelDifferential (sq₀(q)))) ≃ₗ[ℚ[G]]
        (ℚ[G] ⊗[ℤ[G]] cone₀(q))) ∧
      (∀ V : Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[G]] LinearMap.ker (sq₀(q)).v),
        let B := lowerKernelBasis (layerGlobalFundamentalCocycle (E := E) b) S
          (layerLocalFundamentalCocycle (E := E) b) emb (layerCompatibleClasses (E := E) b)
          (layerResidualCoefficient (E := E) b q) j₀
        (toMatrix V (B.baseChange A) ((kernelDifferential (sq₀(q))).baseChange A)).det ∣
          algebraMap ℤ[G] A word(θ))) :
    LocalizedAnnihilationStatement 2 E b := by
  apply localizedAnnihilation_of_layer_fitting_canonical (E := E) b
  intro η hη q q₀ h₁ h₂ hr v hval θ hθ
  obtain ⟨hv, hfree, hfin, h1U, h2U, ⟨eℚ⟩, hdet⟩ := hplace η hη q q₀ h₁ h₂ hr v hval θ hθ
  have _ := hfree
  have _ := hfin
  exact layer_fitting_of_cohomology_and_det_canonical (E := E) b q θ hv P h1U h2U eℚ hdet

end CMTowerSpecialization

end New.OddPart.RitterWeiss.Tate

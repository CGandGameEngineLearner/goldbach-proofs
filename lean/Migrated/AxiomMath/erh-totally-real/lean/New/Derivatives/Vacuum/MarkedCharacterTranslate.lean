import New.Derivatives.Vacuum.MarkedBezoutWildTranslate
import New.Derivatives.Vacuum.MarkedPrincipalTranslateComparison

/-! # Character specialization of the corrected principal theta translations -/

noncomputable section
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory
open scoped MonoidalCategory

namespace New.IsGroupBaseChange

/-- A section of the base map specializes universal group points linearly. The
translated section of the cartesian square is exactly translation by the
specialized point, including for a nonreduced change of base. -/
theorem characterSpecialization {O : Type} [Ring O] {S T : Scheme} {u : T ⟶ S}
    {A : Over S} {Z : Over T} [AddObj A] [AddObj Z] [ModuleObj O A] [ModuleObj O Z]
    {π : (Over.map u).obj Z ⟶ A} (bc : IsGroupBaseChange (R := O) u π)
    (e : S ⟶ T) (split : e ≫ u = 𝟙 S) (s : A.left ⟶ Z.left)
    (fst : s ≫ π.left = 𝟙 A.left) (snd : s ≫ Z.hom = A.hom ≫ e) :
    ∃ ev : (𝟙_ (Over T) ⟶ Z) →ₗ[O] (𝟙_ (Over S) ⟶ A),
      (∀ t, (ev t).left = e ≫ t.left ≫ π.left) ∧
      ∀ t, s ≫ (translation t).left ≫ π.left = (translation (ev t)).left := by
  let i : 𝟙_ (Over S) ⟶ (Over.map u).obj (𝟙_ (Over T)) := Over.homMk e (by simpa using split)
  let ev : (𝟙_ (Over T) ⟶ Z) →ₗ[O] (𝟙_ (Over S) ⟶ A) :=
    { toFun := fun t ↦ i ≫ bc.pointEquiv t
      map_add' := fun x y ↦ by rw [map_add,comp_add]
      map_smul' := fun a t ↦ by rw [map_smul,ModuleObj.comp_smul]; rfl }
  have read (t) : (ev t).left = e ≫ t.left ≫ π.left := rfl
  refine ⟨ev, read, fun t ↦ ?_⟩
  let W := Over.mk (A.hom ≫ e)
  let w : W ⟶ Z := Over.homMk s snd
  let k : A ⟶ (Over.map u).obj W := Over.homMk (𝟙 _) (by
    change 𝟙 A.left ≫ (A.hom ≫ e) ≫ u = A.hom
    simp [Category.assoc, split])
  have lin (r : W ⟶ Z) : (k ≫ bc.pointEquiv r).left = r.left ≫ π.left := by
    change 𝟙 _ ≫ r.left ≫ π.left = _
    rw [Category.id_comp]
  have base : k ≫ bc.pointEquiv w = 𝟙 A := Over.OverMorphism.ext ((lin w).trans fst)
  have pt : k ≫ bc.pointEquiv (toUnit W ≫ t) = toUnit A ≫ ev t := by
    apply Over.OverMorphism.ext
    rw [lin]
    change ((A.hom ≫ e) ≫ t.left) ≫ π.left = A.hom ≫ (ev t).left
    simp only [read,Category.assoc]
  have sum : k ≫ bc.pointEquiv (w ≫ translation t) = translation (ev t) := by
    rw [show w ≫ translation t = w + toUnit W ≫ t by simp [translation,comp_add],map_add,comp_add,base,pt]
  calc s ≫ (translation t).left ≫ π.left = (w ≫ translation t).left ≫ π.left := (Category.assoc ..).symm
       _ = (k ≫ bc.pointEquiv (w ≫ translation t)).left := (lin _).symm
       _ = (translation (ev t)).left := congrArg (fun f : A ⟶ A ↦ f.left) sum

end New.IsGroupBaseChange

namespace New.DiagonalizableSectionWeights

open Variety

/-- An actual universal line lift becomes a linear integral theta lift when
specialized at a character. Both the CM correction and the translation survive
specialization with their original signs. -/
theorem characterTranslateLift {O R H : Type} [Ring O] [CommRing R] [CommGroup H]
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A] [ModuleObj O A] {I : Type}
    (L : LineBundle A.left I) (χ : H →* R) :
    let C := MonoidAlgebra R H
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := Limits.pullback.fst A.hom u
    let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
    letI : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
    ∃ ev : (𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z) →ₗ[O] (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A),
      (∀ t, (ev t).left = specMap (MonoidAlgebra.lift R R H χ).toRingHom ≫ t.left ≫ j) ∧
      ∀ (a : O) (t : 𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z)
        (U : Module.End C ((L.pull j).H0 C)), IsTranslationLift (L.pull j) (a • t) U →
        ∃ V : Module.End R (L.H0 R), IsTranslationLift L (a • ev t) V ∧
          ∀ v, V v = sectionAtCharacter j cart L χ (universalTranslate j cart L U v) := by
  intro C u Z j cart
  let : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
  let e := specMap (MonoidAlgebra.lift R R H χ).toRingHom
  have eq₀ : e ≫ u = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (MonoidAlgebra.lift R R H χ).comp_algebraMap
  let q := characterPoint j cart χ
  have fst : q ≫ j = 𝟙 _ := cart.lift_fst _ _ _
  have snd : q ≫ Z.hom = A.hom ≫ e := cart.lift_snd _ _ _
  let bc := isGroupBaseChange_counit (O := O) (A := A) u
  obtain ⟨ev,read,geo⟩ := bc.characterSpecialization e eq₀ q fst snd
  refine ⟨ev,read,fun a t U lift ↦ ?_⟩
  let V : Module.End R (L.H0 R) :=
    { toFun := fun v ↦ sectionAtCharacter j cart L χ (universalTranslate j cart L U v)
      map_add' := fun v w ↦ by simp only [sectionAtCharacter, universalTranslate, map_add]
      map_smul' := fun r v ↦ by
        simp only [sectionAtCharacter, universalTranslate, map_smulₛₗ]
        change (MonoidAlgebra.lift R R H χ) (algebraMap R C r) • _ = r • _
        rw [(MonoidAlgebra.lift R R H χ).commutes]
        rfl }
  refine ⟨V,?_,fun _ ↦ rfl⟩
  have congr := geo (a • t)
  rw [map_smul] at congr
  have hV := specializedTranslate_isSectionLift j cart L U (translation (a • t)) lift χ
  change IsSectionLift L L (q ≫ (translation (a • t)).left ≫ j) V at hV
  change IsSectionLift L L (translation (a • ev t)).left V
  have hg : q ≫ (translation (a • t)).left ≫ j = (translation (a • ev t)).left := congr
  rw [← hg]
  exact hV

end New.DiagonalizableSectionWeights

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory.Limits NumberField New New.Variety New.GeneralLevelSurj New.DiagonalizableSectionWeights

/-- For each specified universal target displacement in the marked adjoint
kernel, lift it integrally on the universal wild character scheme. At every
character this agrees, on the primitive principal pullback, up to an integral
unit with any individually signed theta lift having the same β-image. -/
theorem MarkedPrincipalCMStage.principalWildTranslateComparison
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)] :
    let b := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let n := p₀ * p₁
    let H := Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)
    let R := embValRing (p := p)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let σ := F.val.toRingHom
    let D := G.principal
    let M := D.model G.parallelogram
    let A := placeModel σ M p
    let L : LineBundle A.left _ := placeLine σ M p n
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
    letI : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
    let g : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left
    let red := pullSections (X := A) (X' := specialFibre σ M p) (L := L)
      (IsLocalRing.residue R) (fibreToPlace_isPullback σ M p).w rfl
    ∃ (pull : D.line.H0 (𝓞 F) → L.H0 R), IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧
      red (pull (D.basis ())) ≠ 0 ∧ ∃ a : 𝓞 (P.E s),
      ∀ t : 𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z, star b • t = 0 →
      ∃ U : Module.End C ((L.pull j).H0 C), IsTranslationLift (L.pull j) (a • t) U ∧
        ∀ h : H, let χ := integralEvaluation (p := p) h
          ∀ (y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A),
          (b • y).left = specMap (MonoidAlgebra.lift R R (H →* ℂˣ) χ).toRingHom ≫ t.left ≫ j →
          ∀ (V : Module.End R (L.H0 R)), IsTranslationLift L y V →
          ∃ c : Rˣ, ∀ v, sectionAtCharacter j cart L χ (universalTranslate j cart L U (pull v)) =
              (c : R) • V (pull v) := by
  intro b n H R C σ D M A L u Z j cart
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  let : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
  intro g red
  have norm : b * star b = (n : 𝓞 (P.E s)) := by
    rw [show star b = _ from algebraMap_star_F_E P s β]
    simpa only [map_mul, map_natCast] using congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hβ_norm
  have nonzero : b ≠ 0 := by
    intro hb
    have hn : (n : 𝓞 (P.E s)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero)
    exact hn (by rw [← norm,hb,zero_mul])
  obtain ⟨_,_,_,_,_,pull,base,primitive⟩ := G.integralLevelIsogeny b nonzero norm p
  obtain ⟨a,coherent⟩ := G.adjointWildUniversalLifts hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  refine ⟨pull,base,primitive,a,fun t ht ↦ ?_⟩
  obtain ⟨preimage,_,_,_,U,lift⟩ := coherent t ht
  refine ⟨U,lift,fun h ↦ ?_⟩
  intro χ y eqTarget V hV
  obtain ⟨ev,read,specialize⟩ := characterTranslateLift (O := 𝓞 (P.E s)) A L χ
  obtain ⟨W,hW,reads⟩ := specialize a t U lift
  have equal : b • (a • ev t) = b • y := by
    calc b • (a • ev t) = ev (b • (a • t)) := by simp only [map_smul]
         _ = ev t := congrArg ev preimage
         _ = b • y := Over.OverMorphism.ext ((read t).trans eqTarget.symm)
  obtain ⟨c,hc⟩ := G.principalTranslate_unit_of_sameTarget b p n pull base (a • ev t) y equal W V hW hV
  exact ⟨c,fun v ↦ (reads (pull v)).symm.trans (hc v)⟩

end ERH.VacuumDescent.CubicalFibreModel

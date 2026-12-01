import New.Derivatives.Vacuum.SignedPlaceIdealQuotient
import New.Derivatives.Vacuum.MarkedStageIdealKernel
import New.Derivatives.Vacuum.PhysicalSignedFrame
import New.Derivatives.Vacuum.IntegralCMStageCyclicLie
import New.Reduction.PhysicalMarkedThetaPowers
import New.Derivatives.Vacuum.MarkedFibreDimension
import Lib.Shimura.AbelianScheme.GlobalGoodModel
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.PhysicalCMInertiaField
import New.Derivatives.Vacuum.PhysicalCMNumberFieldModel
import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Vacuum.PhysicalHalfIdealSignedStage
import New.Derivatives.Vacuum.SignedDivisionCommutator
import New.Derivatives.Vacuum.SignedLineNumberFieldDescent
import New.Derivatives.Vacuum.StageThetaUpper
import New.Derivatives.Vacuum.TranslatedGraphPolarization
import New.Derivatives.Vacuum.VacuumFromOneStage

/-!
# Global integral CM stages, `ThetaModel`, and `HasIntegralVacuum` from local good models

This file instantiates global abelian-scheme and line-bundle gluing
(`GlobalGoodLineBundle`, `CMGaloisArithmeticModel`, `IntegralReferenceLine`,
`CubeDedekindUniqueness`, `GlobalGoodModel`, `CartierDivisorDescent`,
`SignedLineNumberFieldDescent`) with the local good models of a number-field fibre `X / K` of
`P.cmVariety s`, unconditionally discharging the generic-fibre reference line `h_ref` and complex
`CubeLaw`, constructing `MarkedPrincipalCMStage P s M` via
`TranslatedGraphPolarization.exists_principalCMGraph_of_translatedReference`, and feeding the
resulting object directly into `carbon-24`'s `GeneralThetaModel` and `VacuumFromOneStage`:

* `ERH.VacuumDescent.CubicalFibreModel.exists_cmVariety_integral_group_and_referenceLine_of_completed_models`
* `ERH.VacuumDescent.CubicalFibreModel.exists_cmVariety_integral_group_and_signedLine_of_completed_models`
* `ERH.VacuumDescent.CubicalFibreModel.exists_markedPrincipalCMStage_of_completed_models`
* `ERH.VacuumDescent.CubicalFibreModel.exists_thetaModel_of_completed_models`
* `ERH.VacuumDescent.CubicalFibreModel.hasIntegralVacuum_of_one_stage_completed_models`
* `ERH.VacuumDescent.CubicalFibreModel.hasIntegralVacuum_of_completed_models`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry NumberField MvPowerSeries New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma isLinearInv {S : Scheme.{0}} {R : Type} [Ring R] {A B : Over S}
    [AddObj A] [AddObj B] [ModuleObj R A] [ModuleObj R B] (e : A ≅ B) [IsLinear (R := R) e.hom] :
    IsLinear (R := R) e.inv :=
  { toIsAddMonHom := inferInstance
    smul_id_comp := fun a ↦ by
      rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          IsLinear.smul_comp, Iso.inv_hom_id] }

/-- **Global integral CM abelian scheme + rigidified integral reference line from completed local
models:** given a number-field fibre `X / K` of `P.cmVariety s` with `𝓞 (P.E s)`-action, completed
good models at all finite places of `K`, and a line bundle `N_K` on `X`, constructs:
* an embedded number field `T ≥ K`,
* a global abelian scheme `A / Spec (𝓞 T)` with `[IsAbelianScheme A]` and `[ModuleObj (𝓞 (P.E s)) A]`,
* an `𝓞 (P.E s)`-linear complex-fibre isomorphism `e : P.cmVariety s ≅ A_ℂ`, and
* a global rigidified line bundle `R` on `A` whose complex-fibre pullback matches `N_K` pulled back
  to `A_ℂ` via `e.inv.left ≫ p.left`. -/
theorem exists_cmVariety_integral_group_and_referenceLine_of_completed_models
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    {J₀ : Type} (N_K : LineBundle X.left J₀) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : K ≤ T)
      (A : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme A)
      (_ : ModuleObj (𝓞 (P.E s)) A)
      (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj A)
      (J : Type) (R : LineBundle A.left J),
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧
      (R.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).picClass =
        (N_K.pull (e.inv.left ≫ p.left)).picClass := by
  obtain ⟨L, _, _, _, _, G, _, _, eG, hlin⟩ :=
    ModelDescent.exists_global_model_of_completed_models X good
  let σ : L →ₐ[K] ℂ := IsAlgClosed.lift
  let jEmb := σ.restrictScalars ℚ
  let T : IntermediateField ℚ ℂ := jEmb.fieldRange
  let iEquiv : L ≃ₐ[ℚ] T := jEmb.equivFieldRange
  have : FiniteDimensional ℚ T := Module.Finite.equiv iEquiv.toLinearEquiv
  let _ : NumberField T := ⟨⟩
  have hKT : K ≤ T := fun a ha ↦ ⟨algebraMap K L ⟨a, ha⟩, σ.commutes _⟩
  let g : Spec (CommRingCat.of (𝓞 T)) ⟶ Spec (CommRingCat.of (𝓞 L)) :=
    specMap (RingOfIntegers.mapRingHom iEquiv.toRingHom)
  let A : Over (Spec (CommRingCat.of (𝓞 T))) := (Over.pullback g).obj G
  let bKL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) := specMap (algebraMap K L)
  let bOL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (𝓞 L)) := specMap (algebraMap (𝓞 L) L)
  let X_L := (Over.pullback bKL).obj X
  let G_L := (Over.pullback bOL).obj G
  let p_LK : X_L.left ⟶ X.left := ((Over.mapPullbackAdj bKL).counit.app X).left
  let N_GL : LineBundle G_L.left J₀ := N_K.pull (eG.hom.left ≫ p_LK)
  have hpb_G : IsPullback ((Over.mapPullbackAdj bOL).counit.app G).left G_L.hom G.hom bOL :=
    IsPullback.of_hasPullback G.hom bOL
  obtain ⟨J, R_G, -, -, hRG_gen, -⟩ :=
    exists_integralLine_of_genericLine G ((Over.mapPullbackAdj bOL).counit.app G).left G_L.hom
      hpb_G N_GL
  let R : LineBundle A.left J := R_G.pull ((Over.mapPullbackAdj g).counit.app G).left
  obtain ⟨q, hq, hq_fac⟩ := ModelDescent.factor_linear_base_change (specMap σ.toRingHom) bKL
    (ModelDescent.spMap_comp_eq σ.comp_algebraMap) hp
  have hi : IsLinear (R := 𝓞 (P.E s)) eG.inv := isLinearInv eG
  have : IsLinear (R := 𝓞 (P.E s)) eG.symm.hom := hi
  let cG := Variety.isGroupBaseChange_counit (A := G) (O := 𝓞 (P.E s)) bOL
  let qG := ModelDescent.transport_linear_base_change hq eG.symm
  obtain ⟨mG, hG, hmG⟩ := ModelDescent.compose_linear_base_changes rfl qG cG
  have hw : complexBase T.val.toRingHom ≫ g = specMap σ.toRingHom ≫ bOL :=
    (ModelDescent.spMap_comp_eq (f := RingOfIntegers.mapRingHom iEquiv.toRingHom)
      (h := σ.toRingHom.comp (algebraMap (𝓞 L) L)) rfl).trans
      (ModelDescent.spMap_comp_eq rfl).symm
  obtain ⟨mA, hA, hmA⟩ := ModelDescent.factor_linear_base_change (complexBase T.val.toRingHom) g hw hG
  let cA := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) (complexBase T.val.toRingHom)
  obtain ⟨e, he_lin, he_comm⟩ := ModelDescent.exists_linearIso_over_model hA cA
  have hcomp_R :
      ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left ≫
        ((Over.mapPullbackAdj g).counit.app G).left =
      e.inv.left ≫ q.left ≫ eG.inv.left ≫ ((Over.mapPullbackAdj bOL).counit.app G).left := by
    have h1 : e.hom.left ≫ ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left =
        mA.left := congrArg CommaMorphism.left he_comm
    have h2 : e.hom.left ≫
        (((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left ≫
          ((Over.mapPullbackAdj g).counit.app G).left) =
        q.left ≫ eG.inv.left ≫ ((Over.mapPullbackAdj bOL).counit.app G).left := by
      rw [← Category.assoc, h1]
      change mA.left ≫ pullback.fst G.hom g = _
      rw [hmA, hmG]
      rfl
    have h3 := congrArg (e.inv.left ≫ ·) h2
    rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp] at h3
    exact h3
  have hcomp_X : (e.inv.left ≫ q.left ≫ eG.inv.left) ≫ (eG.hom.left ≫ p_LK) = e.inv.left ≫ p.left := by
    have hinv_hom : eG.inv.left ≫ eG.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, Iso.inv_hom_id]; rfl
    calc (e.inv.left ≫ q.left ≫ eG.inv.left) ≫ (eG.hom.left ≫ p_LK)
        = e.inv.left ≫ q.left ≫ (eG.inv.left ≫ eG.hom.left) ≫ p_LK := by simp only [Category.assoc]
      _ = e.inv.left ≫ q.left ≫ p_LK := by rw [hinv_hom, Category.id_comp]
      _ = e.inv.left ≫ (q.left ≫ pullback.fst X.hom bKL) := rfl
      _ = e.inv.left ≫ p.left := by rw [hq_fac]
  have hpic : (R.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).picClass =
      (N_K.pull (e.inv.left ≫ p.left)).picClass := by
    change ((R_G.pull ((Over.mapPullbackAdj g).counit.app G).left).pull
      ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).picClass = _
    rw [← LineBundle.pull_comp, hcomp_R]
    have hassoc :
        e.inv.left ≫ q.left ≫ eG.inv.left ≫ ((Over.mapPullbackAdj bOL).counit.app G).left =
        (e.inv.left ≫ q.left ≫ eG.inv.left) ≫ ((Over.mapPullbackAdj bOL).counit.app G).left := by
      simp only [Category.assoc]
    rw [hassoc, LineBundle.pull_comp, ← Pic.pull_picClass, hRG_gen]
    change (N_GL.pull (e.inv.left ≫ q.left ≫ eG.inv.left)).picClass = _
    dsimp only [N_GL]
    rw [← LineBundle.pull_comp, hcomp_X]
  exact ⟨T, inferInstance, hKT, A, inferInstance, inferInstance, e, J, R, he_lin, hpic⟩

/-- Completed good models and a generic reference in the named signed class
give cofinal integral stages with every half-division reading in the coefficient
field. The signed line's cube law supplies the cube law of the reference. -/
theorem exists_integralCMStage_of_completed_models_on_signedClass
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    {J₀ : Type} (N : LineBundle X.left J₀)
    (x : ComplexPoint (P.cmVariety s))
    (cls : (physicalSignedLine P s).line.picClass = ((N.pull p.left).pull (translation x).left).picClass)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        ∃ G : IntegralCMStage P s M, G.HasHalfReadings := by
  obtain ⟨T, _, hKT, A, _, _, e, J, R, lin, fibre⟩ :=
    exists_cmVariety_integral_group_and_referenceLine_of_completed_models P s X hp good N
  let : IsLinear (R := 𝓞 (P.E s)) e.hom := lin
  let q := x ≫ e.hom
  have nat : (translation x).left ≫ e.hom.left = e.hom.left ≫ (translation q).left := by
    apply congrArg CommaMorphism.left (show translation x ≫ e.hom = e.hom ≫ translation q from ?_)
    change (𝟙 _ + _) ≫ _ = _ ≫ (𝟙 _ + _)
    rw [AddMonObj.add_comp, AddMonObj.comp_add, Category.id_comp, Category.comp_id]
    simp [q]
  have comm : e.inv.left ≫ (translation x).left = (translation q).left ≫ e.inv.left := by
    have inv : e.hom.left ≫ e.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
    have inv' : e.inv.left ≫ e.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id]; rfl
    calc e.inv.left ≫ (translation x).left =
          e.inv.left ≫ (translation x).left ≫ e.hom.left ≫ e.inv.left := by rw [inv, Category.comp_id]
      _ = _ := by rw [← Category.assoc (translation x).left, nat]; simp only [Category.assoc]
                  rw [← Category.assoc, inv', Category.id_comp]
  have compare : ((physicalSignedModel P s).line.pull e.inv.left).picClass =
      ((R.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).pull
        (translation q).left).picClass := by
    change ((physicalSignedLine P s).line.pull e.inv.left).picClass = _
    rw [← Pic.pull_picClass, cls, ← Pic.pull_picClass (R.pull _) (translation q).left, fibre]
    simp only [Pic.pull_picClass, ← LineBundle.pull_comp]
    rw [← Category.assoc, comm, Category.assoc]
  obtain ⟨F, nf, tF, cF, stages⟩ :=
    exists_integralCMStage_over_physicalSignedLine P s A e R ⟨q, compare⟩ coeff
  exact ⟨F, nf, hKT.trans tF, cF, fun M _ ext ↦ (stages M ext).imp (fun _ hg ↦ hg.2.1)⟩

/-- An effective generic reference with the marked division pairing supplies
the signed translation class on the physical complex fibre. -/
theorem exists_integralCMStage_of_completed_models_of_markedFibrePairing
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    {J : Type} (N : LineBundle X.left J)
    (par : Pic.ParallelogramLaw (A := P.cmVariety s) (N.pull p.left).picClass)
    (mark : HasMarkedFibrePairing (P.cmVarietyUniformisation s) (N.pull p.left))
    (t : LineBundle.H0 (X := (P.cmVariety s).left) (N.pull p.left) ℂ) (ht : t ≠ 0)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        ∃ G : IntegralCMStage P s M, G.HasHalfReadings := by
  obtain ⟨γ, _, cls, _⟩ := exists_numberField_signedLine_of_markedFibrePairing P s X hp N par mark t ht
  exact exists_integralCMStage_of_completed_models_on_signedClass P s X hp good N
    ((P.cmVarietyUniformisation s).expMap (realImage γ)) cls.symm coeff

/-- **Global integral CM abelian scheme + integral cubical signed theta line bundle from completed
local models (UNCONDITIONAL in the line bundle — ZERO `h_ref`, ZERO `CubeLaw` hypothesis!):**
given a number-field fibre `X / K` of `P.cmVariety s` with `𝓞 (P.E s)`-action and completed good
models at all finite places of `K`, descends the signed cubical line bundle `L_cm` to a finite
extension `K' / K` via `SignedLineNumberFieldDescent`, glues the local models over `T₀ ≥ K`,
base-changes the integral model to the compositum `T := T₀ ⊔ K'`, and extends the descended line
bundle to a global line bundle `R` on `A / Spec (𝓞 T)` with `R.picClass.CubeLaw` and exact
complex-fibre match `(R.pull π_ℂ).picClass = (L_cm.pull e.inv.left).picClass`. -/
theorem exists_cmVariety_integral_group_and_signedLine_of_completed_models
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v) :
    ∃ (I : Type) (_ : Fintype I) (L_cm : LineBundle (P.cmVariety s).left I)
      (T : IntermediateField ℚ ℂ) (_ : NumberField T) (_ : K ≤ T)
      (A : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme A)
      (_ : ModuleObj (𝓞 (P.E s)) A)
      (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj A)
      (J : Type) (R : LineBundle A.left J),
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧
      L_cm.picClass.CubeLaw ∧
      HasPolarizedProjectivePower (E := P.E s) L_cm
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 ∧
      (L_cm.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L_cm ∧
      R.picClass.CubeLaw ∧
      (R.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).picClass =
        (L_cm.pull e.inv.left).picClass := by
  -- Step 1: unconditionally descend `L_cm` on `P.cmVariety s` to `N` on `X_{K'}` over `K' ≥ K`:
  obtain ⟨I, hIfin, L_cm, K', _, hKK', J₀, N, p', hcube_L, -, hpow_L, hsym_L, hp'_π, hp'_hom, hN_pic⟩ :=
    exists_signedCubicalVacuum_numberField_descent P s X hp
  -- Step 2: glue the completed good models of `X / K` to a global abelian scheme `G / Spec (𝓞 L)`:
  obtain ⟨L, _, _, _, _, G, _, _, eG, hlin⟩ :=
    ModelDescent.exists_global_model_of_completed_models X good
  let σ : L →ₐ[K] ℂ := IsAlgClosed.lift
  let jEmb := σ.restrictScalars ℚ
  let T₀ : IntermediateField ℚ ℂ := jEmb.fieldRange
  let iEquiv : L ≃ₐ[ℚ] T₀ := jEmb.equivFieldRange
  have : FiniteDimensional ℚ T₀ := Module.Finite.equiv iEquiv.toLinearEquiv
  let _ : NumberField T₀ := ⟨⟩
  have hKT₀ : K ≤ T₀ := fun a ha ↦ ⟨algebraMap K L ⟨a, ha⟩, σ.commutes _⟩
  -- Step 3: form the compositum `T := T₀ ⊔ K'` inside `ℂ` and base-change `G` to `A / Spec (𝓞 T)`:
  let T : IntermediateField ℚ ℂ := T₀ ⊔ K'
  have : FiniteDimensional ℚ T := IntermediateField.finiteDimensional_sup T₀ K'
  let _ : NumberField T := ⟨⟩
  have hT₀T : T₀ ≤ T := le_sup_left
  have hK'T : K' ≤ T := le_sup_right
  have hKT : K ≤ T := hKT₀.trans hT₀T
  let jLT : L →+* T := (IntermediateField.inclusion hT₀T).toRingHom.comp iEquiv.toRingHom
  have hT_jLT : T.val.toRingHom.comp jLT = σ.toRingHom := RingHom.ext fun _ ↦ rfl
  let g : Spec (CommRingCat.of (𝓞 T)) ⟶ Spec (CommRingCat.of (𝓞 L)) :=
    specMap (RingOfIntegers.mapRingHom jLT)
  let A : Over (Spec (CommRingCat.of (𝓞 T))) := (Over.pullback g).obj G
  let bKL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) := specMap (algebraMap K L)
  let bKK' : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K) :=
    specMap (IntermediateField.inclusion hKK').toRingHom
  let bOL : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (𝓞 L)) := specMap (algebraMap (𝓞 L) L)
  let bOT : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (𝓞 T)) := specMap (algebraMap (𝓞 T) T)
  let X_L := (Over.pullback bKL).obj X
  let X' := (Over.pullback bKK').obj X
  let G_L := (Over.pullback bOL).obj G
  let A_T := (Over.pullback bOT).obj A
  let A_ℂ := (Over.pullback (complexBase T.val.toRingHom)).obj A
  let p_LK : X_L.left ⟶ X.left := ((Over.mapPullbackAdj bKL).counit.app X).left
  let π_X' : X'.left ⟶ X.left := ((Over.mapPullbackAdj bKK').counit.app X).left
  -- Step 4: construct the `𝓞 (P.E s)`-linear complex-fibre isomorphism `e : P.cmVariety s ≅ A_ℂ`:
  obtain ⟨q, hq, hq_fac⟩ := ModelDescent.factor_linear_base_change (specMap σ.toRingHom) bKL
    (ModelDescent.spMap_comp_eq σ.comp_algebraMap) hp
  have hi : IsLinear (R := 𝓞 (P.E s)) eG.inv := isLinearInv eG
  have : IsLinear (R := 𝓞 (P.E s)) eG.symm.hom := hi
  let cG := Variety.isGroupBaseChange_counit (A := G) (O := 𝓞 (P.E s)) bOL
  let qG := ModelDescent.transport_linear_base_change hq eG.symm
  obtain ⟨mG, hG, hmG⟩ := ModelDescent.compose_linear_base_changes rfl qG cG
  have hw : complexBase T.val.toRingHom ≫ g = specMap σ.toRingHom ≫ bOL :=
    (ModelDescent.spMap_comp_eq (f := RingOfIntegers.mapRingHom jLT)
      (h := σ.toRingHom.comp (algebraMap (𝓞 L) L)) (RingHom.ext fun x ↦ by
        change T.val (jLT (algebraMap (𝓞 L) L x)) = σ (algebraMap (𝓞 L) L x)
        exact RingHom.congr_fun hT_jLT _)).trans
      (ModelDescent.spMap_comp_eq rfl).symm
  obtain ⟨mA, hA, hmA⟩ := ModelDescent.factor_linear_base_change (complexBase T.val.toRingHom) g hw hG
  let cA := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) (complexBase T.val.toRingHom)
  obtain ⟨e, he_lin, he_comm⟩ := ModelDescent.exists_linearIso_over_model hA cA
  have hcomp_R :
      ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left ≫
        ((Over.mapPullbackAdj g).counit.app G).left =
      e.inv.left ≫ q.left ≫ eG.inv.left ≫ ((Over.mapPullbackAdj bOL).counit.app G).left := by
    have h1 : e.hom.left ≫ ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left =
        mA.left := congrArg CommaMorphism.left he_comm
    have h2 : e.hom.left ≫
        (((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left ≫
          ((Over.mapPullbackAdj g).counit.app G).left) =
        q.left ≫ eG.inv.left ≫ ((Over.mapPullbackAdj bOL).counit.app G).left := by
      rw [← Category.assoc, h1]
      change mA.left ≫ pullback.fst G.hom g = _
      rw [hmA, hmG]
      rfl
    have h3 := congrArg (e.inv.left ≫ ·) h2
    rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp] at h3
    exact h3
  have hcomp_X : (e.inv.left ≫ q.left ≫ eG.inv.left) ≫ (eG.hom.left ≫ p_LK) = e.inv.left ≫ p.left := by
    have hinv_hom : eG.inv.left ≫ eG.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, Iso.inv_hom_id]; rfl
    calc (e.inv.left ≫ q.left ≫ eG.inv.left) ≫ (eG.hom.left ≫ p_LK)
        = e.inv.left ≫ q.left ≫ (eG.inv.left ≫ eG.hom.left) ≫ p_LK := by simp only [Category.assoc]
      _ = e.inv.left ≫ q.left ≫ p_LK := by rw [hinv_hom, Category.id_comp]
      _ = e.inv.left ≫ (q.left ≫ pullback.fst X.hom bKL) := rfl
      _ = e.inv.left ≫ p.left := by rw [hq_fac]
  -- Step 5: map `A_T` to `X'` via `G_L ≅ X_L → X` and `Spec T → Spec K'`, and extend `N` to `A`:
  have hpb_GL : IsPullback ((Over.mapPullbackAdj bOL).counit.app G).left G_L.hom G.hom bOL :=
    IsPullback.of_hasPullback G.hom bOL
  have hpb_AT : IsPullback ((Over.mapPullbackAdj bOT).counit.app A).left A_T.hom A.hom bOT :=
    IsPullback.of_hasPullback A.hom bOT
  have hpb_X' : IsPullback π_X' X'.hom X.hom bKK' := IsPullback.of_hasPullback X.hom bKK'
  have hbOT_g : bOT ≫ g = specMap jLT ≫ bOL := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  let u_GL : A_T.left ⟶ G_L.left :=
    hpb_GL.lift
      (((Over.mapPullbackAdj bOT).counit.app A).left ≫ ((Over.mapPullbackAdj g).counit.app G).left)
      (A_T.hom ≫ specMap jLT) (by
        have h1 : ((Over.mapPullbackAdj bOT).counit.app A).left ≫ A.hom = A_T.hom ≫ bOT := hpb_AT.w
        have h2 : ((Over.mapPullbackAdj g).counit.app G).left ≫ G.hom = A.hom ≫ g :=
          (IsPullback.of_hasPullback G.hom g).w
        rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc, hbOT_g, ← Category.assoc])
  have hu_GL_fst : u_GL ≫ ((Over.mapPullbackAdj bOL).counit.app G).left =
      ((Over.mapPullbackAdj bOT).counit.app A).left ≫ ((Over.mapPullbackAdj g).counit.app G).left :=
    hpb_GL.lift_fst _ _ _
  have hu_GL_snd : u_GL ≫ G_L.hom = A_T.hom ≫ specMap jLT := hpb_GL.lift_snd _ _ _
  have hspec_K_eq : specMap jLT ≫ bKL = specMap (IntermediateField.inclusion hK'T).toRingHom ≫ bKK' := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ by
      apply T.val.injective
      change (T.val.toRingHom.comp jLT) (algebraMap K L x) = K.val x
      rw [hT_jLT]
      exact σ.commutes x)
  let ψ : A_T.left ⟶ X'.left :=
    hpb_X'.lift (u_GL ≫ eG.hom.left ≫ p_LK)
      (A_T.hom ≫ specMap (IntermediateField.inclusion hK'T).toRingHom) (by
        have heG_w : eG.hom.left ≫ X_L.hom = G_L.hom := Over.w eG.hom
        have hp_LK_w : p_LK ≫ X.hom = X_L.hom ≫ bKL := (IsPullback.of_hasPullback X.hom bKL).w
        rw [Category.assoc, Category.assoc, hp_LK_w, ← Category.assoc eG.hom.left, heG_w,
            ← Category.assoc, hu_GL_snd, Category.assoc, hspec_K_eq, ← Category.assoc])
  have hψ_fst : ψ ≫ π_X' = u_GL ≫ eG.hom.left ≫ p_LK := hpb_X'.lift_fst _ _ _
  have hψ_snd : ψ ≫ X'.hom = A_T.hom ≫ specMap (IntermediateField.inclusion hK'T).toRingHom :=
    hpb_X'.lift_snd _ _ _
  -- Lift `A_ℂ ⟶ A_T`:
  have hcb_T : complexBase T.val.toRingHom = specMap T.val.toRingHom ≫ bOT := by
    rw [← Spec.map_comp]; rfl
  let p_ℂ_AT : A_ℂ.left ⟶ A_T.left :=
    hpb_AT.lift ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left
      (A_ℂ.hom ≫ specMap T.val.toRingHom) (by
        have h : ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left ≫ A.hom =
            A_ℂ.hom ≫ complexBase T.val.toRingHom :=
          (IsPullback.of_hasPullback A.hom (complexBase T.val.toRingHom)).w
        rw [h, hcb_T, Category.assoc])
  have hpℂ_fst : p_ℂ_AT ≫ ((Over.mapPullbackAdj bOT).counit.app A).left =
      ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left :=
    hpb_AT.lift_fst _ _ _
  have hpℂ_snd : p_ℂ_AT ≫ A_T.hom = A_ℂ.hom ≫ specMap T.val.toRingHom := hpb_AT.lift_snd _ _ _
  -- Verify `p_ℂ_AT ≫ ψ = e.inv.left ≫ p'`:
  have hpℂ_uGL : p_ℂ_AT ≫ u_GL = e.inv.left ≫ q.left ≫ eG.inv.left := by
    apply hpb_GL.hom_ext
    · rw [Category.assoc, hu_GL_fst, ← Category.assoc, hpℂ_fst, hcomp_R, Category.assoc,
          Category.assoc]
    · rw [Category.assoc, hu_GL_snd, ← Category.assoc, hpℂ_snd, Category.assoc]
      have hspec_σ : specMap T.val.toRingHom ≫ specMap jLT = specMap σ.toRingHom := by
        rw [← Spec.map_comp]; rfl
      rw [hspec_σ]
      have h1 : eG.inv.left ≫ G_L.hom = X_L.hom := Over.w eG.inv
      have h2 : q.left ≫ X_L.hom = (P.cmVariety s).hom ≫ specMap σ.toRingHom := Over.w q
      have h3 : e.inv.left ≫ (P.cmVariety s).hom = A_ℂ.hom := Over.w e.inv
      rw [Category.assoc, Category.assoc, h1, h2, ← Category.assoc, h3]
  have hpℂ_ψ : p_ℂ_AT ≫ ψ = e.inv.left ≫ p' := by
    apply hpb_X'.hom_ext
    · rw [Category.assoc, hψ_fst, ← Category.assoc, hpℂ_uGL, hcomp_X, Category.assoc, hp'_π]
    · rw [Category.assoc, hψ_snd, ← Category.assoc, hpℂ_snd, Category.assoc,
          Category.assoc, hp'_hom, ← Category.assoc e.inv.left, Over.w e.inv]
      rw [← Spec.map_comp]
      rfl
  -- Extend `N.pull ψ` from `A_T` to `A` via `exists_integralLine_of_genericLine`:
  obtain ⟨J, R, -, -, hR_gen, -⟩ :=
    exists_integralLine_of_genericLine A ((Over.mapPullbackAdj bOT).counit.app A).left A_T.hom
      hpb_AT (N.pull ψ)
  have hR_fib :
      (R.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).picClass =
      (L_cm.pull e.inv.left).picClass := by
    rw [← hpℂ_fst, LineBundle.pull_comp, ← Pic.pull_picClass, hR_gen, Pic.pull_picClass,
        ← LineBundle.pull_comp, hpℂ_ψ, LineBundle.pull_comp, ← Pic.pull_picClass, hN_pic,
        Pic.pull_picClass]
  have hcube_fib :
      Pic.CubeLaw (A := A_ℂ)
        (R.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).picClass := by
    rw [hR_fib]
    intro S' y₁ y₂ y₃
    have hat (y : S' ⟶ A_ℂ) :
        Pic.atPoint (A := A_ℂ) (L_cm.pull e.inv.left).picClass y =
          Pic.atPoint (A := P.cmVariety s) L_cm.picClass (y ≫ e.inv) := by
      simp only [Pic.atPoint, Pic.pull_picClass, ← LineBundle.pull_comp, Over.comp_left]
    have hlaw := hcube_L (y₁ ≫ e.inv) (y₂ ≫ e.inv) (y₃ ≫ e.inv)
    have : IsLinear (R := 𝓞 (P.E s)) e.inv := isLinearInv e
    simp only [hat, add_comp, AddMonObj.zero_comp]
    exact hlaw
  have hcube_R : R.picClass.CubeLaw :=
    Pic.CubeLaw.of_pull_fibre (T.val.toRingHom.comp (algebraMap (𝓞 T) T))
      (T.val.toRingHom.injective.comp (IsFractionRing.injective (𝓞 T) T))
      (by
        change Pic.CubeLaw (A := A_ℂ)
          (R.picClass.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left)
        rw [Pic.pull_picClass]
        exact hcube_fib)
  exact ⟨I, hIfin, L_cm, T, inferInstance, hKT, A, inferInstance, inferInstance, e, J, R,
    he_lin, hcube_L, hpow_L, hsym_L, hcube_R, hR_fib⟩

/-- **Global `MarkedPrincipalCMStage` from a number-field fibre `X / K` of `P.cmVariety s` and
completed good local models at every prime of `K` (ZERO `h_ref`, ZERO `CubeLaw`, ZERO translation
hypothesis!):** eliminates ALL integral-model, integral-line, generic-fibre-line (`h_ref`),
`CubeLaw`, `PrincipalThetaModel`, `HasSignedThetaDivisor`, `Uniformisation`, `SignedCharts`, and
`s_geom` hypotheses in one step! -/
theorem exists_markedPrincipalCMStage_of_completed_models_unconditional
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        Nonempty (MarkedPrincipalCMStage P s M) := by
  obtain ⟨I, _, L_cm, T, _, hKT, A, _, _, e, J, R, he_lin, -, hpow, -, hcube_R, hR_fib⟩ :=
    exists_cmVariety_integral_group_and_signedLine_of_completed_models P s X hp good
  let A_ℂ := (Over.pullback (complexBase T.val.toRingHom)).obj A
  let π_ℂ := ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left
  have he_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ e.hom = x ≫ e.hom + y ≫ e.hom :=
    fun x y ↦ add_comp x y e.hom
  let u : Uniformisation A_ℂ (P.Φ s × Unit → ℂ) :=
    (P.cmVarietyUniformisation s).ofIso e he_add
  have hlat : u.lattice = realLattice (P.E s) Unit := P.lattice_cmVarietyUniformisation s
  have hcm : ∀ (a : 𝓞 (P.E s)) z, u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z := by
    intro a z
    change (P.cmVarietyUniformisation s).expMap (fun p ↦ Φ p.1 (a : P.E s) * z p) ≫ e.hom =
      a • ((P.cmVarietyUniformisation s).expMap z ≫ e.hom)
    rw [P.cmVarietyUniformisation_smul s a z, IsLinear.smul_comp]
  let N_ℂ : LineBundle A_ℂ.left I := L_cm.pull e.inv.left
  have href_A : N_ℂ.picClass = ((R.pull π_ℂ).pull (translation (0 : ComplexPoint A_ℂ)).left).picClass := by
    have htr0 : (translation (0 : ComplexPoint A_ℂ)).left = 𝟙 A_ℂ.left := by
      have h : translation (0 : ComplexPoint A_ℂ) = 𝟙 A_ℂ := by
        simp [translation, AddMonObj.comp_zero]
      exact congrArg CommaMorphism.left h
    rw [htr0]
    have h1 : ((R.pull π_ℂ).pull (𝟙 A_ℂ.left)).picClass = (R.pull π_ℂ).picClass := by
      rw [← Pic.pull_picClass]
      exact Pic.pull_id (R.pull π_ℂ).picClass
    rw [h1]
    exact hR_fib.symm
  have hpow_A : HasPolarizedProjectivePower (E := P.E s) N_ℂ (atGeneric (O := ℂ) u.expMap) 2 := by
    obtain ⟨J_p, M_p, θ_p, B_p, χ_p, hMp_cls, ⟨hTC⟩, hMp_riem⟩ := hpow
    refine ⟨J_p, M_p.pull e.inv.left, θ_p, B_p, χ_p, ?_, ⟨?_⟩, hMp_riem⟩
    · rw [← Pic.pull_picClass, hMp_cls, map_nsmul, Pic.pull_picClass]
    · have hexp_inv (z : P.Φ s × Unit → ℂ) :
          (u.expMap z).left ≫ e.inv.left = ((P.cmVarietyUniformisation s).expMap z).left := by
        change ((P.cmVarietyUniformisation s).expMap z).left ≫ e.hom.left ≫ e.inv.left = _
        have h1 : e.hom.left ≫ e.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
        rw [h1, Category.comp_id]
      refine ⟨hTC.isLinearSystem.pull e.inv.left, hTC.isAppellHumbert, hTC.mem_thetaSpace, fun z j ↦ ?_⟩
      have hcoord := hTC.hasFieldCoords z j
      dsimp only [LineBundle.pull, PointFn.pull] at hcoord ⊢
      rw [landsIn_preimage]
      have hgen : atGeneric (O := ℂ) u.expMap z ≫ e.inv.left =
          atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap z := by
        dsimp only [atGeneric]
        change (ValuativeArc.genericPt ≫ (u.expMap z).left) ≫ e.inv.left =
          ValuativeArc.genericPt ≫ ((P.cmVarietyUniformisation s).expMap z).left
        rw [Category.assoc, hexp_inv z]
      simpa only [hgen] using hcoord
  obtain ⟨_, _, _, _, _, _, _, hmark⟩ :=
    exists_principalCMGraph_of_translatedReference A R hcube_R u hlat hcm 0 N_ℂ href_A
      two_ne_zero hpow_A
  obtain ⟨F, _, hTF, hstage⟩ := hmark.exists_stage
  let _ : NumberField ↥(F ⊔ coeff) :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup F coeff }
  exact ⟨F ⊔ coeff, inferInstance, hKT.trans (hTF.trans le_sup_left), le_sup_right,
    fun M _ hFM ↦ hstage M (le_sup_left.trans hFM)⟩

/-- Backwards-compatible wrapper for `exists_markedPrincipalCMStage_of_completed_models_unconditional`
(ignores the now-discharged `_h_ref` parameter; preserves existing downstream callers such as
`PhysicalCMNumberFieldStage`). -/
theorem exists_markedPrincipalCMStage_of_completed_models
    {K : IntermediateField ℚ ℂ} [NumberField K] (P : Parameters k) (s : ℕ)
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    (_h_ref : ∀ {I : Type} [Fintype I] (L_cm : LineBundle (P.cmVariety s).left I),
      HasPolarizedProjectivePower (E := P.E s) L_cm
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 →
      (L_cm.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L_cm →
      ∃ (J₀ : Type) (N_K : LineBundle X.left J₀) (x : ComplexPoint (P.cmVariety s)),
        Pic.CubeLaw (A := P.cmVariety s) (N_K.pull p.left).picClass ∧
        L_cm.picClass = ((N_K.pull p.left).pull (translation x).left).picClass)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        Nonempty (MarkedPrincipalCMStage P s M) :=
  exists_markedPrincipalCMStage_of_completed_models_unconditional P s X hp good coeff

/-- **Feeding the glued global CM model directly into `carbon-24`'s `ERH.ThetaModel` constructor
(`GeneralThetaModel.exists_ofHostThetaAndSection`, ZERO `h_ref`, ZERO `CubeLaw`):**
given a `HostTheta P`, a number-field fibre `X / K` of `P.cmVariety s` with completed good models
at all finite places, and the residual stagewise `(ReducedThetaStructure, frame_one, h_oneCopy_level)`
conditions on the constructed `MarkedPrincipalCMStage`, constructs `TM : ERH.ThetaModel P s` with
`TM.v = 1`! -/
theorem exists_thetaModel_of_completed_models {s : ℕ}
    (P : Parameters k)
    (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    (ht_ne : ∀ τ : P.Φ s, t τ ≠ 0) (ht_alg : ∀ τ : P.Φ s, IsAlgebraic ℚ (t τ))
    (K₀ : IntermediateField ℚ ℂ) [NumberField K₀]
    (U₀ : MvPowerSeries (InfinitePlace k) K₀) (hU₀ : U₀.map K₀.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K₀)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K₀.val.toRingHom = T.Y ρ)
    (ht_unit : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (hT_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p)
    (hT_split : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      SplitsCompletely (P.E s) p → T.HasSplitUnitAt p)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v)
    (h_on_stage : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (_ : K₀ ≤ F)
      (G : MarkedPrincipalCMStage P s F),
      let D := G.principal
      let par := G.parallelogram
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
      (∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
        Nonempty ((chart.torsionCharts D.isSection).ReducedThetaStructure q (if q = 2 then 3 else 2))) ∧
      (∀ (theta : ∀ (q : ℕ) [Fact q.Prime] [PadicPlace q],
          Nonempty ((chart.torsionCharts D.isSection).ReducedThetaStructure q (if q = 2 then 3 else 2))),
        let a := sectionScalar (P := P) D.isSection chart theta par
          (fun q _ _ ↦ D.reduced_ne_zero F.val.toRingHom par q)
        (∃ F₁ : MvPowerSeries (P.Φ s × Unit) F, F₁.map F.val.toRingHom =
          a • (stdSpace (P.E s) Unit).jetSeriesPi (fun τ ↦ t τ * T.σ (P.placeRow s τ))
            (stdSpace (P.E s) Unit).vacElem) ∧
        (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
          {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
          SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
          β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
          Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
          ∀ 𝔪 : Modulus (P.E s),
            𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
          ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
            let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
            let marks : P.Φ s → ℂ :=
              fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * (t τ * T.σ (P.placeRow s τ))
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            (∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ d →
              ∃ r : valRingCp p,
                coeff α (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((a • W₁.jetSeriesPi marks
                      (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                        (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p])) ∧
            (∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                  JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                    ((a • W₁.jetSeriesPi marks
                        (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                          (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))))))) :
    ∃ TM : ERH.ThetaModel P s,
      TM.s_upper = (fun τ ↦ t τ * T.σ (P.placeRow s τ)) ∧
      TM.v = 1 ∧
      K₀ ≤ TM.K ∧
      TM.U.map TM.K.val.toRingHom = T.towerUnit s t ∧
      (∀ τ : P.Φ s, (TM.X τ).map TM.K.val.toRingHom = T.towerCoord s t τ) := by
  obtain ⟨F, _, -, hK₀F, hstage⟩ :=
    exists_markedPrincipalCMStage_of_completed_models_unconditional P s X hp good K₀
  obtain ⟨G⟩ := hstage F le_rfl
  let D := G.principal
  let par := G.parallelogram
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
    (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
  obtain ⟨htheta, hfl⟩ := h_on_stage F hK₀F G
  obtain ⟨hframe₁, honeCopy⟩ := hfl htheta
  let jF : K₀ →+* F := (IntermediateField.inclusion hK₀F).toRingHom
  have hU₀_F : (U₀.map jF).map F.val.toRingHom = T.U := by rw [MvPowerSeries.map_map]; exact hU₀
  have hY₀_F (ρ : InfinitePlace k) : ((Y₀ ρ).map jF).map F.val.toRingHom = T.Y ρ := by
    rw [MvPowerSeries.map_map]; exact hY₀ ρ
  obtain ⟨TM, -, hMs, hMv, hF_le, hU, hX⟩ :=
    ERH.ThetaModel.exists_ofHostThetaAndSection T t ht_ne ht_alg F (U₀.map jF) hU₀_F
      (fun ρ ↦ (Y₀ ρ).map jF) hY₀_F ht_unit hT_int hT_split D.isSection chart htheta par
      (fun q _ _ ↦ D.reduced_ne_zero F.val.toRingHom par q) hframe₁ honeCopy
  exact ⟨TM, hMs, hMv, hK₀F.trans hF_le, hU, hX⟩

/-- **Full primitive `P.HasIntegralVacuum` for EVERY totally real field `k` from ONE single stage
`s₀` (`X / K` of `P.cmVariety s₀` + completed local good models — ZERO `h_ref`, ZERO `CubeLaw`,
ZERO `ReducedThetaStructure`, ZERO `HostTheta`, ZERO `TM`, ZERO `s ≠ s₀`!):**
1. Glues `X / K` + descended signed line to `MarkedPrincipalCMStage P s₀ F`.
2. Uses `SignedCharts.exists_unit_ratShift_of_markedUniformisation` at `p = 3` (with
   `D.reduced_ne_zero`) to prove `chart.sectionFunction D.section ≠ 0` without `ReducedThetaStructure`.
3. Extracts `a₀ ≠ 0` with `chart.sectionFunction D.section = a₀ • entireTheta vacElem` and integral
   rational torsion readings at every prime.
4. Concludes `P.HasIntegralVacuum` across ALL stages `s : ℕ` via
   `New.Parameters.hasIntegralVacuum_of_oneStage_torsionReadings`! -/
theorem hasIntegralVacuum_of_one_stage_completed_models (P : Parameters k) (s₀ : ℕ)
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s₀)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s₀) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s₀)) _ p)
    (good : ∀ v, ModelDescent.HasCompleteGoodModelAt X v) :
    P.HasIntegralVacuum := by
  obtain ⟨F, _, -, -, hstage⟩ :=
    exists_markedPrincipalCMStage_of_completed_models_unconditional P s₀ X hp good K
  obtain ⟨G⟩ := hstage F le_rfl
  let D := G.principal
  let par := G.parallelogram
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s₀) (σ := F.val.toRingHom)
    (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
  have hsec_ne : chart.sectionFunction D.section ≠ 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨ι, -⟩ : ∃ ι : ℂ ≃+* PadicAlgCl 3,
        ∀ x : ℚ, ι (algebraMap ℚ ℂ x) = algebraMap ℚ (PadicAlgCl 3) x :=
      exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ)
        (algebraMap ℚ (PadicAlgCl 3)) (RingHom.injective _) (RingHom.injective _)
    let _ : PadicPlace 3 := ⟨complexToCp (p := 3) ι⟩
    have hH := Variety.isGroupBaseChange_counit (A := D.group) (O := ℤ) (complexBase F.val.toRingHom)
    obtain ⟨γ, -, hunit⟩ := chart.exists_unit_ratShift_of_markedUniformisation (p := 3)
      D.isSection par hH G.uniformisation rfl (D.reduced_ne_zero F.val.toRingHom par 3)
    intro h0
    rw [h0] at hunit
    simp [ratShift] at hunit
  obtain ⟨a₀, ⟨ha₀_ne, hF_eq⟩, -⟩ :=
    existsUnique_vacuumScalar_of_isThetaFunction hsec_ne (chart.isThetaFunction D.isSection)
  have h_tor := torsion_readings P s₀ a₀ D.isSection (chart.torsionCharts D.isSection) hF_eq.symm
  exact New.Parameters.hasIntegralVacuum_of_oneStage_torsionReadings ha₀_ne h_tor

/-- **Full primitive `P.HasIntegralVacuum` from stagewise number-field fibres and completed local
good models (ZERO `h_ref`, ZERO `ReducedThetaStructure`!):** immediate corollary of
`hasIntegralVacuum_of_one_stage_completed_models` at stage `0`. -/
theorem hasIntegralVacuum_of_completed_models (P : Parameters k)
    (h_stage : ∀ s : ℕ,
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
        (X : Over (Spec (CommRingCat.of K))) (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
        (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
        IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
        (∀ v, ModelDescent.HasCompleteGoodModelAt X v)) :
    P.HasIntegralVacuum := by
  obtain ⟨K, _, X, _, _, p, hp, hgood⟩ := h_stage 0
  exact hasIntegralVacuum_of_one_stage_completed_models P 0 X hp hgood

/-! ## §2. 100% Unconditional Completed Good Models, Global Integral CM Models & `MarkedPrincipalCMStage` -/

/-- **100% UNCONDITIONAL global integral CM abelian scheme + cubical signed theta line bundle**
of `P.cmVariety s` for EVERY totally real field `k` and EVERY stage `s` (ZERO hypotheses!). -/
theorem exists_cmVariety_integral_group_and_signedLine (P : Parameters k) (s : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (L_cm : LineBundle (P.cmVariety s).left I)
      (T : IntermediateField ℚ ℂ) (_ : NumberField T)
      (A : Over (Spec (CommRingCat.of (𝓞 T)))) (_ : IsAbelianScheme A)
      (_ : ModuleObj (𝓞 (P.E s)) A)
      (e : P.cmVariety s ≅ (Over.pullback (complexBase T.val.toRingHom)).obj A)
      (J : Type) (R : LineBundle A.left J),
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧
      L_cm.picClass.CubeLaw ∧
      HasPolarizedProjectivePower (E := P.E s) L_cm
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 ∧
      (L_cm.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L_cm ∧
      R.picClass.CubeLaw ∧
      (R.pull ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left).picClass =
        (L_cm.pull e.inv.left).picClass := by
  obtain ⟨K, _, X, _, _, p, hp, -⟩ := exists_cmVariety_numberField_fibre P s
  obtain ⟨I, hIfin, L_cm, T, _, -, A, _, _, e, J, R, h1, h2, h3, h4, h5, h6⟩ :=
    exists_cmVariety_integral_group_and_signedLine_of_completed_models P s X hp
      (physicalCM_completedModel P s hp)
  exact ⟨I, hIfin, L_cm, T, inferInstance, A, inferInstance, inferInstance, e, J, R,
    h1, h2, h3, h4, h5, h6⟩

/-- **100% UNCONDITIONAL `MarkedPrincipalCMStage P s M`** for EVERY totally real number field `k`,
EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and every number field `M ≥ F` (ZERO hypotheses!
Directly supplies `PrincipalThetaModel`, `Uniformisation`, `lat`, `HasMarkedThetaPowers`,
`ParallelogramLaw`, and `ModuleObj (𝓞 (P.E s))` to `carbon-24` and `carbon-7`!). -/
theorem exists_markedPrincipalCMStage (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        Nonempty (MarkedPrincipalCMStage P s M) := by
  obtain ⟨K, _, X, _, _, p, hp, -⟩ := exists_cmVariety_numberField_fibre P s
  obtain ⟨F, _, -, hcF, hstage⟩ :=
    exists_markedPrincipalCMStage_of_completed_models_unconditional P s X hp
      (physicalCM_completedModel P s hp) coeff
  exact ⟨F, inferInstance, hcF, hstage⟩

/-- **100% UNCONDITIONAL `MarkedPrincipalCMStage P s M` + `HasMarkedThetaPowers` + complex-fibre
`Pic.CubeLaw` + exact `𝓞 (P.E s)`-linear complex-fibre isomorphism `j : P.cmVariety s ≅ D.group_ℂ`
preserving the uniformisation** for EVERY totally real field `k` and EVERY stage `s` (ZERO
hypotheses!). Directly supplies `(D, u, lat, powers, cube_fib)` to `carbon-24`'s
`StageThetaUpper.lean` and `carbon-7`'s `EndpointInputs.lean`! -/
theorem exists_markedPrincipalCMStage_with_powers (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        ∃ (G : MarkedPrincipalCMStage P s M)
          (j : P.cmVariety s ≅ (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group),
          (letI := G.action; IsLinear (R := 𝓞 (P.E s)) j.hom) ∧
          (∀ z : InfinitePlace (P.E s) × Unit → ℂ,
            (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G.uniformisation.expMap z) ∧
          HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation ∧
          Pic.CubeLaw (A := (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group)
            (G.principal.line.picClass.pull
              ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app G.principal.group).left) := by
  obtain ⟨I, _, L_cm, T, _, A, _, _, e, J, R, he_lin, -, hpow, -, hcube_R, hR_fib⟩ :=
    exists_cmVariety_integral_group_and_signedLine P s
  let A_ℂ := (Over.pullback (complexBase T.val.toRingHom)).obj A
  let π_ℂ := ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left
  have he_add : ∀ x y : ComplexPoint (P.cmVariety s), (x + y) ≫ e.hom = x ≫ e.hom + y ≫ e.hom :=
    fun x y ↦ add_comp x y e.hom
  let u : Uniformisation A_ℂ (P.Φ s × Unit → ℂ) :=
    (P.cmVarietyUniformisation s).ofIso e he_add
  have hlat : u.lattice = realLattice (P.E s) Unit := P.lattice_cmVarietyUniformisation s
  have hcm : ∀ (a : 𝓞 (P.E s)) z, u.expMap (cmActionFock (P.E s) Unit a z) = a • u.expMap z := by
    intro a z
    change (P.cmVarietyUniformisation s).expMap (fun p ↦ Φ p.1 (a : P.E s) * z p) ≫ e.hom =
      a • ((P.cmVarietyUniformisation s).expMap z ≫ e.hom)
    rw [P.cmVarietyUniformisation_smul s a z, IsLinear.smul_comp]
  let N_ℂ : LineBundle A_ℂ.left I := L_cm.pull e.inv.left
  have href_A : N_ℂ.picClass = ((R.pull π_ℂ).pull (translation (0 : ComplexPoint A_ℂ)).left).picClass := by
    have htr0 : (translation (0 : ComplexPoint A_ℂ)).left = 𝟙 A_ℂ.left := by
      have h : translation (0 : ComplexPoint A_ℂ) = 𝟙 A_ℂ := by
        simp [translation, AddMonObj.comp_zero]
      exact congrArg CommaMorphism.left h
    have h1 : ((R.pull π_ℂ).pull (𝟙 A_ℂ.left)).picClass = (R.pull π_ℂ).picClass := by
      rw [← Pic.pull_picClass]
      exact Pic.pull_id (R.pull π_ℂ).picClass
    rw [htr0, h1]
    exact hR_fib.symm
  have hpow_A : HasPolarizedProjectivePower (E := P.E s) N_ℂ (atGeneric (O := ℂ) u.expMap) 2 := by
    obtain ⟨J_p, M_p, θ_p, B_p, χ_p, hMp_cls, ⟨hTC⟩, hMp_riem⟩ := hpow
    refine ⟨J_p, M_p.pull e.inv.left, θ_p, B_p, χ_p, ?_, ⟨?_⟩, hMp_riem⟩
    · rw [← Pic.pull_picClass, hMp_cls, map_nsmul, Pic.pull_picClass]
    · have hexp_inv (z : P.Φ s × Unit → ℂ) :
          (u.expMap z).left ≫ e.inv.left = ((P.cmVarietyUniformisation s).expMap z).left := by
        change ((P.cmVarietyUniformisation s).expMap z).left ≫ e.hom.left ≫ e.inv.left = _
        have h1 : e.hom.left ≫ e.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
        rw [h1, Category.comp_id]
      refine ⟨hTC.isLinearSystem.pull e.inv.left, hTC.isAppellHumbert, hTC.mem_thetaSpace, fun z j ↦ ?_⟩
      have hcoord := hTC.hasFieldCoords z j
      dsimp only [LineBundle.pull, PointFn.pull] at hcoord ⊢
      rw [landsIn_preimage]
      have hgen : atGeneric (O := ℂ) u.expMap z ≫ e.inv.left =
          atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap z := by
        dsimp only [atGeneric]
        change (ValuativeArc.genericPt ≫ (u.expMap z).left) ≫ e.inv.left =
          ValuativeArc.genericPt ≫ ((P.cmVarietyUniformisation s).expMap z).left
        rw [Category.assoc, hexp_inv z]
      simpa only [hgen] using hcoord
  obtain ⟨I_g, L_g, r_g, hr_g, par_g, symm_g, -, hmark⟩ :=
    exists_principalCMGraph_of_translatedReference A R hcube_R u hlat hcm 0 N_ℂ href_A
      two_ne_zero hpow_A
  let M_graph := ofParallelogram A L_g r_g hr_g par_g
  obtain ⟨F₀, hF₀, hTF₀, hmodels⟩ := hmark
  let F : IntermediateField ℚ ℂ := F₀ ⊔ coeff
  let _ : NumberField F := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F₀ coeff }
  refine ⟨F, inferInstance, le_sup_right, fun M _ hFM ↦ ?_⟩
  have hF₀M : F₀ ≤ M := le_sup_left.trans hFM
  obtain ⟨b, par, uM, latM, hexpM, cmM, divM, -⟩ := hmodels M hF₀M
  let G : MarkedPrincipalCMStage P s M :=
    { principal := PrincipalThetaModel.ofBaseChange A L_g (hTF₀.trans hF₀M) r_g hr_g symm_g b
      action := inferInstanceAs (ModuleObj (𝓞 (P.E s))
        (PrincipalThetaModel.groupOver A (hTF₀.trans hF₀M)))
      parallelogram := par
      uniformisation := uM
      lattice := latM
      cm_marked := cmM
      divisor := divM }
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  -- Construct `j : P.cmVariety s ≅ G.principal.group_ℂ` matching `uM.expMap`:
  let g_inc := specMap (ringOfIntegersIncl (hTF₀.trans hF₀M))
  have hcb : complexBase M.val.toRingHom ≫ g_inc = complexBase T.val.toRingHom := by
    rw [← Spec.map_comp]; rfl
  let cG := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) g_inc
  let cD := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group)
    (complexBase M.val.toRingHom)
  let cA := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A)
    (complexBase T.val.toRingHom)
  have hce := ModelDescent.change_source_by_iso cA e
  obtain ⟨q_M, hq_M, hq_M_fac⟩ := ModelDescent.factor_linear_base_change
    (complexBase M.val.toRingHom) g_inc hcb hce
  obtain ⟨j, hj_lin, hj_comm⟩ := ModelDescent.exists_linearIso_over_model hq_M cD
  have hj_exp (z : InfinitePlace (P.E s) × Unit → ℂ) :
      (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G.uniformisation.expMap z := by
    let p_A : A_ℂ.left ⟶ A.left :=
      ((Over.mapPullbackAdj (complexBase T.val.toRingHom)).counit.app A).left
    let p_D : ((Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group).left ⟶
        ((Over.pullback g_inc).obj A).left :=
      ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app G.principal.group).left
    let p_g : ((Over.pullback g_inc).obj A).left ⟶ A.left := pullback.fst A.hom g_inc
    have hD_inj : Function.Injective
        (fun x : ComplexPoint ((Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group) ↦
          x.left ≫ p_D ≫ p_g) := by
      intro x y hxy
      apply cD.pointEquiv.injective
      apply cG.pointEquiv.injective
      ext1
      change (x.left ≫ p_D) ≫ p_g = (y.left ≫ p_D) ≫ p_g
      simpa only [Category.assoc] using hxy
    apply hD_inj
    have h_lhs : ((P.cmVarietyUniformisation s).expMap z ≫ j.hom).left ≫ p_D ≫ p_g =
        (markedExpMap (M := M_graph) u z).left := by
      have hj1 : j.hom.left ≫ p_D = q_M.left := congrArg CommaMorphism.left hj_comm
      change ((P.cmVarietyUniformisation s).expMap z).left ≫ j.hom.left ≫ (p_D ≫ p_g) =
        ((P.cmVarietyUniformisation s).expMap z ≫ e.hom).left ≫ p_A
      rw [← Category.assoc j.hom.left p_D p_g, hj1, hq_M_fac]
      rfl
    have h_rhs : (G.uniformisation.expMap z).left ≫ p_D ≫ p_g =
        (markedExpMap (M := M_graph) u z).left := by
      rw [← Category.assoc]
      exact hexpM z
    exact h_lhs.trans h_rhs.symm
  have hpowers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation :=
    G.hasMarkedThetaPowers_of_iso_cmVariety P s j hj_exp
  have hcube_fib := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice hpowers
  exact ⟨G, j, hj_lin, hj_exp, hpowers, hcube_fib⟩

/-- **Legacy pre-M0 existential wrapper (NOT for M6 / `EF-PLAN-002` — route all M-JOINT / M6 work
directly through `ERH.canonicalCMStageOver` + `StageModelFromPrincipal.exists_of_principalModel_and_etaleChart`,
since this older wrapper re-selects an existential `(F, G)` and drops the `(s_upper, U, X)` equalities;
retained only for backward compatibility).** -/
theorem exists_thetaModel_of_unconditional_stage_and_etaleCharts (P : Parameters k) (s : ℕ)
    (K_base : IntermediateField ℚ ℂ) [NumberField K_base]
    (h_local : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (_ : K_base ≤ F)
      (G : MarkedPrincipalCMStage P s F)
      (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation),
      let D := G.principal
      let cube_fib := D.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
      let par := D.parallelogramLaw_of_complexCube cube_fib
      let chart := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := D.model par) G.uniformisation G.lattice D.isSection G.divisor
      let a := D.principalScalar (P := P) par G.uniformisation chart rfl
      ∃ (s_upper : P.Φ s → ℂ) (_ : ∀ τ : P.Φ s, s_upper τ ≠ 0)
        (i₀ : D.chart) (V : D.group.left.Opens) (_ : IsAffineOpen V) (_ : V ≤ D.line.opens i₀)
        (z : P.Φ s → Γ(D.group.left, V)) (_ : IsEtaleChart D.group.hom V z)
        (_ : LandsIn (specMap (algebraMap (𝓞 F) F) ≫ (0 : Over.mk (𝟙 _) ⟶ D.group).left) V)
        (U₀ : MvPowerSeries (P.Φ s) F) (_ : constantCoeff U₀ = 1)
        (X₀ : P.Φ s → MvPowerSeries (P.Φ s) F) (_ : ∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0)
        (_ : IsUnit (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (X₀ τ)).det),
        (∀ v : P.Φ s → ℂ,
          rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map F.val.toRingHom)) =
            taylorAtZero (fun c : ℂ ↦
              chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / chart.basis 0 i₀)) ∧
        (∀ (j : P.Φ s) (v : P.Φ s → ℂ),
          rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map F.val.toRingHom)) =
            taylorAtZero (fun c : ℂ ↦
              PointFn.ofSection (z j) _ (chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
                PointFn.ofSection (z j) _ (chart.point 0))) ∧
        (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
          SplitsCompletely (P.E s) p → ERH.SplitUnitAt (ιₚ.comp F.val.toRingHom) U₀ X₀) ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
          ((¬ p ∣ P.q₁ s ∧ p ≠ P.d ∧ ¬ (p : ℤ) ∣ NumberField.discr k) ∨
            SplitsCompletely (P.E s) p) →
          ∃ (O κ ι : Type) (_ : CommRing O) (_ : ValuativeArc O)
            (A : Over (Spec ⟨O⟩)) (_ : IsAbelianScheme A) (_ : ModuleObj (𝓞 (P.E s)) A)
            (Up : Uniformisation A (P.Φ s × Unit → ℂ)) (Lp : LineBundle A.left κ)
            (q : ℕ) (f : (MvPowerSeries (P.Φ s × Unit) ℂ_[p])ˣ)
            (C : New.MarkedFrame.ClearedThetaChart (stdSpace (P.E s) Unit)
              (a • (stdSpace (P.E s) Unit).vacElem) Up Lp q s_upper f ι (P.Φ s × Unit))
            (Vp : A.left.Opens) (zp : P.Φ s × Unit → Γ(A.left, Vp)) (β : O →+* valRingCp p),
            (f : MvPowerSeries (P.Φ s × Unit) ℂ_[p]) =
              rename (fun τ : P.Φ s ↦ (τ, ())) (U₀.map (ιₚ.comp F.val.toRingHom)) ∧
            C.point.param = (fun y : P.Φ s × Unit ↦
              rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((X₀ y.1).map (ιₚ.comp F.val.toRingHom))) ∧
            C.point.param = New.MarkedFrame.chartParam zp β C.point.complexPoint ∧
            LandsIn (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ A).left Vp ∧
            LandsIn C.point.complexPoint Vp ∧
            LandsIn C.point.integralPoint Vp ∧
            New.MarkedFrame.CenteredAtIdentity C.point.complexPoint ∧
            New.MarkedFrame.CenteredAtIdentity C.point.integralPoint ∧
            Up.lattice = realLattice (P.E s) Unit ∧
            Lp.picClass.ParallelogramLaw ∧
            (∀ (b : 𝓞 (P.E s)) (w : P.Φ s × Unit → ℂ),
              Up.expMap (cmActionFock (P.E s) Unit b w) = b • Up.expMap w) ∧
            p.Coprime q ∧
            (∀ (δ : 𝓞 P.F) (x y : A ⟶ A),
              Lp.picClass.pairing x (star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ) • y) =
                Lp.picClass.pairing (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ • x) y)) ∧
        (∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
          {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
          SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
          β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
          Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
          ∀ 𝔪 : Modulus (P.E s),
            𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
          ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
            let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
            let marks : P.Φ s → ℂ :=
              fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
                  JetModuleCriterion.jetTrunc d (rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                    ((a • W₁.jetSeriesPi marks
                        (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                          (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))))) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (G : MarkedPrincipalCMStage P s F)
      (TM : ERH.ThetaModel P s),
      K_base ≤ F ∧ F ≤ TM.K ∧ TM.v = 1 ∧
      HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation ∧
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
        (M := G.principal.model G.parallelogram) G.uniformisation G.lattice G.principal.isSection
        G.divisor).sectionFunction G.principal.section = TM.F_vac := by
  obtain ⟨F, _, hcF, hstages⟩ := exists_markedPrincipalCMStage_with_powers P s K_base
  obtain ⟨G, -, -, -, hpowers, -⟩ := hstages F le_rfl
  obtain ⟨s_upper, hs_upper, i₀, V, hV, hV_le, z, hz, h0_V, U₀, hU₀_one, X₀, hX₀, hX_lin,
      hU₀_reads, hX₀_reads, h_split, h_etale, h_lower⟩ := h_local F hcF G hpowers
  let cube_fib := G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice hpowers
  obtain ⟨TM, -, -, hMv, hFK, hvac, -, -⟩ :=
    ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts F G.principal cube_fib
      G.uniformisation G.lattice G.divisor s_upper hs_upper i₀ V hV hV_le z hz h0_V U₀ hU₀_one
      hU₀_reads X₀ hX₀ hX_lin hX₀_reads h_split h_etale h_lower
  exact ⟨F, inferInstance, G, TM, hcF, hFK, hMv, hpowers, hvac⟩

/-- Every stage above one field simultaneously carries its physical complex marking,
its theta powers and the integral quotients by all nonzero ideals. -/
theorem exists_markedPrincipalCMStage_with_idealQuotients (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        ∃ (G : MarkedPrincipalCMStage P s M)
          (j : P.cmVariety s ≅ (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group),
          (letI := G.action; IsLinear (R := 𝓞 (P.E s)) j.hom) ∧
          (∀ z : InfinitePlace (P.E s) × Unit → ℂ,
            (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G.uniformisation.expMap z) ∧
          G.HasIntegralIdealQuotients ∧
          HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation ∧
          Pic.CubeLaw (A := (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group)
            (G.principal.line.picClass.pull
              ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app G.principal.group).left) := by
  obtain ⟨F, hF, above, stages⟩ := exists_markedPrincipalCMStage_with_powers P s coeff
  refine ⟨F, hF, above, fun M _ h ↦ ?_⟩
  obtain ⟨G, j, lin, exp, powers, cube⟩ := stages M h
  exact ⟨G, j, lin, exp, G.integralIdealQuotients, powers, cube⟩

/-- **Atlas-adjoining origin-chart engine (`erh-31` Record 125 B, Option (b)):**
given any `G : MarkedPrincipalCMStage P s K` and any framed open neighborhood `U` of the
entire integral zero section `o := (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left` (`z ≫ U.ι = o`)
whose frame `w : G.principal.chart → PointFn U` extends `G.principal.rigidification` along `o`
(the exact output of `PhysicalSignedFrame.exists_rigidified_open_of_power_sections`), adjoins
one new chart index `i₀` with `opens i₀ = U` to `G.principal.line` while preserving `group`,
`action`, `uniformisation`, `lattice`, `cm_marked`, `picClass`, and
`chart.sectionFunction section` identically! -/
theorem MarkedPrincipalCMStage.exists_withOriginChart {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (U : G.principal.group.left.Opens)
    (z : Spec (CommRingCat.of (𝓞 K)) ⟶ U)
    (fac : z ≫ U.ι = (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left)
    (w : G.principal.chart → PointFn U)
    (hw : (G.principal.line.pull U.ι).IsFrame w)
    (norm : ∀ i (B : CommRingCat) (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K))),
      LandsIn (t ≫ (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left)
        (G.principal.line.opens i) → w i B (t ≫ z) = G.principal.rigidification i B t) :
    ∃ (G' : MarkedPrincipalCMStage P s K) (i₀ : G'.principal.chart),
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G'.principal.group).left
        (G'.principal.line.opens i₀) ∧
      G'.chart.sectionFunction G'.principal.section =
        G.chart.sectionFunction G.principal.section := by
  classical
  let D := G.principal
  let A := D.group
  let L := D.line
  let o : Spec (CommRingCat.of (𝓞 K)) ⟶ A.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left
  let liftU {B : CommRingCat} (x : Spec B ⟶ A.left) (hx : LandsIn x U) : Spec B ⟶ U :=
    IsOpenImmersion.lift U.ι x (by
      rw [U.range_ι]
      rintro _ ⟨b, rfl⟩
      exact hx (TopologicalSpace.Opens.mem_top b))
  have liftU_fac {B : CommRingCat} (x : Spec B ⟶ A.left) (hx : LandsIn x U) :
      liftU x hx ≫ U.ι = x := IsOpenImmersion.lift_fac ..
  have liftU_comp {B C : CommRingCat} (φ : B ⟶ C) (x : Spec B ⟶ A.left) (hx : LandsIn x U) :
      liftU (Spec.map φ ≫ x) (hx.comp _) = Spec.map φ ≫ liftU x hx := by
    apply (cancel_mono U.ι).mp
    rw [liftU_fac (Spec.map φ ≫ x) (hx.comp _), Category.assoc, liftU_fac x hx]
  have liftU_lands {B : CommRingCat} {x : Spec B ⟶ A.left} (hx : LandsIn x U)
      {V : A.left.Opens} (hV : LandsIn x V) : LandsIn (liftU x hx) (U.ι ⁻¹ᵁ V) :=
    landsIn_preimage.mpr (by rw [liftU_fac x hx]; exact hV)
  let v (i : D.chart) : PointFn A.left := fun B x ↦ if hx : LandsIn x U then w i B (liftU x hx) else 0
  let vInv (i : D.chart) : PointFn A.left :=
    fun B x ↦ if hx : LandsIn x U then Ring.inverse (w i B (liftU x hx)) else 0
  have hv_unit (i : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : IsUnit (v i B x) := by
    simp only [v, dite_eq_left hx]
    exact hw.2 i B (liftU x hx) (liftU_lands hx hi)
  have hv_mul_vInv (i : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : v i B x * vInv i B x = 1 := by
    have hu : IsUnit (w i B (liftU x hx)) := hw.2 i B (liftU x hx) (liftU_lands hx hi)
    simp only [v, vInv, dite_eq_left hx]
    exact Ring.mul_inverse_cancel _ hu
  have hvInv_mul_v (i : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) : vInv i B x * v i B x = 1 := by
    rw [mul_comm]
    exact hv_mul_vInv i hx hi
  have hv_trans (i j : D.chart) {B : CommRingCat} {x : Spec B ⟶ A.left}
      (hi : LandsIn x (L.opens i)) (hj : LandsIn x (L.opens j)) (hx : LandsIn x U) :
      L.transition i j B x * v j B x = v i B x := by
    simp only [v, dite_eq_left hx]
    have htr := hw.1.2 i j B (liftU x hx) (liftU_lands hx hi) (liftU_lands hx hj)
    change w i B (liftU x hx) = L.transition i j B (liftU x hx ≫ U.ι) * w j B (liftU x hx) at htr
    rw [liftU_fac x hx] at htr
    exact htr.symm
  have hv_reg (i : D.chart) : (v i).IsRegularOn (L.opens i ⊓ U) := by
    intro B C φ x hit
    obtain ⟨hi, hx⟩ := landsIn_inf.mp hit
    simp only [v, dite_eq_left hx, dite_eq_left (hx.comp _)]
    rw [liftU_comp φ x hx]
    exact hw.1.1 i φ (liftU x hx) (liftU_lands hx hi)
  have hvInv_reg (i : D.chart) : (vInv i).IsRegularOn (U ⊓ L.opens i) := by
    intro B C φ x hit
    obtain ⟨hx, hi⟩ := landsIn_inf.mp hit
    have hu : IsUnit (v i B x) := hv_unit i hx hi
    have hmap : v i C (Spec.map φ ≫ x) = φ.hom (v i B x) := hv_reg i φ x (landsIn_inf.mpr ⟨hi, hx⟩)
    apply (hu.map φ.hom).mul_left_cancel
    calc φ.hom (v i B x) * vInv i C (Spec.map φ ≫ x)
        = v i C (Spec.map φ ≫ x) * vInv i C (Spec.map φ ≫ x) := by rw [hmap]
      _ = 1 := hv_mul_vInv i (hx.comp _) (hi.comp _)
      _ = φ.hom (v i B x * vInv i B x) := by rw [hv_mul_vInv i hx hi, map_one]
      _ = φ.hom (v i B x) * φ.hom (vInv i B x) := map_mul φ.hom _ _
  let opens' : Option D.chart → A.left.Opens
    | none => U
    | some i => L.opens i
  let trans' : Option D.chart → Option D.chart → PointFn A.left
    | none, none => 1
    | some i, some j => L.transition i j
    | some i, none => v i
    | none, some j => vInv j
  let L' : LineBundle A.left (Option D.chart) :=
    { opens := opens'
      transition := trans'
      cover := top_le_iff.mp (L.cover ▸ iSup_le fun i ↦ le_iSup opens' (some i))
      regular := fun a b ↦ by
        cases a with
        | none =>
          cases b with
          | none => intro _ _ _ _ _; exact (map_one _).symm
          | some j => exact hvInv_reg j
        | some i =>
          cases b with
          | none => exact hv_reg i
          | some j => exact L.regular i j
      transition_self := fun a B x ha ↦ by
        cases a with
        | none => rfl
        | some i => exact L.transition_self i B x ha
      transition_trans := fun a b c B x ha hb hc ↦ by
        cases a with
        | none =>
          cases b with
          | none =>
            cases c with
            | none => exact mul_one 1
            | some k => exact one_mul _
          | some j =>
            cases c with
            | none => exact hvInv_mul_v j ha hb
            | some k =>
              apply (hv_unit j ha hb).mul_left_cancel
              calc v j B x * (vInv j B x * L.transition j k B x)
                  = (v j B x * vInv j B x) * L.transition j k B x := by rw [mul_assoc]
                _ = L.transition j k B x := by rw [hv_mul_vInv j ha hb, one_mul]
                _ = v j B x * vInv k B x := by
                    apply (hv_unit k ha hc).mul_right_cancel
                    rw [mul_assoc, hvInv_mul_v k ha hc, mul_one, hv_trans j k hb hc ha]
        | some i =>
          cases b with
          | none =>
            cases c with
            | none => exact mul_one _
            | some k =>
              apply (hv_unit k hb hc).mul_right_cancel
              rw [mul_assoc, hvInv_mul_v k hb hc, mul_one, hv_trans i k ha hc hb]
          | some j =>
            cases c with
            | none => exact hv_trans i j ha hb hc
            | some k => exact L.transition_trans i j k B x ha hb hc }
  have hiso : L'.IsIsomorphic L := by
    refine ⟨fun p ↦ L'.transition p.1 (some p.2), ⟨fun p ↦ L'.regular p.1 (some p.2),
      fun p q B x hp hq ↦ ?_⟩, fun p B x hp ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
      obtain ⟨hq1, hq2⟩ := landsIn_inf.mp hq
      change L'.transition p.1 (some p.2) B x =
        (L'.transition p.1 q.1 B x * L.transition q.2 p.2 B x) * L'.transition q.1 (some q.2) B x
      have h1 := L'.transition_trans p.1 q.1 (some q.2) B x hp1 hq1 hq2
      have h2 := L'.transition_trans p.1 (some q.2) (some p.2) B x hp1 hq2 hp2
      calc L'.transition p.1 (some p.2) B x
          = L'.transition p.1 (some q.2) B x * L.transition q.2 p.2 B x := h2.symm
        _ = (L'.transition p.1 q.1 B x * L'.transition q.1 (some q.2) B x) * L.transition q.2 p.2 B x := by
            rw [h1]
        _ = (L'.transition p.1 q.1 B x * L.transition q.2 p.2 B x) * L'.transition q.1 (some q.2) B x := by
            ring
    · obtain ⟨hp1, hp2⟩ := landsIn_inf.mp hp
      exact L'.isUnit_transition hp1 hp2
  have hpic : L'.picClass = L.picClass := LineBundle.picClass_eq_iff.mpr hiso
  have hsymm' : (L'.pull (-𝟙 A).left).IsIsomorphic L' := by
    apply LineBundle.picClass_eq_iff.mp
    rw [← Pic.pull_picClass, hpic, Pic.pull_picClass]
    exact LineBundle.picClass_eq_iff.mpr D.symmetric
  have ho_U : LandsIn o U := by
    change LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left U
    rw [← fac]
    exact landsIn_comp_incl
  have liftU_o {B : CommRingCat} (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K))) :
      liftU (t ≫ o) (ho_U.comp t) = t ≫ z := by
    apply (cancel_mono U.ι).mp
    rw [liftU_fac (t ≫ o) (ho_U.comp t), Category.assoc, fac]
  have hv_o (i : D.chart) {B : CommRingCat} (t : Spec B ⟶ Spec (CommRingCat.of (𝓞 K)))
      (hi : LandsIn (t ≫ o) (L.opens i)) : v i B (t ≫ o) = D.rigidification i B t := by
    simp only [v, dite_eq_left (ho_U.comp t), liftU_o]
    exact norm i B t hi
  let r' : Option D.chart → PointFn (Spec (CommRingCat.of (𝓞 K)))
    | none => 1
    | some i => D.rigidification i
  have hr' : (L'.pull o).IsFrame r' := by
    refine ⟨⟨fun a ↦ ?_, fun a b B t ha hb ↦ ?_⟩, fun a B t ha ↦ ?_⟩
    · cases a with
      | none => intro _ _ _ _ _; exact (map_one _).symm
      | some i => exact D.rigidified.1.1 i
    · cases a with
      | none =>
        cases b with
        | none => exact (mul_one 1).symm
        | some j =>
          have hj : LandsIn (t ≫ o) (L.opens j) := landsIn_preimage.mp hb
          change (1 : B) = vInv j B (t ≫ o) * D.rigidification j B t
          rw [← hv_o j t hj, hvInv_mul_v j (ho_U.comp t) hj]
      | some i =>
        cases b with
        | none =>
          have hi : LandsIn (t ≫ o) (L.opens i) := landsIn_preimage.mp ha
          change D.rigidification i B t = v i B (t ≫ o) * 1
          rw [mul_one, hv_o i t hi]
        | some j => exact D.rigidified.1.2 i j B t ha hb
    · cases a with
      | none => exact isUnit_one
      | some i => exact D.rigidified.2 i B t ha
  let restrict : L'.H0 (𝓞 K) →ₗ[𝓞 K] L.H0 (𝓞 K) :=
    { toFun := fun f ↦ ⟨fun i ↦ f.val (some i),
        ⟨⟨fun i ↦ f.property.1.1 (some i), fun i j ↦ f.property.1.2 (some i) (some j)⟩,
          fun i ↦ f.property.2 (some i)⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrestrict_inj : Function.Injective restrict := by
    intro f₁ f₂ hEq
    have hsome (i : D.chart) : f₁.val (some i) = f₂.val (some i) :=
      congrArg (fun t : L.H0 (𝓞 K) ↦ t.val i) hEq
    apply Subtype.ext
    funext a
    cases a with
    | some i => exact hsome i
    | none =>
      funext B x
      by_cases hx : LandsIn x U
      · have hreg1 : (f₁.val none).IsRegularOn U := f₁.property.1.1 none
        have hreg2 : (f₂.val none).IsRegularOn U := f₂.property.1.1 none
        exact hreg1.ext_of_dominant_of_isOpenCover (𝟙 A.left) hreg2 L.isOpenCover
          (fun i C y hyU hyi ↦ by
            have hyU' : LandsIn y U := by simpa using hyU
            have h1 := f₁.property.1.2 none (some i) C y hyU' hyi
            have h2 := f₂.property.1.2 none (some i) C y hyU' hyi
            rw [hsome i] at h1
            simpa only [Category.comp_id] using h1.trans h2.symm)
          B x hx
      · rw [f₁.property.2 none B x hx, f₂.property.2 none B x hx]
  have hrestrict_surj : Function.Surjective restrict := by
    intro f
    obtain ⟨c, hc⟩ := hw.exists_eq_mul (f.property.1.pull U.ι)
    let f0 : PointFn A.left := fun B x ↦ if hx : LandsIn x U then PointFn.ofSection c B (liftU x hx) else 0
    have hf0_reg : f0.IsRegularOn U := by
      intro B C φ x hx
      simp only [f0, dite_eq_left hx, dite_eq_left (hx.comp _)]
      rw [liftU_comp φ x hx]
      exact PointFn.isRegularOn_ofSection c φ (liftU x hx) landsIn_top
    have hf0_eq (i : D.chart) (B : CommRingCat) (x : Spec B ⟶ A.left)
        (hx : LandsIn x U) (hi : LandsIn x (L.opens i)) :
        f.val i B x = v i B x * f0 B x := by
      have hci := hc i B (liftU x hx) (liftU_lands hx hi)
      change f.val i B (liftU x hx ≫ U.ι) = PointFn.ofSection c B (liftU x hx) * w i B (liftU x hx) at hci
      rw [liftU_fac x hx] at hci
      simp only [v, f0, dite_eq_left hx]
      rw [hci, mul_comm]
    let g : Option D.chart → PointFn A.left
      | none => f0
      | some i => f.val i
    have hg : g ∈ L'.H0 (𝓞 K) := by
      refine ⟨⟨fun a ↦ ?_, fun a b B x ha hb ↦ ?_⟩, fun a B x ha ↦ ?_⟩
      · cases a with
        | none => exact hf0_reg
        | some i => exact f.property.1.1 i
      · cases a with
        | none =>
          cases b with
          | none => exact (one_mul _).symm
          | some j =>
            change f0 B x = vInv j B x * f.val j B x
            rw [hf0_eq j B x ha hb, ← mul_assoc, hvInv_mul_v j ha hb, one_mul]
        | some i =>
          cases b with
          | none => exact hf0_eq i B x hb ha
          | some j => exact f.property.1.2 i j B x ha hb
      · cases a with
        | none => exact dite_eq_right_iff.mpr fun h ↦ (ha h).elim
        | some i => exact f.property.2 i B x ha
    exact ⟨⟨g, hg⟩, rfl⟩
  let eH0 : L.H0 (𝓞 K) ≃ₗ[𝓞 K] L'.H0 (𝓞 K) :=
    (LinearEquiv.ofBijective restrict ⟨hrestrict_inj, hrestrict_surj⟩).symm
  let D' : PrincipalThetaModel K :=
    { group := A
      abelian := D.abelian
      chart := Option D.chart
      line := L'
      rigidification := r'
      rigidified := hr'
      symmetric := hsymm'
      basis := D.basis.map eH0 }
  have hsec_some (i : D.chart) : D'.section (some i) = G.principal.section i :=
    congrArg (fun t : L.H0 (𝓞 K) ↦ t.val i)
      ((LinearEquiv.ofBijective restrict ⟨hrestrict_inj, hrestrict_surj⟩).apply_symm_apply (D.basis ()))
  have hpar' : D'.line.picClass.ParallelogramLaw := hpic.symm ▸ G.parallelogram
  have hexp_eq : markedExpMap (M := D'.model hpar') G.uniformisation =
      markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation := by
    let hbase := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := A)
    refine AddMonoidHom.ext fun w ↦ Over.OverMorphism.ext ?_
    exact (complexPointEquiv_left (M := D'.model hpar') hbase (G.uniformisation.expMap w)).trans
      (complexPointEquiv_left (M := G.principal.model G.parallelogram) hbase
        (G.uniformisation.expMap w)).symm
  have hexp_pt (w : P.Φ s × Unit → ℂ) :
      markedExpMap (M := D'.model hpar') G.uniformisation w =
        markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation w :=
    congrFun (congrArg DFunLike.coe hexp_eq) w
  have hdiv' : HasSignedThetaDivisor (P := P) (n := s) (M := D'.model hpar')
      (markedExpMap (M := D'.model hpar') G.uniformisation) D'.section := by
    intro w₀
    obtain ⟨i, hi, a, b, ha, hb, heq⟩ := G.divisor w₀
    refine ⟨some i, ?_, a, b, ha, hb, ?_⟩
    · change LandsIn (markedExpMap (M := D'.model hpar') G.uniformisation w₀).left (L.opens i)
      rw [hexp_pt w₀]
      exact hi
    · filter_upwards [heq] with w hw
      change entireTheta (stdSpace (P.E s) Unit).vacElem w =
          a w * D'.section (some i) (CommRingCat.of ℂ)
            (markedExpMap (M := D'.model hpar') G.uniformisation w).left ∧
        D'.section (some i) (CommRingCat.of ℂ)
            (markedExpMap (M := D'.model hpar') G.uniformisation w).left =
          b w * entireTheta (stdSpace (P.E s) Unit).vacElem w
      rw [hexp_pt w, hsec_some i]
      exact hw
  let G' : MarkedPrincipalCMStage P s K :=
    { principal := D'
      action := G.action
      parallelogram := hpar'
      uniformisation := G.uniformisation
      lattice := G.lattice
      cm_marked := by
        let _ := G.action
        dsimp only
        intro a z
        exact (hexp_pt _).trans ((G.cm_marked a z).trans (congrArg (a • ·) (hexp_pt z).symm))
      divisor := hdiv' }
  have hsecFun : G'.chart.sectionFunction G'.principal.section =
      G.chart.sectionFunction G.principal.section := by
    obtain ⟨H, hH_an, hH_val, -⟩ := analyticBasis_on_framed_open G.chart U hw
    have hH_v (a : P.Φ s × Unit → ℂ) (i : D.chart)
        (ho : LandsIn (G.chart.point a) U) (hi : LandsIn (G.chart.point a) (L.opens i)) :
        H a = G.chart.basis a i * v i (CommRingCat.of ℂ) (G.chart.point a) := by
      change H a = G.chart.basis a i * (if hx : LandsIn (G.chart.point a) U then w i _ (liftU _ hx) else 0)
      rw [dite_eq_left ho]
      exact hH_val a i (liftU (G.chart.point a) ho) (liftU_fac _ ho) hi
    let basis' (a : P.Φ s × Unit → ℂ) : Option D.chart → ℂ
      | none => H a
      | some i => G.chart.basis a i
    let C' : SignedCharts K.val.toRingHom (D'.model hpar') (P.E s) :=
      { expMap := G.chart.expMap
        holomorphic := G.chart.holomorphic
        period := G.chart.period
        basis := basis'
        nonzero := fun a o' ho' ↦ by
          cases o' with
          | none => exact (hH_an a ho').2
          | some i => exact G.chart.nonzero a i ho'
        analytic := fun a o' ho' ↦ by
          cases o' with
          | none => exact (hH_an a ho').1
          | some i => exact G.chart.analytic a i ho'
        transition := fun a o₁ o₂ h1 h2 ↦ by
          cases o₁ with
          | none =>
            cases o₂ with
            | none => exact mul_one _
            | some j =>
              change H a * vInv j (CommRingCat.of ℂ) (G.chart.point a) = G.chart.basis a j
              rw [hH_v a j h1 h2, mul_assoc]
              exact (congrArg (G.chart.basis a j * ·) (hv_mul_vInv j h1 h2)).trans (mul_one _)
          | some i =>
            cases o₂ with
            | none => exact (hH_v a i h2 h1).symm
            | some j => exact G.chart.transition a i j h1 h2
        automorphy := fun l hl a o' ho' ↦ by
          cases o' with
          | none =>
            have hper : G.chart.point (a + realImage l) = G.chart.point a := G.chart.point_period l hl a
            obtain ⟨i, hi⟩ := L.exists_landsIn (G.chart.point a)
            change H (a + realImage l) = ahMultiplier l a * H a
            rw [hH_v (a + realImage l) i (hper.symm ▸ ho') (hper.symm ▸ hi), hH_v a i ho' hi,
              hper, G.chart.automorphy l hl a i hi, mul_assoc]
          | some i => exact G.chart.automorphy l hl a i ho'
        rigidified := fun o' ho' ↦ by
          cases o' with
          | none =>
            obtain ⟨i, hi⟩ := L.exists_landsIn (G.chart.point 0)
            have hz0 : G.chart.point 0 = complexBase K.val.toRingHom ≫ o := G.chart.point_zero
            have hi' : LandsIn (complexBase K.val.toRingHom ≫ o) (L.opens i) := hz0 ▸ hi
            change H 0 * 1 = 1
            rw [mul_one, hH_v 0 i (hz0.symm ▸ ho_U.comp _) hi, hz0, hv_o i (complexBase K.val.toRingHom) hi']
            exact G.chart.rigidified i (landsIn_preimage.mpr hi')
          | some i => exact G.chart.rigidified i ho' }
    have hC'_exp : G'.chart.expMap = C'.expMap := hexp_eq
    rw [SignedCharts.sectionFunction_eq_of_expMap_eq G'.chart C' hC'_exp D'.isSection]
    funext a
    obtain ⟨i, hi⟩ := L.exists_landsIn (G.chart.point a)
    have h1 := C'.sectionFunction_eq D'.isSection (i := some i) hi
    have h2 := G.chart.sectionFunction_eq D.isSection hi
    change C'.sectionFunction D'.section a = G.chart.sectionFunction D.section a
    rw [h1, h2]
    dsimp only [C', basis', SignedCharts.point]
    rw [hsec_some i]
    rfl
  exact ⟨G', none, ho_U, hsecFun⟩

/-- **100% UNCONDITIONAL `erh-31` Record 125 B (Option (b)) origin-chart constructor (ZERO hypotheses!):**
for ANY `G : MarkedPrincipalCMStage P s K`, constructs a rigidified global open neighborhood `U`
of the entire integral zero section `0 : Spec (𝓞 K) ⟶ G.principal.group` via
`CubePerf.DedekindUniq.exists_section_extending_frame` + `exists_sum_sections_of_flat` +
`DivisionPairingSpecialization.exists_generators_arcPower` +
`PhysicalSignedFrame.exists_rigidified_open_of_power_sections`, and adjoins it as an explicit
chart index `i₀` via `G.exists_withOriginChart`, preserving `chart.sectionFunction section`
identically! -/
theorem MarkedPrincipalCMStage.exists_originChart {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    ∃ (G' : MarkedPrincipalCMStage P s K) (i₀ : G'.principal.chart),
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G'.principal.group).left
        (G'.principal.line.opens i₀) ∧
      G'.chart.sectionFunction G'.principal.section =
        G.chart.sectionFunction G.principal.section := by
  let D := G.principal
  let M := D.model G.parallelogram
  let o : Spec (CommRingCat.of (𝓞 K)) ⟶ D.group.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ D.group).left
  have based : o ≫ D.group.hom = 𝟙 _ := (0 : Over.mk (𝟙 _) ⟶ D.group).w
  have hpower : ∀ N : ℕ, 2 ≤ N →
      ∃ t : (Fin N → D.chart) → PointFn D.group.left, (D.line.pow N).IsSection t ∧
        ((D.line.pow N).pull o).IsFrame (fun i ↦ (t i).pull o) := by
    intro N hN
    let L := D.line.pow N
    have hsec : ∃ t : L.H0 (𝓞 K), ∀ i (B : CommRingCat) (a : 𝓞 K →+* B),
        LandsIn (specMap a ≫ o) (L.opens i) →
          t.val i B (specMap a ≫ o) = ∏ j, D.rigidification (i j) B (specMap a) := by
      apply CubePerf.DedekindUniq.exists_section_extending_frame D.group o based L
        (origin_power_frame D.line D.rigidified N)
      intro Q max
      have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField max (RingOfIntegers.not_isField K)
      obtain ⟨p, hp, hpQ⟩ := ERH.MarkedCotangent.exists_prime_natCast_mem max.isPrime (Ideal.absNorm Q)
        (mt Ideal.absNorm_eq_zero_iff.1 hQ0) (Ideal.absNorm_mem Q)
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨pl, hpl⟩ := IntegralCMStage.exists_padicPlace_of_prime p Q hpQ
      let _ : PadicPlace p := pl
      let V := embValRing (p := p)
      let κ := IsLocalRing.ResidueField (valRingCp p)
      let toVal : V →+* valRingCp p :=
        (ιₚ.comp (embValRing (p := p)).subtype).codRestrict (valRingCp p) fun x ↦ x.property
      let g : 𝓞 K →+* V := (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict
        embValRing.toSubring (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom))
      let f : V →+* κ := (IsLocalRing.residue (valRingCp p)).comp toVal
      have ker : RingHom.ker (f.comp g) = Q := by
        ext x
        rw [RingHom.mem_ker, hpl x]
        change IsLocalRing.residue (valRingCp p) (toVal (g x)) = 0 ↔ _
        rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          New.isUnit_integer_iff_norm_eq_one]
        have le : ‖((toVal (g x) : valRingCp p) : ℂ_[p])‖ ≤ 1 := (toVal (g x)).2
        change ¬ ‖pl.ιₚ ((x : K) : ℂ)‖ = 1 ↔ ‖pl.ιₚ ((x : K) : ℂ)‖ < 1
        exact ⟨fun h ↦ lt_of_le_of_ne le h, fun h ↦ h.ne⟩
      have hflat : g.Flat := by
        let _ := g.toAlgebra
        have inj : Function.Injective g :=
          fun x y h ↦ Subtype.ext (K.val.injective (congrArg (fun t : V ↦ (t : ℂ)) h))
        let _ : Module.IsTorsionFree (𝓞 K) V := Module.IsTorsionFree.of_smul_eq_zero fun r v hv ↦ by
          change g r * v = 0 at hv
          exact (mul_eq_zero.mp hv).imp_left fun h ↦ inj (h.trans (map_zero g).symm)
        exact inferInstanceAs (Module.Flat (𝓞 K) V)
      let A := arcGroup K.val.toRingHom M p
      let π := arcProjection K.val.toRingHom M p
      have square : IsPullback π A.hom D.group.hom (specMap g) := IsPullback.of_hasPullback _ _
      let zpt := specMap (f.comp g) ≫ o
      have compat : zpt ≫ D.group.hom = specMap f ≫ specMap g := by
        rw [show zpt = specMap (f.comp g) ≫ o from rfl, Category.assoc, based, Category.comp_id]
        exact Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom f)
      let x : Spec (.of κ) ⟶ A.left := pullback.lift zpt (specMap f) compat
      have hx : x ≫ π = zpt := pullback.lift_fst ..
      have line : arcPower K.val.toRingHom M p N = L.pull π := (LineBundle.pull_pi ..).symm
      have gen := exists_generators_arcPower D.isSection G.parallelogram hN
        (D.reduced_ne_zero K.val.toRingHom G.parallelogram p)
      rw [line] at gen
      obtain ⟨T, _, v, hv⟩ := gen
      obtain ⟨i, hi⟩ := (L.pull π).exists_landsIn x
      obtain ⟨j, hj⟩ := hv i κ x hi
      have _ : CompactSpace D.group.left := QuasiCompact.compactSpace_of_compactSpace D.group.hom
      have _ : QuasiSeparatedSpace D.group.left :=
        (quasiSeparated_iff_quasiSeparatedSpace D.group.hom).mp inferInstance
      obtain ⟨n, c, u, hu⟩ :=
        CubePerf.DedekindUniq.exists_sum_sections_of_flat g hflat D.group A π square L (v j)
      have equality := hu i (.of κ) x hi
      have chosen : ∃ h : Fin n, (u h).val i (.of κ) (x ≫ π) ≠ 0 := by
        by_contra! none
        exact hj (equality.trans (Finset.sum_eq_zero fun h _ ↦ by rw [none h, mul_zero]))
      obtain ⟨h, nonzero⟩ := chosen
      refine ⟨κ, inferInstance, f.comp g, ker, u h, i, ?_, ?_⟩
      · change LandsIn zpt (L.opens i)
        exact hx ▸ landsIn_preimage.mp hi
      · change (u h).val i (.of κ) zpt ≠ 0
        exact hx ▸ nonzero
    obtain ⟨v, hv⟩ := hsec
    refine ⟨v.val, v.property.1, v.property.1.pull o, ?_⟩
    intro i B t ht
    let a := (Spec.preimage t).hom
    have eqt : specMap a = t := Spec.map_preimage t
    change IsUnit (v.val i B (t ≫ o))
    have ev := hv i B a (eqt ▸ landsIn_preimage.mp ht)
    rw [eqt] at ev
    rw [ev]
    exact (origin_power_frame D.line D.rigidified N).2 i B t ht
  obtain ⟨U, z, fac, w, hw, norm⟩ := exists_rigidified_open_of_power_sections based D.line D.rigidified hpower
  exact G.exists_withOriginChart U z fac w hw norm

/-- **100% UNCONDITIONAL `MarkedPrincipalCMStage P s M` WITH an explicit global integral origin
chart index `i₀` (`LandsIn (0 : _).left (G.principal.line.opens i₀)` over all of `Spec (𝓞 M)`),
`HasMarkedThetaPowers`, complex-fibre `Pic.CubeLaw`, and exact `𝓞 (P.E s)`-linear complex-fibre
isomorphism `P.cmVariety s ≅ G.principal.group_ℂ` (`erh-31` Record 125 B, Option (b))!** -/
theorem exists_markedPrincipalCMStage_with_powers_and_originIdx (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), coeff ≤ F ∧
      ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
        ∃ (G : MarkedPrincipalCMStage P s M)
          (i₀ : G.principal.chart)
          (j : P.cmVariety s ≅ (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group),
          LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 M)))) ⟶ G.principal.group).left
            (G.principal.line.opens i₀) ∧
          (letI := G.action; IsLinear (R := 𝓞 (P.E s)) j.hom) ∧
          (∀ z : InfinitePlace (P.E s) × Unit → ℂ,
            (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G.uniformisation.expMap z) ∧
          HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation ∧
          Pic.CubeLaw (A := (Over.pullback (complexBase M.val.toRingHom)).obj G.principal.group)
            (G.principal.line.picClass.pull
              ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app G.principal.group).left) := by
  obtain ⟨F, hF, hcF, hstages⟩ := exists_markedPrincipalCMStage_with_powers P s coeff
  refine ⟨F, hF, hcF, fun M _ hFM ↦ ?_⟩
  obtain ⟨G, -, -, -, -, -⟩ := hstages M hFM
  obtain ⟨G', i₀, hi₀, -⟩ := G.exists_originChart
  let _ := G'.action
  obtain ⟨i, ⟨hi_lin, hi_exp⟩, -⟩ := G'.existsUnique_cmVarietyIso P s
  let j := i.symm
  have hj_lin : IsLinear (R := 𝓞 (P.E s)) j.hom := isLinearInv i
  have hj_exp (z : InfinitePlace (P.E s) × Unit → ℂ) :
      (P.cmVarietyUniformisation s).expMap z ≫ j.hom = G'.uniformisation.expMap z := by
    change (P.cmVarietyUniformisation s).expMap z ≫ i.inv = G'.uniformisation.expMap z
    rw [← hi_exp z, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hpow : HasMarkedThetaPowers (E := P.E s) G'.principal G'.uniformisation :=
    G'.hasMarkedThetaPowers P s
  have hcube : Pic.CubeLaw (A := (Over.pullback (complexBase M.val.toRingHom)).obj G'.principal.group)
      (G'.principal.line.picClass.pull
        ((Over.mapPullbackAdj (complexBase M.val.toRingHom)).counit.app G'.principal.group).left) :=
    G'.principal.cubeLaw_of_markedThetaPowers P s G'.uniformisation G'.lattice hpow
  exact ⟨G', i₀, j, hi₀, hj_lin, hj_exp, hpow, hcube⟩

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Single canonical `TM`-independent number field** carrying the unconditionally constructed
physical `MarkedPrincipalCMStage P s` on `P.cmVariety s` (ZERO hypotheses, ZERO `TM.K` dependence —
resolves the `Classical.choose` fixed-point trap in `hvac`, `lead-c 12:54/12:57/13:27 UTC`). -/
def canonicalCMStageField (P : Parameters k) (s : ℕ) : IntermediateField ℚ ℂ :=
  (physicalIntegralModel P s).F

instance canonicalCMStageField_numberField (P : Parameters k) (s : ℕ) :
    NumberField (canonicalCMStageField P s) :=
  (physicalIntegralModel P s).stageField

/-- **Single canonical 100% unconditional `MarkedPrincipalCMStage P s`** over
`canonicalCMStageField P s` for EVERY totally real number field `k` and EVERY stage `s : ℕ`
(ZERO hypotheses, ZERO `TM.K` dependence — closes `C/END-02` `D`, `C/END-04` `u`, `C/END-05` `lat`,
and carries `[ModuleObj (𝓞 (P.E s)) D.group]`!). -/
def canonicalCMStage (P : Parameters k) (s : ℕ) :
    MarkedPrincipalCMStage P s (canonicalCMStageField P s) :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage

/-- The origin index installed by the constructor of the shared physical model. -/
def canonicalCMStage_originIdx (P : Parameters k) (s : ℕ) : (canonicalCMStage P s).principal.chart :=
  (physicalIntegralModel_normalizedOriginIdx P s).choose

theorem canonicalCMStage_originIdx_landsIn (P : Parameters k) (s : ℕ) :
    let G := canonicalCMStage P s
    LandsIn (0 : Over.mk (𝟙 _) ⟶ G.principal.group).left (G.principal.line.opens (canonicalCMStage_originIdx P s)) :=
  (physicalIntegralModel_normalizedOriginIdx P s).choose_spec.1

theorem canonicalCMStage_originIdx_basis (P : Parameters k) (s : ℕ) :
    (canonicalCMStage P s).chart.basis 0 (canonicalCMStage_originIdx P s) = 1 :=
  (physicalIntegralModel_normalizedOriginIdx P s).choose_spec.2

/-- **Canonical 100% unconditional `HasMarkedThetaPowers`** on `canonicalCMStage P s`
(ZERO hypotheses — closes `C/END-06` `powers`!). -/
theorem canonicalCMStage_powers (P : Parameters k) (s : ℕ) :
    HasMarkedThetaPowers (E := P.E s)
      (canonicalCMStage P s).principal (canonicalCMStage P s).uniformisation :=
  (physicalIntegralModel P s).markedThetaPowers

/-- **Canonical 100% unconditional complex-fibre `Pic.CubeLaw`** on `canonicalCMStage P s`. -/
theorem canonicalCMStage_cube_fib (P : Parameters k) (s : ℕ) :
    Pic.CubeLaw
      (A := (Over.pullback (New.Arakelov.complexBase (canonicalCMStageField P s).val.toRingHom)).obj
        (canonicalCMStage P s).principal.group)
      ((canonicalCMStage P s).principal.line.picClass.pull
        ((Over.mapPullbackAdj (New.Arakelov.complexBase (canonicalCMStageField P s).val.toRingHom)).counit.app
          (canonicalCMStage P s).principal.group).left) :=
  let G := canonicalCMStage P s
  G.principal.cubeLaw_of_markedThetaPowers P s G.uniformisation G.lattice (canonicalCMStage_powers P s)

/-- **Unconditional complex-fibre `𝓞 (P.E s)`-linear isomorphism**
`P.cmVariety s ≅ (canonicalCMStage P s).principal.group_ℂ` preserving the uniformisation. -/
theorem canonicalCMStage_iso_cmVariety (P : Parameters k) (s : ℕ) :
    ∃ j : P.cmVariety s ≅
      (Over.pullback (New.Arakelov.complexBase (canonicalCMStageField P s).val.toRingHom)).obj
        (canonicalCMStage P s).principal.group,
      (letI := (canonicalCMStage P s).action; IsLinear (R := 𝓞 (P.E s)) j.hom) ∧
      ∀ z : InfinitePlace (P.E s) × Unit → ℂ,
        (P.cmVarietyUniformisation s).expMap z ≫ j.hom =
          (canonicalCMStage P s).uniformisation.expMap z :=
  let M := physicalIntegralModel P s
  ⟨M.marking.symm, by
    let := M.stage.action
    let : IsLinear (R := 𝓞 (P.E s)) M.marking.hom := M.cmLinear
    exact CubicalFibreModel.isLinearInv M.marking, fun z ↦ by
      change (P.cmVarietyUniformisation s).expMap z ≫ M.marking.inv = M.stage.uniformisation.expMap z
      rw [← M.marked, Category.assoc, M.marking.hom_inv_id, Category.comp_id]⟩

/-- **CM-equivariance of the complex uniformisation on `canonicalCMStage P s`:**
public witness for the `cm` argument of `StageModelFromPrincipal.exists_of_principalModel_and_etaleChart`
(`erh-31` Record 122 3c). -/
theorem canonicalCMStage_uniformisation_cm (P : Parameters k) (s : ℕ)
    (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ) :
    letI := (canonicalCMStage P s).action
    (canonicalCMStage P s).uniformisation.expMap (cmActionFock (P.E s) Unit a z) =
      a • (canonicalCMStage P s).uniformisation.expMap z := by
  let G := canonicalCMStage P s
  let _ := G.action
  let h := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (New.Arakelov.complexBase (canonicalCMStageField P s).val.toRingHom) (A := G.principal.group)
  apply h.pointEquiv.injective
  apply (cancel_epi (complexBaseIso (canonicalCMStageField P s).val.toRingHom).hom).mp
  rw [map_smul, ModuleObj.comp_smul]
  exact G.cm_marked a z

/-- **Unconditional integral ideal quotients on `canonicalCMStage P s`**
(wires `MarkedStageIdealKernel.integralIdealQuotients` onto the single canonical stage). -/
theorem canonicalCMStage_idealQuotients (P : Parameters k) (s : ℕ) :
    (canonicalCMStage P s).HasIntegralIdealQuotients :=
  (canonicalCMStage P s).integralIdealQuotients

/-- **Unconditional unit torsion reading on `(canonicalCMStage P s).chart` at EVERY prime `p`**
(ZERO hypotheses — supplies `h_prim` directly from `hvac` with no `TM.K` matching needed!). -/
theorem canonicalCMStage_exists_unit_ratShift (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s,
      ‖ιₚ (ratShift γ
        ((canonicalCMStage P s).chart.sectionFunction (canonicalCMStage P s).principal.section) 0)‖ = 1 :=
  (canonicalCMStage P s).exists_unit_ratShift P s p

/-- **Exact Serre-tensor Faltings height of `canonicalCMStage P s`:**
`faltingsHeight (canonicalCMStage P s).principal.group = [P.E s : P.F] * (bottomCMModelFamily P).height P.vacuumBottomCMType`
unconditionally for EVERY totally real field `k` and EVERY stage `s`! -/
theorem canonicalCMStage_faltingsHeight (P : Parameters k) (s : ℕ) :
    New.Arakelov.faltingsHeight (canonicalCMStage P s).principal.group =
      (Module.finrank P.F (P.E s) : ℝ) *
        (bottomCMModelFamily P).height P.vacuumBottomCMType := by
  obtain ⟨j, hj_lin, -⟩ := canonicalCMStage_iso_cmVariety P s
  have : IsAdditive j.hom := hj_lin.toIsAddMonHom
  let σ := (canonicalCMStageField P s).val.toRingHom
  have hinj : Function.Injective (σ.comp (algebraMap (𝓞 (canonicalCMStageField P s))
      (canonicalCMStageField P s))) := fun _ _ h ↦ Subtype.ext (σ.injective h)
  have : IsSchemeTheoreticallyDominant (New.Arakelov.complexBase σ) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hinj
  let _ : ModuleObj ℤ (canonicalCMStage P s).principal.group := instModuleObjInt
  let _ : ModuleObj ℤ (P.cmVariety s) := instModuleObjInt
  let p_s := (IsGroupBaseChange.toInt
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := (canonicalCMStage P s).principal.group)
      (New.Arakelov.complexBase σ))).precomp_iso j
  have hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s)))
      (canonicalCMStage P s).principal.group.hom :=
    ModelDescent.relativeDimension_of_complex_fibre (canonicalCMStage P s).principal.group
      p_s.isPullback (P.smoothOfRelativeDimension_cmVariety s)
  have hhh : New.Arakelov.HasHeight (canonicalCMStage P s).principal.group :=
    ERH.hasHeight_of_iso_cmVariety P s σ j hdim
  exact ERH.faltingsHeight_stage_eq_finrank_mul_bottomCMModelFamily P s σ hhh p_s

/-- Base change of the normalized physical stage to the specified coefficient field. -/
def canonicalCMStageOver (P : Parameters k) (s : ℕ) (M : IntermediateField ℚ ℂ) [NumberField M]
    (hM : canonicalCMStageField P s ≤ M) :
    MarkedPrincipalCMStage P s M :=
  (((canonicalCMStage P s).toIntegralCMStage P s).exists_signedPullback_overfield hM).choose.toMarkedPrincipalCMStage

/-- On the canonical overfield stage, one CM-linear Cartesian projection carries
the line, the exponential, and the signed generator on every test ring. -/
theorem canonicalCMStageOver_signedPullback (P : Parameters k) (s : ℕ) (M : IntermediateField ℚ ℂ)
    [NumberField M] (hM : canonicalCMStageField P s ≤ M) :
    ((canonicalCMStage P s).toIntegralCMStage P s).IsSignedPullback hM
      ((canonicalCMStageOver P s M hM).toIntegralCMStage P s) :=
  (((canonicalCMStage P s).toIntegralCMStage P s).exists_signedPullback_overfield hM).choose_spec.1

/-- `canonicalCMStageOver P s M hM` is a base change of `(canonicalCMStage P s).principal.group`. -/
theorem canonicalCMStageOver_isBaseChangeOf (P : Parameters k) (s : ℕ) (M : IntermediateField ℚ ℂ)
    [NumberField M] (hM : canonicalCMStageField P s ≤ M) :
    letI := (canonicalCMStage P s).action
    ((canonicalCMStageOver P s M hM).toIntegralCMStage P s).IsBaseChangeOf
      (canonicalCMStage P s).principal.group :=
  let h := canonicalCMStageOver_signedPullback P s M hM
  ⟨hM, h.choose, h.choose_spec.1⟩

/-- **Exact section-function preservation across overfields:** `canonicalCMStageOver P s M hM` has the
IDENTICAL complex vacuum section function as `canonicalCMStage P s` (eliminating the `Classical.choose`
fixed-point trap in `hvac`!). -/
theorem canonicalCMStageOver_sectionFunction_eq (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M) :
    (canonicalCMStage P s).chart.sectionFunction (canonicalCMStage P s).principal.section =
      (canonicalCMStageOver P s M hM).chart.sectionFunction
        (canonicalCMStageOver P s M hM).principal.section :=
  (((canonicalCMStage P s).toIntegralCMStage P s).exists_signedPullback_overfield hM).choose_spec.2.1

/-- **Canonical 100% unconditional `HasMarkedThetaPowers`** on `canonicalCMStageOver P s M hM`. -/
theorem canonicalCMStageOver_powers (P : Parameters k) (s : ℕ) (M : IntermediateField ℚ ℂ)
    [NumberField M] (hM : canonicalCMStageField P s ≤ M) :
    HasMarkedThetaPowers (E := P.E s)
      (canonicalCMStageOver P s M hM).principal (canonicalCMStageOver P s M hM).uniformisation :=
  (canonicalCMStageOver P s M hM).hasMarkedThetaPowers P s

open CategoryTheory AlgebraicGeometry Filter Topology New.Variety New.MarkedFrame in
open scoped MonoidalCategory in
/-- A signed pullback with the same complex section function transports the
marked exponential, integral chart opens and their normalized Taylor readings
along one CM-linear projection. -/
theorem chartFrame_of_signedStagePullback (P : Parameters k) (s : ℕ)
    {F T : IntermediateField ℚ ℂ} [NumberField F] [NumberField T] {j : F ≤ T}
    (A : MarkedPrincipalCMStage P s F) (B : MarkedPrincipalCMStage P s T)
    (pull : (A.toIntegralCMStage P s).IsSignedPullback j (B.toIntegralCMStage P s))
    (same : A.chart.sectionFunction A.principal.section = B.chart.sectionFunction B.principal.section) :
    letI := A.action
    letI := B.action
    ∃ (π : (Over.map (specMap (ringOfIntegersIncl j))).obj B.principal.group ⟶ A.principal.group)
      (e : B.principal.chart ≃ A.principal.chart),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ π ∧
      (∀ i, B.principal.line.opens i = π.left ⁻¹ᵁ A.principal.line.opens (e i)) ∧
      (∀ z, B.chart.point z ≫ π.left = A.chart.point z) ∧
      ∀ i, LandsIn (A.chart.point 0) (A.principal.line.opens (e i)) →
        LandsIn (B.chart.point 0) (B.principal.line.opens i) ∧
        ∀ (t v : P.Φ s → ℂ),
          taylorAtZero (fun c : ℂ ↦ B.chart.basis (fun y ↦ c * (t y.1 * v y.1)) i / B.chart.basis 0 i) =
          taylorAtZero (fun c : ℂ ↦ A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (e i) / A.chart.basis 0 (e i)) := by
  have nonzero := A.principal.sectionFunction_ne_zero (P := P) A.parallelogram A.uniformisation A.chart rfl
  obtain ⟨π,e,cart,opens,mark,basis⟩ := IntegralCMStage.IsSignedPullback.chartBases _
    pull same nonzero
  change ∀ z, B.chart.point z ≫ π.left = A.chart.point z at mark
  change ∀ i, B.principal.line.opens i = π.left ⁻¹ᵁ A.principal.line.opens (e i) at opens
  change ∀ z i, LandsIn (B.chart.point z) (B.principal.line.opens i) →
    B.chart.basis z i = A.chart.basis z (e i) at basis
  refine ⟨π,e,cart,opens,mark,?_⟩
  intro i hi
  have h0 : LandsIn (B.chart.point 0) (B.principal.line.opens i) := by
    rw [opens]
    exact landsIn_preimage.mpr ((mark 0).symm ▸ hi)
  refine ⟨h0,?_⟩
  intro t v
  let line (c : ℂ) (y : P.Φ s × Unit) := c * (t y.1 * v y.1)
  have cont : Continuous line := by dsimp [line]; fun_prop
  have line0 : line 0 = 0 := by ext y; simp [line]
  have near := (B.chart.holomorphic 0 (B.principal.isSection.1 i) h0).1
  have tend : Tendsto line (𝓝 0) (𝓝 0) := line0 ▸ cont.tendsto 0
  apply taylorAtZero_eq_of_germ
  filter_upwards [tend.eventually near] with c hc
  exact congrArg₂ (· / ·) (basis (line c) i hc) (basis 0 i h0)

open CategoryTheory AlgebraicGeometry Filter Topology New.Variety New.MarkedFrame in
open scoped MonoidalCategory in
/-- The chart index for the normalized signed frame transports through the
canonical projection. Its Taylor series in every marked direction is unchanged. -/
theorem canonicalCMStageOver_chartFrame (P : Parameters k) (s : ℕ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (j : canonicalCMStageField P s ≤ F) :
    let A := canonicalCMStage P s
    let B := canonicalCMStageOver P s F j
    letI := A.action
    letI := B.action
    ∃ (π : (Over.map (specMap (ringOfIntegersIncl j))).obj B.principal.group ⟶ A.principal.group)
      (e : B.principal.chart ≃ A.principal.chart),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ π ∧
      (∀ i, B.principal.line.opens i = π.left ⁻¹ᵁ A.principal.line.opens (e i)) ∧
      (∀ z, B.chart.point z ≫ π.left = A.chart.point z) ∧
      ∀ i, LandsIn (A.chart.point 0) (A.principal.line.opens (e i)) →
        LandsIn (B.chart.point 0) (B.principal.line.opens i) ∧
        ∀ (t v : P.Φ s → ℂ),
          taylorAtZero (fun c : ℂ ↦ B.chart.basis (fun y ↦ c * (t y.1 * v y.1)) i / B.chart.basis 0 i) =
          taylorAtZero (fun c : ℂ ↦ A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (e i) / A.chart.basis 0 (e i)) :=
  chartFrame_of_signedStagePullback P s _ _ (canonicalCMStageOver_signedPullback P s F j)
    (canonicalCMStageOver_sectionFunction_eq P s F j)

open CategoryTheory AlgebraicGeometry New.Variety in
open scoped MonoidalCategory in
/-- The same chart index carries the integral zero section before and after
extension of the coefficient field. At this index the normalized analytic
frame has the same Taylor series in every marked direction. -/
theorem canonicalCMStageOver_integralOriginFrame (P : Parameters k) (s : ℕ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (j : canonicalCMStageField P s ≤ F) :
    let A := canonicalCMStage P s
    let B := canonicalCMStageOver P s F j
    ∃ e : B.principal.chart ≃ A.principal.chart, ∀ i,
      (LandsIn (0 : 𝟙_ _ ⟶ B.principal.group).left (B.principal.line.opens i) ↔
        LandsIn (0 : 𝟙_ _ ⟶ A.principal.group).left (A.principal.line.opens (e i))) ∧
      (LandsIn (A.chart.point 0) (A.principal.line.opens (e i)) →
        ∀ (t v : P.Φ s → ℂ),
          taylorAtZero (fun c : ℂ ↦ B.chart.basis (fun y ↦ c * (t y.1 * v y.1)) i / B.chart.basis 0 i) =
          taylorAtZero (fun c : ℂ ↦ A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (e i) / A.chart.basis 0 (e i))) := by
  intro A B
  let := A.action
  let := B.action
  let f := specMap (ringOfIntegersIncl j)
  have integral : (ringOfIntegersIncl j).IsIntegral := by
    let : Algebra (𝓞 (canonicalCMStageField P s)) (𝓞 F) := (ringOfIntegersIncl j).toAlgebra
    exact fun r ↦ (RingOfIntegers.isIntegral r).tower_top
  have surj : Surjective f := ⟨integral.comap_surjective (fun _ _ eq ↦
    RingOfIntegers.ext (Subtype.ext (congrArg (fun z : 𝓞 F ↦ ((z : F) : ℂ)) eq)))⟩
  obtain ⟨π,e,cart,opens,_,germs⟩ := canonicalCMStageOver_chartFrame P s F j
  have zero : (0 : 𝟙_ _ ⟶ B.principal.group).left ≫ π.left =
      f ≫ (0 : 𝟙_ _ ⟶ A.principal.group).left := by
    have pushed := congrArg CommaMorphism.left (cart.push_zero (u := 𝟙 _) (Category.id_comp f))
    exact pushed.trans (New.Arakelov.comp_zeroSection _).symm
  refine ⟨e,fun i ↦ ⟨?_,fun occ ↦ (germs i occ).2⟩⟩
  rw [opens, landsIn_preimage, zero]
  constructor
  · intro occ x _
    obtain ⟨y,rfl⟩ := surj.surj x
    exact occ (TopologicalSpace.Opens.mem_top y)
  · exact fun occ ↦ occ.comp f

open New.Variety New.MarkedFrame in
/-- A frame chosen after extending the coefficient field has the same normalized
Taylor reading on any further canonical stage, including the flagship compositum. -/
theorem canonicalCMStageOver_chartFrame_between (P : Parameters k) (s : ℕ)
    (F T : IntermediateField ℚ ℂ) [NumberField F] [NumberField T]
    (hF : canonicalCMStageField P s ≤ F) (hT : canonicalCMStageField P s ≤ T) :
    let A := canonicalCMStageOver P s F hF
    let B := canonicalCMStageOver P s T hT
    ∃ e : A.principal.chart ≃ B.principal.chart, ∀ i, LandsIn (A.chart.point 0) (A.principal.line.opens i) →
      LandsIn (B.chart.point 0) (B.principal.line.opens (e i)) ∧
      ∀ (t v : P.Φ s → ℂ),
        taylorAtZero (fun c : ℂ ↦ A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) i / A.chart.basis 0 i) =
        taylorAtZero (fun c : ℂ ↦ B.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (e i) / B.chart.basis 0 (e i)) := by
  intro A B
  let G := canonicalCMStage P s
  obtain ⟨π,a,_,opens,mark,first⟩ := canonicalCMStageOver_chartFrame P s F hF
  obtain ⟨_,b,_,_,_,second⟩ := canonicalCMStageOver_chartFrame P s T hT
  refine ⟨a.trans b.symm,?_⟩
  intro i hi
  have inside : LandsIn (G.chart.point 0) (G.principal.line.opens (a i)) :=
    mark 0 ▸ landsIn_preimage.mp ((opens i) ▸ hi)
  have next : LandsIn (G.chart.point 0) (G.principal.line.opens (b (b.symm (a i)))) := by
    simpa only [Equiv.apply_symm_apply] using inside
  obtain ⟨hit, eqn⟩ := second (b.symm (a i)) next
  refine ⟨hit,fun t v ↦ ?_⟩
  have back := (eqn t v).symm
  simp only [Equiv.apply_symm_apply] at back
  exact ((first i inside).2 t v).trans back

/-- **CM-equivariance of the complex uniformisation on `canonicalCMStageOver P s M hM`:**
public witness for the `cm` argument of `StageModelFromPrincipal.exists_of_principalModel_and_etaleChart`
(`erh-31` Record 122 3c). -/
theorem canonicalCMStageOver_uniformisation_cm (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    (a : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ) :
    letI := (canonicalCMStageOver P s M hM).action
    (canonicalCMStageOver P s M hM).uniformisation.expMap (cmActionFock (P.E s) Unit a z) =
      a • (canonicalCMStageOver P s M hM).uniformisation.expMap z := by
  let G := canonicalCMStageOver P s M hM
  let _ := G.action
  let h := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (New.Arakelov.complexBase M.val.toRingHom) (A := G.principal.group)
  apply h.pointEquiv.injective
  apply (cancel_epi (complexBaseIso M.val.toRingHom).hom).mp
  rw [map_smul, ModuleObj.comp_smul]
  exact G.cm_marked a z

/-- The actual overfield stage, completed at each of its own finite places. -/
theorem canonicalCMStageOver_signedCompletions (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M) :
    ((canonicalCMStage P s).toIntegralCMStage P s).HasSignedCompletedModels P s
      ((canonicalCMStageOver P s M hM).toIntegralCMStage P s) hM ∧
    ((canonicalCMStage P s).toIntegralCMStage P s).HasCompletedIdealQuotientComparison
      ((canonicalCMStageOver P s M hM).toIntegralCMStage P s) hM :=
  ⟨IntegralCMStage.signedCompletedModels_of_pullback P s _ _ (canonicalCMStageOver_signedPullback P s M hM),
    IntegralCMStage.completedIdealQuotientComparison _ _ hM⟩

/-- Integral isogenies on the overfield stage, chosen compatibly with all completions. -/
theorem canonicalCMStageOver_idealQuotients (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M) :
    (canonicalCMStageOver P s M hM).HasIntegralIdealQuotients := by
  intro J hJ
  obtain ⟨Y, abY, ordY, q, r, _, _, _, _, _, hW, _⟩ :=
    (canonicalCMStageOver_signedCompletions P s M hM).2 J hJ
  exact ⟨Y, abY, ordY, q, r, hW⟩

private lemma zero_comp_of_isGroupBaseChange {S S' : Scheme.{0}} {f : S' ⟶ S} {R : Type} [Ring R]
    {A : Over S} [AddObj A] [ModuleObj R A] {B : Over S'} [AddObj B] [ModuleObj R B]
    {π : (Over.map f).obj B ⟶ A} (cart : IsGroupBaseChange (R := R) f π) :
    (0 : Over.mk (𝟙 S') ⟶ B).left ≫ π.left = f ≫ (0 : Over.mk (𝟙 S) ⟶ A).left := by
  have h1 : (Over.map f).map (0 : Over.mk (𝟙 S') ⟶ B) ≫ π =
      (0 : (Over.map f).obj (Over.mk (𝟙 S')) ⟶ A) :=
    cart.linear (U := Over.mk (𝟙 S')) |>.map_zero
  have h2 : (Over.homMk f (by simp) : (Over.map f).obj (Over.mk (𝟙 S')) ⟶ Over.mk (𝟙 S)) ≫
      (0 : Over.mk (𝟙 S) ⟶ A) = 0 := AddMonObj.comp_zero _
  exact congrArg CommaMorphism.left (h1.trans h2.symm)

private lemma surjective_specMap_ringOfIntegersIncl {K F : IntermediateField ℚ ℂ}
    [NumberField K] [NumberField F] (hKF : K ≤ F) :
    Function.Surjective (specMap (ringOfIntegersIncl hKF)).base := by
  let _ : Algebra (𝓞 K) (𝓞 F) := (ringOfIntegersIncl hKF).toAlgebra
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 F)) := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun z : 𝓞 F ↦ (z : F).val) hxy))
  have _ : FaithfulSMul (𝓞 K) (𝓞 F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have _ : Algebra.IsIntegral (𝓞 K) (𝓞 F) :=
    ⟨fun x ↦ (IsIntegral.of_finite ℤ x).tower_top⟩
  intro p
  obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective (𝓞 K) (𝓞 F) p
  exact ⟨q, hq⟩

open New.Variety New.MarkedFrame in
/-- **Integral zero-section + Taylor-frame transport between ANY two canonical overfields**
(`erh-31` Record 122 3b + `CMCartierMarkedStage.exists_canonicalCMStageOver_goodPrimeData`):
transports a chart index `i` between `canonicalCMStageOver P s F hF` and
`canonicalCMStageOver P s T hT` preserving BOTH the whole integral zero section over `Spec (𝓞 T)`
(hence `integralZero ≫ counit` at every prime `p`), the complex origin `chart.point 0`, AND
all directional normalized Taylor readings `taylorAtZero (basis (c * t * v) i / basis 0 i)`. -/
theorem canonicalCMStageOver_chartFrame_between_zero (P : Parameters k) (s : ℕ)
    (F T : IntermediateField ℚ ℂ) [NumberField F] [NumberField T]
    (hF : canonicalCMStageField P s ≤ F) (hT : canonicalCMStageField P s ≤ T) :
    let A := canonicalCMStageOver P s F hF
    let B := canonicalCMStageOver P s T hT
    ∃ e : A.principal.chart ≃ B.principal.chart,
      (∀ i, LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ A.principal.group).left
          (A.principal.line.opens i) →
        LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 T)))) ⟶ B.principal.group).left
          (B.principal.line.opens (e i))) ∧
      (∀ i, LandsIn (A.chart.point 0) (A.principal.line.opens i) →
        LandsIn (B.chart.point 0) (B.principal.line.opens (e i)) ∧
        ∀ (t v : P.Φ s → ℂ),
          taylorAtZero (fun c : ℂ ↦ A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) i / A.chart.basis 0 i) =
          taylorAtZero (fun c : ℂ ↦ B.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (e i) / B.chart.basis 0 (e i))) := by
  intro A B
  let G := canonicalCMStage P s
  let _ := G.action
  let _ := A.action
  let _ := B.action
  obtain ⟨πF, a, cartF, opensF, markF, first⟩ := canonicalCMStageOver_chartFrame P s F hF
  obtain ⟨πT, b, cartT, opensT, _, second⟩ := canonicalCMStageOver_chartFrame P s T hT
  refine ⟨a.trans b.symm, ?_, ?_⟩
  · intro i hi
    have h0F := zero_comp_of_isGroupBaseChange cartF
    have h0T := zero_comp_of_isGroupBaseChange cartT
    have hG_comp : LandsIn (specMap (ringOfIntegersIncl hF) ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 (canonicalCMStageField P s))))) ⟶ G.principal.group).left)
        (G.principal.line.opens (a i)) :=
      h0F ▸ landsIn_preimage.mp ((opensF i) ▸ hi)
    have hG : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 (canonicalCMStageField P s))))) ⟶
        G.principal.group).left (G.principal.line.opens (a i)) := by
      intro p _
      obtain ⟨q, rfl⟩ := surjective_specMap_ringOfIntegersIncl hF p
      exact hG_comp (Set.mem_univ q)
    have hB_pre : LandsIn ((0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 T)))) ⟶ B.principal.group).left ≫
        πT.left) (G.principal.line.opens (b (b.symm (a i)))) := by
      rw [Equiv.apply_symm_apply, h0T]
      exact hG.comp _
    rw [Equiv.trans_apply, opensT]
    exact landsIn_preimage.mpr hB_pre
  · intro i hi
    have inside : LandsIn (G.chart.point 0) (G.principal.line.opens (a i)) :=
      markF 0 ▸ landsIn_preimage.mp ((opensF i) ▸ hi)
    have next : LandsIn (G.chart.point 0) (G.principal.line.opens (b (b.symm (a i)))) := by
      simpa only [Equiv.apply_symm_apply] using inside
    obtain ⟨hit, eqn⟩ := second (b.symm (a i)) next
    refine ⟨hit, fun t v ↦ ?_⟩
    have back := (eqn t v).symm
    simp only [Equiv.apply_symm_apply] at back
    exact ((first i inside).2 t v).trans back

/-- The canonical stage over the larger field is the signed pullback of the
canonical stage over the intermediate field, with its actual CM action and section. -/
theorem canonicalCMStageOver_signedPullback_between (P : Parameters k) (s : ℕ)
    {F T : IntermediateField ℚ ℂ} [NumberField F] [NumberField T]
    (hF : canonicalCMStageField P s ≤ F) (j : F ≤ T) :
    ((canonicalCMStageOver P s F hF).toIntegralCMStage P s).IsSignedPullback j
      ((canonicalCMStageOver P s T (hF.trans j)).toIntegralCMStage P s) :=
  IntegralCMStage.IsSignedPullback.factor _ j
    (canonicalCMStageOver_signedPullback P s F hF) (canonicalCMStageOver_signedPullback P s T (hF.trans j))

/-- An index of the fixed overfield presentation contains the entire integral zero. -/
private theorem exists_canonicalCMStageOver_originIdx (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K) :
    let A := canonicalCMStage P s
    let B := canonicalCMStageOver P s K j
    ∃ i : B.principal.chart, LandsIn (0 : Over.mk (𝟙 _) ⟶ B.principal.group).left
      (B.principal.line.opens i) ∧ ∀ z, LandsIn (B.chart.point z) (B.principal.line.opens i) →
        B.chart.basis z i = A.chart.basis z (canonicalCMStage_originIdx P s) := by
  intro A B
  let _ := A.action
  let _ := B.action
  have nonzero := A.principal.sectionFunction_ne_zero (P := P) A.parallelogram A.uniformisation A.chart rfl
  obtain ⟨π,e,cart,opens,_,basis⟩ := IntegralCMStage.IsSignedPullback.chartBases _
    (canonicalCMStageOver_signedPullback P s K j) (canonicalCMStageOver_sectionFunction_eq P s K j) nonzero
  change ∀ i, B.principal.line.opens i = π.left ⁻¹ᵁ A.principal.line.opens (e i) at opens
  change ∀ z i, LandsIn (B.chart.point z) (B.principal.line.opens i) →
    B.chart.basis z i = A.chart.basis z (e i) at basis
  let i := e.symm (canonicalCMStage_originIdx P s)
  have idx : e i = canonicalCMStage_originIdx P s := e.apply_symm_apply _
  have zero : (0 : Over.mk (𝟙 _) ⟶ B.principal.group).left ≫ π.left =
      specMap (ringOfIntegersIncl j) ≫ (0 : Over.mk (𝟙 _) ⟶ A.principal.group).left := by
    have hc : IsGroupBaseChange (R := 𝓞 (P.E s)) (A := A.principal.group) (B := B.principal.group)
        (specMap (ringOfIntegersIncl j)) π := cart
    have pushed := congrArg CommaMorphism.left (hc.push_zero (u := 𝟙 _) (Category.id_comp (specMap (ringOfIntegersIncl j))))
    exact pushed.trans (New.Arakelov.comp_zeroSection _).symm
  refine ⟨i, ?_, fun z hit ↦ (basis z i hit).trans (congrArg (A.chart.basis z) idx)⟩
  have h : LandsIn (specMap (ringOfIntegersIncl j) ≫ (0 : Over.mk (𝟙 _) ⟶ A.principal.group).left)
      (A.principal.line.opens (canonicalCMStage_originIdx P s)) := (canonicalCMStage_originIdx_landsIn P s).comp _
  exact (opens i).symm ▸ landsIn_preimage.mpr (zero.symm ▸ (idx.symm ▸ h))

/-- The integral-origin chart used by the chart-data factory over `K`. -/
def canonicalCMStageOver_originIdx (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K) :
    (canonicalCMStageOver P s K j).principal.chart :=
  (exists_canonicalCMStageOver_originIdx P s K j).choose

theorem canonicalCMStageOver_originIdx_landsIn (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K) :
    let B := canonicalCMStageOver P s K j
    LandsIn (0 : Over.mk (𝟙 _) ⟶ B.principal.group).left
      (B.principal.line.opens (canonicalCMStageOver_originIdx P s K j)) :=
  (exists_canonicalCMStageOver_originIdx P s K j).choose_spec.1

/-- The distinguished overfield frame has the same value in every occupied marked
coordinate as the original arithmetic frame. -/
theorem canonicalCMStageOver_originIdx_frame (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K) :
    let A := canonicalCMStage P s
    let B := canonicalCMStageOver P s K j
    let i := canonicalCMStageOver_originIdx P s K j
    B.chart.basis 0 i = 1 ∧ ∀ z, LandsIn (B.chart.point z) (B.principal.line.opens i) →
      B.chart.basis z i = A.chart.basis z (canonicalCMStage_originIdx P s) := by
  intro A B i
  have reads := (exists_canonicalCMStageOver_originIdx P s K j).choose_spec.2
  refine ⟨(reads 0 ?_).trans (canonicalCMStage_originIdx_basis P s), reads⟩
  rw [SignedCharts.point_zero]
  exact (canonicalCMStageOver_originIdx_landsIn P s K j).comp _

open Filter Topology New.MarkedFrame in
/-- In every scaled direction the distinguished overfield chart reads the
normalized Taylor germ of the original canonical theta frame. -/
theorem canonicalCMStageOver_originIdx_absoluteTaylor (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K)
    (t v : P.Φ s → ℂ) :
    let A := canonicalCMStage P s
    let B := canonicalCMStageOver P s K j
    let i := canonicalCMStageOver_originIdx P s K j
    let arc := fun (c : ℂ) (y : P.Φ s × Unit) ↦ t y.1 * (c * v y.1)
    taylorAtZero (fun c ↦ B.chart.basis (arc c) i / B.chart.basis 0 i) =
      taylorAtZero (fun c ↦ A.chart.basis (arc c) (canonicalCMStage_originIdx P s)) := by
  intro A B i arc
  obtain ⟨one,frame⟩ := canonicalCMStageOver_originIdx_frame P s K j
  change B.chart.basis 0 i = 1 at one
  have hit : LandsIn (B.chart.point 0) (B.principal.line.opens i) := by
    rw [SignedCharts.point_zero]
    exact (canonicalCMStageOver_originIdx_landsIn P s K j).comp _
  have near := (B.chart.holomorphic 0 (B.principal.isSection.1 i) hit).1
  have zero : arc 0 = 0 := by ext; simp [arc]
  have cont : Continuous arc := by dsimp [arc]; fun_prop
  have tends : Tendsto arc (𝓝 0) (𝓝 0) := zero ▸ cont.tendsto 0
  apply taylorAtZero_eq_of_germ
  filter_upwards [tends.eventually near] with c hc
  rw [one, div_one]
  exact frame _ hc

open New.Variety New.MarkedFrame in
/-- **The normalized directional Taylor reading at `canonicalCMStageOver_originIdx P s M hM`
agrees identically with `canonicalCMStage_originIdx P s`** (hence agrees across ALL overfields
`F, T ≥ canonicalCMStageField P s`, including `chartField` and the flagship compositum `model.K`!). -/
theorem canonicalCMStageOver_originIdx_taylor (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (hM : canonicalCMStageField P s ≤ M)
    (t v : P.Φ s → ℂ) :
    let A := canonicalCMStage P s
    let B := canonicalCMStageOver P s M hM
    taylorAtZero (fun c : ℂ ↦
      B.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (canonicalCMStageOver_originIdx P s M hM) /
        B.chart.basis 0 (canonicalCMStageOver_originIdx P s M hM)) =
    taylorAtZero (fun c : ℂ ↦
      A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (canonicalCMStage_originIdx P s) /
        A.chart.basis 0 (canonicalCMStage_originIdx P s)) := by
  have h := canonicalCMStageOver_originIdx_absoluteTaylor P s M hM t v
  simpa only [canonicalCMStage_originIdx_basis, div_one, mul_left_comm] using h

open New.Variety New.MarkedFrame in
/-- **Direct normalized directional Taylor-reading equality between ANY two canonical overfields
at the canonical global origin chart index `canonicalCMStageOver_originIdx`.** -/
theorem canonicalCMStageOver_originIdx_taylor_between (P : Parameters k) (s : ℕ)
    (F T : IntermediateField ℚ ℂ) [NumberField F] [NumberField T]
    (hF : canonicalCMStageField P s ≤ F) (hT : canonicalCMStageField P s ≤ T)
    (t v : P.Φ s → ℂ) :
    let A := canonicalCMStageOver P s F hF
    let B := canonicalCMStageOver P s T hT
    taylorAtZero (fun c : ℂ ↦
      A.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (canonicalCMStageOver_originIdx P s F hF) /
        A.chart.basis 0 (canonicalCMStageOver_originIdx P s F hF)) =
    taylorAtZero (fun c : ℂ ↦
      B.chart.basis (fun y ↦ c * (t y.1 * v y.1)) (canonicalCMStageOver_originIdx P s T hT) /
        B.chart.basis 0 (canonicalCMStageOver_originIdx P s T hT)) :=
  (canonicalCMStageOver_originIdx_taylor P s F hF t v).trans
    (canonicalCMStageOver_originIdx_taylor P s T hT t v).symm

/-- **Exact Serre-tensor Faltings height of `canonicalCMStageOver P s M hM`** for ANY
`M ≥ canonicalCMStageField P s`. -/
theorem canonicalCMStageOver_faltingsHeight (P : Parameters k) (s : ℕ) (M : IntermediateField ℚ ℂ)
    [NumberField M] (hM : canonicalCMStageField P s ≤ M) :
    New.Arakelov.faltingsHeight (canonicalCMStageOver P s M hM).principal.group =
      (Module.finrank P.F (P.E s) : ℝ) *
        (bottomCMModelFamily P).height P.vacuumBottomCMType := by
  let G := canonicalCMStageOver P s M hM
  obtain ⟨i, ⟨hi_lin, -⟩, -⟩ := G.existsUnique_cmVarietyIso P s
  let j := i.symm
  have : IsAdditive j.hom := by
    let _ : IsAddMonHom i.hom := hi_lin.toIsAddMonHom
    exact inferInstanceAs (IsAddMonHom i.inv)
  let σ := M.val.toRingHom
  have hinj : Function.Injective (σ.comp (algebraMap (𝓞 M) M)) := fun _ _ h ↦
    Subtype.ext (σ.injective h)
  have : IsSchemeTheoreticallyDominant (New.Arakelov.complexBase σ) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hinj
  let _ : ModuleObj ℤ G.principal.group := instModuleObjInt
  let _ : ModuleObj ℤ (P.cmVariety s) := instModuleObjInt
  let p_s := (IsGroupBaseChange.toInt
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group)
      (New.Arakelov.complexBase σ))).precomp_iso j
  have hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s)))
      G.principal.group.hom :=
    ModelDescent.relativeDimension_of_complex_fibre G.principal.group
      p_s.isPullback (P.smoothOfRelativeDimension_cmVariety s)
  have hhh : New.Arakelov.HasHeight G.principal.group :=
    ERH.hasHeight_of_iso_cmVariety P s σ j hdim
  exact ERH.faltingsHeight_stage_eq_finrank_mul_bottomCMModelFamily P s σ hhh p_s

open VacuumDescent VacuumDescent.CubicalFibreModel New.Variety in
open scoped Classical MonoidalCategory in
/-- The regular coefficient in the arithmetic origin frame reads the actual
endpoint vacuum, with one normalized analytic factor and its signed period
law. Every based integral formal point at every place lands in this open. -/
theorem canonicalCMStageOver_arithmeticOriginVacuum (P : Parameters k) (s : ℕ)
    (K : IntermediateField ℚ ℂ) [NumberField K] (j : canonicalCMStageField P s ≤ K) :
    let G := canonicalCMStageOver P s K j
    let D := G.principal
    let M := D.model G.parallelogram
    ∃ (U : D.group.left.Opens) (z : Spec (.of (𝓞 K)) ⟶ U)
      (w : D.chart → PointFn U) (c : Γ(U,⊤)) (F : (P.Φ s × Unit → ℂ) → ℂ),
      z ≫ U.ι = M.origin ∧ (D.line.pull U.ι).IsFrame w ∧ F 0 = 1 ∧
      (∀ i (B : CommRingCat) (t : Spec B ⟶ Spec (.of (𝓞 K))),
        LandsIn (t ≫ M.origin) (D.line.opens i) → w i B (t ≫ z) = D.rigidification i B t) ∧
      (∀ i (B : CommRingCat) (x : Spec B ⟶ U), LandsIn (x ≫ U.ι) (D.line.opens i) →
        D.section i B (x ≫ U.ι) = PointFn.ofSection c B x * w i B x) ∧
      (∀ a, LandsIn (G.chart.point a) U → AnalyticAt ℂ F a ∧ F a ≠ 0) ∧
      (∀ a i (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a → LandsIn (G.chart.point a) (D.line.opens i) →
        F a = G.chart.basis a i * w i _ x) ∧
      (∀ i, ∃ v : PointFn D.group.left, v.IsRegularOn (U ⊓ D.line.opens i) ∧
        (∀ (A : CommRingCat) (x : Spec A ⟶ U), v A (x ≫ U.ι) = w i A x) ∧
        ∀ a, LandsIn (G.chart.point a) U → LandsIn (G.chart.point a) (D.line.opens i) →
          F a = G.chart.basis a i * v _ (G.chart.point a)) ∧
      (∀ l ∈ idealLattice (P.E s) Unit, ∀ a, LandsIn (G.chart.point a) U →
        F (a + realImage l) = ahMultiplier l a * F a) ∧
      (∀ a (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = G.chart.point a →
        F a * PointFn.ofSection c _ x = D.principalScalar (P := P) G.parallelogram G.uniformisation G.chart rfl * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∀ (τ R : Type) [CommRing R] [IsLocalRing R] (b : 𝓞 K →+* R)
        (x : Spec (.of (MvPowerSeries τ R)) ⟶ D.group.left),
        specMap MvPowerSeries.constantCoeff ≫ x = specMap b ≫ M.origin → LandsIn x U := by
  intro G D M
  obtain ⟨U,z,fac,w,c,frame,norm,read⟩ := D.arithmeticOriginFrame G.parallelogram
  obtain ⟨F,analytic,coords,regular⟩ := analyticBasis_on_framed_open G.chart U frame
  let b := complexBase K.val.toRingHom
  have origin : G.chart.point 0 = b ≫ M.origin := G.chart.point_zero
  obtain ⟨i,hi⟩ := D.line.exists_landsIn (G.chart.point 0)
  change z ≫ U.ι = M.origin at fac
  have atZero : (b ≫ z) ≫ U.ι = G.chart.point 0 :=
    (Category.assoc ..).trans ((congrArg (b ≫ ·) fac).trans origin.symm)
  have hi' : LandsIn (b ≫ M.origin) (D.line.opens i) := origin ▸ hi
  have one : F 0 = 1 := by
    exact (coords 0 i (b ≫ z) atZero hi).trans
      ((congrArg (G.chart.basis 0 i * ·) (norm i _ b hi')).trans (G.chart.rigidified i (landsIn_preimage.mpr hi')))
  refine ⟨U,z,w,c,F,fac,frame,one,norm,read,analytic,coords,regular,?_,?_,?_⟩
  · intro l hl a hit
    let t := G.chart.point a
    have per := G.chart.point_period l hl a
    obtain ⟨j,hj⟩ := D.line.exists_landsIn t
    let x := IsOpenImmersion.lift U.ι t (by rw [U.range_ι]; rintro _ ⟨y,rfl⟩; exact hit (TopologicalSpace.Opens.mem_top y))
    have xf : x ≫ U.ι = t := IsOpenImmersion.lift_fac ..
    rw [coords _ j x (xf.trans per.symm) (per ▸ hj),coords a j x xf hj,G.chart.automorphy l hl a j hj,mul_assoc]
  · intro a x xf
    obtain ⟨j,hj⟩ := D.line.exists_landsIn (G.chart.point a)
    have ev := read j _ x (xf.symm ▸ hj)
    rw [xf] at ev
    have scalar := (D.principalScalar_spec_and_torsion_readings (P := P) G.parallelogram G.uniformisation G.chart rfl).2.1
    have eqn := (congrFun scalar.symm a).trans (G.chart.sectionFunction_eq D.isSection hj)
    change D.principalScalar (P := P) G.parallelogram G.uniformisation G.chart rfl * _ = _ at eqn
    rw [ev] at eqn
    rw [coords a j x xf hj,eqn]
    ring
  · intro τ R _ _ coeff x hx
    apply New.MarkedFrame.landsIn_of_constantCoeff
    have through : LandsIn M.origin U := fac ▸ (landsIn_comp_incl (t := z))
    exact hx.symm ▸ through.comp (specMap coeff)

/-- The integral generator on the canonical stage reads the fixed endpoint vacuum scalar. -/
theorem canonicalCMStage_vacuumScale (P : Parameters k) (s : ℕ) :
    let G := canonicalCMStage P s
    G.chart.sectionFunction G.principal.section =
      P.vacuumScale s • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem := by
  intro G
  let M := physicalIntegralModel P s
  have eqn := M.stage.signedScalar.property.2.symm
  rw [physicalIntegralModel_scalar P s] at eqn
  exact eqn

end ERH

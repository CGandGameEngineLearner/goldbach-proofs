import New.Reduction.PhysicalPeriodTranslations
import New.Derivatives.Vacuum.WildCRTSpecialization
import New.Reduction.PhysicalAdjointDeckReading
import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Derivatives.Sharpness.PrincipalPlaceSectionReading
import New.Derivatives.Vacuum.MarkedCharacterTranslate
import New.Reduction.PhysicalCMModel
import New.Derivatives.Vacuum.MarkedWeilWildRows
import New.Derivatives.Vacuum.WeilDivisionCalibration

/-! # Calibrated integral wild rows on the selected signed stage -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Variety
open New.GeneralLevelSurj New.LevelPrimeJetImage ERH.CMReciprocity
open scoped MonoidalCategory Classical

namespace ERH.VacuumDescent.CubicalFibreModel

@[instance_reducible] private def rightFactorFintype {A B D : Type} [Finite A] [Zero B] (e : A ≃ B × D) : Fintype D :=
  @Fintype.ofFinite D (Finite.of_surjective (fun a ↦ (e a).2)
    (fun d ↦ ⟨e.symm (0,d), congrArg Prod.snd (e.apply_symm_apply _)⟩))

/-- On the selected model above the coefficient field, all mixed Weil rows lift
to integral character-scheme points killed by the adjoint isogeny. The same
idele unit calibrates the generic labels against the global division generator. -/
theorem physicalIntegralModelAbove_signedWeilWildRows
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span {algebraMap (𝓞 P.F) (𝓞 (P.E s)) β}) :
    let N := (physicalIntegralModelAbove P s coeff).val
    let G := N.stage.toMarkedPrincipalCMStage
    let O := 𝓞 (P.E s)
    let δ := algebraMap (𝓞 P.F) O β
    let M := G.principal.model G.parallelogram
    let σ := N.F.val.toRingHom
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let H := Multiplicative (O ⧸ levelDualWildIdeal P s (p := p) β)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j := pullback.fst A.hom u
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    letI : Fintype (O ⧸ levelDualWildIdeal P s (p := p) β) := rightFactorFintype e.toEquiv
    letI : ModuleObj O M.group := G.action
    letI : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
    letI : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
    N.F = (physicalIntegralModel P s).F ⊔ coeff ∧
    ∃ (unit : (Ô (P.E s))ˣ) (mark : 𝔪.ResidueRing ≃+ Submodule.torsionBySet O (𝟙_ (Over (Spec (.of R))) ⟶ A) (starIdeal 𝔪.ideal)),
      𝔪.generator.val * ((unit : Ô (P.E s)) : 𝔸f (P.E s)) = algebraMap (P.E s) (𝔸f (P.E s)) (δ : P.E s) ∧
      (∀ a : O, -tameResidueClass 𝔪 (fun _ : Unit ↦ 𝔪.reduction
          (-(↑(unit⁻¹) : Ô (P.E s)) * algebraMap O (Ô (P.E s)) a)) = star a • divisionGenerator (star δ)) ∧
      (∀ r, let γ : Unit → P.E s := fun _ ↦
          -(tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ r) ((),()))
        ValuativeArc.genericPt (O := R) ≫ (mark r).val.left ≫ pullback.fst M.group.hom (integralBase σ p) =
          (markedExpMap (M := M) G.uniformisation (realImage γ)).left) ∧
      ∀ x : Multiplicative (O ⧸ levelWildIdeal P s (p := p) β) × Multiplicative
        (O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀)),
      ∃ row : 𝟙_ (Over (Spec (.of C))) ⟶ Z, star δ • row = 0 ∧
        ∀ h : H, specMap (MonoidAlgebra.lift R R _ (integralEvaluation h)).toRingHom ≫ row.left ≫ j =
          (mark (𝔪.reduction (-(↑(unit⁻¹) : Ô (P.E s))) * e.symm
            ((Multiplicative.toAdd x.1,Multiplicative.toAdd x.2),Multiplicative.toAdd h))).val.left := by
  intro N G O δ M σ R A H C u Z j e
  let : Fintype (O ⧸ levelDualWildIdeal P s (p := p) β) := rightFactorFintype e.toEquiv
  let : ModuleObj O M.group := G.action
  let : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
  let : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
  let T := O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀)
  let W := O ⧸ levelWildIdeal P s (p := p) β
  let D := O ⧸ levelDualWildIdeal P s (p := p) β
  have : Finite ((W × T) × D) := Finite.of_equiv _ e.toEquiv
  let : Fintype W := @Fintype.ofFinite W (Finite.of_surjective
    (fun z : (W × T) × D ↦ z.1.1) (fun x ↦ ⟨((x,0),0),rfl⟩))
  let : Fintype T := @Fintype.ofFinite T (Finite.of_surjective
    (fun z : (W × T) × D ↦ z.1.2) (fun x ↦ ⟨((0,x),0),rfl⟩))
  obtain ⟨unit, calibration, signed⟩ := exists_signed_divisionCalibration 𝔪 δ h𝔪
  obtain ⟨ξ, hξ⟩ := Ideal.Quotient.mk_surjective (𝔪.reduction (-(↑(unit⁻¹) : Ô (P.E s))))
  obtain ⟨mark, generic, rows⟩ :=
    G.signedWeilWildRows hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 ξ
  refine ⟨(physicalIntegralModelAbove_joint P s coeff).1, unit, mark, calibration, signed, generic, ?_⟩
  simpa only [hξ] using rows

open New.DiagonalizableSectionWeights ERH.GeometricSuppliers

/-- Every mixed row of the rational CRT translations extends over the whole
wild character scheme. It fixes the adjoint quotient and specializes to the
prescribed exponential translation for every multiplier and every character. -/
theorem MarkedPrincipalCMStage.adjointRowTranslations
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span {algebraMap (𝓞 P.F) (𝓞 (P.E s)) β}) :
    ∀ a : 𝓞 (P.E s),
    let O := 𝓞 (P.E s)
    let δ := algebraMap (𝓞 P.F) O β
    let M := G.principal.model G.parallelogram
    let σ := K.val.toRingHom
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let H := Multiplicative (O ⧸ levelDualWildIdeal P s (p := p) β)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    letI : Fintype (O ⧸ levelDualWildIdeal P s (p := p) β) := rightFactorFintype e.toEquiv
    letI : ModuleObj O M.group := G.action
    letI : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
    letI : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
    let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
    let U := placeModelUniformisation σ M p G.uniformisation
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
    ∀ x : Multiplicative (O ⧸ levelWildIdeal P s (p := p) β) × Multiplicative
        (O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀)),
      ∃ f : Z ⟶ Z, f.left ≫ j ≫ (star δ • 𝟙 A).left = j ≫ (star δ • 𝟙 A).left ∧
        ∀ h : H, let r := e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd)
          characterPoint j cart (integralEvaluation h) ≫ f.left ≫ j =
            (translation (U.expMap (realImage (-((a : P.E s) • γ (fun _ : Unit × Unit ↦ r)))))).left := by
  intro a O δ M σ R A H C u Z j e
  let : Fintype (O ⧸ levelDualWildIdeal P s (p := p) β) := rightFactorFintype e.toEquiv
  let : ModuleObj O M.group := G.action
  let : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
  let : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
  intro cart U γ x
  let W := O ⧸ levelWildIdeal P s (p := p) β
  let T := O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀)
  let B := O ⧸ levelDualWildIdeal P s (p := p) β
  have : Finite ((W × T) × B) := Finite.of_equiv _ e.toEquiv
  let : Fintype W := @Fintype.ofFinite W (Finite.of_surjective
    (fun z : (W × T) × B ↦ z.1.1) (fun y ↦ ⟨((y,0),0),rfl⟩))
  let : Fintype T := @Fintype.ofFinite T (Finite.of_surjective
    (fun z : (W × T) × B ↦ z.1.2) (fun y ↦ ⟨((0,y),0),rfl⟩))
  obtain ⟨mark,generic,rows⟩ := G.signedWeilWildRows hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 1
  obtain ⟨row,kill,special⟩ := rows x
  let f := translation (a • row)
  have annih : star δ • (a • row) = 0 := by rw [smul_comm,kill,smul_zero]
  have fixed : f ≫ (star δ • 𝟙 Z) = star δ • 𝟙 Z := by
    change (𝟙 Z + CartesianMonoidalCategory.toUnit Z ≫ (a • row)) ≫ (star δ • 𝟙 Z) = star δ • 𝟙 Z
    rw [ModuleObj.comp_smul,Category.comp_id,smul_add,← ModuleObj.comp_smul,annih,AddMonObj.comp_zero,add_zero]
  let bc := isGroupBaseChange_counit (O := O) (A := A) u
  have pj : (star δ • 𝟙 Z).left ≫ j = j ≫ (star δ • 𝟙 A).left := bc.smul_id_comp (star δ)
  refine ⟨f,by rw [← pj,← Category.assoc,← Over.comp_left,fixed],?_⟩
  intro h r
  let η := integralEvaluation (p := p) h
  let spec := specMap (MonoidAlgebra.lift R R _ η).toRingHom
  have split : spec ≫ u = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (MonoidAlgebra.lift R R _ η).comp_algebraMap
  let t := characterPoint (A := A) (Z := Z) j cart η
  obtain ⟨ev,point,translated⟩ := bc.characterSpecialization spec split t (cart.lift_fst _ _ _) (cart.lift_snd _ _ _)
  have atH := special h
  change spec ≫ row.left ≫ j = (mark (Ideal.Quotient.mk 𝔪.ideal 1 * r)).val.left at atH
  rw [map_one,one_mul] at atH
  have same : ev row = (mark r).val := Over.OverMorphism.ext ((point row).trans atH)
  have exp : (mark r).val = U.expMap (realImage (-(γ (fun _ : Unit × Unit ↦ r)))) := by
    apply New.bijective_restrict_genericPt.injective
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (ValuativeArc.genericPt (O := R) ≫ (mark r).val.left) ≫ _ =
        atGeneric U.expMap _ ≫ _
      rw [Category.assoc]
      exact (generic r).trans (placeModelUniformisation_atGeneric_comp_fst σ M p G.uniformisation
        (realImage (-(γ (fun _ : Unit × Unit ↦ r))))).symm
    · exact (SemiCartesianMonoidalCategory.toUnit _ ≫ (mark r).val).w.trans
        (SemiCartesianMonoidalCategory.toUnit _ ≫ U.expMap (realImage (-(γ (fun _ : Unit × Unit ↦ r))))).w.symm
  have scaled := placeModelUniformisation_cmAction σ M p G.uniformisation
    G.uniformisation_cm a (realImage (-(γ (fun _ : Unit × Unit ↦ r))))
  rw [cmActionFock_realImage,smul_neg] at scaled
  exact (translated (a • row)).trans (by rw [map_smul,same,exp,← scaled])


/-- The first wild CRT factor acts by period translations in the kernel of the
level isogeny on the marked scheme. A single primitive period supplies every
specialization. Its signed Weil phase reads the first CRT factor multiplicatively. -/
theorem MarkedPrincipalCMStage.firstWildPeriodTranslations
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s)) (h𝔪 : 𝔪.ideal = Ideal.span {algebraMap (𝓞 P.F) (𝓞 (P.E s)) β})
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)] :
    let O := 𝓞 (P.E s)
    let δ := algebraMap (𝓞 P.F) O β
    let M := G.principal.model G.parallelogram
    let σ := K.val.toRingHom
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let H := Multiplicative (O ⧸ levelWildIdeal P s (p := p) β)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
    let U := placeModelUniformisation σ M p G.uniformisation
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    let γ (h : 𝔪.ResidueRing) := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ h)
    letI : ModuleObj O M.group := G.action
    letI : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
    ∃ (r : idealLattice (P.E s) (Unit × Unit)) (f : Z ⟶ Z),
      f.left ≫ j ≫ (δ • 𝟙 A).left = j ≫ (δ • 𝟙 A).left ∧
      ∀ (ξ : H) (a : O), e (Ideal.Quotient.mk 𝔪.ideal a) = ((ξ.toAdd,0),0) →
        characterPoint j cart (integralEvaluation ξ) ≫ f.left ≫ j =
          (translation (U.expMap (realImage ((a : P.E s) • ((δ : P.E s)⁻¹ • r.val))))).left ∧
        ∀ h, ratPhase ((a : P.E s) • r.val) (-γ h) =
          𝔪.primAddChar (e.symm ((ξ.toAdd * (e h).1.1,0),0)) := by
  intro O δ M σ R A H C u Z j cart U e γ
  let : ModuleObj O M.group := G.action
  let : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
  let : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
  let W := O ⧸ levelWildIdeal P s (p := p) β
  let T := O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀)
  let B := O ⧸ levelDualWildIdeal P s (p := p) β
  have : Finite ((W × T) × B) := Finite.of_equiv _ e.toEquiv
  let : Fintype T := @Fintype.ofFinite T (Finite.of_surjective
    (fun z : (W × T) × B ↦ z.1.2) (fun y ↦ ⟨((0,y),0),rfl⟩))
  let : Fintype B := rightFactorFintype e.toEquiv
  let flip : (W × T) × B ≃+* (B × T) × W :=
    { toFun x := ((x.2,x.1.2),x.1.1)
      invFun x := ((x.2,x.1.2),x.1.1)
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  let d := Ideal.Quotient.mk 𝔪.ideal
  let pure : W →+ 𝔪.ResidueRing :=
    { toFun x := e.symm ((x,0),0)
      map_zero' := e.symm.map_zero
      map_add' := fun x y ↦ by simpa using e.symm.map_add ((x,0),0) ((y,0),0) }
  obtain ⟨r,hr⟩ := exists_period_tameCharacter 𝔪 𝔪.primAddChar
  let v := (δ : P.E s)⁻¹ • r.val
  let t := U.expMap (realImage v)
  have equiv (a : O) : U.expMap (realImage ((a : P.E s) • v)) = a • t := by
    have eqn := placeModelUniformisation_cmAction σ M p G.uniformisation G.uniformisation_cm a (realImage v)
    rw [cmActionFock_realImage] at eqn
    exact eqn
  have nz : δ ≠ 0 := fun hz ↦ 𝔪.ne_bot (h𝔪.trans (by rw [show algebraMap (𝓞 P.F) O β = δ from rfl,hz,Ideal.span_singleton_zero]))
  have ne : (δ : P.E s) ≠ 0 := by exact_mod_cast nz
  have kill : δ • t = 0 := by
    rw [←equiv,← U.eq_zero_iff,placeModelUniformisation_lattice σ M p G.uniformisation G.lattice]
    exact mem_realLattice.mpr ⟨r.val,r.property,by rw [show (δ : P.E s) • v = r.val by
      dsimp only [v]; rw [smul_smul,mul_inv_cancel₀ ne,one_smul]]⟩
  let act : O →ₗ[O] (𝟙_ (Over (Spec (.of R))) ⟶ A) := LinearMap.toSpanSingleton O _ t
  have ker : 𝔪.ideal ≤ act.ker := by
    rw [h𝔪,Ideal.span_singleton_le_iff_mem]
    exact kill
  let pts := 𝔪.ideal.liftQ act ker
  have pts_mk (a : O) : pts (d a) = a • t := rfl
  let base : specOver R R ⟶ 𝟙_ (Over (Spec (.of R))) := CartesianMonoidalCategory.toUnit _
  have baseId : base.left = 𝟙 _ := by simp [base,specOver]
  let Y : W →+ (specOver R R ⟶ A) :=
    { toFun h := base ≫ pts (pure h)
      map_zero' := by rw [pure.map_zero,pts.map_zero,AddMonObj.comp_zero]
      map_add' := fun a b ↦ by rw [pure.map_add,pts.map_add,AddMonObj.comp_add] }
  let S := ERH.levelDefect P s (p := p) β
  let J := levelWildIdeal P s (p := p) β
  have dead (x : W) : Y x ∈ Submodule.torsionBySet O _ J := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    change (a : O) • (base ≫ pts (pure x)) = 0
    have erase : d a.val * pure x = 0 := by
      apply e.injective
      rw [map_mul,show e (pure x) = ((x,0),0) from e.apply_symm_apply _,map_zero]
      change ((Ideal.Quotient.mk J a.val, _), _) * ((x,0),0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr a.property]
      exact Prod.ext (Prod.ext (zero_mul _) (mul_zero _)) (mul_zero _)
    have coe : a.val • pure x = d a.val * pure x := rfl
    rw [← ModuleObj.comp_smul,← pts.map_smul,coe,erase,pts.map_zero,AddMonObj.comp_zero]
  have hsplit : SplitsCompletely (P.E s) p := hp_lvl.elim (· ▸ hspl₀) (· ▸ hspl₁)
  obtain ⟨L⟩ := nonempty_crtWeilLevelBundle (p := p) 𝔪 (e.trans flip)
  obtain ⟨q,hq,read⟩ := G.splitPrimes_characterInterpolation hsplit S L Y dead
  have βmem : δ ∈ J := by
    obtain ⟨fac,-⟩ := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
    have sub : Ideal.span {δ} ≤ J := by rw [← fac]; exact Ideal.mul_le_left.trans Ideal.mul_le_left
    exact sub (Ideal.subset_span (Set.mem_singleton _))
  have killq : δ • q = 0 := (Submodule.mem_torsionBySet_iff _ _).mp hq ⟨_,βmem⟩
  let bc := isGroupBaseChange_counit (O := O) (A := A) u
  let baseC : (Over.map u).obj (𝟙_ (Over (Spec (.of C)))) ⟶ specOver R C :=
    Over.homMk (𝟙 _) (by simp [specOver,u])
  let row := bc.pointEquiv.symm (baseC ≫ q)
  have rowkill : δ • row = 0 := by
    apply bc.pointEquiv.injective
    rw [map_smul,map_zero,show bc.pointEquiv row = _ from bc.pointEquiv.apply_symm_apply _,
      ← ModuleObj.comp_smul,killq,AddMonObj.comp_zero]
  have rowj : row.left ≫ j = q.left := by
    have eq := congrArg (fun f : (Over.map u).obj (𝟙_ (Over (Spec (.of C)))) ⟶ A ↦ f.left)
      (bc.pointEquiv.apply_symm_apply (baseC ≫ q))
    change row.left ≫ j = 𝟙 _ ≫ q.left at eq
    simpa only [Category.id_comp] using eq
  let f := translation row
  have fixed : f ≫ (δ • 𝟙 Z) = δ • 𝟙 Z := by
    change (𝟙 Z + CartesianMonoidalCategory.toUnit Z ≫ row) ≫ (δ • 𝟙 Z) = δ • 𝟙 Z
    rw [ModuleObj.comp_smul,Category.comp_id,smul_add,← ModuleObj.comp_smul,rowkill,AddMonObj.comp_zero,add_zero]
  have pj : (δ • 𝟙 Z).left ≫ j = j ≫ (δ • 𝟙 A).left := bc.smul_id_comp δ
  refine ⟨r,f,by rw [← pj,← Category.assoc,← Over.comp_left,fixed],?_⟩
  intro ξ a ha
  have chosen : d a = pure ξ.toAdd := e.injective (ha.trans (e.apply_symm_apply _).symm)
  let η := integralEvaluation (p := p) ξ
  let spec := specMap (MonoidAlgebra.lift R R _ η).toRingHom
  have split : spec ≫ u = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (MonoidAlgebra.lift R R _ η).comp_algebraMap
  let atξ := characterPoint (A := A) (Z := Z) j cart η
  obtain ⟨ev,point,translated⟩ := bc.characterSpecialization spec split atξ (cart.lift_fst _ _ _) (cart.lift_snd _ _ _)
  have atH := congrArg (fun f : specOver R R ⟶ A ↦ f.left) (read ξ)
  change spec ≫ q.left = base.left ≫ (pts (pure ξ.toAdd)).left at atH
  rw [baseId,Category.id_comp,← chosen,pts_mk] at atH
  have same : ev row = a • t := Over.OverMorphism.ext <|
    (point row).trans ((congrArg (spec ≫ ·) rowj).trans atH)
  refine ⟨(translated row).trans (by rw [same,← equiv]),fun h ↦ ?_⟩
  rw [period_tameCharacter_smul,hr]
  apply congrArg 𝔪.primAddChar
  apply e.injective
  rw [map_mul,ha,e.apply_symm_apply]
  exact Prod.ext (Prod.ext rfl (zero_mul _)) (zero_mul _)


/-- The connected first-wild kernel supplies coefficient projectors preserving
specialization on every row of the prescribed signed integral section map. -/
theorem IntegralCMStage.firstWildRowProjectors_inFrame
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s)) (h𝔪 : 𝔪.ideal = Ideal.span {algebraMap (𝓞 P.F) (𝓞 (P.E s)) β})
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)] :
    let O := 𝓞 (P.E s)
    let b := algebraMap (𝓞 P.F) O β
    let D := G.principal
    let σ := K.val.toRingHom
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let A := placeModel σ M p
    let U := placeModelUniformisation σ M p G.uniformisation
    letI : ModuleObj O D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    let C := crtWeilLevelBundle (p := p) 𝔪 e
    ∀ {I : Type} (L : LineBundle A.left I) (pull : D.line.H0 (𝓞 K) → L.H0 R),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∀ (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪), Function.Injective read →
      read (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem →
      ∀ F : AnalyticPowerFrame L (atGeneric U.expMap) 1, (∀ w z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
        levelEntire 𝔪 b G.signedScalar.val (read w) z = F.value z i * w.val i _ (atGeneric U.expMap z)) →
      ∀ {A₀ : Over (Spec (.of κ))} (incl : A₀.left ⟶ A.left)
        (cart : IsPullback incl A₀.hom A.hom (specMap (IsLocalRing.residue R))),
        HasFirstWildRowProjectors C read (pullSections (L := L) (IsLocalRing.residue R) cart.w rfl) := by
  classical
  intro O b D σ M R κ A U
  let : ModuleObj O D.group := G.action
  let : ModuleObj O M.group := G.action
  let : ModuleObj O A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  intro g e C I L pull lift read faithful vac frame values A₀ incl cart
  let W := O ⧸ levelWildIdeal P s (p := p) β
  let H := Multiplicative W
  let q := Ideal.Quotient.mk 𝔪.ideal
  let C₀ := MonoidAlgebra R (H →* ℂˣ)
  let Z := (Over.pullback (specMap (algebraMap R C₀))).obj A
  let j : Z.left ⟶ A.left := pullback.fst _ _
  have sq : IsPullback j Z.hom A.hom (specMap (algebraMap R C₀)) := IsPullback.of_hasPullback _ _
  obtain ⟨r,f,fixed,spec⟩ := G.toMarkedPrincipalCMStage.firstWildPeriodTranslations
    hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
  let π : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p)
  have comp : (b • 𝟙 A).left ≫ π = g :=
    (isGroupBaseChange_counit (O := O) (A := D.group) (integralBase σ p)).smul_id_comp b
  have fixedG : f.left ≫ j ≫ g = j ≫ g := by
    have h : f.left ≫ j ≫ (b • 𝟙 A).left = j ≫ (b • 𝟙 A).left := fixed
    simpa only [Category.assoc, comp] using congrArg (· ≫ π) h
  obtain ⟨V,geo,fix⟩ := exists_universalLift_fixing_pullback j sq.w L D.line g pull lift f fixedG
  obtain ⟨table,table_value⟩ := firstCRT_periodCharacters 𝔪 e
  let μ (a : H) : H →* ℂˣ := (table a.toAdd).toMonoidHom.toHomUnits
  have inject : Function.Injective μ := by
    intro a d same
    apply Multiplicative.toAdd.injective
    apply table.injective
    exact AddChar.ext _ _ fun h ↦ congrArg (fun χ : H →* ℂˣ ↦ (χ (Multiplicative.ofAdd h) : ℂ)) same
  have norm : b * star b = ((p₀*p₁ : ℕ) : O) := by
    rw [show star b = _ from algebraMap_star_F_E P s β,← map_mul,hβ_norm,map_natCast]
  have hb : b ≠ 0 := fun z ↦ (Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero)
    (Nat.cast_eq_zero.mp (by simpa [z] using norm.symm : ((p₀*p₁ : ℕ) : O) = 0))
  intro a
  refine ⟨weightProjector j sq L V (μ a), fun w zero ↦
    weightProjector_baseChange_zero j sq L V (IsLocalRing.residue R) incl cart.w cart f geo _ w zero, ?_⟩
  intro x h w hw
  have eval (ξ : H) : sectionAtCharacter j sq L (integralEvaluation ξ) (universalTranslate j sq L V w) =
      integralEvaluation ξ (μ x.1) • w := by
    obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective (e.symm ((ξ.toAdd,0),0))
    have label : e (q d) = ((ξ.toAdd,0),0) := hd ▸ e.apply_symm_apply _
    obtain ⟨point,phase⟩ := spec ξ d label
    let r' : idealLattice (P.E s) (Unit × Unit) :=
      ⟨(d : P.E s) • r.val, smul_mem_idealLattice (coe_mem_Ô d) r.property⟩
    let η := integralEvaluation (p := p) ξ
    let Ψ := specializedOperator j sq L V η
    have liftΨ : IsTranslationLift L (U.expMap (realImage ((b : P.E s)⁻¹ • r'.val))) Ψ := by
      have source := specializedTranslate_isSectionLift j sq L V f geo η
      change IsSectionLift L L (characterPoint j sq η ≫ f.left ≫ j) Ψ at source
      change IsSectionLift L L (translation (U.expMap (realImage ((b : P.E s)⁻¹ • ((d : P.E s) • r.val))))).left Ψ
      rw [smul_comm (b : P.E s)⁻¹ (d : P.E s)]
      exact point ▸ source
    have fixes : Ψ (pull (D.basis ())) = pull (D.basis ()) := by
      change sectionAtCharacter j sq L η (V _) = _
      rw [fix]
      ext i B t
      change (pull (D.basis ())).val i B ((t ≫ characterPoint j sq η) ≫ j) = _
      have back : characterPoint j sq η ≫ j = 𝟙 _ := sq.lift_fst _ _ _
      rw [Category.assoc,back,Category.comp_id]
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
    let idx (y : (H × Multiplicative (O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))) ×
        Multiplicative (O ⧸ levelDualWildIdeal P s (p := p) β)) := e.symm ((y.1.1.toAdd,y.1.2.toAdd),y.2.toAdd)
    let val (y) := integralPhase (O := ↥R) r'.val (-γ (fun _ : Unit × Unit ↦ idx y))
    have eig := G.periodEigen_of_fixedVacuum p 𝔪 h𝔪 norm hb G.signedScalar.property.1 C L read faithful _
      vac frame values r' Ψ liftΨ fixes (x,h) w hw
    change Ψ w = ((val (x,h) / val 1 : Rˣ) : R) • w at eig
    have exactValue y : algebraMap R ℂ (val y : R) = (μ y.1.1 ξ : ℂ) := by
      rw [show algebraMap R ℂ (val y : R) = ratPhase r'.val (-γ (fun _ ↦ idx y)) from integralPhase_spec ..,
        phase (idx y)]
      change 𝔪.primAddChar (e.symm ((ξ.toAdd * (e (idx y)).1.1,0),0)) = table y.1.1.toAdd ξ.toAdd
      rw [table_value,show e (idx y) = _ from e.apply_symm_apply _,mul_comm]
    have one : val 1 = 1 := by
      apply Units.ext
      apply Subtype.ext
      calc algebraMap R ℂ (val 1 : R) = _ := exactValue 1
           _ = 1 := by change table 0 ξ.toAdd = 1; rw [map_zero]; rfl
    change Ψ w = _
    rw [eig,one,div_one]
    exact congrArg (· • w) (Subtype.ext (exactValue (x,h)))
  have coef := weightSection_of_scalar_specializations j sq L read faithful w (μ x.1)
    (universalTranslate j sq L V w) eval (μ a)
  simpa only [weightProjector,LinearMap.coe_mk, AddHom.coe_mk,inject.eq_iff,eq_comm (a := a)] using coef

/-- A marked integral section with the specified generic adelic class is the
actual Weil displacement in the place uniformisation, including the CM multiplier. -/
theorem MarkedPrincipalCMStage.section_eq_weilDisplacement
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) (a : 𝓞 (P.E s)) (r : 𝔪.ResidueRing) :
    let M := G.principal.model G.parallelogram
    let σ := K.val.toRingHom
    let R := embValRing (p := p)
    let U := placeModelUniformisation σ M p G.uniformisation
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ r)
    ∀ t : 𝟙_ (Over (Spec (.of R))) ⟶ placeModel σ M p,
      ValuativeArc.genericPt (O := R) ≫ t.left ≫ pullback.fst M.group.hom (integralBase σ p) =
        (markedTorsionPoint (M := M) G.uniformisation G.lattice
          (a • (-tameResidueClass 𝔪 (fun _ : Unit ↦ r)))).left →
      t = U.expMap (realImage (-((a : P.E s) • γ))) := by
  intro M σ R U γ t generic
  let d : Unit → P.E s := fun _ ↦ γ ((),())
  let V := stdSpace (P.E s) Unit
  have label : torsionClass (finiteImage d) = tameResidueClass 𝔪 (fun _ ↦ r) :=
    torsionClass_eq_iff.mpr fun _ ↦ (exists_finiteImage_approx (V.hom V).vacElem_mem_finitePart
      (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦ r))).choose_spec.1 ((),())
  have scaled : finiteImage ((a : P.E s) • d) = a • finiteImage d := by rw [map_smul]; rfl
  have point : torsionClass (finiteImage (-((a : P.E s) • d))) =
      a • (-tameResidueClass 𝔪 (fun _ : Unit ↦ r)) := by
    rw [map_neg, scaled, map_neg, map_smul, label, smul_neg]
  apply New.bijective_restrict_genericPt.injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (ValuativeArc.genericPt (O := R) ≫ t.left) ≫ _ = atGeneric U.expMap _ ≫ _
    rw [Category.assoc, generic, ← point]
    exact (congrArg (fun f : Over.mk (complexBase σ) ⟶ M.group ↦ f.left)
      (markedTorsionPoint_apply (M := M) (σ := σ) G.uniformisation G.lattice
        (-((a : P.E s) • d)))).trans
      (placeModelUniformisation_atGeneric_comp_fst σ M p G.uniformisation
        (realImage (-((a : P.E s) • γ)))).symm
  · exact (SemiCartesianMonoidalCategory.toUnit _ ≫ t).w.trans
      (SemiCartesianMonoidalCategory.toUnit _ ≫ U.expMap _).w.symm

/-- The first CRT factor acts on the given integral sections by the marked
adjoint translations. The comparison allows a change of presentation of the
place scheme and records the single character on the full generic action. -/
def HasFirstFactorTranslationReading
    {E : Type} [Field E] [CMType E] [WeilData E] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus E) {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    [Fintype X] [Fintype Y] [Fintype Z] (e : 𝔪.ResidueRing ≃+* (X × Y) × Z)
    {A M : Over (Spec (.of (embValRing (p := p))))} [AddObj M]
    (U : Uniformisation M (InfinitePlace E × (Unit × Unit) → ℂ))
    {J : Type} (L : LineBundle A.left J)
    (generic : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪) : Prop :=
  let R := embValRing (p := p)
  let I := (Multiplicative X × Multiplicative Y) × Multiplicative Z
  let C := crtWeilLevelBundle (p := p) 𝔪 e
  ∃ (a : 𝓞 E) (ρ : I →* Module.End R (L.H0 R)) (χ : I →* Rˣ),
    IsUnit (Ideal.Quotient.mk 𝔪.ideal (star a)) ∧
    (∀ h : Multiplicative X,
      let γ : Unit × Unit → E := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
        (fun _ ↦ e.symm ((h.toAdd,0),0))
      ∃ f : A ⟶ A, HEq f (translation (U.expMap (realImage (-((a : E) • γ))))) ∧
        IsSectionLift L L f.left (ρ ((h,1),1))) ∧
    ∀ i w, generic (ρ i w) = (((χ i : R) : ℂ)) • C.action i (generic w)

/-- The mixed-row scheme point has exactly the target of the analytic Heisenberg
translation. Its Bézout preimage acts on the original line of any principal
pullback, and all its evaluations have the prescribed projective vacuum reading. -/
theorem IntegralCMStage.levelSectionReading_withWildRows
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s)) (h𝔪 : 𝔪.ideal = Ideal.span {algebraMap (𝓞 P.F) (𝓞 (P.E s)) β}) :
    let O := 𝓞 (P.E s)
    let b := algebraMap (𝓞 P.F) O β
    let D := G.principal
    let σ := K.val.toRingHom
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let V := placeModelUniformisation σ M p G.uniformisation
    letI : ModuleObj O D.group := G.action
    let π : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p)
    let g := π ≫ (b • 𝟙 D.group).left
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    ∀ {I : Type} (L : LineBundle A.left I) (pull : D.line.H0 (𝓞 K) → L.H0 R),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∃ generic : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪,
        Function.Injective generic ∧ generic (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
        (∀ [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
          [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
          [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)],
          (∀ i, ∃ v : L.H0 R, generic v = (crtWeilLevelBundle (p := p) 𝔪 e).basis i) ∧
          HasFirstFactorTranslationReading 𝔪 e V L generic) ∧
        HasProjectiveWildRows e L generic (pull (D.basis ())) ∧
        ∃ frame : AnalyticPowerFrame L (atGeneric V.expMap) 1, ∀ v z i,
          LandsIn (atGeneric V.expMap z) (L.opens i) →
          levelEntire 𝔪 b G.signedScalar.val (generic v) z = frame.value z i * v.val i _ (atGeneric V.expMap z) := by
  classical
  intro O b D σ M R A V
  let : ModuleObj O D.group := G.action
  let : ModuleObj O A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  intro π g e I L pull lift
  let W := O ⧸ levelWildIdeal P s (p := p) β
  let T := O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀)
  let B := O ⧸ levelDualWildIdeal P s (p := p) β
  let H := Multiplicative B
  let C := MonoidAlgebra R (H →* ℂˣ)
  let u := specMap (algebraMap R C)
  let Z := (Over.pullback u).obj A
  let j : Z.left ⟶ A.left := pullback.fst A.hom u
  let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
  let : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
  let : Fintype B := rightFactorFintype e.toEquiv
  have : Finite ((W × T) × B) := Finite.of_equiv _ e.toEquiv
  let : Fintype W := @Fintype.ofFinite W (Finite.of_surjective
    (fun q : (W × T) × B ↦ q.1.1) (fun w ↦ ⟨((w,0),0),rfl⟩))
  let : Fintype T := @Fintype.ofFinite T (Finite.of_surjective
    (fun q : (W × T) × B ↦ q.1.2) (fun t ↦ ⟨((0,t),0),rfl⟩))
  let n := p₀ * p₁
  have hn : n ≠ 0 := Nat.mul_ne_zero hp₀.ne_zero hp₁.ne_zero
  have norm : b * star b = (n : O) := by
    rw [show star b = _ from algebraMap_star_F_E P s β, ← map_mul, hβ_norm, map_natCast]
  have hb : b ≠ 0 := fun h ↦ hn (Nat.cast_eq_zero.mp (by simpa [h] using norm.symm : (n : O) = 0))
  obtain ⟨generic,inj,vac,orbit,frame,reads,_⟩ :=
    G.exists_levelSectionReading_atDisplacements (p := p) 𝔪 h𝔪 norm hn L pull lift
  refine ⟨generic,inj,vac,?_,?_,frame,reads⟩
  · intro _ _ _
    have cop : IsCoprime b (star b) := by
      rw [show star b = _ from algebraMap_star_F_E P s β]
      apply IsCoprime.map
      rwa [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
    obtain ⟨_,_,_,_,_,_,liftN,_⟩ := G.toMarkedPrincipalCMStage.integralLevelIsogeny b hb norm p
    have line := lift.picClass_eq.trans liftN.picClass_eq.symm
    obtain ⟨a,ρ,χ,unit,translate,action,interp⟩ := G.adjointCRTAction_inFrame p 𝔪 h𝔪 norm hb cop e
      G.signedScalar.property.1 L line generic _ vac frame reads
    refine ⟨?_, a, ρ, χ, unit, ?_, action⟩
    · rintro ⟨x,w⟩
      obtain ⟨f,fixed,special⟩ := G.toMarkedPrincipalCMStage.adjointRowTranslations
        hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 a x
      obtain ⟨S,hs⟩ := interp (H →* ℂˣ) f fixed (pull (D.basis ()))
      exact (crtWeilLevelBundle (p := p) 𝔪 e).weights_of_twisted_row j cart L generic x χ S
        (fun h ↦ by rw [hs (integralEvaluation h) (x,h) (special h), action, vac]) w
    · exact fun h ↦ ⟨_, HEq.rfl, translate ((h,1),1)⟩
  obtain ⟨mark,signed,rows⟩ := G.signedWeilWildRows hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 1
  obtain ⟨a,coherent⟩ := G.adjointWildUniversalLifts hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  obtain ⟨_,_,_,_,_,_,liftNorm,_⟩ := G.integralLevelIsogeny b hb norm p
  have cls : (L.pull j).picClass = ((placeLine σ M p n).pull j).picClass := by
    rw [← Pic.pull_picClass, ← Pic.pull_picClass,lift.picClass_eq,liftNorm.picClass_eq]
    rfl
  intro x
  obtain ⟨row,killed,values⟩ := rows x
  obtain ⟨preimage,_,_,_,U₀,hU₀⟩ := coherent row killed
  obtain ⟨U,hU⟩ := exists_isSectionLift (translation (a • row))
    (show (L.pull j).picClass = (L.pull j).picClass.pull (translation (a • row)).left by rw [cls]; exact hU₀.picClass_eq)
  refine ⟨asIso (translation (a • row)),U,hU,fun h ↦ ?_⟩
  let r := e.symm ((x.1.toAdd,x.2.toAdd),h.toAdd)
  let t := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ r)
  let y := V.expMap (realImage ((b : P.E s)⁻¹ • (-t)))
  obtain ⟨ψ,v,hψ,target,normalized⟩ := orbit r
  have targetEq : b • y = (mark r).val := by
    apply bijective_restrict_genericPt.injective
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · let η := ValuativeArc.genericPt (O := R)
      change (η ≫ (b • y).left) ≫ π = (η ≫ (mark r).val.left) ≫ π
      have act : y ≫ (b • 𝟙 A) = b • y := by rw [ModuleObj.comp_smul,Category.comp_id]
      have nat : (b • 𝟙 A).left ≫ π = π ≫ (b • 𝟙 D.group).left :=
        (isGroupBaseChange_counit (O := O) (A := D.group) (integralBase σ p)).smul_id_comp b
      rw [← act,Over.comp_left]
      simp only [Category.assoc,nat]
      exact target.trans (signed r).symm
    · let q := SemiCartesianMonoidalCategory.toUnit (Over.mk (ValuativeArc.genericPt (O := R)))
      exact (q ≫ (b • y)).w.trans (q ≫ (mark r).val).w.symm
  let χ := integralEvaluation (p := p) h
  obtain ⟨ev,read,spec⟩ := characterTranslateLift (O := O) A L χ
  obtain ⟨Uₕ,liftₕ,readₕ⟩ := spec a row U hU
  have image : ev row = (mark r).val := by
    apply Over.OverMorphism.ext
    exact (read row).trans (by simpa only [map_one,one_mul] using values h)
  have same : b • (a • ev row) = b • y := by
    calc b • (a • ev row) = ev (b • (a • row)) := by simp only [map_smul]
         _ = ev row := congrArg ev preimage
         _ = b • y := image.trans targetEq.symm
  obtain ⟨c,comp⟩ := G.principalLineTranslate_unit_of_sameTarget b p L pull lift _ _ same Uₕ ψ liftₕ hψ
  refine ⟨v * c⁻¹,?_⟩
  rw [← readₕ,comp]
  simpa only [Units.val_mul,smul_smul,mul_assoc,Units.inv_mul,mul_one] using normalized

end ERH.VacuumDescent.CubicalFibreModel

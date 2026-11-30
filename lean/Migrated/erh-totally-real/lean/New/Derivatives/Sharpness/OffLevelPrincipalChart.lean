import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness
import New.Derivatives.Sharpness.OffLevelSectionReading
import New.Derivatives.Sharpness.OneCurve
import New.Derivatives.Sharpness.ProjectiveSectionJets
import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear
import New.Derivatives.Vacuum.EtaleMatchedPoint
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.IntegralCMStageRaynaud
import New.Derivatives.Vacuum.JointStageNormalization
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedLieReading
import New.Derivatives.Vacuum.MarkedStageEtalePresentation
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.PowerSectionRank
import New.Derivatives.Vacuum.TameThetaSpecialization
import New.Derivatives.Vacuum.TraceOneThetaLine

noncomputable section

namespace ERH.GeometricSuppliers

/-! ## Section 6: Actual Off-Level Section Readings on the Shared `PrincipalThetaModel`

Constructs `OneCopyOffLevelCMTameData` (and hence `FixedMarginalFiniteJetImageOffLevel`) directly
on the shared `(D_mod : PrincipalThetaModel TM.K, cube, u, lat, powers, hvac)` of the flagship
`ERH.main_of_thetaModel_cubicalSections` (with ZERO `ThetaModelSection`, ZERO `SerreTensorHeight`,
ZERO Bost–Moret-Bailly, ZERO `SignedProductFrame`, and ZERO per-`D.M` uniformisation/theta/point/
frame data!):
1. **Uniformisation & CM-action transport (`placeUniformisation`):** transports `u, lat, u_cm`
   from the complex fibre `A_ℂ` to `placeModel ... p` over `embValRing p` via the valuative
   criterion (`bijective_restrict_genericPt` + `HasGermAt.of_isPullback`).
2. **CM pullback & Rosati adjointness (`placeLine_pull_piM_and_hadj_of_principalGraph`):**
   pulls back `cube`, `D_mod.line.picClass = traceOneGraphClass c`, and Rosati adjointness from
   `D_mod.group` to `placeModel ... p` via `isGroupBaseChange_counit` + `traceOneGraphClass_pull_cm`.
3. **Signed theta coordinates & primitive vacuum (`exists_signedThetaCoords_and_primitive_vacuum`):**
   from any integral linear system `L` with `L.IsLinearSystem` and `L.picClass = D.M • L₁.picClass`,
   derives `HasThetaCoords`, `IsOfFinOrder (χ z)`, the integral isomorphism `w : L ≅ D_mod.line.pull π`
   satisfying the Liouville identity `θ z i * w(i, j, exp z) = chart.basis (D.piM • z) j`, AND
   the integral primitive vacuum `vac : L.H0 (embValRing p)` with `thetaEval theta vac = TM.F_vac ∘ [D.piM]`
   and `pullSections (residue O) sq.w rfl vac ≠ 0`!
4. **Off-level étale pullback along `[D.piM]` & degree-1 chart/frame matching:**
   for `p ∤ D.M`, pulls back ONE `D`-independent degree-1 étale chart `z` along `[D.piM]` to get
   an affine étale chart `z' = z ∘ [D.piM]` whose `chartParam` is `oneCopyLevelCoords TM p`,
   automatically constructing `tower`, `step`, `atLevel`, `atQuotient`, `origin`, `cube`,
   `point`, `complexOpen`, `integralOpen`, `specialize`, `F`, `readsFrame`, `u`, and `frame`! -/

section OneCopyOffLevelPrincipalReduction

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory AlgebraicGeometry NumberField New
open New.IntegralSectionJets New.JetModuleCriterion New.LevelPrimeJetImage
open New.MarkedFrame New.Variety New.Space New.stdLattice New.ThetaTori
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open IsLocalRing (ResidueField residue)
open scoped MonoidalCategory Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- `fibreToPlace` is an `𝓞 E`-compatible group base change from `placeModel` to `specialFibre`. -/
private theorem isGroupBaseChange_fibreToPlace {K E : Type} [Field K] [Field E]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group] (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    IsGroupBaseChange (R := 𝓞 E) (specMap (residue (embValRing (p := p))))
      (A := placeModel emb host p) (B := specialFibre emb host p)
      (Over.homMk (fibreToPlace emb host p) (fibreToPlace_isPullback emb host p).w) where
  isPullback := fibreToPlace_isPullback emb host p
  linear {U} := by
    let O := ↥(embValRing (p := p))
    let h₁ := Variety.isGroupBaseChange_counit (O := 𝓞 E) (integralBase emb p) (A := host.group)
    let h₂ := Variety.isGroupBaseChange_counit (O := 𝓞 E) (residueBase emb p) (A := host.group)
    let eU : (Over.map (integralBase emb p)).obj
        ((Over.map (specMap (residue O))).obj U) ⟶ (Over.map (residueBase emb p)).obj U :=
      Over.homMk (𝟙 U.left) (by simp [residueBase, Category.assoc])
    have heq (u : U ⟶ specialFibre emb host p) :
        h₁.pointEquiv ((Over.map (specMap (residue O))).map u ≫
          Over.homMk (fibreToPlace emb host p) (fibreToPlace_isPullback emb host p).w) =
        eU ≫ h₂.pointEquiv u := by
      apply Over.OverMorphism.ext
      change (u.left ≫ fibreToPlace emb host p) ≫ pullback.fst _ _ =
        𝟙 U.left ≫ u.left ≫ fibreMap emb host p
      rw [Category.id_comp, Category.assoc, fibreToPlace, pullback.lift_fst]
    refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
    · apply h₁.pointEquiv.injective
      rw [map_add, heq, heq, heq, map_add, comp_add]
    · apply h₁.pointEquiv.injective
      rw [map_smul, heq, heq, map_smul, ModuleObj.comp_smul]

/-- The generic point `Spec ℂ ⟶ Spec (embValRing p)` composed with `integralBase` is `complexBase`. -/
private lemma genericPt_comp_integralBase {K : Type} [Field K] (emb : K →+* ℂ)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ValuativeArc.genericPt (O := ↥(embValRing (p := p))) ≫ integralBase emb p =
      complexBase emb := by
  rw [ValuativeArc.genericPt_eq, integralBase, complexBase, specMap, specMap, specMap,
    ← Spec.map_comp]
  rfl

/-- Canonical morphism from the complex fibre `(Over.pullback (complexBase emb)).obj host.group`
into `placeModel emb host p`. -/
private noncomputable def complexToPlace {K : Type} [Field K] (emb : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ((Over.pullback (complexBase emb)).obj host.group).left ⟶
      (placeModel emb host p).left :=
  pullback.lift
    (pullback.fst host.group.hom (complexBase emb))
    (((Over.pullback (complexBase emb)).obj host.group).hom ≫
      ValuativeArc.genericPt (O := ↥(embValRing (p := p))))
    (by
      rw [Category.assoc, genericPt_comp_integralBase]
      exact pullback.condition)

/-- `complexToPlace` exhibits the complex fibre as the generic fibre of `placeModel emb host p`. -/
private lemma complexToPlace_isPullback {K : Type} [Field K] (emb : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    IsPullback (complexToPlace emb host p)
      ((Over.pullback (complexBase emb)).obj host.group).hom
      (placeModel emb host p).hom
      (ValuativeArc.genericPt (O := ↥(embValRing (p := p)))) := by
  have h1 := IsPullback.of_hasPullback host.group.hom (integralBase emb p)
  have h2 := IsPullback.of_hasPullback host.group.hom (complexBase emb)
  have hfst : complexToPlace emb host p ≫
      pullback.fst host.group.hom (integralBase emb p) =
      pullback.fst host.group.hom (complexBase emb) := pullback.lift_fst _ _ _
  have hsnd : complexToPlace emb host p ≫ (placeModel emb host p).hom =
      ((Over.pullback (complexBase emb)).obj host.group).hom ≫
        ValuativeArc.genericPt (O := ↥(embValRing (p := p))) := pullback.lift_snd _ _ _
  have hpaste : IsPullback
      (complexToPlace emb host p ≫ pullback.fst host.group.hom (integralBase emb p))
      ((Over.pullback (complexBase emb)).obj host.group).hom
      host.group.hom
      (ValuativeArc.genericPt (O := ↥(embValRing (p := p))) ≫ integralBase emb p) := by
    rw [hfst, genericPt_comp_integralBase]
    exact h2
  exact IsPullback.of_right hpaste hsnd h1

/-- `complexToPlace` is an `𝓞 E`-compatible group base change from `placeModel` to the complex fibre. -/
private theorem isGroupBaseChange_complexToPlace {K E : Type} [Field K] [Field E]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group] (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    IsGroupBaseChange (R := 𝓞 E) (ValuativeArc.genericPt (O := ↥(embValRing (p := p))))
      (A := placeModel emb host p)
      (B := (Over.pullback (complexBase emb)).obj host.group)
      (Over.homMk (complexToPlace emb host p) (complexToPlace_isPullback emb host p).w) where
  isPullback := complexToPlace_isPullback emb host p
  linear {U} := by
    let O := ↥(embValRing (p := p))
    let h₁ := Variety.isGroupBaseChange_counit (O := 𝓞 E) (integralBase emb p) (A := host.group)
    let h₂ := Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase emb) (A := host.group)
    let eU : (Over.map (integralBase emb p)).obj
        ((Over.map (ValuativeArc.genericPt (O := O))).obj U) ⟶
        (Over.map (complexBase emb)).obj U :=
      Over.homMk (𝟙 U.left) (by
        simp only [Over.map_obj_left, Over.map_obj_hom, Category.id_comp, Category.assoc]
        exact (congrArg (U.hom ≫ ·) (genericPt_comp_integralBase emb p)).symm)
    have heq (u : U ⟶ (Over.pullback (complexBase emb)).obj host.group) :
        h₁.pointEquiv ((Over.map (ValuativeArc.genericPt (O := O))).map u ≫
          Over.homMk (complexToPlace emb host p) (complexToPlace_isPullback emb host p).w) =
        eU ≫ h₂.pointEquiv u := by
      apply Over.OverMorphism.ext
      change (u.left ≫ complexToPlace emb host p) ≫ pullback.fst _ _ =
        𝟙 U.left ≫ u.left ≫ pullback.fst _ _
      rw [Category.id_comp, Category.assoc, complexToPlace, pullback.lift_fst]
    refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
    · apply h₁.pointEquiv.injective
      rw [map_add, heq, heq, heq, map_add, comp_add]
    · apply h₁.pointEquiv.injective
      rw [map_smul, heq, heq, map_smul, ModuleObj.comp_smul]

/-- Continuous `ℂ`-linear equivalence `(Φ × (Unit × Unit) → ℂ) ≃L[ℂ] (Φ × Unit → ℂ)`. -/
private noncomputable def oneCopyFockEquiv (E : Type) [Field E] [CMType E] :
    (InfinitePlace E × (Unit × Unit) → ℂ) ≃L[ℂ] (InfinitePlace E × Unit → ℂ) :=
  (LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ)
    (Equiv.prodCongrRight fun _ ↦ Equiv.prodUnique Unit Unit)).toContinuousLinearEquiv

private lemma oneCopyFockEquiv_apply {E : Type} [Field E] [CMType E]
    (z : InfinitePlace E × (Unit × Unit) → ℂ) (x : InfinitePlace E × Unit) :
    oneCopyFockEquiv E z x = z (x.1, (), ()) := rfl

private lemma oneCopyFockEquiv_symm_apply {E : Type} [Field E] [CMType E]
    (z : InfinitePlace E × Unit → ℂ) (x : InfinitePlace E × (Unit × Unit)) :
    (oneCopyFockEquiv E).symm z x = z (x.1, ()) := rfl

private lemma oneCopyFockEquiv_mem_realLattice_iff {E : Type} [Field E] [CMType E] [WeilData E]
    (z : InfinitePlace E × (Unit × Unit) → ℂ) :
    oneCopyFockEquiv E z ∈ realLattice E Unit ↔ z ∈ realLattice E (Unit × Unit) := by
  rw [mem_realLattice, mem_realLattice]
  constructor
  · rintro ⟨γ, hγ, hEq⟩
    refine ⟨fun _ ↦ γ (), fun b ↦ ?_, ?_⟩
    · exact hγ ()
    · ext ⟨τ, ⟨⟨⟩, ⟨⟩⟩⟩
      have h1 := congrFun hEq (τ, ())
      simpa [oneCopyFockEquiv_apply, realImage_apply] using h1
  · rintro ⟨γ, hγ, hEq⟩
    refine ⟨fun _ ↦ γ ((), ()), fun b ↦ ?_, ?_⟩
    · exact hγ ((), ())
    · ext ⟨τ, ⟨⟩⟩
      have h1 := congrFun hEq (τ, (), ())
      simpa [oneCopyFockEquiv_apply, realImage_apply] using h1

private lemma oneCopyFockEquiv_cmActionFock {E : Type} [Field E] [CMType E] [WeilData E]
    (b : 𝓞 E) (z : InfinitePlace E × (Unit × Unit) → ℂ) :
    oneCopyFockEquiv E (cmActionFock E (Unit × Unit) b z) =
      cmActionFock E Unit b (oneCopyFockEquiv E z) := by
  ext ⟨τ, ⟨⟩⟩
  rfl

/-- **Transport of the complex-fibre uniformisation `u` to `placeModel emb host p` over `embValRing p`:**
constructs `unif : Uniformisation (placeModel emb host p) (InfinitePlace E × (Unit × Unit) → ℂ)`
directly from `u : Uniformisation ((Over.pullback (complexBase emb)).obj host.group) (InfinitePlace E × Unit → ℂ)`
via the valuative criterion of properness (`bijective_restrict_genericPt` + `HasGermAt.of_isPullback`). -/
noncomputable def placeUniformisation {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase emb)).obj host.group)
      (InfinitePlace E × Unit → ℂ)) :
    Uniformisation (placeModel emb host p) (InfinitePlace E × (Unit × Unit) → ℂ) := by
  let O := ↥(embValRing (p := p))
  let A := placeModel emb host p
  let A_C := (Over.pullback (complexBase emb)).obj host.group
  let u₁ := u.ofLinearEquiv (oneCopyFockEquiv E)
  let hbc := isGroupBaseChange_complexToPlace (E := E) emb host p
  let j : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A) ≃ₗ[𝓞 E] ComplexPoint A_C :=
    LinearEquiv.ofBijective hbc.pullSection
      (hbc.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)
  have hj (s : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A) :
      (j s).left ≫ complexToPlace emb host p = ValuativeArc.genericPt (O := O) ≫ s.left :=
    hbc.pullSection_comp s
  let e : (InfinitePlace E × (Unit × Unit) → ℂ) →+
      (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A) :=
    j.symm.toAddMonoidHom.comp u₁.expMap
  have h_atGeneric_e : atGeneric e =
      fun w ↦ atGeneric u₁.expMap w ≫ complexToPlace emb host p := by
    funext w
    have h_comp : (u₁.expMap w).left ≫ complexToPlace emb host p =
        ValuativeArc.genericPt (O := O) ≫ (e w).left := by
      simpa [e] using hj (e w)
    exact h_comp.symm
  exact
    { expMap := e
      lattice := u₁.lattice
      isFullRankLattice := u₁.isFullRankLattice
      surjective := j.symm.surjective.comp u₁.surjective
      eq_zero_iff := fun z ↦ by
        change z ∈ u₁.lattice ↔ j.symm (u₁.expMap z) = 0
        rw [map_eq_zero_iff j.symm j.symm.injective]
        exact u₁.eq_zero_iff z
      immersive := fun z ↦ by
        rw [h_atGeneric_e]
        exact u₁.isHolomorphicImmersionAt_of_isPullback hbc.isPullback z
      universal := fun {W} _ γ hγ ↦ by
        have hhol : HolomorphicAt (atGeneric (j.toAddMonoidHom.comp γ)) 0 := by
          have h_base : HolomorphicAt
              (fun w : W ↦ atGeneric (j.toAddMonoidHom.comp γ) w ≫ A_C.hom) 0 := by
            have hconst : (fun w : W ↦ atGeneric (j.toAddMonoidHom.comp γ) w ≫ A_C.hom) =
                fun _ ↦ 𝟙 (Spec (CommRingCat.of ℂ)) :=
              funext fun w ↦ Over.w (j (γ w))
            rw [hconst]
            intro U f hf h0
            exact ⟨.of_forall fun _ ↦ h0, analyticAt_const⟩
          have h_fst : HolomorphicAt
              (fun w : W ↦ atGeneric (j.toAddMonoidHom.comp γ) w ≫ complexToPlace emb host p) 0 := by
            have hEq : (fun w : W ↦ atGeneric (j.toAddMonoidHom.comp γ) w ≫
                complexToPlace emb host p) = atGeneric γ := by
              funext w
              exact hj (γ w)
            rw [hEq]
            exact hγ
          exact HasGermAt.of_isPullback hbc.isPullback h_fst h_base
        obtain ⟨F, hF⟩ := u₁.universal (j.toAddMonoidHom.comp γ) hhol
        exact ⟨F, fun z ↦ by simp [e, hF z]⟩ }

/-- `placeUniformisation` has lattice `realLattice E (Unit × Unit)` whenever `u` has lattice `realLattice E Unit`. -/
theorem placeUniformisation_lattice {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase emb)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit) :
    (placeUniformisation (E := E) emb host p u).lattice = realLattice E (Unit × Unit) := by
  ext z
  change oneCopyFockEquiv E z ∈ u.lattice ↔ z ∈ realLattice E (Unit × Unit)
  rw [lat, oneCopyFockEquiv_mem_realLattice_iff]

/-- `placeUniformisation` preserves `𝓞 E`-equivariance of the exponential map. -/
theorem placeUniformisation_equivariant {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase emb)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (u_cm : ∀ (b : 𝓞 E) z, u.expMap (cmActionFock E Unit b z) = b • u.expMap z)
    (b : 𝓞 E) (z : InfinitePlace E × (Unit × Unit) → ℂ) :
    (placeUniformisation (E := E) emb host p u).expMap (cmActionFock E (Unit × Unit) b z) =
      b • (placeUniformisation (E := E) emb host p u).expMap z := by
  let O := ↥(embValRing (p := p))
  let hbc := isGroupBaseChange_complexToPlace (E := E) emb host p
  let j : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ placeModel emb host p) ≃ₗ[𝓞 E]
      ComplexPoint ((Over.pullback (complexBase emb)).obj host.group) :=
    LinearEquiv.ofBijective hbc.pullSection
      (hbc.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)
  change j.symm (u.expMap (oneCopyFockEquiv E (cmActionFock E (Unit × Unit) b z))) =
    b • j.symm (u.expMap (oneCopyFockEquiv E z))
  rw [oneCopyFockEquiv_cmActionFock, u_cm, map_smul]

/-- Generic point of `placeUniformisation` is `complexToPlace` applied to `u.expMap`. -/
private lemma atGeneric_placeUniformisation {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase emb)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (z : InfinitePlace E × (Unit × Unit) → ℂ) :
    atGeneric (placeUniformisation (E := E) emb host p u).expMap z =
      (u.expMap (oneCopyFockEquiv E z)).left ≫ complexToPlace emb host p := by
  let O := ↥(embValRing (p := p))
  let hbc := isGroupBaseChange_complexToPlace (E := E) emb host p
  let j : (𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ placeModel emb host p) ≃ₗ[𝓞 E]
      ComplexPoint ((Over.pullback (complexBase emb)).obj host.group) :=
    LinearEquiv.ofBijective hbc.pullSection
      (hbc.pointEquiv.symm.bijective.comp bijective_restrict_genericPt)
  have h1 := hbc.pullSection_comp ((placeUniformisation (E := E) emb host p u).expMap z)
  have h2 : j ((placeUniformisation (E := E) emb host p u).expMap z) =
      u.expMap (oneCopyFockEquiv E z) := j.apply_symm_apply _
  change ValuativeArc.genericPt (O := O) ≫
      ((placeUniformisation (E := E) emb host p u).expMap z).left = _
  rw [← h1]
  exact congrArg (fun x ↦ x.left ≫ complexToPlace emb host p) h2

/-- Composing `atGeneric (placeUniformisation ...).expMap` with `pullback.fst` recovers `markedExpMap u`. -/
private lemma atGeneric_placeUniformisation_fst {K E : Type} [Field K] [Field E] [CMType E]
    [WeilData E] (emb : K →+* ℂ) (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (u : Uniformisation ((Over.pullback (complexBase emb)).obj host.group)
      (InfinitePlace E × Unit → ℂ))
    (z : InfinitePlace E × (Unit × Unit) → ℂ) :
    atGeneric (placeUniformisation (E := E) emb host p u).expMap z ≫
        pullback.fst host.group.hom (integralBase emb p) =
      (markedExpMap (σ := emb) (M := host) u (oneCopyFockEquiv E z)).left := by
  rw [atGeneric_placeUniformisation, Category.assoc, complexToPlace, pullback.lift_fst]
  simp only [markedExpMap, markedExpMapOfBaseChange, AddMonoidHom.coe_comp,
    AddEquiv.coe_toAddMonoidHom, Function.comp_apply, complexPointEquiv_left]
  rfl

/-- Abstract-field core of `placeLine_pull_piM_and_hadj_of_cubicalGraph` (kept abstract in `K, E`
so `Parameters.E P s` and `PrincipalThetaModel.model` are never unfolded during kernel `whnf`). -/
private theorem placeLine_pull_piM_and_hadj_of_cubicalGraph_aux
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (emb : K →+* ℂ)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    [ModuleObj (𝓞 E) host.group]
    (M : ℕ) (piM : 𝓞 E) (hpiM : piM * star piM = (M : 𝓞 E))
    (c : Pic host.group.left)
    (cube_c : c.CubeLaw)
    (adj_trace : ∀ {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ host.group),
      c.pairing (traceOneStarInt E • x) y = c.pairing x ((1 - traceOneStarInt E) • y))
    (adj_cm : ∀ {T : Over (Spec (CommRingCat.of (𝓞 K)))} (b : 𝓞 E) (x y : T ⟶ host.group),
      c.pairing x (b • y) = c.pairing (star b • x) y)
    (hD_graph : host.line.picClass = traceOneGraphClass (E := E) c)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {I : Type}
    {L : LineBundle (placeModel emb host p).left I}
    (hL_class : L.picClass = (placeLine emb host p M).picClass) :
    let A := placeModel emb host p
    let L₁ : LineBundle A.left (Fin 1 → host.chart) :=
      placeLine emb host p 1
    L.picClass = (L₁.pull (piM • 𝟙 A).left).picClass ∧
    (∀ x y : A ⟶ A, L₁.picClass.pairing x (piM • y) = L₁.picClass.pairing (star piM • x) y) := by
  let A := placeModel emb host p
  let L₁ : LineBundle A.left (Fin 1 → host.chart) := placeLine emb host p 1
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 E)
    (integralBase emb p) (A := host.group)
  let π : A.left ⟶ host.group.left :=
    ((Over.mapPullbackAdj (integralBase emb p)).counit.app host.group).left
  let c_p : Pic A.left := c.pull π
  have hpoint {T : Over (Spec (CommRingCat.of ↥(embValRing (p := p))))} (x : T ⟶ A) :
      c_p.atPoint x = c.atPoint (hbc.pointEquiv x) := by
    change Pic.pull x.left (Pic.pull π c) = Pic.pull (x.left ≫ π) c
    rw [Pic.pull_comp]
  have hpair {T : Over (Spec (CommRingCat.of ↥(embValRing (p := p))))} (x y : T ⟶ A) :
      c_p.pairing x y = c.pairing (hbc.pointEquiv x) (hbc.pointEquiv y) := by
    simp only [Pic.pairing, hpoint, map_add, map_zero]
  have hcube_p : c_p.CubeLaw := by
    intro T x y z
    simp only [hpoint, map_add, map_zero]
    exact cube_c (hbc.pointEquiv x) (hbc.pointEquiv y) (hbc.pointEquiv z)
  have hadj_trace_p : ∀ {T : Over (Spec (CommRingCat.of ↥(embValRing (p := p))))} (x y : T ⟶ A),
      c_p.pairing (traceOneStarInt E • x) y = c_p.pairing x ((1 - traceOneStarInt E) • y) := by
    intro T x y
    rw [hpair, hpair, map_smul, map_smul]
    exact adj_trace (hbc.pointEquiv x) (hbc.pointEquiv y)
  have hadj_piM_p : ∀ x y : A ⟶ A,
      c_p.pairing x (piM • y) = c_p.pairing (star piM • x) y := by
    intro x y
    rw [hpair, hpair, map_smul, map_smul]
    exact adj_cm piM (hbc.pointEquiv x) (hbc.pointEquiv y)
  have hL₁_graph : L₁.picClass = traceOneGraphClass (E := E) c_p := by
    have hpull_eq : L₁.picClass = Pic.pull π host.line.picClass := by
      change ((host.line.pow 1).pull π).picClass = _
      rw [← Pic.pull_picClass, LineBundle.picClass_pow, one_smul]
    rw [hpull_eq, hD_graph]
    exact traceOneGraphClass_pull (E := E) (A := host.group) (A' := A) (c := c) hbc
  have h_pow : (placeLine emb host p M).picClass = M • L₁.picClass := by
    simp only [placeLine, L₁, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, one_smul]
  refine ⟨?_, fun x y ↦ ?_⟩
  · rw [hL_class, h_pow]
    conv_rhs => rw [← Pic.pull_picClass]
    rw [hL₁_graph, traceOneGraphClass_pull_cm hcube_p hpiM hadj_piM_p]
  · rw [hL₁_graph, traceOneGraphClass_pairing hcube_p hadj_trace_p,
      traceOneGraphClass_pairing hcube_p hadj_trace_p]
    exact hadj_piM_p x y

/-- **Unconditional `hpull` and Rosati `adjoint` at EVERY prime `p` on any `CubicalFibreModel`**
(kept abstract in `host` so `PrincipalThetaModel.model` is never unfolded during `whnf`). -/
theorem placeLine_pull_piM_and_hadj_of_cubicalGraph {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp}
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K))))
    [ModuleObj (𝓞 D.E) host.group]
    (c : Pic host.group.left)
    (cube_c : c.CubeLaw)
    (adj_trace : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (x y : T ⟶ host.group),
      c.pairing (traceOneStarInt D.E • x) y = c.pairing x ((1 - traceOneStarInt D.E) • y))
    (adj_cm : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (b : 𝓞 D.E) (x y : T ⟶ host.group),
      c.pairing x (b • y) = c.pairing (star b • x) y)
    (hD_graph : host.line.picClass = traceOneGraphClass (E := D.E) c)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {I : Type}
    {L : LineBundle (placeModel TM.K.val.toRingHom host p).left I}
    (hL_class : L.picClass = (placeLine TM.K.val.toRingHom host p D.M).picClass) :
    let A := placeModel TM.K.val.toRingHom host p
    let L₁ : LineBundle A.left (Fin 1 → host.chart) :=
      placeLine TM.K.val.toRingHom host p 1
    L.picClass = (L₁.pull (D.piM • 𝟙 A).left).picClass ∧
    (∀ x y : A ⟶ A, L₁.picClass.pairing x (D.piM • y) = L₁.picClass.pairing (star D.piM • x) y) :=
  placeLine_pull_piM_and_hadj_of_cubicalGraph_aux TM.K.val.toRingHom host D.M D.piM D.piM_mul_star
    c cube_c adj_trace adj_cm hD_graph p hL_class

/-- **Unconditional `hpull` and Rosati `adjoint` at EVERY prime `p` from the `p`-independent
trace-one graph polarization on `D_mod.group` + single-class complex-fibre `CubeLaw`:**
descends `c_fib.CubeLaw` from the complex fibre over `Spec ℂ` to `Spec (𝓞 TM.K)` via
`New.Pic.CubeLaw.of_pull_fibre` (ZERO universal `TheoremOfTheCube`!). -/
theorem placeLine_pull_piM_and_hadj_of_principalGraph {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp}
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 D.E) D_mod.group]
    (c : Pic D_mod.group.left)
    (cube_c_fib : Pic.CubeLaw (A := (Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (c.pull ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app D_mod.group).left))
    (adj_trace : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (x y : T ⟶ D_mod.group),
      c.pairing (traceOneStarInt D.E • x) y = c.pairing x ((1 - traceOneStarInt D.E) • y))
    (adj_cm : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (b : 𝓞 D.E) (x y : T ⟶ D_mod.group),
      c.pairing x (b • y) = c.pairing (star b • x) y)
    (hD_graph : D_mod.line.picClass = traceOneGraphClass (E := D.E) c)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {I : Type}
    {L : LineBundle (placeModel TM.K.val.toRingHom (D_mod.model par) p).left I}
    (hL_class : L.picClass = (placeLine TM.K.val.toRingHom (D_mod.model par) p D.M).picClass) :
    letI : ModuleObj (𝓞 D.E) (D_mod.model par).group := ‹ModuleObj (𝓞 D.E) D_mod.group›
    let A := placeModel TM.K.val.toRingHom (D_mod.model par) p
    let L₁ : LineBundle A.left (Fin 1 → (D_mod.model par).chart) :=
      placeLine TM.K.val.toRingHom (D_mod.model par) p 1
    L.picClass = (L₁.pull (D.piM • 𝟙 A).left).picClass ∧
    (∀ x y : A ⟶ A, L₁.picClass.pairing x (D.piM • y) = L₁.picClass.pairing (star D.piM • x) y) :=
  letI : ModuleObj (𝓞 D.E) (D_mod.model par).group := ‹ModuleObj (𝓞 D.E) D_mod.group›
  placeLine_pull_piM_and_hadj_of_cubicalGraph (TM := TM) (D_mod.model par) c
    (Pic.CubeLaw.of_pull_fibre
      (TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K))
      (TM.K.val.toRingHom.injective.comp (IsFractionRing.injective (𝓞 TM.K) TM.K))
      cube_c_fib)
    adj_trace adj_cm hD_graph p hL_class

private lemma pullForm_cmActionFock_piM_eq (D : New.Data P) :
    pullForm (cmActionFock D.E (Unit × Unit) D.piM)
        (fockForm (D.Φ × (Unit × Unit))) =
      pullForm (oneCopyFockEquiv D.E : (D.Φ × (Unit × Unit) → ℂ) →L[ℂ] (D.Φ × Unit → ℂ))
        (D.M • fockForm (D.Φ × Unit)) := by
  ext u v
  change fockForm (D.Φ × (Unit × Unit)) (cmActionFock D.E (Unit × Unit) D.piM u)
        (cmActionFock D.E (Unit × Unit) D.piM v) =
      D.M • fockForm (D.Φ × Unit) (oneCopyFockEquiv D.E u) (oneCopyFockEquiv D.E v)
  rw [nsmul_eq_mul]
  simp only [fockForm_apply, dotProduct, cmActionFock_apply, Pi.star_apply,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, oneCopyFockEquiv_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hnorm : star (Φ τ (D.piM : D.E)) * Φ τ (D.piM : D.E) = (D.M : ℂ) := by
    have h1 : (D.piM : D.E) * star (D.piM : D.E) = (D.M : D.E) := by
      have h2 := congrArg (algebraMap (𝓞 D.E) D.E) D.piM_mul_star
      simpa [New.coe_star_ringOfIntegers] using h2
    have h3 := congrArg (Φ τ) h1
    rw [map_mul, map_natCast, New.map_star_complex] at h3
    rw [mul_comm]
    exact h3
  calc star (Φ τ (D.piM : D.E) * u (τ, (), ())) * (Φ τ (D.piM : D.E) * v (τ, (), ()))
      = (star (Φ τ (D.piM : D.E)) * Φ τ (D.piM : D.E)) *
          (star (u (τ, (), ())) * v (τ, (), ())) := by rw [star_mul']; ring
    _ = (D.M : ℂ) * (star (u (τ, (), ())) * v (τ, (), ())) := by rw [hnorm]

/-- **Abstract-host core for `exists_signedThetaCoords_and_primitive_vacuum`** (kept abstract in
`host : CubicalFibreModel` so `PrincipalThetaModel.model` is never unfolded during `whnf`). -/
private theorem exists_signedThetaCoords_and_primitive_vacuum_of_cubicalModel {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp}
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K))))
    (par : host.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 D.E) host.group]
    (u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj host.group)
      (InfinitePlace D.E × Unit → ℂ))
    (lat : u.lattice = realLattice D.E Unit)
    (u_cm : ∀ (b : 𝓞 D.E) z, u.expMap (cmActionFock D.E Unit b z) = b • u.expMap z)
    (law : HasTraceOnePicardLaw
      (host.line.pull ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app host.group).left)
      (atGeneric (O := ℂ) u.expMap))
    (d_pow : ℕ)
    (upper_pow : HasPolarizedProjectivePower (E := D.E)
      (host.line.pull ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app host.group).left)
      (atGeneric (O := ℂ) u.expMap) (d_pow + 1))
    (sec_gen : host.line.H0 (𝓞 TM.K))
    (chart : SignedCharts TM.K.val.toRingHom host D.E)
    (hchart_pt : ∀ z, chart.point z = (markedExpMap (σ := TM.K.val.toRingHom) (M := host) u z).left)
    (hvac : chart.sectionFunction sec_gen.val = TM.F_vac)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hred : reducedPowerSection (σ := TM.K.val.toRingHom) (M := host) (p := p) (N := 1)
      sec_gen.prop.1 ≠ 0)
    {I : Type}
    {L : LineBundle (placeModel TM.K.val.toRingHom host p).left I}
    (hL_lin : L.IsLinearSystem)
    (hL_class : L.picClass = (placeLine TM.K.val.toRingHom host p D.M).picClass)
    (hpull :
      let A := placeModel TM.K.val.toRingHom host p
      let L₁ : LineBundle A.left (Fin 1 → host.chart) :=
        placeLine TM.K.val.toRingHom host p 1
      L.picClass = (L₁.pull (D.piM • 𝟙 A).left).picClass) :
    let A := placeModel TM.K.val.toRingHom host p
    let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
    let unif := placeUniformisation (E := D.E) TM.K.val.toRingHom host p u
    let π_cm : A.left ⟶ host.group.left :=
      (D.piM • 𝟙 A).left ≫ pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p)
    ∃ (χ : (D.Φ × Unit × Unit → ℂ) → ℂ) (θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ)
      (theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
        (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ)
      (w : I × host.chart → PointFn A.left),
      (∀ z ∈ unif.lattice, IsOfFinOrder (χ z)) ∧
      (L.mul (host.line.pull π_cm).inv).IsFrame w ∧
      (∀ z i j, θ z i ≠ 0 →
        LandsIn (chart.point (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)))
          (host.line.opens j) →
        θ z i * w (i, j) _ (atGeneric unif.expMap z) =
          chart.basis (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)) j) ∧
      ∃ vac : L.H0 (embValRing (p := p)),
        thetaEval theta vac =
          Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
            cmActionFock D.E (Unit × Unit) D.piM ∧
        pullSections (residue (embValRing (p := p))) sq.w rfl vac ≠ 0 := by
  let O := ↥(embValRing (p := p))
  let κ := ResidueField O
  let A := placeModel TM.K.val.toRingHom host p
  let A₀ := specialFibre TM.K.val.toRingHom host p
  let A_C := (Over.pullback (complexBase TM.K.val.toRingHom)).obj host.group
  let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom host p
  let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
  let unif := placeUniformisation (E := D.E) TM.K.val.toRingHom host p u
  let π_C : A_C.left ⟶ A.left := complexToPlace TM.K.val.toRingHom host p
  let π_D : A_C.left ⟶ host.group.left :=
    pullback.fst host.group.hom (complexBase TM.K.val.toRingHom)
  let π_int : A.left ⟶ host.group.left :=
    pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p)
  let π_cm : A.left ⟶ host.group.left := (D.piM • 𝟙 A).left ≫ π_int
  let L_C : LineBundle A_C.left I := L.pull π_C
  -- Step 1: Complex-fibre Appell-Humbert coordinates on `L_C = L.pull π_C`.
  have hπ_comp : π_C ≫ π_int = π_D := pullback.lift_fst _ _ _
  have hL_C_class : L_C.picClass = D.M • (host.line.pull π_D).picClass := by
    change (L.pull π_C).picClass = _
    rw [← Pic.pull_picClass, hL_class, placeLine, ← Pic.pull_picClass, LineBundle.picClass_pow,
      map_nsmul, map_nsmul, ← Pic.pull_comp]
    change D.M • (Pic.pull (π_C ≫ π_int) host.line.picClass) = _
    rw [hπ_comp, Pic.pull_picClass]
  have hL_C_par : L_C.picClass.ParallelogramLaw := by
    have hbase := Variety.isGroupBaseChange_counit (O := 𝓞 D.E)
      (complexBase TM.K.val.toRingHom) (A := host.group)
    intro T x y
    have hpt (v : T ⟶ A_C) : (host.line.pull π_D).picClass.atPoint v =
        host.line.picClass.atPoint (hbase.pointEquiv v) := hbase.atPoint_picClass_pull v
    have h1 : (host.line.pull π_D).picClass.atPoint (x + y) +
        (host.line.pull π_D).picClass.atPoint (x - y) +
        2 • (host.line.pull π_D).picClass.atPoint 0 =
        2 • ((host.line.pull π_D).picClass.atPoint x +
          (host.line.pull π_D).picClass.atPoint y) := by
      simp only [hpt, map_add, map_sub, map_zero]
      exact par (hbase.pointEquiv x) (hbase.pointEquiv y)
    rw [hL_C_class]
    simpa only [Pic.atPoint, map_nsmul, nsmul_add, smul_comm (2 : ℕ) D.M] using
      congrArg (D.M • ·) h1
  obtain ⟨B₀, χ₀, θ₀, hθ₀⟩ := u.appell_humbert_of_linearSystem (hL_lin.pull π_C) hL_C_par
  have hθ₁ : HasThetaCoords (realLattice D.E Unit) (atGeneric (O := ℂ) u.expMap) L_C B₀ χ₀ θ₀ :=
    lat ▸ hθ₀
  -- Step 2: Identify `B₀.riemannForm` and `χ₀` from `law` and `upper_pow`.
  obtain ⟨_, A_pow, a_pow, T_pow, α_pow, hA_class, ⟨hA_theta⟩, hA_R⟩ := upper_pow
  have hper_u : ∀ l ∈ realLattice D.E Unit, ∀ z,
      atGeneric (O := ℂ) u.expMap (z + l) = atGeneric (O := ℂ) u.expMap z := by
    have hp := u.atGeneric_add_of_mem
    rwa [lat] at hp
  have hB₀_R : B₀.riemannForm = D.M • (fockForm (InfinitePlace D.E × Unit)).riemannForm := by
    have hpic : (L_C.pow (d_pow + 1)).picClass = (A_pow.pow D.M).picClass := by
      rw [LineBundle.picClass_pow, LineBundle.picClass_pow, hL_C_class, hA_class, smul_smul,
        smul_smul, Nat.mul_comm]
      rfl
    have hforms := ((hθ₁.pow (d_pow + 1)).riemannForm_eq_of_isFrame (hA_theta.pow D.M)
      (LineBundle.picClass_eq_iff.mp hpic).choose_spec u.holomorphicAt hper_u).1
    have hm : (d_pow + 1) • B₀.riemannForm =
        (d_pow + 1) • (D.M • (fockForm (InfinitePlace D.E × Unit)).riemannForm) := by
      simpa only [map_nsmul, hA_R, smul_smul, Nat.mul_comm D.M (d_pow + 1)] using hforms
    apply LinearMap.ext₂
    intro x y
    have hv := congrArg (fun F : LinearMap.BilinForm ℝ (InfinitePlace D.E × Unit → ℂ) ↦ F x y) hm
    simp only [LinearMap.smul_apply, nsmul_eq_mul] at hv ⊢
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d_pow)) hv
  have hχ₀ (l : InfinitePlace D.E × Unit → ℂ) (hl : l ∈ realLattice D.E Unit) :
      χ₀ l = canonicalMultiplier (fockForm (InfinitePlace D.E × Unit))
        (cmActionFock D.E Unit (traceOneStarInt D.E)) l ^ D.M :=
    law.multiplier u.holomorphicAt hper_u hL_C_class hθ₁ hB₀_R l hl
  -- Step 3: Change form to `D.M • fockForm` and transport to `L` on `A` over `Spec O`.
  let B₁ : LatticeForm (realLattice D.E Unit) := D.M • fockForm (InfinitePlace D.E × Unit)
  have hB₁_symm (x y : InfinitePlace D.E × Unit → ℂ) : (B₁ x y).re = (B₁ y x).re := by
    simp only [B₁, _root_.smul_apply, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    exact congrArg ((D.M : ℝ) * ·) (re_fockForm_comm x y)
  have hB₁_R : B₀.riemannForm = B₁.riemannForm := by
    rw [hB₀_R]
    simp [B₁]
  have hθ₂ : HasThetaCoords (realLattice D.E Unit) (atGeneric (O := ℂ) u.expMap) L_C B₁ χ₀
      (fun z ↦ Complex.exp ((B₁ z z - B₀ z z) / 2) • θ₀ z) :=
    AppellHumbertLine.CoverFrame.changeForm hθ₁ hB₁_symm hB₁_R
  let θ₂ : (InfinitePlace D.E × Unit → ℂ) → I → ℂ :=
    fun z ↦ Complex.exp ((B₁ z z - B₀ z z) / 2) • θ₀ z
  let e := oneCopyFockEquiv D.E
  let χ₃ : (D.Φ × Unit × Unit → ℂ) → ℂ := fun z ↦ χ₀ (e z)
  let θ₃ : (D.Φ × Unit × Unit → ℂ) → I → ℂ := fun z ↦ θ₂ (e z)
  have hlat_unif : unif.lattice = realLattice D.E (Unit × Unit) :=
    placeUniformisation_lattice (E := D.E) TM.K.val.toRingHom host p u lat
  have hθ₃_raw : HasThetaCoords (realLattice D.E (Unit × Unit)) (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ₃ θ₃ := by
    rw [pullForm_cmActionFock_piM_eq D]
    have hpull_e := hθ₂.pull (e' := fun z ↦ atGeneric (O := ℂ) u.expMap (e z)) (f := 𝟙 A_C.left)
      (e : (D.Φ × Unit × Unit → ℂ) →L[ℂ] (D.Φ × Unit → ℂ))
      (fun _ ↦ (Category.comp_id _).symm)
      (fun x hx ↦ (oneCopyFockEquiv_mem_realLattice_iff x).2 hx)
    refine ⟨hL_lin, hpull_e.isAppellHumbert, hpull_e.mem_thetaSpace, fun z ↦ ?_⟩
    dsimp only [unif]
    rw [atGeneric_placeUniformisation]
    have hc := hpull_e.hasFieldCoords z
    rw [LineBundle.pull_id] at hc
    exact LineBundle.IsHomogeneousCoords.pull_iff.mp hc
  have hθ₃ : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ₃ θ₃ :=
    hlat_unif.symm ▸ hθ₃_raw
  have hfin : ∀ z ∈ unif.lattice, IsOfFinOrder (χ₃ z) := by
    intro z hz
    have hz' : e z ∈ realLattice D.E Unit :=
      (oneCopyFockEquiv_mem_realLattice_iff z).2 (hlat_unif ▸ hz)
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨2, by decide, ?_⟩
    change (χ₀ (e z)) ^ 2 = 1
    rw [hχ₀ (e z) hz', ← pow_mul, mul_comm, pow_mul]
    have hsq1 : canonicalMultiplier (fockForm (InfinitePlace D.E × Unit))
        (cmActionFock D.E Unit (traceOneStarInt D.E)) (e z) ^ 2 = 1 := by
      have hHA := isHermitianAction_realLattice D.E Unit
      obtain ⟨k_int, hk_int⟩ := hHA.riemannForm_integral _ (hHA.map_mem _ _ hz') _ hz'
      rw [canonicalMultiplier, ← Complex.exp_nat_mul]
      have harg : (2 : ℕ) * (Real.pi * Complex.I *
          ((fockForm (InfinitePlace D.E × Unit)).riemannForm
            (cmActionFock D.E Unit (traceOneStarInt D.E) (e z)) (e z) : ℂ)) =
          (k_int : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hk_int]
        push_cast
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k_int
    rw [hsq1, one_pow]
  -- Step 4: Integral isomorphism `w : L ≅ host.line.pull π_cm` and Liouville constant ratio.
  have hpic_cm : L.picClass = (host.line.pull π_cm).picClass := by
    rw [hpull]
    change ((placeLine TM.K.val.toRingHom host p 1).pull (D.piM • 𝟙 A).left).picClass = _
    rw [placeLine, ← Pic.pull_picClass, ← Pic.pull_picClass, LineBundle.picClass_pow, one_smul,
      ← Pic.pull_comp, Pic.pull_picClass]
  obtain ⟨w, hw⟩ := LineBundle.picClass_eq_iff.1 hpic_cm
  have h_pt_cm (z : D.Φ × Unit × Unit → ℂ) :
      atGeneric unif.expMap z ≫ π_cm = chart.point (cmActionFock D.E Unit D.piM (e z)) := by
    have heq : atGeneric unif.expMap z ≫ (D.piM • 𝟙 A).left =
        atGeneric unif.expMap (cmActionFock D.E (Unit × Unit) D.piM z) := by
      have h1 := placeUniformisation_equivariant (E := D.E) TM.K.val.toRingHom host p u u_cm D.piM z
      have h2 : toUnit (Over.mk (ValuativeArc.genericPt (O := O))) ≫
            (unif.expMap z ≫ (D.piM • 𝟙 A)) =
          toUnit (Over.mk (ValuativeArc.genericPt (O := O))) ≫
            unif.expMap (cmActionFock D.E (Unit × Unit) D.piM z) := by
        rw [ModuleObj.comp_smul, Category.comp_id, ← h1]
      exact congrArg CommaMorphism.left h2
    have hfst := atGeneric_placeUniformisation_fst (E := D.E) TM.K.val.toRingHom host p u
      (cmActionFock D.E (Unit × Unit) D.piM z)
    rw [oneCopyFockEquiv_cmActionFock] at hfst
    exact (by simp only [π_cm, Category.assoc] : atGeneric unif.expMap z ≫ π_cm = _).trans
      ((congrArg (· ≫ π_int) heq).trans (hfst.trans (hchart_pt _).symm))
  choose I_pt hI_pt using fun z : D.Φ × Unit × Unit → ℂ ↦ L.exists_landsIn (atGeneric unif.expMap z)
  choose J_pt hJ_pt using fun z : D.Φ × Unit × Unit → ℂ ↦
    host.line.exists_landsIn (chart.point (cmActionFock D.E Unit D.piM (e z)))
  let ratio (z : D.Φ × Unit × Unit → ℂ) (i : I) (j : host.chart) : ℂ :=
    θ₃ z i * w (i, j) _ (atGeneric unif.expMap z) /
      chart.basis (cmActionFock D.E Unit D.piM (e z)) j
  let G (z : D.Φ × Unit × Unit → ℂ) : ℂ := ratio z (I_pt z) (J_pt z)
  have hG_eq (z : D.Φ × Unit × Unit → ℂ) (i : I) (j : host.chart)
      (hi : LandsIn (atGeneric unif.expMap z) (L.opens i))
      (hj : LandsIn (chart.point (cmActionFock D.E Unit D.piM (e z))) (host.line.opens j)) :
      G z = ratio z i j := by
    have htr_w := hw.1.2 (I_pt z, J_pt z) (i, j) _ (atGeneric unif.expMap z)
      (landsIn_inf.mpr ⟨hI_pt z, landsIn_preimage.mpr (h_pt_cm z ▸ hJ_pt z)⟩)
      (landsIn_inf.mpr ⟨hi, landsIn_preimage.mpr (h_pt_cm z ▸ hj)⟩)
    change w (I_pt z, J_pt z) _ (atGeneric unif.expMap z) =
        L.transition (I_pt z) i _ (atGeneric unif.expMap z) *
          host.line.transition j (J_pt z) _ (atGeneric unif.expMap z ≫ π_cm) *
        w (i, j) _ (atGeneric unif.expMap z) at htr_w
    rw [h_pt_cm z] at htr_w
    have htr_θ : θ₃ z (I_pt z) * L.transition (I_pt z) i _ (atGeneric unif.expMap z) = θ₃ z i := by
      have hu := ((hθ₃.hasFieldCoords z).landsIn_iff_isUnit (I_pt z)).1 (hI_pt z)
      rw [(hθ₃.hasFieldCoords z).transition_eq_mul_inverse hu i, Ring.inverse_eq_inv]
      field_simp [hu.ne_zero]
    have htr_ch : chart.basis (cmActionFock D.E Unit D.piM (e z)) j *
        host.line.transition j (J_pt z) _ (chart.point (cmActionFock D.E Unit D.piM (e z))) =
        chart.basis (cmActionFock D.E Unit D.piM (e z)) (J_pt z) :=
      chart.transition (cmActionFock D.E Unit D.piM (e z)) j (J_pt z) hj (hJ_pt z)
    apply (div_eq_div_iff (chart.nonzero _ _ (hJ_pt z)) (chart.nonzero _ _ hj)).mpr
    rw [htr_w, ← htr_θ, ← htr_ch]
    ring
  have hG_diff : Differentiable ℂ G := by
    intro z
    let i := I_pt z
    let j := J_pt z
    have hij : LandsIn (atGeneric unif.expMap z) ((L.mul (host.line.pull π_cm).inv).opens (i, j)) :=
      landsIn_inf.mpr ⟨hI_pt z, landsIn_preimage.mpr (h_pt_cm z ▸ hJ_pt z)⟩
    obtain ⟨hnear, hw_an⟩ := unif.holomorphicAt z (hw.1.1 (i, j)) hij
    have hθ_an : AnalyticAt ℂ (fun v ↦ θ₃ v i) z :=
      analyticAt_of_eventually_differentiableAt (.of_forall (hθ₃.mem_thetaSpace i).1)
    let L_map : (D.Φ × Unit × Unit → ℂ) →L[ℂ] (D.Φ × Unit → ℂ) :=
      (cmActionFock D.E Unit D.piM).comp (e : (D.Φ × Unit × Unit → ℂ) →L[ℂ] (D.Φ × Unit → ℂ))
    have hch_an : AnalyticAt ℂ (fun v ↦ chart.basis (cmActionFock D.E Unit D.piM (e v)) j) z :=
      (chart.analytic _ j (hJ_pt z)).comp (f := fun v ↦ L_map v) (L_map.analyticAt z)
    have hd : DifferentiableAt ℂ (fun v ↦ ratio v i j) z :=
      ((hθ_an.mul hw_an).div hch_an (chart.nonzero _ _ (hJ_pt z))).differentiableAt
    apply hd.congr_of_eventuallyEq
    filter_upwards [hnear] with v hv
    obtain ⟨hiv, hjv⟩ := landsIn_inf.mp hv
    exact hG_eq v i j hiv (h_pt_cm v ▸ landsIn_preimage.mp hjv)
  have hG_per (l : D.Φ × Unit × Unit → ℂ) (hl : l ∈ realLattice D.E (Unit × Unit))
      (z : D.Φ × Unit × Unit → ℂ) : G (z + l) = G z := by
    obtain ⟨γ, hγ, hγ_eq⟩ := mem_realLattice.mp ((oneCopyFockEquiv_mem_realLattice_iff l).2 hl)
    have he_add : e (z + l) = e z + realImage γ := by rw [map_add, ← hγ_eq]
    have hcm_add : cmActionFock D.E Unit D.piM (e (z + l)) =
        cmActionFock D.E Unit D.piM (e z) + realImage ((D.piM : D.E) • γ) := by
      rw [he_add, map_add, cmActionFock_realImage]
    have hγ_cm : (D.piM : D.E) • γ ∈ idealLattice D.E Unit :=
      smul_mem_idealLattice (coe_mem_Ô D.piM) hγ
    have hpt_per : atGeneric unif.expMap (z + l) = atGeneric unif.expMap z := by
      change (toUnit _ ≫ unif.expMap (z + l)).left = (toUnit _ ≫ unif.expMap z).left
      rw [map_add, (unif.eq_zero_iff l).1 (hlat_unif.symm ▸ hl), add_zero]
    have hch_per : chart.point (cmActionFock D.E Unit D.piM (e (z + l))) =
        chart.point (cmActionFock D.E Unit D.piM (e z)) := by
      rw [← h_pt_cm, ← h_pt_cm, hpt_per]
    let i := I_pt z
    let j := J_pt z
    rw [hG_eq (z + l) i j (hpt_per.symm ▸ hI_pt z) (hch_per.symm ▸ hJ_pt z),
      hG_eq z i j (hI_pt z) (hJ_pt z)]
    dsimp only [ratio]
    rw [hpt_per, hcm_add, chart.automorphy _ hγ_cm _ j (hJ_pt z)]
    have hθ_per := (hθ₃_raw.mem_thetaSpace i).2 l hl z
    change θ₃ (z + l) i = χ₃ l * Complex.exp _ * θ₃ z i at hθ_per
    rw [hθ_per]
    have hfac_eq :
        χ₃ l * Complex.exp (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _) l z +
          pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _) l l / 2) =
        ahMultiplier ((D.piM : D.E) • γ) (cmActionFock D.E Unit D.piM (e z)) := by
      have hdiag : cmActionFock D.E Unit D.piM (e z) = cmDiag (D.piM : D.E) (e z) := by
        ext x; rfl
      have hpiM_E : (D.piM : D.E) * star (D.piM : D.E) = (D.M : D.E) := by
        have h2 := congrArg (algebraMap (𝓞 D.E) D.E) D.piM_mul_star
        simpa [New.coe_star_ringOfIntegers] using h2
      rw [hdiag, ahMultiplier_smul_cmDiag_eq_pow hpiM_E γ (e z), ahMultiplier, mul_pow,
        ← Complex.exp_nat_mul]
      have hχ_eq : χ₃ l = (semichar (finiteImage γ))⁻¹ ^ D.M := by
        change χ₀ (e l) = _
        rw [← hγ_eq, hχ₀ _ (mem_realLattice.mpr ⟨γ, hγ, rfl⟩),
          canonicalMultiplier_realImage (cmActionFock_traceOneStarInt D.E Unit) γ]
      rw [hχ_eq, pullForm_cmActionFock_piM_eq D]
      congr 2
      have hpf (a b : D.Φ × Unit × Unit → ℂ) :
          pullForm (e : (D.Φ × Unit × Unit → ℂ) →L[ℂ] (D.Φ × Unit → ℂ))
              (D.M • fockForm (D.Φ × Unit)) a b =
            (D.M : ℂ) * fockForm (D.Φ × Unit) (e a) (e b) := by
        change D.M • fockForm (D.Φ × Unit) (e a) (e b) = _
        rw [nsmul_eq_mul]
      rw [hpf l z, hpf l l, ← hγ_eq]
      ring
    have hne : ahMultiplier ((D.piM : D.E) • γ) (cmActionFock D.E Unit D.piM (e z)) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
    rw [hfac_eq, mul_assoc, mul_div_mul_left _ _ hne]
  have hG_mem : G ∈ RealComplexForm.thetaSpace (L := realLattice D.E (Unit × Unit)) 1 0 :=
    ⟨hG_diff, fun l hl z ↦ by simpa using hG_per l hl z⟩
  have h0_data : IsAppellHumbert (L := realLattice D.E (Unit × Unit)) 0 1 := by
    simp [isAppellHumbert_iff]
  have hG_const (z : D.Φ × Unit × Unit → ℂ) : G z = G 0 := by
    simpa using h0_data.apply_smul_of_nonpos hG_mem z (by simp) 1
  let c_iso : ℂ := G 0
  have hc_iso_ne : c_iso ≠ 0 := by
    dsimp only [c_iso, G, ratio]
    have hθ0_ne : θ₃ 0 (I_pt 0) ≠ 0 :=
      (((hθ₃.hasFieldCoords 0).landsIn_iff_isUnit (I_pt 0)).1 (hI_pt 0)).ne_zero
    have hw0_ne : w (I_pt 0, J_pt 0) _ (atGeneric unif.expMap 0) ≠ 0 :=
      (hw.2 (I_pt 0, J_pt 0) _ (atGeneric unif.expMap 0)
        (landsIn_inf.mpr ⟨hI_pt 0, landsIn_preimage.mpr (h_pt_cm 0 ▸ hJ_pt 0)⟩)).ne_zero
    exact div_ne_zero (mul_ne_zero hθ0_ne hw0_ne) (chart.nonzero _ _ (hJ_pt 0))
  -- Step 5: Normalize `θ := c_iso⁻¹ • θ₃`, establishing the exact frame identity and building `vac`.
  let θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ := fun z ↦ c_iso⁻¹ • θ₃ z
  have theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ₃ θ :=
    ⟨hθ₃.isLinearSystem, hθ₃.isAppellHumbert,
      fun i ↦ (RealComplexForm.thetaSpace _ _).smul_mem c_iso⁻¹ (hθ₃.mem_thetaSpace i),
      fun z ↦ (hθ₃.hasFieldCoords z).smul (inv_ne_zero hc_iso_ne).isUnit⟩
  have hreads (z : D.Φ × Unit × Unit → ℂ) (i : I) (j : host.chart)
      (hi : θ z i ≠ 0)
      (hj : LandsIn (chart.point (cmActionFock D.E Unit D.piM (e z))) (host.line.opens j)) :
      θ z i * w (i, j) _ (atGeneric unif.expMap z) =
        chart.basis (cmActionFock D.E Unit D.piM (e z)) j := by
    have hi_open : LandsIn (atGeneric unif.expMap z) (L.opens i) :=
      ((theta.hasFieldCoords z).landsIn_iff_isUnit i).2 hi.isUnit
    have hEq := (hG_eq z i j hi_open hj).symm.trans (hG_const z)
    have hmul := (div_eq_iff (chart.nonzero _ _ hj)).mp hEq
    change c_iso⁻¹ * θ₃ z i * w (i, j) _ (atGeneric unif.expMap z) = _
    rw [mul_assoc, hmul, inv_mul_cancel_left₀ hc_iso_ne]
  -- Pull `sec_gen` along `π_cm` and transport across `w` to obtain `vac : L.H0 O`.
  let K_to_O : 𝓞 TM.K →+* O :=
    (TM.K.val.toRingHom.comp (algebraMap (𝓞 TM.K) TM.K)).codRestrict (embValRing (p := p))
      fun a ↦ New.norm_iota_le_one_of_isIntegral (a.2.map TM.K.val.toRingHom.toIntAlgHom) p
  have hπ_w : π_cm ≫ host.group.hom = A.hom ≫ specMap K_to_O := by
    have h1 : π_int ≫ host.group.hom = A.hom ≫ integralBase TM.K.val.toRingHom p :=
      pullback.condition
    have h2 : (D.piM • 𝟙 A).left ≫ A.hom = A.hom := Over.w (D.piM • 𝟙 A)
    calc π_cm ≫ host.group.hom
        = (D.piM • 𝟙 A).left ≫ (π_int ≫ host.group.hom) := Category.assoc _ _ _
      _ = (D.piM • 𝟙 A).left ≫ (A.hom ≫ integralBase TM.K.val.toRingHom p) := by rw [h1]
      _ = ((D.piM • 𝟙 A).left ≫ A.hom) ≫ integralBase TM.K.val.toRingHom p :=
          (Category.assoc _ _ _).symm
      _ = A.hom ≫ specMap K_to_O := by rw [h2]; rfl
  let v₀ : (host.line.pull π_cm).H0 O :=
    pullSections (L := host.line) (M := host.line.pull π_cm) K_to_O hπ_w rfl sec_gen
  have hw_pull : (L.mul ((host.line.pull π_cm).pull (𝟙 A.left)).inv).IsFrame w := by
    simpa only [LineBundle.pull_id] using hw
  obtain ⟨f_iso, -, hf_read⟩ := exists_isPullbackVia (L := host.line.pull π_cm) (𝟙 A) w hw_pull
  let vac : L.H0 O := f_iso v₀
  have hbase : thetaEval theta vac =
      Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
        cmActionFock D.E (Unit × Unit) D.piM := by
    refine (thetaEval_eq_iff theta _ _).2 fun i z hi ↦ ?_
    let t := atGeneric unif.expMap z
    let j := J_pt z
    have hj := hJ_pt z
    have hi_open : LandsIn t (L.opens i) := ((theta.hasFieldCoords z).landsIn_iff_isUnit i).2 hi.isUnit
    have hj_open : LandsIn t ((host.line.pull π_cm).opens j) :=
      landsIn_preimage.mpr (h_pt_cm z ▸ hj)
    have ev := hf_read v₀ i j (CommRingCat.of ℂ) t hi_open
      (by simpa only [Over.id_left, Category.comp_id] using hj_open)
    simp only [Over.id_left, Category.comp_id] at ev
    have hprodVac : Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem)
          (cmActionFock D.E (Unit × Unit) D.piM z) =
        TM.F_vac (cmActionFock D.E Unit D.piM (e z)) := by
      have hcard1 : Fintype.card (Unit × Unit) = 1 := by simp
      have hz : (fun _ : Unit ↦ (0 : 𝔸f D.E)) = 0 := rfl
      have hprod := entireTheta_rho_finVec_vacuum_prod (rankOneModel (E := D.E)) TM.a 0
        (cmActionFock D.E (Unit × Unit) D.piM z)
      have huniv : (Finset.univ : Finset (Unit × Unit)) = {((), ())} := by
        ext ⟨⟨⟩, ⟨⟩⟩; simp
      rw [huniv, Finset.prod_singleton] at hprod
      have harg : (fun q : D.Φ × Unit ↦ cmActionFock D.E (Unit × Unit) D.piM z (q.1, ((), ()))) =
          cmActionFock D.E Unit D.piM (e z) := by
        ext ⟨τ, ⟨⟩⟩; rfl
      rw [harg, hcard1, pow_one] at hprod
      simpa [ERH.ThetaModel.F_vac, ← Space.entireThetaHom_apply, hz] using hprod
    apply (eq_div_iff hi).2
    rw [ev, mul_comm _ (θ z i), ← mul_assoc, hreads z i j hi hj, Function.comp_apply, hprodVac,
      ← hvac, chart.sectionFunction_eq sec_gen.prop.1 hj]
    change chart.basis (cmActionFock D.E Unit D.piM (e z)) j *
        sec_gen.val j _ (t ≫ π_cm) = _
    rw [h_pt_cm z]
  have hvac_red : pullSections (residue O) sq.w rfl vac ≠ 0 := by
    have : Surjective (D.piM • 𝟙 A₀).left := surjective_cmAction_piM D A₀
    have hbc_fib := isGroupBaseChange_fibreToPlace (E := D.E) TM.K.val.toRingHom host p
    have hcomm : j₀ ≫ (D.piM • 𝟙 A).left = (D.piM • 𝟙 A₀).left ≫ j₀ :=
      (hbc_fib.smul_id_comp D.piM).symm
    have hproj_fib : j₀ ≫ π_cm = (D.piM • 𝟙 A₀).left ≫ fibreMap TM.K.val.toRingHom host p := by
      change j₀ ≫ (D.piM • 𝟙 A).left ≫ π_int = _
      rw [← Category.assoc, hcomm, Category.assoc]
      exact congrArg ((D.piM • 𝟙 A₀).left ≫ ·) (pullback.lift_fst _ _ _)
    obtain ⟨⟨x_pt, j_pt, hx_open, hx_ne⟩, -⟩ :=
      fibre_tests_of_nonzero_reduction (σ := TM.K.val.toRingHom) (M := host) (p := p) (N := 2)
        sec_gen.prop.1 par le_rfl hred
    obtain ⟨y, hy_open, hy_ne⟩ := exists_residueField_point_ne_zero_of_surjective
      host.line (D.piM • 𝟙 A₀).left (fibreMap TM.K.val.toRingHom host p) sec_gen.prop.1 x_pt
      hx_open hx_ne
    let ty : Spec (A₀.left.residueField y) ⟶ A₀.left := A₀.left.fromSpecResidueField y
    obtain ⟨iL, hiL⟩ := L.exists_landsIn (ty ≫ j₀)
    have hj_open : LandsIn (ty ≫ j₀) ((host.line.pull π_cm).opens j_pt) := by
      change LandsIn ((ty ≫ j₀) ≫ π_cm) (host.line.opens j_pt)
      rw [Category.assoc, hproj_fib]
      exact hy_open
    have hev := hf_read v₀ iL j_pt (A₀.left.residueField y) (ty ≫ j₀) hiL (by simpa using hj_open)
    simp only [Over.id_left, Category.comp_id] at hev
    have hunit : IsUnit (w (iL, j_pt) (A₀.left.residueField y) (ty ≫ j₀)) :=
      hw.2 (iL, j_pt) (A₀.left.residueField y) (ty ≫ j₀) (landsIn_inf.2 ⟨hiL, hj_open⟩)
    have hv_ne : v₀.val j_pt (A₀.left.residueField y) (ty ≫ j₀) ≠ 0 := by
      change sec_gen.val j_pt (A₀.left.residueField y) ((ty ≫ j₀) ≫ π_cm) ≠ 0
      rw [Category.assoc, hproj_fib]
      exact hy_ne
    intro h0
    have hval0 : vac.val iL (A₀.left.residueField y) (ty ≫ j₀) = 0 :=
      congrArg (fun s : (L.pull j₀).H0 κ ↦ s.val iL (A₀.left.residueField y) ty) h0
    rw [hev] at hval0
    exact mul_ne_zero hunit.ne_zero hv_ne hval0
  exact ⟨χ₃, θ, theta, w, hfin, hw, hreads, vac, hbase, hvac_red⟩

/-- **Unconditional signed theta coordinates, integral isomorphism `w : L ≅ D_mod.line.pull π`,
Liouville frame identity, AND primitive integral vacuum section with nonvanishing special-fibre
reduction:**
Given ANY integral linear system `L` on `A = placeModel ... p` with `L.IsLinearSystem` and
`L.picClass = (placeLine ... D.M).picClass = (L₁.pull [D.piM]).picClass`, derives from the shared
`(D_mod, par, u, lat, powers, hvac)` of `ERH.main_of_thetaModel_cubicalSections` (with ZERO
`TheoremOfTheCube`, ZERO `SignedProductFrame`, and ZERO `ThetaModelSection`):
1. `HasThetaCoords` on `L` with form `pullForm (cmActionFock D.piM) fockForm` and finite-order `χ`,
2. an integral isomorphism `w : L ≅ D_mod.line.pull π` (`π = [D.piM] ≫ pullback.fst`) satisfying
   `θ z i * w (i, j) _ (atGeneric unif.expMap z) = chart.basis (cmActionFock D.piM (e z)) j`,
3. `vac : L.H0 (embValRing p)` with `thetaEval theta vac = entireTheta (TM.a • vacElem) ∘ [D.piM]`
   AND `pullSections (residue O) sq.w rfl vac ≠ 0`! -/
theorem exists_signedThetaCoords_and_primitive_vacuum {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp}
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 D.E) D_mod.group]
    (u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace D.E × Unit → ℂ))
    (lat : u.lattice = realLattice D.E Unit)
    (u_cm : ∀ (b : 𝓞 D.E) z, u.expMap (cmActionFock D.E Unit b z) = b • u.expMap z)
    (powers : HasMarkedThetaPowers (E := D.E) D_mod u)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).sectionFunction
        D_mod.section = TM.F_vac)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {I : Type}
    {L : LineBundle (placeModel TM.K.val.toRingHom (D_mod.model par) p).left I}
    (hL_lin : L.IsLinearSystem)
    (hL_class : L.picClass = (placeLine TM.K.val.toRingHom (D_mod.model par) p D.M).picClass)
    (hpull :
      let : ModuleObj (𝓞 D.E) (D_mod.model par).group := ‹ModuleObj (𝓞 D.E) D_mod.group›
      let A := placeModel TM.K.val.toRingHom (D_mod.model par) p
      let L₁ : LineBundle A.left (Fin 1 → (D_mod.model par).chart) :=
        placeLine TM.K.val.toRingHom (D_mod.model par) p 1
      L.picClass = (L₁.pull (D.piM • 𝟙 A).left).picClass) :
    let : ModuleObj (𝓞 D.E) (D_mod.model par).group := ‹ModuleObj (𝓞 D.E) D_mod.group›
    let host := D_mod.model par
    let A := placeModel TM.K.val.toRingHom host p
    let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
    let unif := placeUniformisation (E := D.E) TM.K.val.toRingHom host p u
    let π_cm : A.left ⟶ D_mod.group.left :=
      (D.piM • 𝟙 A).left ≫ pullback.fst D_mod.group.hom (integralBase TM.K.val.toRingHom p)
    let chart := signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp)
      (σ := TM.K.val.toRingHom) (M := host) u lat D_mod.isSection (powers.signedDivisor lat par)
    ∃ (χ : (D.Φ × Unit × Unit → ℂ) → ℂ) (θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ)
      (theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
        (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ)
      (w : I × host.chart → PointFn A.left),
      (∀ z ∈ unif.lattice, IsOfFinOrder (χ z)) ∧
      (L.mul (D_mod.line.pull π_cm).inv).IsFrame w ∧
      (∀ z i j, θ z i ≠ 0 →
        LandsIn (chart.point (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)))
          (D_mod.line.opens j) →
        θ z i * w (i, j) _ (atGeneric unif.expMap z) =
          chart.basis (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)) j) ∧
      ∃ vac : L.H0 (embValRing (p := p)),
        thetaEval theta vac =
          Space.entireTheta (TM.a • (rankOneModel (E := D.E)).vacElem) ∘
            cmActionFock D.E (Unit × Unit) D.piM ∧
        pullSections (residue (embValRing (p := p))) sq.w rfl vac ≠ 0 := by
  let : ModuleObj (𝓞 D.E) (D_mod.model par).group := ‹ModuleObj (𝓞 D.E) D_mod.group›
  have ⟨law, d_pow, _, _, _, _, _, upper_pow⟩ := powers
  exact exists_signedThetaCoords_and_primitive_vacuum_of_cubicalModel (D_mod.model par) par u lat
    u_cm law d_pow upper_pow (D_mod.basis ())
    (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
      (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par))
    (fun _ ↦ rfl) hvac p (D_mod.reduced_ne_zero TM.K.val.toRingHom par p) hL_lin hL_class hpull

/-! ### 6B. Multivariate formal inverse helper (reusing `TamePrincipalOffLevel.jacobianMatrix` & `exists_formalInverse_of_isUnit_det_jacobian`) -/

private lemma degree_eq_one_iff_exists_single {X : Type*} (α : X →₀ ℕ) :
    α.degree = 1 ↔ ∃ j : X, α = Finsupp.single j 1 := by
  constructor
  · intro h1
    have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at h1
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
    have hj_pos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr hj
    have hsum : α.sum (fun _ n ↦ n) = 1 := h1
    have hle : α j ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hj)
    have hj_eq : α j = 1 := le_antisymm hle hj_pos
    refine ⟨j, Finsupp.ext fun x ↦ ?_⟩
    by_cases hx : x = j
    · subst hx; simp [hj_eq]
    · rw [Finsupp.single_eq_of_ne hx]
      by_contra hx_ne
      have hpair : α j + α x ≤ α.sum (fun _ n ↦ n) := by
        rw [← Finset.sum_pair (Ne.symm hx)]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl <;> exact Finsupp.mem_support_iff.2 (by assumption))
          (fun _ _ _ ↦ Nat.zero_le _)
      omega
  · rintro ⟨j, rfl⟩
    simp

/-! ### 6C. Off-level `[D.piM]`-pullback of a `D`-independent degree-1 étale chart -/

private lemma isUnit_embValRing_of_norm_eq_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {a : embValRing (p := p)} (ha : ‖ιₚ a.1‖ = 1) : IsUnit a := by
  have ha_ne : a.1 ≠ 0 := fun h0 ↦ by simp [h0] at ha
  have hinv_le : ‖ιₚ a.1⁻¹‖ ≤ 1 := by
    rw [map_inv₀, norm_inv, ha, inv_one]
  exact IsUnit.of_mul_eq_one ⟨a.1⁻¹, hinv_le⟩ (Subtype.ext (mul_inv_cancel₀ ha_ne))

private lemma alongLine_rescale {X : Type} [Fintype X] (a v : X → ℂ) (F : MvPowerSeries X ℂ) :
    alongLine v (F.rescale a) = alongLine (a * v) F := by
  have ha : MvPowerSeries.HasSubst (a • (MvPowerSeries.X : X → MvPowerSeries X ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have hv : MvPowerSeries.HasSubst (fun i : X ↦ linearSeries fun _ : Unit ↦ v i) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _
  rw [alongLine_eq_subst, alongLine_eq_subst, MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.subst_comp_subst_apply ha hv]
  congr 1
  funext i
  change (a i • (MvPowerSeries.X i : MvPowerSeries X ℂ)).subst _ = _
  rw [MvPowerSeries.subst_smul hv, MvPowerSeries.subst_X hv]
  ext α
  simp only [linearSeries, map_smul, smul_eq_mul, Pi.mul_apply,
    Finset.univ_unique, Finset.sum_singleton]
  ring

private lemma isTaylorPoint_rescale {X : Type} [Fintype X] {S : Scheme.{0}}
    {e : (X → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ S}
    (hx : IsTaylorPoint e x) (a : X → ℂ) :
    IsTaylorPoint (fun w ↦ e (a * w)) (specMap (MvPowerSeries.rescale a) ≫ x) := by
  intro U h0
  have h0' : LandsIn (e 0) U := by simpa using h0
  refine ⟨(hx h0').1.comp _, fun g hg v ↦ ?_⟩
  rw [hg (CommRingCat.ofHom (MvPowerSeries.rescale a)) x (hx h0').1]
  change alongLine v ((MvPowerSeries.rescale a) (g _ x)) = _
  rw [alongLine_rescale, (hx h0').2 g hg (a * v)]
  congr 1
  funext c
  congr 1
  congr 1
  funext i
  change c * (a i * v i) = a i * (c * v i)
  ring

private lemma seriesOnJet_factorPowSucc {σ R : Type} [CommRing R] [Fintype σ] (e : ℕ)
    (f : MvPowerSeries σ R) :
    Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars σ R) (e + 1) (seriesOnJet (e + 1) f) =
      seriesOnJet e f := by
  apply (jetRingCoeffs_bijective e).1
  funext a
  change (f.truncTotal (e + 2)).coeff a.1 = (f.truncTotal (e + 1)).coeff a.1
  rw [MvPowerSeries.coeff_truncTotal _ (by have := a.2; omega),
    MvPowerSeries.coeff_truncTotal _ (by have := a.2; omega)]

private lemma seriesOnJet_map {σ R S : Type} [CommRing R] [CommRing S] [Fintype σ]
    (ψ : R →+* S) (n : ℕ) (f : MvPowerSeries σ R) :
    seriesOnJet n (f.map ψ) = changeBase ψ n (seriesOnJet n f) := by
  apply (jetRingCoeffs_bijective n).1
  funext a
  rw [jetRingCoeffs_seriesOnJet, jetTrunc_apply, MvPowerSeries.coeff_map]
  change _ = IntegralSectionJets.coeff a.1 a.2 (changeBase ψ n (seriesOnJet n f))
  rw [coeff_changeBase]
  exact congrArg ψ (congrFun (jetRingCoeffs_seriesOnJet n f) a).symm

private lemma augment_zero_comp_seriesOnJet {σ R : Type} [CommRing R] [Fintype σ]
    (f : MvPowerSeries σ R) :
    augment σ R 0 (seriesOnJet 0 f) = MvPowerSeries.constantCoeff f := by
  change MvPolynomial.constantCoeff (f.truncTotal 1) = MvPowerSeries.constantCoeff f
  rw [MvPolynomial.constantCoeff_eq, MvPowerSeries.coeff_truncTotal _ (by simp),
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

private lemma seriesOnJet_C {σ R : Type} [CommRing R] [Fintype σ] (e : ℕ) (r : R) :
    seriesOnJet (σ := σ) e (MvPowerSeries.C r) = algebraMap R (JetRing σ R e) r := by
  apply (jetRingCoeffs_bijective e).1
  funext a
  rw [jetRingCoeffs_seriesOnJet, jetTrunc_apply]
  change MvPowerSeries.coeff a.1 (MvPowerSeries.C r) = (MvPolynomial.C r : MvPolynomial σ R).coeff a.1
  classical
  rw [MvPowerSeries.coeff_C, MvPolynomial.coeff_C]
  split_ifs with h1 h2 h2 <;> simp_all

private lemma landsIn_of_isLocalHom {R R' : Type} [CommRing R] [CommRing R']
    [IsLocalRing R] [IsLocalRing R'] {ψ : R →+* R'} [IsLocalHom ψ]
    {X : Scheme.{0}} {y : Spec (CommRingCat.of R) ⟶ X} {U : X.Opens}
    (h : LandsIn (specMap ψ ≫ y) U) : LandsIn y U := by
  rw [landsIn_iff_mem] at h ⊢
  have h_pt := Spec_closedPoint (f := CommRingCat.ofHom ψ)
  change y (Spec.map (CommRingCat.ofHom ψ) (IsLocalRing.closedPoint R')) ∈ U at h
  rwa [h_pt] at h

private lemma isSqZeroExt_augment_zero (σ R : Type) [CommRing R] :
    IsSqZeroExt (CommRingCat.ofHom (augment σ R 0)) where
  coe_surjective r := ⟨Ideal.Quotient.mk _ (MvPolynomial.C r), by
    change MvPolynomial.constantCoeff (MvPolynomial.C r) = r
    simp⟩
  mul_eq_zero {a b} ha _ := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hf0 : MvPolynomial.constantCoeff f = 0 := ha
    have hmem : f ∈ MvPolynomial.idealOfVars σ R := by
      rw [← pow_one (MvPolynomial.idealOfVars σ R), MvPolynomial.mem_pow_idealOfVars_iff']
      intro α hα
      have hα0 : α = 0 := α.degree_eq_zero_iff.mp (Nat.lt_one_iff.mp hα)
      simpa [hα0, MvPolynomial.constantCoeff_eq] using hf0
    have ha0 : (Ideal.Quotient.mk ((MvPolynomial.idealOfVars σ R) ^ 1) f : JetRing σ R 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using hmem)
    rw [ha0, zero_mul]

/-- The first-order jet point `t 1` obtained from an integral formal point `I_D` along an affine
étale chart `(V_et, z)` (whose coordinates `z τ (I_D) = c_τ + K τ` have invertible Jacobian over `O`)
is a monomorphism `Mono (t 1).left` on the special fibre `A₀`. -/
private lemma mono_firstJet_of_etaleFormalPoint {O σ : Type} [CommRing O] [IsLocalRing O]
    [Fintype σ] [DecidableEq σ]
    {A : Over (Spec (CommRingCat.of O))}
    {A₀ : Over (Spec (CommRingCat.of (ResidueField O)))}
    (j₀ : A₀.left ⟶ A.left)
    (sq : IsPullback j₀ A₀.hom A.hom (specMap (residue O)))
    {V_et : A.left.Opens} (hV : IsAffineOpen V_et) (z : σ → Γ(A.left, V_et))
    (I_D : Spec (CommRingCat.of (MvPowerSeries σ O)) ⟶ A.left)
    (hI_f : I_D ≫ A.hom = specMap (MvPowerSeries.C (σ := σ) (R := O)))
    (hI_V : LandsIn I_D V_et)
    (c₀ : σ → O) (K : σ → MvPowerSeries σ O)
    (hK0 : ∀ i, MvPowerSeries.constantCoeff (K i) = 0)
    (hK_det : IsUnit (jacobianMatrix K).det)
    (hI_coords : ∀ i, PointFn.ofSection (z i) _ I_D = MvPowerSeries.C (c₀ i) + K i) :
    let tower (e : ℕ) : Over.mk (specMap (algebraMap O (JetRing σ O e))) ⟶ A :=
      Over.homMk (specMap (seriesOnJet e) ≫ I_D) (by
        rw [Category.assoc, hI_f, ← Spec.map_comp]
        refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
        exact seriesOnJet_C e r)
    Mono (quotientJetTower j₀ sq (𝟙 A₀) tower 1).left := by
  intro tower
  let κ := ResidueField O
  let t1 : Spec (CommRingCat.of (JetRing σ κ 1)) ⟶ A₀.left :=
    (quotientJetTower j₀ sq (𝟙 A₀) tower 1).left
  have ht1_comp : t1 ≫ j₀ = specMap (changeBase (residue O) 1) ≫ (tower 1).left := by
    change ((specialFiberJetPoint (tower 1) j₀ sq).left ≫ 𝟙 A₀.left) ≫ j₀ = _
    rw [Category.comp_id]
    exact specialFiberJetPoint_comp (tower 1) j₀ sq
  have ht1_I : t1 ≫ j₀ =
      specMap ((seriesOnJet (σ := σ) (k := κ) 1).comp (MvPowerSeries.map (residue O))) ≫ I_D := by
    rw [ht1_comp]
    change specMap (changeBase (residue O) 1) ≫ specMap (seriesOnJet 1) ≫ I_D = _
    rw [← Category.assoc, specMap, specMap, ← Spec.map_comp]
    refine congrArg (· ≫ I_D) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun f ↦ ?_)))
    exact (seriesOnJet_map (residue O) 1 f).symm
  have ht1_V : LandsIn (t1 ≫ j₀) V_et := ht1_I ▸ hI_V.comp _
  let ψ : Γ(A.left, V_et) →+* JetRing σ κ 1 := (PointFn.evalSection (t1 ≫ j₀) ht1_V).hom
  have hfac : t1 ≫ j₀ = Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec :=
    PointFn.point_eq_of_ofSection_eq hV ht1_V (landsIn_fromSpec hV _) fun s ↦ by
      rw [PointFn.ofSection_map_fromSpec, PointFn.ofSection_eq ht1_V s]
      rfl
  -- Prove `ψ` is surjective onto `JetRing σ κ 1` using surjectivity of `residue O` and `hK_det`.
  have hψ_const (a : κ) : algebraMap κ (JetRing σ κ 1) a ∈ ψ.range := by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
    let r_sec : Γ(A.left, V_et) := CubePerf.cst A.hom V_et r
    refine ⟨r_sec, ?_⟩
    have hof : PointFn.ofSection r_sec _ I_D = MvPowerSeries.C r := by
      have hw : I_D ≫ A.hom = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (MvPowerSeries.C (σ := σ) (R := O))) := by
        simpa [specMap] using hI_f
      have happ := CubePerf.app_cst hw V_et r
      have htop_V : I_D ⁻¹ᵁ V_et = ⊤ := eq_top_iff.2 hI_V
      rw [PointFn.ofSection_eq hI_V r_sec]
      change (Scheme.ΓSpecIso (.of (MvPowerSeries σ O))).hom
        ((I_D.appLE V_et ⊤ (by simp [htop_V])).hom r_sec) = _
      have hres : (I_D.appLE V_et ⊤ (by simp [htop_V])).hom r_sec =
          (Spec (.of (MvPowerSeries σ O))).presheaf.map (homOfLE (by simp [htop_V])).op
            ((I_D.app V_et).hom r_sec) := rfl
      rw [hres, happ]
      change (Scheme.ΓSpecIso (.of (MvPowerSeries σ O))).hom
        (CubePerf.rs _ _ (CubePerf.cst (𝟙 _) (I_D ⁻¹ᵁ V_et) (MvPowerSeries.C r))) = _
      rw [CubePerf.rs_cst, CubePerf.cst]
      simp [CubePerf.rs]
    change (PointFn.evalSection (t1 ≫ j₀) ht1_V).hom r_sec = _
    rw [← PointFn.ofSection_eq ht1_V r_sec, ht1_I,
      PointFn.isRegularOn_ofSection r_sec _ I_D hI_V, hof]
    change seriesOnJet 1 (MvPowerSeries.map (residue O) (MvPowerSeries.C r)) = _
    rw [MvPowerSeries.map_C]
    exact seriesOnJet_C 1 (residue O r)
  have hψ_z (i : σ) :
      ψ (z i) = algebraMap κ (JetRing σ κ 1) (residue O (c₀ i)) +
        ∑ j : σ, algebraMap κ (JetRing σ κ 1) (residue O ((jacobianMatrix K) i j)) *
          Ideal.Quotient.mk _ (MvPolynomial.X j) := by
    have h1 : ψ (z i) =
        seriesOnJet 1 (MvPowerSeries.map (residue O) (MvPowerSeries.C (c₀ i) + K i)) := by
      change (PointFn.evalSection (t1 ≫ j₀) ht1_V).hom (z i) = _
      rw [← PointFn.ofSection_eq ht1_V (z i), ht1_I,
        PointFn.isRegularOn_ofSection (z i) _ I_D hI_V, hI_coords i]
      rfl
    rw [h1]
    apply (jetRingCoeffs_bijective 1).1
    funext a
    rw [jetRingCoeffs_seriesOnJet, jetTrunc_apply, MvPowerSeries.coeff_map, map_add]
    have hdeg : a.1.degree ≤ 1 := a.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1'
    · have ha0 : a.1 = 0 := (Finsupp.degree_eq_zero_iff a.1).mp h0
      have hgoal : IntegralSectionJets.coeff a.1 a.2
          (algebraMap κ (JetRing σ κ 1) (residue O (c₀ i)) +
            ∑ j : σ, algebraMap κ (JetRing σ κ 1) (residue O ((jacobianMatrix K) i j)) *
              Ideal.Quotient.mk _ (MvPolynomial.X j)) =
          IntegralSectionJets.coeff (σ := σ) (R := κ) (d := 1) 0 (by simp)
            (algebraMap κ (JetRing σ κ 1) (residue O (c₀ i)) +
              ∑ j : σ, algebraMap κ (JetRing σ κ 1) (residue O ((jacobianMatrix K) i j)) *
                Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
        cases a with | mk a_val ha_deg => cases ha0; rfl
      rw [ha0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hK0 i, add_zero]
      change residue O (c₀ i) = IntegralSectionJets.coeff a.1 a.2 _
      rw [hgoal]
      simp only [map_add, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
      have hc0 : IntegralSectionJets.coeff (σ := σ) (R := κ) (d := 1) 0 (by simp)
          (algebraMap κ (JetRing σ κ 1) (residue O (c₀ i))) = residue O (c₀ i) := by
        change (MvPolynomial.C (residue O (c₀ i)) : MvPolynomial σ κ).coeff 0 = _
        simp
      have hx0 (j : σ) : IntegralSectionJets.coeff (σ := σ) (R := κ) (d := 1) 0 (by simp)
          (Ideal.Quotient.mk _ (MvPolynomial.X j)) = 0 := by
        change (MvPolynomial.X j : MvPolynomial σ κ).coeff 0 = 0
        simp
      simp [hc0, hx0]
    · obtain ⟨j₀, hj₀⟩ := (degree_eq_one_iff_exists_single a.1).mp h1'
      have hgoal : IntegralSectionJets.coeff a.1 a.2
          (algebraMap κ (JetRing σ κ 1) (residue O (c₀ i)) +
            ∑ j : σ, algebraMap κ (JetRing σ κ 1) (residue O ((jacobianMatrix K) i j)) *
              Ideal.Quotient.mk _ (MvPolynomial.X j)) =
          IntegralSectionJets.coeff (σ := σ) (R := κ) (d := 1) (Finsupp.single j₀ 1) (by simp)
            (algebraMap κ (JetRing σ κ 1) (residue O (c₀ i)) +
              ∑ j : σ, algebraMap κ (JetRing σ κ 1) (residue O ((jacobianMatrix K) i j)) *
                Ideal.Quotient.mk _ (MvPolynomial.X j)) := by
        cases a with | mk a_val ha_deg => cases hj₀; rfl
      have hC0 : MvPowerSeries.coeff a.1 (MvPowerSeries.C (c₀ i)) = 0 := by
        rw [hj₀, MvPowerSeries.coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h (Finsupp.single_ne_zero.2 one_ne_zero)]
      rw [hC0, zero_add]
      have hK_eq : MvPowerSeries.coeff a.1 (K i) = (jacobianMatrix K) i j₀ := by
        rw [hj₀]; rfl
      rw [hK_eq]
      change residue O ((jacobianMatrix K) i j₀) = IntegralSectionJets.coeff a.1 a.2 _
      rw [hgoal]
      simp only [map_add, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
      have hc1 : IntegralSectionJets.coeff (σ := σ) (R := κ) (d := 1) (Finsupp.single j₀ 1) (by simp)
          (algebraMap κ (JetRing σ κ 1) (residue O (c₀ i))) = 0 := by
        change (MvPolynomial.C (residue O (c₀ i)) : MvPolynomial σ κ).coeff (Finsupp.single j₀ 1) = 0
        rw [MvPolynomial.coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h.symm (Finsupp.single_ne_zero.2 one_ne_zero)]
      have hx1 (j : σ) : IntegralSectionJets.coeff (σ := σ) (R := κ) (d := 1) (Finsupp.single j₀ 1)
          (by simp) (Ideal.Quotient.mk _ (MvPolynomial.X j)) = if j = j₀ then 1 else 0 := by
        change (MvPolynomial.X j : MvPolynomial σ κ).coeff (Finsupp.single j₀ 1) = _
        rw [MvPolynomial.coeff_X]
        simp [Finsupp.single_eq_single_iff, eq_comm]
      simp [hc1, hx1]
  have hψ_X (j : σ) : Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ ψ.range := by
    let M : Matrix σ σ κ := (jacobianMatrix K).map (residue O)
    have hM_det : IsUnit M.det := by
      have hmap : M.det = (residue O) (jacobianMatrix K).det :=
        (RingHom.map_det (residue O) (jacobianMatrix K)).symm
      rw [hmap]
      exact hK_det.map (residue O)
    have hM_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
    have hsub (i : σ) :
        (∑ k : σ, algebraMap κ (JetRing σ κ 1) (M i k) *
          Ideal.Quotient.mk _ (MvPolynomial.X k)) ∈ ψ.range := by
      have h1 : ψ (z i) - algebraMap κ (JetRing σ κ 1) (residue O (c₀ i)) =
          ∑ k : σ, algebraMap κ (JetRing σ κ 1) (M i k) *
            Ideal.Quotient.mk _ (MvPolynomial.X k) := by
        rw [hψ_z i, add_sub_cancel_left]
        rfl
      rw [← h1]
      exact sub_mem ⟨z i, rfl⟩ (hψ_const (residue O (c₀ i)))
    have hlin : (∑ i : σ, algebraMap κ (JetRing σ κ 1) (M⁻¹ j i) *
        (∑ k : σ, algebraMap κ (JetRing σ κ 1) (M i k) *
          Ideal.Quotient.mk _ (MvPolynomial.X k))) ∈ ψ.range :=
      Subring.sum_mem ψ.range fun i _ ↦
        Subring.mul_mem ψ.range (hψ_const (M⁻¹ j i)) (hsub i)
    have h_eq : (∑ i : σ, algebraMap κ (JetRing σ κ 1) (M⁻¹ j i) *
        (∑ k : σ, algebraMap κ (JetRing σ κ 1) (M i k) *
          Ideal.Quotient.mk _ (MvPolynomial.X k))) =
        Ideal.Quotient.mk _ (MvPolynomial.X j) := by
      simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      have h_inner (k : σ) :
          (∑ i : σ, algebraMap κ (JetRing σ κ 1) (M⁻¹ j i * M i k) *
            Ideal.Quotient.mk _ (MvPolynomial.X k)) =
          algebraMap κ (JetRing σ κ 1) ((M⁻¹ * M) j k) *
            Ideal.Quotient.mk _ (MvPolynomial.X k) := by
        rw [← Finset.sum_mul, ← map_sum]
        rfl
      simp_rw [h_inner, hM_mul, Matrix.one_apply]
      simp
    rwa [h_eq] at hlin
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction P using MvPolynomial.induction_on with
    | C a => exact hψ_const a
    | add p q hp hq =>
      rw [map_add]
      exact Subring.add_mem ψ.range hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact Subring.mul_mem ψ.range hp (hψ_X i)
  have h_epi : Epi (CommRingCat.ofHom ψ) := by
    constructor
    intro Z f g hfg
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hψ_surj y
    exact congrArg (fun h ↦ h.hom x) hfg
  have h_mono_spec : Mono (Spec.map (CommRingCat.ofHom ψ)) := by
    constructor
    intro Z f g hfg
    apply Z.affineCover.hom_ext
    intro idx
    let U := Z.affineCover.X idx
    let u : Spec Γ(U, ⊤) ⟶ Spec (CommRingCat.of (JetRing σ κ 1)) :=
      U.isoSpec.inv ≫ Z.affineCover.f idx ≫ f
    let v : Spec Γ(U, ⊤) ⟶ Spec (CommRingCat.of (JetRing σ κ 1)) :=
      U.isoSpec.inv ≫ Z.affineCover.f idx ≫ g
    have huv : u ≫ Spec.map (CommRingCat.ofHom ψ) = v ≫ Spec.map (CommRingCat.ofHom ψ) := by
      dsimp only [u, v]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hfg]
    have hpre : Spec.preimage (u ≫ Spec.map (CommRingCat.ofHom ψ)) =
        Spec.preimage (v ≫ Spec.map (CommRingCat.ofHom ψ)) := congrArg Spec.preimage huv
    rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map] at hpre
    have h_eq : u = v := by
      have h1 := congrArg Spec.map ((cancel_epi (CommRingCat.ofHom ψ)).1 hpre)
      rwa [Spec.map_preimage, Spec.map_preimage] at h1
    exact (cancel_epi U.isoSpec.inv).1 h_eq
  have h_mono_comp : Mono (t1 ≫ j₀) := by
    have : Mono (Spec.map (CommRingCat.ofHom ψ)) := h_mono_spec
    rw [hfac]
    exact mono_comp _ _
  exact mono_of_mono t1 j₀

/-- **Off-level `[D.piM]`-pullback of a `D`-independent degree-1 étale chart on `host`:**
given ONE `D`-independent affine étale chart `(V_et, z)` at `0` on `A = placeModel ... p` whose
chart parameter at the complex Taylor point `x₁` matches `TM.X` up to an invertible `O`-series `H`,
and ONE `D`-independent degree-1 frame comparison `F₁.map ιₚ = TM.U * u₁(TM.X)` at a chart `j`
containing the special-fibre origin, constructs for EVERY `D` with `D.towerExp = s` and EVERY
off-level prime `p ∤ D.M`:
- an open chart index `i : I` with `θ 0 i ≠ 0`,
- the pulled-back integral formal point `I_D` and jet tower `tower`, `step`, `atLevel`, `atQuotient`,
  `origin`, `Mono (t 1).left`,
- `MarkedSectionPoints` with `complexOpen`, `integralOpen`, `specialize`,
- `F : MvPowerSeries D.Φ ℂ`, `readsFrame`, `u : (MvPowerSeries D.Φ (valRingCp p))ˣ`, and `frame`! -/
private theorem exists_offLevel_etale_chart_data_of_cubicalModel {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp}
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K))))
    [ModuleObj (𝓞 D.E) host.group]
    (chart : SignedCharts TM.K.val.toRingHom host D.E)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp : ¬p ∣ D.M)
    (unif : Uniformisation (placeModel TM.K.val.toRingHom host p) (D.Φ × Unit × Unit → ℂ))
    (hunif_cm : ∀ (b : 𝓞 D.E) z, unif.expMap (cmActionFock D.E (Unit × Unit) b z) = b • unif.expMap z)
    (h_pt_cm :
      let A := placeModel TM.K.val.toRingHom host p
      let π_cm : A.left ⟶ host.group.left :=
        (D.piM • 𝟙 A).left ≫ pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p)
      ∀ z : D.Φ × Unit × Unit → ℂ,
        atGeneric unif.expMap z ≫ π_cm = chart.point (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)))
    {I : Type}
    {L : LineBundle (placeModel TM.K.val.toRingHom host p).left I}
    {χ : (D.Φ × Unit × Unit → ℂ) → ℂ} {θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ}
    (theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ)
    (w : I × host.chart → PointFn (placeModel TM.K.val.toRingHom host p).left)
    (hw :
      let A := placeModel TM.K.val.toRingHom host p
      let π_cm : A.left ⟶ host.group.left :=
        (D.piM • 𝟙 A).left ≫ pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p)
      (L.mul (host.line.pull π_cm).inv).IsFrame w)
    (hreads : ∀ z i j, θ z i ≠ 0 →
      LandsIn (chart.point (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)))
        (host.line.opens j) →
      θ z i * w (i, j) _ (atGeneric unif.expMap z) =
        chart.basis (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)) j)
    -- `D`-independent degree-1 étale chart at `0` on `A = placeModel ... p` matching `TM.X`:
    (V_et : (placeModel TM.K.val.toRingHom host p).left.Opens)
    (hV : IsAffineOpen V_et)
    (z_et : D.Φ → Γ((placeModel TM.K.val.toRingHom host p).left, V_et))
    (hz_et : IsEtaleChart (placeModel TM.K.val.toRingHom host p).hom V_et z_et)
    (h₀_V : LandsIn (0 : 𝟙_ _ ⟶ placeModel TM.K.val.toRingHom host p).left V_et)
    (H_ch : D.Φ → MvPowerSeries D.Φ (embValRing (p := p)))
    (hH_ch0 : ∀ τ, MvPowerSeries.constantCoeff (H_ch τ) = 0)
    (hH_ch_det : IsUnit (jacobianMatrix H_ch).det)
    (hH_match : ∀ x₁ : Spec (CommRingCat.of (MvPowerSeries D.Φ ℂ)) ⟶
        (placeModel TM.K.val.toRingHom host p).left,
      IsTaylorPoint (fun v : D.Φ → ℂ ↦
        atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * v x.1)) x₁ →
      ∀ τ : D.Φ,
        chartParam z_et ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun r ↦ r.2) x₁ τ =
          ((H_ch τ).map (ιₚ.comp embValRing.subtype)).subst
            (fun σ ↦ (TM.X σ).map (ιₚ.comp TM.K.val.toRingHom)))
    -- `D`-independent degree-1 frame chart `j` at `0` matching `TM.U`:
    (j : host.chart)
    (hj₀ : LandsIn (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom host p).left
      ((host.line.pull (fibreMap TM.K.val.toRingHom host p)).opens j))
    (F₁ : MvPowerSeries D.Φ ℂ)
    (hF₁_reads : ∀ v : D.Φ → ℂ, alongLine v F₁ = taylorAtZero
      (fun c : ℂ ↦ chart.basis (c • fun x : D.Φ × Unit ↦ TM.s_upper x.1 * v x.1) j))
    (u₁ : (MvPowerSeries D.Φ (valRingCp p))ˣ)
    (hF₁_frame : F₁.map ιₚ =
      (TM.U.map (ιₚ.comp TM.K.val.toRingHom)) *
        ((u₁ : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (ιₚ.comp TM.K.val.toRingHom))) :
    let O := ↥(embValRing (p := p))
    let A := placeModel TM.K.val.toRingHom host p
    let A₀ := specialFibre TM.K.val.toRingHom host p
    let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom host p
    let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
    let M : LineBundle A₀.left host.chart := host.line.pull (fibreMap TM.K.val.toRingHom host p)
    ∃ (i : I)
      (tower : (e : ℕ) → Over.mk (specMap (algebraMap O (JetRing D.Φ O e))) ⟶ A),
      (∀ e, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars D.Φ O) (e + 1)) ≫
        (tower (e + 1)).left = (tower e).left) ∧
      LandsIn (tower 0).left (L.opens i) ∧
      LandsIn (quotientJetTower j₀ sq (𝟙 A₀) tower 0).left (M.opens j) ∧
      specMap (augment D.Φ (ResidueField O) 0) ≫
        (quotientJetTower j₀ sq (𝟙 A₀) tower 0).left = (0 : 𝟙_ _ ⟶ A₀).left ∧
      Mono (quotientJetTower j₀ sq (𝟙 A₀) tower 1).left ∧
      θ 0 i ≠ 0 ∧
      ∃ (point : MarkedSectionPoints
          (fun v : D.Φ → ℂ ↦ atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ v x.1))
          TM.s_upper (oneCopyLevelCoords_constantCoeff (D := D) TM p)),
        LandsIn point.complexPoint (L.opens i) ∧
        LandsIn point.integralPoint (L.opens i) ∧
        (∀ n, specMap (seriesOnJet n) ≫ point.integralPoint =
          specMap (changeBase ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun r ↦ r.2) n) ≫
            (tower n).left) ∧
        ∃ (F : MvPowerSeries D.Φ ℂ) (u_fr : (MvPowerSeries D.Φ (valRingCp p))ˣ),
          (∀ v : D.Φ → ℂ, alongLine v F = taylorAtZero
            (fun c : ℂ ↦ θ (c • fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * v x.1) i)) ∧
          F.map ιₚ = oneCopyLevelFrame (D := D) TM p *
            ((u_fr : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
              (oneCopyLevelCoords (D := D) TM p) := by
  let O := ↥(embValRing (p := p))
  let κ := ResidueField O
  let A := placeModel TM.K.val.toRingHom host p
  let A₀ := specialFibre TM.K.val.toRingHom host p
  let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom host p
  let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
  let M : LineBundle A₀.left host.chart := host.line.pull (fibreMap TM.K.val.toRingHom host p)
  let π_int : A.left ⟶ host.group.left :=
    pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p)
  let π_cm : A.left ⟶ host.group.left := (D.piM • 𝟙 A).left ≫ π_int
  let φ : O →+* valRingCp p := (ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun r ↦ r.2
  have hφ : ∀ a : O, (φ a : ℂ_[p]) = ιₚ (algebraMap O ℂ a) := fun _ ↦ rfl
  let X_p : D.Φ → MvPowerSeries D.Φ ℂ_[p] := fun τ ↦ (TM.X τ).map (ιₚ.comp TM.K.val.toRingHom)
  have hX_p0 (τ : D.Φ) : MvPowerSeries.constantCoeff (X_p τ) = 0 := by
    simp [X_p, TM.hX₀]
  let Z₁ : D.Φ → MvPowerSeries D.Φ ℂ_[p] := oneCopyLevelCoords (D := D) TM p
  have hZ₁0 : ∀ τ, MvPowerSeries.constantCoeff (Z₁ τ) = 0 :=
    oneCopyLevelCoords_constantCoeff (D := D) TM p
  -- Step 1: Complex Taylor point `x₁` of `v ↦ exp(TM.s_upper * v)`.
  let liftExp (v : D.Φ → ℂ) : Spec (CommRingCat.of ℂ) ⟶ A.left :=
    atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ v x.1)
  have hlift0 : liftExp (TM.s_upper * (0 : D.Φ → ℂ)) = atGeneric unif.expMap 0 := by
    change atGeneric unif.expMap (fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * 0) = _
    simp only [mul_zero]
    rfl
  have hhol_x₁ : HolomorphicAt (fun v : D.Φ → ℂ ↦ liftExp (TM.s_upper * v)) 0 := by
    let lin : (D.Φ → ℂ) →L[ℂ] (D.Φ × Unit × Unit → ℂ) :=
      ContinuousLinearMap.pi fun x ↦
        TM.s_upper x.1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : D.Φ ↦ ℂ) x.1
    intro U g hg h0
    have h0' : LandsIn (atGeneric unif.expMap 0) U := hlift0 ▸ h0
    have ⟨hnear, han⟩ := unif.holomorphicAt 0 hg h0'
    have hEq : (fun v : D.Φ → ℂ ↦ liftExp (TM.s_upper * v)) = fun v ↦ atGeneric unif.expMap (lin v) :=
      funext fun _ ↦ rfl
    rw [hEq]
    exact ⟨(lin.continuous.tendsto' 0 0 (map_zero lin)).eventually hnear,
      han.comp_of_eq (lin.analyticAt 0) (map_zero lin)⟩
  obtain ⟨x₁, hx₁⟩ := exists_isTaylorPoint (fun v : D.Φ → ℂ ↦ liftExp (TM.s_upper * v)) hhol_x₁
  have hx₁_f : x₁ ≫ A.hom = specMap ((MvPowerSeries.C (σ := D.Φ) (R := ℂ)).comp (algebraMap O ℂ)) := by
    rw [hx₁.comp_eq_of_forall (f := A.hom) (b := ValuativeArc.genericPt) fun v ↦ Over.w _,
      ValuativeArc.genericPt_eq, ← Spec.map_comp]
    rfl
  have hx₁_const : specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := ℂ)) ≫ x₁ =
      atGeneric unif.expMap 0 :=
    hx₁.constantCoeff_comp.trans hlift0
  have hx₁_V : LandsIn x₁ V_et := by
    have h0V : LandsIn (liftExp (TM.s_upper * (0 : D.Φ → ℂ))) V_et := by
      rw [hlift0, atGeneric_expMap_zero (U := unif)]
      exact h₀_V.comp _
    exact (hx₁ h0V).1
  -- Step 2: `D`-independent formal points `I_0`, `I_1` over `O` and comparison with `x₁`.
  have h0_f : (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left ≫ A.hom = Spec.map (𝟙 _) := by
    simp
  obtain ⟨I_0, ⟨hI_0_f, hI_0_V, hI_0_coords, hI_0_const⟩, -⟩ :=
    existsUnique_formalPoint (ι := D.Φ) hV hz_et h0_f h₀_V
  let c₀ (τ : D.Φ) : O := PointFn.ofSection (z_et τ) _ (0 : 𝟙_ _ ⟶ A).left
  obtain ⟨H_inv, hH_inv0, hH_right, hH_left⟩ :=
    exists_formalInverse_of_isUnit_det_jacobian hH_ch0 hH_ch_det
  let subH : MvPowerSeries D.Φ O →+* MvPowerSeries D.Φ O :=
    (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_ch0)).toRingHom
  let I_1 : Spec (CommRingCat.of (MvPowerSeries D.Φ O)) ⟶ A.left := specMap subH ≫ I_0
  have hI_1_f : I_1 ≫ A.hom = specMap (MvPowerSeries.C (σ := D.Φ) (R := O)) := by
    rw [Category.assoc, hI_0_f, Category.id_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subH,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply]
    exact MvPowerSeries.subst_C r
  have hI_1_V : LandsIn I_1 V_et := hI_0_V.comp _
  have hI_1_coords (τ : D.Φ) : PointFn.ofSection (z_et τ) _ I_1 = MvPowerSeries.C (c₀ τ) + H_ch τ := by
    rw [PointFn.isRegularOn_ofSection (z_et τ) _ I_0 hI_0_V, hI_0_coords τ]
    simp only [CommRingCat.hom_ofHom, subH, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPowerSeries.substAlgHom_apply, c₀]
    rw [MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_ch0),
      MvPowerSeries.subst_C,
      MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_ch0)]
  have hI_1_const : specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := O)) ≫ I_1 =
      (0 : 𝟙_ _ ⟶ A).left := by
    rw [← Category.assoc, ← Spec.map_comp, ← hI_0_const]
    refine congrArg (· ≫ I_0) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subH,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply]
    exact constantCoeff_subst_centered hH_ch0 F
  let I_1Cp : Spec (CommRingCat.of (MvPowerSeries D.Φ (valRingCp p))) ⟶ A.left :=
    specMap (MvPowerSeries.map φ) ≫ I_1
  have hI_1Cp_f : I_1Cp ≫ A.hom = specMap ((MvPowerSeries.C (σ := D.Φ) (R := valRingCp p)).comp φ) := by
    rw [Category.assoc, hI_1_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp
  have hI_1Cp_V : LandsIn I_1Cp V_et := hI_1_V.comp _
  have hI_1Cp_const : specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := valRingCp p)) ≫ I_1Cp =
      integralZero (A := A) φ := by
    rw [← Category.assoc, ← Spec.map_comp]
    have hc : (MvPowerSeries.constantCoeff (σ := D.Φ) (R := valRingCp p)).comp
        (MvPowerSeries.map φ) = φ.comp (MvPowerSeries.constantCoeff (σ := D.Φ) (R := O)) :=
      RingHom.ext fun F ↦ by simp
    change Spec.map (CommRingCat.ofHom ((MvPowerSeries.constantCoeff (σ := D.Φ)).comp
      (MvPowerSeries.map φ))) ≫ I_1 = _
    rw [hc, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hI_1_const]
    rfl
  have hI_1Cp_coords (τ : D.Φ) :
      PointFn.ofSection (z_et τ) _ I_1Cp =
        MvPowerSeries.C (φ (c₀ τ)) + (H_ch τ).map φ := by
    rw [PointFn.isRegularOn_ofSection (z_et τ) _ I_1 hI_1_V, hI_1_coords τ]
    simp only [CommRingCat.hom_ofHom, map_add, MvPowerSeries.map_C]
  have h_cmp_1 : specMap (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))) ≫ x₁ =
      specMap (coordinatePullback X_p hX_p0) ≫ I_1Cp := by
    refine comp_eq_comp_of_coords hV hz_et hx₁_f hx₁_V hφ hI_1Cp_f hI_1Cp_V ?_
      (coordinatePullback X_p hX_p0) (coordinatePullback_C X_p hX_p0)
      (constantCoeff_coordinatePullback X_p hX_p0) fun τ ↦ ?_
    · rw [hx₁_const, hI_1Cp_const]
      exact specMap_comp_atGeneric_zero unif hφ
    · rw [hI_1Cp_coords τ, map_add, coordinatePullback_C]
      have hcp_val : PointFn.ofSection (z_et τ) _ (integralZero (A := A) φ) = φ (c₀ τ) :=
        PointFn.isRegularOn_ofSection (z_et τ) _ _ h₀_V
      have hcp_H : coordinatePullback X_p hX_p0 ((H_ch τ).map φ) =
          ((H_ch τ).map (ιₚ.comp embValRing.subtype)).subst X_p := by
        simp only [coordinatePullback, seriesToCp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          RingHom.comp_apply, MvPowerSeries.substAlgHom_apply, MvPowerSeries.map_map]
        rfl
      rw [hcp_H, ← hH_match x₁ hx₁ τ, chartParam, hcp_val]
      ring
  -- Step 3: Action of `[D.piM]` on `I_1` and `x₁`, giving `g(X_p) = Z₁` and `IsUnit det(Jac g)`.
  have h0_piM : (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left ≫ (D.piM • 𝟙 A).left =
      (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left := by
    have h := congrArg CommaMorphism.left
      (show (0 : 𝟙_ _ ⟶ A) ≫ (D.piM • 𝟙 A) = 0 by
        rw [ModuleObj.comp_smul, Category.comp_id, smul_zero])
    exact h
  have hI_1_piM_const : specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := O)) ≫
      (I_1 ≫ (D.piM • 𝟙 A).left) = (0 : 𝟙_ _ ⟶ A).left := by
    rw [← Category.assoc, hI_1_const, h0_piM]
  have hI_1_piM_V : LandsIn (I_1 ≫ (D.piM • 𝟙 A).left) V_et :=
    landsIn_of_constantCoeff (hI_1_piM_const.symm ▸ h₀_V)
  have hI_1_piM_f : (I_1 ≫ (D.piM • 𝟙 A).left) ≫ A.hom =
      specMap (MvPowerSeries.C (σ := D.Φ) (R := O)) := by
    rw [Category.assoc, Over.w (D.piM • 𝟙 A), hI_1_f]
  let g_z (τ : D.Φ) : MvPowerSeries D.Φ O :=
    PointFn.ofSection (z_et τ) _ (I_1 ≫ (D.piM • 𝟙 A).left) - MvPowerSeries.C (c₀ τ)
  have hg_z0 (τ : D.Φ) : MvPowerSeries.constantCoeff (g_z τ) = 0 := by
    rw [map_sub, MvPowerSeries.constantCoeff_C]
    have h1 : PointFn.ofSection (z_et τ) _
        (specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := O)) ≫
          (I_1 ≫ (D.piM • 𝟙 A).left)) =
        MvPowerSeries.constantCoeff
          (PointFn.ofSection (z_et τ) _ (I_1 ≫ (D.piM • 𝟙 A).left)) :=
      PointFn.isRegularOn_ofSection (z_et τ)
        (CommRingCat.ofHom (MvPowerSeries.constantCoeff (σ := D.Φ) (R := O)))
        (I_1 ≫ (D.piM • 𝟙 A).left) hI_1_piM_V
    change _ - c₀ τ = 0
    rw [← h1, hI_1_piM_const, sub_self]
  let g (τ : D.Φ) : MvPowerSeries D.Φ O := (H_inv τ).subst g_z
  have hg0 (τ : D.Φ) : MvPowerSeries.constantCoeff (g τ) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_z0) hg_z0 (hH_inv0 τ)
  let subg : MvPowerSeries D.Φ O →+* MvPowerSeries D.Φ O :=
    (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hg0)).toRingHom
  have hI_1_piM_eq : I_1 ≫ (D.piM • 𝟙 A).left = specMap subg ≫ I_1 := by
    obtain ⟨_, -, huniq⟩ := existsUnique_formalPoint_of_coords hV hz_et h0_f h₀_V
      (fun τ ↦ MvPowerSeries.C (c₀ τ) + g_z τ) (fun τ ↦ by simp [hg_z0 τ]; rfl)
    refine (huniq _ ⟨by rw [Category.id_comp]; exact hI_1_piM_f, hI_1_piM_V,
        fun τ ↦ by dsimp only [g_z]; ring, hI_1_piM_const⟩).trans
      (huniq _ ⟨?_, hI_1_V.comp _, fun τ ↦ ?_, ?_⟩).symm
    · rw [Category.assoc, hI_1_f, Category.id_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subg,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply]
      exact MvPowerSeries.subst_C r
    · rw [PointFn.isRegularOn_ofSection (z_et τ) _ I_1 hI_1_V, hI_1_coords τ]
      simp only [CommRingCat.hom_ofHom, subg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.substAlgHom_apply]
      rw [MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero hg0),
        MvPowerSeries.subst_C]
      congr 1
      change (H_ch τ).subst (fun σ ↦ (H_inv σ).subst g_z) = g_z τ
      rw [← MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_inv0)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_z0),
        hH_right τ, MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_z0)]
    · rw [← Category.assoc, ← Spec.map_comp, ← hI_1_const]
      refine congrArg (· ≫ I_1) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subg,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply]
      exact constantCoeff_subst_centered hg0 F
  -- Complex side: `x₁ ≫ [D.piM] = specMap (rescale (Φ · D.piM)) ≫ x₁`.
  let multC : D.Φ → ℂ := fun τ ↦ Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F)))
  have hmultC_eq (τ : D.Φ) : multC τ = Φ τ (D.piM : D.E) := rfl
  have hx₁_piM : x₁ ≫ (D.piM • 𝟙 A).left =
      specMap (MvPowerSeries.rescale multC) ≫ x₁ := by
    have h1 := hx₁.comp_hom (D.piM • 𝟙 A).left
    have h2 := isTaylorPoint_rescale hx₁ multC
    have hfun : (fun w : D.Φ → ℂ ↦ liftExp (TM.s_upper * w) ≫ (D.piM • 𝟙 A).left) =
        fun w : D.Φ → ℂ ↦ liftExp (TM.s_upper * (multC * w)) := by
      funext w
      have hcm := hunif_cm D.piM (fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * w x.1)
      have h3 : toUnit (Over.mk (ValuativeArc.genericPt (O := O))) ≫
            (unif.expMap (fun x ↦ TM.s_upper x.1 * w x.1) ≫ (D.piM • 𝟙 A)) =
          toUnit (Over.mk (ValuativeArc.genericPt (O := O))) ≫
            unif.expMap (cmActionFock D.E (Unit × Unit) D.piM
              (fun x ↦ TM.s_upper x.1 * w x.1)) := by
        rw [ModuleObj.comp_smul, Category.comp_id, ← hcm]
      have h4 := congrArg CommaMorphism.left h3
      refine h4.trans (congrArg (atGeneric unif.expMap) (funext fun x ↦ ?_))
      change Φ x.1 (D.piM : D.E) * (TM.s_upper x.1 * w x.1) =
        TM.s_upper x.1 * (multC x.1 * w x.1)
      rw [hmultC_eq]; ring
    rw [hfun] at h1
    exact IsTaylorPoint.unique h1 h2
  -- Compare over `ℂ_p` to deduce `g(X_p) = Z₁`.
  let g_p (τ : D.Φ) : MvPowerSeries D.Φ ℂ_[p] := (g τ).map (ιₚ.comp embValRing.subtype)
  have hg_p0 (τ : D.Φ) : MvPowerSeries.constantCoeff (g_p τ) = 0 := by
    simp [g_p, hg0 τ]
  have h_g_Xp : ∀ τ : D.Φ, (g_p τ).subst X_p = Z₁ τ := by
    have h_way1 : specMap (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))) ≫ (x₁ ≫ (D.piM • 𝟙 A).left) =
        specMap (coordinatePullback (fun τ ↦ (g_p τ).subst X_p)
          (fun τ ↦ MvPowerSeries.constantCoeff_subst_eq_zero
            (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0) hX_p0 (hg_p0 τ))) ≫ I_1Cp := by
      rw [← Category.assoc, h_cmp_1, Category.assoc]
      have hcp_comm : I_1Cp ≫ (D.piM • 𝟙 A).left =
          specMap (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
            (fun τ ↦ by simp [hg0 τ] : ∀ τ, MvPowerSeries.constantCoeff ((g τ).map φ) = 0))).toRingHom ≫
            I_1Cp := by
        have hstep1 : I_1Cp ≫ (D.piM • 𝟙 A).left =
            (specMap (MvPowerSeries.map φ) ≫ specMap subg) ≫ I_1 := by
          change (specMap (MvPowerSeries.map φ) ≫ I_1) ≫ (D.piM • 𝟙 A).left = _
          rw [Category.assoc, hI_1_piM_eq, ← Category.assoc]
        have hstep2 : specMap (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
              (fun τ ↦ by simp [hg0 τ] : ∀ τ, MvPowerSeries.constantCoeff ((g τ).map φ) = 0))).toRingHom ≫
              I_1Cp =
            (specMap (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero
              (fun τ ↦ by simp [hg0 τ] : ∀ τ, MvPowerSeries.constantCoeff ((g τ).map φ) = 0))).toRingHom ≫
              specMap (MvPowerSeries.map φ)) ≫ I_1 :=
          (Category.assoc _ _ _).symm
        rw [hstep1, hstep2, ← Spec.map_comp, ← Spec.map_comp]
        refine congrArg (· ≫ I_1) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subg,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply]
        exact MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hg0) F
      rw [hcp_comm, ← Category.assoc, ← Spec.map_comp]
      refine congrArg (· ≫ I_1Cp) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
      simp only [coordinatePullback, seriesToCp, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.substAlgHom_apply]
      rw [MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun τ ↦ by simp [hg0 τ])),
        MvPowerSeries.subst_comp_subst_apply
          (MvPowerSeries.hasSubst_of_constantCoeff_zero fun τ ↦ by simp [hg0 τ])
          (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0)]
      rfl
    have h_way2 : specMap (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))) ≫ (x₁ ≫ (D.piM • 𝟙 A).left) =
        specMap (coordinatePullback Z₁ hZ₁0) ≫ I_1Cp := by
      rw [hx₁_piM, ← Category.assoc, ← Spec.map_comp]
      have hmap_res : (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))).comp
          (MvPowerSeries.rescale multC) =
          (MvPowerSeries.rescale (oneCopyLevelMultiplier D p)).comp
            (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))) := by
        ext F α
        simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, oneCopyLevelMultiplier, multC]
      change Spec.map (CommRingCat.ofHom ((MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))).comp
        (MvPowerSeries.rescale multC))) ≫ x₁ = _
      rw [hmap_res, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, h_cmp_1,
        ← Category.assoc, ← Spec.map_comp]
      refine congrArg (· ≫ I_1Cp) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
      simp only [coordinatePullback, seriesToCp, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.substAlgHom_apply]
      exact New.Raynaud.rescale_subst_eq (oneCopyLevelMultiplier D p)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0) (F.map (valRingCp p).subtype)
    have h_eq := h_way1.symm.trans h_way2
    have hH_eq (τ : D.Φ) :
        ((H_ch τ).map (ιₚ.comp embValRing.subtype)).subst (fun σ ↦ (g_p σ).subst X_p) =
          ((H_ch τ).map (ιₚ.comp embValRing.subtype)).subst Z₁ := by
      have hread := congrArg (PointFn.ofSection (z_et τ) _) h_eq
      rw [PointFn.isRegularOn_ofSection (z_et τ) _ I_1Cp hI_1Cp_V,
        PointFn.isRegularOn_ofSection (z_et τ) _ I_1Cp hI_1Cp_V, hI_1Cp_coords τ] at hread
      change coordinatePullback (fun σ ↦ (g_p σ).subst X_p)
          (fun σ ↦ MvPowerSeries.constantCoeff_subst_eq_zero
            (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0) hX_p0 (hg_p0 σ))
          (MvPowerSeries.C (φ (c₀ τ)) + (H_ch τ).map φ) =
        coordinatePullback Z₁ hZ₁0 (MvPowerSeries.C (φ (c₀ τ)) + (H_ch τ).map φ) at hread
      rw [map_add, map_add, coordinatePullback_C, coordinatePullback_C] at hread
      have hcancel := add_left_cancel hread
      simp only [coordinatePullback, seriesToCp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.comp_apply, MvPowerSeries.substAlgHom_apply, MvPowerSeries.map_map] at hcancel
      exact hcancel
    intro τ
    have hinv_map : ((H_inv τ).map (ιₚ.comp embValRing.subtype)).subst
        (fun σ ↦ (H_ch σ).map (ιₚ.comp embValRing.subtype)) = MvPowerSeries.X τ := by
      rw [← MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hH_ch0),
        hH_left τ, MvPowerSeries.map_X]
    have hsub1 := congrArg (fun f : D.Φ → MvPowerSeries D.Φ ℂ_[p] ↦
      ((H_inv τ).map (ιₚ.comp embValRing.subtype)).subst f) (funext hH_eq)
    have hsub_gX : MvPowerSeries.HasSubst (fun σ ↦ (g_p σ).subst X_p) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun σ ↦
        MvPowerSeries.constantCoeff_subst_eq_zero
          (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0) hX_p0 (hg_p0 σ)
    have hsub_Z₁ : MvPowerSeries.HasSubst Z₁ :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero hZ₁0
    rw [← MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun σ ↦ by simp [hH_ch0 σ]) hsub_gX,
      ← MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun σ ↦ by simp [hH_ch0 σ]) hsub_Z₁,
      hinv_map, MvPowerSeries.subst_X hsub_gX, MvPowerSeries.subst_X hsub_Z₁] at hsub1
    exact hsub1
  -- Step 4: `IsUnit (jacobianMatrix g).det` in `O = embValRing p`, hence `g_inv` over `O`.
  have hg_det : IsUnit (jacobianMatrix g).det := by
    apply isUnit_embValRing_of_norm_eq_one
    have hmat : jacobianMatrix g_p * jacobianMatrix X_p =
        jacobianMatrix X_p * Matrix.diagonal (oneCopyLevelMultiplier D p) := by
      rw [← jacobianMatrix_subst hX_p0, funext h_g_Xp]
      exact jacobianMatrix_rescale X_p (oneCopyLevelMultiplier D p)
    have hdet_eq : (jacobianMatrix g_p).det * (jacobianMatrix X_p).det =
        (jacobianMatrix X_p).det * ∏ τ : D.Φ, oneCopyLevelMultiplier D p τ := by
      have hd := congrArg Matrix.det hmat
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hd
      exact hd
    have hXp_det_ne : (jacobianMatrix X_p).det ≠ 0 := by
      have h1 : (jacobianMatrix X_p).det = (ιₚ.comp TM.K.val.toRingHom) (jacobianMatrix TM.X).det := by
        rw [jacobianMatrix_map]
        exact (RingHom.map_det (ιₚ.comp TM.K.val.toRingHom) (jacobianMatrix TM.X)).symm
      rw [h1]
      exact (TM.hX_lin.map (ιₚ.comp TM.K.val.toRingHom)).ne_zero
    have hg_det_cp : ιₚ (jacobianMatrix g).det.1 = ∏ τ : D.Φ, oneCopyLevelMultiplier D p τ := by
      have h1 : (jacobianMatrix g_p).det = ιₚ (jacobianMatrix g).det.1 := by
        rw [jacobianMatrix_map]
        exact (RingHom.map_det (ιₚ.comp embValRing.subtype) (jacobianMatrix g)).symm
      rw [← h1]
      exact mul_right_cancel₀ hXp_det_ne (hdet_eq.trans (mul_comm _ _))
    rw [hg_det_cp, norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ norm_iota_phi_star_piMBar_eq_one_of_not_dvd D hp τ
  obtain ⟨g_inv, hg_inv0, hg_right, hg_left⟩ := exists_formalInverse_of_isUnit_det_jacobian hg0 hg_det
  -- Step 5: Build `I_D`, `I_DCp`, `tower`, and verify all properties!
  let subgInv : MvPowerSeries D.Φ O →+* MvPowerSeries D.Φ O :=
    (MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0)).toRingHom
  let I_D : Spec (CommRingCat.of (MvPowerSeries D.Φ O)) ⟶ A.left := specMap subgInv ≫ I_1
  have hI_D_f : I_D ≫ A.hom = specMap (MvPowerSeries.C (σ := D.Φ) (R := O)) := by
    rw [Category.assoc, hI_1_f, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subgInv,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply]
    exact MvPowerSeries.subst_C r
  have hI_D_V : LandsIn I_D V_et := hI_1_V.comp _
  have hI_D_const : specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := O)) ≫ I_D =
      (0 : 𝟙_ _ ⟶ A).left := by
    rw [← Category.assoc, ← Spec.map_comp, ← hI_1_const]
    refine congrArg (· ≫ I_1) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, subgInv,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply]
    exact constantCoeff_subst_centered hg_inv0 F
  have hI_D_coords (τ : D.Φ) :
      PointFn.ofSection (z_et τ) _ I_D = MvPowerSeries.C (c₀ τ) + (H_ch τ).subst g_inv := by
    rw [PointFn.isRegularOn_ofSection (z_et τ) _ I_1 hI_1_V, hI_1_coords τ]
    simp only [CommRingCat.hom_ofHom, subgInv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0),
      MvPowerSeries.subst_C]
  let I_DCp : Spec (CommRingCat.of (MvPowerSeries D.Φ (valRingCp p))) ⟶ A.left :=
    specMap (MvPowerSeries.map φ) ≫ I_D
  let tower (e : ℕ) : Over.mk (specMap (algebraMap O (JetRing D.Φ O e))) ⟶ A :=
    Over.homMk (specMap (seriesOnJet e) ≫ I_D) (by
      rw [Category.assoc, hI_D_f, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
      exact seriesOnJet_C e r)
  have hstep (e : ℕ) :
      specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars D.Φ O) (e + 1)) ≫
        (tower (e + 1)).left = (tower e).left := by
    change specMap _ ≫ specMap (seriesOnJet (e + 1)) ≫ I_D = specMap (seriesOnJet e) ≫ I_D
    rw [← Category.assoc (specMap _), ← Spec.map_comp]
    refine congrArg (· ≫ I_D) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    exact seriesOnJet_factorPowSucc e F
  have hspec (n : ℕ) :
      specMap (seriesOnJet n) ≫ I_DCp = specMap (changeBase φ n) ≫ (tower n).left := by
    have h1 : specMap (seriesOnJet n) ≫ I_DCp =
        (specMap (seriesOnJet n) ≫ specMap (MvPowerSeries.map φ)) ≫ I_D :=
      (Category.assoc _ _ _).symm
    have h2 : specMap (changeBase φ n) ≫ (tower n).left =
        (specMap (changeBase φ n) ≫ specMap (seriesOnJet n)) ≫ I_D :=
      (Category.assoc _ _ _).symm
    rw [h1, h2, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ I_D) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    exact seriesOnJet_map φ n F
  have h0_fib : (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₀).left ≫ j₀ =
      specMap (residue O) ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left := by
    have hbc := isGroupBaseChange_fibreToPlace (E := D.E) TM.K.val.toRingHom host p
    have h1 := hbc.pullSection_comp (0 : 𝟙_ _ ⟶ A)
    simpa only [map_zero, Over.homMk_left] using h1
  have horigin : specMap (augment D.Φ κ 0) ≫ (quotientJetTower j₀ sq (𝟙 A₀) tower 0).left =
      (0 : 𝟙_ _ ⟶ A₀).left := by
    apply sq.hom_ext
    · rw [Category.assoc]
      have h1 : (quotientJetTower j₀ sq (𝟙 A₀) tower 0).left ≫ j₀ =
          specMap (changeBase (residue O) 0) ≫ (tower 0).left := by
        change ((specialFiberJetPoint (tower 0) j₀ sq).left ≫ 𝟙 A₀.left) ≫ j₀ = _
        rw [Category.comp_id]
        exact specialFiberJetPoint_comp (tower 0) j₀ sq
      rw [h1, h0_fib, ← hI_D_const]
      change specMap (augment D.Φ κ 0) ≫ specMap (changeBase (residue O) 0) ≫
          specMap (seriesOnJet 0) ≫ I_D =
        specMap (residue O) ≫ specMap (MvPowerSeries.constantCoeff (σ := D.Φ) (R := O)) ≫ I_D
      rw [← Category.assoc (specMap (changeBase (residue O) 0)),
        ← Category.assoc (specMap (augment D.Φ κ 0)),
        ← Category.assoc (specMap (residue O)),
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg (· ≫ I_D) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
      change augment D.Φ κ 0 (changeBase (residue O) 0 (seriesOnJet 0 F)) =
        residue O (MvPowerSeries.constantCoeff F)
      rw [← seriesOnJet_map, augment_zero_comp_seriesOnJet, MvPowerSeries.constantCoeff_map]
    · rw [Category.assoc, Over.w (quotientJetTower j₀ sq (𝟙 A₀) tower 0),
        Over.w (0 : 𝟙_ _ ⟶ A₀)]
      change specMap (augment D.Φ κ 0) ≫ specMap (algebraMap κ (JetRing D.Φ κ 0)) =
        𝟙 (Spec (CommRingCat.of κ))
      rw [specMap, specMap, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom ((augment D.Φ κ 0).comp (algebraMap κ (JetRing D.Φ κ 0)))) =
        𝟙 (Spec (CommRingCat.of κ))
      rw [show (augment D.Φ κ 0).comp (algebraMap κ (JetRing D.Φ κ 0)) = RingHom.id κ from
        RingHom.ext fun a ↦ by change MvPolynomial.constantCoeff (MvPolynomial.C a) = a; simp]
      exact Spec.map_id _
  have hmono1 : Mono (quotientJetTower j₀ sq (𝟙 A₀) tower 1).left := by
    have hK0 (τ : D.Φ) : MvPowerSeries.constantCoeff ((H_ch τ).subst g_inv) = 0 :=
      MvPowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0) hg_inv0 (hH_ch0 τ)
    have hK_det : IsUnit (jacobianMatrix (fun τ ↦ (H_ch τ).subst g_inv)).det := by
      rw [jacobianMatrix_subst hg_inv0, Matrix.det_mul]
      have hg_inv_det : IsUnit (jacobianMatrix g_inv).det := by
        have hprod : jacobianMatrix g * jacobianMatrix g_inv = 1 := by
          rw [← jacobianMatrix_subst hg_inv0, funext hg_right, jacobianMatrix_X]
        exact IsUnit.of_mul_eq_one (jacobianMatrix g).det
          (by rw [mul_comm, ← Matrix.det_mul, hprod, Matrix.det_one])
      exact hH_ch_det.mul hg_inv_det
    exact mono_firstJet_of_etaleFormalPoint j₀ sq hV z_et I_D hI_D_f hI_D_V c₀
      (fun τ ↦ (H_ch τ).subst g_inv) hK0 hK_det hI_D_coords
  -- Step 6: Compare `x₁` and `I_DCp` via `Z₁ = oneCopyLevelCoords`.
  have h_cmp_D : specMap (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))) ≫ x₁ =
      specMap (coordinatePullback Z₁ hZ₁0) ≫ I_DCp := by
    have hginv_Z₁ (τ : D.Φ) : ((g_inv τ).map (ιₚ.comp embValRing.subtype)).subst Z₁ = X_p τ := by
      have h1 : ((g_inv τ).map (ιₚ.comp embValRing.subtype)).subst
          (fun σ ↦ (g_p σ).subst X_p) = X_p τ := by
        rw [← MvPowerSeries.subst_comp_subst_apply
            (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_p0)
            (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0),
          ← MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hg0),
          hg_left τ, MvPowerSeries.map_X,
          MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0)]
      simpa only [h_g_Xp] using h1
    rw [h_cmp_1]
    have h_lhs : specMap (coordinatePullback X_p hX_p0) ≫ I_1Cp =
        (specMap (coordinatePullback X_p hX_p0) ≫ specMap (MvPowerSeries.map φ)) ≫ I_1 :=
      (Category.assoc _ _ _).symm
    have h_rhs : specMap (coordinatePullback Z₁ hZ₁0) ≫ I_DCp =
        ((specMap (coordinatePullback Z₁ hZ₁0) ≫ specMap (MvPowerSeries.map φ)) ≫
          specMap subgInv) ≫ I_1 := by
      change specMap (coordinatePullback Z₁ hZ₁0) ≫ specMap (MvPowerSeries.map φ) ≫
        specMap subgInv ≫ I_1 = _
      rw [← Category.assoc (specMap (MvPowerSeries.map φ)),
        ← Category.assoc (specMap (coordinatePullback Z₁ hZ₁0)),
        ← Category.assoc (specMap (coordinatePullback Z₁ hZ₁0))]
    rw [h_lhs, h_rhs, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    refine congrArg (· ≫ I_1) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun F ↦ ?_)))
    simp only [coordinatePullback, seriesToCp, subgInv, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPowerSeries.substAlgHom_apply]
    rw [MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hg_inv0),
      MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero fun σ ↦ by simp [hg_inv0 σ]),
      MvPowerSeries.subst_comp_subst_apply
        (MvPowerSeries.hasSubst_of_constantCoeff_zero fun σ ↦ by simp [hg_inv0 σ])
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hZ₁0)]
    congr 1
    funext τ
    rw [MvPowerSeries.map_map]
    exact (hginv_Z₁ τ).symm
  -- Step 7: Pick `i : I` containing the special-fibre origin, discharging all `LandsIn` & `atZero`.
  obtain ⟨i, hi₀⟩ := L.exists_landsIn ((0 : 𝟙_ _ ⟶ A₀).left ≫ j₀)
  have hi_0A : LandsIn (0 : 𝟙_ _ ⟶ A).left (L.opens i) :=
    landsIn_of_isLocalHom (ψ := residue O) (h0_fib ▸ hi₀)
  have hi_I_D : LandsIn I_D (L.opens i) := landsIn_of_constantCoeff (hI_D_const.symm ▸ hi_0A)
  have hi_atLevel : LandsIn (tower 0).left (L.opens i) := hi_I_D.comp _
  have hi_intOpen : LandsIn I_DCp (L.opens i) := hi_I_D.comp _
  have hi_atGen0 : LandsIn (atGeneric unif.expMap 0) (L.opens i) := by
    rw [atGeneric_expMap_zero]; exact hi_0A.comp _
  have hatZero : θ 0 i ≠ 0 := (((theta.hasFieldCoords 0).landsIn_iff_isUnit i).1 hi_atGen0).ne_zero
  have hi_cpxOpen : LandsIn x₁ (L.opens i) :=
    (hx₁ (by change LandsIn (liftExp (TM.s_upper * 0)) _; rw [hlift0]; exact hi_atGen0)).1
  have hj_atQuot : LandsIn (quotientJetTower j₀ sq (𝟙 A₀) tower 0).left (M.opens j) :=
    (isSqZeroExt_augment_zero D.Φ κ).landsIn_of_comp (horigin.symm ▸ hj₀)
  -- Step 8: Build `point`, `F`, `readsFrame`, `u_fr`, and `frame`!
  let pt : MarkedSectionPoints liftExp TM.s_upper hZ₁0 :=
    { complexPoint := x₁
      reads := hx₁.readsMarkedGerms TM.s_upper
      integralPoint := I_DCp
      compare := h_cmp_D }
  -- Construct `F` with `readsFrame`.
  let mulS : (D.Φ → ℂ) →L[ℂ] (D.Φ × Unit × Unit → ℂ) :=
    ContinuousLinearMap.pi fun x ↦
      TM.s_upper x.1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : D.Φ ↦ ℂ) x.1
  have hθ_an : AnalyticAt ℂ (fun v : D.Φ → ℂ ↦ θ (mulS v) i) 0 :=
    (analyticAt_of_eventually_differentiableAt (.of_forall (theta.mem_thetaSpace i).1)).comp_of_eq
      (mulS.analyticAt 0) (map_zero mulS)
  obtain ⟨F, hF_raw⟩ := exists_lineTaylor hθ_an
  have hF_reads (v : D.Φ → ℂ) : alongLine v F = taylorAtZero
      (fun c : ℂ ↦ θ (c • fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * v x.1) i) :=
    (hF_raw v).trans (congrArg taylorAtZero (funext fun c ↦ congrArg (fun z ↦ θ z i) (funext fun x ↦ by
      change TM.s_upper x.1 * (c * v x.1) = c * (TM.s_upper x.1 * v x.1); ring)))
  -- Check `0_A₀ ≫ j₀ ≫ π_cm` lands in `host.line.opens j`, so `w (i, j) _ I_DCp` is a unit!
  have h0_piM_j : LandsIn ((0 : 𝟙_ _ ⟶ A).left ≫ π_cm) (host.line.opens j) := by
    have h1 : specMap (residue O) ≫ ((0 : 𝟙_ _ ⟶ A).left ≫ π_cm) =
        (0 : 𝟙_ _ ⟶ A₀).left ≫ fibreMap TM.K.val.toRingHom host p := by
      rw [← Category.assoc, ← h0_fib, Category.assoc]
      change (0 : 𝟙_ _ ⟶ A₀).left ≫ j₀ ≫ (D.piM • 𝟙 A).left ≫ π_int = _
      have hbc := isGroupBaseChange_fibreToPlace (E := D.E) TM.K.val.toRingHom host p
      have hcomm : j₀ ≫ (D.piM • 𝟙 A).left = (D.piM • 𝟙 A₀).left ≫ j₀ :=
        (hbc.smul_id_comp D.piM).symm
      rw [← Category.assoc, ← Category.assoc]
      have h0A0 : (0 : 𝟙_ _ ⟶ A₀).left ≫ (D.piM • 𝟙 A₀).left = (0 : 𝟙_ _ ⟶ A₀).left :=
        congrArg CommaMorphism.left (show (0 : 𝟙_ _ ⟶ A₀) ≫ (D.piM • 𝟙 A₀) = 0 by
          rw [ModuleObj.comp_smul, Category.comp_id, smul_zero])
      rw [Category.assoc (0 : 𝟙_ _ ⟶ A₀).left j₀ _, hcomm, ← Category.assoc, h0A0,
        Category.assoc]
      exact congrArg ((0 : 𝟙_ _ ⟶ A₀).left ≫ ·) (pullback.lift_fst _ _ _)
    exact landsIn_of_isLocalHom (ψ := residue O) (h1.symm ▸ hj₀)
  have hI_D_piM_j : LandsIn (I_D ≫ π_cm) (host.line.opens j) :=
    landsIn_of_constantCoeff (by rw [← Category.assoc, hI_D_const]; exact h0_piM_j)
  have hI_DCp_ij : LandsIn I_DCp ((L.mul (host.line.pull π_cm).inv).opens (i, j)) :=
    landsIn_inf.2 ⟨hi_intOpen, landsIn_preimage.2 (by
      change LandsIn (specMap (MvPowerSeries.map φ) ≫ I_D ≫ π_cm) _
      exact hI_D_piM_j.comp _)⟩
  have h0_ij : LandsIn (atGeneric unif.expMap 0) ((L.mul (host.line.pull π_cm).inv).opens (i, j)) :=
    landsIn_inf.2 ⟨hi_atGen0, landsIn_preimage.2 (by
      rw [atGeneric_expMap_zero, Category.assoc]; exact h0_piM_j.comp _)⟩
  have hx₁_ij : LandsIn x₁ ((L.mul (host.line.pull π_cm).inv).opens (i, j)) :=
    (hx₁ (by change LandsIn (liftExp (TM.s_upper * 0)) _; rw [hlift0]; exact h0_ij)).1
  have hF_mul_w : F * w (i, j) _ x₁ = F₁.rescale multC := by
    apply mvPowerSeries_eq_of_forall_line
    intro v
    let path (c : ℂ) : D.Φ × Unit × Unit → ℂ := c • fun x ↦ TM.s_upper x.1 * v x.1
    have hp_an : AnalyticAt ℂ path 0 := by dsimp [path]; fun_prop
    have hθ_c : AnalyticAt ℂ (fun c ↦ θ (path c) i) 0 :=
      ((differentiable_of_mem_thetaSpace (theta.mem_thetaSpace i)).comp
        (show Differentiable ℂ path by dsimp [path]; fun_prop)).analyticAt 0
    have hw_c : AnalyticAt ℂ (fun c ↦ w (i, j) _ (atGeneric unif.expMap (path c))) 0 :=
      ((unif.holomorphicAt 0 (hw.1.1 (i, j)) h0_ij).2).comp_of_eq hp_an (by simp [path])
    change alongLine v (F * w (i, j) _ x₁) = alongLine v (F₁.rescale multC)
    rw [map_mul, hF_reads v,
      hx₁.readsMarkedGerms TM.s_upper (w (i, j)) (hw.1.1 (i, j)) h0_ij hx₁_ij v,
      alongLine_rescale, hF₁_reads (multC * v)]
    change taylorAtZero (fun c ↦ θ (path c) i) *
        taylorAtZero (fun c ↦ w (i, j) _ (atGeneric unif.expMap (path c))) = _
    rw [← taylorAtZero_mul hθ_c hw_c]
    apply taylorAtZero_eq_of_germ
    have hnear_j : ∀ᶠ c in nhds (0 : ℂ),
        LandsIn (chart.point (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E (path c))))
          (host.line.opens j) := by
      have hopen : ∀ᶠ c in nhds (0 : ℂ),
          LandsIn (atGeneric unif.expMap (path c)) ((L.mul (host.line.pull π_cm).inv).opens (i, j)) :=
        (hp_an.continuousAt.tendsto.mono_right (by simp [path])).eventually
          (unif.holomorphicAt 0 (hw.1.1 (i, j)) h0_ij).1
      filter_upwards [hopen] with c hc
      rw [← h_pt_cm (path c)]
      exact landsIn_preimage.1 (landsIn_inf.1 hc).2
    filter_upwards [hθ_c.continuousAt.eventually_ne (by simpa [path] using hatZero), hnear_j]
      with c hc_ne hc_j
    rw [hreads (path c) i j hc_ne hc_j]
    congr 1
    ext ⟨τ, ⟨⟩⟩
    change Φ τ (D.piM : D.E) * (c * (TM.s_upper τ * v τ)) =
      c * (TM.s_upper τ * (multC τ * v τ))
    rw [hmultC_eq]; ring
  let u_w : (MvPowerSeries D.Φ (valRingCp p))ˣ := (hw.2 (i, j) _ I_DCp hI_DCp_ij).unit
  have hw_x₁_map : (w (i, j) _ x₁).map ιₚ =
      ((u_w : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁ := by
    have h1 := (hw.1.1 (i, j) (CommRingCat.ofHom (MvPowerSeries.map (σ := D.Φ) ιₚ)) x₁ hx₁_ij).symm
    have h2 := hw.1.1 (i, j) (CommRingCat.ofHom (coordinatePullback Z₁ hZ₁0)) I_DCp hI_DCp_ij
    have h3 : w (i, j) (CommRingCat.of (MvPowerSeries D.Φ ℂ_[p]))
        (specMap (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))) ≫ x₁) =
        w (i, j) (CommRingCat.of (MvPowerSeries D.Φ ℂ_[p]))
          (specMap (coordinatePullback Z₁ hZ₁0) ≫ I_DCp) := by
      rw [h_cmp_D]
    have h4 := h1.trans (h3.trans h2)
    simp only [CommRingCat.hom_ofHom, coordinatePullback, seriesToCp, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.substAlgHom_apply] at h4
    exact h4
  have hF_frame : F.map ιₚ = oneCopyLevelFrame (D := D) TM p *
      (((u₁ * u_w⁻¹ : (MvPowerSeries D.Φ (valRingCp p))ˣ) :
        MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁ := by
    have hmap := congrArg (MvPowerSeries.map (σ := D.Φ) (ιₚ (p := p))) hF_mul_w
    rw [map_mul, hw_x₁_map] at hmap
    have hrhs : (F₁.rescale multC).map (ιₚ (p := p)) =
        oneCopyLevelFrame (D := D) TM p *
          ((u₁ : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁ := by
      have hcomm : (F₁.rescale multC).map (ιₚ (p := p)) =
          (F₁.map ιₚ).rescale (oneCopyLevelMultiplier D p) := by
        ext α
        simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, oneCopyLevelMultiplier, multC]
      rw [hcomm, hF₁_frame, map_mul]
      congr 1
      exact New.Raynaud.rescale_subst_eq (oneCopyLevelMultiplier D p)
        (MvPowerSeries.hasSubst_of_constantCoeff_zero hX_p0) _
    rw [hrhs] at hmap
    have hsub := MvPowerSeries.hasSubst_of_constantCoeff_zero hZ₁0
    have hcancel :
        (((u_w : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁) *
        (((u_w⁻¹ : (MvPowerSeries D.Φ (valRingCp p))ˣ) : MvPowerSeries D.Φ (valRingCp p)).map
          (algebraMap (valRingCp p) ℂ_[p])).subst Z₁ = 1 := by
      rw [← MvPowerSeries.subst_mul hsub, ← map_mul, Units.mul_inv, map_one,
        ← map_one MvPowerSeries.C, MvPowerSeries.subst_C, map_one]
    calc F.map ιₚ
        = F.map ιₚ * 1 := (mul_one _).symm
      _ = F.map ιₚ *
            ((((u_w : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁) *
             (((u_w⁻¹ : (MvPowerSeries D.Φ (valRingCp p))ˣ) : MvPowerSeries D.Φ (valRingCp p)).map
               (algebraMap (valRingCp p) ℂ_[p])).subst Z₁) := by rw [hcancel]
      _ = (F.map ιₚ * (((u_w : MvPowerSeries D.Φ (valRingCp p)).map
            (algebraMap (valRingCp p) ℂ_[p])).subst Z₁)) * _ := (mul_assoc _ _ _).symm
      _ = oneCopyLevelFrame (D := D) TM p *
            (((u₁ : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁ *
             (((u_w⁻¹ : (MvPowerSeries D.Φ (valRingCp p))ˣ) : MvPowerSeries D.Φ (valRingCp p)).map
               (algebraMap (valRingCp p) ℂ_[p])).subst Z₁) := by rw [hmap, mul_assoc]
      _ = oneCopyLevelFrame (D := D) TM p *
            (((u₁ * u_w⁻¹ : (MvPowerSeries D.Φ (valRingCp p))ˣ) :
              MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst Z₁ := by
          rw [← MvPowerSeries.subst_mul hsub, ← map_mul]; rfl
  exact ⟨i, tower, hstep, hi_atLevel, hj_atQuot, horigin, hmono1, hatZero,
    pt, hi_cpxOpen, hi_intOpen, hspec, F, u₁ * u_w⁻¹, hF_reads, hF_frame⟩

/-! ### 6D. Complete End-to-End Constructor of `OneCopyOffLevelCMTameData` & `FixedMarginalFiniteJetImageOffLevel` -/

/-- **Complete single-copy off-level `OneCopyOffLevelCMTameData` constructor on the shared
`PrincipalThetaModel` (`ERH.main_of_thetaModel_cubicalSections`, ledger `C/END-26`):**
eliminates ALL 12-copy schemes, ALL `weight`/`basis`/`reduction`/`lifts`, ALL `vacuum`/`base`/
`vacuum_red_ne_zero`, ALL `TheoremOfTheCube`, ALL `SignedProductFrame`, ALL `ThetaModelSection`,
ALL `D`-dependent uniformisation/theta/point/tower/frame data, and `cube` jet-surjectivity —
constructing `Nonempty (OneCopyOffLevelCMTameData (TM D.towerExp) l 𝔪 p)` directly from:
1. the shared flagship `(D_mod, par, u, lat, powers, hvac)` + CM action & trace-one polarization
   class `c` (`cube_c_fib`, `adj_trace`, `adj_cm`, `hD_graph`),
2. ONE `D`-independent degree-1 affine étale chart `(V_et, z_et, H_ch)` and frame comparison
   `(j, F₁, u₁)` at `0` on `placeModel ... p`, plus a projective embedding `V₃` of `3 • M` on `A₀`,
3. an integral linear system `L` representing `D.M • L₁` with special-fibre Riemann–Roch
   `Module.finrank κ H⁰(A₀, L₀) ≤ D.M ^ |D.Φ|`! -/
theorem OneCopyOffLevelCMTameData.exists_of_principalModel_etaleChart {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {𝔪 : Modulus D.E}
    (h𝔪 : 𝔪.ideal = .span {D.piM})
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : ¬p ∣ D.M)
    (D_mod : PrincipalThetaModel TM.K)
    (par : D_mod.line.picClass.ParallelogramLaw)
    [ModuleObj (𝓞 D.E) D_mod.group]
    (u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace D.E × Unit → ℂ))
    (lat : u.lattice = realLattice D.E Unit)
    (u_cm : ∀ (b : 𝓞 D.E) z, u.expMap (cmActionFock D.E Unit b z) = b • u.expMap z)
    (powers : HasMarkedThetaPowers (E := D.E) D_mod u)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).sectionFunction
        D_mod.section = TM.F_vac)
    -- Trace-one graph polarization on `D_mod.group` (stage-only, complex-fibre CubeLaw):
    (c : Pic D_mod.group.left)
    (cube_c_fib : Pic.CubeLaw (A := (Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (c.pull ((Over.mapPullbackAdj (complexBase TM.K.val.toRingHom)).counit.app D_mod.group).left))
    (adj_trace : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (x y : T ⟶ D_mod.group),
      c.pairing (traceOneStarInt D.E • x) y = c.pairing x ((1 - traceOneStarInt D.E) • y))
    (adj_cm : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (b : 𝓞 D.E) (x y : T ⟶ D_mod.group),
      c.pairing x (b • y) = c.pairing (star b • x) y)
    (hD_graph : D_mod.line.picClass = traceOneGraphClass (E := D.E) c)
    -- `D`-independent degree-1 étale chart & frame comparison at `0` on `placeModel ... p`:
    (V_et : (placeModel TM.K.val.toRingHom (D_mod.model par) p).left.Opens)
    (hV : IsAffineOpen V_et)
    (z_et : D.Φ → Γ((placeModel TM.K.val.toRingHom (D_mod.model par) p).left, V_et))
    (hz_et : IsEtaleChart (placeModel TM.K.val.toRingHom (D_mod.model par) p).hom V_et z_et)
    (h₀_V : LandsIn (0 : 𝟙_ _ ⟶ placeModel TM.K.val.toRingHom (D_mod.model par) p).left V_et)
    (H_ch : D.Φ → MvPowerSeries D.Φ (embValRing (p := p)))
    (hH_ch0 : ∀ τ, MvPowerSeries.constantCoeff (H_ch τ) = 0)
    (hH_ch_det : IsUnit (jacobianMatrix H_ch).det)
    (hH_match :
      let : ModuleObj (𝓞 D.E) (D_mod.model par).group := ‹ModuleObj (𝓞 D.E) D_mod.group›
      ∀ x₁ : Spec (CommRingCat.of (MvPowerSeries D.Φ ℂ)) ⟶
        (placeModel TM.K.val.toRingHom (D_mod.model par) p).left,
      IsTaylorPoint (fun v : D.Φ → ℂ ↦
        atGeneric (placeUniformisation (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u).expMap
          (fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * v x.1)) x₁ →
      ∀ τ : D.Φ,
        chartParam z_et ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun r ↦ r.2) x₁ τ =
          ((H_ch τ).map (ιₚ.comp embValRing.subtype)).subst
            (fun σ ↦ (TM.X σ).map (ιₚ.comp TM.K.val.toRingHom)))
    (j : (D_mod.model par).chart)
    (hj₀ : LandsIn (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
      (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).opens j))
    (F₁ : MvPowerSeries D.Φ ℂ)
    (hF₁_reads : ∀ v : D.Φ → ℂ, alongLine v F₁ = taylorAtZero
      (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
          (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).basis
          (c • fun x : D.Φ × Unit ↦ TM.s_upper x.1 * v x.1) j))
    (u₁ : (MvPowerSeries D.Φ (valRingCp p))ˣ)
    (hF₁_frame : F₁.map ιₚ =
      (TM.U.map (ιₚ.comp TM.K.val.toRingHom)) *
        ((u₁ : MvPowerSeries D.Φ (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (ιₚ.comp TM.K.val.toRingHom)))
    -- `D`-independent Lefschetz projective embedding of `3 • M` on the special fibre `A₀`:
    {J₃ : Type} (V₃ : LineBundle (specialFibre TM.K.val.toRingHom (D_mod.model par) p).left J₃)
    (hV₃_class :
      (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).pow 3).picClass =
        V₃.picClass)
    (hV₃_emb : V₃.IsProjEmbedding (specialFibre TM.K.val.toRingHom (D_mod.model par) p).hom)
    -- Level-`D.M` linear system + special-fibre Riemann–Roch bound:
    {I : Type} (L : LineBundle (placeModel TM.K.val.toRingHom (D_mod.model par) p).left I)
    (hL_lin : L.IsLinearSystem)
    (hL_class : L.picClass = (placeLine TM.K.val.toRingHom (D_mod.model par) p D.M).picClass)
    [finiteH0 : Module.Finite (ResidueField (embValRing (p := p)))
      ((L.pull (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)).H0
        (ResidueField (embValRing (p := p))))]
    (hdim_RR : Module.finrank (ResidueField (embValRing (p := p)))
      ((L.pull (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)).H0
        (ResidueField (embValRing (p := p)))) ≤ D.M ^ Fintype.card D.Φ) :
    Nonempty (OneCopyOffLevelCMTameData TM l 𝔪 p) := by
  let : ModuleObj (𝓞 D.E) (D_mod.model par).group := ‹ModuleObj (𝓞 D.E) D_mod.group›
  obtain ⟨hpull, hadj⟩ := placeLine_pull_piM_and_hadj_of_principalGraph (TM := TM) D_mod par c
    cube_c_fib adj_trace adj_cm hD_graph p hL_class
  obtain ⟨χ, θ, theta, w, hfin, hw, hreads, vac, hbase, hvac_red⟩ :=
    exists_signedThetaCoords_and_primitive_vacuum (TM := TM) D_mod par u lat u_cm powers hvac p
      hL_lin hL_class hpull
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp)
    (σ := TM.K.val.toRingHom) (M := D_mod.model par) u lat D_mod.isSection
    (powers.signedDivisor lat par)
  have h_pt_cm_host (z : D.Φ × Unit × Unit → ℂ) :
      atGeneric (placeUniformisation (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u).expMap z ≫
          ((D.piM • 𝟙 (placeModel TM.K.val.toRingHom (D_mod.model par) p)).left ≫
            pullback.fst (D_mod.model par).group.hom (integralBase TM.K.val.toRingHom p)) =
        chart.point (cmActionFock D.E Unit D.piM (oneCopyFockEquiv D.E z)) := by
    let O := ↥(embValRing (p := p))
    let A := placeModel TM.K.val.toRingHom (D_mod.model par) p
    let unif := placeUniformisation (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u
    have hcm := placeUniformisation_equivariant (E := D.E) TM.K.val.toRingHom (D_mod.model par) p
      u u_cm D.piM z
    have h2 : toUnit (Over.mk (ValuativeArc.genericPt (O := O))) ≫
          (unif.expMap z ≫ (D.piM • 𝟙 A)) =
        toUnit (Over.mk (ValuativeArc.genericPt (O := O))) ≫
          unif.expMap (cmActionFock D.E (Unit × Unit) D.piM z) := by
      rw [ModuleObj.comp_smul, Category.comp_id, ← hcm]
    have hfst := atGeneric_placeUniformisation_fst (E := D.E) TM.K.val.toRingHom (D_mod.model par) p
      u (cmActionFock D.E (Unit × Unit) D.piM z)
    rw [oneCopyFockEquiv_cmActionFock] at hfst
    exact (Category.assoc _ _ _).trans
      ((congrArg (· ≫ pullback.fst (D_mod.model par).group.hom (integralBase TM.K.val.toRingHom p))
        (congrArg CommaMorphism.left h2)).trans hfst)
  obtain ⟨i, tower, hstep, hi_atLevel, hj_atQuot, horigin, hmono1, hatZero,
      pt, hi_cpxOpen, hi_intOpen, hspec, F, u_fr, hF_reads, hF_frame⟩ :=
    exists_offLevel_etale_chart_data_of_cubicalModel (D := D) (TM := TM) (D_mod.model par)
      chart p hp
      (placeUniformisation (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u)
      (placeUniformisation_equivariant (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u u_cm)
      h_pt_cm_host theta w hw hreads V_et hV z_et hz_et h₀_V H_ch hH_ch0 hH_ch_det
      hH_match j hj₀ F₁ hF₁_reads u₁ hF₁_frame
  have hcube :
      let A₀ := specialFibre TM.K.val.toRingHom (D_mod.model par) p
      let M : LineBundle A₀.left (D_mod.model par).chart :=
        (D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)
      Function.Surjective (sectionOnJet (M.pow 3) (fun _ ↦ j)
        (quotientJetTower (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)
          (fibreToPlace_isPullback TM.K.val.toRingHom (D_mod.model par) p) (𝟙 A₀) tower 1)) := by
    let A₀ := specialFibre TM.K.val.toRingHom (D_mod.model par) p
    let j₀ := fibreToPlace TM.K.val.toRingHom (D_mod.model par) p
    let sq := fibreToPlace_isPullback TM.K.val.toRingHom (D_mod.model par) p
    let M : LineBundle A₀.left (D_mod.model par).chart :=
      (D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)
    have hM1 : LandsIn (quotientJetTower j₀ sq (𝟙 A₀) tower 1).left ((M.pow 3).opens fun _ ↦ j) :=
      (landsIn_iInf _).2 fun _ ↦
        landsIn_jetTower (fun e ↦ (quotientJetTower j₀ sq (𝟙 A₀) tower e).left)
          (quotientJetTower_step j₀ sq (𝟙 A₀) tower hstep) (M.opens j) hj_atQuot 1
    exact sectionOnJet_surjective_of_veryAmpleClass (M.pow 3) V₃ hV₃_class hV₃_emb (fun _ ↦ j)
      (quotientJetTower j₀ sq (𝟙 A₀) tower 1) hM1
  exact ⟨{
    model := D_mod
    par := par
    I := I
    L := L
    hL_class := hL_class
    i := i
    j := j
    tower := tower
    step := hstep
    atLevel := hi_atLevel
    atQuotient := hj_atQuot
    origin := horigin
    cube := hcube
    hpull := hpull
    unif := placeUniformisation (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u
    equivariant := placeUniformisation_equivariant (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u u_cm
    adjoint := hadj
    χ := χ
    θ := θ
    lattice := placeUniformisation_lattice (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u lat
    theta := theta
    finiteChar := hfin
    atZero := hatZero
    point := pt
    complexOpen := hi_cpxOpen
    integralOpen := hi_intOpen
    specialize := hspec
    F := F
    readsFrame := hF_reads
    u := u_fr
    frame := hF_frame
    vacuum := vac
    base := hbase
    vacuum_red_ne_zero := hvac_red
    finiteH0 := finiteH0
    hdim := (card_residueRing_eq_M_pow D h𝔪).symm ▸ hdim_RR
  }⟩

/-- **`D`-independent stage-only off-level geometric data on the shared `PrincipalThetaModel`**
(depends ONLY on `(P, s, TM, D_mod, par, u, lat, powers, p)` — **ZERO** dependence on `D : Data P`,
`D.M`, `D.piM`, `l`, `hl`, or `𝔪`!):
- CM action `[ModuleObj (𝓞 (P.E s)) D_mod.group]`, equivariance `u_cm`, trace-one polarization class
  `c` (`cube_c_fib` over `Spec ℂ`, `adj_trace`, `adj_cm`, `hD_graph`),
- ONE degree-1 affine étale chart `(V_et, z_et)` at `0` on `placeModel ... p` matching `TM.X` up to
  an invertible `embValRing p`-series `H_ch`,
- ONE degree-1 frame comparison `u₁` matching `TM.U` at a chart `j` containing the special-fibre
  origin (the Taylor series `F₁` is constructed automatically via `exists_lineTaylor`),
- ONE Lefschetz projective embedding `V₃` of `3 • M` on the special fibre `A₀`. -/
structure OffLevelDegreeOnePrincipalData {s : ℕ} (TM : ERH.ThetaModel P s)
    (D_mod : PrincipalThetaModel TM.K) (par : D_mod.line.picClass.ParallelogramLaw)
    (u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D_mod u)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] where
  [cmAction : ModuleObj (𝓞 (P.E s)) D_mod.group]
  u_cm : ∀ (b : 𝓞 (P.E s)) z, u.expMap (cmActionFock (P.E s) Unit b z) = b • u.expMap z
  V_et : (placeModel TM.K.val.toRingHom (D_mod.model par) p).left.Opens
  z_et : P.Φ s → Γ((placeModel TM.K.val.toRingHom (D_mod.model par) p).left, V_et)
  hz_et : IsEtaleChart (placeModel TM.K.val.toRingHom (D_mod.model par) p).hom V_et z_et
  h₀_V : LandsIn (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
    (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p ⁻¹ᵁ V_et)
  H_ch : P.Φ s → MvPowerSeries (P.Φ s) (embValRing (p := p))
  hH_ch0 : ∀ τ, MvPowerSeries.constantCoeff (H_ch τ) = 0
  hH_ch_det : IsUnit (jacobianMatrix H_ch).det
  hH_match :
    let : ModuleObj (𝓞 (P.E s)) (D_mod.model par).group := cmAction
    ∀ x₁ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      (placeModel TM.K.val.toRingHom (D_mod.model par) p).left,
    IsTaylorPoint (fun v : P.Φ s → ℂ ↦
      atGeneric (placeUniformisation (E := P.E s) TM.K.val.toRingHom (D_mod.model par) p u).expMap
        (fun x : P.Φ s × Unit × Unit ↦ TM.s_upper x.1 * v x.1)) x₁ →
    ∀ τ : P.Φ s,
      chartParam z_et ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun r ↦ r.2) x₁ τ =
        ((H_ch τ).map (ιₚ.comp embValRing.subtype)).subst
          (fun σ ↦ (TM.X σ).map (ιₚ.comp TM.K.val.toRingHom))
  j : (D_mod.model par).chart
  hj₀ : LandsIn (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
    (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).opens j)
  u₁ : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ
  hF₁_frame : ∀ F₁ : MvPowerSeries (P.Φ s) ℂ,
    (∀ v : P.Φ s → ℂ, alongLine v F₁ = taylorAtZero
      (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
          (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).basis
          (c • fun x : P.Φ s × Unit ↦ TM.s_upper x.1 * v x.1) j)) →
    F₁.map ιₚ =
      (TM.U.map (ιₚ.comp TM.K.val.toRingHom)) *
        ((u₁ : MvPowerSeries (P.Φ s) (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (ιₚ.comp TM.K.val.toRingHom))
  J₃ : Type
  V₃ : LineBundle (specialFibre TM.K.val.toRingHom (D_mod.model par) p).left J₃
  hV₃_class :
    (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).pow 3).picClass =
      V₃.picClass
  hV₃_emb : V₃.IsProjEmbedding (specialFibre TM.K.val.toRingHom (D_mod.model par) p).hom

/-- Automatic degree-1 Taylor series `F₁` of `chart.basis (c • TM.s_upper * v) j` from `hj₀`
(abstract in `host` so `PrincipalThetaModel.model` is never unfolded). -/
private theorem exists_degreeOne_basis_taylor {s : ℕ} (TM : ERH.ThetaModel P s)
    (host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K))))
    [ModuleObj (𝓞 (P.E s)) host.group]
    (u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj host.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (chart : SignedCharts TM.K.val.toRingHom host (P.E s))
    (hchart_pt : ∀ z, chart.point z = (markedExpMap (σ := TM.K.val.toRingHom) (M := host) u z).left)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (j : host.chart)
    (hj₀ : LandsIn (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom host p).left
      ((host.line.pull (fibreMap TM.K.val.toRingHom host p)).opens j)) :
    ∃ F₁ : MvPowerSeries (P.Φ s) ℂ,
      ∀ v : P.Φ s → ℂ, alongLine v F₁ = taylorAtZero
        (fun c : ℂ ↦ chart.basis (c • fun x : P.Φ s × Unit ↦ TM.s_upper x.1 * v x.1) j) := by
  let O := ↥(embValRing (p := p))
  let A := placeModel TM.K.val.toRingHom host p
  let A₀ := specialFibre TM.K.val.toRingHom host p
  let j₀ : A₀.left ⟶ A.left := fibreToPlace TM.K.val.toRingHom host p
  let π_int : A.left ⟶ host.group.left :=
    pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p)
  have h0_fib : (0 : 𝟙_ _ ⟶ A₀).left ≫ j₀ = specMap (residue O) ≫ (0 : 𝟙_ _ ⟶ A).left := by
    have hbc := isGroupBaseChange_fibreToPlace (E := P.E s) TM.K.val.toRingHom host p
    simpa only [map_zero, Over.homMk_left] using hbc.pullSection_comp (0 : 𝟙_ _ ⟶ A)
  have h0A_j : LandsIn ((0 : 𝟙_ _ ⟶ A).left ≫ π_int) (host.line.opens j) := by
    have h1 : specMap (residue O) ≫ ((0 : 𝟙_ _ ⟶ A).left ≫ π_int) =
        (0 : 𝟙_ _ ⟶ A₀).left ≫ fibreMap TM.K.val.toRingHom host p := by
      rw [← Category.assoc, ← h0_fib, Category.assoc]
      exact congrArg ((0 : 𝟙_ _ ⟶ A₀).left ≫ ·) (pullback.lift_fst _ _ _)
    exact landsIn_of_isLocalHom (ψ := residue O) (h1.symm ▸ hj₀)
  have hch0 : LandsIn (chart.point 0) (host.line.opens j) := by
    have hpt0 : chart.point 0 = ValuativeArc.genericPt (O := O) ≫ ((0 : 𝟙_ _ ⟶ A).left ≫ π_int) := by
      have hfst := atGeneric_placeUniformisation_fst (E := P.E s) TM.K.val.toRingHom host p u 0
      have h0e : oneCopyFockEquiv (P.E s) 0 = 0 := map_zero _
      rw [h0e, ← hchart_pt 0, atGeneric_expMap_zero, Category.assoc] at hfst
      exact hfst.symm
    rw [hpt0]
    exact h0A_j.comp _
  let mulS : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun x ↦
      TM.s_upper x.1 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P.Φ s ↦ ℂ) x.1
  have han : AnalyticAt ℂ (fun v : P.Φ s → ℂ ↦ chart.basis (mulS v) j) 0 :=
    (chart.analytic 0 j hch0).comp_of_eq (mulS.analyticAt 0) (map_zero mulS)
  obtain ⟨F₁, hF₁⟩ := exists_lineTaylor han
  refine ⟨F₁, fun v ↦ (hF₁ v).trans (congrArg taylorAtZero (funext fun c ↦
    congrArg (fun z ↦ chart.basis z j) (funext fun x ↦ ?_)))⟩
  change TM.s_upper x.1 * (c * v x.1) = c * (TM.s_upper x.1 * v x.1)
  ring

private lemma chartParam_resLE {O : Type} [CommRing O] [Algebra O ℂ]
    {A : Over (Spec (CommRingCat.of O))} [IsAbelianScheme A]
    {X Y : Type} {V' V : A.left.Opens} (hle : V' ≤ V) (z : Y → Γ(A.left, V))
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (β : O →+* valRingCp p)
    (h₀' : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of O))) ⟶ A).left V')
    {x : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ A.left} (hx' : LandsIn x V') (y : Y) :
    chartParam (fun i ↦ A.left.presheaf.map (homOfLE hle).op (z i)) β x y = chartParam z β x y := by
  dsimp only [chartParam]
  have h0β : LandsIn (integralZero (A := A) β) V' := h₀'.comp _
  rw [PointFn.ofSection_map (s := z y) (homOfLE hle).op hx',
    PointFn.ofSection_map (s := z y) (homOfLE hle).op h0β]

/-- **Direct producer of `Nonempty (OneCopyOffLevelCMTameData (TM D.towerExp) l 𝔪 p)`**
(exact signature of `hFJ_oneCopy` in `ERH.main_of_thetaModel_cubicalSections`, ledger `C/END-26`!)
from `D`-independent `OffLevelDegreeOnePrincipalData` + special-fibre Riemann–Roch for `D.M • L₁`. -/
theorem OffLevelDegreeOnePrincipalData.oneCopyCMTameData {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {𝔪 : Modulus D.E}
    (h𝔪 : 𝔪.ideal = .span {D.piM})
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : ¬p ∣ D.M)
    {D_mod : PrincipalThetaModel TM.K} {par : D_mod.line.picClass.ParallelogramLaw}
    {u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace D.E × Unit → ℂ)}
    {lat : u.lattice = realLattice D.E Unit}
    {powers : HasMarkedThetaPowers (E := D.E) D_mod u}
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).sectionFunction
        D_mod.section = TM.F_vac)
    (G : OffLevelDegreeOnePrincipalData TM D_mod par u lat powers p)
    {I : Type} (L : LineBundle (placeModel TM.K.val.toRingHom (D_mod.model par) p).left I)
    (hL_lin : L.IsLinearSystem)
    (hL_class : L.picClass = (placeLine TM.K.val.toRingHom (D_mod.model par) p D.M).picClass)
    [finiteH0 : Module.Finite (ResidueField (embValRing (p := p)))
      ((L.pull (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)).H0
        (ResidueField (embValRing (p := p))))]
    (hdim_RR : Module.finrank (ResidueField (embValRing (p := p)))
      ((L.pull (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p)).H0
        (ResidueField (embValRing (p := p)))) ≤ D.M ^ Fintype.card D.Φ) :
    Nonempty (OneCopyOffLevelCMTameData TM l 𝔪 p) := by
  let : ModuleObj (𝓞 D.E) D_mod.group := G.cmAction
  let : ModuleObj (𝓞 D.E) (D_mod.model par).group := G.cmAction
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp)
    (σ := TM.K.val.toRingHom) (M := D_mod.model par) u lat D_mod.isSection
    (powers.signedDivisor lat par)
  obtain ⟨F₁, hF₁_reads⟩ := exists_degreeOne_basis_taylor TM (D_mod.model par) u chart
    (fun _ ↦ rfl) p G.j G.hj₀
  have h₀_V := landsIn_of_specialFibre_origin TM.K.val.toRingHom (D_mod.model par) p G.V_et G.h₀_V
  obtain ⟨V', hle, hV', h₀_V', hz_et'⟩ := exists_isAffineOpen_isEtaleChart_le G.hz_et h₀_V
  have hH_match' :
      ∀ x₁ : Spec (CommRingCat.of (MvPowerSeries D.Φ ℂ)) ⟶
        (placeModel TM.K.val.toRingHom (D_mod.model par) p).left,
      IsTaylorPoint (fun v : D.Φ → ℂ ↦
        atGeneric (placeUniformisation (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u).expMap
          (fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * v x.1)) x₁ →
      ∀ τ : D.Φ,
        chartParam (fun i ↦ (placeModel TM.K.val.toRingHom (D_mod.model par) p).left.presheaf.map
          (homOfLE hle).op (G.z_et i))
          ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun r ↦ r.2) x₁ τ =
          ((G.H_ch τ).map (ιₚ.comp embValRing.subtype)).subst
            (fun σ ↦ (TM.X σ).map (ιₚ.comp TM.K.val.toRingHom)) := by
    intro x₁ hx₁ τ
    have hx₁_V' : LandsIn x₁ V' := by
      have h0 : LandsIn (atGeneric (placeUniformisation (E := D.E) TM.K.val.toRingHom
          (D_mod.model par) p u).expMap
          (fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * (0 : D.Φ → ℂ) x.1)) V' := by
        have hzero : (fun x : D.Φ × Unit × Unit ↦ TM.s_upper x.1 * (0 : D.Φ → ℂ) x.1) = 0 := by
          ext; simp
        rw [hzero, atGeneric_expMap_zero]
        exact h₀_V'.comp _
      exact (hx₁ h0).1
    rw [chartParam_resLE hle G.z_et _ h₀_V' hx₁_V' τ]
    exact G.hH_match x₁ hx₁ τ
  exact OneCopyOffLevelCMTameData.exists_of_principalModel_etaleChart h𝔪 hp D_mod par u lat
    G.u_cm powers hvac D_mod.line.picClass
    (D_mod.cubeLaw_of_markedThetaPowers P D.towerExp u lat powers)
    (fun x y ↦ by
      simpa only [New.Space.star_traceOneStarInt] using
        D_mod.rosati_of_markedThetaPowers P D.towerExp u lat powers G.u_cm (traceOneStarInt D.E) x y)
    (fun b x y ↦ D_mod.rosati_right_of_markedThetaPowers P D.towerExp u lat powers G.u_cm b x y)
    (D_mod.picClass_eq_traceOneGraphClass_of_markedThetaPowers P D.towerExp u powers G.u_cm)
    V' hV' (fun i ↦ (placeModel TM.K.val.toRingHom (D_mod.model par) p).left.presheaf.map
      (homOfLE hle).op (G.z_et i)) hz_et' h₀_V' G.H_ch G.hH_ch0 G.hH_ch_det hH_match'
    G.j G.hj₀ F₁ hF₁_reads G.u₁ (G.hF₁_frame F₁ hF₁_reads)
    G.V₃ G.hV₃_class G.hV₃_emb L hL_lin hL_class hdim_RR

/-- **End-to-end `FixedMarginalFiniteJetImageOffLevel TM` on the flagship's shared
`PrincipalThetaModel` family (ZERO `D`-dependent chart, frame, tower, uniformisation, or
section data!):**
discharges the entire off-level finite-jet supplier `hFJ` of `ERH.main_of_thetaModel_cubicalSections`
from ONLY:
1. stage-only `OffLevelDegreeOnePrincipalData` per `(s, p)` (100% independent of `D`, `l`, `𝔪`), and
2. level-`M` linear-system special-fibre Riemann–Roch `finrank κ H⁰(A₀, L₀) ≤ M ^ |P.Φ s|` per
   `(s, M, p)` with `¬p ∣ M`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_principalModel_etaleChart
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (D_mod : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (par : ∀ s : ℕ, (D_mod s).line.picClass.ParallelogramLaw)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D_mod s) (u s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model (par s)) (u s) (lat s) (D_mod s).isSection
        ((powers s).signedDivisor (lat s) (par s))).sectionFunction (D_mod s).section =
        (TM s).F_vac)
    (stage_etale : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty (OffLevelDegreeOnePrincipalData (TM s) (D_mod s) (par s) (u s) (lat s) (powers s) p))
    (level_RR : ∀ (s M p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ M →
      ∃ (I : Type) (L : LineBundle (placeModel (TM s).K.val.toRingHom ((D_mod s).model (par s)) p).left I),
        L.IsLinearSystem ∧
        L.picClass = (placeLine (TM s).K.val.toRingHom ((D_mod s).model (par s)) p M).picClass ∧
        ∃ (_ : Module.Finite (ResidueField (embValRing (p := p)))
          ((L.pull (fibreToPlace (TM s).K.val.toRingHom ((D_mod s).model (par s)) p)).H0
            (ResidueField (embValRing (p := p))))),
          Module.finrank (ResidueField (embValRing (p := p)))
            ((L.pull (fibreToPlace (TM s).K.val.toRingHom ((D_mod s).model (par s)) p)).H0
              (ResidueField (embValRing (p := p)))) ≤ M ^ Fintype.card (P.Φ s)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_oneCopyCMTameData TM prim fun D _ _ _ h𝔪 p _ _ hp ↦ by
    obtain ⟨G⟩ := stage_etale D.towerExp p
    obtain ⟨I, L, hL_lin, hL_class, hfin, hdim_RR⟩ := level_RR D.towerExp D.M p hp
    exact G.oneCopyCMTameData h𝔪 hp (hvac D.towerExp) L hL_lin hL_class hdim_RR

/-! ### 6E. Eliminating `V₃`, `L`, `L.IsLinearSystem`, `finiteH0`, `hdim_RR`, and Integral Adjointness

Uses:
1. `PowerSectionRank.finrank_of_surjective_specialization` + Frobenius's complex dimension formula
   (`IsAppellHumbert.finrank_thetaSpace_sq` + `dualLattice_fockForm_le_realLattice`) +
   `thetaEval_injective` to discharge BOTH `Module.Finite κ ((L.pull j₀).H0 κ)` AND
   `Module.finrank κ ((L.pull j₀).H0 κ) ≤ D.M ^ Fintype.card D.Φ` from specialization surjectivity
   `Function.Surjective (pullSections (residue O) sq.w rfl)` alone!
2. Global basepoint-free `N₂` (`2 • D_mod.line`) and Lefschetz very ample `N₃` (`3 • D_mod.line`)
   over `Spec (𝓞 TM.K)` to construct BOTH special-fibre `V₃` at every prime `p` AND an integral
   linear system `L_M` for every `M ≥ 2` via `M = 2 * a + 3 * b`.
3. `New.Pic.pairing_adjoint_of_fibre` (`MarkedStageEtalePresentation.lean`) to descend `adj_trace`
   and `adj_cm` from the complex fibre `Spec ℂ` to `Spec (𝓞 TM.K)`. -/

private lemma exists_two_three_decomp {M : ℕ} (hM : 2 ≤ M) :
    ∃ a b : ℕ, 2 * a + 3 * b = M := by
  by_cases hEven : Even M
  · obtain ⟨a, ha⟩ := hEven
    exact ⟨a, 0, by omega⟩
  · have h3 : 3 ≤ M := by
      rcases Nat.even_or_odd M with he | ⟨k, hk⟩
      · exact absurd he hEven
      · omega
    exact ⟨(M - 3) / 2, 1, by
      rcases Nat.even_or_odd M with he | ⟨k, hk⟩
      · exact absurd he hEven
      · omega⟩

private lemma isLinearSystem_pow {X : Scheme.{0}} {I : Type} {L : LineBundle X I}
    (hL : L.IsLinearSystem) (n : ℕ) : (L.pow n).IsLinearSystem :=
  LineBundle.IsLinearSystem.pi (fun _ : Fin n ↦ hL)

private lemma two_le_data_M (D : New.Data P) : 2 ≤ D.M := by
  have h0 : 2 ≤ D.levelPrime 0 := (D.levelPrime_prime 0).two_le
  have h1 : 1 ≤ D.levelPrime 1 := (D.levelPrime_prime 1).pos
  exact le_trans h0 (Nat.le_mul_of_pos_right _ h1)

/-- **Automatic special-fibre finiteness AND Riemann–Roch bound `finrank κ H⁰(A₀, L₀) ≤ D.M ^ |D.Φ|`
from base-change specialization surjectivity ALONE (`PowerSectionRank` + `thetaEval_injective`):**
eliminates BOTH `Module.Finite` AND `Module.finrank ≤ D.M ^ |D.Φ|` whenever specialization
`pullSections (residue O) sq.w rfl : L.H0 O → (L.pull j₀).H0 κ` is surjective! -/
theorem finiteH0_and_finrank_le_of_surjective_specialization {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp}
    {host : CubicalFibreModel (Spec (CommRingCat.of (𝓞 TM.K)))}
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {I : Type} {L : LineBundle (placeModel TM.K.val.toRingHom host p).left I}
    {unif : Uniformisation (placeModel TM.K.val.toRingHom host p) (D.Φ × Unit × Unit → ℂ)}
    (hlat : unif.lattice = realLattice D.E (Unit × Unit))
    {χ : (D.Φ × Unit × Unit → ℂ) → ℂ} {θ : (D.Φ × Unit × Unit → ℂ) → I → ℂ}
    (theta : HasThetaCoords unif.lattice (atGeneric unif.expMap) L
      (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) χ θ)
    (hsurj : Function.Surjective (pullSections (L := L)
      (M := L.pull (fibreToPlace TM.K.val.toRingHom host p))
      (residue (embValRing (p := p)))
      (fibreToPlace_isPullback TM.K.val.toRingHom host p).w rfl)) :
    let κ := ResidueField (embValRing (p := p))
    let j₀ := fibreToPlace TM.K.val.toRingHom host p
    Module.Finite κ ((L.pull j₀).H0 κ) ∧
    Module.finrank κ ((L.pull j₀).H0 κ) ≤ D.M ^ Fintype.card D.Φ := by
  let O : ValuationSubring ℂ := embValRing (p := p)
  let κ := ResidueField O
  let j₀ := fibreToPlace TM.K.val.toRingHom host p
  let sq := fibreToPlace_isPullback TM.K.val.toRingHom host p
  let e := oneCopyFockEquiv D.E
  let L_lat := realLattice D.E Unit
  let B₁ : LatticeForm L_lat := fockForm (InfinitePlace D.E × Unit)
  let B_M : LatticeForm L_lat := D.M • B₁
  let χ_u : (InfinitePlace D.E × Unit → ℂ) → ℂ := fun z ↦ χ (e.symm z)
  have he_symm_mem {z : InfinitePlace D.E × Unit → ℂ} (hz : z ∈ L_lat) :
      e.symm z ∈ unif.lattice := by
    rw [hlat, ← oneCopyFockEquiv_mem_realLattice_iff]
    simpa [e] using hz
  have hpull_eq (x y : InfinitePlace D.E × Unit → ℂ) :
      pullForm (cmActionFock D.E (Unit × Unit) D.piM)
          (fockForm (InfinitePlace D.E × Unit × Unit)) (e.symm x) (e.symm y) =
        B_M x y := by
    rw [pullForm_cmActionFock_piM_eq D]
    change B_M (e (e.symm x)) (e (e.symm y)) = B_M x y
    simp
  have hAH_M : IsAppellHumbert (L := L_lat) B_M χ_u := by
    have hAH := theta.isAppellHumbert
    refine ⟨fun x y ↦ ?_, fun l hl ↦ hAH.norm_eq_one (e.symm l) (he_symm_mem hl),
      fun l hl m hm ↦ ?_⟩
    · rw [← hpull_eq x y, ← hpull_eq y x]
      exact hAH.re_symm (e.symm x) (e.symm y)
    · have hs := hAH.semicharacter (e.symm l) (he_symm_mem hl) (e.symm m) (he_symm_mem hm)
      have hrf : RealComplexForm.riemannForm
            (pullForm (cmActionFock D.E (Unit × Unit) D.piM)
              (fockForm (InfinitePlace D.E × Unit × Unit))) (e.symm m) (e.symm l) =
          B_M.riemannForm m l := by
        simp only [riemannForm_def, hpull_eq]
      dsimp only [χ_u]
      rw [map_add, ← hrf]
      exact hs
  have hM_ne : D.M ≠ 0 := by have := two_le_data_M D; omega
  have hpos₁ : IsPosRiemann B₁ := isPosRiemann_fockForm
  have hpos_M : IsPosRiemann B_M := hpos₁.nsmul hM_ne
  have hfin_V : Module.Finite ℂ (RealComplexForm.thetaSpace (L := L_lat) χ_u B_M) :=
    hAH_M.finite_thetaSpace
  -- Frobenius's complex dimension formula for `B_M = D.M • B₁` on `L_lat = realLattice D.E Unit`.
  have hdim_V : Module.finrank ℂ (RealComplexForm.thetaSpace (L := L_lat) χ_u B_M) =
      D.M ^ Fintype.card D.Φ := by
    have hAH₁ := isAppellHumbert_realLattice (cmActionFock_traceOneStarInt D.E Unit)
    have hself : B₁.dualLattice = L_lat :=
      le_antisymm (dualLattice_fockForm_le_realLattice hAH₁) hAH₁.le_dualLattice
    let Λ := B_M.dualLattice
    have hindex : L_lat.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup =
        (nsmulAddMonoidHom D.M : Λ →+ Λ).range := by
      ext x
      change (x.val ∈ L_lat) ↔ _
      constructor
      · intro hx
        let y := (D.M : ℂ)⁻¹ • x.val
        have eq : D.M • y = x.val := by simp [y, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hM_ne]
        exact ⟨⟨y, mem_dualLattice_nsmul.mpr (by rw [eq, hself]; exact hx)⟩, Subtype.ext eq⟩
      · rintro ⟨y, rfl⟩
        exact hself ▸ mem_dualLattice_nsmul.mp y.property
    let : IsFullRankLattice Λ := IsAppellHumbert.isFullRankLattice_dualLattice (B := B_M)
    have hs := hAH_M.finrank_thetaSpace_sq
    change _ = (L_lat.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index at hs
    rw [hindex] at hs
    change _ = (nsmulAddMonoidHom (α := Λ) D.M).range.index at hs
    rw [AddSubgroup.index_range_nsmul, ZLattice.rank ℝ] at hs
    have eq_rk : Module.finrank ℝ (InfinitePlace D.E × Unit → ℂ) = 2 * Fintype.card D.Φ := by
      simp [Module.finrank_pi_fintype, mul_comm]
    rw [eq_rk, mul_comm 2, pow_mul] at hs
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hs
  -- Build the `O`-linear injection `L.H0 O →ₗ[O] RealComplexForm.thetaSpace χ_u B_M`.
  have h_eval_mem (s : L.H0 O) :
      thetaEval theta s ∈ RealComplexForm.thetaSpace (L := unif.lattice) χ
        (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _)) := by
    refine ⟨fun z ↦ ?_, fun l hl z ↦ ?_⟩
    · obtain ⟨i, hi⟩ := (theta.hasFieldCoords z).exists_ne_zero
      have hi_open : LandsIn (atGeneric unif.expMap z) (L.opens i) :=
        ((theta.hasFieldCoords z).landsIn_iff_isUnit i).2 hi.isUnit
      obtain ⟨hnear, hs_an⟩ := unif.holomorphicAt z (s.prop.1.1 i) hi_open
      have hθ_an : AnalyticAt ℂ (fun w ↦ θ w i) z :=
        analyticAt_of_eventually_differentiableAt (.of_forall (theta.mem_thetaSpace i).1)
      apply (hθ_an.mul hs_an).differentiableAt.congr_of_eventuallyEq
      filter_upwards [hθ_an.continuousAt.eventually_ne hi] with w hw
      have hev := (thetaEval_eq_iff theta s (thetaEval theta s)).1 rfl i w hw
      exact ((div_eq_iff hw).1 hev.symm).trans (mul_comm _ _)
    · obtain ⟨i, hi⟩ := (theta.hasFieldCoords z).exists_ne_zero
      have hθ_per : θ (z + l) i = χ l * Complex.exp
          (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _) l z +
            pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _) l l / 2) * θ z i :=
        (theta.mem_thetaSpace i).2 l hl z
      have hfac_ne : χ l * Complex.exp
          (pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _) l z +
            pullForm (cmActionFock D.E (Unit × Unit) D.piM) (fockForm _) l l / 2) ≠ 0 :=
        mul_ne_zero (theta.isAppellHumbert.ne_zero hl) (Complex.exp_ne_zero _)
      have hi_add : θ (z + l) i ≠ 0 := by rw [hθ_per]; exact mul_ne_zero hfac_ne hi
      have hev₁ := (div_eq_iff hi).1 ((thetaEval_eq_iff theta s _).1 rfl i z hi).symm
      have hev₂ := (div_eq_iff hi_add).1 ((thetaEval_eq_iff theta s _).1 rfl i (z + l) hi_add).symm
      rw [hev₂, unif.atGeneric_add_of_mem l hl z, hθ_per, hev₁]
      ring
  let j_map : L.H0 O →ₗ[O] RealComplexForm.thetaSpace (L := L_lat) χ_u B_M :=
    { toFun := fun s ↦
        ⟨fun z ↦ thetaEval theta s (e.symm z),
          ⟨(h_eval_mem s).1.comp e.symm.differentiable, fun l hl z ↦ by
            have hper := (h_eval_mem s).2 (e.symm l) (he_symm_mem hl) (e.symm z)
            simpa only [map_add, χ_u, hpull_eq] using hper⟩⟩
      map_add' := fun s₁ s₂ ↦ Subtype.ext (funext fun z ↦
        congrFun ((thetaEval theta).map_add s₁ s₂) (e.symm z))
      map_smul' := fun r s ↦ Subtype.ext (funext fun z ↦
        congrFun ((thetaEval theta).map_smul r s) (e.symm z)) }
  have hj_inj : Function.Injective j_map := by
    intro s₁ s₂ h
    apply thetaEval_injective unif theta
    funext w
    have hv := congrFun (congrArg Subtype.val h) (e w)
    simpa only [j_map, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.symm_apply_apply] using hv
  have ⟨hfin_res, hle_res⟩ := finrank_of_surjective_specialization O j_map hj_inj
    (pullSections (L := L) (M := L.pull j₀) (residue O) sq.w rfl) hsurj
  exact ⟨hfin_res, hdim_V ▸ hle_res⟩

/-- **Global-model off-level geometric data on the shared `PrincipalThetaModel`** (matching the
flagship `ERH.main_of_thetaModel_cubicalSections` binders verbatim — ZERO `par`/`cube_fib`, ZERO
`c`/`cube_c_fib`/`adj_trace`/`adj_cm`/`hD_graph`, ZERO `IsAffineOpen`, ZERO `placeModel`-level
origin `LandsIn`, ZERO per-prime `V₃`, ZERO per-`M` `L`/`IsLinearSystem`/`Module.Finite`/`finrank`:
cube & Rosati follow from `MarkedThetaPowersCube`, affine open & local-ring lifting follow from
`exists_isAffineOpen_isEtaleChart_le` & `landsIn_of_specialFibre_origin`, and `V₃` + every `L_M`
(`M ≥ 2`) come globally from `N₂` (2L basepoint-free) and `N₃` (3L very ample) over `Spec (𝓞 TM.K)`). -/
structure OffLevelGlobalPrincipalData {s : ℕ} (TM : ERH.ThetaModel P s)
    (D_mod : PrincipalThetaModel TM.K)
    (u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D_mod u) where
  [cmAction : ModuleObj (𝓞 (P.E s)) D_mod.group]
  u_cm : ∀ (b : 𝓞 (P.E s)) z, u.expMap (cmActionFock (P.E s) Unit b z) = b • u.expMap z
  -- TWO global (`p`-independent, `D`-independent) bundles over `Spec (𝓞 TM.K)`:
  I₂ : Type
  N₂ : LineBundle D_mod.group.left I₂
  hN₂_lin : N₂.IsLinearSystem
  hN₂_class : N₂.picClass = 2 • D_mod.line.picClass
  I₃ : Type
  N₃ : LineBundle D_mod.group.left I₃
  hN₃_emb : N₃.IsProjEmbedding D_mod.group.hom
  hN₃_class : N₃.picClass = 3 • D_mod.line.picClass
  -- `D`-independent degree-1 étale chart & frame comparison at each prime `p`:
  V_et : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    (placeModel TM.K.val.toRingHom (D_mod.model par) p).left.Opens
  z_et : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    P.Φ s → Γ((placeModel TM.K.val.toRingHom (D_mod.model par) p).left, V_et p)
  hz_et : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    IsEtaleChart (placeModel TM.K.val.toRingHom (D_mod.model par) p).hom (V_et p) (z_et p)
  h₀_V : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    LandsIn (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
      (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p ⁻¹ᵁ V_et p)
  H_ch : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    P.Φ s → MvPowerSeries (P.Φ s) (embValRing (p := p))
  hH_ch0 : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
    MvPowerSeries.constantCoeff (H_ch p τ) = 0
  hH_ch_det : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    IsUnit (jacobianMatrix (H_ch p)).det
  hH_match : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    let : ModuleObj (𝓞 (P.E s)) (D_mod.model par).group := cmAction
    ∀ x₁ : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶
      (placeModel TM.K.val.toRingHom (D_mod.model par) p).left,
    IsTaylorPoint (fun v : P.Φ s → ℂ ↦
      atGeneric (placeUniformisation (E := P.E s) TM.K.val.toRingHom (D_mod.model par) p u).expMap
        (fun x : P.Φ s × Unit × Unit ↦ TM.s_upper x.1 * v x.1)) x₁ →
    ∀ τ : P.Φ s,
      chartParam (z_et p) ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun r ↦ r.2) x₁ τ =
        ((H_ch p τ).map (ιₚ.comp embValRing.subtype)).subst
          (fun σ ↦ (TM.X σ).map (ιₚ.comp TM.K.val.toRingHom))
  j : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    (D_mod.model par).chart
  hj₀ : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    LandsIn (0 : 𝟙_ _ ⟶ specialFibre TM.K.val.toRingHom (D_mod.model par) p).left
      (((D_mod.model par).line.pull (fibreMap TM.K.val.toRingHom (D_mod.model par) p)).opens (j p))
  u₁ : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], (MvPowerSeries (P.Φ s) (valRingCp p))ˣ
  hF₁_frame : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (F₁ : MvPowerSeries (P.Φ s) ℂ),
    let par := D_mod.parallelogramLaw_of_markedThetaPowers P s u lat powers
    (∀ v : P.Φ s → ℂ, alongLine v F₁ = taylorAtZero
      (fun c : ℂ ↦
        (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := TM.K.val.toRingHom)
          (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).basis
          (c • fun x : P.Φ s × Unit ↦ TM.s_upper x.1 * v x.1) (j p))) →
    F₁.map ιₚ =
      (TM.U.map (ιₚ.comp TM.K.val.toRingHom)) *
        ((u₁ p : MvPowerSeries (P.Φ s) (valRingCp p)).map (algebraMap (valRingCp p) ℂ_[p])).subst
          (fun τ ↦ (TM.X τ).map (ιₚ.comp TM.K.val.toRingHom))

/-- Canonical global linear system `N₂^a ⊗ N₃^b` representing `M • D_mod.line` for any `M ≥ 2`. -/
def OffLevelGlobalPrincipalData.globalLevelLine {s : ℕ} {TM : ERH.ThetaModel P s}
    {D_mod : PrincipalThetaModel TM.K}
    {u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace (P.E s) × Unit → ℂ)}
    {lat : u.lattice = realLattice (P.E s) Unit}
    {powers : HasMarkedThetaPowers (E := P.E s) D_mod u}
    (G : OffLevelGlobalPrincipalData TM D_mod u lat powers) {M : ℕ} (hM : 2 ≤ M) :
    LineBundle D_mod.group.left
      ((Fin (exists_two_three_decomp hM).choose → G.I₂) ×
        (Fin (exists_two_three_decomp hM).choose_spec.choose → G.I₃)) :=
  (G.N₂.pow (exists_two_three_decomp hM).choose).mul
    (G.N₃.pow (exists_two_three_decomp hM).choose_spec.choose)

/-- **Direct producer of `Nonempty (OneCopyOffLevelCMTameData (TM D.towerExp) l 𝔪 p)`**
from `OffLevelGlobalPrincipalData` + Grauert base-change specialization surjectivity ALONE
(ZERO `par`/`cube_fib`, ZERO `c`/`adj_trace`/`adj_cm`/`hD_graph`, ZERO `IsAffineOpen`,
ZERO `V₃`, ZERO `L`, ZERO `L.IsLinearSystem`, ZERO `Module.Finite`, ZERO `finrank ≤ D.M^g`!). -/
theorem OffLevelGlobalPrincipalData.oneCopyCMTameData {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {𝔪 : Modulus D.E}
    (h𝔪 : 𝔪.ideal = .span {D.piM})
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : ¬p ∣ D.M)
    {D_mod : PrincipalThetaModel TM.K}
    {u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace D.E × Unit → ℂ)}
    {lat : u.lattice = realLattice D.E Unit}
    {powers : HasMarkedThetaPowers (E := D.E) D_mod u}
    (hvac :
      let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u lat powers
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).sectionFunction
        D_mod.section = TM.F_vac)
    (G : OffLevelGlobalPrincipalData TM D_mod u lat powers)
    (hsurj :
      let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u lat powers
      let L := (G.globalLevelLine (two_le_data_M D)).pull
        (pullback.fst (D_mod.model par).group.hom (integralBase TM.K.val.toRingHom p))
      Function.Surjective (pullSections (L := L)
        (M := L.pull (fibreToPlace TM.K.val.toRingHom (D_mod.model par) p))
        (residue (embValRing (p := p)))
        (fibreToPlace_isPullback TM.K.val.toRingHom (D_mod.model par) p).w rfl)) :
    Nonempty (OneCopyOffLevelCMTameData TM l 𝔪 p) := by
  let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u lat powers
  let : ModuleObj (𝓞 D.E) D_mod.group := G.cmAction
  let : ModuleObj (𝓞 D.E) (D_mod.model par).group := G.cmAction
  have hadj_trace : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (x y : T ⟶ D_mod.group),
      D_mod.line.picClass.pairing (traceOneStarInt D.E • x) y =
        D_mod.line.picClass.pairing x ((1 - traceOneStarInt D.E) • y) := fun x y ↦ by
    simpa only [New.Space.star_traceOneStarInt] using
      D_mod.rosati_of_markedThetaPowers P D.towerExp u lat powers G.u_cm (traceOneStarInt D.E) x y
  have hadj_cm : ∀ {T : Over (Spec (CommRingCat.of (𝓞 TM.K)))} (b : 𝓞 D.E) (x y : T ⟶ D_mod.group),
      D_mod.line.picClass.pairing x (b • y) = D_mod.line.picClass.pairing (star b • x) y :=
    fun b x y ↦ D_mod.rosati_right_of_markedThetaPowers P D.towerExp u lat powers G.u_cm b x y
  -- Special-fibre projective embedding `V₃` pulled back from global `G.N₃`.
  have pull_picClass_eq : ∀ {X Y : Scheme.{0}} (f : Y ⟶ X) {I₁ I₂ : Type}
      (L₁ : LineBundle X I₁) (L₂ : LineBundle X I₂),
      L₁.picClass = L₂.picClass → (L₁.pull f).picClass = (L₂.pull f).picClass := by
    intro X Y f I₁ I₂ L₁ L₂ h
    rw [← Pic.pull_picClass, h, Pic.pull_picClass]
  let host := D_mod.model par
  let V₃ := G.N₃.pull (fibreMap TM.K.val.toRingHom host p)
  have hV₃_emb : V₃.IsProjEmbedding (specialFibre TM.K.val.toRingHom host p).hom :=
    G.hN₃_emb.of_isPullback (IsPullback.of_hasPullback host.group.hom
      (residueBase TM.K.val.toRingHom p))
  have hV₃_class :
      ((host.line.pull (fibreMap TM.K.val.toRingHom host p)).pow 3).picClass =
        V₃.picClass := by
    have hpow : (D_mod.line.pow 3).picClass = G.N₃.picClass := by
      rw [LineBundle.picClass_pow, G.hN₃_class]
    rw [LineBundle.picClass_pow, ← Pic.pull_picClass, ← map_nsmul, ← LineBundle.picClass_pow,
      Pic.pull_picClass]
    exact pull_picClass_eq (fibreMap TM.K.val.toRingHom host p) (D_mod.line.pow 3) G.N₃ hpow
  -- Integral linear system `L` pulled back from global `G.globalLevelLine`.
  let L := (G.globalLevelLine (two_le_data_M D)).pull
    (pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p))
  have hL_lin : L.IsLinearSystem :=
    ((isLinearSystem_pow G.hN₂_lin _).mul (isLinearSystem_pow G.hN₃_emb.isLinearSystem _)).pull _
  have hL_class : L.picClass = (placeLine TM.K.val.toRingHom host p D.M).picClass := by
    have hab : 2 * (exists_two_three_decomp (two_le_data_M D)).choose +
        3 * (exists_two_three_decomp (two_le_data_M D)).choose_spec.choose = D.M :=
      (exists_two_three_decomp (two_le_data_M D)).choose_spec.choose_spec
    have hglob : (G.globalLevelLine (two_le_data_M D)).picClass = (D_mod.line.pow D.M).picClass := by
      dsimp only [OffLevelGlobalPrincipalData.globalLevelLine]
      rw [LineBundle.picClass_mul, LineBundle.picClass_pow, LineBundle.picClass_pow,
        LineBundle.picClass_pow, G.hN₂_class, G.hN₃_class, smul_smul, smul_smul, ← add_nsmul,
        mul_comm _ 2, mul_comm _ 3, hab]
    exact pull_picClass_eq (pullback.fst host.group.hom (integralBase TM.K.val.toRingHom p))
      (G.globalLevelLine (two_le_data_M D)) (D_mod.line.pow D.M) hglob
  -- Automatically derive `Module.Finite` & `finrank ≤ D.M ^ |D.Φ|` via `PowerSectionRank`!
  obtain ⟨hpull, -⟩ := placeLine_pull_piM_and_hadj_of_principalGraph (TM := TM) D_mod par
    D_mod.line.picClass (D_mod.cubeLaw_of_markedThetaPowers P D.towerExp u lat powers)
    hadj_trace hadj_cm
    (D_mod.picClass_eq_traceOneGraphClass_of_markedThetaPowers P D.towerExp u powers G.u_cm)
    p hL_class
  obtain ⟨χ, θ, theta, -, -, -, -, -, -, -⟩ :=
    exists_signedThetaCoords_and_primitive_vacuum (TM := TM) D_mod par u lat G.u_cm powers hvac p
      hL_lin hL_class hpull
  have ⟨hfinH0, hdim_RR⟩ := finiteH0_and_finrank_le_of_surjective_specialization (D := D) (TM := TM)
    (placeUniformisation_lattice (E := D.E) TM.K.val.toRingHom (D_mod.model par) p u lat)
    theta hsurj
  let degOne : OffLevelDegreeOnePrincipalData TM D_mod par u lat powers p :=
    { cmAction := G.cmAction
      u_cm := G.u_cm
      V_et := G.V_et p
      z_et := G.z_et p
      hz_et := G.hz_et p
      h₀_V := G.h₀_V p
      H_ch := G.H_ch p
      hH_ch0 := G.hH_ch0 p
      hH_ch_det := G.hH_ch_det p
      hH_match := G.hH_match p
      j := G.j p
      hj₀ := G.hj₀ p
      u₁ := G.u₁ p
      hF₁_frame := G.hF₁_frame p
      J₃ := G.I₃
      V₃ := V₃
      hV₃_class := hV₃_class
      hV₃_emb := hV₃_emb }
  exact degOne.oneCopyCMTameData h𝔪 hp hvac L hL_lin hL_class hdim_RR

/-- **End-to-end `FixedMarginalFiniteJetImageOffLevel TM` from global `OffLevelGlobalPrincipalData`
+ base-change specialization surjectivity ALONE (matching `ERH.main_of_thetaModel_cubicalSections`
binders verbatim — ZERO `par`/`cube_fib`, ZERO `c`/`adj_trace`/`adj_cm`/`hD_graph`, ZERO
`IsAffineOpen`, ZERO `V₃`, ZERO `L`, ZERO `L.IsLinearSystem`, ZERO `Module.Finite`, ZERO
`finrank ≤ M^g`, ZERO `D`/`l`/`𝔪` chart/frame/tower/uniformisation/section data!).** -/
theorem fixedMarginalFiniteJetImageOffLevel_of_globalPrincipalData
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (D_mod : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D_mod s) (u s))
    (hvac : ∀ s : ℕ,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model par) (u s) (lat s) (D_mod s).isSection
        ((powers s).signedDivisor (lat s) par)).sectionFunction (D_mod s).section =
        (TM s).F_vac)
    (G : ∀ s : ℕ, OffLevelGlobalPrincipalData (TM s) (D_mod s) (u s) (lat s) (powers s))
    (hsurj : ∀ (s M : ℕ) (hM : 2 ≤ M) (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ M →
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let L := ((G s).globalLevelLine hM).pull
        (pullback.fst ((D_mod s).model par).group.hom (integralBase (TM s).K.val.toRingHom p))
      Function.Surjective (pullSections (L := L)
        (M := L.pull (fibreToPlace (TM s).K.val.toRingHom ((D_mod s).model par) p))
        (residue (embValRing (p := p)))
        (fibreToPlace_isPullback (TM s).K.val.toRingHom ((D_mod s).model par) p).w rfl)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_oneCopyCMTameData TM prim fun D _ _ _ h𝔪 p _ _ hp ↦
    (G D.towerExp).oneCopyCMTameData h𝔪 hp (hvac D.towerExp) (hsurj D.towerExp D.M (two_le_data_M D) p hp)

/-! ### 6F. Eliminating Specialization Surjectivity (`hsurj`) via `TameThetaSpecialization` & Canonical-Stage Wiring

Consumes `TameThetaSpecialization.surjective_reduceLine_of_tame_embedding` +
`MarkedLieReading.hasTameProjectiveReading_of_globalProjectivePower` +
`IntegralCMStage.relativeDimension` + `MarkedPrincipalCMStage.hasMarkedThetaPowers` +
`TamePrincipalOffLevel.fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts_of_surjective_specialization`
to completely eliminate `hsurj` (base-change specialization surjectivity) from BOTH
`OffLevelGlobalPrincipalData` AND canonical-stage `PrincipalOffLevelLocalChart` (`C/END-26`,
matching `ERH.main_of_thetaModel_cubicalSections` Wave 30 + `CanonicalStageDivisibilityInputs.stageData`
verbatim!). -/

private lemma isUnit_natCast_embValRing_of_coprime {p q : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime q) : IsUnit (q : embValRing (p := p)) := by
  have hndvd : ¬p ∣ q := hp.out.coprime_iff_not_dvd.1 hcop
  have hnorm : ‖(ιₚ (q : ℂ) : ℂ_[p])‖ = 1 := by
    rw [map_natCast]
    exact hcop.norm_natCast_eq_one ℂ_[p]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 ↦ by
    subst h0; exact hndvd (dvd_zero p)
  have hinv_mem : ((q : ℂ)⁻¹) ∈ embValRing (p := p) := by
    change ‖(ιₚ ((q : ℂ)⁻¹) : ℂ_[p])‖ ≤ 1
    rw [map_inv₀, norm_inv, hnorm, inv_one]
  refine isUnit_iff_exists_inv.2 ⟨⟨(q : ℂ)⁻¹, hinv_mem⟩, Subtype.ext ?_⟩
  change (q : ℂ) * (q : ℂ)⁻¹ = 1
  exact mul_inv_cancel₀ hq0

private lemma markedPrincipalCMStage_uniformisation_cm {s : ℕ} {K : IntermediateField ℚ ℂ}
    [NumberField K] (G : MarkedPrincipalCMStage P s K) :
    letI := G.action
    ∀ (b : 𝓞 (P.E s)) (v : InfinitePlace (P.E s) × Unit → ℂ),
      G.uniformisation.expMap (cmActionFock (P.E s) Unit b v) = b • G.uniformisation.expMap v := by
  let := G.action
  let bC := complexBase K.val.toRingHom
  let hbc := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) bC (A := G.principal.group)
  intro b v
  apply hbc.pointEquiv.injective
  apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
  have hcm := G.cm_marked b v
  change (complexBaseIso K.val.toRingHom).hom ≫
      hbc.pointEquiv (G.uniformisation.expMap (cmActionFock (P.E s) Unit b v)) =
    b • ((complexBaseIso K.val.toRingHom).hom ≫ hbc.pointEquiv (G.uniformisation.expMap v)) at hcm
  rw [hcm, ← ModuleObj.comp_smul, ← hbc.pointEquiv.map_smul]

/-- **Unconditional base-change specialization surjectivity (`hsurj`) for EVERY positive power `n ≥ 1`
and EVERY line bundle `L` of class `placeLine ... n` from `HasTameProjectiveReading p` alone!**
Combines `TameThetaSpecialization.{surjective_reduceLine_of_tame_embedding,
surjective_reduceLine_of_class_eq, surjective_pullSections_of_reduceLine}` with
`IntegralCMStage.relativeDimension`. -/
theorem surjective_specialization_of_hasTameProjectiveReading {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hproj : G.principal.HasTameProjectiveReading p)
    {n : ℕ} (hn : 0 < n) {I : Type}
    (L : LineBundle (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p).left I)
    (hL_cls : L.picClass = (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p n).picClass) :
    let host := G.principal.model G.parallelogram
    Function.Surjective (pullSections (L := L)
      (M := L.pull (fibreToPlace K.val.toRingHom host p))
      (residue (embValRing (p := p)))
      (fibreToPlace_isPullback K.val.toRingHom host p).w rfl) := by
  let host := G.principal.model G.parallelogram
  let f := integralBase K.val.toRingHom p
  let A_p := placeModel K.val.toRingHom host p
  let π : A_p.left ⟶ G.principal.group.left :=
    ((Over.mapPullbackAdj f).counit.app G.principal.group).left
  let L₁ : LineBundle A_p.left G.principal.chart := G.principal.line.pull π
  obtain ⟨J, hJ_fin, q, hq_cop, N, hN_emb, hN_cls⟩ := hproj
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    exact hp.out.ne_one (by simpa using hq_cop)
  have hq_unit : IsUnit (q : embValRing (p := p)) := isUnit_natCast_embValRing_of_coprime hq_cop
  have hdim_glob : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s)))
      G.principal.group.hom :=
    (G.toIntegralCMStage P s).relativeDimension
  have hdim_p : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) A_p.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom f) hdim_glob
  have hpar_p : L₁.picClass.ParallelogramLaw := by
    rw [← Pic.pull_picClass]
    exact (Variety.isGroupBaseChange_counit (O := ℤ) f (A := G.principal.group)).parallelogram_pull
      G.principal.line.picClass G.parallelogram
  have hred_pow : Function.Surjective (ThetaPushforward.reduceLine A_p (L₁.pow n)) :=
    ThetaPushforward.surjective_reduceLine_of_tame_embedding A_p hdim_p L₁ hpar_p hN_emb hq_pos
      hq_unit hN_cls hn
  have hcls_eq : (L₁.pow n).picClass = L.picClass := by
    rw [hL_cls, LineBundle.picClass_pow]
    change n • (G.principal.line.pull π).picClass = ((G.principal.line.pow n).pull π).picClass
    rw [← Pic.pull_picClass, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul]
  have hred_L : Function.Surjective (ThetaPushforward.reduceLine A_p L) :=
    ThetaPushforward.surjective_reduceLine_of_class_eq A_p hcls_eq hred_pow
  exact ThetaPushforward.surjective_pullSections_of_reduceLine L
    (fibreToPlace_isPullback K.val.toRingHom host p) rfl hred_L

/-- **Unconditional base-change specialization surjectivity (`hsurj`) for EVERY prime `p` and EVERY
positive power `n ≥ 1` from ANY ONE global projective embedding `N₀` of ANY multiple
`d₀ • G.principal.line`** (matching `CanonicalStageDivisibilityInputs.stageData` verbatim!). -/
theorem surjective_specialization_of_globalProjectivePower {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    {J₀ : Type} [Finite J₀] {d₀ : ℕ} {N₀ : LineBundle G.principal.group.left J₀}
    (hN₀_emb : N₀.IsProjEmbedding G.principal.group.hom)
    (hN₀_cls : N₀.picClass = d₀ • G.principal.line.picClass)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {n : ℕ} (hn : 0 < n) {I : Type}
    (L : LineBundle (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p).left I)
    (hL_cls : L.picClass = (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p n).picClass) :
    let host := G.principal.model G.parallelogram
    Function.Surjective (pullSections (L := L)
      (M := L.pull (fibreToPlace K.val.toRingHom host p))
      (residue (embValRing (p := p)))
      (fibreToPlace_isPullback K.val.toRingHom host p).w rfl) :=
  surjective_specialization_of_hasTameProjectiveReading G p
    (G.principal.hasTameProjectiveReading_of_globalProjectivePower P s G.uniformisation G.lattice
      (G.hasMarkedThetaPowers P s) hN₀_emb hN₀_cls p)
    hn L hL_cls

/-- **Zero-`hsurj` `OneCopyOffLevelCMTameData` from `OffLevelGlobalPrincipalData` with `[Finite G.I₃]`:**
completely eliminates `hsurj` via `TameThetaSpecialization.surjective_reduceLine_of_tame_embedding` +
`MarkedLieReading.hasTameProjectiveReading_of_globalProjectivePower` on `G.N₃`! -/
theorem OffLevelGlobalPrincipalData.oneCopyCMTameData_of_finite {D : New.Data P}
    {TM : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ} {𝔪 : Modulus D.E}
    (h𝔪 : 𝔪.ideal = .span {D.piM})
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : ¬p ∣ D.M)
    {D_mod : PrincipalThetaModel TM.K}
    {u : Uniformisation ((Over.pullback (complexBase TM.K.val.toRingHom)).obj D_mod.group)
      (InfinitePlace D.E × Unit → ℂ)}
    {lat : u.lattice = realLattice D.E Unit}
    {powers : HasMarkedThetaPowers (E := D.E) D_mod u}
    (hvac :
      let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u lat powers
      (signedChartsOfMarkedUniformisation (P := P) (n := D.towerExp) (σ := TM.K.val.toRingHom)
        (M := D_mod.model par) u lat D_mod.isSection (powers.signedDivisor lat par)).sectionFunction
        D_mod.section = TM.F_vac)
    (G : OffLevelGlobalPrincipalData TM D_mod u lat powers) [Finite G.I₃] :
    Nonempty (OneCopyOffLevelCMTameData TM l 𝔪 p) := by
  let par := D_mod.parallelogramLaw_of_markedThetaPowers P D.towerExp u lat powers
  let : ModuleObj (𝓞 D.E) D_mod.group := G.cmAction
  let M_stage : MarkedPrincipalCMStage P D.towerExp TM.K :=
    { principal := D_mod
      action := G.cmAction
      parallelogram := par
      uniformisation := u
      lattice := lat
      cm_marked := fun a z ↦ by
        have hbc := Variety.isGroupBaseChange_counit (O := 𝓞 D.E)
          (complexBase TM.K.val.toRingHom) (A := D_mod.group)
        change (complexBaseIso TM.K.val.toRingHom).hom ≫
            hbc.pointEquiv (u.expMap (cmActionFock D.E Unit a z)) =
          a • ((complexBaseIso TM.K.val.toRingHom).hom ≫ hbc.pointEquiv (u.expMap z))
        rw [G.u_cm a z, hbc.pointEquiv.map_smul, ModuleObj.comp_smul]
      divisor := powers.signedDivisor lat par }
  have hM_pos : 0 < D.M := lt_of_lt_of_le (by norm_num) (two_le_data_M D)
  let L := (G.globalLevelLine (two_le_data_M D)).pull
    (pullback.fst (D_mod.model par).group.hom (integralBase TM.K.val.toRingHom p))
  have hL_cls : L.picClass = (placeLine TM.K.val.toRingHom (D_mod.model par) p D.M).picClass := by
    have hab : 2 * (exists_two_three_decomp (two_le_data_M D)).choose +
        3 * (exists_two_three_decomp (two_le_data_M D)).choose_spec.choose = D.M :=
      (exists_two_three_decomp (two_le_data_M D)).choose_spec.choose_spec
    have hglob : (G.globalLevelLine (two_le_data_M D)).picClass = (D_mod.line.pow D.M).picClass := by
      dsimp only [OffLevelGlobalPrincipalData.globalLevelLine]
      rw [LineBundle.picClass_mul, LineBundle.picClass_pow, LineBundle.picClass_pow,
        LineBundle.picClass_pow, G.hN₂_class, G.hN₃_class, smul_smul, smul_smul, ← add_nsmul,
        mul_comm _ 2, mul_comm _ 3, hab]
    change ((G.globalLevelLine (two_le_data_M D)).pull
        (pullback.fst D_mod.group.hom (integralBase TM.K.val.toRingHom p))).picClass =
      ((D_mod.line.pow D.M).pull
        (pullback.fst D_mod.group.hom (integralBase TM.K.val.toRingHom p))).picClass
    rw [← Pic.pull_picClass, hglob, Pic.pull_picClass]
  have hsurj := surjective_specialization_of_globalProjectivePower M_stage G.hN₃_emb G.hN₃_class p
    hM_pos L hL_cls
  exact G.oneCopyCMTameData h𝔪 hp hvac hsurj

/-- **Zero-`hsurj` `FixedMarginalFiniteJetImageOffLevel TM` from `OffLevelGlobalPrincipalData` with
`[∀ s, Finite (G s).I₃]`:** specialization surjectivity is discharged unconditionally at every
`(s, D.M, p)` by `TameThetaSpecialization.surjective_reduceLine_of_tame_embedding`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_globalPrincipalData_of_finite
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (prim : ∀ s, IsPrimitiveSection (TM s))
    (D_mod : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D_mod s).group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D_mod s) (u s))
    (hvac : ∀ s : ℕ,
      let par := (D_mod s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D_mod s).model par) (u s) (lat s) (D_mod s).isSection
        ((powers s).signedDivisor (lat s) par)).sectionFunction (D_mod s).section =
        (TM s).F_vac)
    (G : ∀ s : ℕ, OffLevelGlobalPrincipalData (TM s) (D_mod s) (u s) (lat s) (powers s))
    [∀ s, Finite (G s).I₃] :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_oneCopyCMTameData TM prim fun D _ _ _ h𝔪 _p _ _ hp ↦
    (G D.towerExp).oneCopyCMTameData_of_finite h𝔪 hp (hvac D.towerExp)

/-- Shared helper: given two unit-content theta models `TM, TM'` (`v = 1`), any primitive-section
norm witness `c_v` for `TM'` satisfies `‖c_v‖ = 1` and is simultaneously a primitive-section norm
witness for `TM`. -/
private lemma isPrimitiveSection_witness_transfer {s : ℕ} {TM TM' : ERH.ThetaModel P s}
    (hv : TM.v = 1) (hv' : TM'.v = 1) (p : ℕ) [Fact p.Prime] [PadicPlace p] {c_v : ℂ_[p]}
    (hc_le : ∀ x : TM'.K, x ∈ TM'.v → ‖(New.ιₚ (TM'.K.val x) : ℂ_[p])‖ ≤ ‖c_v‖)
    (hc_eq : ∃ x : TM'.K, x ∈ TM'.v ∧ ‖(New.ιₚ (TM'.K.val x) : ℂ_[p])‖ = ‖c_v‖) :
    (∀ x : TM.K, x ∈ TM.v → ‖(New.ιₚ (TM.K.val x) : ℂ_[p])‖ ≤ ‖c_v‖) ∧
      ∃ x : TM.K, x ∈ TM.v ∧ ‖(New.ιₚ (TM.K.val x) : ℂ_[p])‖ = ‖c_v‖ := by
  obtain ⟨hprim'_le, ⟨x₀', hx₀', hx₀'_eq⟩⟩ := isPrimitiveSection_of_v_eq_one hv' p
  have hcv_norm : ‖c_v‖ = 1 := by
    have hge : 1 ≤ ‖c_v‖ := hx₀'_eq ▸ hc_le x₀' hx₀'
    obtain ⟨x, hx, hxeq⟩ := hc_eq
    exact le_antisymm (hxeq ▸ hprim'_le x hx) hge
  obtain ⟨hprim_le, ⟨x₁, hx₁, hx₁_eq⟩⟩ := isPrimitiveSection_of_v_eq_one hv p
  exact ⟨fun x hx ↦ hcv_norm.symm ▸ hprim_le x hx, ⟨x₁, hx₁, hcv_norm.symm ▸ hx₁_eq⟩⟩

/-- **Field-extension invariance of `FixedMarginalFiniteJetImageOffLevel` under `extendField_of_v_eq_one`:**
enables pairing any `TM` (`v = 1`) with `ERH.canonicalCMStage P s (TM s).K` over
`F s ≥ (TM s).K` with ZERO leakage! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_extendField_of_v_eq_one
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (h_ext : FixedMarginalFiniteJetImageOffLevel
      (fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  intro D l hl 𝔪 h𝔪 p _ _ h0 h1 c_v hc_le hc_eq
  obtain ⟨hext_le, hext_eq⟩ := isPrimitiveSection_witness_transfer
    (TM := (TM D.towerExp).extendField_of_v_eq_one (hv D.towerExp) (F D.towerExp) (hKF D.towerExp))
    rfl (hv D.towerExp) p hc_le hc_eq
  exact h_ext D l hl 𝔪 h𝔪 p h0 h1 c_v hext_le hext_eq

/-- **Flagship canonical-stage, ZERO-`hsurj` `FixedMarginalFiniteJetImageOffLevel TM` (`C/END-26`,
matching `ERH.main_of_thetaModel_cubicalSections` Wave 30 verbatim!):**
Composes `carbon-20`'s `TamePrincipalOffLevel.fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts_of_surjective_specialization`
with `erh-20`'s `TameThetaSpecialization.surjective_reduceLine_of_tame_embedding`, `carbon-22`'s
`MarkedPrincipalCMStage.{hasMarkedThetaPowers, extendField_of_v_eq_one}`, and `erh-17`'s
`IntegralCMStage.relativeDimension`:
eliminates ALL of `D_mod, u, lat, powers, par, cube_fib, cmAction, u_cm, N₂, N₃, V₂, V₃, L,
IsLinearSystem, IsAffineOpen, Module.Finite, finrank ≤ n^g`, AND **`hsurj` (specialization
surjectivity)**, leaving ONLY `PrincipalOffLevelLocalChart` + `HasTameProjectiveReading` on `G s`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor).sectionFunction (G s).principal.section =
        (TM s).F_vac)
    (hproj : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p], (G s).principal.HasTameProjectiveReading p)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))
        (G s).principal (G s).parallelogram (G s).uniformisation (G s).lattice
        ((G s).hasMarkedThetaPowers P s) p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  let TM_ext : ∀ s : ℕ, ERH.ThetaModel P s :=
    fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s)
  refine fixedMarginalFiniteJetImageOffLevel_of_extendField_of_v_eq_one TM hv F hKF ?_
  exact @fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelLocalCharts_of_surjective_specialization
    k _ _ _ P TM_ext (fun s ↦ (G s).principal) (fun s ↦ (G s).action)
    (fun s ↦ (G s).uniformisation) (fun s ↦ (G s).lattice)
    (fun s ↦ markedPrincipalCMStage_uniformisation_cm (G s))
    (fun s ↦ (G s).hasMarkedThetaPowers P s)
    (fun s ↦ by
      change (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model _) (G s).uniformisation (G s).lattice
        (G s).principal.isSection _).sectionFunction (G s).principal.section = (TM s).F_vac
      exact hvac s)
    (fun s ↦ isPrimitiveSection_of_v_eq_one (TM := TM_ext s) rfl)
    localCharts
    (fun s p n _ _ hn _ ↦
      surjective_specialization_of_hasTameProjectiveReading (G s) p (hproj s p)
        (lt_of_lt_of_le (by norm_num) hn)
        (placeLine (F s).val.toRingHom ((G s).principal.model (G s).parallelogram) p n) rfl)

/-- **Flagship `h_div_stage`-compatible zero-`hsurj` `FixedMarginalFiniteJetImageOffLevel TM` (`C/END-26`):**
takes ONE global projective embedding `N₀` of ANY multiple `d₀ • (G s).principal.line` (the EXACT
field already present in `CanonicalStageDivisibilityInputs.stageData` on `ERH.main_of_thetaModel_cubicalSections`
Wave 30!) + `PrincipalOffLevelLocalChart`, discharging `FixedMarginalFiniteJetImageOffLevel TM`
with ZERO `hsurj`, ZERO `D_mod/u/lat/powers`, ZERO `N₂/N₃/V₂/V₃/L`, ZERO `Module.Finite`/`finrank`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_of_globalProjectivePower
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor).sectionFunction (G s).principal.section =
        (TM s).F_vac)
    (hN₀ : ∀ s : ℕ,
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle (G s).principal.group.left J₀),
        N₀.IsProjEmbedding (G s).principal.group.hom ∧
        N₀.picClass = d₀ • (G s).principal.line.picClass)
    (    localCharts : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))
        (G s).principal (G s).parallelogram (G s).uniformisation (G s).lattice
        ((G s).hasMarkedThetaPowers P s) p)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts TM hv F hKF G hvac
    (fun s p _ _ ↦ by
      obtain ⟨J₀, _, d₀, N₀, hN₀_emb, hN₀_cls⟩ := hN₀ s
      exact (G s).principal.hasTameProjectiveReading_of_globalProjectivePower P s
        (G s).uniformisation (G s).lattice ((G s).hasMarkedThetaPowers P s) hN₀_emb hN₀_cls p)
    localCharts

/-! ### 6G. Direct Wave-31 (`EF-PLAN-002 M0`) `ERH.canonicalCMStage` / `ERH.canonicalCMStageOver` Producers

Specializes `C/END-26` (`FixedMarginalFiniteJetImageOffLevel TM`) directly onto the ONE shared
`TM`-independent canonical physical stage `ERH.canonicalCMStage P s` and its section-preserving
overfield stage `ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left`
(`GlobalCMModelToTheta.lean`), matching `ERH.main_of_thetaModel_cubicalSections` Wave 31
(`EndpointInputs.lean:294–310`) verbatim! -/

/-- **Wave-31 canonical-stage `FixedMarginalFiniteJetImageOffLevel TM` from
`PrincipalOffLevelIntegralLocalChart` (ZERO `N₀`, ZERO `hproj`, ZERO `hsurj`, ZERO `D_mod/u/lat/powers`!):**
matches `ERH.main_of_thetaModel_cubicalSections` Wave 31 `(TM, hv, hvac)` verbatim via
`ERH.canonicalCMStage` & `ERH.canonicalCMStageOver_sectionFunction_eq`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_canonicalCMStage_integralLocalCharts
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let G := ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      Nonempty (PrincipalOffLevelIntegralLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
        G.principal G.parallelogram G.uniformisation G.lattice
        (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
        p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  let F : ℕ → IntermediateField ℚ ℂ := fun s ↦ ERH.canonicalCMStageField P s ⊔ (TM s).K
  let : ∀ s : ℕ, NumberField (F s) := fun s ↦
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  let G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s) :=
    fun s ↦ ERH.canonicalCMStageOver P s (F s) le_sup_left
  let TM_ext : ∀ s : ℕ, ERH.ThetaModel P s :=
    fun s ↦ (TM s).extendField_of_v_eq_one (hv s) (F s) le_sup_right
  refine fixedMarginalFiniteJetImageOffLevel_of_extendField_of_v_eq_one TM hv F
    (fun _ ↦ le_sup_right) ?_
  exact @fixedMarginalFiniteJetImageOffLevel_of_principalOffLevelIntegralLocalCharts
    k _ _ _ P TM_ext (fun s ↦ (G s).principal) (fun s ↦ (G s).action)
    (fun s ↦ (G s).uniformisation) (fun s ↦ (G s).lattice)
    (fun s ↦ markedPrincipalCMStage_uniformisation_cm (G s))
    (fun s ↦ ERH.canonicalCMStageOver_powers P s (F s) le_sup_left)
    (fun s ↦ by
      have hsec := ERH.canonicalCMStageOver_sectionFunction_eq P s (F s) le_sup_left
      change (G s).chart.sectionFunction (G s).principal.section = (TM s).F_vac
      exact hsec.symm.trans (hvac s))
    (fun s ↦ isPrimitiveSection_of_v_eq_one (TM := TM_ext s) rfl)
    localCharts

/-- **Wave-31 canonical-stage `FixedMarginalFiniteJetImageOffLevel TM` from `PrincipalOffLevelLocalChart`
+ `h_div_stage`'s global projective power `N₀` (ZERO `hsurj`, matching `EndpointInputs.lean:294–310`
verbatim!):** discharges specialization surjectivity at every `(s, n, p)` via `erh-20`
`TameThetaSpecialization` + `MarkedLieReading.hasTameProjectiveReading_of_globalProjectivePower`
directly on `ERH.canonicalCMStageOver`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_canonicalCMStage_localCharts_of_globalProjectivePower
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (hN₀ : ∀ s : ℕ,
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let G := ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      ∃ (J₀ : Type) (_ : Finite J₀) (d₀ : ℕ) (N₀ : LineBundle G.principal.group.left J₀),
        N₀.IsProjEmbedding G.principal.group.hom ∧
        N₀.picClass = d₀ • G.principal.line.picClass)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let G := ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      Nonempty (PrincipalOffLevelLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
        G.principal G.parallelogram G.uniformisation G.lattice
        (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
        p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  let F : ℕ → IntermediateField ℚ ℂ := fun s ↦ ERH.canonicalCMStageField P s ⊔ (TM s).K
  let : ∀ s : ℕ, NumberField (F s) := fun s ↦
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  let G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s) :=
    fun s ↦ ERH.canonicalCMStageOver P s (F s) le_sup_left
  exact fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_of_globalProjectivePower
    TM hv F (fun _ ↦ le_sup_right) G
    (fun s ↦ by
      have hsec := ERH.canonicalCMStageOver_sectionFunction_eq P s (F s) le_sup_left
      change (G s).chart.sectionFunction (G s).principal.section = (TM s).F_vac
      exact hsec.symm.trans (hvac s))
    hN₀ localCharts

/-! ### Section 6H: Shared `IsEtaleChart` Base-Change Pullback & `ERH.JointStageRealization` Bridges

Part of `EF-PLAN-002 C-LOWER-INVERSE`:
1. `isEtaleChart_of_isPullback`: pulls back `IsEtaleChart f V z` across ANY pullback square
   `IsPullback π f' f b` (generalizing `TamePrincipalOffLevel`'s private `pullback.fst` lemma).
2. `JointStageRealization.exists_overfield_groupPullback_and_globalEtaleChart`: transports
   `R.originChartIdx`, `R.originOpen`, `R.originCoords`, `R.originCoords_isEtale`, `R.origin_landsIn`,
   `R.U_reads`, `R.X_reads`, and `line.picClass` from `R.chartStage` (`R.chartField`) to
   `ERH.canonicalCMStageOver P s F hF` for ANY `F ≥ R.model.K` (in particular `R.modelStage`),
   using `carbon-27`'s `ERH.canonicalCMStageOver_signedPullback` & `IsSignedPullback.chartBases`!
3. `JointStageRealization.exists_principalOffLevelLocalChart{,_over}` and
   `JointStageRealization.exists_principalOffLevelLocalChart{,_over}_of_projEmbedding_three`: builds
   `PrincipalOffLevelLocalChart` on `R.modelStage` (or any overfield `F ≥ R.model.K`) at **EVERY**
   prime `p` (INCLUDING `p = 2`, `p = P.d`, ramified, wild — ZERO `hu`, ZERO `3 ≤ p`, ZERO
   `hX_int`, ZERO `hX_det`!), feeding `MarkedStageCubicalFrame` directly at all primes!
   (Note: off-level finite-jet uses the single `TamePrincipalOffLevel` route
   `fixedMarginalFiniteJetImageOffLevel_of_markedStage_globalEtaleChart_and_projEmbedding_over`
   consumed by `EndpointInputs.lean` — no duplicate finite-jet wrapper here.) -/

/-- Pull back an `IsEtaleChart` across ANY pullback square `IsPullback π f' f b`. -/
theorem isEtaleChart_of_isPullback {X' X S' S : Scheme.{0}} {π : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {b : S' ⟶ S} (hp : IsPullback π f' f b) {ι : Type} {V : X.Opens}
    {z : ι → Γ(X, V)} (hz : IsEtaleChart f V z) :
    IsEtaleChart f' (π ⁻¹ᵁ V) (fun i : ι ↦ π.app V (z i)) := by
  intro C D ψ hψ t x l hxV hxf hl
  have hsec_eq (A : CommRingCat) (u : Spec A ⟶ X') (i : ι) :
      PointFn.ofSection (π.app V (z i)) A u = PointFn.ofSection (z i) A (u ≫ π) := by
    by_cases hu : LandsIn u (π ⁻¹ᵁ V)
    · rw [Scheme.Hom.app_eq_appLE]
      exact PointFn.ofSection_appLE π le_rfl (z i) hu
    · have hu' : ¬ LandsIn (u ≫ π) V := fun h ↦ hu (landsIn_preimage.mpr h)
      rw [PointFn.ofSection_eq_zero hu, PointFn.ofSection_eq_zero hu']
  have hl' : ψ ∘ l = (fun s ↦ PointFn.ofSection s D (x ≫ π)) ∘ z := by
    funext i
    have hi := congrFun hl i
    simp only [Function.comp_apply] at hi ⊢
    rw [hi, hsec_eq D x i]
  obtain ⟨y₀, ⟨hy₀_red, hy₀_z⟩, hy₀_uniq⟩ :=
    hz (x ≫ π) l (landsIn_preimage.mp hxV)
      (by rw [Category.assoc, hp.w, ← Category.assoc, hxf, Category.assoc]) hl'
  let y_left : Spec C ⟶ X' := hp.lift y₀.left t y₀.w
  let y : Over.mk t ⟶ Over.mk f' := Over.homMk y_left (hp.lift_snd ..)
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · apply hp.hom_ext
    · change (Spec.map ψ ≫ y_left) ≫ π = x ≫ π
      rw [Category.assoc, hp.lift_fst]
      exact hy₀_red
    · change (Spec.map ψ ≫ y_left) ≫ f' = x ≫ f'
      rw [Category.assoc, hp.lift_snd, hxf]
  · funext i
    simp only [Function.comp_apply]
    rw [hsec_eq C y.left i]
    change PointFn.ofSection (z i) C (y_left ≫ π) = l i
    rw [hp.lift_fst]
    exact congrFun hy₀_z i
  · rintro y' ⟨hy'_red, hy'_z⟩
    let y'₀ : Over.mk (t ≫ b) ⟶ Over.mk f :=
      Over.homMk (y'.left ≫ π) (by
        change (y'.left ≫ π) ≫ f = t ≫ b
        rw [Category.assoc, hp.w, ← Category.assoc]
        exact congrArg (· ≫ b) y'.w)
    have hy'₀_eq : y'₀ = y₀ := hy₀_uniq y'₀ ⟨by
      change Spec.map ψ ≫ y'.left ≫ π = x ≫ π
      rw [← Category.assoc]
      exact congrArg (· ≫ π) hy'_red, by
      funext i
      have hi := congrFun hy'_z i
      simp only [Function.comp_apply] at hi ⊢
      rw [← hi, hsec_eq C y'.left i]
      rfl⟩
    ext1
    apply hp.hom_ext
    · exact (congrArg CommaMorphism.left hy'₀_eq).trans (hp.lift_fst ..).symm
    · exact y'.w.trans (hp.lift_snd ..).symm

/-- Pull back a frozen `M1` `ERH.JointStageRealization P s` from `R.chartStage` (`R.chartField`) to
`B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)` for ANY finite overfield
`F ≥ R.model.K` (in particular `F = R.model.K`, i.e. `R.modelStage`!): constructs the group
base-change pullback `π : B.principal.group ⟶ R.chartStage.principal.group`, `line.picClass`
pullback, and pulled-back global étale chart `(i₀, V_F, z_F)` preserving `V_F ≤ opens i₀`,
`IsEtaleChart`, `LandsIn 0 V_F`, `U_reads`, and `X_reads`. -/
theorem JointStageRealization.exists_overfield_groupPullback_and_globalEtaleChart
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F) :
    let hCF : R.chartField ≤ F := R.chartField_le_modelK.trans hKF
    let hF : ERH.canonicalCMStageField P s ≤ F := R.le_modelK.trans hKF
    let A := R.chartStage
    let B := ERH.canonicalCMStageOver P s F hF
    letI := A.action
    letI := B.action
    let chartB := signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := F.val.toRingHom)
      (M := B.principal.model B.parallelogram) B.uniformisation B.lattice
      B.principal.isSection B.divisor
    ∃ (π : (Over.map (specMap (ringOfIntegersIncl hCF))).obj B.principal.group ⟶ A.principal.group)
      (i₀ : B.principal.chart) (V_F : B.principal.group.left.Opens)
      (z_F : P.Φ s → Γ(B.principal.group.left, V_F)),
      IsPullback π.left B.principal.group.hom A.principal.group.hom
        (specMap (ringOfIntegersIncl hCF)) ∧
      B.principal.line.picClass = New.Pic.pull π.left A.principal.line.picClass ∧
      V_F ≤ B.principal.line.opens i₀ ∧
      IsEtaleChart B.principal.group.hom V_F z_F ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ B.principal.group).left V_F ∧
      (∀ v : P.Φ s → ℂ,
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v (R.model.U.map R.model.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            chartB.basis (fun y ↦ R.model.s_upper y.1 * (c * v y.1)) i₀ / chartB.basis 0 i₀)) ∧
      (∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        MvPowerSeries.rename (fun _ : P.Φ s ↦ ())
            (MvPowerSeries.rescale v ((R.model.X j).map R.model.K.val.toRingHom)) =
          New.taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z_F j) _ (chartB.point (fun y ↦ R.model.s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z_F j) _ (chartB.point 0))) := by
  intro hCF hF A B chartB
  let G := ERH.canonicalCMStage P s
  let _ := G.action
  let _ := A.action
  let _ := B.action
  have hsec_nz : G.chart.sectionFunction G.principal.section ≠ 0 := by
    let _ : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    let _ : PadicPlace 2 := ⟨New.complexToCp (New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl
      (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
    obtain ⟨γ, hγ⟩ := G.exists_unit_ratShift P s 2
    intro hz
    rw [hz, map_zero] at hγ
    exact zero_ne_one (by simpa only [Pi.zero_apply, map_zero, norm_zero] using hγ)
  obtain ⟨πA, cartA, hpicA, hmarkA, eA, hopensA, -, hvalA⟩ :=
    ERH.canonicalCMStageOver_signedPullback P s R.chartField R.le_chartField
  obtain ⟨πB, cartB, hpicB, hmarkB, eB, hopensB, -, hvalB⟩ :=
    ERH.canonicalCMStageOver_signedPullback P s F hF
  change A.principal.line.picClass = New.Pic.pull πA.left G.principal.line.picClass at hpicA
  change B.principal.line.picClass = New.Pic.pull πB.left G.principal.line.picClass at hpicB
  change ∀ z, A.chart.point z ≫ πA.left = G.chart.point z at hmarkA
  change ∀ z, B.chart.point z ≫ πB.left = G.chart.point z at hmarkB
  change ∀ i, A.principal.line.opens i = πA.left ⁻¹ᵁ G.principal.line.opens (eA i) at hopensA
  change ∀ i, B.principal.line.opens i = πB.left ⁻¹ᵁ G.principal.line.opens (eB i) at hopensB
  change ∀ i C x, A.principal.section i C x = G.principal.section (eA i) C (x ≫ πA.left) at hvalA
  change ∀ i C x, B.principal.section i C x = G.principal.section (eB i) C (x ≫ πB.left) at hvalB
  have hbase_comp : specMap (ringOfIntegersIncl hCF) ≫ specMap (ringOfIntegersIncl R.le_chartField) =
      specMap (ringOfIntegersIncl hF) := by
    rw [← Spec.map_comp]
    rfl
  obtain ⟨π, cart, hcomp⟩ :=
    @IsGroupBaseChange.exists_factorThrough _ _ _ (𝓞 (P.E s)) _ _ _ _
      G.principal.group _ G.action A.principal.group _ A.action B.principal.group _ B.action
      πA cartA πB cartB hbase_comp
  have hpic : B.principal.line.picClass = New.Pic.pull π.left A.principal.line.picClass := by
    rw [hpicB, hpicA, ← hcomp]
    exact New.Pic.pull_comp (p := πA.left) (q := π.left) G.principal.line.picClass
  let _ : ModuleObj (𝓞 (P.E s))
      (MarkedPrincipalCMStage.toIntegralCMStage P s (ERH.canonicalCMStage P s)).principal.group :=
    G.action
  let _ : ModuleObj (𝓞 (P.E s))
      (MarkedPrincipalCMStage.toIntegralCMStage P s
        (ERH.canonicalCMStageOver P s R.chartField R.le_chartField)).principal.group :=
    A.action
  have hcartA_pb : IsPullback πA.left A.principal.group.hom G.principal.group.hom
      (specMap (ringOfIntegersIncl R.le_chartField)) := cartA.isPullback
  have hmark_AB (w : P.Φ s × Unit → ℂ) :
      B.chart.point w ≫ (π.left : B.principal.group.left ⟶ A.principal.group.left) =
        A.chart.point w := by
    let πL : B.principal.group.left ⟶ A.principal.group.left := π.left
    let πAL : A.principal.group.left ⟶ G.principal.group.left := πA.left
    let πBL : B.principal.group.left ⟶ G.principal.group.left := πB.left
    have hcompL : πL ≫ πAL = πBL := hcomp
    have hmarkAL : A.chart.point w ≫ πAL = G.chart.point w := hmarkA w
    have hmarkBL : B.chart.point w ≫ πBL = G.chart.point w := hmarkB w
    have hcart_w : πL ≫ A.principal.group.hom =
        B.principal.group.hom ≫ specMap (ringOfIntegersIncl hCF) := cart.isPullback.w
    apply hcartA_pb.hom_ext
    · change (B.chart.point w ≫ πL) ≫ πAL = A.chart.point w ≫ πAL
      exact (Category.assoc _ _ _).trans ((congrArg (B.chart.point w ≫ ·) hcompL).trans
        (hmarkBL.trans hmarkAL.symm))
    · have hB_hom : B.chart.point w ≫ B.principal.group.hom =
          New.Arakelov.complexBase F.val.toRingHom := by
        have hwB := ((Over.mapPullbackAdj (New.Arakelov.complexBase F.val.toRingHom)).counit.app
          B.principal.group).w
        change ((Over.mapPullbackAdj (New.Arakelov.complexBase F.val.toRingHom)).counit.app
          B.principal.group).left ≫ B.principal.group.hom =
          ((Over.pullback (New.Arakelov.complexBase F.val.toRingHom)).obj B.principal.group).hom ≫
            New.Arakelov.complexBase F.val.toRingHom at hwB
        change (B.uniformisation.expMap w).left ≫
          (((Over.mapPullbackAdj (New.Arakelov.complexBase F.val.toRingHom)).counit.app
            B.principal.group).left ≫ B.principal.group.hom) = _
        rw [hwB, ← Category.assoc]
        have hwe := (B.uniformisation.expMap w).w
        change (B.uniformisation.expMap w).left ≫
          ((Over.pullback (New.Arakelov.complexBase F.val.toRingHom)).obj B.principal.group).hom =
          𝟙 (Spec (CommRingCat.of ℂ)) at hwe
        rw [hwe]
        exact Category.id_comp _
      have hA_hom : A.chart.point w ≫ A.principal.group.hom =
          New.Arakelov.complexBase R.chartField.val.toRingHom := by
        have hwA := ((Over.mapPullbackAdj (New.Arakelov.complexBase R.chartField.val.toRingHom)).counit.app
          A.principal.group).w
        change ((Over.mapPullbackAdj (New.Arakelov.complexBase R.chartField.val.toRingHom)).counit.app
          A.principal.group).left ≫ A.principal.group.hom =
          ((Over.pullback (New.Arakelov.complexBase R.chartField.val.toRingHom)).obj
            A.principal.group).hom ≫ New.Arakelov.complexBase R.chartField.val.toRingHom at hwA
        change (A.uniformisation.expMap w).left ≫
          (((Over.mapPullbackAdj (New.Arakelov.complexBase R.chartField.val.toRingHom)).counit.app
            A.principal.group).left ≫ A.principal.group.hom) = _
        rw [hwA, ← Category.assoc]
        have hwe := (A.uniformisation.expMap w).w
        change (A.uniformisation.expMap w).left ≫
          ((Over.pullback (New.Arakelov.complexBase R.chartField.val.toRingHom)).obj
            A.principal.group).hom = 𝟙 (Spec (CommRingCat.of ℂ)) at hwe
        rw [hwe]
        exact Category.id_comp _
      have hbase_cpx : New.Arakelov.complexBase F.val.toRingHom ≫ specMap (ringOfIntegersIncl hCF) =
          New.Arakelov.complexBase R.chartField.val.toRingHom := by
        rw [New.Arakelov.complexBase, New.Arakelov.complexBase, ← Spec.map_comp]
        rfl
      change (B.chart.point w ≫ πL) ≫ A.principal.group.hom = A.chart.point w ≫ A.principal.group.hom
      exact (Category.assoc _ _ _).trans ((congrArg (B.chart.point w ≫ ·) hcart_w).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ specMap (ringOfIntegersIncl hCF)) hB_hom).trans
          (hbase_cpx.trans hA_hom.symm))))
  let i₀ : B.principal.chart := eB.symm (eA R.originChartIdx)
  let V_F : B.principal.group.left.Opens := π.left ⁻¹ᵁ R.originOpen
  let z_F : P.Φ s → Γ(B.principal.group.left, V_F) := fun j ↦ π.left.app R.originOpen (R.originCoords j)
  have hV_le : V_F ≤ B.principal.line.opens i₀ := by
    have h1 : V_F ≤ π.left ⁻¹ᵁ A.principal.line.opens R.originChartIdx := fun p hp ↦
      R.originOpen_le_line hp
    have h2 : π.left ⁻¹ᵁ A.principal.line.opens R.originChartIdx = B.principal.line.opens i₀ := by
      rw [hopensA R.originChartIdx, hopensB i₀]
      simp only [i₀, Equiv.apply_symm_apply]
      ext p
      change (π.left.base p) ∈ πA.left ⁻¹ᵁ G.principal.line.opens (eA R.originChartIdx) ↔
        p ∈ πB.left ⁻¹ᵁ G.principal.line.opens (eA R.originChartIdx)
      rw [← hcomp]
      rfl
    exact h2 ▸ h1
  have hz_F : IsEtaleChart B.principal.group.hom V_F z_F :=
    isEtaleChart_of_isPullback cart.isPullback R.originCoords_isEtale
  have h0_comp : (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ B.principal.group).left ≫ π.left =
      specMap (ringOfIntegersIncl hCF) ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ A.principal.group).left := by
    have h1 : (Over.map (specMap (ringOfIntegersIncl hCF))).map
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ B.principal.group) ≫ π =
        (0 : (Over.map (specMap (ringOfIntegersIncl hCF))).obj
          (Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F))))) ⟶ A.principal.group) :=
      (cart.linear (U := Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))))).map_zero
    have h2 : (Over.homMk (specMap (ringOfIntegersIncl hCF)) (by simp) :
        (Over.map (specMap (ringOfIntegersIncl hCF))).obj
          (Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F))))) ⟶
          Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField))))) ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ A.principal.group) = 0 :=
      AddMonObj.comp_zero _
    exact congrArg CommaMorphism.left (h1.trans h2.symm)
  have h0_VF : LandsIn (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 F)))) ⟶ B.principal.group).left V_F := by
    refine landsIn_preimage.mpr ?_
    rw [h0_comp]
    exact R.origin_landsIn.comp _
  have hchartB_eq : chartB = B.chart := B.chart_eq_signedCharts_of_hasMarkedThetaPowers P s
  have h0_A_open : LandsIn (A.chart.point 0) (A.principal.line.opens R.originChartIdx) := by
    have h0_cpx : A.chart.point 0 = New.Arakelov.complexBase R.chartField.val.toRingHom ≫
        (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ A.principal.group).left := by
      have hlin := (New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
        (New.Arakelov.complexBase R.chartField.val.toRingHom) (A := A.principal.group)).linear
        (U := Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))
      have h0e : A.uniformisation.expMap 0 = 0 := A.uniformisation.expMap.map_zero
      change (A.uniformisation.expMap 0).left ≫
        ((Over.mapPullbackAdj (New.Arakelov.complexBase R.chartField.val.toRingHom)).counit.app
          A.principal.group).left = _
      rw [h0e]
      have h1 : (Over.map (New.Arakelov.complexBase R.chartField.val.toRingHom)).map
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
            (Over.pullback (New.Arakelov.complexBase R.chartField.val.toRingHom)).obj A.principal.group) ≫
          (Over.mapPullbackAdj (New.Arakelov.complexBase R.chartField.val.toRingHom)).counit.app
            A.principal.group =
          (0 : (Over.map (New.Arakelov.complexBase R.chartField.val.toRingHom)).obj
            (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) ⟶ A.principal.group) := hlin.map_zero
      have h2 : (Over.homMk (New.Arakelov.complexBase R.chartField.val.toRingHom) (by simp) :
          (Over.map (New.Arakelov.complexBase R.chartField.val.toRingHom)).obj
            (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) ⟶
            Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField))))) ≫
          (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 R.chartField)))) ⟶ A.principal.group) = 0 :=
        AddMonObj.comp_zero _
      exact congrArg CommaMorphism.left (h1.trans h2.symm)
    rw [h0_cpx]
    exact (R.origin_landsIn.mono R.originOpen_le_line).comp _
  -- Show `B.chart.basis w i₀ = A.chart.basis w R.originChartIdx` on `B.principal.line.opens i₀`.
  have hsub_opens : B.principal.line.opens i₀ = π.left ⁻¹ᵁ A.principal.line.opens R.originChartIdx := by
    rw [hopensA R.originChartIdx, hopensB i₀]
    simp only [i₀, Equiv.apply_symm_apply]
    ext p
    change p ∈ πB.left ⁻¹ᵁ G.principal.line.opens (eA R.originChartIdx) ↔
      (π.left.base p) ∈ πA.left ⁻¹ᵁ G.principal.line.opens (eA R.originChartIdx)
    rw [← hcomp]
    rfl
  have htheta_an : Differentiable ℂ (G.chart.sectionFunction G.principal.section) :=
    (ERH.VacuumDescent.isThetaFunction_iff_ahMultiplier.mp
      (G.chart.isThetaFunction G.principal.isSection)).1
  have hsecA_eq := ERH.canonicalCMStageOver_sectionFunction_eq P s R.chartField R.le_chartField
  have hsecB_eq := ERH.canonicalCMStageOver_sectionFunction_eq P s F hF
  have hbasis_eq : ∀ w, LandsIn (B.chart.point w) (B.principal.line.opens i₀) →
      B.chart.basis w i₀ = A.chart.basis w R.originChartIdx := by
    intro w hwB
    have hwA : LandsIn (A.chart.point w) (A.principal.line.opens R.originChartIdx) :=
      hmark_AB w ▸ landsIn_preimage.mp (hsub_opens ▸ hwB)
    have hhitA (u) (hu : LandsIn (A.chart.point u) (A.principal.line.opens R.originChartIdx)) :
        LandsIn (G.chart.point u) (G.principal.line.opens (eA R.originChartIdx)) :=
      hmarkA u ▸ landsIn_preimage.mp ((hopensA R.originChartIdx) ▸ hu)
    have hhitB (u) (hu : LandsIn (B.chart.point u) (B.principal.line.opens i₀)) :
        LandsIn (G.chart.point u) (G.principal.line.opens (eA R.originChartIdx)) := by
      have h1 : LandsIn (G.chart.point u) (G.principal.line.opens (eB i₀)) :=
        hmarkB u ▸ landsIn_preimage.mp ((hopensB i₀) ▸ hu)
      simpa only [i₀, Equiv.apply_symm_apply] using h1
    have hAG : A.chart.basis w R.originChartIdx = G.chart.basis w (eA R.originChartIdx) := by
      apply ERH.VacuumDescent.CubicalFibreModel.cancel_off_divisor htheta_an hsec_nz
        (A.chart.analytic w R.originChartIdx hwA).continuousAt
        (G.chart.analytic w (eA R.originChartIdx) (hhitA w hwA)).continuousAt
      filter_upwards [(A.chart.holomorphic w (A.principal.isSection.1 R.originChartIdx) hwA).1] with u hu nz
      have hbase := G.chart.sectionFunction_eq G.principal.isSection (hhitA u hu)
      have hext := A.chart.sectionFunction_eq A.principal.isSection hu
      have hval := (hvalA R.originChartIdx (CommRingCat.of ℂ) (A.chart.point u)).trans
        (congrArg (G.principal.section (eA R.originChartIdx) (CommRingCat.of ℂ)) (hmarkA u))
      rw [hval] at hext
      exact mul_right_cancel₀ (right_ne_zero_of_mul (hbase ▸ nz))
        (hext.symm.trans ((congrFun hsecA_eq u).symm.trans hbase))
    have hBG : B.chart.basis w i₀ = G.chart.basis w (eA R.originChartIdx) := by
      apply ERH.VacuumDescent.CubicalFibreModel.cancel_off_divisor htheta_an hsec_nz
        (B.chart.analytic w i₀ hwB).continuousAt
        (G.chart.analytic w (eA R.originChartIdx) (hhitB w hwB)).continuousAt
      filter_upwards [(B.chart.holomorphic w (B.principal.isSection.1 i₀) hwB).1] with u hu nz
      have hbase := G.chart.sectionFunction_eq G.principal.isSection (hhitB u hu)
      have hext := B.chart.sectionFunction_eq B.principal.isSection hu
      have hval := (hvalB i₀ (CommRingCat.of ℂ) (B.chart.point u)).trans
        (congrArg (G.principal.section (eB i₀) (CommRingCat.of ℂ)) (hmarkB u))
      simp only [i₀, Equiv.apply_symm_apply] at hval
      rw [hval] at hext
      exact mul_right_cancel₀ (right_ne_zero_of_mul (hbase ▸ nz))
        (hext.symm.trans ((congrFun hsecB_eq u).symm.trans hbase))
    exact hBG.trans hAG.symm
  refine ⟨π, i₀, V_F, z_F, cart.isPullback, hpic, hV_le, hz_F, h0_VF, ?_, ?_⟩
  · intro v
    rw [hchartB_eq, R.U_reads v]
    have h0B : LandsIn (B.chart.point 0) (B.principal.line.opens i₀) := by
      rw [hsub_opens]
      exact landsIn_preimage.mpr ((hmark_AB 0).symm ▸ h0_A_open)
    let line (c : ℂ) (y : P.Φ s × Unit) := R.model.s_upper y.1 * (c * v y.1)
    have cont : Continuous line := by dsimp [line]; fun_prop
    have line0 : line 0 = 0 := by ext y; simp [line]
    have near := (B.chart.holomorphic 0 (B.principal.isSection.1 i₀) h0B).1
    have tend : Filter.Tendsto line (nhds 0) (nhds 0) := line0 ▸ cont.tendsto 0
    apply taylorAtZero_eq_of_germ
    filter_upwards [tend.eventually near] with c hc
    exact (congrArg₂ (· / ·) (hbasis_eq (line c) hc) (hbasis_eq 0 h0B)).symm
  · intro j v
    rw [hchartB_eq, R.X_reads j v]
    congr 1
    funext c
    have hsec_pt (w : P.Φ s × Unit → ℂ) :
        PointFn.ofSection (z_F j) (CommRingCat.of ℂ) (B.chart.point w) =
          PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ) (A.chart.point w) := by
      by_cases hw : LandsIn (B.chart.point w) V_F
      · have happ : z_F j = π.left.appLE R.originOpen V_F le_rfl (R.originCoords j) :=
          congrArg (fun φ : Γ(A.principal.group.left, R.originOpen) ⟶ Γ(B.principal.group.left, V_F) ↦
            φ (R.originCoords j)) (Scheme.Hom.app_eq_appLE (f := π.left) (U := R.originOpen))
        rw [happ, PointFn.ofSection_appLE π.left le_rfl (R.originCoords j) hw]
        exact congrArg (PointFn.ofSection (R.originCoords j) (CommRingCat.of ℂ)) (hmark_AB w)
      · have hw' : ¬ LandsIn (A.chart.point w) R.originOpen := fun h ↦
          hw (landsIn_preimage.mpr ((hmark_AB w).symm ▸ h))
        exact (PointFn.ofSection_eq_zero hw (z_F j)).trans
          (PointFn.ofSection_eq_zero hw' (R.originCoords j)).symm
    rw [hsec_pt, hsec_pt]
    rfl

/-- Construct `PrincipalOffLevelLocalChart` on `R.modelStage` at **EVERY** prime `p` (INCLUDING
`p = 2`, `p = P.d`, split, inert, ramified, wild — ZERO `hu`, ZERO `3 ≤ p`, ZERO `(hX_int, hX_det)`!)
directly from a frozen `M1` `ERH.JointStageRealization P s` + special-fibre degree-3 tangent
separation `sepTan₃` on `R.modelStage`! -/
theorem JointStageRealization.exists_principalOffLevelLocalChart
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ : SeparatesTangentAtZero
      (specialFibre R.model.K.val.toRingHom (R.modelStage.principal.model R.modelStage.parallelogram) p)
      (((R.modelStage.principal.model R.modelStage.parallelogram).line.pull
        (fibreMap R.model.K.val.toRingHom
          (R.modelStage.principal.model R.modelStage.parallelogram) p)).pow 3)) :
    Nonempty (PrincipalOffLevelLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) := by
  obtain ⟨_, i₀, V_K, z_K, _, _, hV_le, hz_K, h0_V, hU_reads, hX_reads⟩ :=
    JointStageRealization.exists_overfield_groupPullback_and_globalEtaleChart R R.model.K le_rfl
  exact ⟨principalOffLevelLocalChart_of_globalEtaleChart R.model
    R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
    R.modelStage.lattice R.modelStage_powers i₀ V_K hV_le z_K hz_K h0_V hU_reads hX_reads p sepTan₃⟩

/-- Variant of `JointStageRealization.exists_principalOffLevelLocalChart` over any overfield
`F ≥ R.model.K` on `R.model.extendField_of_v_eq_one R.v_eq_one F hKF` and
`ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)` — matching
`MarkedStageCubicalFrame.hasCubicalFrameAt_and_endomorphisms_of_principalOffLevelLocalChart`
verbatim for ALL primes `p` (INCLUDING `p = 2`!) with ZERO `hu`, ZERO `3 ≤ p`, ZERO `(hX_int, hX_det)`. -/
theorem JointStageRealization.exists_principalOffLevelLocalChart_over
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
      SeparatesTangentAtZero
        (specialFibre F.val.toRingHom (B.principal.model B.parallelogram) p)
        (((B.principal.model B.parallelogram).line.pull
          (fibreMap F.val.toRingHom (B.principal.model B.parallelogram) p)).pow 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) := by
  intro B
  obtain ⟨_, i₀, V_F, z_F, _, _, hV_le, hz_F, h0_V, hU_reads, hX_reads⟩ :=
    JointStageRealization.exists_overfield_groupPullback_and_globalEtaleChart R F hKF
  exact ⟨principalOffLevelLocalChart_of_globalEtaleChart
    (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
    B.principal B.parallelogram B.uniformisation B.lattice (B.hasMarkedThetaPowers P s)
    i₀ V_F hV_le z_F hz_F h0_V
    (fun v ↦ by
      rw [show (R.model.extendField_of_v_eq_one R.v_eq_one F hKF).U.map
          (R.model.extendField_of_v_eq_one R.v_eq_one F hKF).K.val.toRingHom =
          R.model.U.map R.model.K.val.toRingHom
        from ERH.ThetaModel.extendField_of_v_eq_one_map_U R.model R.v_eq_one F hKF]
      exact hU_reads v)
    (fun j v ↦ by
      rw [show ((R.model.extendField_of_v_eq_one R.v_eq_one F hKF).X j).map
          (R.model.extendField_of_v_eq_one R.v_eq_one F hKF).K.val.toRingHom =
          (R.model.X j).map R.model.K.val.toRingHom
        from ERH.ThetaModel.extendField_of_v_eq_one_map_X R.model R.v_eq_one F hKF j]
      exact hX_reads j v)
    p sepTan₃⟩

/-- Shared helper: pull a global degree-3 projective embedding `N₃` on `R.chartStage` to
`SeparatesTangentAtZero` on the special fibre of `ERH.canonicalCMStageOver P s F`. -/
private theorem separatesTangentAtZero_three_over_of_projEmbedding
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    {I₃ : Type} (N₃ : LineBundle R.chartStage.principal.group.left I₃)
    (hN₃_pic : N₃.picClass = 3 • R.chartStage.principal.line.picClass)
    (hN₃_emb : N₃.IsProjEmbedding R.chartStage.principal.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    let host := B.principal.model B.parallelogram
    SeparatesTangentAtZero (specialFibre F.val.toRingHom host p)
      (((host.line.pull (fibreMap F.val.toRingHom host p)).pow 3)) := by
  intro B host
  obtain ⟨π, _, _, _, hpb, hpic, _, _, _, _, _⟩ :=
    JointStageRealization.exists_overfield_groupPullback_and_globalEtaleChart R F hKF
  let N₃_B : LineBundle B.principal.group.left I₃ := N₃.pull π.left
  have hN₃_B_emb : N₃_B.IsProjEmbedding B.principal.group.hom := hN₃_emb.of_isPullback hpb
  have hN₃_B_pic : N₃_B.picClass = 3 • B.principal.line.picClass := by
    change New.Pic.pull π.left N₃.picClass = _
    rw [hN₃_pic, map_nsmul, ← hpic]
  let V₃ := N₃_B.pull (fibreMap F.val.toRingHom host p)
  have hV₃_emb : V₃.IsProjEmbedding (specialFibre F.val.toRingHom host p).hom :=
    hN₃_B_emb.of_isPullback
      (IsPullback.of_hasPullback host.group.hom (residueBase F.val.toRingHom p))
  have hV₃_class :
      ((host.line.pull (fibreMap F.val.toRingHom host p)).pow 3).picClass = V₃.picClass := by
    rw [LineBundle.picClass_pow, ← Pic.pull_picClass, ← map_nsmul]
    exact (congrArg (Pic.pull (fibreMap F.val.toRingHom host p)) hN₃_B_pic).symm.trans
      (Pic.pull_picClass ..)
  exact separatesTangentAtZero_of_projEmbedding (specialFibre F.val.toRingHom host p)
    ((host.line.pull (fibreMap F.val.toRingHom host p)).pow 3) V₃ hV₃_class hV₃_emb

/-- **ZERO-`sepTan₃` all-prime `PrincipalOffLevelLocalChart` over any overfield `F ≥ R.model.K`:**
derives `sepTan₃` automatically at EVERY prime `p` (INCLUDING `p = 2`, `p = P.d`, split, inert,
ramified, wild — ZERO `hu`, ZERO `3 ≤ p`, ZERO `hX_int`, ZERO `hX_det`!) from a global projective
embedding `N₃` of `3 • R.chartStage.principal.line` on `R.chartStage.principal.group`, directly
feeding `MarkedStageCubicalFrame.hasCubicalFrameAt_and_endomorphisms_of_principalOffLevelLocalChart`! -/
theorem JointStageRealization.exists_principalOffLevelLocalChart_over_of_projEmbedding_three
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    {I₃ : Type} (N₃ : LineBundle R.chartStage.principal.group.left I₃)
    (hN₃_pic : N₃.picClass = 3 • R.chartStage.principal.line.picClass)
    (hN₃_emb : N₃.IsProjEmbedding R.chartStage.principal.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelLocalChart_over R F hKF p
    (separatesTangentAtZero_three_over_of_projEmbedding R F hKF N₃ hN₃_pic hN₃_emb p)

/-- **ZERO-`sepTan₃` all-prime `PrincipalOffLevelLocalChart` on `R.modelStage`:**
specialization of `JointStageRealization.exists_principalOffLevelLocalChart_over_of_projEmbedding_three`
at `F = R.model.K` (ZERO `hu`, ZERO `3 ≤ p`, ZERO `hX_int`, ZERO `hX_det` at ALL primes incl.
ramified primes and `p = 2`!). -/
theorem JointStageRealization.exists_principalOffLevelLocalChart_of_projEmbedding_three
    {s : ℕ} (R : ERH.JointStageRealization P s)
    {I₃ : Type} (N₃ : LineBundle R.chartStage.principal.group.left I₃)
    (hN₃_pic : N₃.picClass = 3 • R.chartStage.principal.line.picClass)
    (hN₃_emb : N₃.IsProjEmbedding R.chartStage.principal.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Nonempty (PrincipalOffLevelLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelLocalChart R p
    (separatesTangentAtZero_three_over_of_projEmbedding R R.model.K le_rfl N₃ hN₃_pic hN₃_emb p)

end OneCopyOffLevelPrincipalReduction

/-! ### Section 6I: Shared `C-LOWER-INVERSE` Field, Coordinate-Change, & Frame-Unit Transport of Actual Integral Lower Modules

Powered exclusively by the single shared `TamePrincipalOffLevel.exists_formalInverse_of_isUnit_det_jacobian`
(zero duplicate formal-inverse definitions):
1. **Ring-level `jetFrameLattice` transport:** `jetFrameLattice_of_twoSidedInverse`,
   `jetFrameLattice_of_integralCoordChange`, `jetFrameLattice_of_integralCoordAndFrameChange`.
2. **Actual 12-copy power-one lower modules (`powerOneFormalModule` & `powerOneMarginalImage`):**
   `powerOneFormalModule_eq_of_integralCoordAndFrameChange` and
   `powerOneMarginalImage_eq_of_integralCoordAndFrameChange` across arbitrary integral coordinate
   changes `H` (`IsUnit (jacobianMatrix H).det`) and integral frame units `w` (`IsUnit (constantCoeff w)`).
3. **Actual indicator span & finite-jet lower modules (`nativeIndicatorSpan`,
   `FixedMarginalFiniteJetImageAt`, `FixedMarginalFiniteJetImageOffLevel`,
   `FixedMarginalFiniteJetImage`):** exact preservation under unit-norm `a`-rescaling, matching
   `s_upper`, and integral `(H, w)`.
4. **Actual H.1 lower modules (`H1LocalFormalModuleBound`, `H1FormalModuleAttainment`,
   `AllDataH1LocalFormalModuleBound`):** exact transport across arbitrary per-prime integral `(H, w)`.
5. **Direct `M-NORMALIZE` (`MarkedThetaPowersCube` §11 `rescaleField_of_v_eq_one_unit`) transport
   suite:** exact preservation of every integral lower module under field extension + global-unit
   vacuum rescaling. -/

section LowerModuleCoordAndFieldTransport

open MvPowerSeries NumberField New New.JetModuleCriterion

private lemma rename_subst_eq {σ τ R : Type*} [Finite σ] [CommRing R] (e : σ → τ)
    [Filter.TendstoCofinite e] {g : σ → MvPowerSeries σ R} (hg0 : ∀ i, constantCoeff (g i) = 0)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.rename e (f.subst g) = f.subst (fun i ↦ MvPowerSeries.rename e (g i)) := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hg0) (.X_comp e)]
  congr 1
  funext i
  exact (MvPowerSeries.rename_eq_subst e (g i)).symm

private lemma subst_rename_eq {σ τ R : Type*} [CommRing R] (e : σ → τ) [Filter.TendstoCofinite e]
    {T : τ → MvPowerSeries τ R} (hT : HasSubst T) (f : MvPowerSeries σ R) :
    (MvPowerSeries.rename e f).subst T = f.subst (fun i ↦ T (e i)) := by
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (.X_comp e) hT]
  congr 1
  funext i
  exact MvPowerSeries.subst_X hT (e i)

/-- **Two-sided formal-inverse invariance of `jetFrameLattice`:**
if `T' = H(T)` for two-sided formal inverses `(H, H_inv)` over `R` (`constantCoeff = 0`), then
`jetFrameLattice (R := R) d f hT'0 = jetFrameLattice (R := R) d f hT0`. -/
theorem jetFrameLattice_of_twoSidedInverse {X R K : Type*} [Finite X] [CommRing R] [CommRing K]
    [Algebra R K] (d : ℕ) (f : MvPowerSeries X K) {T T' : X → MvPowerSeries X K}
    (hT0 : ∀ i, constantCoeff (T i) = 0) (hT'0 : ∀ i, constantCoeff (T' i) = 0)
    (H H_inv : X → MvPowerSeries X R)
    (hH0 : ∀ i, constantCoeff (H i) = 0) (hH_inv0 : ∀ i, constantCoeff (H_inv i) = 0)
    (hH_left : ∀ i, (H_inv i).subst H = MvPowerSeries.X i)
    (hT'_eq : ∀ i, T' i = ((H i).map (algebraMap R K)).subst T) :
    jetFrameLattice (R := R) d f hT'0 = jetFrameLattice (R := R) d f hT0 := by
  have hH_sub : HasSubst H := hasSubst_of_constantCoeff_zero hH0
  have hH_inv_sub : HasSubst H_inv := hasSubst_of_constantCoeff_zero hH_inv0
  have hH_K0 : ∀ i, constantCoeff ((H i).map (algebraMap R K)) = 0 := fun i ↦ by
    rw [constantCoeff_map, hH0 i, map_zero]
  have hH_inv_K0 : ∀ i, constantCoeff ((H_inv i).map (algebraMap R K)) = 0 := fun i ↦ by
    rw [constantCoeff_map, hH_inv0 i, map_zero]
  have hH_K_sub : HasSubst (fun i ↦ (H i).map (algebraMap R K)) := hasSubst_of_constantCoeff_zero hH_K0
  have hH_inv_K_sub : HasSubst (fun i ↦ (H_inv i).map (algebraMap R K)) :=
    hasSubst_of_constantCoeff_zero hH_inv_K0
  have hT_sub : HasSubst T := hasSubst_of_constantCoeff_zero hT0
  have hT'_sub : HasSubst T' := hasSubst_of_constantCoeff_zero hT'0
  have hT_from_T' : ∀ i, T i = ((H_inv i).map (algebraMap R K)).subst T' := fun i ↦ by
    rw [show T' = fun j ↦ ((H j).map (algebraMap R K)).subst T from funext hT'_eq,
      ← subst_comp_subst_apply hH_K_sub hT_sub, ← map_subst hH_sub, hH_left i, map_X, subst_X hT_sub]
  apply le_antisymm
  · rintro _ ⟨h, rfl⟩
    refine ⟨h.subst H, ?_⟩
    change jetTrunc d (f * ((h.subst H).map (algebraMap R K)).subst T) =
      jetTrunc d (f * (h.map (algebraMap R K)).subst T')
    rw [map_subst hH_sub, subst_comp_subst_apply hH_K_sub hT_sub,
      show (fun i ↦ ((H i).map (algebraMap R K)).subst T) = T' from funext fun i ↦ (hT'_eq i).symm]
  · rintro _ ⟨h, rfl⟩
    refine ⟨h.subst H_inv, ?_⟩
    change jetTrunc d (f * ((h.subst H_inv).map (algebraMap R K)).subst T') =
      jetTrunc d (f * (h.map (algebraMap R K)).subst T)
    rw [map_subst hH_inv_sub, subst_comp_subst_apply hH_inv_K_sub hT'_sub,
      show (fun i ↦ ((H_inv i).map (algebraMap R K)).subst T') = T from funext fun i ↦ (hT_from_T' i).symm]

/-- **Integral coordinate-change invariance of `jetFrameLattice` (`C-LOWER-INVERSE`):**
if `T' = H(T)` for a centred `R`-series `H` with `IsUnit (jacobianMatrix H).det` (inverted via the
single shared `TamePrincipalOffLevel.exists_formalInverse_of_isUnit_det_jacobian`), then
`jetFrameLattice (R := R) d f hT'0 = jetFrameLattice (R := R) d f hT0`. -/
theorem jetFrameLattice_of_integralCoordChange {X R K : Type} [Fintype X] [DecidableEq X]
    [CommRing R] [CommRing K] [Algebra R K] (d : ℕ) (f : MvPowerSeries X K)
    {T T' : X → MvPowerSeries X K}
    (hT0 : ∀ i, constantCoeff (T i) = 0) (hT'0 : ∀ i, constantCoeff (T' i) = 0)
    (H : X → MvPowerSeries X R) (hH0 : ∀ i, constantCoeff (H i) = 0)
    (hH_det : IsUnit (jacobianMatrix H).det)
    (hT'_eq : ∀ i, T' i = ((H i).map (algebraMap R K)).subst T) :
    jetFrameLattice (R := R) d f hT'0 = jetFrameLattice (R := R) d f hT0 := by
  obtain ⟨H_inv, hH_inv0, _, hH_left⟩ := exists_formalInverse_of_isUnit_det_jacobian hH0 hH_det
  exact jetFrameLattice_of_twoSidedInverse d f hT0 hT'0 H H_inv hH0 hH_inv0 hH_left hT'_eq

/-- **Combined integral coordinate-change & unit-frame-change invariance of `jetFrameLattice`:**
if `T' = H(T)` (`IsUnit (jacobianMatrix H).det`) and `f' = f * w(T)` (`IsUnit (constantCoeff w)`),
then `jetFrameLattice (R := R) d f' hT'0 = jetFrameLattice (R := R) d f hT0`. -/
theorem jetFrameLattice_of_integralCoordAndFrameChange {X R K : Type} [Fintype X] [DecidableEq X]
    [CommRing R] [CommRing K] [Algebra R K] (d : ℕ) {f f' : MvPowerSeries X K}
    {T T' : X → MvPowerSeries X K}
    (hT0 : ∀ i, constantCoeff (T i) = 0) (hT'0 : ∀ i, constantCoeff (T' i) = 0)
    (H : X → MvPowerSeries X R) (hH0 : ∀ i, constantCoeff (H i) = 0)
    (hH_det : IsUnit (jacobianMatrix H).det)
    (hT'_eq : ∀ i, T' i = ((H i).map (algebraMap R K)).subst T)
    (w : MvPowerSeries X R) (hw : IsUnit (constantCoeff w))
    (hf'_eq : f' = f * (w.map (algebraMap R K)).subst T) :
    jetFrameLattice (R := R) d f' hT'0 = jetFrameLattice (R := R) d f hT0 := by
  rw [jetFrameLattice_of_integralCoordChange d f' hT0 hT'0 H hH0 hH_det hT'_eq, hf'_eq]
  exact jetFrameLattice_mul_unit d f hT0 hw

section ActualLowerModules

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : New.Parameters k}

private lemma exists_unit_valRingCp_of_norm_eq_one {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}
    (hz : ‖z‖ = 1) : ∃ u : (New.valRingCp p)ˣ, ((u : New.valRingCp p) : ℂ_[p]) = z := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hz_mem : z ∈ New.valRingCp p := hz.le
  have hz_inv_mem : z⁻¹ ∈ New.valRingCp p := by
    change ‖z⁻¹‖ ≤ 1
    rw [norm_inv, hz, inv_one]
  refine ⟨⟨⟨z, hz_mem⟩, ⟨z⁻¹, hz_inv_mem⟩,
    Subtype.ext (mul_inv_cancel₀ hz_ne), Subtype.ext (inv_mul_cancel₀ hz_ne)⟩, rfl⟩

private lemma span_range_unit_smul_eq {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : Rˣ) (f : ι → M) :
    Submodule.span R (Set.range fun i ↦ (u : R) • f i) = Submodule.span R (Set.range f) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ (u : R) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : (u : R) • f i ∈ Submodule.span R (Set.range fun i ↦ (u : R) • f i) :=
      Submodule.subset_span ⟨i, rfl⟩
    have h := Submodule.smul_mem _ ((u⁻¹ : Rˣ) : R) hmem
    simpa [smul_smul] using h

/-- **Actual 12-copy power-one formal module invariance (`C-LOWER-INVERSE`):**
if two theta models `TM, TM'` at stage `D.towerExp` (over possibly different number fields!) differ
at `(p, ιₚ)` by an integral coordinate change `H` (`IsUnit (jacobianMatrix H).det`) and an integral
frame unit `w` (`IsUnit (constantCoeff w)`), then for EVERY degree `d : ℕ`:
`powerOneFormalModule (D := D) TM' d = powerOneFormalModule (D := D) TM d`! -/
theorem powerOneFormalModule_eq_of_integralCoordAndFrameChange {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (H : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
    (hH0 : ∀ τ, constantCoeff (H τ) = 0)
    (hH_det : IsUnit (jacobianMatrix H).det)
    (hX_eq : ∀ τ : D.Φ,
      (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
        ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (w : MvPowerSeries D.Φ (New.valRingCp p)) (hw : IsUnit (constantCoeff w))
    (hU_eq :
      TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
          (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
            (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (d : ℕ) :
    powerOneFormalModule (D := D) TM' d = powerOneFormalModule (D := D) TM d := by
  obtain ⟨H_inv, hH_inv0, _, hH_left⟩ := exists_formalInverse_of_isUnit_det_jacobian hH0 hH_det
  let e : Fin 12 → D.Φ → D.Φ × Fin 12 × Unit := fun b τ ↦ (τ, b, ())
  have : ∀ b : Fin 12, Filter.TendstoCofinite (e b) := fun b ↦
    ⟨(show Function.Injective (e b) from fun _ _ h ↦ congrArg Prod.fst h).tendsto_cofinite⟩
  let H₁₂ : D.Φ × Fin 12 × Unit → MvPowerSeries (D.Φ × Fin 12 × Unit) (New.valRingCp p) :=
    fun y ↦ MvPowerSeries.rename (e y.2.1) (H y.1)
  let H₁₂_inv : D.Φ × Fin 12 × Unit → MvPowerSeries (D.Φ × Fin 12 × Unit) (New.valRingCp p) :=
    fun y ↦ MvPowerSeries.rename (e y.2.1) (H_inv y.1)
  have hH₁₂_0 : ∀ y, constantCoeff (H₁₂ y) = 0 := fun y ↦ by
    dsimp only [H₁₂]; rw [constantCoeff_rename, hH0 y.1]
  have hH₁₂_inv0 : ∀ y, constantCoeff (H₁₂_inv y) = 0 := fun y ↦ by
    dsimp only [H₁₂_inv]; rw [constantCoeff_rename, hH_inv0 y.1]
  have hH₁₂_left : ∀ y, (H₁₂_inv y).subst H₁₂ = MvPowerSeries.X y := fun y ↦ by
    dsimp only [H₁₂_inv]
    rw [subst_rename_eq (e y.2.1) (hasSubst_of_constantCoeff_zero hH₁₂_0),
      show (fun τ ↦ H₁₂ (e y.2.1 τ)) = fun τ ↦ MvPowerSeries.rename (e y.2.1) (H τ) from rfl,
      ← rename_subst_eq (e y.2.1) hH0, hH_left y.1, rename_X]
  have hTM_X0 : ∀ σ : D.Φ, constantCoeff ((TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)) = 0 :=
    fun σ ↦ by rw [constantCoeff_map, TM.hX₀ σ, map_zero]
  have hX12_sub : HasSubst (powerOneCoords (D := D) TM) :=
    hasSubst_of_constantCoeff_zero (powerOneCoords_constantCoeff (D := D) TM)
  have hcoords_eq : ∀ y : D.Φ × Fin 12 × Unit,
      powerOneCoords (D := D) TM' y =
        ((H₁₂ y).map (algebraMap (New.valRingCp p) ℂ_[p])).subst (powerOneCoords (D := D) TM) := fun y ↦ by
    change MvPowerSeries.rename (e y.2.1) ((TM'.X y.1).map (New.ιₚ.comp TM'.K.val.toRingHom)) = _
    rw [hX_eq y.1]
    dsimp only [H₁₂]
    rw [← rename_map, subst_rename_eq (e y.2.1) hX12_sub]
    exact rename_subst_eq (e y.2.1) hTM_X0 ((H y.1).map (algebraMap (New.valRingCp p) ℂ_[p]))
  let w₁₂ : MvPowerSeries (D.Φ × Fin 12 × Unit) (New.valRingCp p) :=
    ∏ b : Fin 12, MvPowerSeries.rename (e b) w
  have hw₁₂ : IsUnit (constantCoeff w₁₂) := by
    dsimp only [w₁₂]
    rw [map_prod]
    exact IsUnit.prod_univ_iff.mpr fun b ↦ by rw [constantCoeff_rename]; exact hw
  have hframe_eq :
      powerOneFrame (D := D) TM' =
        powerOneFrame (D := D) TM *
          (w₁₂.map (algebraMap (New.valRingCp p) ℂ_[p])).subst (powerOneCoords (D := D) TM) := by
    unfold powerOneFrame
    have hprod_map : (w₁₂.map (algebraMap (New.valRingCp p) ℂ_[p])).subst (powerOneCoords (D := D) TM) =
        ∏ b : Fin 12,
          ((MvPowerSeries.rename (e b) w).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
            (powerOneCoords (D := D) TM) := by
      dsimp only [w₁₂]
      rw [map_prod, ← MvPowerSeries.substAlgHom_apply (R := ℂ_[p]) hX12_sub, map_prod]
      simp only [MvPowerSeries.substAlgHom_apply]
    rw [hprod_map, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [hU_eq, map_mul]
    congr 1
    rw [← rename_map, subst_rename_eq (e b) hX12_sub]
    exact rename_subst_eq (e b) hTM_X0 (w.map (algebraMap (New.valRingCp p) ℂ_[p]))
  unfold powerOneFormalModule
  rw [jetFrameLattice_of_twoSidedInverse d (powerOneFrame (D := D) TM')
      (powerOneCoords_constantCoeff (D := D) TM) (powerOneCoords_constantCoeff (D := D) TM')
      H₁₂ H₁₂_inv hH₁₂_0 hH₁₂_inv0 hH₁₂_left hcoords_eq,
    hframe_eq]
  exact jetFrameLattice_mul_unit d (powerOneFrame (D := D) TM)
    (powerOneCoords_constantCoeff (D := D) TM) hw₁₂

/-- **Actual marginal-`l` power-one image invariance (`P_l`, `C-LOWER-INVERSE`):**
exact equality `powerOneMarginalImage (D := D) TM' l = powerOneMarginalImage (D := D) TM l` under
any integral coordinate change `H` (`IsUnit (jacobianMatrix H).det`) and integral frame unit `w`. -/
theorem powerOneMarginalImage_eq_of_integralCoordAndFrameChange {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (H : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
    (hH0 : ∀ τ, constantCoeff (H τ) = 0)
    (hH_det : IsUnit (jacobianMatrix H).det)
    (hX_eq : ∀ τ : D.Φ,
      (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
        ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (w : MvPowerSeries D.Φ (New.valRingCp p)) (hw : IsUnit (constantCoeff w))
    (hU_eq :
      TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
          (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
            (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (l : D.Φ → ℕ) :
    powerOneMarginalImage (D := D) TM' l = powerOneMarginalImage (D := D) TM l := by
  unfold powerOneMarginalImage
  rw [powerOneFormalModule_eq_of_integralCoordAndFrameChange H hH0 hH_det hX_eq w hw hU_eq]

/-- **Actual indicator span `J_l` invariance under `s_upper`-preserving unit-norm `a`-rescaling:**
if `TM'.s_upper = TM.s_upper` and `TM'.a = u * TM.a` with `‖ιₚ u‖ = 1`, then
`nativeIndicatorSpan (D := D) TM' 𝔪 l = nativeIndicatorSpan (D := D) TM 𝔪 l`. -/
theorem nativeIndicatorSpan_eq_of_unitRatio_and_same_s_upper {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hs : TM'.s_upper = TM.s_upper)
    (ha : ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ TM'.a = u * TM.a)
    (𝔪 : New.Modulus D.E) (l : D.Φ → ℕ) :
    nativeIndicatorSpan (D := D) TM' 𝔪 l = nativeIndicatorSpan (D := D) TM 𝔪 l := by
  obtain ⟨u, hu_norm, hu_eq⟩ := ha
  have hu12 : ‖(New.ιₚ u : ℂ_[p]) ^ 12‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
  obtain ⟨cu, hcu⟩ := exists_unit_valRingCp_of_norm_eq_one hu12
  have hgen :
      (fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        fun α : MarginalIdx D.Φ l ↦ (New.ιₚ (nativeIndicatorCoeff (D := D) TM' 𝔪 l α.1 y₀) : ℂ_[p])) =
      fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        (cu : New.valRingCp p) •
          fun α : MarginalIdx D.Φ l ↦ (New.ιₚ (nativeIndicatorCoeff (D := D) TM 𝔪 l α.1 y₀) : ℂ_[p]) := by
    funext y₀ α
    change (New.ιₚ (nativeIndicatorCoeff (D := D) TM' 𝔪 l α.1 y₀) : ℂ_[p]) =
      ((cu : New.valRingCp p) : ℂ_[p]) * (New.ιₚ (nativeIndicatorCoeff (D := D) TM 𝔪 l α.1 y₀) : ℂ_[p])
    rw [hcu]
    unfold nativeIndicatorCoeff
    rw [hs, hu_eq, mul_pow]
    simp only [map_mul, map_pow]
    ring
  unfold nativeIndicatorSpan
  rw [hgen]
  exact span_range_unit_smul_eq cu _

/-- **Local fixed-marginal finite-jet image (`FixedMarginalFiniteJetImageAt`) invariance** under
`s_upper`-preserving unit-norm `a`-rescaling + integral coordinate change `H` + integral frame unit `w`. -/
theorem fixedMarginalFiniteJetImageAt_iff_of_integralCoordAndFrameChange {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (hs : TM'.s_upper = TM.s_upper)
    (ha : ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ TM'.a = u * TM.a)
    (H : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
    (hH0 : ∀ τ, constantCoeff (H τ) = 0)
    (hH_det : IsUnit (jacobianMatrix H).det)
    (hX_eq : ∀ τ : D.Φ,
      (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
        ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (w : MvPowerSeries D.Φ (New.valRingCp p)) (hw : IsUnit (constantCoeff w))
    (hU_eq :
      TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
        TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
          (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
            (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E) (c_v : ℂ_[p]) :
    FixedMarginalFiniteJetImageAt (D := D) TM' l 𝔪 p c_v ↔
      FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  unfold FixedMarginalFiniteJetImageAt
  rw [nativeIndicatorSpan_eq_of_unitRatio_and_same_s_upper hs ha 𝔪 l,
    powerOneMarginalImage_eq_of_integralCoordAndFrameChange H hH0 hH_det hX_eq w hw hU_eq l]

/-- **Off-level finite-jet family transport (`FixedMarginalFiniteJetImageOffLevel`)** for primitive
(`v = 1`) theta-model families differing by `s_upper`-preserving unit-norm `a`-rescaling and
per-prime integral coordinate/frame changes `(H, w)`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_integralCoordAndFrameChange
    {TM TM' : ∀ s : ℕ, ERH.ThetaModel P s}
    (hv : ∀ s : ℕ, (TM s).v = 1) (hv' : ∀ s : ℕ, (TM' s).v = 1)
    (hs : ∀ s : ℕ, (TM' s).s_upper = (TM s).s_upper)
    (ha : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ (TM' s).a = u * (TM s).a)
    (hch : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ (H : P.Φ s → MvPowerSeries (P.Φ s) (New.valRingCp p))
        (w : MvPowerSeries (P.Φ s) (New.valRingCp p)),
        (∀ τ, constantCoeff (H τ) = 0) ∧
        IsUnit (jacobianMatrix H).det ∧
        (∀ τ : P.Φ s,
          ((TM' s).X τ).map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
            ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ ((TM s).X σ).map (New.ιₚ.comp (TM s).K.val.toRingHom))) ∧
        IsUnit (constantCoeff w) ∧
        (TM' s).U.map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
          (TM s).U.map (New.ιₚ.comp (TM s).K.val.toRingHom) *
            (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ ((TM s).X σ).map (New.ιₚ.comp (TM s).K.val.toRingHom)))
    (hFJ : FixedMarginalFiniteJetImageOffLevel TM) :
    FixedMarginalFiniteJetImageOffLevel TM' := by
  intro D l hl 𝔪 h𝔪 p _ _ h0 h1 c_v hc_le hc_eq
  obtain ⟨hprim_le, hprim_eq⟩ := isPrimitiveSection_witness_transfer (hv D.towerExp) (hv' D.towerExp) p hc_le hc_eq
  obtain ⟨H, w, hH0, hH_det, hX_eq, hw, hU_eq⟩ := hch D.towerExp p
  exact (fixedMarginalFiniteJetImageAt_iff_of_integralCoordAndFrameChange
    (hs D.towerExp) (ha D.towerExp p) H hH0 hH_det hX_eq w hw hU_eq l 𝔪 c_v).2
    (hFJ D l hl 𝔪 h𝔪 p h0 h1 c_v hprim_le hprim_eq)

/-- **All-prime finite-jet family transport (`FixedMarginalFiniteJetImage`)** for primitive
(`v = 1`) theta-model families differing by `s_upper`-preserving unit-norm `a`-rescaling and
per-prime integral coordinate/frame changes `(H, w)`. -/
theorem fixedMarginalFiniteJetImage_of_integralCoordAndFrameChange
    {TM TM' : ∀ s : ℕ, ERH.ThetaModel P s}
    (hv : ∀ s : ℕ, (TM s).v = 1) (hv' : ∀ s : ℕ, (TM' s).v = 1)
    (hs : ∀ s : ℕ, (TM' s).s_upper = (TM s).s_upper)
    (ha : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ (TM' s).a = u * (TM s).a)
    (hch : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ (H : P.Φ s → MvPowerSeries (P.Φ s) (New.valRingCp p))
        (w : MvPowerSeries (P.Φ s) (New.valRingCp p)),
        (∀ τ, constantCoeff (H τ) = 0) ∧
        IsUnit (jacobianMatrix H).det ∧
        (∀ τ : P.Φ s,
          ((TM' s).X τ).map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
            ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ ((TM s).X σ).map (New.ιₚ.comp (TM s).K.val.toRingHom))) ∧
        IsUnit (constantCoeff w) ∧
        (TM' s).U.map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
          (TM s).U.map (New.ιₚ.comp (TM s).K.val.toRingHom) *
            (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ ((TM s).X σ).map (New.ιₚ.comp (TM s).K.val.toRingHom)))
    (hFJ : FixedMarginalFiniteJetImage TM) :
    FixedMarginalFiniteJetImage TM' := by
  intro D l hl 𝔪 h𝔪 p _ _ c_v hc_le hc_eq
  obtain ⟨hprim_le, hprim_eq⟩ := isPrimitiveSection_witness_transfer (hv D.towerExp) (hv' D.towerExp) p hc_le hc_eq
  obtain ⟨H, w, hH0, hH_det, hX_eq, hw, hU_eq⟩ := hch D.towerExp p
  exact (fixedMarginalFiniteJetImageAt_iff_of_integralCoordAndFrameChange
    (hs D.towerExp) (ha D.towerExp p) H hH0 hH_det hX_eq w hw hU_eq l 𝔪 c_v).2
    (hFJ D l hl 𝔪 h𝔪 p c_v hprim_le hprim_eq)

/-- **Actual H.1 local formal-module bound transport (`H1LocalFormalModuleBound`)** across
arbitrary per-prime integral coordinate & frame-unit changes `(H, w)` (ZERO `s_upper`/`a`
hypotheses needed!). -/
def h1LocalFormalModuleBound_of_integralCoordAndFrameChange {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (hch : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ (H : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
        (w : MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ τ, constantCoeff (H τ) = 0) ∧
        IsUnit (jacobianMatrix H).det ∧
        (∀ τ : D.Φ,
          (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
            ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom))) ∧
        IsUnit (constantCoeff w) ∧
        TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
            (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (B : H1LocalFormalModuleBound (D := D) TM l) :
    H1LocalFormalModuleBound (D := D) TM' l where
  F := B.F
  numberField_F := B.numberField_F
  h := B.h
  errSupp := B.errSupp
  errSupp_prime := B.errSupp_prime
  E_p := B.E_p
  E_p_nonneg := B.E_p_nonneg
  E_p_eq_zero_of_notMem := B.E_p_eq_zero_of_notMem
  attained := fun ι ↦ by
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨v, α, hv_mem, hnorm⟩ := B.attained ι
    obtain ⟨H, w, hH0, hH_det, hX_eq, hw, hU_eq⟩ := hch ι.prime
    exact ⟨v, α,
      (powerOneMarginalImage_eq_of_integralCoordAndFrameChange H hH0 hH_det hX_eq w hw hU_eq l).symm ▸ hv_mem,
      hnorm⟩
  primeSum_le := B.primeSum_le
  errorBudget_le := B.errorBudget_le

/-- **Actual H.1 formal-module attainment transport (`H1FormalModuleAttainment`)** across per-prime
off-level integral coordinate & frame-unit changes `(H, w)`. -/
def h1FormalModuleAttainment_of_integralCoordAndFrameChange {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (hch : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      p ≠ D.levelPrime 0 → p ≠ D.levelPrime 1 →
      ∃ (H : D.Φ → MvPowerSeries D.Φ (New.valRingCp p))
        (w : MvPowerSeries D.Φ (New.valRingCp p)),
        (∀ τ, constantCoeff (H τ) = 0) ∧
        IsUnit (jacobianMatrix H).det ∧
        (∀ τ : D.Φ,
          (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
            ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom))) ∧
        IsUnit (constantCoeff w) ∧
        TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
          TM.U.map (New.ιₚ.comp TM.K.val.toRingHom) *
            (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ (TM.X σ).map (New.ιₚ.comp TM.K.val.toRingHom)))
    (A : H1FormalModuleAttainment (D := D) TM l) :
    H1FormalModuleAttainment (D := D) TM' l where
  F := A.F
  numberField_F := A.numberField_F
  h_exit := A.h_exit
  h_exit_nn := A.h_exit_nn
  h_exit_avg := A.h_exit_avg
  S_bad := A.S_bad
  hS_prime := A.hS_prime
  hS_bd := A.hS_bd
  E := A.E
  hE_nn := A.hE_nn
  hE_supp := A.hE_supp
  hE_sum := A.hE_sum
  attained_offLevel := fun ι h0 h1 ↦ by
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨v, α, hv_mem, hnorm⟩ := A.attained_offLevel ι h0 h1
    obtain ⟨H, w, hH0, hH_det, hX_eq, hw, hU_eq⟩ := hch ι.prime h0 h1
    exact ⟨v, α,
      (powerOneMarginalImage_eq_of_integralCoordAndFrameChange H hH0 hH_det hX_eq w hw hU_eq l).symm ▸ hv_mem,
      hnorm⟩

/-- **Global H.1 lower-module transport (`AllDataH1LocalFormalModuleBound`)** across arbitrary
stagewise/primewise integral coordinate & frame-unit changes `(H, w)`. -/
theorem allDataH1LocalFormalModuleBound_of_integralCoordAndFrameChange
    {TM TM' : ∀ s : ℕ, ERH.ThetaModel P s}
    (hch : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ (H : P.Φ s → MvPowerSeries (P.Φ s) (New.valRingCp p))
        (w : MvPowerSeries (P.Φ s) (New.valRingCp p)),
        (∀ τ, constantCoeff (H τ) = 0) ∧
        IsUnit (jacobianMatrix H).det ∧
        (∀ τ : P.Φ s,
          ((TM' s).X τ).map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
            ((H τ).map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ ((TM s).X σ).map (New.ιₚ.comp (TM s).K.val.toRingHom))) ∧
        IsUnit (constantCoeff w) ∧
        (TM' s).U.map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
          (TM s).U.map (New.ιₚ.comp (TM s).K.val.toRingHom) *
            (w.map (algebraMap (New.valRingCp p) ℂ_[p])).subst
              (fun σ ↦ ((TM s).X σ).map (New.ιₚ.comp (TM s).K.val.toRingHom)))
    (hH1 : AllDataH1LocalFormalModuleBound TM) :
    AllDataH1LocalFormalModuleBound TM' := fun D l hl ↦
  let ⟨B⟩ := hH1 D l hl
  ⟨h1LocalFormalModuleBound_of_integralCoordAndFrameChange (fun p _ _ ↦ hch D.towerExp p) B⟩

/-! #### Direct `M-NORMALIZE` (`MarkedThetaPowersCube` §11 `rescaleField_of_v_eq_one_unit`) Lower-Module Transport Suite -/

private lemma rescaleField_coord_eq {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ (F.val u)‖ = 1)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (τ : D.Φ) :
    let M' := M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit
    (M'.X τ).map (New.ιₚ.comp M'.K.val.toRingHom) =
      ((MvPowerSeries.X τ : MvPowerSeries D.Φ (New.valRingCp p)).map
        (algebraMap (New.valRingCp p) ℂ_[p])).subst
          (fun σ ↦ (M.X σ).map (New.ιₚ.comp M.K.val.toRingHom)) := by
  intro M'
  have hX : (M'.X τ).map (New.ιₚ.comp M'.K.val.toRingHom) =
      (M.X τ).map (New.ιₚ.comp M.K.val.toRingHom) := by
    change ((M.X τ).map (IntermediateField.inclusion hKF).toRingHom).map
        (New.ιₚ.comp F.val.toRingHom) = _
    rw [MvPowerSeries.map_map]
    rfl
  rw [hX, map_X, subst_X (hasSubst_of_constantCoeff_zero fun σ ↦ by
    rw [constantCoeff_map, M.hX₀ σ, map_zero])]

private lemma rescaleField_frame_eq {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ (F.val u)‖ = 1)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] :
    let M' := M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit
    M'.U.map (New.ιₚ.comp M'.K.val.toRingHom) =
      M.U.map (New.ιₚ.comp M.K.val.toRingHom) *
        ((1 : MvPowerSeries D.Φ (New.valRingCp p)).map
          (algebraMap (New.valRingCp p) ℂ_[p])).subst
            (fun σ ↦ (M.X σ).map (New.ιₚ.comp M.K.val.toRingHom)) := by
  intro M'
  have hU : M'.U.map (New.ιₚ.comp M'.K.val.toRingHom) =
      M.U.map (New.ιₚ.comp M.K.val.toRingHom) := by
    change (M.U.map (IntermediateField.inclusion hKF).toRingHom).map
        (New.ιₚ.comp F.val.toRingHom) = _
    rw [MvPowerSeries.map_map]
    rfl
  have hsub : HasSubst (fun σ ↦ (M.X σ).map (New.ιₚ.comp M.K.val.toRingHom)) :=
    hasSubst_of_constantCoeff_zero fun σ ↦ by rw [constantCoeff_map, M.hX₀ σ, map_zero]
  rw [hU, map_one, ← MvPowerSeries.substAlgHom_apply (R := ℂ_[p]) hsub, map_one, mul_one]

/-- Exact invariance of `powerOneFormalModule` under `rescaleField_of_v_eq_one_unit`. -/
theorem powerOneFormalModule_rescaleField_of_v_eq_one_unit {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ (F.val u)‖ = 1)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (d : ℕ) :
    powerOneFormalModule (D := D)
        (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit) d =
      powerOneFormalModule (D := D) M d :=
  powerOneFormalModule_eq_of_integralCoordAndFrameChange
    (fun τ ↦ (MvPowerSeries.X τ : MvPowerSeries D.Φ (New.valRingCp p)))
    (fun _ ↦ constantCoeff_X _)
    (by rw [jacobianMatrix_X, Matrix.det_one]; exact isUnit_one)
    (rescaleField_coord_eq M hv F hKF u hu_ne hu_unit p)
    1 (by rw [map_one]; exact isUnit_one)
    (rescaleField_frame_eq M hv F hKF u hu_ne hu_unit p) d

/-- Exact invariance of `powerOneMarginalImage` under `rescaleField_of_v_eq_one_unit`. -/
theorem powerOneMarginalImage_rescaleField_of_v_eq_one_unit {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ (F.val u)‖ = 1)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (l : D.Φ → ℕ) :
    powerOneMarginalImage (D := D)
        (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit) l =
      powerOneMarginalImage (D := D) M l := by
  unfold powerOneMarginalImage
  rw [powerOneFormalModule_rescaleField_of_v_eq_one_unit M hv F hKF u hu_ne hu_unit p]

/-- Exact invariance of `nativeIndicatorSpan` under `rescaleField_of_v_eq_one_unit`. -/
theorem nativeIndicatorSpan_rescaleField_of_v_eq_one_unit {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ (F.val u)‖ = 1)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (𝔪 : New.Modulus D.E) (l : D.Φ → ℕ) :
    nativeIndicatorSpan (D := D)
        (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit) 𝔪 l =
      nativeIndicatorSpan (D := D) M 𝔪 l :=
  nativeIndicatorSpan_eq_of_unitRatio_and_same_s_upper
    (ERH.ThetaModel.rescaleField_of_v_eq_one_unit_s_upper M hv F hKF u hu_ne hu_unit)
    ⟨F.val u, hu_unit p, ERH.ThetaModel.rescaleField_of_v_eq_one_unit_a M hv F hKF u hu_ne hu_unit⟩
    𝔪 l

/-- Exact invariance of `FixedMarginalFiniteJetImageAt` under `rescaleField_of_v_eq_one_unit`. -/
theorem fixedMarginalFiniteJetImageAt_rescaleField_of_v_eq_one_unit_iff {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ (F.val u)‖ = 1)
    (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (c_v : ℂ_[p]) :
    FixedMarginalFiniteJetImageAt (D := D)
        (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit) l 𝔪 p c_v ↔
      FixedMarginalFiniteJetImageAt (D := D) M l 𝔪 p c_v := by
  unfold FixedMarginalFiniteJetImageAt
  rw [nativeIndicatorSpan_rescaleField_of_v_eq_one_unit M hv F hKF u hu_ne hu_unit p 𝔪 l,
    powerOneMarginalImage_rescaleField_of_v_eq_one_unit M hv F hKF u hu_ne hu_unit p l]

/-- Exact invariance of `FixedMarginalFiniteJetImageOffLevel` under `rescaleField_of_v_eq_one_unit`. -/
theorem fixedMarginalFiniteJetImageOffLevel_of_rescaleField_of_v_eq_one_unit
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (u : ∀ s : ℕ, F s) (hu_ne : ∀ s : ℕ, (F s).val (u s) ≠ 0)
    (hu_unit : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ ((F s).val (u s))‖ = 1)
    (h_res : FixedMarginalFiniteJetImageOffLevel
      (fun s ↦ (TM s).rescaleField_of_v_eq_one_unit (hv s) (F s) (hKF s) (u s) (hu_ne s)
        (fun p _ _ ↦ hu_unit s p))) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  intro D l hl 𝔪 h𝔪 p _ _ h0 h1 c_v hc_le hc_eq
  obtain ⟨hres_le, hres_eq⟩ := isPrimitiveSection_witness_transfer
    (ERH.ThetaModel.rescaleField_of_v_eq_one_unit_v (TM D.towerExp) (hv D.towerExp) (F D.towerExp)
      (hKF D.towerExp) (u D.towerExp) (hu_ne D.towerExp) (fun q _ _ ↦ hu_unit D.towerExp q))
    (hv D.towerExp) p hc_le hc_eq
  exact (fixedMarginalFiniteJetImageAt_rescaleField_of_v_eq_one_unit_iff (TM D.towerExp)
    (hv D.towerExp) (F D.towerExp) (hKF D.towerExp) (u D.towerExp) (hu_ne D.towerExp)
    (fun q _ _ ↦ hu_unit D.towerExp q) l 𝔪 p c_v).1
    (h_res D l hl 𝔪 h𝔪 p h0 h1 c_v hres_le hres_eq)

/-- Exact invariance of `FixedMarginalFiniteJetImage` (ALL primes) under
`rescaleField_of_v_eq_one_unit`. -/
theorem fixedMarginalFiniteJetImage_of_rescaleField_of_v_eq_one_unit
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (u : ∀ s : ℕ, F s) (hu_ne : ∀ s : ℕ, (F s).val (u s) ≠ 0)
    (hu_unit : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ ((F s).val (u s))‖ = 1)
    (h_res : FixedMarginalFiniteJetImage
      (fun s ↦ (TM s).rescaleField_of_v_eq_one_unit (hv s) (F s) (hKF s) (u s) (hu_ne s)
        (fun p _ _ ↦ hu_unit s p))) :
    FixedMarginalFiniteJetImage TM := by
  intro D l hl 𝔪 h𝔪 p _ _ c_v hc_le hc_eq
  obtain ⟨hres_le, hres_eq⟩ := isPrimitiveSection_witness_transfer
    (ERH.ThetaModel.rescaleField_of_v_eq_one_unit_v (TM D.towerExp) (hv D.towerExp) (F D.towerExp)
      (hKF D.towerExp) (u D.towerExp) (hu_ne D.towerExp) (fun q _ _ ↦ hu_unit D.towerExp q))
    (hv D.towerExp) p hc_le hc_eq
  exact (fixedMarginalFiniteJetImageAt_rescaleField_of_v_eq_one_unit_iff (TM D.towerExp)
    (hv D.towerExp) (F D.towerExp) (hKF D.towerExp) (u D.towerExp) (hu_ne D.towerExp)
    (fun q _ _ ↦ hu_unit D.towerExp q) l 𝔪 p c_v).1
    (h_res D l hl 𝔪 h𝔪 p c_v hres_le hres_eq)

/-- Exact invariance of `H1LocalFormalModuleBound` under `rescaleField_of_v_eq_one_unit`. -/
def h1LocalFormalModuleBound_of_rescaleField_of_v_eq_one_unit {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (u : F) (hu_ne : F.val u ≠ 0)
    (hu_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ (F.val u)‖ = 1)
    {l : D.Φ → ℕ}
    (B : H1LocalFormalModuleBound (D := D)
      (M.rescaleField_of_v_eq_one_unit hv F hKF u hu_ne hu_unit) l) :
    H1LocalFormalModuleBound (D := D) M l where
  F := B.F
  numberField_F := B.numberField_F
  h := B.h
  errSupp := B.errSupp
  errSupp_prime := B.errSupp_prime
  E_p := B.E_p
  E_p_nonneg := B.E_p_nonneg
  E_p_eq_zero_of_notMem := B.E_p_eq_zero_of_notMem
  attained := fun ι ↦ by
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨v, α, hv_mem, hnorm⟩ := B.attained ι
    exact ⟨v, α,
      (powerOneMarginalImage_rescaleField_of_v_eq_one_unit M hv F hKF u hu_ne hu_unit ι.prime l) ▸ hv_mem,
      hnorm⟩
  primeSum_le := B.primeSum_le
  errorBudget_le := B.errorBudget_le

/-- Exact invariance of `AllDataH1LocalFormalModuleBound` under `rescaleField_of_v_eq_one_unit`. -/
theorem allDataH1LocalFormalModuleBound_of_rescaleField_of_v_eq_one_unit
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (u : ∀ s : ℕ, F s) (hu_ne : ∀ s : ℕ, (F s).val (u s) ≠ 0)
    (hu_unit : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p], ‖New.ιₚ ((F s).val (u s))‖ = 1)
    (h_res : AllDataH1LocalFormalModuleBound
      (fun s ↦ (TM s).rescaleField_of_v_eq_one_unit (hv s) (F s) (hKF s) (u s) (hu_ne s)
        (fun p _ _ ↦ hu_unit s p))) :
    AllDataH1LocalFormalModuleBound TM := fun D l hl ↦
  let ⟨B⟩ := h_res D l hl
  ⟨h1LocalFormalModuleBound_of_rescaleField_of_v_eq_one_unit (TM D.towerExp) (hv D.towerExp)
    (F D.towerExp) (hKF D.towerExp) (u D.towerExp) (hu_ne D.towerExp)
    (fun p _ _ ↦ hu_unit D.towerExp p) B⟩

/-- Exact invariance of `powerOneFormalModule` under `extendField_of_v_eq_one`. -/
theorem powerOneFormalModule_extendField_of_v_eq_one {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (d : ℕ) :
    powerOneFormalModule (D := D) (M.extendField_of_v_eq_one hv F hKF) d =
      powerOneFormalModule (D := D) M d :=
  powerOneFormalModule_eq_of_integralCoordAndFrameChange
    (fun τ ↦ (MvPowerSeries.X τ : MvPowerSeries D.Φ (New.valRingCp p)))
    (fun _ ↦ constantCoeff_X _)
    (by rw [jacobianMatrix_X, Matrix.det_one]; exact isUnit_one)
    (fun τ ↦ by
      have hX : ((M.extendField_of_v_eq_one hv F hKF).X τ).map
          (New.ιₚ.comp (M.extendField_of_v_eq_one hv F hKF).K.val.toRingHom) =
          (M.X τ).map (New.ιₚ.comp M.K.val.toRingHom) := by
        change ((M.X τ).map (IntermediateField.inclusion hKF).toRingHom).map
            (New.ιₚ.comp F.val.toRingHom) = _
        rw [MvPowerSeries.map_map]; rfl
      rw [hX, map_X, subst_X (hasSubst_of_constantCoeff_zero fun σ ↦ by
        rw [constantCoeff_map, M.hX₀ σ, map_zero])])
    1 (by rw [map_one]; exact isUnit_one)
    (by
      have hU : (M.extendField_of_v_eq_one hv F hKF).U.map
          (New.ιₚ.comp (M.extendField_of_v_eq_one hv F hKF).K.val.toRingHom) =
          M.U.map (New.ιₚ.comp M.K.val.toRingHom) := by
        change (M.U.map (IntermediateField.inclusion hKF).toRingHom).map
            (New.ιₚ.comp F.val.toRingHom) = _
        rw [MvPowerSeries.map_map]; rfl
      have hsub : HasSubst (fun σ ↦ (M.X σ).map (New.ιₚ.comp M.K.val.toRingHom)) :=
        hasSubst_of_constantCoeff_zero fun σ ↦ by rw [constantCoeff_map, M.hX₀ σ, map_zero]
      rw [hU, map_one, ← MvPowerSeries.substAlgHom_apply (R := ℂ_[p]) hsub, map_one, mul_one]) d

/-- Exact invariance of `powerOneMarginalImage` under `extendField_of_v_eq_one`. -/
theorem powerOneMarginalImage_extendField_of_v_eq_one {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (l : D.Φ → ℕ) :
    powerOneMarginalImage (D := D) (M.extendField_of_v_eq_one hv F hKF) l =
      powerOneMarginalImage (D := D) M l := by
  unfold powerOneMarginalImage
  rw [powerOneFormalModule_extendField_of_v_eq_one M hv F hKF p]

/-- Exact invariance of `nativeIndicatorSpan` under `extendField_of_v_eq_one`. -/
theorem nativeIndicatorSpan_extendField_of_v_eq_one {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (𝔪 : New.Modulus D.E) (l : D.Φ → ℕ) :
    nativeIndicatorSpan (D := D) (M.extendField_of_v_eq_one hv F hKF) 𝔪 l =
      nativeIndicatorSpan (D := D) M 𝔪 l :=
  nativeIndicatorSpan_eq_of_unitRatio_and_same_s_upper rfl
    ⟨1, by rw [map_one, norm_one], (one_mul M.a).symm⟩ 𝔪 l

/-- Exact invariance of `FixedMarginalFiniteJetImageAt` under `extendField_of_v_eq_one`. -/
theorem fixedMarginalFiniteJetImageAt_extendField_of_v_eq_one_iff {D : New.Data P}
    (M : ERH.ThetaModel P D.towerExp) (hv : M.v = 1)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : M.K ≤ F)
    (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E) (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (c_v : ℂ_[p]) :
    FixedMarginalFiniteJetImageAt (D := D) (M.extendField_of_v_eq_one hv F hKF) l 𝔪 p c_v ↔
      FixedMarginalFiniteJetImageAt (D := D) M l 𝔪 p c_v := by
  unfold FixedMarginalFiniteJetImageAt
  rw [nativeIndicatorSpan_extendField_of_v_eq_one M hv F hKF p 𝔪 l,
    powerOneMarginalImage_extendField_of_v_eq_one M hv F hKF p l]

/-! ### Section 6J: Diagonal Axis-Rescaling Transport of Actual Integral Lower Modules

Supports arbitrary nonzero diagonal axis rescalings `s_upper τ ↦ c_C τ * s_upper τ`,
`U ↦ U.rescale c`, `X τ ↦ (X τ).rescale c` (in particular `carbon-1`'s
`ERH.ConjugateHostEndpoint.{thetaModel_rescaleAxes, jointStageRealization_rescaleAxes,
exists_primitiveAxes_jointStageRealization}`), reusing `GeometricSuppliers.jetFrameLattice_rescale`
with ZERO duplication:
1. `powerOneFormalModule_eq_map_jetRescale_of_axisRescale` & `powerOneMarginalImage_eq_smul_of_axisRescale`:
   exact scalar scaling `∏ τ, c τ ^ l τ` on `powerOneMarginalImage` (ZERO unit-norm assumption!).
2. `nativeIndicatorSpan_eq_smul_of_axisRescale`: exact same scalar scaling on `nativeIndicatorSpan`.
3. `fixedMarginalFiniteJetImageAt_iff_of_axisRescale`, `fixedMarginalFiniteJetImageOffLevel_of_axisRescale`,
   & `fixedMarginalFiniteJetImage_of_axisRescale`: **UNCONDITIONAL** invariance of finite-jet lower
   modules under ANY nonzero axis rescaling `c_C : D.Φ → ℂ` (even when `‖ιₚ (c_C τ)‖ ≠ 1`!).
4. `powerOneMarginalImage_eq_of_unitAxisRescale`, `h1LocalFormalModuleBound_of_unitAxisRescale`, &
   `allDataH1LocalFormalModuleBound_of_unitAxisRescale`: exact H.1 lower-module preservation under
   unit-norm axis rescaling. -/

private lemma rescale_rename_eq_local {σ τ R : Type*} [Finite σ] [Finite τ] [CommRing R]
    (e : σ → τ) [Filter.TendstoCofinite e] (a : τ → R) (F : MvPowerSeries σ R) :
    (MvPowerSeries.rename e F).rescale a = MvPowerSeries.rename e (F.rescale (a ∘ e)) := by
  rw [rescale_eq_subst, rename_eq_subst, subst_comp_subst_apply (.X_comp e) (.smul_X a),
    rename_eq_subst, rescale_eq_subst, subst_comp_subst_apply (.smul_X (a ∘ e)) (.X_comp e)]
  congr 1
  funext x
  rw [Function.comp_apply, subst_X (.smul_X a)]
  change a (e x) • MvPowerSeries.X (e x) =
    (a (e x) • MvPowerSeries.X x).subst (MvPowerSeries.X (R := R) ∘ e)
  rw [subst_smul (.X_comp e), subst_X (.X_comp e)]
  rfl

/-- **Diagonal axis-rescaling pushforward of `powerOneFormalModule`:**
for ANY `c : D.Φ → ℂ_[p]` (no unit-norm assumption!), rescaling `TM.U` and `TM.X` by `c` pushes
`powerOneFormalModule TM d` forward along `jetRescaleMap d (fun y ↦ c y.1)`. -/
theorem powerOneFormalModule_eq_map_jetRescale_of_axisRescale {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (c : D.Φ → ℂ_[p])
    (hX : ∀ τ : D.Φ,
      (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
        ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c)
    (hU :
      TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c)
    (d : ℕ) :
    powerOneFormalModule (D := D) TM' d =
      (powerOneFormalModule (D := D) TM d).map
        ((New.LevelPrimeJetImage.jetRescaleMap d (fun y : D.Φ × Fin 12 × Unit ↦ c y.1)).restrictScalars
          (New.valRingCp p)) := by
  let c₁₂ : D.Φ × Fin 12 × Unit → ℂ_[p] := fun y ↦ c y.1
  let e : Fin 12 → D.Φ → D.Φ × Fin 12 × Unit := fun b τ ↦ (τ, b, ())
  have : ∀ b : Fin 12, Filter.TendstoCofinite (e b) := fun b ↦
    ⟨(show Function.Injective (e b) from fun _ _ h ↦ congrArg Prod.fst h).tendsto_cofinite⟩
  have hframe : powerOneFrame (D := D) TM' = (powerOneFrame (D := D) TM).rescale c₁₂ := by
    unfold powerOneFrame
    rw [map_prod]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [hU]
    exact (rescale_rename_eq_local (e b) c₁₂ _).symm
  have hcoords : powerOneCoords (D := D) TM' = fun y ↦ (powerOneCoords (D := D) TM y).rescale c₁₂ := by
    funext y
    unfold powerOneCoords
    rw [hX y.1]
    exact (rescale_rename_eq_local (e y.2.1) c₁₂ _).symm
  unfold powerOneFormalModule
  have hlat := jetFrameLattice_rescale d c₁₂ (powerOneFrame (D := D) TM)
    (powerOneCoords (D := D) TM) (powerOneCoords_constantCoeff (D := D) TM)
  convert hlat using 1
  simp only [hframe, hcoords]

/-- **Diagonal axis-rescaling scalar identity on `powerOneMarginalImage` (`P_l`):**
for EVERY marginal `l : D.Φ → ℕ` and ANY `c : D.Φ → ℂ_[p]` (no unit-norm assumption!),
`powerOneMarginalImage TM' l = (∏ τ, c τ ^ l τ) • powerOneMarginalImage TM l`. -/
theorem powerOneMarginalImage_eq_smul_of_axisRescale {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (c : D.Φ → ℂ_[p])
    (hX : ∀ τ : D.Φ,
      (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
        ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c)
    (hU :
      TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c)
    (l : D.Φ → ℕ) :
    powerOneMarginalImage (D := D) TM' l =
      (powerOneMarginalImage (D := D) TM l).map
        ((LinearMap.lsmul ℂ_[p] (MarginalIdx D.Φ l → ℂ_[p]) (∏ τ : D.Φ, c τ ^ l τ)).restrictScalars
          (New.valRingCp p)) := by
  unfold powerOneMarginalImage
  rw [powerOneFormalModule_eq_map_jetRescale_of_axisRescale c hX hU,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro v
  funext α
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, marginalCoeffMap_apply,
    LinearMap.lsmul_apply, Pi.smul_apply, smul_eq_mul, New.LevelPrimeJetImage.jetRescaleMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hprod : (α.1.prod fun x k₁ ↦ c x.1 ^ k₁) = ∏ τ : D.Φ, c τ ^ l τ := by
    rw [Finsupp.prod_of_support_subset α.1 (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    exact α.finset_prod_pow_eq c
  rw [hprod]
  ring

/-- **Diagonal axis-rescaling scalar identity on `nativeIndicatorSpan` (`J_l`):**
under `s_upper' τ = c_C τ * s_upper τ` and unit-norm `a`-ratio,
`nativeIndicatorSpan TM' 𝔪 l = (∏ τ, ιₚ (c_C τ) ^ l τ) • nativeIndicatorSpan TM 𝔪 l`. -/
theorem nativeIndicatorSpan_eq_smul_of_axisRescale {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (c_C : D.Φ → ℂ) (hs : ∀ τ : D.Φ, TM'.s_upper τ = c_C τ * TM.s_upper τ)
    (ha : ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ TM'.a = u * TM.a)
    (𝔪 : New.Modulus D.E) (l : D.Φ → ℕ) :
    nativeIndicatorSpan (D := D) TM' 𝔪 l =
      (nativeIndicatorSpan (D := D) TM 𝔪 l).map
        ((LinearMap.lsmul ℂ_[p] (MarginalIdx D.Φ l → ℂ_[p])
          (∏ τ : D.Φ, (New.ιₚ (c_C τ) : ℂ_[p]) ^ l τ)).restrictScalars (New.valRingCp p)) := by
  obtain ⟨u, hu_norm, hu_eq⟩ := ha
  have hu12 : ‖(New.ιₚ u : ℂ_[p]) ^ 12‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
  obtain ⟨cu, hcu⟩ := exists_unit_valRingCp_of_norm_eq_one hu12
  let C_l : ℂ_[p] := ∏ τ : D.Φ, (New.ιₚ (c_C τ) : ℂ_[p]) ^ l τ
  let L : (MarginalIdx D.Φ l → ℂ_[p]) →ₗ[New.valRingCp p] (MarginalIdx D.Φ l → ℂ_[p]) :=
    (LinearMap.lsmul ℂ_[p] (MarginalIdx D.Φ l → ℂ_[p]) C_l).restrictScalars (New.valRingCp p)
  have hgen :
      (fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        fun α : MarginalIdx D.Φ l ↦ (New.ιₚ (nativeIndicatorCoeff (D := D) TM' 𝔪 l α.1 y₀) : ℂ_[p])) =
      fun y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
        (cu : New.valRingCp p) •
          L (fun α : MarginalIdx D.Φ l ↦ (New.ιₚ (nativeIndicatorCoeff (D := D) TM 𝔪 l α.1 y₀) : ℂ_[p])) := by
    funext y₀ α
    change (New.ιₚ (nativeIndicatorCoeff (D := D) TM' 𝔪 l α.1 y₀) : ℂ_[p]) =
      ((cu : New.valRingCp p) : ℂ_[p]) * (C_l * (New.ιₚ (nativeIndicatorCoeff (D := D) TM 𝔪 l α.1 y₀) : ℂ_[p]))
    rw [hcu]
    unfold nativeIndicatorCoeff
    have hprod :
        (∏ τ : D.Φ, (New.Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM'.s_upper τ) ^ l τ) =
        (∏ τ : D.Φ, c_C τ ^ l τ) *
          (∏ τ : D.Φ, (New.Φ τ (star (algebraMap P.F D.E (D.piMBar : P.F))) * TM.s_upper τ) ^ l τ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [hs τ, ← mul_pow]
      congr 1; ring
    rw [hu_eq, mul_pow, hprod]
    simp only [C_l, map_mul, map_pow, map_prod]
    ring
  unfold nativeIndicatorSpan
  rw [hgen, span_range_unit_smul_eq cu _, Submodule.map_span, ← Set.range_comp]
  rfl

/-- **UNCONDITIONAL local finite-jet invariance (`FixedMarginalFiniteJetImageAt`) under arbitrary
nonzero diagonal axis rescaling `c_C : D.Φ → ℂ` (EVEN WHEN `‖ιₚ (c_C τ)‖ ≠ 1`!):**
directly covers `carbon-1`'s `thetaModel_rescaleAxes` and `jointStageRealization_rescaleAxes` at
EVERY prime `p`! -/
theorem fixedMarginalFiniteJetImageAt_iff_of_axisRescale {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (c_C : D.Φ → ℂ) (hc_ne : ∀ τ : D.Φ, c_C τ ≠ 0)
    (hs : ∀ τ : D.Φ, TM'.s_upper τ = c_C τ * TM.s_upper τ)
    (ha : ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ TM'.a = u * TM.a)
    (hX : ∀ τ : D.Φ,
      (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
        ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun σ ↦ New.ιₚ (c_C σ)))
    (hU :
      TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).rescale (fun σ ↦ New.ιₚ (c_C σ)))
    (l : D.Φ → ℕ) (𝔪 : New.Modulus D.E) (c_v : ℂ_[p]) :
    FixedMarginalFiniteJetImageAt (D := D) TM' l 𝔪 p c_v ↔
      FixedMarginalFiniteJetImageAt (D := D) TM l 𝔪 p c_v := by
  let C_l : ℂ_[p] := ∏ τ : D.Φ, (New.ιₚ (c_C τ) : ℂ_[p]) ^ l τ
  have hC_ne : C_l ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦
    pow_ne_zero _ ((map_ne_zero New.ιₚ).2 (hc_ne τ))
  let L : (MarginalIdx D.Φ l → ℂ_[p]) →ₗ[New.valRingCp p] (MarginalIdx D.Φ l → ℂ_[p]) :=
    (LinearMap.lsmul ℂ_[p] (MarginalIdx D.Φ l → ℂ_[p]) C_l).restrictScalars (New.valRingCp p)
  have hL_inj : Function.Injective L := fun x y hxy ↦ by
    funext α
    have hα : C_l * x α = C_l * y α := congrFun hxy α
    exact mul_left_cancel₀ hC_ne hα
  let M_cv : (MarginalIdx D.Φ l → ℂ_[p]) →ₗ[New.valRingCp p] (MarginalIdx D.Φ l → ℂ_[p]) :=
    (LinearMap.lsmul ℂ_[p] (MarginalIdx D.Φ l → ℂ_[p])
      ((c_v / New.ιₚ (levelDet D)) ^ 12)).restrictScalars (New.valRingCp p)
  have hcomm : M_cv.comp L = L.comp M_cv := by
    ext v α
    simp only [M_cv, L, LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.lsmul_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  unfold FixedMarginalFiniteJetImageAt
  rw [nativeIndicatorSpan_eq_smul_of_axisRescale c_C hs ha 𝔪 l,
    powerOneMarginalImage_eq_smul_of_axisRescale (fun σ ↦ New.ιₚ (c_C σ)) hX hU l]
  change (nativeIndicatorSpan (D := D) TM 𝔪 l).map L =
      ((powerOneMarginalImage (D := D) TM l).map L).map M_cv ↔
    nativeIndicatorSpan (D := D) TM 𝔪 l = (powerOneMarginalImage (D := D) TM l).map M_cv
  rw [← Submodule.map_comp, hcomm, Submodule.map_comp]
  exact (Submodule.map_injective_of_injective hL_inj).eq_iff

/-- **UNCONDITIONAL off-level finite-jet family transport under arbitrary nonzero axis rescaling**
(ZERO unit-norm condition on `c_C` at ANY prime!). -/
theorem fixedMarginalFiniteJetImageOffLevel_of_axisRescale
    {TM TM' : ∀ s : ℕ, ERH.ThetaModel P s}
    (hv : ∀ s : ℕ, (TM s).v = 1) (hv' : ∀ s : ℕ, (TM' s).v = 1)
    (c_C : ∀ s : ℕ, P.Φ s → ℂ) (hc_ne : ∀ s τ, c_C s τ ≠ 0)
    (hs : ∀ s τ, (TM' s).s_upper τ = c_C s τ * (TM s).s_upper τ)
    (ha : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ (TM' s).a = u * (TM s).a)
    (hX : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p] (τ : P.Φ s),
      ((TM' s).X τ).map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
        (((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom)).rescale (fun σ ↦ New.ιₚ (c_C s σ)))
    (hU : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      (TM' s).U.map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
        ((TM s).U.map (New.ιₚ.comp (TM s).K.val.toRingHom)).rescale (fun σ ↦ New.ιₚ (c_C s σ)))
    (hFJ : FixedMarginalFiniteJetImageOffLevel TM) :
    FixedMarginalFiniteJetImageOffLevel TM' := by
  intro D l hl 𝔪 h𝔪 p _ _ h0 h1 c_v hc_le hc_eq
  obtain ⟨hprim_le, hprim_eq⟩ := isPrimitiveSection_witness_transfer (hv D.towerExp) (hv' D.towerExp) p hc_le hc_eq
  exact (fixedMarginalFiniteJetImageAt_iff_of_axisRescale (c_C D.towerExp) (hc_ne D.towerExp)
    (hs D.towerExp) (ha D.towerExp p) (hX D.towerExp p) (hU D.towerExp p) l 𝔪 c_v).2
    (hFJ D l hl 𝔪 h𝔪 p h0 h1 c_v hprim_le hprim_eq)

/-- **UNCONDITIONAL all-prime finite-jet family transport under arbitrary nonzero axis rescaling**
(ZERO unit-norm condition on `c_C` at ANY prime!). -/
theorem fixedMarginalFiniteJetImage_of_axisRescale
    {TM TM' : ∀ s : ℕ, ERH.ThetaModel P s}
    (hv : ∀ s : ℕ, (TM s).v = 1) (hv' : ∀ s : ℕ, (TM' s).v = 1)
    (c_C : ∀ s : ℕ, P.Φ s → ℂ) (hc_ne : ∀ s τ, c_C s τ ≠ 0)
    (hs : ∀ s τ, (TM' s).s_upper τ = c_C s τ * (TM s).s_upper τ)
    (ha : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ u : ℂ, ‖(New.ιₚ u : ℂ_[p])‖ = 1 ∧ (TM' s).a = u * (TM s).a)
    (hX : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p] (τ : P.Φ s),
      ((TM' s).X τ).map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
        (((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom)).rescale (fun σ ↦ New.ιₚ (c_C s σ)))
    (hU : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      (TM' s).U.map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
        ((TM s).U.map (New.ιₚ.comp (TM s).K.val.toRingHom)).rescale (fun σ ↦ New.ιₚ (c_C s σ)))
    (hFJ : FixedMarginalFiniteJetImage TM) :
    FixedMarginalFiniteJetImage TM' := by
  intro D l hl 𝔪 h𝔪 p _ _ c_v hc_le hc_eq
  obtain ⟨hprim_le, hprim_eq⟩ := isPrimitiveSection_witness_transfer (hv D.towerExp) (hv' D.towerExp) p hc_le hc_eq
  exact (fixedMarginalFiniteJetImageAt_iff_of_axisRescale (c_C D.towerExp) (hc_ne D.towerExp)
    (hs D.towerExp) (ha D.towerExp p) (hX D.towerExp p) (hU D.towerExp p) l 𝔪 c_v).2
    (hFJ D l hl 𝔪 h𝔪 p c_v hprim_le hprim_eq)

/-- **Exact `powerOneMarginalImage` equality under unit-norm diagonal axis rescaling (`‖c τ‖ = 1`).** -/
theorem powerOneMarginalImage_eq_of_unitAxisRescale {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (c : D.Φ → ℂ_[p]) (hc : ∀ τ : D.Φ, ‖c τ‖ = 1)
    (hX : ∀ τ : D.Φ,
      (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
        ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c)
    (hU :
      TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
        (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c)
    (l : D.Φ → ℕ) :
    powerOneMarginalImage (D := D) TM' l = powerOneMarginalImage (D := D) TM l := by
  rw [powerOneMarginalImage_eq_smul_of_axisRescale c hX hU l]
  have hnorm : ‖∏ τ : D.Φ, c τ ^ l τ‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ by rw [norm_pow, hc τ, one_pow]
  obtain ⟨cu, hcu⟩ := exists_unit_valRingCp_of_norm_eq_one hnorm
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hsm : ((LinearMap.lsmul ℂ_[p] (MarginalIdx D.Φ l → ℂ_[p]) (∏ τ : D.Φ, c τ ^ l τ)).restrictScalars
        (New.valRingCp p)) v = (cu : New.valRingCp p) • v := by
      ext α
      change (∏ τ : D.Φ, c τ ^ l τ) * v α = ((cu : New.valRingCp p) : ℂ_[p]) * v α
      rw [hcu]
    rw [hsm]
    exact Submodule.smul_mem _ (cu : New.valRingCp p) hv
  · intro v hv
    refine ⟨((cu⁻¹ : (New.valRingCp p)ˣ) : New.valRingCp p) • v,
      Submodule.smul_mem _ ((cu⁻¹ : (New.valRingCp p)ˣ) : New.valRingCp p) hv, ?_⟩
    ext α
    change (∏ τ : D.Φ, c τ ^ l τ) *
      ((((cu⁻¹ : (New.valRingCp p)ˣ) : New.valRingCp p) : ℂ_[p]) * v α) = v α
    rw [← mul_assoc, ← hcu]
    have hmul : (((cu : New.valRingCp p) : ℂ_[p]) * (((cu⁻¹ : (New.valRingCp p)ˣ) : New.valRingCp p) : ℂ_[p])) = 1 := by
      exact_mod_cast congrArg Subtype.val (Units.mul_inv cu)
    rw [hmul, one_mul]

/-- **Actual H.1 local formal-module bound transport under unit-norm diagonal axis rescaling.** -/
def h1LocalFormalModuleBound_of_unitAxisRescale {D : New.Data P}
    {TM TM' : ERH.ThetaModel P D.towerExp} {l : D.Φ → ℕ}
    (hch : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ c : D.Φ → ℂ_[p], (∀ τ, ‖c τ‖ = 1) ∧
        (∀ τ : D.Φ,
          (TM'.X τ).map (New.ιₚ.comp TM'.K.val.toRingHom) =
            ((TM.X τ).map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c) ∧
        TM'.U.map (New.ιₚ.comp TM'.K.val.toRingHom) =
          (TM.U.map (New.ιₚ.comp TM.K.val.toRingHom)).rescale c)
    (B : H1LocalFormalModuleBound (D := D) TM l) :
    H1LocalFormalModuleBound (D := D) TM' l where
  F := B.F
  numberField_F := B.numberField_F
  h := B.h
  errSupp := B.errSupp
  errSupp_prime := B.errSupp_prime
  E_p := B.E_p
  E_p_nonneg := B.E_p_nonneg
  E_p_eq_zero_of_notMem := B.E_p_eq_zero_of_notMem
  attained := fun ι ↦ by
    let : New.PadicPlace ι.prime := ⟨New.complexToCp ι.iso⟩
    obtain ⟨v, α, hv_mem, hnorm⟩ := B.attained ι
    obtain ⟨c, hc, hX, hU⟩ := hch ι.prime
    exact ⟨v, α,
      (powerOneMarginalImage_eq_of_unitAxisRescale c hc hX hU l).symm ▸ hv_mem,
      hnorm⟩
  primeSum_le := B.primeSum_le
  errorBudget_le := B.errorBudget_le

/-- **Global H.1 lower-module transport under unit-norm diagonal axis rescaling.** -/
theorem allDataH1LocalFormalModuleBound_of_unitAxisRescale
    {TM TM' : ∀ s : ℕ, ERH.ThetaModel P s}
    (hch : ∀ (s p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ c : P.Φ s → ℂ_[p], (∀ τ, ‖c τ‖ = 1) ∧
        (∀ τ : P.Φ s,
          ((TM' s).X τ).map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
            (((TM s).X τ).map (New.ιₚ.comp (TM s).K.val.toRingHom)).rescale c) ∧
        (TM' s).U.map (New.ιₚ.comp (TM' s).K.val.toRingHom) =
          ((TM s).U.map (New.ιₚ.comp (TM s).K.val.toRingHom)).rescale c)
    (hH1 : AllDataH1LocalFormalModuleBound TM) :
    AllDataH1LocalFormalModuleBound TM' := fun D l hl ↦
  let ⟨B⟩ := hH1 D l hl
  ⟨h1LocalFormalModuleBound_of_unitAxisRescale (fun p _ _ ↦ hch D.towerExp p) B⟩

end ActualLowerModules

end LowerModuleCoordAndFieldTransport

/-! ### Section 6K: Overfield Base-Change Isomorphisms & Invariance of Tangent Separation / Projective Readings (`C-LOWER-INVERSE` / `M-CHART`)

Because `embValRing (p := p)` and `ResidueField (embValRing (p := p))` depend only on `(p, ιₚ)`
and NOT on the coefficient number field `F`, base change along `Spec (𝓞 F₂) ⟶ Spec (𝓞 F₁)` induces
canonical `𝓞 (P.E s)`-linear isomorphisms on BOTH `placeModel` and `specialFibre`, yielding:
1. **Abstract Picard-class & scheme-isomorphism invariance:**
   `separatesTangentAtZero_of_iso`, `separatesTangentAtZero_of_picClass_eq`,
   `liftableSeparatesTangentAtZero_of_iso`, and `liftableSeparatesTangentAtZero_of_picClass_eq`.
2. **Canonical overfield `placeModel` & `specialFibre` isomorphisms on `ERH.canonicalCMStageOver`:**
   `canonicalCMStageOver_placeModel_iso` and `canonicalCMStageOver_specialFibre_iso` (commuting
   with `fibreToPlace` and preserving all `placeLine` Picard classes).
3. **Exact two-way overfield invariance:**
   `separatesTangentAtZero_canonicalCMStageOver_iff`, `separatesTangentAtZero_iff_of_overfield`,
   `liftableSeparatesTangentAtZero_canonicalCMStageOver_iff`,
   `liftableSeparatesTangentAtZero_iff_of_overfield`,
   `hasTameProjectiveReading_canonicalCMStageOver_iff`, and
   `hasTameProjectiveReading_iff_of_overfield`.
4. **Chart-stage & canonical-stage `PrincipalOffLevelLocalChart` / `PrincipalOffLevelIntegralLocalChart`
   constructors on `ERH.JointStageRealization`:**
   `JointStageRealization.exists_principalOffLevelLocalChart{_over,}_of_{chartStage,canonical}_sepTan3`,
   `JointStageRealization.exists_principalOffLevelIntegralLocalChart{_over,}`, and
   `JointStageRealization.exists_principalOffLevelIntegralLocalChart{_over,}_of_{chartStage,canonical}_liftable`. -/

section OverfieldBaseChangeInvariance

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory AlgebraicGeometry NumberField New
open New.Variety New.Space ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open IsLocalRing (ResidueField residue)
open scoped MonoidalCategory Classical

private lemma mul_ringInverse_cancel_left_unit {R : Type*} [CommRing R] {u a b : R}
    (hu : IsUnit u) (hb : IsUnit b) :
    (u * a) * Ring.inverse (u * b) = a * Ring.inverse b := by
  have hub : IsUnit (u * b) := hu.mul hb
  have hinv : Ring.inverse (u * b) = Ring.inverse u * Ring.inverse b := by
    apply hub.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hub]
    symm
    calc (u * b) * (Ring.inverse u * Ring.inverse b)
        = (u * Ring.inverse u) * (b * Ring.inverse b) := by ring
      _ = 1 * 1 := by rw [Ring.mul_inverse_cancel _ hu, Ring.mul_inverse_cancel _ hb]
      _ = 1 := one_mul 1
  rw [hinv]
  calc (u * a) * (Ring.inverse u * Ring.inverse b)
      = (u * Ring.inverse u) * (a * Ring.inverse b) := by ring
    _ = 1 * (a * Ring.inverse b) := by rw [Ring.mul_inverse_cancel _ hu]
    _ = a * Ring.inverse b := one_mul _

private lemma separatesTangentAtZero_of_iso_mp {κ I₁ I₂ : Type} [Field κ]
    {Q₁ Q₂ : Over (Spec (CommRingCat.of κ))} [AddObj Q₁] [AddObj Q₂]
    (e : Q₁ ≅ Q₂) (he0 : (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ Q₁) ≫ e.hom = 0)
    {L₁ : LineBundle Q₁.left I₁} {L₂ : LineBundle Q₂.left I₂}
    (hpic : L₁.picClass = L₂.picClass.pull e.hom.left)
    (hsep₂ : SeparatesTangentAtZero Q₂ L₂) :
    SeparatesTangentAtZero Q₁ L₁ := by
  obtain ⟨Φ, u, hu, hread⟩ := exists_isSectionLift e.hom hpic
  intro v₁ hv₁0 hkill₁
  let v₂ : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ Q₂ := v₁ ≫ e.hom
  have hv₂0 : specMap (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ v₂.left =
      (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ Q₂).left := by
    change specMap (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ (v₁.left ≫ e.hom.left) = _
    rw [← Category.assoc, hv₁0]
    exact congrArg CommaMorphism.left he0
  have hv₂_eq : v₂ = 0 := by
    apply hsep₂ v₂ hv₂0
    intro s₁ s₂ j hj hu₂
    obtain ⟨i, hi0⟩ := L₁.exists_landsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ Q₁).left
    have hi : LandsIn v₁.left (L₁.opens i) :=
      (New.isSqZeroExt_fstHom (R := κ) (M := κ)).landsIn_of_comp (hv₁0.symm ▸ hi0)
    have hj' : LandsIn (v₁.left ≫ e.hom.left) (L₂.opens j) := hj
    have hu_u : IsUnit (u (i, j) _ v₁.left) :=
      hu.2 (i, j) _ v₁.left (landsIn_inf.2 ⟨hi, landsIn_preimage.2 hj'⟩)
    have hs₁ : (Φ s₁).val i _ v₁.left = u (i, j) _ v₁.left * s₁.val j _ v₂.left :=
      hread s₁ i j _ v₁.left hi hj'
    have hs₂ : (Φ s₂).val i _ v₁.left = u (i, j) _ v₁.left * s₂.val j _ v₂.left :=
      hread s₂ i j _ v₁.left hi hj'
    have hrat : (Φ s₁).val i _ v₁.left * Ring.inverse ((Φ s₂).val i _ v₁.left) =
        s₁.val j _ v₂.left * Ring.inverse (s₂.val j _ v₂.left) := by
      rw [hs₁, hs₂]
      exact mul_ringInverse_cancel_left_unit hu_u hu₂
    rw [← hrat]
    exact hkill₁ (Φ s₁) (Φ s₂) i hi (hs₂ ▸ hu_u.mul hu₂)
  have hzero_comp : (0 : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ Q₁) ≫ e.hom = 0 := by
    have h0_def : (0 : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ Q₁) =
        toUnit _ ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ Q₁) := (AddMonObj.comp_zero _).symm
    rw [h0_def, Category.assoc, he0, AddMonObj.comp_zero]
  exact (cancel_mono e.hom).1 (hv₂_eq.trans hzero_comp.symm)

/-- **Scheme-isomorphism & Picard-class invariance of `SeparatesTangentAtZero`:**
if `e : Q₁ ≅ Q₂` preserves `0` and `L₁.picClass = L₂.picClass.pull e.hom.left`, then
`SeparatesTangentAtZero Q₁ L₁ ↔ SeparatesTangentAtZero Q₂ L₂`. -/
theorem separatesTangentAtZero_of_iso {κ I₁ I₂ : Type} [Field κ]
    {Q₁ Q₂ : Over (Spec (CommRingCat.of κ))} [AddObj Q₁] [AddObj Q₂]
    (e : Q₁ ≅ Q₂) (he0 : (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ Q₁) ≫ e.hom = 0)
    {L₁ : LineBundle Q₁.left I₁} {L₂ : LineBundle Q₂.left I₂}
    (hpic : L₁.picClass = L₂.picClass.pull e.hom.left) :
    SeparatesTangentAtZero Q₁ L₁ ↔ SeparatesTangentAtZero Q₂ L₂ := by
  have he0_inv : (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ Q₂) ≫ e.inv = 0 := by
    rw [← he0, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hpic_inv : L₂.picClass = L₁.picClass.pull e.inv.left := by
    rw [hpic, ← Pic.pull_comp]
    have hid : e.inv.left ≫ e.hom.left = 𝟙 Q₂.left := congrArg CommaMorphism.left e.inv_hom_id
    rw [hid, Pic.pull_id]
  exact ⟨separatesTangentAtZero_of_iso_mp e.symm he0_inv hpic_inv,
    separatesTangentAtZero_of_iso_mp e he0 hpic⟩

/-- **Picard-class invariance of `SeparatesTangentAtZero`:**
`SeparatesTangentAtZero Q L` depends only on `L.picClass`. -/
theorem separatesTangentAtZero_of_picClass_eq {κ I₁ I₂ : Type} [Field κ]
    {Q : Over (Spec (CommRingCat.of κ))} [AddObj Q]
    {L₁ : LineBundle Q.left I₁} {L₂ : LineBundle Q.left I₂}
    (hpic : L₁.picClass = L₂.picClass) :
    SeparatesTangentAtZero Q L₁ ↔ SeparatesTangentAtZero Q L₂ :=
  separatesTangentAtZero_of_iso (Iso.refl Q) (Category.comp_id _) (by simpa [Pic.pull_id] using hpic)

private lemma liftableSeparatesTangentAtZero_of_iso_mp {R I₁ I₂ : Type} [CommRing R] [IsLocalRing R]
    {A₁ A₂ : Over (Spec (CommRingCat.of R))}
    {A₁₀ A₂₀ : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj A₁₀] [AddObj A₂₀]
    {j₁ : A₁₀.left ⟶ A₁.left} {sq₁ : IsPullback j₁ A₁₀.hom A₁.hom (specMap (residue R))}
    {j₂ : A₂₀.left ⟶ A₂.left} {sq₂ : IsPullback j₂ A₂₀.hom A₂.hom (specMap (residue R))}
    (e : A₁ ≅ A₂) (e₀ : A₁₀ ≅ A₂₀)
    (he₀_0 : (0 : 𝟙_ (Over (Spec (CommRingCat.of (ResidueField R)))) ⟶ A₁₀) ≫ e₀.hom = 0)
    (hcomm : j₁ ≫ e.hom.left = e₀.hom.left ≫ j₂)
    {L₁ : LineBundle A₁.left I₁} {L₂ : LineBundle A₂.left I₂}
    (hpic : L₁.picClass = L₂.picClass.pull e.hom.left)
    (hsep₂ : LiftableSeparatesTangentAtZero A₂ j₂ sq₂ L₂) :
    LiftableSeparatesTangentAtZero A₁ j₁ sq₁ L₁ := by
  let κ := ResidueField R
  let red₁ := pullSections (L := L₁) (M := L₁.pull j₁) (residue R) sq₁.w rfl
  let red₂ := pullSections (L := L₂) (M := L₂.pull j₂) (residue R) sq₂.w rfl
  obtain ⟨Φ, u, hu, hread⟩ := exists_isSectionLift e.hom hpic
  intro v₁ hv₁0 hkill₁
  let v₂ : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ A₂₀ := v₁ ≫ e₀.hom
  have hv₂0 : specMap (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ v₂.left =
      (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₂₀).left := by
    change specMap (TrivSqZeroExt.fstHom κ κ κ).toRingHom ≫ (v₁.left ≫ e₀.hom.left) = _
    rw [← Category.assoc, hv₁0]
    exact congrArg CommaMorphism.left he₀_0
  have hv₂_eq : v₂ = 0 := by
    apply hsep₂ v₂ hv₂0
    rintro _ _ ⟨s₁, rfl⟩ ⟨s₂, rfl⟩ j hj hu₂
    obtain ⟨i, hi0⟩ := (L₁.pull j₁).exists_landsIn
      (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₁₀).left
    have hi : LandsIn v₁.left ((L₁.pull j₁).opens i) :=
      (New.isSqZeroExt_fstHom (R := κ) (M := κ)).landsIn_of_comp (hv₁0.symm ▸ hi0)
    have hi_A : LandsIn (v₁.left ≫ j₁) (L₁.opens i) := landsIn_preimage.1 hi
    have hj_A : LandsIn ((v₁.left ≫ j₁) ≫ e.hom.left) (L₂.opens j) := by
      rw [Category.assoc, hcomm, ← Category.assoc]
      exact landsIn_preimage.1 hj
    have hu_u : IsUnit (u (i, j) _ (v₁.left ≫ j₁)) :=
      hu.2 (i, j) _ (v₁.left ≫ j₁) (landsIn_inf.2 ⟨hi_A, landsIn_preimage.2 hj_A⟩)
    have hval (s : L₂.H0 R) :
        (red₁ (Φ s)).val i _ v₁.left = u (i, j) _ (v₁.left ≫ j₁) * (red₂ s).val j _ v₂.left := by
      change (Φ s).val i _ (v₁.left ≫ j₁) = u (i, j) _ (v₁.left ≫ j₁) * s.val j _ (v₂.left ≫ j₂)
      have hr := hread s i j _ (v₁.left ≫ j₁) hi_A hj_A
      have hpt : (v₁.left ≫ j₁) ≫ e.hom.left = v₂.left ≫ j₂ := by
        rw [Category.assoc, hcomm, ← Category.assoc]
        rfl
      rw [hpt] at hr
      exact hr
    have hrat : (red₁ (Φ s₁)).val i _ v₁.left * Ring.inverse ((red₁ (Φ s₂)).val i _ v₁.left) =
        (red₂ s₁).val j _ v₂.left * Ring.inverse ((red₂ s₂).val j _ v₂.left) := by
      rw [hval s₁, hval s₂]
      exact mul_ringInverse_cancel_left_unit hu_u hu₂
    rw [← hrat]
    exact hkill₁ (red₁ (Φ s₁)) (red₁ (Φ s₂)) ⟨Φ s₁, rfl⟩ ⟨Φ s₂, rfl⟩ i hi (hval s₂ ▸ hu_u.mul hu₂)
  have hzero_comp : (0 : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ A₁₀) ≫ e₀.hom = 0 := by
    have h0_def : (0 : Over.mk (specMap (algebraMap κ (TrivSqZeroExt κ κ))) ⟶ A₁₀) =
        toUnit _ ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A₁₀) := (AddMonObj.comp_zero _).symm
    rw [h0_def, Category.assoc, he₀_0, AddMonObj.comp_zero]
  exact (cancel_mono e₀.hom).1 (hv₂_eq.trans hzero_comp.symm)

/-- **Scheme-isomorphism & Picard-class invariance of `LiftableSeparatesTangentAtZero`:**
if `(e, e₀)` is an isomorphism of models and special fibres preserving `0` and commuting with
`j₁, j₂`, and `L₁.picClass = L₂.picClass.pull e.hom.left`, then
`LiftableSeparatesTangentAtZero A₁ j₁ sq₁ L₁ ↔ LiftableSeparatesTangentAtZero A₂ j₂ sq₂ L₂`. -/
theorem liftableSeparatesTangentAtZero_of_iso {R I₁ I₂ : Type} [CommRing R] [IsLocalRing R]
    {A₁ A₂ : Over (Spec (CommRingCat.of R))}
    {A₁₀ A₂₀ : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj A₁₀] [AddObj A₂₀]
    {j₁ : A₁₀.left ⟶ A₁.left} {sq₁ : IsPullback j₁ A₁₀.hom A₁.hom (specMap (residue R))}
    {j₂ : A₂₀.left ⟶ A₂.left} {sq₂ : IsPullback j₂ A₂₀.hom A₂.hom (specMap (residue R))}
    (e : A₁ ≅ A₂) (e₀ : A₁₀ ≅ A₂₀)
    (he₀_0 : (0 : 𝟙_ (Over (Spec (CommRingCat.of (ResidueField R)))) ⟶ A₁₀) ≫ e₀.hom = 0)
    (hcomm : j₁ ≫ e.hom.left = e₀.hom.left ≫ j₂)
    {L₁ : LineBundle A₁.left I₁} {L₂ : LineBundle A₂.left I₂}
    (hpic : L₁.picClass = L₂.picClass.pull e.hom.left) :
    LiftableSeparatesTangentAtZero A₁ j₁ sq₁ L₁ ↔ LiftableSeparatesTangentAtZero A₂ j₂ sq₂ L₂ := by
  have he₀_inv : (0 : 𝟙_ (Over (Spec (CommRingCat.of (ResidueField R)))) ⟶ A₂₀) ≫ e₀.inv = 0 := by
    rw [← he₀_0, Category.assoc, e₀.hom_inv_id, Category.comp_id]
  have hcomm_inv : j₂ ≫ e.inv.left = e₀.inv.left ≫ j₁ := by
    have h_e : e.hom.left ≫ e.inv.left = 𝟙 A₁.left := congrArg CommaMorphism.left e.hom_inv_id
    have h_e0 : e₀.inv.left ≫ e₀.hom.left = 𝟙 A₂₀.left := congrArg CommaMorphism.left e₀.inv_hom_id
    calc j₂ ≫ e.inv.left
        = (𝟙 A₂₀.left ≫ j₂) ≫ e.inv.left := by rw [Category.id_comp]
      _ = ((e₀.inv.left ≫ e₀.hom.left) ≫ j₂) ≫ e.inv.left := by rw [h_e0]
      _ = e₀.inv.left ≫ (e₀.hom.left ≫ j₂) ≫ e.inv.left := by simp only [Category.assoc]
      _ = e₀.inv.left ≫ (j₁ ≫ e.hom.left) ≫ e.inv.left := by rw [← hcomm]
      _ = e₀.inv.left ≫ j₁ ≫ (e.hom.left ≫ e.inv.left) := by simp only [Category.assoc]
      _ = e₀.inv.left ≫ j₁ := by rw [h_e, Category.comp_id]
  have hpic_inv : L₂.picClass = L₁.picClass.pull e.inv.left := by
    rw [hpic, ← Pic.pull_comp]
    have hid : e.inv.left ≫ e.hom.left = 𝟙 A₂.left := congrArg CommaMorphism.left e.inv_hom_id
    rw [hid, Pic.pull_id]
  exact ⟨liftableSeparatesTangentAtZero_of_iso_mp e.symm e₀.symm he₀_inv hcomm_inv hpic_inv,
    liftableSeparatesTangentAtZero_of_iso_mp e e₀ he₀_0 hcomm hpic⟩

/-- **Picard-class invariance of `LiftableSeparatesTangentAtZero`:**
`LiftableSeparatesTangentAtZero A j₀ sq L` depends only on `L.picClass`. -/
theorem liftableSeparatesTangentAtZero_of_picClass_eq {R I₁ I₂ : Type} [CommRing R] [IsLocalRing R]
    {A : Over (Spec (CommRingCat.of R))}
    {A₀ : Over (Spec (CommRingCat.of (ResidueField R)))} [AddObj A₀]
    {j₀ : A₀.left ⟶ A.left} {sq : IsPullback j₀ A₀.hom A.hom (specMap (residue R))}
    {L₁ : LineBundle A.left I₁} {L₂ : LineBundle A.left I₂}
    (hpic : L₁.picClass = L₂.picClass) :
    LiftableSeparatesTangentAtZero A j₀ sq L₁ ↔ LiftableSeparatesTangentAtZero A j₀ sq L₂ :=
  liftableSeparatesTangentAtZero_of_iso (Iso.refl A) (Iso.refl A₀) (Category.comp_id _)
    (by simp) (by simpa [Pic.pull_id] using hpic)

section CanonicalStageOverIsos

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- Helper: compose two `IsGroupBaseChange` squares into a single `IsGroupBaseChange` over the
composite base morphism `b₁ ≫ b₂`. -/
private lemma isGroupBaseChange_comp_base {S₀ S₁ S₂ : Scheme.{0}} {R : Type} [Ring R]
    {b₁ : S₂ ⟶ S₁} {b₂ : S₁ ⟶ S₀} {b : S₂ ⟶ S₀} (hb : b₁ ≫ b₂ = b)
    {A₀ : Over S₀} [AddObj A₀] [ModuleObj R A₀]
    {A₁ : Over S₁} [AddObj A₁] [ModuleObj R A₁]
    {A₂ : Over S₂} [AddObj A₂] [ModuleObj R A₂]
    {p₁ : (Over.map b₁).obj A₂ ⟶ A₁} {p₂ : (Over.map b₂).obj A₁ ⟶ A₀}
    (h₁ : IsGroupBaseChange (R := R) b₁ p₁) (h₂ : IsGroupBaseChange (R := R) b₂ p₂) :
    IsGroupBaseChange (R := R) b
      (Over.homMk (p₁.left ≫ p₂.left) (by
        change (p₁.left ≫ p₂.left) ≫ A₀.hom = A₂.hom ≫ b
        rw [Category.assoc, h₂.isPullback.w, ← Category.assoc, h₁.isPullback.w,
          Category.assoc, hb]) : (Over.map b).obj A₂ ⟶ A₀) := by
  subst hb
  refine
    { isPullback := h₁.isPullback.paste_horiz h₂.isPullback
      linear := fun {U} ↦ ?_ }
  let p_comp : (Over.map (b₁ ≫ b₂)).obj A₂ ⟶ A₀ :=
    Over.homMk (p₁.left ≫ p₂.left) (by
      change (p₁.left ≫ p₂.left) ≫ A₀.hom = A₂.hom ≫ (b₁ ≫ b₂)
      rw [Category.assoc, h₂.isPullback.w, ← Category.assoc, h₁.isPullback.w, Category.assoc])
  let eU : (Over.map (b₁ ≫ b₂)).obj U ⟶ (Over.map b₂).obj ((Over.map b₁).obj U) :=
    Over.homMk (𝟙 U.left) (by simp [Category.assoc])
  have heq (u : U ⟶ A₂) :
      (Over.map (b₁ ≫ b₂)).map u ≫ p_comp =
      eU ≫ ((Over.map b₂).map ((Over.map b₁).map u ≫ p₁) ≫ p₂) := by
    apply Over.OverMorphism.ext
    simp [p_comp, eU, Category.assoc]
  refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
  · change (Over.map (b₁ ≫ b₂)).map (u + v) ≫ p_comp =
      (Over.map (b₁ ≫ b₂)).map u ≫ p_comp + (Over.map (b₁ ≫ b₂)).map v ≫ p_comp
    rw [heq, heq, heq, h₁.linear.map_add, h₂.linear.map_add, comp_add]
  · change (Over.map (b₁ ≫ b₂)).map (c • u) ≫ p_comp = c • ((Over.map (b₁ ≫ b₂)).map u ≫ p_comp)
    rw [heq, heq, h₁.linear.map_smul, h₂.linear.map_smul, ModuleObj.comp_smul]

/-- Helper: two `IsGroupBaseChange`s of the same target `A₀` along the same base morphism `b` are
canonically `R`-linearly isomorphic over `S'`, commuting with their projections to `A₀`. -/
private lemma exists_linearIso_of_same_baseChange {S S' : Scheme.{0}} {R : Type} [Ring R]
    {b : S' ⟶ S} {A₀ : Over S} [AddObj A₀] [ModuleObj R A₀]
    {X Y : Over S'} [AddObj X] [AddObj Y] [ModuleObj R X] [ModuleObj R Y]
    {pX : (Over.map b).obj X ⟶ A₀} {pY : (Over.map b).obj Y ⟶ A₀}
    (hX : IsGroupBaseChange (R := R) b pX) (hY : IsGroupBaseChange (R := R) b pY) :
    ∃ e : X ≅ Y, IsLinear (R := R) e.hom ∧ IsLinear (R := R) e.inv ∧
      e.hom.left ≫ pY.left = pX.left := by
  have : IsLinear (R := R) (𝟙 A₀) :=
    { toIsAddMonHom := isAdditive_of_universal (by simp)
      smul_id_comp := fun c ↦ by simp }
  obtain ⟨v, comm_v, hv, -⟩ := hX.exists_hom_baseChange hY (𝟙 _) (𝟙 A₀)
  obtain ⟨w, comm_w, hw, -⟩ := hY.exists_hom_baseChange hX (𝟙 _) (𝟙 A₀)
  have hvw : v ≫ w = 𝟙 X := by
    apply hX.pointEquiv.injective
    have h1 := comm_w v
    have h2 := comm_v (𝟙 X)
    simp only [NatTrans.id_app, Category.id_comp, Category.comp_id] at h1 h2
    exact h1.trans h2
  have hwv : w ≫ v = 𝟙 Y := by
    apply hY.pointEquiv.injective
    have h1 := comm_v w
    have h2 := comm_w (𝟙 Y)
    simp only [NatTrans.id_app, Category.id_comp, Category.comp_id] at h1 h2
    exact h1.trans h2
  have hproj : v.left ≫ pY.left = pX.left := by
    have h1 := comm_v (𝟙 X)
    simp only [NatTrans.id_app, Category.id_comp, Category.comp_id] at h1
    have h2 := congrArg CommaMorphism.left h1
    simpa [IsGroupBaseChange.pointEquiv_apply] using h2
  exact ⟨⟨v, w, hvw, hwv⟩, hv, hw, hproj⟩

/-- **Canonical overfield `placeModel` & `specialFibre` isomorphisms on `ERH.canonicalCMStageOver`:**
for EVERY `F ≥ ERH.canonicalCMStageField P s` and EVERY prime `p`, constructs simultaneous
`𝓞 (P.E s)`-linear isomorphisms
`e_p : placeModel F (ERH.canonicalCMStageOver P s F hF) p ≅ placeModel F₀ (ERH.canonicalCMStage P s) p`
and
`e₀ : specialFibre F (ERH.canonicalCMStageOver P s F hF) p ≅ specialFibre F₀ (ERH.canonicalCMStage P s) p`
commuting with `fibreToPlace` and preserving `placeLine ... n` and special-fibre `((line.pull fibreMap).pow n)`
in `Pic` for EVERY `n : ℕ`! -/
theorem canonicalCMStageOver_placeModel_and_specialFibre_iso {s : ℕ}
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := ERH.canonicalCMStage P s
    let B := ERH.canonicalCMStageOver P s F hF
    let F₀ := ERH.canonicalCMStageField P s
    let hostG := G.principal.model G.parallelogram
    let hostB := B.principal.model B.parallelogram
    letI : ModuleObj (𝓞 (P.E s)) hostG.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) hostB.group := B.action
    ∃ (e_p : placeModel F.val.toRingHom hostB p ≅ placeModel F₀.val.toRingHom hostG p)
      (e₀ : specialFibre F.val.toRingHom hostB p ≅ specialFibre F₀.val.toRingHom hostG p),
      IsLinear (R := 𝓞 (P.E s)) e_p.hom ∧
      IsLinear (R := 𝓞 (P.E s)) e_p.inv ∧
      IsLinear (R := 𝓞 (P.E s)) e₀.hom ∧
      fibreToPlace F.val.toRingHom hostB p ≫ e_p.hom.left =
        e₀.hom.left ≫ fibreToPlace F₀.val.toRingHom hostG p ∧
      (∀ n : ℕ, (placeLine F.val.toRingHom hostB p n).picClass =
        Pic.pull e_p.hom.left (placeLine F₀.val.toRingHom hostG p n).picClass) ∧
      (∀ n : ℕ, ((hostB.line.pull (fibreMap F.val.toRingHom hostB p)).pow n).picClass =
        Pic.pull e₀.hom.left ((hostG.line.pull (fibreMap F₀.val.toRingHom hostG p)).pow n).picClass) ∧
      (B.principal.line.pull
          ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app B.principal.group).left).picClass =
        Pic.pull e_p.hom.left
          (G.principal.line.pull
            ((Over.mapPullbackAdj (integralBase F₀.val.toRingHom p)).counit.app G.principal.group).left).picClass := by
  intro G B F₀ hostG hostB
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) B.principal.group := B.action
  let _ : ModuleObj (𝓞 (P.E s)) hostG.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) hostB.group := B.action
  let _ : ModuleObj (𝓞 (P.E s))
      (MarkedPrincipalCMStage.toIntegralCMStage P s (ERH.canonicalCMStage P s)).principal.group :=
    G.action
  let _ : ModuleObj (𝓞 (P.E s))
      (MarkedPrincipalCMStage.toIntegralCMStage P s (ERH.canonicalCMStageOver P s F hF)).principal.group :=
    B.action
  obtain ⟨π, cart, hpic, -, -, -, -, -⟩ := ERH.canonicalCMStageOver_signedPullback P s F hF
  change B.principal.line.picClass = Pic.pull π.left G.principal.line.picClass at hpic
  have hi_comp : integralBase F.val.toRingHom p ≫ specMap (ringOfIntegersIncl hF) =
      integralBase F₀.val.toRingHom p := by
    rw [integralBase, integralBase, specMap, specMap, specMap, ← Spec.map_comp]
    rfl
  have hr_comp : residueBase F.val.toRingHom p ≫ specMap (ringOfIntegersIncl hF) =
      residueBase F₀.val.toRingHom p := by
    rw [residueBase, residueBase, Category.assoc, hi_comp]
  let hG_p := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (integralBase F₀.val.toRingHom p) (A := hostG.group)
  let hB_p := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (integralBase F.val.toRingHom p) (A := hostB.group)
  let hB_to_G_p := isGroupBaseChange_comp_base hi_comp hB_p cart
  obtain ⟨e_p, he_p_lin, he_p_inv_lin, he_p_proj⟩ := exists_linearIso_of_same_baseChange hB_to_G_p hG_p
  let hG_0 := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (residueBase F₀.val.toRingHom p) (A := hostG.group)
  let hB_0 := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s))
    (residueBase F.val.toRingHom p) (A := hostB.group)
  let hB_to_G_0 := isGroupBaseChange_comp_base hr_comp hB_0 cart
  obtain ⟨e₀, he₀_lin, -, he₀_proj⟩ := exists_linearIso_of_same_baseChange hB_to_G_0 hG_0
  let πL : hostB.group.left ⟶ hostG.group.left := π.left
  have hpic_host : hostB.line.picClass = Pic.pull πL hostG.line.picClass := hpic
  have hp1 : e_p.hom.left ≫ pullback.fst hostG.group.hom (integralBase F₀.val.toRingHom p) =
      pullback.fst hostB.group.hom (integralBase F.val.toRingHom p) ≫ πL := he_p_proj
  have hp0 : e₀.hom.left ≫ pullback.fst hostG.group.hom (residueBase F₀.val.toRingHom p) =
      pullback.fst hostB.group.hom (residueBase F.val.toRingHom p) ≫ πL := he₀_proj
  have hcomm : fibreToPlace F.val.toRingHom hostB p ≫ e_p.hom.left =
      e₀.hom.left ≫ fibreToPlace F₀.val.toRingHom hostG p := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      change fibreToPlace F.val.toRingHom hostB p ≫
          (e_p.hom.left ≫ pullback.fst hostG.group.hom (integralBase F₀.val.toRingHom p)) =
        e₀.hom.left ≫ (fibreToPlace F₀.val.toRingHom hostG p ≫
          pullback.fst hostG.group.hom (integralBase F₀.val.toRingHom p))
      rw [hp1, ← Category.assoc, fibreToPlace, pullback.lift_fst, fibreToPlace, pullback.lift_fst]
      exact hp0.symm
    · rw [Category.assoc, Category.assoc]
      change fibreToPlace F.val.toRingHom hostB p ≫ (e_p.hom.left ≫ (placeModel F₀.val.toRingHom hostG p).hom) =
        e₀.hom.left ≫ (fibreToPlace F₀.val.toRingHom hostG p ≫ (placeModel F₀.val.toRingHom hostG p).hom)
      rw [e_p.hom.w, (fibreToPlace_isPullback F.val.toRingHom hostB p).w,
        (fibreToPlace_isPullback F₀.val.toRingHom hostG p).w, ← Category.assoc, e₀.hom.w]
  have hline1 : (B.principal.line.pull
      ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app B.principal.group).left).picClass =
      Pic.pull e_p.hom.left
        (G.principal.line.pull
          ((Over.mapPullbackAdj (integralBase F₀.val.toRingHom p)).counit.app G.principal.group).left).picClass := by
    change Pic.pull (pullback.fst hostB.group.hom (integralBase F.val.toRingHom p)) hostB.line.picClass =
      Pic.pull e_p.hom.left (Pic.pull (pullback.fst hostG.group.hom (integralBase F₀.val.toRingHom p)) hostG.line.picClass)
    rw [hpic_host, ← Pic.pull_comp, ← Pic.pull_comp, hp1]
  have hplace_pic (n : ℕ) : (placeLine F.val.toRingHom hostB p n).picClass =
      Pic.pull e_p.hom.left (placeLine F₀.val.toRingHom hostG p n).picClass := by
    simp only [placeLine, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul]
    rw [hpic_host, ← Pic.pull_comp, ← Pic.pull_comp, hp1]
  have hfib_pic (n : ℕ) :
      ((hostB.line.pull (fibreMap F.val.toRingHom hostB p)).pow n).picClass =
        Pic.pull e₀.hom.left ((hostG.line.pull (fibreMap F₀.val.toRingHom hostG p)).pow n).picClass := by
    simp only [LineBundle.picClass_pow, ← Pic.pull_picClass, map_nsmul]
    change n • Pic.pull (pullback.fst hostB.group.hom (residueBase F.val.toRingHom p)) hostB.line.picClass =
      n • Pic.pull e₀.hom.left (Pic.pull (pullback.fst hostG.group.hom (residueBase F₀.val.toRingHom p)) hostG.line.picClass)
    rw [hpic_host, ← Pic.pull_comp, ← Pic.pull_comp, hp0]
  exact ⟨e_p, e₀, he_p_lin, he_p_inv_lin, he₀_lin, hcomm, hplace_pic, hfib_pic, hline1⟩

/-- **Exact two-way overfield invariance of `SeparatesTangentAtZero` on `ERH.canonicalCMStageOver`:**
for EVERY `F ≥ ERH.canonicalCMStageField P s`, EVERY prime `p`, and EVERY power `n : ℕ`,
`SeparatesTangentAtZero` on the special fibre of `ERH.canonicalCMStageOver P s F hF` at degree `n`
holds iff it holds on the `TM`-independent `ERH.canonicalCMStage P s`! -/
theorem separatesTangentAtZero_canonicalCMStageOver_iff {s : ℕ}
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (n : ℕ) :
    let G := ERH.canonicalCMStage P s
    let B := ERH.canonicalCMStageOver P s F hF
    let F₀ := ERH.canonicalCMStageField P s
    SeparatesTangentAtZero (specialFibre F.val.toRingHom (B.principal.model B.parallelogram) p)
        (((B.principal.model B.parallelogram).line.pull
          (fibreMap F.val.toRingHom (B.principal.model B.parallelogram) p)).pow n) ↔
      SeparatesTangentAtZero (specialFibre F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (((G.principal.model G.parallelogram).line.pull
          (fibreMap F₀.val.toRingHom (G.principal.model G.parallelogram) p)).pow n) := by
  intro G B F₀
  let _ := G.action
  let _ := B.action
  obtain ⟨_, e₀, _, _, he₀_lin, _, _, hfib_pic, _⟩ :=
    canonicalCMStageOver_placeModel_and_specialFibre_iso (P := P) (s := s) F hF p
  have : IsAddMonHom e₀.hom := he₀_lin.toIsAddMonHom
  have he₀_0 : (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (ResidueField (embValRing (p := p)))))) ⟶
      specialFibre F.val.toRingHom (B.principal.model B.parallelogram) p) ≫ e₀.hom = 0 :=
    IsAddMonHom.zero_hom e₀.hom
  exact separatesTangentAtZero_of_iso e₀ he₀_0 (hfib_pic n)

/-- **Exact two-way overfield invariance of `SeparatesTangentAtZero` between ANY two overfields
`F₁, F₂ ≥ ERH.canonicalCMStageField P s`** (not even requiring `F₁ ≤ F₂`!). -/
theorem separatesTangentAtZero_iff_of_overfield {s : ℕ}
    (F₁ F₂ : IntermediateField ℚ ℂ) [NumberField F₁] [NumberField F₂]
    (h₁ : ERH.canonicalCMStageField P s ≤ F₁) (h₂ : ERH.canonicalCMStageField P s ≤ F₂)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (n : ℕ) :
    let B₁ := ERH.canonicalCMStageOver P s F₁ h₁
    let B₂ := ERH.canonicalCMStageOver P s F₂ h₂
    SeparatesTangentAtZero (specialFibre F₁.val.toRingHom (B₁.principal.model B₁.parallelogram) p)
        (((B₁.principal.model B₁.parallelogram).line.pull
          (fibreMap F₁.val.toRingHom (B₁.principal.model B₁.parallelogram) p)).pow n) ↔
      SeparatesTangentAtZero (specialFibre F₂.val.toRingHom (B₂.principal.model B₂.parallelogram) p)
        (((B₂.principal.model B₂.parallelogram).line.pull
          (fibreMap F₂.val.toRingHom (B₂.principal.model B₂.parallelogram) p)).pow n) :=
  (separatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s) F₁ h₁ p n).trans
    (separatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s) F₂ h₂ p n).symm

/-- **Exact two-way overfield invariance of `LiftableSeparatesTangentAtZero` on
`ERH.canonicalCMStageOver`:** for EVERY `F ≥ ERH.canonicalCMStageField P s`, EVERY prime `p`,
and EVERY power `n : ℕ`, `LiftableSeparatesTangentAtZero` on `placeModel` at degree `n` holds
iff it holds on `ERH.canonicalCMStage P s`! -/
theorem liftableSeparatesTangentAtZero_canonicalCMStageOver_iff {s : ℕ}
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (n : ℕ) :
    let G := ERH.canonicalCMStage P s
    let B := ERH.canonicalCMStageOver P s F hF
    let F₀ := ERH.canonicalCMStageField P s
    LiftableSeparatesTangentAtZero
        (placeModel F.val.toRingHom (B.principal.model B.parallelogram) p)
        (fibreToPlace F.val.toRingHom (B.principal.model B.parallelogram) p)
        (fibreToPlace_isPullback F.val.toRingHom (B.principal.model B.parallelogram) p)
        (placeLine F.val.toRingHom (B.principal.model B.parallelogram) p n) ↔
      LiftableSeparatesTangentAtZero
        (placeModel F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (fibreToPlace F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (fibreToPlace_isPullback F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (placeLine F₀.val.toRingHom (G.principal.model G.parallelogram) p n) := by
  intro G B F₀
  let _ := G.action
  let _ := B.action
  obtain ⟨e_p, e₀, _, _, he₀_lin, hcomm, hplace_pic, _, _⟩ :=
    canonicalCMStageOver_placeModel_and_specialFibre_iso (P := P) (s := s) F hF p
  have : IsAddMonHom e₀.hom := he₀_lin.toIsAddMonHom
  have he₀_0 : (0 : 𝟙_ (Over (Spec (CommRingCat.of
      (ResidueField (embValRing (p := p)))))) ⟶
      specialFibre F.val.toRingHom (B.principal.model B.parallelogram) p) ≫ e₀.hom = 0 :=
    IsAddMonHom.zero_hom e₀.hom
  exact liftableSeparatesTangentAtZero_of_iso e_p e₀ he₀_0 hcomm (hplace_pic n)

/-- **Exact two-way overfield invariance of `LiftableSeparatesTangentAtZero` between ANY two
overfields `F₁, F₂ ≥ ERH.canonicalCMStageField P s`** (not even requiring `F₁ ≤ F₂`!). -/
theorem liftableSeparatesTangentAtZero_iff_of_overfield {s : ℕ}
    (F₁ F₂ : IntermediateField ℚ ℂ) [NumberField F₁] [NumberField F₂]
    (h₁ : ERH.canonicalCMStageField P s ≤ F₁) (h₂ : ERH.canonicalCMStageField P s ≤ F₂)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (n : ℕ) :
    let B₁ := ERH.canonicalCMStageOver P s F₁ h₁
    let B₂ := ERH.canonicalCMStageOver P s F₂ h₂
    LiftableSeparatesTangentAtZero
        (placeModel F₁.val.toRingHom (B₁.principal.model B₁.parallelogram) p)
        (fibreToPlace F₁.val.toRingHom (B₁.principal.model B₁.parallelogram) p)
        (fibreToPlace_isPullback F₁.val.toRingHom (B₁.principal.model B₁.parallelogram) p)
        (placeLine F₁.val.toRingHom (B₁.principal.model B₁.parallelogram) p n) ↔
      LiftableSeparatesTangentAtZero
        (placeModel F₂.val.toRingHom (B₂.principal.model B₂.parallelogram) p)
        (fibreToPlace F₂.val.toRingHom (B₂.principal.model B₂.parallelogram) p)
        (fibreToPlace_isPullback F₂.val.toRingHom (B₂.principal.model B₂.parallelogram) p)
        (placeLine F₂.val.toRingHom (B₂.principal.model B₂.parallelogram) p n) :=
  (liftableSeparatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s) F₁ h₁ p n).trans
    (liftableSeparatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s) F₂ h₂ p n).symm

/-- **Exact two-way overfield invariance of `HasTameProjectiveReading p` on
`ERH.canonicalCMStageOver`:** holds on `ERH.canonicalCMStageOver P s F hF` iff it holds on
`ERH.canonicalCMStage P s`! -/
theorem hasTameProjectiveReading_canonicalCMStageOver_iff {s : ℕ}
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (ERH.canonicalCMStageOver P s F hF).principal.HasTameProjectiveReading p ↔
      (ERH.canonicalCMStage P s).principal.HasTameProjectiveReading p := by
  let G := ERH.canonicalCMStage P s
  let B := ERH.canonicalCMStageOver P s F hF
  let F₀ := ERH.canonicalCMStageField P s
  let _ := G.action
  let _ := B.action
  obtain ⟨e_p, _, he_p_lin, he_p_inv_lin, _, _, _, _, hline1⟩ :=
    canonicalCMStageOver_placeModel_and_specialFibre_iso (P := P) (s := s) F hF p
  let A_B := (Over.pullback (integralBase F.val.toRingHom p)).obj B.principal.group
  let A_G := (Over.pullback (integralBase F₀.val.toRingHom p)).obj G.principal.group
  let e_AB : A_B ≅ A_G := e_p
  have he_lin : IsLinear (R := 𝓞 (P.E s)) e_AB.hom := he_p_lin
  have he_inv_lin : IsLinear (R := 𝓞 (P.E s)) e_AB.inv := he_p_inv_lin
  have hq_comm (q : ℕ) : (q • 𝟙 A_B).left ≫ e_AB.hom.left = e_AB.hom.left ≫ (q • 𝟙 A_G).left := by
    have h1 : (q • 𝟙 A_B) ≫ e_AB.hom = e_AB.hom ≫ (q • 𝟙 A_G) := by
      rw [← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)) q (𝟙 A_B),
        ← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)) q (𝟙 A_G),
        he_lin.smul_id_comp, ModuleObj.comp_smul, Category.comp_id]
    exact congrArg CommaMorphism.left h1
  have hq_comm_inv (q : ℕ) : (q • 𝟙 A_G).left ≫ e_AB.inv.left = e_AB.inv.left ≫ (q • 𝟙 A_B).left := by
    have h1 : (q • 𝟙 A_G) ≫ e_AB.inv = e_AB.inv ≫ (q • 𝟙 A_B) := by
      rw [← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)) q (𝟙 A_G),
        ← Nat.cast_smul_eq_nsmul (𝓞 (P.E s)) q (𝟙 A_B),
        he_inv_lin.smul_id_comp, ModuleObj.comp_smul, Category.comp_id]
    exact congrArg CommaMorphism.left h1
  have hpb_hom : IsPullback e_AB.hom.left A_B.hom A_G.hom
      (𝟙 (Spec (CommRingCat.of (embValRing (p := p))))) :=
    IsPullback.of_horiz_isIso ⟨by rw [e_AB.hom.w, Category.comp_id]⟩
  have hpb_inv : IsPullback e_AB.inv.left A_G.hom A_B.hom
      (𝟙 (Spec (CommRingCat.of (embValRing (p := p))))) :=
    IsPullback.of_horiz_isIso ⟨by rw [e_AB.inv.w, Category.comp_id]⟩
  let L_B : LineBundle A_B.left B.principal.chart :=
    B.principal.line.pull ((Over.mapPullbackAdj (integralBase F.val.toRingHom p)).counit.app B.principal.group).left
  let L_G : LineBundle A_G.left G.principal.chart :=
    G.principal.line.pull ((Over.mapPullbackAdj (integralBase F₀.val.toRingHom p)).counit.app G.principal.group).left
  have hline1_AB : L_B.picClass = Pic.pull e_AB.hom.left L_G.picClass := hline1
  have hline1_inv : L_G.picClass = Pic.pull e_AB.inv.left L_B.picClass := by
    rw [hline1_AB, ← Pic.pull_comp]
    have hid : e_AB.inv.left ≫ e_AB.hom.left = 𝟙 A_G.left := congrArg CommaMorphism.left e_AB.inv_hom_id
    rw [hid, Pic.pull_id]
  constructor
  · rintro ⟨J, hJ, q, hq, N, hN_emb, hN_pic⟩
    refine ⟨J, hJ, q, hq, N.pull e_AB.inv.left, hN_emb.of_isPullback hpb_inv, ?_⟩
    change (N.pull e_AB.inv.left).picClass = (L_G.pull (q • 𝟙 A_G).left).picClass
    change N.picClass = (L_B.pull (q • 𝟙 A_B).left).picClass at hN_pic
    rw [← Pic.pull_picClass, hN_pic, ← Pic.pull_picClass, ← Pic.pull_comp, ← hq_comm_inv q,
      Pic.pull_comp, ← hline1_inv, Pic.pull_picClass]
  · rintro ⟨J, hJ, q, hq, N, hN_emb, hN_pic⟩
    refine ⟨J, hJ, q, hq, N.pull e_AB.hom.left, hN_emb.of_isPullback hpb_hom, ?_⟩
    change (N.pull e_AB.hom.left).picClass = (L_B.pull (q • 𝟙 A_B).left).picClass
    change N.picClass = (L_G.pull (q • 𝟙 A_G).left).picClass at hN_pic
    rw [← Pic.pull_picClass, hN_pic, ← Pic.pull_picClass, ← Pic.pull_comp, ← hq_comm q,
      Pic.pull_comp, ← hline1_AB, Pic.pull_picClass]

/-- **Exact two-way overfield invariance of `HasTameProjectiveReading p` between ANY two
overfields `F₁, F₂ ≥ ERH.canonicalCMStageField P s`.** -/
theorem hasTameProjectiveReading_iff_of_overfield {s : ℕ}
    (F₁ F₂ : IntermediateField ℚ ℂ) [NumberField F₁] [NumberField F₂]
    (h₁ : ERH.canonicalCMStageField P s ≤ F₁) (h₂ : ERH.canonicalCMStageField P s ≤ F₂)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (ERH.canonicalCMStageOver P s F₁ h₁).principal.HasTameProjectiveReading p ↔
      (ERH.canonicalCMStageOver P s F₂ h₂).principal.HasTameProjectiveReading p :=
  (hasTameProjectiveReading_canonicalCMStageOver_iff (P := P) (s := s) F₁ h₁ p).trans
    (hasTameProjectiveReading_canonicalCMStageOver_iff (P := P) (s := s) F₂ h₂ p).symm

/-- Build `PrincipalOffLevelLocalChart` over ANY overfield `F ≥ R.model.K` directly from
`SeparatesTangentAtZero` on `R.chartStage` (automatically transported to `F` via
`separatesTangentAtZero_iff_of_overfield`, ZERO duplicate `sepTan₃` obligation!). -/
theorem JointStageRealization.exists_principalOffLevelLocalChart_over_of_chartStage_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let A := R.chartStage
      SeparatesTangentAtZero
        (specialFibre R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)
        (((A.principal.model A.parallelogram).line.pull
          (fibreMap R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)).pow 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelLocalChart_over R F hKF p
    ((separatesTangentAtZero_iff_of_overfield (P := P) (s := s)
      R.chartField F R.le_chartField (R.le_modelK.trans hKF) p 3).1 sepTan₃)

/-- Build `PrincipalOffLevelLocalChart` on `R.modelStage` directly from `SeparatesTangentAtZero`
on `R.chartStage`. -/
theorem JointStageRealization.exists_principalOffLevelLocalChart_of_chartStage_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let A := R.chartStage
      SeparatesTangentAtZero
        (specialFibre R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)
        (((A.principal.model A.parallelogram).line.pull
          (fibreMap R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)).pow 3)) :
    Nonempty (PrincipalOffLevelLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelLocalChart R p
    ((separatesTangentAtZero_iff_of_overfield (P := P) (s := s)
      R.chartField R.model.K R.le_chartField R.le_modelK p 3).1 sepTan₃)

/-- Build `PrincipalOffLevelLocalChart` over ANY overfield `F ≥ R.model.K` directly from
`SeparatesTangentAtZero` on the `TM`-independent canonical stage `ERH.canonicalCMStage P s`! -/
theorem JointStageRealization.exists_principalOffLevelLocalChart_over_of_canonical_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let G := ERH.canonicalCMStage P s
      let F₀ := ERH.canonicalCMStageField P s
      SeparatesTangentAtZero
        (specialFibre F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (((G.principal.model G.parallelogram).line.pull
          (fibreMap F₀.val.toRingHom (G.principal.model G.parallelogram) p)).pow 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelLocalChart_over R F hKF p
    ((separatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s)
      F (R.le_modelK.trans hKF) p 3).2 sepTan₃)

/-- Build `PrincipalOffLevelLocalChart` on `R.modelStage` directly from `SeparatesTangentAtZero`
on the `TM`-independent canonical stage `ERH.canonicalCMStage P s`! -/
theorem JointStageRealization.exists_principalOffLevelLocalChart_of_canonical_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let G := ERH.canonicalCMStage P s
      let F₀ := ERH.canonicalCMStageField P s
      SeparatesTangentAtZero
        (specialFibre F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (((G.principal.model G.parallelogram).line.pull
          (fibreMap F₀.val.toRingHom (G.principal.model G.parallelogram) p)).pow 3)) :
    Nonempty (PrincipalOffLevelLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelLocalChart R p
    ((separatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s)
      R.model.K R.le_modelK p 3).2 sepTan₃)

/-- Construct `PrincipalOffLevelIntegralLocalChart` on `R.modelStage` at EVERY prime `p` directly
from `R : ERH.JointStageRealization P s` + `LiftableSeparatesTangentAtZero` at degree `3`. -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let host := R.modelStage.principal.model R.modelStage.parallelogram
      LiftableSeparatesTangentAtZero
        (placeModel R.model.K.val.toRingHom host p)
        (fibreToPlace R.model.K.val.toRingHom host p)
        (fibreToPlace_isPullback R.model.K.val.toRingHom host p)
        (placeLine R.model.K.val.toRingHom host p 3)) :
    Nonempty (PrincipalOffLevelIntegralLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) := by
  obtain ⟨_, i₀, V_K, z_K, _, _, hV_le, hz_K, h0_V, hU_reads, hX_reads⟩ :=
    JointStageRealization.exists_overfield_groupPullback_and_globalEtaleChart R R.model.K le_rfl
  exact ⟨principalOffLevelIntegralLocalChart_of_globalEtaleChart R.model
    R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
    R.modelStage.lattice R.modelStage_powers i₀ V_K hV_le z_K hz_K h0_V hU_reads hX_reads p sepTan₃⟩

/-- Construct `PrincipalOffLevelIntegralLocalChart` over ANY overfield `F ≥ R.model.K` directly
from `R : ERH.JointStageRealization P s` + `LiftableSeparatesTangentAtZero` at degree `3`. -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_over
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
      let host := B.principal.model B.parallelogram
      LiftableSeparatesTangentAtZero
        (placeModel F.val.toRingHom host p)
        (fibreToPlace F.val.toRingHom host p)
        (fibreToPlace_isPullback F.val.toRingHom host p)
        (placeLine F.val.toRingHom host p 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelIntegralLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) := by
  intro B
  obtain ⟨_, i₀, V_F, z_F, _, _, hV_le, hz_F, h0_V, hU_reads, hX_reads⟩ :=
    JointStageRealization.exists_overfield_groupPullback_and_globalEtaleChart R F hKF
  exact ⟨principalOffLevelIntegralLocalChart_of_globalEtaleChart
    (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
    B.principal B.parallelogram B.uniformisation B.lattice (B.hasMarkedThetaPowers P s)
    i₀ V_F hV_le z_F hz_F h0_V
    (fun v ↦ by
      rw [show (R.model.extendField_of_v_eq_one R.v_eq_one F hKF).U.map
          (R.model.extendField_of_v_eq_one R.v_eq_one F hKF).K.val.toRingHom =
          R.model.U.map R.model.K.val.toRingHom
        from ERH.ThetaModel.extendField_of_v_eq_one_map_U R.model R.v_eq_one F hKF]
      exact hU_reads v)
    (fun j v ↦ by
      rw [show ((R.model.extendField_of_v_eq_one R.v_eq_one F hKF).X j).map
          (R.model.extendField_of_v_eq_one R.v_eq_one F hKF).K.val.toRingHom =
          (R.model.X j).map R.model.K.val.toRingHom
        from ERH.ThetaModel.extendField_of_v_eq_one_map_X R.model R.v_eq_one F hKF j]
      exact hX_reads j v)
    p sepTan₃⟩

/-- Build `PrincipalOffLevelIntegralLocalChart` over ANY overfield `F ≥ R.model.K` directly from
`LiftableSeparatesTangentAtZero` on `R.chartStage` (matching `carbon-20`'s `TamePrincipalOffLevel`
`LiftableSeparatesTangentAtZero` route verbatim!). -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_over_of_chartStage_liftable
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let A := R.chartStage
      let host := A.principal.model A.parallelogram
      LiftableSeparatesTangentAtZero
        (placeModel R.chartField.val.toRingHom host p)
        (fibreToPlace R.chartField.val.toRingHom host p)
        (fibreToPlace_isPullback R.chartField.val.toRingHom host p)
        (placeLine R.chartField.val.toRingHom host p 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelIntegralLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_over R F hKF p
    ((liftableSeparatesTangentAtZero_iff_of_overfield (P := P) (s := s)
      R.chartField F R.le_chartField (R.le_modelK.trans hKF) p 3).1 sepTan₃)

/-- Build `PrincipalOffLevelIntegralLocalChart` on `R.modelStage` directly from
`LiftableSeparatesTangentAtZero` on `R.chartStage`. -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_chartStage_liftable
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let A := R.chartStage
      let host := A.principal.model A.parallelogram
      LiftableSeparatesTangentAtZero
        (placeModel R.chartField.val.toRingHom host p)
        (fibreToPlace R.chartField.val.toRingHom host p)
        (fibreToPlace_isPullback R.chartField.val.toRingHom host p)
        (placeLine R.chartField.val.toRingHom host p 3)) :
    Nonempty (PrincipalOffLevelIntegralLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart R p
    ((liftableSeparatesTangentAtZero_iff_of_overfield (P := P) (s := s)
      R.chartField R.model.K R.le_chartField R.le_modelK p 3).1 sepTan₃)

/-- Build `PrincipalOffLevelIntegralLocalChart` over ANY overfield `F ≥ R.model.K` directly from
`LiftableSeparatesTangentAtZero` on the `TM`-independent canonical stage `ERH.canonicalCMStage P s`! -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_over_of_canonical_liftable
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let G := ERH.canonicalCMStage P s
      let F₀ := ERH.canonicalCMStageField P s
      let host := G.principal.model G.parallelogram
      LiftableSeparatesTangentAtZero
        (placeModel F₀.val.toRingHom host p)
        (fibreToPlace F₀.val.toRingHom host p)
        (fibreToPlace_isPullback F₀.val.toRingHom host p)
        (placeLine F₀.val.toRingHom host p 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelIntegralLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_over R F hKF p
    ((liftableSeparatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s)
      F (R.le_modelK.trans hKF) p 3).2 sepTan₃)

/-- Build `PrincipalOffLevelIntegralLocalChart` on `R.modelStage` directly from
`LiftableSeparatesTangentAtZero` on the `TM`-independent canonical stage `ERH.canonicalCMStage P s`! -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_canonical_liftable
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let G := ERH.canonicalCMStage P s
      let F₀ := ERH.canonicalCMStageField P s
      let host := G.principal.model G.parallelogram
      LiftableSeparatesTangentAtZero
        (placeModel F₀.val.toRingHom host p)
        (fibreToPlace F₀.val.toRingHom host p)
        (fibreToPlace_isPullback F₀.val.toRingHom host p)
        (placeLine F₀.val.toRingHom host p 3)) :
    Nonempty (PrincipalOffLevelIntegralLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart R p
    ((liftableSeparatesTangentAtZero_canonicalCMStageOver_iff (P := P) (s := s)
      R.model.K R.le_modelK p 3).2 sepTan₃)

end CanonicalStageOverIsos

end OverfieldBaseChangeInvariance

/-! ### Section 6L: Unconditional Specialization Surjectivity, `LiftableSeparatesTangentAtZero` Upgrade, & `hproj`-Free / `hN₀`-Free Canonical-Stage Finite-Jet Constructors

Consumes `carbon-22`'s newly landed `MarkedPrincipalCMStage.hasTameProjectiveReading_unconditional`
(`JointStageNormalization.lean`) directly inside `OffLevelPrincipalChart.lean`:
1. **`surjective_specialization_unconditional`:** base-change specialization surjectivity holds
   UNCONDITIONALLY for EVERY `G : MarkedPrincipalCMStage P s K`, EVERY prime `p`, EVERY `n > 0`,
   and EVERY `L` of class `placeLine ... n` — ZERO `hproj`, ZERO `N₀`, ZERO global `IsProjEmbedding`!
2. **`liftableSeparatesTangentAtZero_{of,iff}_separatesTangentAtZero_unconditional` &
   `PrincipalOffLevelLocalChart.toIntegral_unconditional`:** exact two-way equivalence between
   `LiftableSeparatesTangentAtZero` and special-fibre `SeparatesTangentAtZero`, and automatic
   upgrade of every `PrincipalOffLevelLocalChart` on a `MarkedPrincipalCMStage` to
   `PrincipalOffLevelIntegralLocalChart`!
3. **`fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_unconditional` &
   `fixedMarginalFiniteJetImageOffLevel_of_canonicalCMStage_localCharts_unconditional`:**
   completely eliminate `hproj` and `hN₀` from the canonical-stage `PrincipalOffLevelLocalChart`
   finite-jet constructors!
4. **`JointStageRealization.exists_principalOffLevelIntegralLocalChart{_over,}_of_{sepTan3,chartStage_sepTan3,canonical_sepTan3,projEmbedding_three}`:**
   upgrades special-fibre `sepTan₃` (on `R.modelStage`, `R.chartStage`, or `ERH.canonicalCMStage P s`)
   or global `N₃` directly to `PrincipalOffLevelIntegralLocalChart` with ZERO `hsurj`, ZERO `hproj`,
   ZERO `N₀`! -/

section UnconditionalSpecializationAndUpgrade

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open IsLocalRing (ResidueField residue)
open scoped MonoidalCategory Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k}

/-- **UNCONDITIONAL base-change specialization surjectivity (`hsurj`) for EVERY `MarkedPrincipalCMStage`,
EVERY prime `p`, EVERY positive power `n > 0`, and EVERY line bundle `L` of class `placeLine ... n`:**
completely eliminates `HasTameProjectiveReading p` and global `N₀` via `carbon-22`'s
`MarkedPrincipalCMStage.hasTameProjectiveReading_unconditional`! -/
theorem surjective_specialization_unconditional {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {n : ℕ} (hn : 0 < n) {I : Type}
    (L : LineBundle (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p).left I)
    (hL_cls : L.picClass = (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p n).picClass) :
    let host := G.principal.model G.parallelogram
    Function.Surjective (pullSections (L := L)
      (M := L.pull (fibreToPlace K.val.toRingHom host p))
      (residue (embValRing (p := p)))
      (fibreToPlace_isPullback K.val.toRingHom host p).w rfl) :=
  surjective_specialization_of_hasTameProjectiveReading G p
    (G.hasTameProjectiveReading_unconditional p) hn L hL_cls

/-- **UNCONDITIONAL upgrade `SeparatesTangentAtZero → LiftableSeparatesTangentAtZero`** on EVERY
`MarkedPrincipalCMStage P s K`, EVERY prime `p`, and EVERY positive power `n > 0` (ZERO `hsurj`,
ZERO `hproj`, ZERO global `IsProjEmbedding`!). -/
theorem liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {n : ℕ} (hn : 0 < n)
    (hsep :
      let host := G.principal.model G.parallelogram
      SeparatesTangentAtZero (specialFibre K.val.toRingHom host p)
        (((host.line.pull (fibreMap K.val.toRingHom host p)).pow n))) :
    let host := G.principal.model G.parallelogram
    LiftableSeparatesTangentAtZero (placeModel K.val.toRingHom host p)
      (fibreToPlace K.val.toRingHom host p)
      (fibreToPlace_isPullback K.val.toRingHom host p)
      (placeLine K.val.toRingHom host p n) := by
  intro host
  have hpic : ((placeLine K.val.toRingHom host p n).pull
      (fibreToPlace K.val.toRingHom host p)).picClass =
      ((host.line.pull (fibreMap K.val.toRingHom host p)).pow n).picClass := by
    simp only [placeLine, LineBundle.picClass_pow, ← Pic.pull_picClass, map_nsmul, ← Pic.pull_comp]
    have hcomp : fibreToPlace K.val.toRingHom host p ≫
        pullback.fst host.group.hom (integralBase K.val.toRingHom p) =
        fibreMap K.val.toRingHom host p := pullback.lift_fst _ _ _
    rw [hcomp]
  have hsep_pull : SeparatesTangentAtZero (specialFibre K.val.toRingHom host p)
      ((placeLine K.val.toRingHom host p n).pull (fibreToPlace K.val.toRingHom host p)) :=
    (separatesTangentAtZero_of_picClass_eq hpic).2 hsep
  exact liftableSeparatesTangentAtZero_of_separatesTangentAtZero_of_surjective
    (placeModel K.val.toRingHom host p)
    (fibreToPlace K.val.toRingHom host p)
    (fibreToPlace_isPullback K.val.toRingHom host p)
    (placeLine K.val.toRingHom host p n)
    hsep_pull
    (surjective_specialization_unconditional G p hn (placeLine K.val.toRingHom host p n) rfl)

/-- **UNCONDITIONAL exact two-way equivalence `LiftableSeparatesTangentAtZero ↔ SeparatesTangentAtZero`**
on EVERY `MarkedPrincipalCMStage P s K`, EVERY prime `p`, EVERY `[PadicPlace p]`, and EVERY
positive power `n > 0` (ZERO `hsurj`, ZERO `hproj`, ZERO `N₀`!). -/
theorem liftableSeparatesTangentAtZero_iff_separatesTangentAtZero_unconditional {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {n : ℕ} (hn : 0 < n) :
    let host := G.principal.model G.parallelogram
    LiftableSeparatesTangentAtZero (placeModel K.val.toRingHom host p)
        (fibreToPlace K.val.toRingHom host p)
        (fibreToPlace_isPullback K.val.toRingHom host p)
        (placeLine K.val.toRingHom host p n) ↔
      SeparatesTangentAtZero (specialFibre K.val.toRingHom host p)
        (((host.line.pull (fibreMap K.val.toRingHom host p)).pow n)) := by
  intro host
  constructor
  · intro hlift
    have hpic : ((placeLine K.val.toRingHom host p n).pull
        (fibreToPlace K.val.toRingHom host p)).picClass =
        ((host.line.pull (fibreMap K.val.toRingHom host p)).pow n).picClass := by
      simp only [placeLine, LineBundle.picClass_pow, ← Pic.pull_picClass, map_nsmul, ← Pic.pull_comp]
      have hcomp : fibreToPlace K.val.toRingHom host p ≫
          pullback.fst host.group.hom (integralBase K.val.toRingHom p) =
          fibreMap K.val.toRingHom host p := pullback.lift_fst _ _ _
      rw [hcomp]
    refine (separatesTangentAtZero_of_picClass_eq hpic).1 ?_
    intro v hv0 hkill
    exact hlift v hv0 fun s₁ s₂ _ _ j hj hu₂ ↦ hkill s₁ s₂ j hj hu₂
  · exact liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional G p hn

/-- **UNCONDITIONAL upgrade `PrincipalOffLevelLocalChart → PrincipalOffLevelIntegralLocalChart`**
on ANY `MarkedPrincipalCMStage P s TM.K` (ZERO `hsurj`, ZERO `hproj`, ZERO `N₀`!). -/
def PrincipalOffLevelLocalChart.toIntegral_unconditional {s : ℕ} {TM : ERH.ThetaModel P s}
    (G : MarkedPrincipalCMStage P s TM.K) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (C : PrincipalOffLevelLocalChart TM G.principal G.parallelogram G.uniformisation G.lattice
      (G.hasMarkedThetaPowers P s) p) :
    PrincipalOffLevelIntegralLocalChart TM G.principal G.parallelogram G.uniformisation G.lattice
      (G.hasMarkedThetaPowers P s) p :=
  C.toIntegral_of_deg3_surj
    (surjective_specialization_unconditional G p (by norm_num)
      (placeLine TM.K.val.toRingHom (G.principal.model G.parallelogram) p 3) rfl)

/-- **ZERO-`hproj`, ZERO-`hN₀`, ZERO-`hsurj` `FixedMarginalFiniteJetImageOffLevel TM`** from
`PrincipalOffLevelLocalChart` on ANY `MarkedPrincipalCMStage` family `G`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_unconditional
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)] (hKF : ∀ s, (TM s).K ≤ F s)
    (G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (F s).val.toRingHom)
        (M := (G s).principal.model (G s).parallelogram) (G s).uniformisation (G s).lattice
        (G s).principal.isSection (G s).divisor).sectionFunction (G s).principal.section =
        (TM s).F_vac)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      Nonempty (PrincipalOffLevelLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (F s) (hKF s))
        (G s).principal (G s).parallelogram (G s).uniformisation (G s).lattice
        ((G s).hasMarkedThetaPowers P s) p)) :
    FixedMarginalFiniteJetImageOffLevel TM :=
  fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts TM hv F hKF G hvac
    (fun s p _ _ ↦ (G s).hasTameProjectiveReading_unconditional p) localCharts

/-- **ZERO-`hN₀`, ZERO-`hproj`, ZERO-`hsurj` canonical-stage `FixedMarginalFiniteJetImageOffLevel TM`**
on `ERH.canonicalCMStage` / `ERH.canonicalCMStageOver` directly from `PrincipalOffLevelLocalChart`! -/
theorem fixedMarginalFiniteJetImageOffLevel_of_canonicalCMStage_localCharts_unconditional
    (TM : ∀ s : ℕ, ERH.ThetaModel P s) (hv : ∀ s : ℕ, (TM s).v = 1)
    (hvac : ∀ s : ℕ,
      (ERH.canonicalCMStage P s).chart.sectionFunction (ERH.canonicalCMStage P s).principal.section =
        (TM s).F_vac)
    (localCharts : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      letI : NumberField ↥(ERH.canonicalCMStageField P s ⊔ (TM s).K) :=
        { to_finiteDimensional :=
          IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
      let G := ERH.canonicalCMStageOver P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left
      Nonempty (PrincipalOffLevelLocalChart
        ((TM s).extendField_of_v_eq_one (hv s) (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_right)
        G.principal G.parallelogram G.uniformisation G.lattice
        (ERH.canonicalCMStageOver_powers P s (ERH.canonicalCMStageField P s ⊔ (TM s).K) le_sup_left)
        p)) :
    FixedMarginalFiniteJetImageOffLevel TM := by
  let F : ℕ → IntermediateField ℚ ℂ := fun s ↦ ERH.canonicalCMStageField P s ⊔ (TM s).K
  let : ∀ s : ℕ, NumberField (F s) := fun s ↦
    { to_finiteDimensional :=
      IntermediateField.finiteDimensional_sup (ERH.canonicalCMStageField P s) (TM s).K }
  let G : ∀ s : ℕ, MarkedPrincipalCMStage P s (F s) :=
    fun s ↦ ERH.canonicalCMStageOver P s (F s) le_sup_left
  exact fixedMarginalFiniteJetImageOffLevel_of_markedStage_localCharts_unconditional
    TM hv F (fun _ ↦ le_sup_right) G
    (fun s ↦ by
      have hsec := ERH.canonicalCMStageOver_sectionFunction_eq P s (F s) le_sup_left
      change (G s).chart.sectionFunction (G s).principal.section = (TM s).F_vac
      exact hsec.symm.trans (hvac s))
    localCharts

/-- Upgrade special-fibre `sepTan₃` on `R.modelStage` directly to `PrincipalOffLevelIntegralLocalChart`
(ZERO `hsurj`, ZERO `hproj`, ZERO `N₀`!). -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      SeparatesTangentAtZero
        (specialFibre R.model.K.val.toRingHom (R.modelStage.principal.model R.modelStage.parallelogram) p)
        (((R.modelStage.principal.model R.modelStage.parallelogram).line.pull
          (fibreMap R.model.K.val.toRingHom
            (R.modelStage.principal.model R.modelStage.parallelogram) p)).pow 3)) :
    Nonempty (PrincipalOffLevelIntegralLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart R p
    (liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional R.modelStage p (by norm_num) sepTan₃)

/-- Upgrade special-fibre `sepTan₃` on `R.chartStage` directly to `PrincipalOffLevelIntegralLocalChart`
over ANY overfield `F ≥ R.model.K` (ZERO `hsurj`, ZERO `hproj`, ZERO `N₀`!). -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_over_of_chartStage_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let A := R.chartStage
      SeparatesTangentAtZero
        (specialFibre R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)
        (((A.principal.model A.parallelogram).line.pull
          (fibreMap R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)).pow 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelIntegralLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_over_of_chartStage_liftable
    R F hKF p
    (liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional R.chartStage p (by norm_num) sepTan₃)

/-- Upgrade special-fibre `sepTan₃` on the `TM`-independent `ERH.canonicalCMStage P s` directly to
`PrincipalOffLevelIntegralLocalChart` over ANY overfield `F ≥ R.model.K` (ZERO `hsurj`, ZERO `hproj`,
ZERO `N₀`!). -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_over_of_canonical_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let G := ERH.canonicalCMStage P s
      let F₀ := ERH.canonicalCMStageField P s
      SeparatesTangentAtZero
        (specialFibre F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (((G.principal.model G.parallelogram).line.pull
          (fibreMap F₀.val.toRingHom (G.principal.model G.parallelogram) p)).pow 3)) :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelIntegralLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_over_of_canonical_liftable
    R F hKF p
    (liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional (ERH.canonicalCMStage P s) p
      (by norm_num) sepTan₃)

/-- Upgrade special-fibre `sepTan₃` on `R.chartStage` directly to `PrincipalOffLevelIntegralLocalChart`
on `R.modelStage` (ZERO `hsurj`, ZERO `hproj`, ZERO `N₀`!). -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_chartStage_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let A := R.chartStage
      SeparatesTangentAtZero
        (specialFibre R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)
        (((A.principal.model A.parallelogram).line.pull
          (fibreMap R.chartField.val.toRingHom (A.principal.model A.parallelogram) p)).pow 3)) :
    Nonempty (PrincipalOffLevelIntegralLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_chartStage_liftable R p
    (liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional R.chartStage p
      (by norm_num) sepTan₃)

/-- Upgrade special-fibre `sepTan₃` on the `TM`-independent `ERH.canonicalCMStage P s` directly to
`PrincipalOffLevelIntegralLocalChart` on `R.modelStage` (ZERO `hsurj`, ZERO `hproj`, ZERO `N₀`!). -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_canonical_sepTan3
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (sepTan₃ :
      let G := ERH.canonicalCMStage P s
      let F₀ := ERH.canonicalCMStageField P s
      SeparatesTangentAtZero
        (specialFibre F₀.val.toRingHom (G.principal.model G.parallelogram) p)
        (((G.principal.model G.parallelogram).line.pull
          (fibreMap F₀.val.toRingHom (G.principal.model G.parallelogram) p)).pow 3)) :
    Nonempty (PrincipalOffLevelIntegralLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_canonical_liftable R p
    (liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional (ERH.canonicalCMStage P s) p
      (by norm_num) sepTan₃)

/-- **ZERO-`sepTan₃`, ZERO-`hsurj`, ZERO-`hproj` all-prime `PrincipalOffLevelIntegralLocalChart`**
over ANY overfield `F ≥ R.model.K` directly from a global degree-3 projective embedding `N₃` on
`R.chartStage`. -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_over_of_projEmbedding_three
    {s : ℕ} (R : ERH.JointStageRealization P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hKF : R.model.K ≤ F)
    {I₃ : Type} (N₃ : LineBundle R.chartStage.principal.group.left I₃)
    (hN₃_pic : N₃.picClass = 3 • R.chartStage.principal.line.picClass)
    (hN₃_emb : N₃.IsProjEmbedding R.chartStage.principal.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let B := ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)
    Nonempty (PrincipalOffLevelIntegralLocalChart (R.model.extendField_of_v_eq_one R.v_eq_one F hKF)
      B.principal B.parallelogram B.uniformisation B.lattice
      (B.hasMarkedThetaPowers P s) p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_over R F hKF p
    (liftableSeparatesTangentAtZero_of_separatesTangentAtZero_unconditional
      (ERH.canonicalCMStageOver P s F (R.le_modelK.trans hKF)) p (by norm_num)
      (separatesTangentAtZero_three_over_of_projEmbedding R F hKF N₃ hN₃_pic hN₃_emb p))

/-- **ZERO-`sepTan₃`, ZERO-`hsurj`, ZERO-`hproj` all-prime `PrincipalOffLevelIntegralLocalChart`**
on `R.modelStage` directly from a global degree-3 projective embedding `N₃` on `R.chartStage`. -/
theorem JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_projEmbedding_three
    {s : ℕ} (R : ERH.JointStageRealization P s)
    {I₃ : Type} (N₃ : LineBundle R.chartStage.principal.group.left I₃)
    (hN₃_pic : N₃.picClass = 3 • R.chartStage.principal.line.picClass)
    (hN₃_emb : N₃.IsProjEmbedding R.chartStage.principal.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Nonempty (PrincipalOffLevelIntegralLocalChart R.model
      R.modelStage.principal R.modelStage.parallelogram R.modelStage.uniformisation
      R.modelStage.lattice R.modelStage_powers p) :=
  JointStageRealization.exists_principalOffLevelIntegralLocalChart_of_sepTan3 R p
    (separatesTangentAtZero_three_over_of_projEmbedding R R.model.K le_rfl N₃ hN₃_pic hN₃_emb p)

end UnconditionalSpecializationAndUpgrade

end ERH.GeometricSuppliers

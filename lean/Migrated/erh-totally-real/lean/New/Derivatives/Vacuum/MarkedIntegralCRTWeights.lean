import New.Derivatives.Vacuum.MarkedIntegralLevelIsogeny
import New.Derivatives.Vacuum.PhysicalCRTWeights

/-! # CRT coefficients on the specified arithmetic level isogeny -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety NumberField
open New.DiagonalizableSectionWeights New.GeneralLevelSurj New.LevelPrimeJetImage New.Space
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]

/-- On the level line of the specified arithmetic CM stage, coefficient extraction
of the lifted rows gives the unscaled CRT basis and the genuine projected vacuum.
The sole comparison of representations is on the geometric character specializations
of the same translates. The special-fibre nonvanishing uses the actual residue isogeny. -/
theorem MarkedPrincipalCMStage.integralLevelIsogeny_CRT (G : MarkedPrincipalCMStage P s F)
    (b : 𝓞 (P.E s)) (hb : b ≠ 0) {n : ℕ} (hn : b * star b = (n : 𝓞 (P.E s)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {𝔪 : Modulus (P.E s)}
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B} (T : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let D := G.principal
    let σ := F.val.toRingHom
    let host := D.model G.parallelogram
    let R := embValRing (p := p)
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let m := b • 𝟙 D.group
    let A := placeModel σ host p
    let L : LineBundle A.left _ := placeLine σ host p n
    let A₀ := specialFibre σ host p
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ m.left
    let red := pullSections (X := A) (X' := A₀) (L := L) (IsLocalRing.residue R)
      (fibreToPlace_isPullback σ host p).w rfl
    let H := Multiplicative R_B
    let R' := MonoidAlgebra R (H →* ℂˣ)
    let u := specMap (algebraMap R R')
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    let square : IsPullback j Z.hom A.hom u := IsPullback.of_hasPullback A.hom u
    ∃ pull₀ : D.line.H0 (𝓞 F) → L.H0 R, IsSectionLift (X := D.group) (X' := A) L D.line g pull₀ ∧
      red (pull₀ (D.basis ())) ≠ 0 ∧
      ∀ (φ : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪)
        (t : Multiplicative R_P × Multiplicative R_C → (Z ⟶ Z))
        (U : Multiplicative R_P × Multiplicative R_C → Module.End R' ((L.pull j).H0 R')),
        (∀ x, IsSectionLift (L.pull j) (L.pull j) (t x).left (U x)) →
        (characterPoint j square (integralEvaluation (1 : H)) ≫ (t 1).left ≫ j) ≫ g = g →
        let row := fun x ↦ universalTranslate j square L (U x) (pull₀ (D.basis ()))
        (∀ x h, ((φ (sectionAtCharacter j square L (integralEvaluation h) (row x)) : levelIndicatorSpan 𝔪) :
          𝒮 (rankOneModel (E := P.E s))) = (rankOneModel (E := P.E s)).finHeisenbergOp
            (tameVacuumShift 𝔪 (fun _ : Unit × Unit ↦
              e.symm ((Multiplicative.toAdd x.1, Multiplicative.toAdd x.2), Multiplicative.toAdd h)))
            (rankOneModel (E := P.E s)).vacElem) →
        (∀ x z, φ (weightSection j square L (row x) (T.η z)) = T.basis (x,z)) ∧
        ∃ pull : D.line.H0 (𝓞 F) → L.H0 R, IsSectionLift (X := D.group) (X' := A) L D.line g pull ∧
          φ (pull (D.basis ())) = levelProjection 𝔪 (rankOneModel (E := P.E s)).vacElem ∧
          red (pull (D.basis ())) ≠ 0 := by
  intro D σ host R
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro m A L A₀ g red H R' u Z j sq
  obtain ⟨_,_,qc,dom,comm,pull₀,base,primitive⟩ := G.integralLevelIsogeny b hb hn p
  refine ⟨pull₀,base,primitive,?_⟩
  intro φ t U hu he row h
  have weights x z := T.generic_weightSection j sq L φ x (row x) (h x) z
  obtain ⟨pull,hpull,hvac⟩ := T.exists_principal_pull j sq L φ D g pull₀ base (t 1) (U 1)
    (hu 1) he (weights 1)
  let : ModuleObj (𝓞 (P.E s)) A₀ := New.instModuleObjObjOverSchemePullback (A := D.group) (residueBase σ p)
  exact ⟨weights,pull,hpull,hvac,
    D.pullBasis_reduction_ne_zero σ G.parallelogram p (fibreToPlace_isPullback σ host p).w hpull
      (b • 𝟙 A₀).left comm⟩

end ERH.VacuumDescent.CubicalFibreModel

namespace New.GeneralLevelSurj

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {𝔪 : Modulus E}
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}

/-- A nonidentity translating row lies outside the line of the projected vacuum. -/
theorem CRTWeilLevelBundle.action_ne_smul_vacuum (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    {x : Multiplicative R_P × Multiplicative R_C} (hx : x ≠ 1) (c : ℂ) :
    T.action (x,1) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) ≠
      c • levelProjection 𝔪 (rankOneModel (E := E)).vacElem := by
  classical
  intro heq
  have h₁ := T.vacuum 1 1
  change T.action 1 _ = _ at h₁
  simp only [map_one,one_apply_eq_self, Units.val_one,one_smul] at h₁
  rw [T.vacuum, h₁] at heq
  simp only [map_one,Units.val_one,one_smul] at heq
  have eqc := congrArg (T.basis.coord (x,1)) heq
  simp [map_sum, Module.Basis.coord_apply, Finsupp.single_apply, hx] at eqc

/-- A theta lift covering a deck map of the principal isogeny cannot generate a
different CRT row from the principal generator. Such a lift acts on the pullback
of that section by a scalar. -/
theorem CRTWeilLevelBundle.deckLift_cannot_realize_row (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    {K : Type} [Field K] [NumberField K] (D : ERH.VacuumDescent.PrincipalThetaModel K)
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [AddObj A]
    (constants : HasConstFunctions A.hom) {ι : Type} {L : LineBundle A.left ι}
    {g : A.left ⟶ D.group.left} {F : A.left ⟶ A.left} (deck : F ≫ g = g)
    {u : L.H0 (embValRing (p := p)) → L.H0 (embValRing (p := p))}
    {pull : D.line.H0 (𝓞 K) → L.H0 (embValRing (p := p))}
    (hu : IsSectionLift (X := A) (X' := A) L L F u)
    (hpull : IsSectionLift (X := D.group) (X' := A) L D.line g pull)
    (φ : L.H0 (embValRing (p := p)) →ₛₗ[algebraMap (embValRing (p := p)) ℂ] levelIndicatorSpan 𝔪)
    (vac : φ (pull (D.basis ())) = levelProjection 𝔪 (rankOneModel (E := E)).vacElem)
    {x : Multiplicative R_P × Multiplicative R_C} (hx : x ≠ 1) :
    T.action (x,1) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) ≠ φ (u (pull (D.basis ()))) := by
  have comp := hu.comp hpull
  rw [deck] at comp
  obtain ⟨c,hc⟩ := comp.exists_eq_smul constants hpull
  rw [show u (pull (D.basis ())) = _ from hc (D.basis ()), map_smulₛₗ, vac]
  exact T.action_ne_smul_vacuum hx _

end New.GeneralLevelSurj

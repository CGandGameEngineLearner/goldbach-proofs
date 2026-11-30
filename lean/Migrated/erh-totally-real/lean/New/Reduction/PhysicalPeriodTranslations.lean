import New.Reduction.PhysicalAdjointDeckReading
import New.Derivatives.Vacuum.MarkedPrincipalTranslateComparison
import New.Derivatives.Sharpness.TameOrbitReduction

/-! # The complementary period translations on signed integral CRT rows -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety
open New.GeneralLevelSurj New.LevelPrimeJetImage New.Space New.ThetaTori ERH.GeometricSuppliers
open scoped MonoidalCategory Classical

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem periodShift_levelOrbit {E : Type} [Field E] [CMType E] [WeilData E]
    (𝔪 : Modulus E) {b : 𝓞 E} {n : ℕ} (norm : b * star b = (n : 𝓞 E)) (hb : b ≠ 0)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (c : ℂ) (r : idealLattice E (Unit × Unit)) :
    let H := n • fockForm (InfinitePlace E × (Unit × Unit))
    let a := realImage ((b : E)⁻¹ • r.val)
    let γ := tameRepresentative (stdSpace E Unit) (stdSpace E Unit) 𝔪
    ∃ u : (embValRing (p := p))ˣ, ∀ label : Unit × Unit → 𝔪.ResidueRing, ∀ w : levelIndicatorSpan 𝔪,
      w.val = rankOneModel.finHeisenbergOp (tameVacuumShift 𝔪 label) rankOneModel.vacElem →
      H.thetaShift a (levelEntire 𝔪 b c w) =
        (algebraMap (embValRing (p := p)) ℂ (u : embValRing (p := p)) * ratPhase r.val (-γ label)) •
          levelEntire 𝔪 b c w := by
  intro H a γ
  let Q := cmActionFock E (Unit × Unit) b
  let R := embValRing (p := p)
  obtain ⟨u,hu⟩ := vacuumTranslate_eigen (O := ↥R) (rankOneModel (E := E)) (1 : ℂ) r
  have hn : (b : E) * star (b : E) = (n : E) := by exact_mod_cast norm
  have hform : H = pullForm Q (fockForm _) := by
    ext z w
    change n • fockForm _ z w = fockForm _ (cmDiag (b : E) z) (cmDiag (b : E) w)
    rw [fockForm_cmDiag_eq_mul hn,nsmul_eq_mul]
  have q : Q a = realImage r.val := by
    change cmActionFock E _ b (realImage _) = _
    rw [cmActionFock_realImage, smul_inv_smul₀ (show (b : E) ≠ 0 by exact_mod_cast hb)]
  refine ⟨u,fun label w hw ↦ ?_⟩
  have entire : entireTheta w.val = ratShift (-γ label) (entireTheta (rankOneModel (E := E)).vacElem) := by
    rw [hw,tameVacuumTranslate_eq_rho (stdSpace E Unit) (stdSpace E Unit) 𝔪,Space.entireTheta_rho]
  have eigen : ratShift r.val (entireTheta w.val) = (algebraMap R ℂ (u : R) * ratPhase r.val (-γ label)) • entireTheta w.val := by
    rw [entire]
    simpa only [one_smul] using hu (-γ label)
  funext z
  calc H.thetaShift a (levelEntire 𝔪 b c w) z = c * ratShift r.val (entireTheta w.val) (Q z) := by
         change H.thetaShift a (fun v ↦ c * entireTheta w.val (Q v)) z = _
         simp only [ratShift,thetaShift_apply_apply,hform,pullForm_apply_apply,map_add,q]
         exact mul_left_comm _ _ _
       _ = _ := by
         rw [eigen]
         change c * (_ * entireTheta w.val (Q z)) = _ * (c * entireTheta w.val (Q z))
         exact mul_left_comm _ _ _

private theorem periodEigen_of_vacuumScalar {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {b : 𝓞 (P.E s)}
    (modulus : 𝔪.ideal = Ideal.span {b}) {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s))) (hb : b ≠ 0)
    {c : ℂ} (hc : c ≠ 0)
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {e : 𝔪.ResidueRing ≃+* (X × Y) × Z}
    (C : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let R := embValRing (p := p)
    let M := G.principal.model G.parallelogram
    let A := placeModel K.val.toRingHom M p
    let U := placeModelUniformisation K.val.toRingHom M p G.uniformisation
    let I := (Multiplicative X × Multiplicative Y) × Multiplicative Z
    let label (i : I) (_ : Unit × Unit) := e.symm ((i.1.1.toAdd,i.1.2.toAdd),i.2.toAdd)
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
    ∀ {J : Type} (L : LineBundle A.left J) (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      Function.Injective read → ∀ v : L.H0 R, read v = levelProjection 𝔪 rankOneModel.vacElem →
      ∀ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
      (∀ w z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
        levelEntire 𝔪 b c (read w) z = F.value z i * w.val i _ (atGeneric U.expMap z)) →
      ∀ (r : idealLattice (P.E s) (Unit × Unit)) (Ψ : Module.End R (L.H0 R)),
        IsTranslationLift L (U.expMap (realImage ((b : P.E s)⁻¹ • r.val))) Ψ →
        let phase (i : I) := integralPhase (O := ↥R) r.val (-γ (label i))
        ∀ u₀ : Rˣ, Ψ v = (u₀ : R) • v →
        ∀ (i : I) (w : L.H0 R), read w = C.action i (levelProjection 𝔪 rankOneModel.vacElem) →
          Ψ w = (((u₀ / phase 1) * phase i : Rˣ) : R) • w := by
  intro R M A U I label γ J L read faithful v vac F values r Ψ geo phase u₀ base
  let a := realImage ((b : P.E s)⁻¹ • r.val)
  obtain ⟨t,_,shift⟩ := G.translationReading_inFrame (p := p) 𝔪 modulus norm hb hc L read v vac F values a Ψ geo
  obtain ⟨v₀,move⟩ := periodShift_levelOrbit 𝔪 norm hb p c r
  let scalar := t * algebraMap R ℂ (v₀ : R)
  let ev := levelEntire 𝔪 b c
  have eqn (i : I) (w : L.H0 R) (hw : read w = C.action i (levelProjection 𝔪 rankOneModel.vacElem)) :
      ev (read (Ψ w)) = (scalar * algebraMap R ℂ (phase i : R)) • ev (read w) := by
    have law := move (label i) (read w) ((congrArg Subtype.val hw).trans (C.action_vac i))
    calc ev (read (Ψ w)) = _ := shift w
         _ = _ := by rw [law,smul_smul]; simp only [scalar,phase,integralPhase_spec,mul_assoc,γ,ev,R]
  have nz : ev (read v) ≠ 0 := by
    intro h
    have h₀ := vac.symm.trans (levelEntire_injective 𝔪 hb hc (h.trans ev.map_zero.symm))
    have impossible := C.basis_eq_mean_action (1,1) 1
    rw [h₀] at impossible
    exact C.basis.ne_zero ((1,1),1) (by simpa using impossible)
  have calib : scalar * algebraMap R ℂ (phase 1 : R) = algebraMap R ℂ (u₀ : R) :=
    smul_left_injective ℂ nz <| by
      change _ • ev (read v) = _ • ev (read v)
      rw [← eqn 1 v (by simpa using vac)]
      rw [base,read.map_smulₛₗ,ev.map_smul]
  let u := u₀ / phase 1
  have hu : algebraMap R ℂ (u : R) = scalar := by
    apply mul_right_cancel₀ (show algebraMap R ℂ (phase 1 : R) ≠ 0 from ((phase 1).isUnit.map _).ne_zero)
    rw [calib,←map_mul,←Units.val_mul]
    exact congrArg (fun z : Rˣ ↦ algebraMap R ℂ (z : R)) (div_mul_cancel _ _)
  intro i w hw
  apply faithful
  apply levelEntire_injective 𝔪 hb hc
  change ev (read (Ψ w)) = ev (read (((u * phase i : Rˣ) : R) • w))
  rw [eqn i w hw,read.map_smulₛₗ,ev.map_smul,Units.val_mul,map_mul,hu]

/-- A specified integral lift fixing the signed vacuum acts on the entire
normalized CRT orbit by the ratio of two explicit integral phases. -/
theorem IntegralCMStage.periodEigen_of_fixedVacuum {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {b : 𝓞 (P.E s)}
    (modulus : 𝔪.ideal = Ideal.span {b}) {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s))) (hb : b ≠ 0)
    {c : ℂ} (hc : c ≠ 0)
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {e : 𝔪.ResidueRing ≃+* (X × Y) × Z}
    (C : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let R := embValRing (p := p)
    let M := G.principal.model G.parallelogram
    let A := placeModel K.val.toRingHom M p
    let U := placeModelUniformisation K.val.toRingHom M p G.uniformisation
    let I := (Multiplicative X × Multiplicative Y) × Multiplicative Z
    let label (i : I) (_ : Unit × Unit) := e.symm ((i.1.1.toAdd,i.1.2.toAdd),i.2.toAdd)
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
    ∀ {J : Type} (L : LineBundle A.left J) (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      Function.Injective read → ∀ v : L.H0 R, read v = levelProjection 𝔪 rankOneModel.vacElem →
      ∀ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
      (∀ w z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
        levelEntire 𝔪 b c (read w) z = F.value z i * w.val i _ (atGeneric U.expMap z)) →
      ∀ (r : idealLattice (P.E s) (Unit × Unit)) (Ψ : Module.End R (L.H0 R)),
        IsTranslationLift L (U.expMap (realImage ((b : P.E s)⁻¹ • r.val))) Ψ →
        let phase (i : I) := integralPhase (O := ↥R) r.val (-γ (label i))
        Ψ v = v → ∀ (i : I) (w : L.H0 R), read w = C.action i (levelProjection 𝔪 rankOneModel.vacElem) →
          Ψ w = ((phase i / phase 1 : Rˣ) : R) • w := by
  intro R M A U I label γ J L read faithful v vac F values r Ψ geo phase fixed i w hw
  have h := periodEigen_of_vacuumScalar G p 𝔪 modulus norm hb hc C L read faithful v vac F values r Ψ geo
    1 (fixed.trans (one_smul R v).symm) i w hw
  change Ψ w = (((1 : Rˣ) / phase 1 * phase i : Rˣ) : R) • w at h
  rw [show (1 : Rˣ) / phase 1 * phase i = phase i / phase 1 by
    rw [one_div, div_eq_mul_inv]
    exact mul_comm _ _] at h
  exact h

/-- On the stage's marked principal pullback, every integral period gives a
geometric lift over the valuation ring and an operator commuting with its
reduction. On each normalized orbit section the eigenvalue is the signed
period pairing times the same unit, including at the level prime. -/
theorem IntegralCMStage.periodAction_inFrame {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {b : 𝓞 (P.E s)}
    (modulus : 𝔪.ideal = Ideal.span {b}) {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s))) (hb : b ≠ 0)
    {c : ℂ} (hc : c ≠ 0)
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {e : 𝔪.ResidueRing ≃+* (X × Y) × Z}
    (C : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let D := G.principal
    let σ := K.val.toRingHom
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let κ := IsLocalRing.ResidueField R
    let A := placeModel σ M p
    let U := placeModelUniformisation σ M p G.uniformisation
    let I := (Multiplicative X × Multiplicative Y) × Multiplicative Z
    let label (i : I) (_ : Unit × Unit) := e.symm ((i.1.1.toAdd,i.1.2.toAdd),i.2.toAdd)
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let g := pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left
    ∀ {J : Type} (L : LineBundle A.left J) (pull : D.line.H0 (𝓞 K) → L.H0 R),
      IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∀ (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪), Function.Injective read →
      read (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem →
      ∀ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
      (∀ w z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
        levelEntire 𝔪 b c (read w) z = F.value z i * w.val i _ (atGeneric U.expMap z)) →
      ∀ {A₀ : Over (Spec (.of κ))} [AddObj A₀] (ι : A₀.left ⟶ A.left)
        (cart : IsPullback ι A₀.hom A.hom (specMap (IsLocalRing.residue R))), HasConstFunctions A₀.hom →
      let red := pullSections (L := L) (IsLocalRing.residue R) cart.w rfl
      red (pull (D.basis ())) ≠ 0 → ∀ r : idealLattice (P.E s) (Unit × Unit),
      ∃ (Ψ : Module.End R (L.H0 R)) (T : Module.End κ ((L.pull ι).H0 κ)) (u : Rˣ),
        IsTranslationLift L (U.expMap (realImage ((b : P.E s)⁻¹ • r.val))) Ψ ∧ Function.Injective T ∧
        (∀ w, T (red w) = red (Ψ w)) ∧
        ∀ (i : I) (w : L.H0 R), read w = C.action i (levelProjection 𝔪 rankOneModel.vacElem) →
          Ψ w = ((u * integralPhase (O := ↥R) r.val (-γ (label i)) : Rˣ) : R) • w := by
  intro D σ M R κ A U I label γ
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  intro g J L pull lift read faithful vac F values A₀ _ ι cart constF red primitive r
  let v := pull (D.basis ())
  let j := pullback.fst D.group.hom (integralBase σ p)
  let a := realImage ((b : P.E s)⁻¹ • r.val)
  let pt := U.expMap a
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  have equiv : U.expMap (cmActionFock (P.E s) (Unit × Unit) b a) = b • pt :=
    placeModelUniformisation_cmAction σ M p G.uniformisation G.uniformisation_cm b a
  have killed : b • pt = 0 := by
    rw [←equiv,show cmActionFock (P.E s) (Unit × Unit) b a = realImage r.val from
      (cmActionFock_realImage ..).trans (congrArg realImage (smul_inv_smul₀ (show (b : P.E s) ≠ 0 by exact_mod_cast hb) _)),
      ← U.eq_zero_iff,placeModelUniformisation_lattice σ M p G.uniformisation G.lattice]
    exact mem_realLattice.mpr ⟨_,r.property,rfl⟩
  have sq : (b • 𝟙 A).left ≫ j = g :=
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) (integralBase σ p)).smul_id_comp b
  have cls : L.picClass = ((D.line.pull j).pull (b • 𝟙 A).left).picClass := by
    change L.picClass = (D.line.pull ((b • 𝟙 A).left ≫ j)).picClass
    rw [sq]
    exact lift.picClass_eq
  obtain ⟨_,V,_,lifts,idV,_,_⟩ := exists_linearDeckAction_of_picClass L (D.line.pull j) b cls
  let Ψ := V ⟨pt,killed⟩
  have geo : IsTranslationLift L pt Ψ := lifts ⟨pt,killed⟩
  have idlift : IsTranslationLift L 0 (1 : Module.End R (L.H0 R)) := idV ▸ lifts 0
  obtain ⟨u₀,base⟩ := G.toMarkedPrincipalCMStage.principalLineTranslate_unit_of_sameTarget b p L pull lift
    pt 0 (killed.trans (smul_zero b).symm) Ψ 1 geo idlift
  obtain ⟨T,injective,intertwine⟩ := exists_reduced_operator ι (IsLocalRing.residue R) cart L
    (asIso (translation pt)) geo constF primitive
  let phase₁ := integralPhase (O := ↥R) r.val (-γ (label 1))
  refine ⟨Ψ,T,u₀/phase₁,geo,injective,intertwine,?_⟩
  exact periodEigen_of_vacuumScalar G p 𝔪 modulus norm hb hc C L read faithful v vac F values r Ψ geo u₀
    (base (D.basis ()))

end ERH.VacuumDescent.CubicalFibreModel

import New.Derivatives.Vacuum.MarkedAdjointDeckAction
import New.Derivatives.Vacuum.MarkedAnalyticDeckComparison
import New.Derivatives.Vacuum.MarkedFullWeilAction
import New.Derivatives.Sharpness.PrincipalPlaceSectionReading

/-! # The scalar of a geometric translation on every physical level section -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry New New.Variety New.Space New.ThetaTori NumberField
open New.GeneralLevelSurj New.LevelPrimeJetImage ERH.GeometricSuppliers
open scoped MonoidalCategory
namespace New.GeneralLevelSurj
open ERH.VacuumDescent

variable {E : Type} [Field E] [CMType E] [WeilData E]

private theorem levelProjection_vacElem_ne_zero (𝔪 : Modulus E) :
    levelProjection 𝔪 rankOneModel.vacElem ≠ 0 := by
  intro zero
  have inSpan : (rankOneModel (E := E)).vacElem ∈ levelIndicatorSpan 𝔪 := by
    rw [vacElem_eq_sum_levelIndicator 𝔪]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.subset_span ⟨t,rfl⟩
  have base := congrArg Subtype.val (Submodule.projectionOnto_apply_left
    (levelIndicatorSpan 𝔪).exists_isCompl.choose_spec ⟨_,inSpan⟩)
  have imposs : (rankOneModel (E := E)).vacElem = 0 := base.symm.trans (congrArg Subtype.val zero)
  exact rankOneModel.entireTheta_vacElem_ne_zero (by rw [imposs]; exact map_zero rankOneModel.entireThetaHom)

/-- The CM norm power reads an adjoint-cleared rational Heisenberg operator
as its actual analytic shift, including the finite semicharacter. -/
theorem levelEntire_of_rationalTranslation (𝔪 : Modulus E) (b : 𝓞 E) {n : ℕ}
    (norm : b * star b = (n : 𝓞 E)) (c : ℂ) (y : Unit × Unit → E) (v w : levelIndicatorSpan 𝔪)
    (id : w.val = rankOneModel.finHeisenbergOp (finiteImage ((b : E) • y)) v.val) :
    levelEntire 𝔪 b c w = stdLattice.semichar (finiteImage (-((b : E) • y))) •
      (n • fockForm (InfinitePlace E × (Unit × Unit))).thetaShift (realImage (-y))
        (levelEntire 𝔪 b c v) := by
  let Q := cmDiag (b : E) (n := Unit × Unit)
  let u := realImage (-y)
  have move : realImage (-((b : E) • y)) = Q u := by rw [←smul_neg,←cmDiag_realImage]
  have hn : (b : E) * star (b : E) = (n : E) := by exact_mod_cast norm
  funext z
  change c * entireTheta w.val (Q z) = _ * (Complex.exp (-((_ • fockForm _) u z + (_ • fockForm _) u u / 2)) *
    (c * entireTheta v.val (Q (z+u))))
  rw [id,Space.entireTheta_finHeisenbergOp,signedShift_apply]
  change c * (_ * (Complex.exp (-(fockForm _ (realImage (-((b : E) • y))) (Q z) +
    fockForm _ (realImage (-((b : E) • y))) (realImage (-((b : E) • y))) / 2)) *
    entireTheta v.val (Q z+realImage (-((b : E) • y))))) = _
  rw [move,map_add,fockForm_cmDiag_eq_mul hn,fockForm_cmDiag_eq_mul hn]
  change c * (_ * (Complex.exp _ * _)) = _ * (Complex.exp (-(n • fockForm _ u z + (n • fockForm _ u u) / 2)) * _)
  simp only [nsmul_eq_mul]
  ring

end New.GeneralLevelSurj

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem integrally_normalize_character {I : Type} [Group I] [Finite I]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (χ : I →* ℂˣ) :
    ∃ u : I →* (embValRing (p := p))ˣ, ∀ i, (((u i : embValRing (p := p)) : ℂ)) = χ i := by
  let R := embValRing (p := p)
  let c : I →* R :=
    { toFun := fun i ↦ ⟨χ i, (((ιₚ : ℂ →* ℂ_[p]).comp ((Units.coeHom ℂ).comp χ)).isOfFinOrder
        (isOfFinOrder_of_finite i)).norm_eq_one.le⟩
      map_one' := Subtype.ext <| by simp
      map_mul' := fun i j ↦ Subtype.ext <| by simp }
  exact ⟨c.toHomUnits,fun _ ↦ rfl⟩

/-- The analytic shift of a given normalized integral reading, on any
presentation of the level line. The scalar acts uniformly on every section. -/
theorem IntegralCMStage.translationReading_inFrame {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {b : 𝓞 (P.E s)}
    (modulus : 𝔪.ideal = Ideal.span {b}) {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s))) (hb : b ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    let D := G.principal
    let σ := K.val.toRingHom
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let U := placeModelUniformisation σ M p G.uniformisation
    let H := n • fockForm (InfinitePlace (P.E s) × (Unit × Unit))
    let eval := levelEntire 𝔪 b c
    ∀ {J : Type} (L : LineBundle A.left J) (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪)
      (v : L.H0 R), read v = levelProjection 𝔪 rankOneModel.vacElem →
      ∀ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
      (∀ v z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
        eval (read v) z = F.value z i * v.val i _ (atGeneric U.expMap z)) →
      ∀ a (φ : Module.End R (L.H0 R)), IsTranslationLift L (U.expMap a) φ →
        ∃ t : ℂ, t ≠ 0 ∧ ∀ w, eval (read (φ w)) = t • H.thetaShift a (eval (read w)) := by
  intro D σ M R A U H eval J L read v vac F values
  let χ := canonicalMultiplier (fockForm (InfinitePlace (P.E s) × (Unit × Unit)))
    (cmActionFock (P.E s) (Unit × Unit) (traceOneStarInt (P.E s))) ^ n
  let g := eval (read v)
  have lat : U.lattice = realLattice (P.E s) (Unit × Unit) :=
    placeModelUniformisation_lattice σ M p G.uniformisation G.lattice
  have mem : g ∈ RealComplexForm.thetaSpace (L := U.lattice) χ H := by
    rw [lat]
    exact levelEntire_range_le 𝔪 modulus norm c ⟨_,rfl⟩
  have nz : g ≠ 0 := by
    intro zero
    have inject := levelEntire_injective 𝔪 hb hc
    have killed : read v = 0 := inject (zero.trans eval.map_zero.symm)
    exact levelProjection_vacElem_ne_zero 𝔪 (vac.symm.trans killed)
  have signed l (hl : l ∈ U.lattice) := F.period_of_nonzeroSection U v g
    (fun z ↦ analyticAt_of_eventually_differentiableAt (.of_forall mem.1) (p := z)) nz (values v)
    l (U.atGeneric_add_of_mem l hl) (fun z ↦ χ l * Complex.exp (H l z + H l l / 2))
    (continuous_const.mul (((H l).continuous.add continuous_const).cexp)) (mem.2 l hl)
  have symmRe (a b) : (H a b).re = (H b a).re := by
    change (n • fockForm _ a b).re = (n • fockForm _ b a).re
    simp [re_fockForm_comm a b]
  have unitχ l (_ : l ∈ U.lattice) : ‖χ l‖ = 1 := by simp [χ,canonicalMultiplier,Complex.norm_exp]
  intro a φ hφ
  exact F.translation_scalar U symmRe unitχ signed (fun v ↦ eval (read v)) values a φ hφ

/-- On the selected physical norm power, the same faithful reading which sends
the signed generator to the vacuum intertwines every geometric translation
with the analytic translation, up to one nonzero scalar on all sections. -/
theorem physicalIntegralModelAbove_levelTranslationReading
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus (P.E s)) {b : 𝓞 (P.E s)} (modulus : 𝔪.ideal = Ideal.span {b})
    {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s))) (hn : n ≠ 0) :
    let N := (physicalIntegralModelAbove P s coeff).val
    let G := N.stage
    let D := G.principal
    let σ := N.F.val.toRingHom
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let L : LineBundle A.left _ := placeLine σ M p n
    let U := placeModelUniformisation σ M p G.uniformisation
    let H := n • fockForm (InfinitePlace (P.E s) × (Unit × Unit))
    let eval := levelEntire 𝔪 b G.signedScalar.val
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let π : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left
    ∃ (pull : D.line.H0 (𝓞 N.F) → L.H0 R)
      (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪),
      IsSectionLift (X := D.group) (X' := A) L D.line π pull ∧ Function.Injective read ∧
      read (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      ∀ a (φ : Module.End R (L.H0 R)), IsTranslationLift L (U.expMap a) φ →
        ∃ c : ℂ, c ≠ 0 ∧ ∀ v, eval (read (φ v)) = c • H.thetaShift a (eval (read v)) := by
  intro N G D σ M R A L U H eval
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro π
  have hb : b ≠ 0 := fun hz ↦ hn (Nat.cast_eq_zero.mp (by simpa [hz] using norm.symm : (n : 𝓞 (P.E s)) = 0))
  obtain ⟨_,_,_,_,_,pull,lift,_⟩ := G.toMarkedPrincipalCMStage.integralLevelIsogeny b hb norm p
  obtain ⟨read,inj,vac,F,values⟩ := G.exists_levelSectionReading 𝔪 modulus norm hn L pull lift
  refine ⟨pull,read,lift,inj,vac,?_⟩
  exact G.translationReading_inFrame 𝔪 modulus norm hb G.signedScalar.property.1 L read _ vac F values

/-- The adjoint action on the prescribed signed section map extends to
every integral character-algebra row over the adjoint quotient. -/
theorem IntegralCMStage.adjointCRTAction_inFrame {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (𝔪 : Modulus (P.E s)) {b : 𝓞 (P.E s)}
    (modulus : 𝔪.ideal = Ideal.span {b}) {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s)))
    (hb : b ≠ 0) (cop : IsCoprime b (star b))
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (e : 𝔪.ResidueRing ≃+* (X × Y) × Z)
    {c : ℂ} (hc : c ≠ 0) :
    let D := G.principal
    let σ := K.val.toRingHom
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let U := placeModelUniformisation σ M p G.uniformisation
    let I := (Multiplicative X × Multiplicative Y) × Multiplicative Z
    let label (i : I) (_ : Unit × Unit) := e.symm ((i.1.1.toAdd,i.1.2.toAdd),i.2.toAdd)
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
    let T := crtWeilLevelBundle (p := p) 𝔪 e
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
    ∀ {J : Type} (L : LineBundle A.left J), L.picClass = (placeLine σ M p n).picClass →
      ∀ (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪) (v : L.H0 R),
      read v = levelProjection 𝔪 rankOneModel.vacElem →
      ∀ F : AnalyticPowerFrame L (atGeneric U.expMap) 1,
      (∀ w z i, LandsIn (atGeneric U.expMap z) (L.opens i) →
        levelEntire 𝔪 b c (read w) z = F.value z i * w.val i _ (atGeneric U.expMap z)) →
      ∃ (a : 𝓞 (P.E s)) (ρ : I →* Module.End R (L.H0 R)) (χ : I →* Rˣ),
      IsUnit (Ideal.Quotient.mk 𝔪.ideal (star a)) ∧
      (∀ i, IsTranslationLift L (U.expMap (realImage (-((a : P.E s) • γ (label i))))) (ρ i)) ∧
      (∀ i v, read (ρ i v) = (((χ i : R) : ℂ)) • T.action i (read v)) ∧
      InterpolatesDeckSections L (star b) (fun i ↦ U.expMap (realImage (-((a : P.E s) • γ (label i))))) ρ := by
  intro D σ M R A U I label γ T
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  intro J₀ L hline read v₀ vac F values
  let j : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p)
  let Kline := D.line.pull j
  have sq : (star b • 𝟙 A).left ≫ j = j ≫ (star b • 𝟙 D.group).left :=
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) (integralBase σ p)).smul_id_comp (star b)
  have cls := G.toMarkedPrincipalCMStage.pull_cm_eq_nsmul P s (star b) (show star b * star (star b) = (n : 𝓞 (P.E s)) by
    rw [star_star,mul_comm,norm])
  have line : L.picClass = (Kline.pull (star b • 𝟙 A).left).picClass := by
    rw [hline]
    change ((D.line.pow n).pull j).picClass = (D.line.pull ((star b • 𝟙 A).left ≫ j)).picClass
    have pulled := congrArg (Pic.pull j) ((LineBundle.picClass_pow (L := D.line) n).trans cls.symm)
    exact pulled.trans (congrArg (fun f : A.left ⟶ D.group.left ↦ (D.line.pull f).picClass) sq.symm)
  obtain ⟨_,V,_,isLift,idV,mulV,_,interp⟩ := exists_linearDeckAction_over_characters L Kline (star b) line
  obtain ⟨a,unit,arith⟩ := T.exists_adjointRationalAction 𝔪 b modulus cop
  let y (i : I) := (a : P.E s) • γ (label i)
  let point (i : I) := U.expMap (realImage (-(y i)))
  let J := Submodule.torsionBy (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) (star b)
  have lat := placeModelUniformisation_lattice σ M p G.uniformisation G.lattice
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  have kill (i : I) : star b • point i = 0 := by
    have equiv : U.expMap (cmActionFock (P.E s) (Unit × Unit) (star b) (realImage (-y i))) = star b • point i :=
      placeModelUniformisation_cmAction σ M p G.uniformisation G.uniformisation_cm (star b) (realImage (-y i))
    rw [←equiv,cmActionFock_realImage,← U.eq_zero_iff,lat]
    exact mem_realLattice.mpr ⟨_,by simpa only [smul_neg,coe_star_ringOfIntegers] using neg_mem (arith (label i)).1,rfl⟩
  let q (i : I) : J := ⟨point i,kill i⟩
  have qadd (i j : I) : q (i*j) = q i + q j := by
    apply Subtype.ext
    change U.expMap (realImage (-y (i*j))) = U.expMap (realImage (-y i))+U.expMap (realImage (-y j))
    apply sub_eq_zero.mp
    rw [← map_add,← map_sub,← U.eq_zero_iff,lat]
    let d := γ (label i+label j)-(γ (label i)+γ (label j))
    have hd : d ∈ idealLattice (P.E s) (Unit × Unit) := tameRepresentative_add_period 𝔪 (label i) (label j)
    have lab : label (i*j) = label i+label j := funext fun _ ↦ e.symm.map_add _ _
    refine mem_realLattice.mpr ⟨-((a : P.E s) • d), neg_mem (smul_mem_idealLattice (coe_mem_Ô a) hd), ?_⟩
    let f := realImageHom (E := P.E s) (n := Unit × Unit)
    change f _ = f (-y (i*j)) - (f (-y i)+f (-y j))
    rw [←f.map_add,←f.map_sub]
    congr 1
    simp only [y,d,lab,smul_sub,smul_add]
    abel
  have qone : q 1 = 0 := by
    have h := qadd 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let ρ : I →* Module.End R (L.H0 R) :=
    { toFun := fun i ↦ V (q i)
      map_one' := qone ▸ idV
      map_mul' := fun i j ↦ (congrArg V (qadd i j)).trans (mulV _ _) }
  have scalar := G.translationReading_inFrame 𝔪 modulus norm hb hc L read v₀ vac F values
  let eval := levelEntire 𝔪 b c
  have translate (i : I) : IsTranslationLift L (point i) (ρ i) := isLift (q i)
  have project (i : I) : ∃ c : ℂ, c ≠ 0 ∧ ∀ v, read (ρ i v) = c • T.action i (read v) := by
    obtain ⟨d,hd,hφ⟩ := scalar (realImage (-y i)) (ρ i) (translate i)
    let phase := stdLattice.semichar (finiteImage (-((b : P.E s) • y i)))
    have hp : phase ≠ 0 := semichar_ne_zero _
    refine ⟨d/phase,div_ne_zero hd hp,fun v ↦ levelEntire_injective 𝔪 hb hc ?_⟩
    have hw := levelEntire_of_rationalTranslation 𝔪 b norm c (y i) (read v) (T.action i (read v))
      ((T.action_all 𝔪 i (read v)).trans ((arith (label i)).2.2 (read v)).symm)
    rw [map_smul,hw,smul_smul,div_mul_cancel₀ _ hp]
    exact hφ v
  have nz : read v₀ ≠ 0 := vac ▸ levelProjection_vacElem_ne_zero 𝔪
  obtain ⟨χ,same⟩ := exists_character_of_projectiveReading
    (R := ↥R) (K := ℂ) (I := I) (A := ↥(L.H0 R)) (V := ↥(levelIndicatorSpan 𝔪))
    ρ T.action (fun v : L.H0 R ↦ read v) v₀ nz project
  obtain ⟨u,units⟩ := integrally_normalize_character (p := p) χ
  refine ⟨a,ρ,u,unit,translate,(fun i v ↦ (same i v).trans (by rw [units])),?_⟩
  intro H _ C u Z j cart F fixed v
  obtain ⟨S,hs⟩ := interp H F fixed v
  exact ⟨S,fun c i hc ↦ hs c (q i) hc⟩

/-- On the selected physical model the full CRT Weil group acts on the lattice of
integral sections. Its deck action differs from the actual finite Weil representation
by one integral unit character, simultaneously on every section. -/
theorem physicalIntegralModelAbove_adjointCRTAction
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (𝔪 : Modulus (P.E s)) {b : 𝓞 (P.E s)} (modulus : 𝔪.ideal = Ideal.span {b})
    {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s))) (hn : n ≠ 0) (cop : IsCoprime b (star b))
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (e : 𝔪.ResidueRing ≃+* (X × Y) × Z) :
    let N := (physicalIntegralModelAbove P s coeff).val
    let G := N.stage
    let D := G.principal
    let σ := N.F.val.toRingHom
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let L : LineBundle A.left _ := placeLine σ M p n
    let U := placeModelUniformisation σ M p G.uniformisation
    let I := (Multiplicative X × Multiplicative Y) × Multiplicative Z
    let label (i : I) (_ : Unit × Unit) := e.symm ((i.1.1.toAdd,i.1.2.toAdd),i.2.toAdd)
    let γ := tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
    let T := crtWeilLevelBundle (p := p) 𝔪 e
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    let π : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left
    ∃ (a : 𝓞 (P.E s)) (pull : D.line.H0 (𝓞 N.F) → L.H0 R)
      (read : L.H0 R →ₛₗ[algebraMap R ℂ] levelIndicatorSpan 𝔪)
      (ρ : I →* Module.End R (L.H0 R)) (χ : I →* Rˣ),
      IsSectionLift (X := D.group) (X' := A) L D.line π pull ∧ Function.Injective read ∧
      read (pull (D.basis ())) = levelProjection 𝔪 rankOneModel.vacElem ∧
      IsUnit (Ideal.Quotient.mk 𝔪.ideal (star a)) ∧
      (∀ i, IsTranslationLift L (U.expMap (realImage (-((a : P.E s) • γ (label i))))) (ρ i)) ∧
      (∀ i v, read (ρ i v) = (((χ i : R) : ℂ)) • T.action i (read v)) := by
  intro N G D σ M R A L U I label γ T
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  intro π
  have hb : b ≠ 0 := fun hz ↦ hn (Nat.cast_eq_zero.mp (by simpa [hz] using norm.symm : (n : 𝓞 (P.E s)) = 0))
  obtain ⟨_,_,_,_,_,pull,lift,_⟩ := G.toMarkedPrincipalCMStage.integralLevelIsogeny b hb norm p
  obtain ⟨read,inj,vac,F,values⟩ := G.exists_levelSectionReading 𝔪 modulus norm hn L pull lift
  obtain ⟨a,ρ,χ,unit,geo,phase,_⟩ := G.adjointCRTAction_inFrame p 𝔪 modulus norm hb cop e
    G.signedScalar.property.1 L rfl read _ vac F values
  exact ⟨a,pull,read,ρ,χ,lift,inj,vac,unit,geo,phase⟩

end ERH.VacuumDescent.CubicalFibreModel

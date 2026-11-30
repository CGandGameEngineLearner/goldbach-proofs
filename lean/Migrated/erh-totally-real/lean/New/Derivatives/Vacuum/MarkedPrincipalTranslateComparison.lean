import Lib.Shimura.AbelianScheme.DenseLinearComparison
import New.Derivatives.Vacuum.MarkedIntegralCRTWeights

/-! # Units comparing translations over a fixed principal level map -/

noncomputable section

namespace New.Variety

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory PointFn
open scoped MonoidalCategory

/-- A global function on an abelian scheme over an integral domain is constant
on every fibre in the functor of points. Extend the equality from the generic
fibre along its flat scheme-theoretically dominant inclusion. -/
theorem hasConstFunctions_of_integralBase {R : Type} [CommRing R] [IsDomain R]
    (A : Over (Spec (CommRingCat.of R))) [IsAbelianScheme A] : HasConstFunctions A.hom := by
  let K := FractionRing R
  let v := specMap (algebraMap R K)
  let B := (Over.pullback v).obj A
  let j : B.left ⟶ A.left := Limits.pullback.fst A.hom v
  have cart : IsPullback j B.hom A.hom v := .of_hasPullback _ _
  have : IsSchemeTheoreticallyDominant v := New.ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective R K)
  have : IsSchemeTheoreticallyDominant j := .of_isPullback cart.flip
  have : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) cart.flip inferInstance
  let z : Spec (CommRingCat.of R) ⟶ A.left := (0 : Over.mk (𝟙 _) ⟶ A).left
  have hz : z ≫ A.hom = 𝟙 _ := (0 : Over.mk (𝟙 _) ⟶ A).w
  have sec : (v ≫ z) ≫ A.hom = 𝟙 (Spec (CommRingCat.of K)) ≫ v := by simp [hz]
  let zK := cart.lift (v ≫ z) (𝟙 _) sec
  have h₁ : zK ≫ j = v ≫ z := cart.lift_fst _ _ _
  have h₂ : zK ≫ B.hom = 𝟙 _ := cart.lift_snd _ _ _
  let : IsIntegral B.left := IsAbelianScheme.isIntegral_over_field B
  have cons : HasConstFunctions B.hom := hasConstFunctions_of_isPullback (A := B) (IsPullback.id_horiz _)
  intro c D x y hxy
  let e := A.hom ≫ z
  have eqAll (D' : CommRingCat) (x' : Spec D' ⟶ A.left) :
      ofSection c D' x' = ofSection c D' (x' ≫ e) := by
    refine (isRegularOn_ofSection c).ext_of_dominant_of_isOpenCover j
      (isRegularOn_ofSection (e.appTop c)) isOpenCover_top ?_ _ _ landsIn_top
    intro _ T t _ _
    have commute : ((t ≫ B.hom) ≫ zK) ≫ j = (t ≫ j) ≫ e := by
      simp only [e, Category.assoc,h₁,cart.w_assoc]
    have eqn := cons (j.appTop c) T t ((t ≫ B.hom) ≫ zK) (by simp [h₂])
    simpa only [ofSection_appTop,commute] using eqn
  exact (eqAll D x).trans ((congrArg (ofSection c D) (by
    dsimp only [e]; rw [← Category.assoc, ← Category.assoc, hxy])).trans (eqAll D y).symm)

/-- Two line-bundle lifts of the same scheme map differ by an integral unit
on the global section map over a local base with constant fibre functions. -/
theorem IsSectionLift.exists_unit_smul {O R : Type} [CommRing O] [CommRing R] [IsLocalRing R]
    {X : Over (Spec (CommRingCat.of O))} {A : Over (Spec (CommRingCat.of R))} [AddObj A]
    (const : HasConstFunctions A.hom) {I J : Type} {L : LineBundle X.left I} {N : LineBundle A.left J}
    {f : A.left ⟶ X.left} {Φ Ψ : L.H0 O → N.H0 R}
    (hΦ : IsSectionLift N L f Φ) (hΨ : IsSectionLift N L f Ψ) :
    ∃ c : Rˣ, ∀ s, Φ s = (c : R) • Ψ s := by
  obtain ⟨u,hu,hΦ⟩ := hΦ
  obtain ⟨v,hv,hΨ⟩ := hΨ
  obtain ⟨c,hc⟩ := hv.exists_eq_mul hu.1
  let z : Spec (CommRingCat.of R) ⟶ A.left := (0 : Over.mk (𝟙 _) ⟶ A).left
  obtain ⟨i,hi⟩ := (N.mul (L.pull f).inv).exists_landsIn z
  have cu : IsUnit (ofSection c _ z) := by
    apply isUnit_of_mul_isUnit_left (y := v i _ z)
    change IsUnit ((ofSection c * v i) _ z)
    rw [← hc i _ z hi]
    exact hu.2 i _ z hi
  refine ⟨cu.unit,fun s ↦ H0_ext fun {j} r₁ r₂ ↦ r₁.ext_of_dominant (𝟙 _) r₂ (L.pull f) fun a T t hj ha ↦ ?_⟩
  have sc : (Spec.preimage (t ≫ A.hom)).hom (ofSection c _ z) = ofSection c T t := by
    simp [z, ← isRegularOn_ofSection _ _, const c _ _ t]
  rw [Category.comp_id] at hj ⊢
  have land : LandsIn t ((N.mul (L.pull f).inv).opens (j,a)) := by tauto
  rw [H0_smul, IsUnit.unit_spec, sc, hΦ s j a T t hj ha, hΨ s j a T t hj ha, hc (j,a) T t land]
  exact mul_assoc ..

end New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety
open scoped MonoidalCategory

/-- On the actual marked principal level map, translating by any two
preimages of the same physical displacement gives principal pullbacks
differing by one integral unit, independent of the principal section. -/
theorem MarkedPrincipalCMStage.principalLineTranslate_unit_of_sameTarget
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (b : 𝓞 (P.E s)) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let D := G.principal
    let σ := F.val.toRingHom
    let M := D.model G.parallelogram
    let A := placeModel σ M p
    let R := embValRing (p := p)
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
    let g : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left
    ∀ {I : Type} (L : LineBundle A.left I) (pull : D.line.H0 (𝓞 F) → L.H0 R), IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∀ (x y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A), b • x = b • y →
      ∀ (U V : Module.End R (L.H0 R)), IsTranslationLift L x U → IsTranslationLift L y V →
      ∃ c : Rˣ, ∀ s, U (pull s) = (c : R) • V (pull s) := by
  intro D σ M A R
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  intro g I L pull hp x y h U V hU hV
  let m : A ⟶ A := b • 𝟙 A
  have xy : x ≫ m = y ≫ m := by simpa [m,ModuleObj.comp_smul] using h
  have eqOver : translation x ≫ m = translation y ≫ m := by
    simp only [translation,add_comp,Category.id_comp,Category.assoc,xy]
  have nat := (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) (integralBase σ p)).smul_id_comp b
  let π : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p)
  have fact : g = m.left ≫ π := nat.symm
  have equal : (translation x).left ≫ g = (translation y).left ≫ g := by
    rw [fact, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun f : A ⟶ A ↦ f.left ≫ π) eqOver
  have left := hU.comp hp
  rw [equal] at left
  exact left.exists_unit_smul (hasConstFunctions_of_integralBase A) (hV.comp hp)

/-- On the actual marked principal level map, translating by any two
preimages of the same physical displacement gives principal pullbacks
differing by one integral unit, independent of the principal section. -/
theorem MarkedPrincipalCMStage.principalTranslate_unit_of_sameTarget
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (b : 𝓞 (P.E s)) (p n : ℕ) [Fact p.Prime] [PadicPlace p] :
    let D := G.principal
    let σ := F.val.toRingHom
    let M := D.model G.parallelogram
    let A := placeModel σ M p
    let R := embValRing (p := p)
    let L : LineBundle A.left _ := placeLine σ M p n
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
    let g : A.left ⟶ D.group.left := pullback.fst D.group.hom (integralBase σ p) ≫ (b • 𝟙 D.group).left
    ∀ (pull : D.line.H0 (𝓞 F) → L.H0 R), IsSectionLift (X := D.group) (X' := A) L D.line g pull →
      ∀ (x y : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A), b • x = b • y →
      ∀ (U V : Module.End R (L.H0 R)), IsTranslationLift L x U → IsTranslationLift L y V →
      ∃ c : Rˣ, ∀ s, U (pull s) = (c : R) • V (pull s) := by
  intro D σ M A R L
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  intro g
  exact G.principalLineTranslate_unit_of_sameTarget b p L

end ERH.VacuumDescent.CubicalFibreModel

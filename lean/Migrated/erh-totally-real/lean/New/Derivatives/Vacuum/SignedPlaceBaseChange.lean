import Lib.Shimura.AbelianScheme.CartierDivisorDescent
import New.Derivatives.Sharpness.CubicalLevelSections
import New.Derivatives.Vacuum.MarkedCMTorsion
import New.Derivatives.Vacuum.IntegralCMStage
import Lib.Shimura.AbelianScheme.GenericOverlap

/-! # Signed local models after extending the coefficient field -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety
open New.LevelPrimeJetImage
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- Comparison of the signed integral charts over the fixed valuation ring.
It identifies the local equation of the theta divisor on every test ring,
and the Picard class of each tensor power on the same isomorphism. -/
def IntegralCMStage.IsSignedPlaceComparison
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (i : placeModel T.val.toRingHom (W.principal.model W.parallelogram) p ≅
      placeModel K.val.toRingHom (G.principal.model G.parallelogram) p) : Prop :=
  let πW := pullback.fst W.principal.group.hom (integralBase T.val.toRingHom p)
  let πG := pullback.fst G.principal.group.hom (integralBase K.val.toRingHom p)
  letI := W.action
  letI := G.action
  letI : ModuleObj (𝓞 (P.E s)) (placeModel T.val.toRingHom (W.principal.model W.parallelogram) p) :=
    instModuleObjObjOverSchemePullback (A := W.principal.group) (integralBase T.val.toRingHom p)
  letI : ModuleObj (𝓞 (P.E s)) (placeModel K.val.toRingHom (G.principal.model G.parallelogram) p) :=
    instModuleObjObjOverSchemePullback (A := G.principal.group) (integralBase K.val.toRingHom p)
  IsLinear (R := 𝓞 (P.E s)) i.hom ∧ ∃ e : W.principal.chart ≃ G.principal.chart,
    (∀ a, πW ⁻¹ᵁ W.principal.line.opens a = i.hom.left ⁻¹ᵁ (πG ⁻¹ᵁ G.principal.line.opens (e a))) ∧
    (∀ a b B x, W.principal.line.transition a b B (x ≫ πW) =
      G.principal.line.transition (e a) (e b) B (x ≫ i.hom.left ≫ πG)) ∧
    (∀ a B x, W.principal.section a B (x ≫ πW) =
      G.principal.section (e a) B (x ≫ i.hom.left ≫ πG)) ∧
    (∀ (t : 𝟙_ (Over (Spec (.of (embValRing (p := p))))) ⟶
        placeModel T.val.toRingHom (W.principal.model W.parallelogram) p) (δ : AdelicTorsion (P.E s) Unit),
      ValuativeArc.genericPt (O := embValRing (p := p)) ≫ t.left ≫ πW =
        (markedTorsionPoint (M := W.principal.model W.parallelogram) W.uniformisation W.lattice δ).left ↔
      ValuativeArc.genericPt (O := embValRing (p := p)) ≫ t.left ≫ i.hom.left ≫ πG =
        (markedTorsionPoint (M := G.principal.model G.parallelogram) G.uniformisation G.lattice δ).left) ∧
    ∀ n, (placeLine T.val.toRingHom (W.principal.model W.parallelogram) p n).picClass =
      Pic.pull i.hom.left (placeLine K.val.toRingHom (G.principal.model G.parallelogram) p n).picClass

private theorem compare_linear_pullbacks {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T) {j : K ≤ T}
    {B : Scheme} (bW : B ⟶ Spec (.of (𝓞 T))) (bG : B ⟶ Spec (.of (𝓞 K)))
    (comp : bW ≫ specMap (ringOfIntegersIncl j) = bG)
    (π : (Over.map (specMap (ringOfIntegersIncl j))).obj W.principal.group ⟶ G.principal.group) :
    letI := G.action
    letI := W.action
    IsGroupBaseChange (R := 𝓞 (P.E s)) _ π →
      ∃ i : (Over.pullback bW).obj W.principal.group ≅ (Over.pullback bG).obj G.principal.group,
        IsLinear (R := 𝓞 (P.E s)) i.hom ∧
        i.hom.left ≫ pullback.fst G.principal.group.hom bG =
          pullback.fst W.principal.group.hom bW ≫ π.left := by
  let := G.action
  let := W.action
  intro cart
  obtain ⟨q, hq, hproj⟩ := ModelDescent.compose_linear_base_changes comp
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := W.principal.group) bW) cart
  obtain ⟨i, lin, proj⟩ := ModelDescent.exists_linearIso_over_model hq
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) bG)
  exact ⟨i, lin, (congrArg CommaMorphism.left proj).trans hproj⟩

open New.CartierDescent New.PointFn in
private theorem vanishingIdeal_eq_of_matchingCharts {R I J : Type} [CommRing R]
    {X : Scheme} [X.Over (Spec (.of R))] {L : LineBundle X I} {M : LineBundle X J}
    (s : L.H0 R) (t : M.H0 R) (e : I ≃ J)
    (opens : ∀ i, L.opens i = M.opens (e i))
    (values : ∀ i B x, s.val i B x = t.val (e i) B x) (U : X.Opens) :
    vanishingIdeal U s = vanishingIdeal U t := by
  have germs (x : X) (i : I) (hi : x ∈ L.opens i) (hj : x ∈ M.opens (e i)) :
      X.presheaf.germ _ x hi (secOfH0 s i) = X.presheaf.germ _ x hj (secOfH0 t (e i)) := by
    let V := L.opens i ⊓ M.opens (e i)
    have left : V ≤ L.opens i := inf_le_left
    have right : V ≤ M.opens (e i) := inf_le_right
    have sections : X.presheaf.map (homOfLE left).op (secOfH0 s i) =
        X.presheaf.map (homOfLE right).op (secOfH0 t (e i)) := by
      apply section_ext_of_points
      intro B y hy
      rw [ofSection_map _ (homOfLE left).op hy, ofSection_map _ (homOfLE right).op hy,
        ofSection_secOfH0 s i B y (hy.mono left), ofSection_secOfH0 t (e i) B y (hy.mono right)]
      exact values i B y
    have hx : x ∈ V := ⟨hi, hj⟩
    have g := congrArg (X.presheaf.germ V x hx) sections
    simpa only [TopCat.Presheaf.germ_res_apply] using g
  ext a
  rw [mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  constructor
  · intro h x hx j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    have hi : x ∈ L.opens i := (opens i).symm ▸ hj
    rw [← germs x i hi hj]
    exact h x hx i hi
  · intro h x hx i hi
    have hj : x ∈ M.opens (e i) := opens i ▸ hi
    rw [germs x i hi hj]
    exact h x hx (e i) hj

/-- The chosen principal section pulled to an arithmetic test scheme. -/
def _root_.ERH.VacuumDescent.PrincipalThetaModel.generatorOver
    {K : Type} [Field K] [NumberField K] (D : PrincipalThetaModel K)
    {R : Type} [CommRing R] (X : Over (Spec (.of R))) (f : X.left ⟶ D.group.left) :
    (D.line.pull f).H0 R :=
  ⟨fun i ↦ (D.section i).pull f, D.isSection.pull f,
    fun i A x hx ↦ (D.basis ()).property.2 i A (x ≫ f) hx⟩

/-- On the actual completed ring of integers at every place of the extension,
the two abelian schemes have one order-linear isomorphism identifying the signed
section and every tensor power. Its vanishing ideals agree after pullback to
arbitrary tests, including residue fibres and their nilpotent thickenings. -/
def IntegralCMStage.HasSignedCompletedModels {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T) (j : K ≤ T) : Prop :=
  letI := G.action
  letI := W.action
  ∀ w : FinPlace T,
    let V := w.adicCompletionIntegers T
    let bW := specMap (algebraMap (𝓞 T) V)
    let bG := bW ≫ specMap (ringOfIntegersIncl j)
    let πW := pullback.fst W.principal.group.hom bW
    let πG := pullback.fst G.principal.group.hom bG
    ∃ i : (Over.pullback bW).obj W.principal.group ≅ (Over.pullback bG).obj G.principal.group,
      IsLinear (R := 𝓞 (P.E s)) i.hom ∧ ∃ e : W.principal.chart ≃ G.principal.chart,
      (∀ a, πW ⁻¹ᵁ W.principal.line.opens a = i.hom.left ⁻¹ᵁ (πG ⁻¹ᵁ G.principal.line.opens (e a))) ∧
      (∀ a b B x, W.principal.line.transition a b B (x ≫ πW) =
        G.principal.line.transition (e a) (e b) B (x ≫ i.hom.left ≫ πG)) ∧
      (∀ a B x, W.principal.section a B (x ≫ πW) =
        G.principal.section (e a) B (x ≫ i.hom.left ≫ πG)) ∧
      (∀ n : ℕ, Pic.pull πW (W.principal.line.pow n).picClass =
        Pic.pull i.hom.left (Pic.pull πG (G.principal.line.pow n).picClass)) ∧
      ∀ {R : Type} [CommRing R] (X : Over (Spec (.of R)))
        (f : X.left ⟶ ((Over.pullback bW).obj W.principal.group).left) (U : X.left.Opens),
        CartierDescent.vanishingIdeal U (W.principal.generatorOver X (f ≫ πW)) =
          CartierDescent.vanishingIdeal U (G.principal.generatorOver X (f ≫ i.hom.left ≫ πG))

theorem IntegralCMStage.signedCompletedModels_of_pullback
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T) {j : K ≤ T}
    (signed : G.IsSignedPullback j W) : G.HasSignedCompletedModels P s W j := by
  let := G.action
  let := W.action
  obtain ⟨π, cart, line, _, e, opens, transitions, values⟩ := signed
  intro w V bW bG πW πG
  obtain ⟨i, lin, proj⟩ := compare_linear_pullbacks P s G W bW bG rfl π cart
  refine ⟨i, lin, e, fun a ↦ ?_, fun a b B x ↦ ?_, fun a B x ↦ ?_, fun n ↦ ?_, fun X f U ↦ ?_⟩
  · rw [opens a]
    show (πW ≫ π.left) ⁻¹ᵁ G.principal.line.opens (e a) = (i.hom.left ≫ πG) ⁻¹ᵁ G.principal.line.opens (e a)
    rw [proj]
  · rw [transitions, Category.assoc, proj]
  · rw [values, Category.assoc, proj]
  · rw [LineBundle.picClass_pow, LineBundle.picClass_pow, line, map_nsmul, map_nsmul, map_nsmul,
      ← Pic.pull_comp, ← Pic.pull_comp, proj]
  · apply vanishingIdeal_eq_of_matchingCharts _ _ e _ _ U
    · intro a
      change (f ≫ πW) ⁻¹ᵁ W.principal.line.opens a = (f ≫ i.hom.left ≫ πG) ⁻¹ᵁ G.principal.line.opens (e a)
      rw [opens, proj]
      rfl
    · intro a B x
      change W.principal.section a B (x ≫ f ≫ πW) = G.principal.section (e a) B (x ≫ f ≫ i.hom.left ≫ πG)
      rw [values, Category.assoc, Category.assoc, proj]

/-- A common p-adic reading gives an isomorphism over the valuation ring at every
prime, including primes ramified in the coefficient extension. -/
theorem IntegralCMStage.signedPlaceComparison_of_pullback
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T) {j : K ≤ T}
    (signed : G.IsSignedPullback j W) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ i, G.IsSignedPlaceComparison P s W p i := by
  let := G.action
  let := W.action
  obtain ⟨π, cart, line, marked, e, opens, transitions, values⟩ := signed
  let bW := integralBase T.val.toRingHom p
  let bG := integralBase K.val.toRingHom p
  let πW := pullback.fst W.principal.group.hom bW
  let πG := pullback.fst G.principal.group.hom bG
  have comp : bW ≫ specMap (ringOfIntegersIncl j) = bG := by
    unfold bW bG integralBase specMap
    rw [← Spec.map_comp]
    rfl
  obtain ⟨i, lin, proj⟩ := compare_linear_pullbacks P s G W bW bG comp π cart
  refine ⟨i, lin, e, fun a ↦ ?_, fun a b B x ↦ ?_, fun a B x ↦ ?_, fun t δ ↦ ?_, fun n ↦ ?_⟩
  · rw [opens a]
    show (πW ≫ π.left) ⁻¹ᵁ G.principal.line.opens (e a) =
      (i.hom.left ≫ πG) ⁻¹ᵁ G.principal.line.opens (e a)
    rw [proj]
  · change W.principal.line.transition a b B (x ≫ πW) =
      G.principal.line.transition (e a) (e b) B (x ≫ i.hom.left ≫ πG)
    rw [transitions, Category.assoc, proj]
  · change W.principal.section a B (x ≫ πW) =
      G.principal.section (e a) B (x ≫ i.hom.left ≫ πG)
    rw [values, Category.assoc, proj]
  · change 𝟙_ (Over (Spec (.of (embValRing (p := p))))) ⟶ (Over.pullback bW).obj W.principal.group at t
    let pointW := markedTorsionPoint (M := W.principal.model W.parallelogram) W.uniformisation W.lattice
    let pointG := markedTorsionPoint (M := G.principal.model G.parallelogram) G.uniformisation G.lattice
    have mark (z : AdelicTorsion (P.E s) Unit) : (pointW z).left ≫ π.left = (pointG z).left := by
      obtain ⟨γ, hγ⟩ := exists_markedLabel z
      have w := congrArg CommaMorphism.left (markedTorsionPoint_apply
        (M := W.principal.model W.parallelogram) W.uniformisation W.lattice γ)
      have g := congrArg CommaMorphism.left (markedTorsionPoint_apply
        (M := G.principal.model G.parallelogram) G.uniformisation G.lattice γ)
      subst z
      exact ((congrArg (· ≫ π.left) w).trans (marked (realImage γ))).trans g.symm
    let η := ValuativeArc.genericPt (O := embValRing (p := p))
    change (η ≫ t.left ≫ πW = (pointW δ).left) ↔
      η ≫ t.left ≫ i.hom.left ≫ πG = (pointG δ).left
    rw [← mark δ, proj, ← Category.assoc t.left, ← Category.assoc η]
    refine ⟨fun eqn ↦ congrArg (· ≫ π.left) eqn, fun eqn ↦ cart.isPullback.hom_ext eqn ?_⟩
    have based : t.left ≫ pullback.snd W.principal.group.hom bW = 𝟙 _ := t.w
    have pointBase : (pointW δ).left ≫ W.principal.group.hom = complexBase T.val.toRingHom := (pointW δ).w
    change (η ≫ t.left ≫ πW) ≫ W.principal.group.hom = (pointW δ).left ≫ W.principal.group.hom
    rw [Category.assoc, Category.assoc, show πW ≫ W.principal.group.hom = _ from pullback.condition,
      ← Category.assoc t.left, based, Category.id_comp, pointBase]
    exact (Spec.map_comp _ _).symm
  · change Pic.pull πW (W.principal.line.pow n).picClass =
      Pic.pull i.hom.left (Pic.pull πG (G.principal.line.pow n).picClass)
    rw [LineBundle.picClass_pow, LineBundle.picClass_pow, line, map_nsmul, map_nsmul, map_nsmul,
      ← Pic.pull_comp, ← Pic.pull_comp, proj]


/-- The actual signed generator defines the same stalkwise Cartier ideal on
every open after any further integral base change. -/
theorem IntegralCMStage.signedVanishingIdeals_of_pullback
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T) {j : K ≤ T}
    (signed : G.IsSignedPullback j W) :
    letI := G.action
    letI := W.action
    ∃ π : (Over.map (specMap (ringOfIntegersIncl j))).obj W.principal.group ⟶ G.principal.group,
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ π ∧
      ∀ {R : Type} [CommRing R] (X : Over (Spec (.of R))) (f : X.left ⟶ W.principal.group.left)
        (U : X.left.Opens), CartierDescent.vanishingIdeal U (W.principal.generatorOver X f) =
          CartierDescent.vanishingIdeal U (G.principal.generatorOver X (f ≫ π.left)) := by
  let := G.action
  let := W.action
  obtain ⟨π, cart, _, _, e, opens, _, values⟩ := signed
  refine ⟨π, cart, fun X f U ↦ vanishingIdeal_eq_of_matchingCharts _ _ e (fun i ↦ ?_) (fun i B x ↦ ?_) U⟩
  · change f ⁻¹ᵁ W.principal.line.opens i = (f ≫ π.left) ⁻¹ᵁ G.principal.line.opens (e i)
    rw [opens]
    rfl
  · change W.principal.section i B (x ≫ f) = G.principal.section (e i) B (x ≫ f ≫ π.left)
    rw [values, Category.assoc]

/-- On the common p-adic valuation-ring model the very same isomorphism that
identifies marked torsion points identifies the Cartier ideal on every open. -/
theorem IntegralCMStage.IsSignedPlaceComparison.vanishingIdeals
    {K T : IntermediateField ℚ ℂ} [NumberField K] [NumberField T]
    (G : IntegralCMStage P s K) (W : IntegralCMStage P s T)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {i : placeModel T.val.toRingHom (W.principal.model W.parallelogram) p ≅
      placeModel K.val.toRingHom (G.principal.model G.parallelogram) p}
    (same : G.IsSignedPlaceComparison P s W p i) :
    let X := placeModel T.val.toRingHom (W.principal.model W.parallelogram) p
    let πW := pullback.fst W.principal.group.hom (integralBase T.val.toRingHom p)
    let πG := pullback.fst G.principal.group.hom (integralBase K.val.toRingHom p)
    ∀ U : X.left.Opens, CartierDescent.vanishingIdeal U (W.principal.generatorOver X πW) =
      CartierDescent.vanishingIdeal U (G.principal.generatorOver X (i.hom.left ≫ πG)) := by
  intro X πW πG U
  obtain ⟨_, e, opens, _, values, _⟩ := same
  exact vanishingIdeal_eq_of_matchingCharts _ _ e opens values U

end ERH.VacuumDescent.CubicalFibreModel

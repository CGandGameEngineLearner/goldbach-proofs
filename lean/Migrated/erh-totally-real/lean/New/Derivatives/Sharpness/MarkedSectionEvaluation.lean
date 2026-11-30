import New.Derivatives.Vacuum.MarkedKernelSectionTower
import New.Derivatives.Vacuum.FormalPointEvaluation

/-! # Evaluation of the scalar chart at the marked prime-kernel section -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space New.Variety New.MarkedFrame
open New.Raynaud New.Raynaud.CartierTorsionTower MvPowerSeries PointFn
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

attribute [local instance] geometricChartAlgebra

/-- Every lift of a marked prime-kernel point has its complex exponential read at the
first tuple of an integral division tower, on the chosen formal point itself. -/
theorem divisionReadingOfPeriod {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K) (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase K.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := ((Over.mapPullbackAdj b).counit.app G.principal.group).left
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    ∀ (v : P.Φ s × Unit → ℂ), (∀ a ∈ w.asIdeal, cmActionFock (P.E s) Unit a v ∈ realLattice (P.E s) Unit) →
      ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)), IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
        let Sp i := (formalOrderPullback hY V (p : 𝓞 (P.E s)) (MvPowerSeries.X i)).map V.subtype
        let T := specMap (MvPowerSeries.map (algebraMap R V)) ≫ Y.left ≫ π
        ∃ (x : ℕ → ι → ℂ_[p]) (ξ : ι → V) (hξ : ∀ i, ‖(ξ i : ℂ_[p])‖ < 1),
          (∀ m i, ‖x m i‖ < 1) ∧ x 0 = 0 ∧ (∀ i, (ξ i : ℂ_[p]) = x 1 i) ∧
          (∀ i, x 1 i = ((ofSection (z i) _ (specMap (algebraMap R V) ≫ ((G.overPlace p).choose.expMap v).left) -
            ofSection (z i) _ (0 : specOver R V ⟶ A).left : V) : ℂ_[p])) ∧
          (∀ m i, Tate.Evaluation.eval (x (m+1)) (Sp i) = x m i) ∧
          specMap ιₚ ≫ G.chart.point v = specMap (V.subtype.comp (evalInt ξ hξ)) ≫ T := by
  let := G.action
  intro R V b A π w v ann ι _ U z et Y hY Sp T
  let L := (G.overPlace p).choose
  let base : specOver R R ≅ 𝟙_ (Over (Spec (of R))) := Over.isoMk (Iso.refl _) (by simp [specOver])
  let a : specOver R R ⟶ A := base.hom ≫ L.expMap v
  have ha (c : 𝓞 (P.E s)) (hc : c ∈ w.asIdeal) : c • a = 0 := by
    have killed := (L.eq_zero_iff _).mp ((G.overPlace p).choose_spec.1.symm ▸ ann c hc)
    change c • (base.hom ≫ L.expMap v) = 0
    rw [← ModuleObj.comp_smul, ← (G.overPlace p).choose_spec.2.2.1 c v, killed, comp_zero]
  obtain ⟨e,x,point,first,small,zero,centres,_,law⟩ := G.divisionTowerOfKernelSection p τ a ha ι U z et Y hY
  let ξ i := e (MvPowerSeries.X i)
  have coords (i) : (ξ i : ℂ_[p]) = x 1 i := (congrFun first i).symm
  have hξ (i) : ‖(ξ i : ℂ_[p])‖ < 1 := (congrArg norm (coords i)).trans_lt (small 1 i)
  refine ⟨x,ξ,hξ,small,zero,coords,?_,law,?_⟩
  · intro i
    have eq := centres i
    simp only [a, Over.comp_left, show base.hom.left = 𝟙 _ from rfl, Category.id_comp] at eq
    exact eq
  have ev : evalInt ξ hξ = e.toRingHom := by
    have eq := Tate.Evaluation.integralPolydiscEvaluation_eq e hξ (fun _ ↦ rfl)
    exact RingHom.ext fun f ↦ congrArg (fun g : MvPowerSeries ι V →ₐ[V] V ↦ g f) eq
  let q := (e.restrictScalars R).comp (chartCoefficientMap (ι := ι) (O := R) (D := V))
  have evalPoint : specMap q.toRingHom ≫ Y.left = specMap (algebraMap R V) ≫ a.left :=
    congrArg CommaMorphism.left point
  have coefficients : specMap e.toRingHom ≫ specMap (MvPowerSeries.map (algebraMap R V)) =
      specMap q.toRingHom := (Spec.map_comp _ _).symm
  have embeds : specMap V.subtype ≫ specMap (algebraMap R V) =
      specMap ιₚ ≫ specMap (algebraMap R ℂ) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have proj : specMap (algebraMap R ℂ) ≫ a.left ≫ π = G.chart.point v := by
    exact (G.overPlace p).choose_spec.2.1 v
  rw [← proj]
  change _ = specMap (V.subtype.comp (evalInt ξ hξ)) ≫ specMap (MvPowerSeries.map (algebraMap R V)) ≫ Y.left ≫ π
  rw [ev, show specMap (V.subtype.comp e.toRingHom) = specMap V.subtype ≫ specMap e.toRingHom
      from Spec.map_comp (ofHom e.toRingHom) (ofHom V.subtype), Category.assoc, ← Category.assoc (specMap e.toRingHom), coefficients,
      ← Category.assoc (specMap q.toRingHom), evalPoint, Category.assoc,
      ← Category.assoc (specMap V.subtype), embeds, Category.assoc]
  rfl

end ERH.VacuumDescent.CubicalFibreModel.IntegralCMStage

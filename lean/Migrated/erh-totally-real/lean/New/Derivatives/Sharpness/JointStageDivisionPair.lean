import New.Derivatives.Sharpness.JointStageKernelQuotient
import New.Derivatives.Sharpness.JointStageRosatiUnit
import New.Derivatives.Sharpness.MarkedCharacterDetectorRadii
import New.Derivatives.Sharpness.MarkedSectionEvaluation
import New.Derivatives.Sharpness.MarkedSectionPartner
import New.Derivatives.Vacuum.AdjointUnitOfRosati

/-! # The first-exit Poincaré pairing at the Cartier detector of the joint stage -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField MvPowerSeries
open New New.Space New.Variety New.MarkedFrame New.Raynaud New.Raynaud.CartierTorsionTower
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel Tate.Evaluation Tate.LogDerivativeUnitOfCube
open scoped Classical MonoidalCategory

namespace ERH.JointStageRealization

attribute [local instance] geometricChartAlgebra

/-- One marked division pair for all Poincaré witnesses of the receiver's theta series.
The second point simultaneously detects the normalized Cartier character. Both first
tuples are the centred readings of the indicated prime-kernel sections. -/
theorem exists_poincareDivisionPair {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s) (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hq : ¬ p ∣ P.q₁ s) (hd : p ≠ P.d) (τ β : P.Φ s)
    (dual : placeOfEmb (ιₚ.comp (Φ β)) = star (placeOfEmb (ιₚ.comp (Φ τ)))) :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    let Xe := fun j ↦ (J.model.X j).map (ιₚ.comp J.model.K.val.toRingHom)
    let θ := J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)
    let mark (j : P.Φ s) := placeOfEmb (ιₚ.comp (Φ j))
    let reads (j : P.Φ s) (w : P.Φ s × Unit → ℂ) (x : ℕ → P.Φ s → ℂ_[p]) :=
      w ∉ realLattice (P.E s) Unit ∧
      (∀ a ∈ (mark j).asIdeal, cmActionFock (P.E s) Unit a w ∈ realLattice (P.E s) Unit) ∧
      ∀ i, x 1 i = ((PointFn.ofSection (z i) _ (specMap (algebraMap R V) ≫ ((G.overPlace p).choose.expMap w).left) -
        PointFn.ofSection (z i) _ (0 : specOver R V ⟶ A).left : V) : ℂ_[p])
    ∃ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
      (w v : P.Φ s × Unit → ℂ) (x y : ℕ → P.Φ s → ℂ_[p]) (F : MvPowerSeries (P.Φ s) V),
      let S i := formalOrderPullback hY V (p : 𝓞 (P.E s)) (MvPowerSeries.X i)
      let Sp i := (S i).map V.subtype
      reads β w x ∧ reads τ v y ∧ (∀ m i, ‖x m i‖ < 1) ∧ (∀ m i, ‖y m i‖ < 1) ∧
      x 0 = 0 ∧ y 0 = 0 ∧ (∀ m i, eval (x (m+1)) (Sp i) = x m i) ∧
      (∀ m i, eval (y (m+1)) (Sp i) = y m i) ∧
      constantCoeff F = 1 ∧ F.subst S = F ^ p ∧ IsPrimitiveRoot (eval (y 1) (F.map (algebraMap V ℂ_[p]))) p ∧
      (∀ σ : P.E s →+* ℂ, mark β = placeOfEmb (ιₚ.comp σ) → J.HasMarkedFirstExitReading p hY σ (x 1)) ∧
      (∀ σ : P.E s →+* ℂ, mark τ = placeOfEmb (ιₚ.comp σ) → J.HasMarkedFirstExitReading p hY σ (y 1)) ∧
      ∀ P' Vu, IsPoincare p (C (constantCoeff θ)⁻¹ * θ) Xe Sp P' Vu →
        eval (Sum.elim (x 1) (y 1)) Vu ≠ eval (Sum.elim (y 1) (x 1)) Vu := by
  intro G
  let := G.action
  intro R V b A π z Xe θ mark reads
  obtain ⟨Y,hY⟩ := J.exists_originScalarChart p
  have et : IsEtaleChart A.hom (π.left ⁻¹ᵁ J.originOpen) z :=
    StageModelFromPrincipal.isEtaleChart_pullback b (Equiv.refl (P.Φ s)) J.originCoords_isEtale
  obtain ⟨section₀,F,nz,ann,one,power,_,root⟩ := G.exists_normalizedCharacterAtSection p τ (P.Φ s) _ z et Y hY
  obtain ⟨w,v,actual,wp,vp,wn,vn,wk,vk,phase⟩ := G.exists_partnerOfKernelSection p hq hd τ β dual section₀ nz ann
  obtain ⟨x,a,ha,smallx,zerox,ax,coordx,lawx,pw⟩ := G.divisionReadingOfPeriod p β w wk (P.Φ s) _ z et Y hY
  obtain ⟨y,c,hc,smally,zeroy,cy,coordy,lawy,pv⟩ := G.divisionReadingOfPeriod p τ v vk (P.Φ s) _ z et Y hY
  refine ⟨Y,hY,w,v,x,y,F,⟨wn,wk,coordx⟩,⟨vn,vk,coordy⟩,smallx,smally,zerox,zeroy,lawx,lawy,one,power,?_,
    J.orderChart_primeKernelAtPeriod p Y hY β w wn wk (x 1) coordx,
    J.orderChart_primeKernelAtPeriod p Y hY τ v vn vk (y 1) coordy,?_⟩
  · let base : specOver R R ≅ 𝟙_ (Over (Spec (of R))) := Over.isoMk (Iso.refl _) (by simp [specOver])
    have sec : ((G.overPlace p).choose.expMap v).left = section₀.left := by
      have eq : (base.hom ≫ (G.overPlace p).choose.expMap v).left = section₀.left :=
        congrArg CommaMorphism.left actual
      simpa only [Over.comp_left,show base.hom.left = 𝟙 _ from rfl,Category.id_comp] using eq
    rw [funext coordy]
    simp only [sec]
    simp only [Over.comp_left] at root
    exact root
  · obtain ⟨Z,hZ,u,g,xz,zx,frame,cc,rosati,values⟩ := J.orderChart_rosatiTorsion p Y hY
    have hac : ∀ i : Fin 3 × P.Φ s, ‖((if i.1 = 0 then a i.2 else if i.1 = 1 then c i.2 else 0 : V) : ℂ_[p])‖ < 1 := by
      intro i
      split_ifs
      · exact ha _
      · exact hc _
      · simp
    have nontriv := (values w v wp vp a c ha hc hac pw pv).trans_ne (padicPlace_ne_one phase)
    have normθ : constantCoeff θ = 1 := (congrArg constantCoeff frame).symm.trans cc
    intro P' Vu poin
    rw [normθ, inv_one, map_one, one_mul] at poin
    let Sp (i : P.Φ s) := (formalOrderPullback hY V (p : 𝓞 (P.E s)) (MvPowerSeries.X i)).map V.subtype
    have sp (i) : constantCoeff (Sp i) = 0 := by
      change constantCoeff ((formalOrderPullback hY V (p : 𝓞 (P.E s)) (MvPowerSeries.X i)).map V.subtype) = 0
      rw [constantCoeff_map,formalOrderPullback_center,map_zero]
    have dil (i) : (Sp i).subst Xe = (Xe i).rescale (fun _ ↦ (p : ℂ_[p])) := by
      have law := J.orderChart_dilates_modelX p Y hY (p : 𝓞 (P.E s)) i
      have weight : (fun j : P.Φ s ↦ ιₚ (Φ j ((p : 𝓞 (P.E s)) : P.E s))) =
          fun _ : P.Φ s ↦ (p : ℂ_[p]) := by
        funext j
        simp
      rw [weight] at law
      exact law
    have result := eval_ne_swap_of_rosati_unit poin normθ
      (fun i ↦ (constantCoeff_map ..).trans (J.model.hX₀ i ▸ map_zero _)) ⟨Z,hZ,xz,zx⟩ sp dil Z hZ zx
      u frame g.val rosati hac nontriv
    rwa [funext ax,funext cy] at result

end ERH.JointStageRealization

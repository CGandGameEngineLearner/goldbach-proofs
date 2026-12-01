import Lib.GroupScheme.Tate.FormalInverse
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.ExponentialScalarParameters
import New.Derivatives.Vacuum.IntegralCMStageTaylorCoefficients

/-! # The full CM order in the fixed theta coordinates of the joint stage -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField
open New New.Space New.Variety New.MarkedFrame New.PointFn New.Raynaud MvPowerSeries
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory

namespace ERH.JointStageRealization

attribute [local instance] geometricChartAlgebra

/-- The fixed étale coordinates of the joint stage lift to an integral formal scalar chart
at the chosen place. -/
theorem exists_originScalarChart {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    ∃ Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A, IsFormalScalarChart (O := 𝓞 (P.E s)) z Y := by
  intro G
  let := G.action
  intro R b A π z
  have et : IsEtaleChart A.hom (π.left ⁻¹ᵁ J.originOpen) z :=
    StageModelFromPrincipal.isEtaleChart_pullback b (Equiv.refl (P.Φ s)) J.originCoords_isEtale
  apply exists_formalScalarChart_of_etale et
  apply landsIn_preimage.mpr
  let u := (specOver R R).hom
  have eq : (0 : specOver R R ⟶ A).left ≫ π.left = (0 : Over.mk (u ≫ b) ⟶ G.principal.group).left :=
    congrArg CommaMorphism.left ((isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) b).push_zero
      (u := u) rfl)
  rw [eq, ← comp_zero (toUnit (Over.mk (u ≫ b)))]
  exact J.origin_landsIn.comp _

private theorem centered_alongLine {I : Type} [Fintype I] {X : Scheme} {U : X.Opens}
    (s : Γ(X,U)) (e : (I → ℂ) → (Spec (of ℂ) ⟶ X)) (hol : HolomorphicAt e 0)
    (land : LandsIn (e 0) U) {x : Spec (of (MvPowerSeries I ℂ)) ⟶ X}
    (hx : IsTaylorPoint e x) (v : I → ℂ) :
    alongLine v (ofSection s _ x - C (constantCoeff (ofSection s _ x))) =
      taylorAtZero (fun c : ℂ ↦ ofSection s _ (e (c • v)) - ofSection s _ (e 0)) := by
  let f (c : ℂ) := ofSection s _ (e (c • v))
  let c₀ := ofSection s _ (e 0)
  have constant : constantCoeff (ofSection s _ x) = c₀ := by
    rw [← constantCoeff_alongLine 0, (hx land).2 _ (isRegularOn_ofSection s), constantCoeff_taylorAtZero]
    simp [c₀]
  have hf : AnalyticAt ℂ f 0 :=
    (hol (isRegularOn_ofSection s) land).2.comp_of_eq
      ((analyticAt_id (𝕜 := ℂ) (z := 0)).smul analyticAt_const) (zero_smul ℂ v)
  rw [map_sub,alongLine_C,constant,(hx land).2 _ (isRegularOn_ofSection s)]
  change taylorAtZero f - PowerSeries.C c₀ = taylorAtZero (fun c ↦ f c - c₀)
  rw [sub_eq_add_neg, ← map_neg, ← taylorAtZero_const,
    ← taylorAtZero_add hf (analyticAt_const (v := -c₀))]
  rfl

/-- Evaluation of the integral formal point on the complex Taylor point is substitution
of the actual model coordinates. Its CM endomorphisms act on them by marked dilation. -/
theorem orderChart_taylorReading {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    let Xe := fun j ↦ (J.model.X j).map (ιₚ.comp J.model.K.val.toRingHom)
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A)
      (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      (∃ (q : Spec (of (MvPowerSeries (P.Φ s) ℂ)) ⟶ G.principal.group.left)
        (ψ : MvPowerSeries (P.Φ s) R →ₐ[R] MvPowerSeries (P.Φ s) ℂ),
        IsTaylorPoint (fun w ↦ J.chartStage.chart.point (fun j ↦ J.model.s_upper j.1 * w j.1)) q ∧
        specMap ψ.toRingHom ≫ Y.left ≫ π.left = q ∧
        ∀ g, ψ g = (g.map (algebraMap R ℂ)).subst (fun l ↦ (J.model.X l).map J.model.K.val.toRingHom)) ∧
      ∀ (a : 𝓞 (P.E s)) (i : P.Φ s), let S := ((formalOrderPullback hY V a) (MvPowerSeries.X i)).map V.subtype
      S.subst Xe = (Xe i).rescale (fun l ↦ ιₚ (Φ l (a : P.E s))) := by
  intro G
  let := G.action
  intro R V b A π z Xe Y hY
  obtain ⟨T,_,proj,cm,_⟩ := G.overPlace p
  let Q : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ J.model.s_upper j.1 • ContinuousLinearMap.proj j.1
  let e : (P.Φ s → ℂ) →+ (specOver R ℂ ⟶ A) :=
    { toFun := fun v ↦ toUnit (specOver R ℂ) ≫ T.expMap (Q v)
      map_zero' := by rw [Q.map_zero,T.expMap.map_zero,comp_zero]
      map_add' := fun v w ↦ by rw [Q.map_add,T.expMap.map_add,comp_add] }
  have hol : HolomorphicAt (fun v ↦ (e v).left) 0 :=
    (show HolomorphicAt (atGeneric T.expMap) (Q 0) by simpa using T.holomorphicAt 0).comp (Q.analyticAt 0)
  have projected (v) : (e v).left ≫ π.left = J.chartStage.chart.point (Q v) := proj (Q v)
  have land : LandsIn (e 0).left (π.left ⁻¹ᵁ J.originOpen) := by
    apply landsIn_preimage.mpr
    rw [projected, Q.map_zero]
    change LandsIn ((markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation 0).left) _
    rw [map_zero, ← comp_zero (toUnit (Over.mk (complexBase J.chartField.val.toRingHom)))]
    exact J.origin_landsIn.comp _
  obtain ⟨x,hx⟩ := exists_isTaylorPoint _ hol
  have sectionAt (l : P.Φ s) (v : P.Φ s → ℂ) :
      ofSection (z l) _ (e v).left =
        ofSection (J.originCoords l) _ (J.chartStage.chart.point (Q v)) :=
    (ofSection_pull (p := π) (J.originCoords l) _ (e v).left).trans
      (congrArg (ofSection (J.originCoords l) _) (projected v))
  let Z (l : P.Φ s) := ofSection (z l) _ x - C (constantCoeff (ofSection (z l) _ x))
  have reads (l : P.Φ s) : Z l = (J.model.X l).map J.model.K.val.toRingHom := by
    apply eq_of_forall_alongLine
    intro v
    refine (centered_alongLine (z l) _ hol land hx v).trans ((?_ : _ = _).trans (J.X_reads l v).symm)
    apply congrArg taylorAtZero
    funext c
    rw [sectionAt,sectionAt,Q.map_zero]
    rfl
  have et : IsEtaleChart A.hom (π.left ⁻¹ᵁ J.originOpen) z :=
    StageModelFromPrincipal.isEtaleChart_pullback b (Equiv.refl (P.Φ s)) J.originCoords_isEtale
  constructor
  · let X₀ : specOver R (MvPowerSeries (P.Φ s) ℂ) ⟶ A := Over.homMk x (by
      rw [hx.comp_eq_of_forall (f := A.hom) (b := specMap (algebraMap R ℂ)) (fun v ↦ (e v).w),
        ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R ℂ _).symm))
    have origin : specOver.map ((seriesOrigin (ι := P.Φ s) (R := ℂ)).restrictScalars R) ≫ X₀ = 0 :=
      Over.OverMorphism.ext (hx.constantCoeff_comp.trans (congrArg CommaMorphism.left (map_zero e)))
    obtain ⟨ψ,point,value⟩ := hY.exists_evaluation et X₀ (hx land).1 origin
    refine ⟨x ≫ π.left, ψ, ?_, ?_, ?_⟩
    · change IsTaylorPoint (fun v ↦ J.chartStage.chart.point (Q v)) _
      rw [← funext projected]
      exact hx.comp_hom π.left
    · have eq : specMap ψ.toRingHom ≫ Y.left = x := congrArg CommaMorphism.left point
      rw [← Category.assoc, eq]
    · intro g
      have eq : ψ g = (g.map (algebraMap R ℂ)).subst Z := value g
      exact eq.trans (congrArg (fun z' ↦ (g.map (algebraMap R ℂ)).subst z') (funext reads))
  intro a i S
  let α (l : P.Φ s) := Φ l (a : P.E s)
  have act (v) : e (α * v) = a • e v := by
    have eq : Q (α * v) = cmActionFock (P.E s) Unit a (Q v) := by
      ext j
      change J.model.s_upper j.1 * (α j.1 * v j.1) = α j.1 * (J.model.s_upper j.1 * v j.1)
      ring
    change toUnit _ ≫ T.expMap _ = a • (toUnit _ ≫ T.expMap _)
    rw [eq, cm, ModuleObj.comp_smul]
  have law := scalar_parameters_at_taylor_of_action hY et e land hx a α act i
  change (Z i).rescale α = ((parameterValue z (a • Y) i).map (algebraMap R ℂ)).subst Z at law
  have zero (l : P.Φ s) : constantCoeff (Z l) = 0 := by simp [Z]
  have cp := congrArg (MvPowerSeries.map (ιₚ (p := p))) law
  rw [map_rescale,map_subst (hasSubst_of_constantCoeff_zero zero),map_map] at cp
  have mapped (l : P.Φ s) : (Z l).map ιₚ = Xe l := by rw [reads, map_map]
  have emb : V.subtype.comp (algebraMap (embValRing (p := p)) V) = (ιₚ (p := p)).comp (algebraMap R ℂ) :=
    RingHom.ext fun _ ↦ rfl
  dsimp only [S]
  rw [formalOrderPullback_X,map_map,emb]
  simpa only [Function.comp_def,mapped] using cp.symm

/-- Every integral CM scalar acts by its marked diagonal dilation in the exact
series of the receiver's theta model. The formula holds for every formal scalar
chart lifting the fixed origin coordinates, hence also for the detector's chart. -/
theorem orderChart_dilates_modelX {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    let Xe := fun j ↦ (J.model.X j).map (ιₚ.comp J.model.K.val.toRingHom)
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A)
      (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) (a : 𝓞 (P.E s)) (i : P.Φ s),
      let S := ((formalOrderPullback hY V a) (MvPowerSeries.X i)).map V.subtype
      S.subst Xe = (Xe i).rescale (fun l ↦ ιₚ (Φ l (a : P.E s))) := by
  intro G
  let := G.action
  intro R V b A π z Xe Y hY
  exact (J.orderChart_taylorReading p Y hY).2

/-- The inverse model parameters carry the complex Taylor point to the coefficient
extension of the integral formal point used by the Rosati comparison. -/
theorem orderChart_inverse_matches {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    let Xe := fun j ↦ (J.model.X j).map (ιₚ.comp J.model.K.val.toRingHom)
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A)
      (_ : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      ∃ (q : Spec (of (MvPowerSeries (P.Φ s) ℂ)) ⟶ G.principal.group.left)
        (Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0),
        IsTaylorPoint (fun w ↦ J.chartStage.chart.point (fun j ↦ J.model.s_upper j.1 * w j.1)) q ∧
        (∀ i, (Xe i).subst Z = MvPowerSeries.X i) ∧ (∀ i, (Z i).subst Xe = MvPowerSeries.X i) ∧
        specMap ((substAlgHom (hasSubst_of_constantCoeff_zero hZ)).toRingHom.comp (MvPowerSeries.map ιₚ)) ≫ q =
          specMap seriesToCp ≫ specMap (MvPowerSeries.map (algebraMap R V)) ≫ Y.left ≫ π.left := by
  intro G
  let := G.action
  intro R V b A π z Xe Y hY
  obtain ⟨q,ψ,taylor,point,reads⟩ := (J.orderChart_taylorReading p Y hY).1
  let Xc := fun l ↦ (J.model.X l).map J.model.K.val.toRingHom
  have xc₀ (l) : constantCoeff (Xc l) = 0 := by simp [Xc, J.model.hX₀]
  have xe₀ (l) : constantCoeff (Xe l) = 0 := by simp [Xe, J.model.hX₀]
  have hJ : IsUnit (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (Xe i)).det := by
    have h := J.model.hX_lin.map (ιₚ.comp J.model.K.val.toRingHom)
    rw [RingHom.map_det] at h
    convert h using 2
    ext i j
    simp [Xe,coeff_map]
  obtain ⟨Z,hZ,_,right,left⟩ := Tate.FormalInverse.exists_inverse xe₀
    (Matrix.mul_nonsing_inv _ hJ) (Matrix.nonsing_inv_mul _ hJ)
  refine ⟨q,Z,hZ,taylor,right,left,?_⟩
  let L := (substAlgHom (hasSubst_of_constantCoeff_zero hZ)).toRingHom.comp (MvPowerSeries.map ιₚ)
  have mapped (l) : (Xc l).map ιₚ = Xe l := map_map _ _ _
  have back : L.comp ψ.toRingHom =
      (seriesToCp (p := p)).comp (MvPowerSeries.map (algebraMap R V)) := by
    apply RingHom.ext
    intro g
    change (substAlgHom (hasSubst_of_constantCoeff_zero hZ)) ((ψ g).map ιₚ) = _
    rw [substAlgHom_apply,reads,map_subst (hasSubst_of_constantCoeff_zero xc₀)]
    simp only [mapped]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero xe₀) (hasSubst_of_constantCoeff_zero hZ),
      show (fun l ↦ (Xe l).subst Z) = MvPowerSeries.X from funext right, subst_self]
    change ((g.map (algebraMap R ℂ)).map ιₚ) = (g.map (algebraMap R V)).map V.subtype
    rw [map_map,map_map]
    rfl
  rw [← point]
  change specMap L ≫ specMap ψ.toRingHom ≫ _ = _
  rw [← Category.assoc,← Spec.map_comp,← Category.assoc (specMap seriesToCp),← Spec.map_comp]
  exact congrArg (· ≫ Y.left ≫ π.left) (congrArg Spec.map (CommRingCat.hom_ext back))

end ERH.JointStageRealization

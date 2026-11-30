import Lib.GroupScheme.Cubical.IntegralFrame
import Lib.GroupScheme.Tate.LogDerivativeUnitOfCube
import New.Derivatives.Divisibility.AuxPrimeCanonicalBlocks
import New.Derivatives.Sharpness.JointStageScalarChart

/-! # The order-adjoint frame on the square of the fixed joint chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MvPowerSeries
open CategoryTheory.CartesianMonoidalCategory
open New New.Space New.Variety New.Raynaud New.MarkedFrame
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory

namespace ERH.JointStageRealization

attribute [local instance] geometricChartAlgebra

private theorem taylorPoint_rename {I D : Type} [Fintype I] [Fintype D] {S : Scheme.{0}}
    {e : (I → ℂ) → (Spec (of ℂ) ⟶ S)} {q : Spec (of (MvPowerSeries I ℂ)) ⟶ S}
    (hq : IsTaylorPoint e q) (d : I → D) :
    IsTaylorPoint (fun v : D → ℂ ↦ e (v ∘ d)) (specMap (rename (R := ℂ) d).toRingHom ≫ q) := by
  intro U hu
  obtain ⟨land,read⟩ := hq hu
  refine ⟨land.comp _, fun g hg v ↦ ?_⟩
  rw [hg (ofHom (rename (R := ℂ) d).toRingHom) q land]
  refine Eq.trans ?_ (read g hg (v ∘ d))
  change alongLine v (rename d (g _ q)) = alongLine (v ∘ d) (g _ q)
  have hv : HasSubst (fun j : D ↦ linearSeries fun _ : Unit ↦ v j) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
  rw [alongLine_eq_subst,alongLine_eq_subst, Cubical.subst_rename d hv]
  rfl

/-- The substitution acting separately on the two arguments of the Poincaré series. -/
def pairParameters {I R : Type} [CommRing R] [Finite I] (a b : I → MvPowerSeries I R) :
    I ⊕ I → MvPowerSeries (I ⊕ I) R :=
  Sum.elim (fun i ↦ rename Sum.inl (a i)) (fun i ↦ rename Sum.inr (b i))

private theorem blocks_center {I R : Type} [CommRing R] [Finite I] {a b : I → MvPowerSeries I R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    ∀ t, constantCoeff (pairParameters a b t) = 0 := by
  rintro (i | i)
  · exact (constantCoeff_rename _ _).trans (ha _)
  · exact (constantCoeff_rename _ _).trans (hb _)

private theorem squareParameters_hasSubst {I R : Type} [CommRing R] [Finite I]
    {X : I → MvPowerSeries I R} (hX : ∀ i, constantCoeff (X i) = 0) :
    HasSubst (pairParameters X X) := hasSubst_of_constantCoeff_zero (blocks_center hX hX)

private theorem squareParameters_comp_rename {I R : Type} [CommRing R] [Finite I]
    {X : I → MvPowerSeries I ℂ} (hX : ∀ i, constantCoeff (X i) = 0)
    (ρ : R →+* ℂ) (ψ : MvPowerSeries I R →+* MvPowerSeries I ℂ)
    (value : ∀ g, ψ g = (g.map ρ).subst X)
    (d : I → I ⊕ I) (hd : ∀ i, pairParameters X X (d i) = rename d (X i)) :
    ((substAlgHom (squareParameters_hasSubst hX)).toRingHom.comp (MvPowerSeries.map ρ)).comp
      (rename (R := R) d).toRingHom = (rename (R := ℂ) d).toRingHom.comp ψ := by
  apply RingHom.ext
  intro g
  change (substAlgHom (squareParameters_hasSubst hX)) ((rename d g).map ρ) = rename d (ψ g)
  rw [substAlgHom_apply,← rename_map,value,Cubical.subst_rename d (squareParameters_hasSubst hX),
    Cubical.rename_subst d (hasSubst_of_constantCoeff_zero hX)]
  exact congrArg (fun t ↦ (g.map ρ).subst t) (funext hd)

/-- On the square of the fixed integral formal chart, substituting the actual complex
theta coordinates gives the Taylor point of the two independent exponential families. -/
theorem orderChart_squareTaylor {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let M := G.principal.model G.parallelogram
    let R := embValRing (p := p)
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (_ : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let I := P.Φ s
      let B := specOver R (MvPowerSeries (I ⊕ I) R)
      let pt (d : I → I ⊕ I) : Over.mk (B.hom ≫ b) ⟶ M.group :=
        pushPoint π rfl (specOver.map (rename (R := R) d) ≫ Y)
      let T := lift (pt Sum.inl) (pt Sum.inr)
      let Xc := fun l ↦ (J.model.X l).map J.model.K.val.toRingHom
      let hX : ∀ l, constantCoeff (Xc l) = 0 := fun l ↦ by simp [Xc, J.model.hX₀]
      let ψ₂ := (substAlgHom (squareParameters_hasSubst hX)).toRingHom.comp (MvPowerSeries.map (algebraMap R ℂ))
      let w (d : I → I ⊕ I) (v : I ⊕ I → ℂ) (j : I × Unit) := J.model.s_upper j.1 * v (d j.1)
      IsTaylorPoint (fun v ↦ (lift (G.chart.expMap (w Sum.inl v)) (G.chart.expMap (w Sum.inr v))).left)
        (specMap ψ₂ ≫ T.left) := by
  intro G
  let := G.action
  intro M R b A π z Y hY I B pt T Xc hX ψ₂ w
  obtain ⟨q,ψ,taylor,point,value⟩ := (J.orderChart_taylorReading p Y hY).1
  let e (v : I ⊕ I → ℂ) := (lift (G.chart.expMap (w Sum.inl v)) (G.chart.expMap (w Sum.inr v))).left
  have hol (d : I → I ⊕ I) : HolomorphicAt (fun v ↦ (G.chart.expMap (w d v)).left) 0 := by
    let L : (I ⊕ I → ℂ) →L[ℂ] (I × Unit → ℂ) :=
      ContinuousLinearMap.pi fun j ↦ J.model.s_upper j.1 • ContinuousLinearMap.proj (d j.1)
    exact (G.chart.holomorphic (L 0)).comp (L.analyticAt 0)
  obtain ⟨Q,hQ⟩ := exists_isTaylorPoint e ((hol Sum.inl).pair_over_spec (hol Sum.inr))
  suffices matchPoint : specMap ψ₂ ≫ T.left = Q by rwa [matchPoint]
  have cmp (d : I → I ⊕ I) (hd : ∀ i, pairParameters Xc Xc (d i) = rename d (Xc i)) :
      specMap ψ₂ ≫ (pt d).left = specMap (rename (R := ℂ) d).toRingHom ≫ q := by
    rw [← point]
    change specMap ψ₂ ≫ (specMap (rename (R := R) d).toRingHom ≫ Y.left) ≫ π.left = _
    simp only [Category.assoc]
    rw [← Category.assoc,← Category.assoc (specMap (rename (R := ℂ) d).toRingHom),← Spec.map_comp,← Spec.map_comp]
    exact congrArg (fun φ ↦ specMap φ ≫ Y.left ≫ π.left)
      (squareParameters_comp_rename hX (algebraMap R ℂ) ψ.toRingHom value d hd)
  have same (d : I → I ⊕ I) (pr : M.group ⊗ M.group ⟶ M.group)
      (hd : ∀ i, pairParameters Xc Xc (d i) = rename d (Xc i))
      (formal : T ≫ pr = pt d)
      (analytic : ∀ v, e v ≫ pr.left = G.chart.point (w d v)) :
      (specMap ψ₂ ≫ T.left) ≫ pr.left = Q ≫ pr.left := by
    rw [Category.assoc,← Over.comp_left,formal,cmp d hd]
    apply (taylorPoint_rename taylor d).unique
    change IsTaylorPoint (fun v ↦ G.chart.point (w d v)) _
    exact (funext analytic) ▸ hQ.comp_hom pr.left
  apply Limits.pullback.hom_ext
  · exact same Sum.inl (fst M.group M.group) (fun _ ↦ rfl) (lift_fst ..)
      (fun v ↦ congrArg Over.Hom.left (lift_fst ..))
  · exact same Sum.inr (snd M.group M.group) (fun _ ↦ rfl) (lift_snd ..)
      (fun v ↦ congrArg Over.Hom.left (lift_snd ..))

private theorem lands_adjoint_zero {D : Scheme.{0}} (M : CubicalFibreModel D)
    {O : Type} [Ring O] [Star O] [ModuleObj O M.group] (a : O) (B : Over D)
    (i : M.chart) (hi : LandsIn (0 : B ⟶ M.group).left (M.line.opens i)) :
    LandsIn (0 : B ⟶ M.group ⊗ M.group).left ((adjointLine M a).opens (diagonalAdjIndex i)) := by
  have h₁ : (0 : B ⟶ M.group ⊗ M.group) ≫ fst M.group M.group = 0 := AddMonObj.zero_comp _
  have h₂ : (0 : B ⟶ M.group ⊗ M.group) ≫ snd M.group M.group = 0 := AddMonObj.zero_comp _
  simpa only [adjointLine, pairingLine, diagonalAdjIndex, New.LineBundle.mul_opens,
    New.LineBundle.inv_opens, New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage,
    ← Over.comp_left, comp_add, ModuleObj.comp_smul, comp_zero, h₁, h₂, smul_zero,
    add_zero, and_self] using hi

/-- Read the integral adjoint line on the two independent copies of the given origin
chart. The same frame compares the two ordered analytic pairing values. The adjoint
acts on the first slot and the original order element acts on the second slot. -/
theorem orderChart_adjointFrame {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (a : 𝓞 (P.E s)) :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let M := G.principal.model G.parallelogram
    letI : ModuleObj (𝓞 (P.E s)) M.group := G.action
    let R := embValRing (p := p)
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (_ : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let I := P.Φ s
      let B := specOver R (MvPowerSeries (I ⊕ I) R)
      let pt (e : I → I ⊕ I) : Over.mk (B.hom ≫ b) ⟶ M.group :=
        pushPoint π rfl (specOver.map (rename (R := R) e) ≫ Y)
      let T := lift (pt Sum.inl) (pt Sum.inr)
      let L := adjointLine (O := 𝓞 (P.E s)) M (star a)
      let i := J.originChartIdx
      let j := diagonalAdjIndex i
      ∃ f, L.IsFrame f ∧ LandsIn T.left (L.opens j) ∧
        (∃ W : (MvPowerSeries (I ⊕ I) R)ˣ, constantCoeff W.val = 1 ∧
          W.val * f j _ T.left = C (constantCoeff (f j _ T.left))) ∧
        ∀ (u v : I × Unit → ℂ), LandsIn (lift (G.chart.expMap u) (G.chart.expMap v)).left (L.opens j) →
          let θ w := G.chart.basis w i
          let Bθ (w t : I × Unit → ℂ) := (θ (w + t) * θ 0) * (θ w * θ t)⁻¹
          Bθ u (cmActionFock (P.E s) Unit a v) * (Bθ (cmActionFock (P.E s) Unit (star a) u) v)⁻¹ *
            f j _ (lift (G.chart.expMap u) (G.chart.expMap v)).left =
              f j _ (lift (G.chart.expMap 0) (G.chart.expMap 0)).left := by
  intro G
  let := G.action
  intro M
  let _ : ModuleObj (𝓞 (P.E s)) M.group := G.action
  intro R b A π z Y hY I B pt T L i j
  obtain ⟨f,frame,_,ratio⟩ := G.chart.exists_adjointLine_const_frame (P := P) G.cm_marked (star a)
    (G.rosati P s (star a) (fst M.group M.group) (snd M.group M.group))
  let β := (specOver R R).hom ≫ b
  let origin : Over.mk β ⟶ M.group := pushPoint π rfl (0 : specOver R R ⟶ A)
  have origin_zero : origin = 0 :=
    (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) b).push_zero rfl
  let h := specOver.map (seriesOrigin (ι := I ⊕ I) (R := R))
  let c : Over.mk β ⟶ Over.mk (B.hom ≫ b) := Over.homMk h.left (by
    change h.left ≫ B.hom ≫ b = _
    rw [← Category.assoc, Over.w h]
    rfl)
  have component (e : I → I ⊕ I) : c ≫ pt e = 0 := by
    have red : (seriesOrigin (ι := I ⊕ I) (R := R)).comp (rename (R := R) e) = seriesOrigin := by
      ext1 F
      exact constantCoeff_rename e F
    rw [← origin_zero]
    apply Over.OverMorphism.ext
    change (h ≫ (specOver.map (rename (R := R) e) ≫ Y)).left ≫ π.left = _
    rw [← Category.assoc, specOver.map_comp, red, hY.2.1]
    rfl
  have zero : c ≫ T = 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [T, component, AddMonObj.zero_comp]
    · simp [T, component, AddMonObj.zero_comp]
  have lands : LandsIn T.left (L.opens j) := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    change LandsIn (c ≫ T).left (L.opens j)
    rw [zero]
    apply lands_adjoint_zero M (star a) (Over.mk β) i
    rw [← comp_zero (toUnit (Over.mk β))]
    exact (J.origin_landsIn.mono J.originOpen_le_line).comp (toUnit (Over.mk β)).left
  have atZero : LandsIn (G.chart.point 0) (M.line.opens i) := by
    rw [SignedCharts.point_zero]
    exact (J.origin_landsIn.mono J.originOpen_le_line).comp _
  let u := (frame.2 j _ _ lands).unit
  let c₀ := Units.map (constantCoeff (σ := I ⊕ I) (R := R)).toMonoidHom u
  let W := Units.map (MvPowerSeries.C (σ := I ⊕ I)).toMonoidHom c₀ / u
  refine ⟨f,frame,lands,⟨W,?_,?_⟩,fun w v huv ↦ ?_⟩
  · change constantCoeff (C c₀.val * u⁻¹.val) = 1
    rw [map_mul, constantCoeff_C]
    exact congrArg Units.val (mul_inv_cancel c₀)
  · exact congrArg Units.val (div_mul_cancel (Units.map MvPowerSeries.C.toMonoidHom c₀) u)
  · dsimp only
    have hstar : cmActionFock (P.E s) Unit (star (star a)) v = cmActionFock (P.E s) Unit a v :=
      congrArg (fun t ↦ cmActionFock (P.E s) Unit t v) (star_star a)
    rw [← hstar]
    exact ratio i w v huv atZero

open Filter Topology

private theorem reads_normalized_inverse {I : Type} [Fintype I] {B W : MvPowerSeries I ℂ}
    {f : (I → ℂ) → ℂ} (reads : ReadsTaylor B f) (unit : IsUnit B)
    (relation : W * B = C (constantCoeff B)) :
    ReadsTaylor W (fun v ↦ f 0 / f v) := by
  have c₀ : constantCoeff B = f 0 := by
    have hc := congrArg PowerSeries.constantCoeff (reads 0).2
    change PowerSeries.constantCoeff (alongLine 0 B) = _ at hc
    rwa [constantCoeff_alongLine, constantCoeff_taylorAtZero, zero_smul] at hc
  have nz : f 0 ≠ 0 := c₀ ▸ (unit.map constantCoeff).ne_zero
  intro v
  let g (c : ℂ) := f (c • v)
  have g0 : g 0 = f 0 := by simp [g]
  have analytic : AnalyticAt ℂ g 0 := (reads v).1
  have ng : g 0 ≠ 0 := g0 ▸ nz
  have ha : AnalyticAt ℂ (fun c ↦ f 0 / g c) 0 := analyticAt_const.div analytic ng
  refine ⟨ha, ?_⟩
  change alongLine v W = taylorAtZero (fun c ↦ f 0 / g c)
  apply (unit.map (alongLine v)).mul_left_inj.mp
  rw [← map_mul,relation,alongLine_C,c₀,← taylorAtZero_const]
  have line : alongLine v B = taylorAtZero g := (reads v).2
  rw [line,← taylorAtZero_mul ha analytic]
  apply taylorAtZero_eq_of_germ
  exact (analytic.continuousAt.eventually_ne ng).mono fun c hc ↦ (div_mul_cancel₀ _ hc).symm

/-- The integral normalized adjoint unit reads the two signed pairing values after
substitution of the literal coordinates of the joint model, for every integral CM scalar. -/
theorem orderChart_adjointUnit_reads {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (a : 𝓞 (P.E s)) :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (_ : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let I := P.Φ s
      let Xc := fun l ↦ (J.model.X l).map J.model.K.val.toRingHom
      let hX : ∀ l, constantCoeff (Xc l) = 0 := fun l ↦ by simp [Xc, J.model.hX₀]
      let ψ₂ := (substAlgHom (squareParameters_hasSubst hX)).toRingHom.comp (MvPowerSeries.map (algebraMap R ℂ))
      let w (d : I → I ⊕ I) (v : I ⊕ I → ℂ) (j : I × Unit) := J.model.s_upper j.1 * v (d j.1)
      let θ (v : I × Unit → ℂ) := G.chart.basis v J.originChartIdx
      let pair (x y : I × Unit → ℂ) := θ (x+y) * θ 0 * (θ x * θ y)⁻¹
      ∃ W : (MvPowerSeries (I ⊕ I) R)ˣ, constantCoeff W.val = 1 ∧
        ReadsTaylor (ψ₂ W.val) (fun v ↦
          pair (w Sum.inl v) (cmActionFock (P.E s) Unit a (w Sum.inr v)) *
            (pair (cmActionFock (P.E s) Unit (star a) (w Sum.inl v)) (w Sum.inr v))⁻¹) := by
  intro G
  let := G.action
  intro R b A π z Y hY I Xc hX ψ₂ w θ pair
  let M := G.principal.model G.parallelogram
  let _ : ModuleObj (𝓞 (P.E s)) M.group := G.action
  let B := specOver R (MvPowerSeries (I ⊕ I) R)
  let pt (d : I → I ⊕ I) : Over.mk (B.hom ≫ b) ⟶ M.group :=
    pushPoint π rfl (specOver.map (rename (R := R) d) ≫ Y)
  let T := lift (pt Sum.inl) (pt Sum.inr)
  let e (v : I ⊕ I → ℂ) := (lift (G.chart.expMap (w Sum.inl v)) (G.chart.expMap (w Sum.inr v))).left
  let L := adjointLine (O := 𝓞 (P.E s)) M (star a)
  let j := diagonalAdjIndex J.originChartIdx
  obtain ⟨f,frame,land,⟨W,cc,law⟩,value⟩ := J.orderChart_adjointFrame p a Y hY
  refine ⟨W,cc,?_⟩
  have zero (d : I → I ⊕ I) : w d 0 = 0 := by ext q; exact mul_zero _
  have e0 : e 0 = (lift (G.chart.expMap 0) (G.chart.expMap 0)).left := by simp only [e,zero]
  have at0 : LandsIn (e 0) (L.opens j) := by
    rw [e0, G.chart.expMap.map_zero]
    have zl : (lift (0 : Over.mk (complexBase J.chartField.val.toRingHom) ⟶ M.group) (0 : _ ⟶ M.group)) = 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (lift_fst ..).trans (AddMonObj.zero_comp _).symm
      · exact (lift_snd ..).trans (AddMonObj.zero_comp _).symm
    rw [zl]
    apply lands_adjoint_zero
    rw [← comp_zero (toUnit (Over.mk (complexBase J.chartField.val.toRingHom)))]
    exact (J.origin_landsIn.mono J.originOpen_le_line).comp _
  have hol : HolomorphicAt e 0 := by
    have single (d : I → I ⊕ I) : HolomorphicAt (fun v ↦ (G.chart.expMap (w d v)).left) 0 := by
      let F : (I ⊕ I → ℂ) →L[ℂ] (I × Unit → ℂ) :=
        ContinuousLinearMap.pi fun t ↦ J.model.s_upper t.1 • ContinuousLinearMap.proj (d t.1)
      exact (G.chart.holomorphic (F 0)).comp (F.analyticAt 0)
    exact (single Sum.inl).pair_over_spec (single Sum.inr)
  let F := f j _ T.left
  have reading : IsTaylorPoint e (specMap ψ₂ ≫ T.left) := J.orderChart_squareTaylor p Y hY
  have reg := frame.1.1 j
  have mapF : ψ₂ F = f j _ (specMap ψ₂ ≫ T.left) := (reg (ofHom ψ₂) T.left land).symm
  have rf : ReadsTaylor (ψ₂ F) (fun v ↦ f j _ (e v)) := by
    intro v
    refine ⟨(hol reg at0).2.comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v), ?_⟩
    rw [mapF]
    exact (reading at0).2 _ reg v
  have right : ψ₂ (C (constantCoeff F)) = C (constantCoeff (ψ₂ F)) := by
    change (substAlgHom (squareParameters_hasSubst hX)) (MvPowerSeries.map (algebraMap R ℂ) (C (constantCoeff F))) =
      C (constantCoeff ((substAlgHom (squareParameters_hasSubst hX)) (F.map (algebraMap R ℂ))))
    rw [map_C,substAlgHom_apply,subst_C,substAlgHom_apply]
    rw [Cubical.constantCoeff_subst_of_zero (blocks_center hX hX),constantCoeff_map]
  have mapped : ψ₂ W.val * ψ₂ F = C (constantCoeff (ψ₂ F)) := by
    rw [← map_mul, show W.val * F = _ from law,right]
  have rW := reads_normalized_inverse rf ((frame.2 j _ T.left land).map ψ₂) mapped
  have near := (hol reg at0).1
  intro v
  have path : ∀ᶠ c : ℂ in 𝓝 0, LandsIn (e (c • v)) (L.opens j) :=
    (tendsto_id.zero_smul_const v).eventually near
  have eq : (fun c : ℂ ↦ f j _ (e 0) / f j _ (e (c • v))) =ᶠ[𝓝 0]
      (fun c ↦ pair (w Sum.inl (c • v)) (cmActionFock (P.E s) Unit a (w Sum.inr (c • v))) *
        (pair (cmActionFock (P.E s) Unit (star a) (w Sum.inl (c • v))) (w Sum.inr (c • v)))⁻¹) := by
    filter_upwards [path] with c hc
    apply (div_eq_iff (frame.2 j _ _ hc).ne_zero).mpr
    rw [e0]
    exact (value _ _ hc).symm
  exact ⟨((rW v).1).congr eq, (rW v).2.trans (taylorAtZero_eq_of_germ eq)⟩

section TwoBlocks

variable {I R : Type} [Finite I] [CommRing R]

private theorem blocks_comp {a b u v : I → MvPowerSeries I R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hu : ∀ i, constantCoeff (u i) = 0) (hv : ∀ i, constantCoeff (v i) = 0)
    (F : MvPowerSeries (I ⊕ I) R) :
    (F.subst (pairParameters a b)).subst (pairParameters u v) = F.subst
      (pairParameters (fun i ↦ (a i).subst u) (fun i ↦ (b i).subst v)) := by
  have hs := hasSubst_of_constantCoeff_zero (blocks_center hu hv)
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (blocks_center ha hb)) hs]
  congr 1
  funext i
  cases i with
  | inl j =>
    exact (Cubical.subst_rename Sum.inl hs _).trans
      (Cubical.rename_subst Sum.inl (hasSubst_of_constantCoeff_zero hu) _).symm
  | inr j =>
    exact (Cubical.subst_rename Sum.inr hs _).trans
      (Cubical.rename_subst Sum.inr (hasSubst_of_constantCoeff_zero hv) _).symm

private def weightedAxes (a b : I → R) (i : I) : MvPowerSeries (I ⊕ I) R :=
  a i • X (Sum.inl i) + b i • X (Sum.inr i)

omit [Finite I] in
private theorem weightedAxes_center (a b : I → R) (i : I) : constantCoeff (weightedAxes a b i) = 0 := by
  simp [weightedAxes,constantCoeff_smul]

private def thetaRow (θ : MvPowerSeries I R) (a b : I → R) := θ.subst (weightedAxes a b)

private theorem thetaRow_map {S : Type} [CommRing S] (ρ : R →+* S) (θ : MvPowerSeries I R) (a b : I → R) :
    (thetaRow θ a b).map ρ = thetaRow (θ.map ρ) (ρ ∘ a) (ρ ∘ b) := by
  simp only [thetaRow,map_subst (hasSubst_of_constantCoeff_zero (weightedAxes_center a b))]
  congr 1
  funext i
  simp [weightedAxes,smul_eq_C_mul]

private theorem weighted_poincare {θ : MvPowerSeries I R} {P : MvPowerSeries (I ⊕ I) R}
    {x : I → MvPowerSeries I R} (hx : ∀ i, constantCoeff (x i) = 0)
    (pair : P.subst (pairParameters x x) * (rename Sum.inl θ * rename Sum.inr θ) =
      θ.subst (fun i ↦ X (Sum.inl i) + X (Sum.inr i))) (a b : I → R) :
    P.subst (pairParameters (fun i ↦ rescale a (x i)) (fun i ↦ rescale b (x i))) *
      (thetaRow θ a 0 * thetaRow θ 0 b) = thetaRow θ a b := by
  let ax (c : I → R) (i : I) : MvPowerSeries I R := c i • X i
  have hz (c : I → R) (i) : constantCoeff (ax c i) = 0 := by simp [ax,constantCoeff_smul]
  let Z := pairParameters (ax a) (ax b)
  have hs : HasSubst Z := hasSubst_of_constantCoeff_zero (blocks_center (hz a) (hz b))
  have eL (i) : Z (.inl i) = a i • X (Sum.inl i) := by simp [Z,pairParameters,ax]
  have eR (i) : Z (.inr i) = b i • X (Sum.inr i) := by simp [Z,pairParameters,ax]
  have left : Z ∘ Sum.inl = weightedAxes a 0 := by funext i; simp [eL,weightedAxes]
  have right : Z ∘ Sum.inr = weightedAxes 0 b := by funext i; simp [eR,weightedAxes]
  have plus : HasSubst (fun i : I ↦ (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (I ⊕ I) R)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have eq := congrArg (subst Z) pair
  rw [subst_mul hs,subst_mul hs,blocks_comp hx hx (hz a) (hz b),
    Cubical.subst_rename Sum.inl hs,Cubical.subst_rename Sum.inr hs,left,right,
    subst_comp_subst_apply plus hs] at eq
  have scale (c : I → R) (i : I) : (x i).subst (ax c) = rescale c (x i) := by rw [rescale_eq_subst]; rfl
  simp only [scale,subst_add hs,subst_X hs,eL,eR] at eq
  exact eq

end TwoBlocks

private theorem adjoint_of_weighted_lie {I K : Type} [Finite I] [Field K]
    {θ : MvPowerSeries I K} (hθ : constantCoeff θ = 1) {x z left right : I → MvPowerSeries I K}
    (hx : ∀ i, constantCoeff (x i) = 0) (hz : ∀ i, constantCoeff (z i) = 0)
    (xz : ∀ i, (x i).subst z = X i) (hl : ∀ i, constantCoeff (left i) = 0)
    (hr : ∀ i, constantCoeff (right i) = 0) (a b : I → K)
    (dilL : ∀ i, (left i).subst x = rescale a (x i)) (dilR : ∀ i, (right i).subst x = rescale b (x i))
    (P W : MvPowerSeries (I ⊕ I) K)
    (pair : P.subst (pairParameters x x) * (rename Sum.inl θ * rename Sum.inr θ) =
      θ.subst (fun i ↦ X (Sum.inl i) + X (Sum.inr i)))
    (lie : W.subst (pairParameters x x) * (thetaRow θ a 1 * thetaRow θ 1 0 * thetaRow θ 0 b) =
      thetaRow θ 1 b * thetaRow θ a 0 * thetaRow θ 0 1) :
    W * P.subst (Sum.elim (fun i ↦ rename Sum.inl (left i)) (fun i ↦ X (Sum.inr i))) =
      P.subst (Sum.elim (fun i ↦ X (Sum.inl i)) (fun i ↦ rename Sum.inr (right i))) := by
  have id₂ : pairParameters (X : I → MvPowerSeries I K) X = MvPowerSeries.X := by
    funext i
    cases i <;> simp [pairParameters]
  have hlR : pairParameters left X = Sum.elim (fun i ↦ rename Sum.inl (left i)) (fun i ↦ X (Sum.inr i)) := by
    funext i; cases i <;> simp [pairParameters]
  have hrL : pairParameters X right = Sum.elim (fun i ↦ X (Sum.inl i)) (fun i ↦ rename Sum.inr (right i)) := by
    funext i; cases i <;> simp [pairParameters]
  rw [← hlR,← hrL]
  let L := P.subst (pairParameters (fun i ↦ rescale a (x i)) x)
  let R := P.subst (pairParameters x (fun i ↦ rescale b (x i)))
  have pL : L * (thetaRow θ a 0 * thetaRow θ 0 1) = thetaRow θ a 1 := by
    simpa only [rescale_one,RingHom.id_apply,L] using weighted_poincare hx pair a 1
  have pR : R * (thetaRow θ 1 0 * thetaRow θ 0 b) = thetaRow θ 1 b := by
    simpa only [rescale_one,RingHom.id_apply,R] using weighted_poincare hx pair 1 b
  have unitRow (c d : I → K) : thetaRow θ c d ≠ 0 := by
    intro zero
    have cc := Cubical.constantCoeff_subst_of_zero (weightedAxes_center c d) θ
    change constantCoeff (thetaRow θ c d) = constantCoeff θ at cc
    rw [zero,map_zero,hθ] at cc
    exact zero_ne_one cc
  let D := thetaRow θ a 0 * thetaRow θ 0 1
  let E := thetaRow θ 1 0 * thetaRow θ 0 b
  have eq : W.subst (pairParameters x x) * L = R := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (unitRow a 0) (unitRow 0 1))
      (mul_ne_zero (unitRow 1 0) (unitRow 0 b)) : D * E ≠ 0)
    rw [← pL,← pR] at lie
    dsimp only [D,E]
    linear_combination (norm := ring) lie
  have cancel (U V : MvPowerSeries (I ⊕ I) K) (h : U.subst (pairParameters x x) = V.subst (pairParameters x x)) : U = V := by
    have h' := congrArg (subst (pairParameters z z)) h
    simpa only [blocks_comp hx hx hz hz,xz,id₂,subst_self,id_eq] using h'
  apply cancel
  rw [subst_mul (hasSubst_of_constantCoeff_zero (blocks_center hx hx)),
    blocks_comp hl (fun _ ↦ constantCoeff_X ..) hx hx,blocks_comp (fun _ ↦ constantCoeff_X ..) hr hx hx]
  simpa only [dilL,dilR,subst_X (hasSubst_of_constantCoeff_zero hx)] using eq

private def rowValue {I : Type} (a b : I → ℂ) (v : I ⊕ I → ℂ) (i : I) :=
  a i * v (.inl i) + b i * v (.inr i)

private theorem thetaRow_reads {I : Type} [Fintype I] {θ : MvPowerSeries I ℂ} {f : (I → ℂ) → ℂ}
    (hθ : ReadsTaylor θ f) (a b : I → ℂ) :
    ReadsTaylor (thetaRow θ a b) (fun v ↦ f (rowValue a b v)) := by
  intro v
  have linear (c : ℂ) : rowValue a b (c • v) = c • rowValue a b v := by
    funext i
    change a i * (c * v (.inl i)) + b i * (c * v (.inr i)) = c * (a i * v (.inl i) + b i * v (.inr i))
    ring
  simp only [linear]
  refine ⟨(hθ _).1,Eq.trans ?_ (hθ (rowValue a b v)).2⟩
  change alongLine v (thetaRow θ a b) = alongLine (rowValue a b v) θ
  have hs : HasSubst (fun i : I ⊕ I ↦ linearSeries fun _ : Unit ↦ v i) :=
    hasSubst_of_constantCoeff_zero (by simp [linearSeries])
  rw [alongLine_eq_subst,alongLine_eq_subst,thetaRow,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (weightedAxes_center a b)) hs]
  congr 1
  funext i
  simp only [weightedAxes,subst_add hs,subst_smul hs,subst_X hs]
  simp [linearSeries,rowValue,add_smul,smul_smul]

private def pairingValue {I : Type} (f : (I → ℂ) → ℂ) (x y : I → ℂ) :=
  (f (x + y) * f 0) * (f x * f y)⁻¹

private theorem adjoint_lie_of_readings {I : Type} [Fintype I] {θ : MvPowerSeries I ℂ}
    {f : (I → ℂ) → ℂ} (nz : f 0 ≠ 0)
    (hθ : ReadsTaylor θ (fun z ↦ f z / f 0)) (W : MvPowerSeries (I ⊕ I) ℂ) (a b : I → ℂ)
    (hW : ReadsTaylor W (fun v ↦ pairingValue f (v ∘ Sum.inl) (b * (v ∘ Sum.inr)) *
      (pairingValue f (a * (v ∘ Sum.inl)) (v ∘ Sum.inr))⁻¹)) :
    W * (thetaRow θ a 1 * thetaRow θ 1 0 * thetaRow θ 0 b) =
      thetaRow θ 1 b * thetaRow θ a 0 * thetaRow θ 0 1 := by
  let r := thetaRow_reads hθ
  have lhs := hW.mul (((r a 1).mul (r 1 0)).mul (r 0 b))
  have rhs := ((r 1 b).mul (r a 0)).mul (r 0 1)
  apply mvPowerSeries_eq_of_forall_line
  intro v
  rw [(lhs v).2,(rhs v).2]
  apply taylorAtZero_eq_of_germ
  have nonzero (l t : I → ℂ) : ∀ᶠ c : ℂ in 𝓝 0, f (rowValue l t (c • v)) ≠ 0 := by
    have val : f (rowValue l t ((0 : ℂ) • v)) / f 0 ≠ 0 := by
      have rz : rowValue l t (0 : I ⊕ I → ℂ) = 0 := by ext i; simp [rowValue]
      rw [zero_smul,rz,div_self nz]
      exact one_ne_zero
    filter_upwards [(r l t v).1.continuousAt.eventually_ne val] with c hc
    exact fun h ↦ hc (show f (rowValue l t (c • v)) / f 0 = 0 by rw [h,zero_div])
  filter_upwards [nonzero a 1,nonzero 1 0,nonzero 0 b,nonzero 1 b,nonzero a 0,nonzero 0 1]
    with c h1 h2 h3 h4 h5 h6
  let vL := (c • v) ∘ Sum.inl
  let vR := (c • v) ∘ Sum.inr
  have row (l t : I → ℂ) : rowValue l t (c • v) = l * vL + t * vR := rfl
  simp only [Pi.mul_apply, row, one_mul, zero_mul, add_zero, zero_add] at h1 h2 h3 h4 h5 h6 ⊢
  change pairingValue f vL (b * vR) * (pairingValue f (a * vL) vR)⁻¹ *
      (f (a * vL + vR) / f 0 * (f vL / f 0) * (f (b * vR) / f 0)) =
    f (vL + b * vR) / f 0 * (f (a * vL) / f 0) * (f vR / f 0)
  dsimp only [pairingValue]
  field_simp

/-- On the prescribed joint chart, the integral adjoint unit for an order element
works for every Poincaré witness of the model frame. The two substitutions are the
formal actions of its Rosati adjoint and of that same order element. -/
theorem orderChart_poincareAdjoint {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : JointStageRealization P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := J.chartStage.toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let V := valRingCp p
    let b := integralBase J.chartField.val.toRingHom p
    let A := (Over.pullback b).obj G.principal.group
    let π := (Over.mapPullbackAdj b).counit.app G.principal.group
    let z := pullChart π J.originCoords
    let Xe := fun i ↦ (J.model.X i).map (ιₚ.comp J.model.K.val.toRingHom)
    let U := J.model.U.map (ιₚ.comp J.model.K.val.toRingHom)
    ∀ (Y : specOver R (MvPowerSeries (P.Φ s) R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
      (a : 𝓞 (P.E s)),
      let S (t : 𝓞 (P.E s)) (i : P.Φ s) := ((formalOrderPullback hY V t) (MvPowerSeries.X i)).map V.subtype
      ∃ W : MvPowerSeries (P.Φ s ⊕ P.Φ s) ℂ_[p], constantCoeff W = 1 ∧ (∀ d, ‖coeff d W‖ ≤ 1) ∧
        ∀ (Sp : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]) (P' Vu : MvPowerSeries (P.Φ s ⊕ P.Φ s) ℂ_[p]),
        Tate.LogDerivativeUnitOfCube.IsPoincare p (C (constantCoeff U)⁻¹ * U) Xe Sp P' Vu →
          W * P'.subst (Sum.elim (fun i ↦ rename Sum.inl (S (star a) i)) (fun i ↦ MvPowerSeries.X (Sum.inr i))) =
            P'.subst (Sum.elim (fun i ↦ MvPowerSeries.X (Sum.inl i)) (fun i ↦ rename Sum.inr (S a i))) := by
  intro G
  let := G.action
  intro R V b A π z Xe U Y hY a S
  let I := P.Φ s
  let Xc := fun i ↦ (J.model.X i).map J.model.K.val.toRingHom
  let θ := J.model.U.map J.model.K.val.toRingHom
  let Q : (I → ℂ) →L[ℂ] (I × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ J.model.s_upper j.1 • ContinuousLinearMap.proj j.1
  let f (v : I → ℂ) := G.chart.basis (Q v) J.originChartIdx
  let mark (t : 𝓞 (P.E s)) (i : I) := Φ i (t : P.E s)
  have at0 : LandsIn (G.chart.point 0) (G.principal.line.opens J.originChartIdx) := by
    rw [SignedCharts.point_zero]
    exact (J.origin_landsIn.mono J.originOpen_le_line).comp _
  have nz : f 0 ≠ 0 := by
    dsimp only [f]
    rw [map_zero]
    exact G.chart.nonzero 0 J.originChartIdx at0
  have reads : ReadsTaylor θ (fun v ↦ f v / f 0) := by
    intro v
    have ha : AnalyticAt ℂ (fun c : ℂ ↦ G.chart.basis (Q (c • v)) J.originChartIdx) 0 :=
      (G.chart.analytic 0 J.originChartIdx at0).comp_of_eq
        ((Q.analyticAt _).comp (analyticAt_id.smul analyticAt_const)) (by simp)
    refine ⟨ha.div_const,?_⟩
    dsimp only [f]
    rw [Q.map_zero]
    exact (J.U_reads v).trans (congrArg taylorAtZero (funext fun c ↦ by rfl))
  have oneθ : constantCoeff θ = 1 := by
    have h := congrArg PowerSeries.constantCoeff (reads 0).2
    change PowerSeries.constantCoeff (alongLine 0 θ) = _ at h
    rw [constantCoeff_alongLine,constantCoeff_taylorAtZero,zero_smul] at h
    exact h.trans (div_self nz)
  have xc0 (i) : constantCoeff (Xc i) = 0 := by simp [Xc,J.model.hX₀]
  let ψ := (substAlgHom (squareParameters_hasSubst xc0)).toRingHom.comp (MvPowerSeries.map (algebraMap R ℂ))
  obtain ⟨W,one,values⟩ := J.orderChart_adjointUnit_reads p a Y hY
  have qt (t : 𝓞 (P.E s)) (v : I → ℂ) : Q (mark t * v) = cmActionFock (P.E s) Unit t (Q v) := by
    funext j
    change J.model.s_upper j.1 * (mark t j.1 * v j.1) = mark t j.1 * (J.model.s_upper j.1 * v j.1)
    ring
  have wreads : ReadsTaylor (ψ W.val) (fun v ↦ pairingValue f (v ∘ Sum.inl) (mark a * (v ∘ Sum.inr)) *
      (pairingValue f (mark (star a) * (v ∘ Sum.inl)) (v ∘ Sum.inr))⁻¹) := by
    unfold pairingValue f
    simp only [Q.map_add,Q.map_zero,qt]
    exact values
  have complexLie := adjoint_lie_of_readings nz reads (ψ W.val) _ _ wreads
  let ρ := (ιₚ (p := p)).comp (algebraMap R ℂ)
  let Wu := W.val.map ρ
  have xmap (i) : (Xc i).map ιₚ = Xe i := map_map _ _ _
  have umap : θ.map ιₚ = U := map_map _ _ _
  have oneU : constantCoeff U = 1 := by rw [← umap, constantCoeff_map,oneθ,map_one]
  have xe0 (i) : constantCoeff (Xe i) = 0 := by simp [Xe,J.model.hX₀]
  have mapW : (ψ W.val).map ιₚ = Wu.subst (pairParameters Xe Xe) := by
    change ((substAlgHom (squareParameters_hasSubst xc0)) (W.val.map (algebraMap R ℂ))).map ιₚ = _
    rw [substAlgHom_apply,map_subst (squareParameters_hasSubst xc0),MvPowerSeries.map_map]
    congr 1
    funext i
    cases i with
    | inl j => exact ((rename_map Sum.inl ιₚ (Xc j)).symm.trans (congrArg (rename Sum.inl) (xmap j)))
    | inr j => exact ((rename_map Sum.inr ιₚ (Xc j)).symm.trans (congrArg (rename Sum.inr) (xmap j)))
  have lie := congrArg (MvPowerSeries.map (ιₚ (p := p))) complexLie
  simp only [map_mul,mapW,thetaRow_map,umap,Function.comp_def,Pi.one_apply,Pi.zero_apply,map_one,map_zero] at lie
  refine ⟨Wu, ?_, fun d ↦ ?_, fun Sp P' Vu hP ↦ ?_⟩
  · change constantCoeff (W.val.map ρ) = 1
    rw [constantCoeff_map,one,map_one]
  · change ‖coeff d (W.val.map ρ)‖ ≤ 1
    rw [coeff_map]
    exact (coeff d W.val).property
  · obtain ⟨_,Z,hZ,_,xz,_,_⟩ := J.orderChart_inverse_matches p Y hY
    have cS (t : 𝓞 (P.E s)) (i : I) : constantCoeff (S t i) = 0 := by
      change constantCoeff (((formalOrderPullback hY V t) (MvPowerSeries.X i)).map V.subtype) = 0
      rw [constantCoeff_map,formalOrderPullback_center,map_zero]
    have pair := hP.1
    rw [oneU,inv_one,map_one,one_mul] at pair
    exact adjoint_of_weighted_lie oneU xe0 hZ xz (cS _) (cS _)
      (fun i ↦ ιₚ (mark (star a) i)) (fun i ↦ ιₚ (mark a i))
      (J.orderChart_dilates_modelX p Y hY (star a)) (J.orderChart_dilates_modelX p Y hY a)
      P' Wu pair lie

end ERH.JointStageRealization

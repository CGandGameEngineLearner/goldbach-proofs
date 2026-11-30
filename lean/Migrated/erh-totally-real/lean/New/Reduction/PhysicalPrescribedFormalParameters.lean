import New.Derivatives.Sharpness.TamePrincipalOffLevel
import New.Reduction.PhysicalPrimitiveGlobalFunctions
import New.Derivatives.Vacuum.GlobalChartMatchedPoint
import Lib.GroupScheme.Cubical.IntegralFrame

/-! # The fixed algebraic coordinates of the signed frame as formal parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Variety
  New.Space New.MarkedFrame New.ModelDescent PointFn MvPowerSeries
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

private theorem isUnit_discr_at_place (p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (d : ℤ) (away : ¬ p ∣ d.natAbs) : IsUnit (d : embValRing (p := p)) := by
  have nat (a : ℕ) (h : ¬p ∣ a) : IsUnit (a : embValRing (p := p)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
    change ¬ ‖ιₚ (a : ℂ)‖ < 1
    rw [map_natCast, (hp.out.coprime_iff_not_dvd.mpr h).norm_natCast_eq_one ℂ_[p]]
    exact lt_irrefl _
  cases d with
  | ofNat n => exact nat n away
  | negSucc n => simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using (nat (n+1) away).neg

/-- A based integral formal point with prescribed coefficient-field parameters at a place,
including its substitution formula for functions regular at the integral origin. -/
def HasMatchedParameterExpansionAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (x : Spec (of (MvPowerSeries (P.Φ s × Unit) (physicalIntegralModel P s).F)) ⟶
      (physicalIntegralModel P s).stage.principal.group.left)
    (T : P.Φ s → MvPowerSeries (P.Φ s × Unit) (physicalIntegralModel P s).F) : Prop :=
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let L := D.model G.parallelogram
    let t (j : P.Φ s × Unit) := (physicalPrimitiveCoordinates P s).scale j.1
    let σ := M.F.val.toRingHom
    let f := integralBase σ p
    let Ap := (Over.pullback f).obj D.group
    let E : Uniformisation Ap (P.Φ s × Unit → ℂ) := (G.overPlace p).choose
    ∃ Mp : MatchedFormalPoint (atGeneric E.expMap) t p (P.Φ s),
      IsTaylorPoint (fun a ↦ atGeneric E.expMap (t * a)) Mp.complexPoint ∧
      (∀ i, Mp.param i = (T i).map (ιₚ.comp σ)) ∧
      Mp.integralPoint ≫ Ap.hom = specMap ((C (σ := P.Φ s)).comp Parameters.embValRingToValRingCp) ∧
      specMap (constantCoeff (σ := P.Φ s)) ≫ Mp.integralPoint =
        integralZero (A := Ap) Parameters.embValRingToValRingCp ∧
      (∃ (W : Ap.left.Opens) (z : P.Φ s → Γ(Ap.left,W)),
        LandsIn (0 : 𝟙_ _ ⟶ Ap).left W ∧ IsEtaleChart Ap.hom W z ∧
        ∀ i, Mp.param i = (ofSection (z i) _ Mp.complexPoint).map ιₚ) ∧
      (∃ pt : MatchedFormalPoint (atGeneric E.expMap) t p (P.Φ s × Unit),
        IsTaylorPoint (fun a ↦ atGeneric E.expMap (t * a)) pt.complexPoint ∧
        specMap constantCoeff ≫ pt.integralPoint = integralZero (A := Ap) Parameters.embValRingToValRingCp ∧
        (∀ j, pt.param j = (T j.1).map (ιₚ.comp σ)) ∧
        ∃ (W : Ap.left.Opens) (z : P.Φ s × Unit → Γ(Ap.left,W)),
          LandsIn (0 : 𝟙_ _ ⟶ Ap).left W ∧ pt.param = chartParam z Parameters.embValRingToValRingCp pt.complexPoint) ∧
      ∀ (W : D.group.left.Opens) (g : PointFn D.group.left), g.IsRegularOn W →
        LandsIn (f ≫ L.origin) W →
        ∃ F : MvPowerSeries (P.Φ s) (valRingCp p),
          (g _ (specMap (MvPowerSeries.map σ) ≫ x)).map ιₚ =
            (seriesToCp F).subst (fun i ↦ (T i).map (ιₚ.comp σ))

set_option maxHeartbeats 90000 in
private theorem coeff_axis_of_section {S : Scheme.{0}} {I : Type} [Fintype I] [DecidableEq I]
    (e : (I → ℂ) → (Spec (of ℂ) ⟶ S)) (hol : HolomorphicAt e 0) (t : I → ℂ)
    (x : Spec (of (MvPowerSeries I ℂ)) ⟶ S) (point : IsTaylorPoint (fun a ↦ e (t * a)) x)
    {V : S.Opens} (inside : LandsIn (e 0) V) (b : Γ(S,V)) (cent : constantCoeff (ofSection b _ x) = 0)
    (j : I) :
    coeff (Finsupp.single j 1) (ofSection b _ x) =
      fderiv ℂ (fun a ↦ ofSection b _ (e a)) 0 (Pi.single j (t j)) := by
  let v : I → ℂ := Pi.single j (t j)
  let g (a) := ofSection b (of ℂ) (e a)
  have hd : DifferentiableAt ℂ g 0 := (hol (isRegularOn_ofSection b) inside).2.differentiableAt
  have lin : HasDerivAt (fun c : ℂ ↦ c • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have eqv : t * Pi.single j (1 : ℂ) = v := by
    ext l
    by_cases h : l = j <;> simp [v, h]
  have occupied : LandsIn x V := (point (U := V) (by simpa only [mul_zero] using inside)).1
  have line := point.readsMarkedGerms t (ofSection b) (isRegularOn_ofSection b) inside occupied
    (Pi.single j (1 : ℂ))
  rw [eqv] at line
  have eqn := congrArg (PowerSeries.coeff 1) line
  rw [coeff_one_alongLine _ _ cent,coeff_taylorAtZero,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] at eqn
  have df : deriv (fun c : ℂ ↦ g (c • v)) 0 = fderiv ℂ g 0 v :=
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 lin (zero_smul ℂ v).symm).deriv
  apply Eq.trans _ df
  simpa [Pi.single_apply] using eqn

/-- The field series are values of the prescribed regular functions on the
primitive Taylor point. The same series give the parameters of a based
integral formal point at every place away from the CM field discriminant. -/
theorem physicalIntegralModel_prescribedFormalParameters (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := G.principal
    let L := D.model G.parallelogram
    let e := markedExpMap (M := L) G.uniformisation
    let t (j : P.Φ s × Unit) := (physicalPrimitiveCoordinates P s).scale j.1
    let σ := M.F.val.toRingHom
    ∃ (U V : D.group.left.Opens) (_ : V ≤ U) (z : Spec (of (𝓞 M.F)) ⟶ U)
      (w : D.chart → PointFn U) (c : Γ(U,⊤))
      (H : (P.Φ s × Unit → ℂ) → ℂ) (b : P.Φ s → Γ(D.group.left,V))
      (x : Spec (of (MvPowerSeries (P.Φ s × Unit) M.F)) ⟶ D.group.left)
      (T : P.Φ s → MvPowerSeries (P.Φ s × Unit) M.F),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      (∀ i (B : CommRingCat) (a : Spec B ⟶ Spec (of (𝓞 M.F))), LandsIn (a ≫ L.origin) (D.line.opens i) →
        w i B (a ≫ z) = D.rigidification i B a) ∧
      (∀ i (B : CommRingCat) (v : Spec B ⟶ U), LandsIn (v ≫ U.ι) (D.line.opens i) →
        D.section i B (v ≫ U.ι) = ofSection c B v * w i B v) ∧
      (∀ a (v : Spec (of ℂ) ⟶ U), v ≫ U.ι = G.chart.point a →
        H a * ofSection c _ v = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      (∀ i j, fderiv ℂ (fun a ↦ ofSection (b i) _ (e a).left) 0
        (Pi.single (j, ()) (t (j, ()))) = if i = j then 1 else 0) ∧
      IsTaylorPoint (fun a ↦ (e (t * a)).left) (specMap (MvPowerSeries.map σ) ≫ x) ∧
      LandsIn x V ∧ (∀ i, T i = ofSection (b i) _ x ∧ constantCoeff (T i) = 0) ∧
      (∀ i j, coeff (Finsupp.single (j, ()) 1) (T i) = if i = j then 1 else 0) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
        HasMatchedParameterExpansionAt P s p x T := by
  intro M G D L e t σ
  let := G.action
  obtain ⟨U,z,w,c,H,hz,frame,one,rigid,sec,_,vac,V,sub,b,values,der,charts⟩ :=
    physicalIntegralModel_prescribedEtaleFunctions P s
  obtain ⟨x,_,based,jet⟩ := physicalIntegralModel_formalPoint P s
  let δ := (NumberField.discr (P.E s) : 𝓞 M.F)
  let χ := algebraMap (𝓞 M.F) M.F
  have unit : IsUnit (χ δ) := by
    dsimp only [χ, δ]
    rw [map_intCast]
    exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr (discr_ne_zero _))
  have hit : LandsIn x V := landsIn_of_constantCoeff (based.symm ▸ (values M.F χ unit).1)
  let T (i : P.Φ s) := ofSection (b i) _ x
  have cent (i) : constantCoeff (T i) = 0 := by
    have ev := isRegularOn_ofSection (b i) (ofHom constantCoeff) x hit
    exact ev.symm.trans ((congrArg (ofSection (b i) (of M.F)) based).trans ((values M.F χ unit).2 i))
  let y := specMap (MvPowerSeries.map σ) ≫ x
  have point : IsTaylorPoint (fun a ↦ (e (t * a)).left) y := jet
  refine ⟨U,V,sub,z,w,c,H,b,x,T,hz,frame,one,rigid,sec,vac,der,jet,hit,fun i ↦ ⟨rfl,cent i⟩,?_,?_⟩
  · intro i j
    let β := σ.comp χ
    have nonzero : IsUnit (β δ) := (unit.map σ)
    have exp0 : (e 0).left = specMap β ≫ L.origin := by rw [map_zero]; exact (comp_zeroSection _).symm
    have he0 : LandsIn (e 0).left V := exp0 ▸ (values ℂ β nonzero).1
    have im : (T i).map σ = ofSection (b i) _ y :=
      (isRegularOn_ofSection (b i) (ofHom (MvPowerSeries.map σ)) x hit).symm
    have hol : HolomorphicAt (fun a ↦ (e a).left) 0 :=
      (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase σ)
        (A := L.group)) G.uniformisation).1 0
    have cz : constantCoeff (ofSection (b i) _ y) = 0 := by rw [← im,constantCoeff_map,cent,map_zero]
    have row := coeff_axis_of_section (fun a ↦ (e a).left) hol t y point he0 (b i) cz (j,())
    apply σ.injective
    rw [← coeff_map,im]
    exact row.trans ((der i j).trans (by by_cases h : i = j <;> simp [h]))
  intro p hp pl away
  dsimp only [HasMatchedParameterExpansionAt]
  let f := integralBase σ p
  let Ap := (Over.pullback f).obj D.group
  let E : Uniformisation Ap (P.Φ s × Unit → ℂ) := (G.overPlace p).choose
  let q : (Over.map f).obj Ap ⟶ D.group := (Over.mapPullbackAdj f).counit.app D.group
  let baseChange := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) f
  have hq : AdditiveModelChange f q := AdditiveModelChange.of_linear baseChange
  let ρ := (σ.comp χ).codRestrict (embValRing (p := p)).toSubring (norm_ringOfIntegers_le (ιₚ.comp σ))
  have good : IsUnit (ρ δ) := by
    change IsUnit (ρ (NumberField.discr (P.E s) : 𝓞 M.F))
    rw [map_intCast]
    exact isUnit_discr_at_place p _ away
  obtain ⟨W,h,hw,chart⟩ := charts (embValRing (p := p)) ρ good
  let r i := D.group.left.presheaf.map (homOfLE h).op (b i)
  have atZero : (0 : 𝟙_ _ ⟶ Ap).left ≫ q.left = f ≫ L.origin := by
    let z := (0 : Over.mk ((𝟙 _) ≫ f) ⟶ D.group)
    have pushed : (0 : 𝟙_ _ ⟶ Ap).left ≫ q.left = z.left :=
      congrArg CommaMorphism.left (baseChange.push_zero (u := 𝟙 _) rfl)
    refine pushed.trans ?_
    change (0 : Over.mk ((𝟙 _) ≫ f) ⟶ D.group).left = f ≫ L.origin
    rw [← comp_zeroSection, Category.id_comp]
    rfl
  have hgood : LandsIn ((0 : 𝟙_ _ ⟶ Ap).left ≫ q.left) W := atZero.symm ▸ hw
  have localDer (i : P.Φ s × Unit) (j : P.Φ s) :
      ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (r j) (of ℂ)
        (atGeneric E.expMap (c • Pi.single i (t i)) ≫ q.left)) 0)‖ ≤ 1 := by
    rcases i with ⟨i,⟨⟩⟩
    have lie : IsIntegralLieVector (A := Ap) E (Pi.single (i,()) (t (i,()))) :=
      physicalIntegralModel_localLieVectors P s p i
    obtain ⟨v,_,rd⟩ := lie
    have val := rd (q.left ⁻¹ᵁ W) (landsIn_preimage.mpr hgood) (pullChart q r j)
    let vdir : P.Φ s × Unit → ℂ := Pi.single (i,()) (t (i,()))
    have hfun : (fun a : ℂ ↦ ofSection (pullChart q r j) (of ℂ) (atGeneric E.expMap (a • vdir))) =
        fun a ↦ ofSection (r j) (of ℂ) (atGeneric E.expMap (a • vdir) ≫ q.left) :=
      funext fun a ↦ ofSection_pull (p := q) (r j) _ _
    rw [hfun] at val
    rw [← val]
    exact (ofSection (pullChart q r j) _ v.left).snd.property
  have expW : LandsIn (e 0).left W := by
    have hc : specMap (embValRing (p := p)).subtype ≫ f = complexBase σ := (Spec.map_comp _ _).symm
    rw [map_zero,← comp_zeroSection,← hc,Category.assoc]
    exact hw.comp _
  have hy : LandsIn y W := (point (U := W) (by simpa only [mul_zero] using expW)).1
  have read (i) : (T i).map σ = ofSection (r i) _ y - C (σ (0 : M.F)) := by
    rw [map_zero,map_zero,sub_zero,ofSection_map _ _ hy]
    exact (isRegularOn_ofSection (b i) (ofHom (MvPowerSeries.map σ)) x hit).symm
  have mark := (G.overPlace p).choose_spec.2.1
  obtain ⟨Mp,hpnt,param,hbase,horigin⟩ := exists_matchedFormalPoint_of_globalChart_series hq E t chart hgood
    Parameters.embValRingToValRingCp_spec localDer (e' := fun w ↦ (e w).left) mark jet σ T (fun _ ↦ 0) read cent
  have mulFamily : (fun a ↦ atGeneric E.expMap (t * a) ≫ q.left) = (fun a ↦ (e (t * a)).left) :=
    funext fun a ↦ mark _
  have same : Mp.complexPoint ≫ q.left = y := (mulFamily ▸ hpnt.comp_hom q.left).unique jet
  refine ⟨Mp,hpnt,param,hbase,horigin,?_,?_,?_⟩
  · refine ⟨q.left ⁻¹ᵁ W,pullChart q r,landsIn_preimage.mpr hgood,IsEtaleChart.baseChange baseChange chart,?_⟩
    intro i
    have ev := read i
    rw [map_zero,map_zero,sub_zero] at ev
    rw [param, ← MvPowerSeries.map_map, ev]
    exact congrArg (MvPowerSeries.map ιₚ)
      ((congrArg (ofSection (r i) _) same.symm).trans (ofSection_pull (p := q) (r i) _ Mp.complexPoint).symm)
  · let z (j : P.Φ s × Unit) := r j.1
    have et : IsEtaleChart D.group.hom W z := chart.reindex (Equiv.prodPUnit _)
    obtain ⟨pt,tay,eqn,params,_,orig⟩ := exists_matchedFormalPoint_of_globalChart_series_and_reading hq E t et hgood
      Parameters.embValRingToValRingCp_spec (fun i j ↦ localDer i j.1) (e' := fun w ↦ (e w).left)
      mark jet σ (fun j ↦ T j.1) (fun _ ↦ 0) (fun j ↦ read j.1) (fun j ↦ cent j.1)
    exact ⟨pt,tay,orig,params,q.left ⁻¹ᵁ W,pullChart q z,landsIn_preimage.mpr hgood,eqn⟩
  intro O g reg occupied
  have loc : LandsIn (0 : 𝟙_ _ ⟶ Ap).left (q.left ⁻¹ᵁ O) :=
    landsIn_preimage.mpr (atZero.symm ▸ occupied)
  have hxO : LandsIn Mp.complexPoint (q.left ⁻¹ᵁ O) := by
    apply (hpnt (U := q.left ⁻¹ᵁ O) ?_).1
    change LandsIn (atGeneric E.expMap (t * 0)) _
    rw [mul_zero,atGeneric_expMap_zero]
    exact loc.comp _
  have hInt : LandsIn Mp.integralPoint (q.left ⁻¹ᵁ O) :=
    landsIn_of_constantCoeff (horigin.symm ▸ loc.comp _)
  obtain ⟨F,hF⟩ := Mp.regular_mem (reg.pull q.left) hxO hInt
  refine ⟨F,?_⟩
  change (g _ y).map ιₚ = (seriesToCp F).subst (fun i ↦ (T i).map (ιₚ.comp σ))
  rw [← same,← show Mp.param = _ from funext param,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_of_constantCoeff_zero Mp.centered)]
  exact hF.symm

/-- The exact complex line readings of the algebraic coordinates, in the variable
order of the theta-model factory. Each regular function vanishes at the marked origin. -/
def ReadsPhysicalPrescribedParameters (P : Parameters k) (s : ℕ)
    (X : P.Φ s → MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F) : Prop :=
  let M := physicalIntegralModel P s
  let G := M.stage
  let a := (physicalPrimitiveCoordinates P s).scale
  ∃ (V : G.principal.group.left.Opens) (z : P.Φ s → Γ(G.principal.group.left,V)),
    LandsIn (G.chart.point 0) V ∧ (∀ j, ofSection (z j) _ (G.chart.point 0) = 0) ∧
    ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X j).map M.F.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦ ofSection (z j) _ (G.chart.point (fun y ↦ a y.1 * (c * v y.1))) -
          ofSection (z j) _ (G.chart.point 0))

/-- One tuple of field series and one field-valued Taylor point realize the
integral matched charts at all readings away from the CM discriminant. -/
theorem exists_physicalPrescribedParameters (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    ∃ X : P.Φ s → MvPowerSeries (P.Φ s) M.F,
      (∀ i, constantCoeff (X i) = 0) ∧
      (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (X i)) = 1 ∧
      ∃ x : Spec (of (MvPowerSeries (P.Φ s × Unit) M.F)) ⟶ M.stage.principal.group.left,
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ (NumberField.discr (P.E s)).natAbs →
          HasMatchedParameterExpansionAt P s p x (fun i ↦ (X i).rename (fun j ↦ (j, ())))) ∧
        ReadsPhysicalPrescribedParameters P s X := by
  intro M
  obtain ⟨_,V,_,_,_,_,_,b,x,T,_,_,_,_,_,_,_,jet,hit,hT,linear,localRead⟩ :=
    physicalIntegralModel_prescribedFormalParameters P s
  let ι : P.Φ s ↪ P.Φ s × Unit := ⟨fun i ↦ (i,()), fun _ _ h ↦ congrArg Prod.fst h⟩
  let X i := rename Prod.fst (T i)
  have renamed (i) : rename ι (X i) = T i := by
    change rename ι (rename Prod.fst _) = _
    rw [rename_rename]
    change rename (id : P.Φ s × Unit → _) _ = _
    rw [rename_id_apply]
  have cent (i) : constantCoeff (X i) = 0 := (constantCoeff_rename ..).trans (hT i).2
  refine ⟨X,cent,?_,x,?_,?_⟩
  · apply Matrix.ext
    intro i j
    have h := coeff_embDomain_rename ι (X i) (Finsupp.single j 1)
    rw [renamed,Finsupp.embDomain_single] at h
    exact h.symm.trans ((linear i j).trans (Matrix.one_apply ..).symm)
  · simpa only [show (fun i ↦ (X i).rename (fun j ↦ (j, ()))) = T from funext renamed] using localRead

  · let G := M.stage
    let σ := M.F.val.toRingHom
    let y := specMap (MvPowerSeries.map σ) ≫ x
    let t (j : P.Φ s × Unit) := (physicalPrimitiveCoordinates P s).scale j.1
    let family (v : P.Φ s × Unit → ℂ) : Spec (of ℂ) ⟶ M.stage.principal.group.left := G.chart.point (t * v)
    have pt : IsTaylorPoint family y := jet
    have inside : LandsIn y V := hit.comp _
    have origin : specMap (constantCoeff (σ := P.Φ s × Unit)) ≫ y = G.chart.point 0 := by
      exact pt.constantCoeff_comp.trans (congrArg G.chart.point (mul_zero t))
    have hit0 : LandsIn (G.chart.point 0) V := origin ▸ inside.comp _
    have eval (j) : (T j).map σ = ofSection (b j) _ y := by
      rw [(hT j).1]
      exact (isRegularOn_ofSection (b j) (ofHom (MvPowerSeries.map σ)) x hit).symm
    have zero (j) : ofSection (b j) _ (G.chart.point 0) = 0 := by
      rw [← origin, isRegularOn_ofSection (b j) (ofHom constantCoeff) y inside, ← eval]
      change constantCoeff ((T j).map σ) = 0
      rw [constantCoeff_map, (hT j).2, map_zero]
    refine ⟨V,b,hit0,zero,?_⟩
    intro j v
    have atOrigin : LandsIn (family 0) V := pt.constantCoeff_comp ▸ inside.comp _
    have reading := (pt atOrigin).2
      (ofSection (b j)) (isRegularOn_ofSection (b j)) (fun i ↦ v i.1)
    have line := (congrArg (alongLine (fun i : P.Φ s × Unit ↦ v i.1)) (eval j)).trans reading
    change alongLine v ((rename Prod.fst (T j)).map σ) = _
    rw [← rename_map, alongLine_eq_subst, Cubical.subst_rename Prod.fst
      (hasSubst_of_constantCoeff_zero (fun i ↦ constantCoeff_linearSeries _)), zero]
    rw [alongLine_eq_subst] at line
    exact line.trans (congrArg taylorAtZero (funext fun c ↦ (sub_zero _).symm))

/-- Field-valued parameters of the prescribed CM periods in the theta-stage variable order. -/
def physicalPrescribedParameters (P : Parameters k) (s : ℕ) :
    P.Φ s → MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F :=
  (exists_physicalPrescribedParameters P s).choose

open IntegralSectionJets LevelPrimeJetImage

attribute [local instance] ERH.ThetaModel.PointedCMBase.abelian

/-- Formal étaleness makes the based jet tower independent of the lifts and
the auxiliary open used to construct it. -/
theorem prescribedChart_jetTower_eq {O Y : Type} [CommRing O] [Fintype Y]
    {A : Over (Spec (of O))} {V : A.left.Opens} {z : Y → Γ(A.left,V)}
    (et : IsEtaleChart A.hom V z) (o : 𝟙_ _ ⟶ A)
    (u v : (d : ℕ) → Over.mk (specMap (algebraMap O (JetRing Y O d))) ⟶ A)
    (hu : ∀ d, LandsIn (u d).left V)
    (au : specMap (augment Y O 0) ≫ (u 0).left = o.left)
    (av : specMap (augment Y O 0) ≫ (v 0).left = o.left)
    (su : ∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars Y O) (d+1)) ≫
      (u (d+1)).left = (u d).left)
    (sv : ∀ d, specMap (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars Y O) (d+1)) ≫
      (v (d+1)).left = (v d).left)
    (c : ∀ d i, ofSection (z i) _ (v d).left = ofSection (z i) _ (u d).left) : u = v := by
  funext d
  induction d with
  | zero =>
    have id₀ : specMap (algebraMap O (JetRing Y O 0)) ≫ specMap (augment Y O 0) = 𝟙 _ := by
      rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply (jetRingCoeffs_bijective 0).1
      funext ⟨a, ha⟩
      obtain rfl : a = 0 := a.degree_eq_zero_iff.mp (Nat.le_zero.mp ha)
      change (MvPolynomial.C (MvPolynomial.constantCoeff f) : MvPolynomial Y O).coeff 0 = f.coeff 0
      simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
    apply Over.OverMorphism.ext
    calc
      _ = specMap (algebraMap O (JetRing Y O 0)) ≫ o.left := by rw [← au, ← Category.assoc,id₀,Category.id_comp]
      _ = _ := by rw [← av, ← Category.assoc,id₀,Category.id_comp]
  | succ d ih =>
    let ψ := ofHom (Ideal.Quotient.factorPowSucc (MvPolynomial.idealOfVars Y O) (d+1))
    let : IsSqZeroExt ψ := {
      coe_surjective := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ _))
      mul_eq_zero := by
        rintro a b ha hb
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        apply Ideal.pow_le_pow_right (show d+1+1 ≤ (d+1)+(d+1) by omega)
        rw [pow_add]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha) (Ideal.Quotient.eq_zero_iff_mem.mp hb) }
    let x := (u d).left
    let l i := ofSection (z i) _ (u (d+1)).left
    have red : Spec.map ψ ≫ (v (d+1)).left = x := (sv d).trans (congrArg CommaMorphism.left ih.symm)
    have lift := et (ψ := ψ) (t := specMap (algebraMap O (JetRing Y O (d+1)))) x l (hu d)
      (by dsimp only [x]; rw [← su d, Category.assoc, (u (d+1)).w]; rfl)
      (funext fun i ↦ (isRegularOn_ofSection (z i) ψ (u (d+1)).left (hu (d+1))).symm.trans
        (congrArg (ofSection (z i) _) (su d)))
    exact lift.unique ⟨su d,rfl⟩ ⟨red,funext (c (d+1))⟩

/-- In an occupied chart, evaluate every section on the same tower of integral
infinitesimal points. The chart variables on the complex formal point are the
given field series, so the integral series is the expansion of the section
on the geometric tower. -/
theorem sectionExpansion_of_prescribedChart {O X Y : Type}
    [CommRing O] [ValuativeArc O] [Fintype X] [Fintype Y] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (of O))} [IsAbelianScheme A] (E : Uniformisation A (X → ℂ))
    {t : X → ℂ} {y : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left}
    (tay : IsTaylorPoint (fun v ↦ atGeneric E.expMap (t * v)) y)
    {V : A.left.Opens} (z : Y → Γ(A.left,V)) (et : IsEtaleChart A.hom V z)
    (atV : LandsIn (0 : 𝟙_ _ ⟶ A).left V)
    (φ : O →+* valRingCp p) (hφ : ∀ r : O, (φ r : ℂ_[p]) = ιₚ (algebraMap O ℂ r))
    {T : Y → MvPowerSeries X ℂ_[p]} (tz : ∀ j, constantCoeff (T j) = 0)
    (ev : ∀ j, T j = (ofSection (z j) _ y).map ιₚ)
    {I : Type} (L : LineBundle A.left I) (i : I) (atL : LandsIn (0 : 𝟙_ _ ⟶ A).left (L.opens i)) :
    ∀ v : L.H0 O, (v.val i _ y).map ιₚ = coordinatePullback T tz
      ((sectionExpansion L i (exists_jetTower V (L.opens i) z (0 : 𝟙_ _ ⟶ A) et atV atL).choose v).map φ) := by
  let o := (0 : 𝟙_ _ ⟶ A)
  obtain ⟨W, aff, belongs, le⟩ := exists_isAffineOpen_mem_and_subset
    (x := o.left (IsLocalRing.closedPoint O)) (landsIn_iff_mem.mp atV)
  have sub : W ≤ V := le
  have hw : LandsIn o.left W := landsIn_iff_mem.mpr belongs
  let w j := A.left.presheaf.map (homOfLE sub).op (z j)
  have localChart : IsEtaleChart A.hom W w := et.mono sub
  obtain ⟨tower,f,ht,step,_,fw,fl,base,origin,restrict,coord⟩ :=
    GeometricSuppliers.exists_formalPoint_of_etaleChart aff w o localChart hw atL
  let J := specMap (MvPowerSeries.map φ) ≫ f
  have jb : J ≫ A.hom = specMap ((C (σ := Y)).comp φ) := by
    rw [Category.assoc,base, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ map_C φ r))
  have jc : specMap (constantCoeff (σ := Y)) ≫ J = integralZero (A := A) φ := by
    dsimp only [J, integralZero]
    rw [← Category.assoc, ← Spec.map_comp, ← origin, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (· ≫ f) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun g ↦ constantCoeff_map φ g)))
  have jw (j) : ofSection (w j) _ J =
      C (ofSection (w j) _ (integralZero (A := A) φ)) + MvPowerSeries.X j := by
    rw [show ofSection (w j) _ J = (ofSection (w j) _ f).map φ from
      isRegularOn_ofSection (w j) (ofHom (MvPowerSeries.map φ)) f fw, coord, map_add, map_C, map_X]
    exact congrArg (fun c ↦ C c + MvPowerSeries.X j)
      (isRegularOn_ofSection (w j) (ofHom φ) o.left hw).symm
  obtain ⟨center,cmp⟩ := exists_compare_chartParam aff localChart hw hφ tay jb (fw.comp _) jw jc
  have occ {D : A.left.Opens} (h : LandsIn o.left D) : LandsIn y D :=
    (tay (U := D) (by
      change LandsIn (atGeneric E.expMap (t * 0)) D
      rw [mul_zero, atGeneric_expMap_zero]
      exact h.comp _)).1
  have param (j) : chartParam w φ y j = T j := by
    have hz := center j
    have read : ofSection (w j) _ y = ofSection (z j) _ y := ofSection_map _ _ (occ hw)
    simp only [chartParam,read, ← ev j, map_sub, tz, zero_sub, constantCoeff_C, neg_eq_zero] at hz
    simp only [chartParam,read, ← ev j,hz,map_zero,sub_zero]
  have comp : specMap (MvPowerSeries.map (σ := X) ιₚ) ≫ y = specMap (coordinatePullback T tz) ≫ J := by
    simpa only [show chartParam w φ y = T from funext param] using cmp
  have specialize (d) : specMap (seriesOnJet d) ≫ J = specMap (changeBase φ d) ≫ (tower d).left := by
    dsimp only [J]
    rw [← Category.assoc, ← restrict d, ← Category.assoc]
    apply congrArg (· ≫ f)
    simp only [specMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun g ↦ GeometricSuppliers.seriesOnJet_map_eq φ d g))
  have cz (d j) : ofSection (z j) _ (tower d).left = coordinate V z o d j := by
    calc
      _ = ofSection (w j) _ (tower d).left := (ofSection_map _ _ (ht d).1).symm
      _ = coordinate W w o d j := (ht d).2.2.2 j
      _ = _ := by unfold coordinate; rw [show ofSection (w j) _ o.left = ofSection (z j) _ o.left from ofSection_map _ _ hw]
  let jets := exists_jetTower V (L.opens i) z o et atV atL
  have unique := prescribedChart_jetTower_eq et o tower jets.choose (fun d ↦ (ht d).1.mono sub)
    (ht 0).2.2.1 (jets.choose_spec.1 0).2.2.1 step jets.choose_spec.2
    (fun d j ↦ ((jets.choose_spec.1 d).2.2.2 j).trans (cz d j).symm)
  intro v
  have reg := v.prop.1.1 i
  have h := (reg (ofHom (MvPowerSeries.map (σ := X) ιₚ)) y (occ atL)).symm.trans
    ((congrArg (v.val i _) comp).trans (reg (ofHom (coordinatePullback T tz)) J (fl.comp _)))
  rw [← sectionExpansion_map_eq_formalValue L i tower (fun d ↦ (ht d).2.1) φ J (fl.comp _) specialize v] at h
  exact unique ▸ h

/-- The étale chart on the selected physical model reads every section of the signed
line, its powers, and its pullbacks. In each occupied frame the coefficients
come from the canonical jet tower used by the level-section comparison. -/
theorem physicalPrescribedParameters_sectionTower (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (away : ¬ p ∣ (NumberField.discr (P.E s)).natAbs) :
    let M := physicalIntegralModel P s
    let B := M.stage.pointedBase p
    let o := (0 : 𝟙_ _ ⟶ B.scheme)
    let τ := ιₚ.comp M.F.val.toRingHom
    let T (j : P.Φ s) := ((physicalPrescribedParameters P s j).rename (fun i ↦ (i,()))).map τ
    ∃ y : Spec (of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ B.scheme.left,
      IsTaylorPoint (fun v ↦ atGeneric B.uniformisation.expMap
        ((fun j : P.Φ s × Unit ↦ (physicalPrimitiveCoordinates P s).scale j.1) * v)) y ∧
      ∃ (V : B.scheme.left.Opens) (z : P.Φ s → Γ(B.scheme.left,V))
        (atV : LandsIn o.left V) (et : IsEtaleChart B.scheme.hom V z),
        ∀ {I : Type} (L : LineBundle B.scheme.left I) (i : I) (atL : LandsIn o.left (L.opens i))
            (v : L.H0 (embValRing (p := p))),
          (v.val i _ y).map ιₚ = ((sectionExpansion L i
            (exists_jetTower V (L.opens i) z o et atV atL).choose v).map
              (ιₚ.comp (embValRing (p := p)).subtype)).subst T := by
  intro M B o τ T
  obtain ⟨_,_,_,loc,_⟩ := (exists_physicalPrescribedParameters P s).choose_spec
  obtain ⟨pt,tay,par,_,_,⟨V,z,hv,et,read⟩,_⟩ := loc p away
  refine ⟨pt.complexPoint,tay,V,z,hv,et,?_⟩
  intro I L i hi v
  have eqpar : pt.param = T := funext par
  have h := sectionExpansion_of_prescribedChart B.uniformisation tay z et hv Parameters.embValRingToValRingCp
    Parameters.embValRingToValRingCp_spec pt.centered read L i hi v
  refine h.trans ?_
  simp only [coordinatePullback, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substAlgHom_apply, seriesToCp, MvPowerSeries.map_map,eqpar]
  rfl

end ERH.VacuumDescent.CubicalFibreModel

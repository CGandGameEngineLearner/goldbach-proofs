import Lib.Shimura.Uniformisation.HolomorphicPair
import New.Derivatives.Sharpness.JointStageScalarChart
import New.Derivatives.Vacuum.RosatiSinglePoint

/-! # Rosati torsion values in the theta parameters of a joint realization -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField MvPowerSeries
open New New.Space New.Variety New.MarkedFrame New.Raynaud Raynaud.CartierTorsionTower
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical MonoidalCategory

namespace ERH.JointStageRealization

attribute [local instance] geometricChartAlgebra

/-- On the scalar lift of the prescribed origin coordinates, the normalized theta frame
has an integral Rosati unit. Evaluating it at two readings on this lift gives the signed
Weil phase of their actual torsion points. The unit works for all such pairs. -/
theorem orderChart_rosatiTorsion {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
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
      let T := specMap (MvPowerSeries.map (algebraMap R V)) ≫ Y.left ≫ π.left
      ∃ (Z : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[p]) (hZ : ∀ j, constantCoeff (Z j) = 0)
        (u : (MvPowerSeries (P.Φ s) ℂ_[p])ˣ) (g : (MvPowerSeries (Fin 3 × P.Φ s) V)ˣ),
        (∀ j, (Xe j).subst Z = MvPowerSeries.X j) ∧ (∀ j, (Z j).subst Xe = MvPowerSeries.X j) ∧
        u.val = J.model.U.map (ιₚ.comp J.model.K.val.toRingHom) ∧ constantCoeff u.val = 1 ∧
        seriesToCp g.val = (rosatiBlock Z hZ p u).val ∧
        ∀ (w v : P.Φ s × Unit → ℂ), p • w ∈ realLattice (P.E s) Unit →
          p • v ∈ realLattice (P.E s) Unit → ∀ (a c : P.Φ s → V)
          (ha : ∀ j, ‖(a j : ℂ_[p])‖ < 1) (hc : ∀ j, ‖(c j : ℂ_[p])‖ < 1)
          (hac : ∀ j : Fin 3 × P.Φ s, ‖((if j.1 = 0 then a j.2 else if j.1 = 1 then c j.2 else 0 : V) : ℂ_[p])‖ < 1),
          specMap ιₚ ≫ G.chart.point w = specMap (V.subtype.comp (evalInt a ha)) ≫ T →
          specMap ιₚ ≫ G.chart.point v = specMap (V.subtype.comp (evalInt c hc)) ≫ T →
          (evalInt (fun j : Fin 3 × P.Φ s ↦ if j.1 = 0 then a j.2 else if j.1 = 1 then c j.2 else 0)
            hac g.val : ℂ_[p]) =
              ιₚ (Complex.exp (fockForm (P.Φ s × Unit) (p • w) v - fockForm (P.Φ s × Unit) (p • v) w)) := by
  intro G
  let := G.action
  intro R V b A π z Xe Y hY T
  let σ := J.chartField.val.toRingHom
  let C₀ := G.chart
  let β := specMap (algebraMap R V) ≫ b
  let D := specOver R (MvPowerSeries (P.Φ s) V)
  let yV : D ⟶ A := specOver.map chartCoefficientMap ≫ Y
  have dom : D.hom ≫ b = specMap (MvPowerSeries.C (σ := P.Φ s)) ≫ β := by
    change specMap (algebraMap R (MvPowerSeries (P.Φ s) V)) ≫ b = _
    rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (· ≫ b) (congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R V _)))
  let t := pushPoint π dom yV
  have ht : t.left = T := Category.assoc _ _ _
  have baseCompatible : specMap V.subtype ≫ β = specMap ιₚ ≫ complexBase σ := by
    dsimp only [β]
    rw [← Category.assoc, ← Spec.map_comp]
    dsimp only [b, integralBase, complexBase, specMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hline := J.origin_landsIn.mono J.originOpen_le_line
  have atOrigin : LandsIn (0 : Over.mk β ⟶ G.principal.group).left
      (G.principal.line.opens J.originChartIdx) := by
    rw [← comp_zero (toUnit (Over.mk β))]
    exact hline.comp _
  have atComplex : LandsIn (C₀.point 0) (G.principal.line.opens J.originChartIdx) := by
    rw [SignedCharts.point_zero]
    exact hline.comp _
  have red : ((seriesOrigin (ι := P.Φ s) (R := V)).restrictScalars R).comp chartCoefficientMap =
      (Algebra.ofId R V).comp (seriesOrigin (ι := P.Φ s) (R := R)) := by
    ext1 f
    change constantCoeff (f.map (algebraMap R V)) = (algebraMap R V) (constantCoeff f)
    rw [constantCoeff_map]
  have zeroV : specOver.map ((seriesOrigin (ι := P.Φ s) (R := V)).restrictScalars R) ≫ yV =
      (0 : specOver R V ⟶ A) := by
    dsimp only [yV]
    rw [← Category.assoc, specOver.map_comp, red, ← specOver.map_comp, Category.assoc, hY.2.1, comp_zero]
  have atZero : specMap (constantCoeff (σ := P.Φ s)) ≫ t.left =
      (0 : Over.mk β ⟶ G.principal.group).left := by
    have projected := (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) b).push_zero
      (u := (specOver R V).hom) (w := β) rfl
    change specMap constantCoeff ≫ yV.left ≫ π.left = _
    rw [← Category.assoc, show specMap constantCoeff ≫ yV.left = (0 : specOver R V ⟶ A).left
      from congrArg CommaMorphism.left zeroV]
    exact congrArg CommaMorphism.left projected
  obtain ⟨q,Z,hZ,taylor,xz,zx,matched⟩ := J.orderChart_inverse_matches p Y hY
  let Q : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ J.model.s_upper j.1 • ContinuousLinearMap.proj j.1
  let F := J.model.U.map J.model.K.val.toRingHom
  have cc : constantCoeff F = 1 := by
    have h := congrArg PowerSeries.constantCoeff (J.U_reads 0)
    change PowerSeries.constantCoeff (alongLine 0 F) = _ at h
    rw [constantCoeff_alongLine,constantCoeff_taylorAtZero] at h
    change constantCoeff F = C₀.basis _ J.originChartIdx / C₀.basis 0 J.originChartIdx at h
    simp only [Pi.zero_apply, mul_zero] at h
    exact h.trans (div_self (C₀.nonzero 0 J.originChartIdx atComplex))
  let uf := (isUnit_iff_constantCoeff.mpr (cc ▸ isUnit_one) : IsUnit F).unit
  have uval : uf.val = F := IsUnit.unit_spec _
  let u := Units.map (MvPowerSeries.map (σ := P.Φ s) (ιₚ (p := p))).toMonoidHom uf
  have rays v : alongLine v uf.val = taylorAtZero
      (fun c : ℂ ↦ C₀.basis (c • Q v) J.originChartIdx / C₀.basis 0 J.originChartIdx) := by
    rw [uval]
    refine (J.U_reads v).trans (congrArg taylorAtZero (funext fun c ↦ ?_))
    congr 2
    funext j
    change J.model.s_upper j.1 * (c * v j.1) = c * (J.model.s_upper j.1 * v j.1)
    ring
  have hol (v : Fin 3 → P.Φ s × Unit → ℂ) :
      HolomorphicAt (fun w ↦ (C₀.lift₃ w).left) v := by
    have one (j : Fin 3) : HolomorphicAt (fun w : Fin 3 → P.Φ s × Unit → ℂ ↦ (C₀.expMap (w j)).left) v :=
      (C₀.holomorphic (v j)).comp (g := fun w : Fin 3 → P.Φ s × Unit → ℂ ↦ w j) ((ContinuousLinearMap.proj j : (Fin 3 → P.Φ s × Unit → ℂ) →L[ℂ] _).analyticAt v)
    exact (one 0).pair_over_spec ((one 1).pair_over_spec (one 2))
  obtain ⟨g,unitEq,values⟩ := C₀.exists_rosati_torsion_value_of_singlePoint hol
    G.parallelogram p Z hZ J.originChartIdx atComplex Q uf rays q taylor β baseCompatible t atZero atOrigin
    (by rw [ht]; exact matched)
  refine ⟨Z,hZ,u,g,xz,zx,?_,?_,unitEq,?_⟩
  · change uf.val.map ιₚ = _
    rw [uval]
    exact map_map ..
  · change constantCoeff (uf.val.map ιₚ) = _
    rw [constantCoeff_map,uval,cc,map_one]
  · intro w v hw hv a c ha hc hac pw pv
    obtain ⟨lw,hlw,tw⟩ := mem_realLattice.mp hw
    obtain ⟨lv,hlv,tv⟩ := mem_realLattice.mp hv
    exact values w v lw lv hlw hlv tw.symm tv.symm a c hac ha hc (ht ▸ pw) (ht ▸ pv)

end ERH.JointStageRealization

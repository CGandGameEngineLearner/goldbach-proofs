import New.Reduction.PhysicalPrimitiveFrameFactors
import Lib.GroupScheme.Cubical.IntegralFrame
import New.Derivatives.Vacuum.GeneralLevelSurj
import New.Reduction.PhysicalGoodPlaceCoordinates
import Lib.CM.Integrality.WildThetaDisc

/-! # The group and inversion clauses of the physical five-copy frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry ERH.IntrinsicWeil New New.MarkedFrame NumberField MvPowerSeries
open scoped MonoidalCategory

attribute [local instance] ERH.ThetaModel.PointedCMBase.abelian
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

private theorem addition_in_place_variables {Φ : Type} [Fintype Φ] {p : ℕ} [Fact p.Prime]
    (T : Φ → MvPowerSeries (Φ × Unit) ℂ_[p]) (hT : ∀ j, constantCoeff (T j) = 0)
    (law : Φ → MvPowerSeries (Fin 2 × Φ) (valRingCp p))
    (add : ∀ j, pull (fun (_ : Fin 2) (_ : Φ × Unit) ↦ (1 : ℂ_[p])) (T j) =
      (seriesToCp (law j)).subst (block T))
    (x : Φ → MvPowerSeries Φ ℂ_[p]) (hx : ∀ j, constantCoeff (x j) = 0)
    (eq : ∀ j, (T j).rename Prod.fst = x j) (j : Φ) :
    (x j).subst (fun i ↦ (MvPowerSeries.X (i, (0 : Fin 2)) : MvPowerSeries (_ × Fin 2) ℂ_[p]) + MvPowerSeries.X (i, (1 : Fin 2))) ∈
      (Cubical.intHom (valRingCp p) (Cubical.constantCoeff_copies hx (Fin 2))).range := by
  let E (v : Fin 2 × (Φ × Unit)) : Φ × Fin 2 := (v.2.1, v.1)
  let L (i : Φ) := ((MvPowerSeries.X (i, (0 : Fin 2)) : MvPowerSeries (_ × Fin 2) ℂ_[p]) + MvPowerSeries.X (i, (1 : Fin 2)) : MvPowerSeries _ ℂ_[p])
  have hL : HasSubst L := hasSubst_of_constantCoeff_zero (by simp [L])
  have hb (v : Fin 2 × Φ) : block T v = (T v.2).rename (Prod.mk v.1) := by
    simp [block, pull, substAlgHom_apply, rename_eq_subst, Function.comp_def]
  have hb0 : HasSubst (block T) := hasSubst_of_constantCoeff_zero
    (fun v ↦ by rw [hb, constantCoeff_rename, hT])
  have ren (v : Fin 2 × Φ) : rename E (block T v) = Cubical.copies x (Fin 2) v.swap := by
    rw [hb, Cubical.copies, ← eq, rename_rename, rename_rename]
    rfl
  have h := congrArg (rename (R := ℂ_[p]) E) (add j)
  rw [pull, substAlgHom_apply, Cubical.rename_subst E (hasSubst_of_constantCoeff_zero (by simp)),
    Cubical.rename_subst E hb0] at h
  have lhs (i : Φ × Unit) :
      rename E (∑ r : Fin 2, (1 : ℂ_[p]) • (MvPowerSeries.X (r,i) : MvPowerSeries _ ℂ_[p])) = L i.1 := by
    simp [Fin.sum_univ_two, L, E]
  refine ⟨(law j).rename Prod.swap, ?_⟩
  rw [Cubical.intHom_apply, ← rename_map, Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero
    (Cubical.constantCoeff_copies hx (Fin 2))), ← eq, Cubical.subst_rename _ hL]
  simp only [lhs, ren] at h
  exact h.symm

/-- All finite-place readings of the fixed physical parameters are centered. -/
theorem physicalPrimitiveSeries_centered (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] (j : P.Φ s) :
    constantCoeff ((physicalPrimitiveSeries P s j).map
      ((ιₚ (p := p)).comp (physicalIntegralModel P s).F.val.toRingHom)) = 0 := by
  have h : constantCoeff (physicalPrimitiveSeries P s j) = 0 :=
    (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.1 j
  rw [constantCoeff_map, h, map_zero]

/-- At a completely split prime the CM norm similitudes recover the fixed
frame itself as a normalized integral unit in the primitive parameters. -/
theorem physicalPrimitiveFrame_splitIntegralAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (split : SplitsCompletely (P.E s) p) (hit : PhysicalOriginChartsAt P s p) :
    let τ := (ιₚ (p := p)).comp (physicalIntegralModel P s).F.val.toRingHom
    ∃ g : MvPowerSeries (P.Φ s) (valRingCp p), constantCoeff g = 1 ∧
      (physicalPrimitiveFrame P s).map τ = (seriesToCp g).subst (fun j ↦ (physicalPrimitiveSeries P s j).map τ) := by
  classical
  intro τ
  let X (j : P.Φ s) := (physicalPrimitiveSeries P s j).map τ
  have hx := physicalPrimitiveSeries_centered P s p
  have jac : IsUnit (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (X i)).det := by
    rw [physicalPrimitiveSeries_linear P s τ, Matrix.det_one]
    exact isUnit_one
  obtain ⟨y, hy, xy, yx⟩ := exists_subst_inv_of_isUnit_det X hx jac
  have cc : constantCoeff ((physicalPrimitiveFrame P s).map τ) = 1 := by
    rw [constantCoeff_map, (physicalPrimitiveFrame_spec P s).1, map_one]
  let S := Finset.univ.image (fun i : P.Φ s ↦ placeOfEmb (p := p) (ιₚ.comp (Φ i)))
  obtain ⟨sub, disj, cover, _, _⟩ := GeneralLevelSurj.splitsCompletely_cmHalfPlaces_spec split
  apply (exists_integral_frame_unit_and_jetLattice_pow_eq_of_splitCM_similitudes S sub cover disj
    (fun i : P.Φ s ↦ i) (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) cc hx hy xy yx ?_).1
  intro b m hnorm
  have eq : b * star b = (m : 𝓞 (P.E s)) := Subtype.ext hnorm
  obtain ⟨H, _, law⟩ := physicalPrimitiveFrame_similitudesAt P s p hit b m eq
  exact ⟨H.val, law⟩

/-- Membership of the fixed signed basis in the ring of the receiver's
chosen smooth chart, with its own ordering of the marked parameters. -/
theorem physicalPrimitiveFrame_splitChartMem (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (split : SplitsCompletely (P.E s) p) (hit : PhysicalOriginChartsAt P s p) :
    let M := physicalIntegralModel P s
    let B := M.stage.pointedBase p
    let t := fun j : P.Φ s × Unit ↦ (physicalPrimitiveCoordinates P s).scale j.1
    ∀ (pt : MatchedFormalPoint (atGeneric B.uniformisation.expMap) t p (P.Φ s × Unit)),
      (∀ j, pt.param j = (rename (fun i : P.Φ s ↦ (i, ())) (physicalPrimitiveSeries P s j.1)).map
        (ιₚ.comp M.F.val.toRingHom)) →
      MvPowerSeries.map ιₚ (rename (fun i : P.Φ s ↦ (i, ())) ((physicalPrimitiveFrame P s).map M.F.val.toRingHom)) ∈
        (SmoothChart.ofGroupLaw pt.param pt.centered pt.law pt.addition pt.tangent).ring := by
  intro M B t pt hp
  let e := fun i : P.Φ s ↦ (i, ())
  let τ := (ιₚ (p := p)).comp M.F.val.toRingHom
  obtain ⟨g, _, law⟩ := physicalPrimitiveFrame_splitIntegralAt P s p split hit
  refine ⟨g.rename e, ?_⟩
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
  rw [show seriesToCp (g.rename e) = (seriesToCp g).rename e from (rename_map ..).symm,
    Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero pt.centered), ← rename_map, MvPowerSeries.map_map]
  change (seriesToCp g).subst (pt.param ∘ e) = rename e ((physicalPrimitiveFrame P s).map τ)
  change (physicalPrimitiveFrame P s).map τ = (seriesToCp g).subst (fun j ↦ (physicalPrimitiveSeries P s j).map τ) at law
  rw [law, Cubical.rename_subst _ (hasSubst_of_constantCoeff_zero (physicalPrimitiveSeries_centered P s p))]
  exact congrArg (fun z ↦ (seriesToCp g).subst z) (funext fun i ↦ (hp (e i)).trans (rename_map ..).symm)

/-- In any signed trivialization through the integral zero section, the
marked frame has integral coefficients through degree p - 1 at a completely
split prime. The primitive parameter chart can be replaced by any local
smooth chart at the origin in this argument. -/
theorem physicalIntegralModel_splitFrameCoeffsAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (split : SplitsCompletely (P.E s) p) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π := ((CategoryTheory.Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    ∀ (i : G.principal.chart) (hi : LandsIn (G.chart.point 0) (G.principal.line.opens i)),
      LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens i) →
      ∀ d : (P.Φ s × Unit) →₀ ℕ, d.degree < p →
        ‖coeff d ((normalizedOriginFrameUnit G.chart (physicalPrimitiveCoordinates P s).scale hi).val.map
          (ιₚ (p := p)))‖ ≤ 1 := by
  classical
  intro M G B π i hi hit d hd
  obtain ⟨pt, ht, _, ho⟩ := physicalIntegralModel_matchedFormalPoints P s p
  obtain ⟨_, U, read, sim⟩ := physicalIntegralModel_localSimilitudesAt P s p pt ht ho i hit
  let τ := (ιₚ (p := p)).comp M.F.val.toRingHom
  let F := U.map τ
  have readF : (normalizedOriginFrameUnit G.chart (physicalPrimitiveCoordinates P s).scale hi).val.map
      (ιₚ (p := p)) = F := by rw [← read, MvPowerSeries.map_map]
  have cc : constantCoeff F = 1 := by
    rw [← readF, constantCoeff_map]
    exact (congrArg (ιₚ (p := p)) (G.chart.normalizedOriginFrameUnit_constantCoeff _ hi)).trans (map_one _)
  let S := Finset.univ.image (fun i : P.Φ s ↦ placeOfEmb (p := p) (ιₚ.comp (Φ i)))
  obtain ⟨sub, disj, cover, _, _⟩ := GeneralLevelSurj.splitsCompletely_cmHalfPlaces_spec split
  obtain ⟨a, N, norm, pos, _, hz⟩ := exists_normSimilitude_seq_tendsto S sub cover disj
  let ρ (j : ℕ) (x : P.Φ s × Unit) := ιₚ (Φ x.1 (a j : P.E s))
  have lim (x : P.Φ s × Unit) : Filter.Tendsto (fun j ↦ ρ j x) Filter.atTop (nhds 1) :=
    pos x.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [readF, ← show F.rescale 1 = F by rw [rescale_one, RingHom.id_apply]]
  apply WildThetaDisc.norm_coeff_rescale_le_of_normSimilitude_limit cc 1 ρ N lim (by simpa using hz.norm) d
  intro j c hcd
  obtain ⟨H, law⟩ := sim (a j) (N j) (Subtype.ext (norm j))
  have eq : rescale (ρ j) F * (F ^ N j).invOfUnit 1 = coordinatePullback pt.param pt.centered H.val := by
    change rescale (ρ j) F = F ^ N j * coordinatePullback pt.param pt.centered H.val at law
    have ccpow : constantCoeff (F ^ N j) = 1 := by rw [map_pow, cc, one_pow]
    rw [law, mul_right_comm, mul_invOfUnit _ 1 ccpow, one_mul]
  rw [eq]
  let R := SmoothChart.ofGroupLaw pt.param pt.centered pt.law pt.addition pt.tangent
  exact norm_coeff_le_one_of_pderiv_closed (R.ring : Set (MvPowerSeries (P.Φ s × Unit) ℂ_[p])) R.eval_integral R.deriv_mem c
    ((Finsupp.degree_mono hcd).trans_lt hd) _ (SmoothChart.ofGroupLaw_mem _ _ _ _ _ H.val)

/-- The low-degree bound on the actual coefficient-field frame needs only
its signed chart to contain the integral origin. -/
theorem physicalPrimitiveFrame_splitCoeffsAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (split : SplitsCompletely (P.E s) p) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let B := G.pointedBase p
    let π := ((Over.mapPullbackAdj (integralBase M.F.val.toRingHom p)).counit.app G.principal.group).left
    LandsIn ((0 : 𝟙_ _ ⟶ B.scheme).left ≫ π) (G.principal.line.opens (physicalOriginChart P s).val) →
      ∀ d : P.Φ s →₀ ℕ, d.degree < p →
        ‖((ιₚ (p := p)).comp M.F.val.toRingHom) (coeff d (physicalPrimitiveFrame P s))‖ ≤ 1 := by
  intro M G B π hit d hd
  let e := (Equiv.prodPUnit (P.Φ s)).symm.toEmbedding
  have deg : (d.embDomain e).degree < p := by simpa [Finsupp.embDomain_eq_mapDomain] using hd
  have h := physicalIntegralModel_splitFrameCoeffsAt P s p split (physicalOriginChart P s).val
    (physicalOriginChart P s).property hit (d.embDomain e) deg
  rw [← (physicalPrimitiveFrame_spec P s).2, ← rename_map] at h
  change ‖coeff (d.embDomain e) (rename e (((physicalPrimitiveFrame P s).map M.F.val.toRingHom).map ιₚ))‖ ≤ 1 at h
  simp only [coeff_embDomain_rename, coeff_map] at h
  exact h

/-- The ordinary constructor's four split-unit conditions hold at every
completely split reading in the common open of the two fixed charts. -/
theorem physicalPrimitiveFrame_splitUnitAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (split : SplitsCompletely (P.E s) p) (hit : PhysicalOriginChartsAt P s p) :
    ERH.SplitUnitAt ((ιₚ (p := p)).comp (physicalIntegralModel P s).F.val.toRingHom)
      (physicalPrimitiveFrame P s) (physicalPrimitiveSeries P s) := by
  obtain ⟨coords, line⟩ := landsIn_inf.mp hit
  refine ⟨?_, physicalPrimitiveFrame_splitCoeffsAt P s p split line,
    physicalPrimitiveSeries_norm_coeff_le_one P s p coords, ?_⟩
  · rw [(physicalPrimitiveFrame_spec P s).1, map_one, norm_one]
  · have mat : (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (physicalPrimitiveSeries P s i)) = 1 :=
      (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.2
    rw [mat, Matrix.det_one, map_one, norm_one]

/-- At one stage a single nonzero rational integer bounds the exceptions to
all four split-unit conditions, simultaneously over all place embeddings. -/
theorem physicalPrimitiveFrame_cofiniteSplitUnit (P : Parameters k) (s : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ N →
      SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt ((ιₚ (p := p)).comp (physicalIntegralModel P s).F.val.toRingHom)
        (physicalPrimitiveFrame P s) (physicalPrimitiveSeries P s) := by
  obtain ⟨N, nz, hit⟩ := physicalIntegralModel_cofiniteOriginCharts P s
  exact ⟨N, nz, fun p _ _ good split ↦ physicalPrimitiveFrame_splitUnitAt P s p split (hit p good)⟩

/-- The integral formal addition law in the fixed place variables at any
reading in the two physical origin charts. -/
theorem physicalPrimitiveSeries_additionAt (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hit : PhysicalOriginChartsAt P s p) :
      ∀ j : P.Φ s, ((physicalPrimitiveSeries P s j).map
        ((ιₚ (p := p)).comp (physicalIntegralModel P s).F.val.toRingHom)).subst
        (fun i : P.Φ s ↦ (MvPowerSeries.X (i, (0 : Fin 2)) : MvPowerSeries (P.Φ s × Fin 2) ℂ_[p]) +
          MvPowerSeries.X (i, (1 : Fin 2))) ∈
        (Cubical.intHom (valRingCp p)
          (Cubical.constantCoeff_copies (physicalPrimitiveSeries_centered P s p) (Fin 2))).range := by
  obtain ⟨pt, _, hx, _, _⟩ := physicalIntegralModel_matchedPrimitiveParameters P s p
    (landsIn_inf.mp hit).1
  exact addition_in_place_variables pt.param pt.centered pt.law pt.addition _
    (physicalPrimitiveSeries_centered P s p) hx

/-- The integral addition law in the variable order used by the five-copy
frame is defined away from one integer of the physical stage. -/
theorem physicalPrimitiveSeries_cofiniteAddition (P : Parameters k) (s : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ N →
      ∀ j : P.Φ s, ((physicalPrimitiveSeries P s j).map
        ((ιₚ (p := p)).comp (physicalIntegralModel P s).F.val.toRingHom)).subst
        (fun i : P.Φ s ↦ (MvPowerSeries.X (i, (0 : Fin 2)) : MvPowerSeries (P.Φ s × Fin 2) ℂ_[p]) +
          MvPowerSeries.X (i, (1 : Fin 2))) ∈
        (Cubical.intHom (valRingCp p)
          (Cubical.constantCoeff_copies (physicalPrimitiveSeries_centered P s p) (Fin 2))).range := by
  obtain ⟨N, nz, hit⟩ := physicalIntegralModel_cofiniteOriginCharts P s
  exact ⟨N, nz, fun p _ _ good ↦ physicalPrimitiveSeries_additionAt P s p (hit p good)⟩

end ERH.VacuumDescent.CubicalFibreModel

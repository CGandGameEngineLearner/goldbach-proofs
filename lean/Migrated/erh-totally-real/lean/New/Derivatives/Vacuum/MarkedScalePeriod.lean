import New.Derivatives.Vacuum.MarkedThetaConjugation
import New.Derivatives.Vacuum.RealLatticeCovolume
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import Lib.CM.Colmez.FaltingsHeightReindex
import Lib.CM.Colmez.UniformisationPeriodDatum

/-! # The diagonal period matrix of the marked conjugate chart

The columns of the period matrix are indexed by the algebraic coordinates
chosen on the source. After conjugation its rows are permuted by the action
on the CM type. Reindexing the conjugate uniformisation preserves volume.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat NumberField MeasureTheory New New.Arakelov
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem signedCharts_point_zero {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (of (𝓞 L)))}
    (C : SignedCharts σ N F) : C.point 0 = CubicalFibreModel.complexBase σ ≫ N.origin := by
  let π : Over.mk (CubicalFibreModel.complexBase σ) ⟶ Over.mk (𝟙 _) :=
    Over.homMk (CubicalFibreModel.complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

variable {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E]
  {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}

local notation "I" => InfinitePlace E × Unit

omit [NumberField K] in
/-- A specified inverse derivative on a signed chart gives a period datum
for that uniformisation. The Weil period lattice gives the metric scalar one. -/
theorem GeometricFibreChart.isPeriodDatum_of_inverse (G : GeometricFibreChart ι M E)
    {U : M.X.Opens} (w : I → Γ(M.X,U)) (P : Matrix I I ℂ)
    (inv : ∀ x, G.chart.coordinateDeriv w (P.mulVec x) = x) :
    IsPeriodDatum M.group w ι P 1 := by
  let h := Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase ι)
  let u := G.uniformization
  obtain ⟨D, fund, -⟩ := exists_fundamentalDomain u.lattice
  have vol : volume D = ENNReal.ofReal (Real.pi ^ Fintype.card (InfinitePlace E)) := by
    apply covolume_realLattice
    rw [← G.lattice_eq]
    exact fund
  refine ⟨G.chart.expMap, u.lattice, D, ?_, G.toUniformizingChart.surjective,
    G.chart.holomorphic, fund, ?_, fun x i ↦ congrFun (inv x) i, inferInstance, ?_⟩
  · intro x
    rw [G.exp_eq]
    exact (map_eq_zero_iff (complexPointEquiv h) (complexPointEquiv h).injective).trans (u.eq_zero_iff x).symm
  · rw [vol, ENNReal.toReal_ofReal (pow_pos Real.pi_pos _).le]
    simp [Real.pi_ne_zero]
  · intro V _ γ hγ
    let γ' := (complexPointEquiv h).symm.toAddMonoidHom.comp γ
    have eqn (v : V) : (γ' v).left ≫ ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left = (γ v).left := by
      rw [← complexPointEquiv_left h]
      exact congrArg CommaMorphism.left ((complexPointEquiv h).apply_symm_apply (γ v))
    have hol : HolomorphicAt (atGeneric γ') 0 := by
      apply HasGermAt.of_complexFibre h.isPullback (φ := fun v ↦ (γ' v).left)
      · intro v; exact Over.w (γ' v)
      · rw [show (fun v ↦ (γ' v).left ≫ _) = (fun v ↦ (γ v).left) from funext eqn]
        exact hγ
    obtain ⟨F,hF⟩ := u.universal γ' hol
    refine ⟨F,fun v ↦ ?_⟩
    rw [G.exp_eq,AddMonoidHom.comp_apply]
    exact (congrArg (complexPointEquiv h) (hF v)).trans ((complexPointEquiv h).apply_symm_apply _)

omit [NumberField K] in
/-- In algebraic coordinates dual to the chosen scaled source directions, the
transported scale is the inverse derivative at the conjugate fibre. The
period matrix uses the original labels of the algebraic coordinates. -/
theorem SignedCharts.CMTangentMarking.isPeriodDatum_scale
    {σ : ℂ ≃+* ℂ} [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    {C : SignedCharts ι M E}
    {D : GeometricFibreChart (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)}
    [ModuleObj (𝓞 E) M.group] (A : C.CMTangentMarking σ D.chart) (s : InfinitePlace E → ℂ)
    {U : M.X.Opens} (w : InfinitePlace E → Γ(M.X,U)) (hU : LandsIn (C.point 0) U)
    (dual : ∀ x : InfinitePlace E → ℂ, C.coordinateDeriv w (fun p ↦ s p.1 * x p.1) = x) :
    let e := placeEquivOfRingEquiv E σ
    IsPeriodDatum M.group w (σ.toRingHom.comp ι) (Matrix.diagonal (A.scale s ∘ e)) 1 := by
  intro e
  let e' : InfinitePlace E ≃ I := e.trans (Equiv.prodUnique (InfinitePlace E) Unit).symm
  let z := w ∘ e'.symm
  let d : I → ℂ := fun p ↦ A.scale s p.1
  have inv (x : I → ℂ) : D.chart.coordinateDeriv z ((Matrix.diagonal d).mulVec x) = x := by
    let y (j : InfinitePlace E) := σ.symm (x (e' j))
    let v (p : I) := s p.1 * y p.1
    let c := C.exists_cm_tangent_scales σ D.chart A.source_immersive A.target_immersive
      A.source_action A.target_action A.dimension
    have comp := C.map_coordinateDeriv_of_first σ.toRingHom D.chart w hU v _ (c.choose_spec.2 v)
    have right : (fun p : I ↦ σ (v (e.symm p.1,p.2)) * c.choose (e.symm p.1)) =
        (Matrix.diagonal d).mulVec x := by
      funext p
      obtain ⟨j,⟨⟩⟩ := p
      simp [Matrix.mulVec_diagonal, d, CMTangentMarking.scale, v, y, e', e, mul_right_comm]
    have atx := dual y
    change C.coordinateDeriv w v = y at atx
    rw [atx] at comp
    rw [← right]
    funext p
    change D.chart.coordinateDeriv w _ (e'.symm p) = x p
    exact (congrFun comp (e'.symm p)).symm.trans (by simp [y])
  have h := (D.isPeriodDatum_of_inverse z (Matrix.diagonal d) inv).reindex e'
  have coords : z ∘ e' = w := funext fun i ↦ congrArg w (e'.symm_apply_apply i)
  have mat : (Matrix.diagonal d).submatrix e' e' = Matrix.diagonal (A.scale s ∘ e) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.submatrix, Matrix.diagonal, h, d, e']
  exact (congrArg₂ (fun w P ↦ IsPeriodDatum M.group w (σ.toRingHom.comp ι) P 1) coords mat).mp h

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.IntrinsicWeil

open VacuumDescent VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}
  {M : CubicalFibreModel (Spec (of (𝓞 TM.K)))}
  {G : GeometricFibreChart TM.K.val.toRingHom M (P.E s)}
  {μ : (TM.K →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
  {hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom}

/-- Restrict the one-automorphism scale to the actual coefficient field.
Each embedding reads both the geometric period and the prescribed height
table on one and the same conjugate chart. -/
theorem HasMarkedConjugateSections.exists_periodTable
    (marked : HasMarkedConjugateSections TM G TM.K μ hdim)
    {U : M.X.Opens} (w : P.Φ s → Γ(M.X,U)) (hU : LandsIn (G.chart.point 0) U)
    (dual : ∀ x : P.Φ s → ℂ, G.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x) :
    ∃ t : (TM.K →ₐ[ℚ] ℂ) → P.Φ s → ℂ,
      (∀ η i, t η i ≠ 0) ∧ (∀ η i, μ η i = Real.log (‖t η i‖ ^ 2)) ∧
      ∀ η : TM.K →+* ℂ, IsPeriodDatum M.group w η
        (Matrix.diagonal (t (RingHom.equivRatAlgHom TM.K ℂ η))) 1 := by
  have per (η : TM.K →ₐ[ℚ] ℂ) : ∃ t : P.Φ s → ℂ, (∀ i, t i ≠ 0) ∧
      (∀ i, μ η i = Real.log (‖t i‖ ^ 2)) ∧ IsPeriodDatum M.group w η.toRingHom (Matrix.diagonal t) 1 := by
    let σ := liftToEmbedding TM.K.val.toRingHom η.toRingHom
    have extn : σ.toRingHom.comp TM.K.val.toRingHom = η.toRingHom := liftToEmbedding_comp _ _
    obtain ⟨action,T,B,hG,hB,hm⟩ := marked σ
    let := action
    let a := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose
    let D := B.reframe a
    let A := G.tangentMarking_reframe σ B hG hB a hdim
    let e := placeEquivOfRingEquiv (P.E s) σ
    let := T.reframe a
    refine ⟨A.scale TM.s_upper ∘ e, fun i ↦ A.scale_ne TM.hs_upper_ne _, ?_, ?_⟩
    · intro i
      exact ((hm i).trans (congrArg (fun x : TM.K →+* ℂ ↦ μ x.toRatAlgHom i) extn)).symm
    · exact (congrArg (fun x ↦ IsPeriodDatum M.group w x
        (Matrix.diagonal (A.scale TM.s_upper ∘ e)) 1) extn).mp
        (A.isPeriodDatum_scale TM.s_upper w hU dual)
  choose t ht hm hp using per
  exact ⟨t,ht,hm,fun η ↦ hp (RingHom.equivRatAlgHom TM.K ℂ η)⟩

/-- The determinant height of the reciprocity table on the integral group
of the marked section. A chart dual to the upper tangent vectors is needed
only at the native embedding. Its integral index and the stage height retain
their geometric meanings in the receiver's formula. -/
theorem HasMarkedConjugateSections.detHeight (marked : HasMarkedConjugateSections TM G TM.K μ hdim)
    (bottom : BottomCMModelFamily P) {U : M.X.Opens} {w : P.Φ s → Γ(M.X,U)}
    {m : ℤ → Matrix (P.Φ s) (P.Φ s) (of TM.K)} (hw : IsLieChart M.group (genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, G.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → TM.K) ∈ lieLattice M.group w)
    (index_eq : 2 * Real.log ((Submodule.span (𝓞 TM.K) (Set.range fun i : P.Φ s ↦
        (Pi.single i 1 : P.Φ s → TM.K))).toAddSubgroup.relIndex (lieLattice M.group w).toAddSubgroup : ℝ) /
        Module.finrank ℚ TM.K = MarkedCotangent.stageDiscrCorrection P s)
    (stage : faltingsHeight M.group = (Module.finrank P.F (P.E s) : ℝ) * bottom.height P.vacuumBottomCMType) :
    ∑ i : P.Φ s, avgOverComplexEmbs TM.K (fun emb ↦ μ emb i) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * bottom.height P.vacuumBottomCMType +
        MarkedCotangent.stageDiscrCorrection P s := by
  have hU : LandsIn (G.chart.point 0) U := by
    rw [signedCharts_point_zero G.chart]
    exact hw.zero_landsIn (specMap_comp_genericBase TM.K.val.toRingHom)
  obtain ⟨t,ht,hm,hp⟩ := marked.exists_periodTable w hU dual
  simp_rw [hm]
  rw [sum_avgOverComplexEmbs_log_sq_norm_eq hdim hw ht hp integ, index_eq, stage]
  ring

end ERH.IntrinsicWeil

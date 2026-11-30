import New.Derivatives.Vacuum.MarkedCoefficientEmbeddings

/-! # One marked scale table from the coefficient-field embeddings -/

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat NumberField New New.Arakelov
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

/-- On a source frame dual to the algebraic coordinates, the target scale
is the reciprocal of the target coordinate derivative on the same mark. -/
theorem SignedCharts.CMTangentMarking.scale_of_dual
    {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} {σ : ℂ ≃+* ℂ}
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    {C : SignedCharts ι M E}
    {D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)}
    [ModuleObj (𝓞 E) M.group] (A : C.CMTangentMarking σ D) (s : InfinitePlace E → ℂ)
    {U : M.X.Opens} (w : InfinitePlace E → Γ(M.X,U)) (hU : LandsIn (C.point 0) U)
    (dual : ∀ x : InfinitePlace E → ℂ, C.coordinateDeriv w (fun p ↦ s p.1 * x p.1) = x)
    (i : InfinitePlace E) :
    let e := placeEquivOfRingEquiv E σ
    A.scale s (e i) = (D.coordinateDeriv w (Pi.single (e i,()) 1) i)⁻¹ := by
  intro e
  let c := C.exists_cm_tangent_scales σ D A.source_immersive A.target_immersive
    A.source_action A.target_action A.dimension
  let x : InfinitePlace E → ℂ := Pi.single i 1
  let v (p : InfinitePlace E × Unit) := s p.1 * x p.1
  have first := C.map_coordinateDeriv_of_first σ.toRingHom D w hU v _ (c.choose_spec.2 v)
  have src := dual x
  change C.coordinateDeriv w v = x at src
  have dst : (fun p : InfinitePlace E × Unit ↦ σ (v (e.symm p.1,p.2)) * c.choose (e.symm p.1)) =
      A.scale s (e i) • (Pi.single (e i,()) 1 : InfinitePlace E × Unit → ℂ) := by
    funext p
    obtain ⟨j,⟨⟩⟩ := p
    by_cases h : j = e i
    · subst j; simp [v,x,CMTangentMarking.scale,e]
    · have hj : e.symm j ≠ i := fun h' ↦ h (e.symm_apply_eq.mp h')
      simp [v,x,h,hj,Pi.single_apply]
  rw [src] at first
  have hh := congrFun first i
  change σ (x i) = D.coordinateDeriv w _ i at hh
  rw [dst] at hh
  have linear := congrFun ((D.coordinateDeriv w).map_smul (A.scale s (e i)) (Pi.single (e i,()) 1)) i
  apply eq_inv_of_mul_eq_one_left
  simpa [x] using (hh.trans linear).symm

end ERH.VacuumDescent.CubicalFibreModel

namespace ERH.IntrinsicWeil

open VacuumDescent VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}
  {M : CubicalFibreModel (Spec (of (𝓞 TM.K)))}

local notation "E" => P.E s
local notation "I" => P.Φ s

/-- A target fibre at a coefficient-field embedding, with its marked period
lattice and signed line on the specified model. -/
structure EmbeddingCMChart (TM : ThetaModel P s) (M : CubicalFibreModel (Spec (of (𝓞 TM.K))))
    (η : TM.K →ₐ[ℚ] ℂ) where
  [weil : WeilData (WithPlaceEmbedding E
    (CMType.conjBy (liftToEmbedding TM.K.val.toRingHom η.toRingHom)).toPlaceEmbedding)]
  fibre : GeometricFibreChart η.toRingHom M (WithPlaceEmbedding E
    (CMType.conjBy (liftToEmbedding TM.K.val.toRingHom η.toRingHom)).toPlaceEmbedding)

/-- The scale in the target exponential as read in the native algebraic
coordinates, with the mark permuted by the lift of the embedding. -/
def EmbeddingCMChart.tangentScale {η : TM.K →ₐ[ℚ] ℂ} (B : EmbeddingCMChart TM M η)
    {U : M.X.Opens} (w : I → Γ(M.X,U)) (i : I) : ℂ :=
  letI := B.weil
  let τ := liftToEmbedding TM.K.val.toRingHom η.toRingHom
  (B.fibre.chart.coordinateDeriv w (Pi.single (placeEquivOfRingEquiv E τ i,()) 1) i)⁻¹

/-- A chart for each of the finitely many coefficient embeddings suffices
for the action of every complex automorphism. The logarithmic table is
computed from the target derivatives even when two lifts act differently
on the torsion. -/
theorem markedConjugateSections_of_embeddingCharts
    (G : GeometricFibreChart TM.K.val.toRingHom M E)
    [action : ModuleObj (𝓞 E) M.group] (hG : G.IsCMMarked)
    (hdim : SmoothOfRelativeDimension (Fintype.card I) M.group.hom)
    {U : M.X.Opens} {w : I → Γ(M.X,U)} {m : 𝓞 E → Matrix I I (of TM.K)}
    (hw : IsLieChart M.group (genericBase TM.K) U w m)
    (dual : ∀ x : I → ℂ, G.chart.coordinateDeriv w (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (B : ∀ η, EmbeddingCMChart TM M η) (hB : ∀ η, letI := (B η).weil; (B η).fibre.IsCMMarked) :
    (∀ η i, (B η).tangentScale w i ≠ 0) ∧
    HasMarkedConjugateSections TM G TM.K (fun η i ↦ Real.log (‖(B η).tangentScale w i‖ ^ 2)) hdim := by
  let readings (η : TM.K →+* ℂ) (pe : PlaceEmbedding E) (e : I ≃ I) (t : I → ℂ) : Prop :=
    ∃ (_ : WeilData (WithPlaceEmbedding E pe)) (D : GeometricFibreChart η M (WithPlaceEmbedding E pe)),
      D.IsCMMarked ∧ ∀ i, (D.chart.coordinateDeriv w (Pi.single (e i,()) 1) i)⁻¹ = t i
  have compare (σ : ℂ ≃+* ℂ) :
      let η := (σ.toRingHom.comp TM.K.val.toRingHom).toRatAlgHom
      let e := placeEquivOfRingEquiv E σ
      ∃ (T : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
        (D : GeometricFibreChart η.toRingHom M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
        (hD : D.IsCMMarked),
        let a := (existsUnique_conjugateTorsionUnit σ G D hG hD).choose
        let A := G.tangentMarking_reframe σ D hG hD a hdim
        letI := T.reframe a
        ∀ i, A.scale TM.s_upper (e i) = (B η).tangentScale w i := by
    intro η e
    let τ := liftToEmbedding TM.K.val.toRingHom η.toRingHom
    have coeff : τ.toRingHom.comp TM.K.val.toRingHom = σ.toRingHom.comp TM.K.val.toRingHom :=
      liftToEmbedding_comp _ _
    obtain ⟨perm,types⟩ := conjBy_eq_of_markedCMValues (G.markedCMValues_mem hG TM.s_upper hw dual) coeff
    have transfer : readings η.toRingHom (CMType.conjBy τ).toPlaceEmbedding
        (placeEquivOfRingEquiv E τ) ((B η).tangentScale w) :=
      ⟨(B η).weil,(B η).fibre,hB η,fun _ ↦ rfl⟩
    rw [types,perm] at transfer
    obtain ⟨T,D,hD,values⟩ := transfer
    refine ⟨T,D,hD,?_⟩
    let a := (existsUnique_conjugateTorsionUnit σ G D hG hD).choose
    let A := G.tangentMarking_reframe σ D hG hD a hdim
    let := T.reframe a
    have hU : LandsIn (G.chart.point 0) U := by
      rw [signedCharts_point_zero G.chart]
      exact hw.zero_landsIn (specMap_comp_genericBase TM.K.val.toRingHom)
    change ∀ i, A.scale TM.s_upper (e i) = (B η).tangentScale w i
    intro i
    exact (A.scale_of_dual TM.s_upper w hU dual i).trans (values i)
  constructor
  · intro η i
    let σ := liftToEmbedding TM.K.val.toRingHom η.toRingHom
    obtain ⟨T,D,hD,h⟩ := compare σ
    let a := (existsUnique_conjugateTorsionUnit σ G D hG hD).choose
    let A := G.tangentMarking_reframe σ D hG hD a hdim
    let := T.reframe a
    have he : (σ.toRingHom.comp TM.K.val.toRingHom).toRatAlgHom = η :=
      AlgHom.ext fun x ↦ RingHom.congr_fun (liftToEmbedding_comp _ _) x
    have nz := A.scale_ne TM.hs_upper_ne (placeEquivOfRingEquiv E σ i)
    rw [h i,he] at nz
    exact nz
  · intro σ
    obtain ⟨T,D,hD,h⟩ := compare σ
    exact ⟨action,T,D,hG,hD,fun i ↦ congrArg (fun z : ℂ ↦ Real.log (‖z‖ ^ 2)) (h i)⟩

end ERH.IntrinsicWeil

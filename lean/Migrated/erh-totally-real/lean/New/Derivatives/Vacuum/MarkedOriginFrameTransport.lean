import New.Derivatives.Vacuum.GeometricCMJetConjugation
import New.Derivatives.Vacuum.MarkedThetaConjugation

/-! # Conjugate origin points at the scale of the marked differentials -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Space Filter Topology
namespace ERH.VacuumDescent.CubicalFibreModel
open ERH.IntrinsicWeil ERH.PhysicalTransport MvPowerSeries
variable {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E] {ι : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
open New.MarkedFrame PointFn

/-- Restricting the canonical multivariate Taylor point to a line gives the
Taylor arc of that line, for every tangent scale, including zero. -/
private theorem originTaylorArc (C : SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    (v : InfinitePlace E × Unit → ℂ) :
    IsTaylorArc (fun z : ℂ ↦ C.point (z • ((fun p ↦ a p.1) * v)))
      (specMap (alongLine v) ≫ originTaylorPoint C a) := by
  intro U f hf hu
  have h := isTaylorPoint_originTaylorPoint C a (U := U) (by simpa using hu)
  refine ⟨h.1.comp _, (hf (CommRingCat.ofHom (alongLine v)) _ h.1).trans ?_⟩
  refine (h.2 f hf v).trans (congrArg taylorAtZero (funext fun z ↦ ?_))
  apply congrArg (fun u ↦ f _ (C.point u))
  ext p
  simp [Pi.mul_apply, Pi.smul_apply, mul_left_comm]

omit [NumberField K] in
private theorem chart_zero (C : SignedCharts ι M E) : C.point 0 = complexBase ι ≫ M.origin := by
  let q : Over.mk (complexBase ι) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase ι)
  have h : q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := by simp
  change (C.expMap 0).left = (q ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
  rw [map_zero, h]

omit [NumberField K] in
private theorem mapped_origin_zero (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    {E' : Type} [Field E'] [CMType E'] [WeilData E'] (D : SignedCharts (σ.toRingHom.comp ι) M E') :
    specMap σ.toRingHom ≫ C.point 0 = D.point 0 := by
  rw [chart_zero C, chart_zero D, ← Category.assoc]
  exact congrArg (· ≫ M.origin) (Spec.map_comp _ _).symm

private theorem originTaylorPoint_transport_of_rays
    {E' : Type} [Field E'] [CMType E'] [WeilData E']
    (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ) (D : SignedCharts (σ.toRingHom.comp ι) M E')
    (e : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit)
    (a : InfinitePlace E → ℂ) (a' : InfinitePlace E' → ℂ)
    (rays : ∀ n : InfinitePlace E × Unit → ℕ,
      let v := fun i ↦ (n i : ℂ)
      specMap (PowerSeries.map σ.toRingHom) ≫ specMap (alongLine v) ≫ originTaylorPoint C a =
        specMap (alongLine (v ∘ e.symm)) ≫ originTaylorPoint D a') :
    specMap (MvPowerSeries.map σ.toRingHom) ≫ originTaylorPoint C a =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ originTaylorPoint D a' := by
  apply isTaylorPoint_conjugate_of_forall_nat_line σ e (fun p ↦ a p.1) (fun p ↦ a' p.1)
    (isTaylorPoint_originTaylorPoint C a) (isTaylorPoint_originTaylorPoint D a') (mapped_origin_zero C σ D)
  intro U g reg hu hu' n
  let v := fun i ↦ (n i : ℂ)
  have ht := originTaylorArc C a v U g reg (by simpa using hu)
  have ht' := originTaylorArc D a' (v ∘ e.symm) U g reg (by simpa using hu')
  exact (congrArg (PowerSeries.map σ.toRingHom) ht.2.symm).trans
    (((reg (CommRingCat.ofHom (PowerSeries.map σ.toRingHom)) _ ht.1).symm.trans
      (congrArg (g _) (rays n))).trans ht'.2)

/-- At the scale calculated from the two marked CM differentials the formal
origin points agree in every degree. On each natural direction the formal
group doubles, so its first neighbourhood determines its entire arc.
Natural directions detect a multivariate power series in characteristic zero. -/
theorem SignedCharts.CMTangentMarking.originTaylorPoint_transport
    (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (D : SignedCharts (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    [ModuleObj (𝓞 E) M.group] (A : C.CMTangentMarking σ D) (a : InfinitePlace E → ℂ) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let e : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := (placeEquivOfRingEquiv E σ).prodCongr (Equiv.refl Unit)
    specMap (MvPowerSeries.map σ.toRingHom) ≫ originTaylorPoint C a =
      specMap (MvPowerSeries.rename (R := ℂ) e.symm).toRingHom ≫ originTaylorPoint (E := E') D (A.scale a) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit := (placeEquivOfRingEquiv E σ).prodCongr (Equiv.refl Unit)
  let F := C.exists_cm_tangent_scales σ D A.source_immersive A.target_immersive
    A.source_action A.target_action A.dimension
  apply originTaylorPoint_transport_of_rays (E' := E') C σ D e a (A.scale a)
  intro n
  let v := fun q ↦ (n q : ℂ)
  let v' := v ∘ e.symm
  let w := (fun p : InfinitePlace E × Unit ↦ a p.1) * v
  let w' : InfinitePlace E' × Unit → ℂ := (fun p ↦ A.scale a p.1) * v'
  have ht := originTaylorArc C a v
  have ht' : IsTaylorArc (fun z : ℂ ↦ D.point (z • w'))
      (specMap (alongLine v') ≫ originTaylorPoint (E := E') D (A.scale a)) :=
    originTaylorArc (E := E') D (A.scale a) v'
  have tgt : (fun j : InfinitePlace E × Unit ↦ σ (w ((placeEquivOfRingEquiv E σ).symm j.1, j.2)) *
      F.choose ((placeEquivOfRingEquiv E σ).symm j.1)) = w' := by
    funext p
    let j := (placeEquivOfRingEquiv E σ).symm p.1
    change σ (a j * (n (j, p.2) : ℂ)) * F.choose j = (σ (a j) * F.choose j) * (n (j, p.2) : ℂ)
    rw [map_mul, map_natCast, mul_right_comm]
  have tang := F.choose_spec.2 w _ _ ht (tgt.symm ▸ ht')
  have dbl {I : Type} (u : I → ℂ) (z : ℂ) : (2*z) • u = 2 • (z • u) := by
    ext j
    simp [Pi.smul_apply, two_mul, add_mul]
  exact C.map_originTaylorArc_of_tangent σ.toRingHom D (dbl w) (dbl w')
    (zero_smul ℂ w) (zero_smul ℂ w') ht ht' tang

/-- The arithmetic rigidification fixes the constant of the analytic frame.
Consequently transport of the normalized unit gives transport of the actual
basis series, with its original complex value at zero. -/
theorem SignedCharts.originFrameSeries_transport (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    {E' : Type} [Field E'] [CMType E'] [WeilData E'] (D : SignedCharts (σ.toRingHom.comp ι) M E')
    (e : InfinitePlace E × Unit ≃ InfinitePlace E' × Unit)
    (a : InfinitePlace E → ℂ) (a' : InfinitePlace E' → ℂ) {i : M.chart}
    (hi : LandsIn (C.point 0) (M.line.opens i)) (hi' : LandsIn (D.point 0) (M.line.opens i))
    (normed : (normalizedOriginFrameUnit C a hi).val.map σ.toRingHom =
      (normalizedOriginFrameUnit D a' hi').val.rename e.symm) :
    (originFrameSeries C a hi).map σ.toRingHom = (originFrameSeries D a' hi').rename e.symm := by
  have base : specMap σ.toRingHom ≫ complexBase ι = complexBase (σ.toRingHom.comp ι) :=
    (Spec.map_comp _ _).symm
  have hj : LandsIn (complexBase ι) ((M.line.pull M.origin).opens i) :=
    landsIn_preimage.mpr (chart_zero C ▸ hi)
  have hj' := base ▸ hj.comp (specMap σ.toRingHom)
  have nat := M.rigidified.1.1 i (CommRingCat.ofHom σ.toRingHom) (complexBase ι) hj
  change M.rigidification i _ (specMap σ.toRingHom ≫ complexBase ι) = σ _ at nat
  rw [base] at nat
  have val : σ (C.basis 0 i) = D.basis 0 i := by
    apply mul_right_cancel₀ ((M.rigidified.2 i _ _ hj').ne_zero)
    rw [D.rigidified i hj', nat, ← map_mul, C.rigidified i hj, map_one]
  have left : (normalizedOriginFrameUnit C a hi).val = (C.basis 0 i)⁻¹ • originFrameSeries C a hi :=
    IsUnit.unit_spec _
  have right : (normalizedOriginFrameUnit D a' hi').val = (D.basis 0 i)⁻¹ • originFrameSeries D a' hi' :=
    IsUnit.unit_spec _
  simp only [left, right, smul_eq_C_mul, map_mul, map_C, rename_C, map_inv₀] at normed
  rw [show σ.toRingHom (C.basis 0 i) = D.basis 0 i from val] at normed
  exact mul_left_cancel₀ ((map_ne_zero MvPowerSeries.C).mpr (inv_ne_zero (D.nonzero 0 i hi'))) normed

/-- The normalized origin unit restricts to the one-variable basis series
used in the marked division-point comparison. -/
private theorem normalizedFrame_jetRay (C : SignedCharts ι M E) (a : InfinitePlace E → ℂ)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) (n : InfinitePlace E × Unit → ℕ) :
    alongLine (fun j ↦ (n j : ℂ)) (normalizedOriginFrameUnit C a hi).val =
      C.basisTaylor i (jetRay a n) := by
  let z := fun j : InfinitePlace E × Unit ↦ a j.1
  let v := fun j ↦ (n j : ℂ)
  have analytic : AnalyticAt ℂ (fun w ↦ C.basis (z * w) i) 0 :=
    (C.analytic 0 i hi).comp_of_eq ((analyticAt_const (v := z)).mul analyticAt_id) (mul_zero z)
  have raw : alongLine v (originFrameSeries C a hi) =
      taylorAtZero (fun r : ℂ ↦ C.basis (jetRay a n r) i) :=
    (exists_lineTaylor analytic).choose_spec v
  have unit : (normalizedOriginFrameUnit C a hi).val = (C.basis 0 i)⁻¹ • originFrameSeries C a hi :=
    IsUnit.unit_spec _
  rw [unit, smul_eq_C_mul, map_mul, alongLine_C, raw]
  ext d
  simp only [SignedCharts.basisTaylor, PowerSeries.coeff_C_mul, coeff_taylorAtZero]
  have eq : (fun r ↦ C.basis (jetRay a n r) i / C.basis 0 i) =
      (C.basis 0 i)⁻¹ • fun r ↦ C.basis (jetRay a n r) i := by
    funext r
    exact div_eq_inv_mul ..
  rw [eq, iteratedDeriv_const_smul_field, smul_eq_mul]
  ring

/-- The complete frame comparison supplies the quadratic term required by
the rank-one translate theorem, in every natural direction simultaneously. -/
theorem SignedCharts.conjugateOriginRays_of_frame (C : SignedCharts ι M E) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (D : SignedCharts (σ.toRingHom.comp ι) M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    [ModuleObj (𝓞 E) M.group] (A : C.CMTangentMarking σ D) (a : InfinitePlace E → ℂ)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i)) (hi' : LandsIn (D.point 0) (M.line.opens i))
    (frame : (normalizedOriginFrameUnit C a hi).val.map σ.toRingHom =
      (normalizedOriginFrameUnit D (A.scale a) hi').val.rename
        ((placeEquivOfRingEquiv E σ).prodCongr (Equiv.refl Unit)).symm) :
    C.ConjugateOriginRays σ D (placeEquivOfRingEquiv E σ) a (A.scale a) := by
  apply A.originRays a hi
  intro n
  let e := (placeEquivOfRingEquiv E σ).prodCongr (Equiv.refl Unit)
  let n' := n ∘ e.symm
  have h : (alongLine (fun j ↦ (n j : ℂ)) (normalizedOriginFrameUnit C a hi).val).map σ.toRingHom =
      alongLine (fun j ↦ (n' j : ℂ)) (normalizedOriginFrameUnit D (A.scale a) hi').val :=
    alongLine_map_eq_of_map_eq_rename σ e frame _ _ (fun j ↦ by simp [n'])
  have ray := ((congrArg (PowerSeries.map σ.toRingHom) (normalizedFrame_jetRay C a hi n).symm).trans h).trans
    (normalizedFrame_jetRay (E := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) D (A.scale a) hi' n')
  exact (PowerSeries.coeff_map ..).symm.trans (congrArg (PowerSeries.coeff 2) ray)

end ERH.VacuumDescent.CubicalFibreModel

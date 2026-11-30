import New.Derivatives.Vacuum.CMExistentialCocycle
import New.Derivatives.Vacuum.GlobalCMModelToTheta
import New.Derivatives.Vacuum.JointStageRealization
import New.Derivatives.Vacuum.MarkedCoefficientEmbeddings
import New.Derivatives.Vacuum.MarkedDeterminantOnCMVariety
import New.Derivatives.Vacuum.MarkedQuadraticConjugation
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.SignedChartsTraceOneQuadratic
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import New.Derivatives.Vacuum.YuanZhangStageCyclicIndex

/-!
# Per-embedding conjugate `GeometricFibreChart` → `IsPeriodDatum` & `HasMarkedConjugateCharts`

Bridges `SignedCharts.CMTangentMarking.scale` (`MarkedThetaConjugation.lean`) directly to
`New.Arakelov.IsPeriodDatum` (`YuanZhangMarkedBridge.lean` + `FaltingsHeightReindex.lean`),
`ERH.MarkedCotangent.detHeight_of_cmVariety_and_complex_stableProductIso`
(`MarkedDeterminantOnCMVariety.lean`), `YuanZhangStageCyclicIndex.h_idx_of_separatingRows`,
and `carbon-30`'s `hq`-free `ERH.IntrinsicWeil.HasMarkedConjugateCharts`
(`MarkedQuadraticConjugation.lean`), **without** the Record-92 Galois-stable lattice assumption
(`u σ` having lattice `realLattice (P.E s) Unit` at every embedding `σ`).

At each embedding `η : K →+* ℂ` extending to `σ : ℂ ≃+* ℂ`, a conjugate CM-marked chart
`B : GeometricFibreChart η M E'` carries its own conjugate Weil datum `WeilData E'` on
`E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding`, whose period lattice is
`realLattice E' Unit` (the conjugate lattice). Applying `isPeriodDatum_diagonal_one_of_realLattice`
on `E'` and reindexing along `placeEquivOfRingEquiv E σ` proves:

* `isPeriodDatum_diagonal_one_of_conjBy_chart` / `*_at`: diagonal `IsPeriodDatum` with `κ = 1`
  for `t_B τ := (B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹`.
* `cmTangentMarking_reframe_scale_eq` / `*_inv_of_dual` / `isPeriodDatum_cmTangentMarking_scale_of_dual`:
  identifies `A.scale s (e τ) = σ (G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ) * t_B τ`
  (independent of the calibration unit `a`), giving `IsPeriodDatum` directly for `A.scale` under
  the dual normalization `hdual`.
* `markedConjugateCharts_and_isPeriodDatum_of_family`,
  `exists_markedConjugateCharts_and_isPeriodDatum_of_perEmbedding_charts`,
  `rawOneSidedCMThetaConjugation_and_detHeight_of_cmVariety_separatingRows_and_family`, and
  `eventually_hasOneSidedConjugateDatum_of_cmVariety_separatingRows_and_perEmbedding_charts`:
  reusing `MarkedCoefficientEmbeddings.conjBy_eq_of_markedCMValues`, simultaneously discharge
  `IsPeriodDatum`, `HasMarkedConjugateCharts`, `RawOneSidedCMThetaConjugation`, and `hμ_det`
  with ZERO `cube_fib`, ZERO `hq`, ZERO Record 92, and ZERO free `μ` — directly repairing
  Record 92 on `carbon-5`'s `MarkedScaleEquivariance` §7 path.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical

namespace ERH.MarkedTangentPeriodDatum

/-! ## §1. Per-embedding `IsPeriodDatum` and `CMTangentMarking.scale` (Record-92-free) -/

section PerEmbeddingPeriodDatum

private lemma matrix_diagonal_submatrix_equiv {ι ι' R : Type*} [Zero R] [DecidableEq ι]
    [DecidableEq ι'] (t : ι → R) (e : ι' ≃ ι) :
    (Matrix.diagonal t).submatrix e e = Matrix.diagonal (t ∘ e) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.injective.ne hij]

private lemma lieLattice_stable_of_diag_eigenChart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {E : Type} [Field E] [NumberField E] [hMod : ModuleObj (𝓞 E) A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (embE : ι → (E →+* K))
    {V : A.left.Opens} {z : ι → Γ(A.left, V)}
    {m : 𝓞 E → Matrix ι ι (of K)}
    (hz : IsLieChart A (New.Arakelov.genericBase K) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun τ ↦ embE τ (a : E)))
    (a : 𝓞 E) (x : ι → K) (hx : x ∈ New.Arakelov.lieLattice A z) :
    (fun τ ↦ embE τ (a : E) * x τ) ∈ New.Arakelov.lieLattice A z := by
  have hmem := New.Arakelov.lieLattice_mulVec_mem hz a hx
  have heq : (m a).mulVec x = fun τ ↦ embE τ (a : E) * x τ := by
    rw [hm a]
    funext τ
    exact Matrix.mulVec_diagonal (fun τ ↦ embE τ (a : E)) x τ
  rwa [heq] at hmem

/-- **Per-embedding diagonal `IsPeriodDatum` with `κ = 1` from a conjugate CM-marked
`GeometricFibreChart` (Record-92-free):**
uses `B.lattice_eq : B.uniformization.lattice = realLattice E' Unit` on the conjugate CM field
`E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding`, never assuming `realLattice E Unit`
at `σ ∘ K.val`. -/
theorem isPeriodDatum_diagonal_one_of_conjBy_chart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {E : Type} [Field E] [CMType E]
    [hMod : ModuleObj (𝓞 E) M.group]
    (embE : InfinitePlace E → (E →+* K))
    (hembE : ∀ (τ : InfinitePlace E) (x : E), (embE τ x : ℂ) = Φ τ x)
    {V : M.X.Opens} {z : InfinitePlace E → Γ(M.X, V)}
    {m : 𝓞 E → Matrix (InfinitePlace E) (InfinitePlace E) (of K)}
    (hz : IsLieChart M.group (New.Arakelov.genericBase K) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun τ ↦ embE τ (a : E)))
    (σ : ℂ ≃+* ℂ)
    [T : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (B : GeometricFibreChart (σ.toRingHom.comp K.val.toRingHom) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hB : B.IsCMMarked) :
    let e := placeEquivOfRingEquiv E σ
    let t : InfinitePlace E → ℂ := fun τ ↦
      (B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹
    (∀ τ, t τ ≠ 0) ∧
      (∀ τ, B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ ≠ 0) ∧
      New.Arakelov.IsPeriodDatum M.group z (σ.toRingHom.comp K.val.toRingHom)
        (Matrix.diagonal t) 1 := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let eU : InfinitePlace E' × Unit ≃ InfinitePlace E :=
    (Equiv.prodUnique (InfinitePlace E') Unit).trans e.symm
  let η : K →+* ℂ := σ.toRingHom.comp K.val.toRingHom
  let : ModuleObj (𝓞 E') M.group := hMod
  have hz' : IsLieChart M.group (New.Arakelov.genericBase K) V (z ∘ eU)
      (fun a : 𝓞 E' ↦ (m a).submatrix eU eU) :=
    hz.reindex eU
  have hΦ' (q : InfinitePlace E' × Unit) (a : 𝓞 E') :
      η (embE (e.symm q.1) (a.1 : E)) = New.Φ (E := E') q.1 a.1 := by
    change σ ((embE (e.symm q.1) (a.1 : E) : K) : ℂ) =
      @PlaceEmbedding.Φ E _ (CMType.conjBy σ).toPlaceEmbedding q.1 (a.1 : E)
    rw [hembE (e.symm q.1) (a.1 : E), CMType.conjBy_Phi σ (e.symm q.1) (a.1 : E)]
    have he_eq : placeEquivOfRingEquiv E σ (e.symm q.1) = q.1 := e.apply_symm_apply q.1
    rw [he_eq]
  have hm' (a : 𝓞 E') :
      ((m a).submatrix eU eU).map η =
        Matrix.diagonal (fun q : InfinitePlace E' × Unit ↦ New.Φ (E := E') q.1 a.1) := by
    rw [hm a]
    ext q₁ q₂
    by_cases hq : q₁ = q₂
    · subst hq
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.diagonal_apply_eq, eU,
        Equiv.trans_apply, Equiv.prodUnique_apply]
      exact hΦ' q₁ a
    · simp [hq]
  have hp := Variety.isGroupBaseChange_counit (O := 𝓞 E') (New.Arakelov.complexBase η) (A := M.group)
  have hpZ :=
    letI : ModuleObj ℤ M.group := New.instModuleObjInt
    Variety.isGroupBaseChange_counit (O := ℤ) (New.Arakelov.complexBase η) (A := M.group)
  have hfibre_eq (x : ComplexPoint ((Over.pullback (New.Arakelov.complexBase η)).obj M.group)) :
      New.Arakelov.fibrePointEquiv hp x =
        (letI : ModuleObj ℤ M.group := New.instModuleObjInt; complexPointEquiv hpZ x) := by
    apply Over.OverMorphism.ext
    rw [New.Arakelov.fibrePointEquiv_left]
    exact (letI : ModuleObj ℤ M.group := New.instModuleObjInt; complexPointEquiv_left hpZ x).symm
  have hR (a : 𝓞 E') (v : InfinitePlace E' × Unit → ℂ) :
      B.uniformization.expMap
          ((Matrix.diagonal (fun q : InfinitePlace E' × Unit ↦
            New.Φ (E := E') q.1 a.1)).mulVec v) =
        a • B.uniformization.expMap v := by
    apply (New.Arakelov.fibrePointEquiv hp).injective
    rw [New.Arakelov.fibrePointEquiv_smul hp, hfibre_eq, hfibre_eq]
    have hdiag_v :
        (Matrix.diagonal (fun q : InfinitePlace E' × Unit ↦
          New.Φ (E := E') q.1 a.1)).mulVec v =
          fun q ↦ New.Φ (E := E') q.1 a.1 * v q := by
      ext q
      simp [Matrix.mulVec_diagonal]
    rw [hdiag_v]
    exact hB a v
  have hχ : ∀ q₁ q₂ : InfinitePlace E' × Unit, q₁ ≠ q₂ →
      ∃ a : 𝓞 E', New.Φ (E := E') q₁.1 a.1 ≠ New.Φ (E := E') q₂.1 a.1 :=
    New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (E := E') (Equiv.refl (InfinitePlace E'))
  have hdiag := New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice (E := E')
    hz' hp B.uniformization B.lattice_eq
    (fun a q ↦ New.Φ (E := E') q.1 a.1) hm' hR hχ
  have hpt_eq (v : InfinitePlace E' × Unit → ℂ) :
      (New.Arakelov.fibrePointEquiv hp (B.uniformization.expMap v)).left = B.chart.point v := by
    rw [hfibre_eq]
    change ((letI : ModuleObj ℤ M.group := New.instModuleObjInt
      (complexPointEquiv hpZ).toAddMonoidHom.comp B.uniformization.expMap) v).left = _
    rw [← B.exp_eq]
  have ht_eq (q : InfinitePlace E' × Unit) :
      (fderiv ℂ (fun v ↦ PointFn.ofSection ((z ∘ eU) q) (of ℂ)
          (New.Arakelov.fibrePointEquiv hp (B.uniformization.expMap v)).left) 0
          (Pi.single q 1))⁻¹ =
        (B.chart.coordinateDeriv z (Pi.single q 1) (eU q))⁻¹ := by
    congr 1
    have hfun : (fun v ↦ PointFn.ofSection ((z ∘ eU) q) (of ℂ)
          (New.Arakelov.fibrePointEquiv hp (B.uniformization.expMap v)).left) =
        fun v ↦ PointFn.ofSection (z (eU q)) (of ℂ) (B.chart.point v) := by
      funext v
      rw [hpt_eq v]
      rfl
    rw [hfun]
    rfl
  have hre := hdiag.2.reindex eU.symm
  rw [matrix_diagonal_submatrix_equiv] at hre
  have hz_comp : (z ∘ eU) ∘ eU.symm = z := by
    funext τ
    simp
  rw [hz_comp] at hre
  have hdiag_t :
      (fun τ : InfinitePlace E ↦
          (fderiv ℂ (fun v ↦ PointFn.ofSection ((z ∘ eU) (eU.symm τ)) (of ℂ)
              (New.Arakelov.fibrePointEquiv hp (B.uniformization.expMap v)).left) 0
              (Pi.single (eU.symm τ) 1))⁻¹) =
        fun τ : InfinitePlace E ↦ (B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹ := by
    funext τ
    rw [ht_eq (eU.symm τ), eU.apply_symm_apply]
    rfl
  have ht_ne : ∀ τ : InfinitePlace E, (B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹ ≠ 0 := by
    intro τ
    have h0 := hdiag.1 (eU.symm τ)
    change (fderiv ℂ (fun v ↦ PointFn.ofSection ((z ∘ eU) (eU.symm τ)) (of ℂ)
        (New.Arakelov.fibrePointEquiv hp (B.uniformization.expMap v)).left) 0
        (Pi.single (eU.symm τ) 1))⁻¹ ≠ 0 at h0
    rw [ht_eq (eU.symm τ), eU.apply_symm_apply] at h0
    exact h0
  refine ⟨ht_ne, fun τ h0 ↦ ht_ne τ ((congrArg Inv.inv h0).trans inv_zero), ?_⟩
  change New.Arakelov.IsPeriodDatum M.group z η
    (Matrix.diagonal (fun τ ↦ (B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹)) 1
  rw [← hdiag_t]
  exact hre

/-- Variant of `isPeriodDatum_diagonal_one_of_conjBy_chart` parametrized by an explicit embedding
`η : K →+* ℂ` together with an extension `σ : ℂ ≃+* ℂ` satisfying `σ.toRingHom.comp K.val.toRingHom = η`. -/
theorem isPeriodDatum_diagonal_one_of_conjBy_chart_at
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {E : Type} [Field E] [CMType E]
    [hMod : ModuleObj (𝓞 E) M.group]
    (embE : InfinitePlace E → (E →+* K))
    (hembE : ∀ (τ : InfinitePlace E) (x : E), (embE τ x : ℂ) = Φ τ x)
    {V : M.X.Opens} {z : InfinitePlace E → Γ(M.X, V)}
    {m : 𝓞 E → Matrix (InfinitePlace E) (InfinitePlace E) (of K)}
    (hz : IsLieChart M.group (New.Arakelov.genericBase K) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun τ ↦ embE τ (a : E)))
    {η : K →+* ℂ} (σ : ℂ ≃+* ℂ) (hσ : σ.toRingHom.comp K.val.toRingHom = η)
    [T : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (B : GeometricFibreChart η M (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hB : B.IsCMMarked) :
    let e := placeEquivOfRingEquiv E σ
    let t : InfinitePlace E → ℂ := fun τ ↦
      (B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹
    (∀ τ, t τ ≠ 0) ∧
      (∀ τ, B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ ≠ 0) ∧
      New.Arakelov.IsPeriodDatum M.group z η (Matrix.diagonal t) 1 := by
  subst hσ
  exact isPeriodDatum_diagonal_one_of_conjBy_chart embE hembE hz hm σ B hB

/-- **Exact coordinate-ratio formula for `CMTangentMarking.scale` on a reframed conjugate chart:**
for `A := G.tangentMarking_reframe σ B hG hB a hdim`, `A.scale s (e τ)` equals
`σ (G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ) * (B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹`,
completely independent of the calibration unit `a`. -/
theorem cmTangentMarking_reframe_scale_eq
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    [hMod : ModuleObj (𝓞 E) M.group]
    (embE : InfinitePlace E → (E →+* K))
    (hembE : ∀ (τ : InfinitePlace E) (x : E), (embE τ x : ℂ) = Φ τ x)
    {V : M.X.Opens} {z : InfinitePlace E → Γ(M.X, V)}
    {m : 𝓞 E → Matrix (InfinitePlace E) (InfinitePlace E) (of K)}
    (hz : IsLieChart M.group (New.Arakelov.genericBase K) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun τ ↦ embE τ (a : E)))
    (σ : ℂ ≃+* ℂ)
    [T : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (G : GeometricFibreChart K.val.toRingHom M E)
    (B : GeometricFibreChart (σ.toRingHom.comp K.val.toRingHom) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hG : G.IsCMMarked) (hB : B.IsCMMarked) (a : (Ô E)ˣ)
    (hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) M.group.hom)
    (s : InfinitePlace E → ℂ) (τ : InfinitePlace E) :
    let tB := (B.chart.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv E σ τ, ()) 1) τ)⁻¹
    let A := G.tangentMarking_reframe σ B hG hB a hdim
    letI := T.reframe a
    A.scale s (placeEquivOfRingEquiv E σ τ) =
      σ (G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ) * tB := by
  have hper := isPeriodDatum_diagonal_one_of_conjBy_chart (T := T) embE hembE hz hm σ B hB
  have hzero : G.chart.point 0 =
      (0 : Over.mk (New.Arakelov.complexBase K.val.toRingHom) ⟶ M.group).left := by
    change (G.chart.expMap 0).left = _
    rw [map_zero]
  have hU : LandsIn (G.chart.point 0) V := by
    rw [hzero]
    exact hz.zero_landsIn (φ := ofHom K.val.toRingHom)
      (t := New.Arakelov.complexBase K.val.toRingHom) (Spec.map_comp _ _).symm
  intro tB A
  let D := B.reframe a
  let : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) := T.reframe a
  have hn : D.chart.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv E σ τ, ()) 1) τ ≠ 0 :=
    hper.2.1 τ
  have hrat := A.scale_eq_coordinate_ratio s τ z hU τ hn
  rw [hrat, div_eq_mul_inv]
  rfl

/-- Under the dual normalization `∀ τ, G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ = 1`,
`A.scale s (e τ)` coincides with the canonical inverse coordinate derivative
`(B.chart.coordinateDeriv z (Pi.single (e τ, ()) 1) τ)⁻¹`. -/
theorem cmTangentMarking_reframe_scale_eq_inv_of_dual
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    [hMod : ModuleObj (𝓞 E) M.group]
    (embE : InfinitePlace E → (E →+* K))
    (hembE : ∀ (τ : InfinitePlace E) (x : E), (embE τ x : ℂ) = Φ τ x)
    {V : M.X.Opens} {z : InfinitePlace E → Γ(M.X, V)}
    {m : 𝓞 E → Matrix (InfinitePlace E) (InfinitePlace E) (of K)}
    (hz : IsLieChart M.group (New.Arakelov.genericBase K) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun τ ↦ embE τ (a : E)))
    (σ : ℂ ≃+* ℂ)
    [T : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (G : GeometricFibreChart K.val.toRingHom M E)
    (B : GeometricFibreChart (σ.toRingHom.comp K.val.toRingHom) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hG : G.IsCMMarked) (hB : B.IsCMMarked) (a : (Ô E)ˣ)
    (hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) M.group.hom)
    (s : InfinitePlace E → ℂ)
    (hdual : ∀ τ : InfinitePlace E, G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ = 1)
    (τ : InfinitePlace E) :
    let tB := (B.chart.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv E σ τ, ()) 1) τ)⁻¹
    let A := G.tangentMarking_reframe σ B hG hB a hdim
    letI := T.reframe a
    A.scale s (placeEquivOfRingEquiv E σ τ) = tB := by
  have h := cmTangentMarking_reframe_scale_eq (T := T) embE hembE hz hm σ G B hG hB a hdim s τ
  intro tB A
  exact h.trans (by rw [hdual τ, map_one, one_mul])

/-- The full vector duality condition `∀ x, G.chart.coordinateDeriv z (fun p ↦ s p.1 * x p.1) = x`
implies the diagonal single-vector normalization `∀ τ, G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ = 1`. -/
theorem dual_single_of_coordinateDeriv_dual
    {K : IntermediateField ℚ ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    (G : GeometricFibreChart K.val.toRingHom M E)
    {V : M.X.Opens} {z : InfinitePlace E → Γ(M.X, V)}
    {s : InfinitePlace E → ℂ}
    (hdual : ∀ x : InfinitePlace E → ℂ, G.chart.coordinateDeriv z (fun p ↦ s p.1 * x p.1) = x)
    (τ : InfinitePlace E) :
    G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ = 1 := by
  have hvec : (Pi.single (τ, ()) (s τ) : InfinitePlace E × Unit → ℂ) =
      fun p ↦ s p.1 * (Pi.single τ (1 : ℂ) : InfinitePlace E → ℂ) p.1 := by
    ext ⟨p, ⟨⟩⟩
    by_cases hp : p = τ
    · subst hp; simp
    · have hne : (p, ()) ≠ (τ, ()) := fun h ↦ hp (congrArg Prod.fst h)
      simp [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hne]
  rw [hvec, hdual (Pi.single τ 1), Pi.single_eq_same]

/-- Under the dual normalization `hdual`, the tangent-marking scale vector
`τ ↦ A.scale s (placeEquivOfRingEquiv E σ τ)` directly gives a diagonal `IsPeriodDatum` with
`κ = 1` at `σ ∘ K.val`. -/
theorem isPeriodDatum_cmTangentMarking_scale_of_dual
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [WeilData E]
    [hMod : ModuleObj (𝓞 E) M.group]
    (embE : InfinitePlace E → (E →+* K))
    (hembE : ∀ (τ : InfinitePlace E) (x : E), (embE τ x : ℂ) = Φ τ x)
    {V : M.X.Opens} {z : InfinitePlace E → Γ(M.X, V)}
    {m : 𝓞 E → Matrix (InfinitePlace E) (InfinitePlace E) (of K)}
    (hz : IsLieChart M.group (New.Arakelov.genericBase K) V z m)
    (hm : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun τ ↦ embE τ (a : E)))
    (σ : ℂ ≃+* ℂ)
    [T : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (G : GeometricFibreChart K.val.toRingHom M E)
    (B : GeometricFibreChart (σ.toRingHom.comp K.val.toRingHom) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hG : G.IsCMMarked) (hB : B.IsCMMarked) (a : (Ô E)ˣ)
    (hdim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) M.group.hom)
    (s : InfinitePlace E → ℂ)
    (hdual : ∀ τ : InfinitePlace E, G.chart.coordinateDeriv z (Pi.single (τ, ()) (s τ)) τ = 1) :
    let A := G.tangentMarking_reframe σ B hG hB a hdim
    letI := T.reframe a
    New.Arakelov.IsPeriodDatum M.group z (σ.toRingHom.comp K.val.toRingHom)
      (Matrix.diagonal (fun τ ↦ A.scale s (placeEquivOfRingEquiv E σ τ))) 1 := by
  have hper := (isPeriodDatum_diagonal_one_of_conjBy_chart (T := T) embE hembE hz hm σ B hB).2.2
  have hfun :
      (fun τ ↦
        let A := G.tangentMarking_reframe σ B hG hB a hdim
        letI := T.reframe a
        A.scale s (placeEquivOfRingEquiv E σ τ)) =
      fun τ ↦ (B.chart.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv E σ τ, ()) 1) τ)⁻¹ :=
    funext fun τ ↦ cmTangentMarking_reframe_scale_eq_inv_of_dual (T := T) embE hembE hz hm σ G B
      hG hB a hdim s hdual τ
  dsimp only
  rw [hfun]
  exact hper

end PerEmbeddingPeriodDatum

/-! ## §2. Simultaneous discharge of `HasMarkedConjugateCharts`, `RawOneSidedCMThetaConjugation`, and `hμ_det` -/

section JointDischarge

private lemma transport_geometricFibreChart_pe
    {K : Type} [Field K] {η : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    {E : Type} [Field E] [CMType E] [ModuleObj (𝓞 E) M.group]
    {pe₁ pe₂ : PlaceEmbedding E} (hpe : pe₁ = pe₂)
    (T₁ : WeilData (WithPlaceEmbedding E pe₁))
    (B₁ : @GeometricFibreChart K _ η M (WithPlaceEmbedding E pe₁) _ _ T₁)
    (hB₁ : @GeometricFibreChart.IsCMMarked K (WithPlaceEmbedding E pe₁) _ _ _ T₁ η M _ B₁) :
    ∃ (T₂ : WeilData (WithPlaceEmbedding E pe₂))
      (B₂ : @GeometricFibreChart K _ η M (WithPlaceEmbedding E pe₂) _ _ T₂),
      @GeometricFibreChart.IsCMMarked K (WithPlaceEmbedding E pe₂) _ _ _ T₂ η M _ B₂ ∧
      B₂.chart.expMap = B₁.chart.expMap := by
  subst hpe
  exact ⟨T₁, B₁, hB₁, rfl⟩

/-- **Explicit-family simultaneous discharge of `HasMarkedConjugateCharts` and per-embedding
`IsPeriodDatum` (Record-92-free):**
for an explicit family of per-embedding conjugate CM-marked charts `(σ_of η, T_of η, B_of η)`
indexed by `η : TM.K →+* ℂ`, the canonical inverse coordinate derivative
`t η τ := ((B_of η).chart.coordinateDeriv z (Pi.single (e_η τ, ()) 1) τ)⁻¹` simultaneously satisfies
`∀ η τ, t η τ ≠ 0`, `∀ η, IsPeriodDatum M.group z η (Matrix.diagonal (t η)) 1`, and
`HasMarkedConjugateCharts TM G TM.K (fun η τ ↦ Real.log (‖t η.toRingHom τ‖ ^ 2)) hdim`. -/
theorem markedConjugateCharts_and_isPeriodDatum_of_family
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {M : CubicalFibreModel (Spec (of (𝓞 TM.K)))}
    [action : ModuleObj (𝓞 (P.E s)) M.group]
    (G : GeometricFibreChart TM.K.val.toRingHom M (P.E s))
    (hG : G.IsCMMarked)
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom)
    (embE : P.Φ s → (P.E s →+* TM.K))
    (hembE : ∀ (τ : P.Φ s) (x : P.E s), (embE τ x : ℂ) = Φ τ x)
    {V : M.X.Opens} {z : P.Φ s → Γ(M.X, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hz : IsLieChart M.group (New.Arakelov.genericBase TM.K) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ ↦ embE τ (a : P.E s)))
    (hdual : ∀ τ : P.Φ s, G.chart.coordinateDeriv z (Pi.single (τ, ()) (TM.s_upper τ)) τ = 1)
    (σ_of : (TM.K →+* ℂ) → (ℂ ≃+* ℂ))
    (hσ_of : ∀ η : TM.K →+* ℂ, (σ_of η).toRingHom.comp TM.K.val.toRingHom = η)
    (T_of : ∀ η : TM.K →+* ℂ,
      WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_of η)).toPlaceEmbedding))
    (B_of : ∀ η : TM.K →+* ℂ,
      letI := T_of η
      GeometricFibreChart η M
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_of η)).toPlaceEmbedding))
    (hB_of : ∀ η : TM.K →+* ℂ, letI := T_of η; (B_of η).IsCMMarked) :
    let t : (TM.K →+* ℂ) → P.Φ s → ℂ := fun η τ ↦
      letI := T_of η
      ((B_of η).chart.coordinateDeriv z
        (Pi.single (placeEquivOfRingEquiv (P.E s) (σ_of η) τ, ()) 1) τ)⁻¹
    (∀ η τ, t η τ ≠ 0) ∧
      (∀ η : TM.K →+* ℂ, New.Arakelov.IsPeriodDatum M.group z η (Matrix.diagonal (t η)) 1) ∧
      ERH.IntrinsicWeil.HasMarkedConjugateCharts TM G TM.K
        (fun η τ ↦ Real.log (‖t η.toRingHom τ‖ ^ 2)) hdim := by
  intro t
  have hmem : ∀ (τ : P.Φ s) (x : P.E s), Φ τ x ∈ TM.K := fun τ x ↦
    hembE τ x ▸ (embE τ x).property
  have hper_of (η : TM.K →+* ℂ) :
      (∀ τ, t η τ ≠ 0) ∧
      New.Arakelov.IsPeriodDatum M.group z η (Matrix.diagonal (t η)) 1 := by
    have hcore := isPeriodDatum_diagonal_one_of_conjBy_chart_at (T := T_of η)
      embE hembE hz hm (σ_of η) (hσ_of η) (B_of η) (hB_of η)
    exact ⟨hcore.1, hcore.2.2⟩
  refine ⟨fun η τ ↦ (hper_of η).1 τ, fun η ↦ (hper_of η).2, fun σ ↦ ?_⟩
  let η : TM.K →+* ℂ := σ.toRingHom.comp TM.K.val.toRingHom
  obtain ⟨he, hpe⟩ := conjBy_eq_of_markedCMValues hmem (hσ_of η)
  obtain ⟨T, B, hB, hexp⟩ := transport_geometricFibreChart_pe hpe (T_of η) (B_of η) (hB_of η)
  refine ⟨action, T, B, hG, hB, fun τ ↦ ?_⟩
  let a := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  have hscale := cmTangentMarking_reframe_scale_eq_inv_of_dual (T := T) embE hembE hz hm σ G B
    hG hB a hdim TM.s_upper hdual τ
  have hpt : B.chart.point = (B_of η).chart.point := by
    funext v
    change (B.chart.expMap v).left = ((B_of η).chart.expMap v).left
    rw [hexp]
    rfl
  have hderiv : B.chart.coordinateDeriv z (Pi.single (placeEquivOfRingEquiv (P.E s) σ τ, ()) 1) τ =
      (B_of η).chart.coordinateDeriv z
        (Pi.single (placeEquivOfRingEquiv (P.E s) (σ_of η) τ, ()) 1) τ := by
    rw [he]
    change fderiv ℂ (fun w ↦ PointFn.ofSection (z τ) _ (B.chart.point w)) 0 _ =
      fderiv ℂ (fun w ↦ PointFn.ofSection (z τ) _ ((B_of η).chart.point w)) 0 _
    rw [hpt]
    rfl
  dsimp only at hscale ⊢
  rw [hscale, hderiv]
  rfl

/-- **Existential simultaneous discharge of `HasMarkedConjugateCharts` and per-embedding
`IsPeriodDatum` from ONE conjugate CM-marked chart per embedding `η : TM.K →+* ℂ` (Record-92-free):** -/
theorem exists_markedConjugateCharts_and_isPeriodDatum_of_perEmbedding_charts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    {M : CubicalFibreModel (Spec (of (𝓞 TM.K)))}
    [action : ModuleObj (𝓞 (P.E s)) M.group]
    (G : GeometricFibreChart TM.K.val.toRingHom M (P.E s))
    (hG : G.IsCMMarked)
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom)
    (embE : P.Φ s → (P.E s →+* TM.K))
    (hembE : ∀ (τ : P.Φ s) (x : P.E s), (embE τ x : ℂ) = Φ τ x)
    {V : M.X.Opens} {z : P.Φ s → Γ(M.X, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hz : IsLieChart M.group (New.Arakelov.genericBase TM.K) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ ↦ embE τ (a : P.E s)))
    (hdual : ∀ τ : P.Φ s, G.chart.coordinateDeriv z (Pi.single (τ, ()) (TM.s_upper τ)) τ = 1)
    (hB_emb : ∀ η : TM.K →+* ℂ,
      ∃ (σ : ℂ ≃+* ℂ) (_ : σ.toRingHom.comp TM.K.val.toRingHom = η)
        (_ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
        (B : GeometricFibreChart η M (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
        B.IsCMMarked) :
    ∃ t : (TM.K →+* ℂ) → P.Φ s → ℂ,
      (∀ η τ, t η τ ≠ 0) ∧
      (∀ η : TM.K →+* ℂ, New.Arakelov.IsPeriodDatum M.group z η (Matrix.diagonal (t η)) 1) ∧
      ERH.IntrinsicWeil.HasMarkedConjugateCharts TM G TM.K
        (fun η τ ↦ Real.log (‖t η.toRingHom τ‖ ^ 2)) hdim := by
  choose σ_of hσ_of T_of B_of hB_of using hB_emb
  exact ⟨_, markedConjugateCharts_and_isPeriodDatum_of_family TM G hG hdim embE hembE hz hm hdual
    σ_of hσ_of T_of B_of hB_of⟩

/-- **Explicit-family single-stage `RawOneSidedCMThetaConjugation` + `hμ_det` directly from
`P.cmVariety s`, complex stable-product isomorphism, Raynaud separating rows, and per-embedding
conjugate CM-marked charts (ZERO `cube_fib`, ZERO `hq`, ZERO Record 92, ZERO `h_cyc`, ZERO
`SerreTensorHeight`, ZERO `faltingsHeight` assumption, ZERO free `μ`):** -/
theorem rawOneSidedCMThetaConjugation_and_detHeight_of_cmVariety_separatingRows_and_family
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (TM : ERH.ThetaModel P s)
    (M_bot : ERH.BottomCMModelFamily P)
    (D₀ : PrincipalThetaModel TM.K)
    (u₀ : Uniformisation ((Over.pullback (New.Arakelov.complexBase TM.K.val.toRingHom)).obj D₀.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (lat₀ : u₀.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ u₀)
    (G : GeometricFibreChart TM.K.val.toRingHom
      (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)) (P.E s))
    (hGu : G.uniformization = u₀)
    [action : ModuleObj (𝓞 (P.E s))
      (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).group]
    (hG : G.IsCMMarked)
    (hsrc : G.chart.sectionFunction D₀.section = TM.F_vac)
    (e_cm : P.cmVariety s ≅
      (Over.pullback (New.Arakelov.complexBase TM.K.val.toRingHom)).obj D₀.group)
    [New.IsAdditive e_cm.hom]
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    (ε : New.Arakelov.iterProd (P.cmVariety s) (m_pow - 1) ≅
      New.Arakelov.iterProd
        ((Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
          (M_bot.A P.vacuumBottomCMType))
        (Module.finrank P.F (P.E s) * m_pow - 1))
    [New.IsAdditive ε.hom]
    (embE : P.Φ s → (P.E s →+* TM.K))
    (hembE : ∀ (τ : P.Φ s) (x : P.E s), (embE τ x : ℂ) = Φ τ x)
    {V : (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).X.Opens}
    {z : P.Φ s → Γ((D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).X, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hz : IsLieChart
      (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).group
      (New.Arakelov.genericBase TM.K) V z m)
    (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ ↦ embE τ (a : P.E s)))
    (hdual : ∀ τ : P.Φ s, G.chart.coordinateDeriv z (Pi.single (τ, ()) (TM.s_upper τ)) τ = 1)
    (h_eig : ∀ (τ : P.Φ s) (y : TM.K),
      Pi.single τ y ∈ New.Arakelov.lieLattice D₀.group z ↔
        y ∈ (algebraMap (𝓞 TM.K) TM.K).range)
    (h_rows : ∀ Q : Ideal (𝓞 TM.K), Q.IsMaximal →
      ERH.MarkedCotangent.HasSeparatingRowsAt embE (New.Arakelov.lieLattice D₀.group z)
        (letI : ModuleObj (𝓞 (P.E s)) D₀.group := action;
          lieLattice_stable_of_diag_eigenChart embE hz hm) Q)
    (σ_of : (TM.K →+* ℂ) → (ℂ ≃+* ℂ))
    (hσ_of : ∀ η : TM.K →+* ℂ, (σ_of η).toRingHom.comp TM.K.val.toRingHom = η)
    (T_of : ∀ η : TM.K →+* ℂ,
      WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_of η)).toPlaceEmbedding))
    (B_of : ∀ η : TM.K →+* ℂ,
      letI := T_of η
      GeometricFibreChart η
        (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers))
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_of η)).toPlaceEmbedding))
    (hB_of : ∀ η : TM.K →+* ℂ, letI := T_of η; (B_of η).IsCMMarked) :
    let powers' : HasMarkedThetaPowers (E := P.E s) D₀ G.uniformization := hGu.symm ▸ powers
    let t : (TM.K →+* ℂ) → P.Φ s → ℂ := fun η τ ↦
      letI := T_of η
      ((B_of η).chart.coordinateDeriv z
        (Pi.single (placeEquivOfRingEquiv (P.E s) (σ_of η) τ, ()) 1) τ)⁻¹
    let μ : (TM.K →ₐ[ℚ] ℂ) → P.Φ s → ℝ := fun η τ ↦ Real.log (‖t η.toRingHom τ‖ ^ 2)
    (∀ η τ, t η τ ≠ 0) ∧
      (∀ η : TM.K →+* ℂ, New.Arakelov.IsPeriodDatum D₀.group z η (Matrix.diagonal (t η)) 1) ∧
      ERH.IntrinsicWeil.HasMarkedConjugateCharts TM G TM.K μ powers'.relativeDimension ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s TM.s_upper TM.K μ ∧
      ∑ τ : P.Φ s, New.avgOverComplexEmbs TM.K (fun η ↦ μ η τ) =
        2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
          ERH.MarkedCotangent.stageDiscrCorrection P s := by
  intro powers' t μ
  let law := D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers
  obtain ⟨ht_ne, hper, hcharts⟩ :=
    markedConjugateCharts_and_isPeriodDatum_of_family TM G hG powers'.relativeDimension
      embE hembE hz hm hdual σ_of hσ_of T_of B_of hB_of
  have hraw : ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s TM.s_upper TM.K μ :=
    ERH.IntrinsicWeil.rawOneSidedCMThetaConjugation_of_cmMarked_charts TM law G TM.K μ
      D₀.isSection hsrc powers' hcharts
  let : ModuleObj ℤ D₀.group := New.instModuleObjInt
  have hz_int : IsLieChart D₀.group (New.Arakelov.genericBase TM.K) V z
      (fun n : ℤ ↦ m (n : 𝓞 (P.E s))) :=
    hz.restrictInt action
  have h_single : ∀ τ : P.Φ s,
      (Pi.single τ 1 : P.Φ s → TM.K) ∈ New.Arakelov.lieLattice D₀.group z :=
    fun τ ↦ (h_eig τ 1).2 ⟨1, map_one _⟩
  have h_fg : (New.Arakelov.lieLattice D₀.group z).FG :=
    New.Arakelov.lieLattice_fg powers'.relativeDimension hz_int
  have h_idx := ERH.MarkedCotangent.h_idx_of_separatingRows P s embE hembE
    (New.Arakelov.lieLattice D₀.group z) h_fg
    (letI : ModuleObj (𝓞 (P.E s)) D₀.group := action;
      lieLattice_stable_of_diag_eigenChart embE hz hm) h_rows h_eig
  have hμ_det : ∑ τ : P.Φ s, New.avgOverComplexEmbs TM.K (fun η ↦ μ η τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s :=
    ERH.MarkedCotangent.detHeight_of_cmVariety_and_complex_stableProductIso P s M_bot μ e_cm
      powers'.relativeDimension hz_int (t := fun η τ ↦ t η.toRingHom τ)
      (fun η τ ↦ ht_ne η.toRingHom τ) (fun _ _ ↦ rfl) hper h_single h_idx hm_pow ε
  exact ⟨ht_ne, hper, hcharts, hraw, hμ_det⟩

/-- **Eventual-stage `ERH.HasOneSidedConjugateDatum` constructor (ZERO `cube_fib`, ZERO `hq`,
ZERO Record 92, ZERO `h_cyc`, ZERO `SerreTensorHeight`, ZERO `faltingsHeight` assumption,
ZERO free `μ`):** -/
theorem eventually_hasOneSidedConjugateDatum_of_cmVariety_separatingRows_and_perEmbedding_charts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {s₁ : ℕ}
    (h_stage : ∀ s : ℕ, s₁ ≤ s →
      ∃ (D₀ : PrincipalThetaModel (TM s).K)
        (u₀ : Uniformisation ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj D₀.group)
          (InfinitePlace (P.E s) × Unit → ℂ))
        (lat₀ : u₀.lattice = realLattice (P.E s) Unit)
        (powers : HasMarkedThetaPowers (E := P.E s) D₀ u₀)
        (G : GeometricFibreChart (TM s).K.val.toRingHom
          (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)) (P.E s))
        (_ : G.uniformization = u₀)
        (action : ModuleObj (𝓞 (P.E s))
          (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).group)
        (_ : letI := action; G.IsCMMarked)
        (_ : G.chart.sectionFunction D₀.section = (TM s).F_vac)
        (e_cm : P.cmVariety s ≅
          (Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj D₀.group)
        (_ : New.IsAdditive e_cm.hom)
        (m_pow : ℕ) (_ : 0 < m_pow)
        (ε : New.Arakelov.iterProd (P.cmVariety s) (m_pow - 1) ≅
          New.Arakelov.iterProd
            ((Over.pullback (New.Arakelov.complexBase (M_bot.embK P.vacuumBottomCMType))).obj
              (M_bot.A P.vacuumBottomCMType))
            (Module.finrank P.F (P.E s) * m_pow - 1))
        (_ : New.IsAdditive ε.hom)
        (embE : P.Φ s → (P.E s →+* (TM s).K))
        (_ : ∀ (τ : P.Φ s) (x : P.E s), (embE τ x : ℂ) = Φ τ x)
        (V : (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).X.Opens)
        (z : P.Φ s → Γ((D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).X, V))
        (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of (TM s).K))
        (hz : letI := action
          IsLieChart (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).group
            (New.Arakelov.genericBase (TM s).K) V z m)
        (hm : ∀ a : 𝓞 (P.E s), m a = Matrix.diagonal (fun τ ↦ embE τ (a : P.E s)))
        (_ : ∀ τ : P.Φ s, G.chart.coordinateDeriv z (Pi.single (τ, ()) ((TM s).s_upper τ)) τ = 1)
        (_ : ∀ (τ : P.Φ s) (y : (TM s).K),
          Pi.single τ y ∈ New.Arakelov.lieLattice D₀.group z ↔
            y ∈ (algebraMap (𝓞 (TM s).K) (TM s).K).range)
        (_ : ∀ Q : Ideal (𝓞 (TM s).K), Q.IsMaximal →
          ERH.MarkedCotangent.HasSeparatingRowsAt embE (New.Arakelov.lieLattice D₀.group z)
            (letI : ModuleObj (𝓞 (P.E s)) D₀.group := action;
              lieLattice_stable_of_diag_eigenChart embE hz hm) Q)
        (σ_of : ((TM s).K →+* ℂ) → (ℂ ≃+* ℂ))
        (_ : ∀ η, (σ_of η).toRingHom.comp (TM s).K.val.toRingHom = η)
        (T_of : ∀ η : (TM s).K →+* ℂ,
          WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_of η)).toPlaceEmbedding))
        (B_of : ∀ η : (TM s).K →+* ℂ,
          letI := T_of η
          GeometricFibreChart η
            (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers))
            (WithPlaceEmbedding (P.E s) (CMType.conjBy (σ_of η)).toPlaceEmbedding)),
        (∀ η, letI := action; letI := T_of η; (B_of η).IsCMMarked) ∧
        ∀ (σ : ℂ ≃+* ℂ) (_ : P.PreservesCMType s σ) (g : P.E s ≃ₐ[P.F] P.E s)
          (τ₁ τ₂ : P.Φ s), (∀ x : P.E s, σ (Φ τ₁ x) = Φ τ₂ (g x)) →
          ∃ u : (TM s).K, u ≠ 0 ∧ |(Algebra.norm ℚ u : ℝ)| = 1 ∧
            ∀ η : (TM s).K →ₐ[ℚ] ℂ,
              let t (η' : (TM s).K →+* ℂ) (τ : P.Φ s) : ℂ :=
                letI := T_of η'
                ((B_of η').chart.coordinateDeriv z
                  (Pi.single (placeEquivOfRingEquiv (P.E s) (σ_of η') τ, ()) 1) τ)⁻¹
              ‖t (σ.toRingHom.comp η.toRingHom) τ₂‖ = ‖η u‖ * ‖t η.toRingHom τ₁‖) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  have h_mu (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ τ : P.Φ s, New.avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨D₀, u₀, lat₀, powers, G, hGu, action, hG, hsrc, e_cm, hAdd_cm, m_pow, hm_pow,
        ε, hAdd_ε, embE, hembE, V, z, m, hz, hm, hdual, h_eig, h_rows,
        σ_of, hσ_of, T_of, B_of, hB_of, h_eqv⟩ := h_stage s hs
      let : ModuleObj (𝓞 (P.E s))
        (D₀.model (D₀.parallelogramLaw_of_markedThetaPowers P s u₀ lat₀ powers)).group := action
      obtain ⟨ht_ne, -, -, hraw, hμ_det⟩ :=
        rawOneSidedCMThetaConjugation_and_detHeight_of_cmVariety_separatingRows_and_family
          (TM s) M_bot D₀ u₀ lat₀ powers G hGu hG hsrc e_cm hm_pow ε embE hembE hz hm hdual
          h_eig h_rows σ_of hσ_of T_of B_of hB_of
      let t (η : (TM s).K →+* ℂ) (τ : P.Φ s) : ℂ :=
        letI := T_of η
        ((B_of η).chart.coordinateDeriv z
          (Pi.single (placeEquivOfRingEquiv (P.E s) (σ_of η) τ, ()) 1) τ)⁻¹
      let μ (η : (TM s).K →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ := Real.log (‖t η.toRingHom τ‖ ^ 2)
      have hμ_const : ∀ τ₁ τ₂ : P.Φ s,
          New.avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₁) =
            New.avgOverComplexEmbs (TM s).K (fun η ↦ μ η τ₂) :=
        ERH.MarkedCotangent.avgOverComplexEmbs_const_of_stagePlace_normOne_equivariant P s
          (fun η τ ↦ t η.toRingHom τ) (fun η τ ↦ ht_ne η.toRingHom τ) h_eqv
      exact ⟨μ, fun _ ↦
        ⟨ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
          P s M_bot hAvg μ hμ_const hμ_det, hraw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using h_mu
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) (fun s ↦ (TM s).K) μ
    (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end JointDischarge

/-! ## §3. Zero-Order-to-Labelled-Jet Transport on Existentially Chosen Frames & M0 `canonicalCMStageOver` -/

section ExistentialFrameJetTransport

private lemma geometricFibreChart_sectionFunction_ne_zero
    {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E]
    {D₀ : PrincipalThetaModel K} (law : D₀.line.picClass.ParallelogramLaw)
    {η : K →+* ℂ} (C : GeometricFibreChart η (D₀.model law) E) :
    C.chart.sectionFunction D₀.section ≠ 0 := by
  let _ : ModuleObj ℤ D₀.group := New.instModuleObjInt
  have surj := (markedExpMapOfBaseChange_spec (M := D₀.model law)
    (Variety.isGroupBaseChange_counit (A := D₀.group) (O := ℤ) (complexBase η))
    C.uniformization).2.2
  obtain ⟨z, i, hi, hv⟩ := D₀.exists_nonzero_complex_reading C.chart.expMap (C.exp_eq.symm ▸ surj)
  intro h
  have hz : C.chart.sectionFunction D₀.section z = 0 := congrFun h z
  rw [C.chart.sectionFunction_eq D₀.isSection hi] at hz
  exact mul_ne_zero (C.chart.nonzero z i hi) hv hz

private lemma geometricFibreChart_cm_expMap_eq
    {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 E) M.group]
    (G : GeometricFibreChart ι M E) (hG : G.IsCMMarked) (a : 𝓞 E)
    (z : InfinitePlace E × Unit → ℂ) :
    let base := Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase ι) (A := M.group)
    let c := (Over.mapPullbackAdj (complexBase ι)).counit.app M.group
    G.uniformization.expMap (cmActionFock E Unit a z) =
      G.uniformization.expMap z ≫ base.pointEquiv.symm (c ≫ (a • 𝟙 M.group)) := by
  intro base c
  have h1 : G.uniformization.expMap (cmActionFock E Unit a z) = a • G.uniformization.expMap z := by
    apply base.pointEquiv.injective
    apply (cancel_epi (complexBaseIso ι).hom).1
    rw [map_smul, ModuleObj.comp_smul]
    exact hG a z
  rw [h1]
  apply base.pointEquiv.injective
  have h_comp : base.pointEquiv (G.uniformization.expMap z ≫ base.pointEquiv.symm (c ≫ (a • 𝟙 M.group))) =
      base.pointEquiv (G.uniformization.expMap z) ≫ (a • 𝟙 M.group) := by
    change (Over.map (complexBase ι)).map (G.uniformization.expMap z ≫
        base.pointEquiv.symm (c ≫ (a • 𝟙 M.group))) ≫ c = _
    rw [Functor.map_comp, Category.assoc]
    have hap : (Over.map (complexBase ι)).map (base.pointEquiv.symm (c ≫ (a • 𝟙 M.group))) ≫ c =
        c ≫ (a • 𝟙 M.group) := base.pointEquiv.apply_symm_apply _
    rw [hap, ← Category.assoc]
    rfl
  rw [h_comp, map_smul, ModuleObj.comp_smul, Category.comp_id]

private lemma geometricFibreChart_cm_point_eq
    {K E : Type} [Field K] [NumberField K] [Field E] [CMType E] [WeilData E]
    {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 E) M.group]
    (C : GeometricFibreChart ι M E) (hC : C.IsCMMarked) (a : 𝓞 E)
    (z : InfinitePlace E × Unit → ℂ) :
    C.chart.point z ≫ (a • 𝟙 M.group).left = C.chart.point (cmActionFock E Unit a z) := by
  have h1 := congrArg Over.Hom.left (hC a z)
  have h2 : (a • markedExpMap (M := M) C.uniformization z).left =
      (markedExpMap (M := M) C.uniformization z).left ≫ (a • 𝟙 M.group).left := by
    rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
  rw [h2] at h1
  change (C.chart.expMap z).left ≫ (a • 𝟙 M.group).left =
    (C.chart.expMap (cmActionFock E Unit a z)).left
  rw [C.exp_eq]
  exact h1.symm

private lemma isRankOneVacuumJetConj_of_cmTangentMarking_traceOne_aux
    {E : Type} [Field E] [CMType E] [WeilData E]
    {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 E) M.group]
    (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (G : GeometricFibreChart ι M E)
    (D : GeometricFibreChart (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding))
    (hG : G.IsCMMarked) (hD : D.IsCMMarked)
    (h_law : HasTraceOnePicardLaw (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) G.uniformization.expMap))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : G.chart.sectionFunction S ≠ 0) (hS₂_ne : D.chart.sectionFunction S ≠ 0)
    (A : G.chart.CMTangentMarking σ D.chart)
    (s₀ : InfinitePlace E → ℂ)
    (centres : G.chart.MatchesDivisionCentres σ D.chart) :
    let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
    let t : InfinitePlace E' → ℂ := fun w ↦ A.scale s₀ w
    ∃ F : 𝒮 (stdSpace E' Unit),
      F ∈ (stdSpace E' Unit).finitePart ∧
      ∀ x : Unit → 𝔸f E,
        @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
          E' _ _ W (stdSpace E' Unit) (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv E σ) s₀ t
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          ((stdSpace E' Unit).ϱ (finVec x) F) := by
  let E' := WithPlaceEmbedding E (CMType.conjBy σ).toPlaceEmbedding
  let e : InfinitePlace E ≃ InfinitePlace E' := placeEquivOfRingEquiv E σ
  let : ModuleObj (𝓞 E') M.group := ‹ModuleObj (𝓞 E) M.group›
  let t : InfinitePlace E' → ℂ := fun w ↦ A.scale s₀ w
  have h1plus (z : InfinitePlace E × Unit → ℂ) :
      cmActionFock E Unit (1 + traceOneStarInt E) z =
        z + cmActionFock E Unit (traceOneStarInt E) z := by
    ext p; simp [cmActionFock_apply]
  have h1plus' (z : InfinitePlace E' × Unit → ℂ) :
      cmActionFock E' Unit (1 + ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩) z =
        z + cmActionFock E' Unit ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩ z := by
    ext p
    let b' : E' := (traceOneStarInt E : E)
    change Φ p.1 ((1 : E') + b') * z p = z p + Φ p.1 b' * z p
    rw [map_add, map_one, add_mul, one_mul]
  have h_first : ∀ (n : InfinitePlace E × Unit → ℕ) (t₁ t₂),
      IsTaylorArc (fun z : ℂ ↦ G.chart.point (z • ((fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ)))) t₁ →
      IsTaylorArc (fun z : ℂ ↦ D.chart.point (z • ((fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ)))) t₂ →
      specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t₁ =
        specMap (FormalRay.trunc 2) ≫ t₂ := by
    intro n t₁ t₂ ht₁ ht₂
    let w (p : InfinitePlace E × Unit) : ℂ := s₀ p.1 * (n p : ℂ)
    have core := (G.chart.exists_cm_tangent_scales σ D.chart A.source_immersive A.target_immersive
      A.source_action A.target_action A.dimension).choose_spec.2 w
    have hfun₁ : (fun z : ℂ ↦ G.chart.point (z • w)) =
        fun z : ℂ ↦ G.chart.point (z • ((fun p ↦ s₀ p.1) * fun p ↦ (n p : ℂ))) := rfl
    let sc := (G.chart.exists_cm_tangent_scales σ D.chart A.source_immersive A.target_immersive
      A.source_action A.target_action A.dimension).choose
    have hfun₂ : (fun z : ℂ ↦ D.chart.point (z • fun j : InfinitePlace E' × Unit ↦
        σ (w (e.symm j.1, j.2)) * sc (e.symm j.1))) =
        fun z : ℂ ↦ D.chart.point (z • ((fun q ↦ t q.1) * fun q ↦ (n (e.symm q.1, q.2) : ℂ))) := by
      funext z
      apply congrArg D.chart.point
      funext q
      change z * (σ (s₀ (e.symm q.1) * (n (e.symm q.1, q.2) : ℂ)) * sc (e.symm q.1)) =
        z * ((σ (s₀ (e.symm q.1)) * sc (e.symm q.1)) * (n (e.symm q.1, q.2) : ℂ))
      rw [map_mul, map_natCast]
      ring
    exact core t₁ t₂ (hfun₁.symm ▸ ht₁) (hfun₂.symm ▸ ht₂)
  obtain ⟨c, -, hJ⟩ :=
    G.chart.exists_isJetConjugateToPi_of_hasTraceOnePicardLaw_firstOrder_and_divisionPhases σ
      G.uniformization (geometricFibreChart_cm_expMap_eq G hG (traceOneStarInt E)) h_law D.chart
      (geometricFibreChart_cm_point_eq G hG (traceOneStarInt E))
      (fun z ↦ by rw [← h1plus z]; exact geometricFibreChart_cm_point_eq G hG (1 + traceOneStarInt E) z)
      (geometricFibreChart_cm_point_eq (E := E') D hD ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩)
      (fun z ↦ by
        rw [← h1plus' z]
        exact geometricFibreChart_cm_point_eq (E := E') D hD
          (1 + ⟨(traceOneStarInt E : E), (traceOneStarInt E).2⟩) z)
      hS hS₁_ne hS₂_ne s₀ t (β_ad := AddMonoidHom.id (𝔸f E))
      (fun hu ↦ hu)
      (fun {u} hu ↦ centres.map_semichar G.chart σ D.chart u hu)
      (fun x y ↦ hsd (stdLattice.half * star y ⬝ᵥ x))
      h_first (centres.phases G.chart σ D.chart)
  exact ⟨c • (stdSpace E' Unit).vacElem,
    (stdSpace E' Unit).finitePart.smul_mem c Space.vacElem_mem_finitePart, hJ⟩

/-- **Zero-order-to-labelled-jet transport on `carbon-30`'s existentially chosen CM-marked frame
(`EF-PLAN-002 · C-CONJ-JETS`):**
Combines `SignedCharts.exists_isJetConjugateToPi_of_hasTraceOnePicardLaw_firstOrder_and_divisionPhases`
(`SignedChartsTraceOneQuadratic.lean`), 1st-order `SignedCharts.CMTangentMarking` (`A.scale s₀`), and
0-th-order `SignedCharts.MatchesDivisionCentres` (`centres.phases` + `centres.map_semichar`) to
produce `ERH.IntrinsicWeil.IsRankOneVacuumJetConj` directly — **ZERO `hq`, ZERO `hsemi`, ZERO
`B₁/B₂/G₁/G₂/x₀/xγ/h_rosati`, ZERO bottom-descent `(π₀, b₀, q)`, ZERO `uniformGaussianRate`!** -/
theorem isRankOneVacuumJetConj_of_cmTangentMarking_traceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (G : GeometricFibreChart ι M (P.E s))
    (D : GeometricFibreChart (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hG : G.IsCMMarked) (hD : D.IsCMMarked)
    (h_law : HasTraceOnePicardLaw (E := P.E s)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) G.uniformization.expMap))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : G.chart.sectionFunction S ≠ 0) (hS₂_ne : D.chart.sectionFunction S ≠ 0)
    (A : G.chart.CMTangentMarking σ D.chart)
    (s₀ : P.Φ s → ℂ)
    (centres : G.chart.MatchesDivisionCentres σ D.chart) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ t : InfinitePlace E' → ℂ,
      (∀ w, t w = A.scale s₀ w) ∧
      @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W t :=
  ⟨fun w ↦ A.scale s₀ w, fun _ ↦ rfl,
    isRankOneVacuumJetConj_of_cmTangentMarking_traceOne_aux σ hsd G D hG hD h_law hS hS₁_ne hS₂_ne
      A s₀ centres⟩

/-- **Bottom-descent-free `IsExistentialCosetTransition` directly from `CMTangentMarking` +
`MatchesDivisionCentres` + `HasTraceOnePicardLaw`:**
connects `C-CONJ-JETS` directly to `carbon-19`'s `CMExistentialCocycle.IsExistentialCosetTransition`
and `carbon-30`'s `C-CONJ-MAPS` on the existentially chosen frame `(W, D)`! -/
theorem isExistentialCosetTransition_of_cmTangentMarking_traceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (σ : ℂ ≃+* ℂ)
    [W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)]
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (G : GeometricFibreChart ι M (P.E s))
    (D : GeometricFibreChart (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hG : G.IsCMMarked) (hD : D.IsCMMarked)
    (h_law : HasTraceOnePicardLaw (E := P.E s)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) G.uniformization.expMap))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : G.chart.sectionFunction S ≠ 0) (hS₂_ne : D.chart.sectionFunction S ≠ 0)
    (A : G.chart.CMTangentMarking σ D.chart)
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (centres : G.chart.MatchesDivisionCentres σ D.chart) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ t : InfinitePlace E' → ℂ,
      (∀ w, t w = A.scale s₀ w) ∧
      ERH.CMReciprocityTransport.IsExistentialCosetTransition P s s₀ σ W t := by
  obtain ⟨t, ht_eq, hJ⟩ := isRankOneVacuumJetConj_of_cmTangentMarking_traceOne σ hsd G D hG hD
    h_law hS hS₁_ne hS₂_ne A s₀ centres
  exact ⟨t, ht_eq, hsd,
    fun z hz ↦ centres.map_semichar G.chart σ D.chart (fun _ : Unit ↦ z) (fun _ ↦ hz),
    fun w ↦ by rw [ht_eq w]; exact A.scale_ne hs₀ w, hJ⟩

/-- **Calibrated reframing constructor of `IsExistentialCosetTransition` on any CM-marked
conjugate chart `(T, B, hB)` with torsion-calibration unit `a : (Ô (P.E s))ˣ`:**
reframes `D := B.reframe a`, `W := T.reframe a`, and discharges `MatchesDivisionCentres`, `hsemi`,
`h_phases`, and all-order labelled jet conjugation from ONLY `ha` (conjugate torsion action by `a`) +
`hsd` on `T.reframe a` + `HasTraceOnePicardLaw`! -/
theorem isExistentialCosetTransition_of_reframed_geometricCharts_traceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (G : GeometricFibreChart ι M (P.E s))
    (B : @GeometricFibreChart K _ (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ T)
    (hG : G.IsCMMarked)
    (hB : letI := T; B.IsCMMarked)
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom)
    (h_law : HasTraceOnePicardLaw (E := P.E s)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) G.uniformization.expMap))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : G.chart.sectionFunction S ≠ 0)
    (a : (Ô (P.E s))ˣ)
    (ha : ∀ x : Unit → 𝔸f (P.E s),
      specMap σ.toRingHom ≫ (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
        (@markedTorsionPoint (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          K _ _ T _ (σ.toRingHom.comp ι) M B.uniformization B.lattice_eq
          (torsionClass (a.val.val • x))).left)
    (hS₂_ne : letI := T.reframe a
      (@GeometricFibreChart.reframe (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
        K _ _ T _ (σ.toRingHom.comp ι) M B a).chart.sectionFunction S ≠ 0)
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ (T.reframe a) z) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let D := @GeometricFibreChart.reframe E' K _ _ T _ (σ.toRingHom.comp ι) M B a
    letI := T.reframe a
    ∃ (A : G.chart.CMTangentMarking σ D.chart) (t : InfinitePlace E' → ℂ),
      (∀ w, t w = A.scale s₀ w) ∧
      ERH.CMReciprocityTransport.IsExistentialCosetTransition P s s₀ σ (T.reframe a) t := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  have ha_eq : a = (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose :=
    (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose_spec.2 a ha
  subst ha_eq
  let a₀ := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  let D := @GeometricFibreChart.reframe E' K _ _ T _ (σ.toRingHom.comp ι) M B a₀
  let A : letI := T.reframe a₀; G.chart.CMTangentMarking σ D.chart :=
    @GeometricFibreChart.tangentMarking_reframe K (P.E s) _ _ _ _ ι M σ T _ G B hG hB a₀ hdim
  let : WeilData E' := T.reframe a₀
  obtain ⟨t, ht_eq, htr⟩ := isExistentialCosetTransition_of_cmTangentMarking_traceOne σ hsd G D
    hG hB h_law hS hS₁_ne hS₂_ne A hs₀ (letI := T; calibrated_division_centres σ G B hG hB)
  exact ⟨A, t, ht_eq, htr⟩

/-- Canonical `GeometricFibreChart` of a `MarkedPrincipalCMStage P s F` over ANY field `F`
(without needing `F = TM.K`). -/
def stageGeometricChart {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
    (S : MarkedPrincipalCMStage P s F) :
    GeometricFibreChart F.val.toRingHom (S.principal.model S.parallelogram) (P.E s) :=
  ⟨S.uniformisation, S.lattice, S.chart, rfl⟩

/-- **General `MarkedPrincipalCMStage` zero-order-to-labelled-jet transport (`EF-PLAN-002 · C-CONJ-JETS`):**
On ANY `S : MarkedPrincipalCMStage P s F` with `powers : HasMarkedThetaPowers S.principal S.uniformisation`
(in particular M0 `ERH.canonicalCMStageOver P s F hF`!), automatically supplies `HasTraceOnePicardLaw`
(`powers.1`), `SmoothOfRelativeDimension` (`powers.relativeDimension`), `S.principal.isSection`, AND
nonvanishing of `sectionFunction` on BOTH `stageGeometricChart S` and ANY conjugate `B`! -/
theorem isExistentialCosetTransition_of_markedPrincipalCMStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (S : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (B : @GeometricFibreChart F _ (σ.toRingHom.comp F.val.toRingHom)
      (S.principal.model S.parallelogram)
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ T)
    (hB : letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
      letI := T; B.IsCMMarked)
    (a : (Ô (P.E s))ˣ)
    (ha : ∀ x : Unit → 𝔸f (P.E s),
      specMap σ.toRingHom ≫
          (markedTorsionPoint (stageGeometricChart S).uniformization (stageGeometricChart S).lattice_eq
            (torsionClass x)).left =
        (@markedTorsionPoint (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          F _ _ T _ (σ.toRingHom.comp F.val.toRingHom) (S.principal.model S.parallelogram)
          B.uniformization B.lattice_eq (torsionClass (a.val.val • x))).left)
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0)
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ (T.reframe a) z) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let D := @GeometricFibreChart.reframe E' F _ _ T _ (σ.toRingHom.comp F.val.toRingHom)
      (S.principal.model S.parallelogram) B a
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    letI := T.reframe a
    ∃ (A : (stageGeometricChart S).chart.CMTangentMarking σ D.chart) (t : InfinitePlace E' → ℂ),
      (∀ w, t w = A.scale s₀ w) ∧
      ERH.CMReciprocityTransport.IsExistentialCosetTransition P s s₀ σ (T.reframe a) t := by
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  have hG : (stageGeometricChart S).IsCMMarked := S.cm_marked
  exact isExistentialCosetTransition_of_reframed_geometricCharts_traceOne σ T
    (stageGeometricChart S) B hG hB powers.relativeDimension powers.1
    S.principal.isSection
    (geometricFibreChart_sectionFunction_ne_zero S.parallelogram (stageGeometricChart S))
    a ha
    (letI := T.reframe a
     geometricFibreChart_sectionFunction_ne_zero S.parallelogram
      (@GeometricFibreChart.reframe (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
        F _ _ T _ (σ.toRingHom.comp F.val.toRingHom) (S.principal.model S.parallelogram) B a))
    hs₀ hsd

/-- **M0 `ERH.canonicalCMStageOver` zero-order-to-labelled-jet transport (`EF-PLAN-002 · C-CONJ-JETS`):**
Instantiates `isExistentialCosetTransition_of_markedPrincipalCMStage` directly on the SINGLE agreed
M0 canonical stage `S := ERH.canonicalCMStageOver P s F hF` and `TM.s_upper` (ZERO stage re-choice,
ZERO `h_law`, ZERO `hdim`, ZERO `hS₁_ne`/`hS₂_ne`, ZERO `hq`, ZERO `hsemi`, ZERO bottom-descent)! -/
theorem exists_labelledJetTransport_on_canonicalCMStageOver
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (TM : ERH.ThetaModel P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) :
    let S := ERH.canonicalCMStageOver P s F hF
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ∀ (B : @GeometricFibreChart F _ (σ.toRingHom.comp F.val.toRingHom)
        (S.principal.model S.parallelogram) E' _ _ T),
      (letI := T; B.IsCMMarked) →
      ∀ (a : (Ô (P.E s))ˣ),
      (∀ x : Unit → 𝔸f (P.E s),
        specMap σ.toRingHom ≫
            (markedTorsionPoint (stageGeometricChart S).uniformization (stageGeometricChart S).lattice_eq
              (torsionClass x)).left =
          (@markedTorsionPoint E' F _ _ T _ (σ.toRingHom.comp F.val.toRingHom)
            (S.principal.model S.parallelogram) B.uniformization B.lattice_eq
            (torsionClass (a.val.val • x))).left) →
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) =
          @stdLattice.selfDualAddChar E' _ _ (T.reframe a) z) →
      let D := @GeometricFibreChart.reframe E' F _ _ T _ (σ.toRingHom.comp F.val.toRingHom)
        (S.principal.model S.parallelogram) B a
      letI := T.reframe a
      ∃ (A : (stageGeometricChart S).chart.CMTangentMarking σ D.chart) (t : InfinitePlace E' → ℂ),
        (∀ w, t w = A.scale TM.s_upper w) ∧
        ERH.CMReciprocityTransport.IsExistentialCosetTransition P s TM.s_upper σ (T.reframe a) t :=
  fun B hB a ha hsd ↦
    isExistentialCosetTransition_of_markedPrincipalCMStage
      (ERH.canonicalCMStageOver P s F hF) (ERH.canonicalCMStageOver_powers P s F hF)
      σ T B hB a ha TM.hs_upper_ne hsd

/-- **M1 `ERH.JointStageRealization` zero-order-to-labelled-jet transport (`EF-PLAN-002 · C-CONJ-JETS`):**
Instantiates `exists_labelledJetTransport_on_canonicalCMStageOver` directly on the frozen M1
realization `R : ERH.JointStageRealization P s` (`R.modelStage = ERH.canonicalCMStageOver P s R.model.K R.le_modelK`,
`R.model`, `R.model.s_upper`) — ZERO stage re-choice, ZERO `h_law`, ZERO `hdim`, ZERO `hq`, ZERO `hsemi`! -/
theorem exists_labelledJetTransport_on_jointStageRealization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) :
    let S := R.modelStage
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ∀ (B : @GeometricFibreChart R.model.K _ (σ.toRingHom.comp R.model.K.val.toRingHom)
        (S.principal.model S.parallelogram) E' _ _ T),
      (letI := T; B.IsCMMarked) →
      ∀ (a : (Ô (P.E s))ˣ),
      (∀ x : Unit → 𝔸f (P.E s),
        specMap σ.toRingHom ≫
            (markedTorsionPoint (stageGeometricChart S).uniformization (stageGeometricChart S).lattice_eq
              (torsionClass x)).left =
          (@markedTorsionPoint E' R.model.K _ _ T _ (σ.toRingHom.comp R.model.K.val.toRingHom)
            (S.principal.model S.parallelogram) B.uniformization B.lattice_eq
            (torsionClass (a.val.val • x))).left) →
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) =
          @stdLattice.selfDualAddChar E' _ _ (T.reframe a) z) →
      let D := @GeometricFibreChart.reframe E' R.model.K _ _ T _
        (σ.toRingHom.comp R.model.K.val.toRingHom) (S.principal.model S.parallelogram) B a
      letI := T.reframe a
      ∃ (A : (stageGeometricChart S).chart.CMTangentMarking σ D.chart) (t : InfinitePlace E' → ℂ),
        (∀ w, t w = A.scale R.model.s_upper w) ∧
        ERH.CMReciprocityTransport.IsExistentialCosetTransition P s R.model.s_upper σ (T.reframe a) t :=
  exists_labelledJetTransport_on_canonicalCMStageOver P s R.model R.model.K R.le_modelK σ T

/-- Exact equality between `CrossWeilData.WeilData.mulAlphaUnit` and
`MarkedUnitCalibration.WeilData.reframe` (commutativity of multiplication in `(𝔸f E)ˣ`). -/
theorem weilData_mulAlphaUnit_eq_reframe {E : Type} [Field E] [CMType E]
    (W : WeilData E) (u : (Ô E)ˣ) :
    W.mulAlphaUnit u = W.reframe u := by
  cases W
  simp only [WeilData.mulAlphaUnit, WeilData.reframe, mul_comm]

private theorem exists_allRank_isJetConjugationToPi_of_rankOne_pe
    {E : Type} [Field E] [CMType E] [WeilData E]
    (pe : PlaceEmbedding E) (W_raw : WeilData (WithPlaceEmbedding E pe))
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace (WithPlaceEmbedding E pe)}
    {s₀ : InfinitePlace E → ℂ} (hs₀ : ∀ τ : InfinitePlace E, s₀ τ ≠ 0)
    {t_raw : InfinitePlace (WithPlaceEmbedding E pe) → ℂ}
    (ht_raw : ∀ w : InfinitePlace (WithPlaceEmbedding E pe), t_raw w ≠ 0)
    (hsd_raw : ∀ z : 𝔸f E,
      σ (stdLattice.selfDualAddChar E z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding E pe) _ _ W_raw z)
    (hsemi_raw : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding E pe) Unit _ _ W_raw _ (fun _ : Unit ↦ z))
    {F_raw : @𝒮 (WithPlaceEmbedding E pe) _ _ W_raw Unit _ _ 1 (stdSpace _ Unit)}
    (hF_raw_mem : F_raw ∈ @Space.finitePart (WithPlaceEmbedding E pe) _ _ W_raw Unit _ _ 1
      (stdSpace _ Unit))
    (hJ_raw : ∀ x : Unit → 𝔸f E,
      @Space.IsJetConjugateToPi E _ _ _ Unit _ _ 1 (stdSpace E Unit)
        (WithPlaceEmbedding E pe) _ _ W_raw (stdSpace _ Unit) (σ : ℂ →+* ℂ) e s₀ t_raw
        ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
        (@Space.ϱ (WithPlaceEmbedding E pe) _ _ W_raw Unit _ _ 1 (stdSpace _ Unit)
          (@finVec (WithPlaceEmbedding E pe) _ _ W_raw Unit x) F_raw)) :
    let E' := WithPlaceEmbedding E pe
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space E n ε) [V.IsStd],
      ∃ (V' : Space E' n ε) (_ : V'.IsStd)
        (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ W_raw n _ _ ε V'),
        L V.vacElem ≠ 0 ∧
        @Space.IsJetConjugationToPi E E' _ _ _ _ _ W_raw n _ _ ε V V'
          (σ : ℂ →+* ℂ) e s₀ t_raw (AddMonoidHom.id (𝔸f E)) L := by
  let E' := WithPlaceEmbedding E pe
  let φE : E ≃+* E' := RingEquiv.refl E
  have hφ_id : (adeleMap φE.toRingHom).toAddMonoidHom = AddMonoidHom.id (𝔸f E) :=
    AddMonoidHom.ext fun z ↦ adeleMap_id z
  have hφ_fun (z : 𝔸f E) : adeleMap φE.toRingHom z = z := adeleMap_id z
  have h_all := @ERH.PhysicalTransport.exists_allRank_isJetConjugationToPi_of_rankOne
    E E' _ _ _ _ _ W_raw φE σ e s₀ hs₀ t_raw ht_raw
    (fun z ↦ by rw [hφ_fun z]; exact hsd_raw z)
    (fun z hz ↦ by rw [hφ_fun z]; exact hsemi_raw z hz)
    F_raw hF_raw_mem
    (fun x ↦ by
      have hcomp : adeleMap φE.toRingHom ∘ x = x := funext fun _ ↦ hφ_fun _
      rw [hcomp]
      exact hJ_raw x)
  dsimp only
  intro n _ _ ε V _
  obtain ⟨V', hV'_std, L, hL_vac, hL_jc⟩ := h_all V
  exact ⟨V', hV'_std, L, hL_vac, by rwa [hφ_id] at hL_jc⟩

/-- **Completely `(a, ha, hsd, hsemi)`-FREE, bottom-descent-FREE zero-order-to-labelled-jet
transport on any conjugate CM-marked `GeometricFibreChart` pair (`EF-PLAN-002 · C-CONJ-JETS`):**
Automatically constructs the canonical torsion-calibration unit
`u := (existsUnique_conjugateTorsionUnit σ G B hG hB).choose`, reframes `D := B.reframe u` and
`W := T.reframe u`, discharges `hsd` and all-rank `hsemi` via
`SignedCharts.MatchesDivisionCentres.map_characters` (ZERO bottom-descent `(π₀, b₀, q)`!),
proves `IsExistentialCosetTransition P s s₀ σ (T.reframe u) (A.scale s₀)` via trace-one +
cubical germ transport (ZERO `h_rosati`, ZERO `hq`), AND ascends to **ALL-RANK**
`Space.IsJetConjugationToPi` on the EXACT SAME existentially chosen calibrated frame! -/
theorem calibrated_labelledJetTransport_of_geometricCharts
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    [ModuleObj (𝓞 (P.E s)) M.group]
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (G : GeometricFibreChart ι M (P.E s))
    (B : @GeometricFibreChart K _ (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ T)
    (hG : G.IsCMMarked)
    (hB : letI := T; B.IsCMMarked)
    (hdim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) M.group.hom)
    (law : M.line.picClass.ParallelogramLaw)
    (h_law : HasTraceOnePicardLaw (E := P.E s)
      (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left)
      (New.atGeneric (O := ℂ) G.uniformization.expMap))
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (hS₁_ne : G.chart.sectionFunction S ≠ 0)
    (hS₂_ne :
      let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
      letI := T.reframe u
      (@GeometricFibreChart.reframe (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
        K _ _ T _ (σ.toRingHom.comp ι) M B u).chart.sectionFunction S ≠ 0)
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
    let D := @GeometricFibreChart.reframe E' K _ _ T _ (σ.toRingHom.comp ι) M B u
    let A := @GeometricFibreChart.tangentMarking_reframe K (P.E s) _ _ _ _ ι M σ T _ G B hG hB u hdim
    letI := T.reframe u
    let t := A.scale s₀
    G.chart.MatchesDivisionCentres σ D.chart ∧
      (∀ x : Unit → 𝔸f (P.E s),
        specMap σ.toRingHom ≫
            (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
          (@markedTorsionPoint E' K _ _ (T.reframe u) _ (σ.toRingHom.comp ι) M
            D.uniformization D.lattice_eq (torsionClass x)).left) ∧
      ((∀ z : 𝔸f (P.E s),
          σ (stdLattice.selfDualAddChar (P.E s) z) =
            @stdLattice.selfDualAddChar E' _ _ (T.reframe u) z) ∧
        (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) =
            @stdLattice.semichar E' n _ _ (T.reframe u) _ x)) ∧
      ERH.CMReciprocityTransport.IsExistentialCosetTransition P s s₀ σ (T.reframe u) t ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
        (V : Space (P.E s) n ε) [V.IsStd],
        ∃ (V' : Space E' n ε) (_ : V'.IsStd)
          (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ (T.reframe u) n _ _ ε V'),
          L V.vacElem ≠ 0 ∧
          @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (T.reframe u) n _ _ ε V V'
            (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ) s₀ t
            (AddMonoidHom.id (𝔸f (P.E s))) L := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose
  let D := @GeometricFibreChart.reframe E' K _ _ T _ (σ.toRingHom.comp ι) M B u
  let A := @GeometricFibreChart.tangentMarking_reframe K (P.E s) _ _ _ _ ι M σ T _ G B hG hB u hdim
  let : WeilData E' := T.reframe u
  have centres : G.chart.MatchesDivisionCentres σ D.chart :=
    letI := T; calibrated_division_centres σ G B hG hB
  have hchars := centres.map_characters G σ D law
  have htors : ∀ x : Unit → 𝔸f (P.E s),
      specMap σ.toRingHom ≫
          (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
        (@markedTorsionPoint E' K _ _ (T.reframe u) _ (σ.toRingHom.comp ι) M
          D.uniformization D.lattice_eq (torsionClass x)).left := by
    intro x
    have hfirst := (letI := T; existsUnique_conjugateTorsionUnit σ G B hG hB).choose_spec.1 x
    have hsecond := congrArg Over.Hom.left (letI := T; B.reframe_point u (u.val.val • x))
    have hcancel : u.inv.val • (u.val.val • x) = x := by
      rw [← mul_smul, show u.inv.val * u.val.val = 1 from congrArg Subtype.val u.inv_val, one_smul]
    exact hfirst.trans (hsecond.symm.trans
      (congrArg (fun y : Unit → 𝔸f (P.E s) ↦
        (@markedTorsionPoint E' K _ _ (T.reframe u) _ (σ.toRingHom.comp ι) M
          D.uniformization D.lattice_eq (torsionClass y)).left) hcancel))
  obtain ⟨t, ht_eq, htr⟩ := isExistentialCosetTransition_of_cmTangentMarking_traceOne σ hchars.1 G D
    hG hB h_law hS hS₁_ne hS₂_ne A hs₀ centres
  have ht_fun : t = A.scale s₀ := funext ht_eq
  subst ht_fun
  have hall : ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd],
      ∃ (V' : Space E' n ε) (_ : V'.IsStd)
        (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ (T.reframe u) n _ _ ε V'),
        L V.vacElem ≠ 0 ∧
        @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (T.reframe u) n _ _ ε V V'
          (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ) s₀ (A.scale s₀)
          (AddMonoidHom.id (𝔸f (P.E s))) L := by
    obtain ⟨F_raw, hF_raw_mem, hJ_raw⟩ := htr.2.2.2
    exact exists_allRank_isJetConjugationToPi_of_rankOne_pe
      (CMType.conjBy σ).toPlaceEmbedding (T.reframe u)
      (σ := σ) (e := placeEquivOfRingEquiv (P.E s) σ)
      hs₀ htr.2.2.1 htr.1 htr.2.1 hF_raw_mem hJ_raw
  exact ⟨centres, htors, hchars, htr, hall⟩

/-- **Completely `(a, ha, hsd, hsemi)`-FREE, bottom-descent-FREE zero-order-to-labelled-jet
transport on ANY `S : MarkedPrincipalCMStage P s F` (`EF-PLAN-002 · C-CONJ-JETS`):**
Automatically discharges `hG`, `hdim`, `law`, `h_law`, `hS`, `hS₁_ne`, `hS₂_ne`, `u`, `ha`, `hsd`,
and all-rank `hsemi` — taking ONLY `(S, powers, σ, T, B, hB, hs₀)`! -/
theorem calibrated_labelledJetTransport_of_markedPrincipalCMStage
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (S : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (B : @GeometricFibreChart F _ (σ.toRingHom.comp F.val.toRingHom)
      (S.principal.model S.parallelogram)
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ T)
    (hB : letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
      letI := T; B.IsCMMarked)
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ u : P.Φ s, s₀ u ≠ 0) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let G := stageGeometricChart S
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
    let D := @GeometricFibreChart.reframe E' F _ _ T _ (σ.toRingHom.comp F.val.toRingHom)
      (S.principal.model S.parallelogram) B u
    let A := @GeometricFibreChart.tangentMarking_reframe F (P.E s) _ _ _ _ F.val.toRingHom
      (S.principal.model S.parallelogram) σ T _ G B S.cm_marked hB u powers.relativeDimension
    letI := T.reframe u
    let t := A.scale s₀
    G.chart.MatchesDivisionCentres σ D.chart ∧
      (∀ x : Unit → 𝔸f (P.E s),
        specMap σ.toRingHom ≫
            (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
          (@markedTorsionPoint E' F _ _ (T.reframe u) _ (σ.toRingHom.comp F.val.toRingHom)
            (S.principal.model S.parallelogram) D.uniformization D.lattice_eq (torsionClass x)).left) ∧
      ((∀ z : 𝔸f (P.E s),
          σ (stdLattice.selfDualAddChar (P.E s) z) =
            @stdLattice.selfDualAddChar E' _ _ (T.reframe u) z) ∧
        (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) =
            @stdLattice.semichar E' n _ _ (T.reframe u) _ x)) ∧
      ERH.CMReciprocityTransport.IsExistentialCosetTransition P s s₀ σ (T.reframe u) t ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
        (V : Space (P.E s) n ε) [V.IsStd],
        ∃ (V' : Space E' n ε) (_ : V'.IsStd)
          (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ (T.reframe u) n _ _ ε V'),
          L V.vacElem ≠ 0 ∧
          @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (T.reframe u) n _ _ ε V V'
            (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ) s₀ t
            (AddMonoidHom.id (𝔸f (P.E s))) L := by
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  exact calibrated_labelledJetTransport_of_geometricCharts σ T (stageGeometricChart S) B
    S.cm_marked hB powers.relativeDimension S.parallelogram powers.1 S.principal.isSection
    (geometricFibreChart_sectionFunction_ne_zero S.parallelogram (stageGeometricChart S))
    (by
      let u := (letI := T; existsUnique_conjugateTorsionUnit σ (stageGeometricChart S) B S.cm_marked hB).choose
      let := T.reframe u
      exact geometricFibreChart_sectionFunction_ne_zero S.parallelogram
        (@GeometricFibreChart.reframe (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          F _ _ T _ (σ.toRingHom.comp F.val.toRingHom) (S.principal.model S.parallelogram) B u))
    hs₀

/-- **M0 `ERH.canonicalCMStageOver` `(a, ha, hsd, hsemi)`-FREE, bottom-descent-FREE zero-order-to-labelled-jet
transport (`EF-PLAN-002 · C-CONJ-JETS`):**
Takes ONLY `(P, s, TM, F, hF, σ, T, B, hB)` on the SINGLE agreed M0 canonical stage! -/
theorem calibrated_labelledJetTransport_on_canonicalCMStageOver
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (TM : ERH.ThetaModel P s)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hF : ERH.canonicalCMStageField P s ≤ F)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) :
    let S := ERH.canonicalCMStageOver P s F hF
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let G := stageGeometricChart S
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ∀ (B : @GeometricFibreChart F _ (σ.toRingHom.comp F.val.toRingHom)
        (S.principal.model S.parallelogram) E' _ _ T)
      (hB : letI := T; B.IsCMMarked),
      let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
      let D := @GeometricFibreChart.reframe E' F _ _ T _ (σ.toRingHom.comp F.val.toRingHom)
        (S.principal.model S.parallelogram) B u
      let A := @GeometricFibreChart.tangentMarking_reframe F (P.E s) _ _ _ _ F.val.toRingHom
        (S.principal.model S.parallelogram) σ T _ G B S.cm_marked hB u
        (ERH.canonicalCMStageOver_powers P s F hF).relativeDimension
      letI := T.reframe u
      let t := A.scale TM.s_upper
      G.chart.MatchesDivisionCentres σ D.chart ∧
        (∀ x : Unit → 𝔸f (P.E s),
          specMap σ.toRingHom ≫
              (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
            (@markedTorsionPoint E' F _ _ (T.reframe u) _ (σ.toRingHom.comp F.val.toRingHom)
              (S.principal.model S.parallelogram) D.uniformization D.lattice_eq (torsionClass x)).left) ∧
        ((∀ z : 𝔸f (P.E s),
            σ (stdLattice.selfDualAddChar (P.E s) z) =
              @stdLattice.selfDualAddChar E' _ _ (T.reframe u) z) ∧
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ (stdLattice.semichar (E := P.E s) x) =
              @stdLattice.semichar E' n _ _ (T.reframe u) _ x)) ∧
        ERH.CMReciprocityTransport.IsExistentialCosetTransition P s TM.s_upper σ (T.reframe u) t ∧
        ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd],
          ∃ (V' : Space E' n ε) (_ : V'.IsStd)
            (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ (T.reframe u) n _ _ ε V'),
            L V.vacElem ≠ 0 ∧
            @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (T.reframe u) n _ _ ε V V'
              (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ) TM.s_upper t
              (AddMonoidHom.id (𝔸f (P.E s))) L :=
  fun B hB ↦
    calibrated_labelledJetTransport_of_markedPrincipalCMStage
      (ERH.canonicalCMStageOver P s F hF) (ERH.canonicalCMStageOver_powers P s F hF)
      σ T B hB TM.hs_upper_ne

/-- **M1 `ERH.JointStageRealization` `(a, ha, hsd, hsemi)`-FREE, bottom-descent-FREE
zero-order-to-labelled-jet transport (`EF-PLAN-002 · C-CONJ-JETS` → `carbon-30`):**
Directly supplies `MatchesDivisionCentres`, exact calibrated torsion-point conjugation,
all-rank `selfDualAddChar`/`semichar` conjugation (via `map_characters`),
`IsExistentialCosetTransition P s R.model.s_upper σ (T.reframe u) (A.scale R.model.s_upper)`,
AND all-rank `Space.IsJetConjugationToPi` on `R.modelStage` from ONLY `(R, σ, T, B, hB)` —
ready to plug straight into `ERH.JointStageRealization.physical_calibrated_cosetTransition`
(`JointStageCMReciprocity.lean`) with ZERO stage re-choice, ZERO `calibratedVacuumJet`, and ZERO
bottom-field descent! -/
theorem calibrated_labelledJetTransport_on_jointStageRealization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) :
    let S := R.modelStage
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let G := stageGeometricChart S
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ∀ (B : @GeometricFibreChart R.model.K _ (σ.toRingHom.comp R.model.K.val.toRingHom)
        (S.principal.model S.parallelogram) E' _ _ T)
      (hB : letI := T; B.IsCMMarked),
      let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
      let D := @GeometricFibreChart.reframe E' R.model.K _ _ T _
        (σ.toRingHom.comp R.model.K.val.toRingHom) (S.principal.model S.parallelogram) B u
      let A := @GeometricFibreChart.tangentMarking_reframe R.model.K (P.E s) _ _ _ _
        R.model.K.val.toRingHom (S.principal.model S.parallelogram) σ T _ G B S.cm_marked hB u
        R.modelStage_powers.relativeDimension
      letI := T.reframe u
      let t := A.scale R.model.s_upper
      G.chart.MatchesDivisionCentres σ D.chart ∧
        (∀ x : Unit → 𝔸f (P.E s),
          specMap σ.toRingHom ≫
              (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
            (@markedTorsionPoint E' R.model.K _ _ (T.reframe u) _
              (σ.toRingHom.comp R.model.K.val.toRingHom)
              (S.principal.model S.parallelogram) D.uniformization D.lattice_eq (torsionClass x)).left) ∧
        ((∀ z : 𝔸f (P.E s),
            σ (stdLattice.selfDualAddChar (P.E s) z) =
              @stdLattice.selfDualAddChar E' _ _ (T.reframe u) z) ∧
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ (stdLattice.semichar (E := P.E s) x) =
              @stdLattice.semichar E' n _ _ (T.reframe u) _ x)) ∧
        ERH.CMReciprocityTransport.IsExistentialCosetTransition P s R.model.s_upper σ (T.reframe u) t ∧
        ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd],
          ∃ (V' : Space E' n ε) (_ : V'.IsStd)
            (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ (T.reframe u) n _ _ ε V'),
            L V.vacElem ≠ 0 ∧
            @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (T.reframe u) n _ _ ε V V'
              (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ) R.model.s_upper t
              (AddMonoidHom.id (𝔸f (P.E s))) L :=
  calibrated_labelledJetTransport_on_canonicalCMStageOver P s R.model R.model.K R.le_modelK σ T

/-- **Arbitrary-`pe` & coordinate-ratio drop-in on frozen M1 `ERH.JointStageRealization P s`
(`EF-PLAN-002 · C-CONJ-JETS` → `carbon-30` `JointStageCMReciprocity.periodChart_action`):**
Given any `pe = (CMType.conjBy σ).toPlaceEmbedding`, `W`, CM-marked conjugate chart `(B, hB)`,
torsion-conjugating unit `u` (`hlabels`), and coordinate-ratio scale `t : P.Φ s → ℂ` (`hcols`)
over any origin open `U` with coordinates `w`, automatically proves:
1. `u` coincides with the canonical torsion-calibration unit;
2. `G.chart.MatchesDivisionCentres σ (B.reframe u).chart`;
3. calibrated torsion-point conjugation on `B.reframe u`;
4. all-rank `selfDualAddChar` and `semichar` conjugation on `W.reframe u` (via `map_characters`);
5. `∀ i, t i ≠ 0` and `IsRankOneVacuumJetConj` on `W.reframe u` at `fun v ↦ t (e.symm v)`;
6. **all-rank `Space.IsJetConjugationToPi`** on `W.reframe u` at `fun v ↦ t (e.symm v)`!
Eliminates `calibratedVacuumJet` from BOTH `physical_calibrated_cosetTransition` AND
`periodChart_action` in `JointStageCMReciprocity.lean`. -/
theorem calibrated_labelledJetTransport_on_jointStageRealization_of_pe
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (J : ERH.JointStageRealization P s)
    (σ : ℂ ≃+* ℂ)
    {pe : PlaceEmbedding (P.E s)}
    (hpe : pe = (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
    (W : WeilData (WithPlaceEmbedding (P.E s) pe)) :
    let S := J.modelStage
    let E' := WithPlaceEmbedding (P.E s) pe
    let G := stageGeometricChart S
    let e := placeEquivOfRingEquiv (P.E s) σ
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ∀ (B : @GeometricFibreChart J.model.K _ (σ.toRingHom.comp J.model.K.val.toRingHom)
        (S.principal.model S.parallelogram) E' _ _ W)
      (_hB : letI := W; B.IsCMMarked)
      (u : (Ô (P.E s))ˣ)
      (_hlabels : ∀ x : Unit → 𝔸f (P.E s),
        specMap σ.toRingHom ≫
            (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
          (@markedTorsionPoint E' J.model.K _ _ W _ (σ.toRingHom.comp J.model.K.val.toRingHom)
            (S.principal.model S.parallelogram) B.uniformization B.lattice_eq
            (torsionClass (u.val.val • x))).left)
      {U : (S.principal.model S.parallelogram).X.Opens}
      (w : P.Φ s → Γ((S.principal.model S.parallelogram).X, U))
      (_hopen : LandsIn (G.chart.point 0) U)
      (t : P.Φ s → ℂ)
      (_hcols : ∀ i : P.Φ s, ∃ j : P.Φ s,
        letI := W
        let z := B.chart.coordinateDeriv w (Pi.single (e i, ()) 1) j
        z ≠ 0 ∧ σ (G.chart.coordinateDeriv w (Pi.single (i, ()) (J.model.s_upper i)) j) / z = t i),
      let D := @GeometricFibreChart.reframe E' J.model.K _ _ W _
        (σ.toRingHom.comp J.model.K.val.toRingHom) (S.principal.model S.parallelogram) B u
      letI := W.reframe u
      G.chart.MatchesDivisionCentres σ D.chart ∧
        (∀ x : Unit → 𝔸f (P.E s),
          specMap σ.toRingHom ≫
              (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
            (@markedTorsionPoint E' J.model.K _ _ (W.reframe u) _
              (σ.toRingHom.comp J.model.K.val.toRingHom)
              (S.principal.model S.parallelogram) D.uniformization D.lattice_eq (torsionClass x)).left) ∧
        ((∀ z : 𝔸f (P.E s),
            σ (stdLattice.selfDualAddChar (P.E s) z) =
              @stdLattice.selfDualAddChar E' _ _ (W.reframe u) z) ∧
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ (stdLattice.semichar (E := P.E s) x) =
              @stdLattice.semichar E' n _ _ (W.reframe u) _ x)) ∧
        (∀ i : P.Φ s, t i ≠ 0) ∧
        @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s J.model.s_upper σ
          pe.Φ pe.mk_Φ e (W.reframe u) (fun v ↦ t (e.symm v)) ∧
        ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd],
          ∃ (V' : Space E' n ε) (_ : V'.IsStd)
            (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ (W.reframe u) n _ _ ε V'),
            L V.vacElem ≠ 0 ∧
            @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (W.reframe u) n _ _ ε V V'
              (σ : ℂ →+* ℂ) e J.model.s_upper (fun v ↦ t (e.symm v))
              (AddMonoidHom.id (𝔸f (P.E s))) L := by
  subst hpe
  intro S E' G e B hB u hlabels U w hopen t hcols
  let : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
  let a := (letI := W; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
  have hua : u = a :=
    (letI := W; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose_spec.2 u hlabels
  subst hua
  let A := @GeometricFibreChart.tangentMarking_reframe J.model.K (P.E s) _ _ _ _
    J.model.K.val.toRingHom (S.principal.model S.parallelogram) σ W _ G B S.cm_marked hB a
    J.modelStage_powers.relativeDimension
  obtain ⟨hcentres, htors, hchars, htr, hall⟩ :=
    calibrated_labelledJetTransport_on_jointStageRealization J σ W B hB
  let : WeilData E' := W.reframe a
  have hscale : A.scale J.model.s_upper = fun v ↦ t (e.symm v) := by
    funext v
    obtain ⟨i, rfl⟩ := e.surjective v
    obtain ⟨j, hnz, hread⟩ := hcols i
    have hratio := A.scale_eq_coordinate_ratio J.model.s_upper i w hopen j hnz
    exact hratio.trans (hread.trans (congrArg t (e.symm_apply_apply i).symm))
  have ht_ne : ∀ i : P.Φ s, t i ≠ 0 := by
    intro i
    have hne := htr.2.2.1 (e i)
    rw [hscale] at hne
    simpa only [e.symm_apply_apply] using hne
  refine ⟨hcentres, htors, hchars, ht_ne, ?_, ?_⟩
  · exact (congrArg (fun sc ↦ @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s J.model.s_upper
      σ (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ
      (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.mk_Φ e (W.reframe a) sc) hscale).mp htr.2.2.2
  · intro n _ _ ε V _
    obtain ⟨V', hV', L, hL_vac, hL_jc⟩ := hall V
    exact ⟨V', hV', L, hL_vac,
      (congrArg (fun sc ↦ @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (W.reframe a)
        n _ _ ε V V' (σ : ℂ →+* ℂ) e J.model.s_upper sc (AddMonoidHom.id (𝔸f (P.E s))) L)
        hscale).mp hL_jc⟩

/-- **Principal-change (`C : WeilDataChange V W r`, `C.u = 1`) normalized division-centre +
all-rank labelled-jet transport (`EF-PLAN-002 · C-CONJ-JETS` → `carbon-30`
`JointStageCMReciprocity.physical_normalizedDivisionAction`):**
Simultaneously transports:
1. arbitrary-rank/rank-1 rational coordinates (`finiteImage_inv_smul_of_u_eq_one` + `realImage_inv_smul`);
2. normalized division-centre equality on `D.chart` for every `x : AdelicTorsion (P.E s) Unit` and
   every rational representative `δ` (with inverse phase `(C.phase ·)⁻¹`);
3. all-rank `selfDualAddChar` and `semichar` conjugation onto `V`;
4. rank-1 `IsRankOneVacuumJetConj` AND **all-rank `Space.IsJetConjugationToPi`** onto `V` at the
   norm-preserving phased scale `w ↦ C.phase w * t w` (`‖C.phase w * t w‖ = ‖t w‖`, `β = id`)! -/
theorem normalized_divisionCentres_and_allRank_labelledJetTransport_of_principalChange
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))}
    (σ : ℂ ≃+* ℂ)
    {W V : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)}
    {r : (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)ˣ}
    (C : WeilDataChange V W r) (hu : C.u = 1)
    (G : GeometricFibreChart ι M (P.E s))
    (D : @GeometricFibreChart K _ (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W)
    (hcentres : letI := W; G.chart.MatchesDivisionCentres σ D.chart)
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W z)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) Unit _ _ W _ (fun _ ↦ z))
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) → ℂ}
    (ht : ∀ w, t w ≠ 0)
    (hJ : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ) W t) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e := placeEquivOfRingEquiv (P.E s) σ
    let t_norm : InfinitePlace E' → ℂ := fun w ↦ C.phase w * t w
    (∀ δ : Unit → E',
      @finiteImage E' Unit _ _ W ((r⁻¹ : E'ˣ).val • δ) = @finiteImage E' Unit _ _ V δ ∧
      @realImage E' Unit _ _ W ((r⁻¹ : E'ˣ).val • δ) =
        fun p ↦ (C.phase p.1)⁻¹ * @realImage E' Unit _ _ V δ p) ∧
    (∀ x : AdelicTorsion (P.E s) Unit,
      (∃ δ : Unit → E', torsionClass (show Unit → 𝔸f (P.E s) from @finiteImage E' Unit _ _ V δ) = x) ∧
      ∀ δ : Unit → E',
        torsionClass (show Unit → 𝔸f (P.E s) from @finiteImage E' Unit _ _ V δ) = x →
        specMap σ.toRingHom ≫ (markedTorsionPoint G.uniformization G.lattice_eq x).left =
          (letI := W; D.chart.point)
            (fun p ↦ (C.phase p.1)⁻¹ * @realImage E' Unit _ _ V δ p)) ∧
    ((∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ V z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ V _ x)) ∧
    (∀ w : InfinitePlace E', ‖t_norm w‖ = ‖t w‖) ∧
    (∀ w : InfinitePlace E', t_norm w ≠ 0) ∧
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
      (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e V t_norm ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (S_sp : Space (P.E s) n ε) [S_sp.IsStd],
      ∃ (V' : Space E' n ε) (_ : V'.IsStd)
        (L : 𝒮 S_sp →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ V n _ _ ε V'),
        L S_sp.vacElem ≠ 0 ∧
        @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ V n _ _ ε S_sp V'
          (σ : ℂ →+* ℂ) e s₀ t_norm (AddMonoidHom.id (𝔸f (P.E s))) L := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let e := placeEquivOfRingEquiv (P.E s) σ
  have hcoords (δ : Unit → E') :
      @finiteImage E' Unit _ _ W ((r⁻¹ : E'ˣ).val • δ) = @finiteImage E' Unit _ _ V δ ∧
      @realImage E' Unit _ _ W ((r⁻¹ : E'ˣ).val • δ) =
        fun p ↦ (C.phase p.1)⁻¹ * @realImage E' Unit _ _ V δ p :=
    ⟨C.finiteImage_inv_smul_of_u_eq_one hu δ, C.realImage_inv_smul δ⟩
  have hdiv : ∀ x : AdelicTorsion (P.E s) Unit,
      (∃ δ : Unit → E', torsionClass (show Unit → 𝔸f (P.E s) from @finiteImage E' Unit _ _ V δ) = x) ∧
      ∀ δ : Unit → E',
        torsionClass (show Unit → 𝔸f (P.E s) from @finiteImage E' Unit _ _ V δ) = x →
        specMap σ.toRingHom ≫ (markedTorsionPoint G.uniformization G.lattice_eq x).left =
          (letI := W; D.chart.point)
            (fun p ↦ (C.phase p.1)⁻¹ * @realImage E' Unit _ _ V δ p) := by
    intro x
    refine ⟨@exists_markedLabel E' _ _ V x, fun δ hδ ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := exists_markedLabel (E := P.E s) x
    have hlab := torsionClass_eq_iff.mp (hγ.trans hδ.symm)
    obtain ⟨hfin, harch⟩ := hcoords δ
    have hpt := hcentres γ ((r⁻¹ : E'ˣ).val • δ) (hfin.symm ▸ hlab)
    rw [← hγ, markedTorsionPoint_apply]
    have hpt_G : (markedExpMap (M := M) G.uniformization (realImage (E := P.E s) γ)).left =
        G.chart.point (realImage (E := P.E s) γ) := by
      rw [SignedCharts.point, G.exp_eq]
      rfl
    exact (congrArg (specMap σ.toRingHom ≫ ·) hpt_G).trans
      (hpt.trans (congrArg (letI := W; D.chart.point) harch))
  have hsd_V (z : 𝔸f (P.E s)) :
      σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ V z :=
    (hsd z).trans (C.selfDualAddChar_eq z).symm
  have hsemi_V_all {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)) (hx : x ∈ stdLattice (P.E s) n) :
      σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ V _ x := by
    have h_prod (W₀ : WeilData (P.E s)) :
        @stdLattice.semichar (P.E s) n _ _ W₀ _ x =
          ∏ i : n, @stdLattice.semichar (P.E s) Unit _ _ W₀ _ (fun _ ↦ x i) := by
      let : WeilData (P.E s) := W₀
      simp only [stdLattice.semichar, dotProduct, Fintype.sum_unique, Pi.star_apply,
        Finset.mul_sum, AddChar.map_sum_eq_prod]
    have h_prod' (W₀ : WeilData E') (y : n → 𝔸f E') :
        @stdLattice.semichar E' n _ _ W₀ _ y =
          ∏ i : n, @stdLattice.semichar E' Unit _ _ W₀ _ (fun _ ↦ y i) := by
      let : WeilData E' := W₀
      simp only [stdLattice.semichar, dotProduct, Fintype.sum_unique, Pi.star_apply,
        Finset.mul_sum, AddChar.map_sum_eq_prod]
    rw [h_prod _, h_prod' V x, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦
      (hsemi (x i) (hx i)).trans (C.semichar_eq (x i) (hx i)).symm
  obtain ⟨F_W, hF_W_mem, hJ_W⟩ := hJ
  let φE : P.E s ≃+* E' := RingEquiv.refl (P.E s)
  have hφ_id : (adeleMap φE.toRingHom).toAddMonoidHom = AddMonoidHom.id (𝔸f (P.E s)) :=
    AddMonoidHom.ext fun z ↦ adeleMap_id z
  have hφ_fun (z : 𝔸f (P.E s)) : adeleMap φE.toRingHom z = z := adeleMap_id z
  have hJ_V_rankOne :
      @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e V
        (fun w ↦ C.phase w * t w) := by
    let V₁ : Space E' Unit 1 := letI := V; stdSpace E' Unit
    let V₂ : Space E' Unit 1 := letI := W; stdSpace E' Unit
    have : V₁.IsStd := letI := V; inferInstance
    have : V₂.IsStd := letI := W; inferInstance
    exact C.exists_finitePart_isJetConjugateToPi_of_u_eq_one hu V₁ V₂
      (σ : ℂ →+* ℂ) e s₀ t (AddMonoidHom.id (𝔸f (P.E s))) (stdSpace (P.E s) Unit).vacElem
      hF_W_mem hJ_W
  obtain ⟨hnorm, hne, hall⟩ :=
    @ERH.PhysicalTransport.exists_allRank_isJetConjugationToPi_of_u_eq_one
      (P.E s) E' _ _ _ _ _ V W r C hu φE σ e s₀ hs₀ t ht
      (fun z ↦ by rw [hφ_fun z]; exact hsd z)
      (fun z hz ↦ by rw [hφ_fun z]; exact hsemi z hz)
      F_W hF_W_mem
      (fun x ↦ by
        have hcomp : adeleMap φE.toRingHom ∘ x = x := funext fun _ ↦ hφ_fun _
        rw [hcomp]
        exact hJ_W x)
  refine ⟨hcoords, hdiv, ⟨hsd_V, hsemi_V_all⟩, hnorm, hne, hJ_V_rankOne, fun {n} _ _ {ε} S_sp _ ↦ ?_⟩
  obtain ⟨V', hV'_std, L, hL_vac, hL_jc⟩ := hall S_sp
  exact ⟨V', hV'_std, L, hL_vac, by rwa [hφ_id] at hL_jc⟩

/-- **Exact normalized-signed-chart axis multiplier along a polarized comparison map
(`EF-PLAN-002 · C-CONJ-JETS` / `C-CONJ-MAPS`):**
Given a comparison isogeny `f : X ⟶ Y` satisfying the period-exponential identity
`exp_Y (fun j ↦ x (π j) * d (π j)) = exp_X x ≫ f`, source/target period-to-Fock scales
`s_X, s_Y` (nonzero), and source/target principal-change phases `ζ_X = C_X.phase`, `ζ_Y = C_Y.phase`,
on the normalized signed coordinates `u_X(i) = (ζ_X i * s_X i) * x_X(i)` and
`u_Y(j) = (ζ_Y j * s_Y j) * x_Y(j)` the comparison map `f` acts on axis `i` by the exact phased
multiplier `d i * (ζ_Y (π.symm i) * s_Y (π.symm i)) / (ζ_X i * s_X i)`! -/
theorem normalized_comparison_axis_multiplier_eq
    {I : Type*} {C : Type*} [Category C] {X Y Z : C}
    (exp_X : (I → ℂ) → (Z ⟶ X)) (exp_Y : (I → ℂ) → (Z ⟶ Y)) (f : X ⟶ Y)
    (π : Equiv.Perm I) (d : I → ℂ)
    (hexp : ∀ x : I → ℂ, exp_Y (fun j ↦ x (π j) * d (π j)) = exp_X x ≫ f)
    (s_X s_Y ζ_X ζ_Y : I → ℂ)
    (hs_Y : ∀ j, s_Y j ≠ 0) (hζ_Y : ∀ j, ζ_Y j ≠ 0)
    (u : I → ℂ) :
    let s_X_ph : I → ℂ := fun i ↦ ζ_X i * s_X i
    let s_Y_ph : I → ℂ := fun j ↦ ζ_Y j * s_Y j
    let mult : I → ℂ := fun i ↦ d i * s_Y_ph (π.symm i) / s_X_ph i
    exp_Y (fun j ↦ (s_Y_ph j)⁻¹ * (mult (π j) * u (π j))) =
      exp_X (fun i ↦ (s_X_ph i)⁻¹ * u i) ≫ f := by
  intro s_X_ph s_Y_ph mult
  rw [← hexp (fun i ↦ (s_X_ph i)⁻¹ * u i)]
  congr 1
  funext j
  have hY_ne : s_Y_ph j ≠ 0 := mul_ne_zero (hζ_Y j) (hs_Y j)
  dsimp only [mult]
  rw [Equiv.symm_apply_apply]
  field_simp [hY_ne]

/-- **M1 overfield transport of calibrated all-rank labelled-jet conjugation
(`EF-PLAN-002 · C-CONJ-JETS` → `carbon-30`):**
Transports `calibrated_labelledJetTransport_on_jointStageRealization` to ANY overfield
`E_field ≥ R.model.K` (matching `JointStageRealization.extendField` and
`MarkedConjugateComparisonMaps.JointStageRealization.exists_cmPolarized_comparison_maps_over`),
preserving `R.model.s_upper`, `R.model.F_vac`, and the underlying canonical stage identically. -/
theorem calibrated_labelledJetTransport_on_jointStageRealization_over
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (R : ERH.JointStageRealization P s)
    (E_field : IntermediateField ℚ ℂ) [NumberField E_field] (hKE : R.model.K ≤ E_field)
    (σ : ℂ ≃+* ℂ)
    (T : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) :
    let S := ERH.canonicalCMStageOver P s E_field (R.le_modelK.trans hKE)
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let G := stageGeometricChart S
    letI : ModuleObj (𝓞 (P.E s)) (S.principal.model S.parallelogram).group := S.action
    ∀ (B : @GeometricFibreChart E_field _ (σ.toRingHom.comp E_field.val.toRingHom)
        (S.principal.model S.parallelogram) E' _ _ T)
      (hB : letI := T; B.IsCMMarked),
      let u := (letI := T; existsUnique_conjugateTorsionUnit σ G B S.cm_marked hB).choose
      let D := @GeometricFibreChart.reframe E' E_field _ _ T _
        (σ.toRingHom.comp E_field.val.toRingHom) (S.principal.model S.parallelogram) B u
      let A := @GeometricFibreChart.tangentMarking_reframe E_field (P.E s) _ _ _ _
        E_field.val.toRingHom (S.principal.model S.parallelogram) σ T _ G B S.cm_marked hB u
        (ERH.canonicalCMStageOver_powers P s E_field (R.le_modelK.trans hKE)).relativeDimension
      letI := T.reframe u
      let t := A.scale R.model.s_upper
      G.chart.MatchesDivisionCentres σ D.chart ∧
        (∀ x : Unit → 𝔸f (P.E s),
          specMap σ.toRingHom ≫
              (markedTorsionPoint G.uniformization G.lattice_eq (torsionClass x)).left =
            (@markedTorsionPoint E' E_field _ _ (T.reframe u) _
              (σ.toRingHom.comp E_field.val.toRingHom)
              (S.principal.model S.parallelogram) D.uniformization D.lattice_eq (torsionClass x)).left) ∧
        ((∀ z : 𝔸f (P.E s),
            σ (stdLattice.selfDualAddChar (P.E s) z) =
              @stdLattice.selfDualAddChar E' _ _ (T.reframe u) z) ∧
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ (stdLattice.semichar (E := P.E s) x) =
              @stdLattice.semichar E' n _ _ (T.reframe u) _ x)) ∧
        ERH.CMReciprocityTransport.IsExistentialCosetTransition P s R.model.s_upper σ (T.reframe u) t ∧
        ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
          (V : Space (P.E s) n ε) [V.IsStd],
          ∃ (V' : Space E' n ε) (_ : V'.IsStd)
            (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ (T.reframe u) n _ _ ε V'),
            L V.vacElem ≠ 0 ∧
            @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ (T.reframe u) n _ _ ε V V'
              (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ) R.model.s_upper t
              (AddMonoidHom.id (𝔸f (P.E s))) L :=
  calibrated_labelledJetTransport_on_canonicalCMStageOver P s R.model E_field (R.le_modelK.trans hKE) σ T

/-- **Direct two-normalized-target all-rank labelled-jet transport (`EF-PLAN-002 · C-CONJ-JETS` →
`carbon-30` / `erh-22` / `erh-23`):**
Given ANY two automorphisms `σ₁, σ₂ : ℂ ≃+* ℂ` and principal-change-normalized target frames
`(W₁, V₁, r₁, C₁ : WeilDataChange V₁ W₁ r₁, hu₁ : C₁.u = 1, t₁, hJ₁)` at `σ₁` and
`(W₂, V₂, r₂, C₂ : WeilDataChange V₂ W₂ r₂, hu₂ : C₂.u = 1, t₂, hJ₂)` at `σ₂` (for example,
`σ₁ = id`, `σ₂ = σ` on a chosen normalized pair `(V₀, V₁)`, or consecutive steps `(σ₁, σ₁ * σ₂)`
in `JointStageEigenlineComparison.physicalComparison_comp`), directly produces from `V₁` to `V₂`
under `σ₁₂ := σ₂ * σ₁.symm`, `e₁₂ := e₁.symm.trans e₂`, and exact phased scales
`t₁_norm := C₁.phase * t₁`, `t₂_norm := C₂.phase * t₂`:
1. additive-character conjugation `∀ z, σ₁₂ (selfDualAddChar[V₁] z) = selfDualAddChar[V₂] z`;
2. all-rank compact-lattice semicharacter conjugation `∀ x ∈ stdLattice, σ₁₂ (semichar[V₁] x) = semichar[V₂] x`;
3. direct rank-1 vacuum-translate `IsJetConjugateToPi` via a nonzero scalar `c • vacElem`;
4. direct **all-rank `Space.IsJetConjugationToPi`** with `β = AddMonoidHom.id (𝔸f (P.E s))`! -/
theorem normalized_between_targets_allRank_labelledJetTransport
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ}
    (σ₁ σ₂ : ℂ ≃+* ℂ)
    {W₁ V₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)}
    {r₁ : (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding)ˣ}
    (C₁ : WeilDataChange V₁ W₁ r₁) (hu₁ : C₁.u = 1)
    {W₂ V₂ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₂).toPlaceEmbedding)}
    {r₂ : (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₂).toPlaceEmbedding)ˣ}
    (C₂ : WeilDataChange V₂ W₂ r₂) (hu₂ : C₂.u = 1)
    {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    {t₁ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) → ℂ}
    (ht₁ : ∀ w, t₁ w ≠ 0)
    (hsd₁ : ∀ z : 𝔸f (P.E s),
      σ₁ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) _ _ W₁ z)
    (hsemi₁ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ₁ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding) Unit _ _ W₁ _ (fun _ ↦ z))
    (hJ₁ : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ₁
      (CMType.conjBy σ₁).toPlaceEmbedding.Φ (CMType.conjBy σ₁).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ₁) W₁ t₁)
    {t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₂).toPlaceEmbedding) → ℂ}
    (ht₂ : ∀ w, t₂ w ≠ 0)
    (hsd₂ : ∀ z : 𝔸f (P.E s),
      σ₂ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₂).toPlaceEmbedding) _ _ W₂ z)
    (hsemi₂ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ₂ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ₂).toPlaceEmbedding) Unit _ _ W₂ _ (fun _ ↦ z))
    (hJ₂ : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ₂
      (CMType.conjBy σ₂).toPlaceEmbedding.Φ (CMType.conjBy σ₂).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ₂) W₂ t₂) :
    let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
    let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₂).toPlaceEmbedding
    let σ₁₂ : ℂ ≃+* ℂ := σ₂ * σ₁.symm
    let e₁₂ : InfinitePlace E₁ ≃ InfinitePlace E₂ :=
      (placeEquivOfRingEquiv (P.E s) σ₁).symm.trans (placeEquivOfRingEquiv (P.E s) σ₂)
    let t₁_norm : InfinitePlace E₁ → ℂ := fun w ↦ C₁.phase w * t₁ w
    let t₂_norm : InfinitePlace E₂ → ℂ := fun w ↦ C₂.phase w * t₂ w
    (∀ z : 𝔸f (P.E s),
      σ₁₂ (@stdLattice.selfDualAddChar E₁ _ _ V₁ z) = @stdLattice.selfDualAddChar E₂ _ _ V₂ z) ∧
    (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
      σ₁₂ (@stdLattice.semichar E₁ n _ _ V₁ _ x) = @stdLattice.semichar E₂ n _ _ V₂ _ x) ∧
    (∃ c : ℂ, c ≠ 0 ∧
      ∀ x : Unit → 𝔸f (P.E s),
        @Space.IsJetConjugateToPi E₁ _ _ V₁ Unit _ _ 1 (stdSpace E₁ Unit)
          E₂ _ _ V₂ (stdSpace E₂ Unit) (σ₁₂ : ℂ →+* ℂ) e₁₂ t₁_norm t₂_norm
          (@Space.ϱ E₁ _ _ V₁ Unit _ _ 1 (stdSpace E₁ Unit)
            (@finVec E₁ _ _ V₁ Unit x) (@Space.vacElem E₁ _ _ V₁ Unit _ _ 1 (stdSpace E₁ Unit)))
          (@Space.ϱ E₂ _ _ V₂ Unit _ _ 1 (stdSpace E₂ Unit)
            (@finVec E₂ _ _ V₂ Unit x)
            (c • @Space.vacElem E₂ _ _ V₂ Unit _ _ 1 (stdSpace E₂ Unit)))) ∧
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (S₁ : Space E₁ n ε) [S₁.IsStd],
      ∃ (S₂ : Space E₂ n ε) (_ : S₂.IsStd)
        (L₁₂ : @𝒮 E₁ _ _ V₁ n _ _ ε S₁ →ₛₗ[(σ₁₂ : ℂ →+* ℂ)] @𝒮 E₂ _ _ V₂ n _ _ ε S₂),
        L₁₂ (@Space.vacElem E₁ _ _ V₁ n _ _ ε S₁) ≠ 0 ∧
        @Space.IsJetConjugationToPi E₁ E₂ _ _ V₁ _ _ V₂ n _ _ ε S₁ S₂
          (σ₁₂ : ℂ →+* ℂ) e₁₂ t₁_norm t₂_norm (AddMonoidHom.id (𝔸f (P.E s))) L₁₂ := by
  let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
  let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₂).toPlaceEmbedding
  let φ₁ : P.E s ≃+* E₁ := RingEquiv.refl (P.E s)
  let φ₂ : P.E s ≃+* E₂ := RingEquiv.refl (P.E s)
  have hφ₁ (z : 𝔸f (P.E s)) : adeleMap φ₁.toRingHom z = z := adeleMap_id z
  have hφ₂ (z : 𝔸f (P.E s)) : adeleMap φ₂.toRingHom z = z := adeleMap_id z
  have hφ₁₂_fun (z : 𝔸f (P.E s)) : adeleMap (φ₁.symm.trans φ₂).toRingHom z = z := adeleMap_id z
  have hφ₁₂_id :
      (adeleMap (φ₁.symm.trans φ₂).toRingHom).toAddMonoidHom = AddMonoidHom.id (𝔸f (P.E s)) :=
    AddMonoidHom.ext fun z ↦ hφ₁₂_fun z
  obtain ⟨F₁W, hF₁W_mem, hJ₁W⟩ := hJ₁
  obtain ⟨F₂W, hF₂W_mem, hJ₂W⟩ := hJ₂
  let SV₁ : Space E₁ Unit 1 := letI := V₁; stdSpace E₁ Unit
  let SW₁ : Space E₁ Unit 1 := letI := W₁; stdSpace E₁ Unit
  have : SV₁.IsStd := letI := V₁; inferInstance
  have : SW₁.IsStd := letI := W₁; inferInstance
  obtain ⟨F₁, hF₁_mem, hJ₁_V⟩ := C₁.exists_finitePart_isJetConjugateToPi_of_u_eq_one hu₁ SV₁ SW₁
    (σ₁ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ₁) s₀ t₁
    (AddMonoidHom.id (𝔸f (P.E s))) (stdSpace (P.E s) Unit).vacElem hF₁W_mem hJ₁W
  let SV₂ : Space E₂ Unit 1 := letI := V₂; stdSpace E₂ Unit
  let SW₂ : Space E₂ Unit 1 := letI := W₂; stdSpace E₂ Unit
  have : SV₂.IsStd := letI := V₂; inferInstance
  have : SW₂.IsStd := letI := W₂; inferInstance
  obtain ⟨F₂, hF₂_mem, hJ₂_V⟩ := C₂.exists_finitePart_isJetConjugateToPi_of_u_eq_one hu₂ SV₂ SW₂
    (σ₂ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ₂) s₀ t₂
    (AddMonoidHom.id (𝔸f (P.E s))) (stdSpace (P.E s) Unit).vacElem hF₂W_mem hJ₂W
  have hsd₁_V (z : 𝔸f (P.E s)) :
      σ₁ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E₁ _ _ V₁ (adeleMap φ₁.toRingHom z) := by
    rw [hφ₁ z]; exact (hsd₁ z).trans (C₁.selfDualAddChar_eq z).symm
  have hsemi₁_V (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      σ₁ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₁ Unit _ _ V₁ _ (fun _ : Unit ↦ adeleMap φ₁.toRingHom z) := by
    rw [hφ₁ z]; exact (hsemi₁ z hz).trans (C₁.semichar_eq z hz).symm
  have hsd₂_V (z : 𝔸f (P.E s)) :
      σ₂ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E₂ _ _ V₂ (adeleMap φ₂.toRingHom z) := by
    rw [hφ₂ z]; exact (hsd₂ z).trans (C₂.selfDualAddChar_eq z).symm
  have hsemi₂_V (z : 𝔸f (P.E s)) (hz : z ∈ Ô (P.E s)) :
      σ₂ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E₂ Unit _ _ V₂ _ (fun _ : Unit ↦ adeleMap φ₂.toRingHom z) := by
    rw [hφ₂ z]; exact (hsemi₂ z hz).trans (C₂.semichar_eq z hz).symm
  have ht₁_norm : ∀ w : InfinitePlace E₁, C₁.phase w * t₁ w ≠ 0 :=
    fun w ↦ mul_ne_zero (C₁.phase_ne_zero w) (ht₁ w)
  have ht₂_norm : ∀ w : InfinitePlace E₂, C₂.phase w * t₂ w ≠ 0 :=
    fun w ↦ mul_ne_zero (C₂.phase_ne_zero w) (ht₂ w)
  have hJ₁_V' (x : Unit → 𝔸f (P.E s)) :
      @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
        E₁ _ _ V₁ (stdSpace E₁ Unit) (σ₁ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ₁)
        s₀ (fun w ↦ C₁.phase w * t₁ w)
        ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
        (@Space.ϱ E₁ _ _ V₁ Unit _ _ 1 (stdSpace E₁ Unit)
          (@finVec E₁ _ _ V₁ Unit (adeleMap φ₁.toRingHom ∘ x)) F₁) := by
    have hcomp : adeleMap φ₁.toRingHom ∘ x = x := funext fun _ ↦ hφ₁ _
    rw [hcomp]
    exact hJ₁_V x
  have hJ₂_V' (x : Unit → 𝔸f (P.E s)) :
      @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
        E₂ _ _ V₂ (stdSpace E₂ Unit) (σ₂ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ₂)
        s₀ (fun w ↦ C₂.phase w * t₂ w)
        ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
        (@Space.ϱ E₂ _ _ V₂ Unit _ _ 1 (stdSpace E₂ Unit)
          (@finVec E₂ _ _ V₂ Unit (adeleMap φ₂.toRingHom ∘ x)) F₂) := by
    have hcomp : adeleMap φ₂.toRingHom ∘ x = x := funext fun _ ↦ hφ₂ _
    rw [hcomp]
    exact hJ₂_V x
  obtain ⟨hsd₁₂, hsemi₁₂, c, hc_ne, hJ₁₂_rank1⟩ :=
    ERH.PhysicalTransport.exists_rankOne_isJetConjugateToPi_between_targets V₁ V₂ φ₁ φ₂
      hs₀ ht₁_norm ht₂_norm hsd₁_V hsemi₁_V hF₁_mem hJ₁_V' hsd₂_V hsemi₂_V hF₂_mem hJ₂_V'
  obtain ⟨-, -, hall₁₂⟩ :=
    ERH.PhysicalTransport.exists_allRank_isJetConjugationToPi_between_targets V₁ V₂ φ₁ φ₂
      hs₀ ht₁_norm ht₂_norm hsd₁_V hsemi₁_V hF₁_mem hJ₁_V' hsd₂_V hsemi₂_V hF₂_mem hJ₂_V'
  refine ⟨fun z ↦ by
      have hz := hsd₁₂ z
      rw [hφ₁₂_fun] at hz
      exact hz,
    fun {n} _ x hx ↦ by
      have hcomp : adeleMap (φ₁.symm.trans φ₂).toRingHom ∘ x = x := funext fun _ ↦ hφ₁₂_fun _
      have hs := hsemi₁₂ x hx
      rw [hcomp] at hs
      exact hs,
    ⟨c, hc_ne, fun x ↦ by
      have hcomp : adeleMap (φ₁.symm.trans φ₂).toRingHom ∘ x = x := funext fun _ ↦ hφ₁₂_fun _
      have hj := hJ₁₂_rank1 x
      rw [hcomp] at hj
      exact hj⟩,
    fun {n} _ _ {ε} S₁ _ ↦ ?_⟩
  obtain ⟨S₂, hS₂, L₁₂, hL₁₂_vac, hL₁₂_jc⟩ := hall₁₂ S₁
  exact ⟨S₂, hS₂, L₁₂, hL₁₂_vac, by rwa [hφ₁₂_id] at hL₁₂_jc⟩

/-- **Two-step cocycle composition of normalized-signed-chart axis multipliers along composable
polarized comparison maps (`EF-PLAN-002 · C-CONJ-JETS` / `C-CONJ-MAPS`):**
composes `f₁ : X ⟶ Y` (multiplier `d₁`, permutation `π₁`) and `f₂ : Y ⟶ Z` (multiplier `d₂`,
permutation `π₂`), proving that the intermediate phased scale `ζ_Y * s_Y` cancels identically and
the composite normalized axis multiplier equals `mult₁ i * mult₂ (π₁.symm i)`! -/
theorem normalized_comparison_axis_multiplier_comp
    {I : Type*} {C : Type*} [Category C] {X Y Z W : C}
    (exp_X : (I → ℂ) → (W ⟶ X)) (exp_Y : (I → ℂ) → (W ⟶ Y)) (exp_Z : (I → ℂ) → (W ⟶ Z))
    (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z)
    (π₁ π₂ : Equiv.Perm I) (d₁ d₂ : I → ℂ)
    (hexp₁ : ∀ x : I → ℂ, exp_Y (fun j ↦ x (π₁ j) * d₁ (π₁ j)) = exp_X x ≫ f₁)
    (hexp₂ : ∀ y : I → ℂ, exp_Z (fun k ↦ y (π₂ k) * d₂ (π₂ k)) = exp_Y y ≫ f₂)
    (s_X s_Y s_Z ζ_X ζ_Y ζ_Z : I → ℂ)
    (hs_Y : ∀ j, s_Y j ≠ 0) (hζ_Y : ∀ j, ζ_Y j ≠ 0)
    (hs_Z : ∀ k, s_Z k ≠ 0) (hζ_Z : ∀ k, ζ_Z k ≠ 0) :
    let s_X_ph : I → ℂ := fun i ↦ ζ_X i * s_X i
    let s_Y_ph : I → ℂ := fun j ↦ ζ_Y j * s_Y j
    let s_Z_ph : I → ℂ := fun k ↦ ζ_Z k * s_Z k
    let mult₁ : I → ℂ := fun i ↦ d₁ i * s_Y_ph (π₁.symm i) / s_X_ph i
    let mult₂ : I → ℂ := fun j ↦ d₂ j * s_Z_ph (π₂.symm j) / s_Y_ph j
    let mult₁₂ : I → ℂ := fun i ↦ (d₁ i * d₂ (π₁.symm i)) * s_Z_ph ((π₂.trans π₁).symm i) / s_X_ph i
    (∀ i : I, mult₁₂ i = mult₁ i * mult₂ (π₁.symm i)) ∧
    ∀ u : I → ℂ,
      exp_Z (fun k ↦ (s_Z_ph k)⁻¹ * (mult₁₂ ((π₂.trans π₁) k) * u ((π₂.trans π₁) k))) =
        exp_X (fun i ↦ (s_X_ph i)⁻¹ * u i) ≫ (f₁ ≫ f₂) := by
  intro s_X_ph s_Y_ph s_Z_ph mult₁ mult₂ mult₁₂
  have hmult : ∀ i : I, mult₁₂ i = mult₁ i * mult₂ (π₁.symm i) := by
    intro i
    have hY_ne : s_Y_ph (π₁.symm i) ≠ 0 := mul_ne_zero (hζ_Y _) (hs_Y _)
    dsimp only [mult₁₂, mult₁, mult₂]
    have hsymm : (π₂.trans π₁).symm i = π₂.symm (π₁.symm i) := rfl
    rw [hsymm]
    field_simp [hY_ne]
  refine ⟨hmult, fun u ↦ ?_⟩
  have hcomp_exp : ∀ x : I → ℂ,
      exp_Z (fun k ↦ x ((π₂.trans π₁) k) * (d₁ ((π₂.trans π₁) k) * d₂ (π₁.symm ((π₂.trans π₁) k)))) =
        exp_X x ≫ (f₁ ≫ f₂) := by
    intro x
    rw [← Category.assoc, ← hexp₁ x, ← hexp₂]
    congr 1
    funext k
    change x (π₁ (π₂ k)) * (d₁ (π₁ (π₂ k)) * d₂ (π₁.symm (π₁ (π₂ k)))) =
      x (π₁ (π₂ k)) * d₁ (π₁ (π₂ k)) * d₂ (π₂ k)
    rw [Equiv.symm_apply_apply]
    ring
  exact normalized_comparison_axis_multiplier_eq exp_X exp_Z (f₁ ≫ f₂) (π₂.trans π₁)
    (fun i ↦ d₁ i * d₂ (π₁.symm i)) hcomp_exp s_X s_Z ζ_X ζ_Z hs_Z hζ_Z u

end ExistentialFrameJetTransport

end ERH.MarkedTangentPeriodDatum

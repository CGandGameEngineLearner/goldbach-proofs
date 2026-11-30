import New.Derivatives.Vacuum.MarkedTraceOneGraph
import New.Derivatives.Vacuum.MarkedFibreBaseChange

/-! # Reading the trace-one frame of the native fibre after conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {ι η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
local notation "V" => InfinitePlace E × Unit → ℂ
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "X" => Functor.obj (Over.pullback (complexBase ι)) (CubicalFibreModel.group M)
local notation "π" => Limits.pullback.fst (Over.hom (CubicalFibreModel.group M)) (complexBase ι)

/-- The signed chart projected to the native complex fibre. Its structure
map on constants can be any specified automorphism of the coefficient field. -/
structure FibreReading (C : SignedCharts η M E) (τ : ℂ ≃+* ℂ) where
  point : V → (S ⟶ (X).left)
  project : ∀ z, point z ≫ π = C.point z
  base : ∀ z, point z ≫ (X).hom = specMap τ.toRingHom
  holo : ∀ z, HolomorphicAt point z

private theorem GeometricFibreChart.project_point (G : GeometricFibreChart η M E) (z : V) :
    (G.uniformization.expMap z).left ≫ Limits.pullback.fst M.group.hom (complexBase η) =
      G.chart.point z := by
  rw [SignedCharts.point, G.exp_eq]
  exact (complexPointEquiv_left (M := M) (Variety.isGroupBaseChange_counit (complexBase η)) _).symm

/-- Read the source chart in its own fibre. -/
def GeometricFibreChart.nativeReading (G : GeometricFibreChart ι M E) :
    FibreReading (ι := ι) G.chart (RingEquiv.refl ℂ) where
  point z := (G.uniformization.expMap z).left
  project := G.project_point
  base z := (Over.w (G.uniformization.expMap z)).trans (by simp [specMap])
  holo z := (G.uniformization.immersive z).1

/-- Read the conjugate chart in the same native complex fibre. -/
def GeometricFibreChart.conjugateReading (τ : ℂ ≃+* ℂ)
    (D : GeometricFibreChart (τ.toRingHom.comp ι) M E) : FibreReading (ι := ι) D.chart τ := by
  let P := exists_conjugateFibreProjection (M := M) (η := ι) τ
  let p := P.choose
  have fac := P.choose_spec.choose_spec.1
  change p.left ≫ π = Limits.pullback.fst M.group.hom _ at fac
  exact {
    point := fun z ↦ (D.uniformization.expMap z).left ≫ p.left
    project := fun z ↦ by rw [Category.assoc,fac,D.project_point]
    base := fun z ↦ by
      rw [Category.assoc,p.w]
      change _ ≫ _ ≫ _ = _
      rw [← Category.assoc, Over.w]
      exact Category.id_comp _
    holo := fun z ↦ ((D.uniformization.immersive z).1).comp_hom p.left
  }

variable {τ : ℂ ≃+* ℂ} {C : SignedCharts η M E} (R : FibreReading (ι := ι) C τ)

theorem FibreReading.lands {z : V} {i : M.chart} :
    LandsIn (R.point z) ((M.line.pull π).opens i) ↔ LandsIn (C.point z) (M.line.opens i) := by
  rw [← R.project z]
  exact landsIn_preimage

/-- The physical signed basis, with its original values, on the pulled-back
line in the native fibre. -/
def FibreReading.frame : AnalyticPowerFrame (M.line.pull π) R.point 1 where
  value := C.basis
  unit z i hi := C.nonzero z i (R.lands.mp hi)
  analytic z i hi := C.analytic z i (R.lands.mp hi)
  changeChart z i j hi hj := by
    simp only [pow_one, LineBundle.pull_transition, PointFn.pull, R.project]
    exact C.transition z i j (R.lands.mp hi) (R.lands.mp hj)

theorem FibreReading.period (l : V) (hl : l ∈ realLattice E Unit) (z : V) :
    R.point (z+l) = R.point z := by
  obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp hl
  apply (Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase ι)).isPullback.hom_ext
  · change R.point _ ≫ π = R.point _ ≫ π
    simp only [R.project, SignedCharts.point, map_add, C.period _ hγ, add_zero]
  · rw [R.base,R.base]

theorem FibreReading.signed (γ : Unit → E) (hγ : γ ∈ idealLattice E Unit) (z : V) (i : M.chart)
    (hi : LandsIn (R.point z) ((M.line.pull π).opens i)) :
    R.frame.value (z + realImage γ) i = ahMultiplier γ z * R.frame.value z i :=
  C.automorphy _ hγ _ _ (R.lands.mp hi)

/-- Along a formal lift, the structure map to the coefficient field is the
constant power-series embedding composed with the prescribed field action. -/
theorem FibreReading.arc_base {v : ℂ → V} {u} (hu : IsTaylorArc (fun z ↦ R.point (v z)) u) :
    u ≫ (X).hom = specMap PowerSeries.C ≫ specMap τ.toRingHom := by
  apply (show IsTaylorArc (fun _ : ℂ ↦ specMap τ.toRingHom) (u ≫ (X).hom) from
    (show (fun z ↦ R.point (v z) ≫ (X).hom) = _ from funext fun z ↦ R.base _) ▸ hu.comp (X).hom).unique
  intro U g rg hg
  refine ⟨hg.comp _,?_⟩
  rw [rg (CommRingCat.ofHom PowerSeries.C) _ hg, taylorAtZero_const]
  rfl

/-- The ratio on each ray reads the regular graph frame in the native complex
fibre, including on a conjugate chart whose constants have been transported. -/
theorem FibreReading.traceFactor (a : 𝓞 E) (tr : a + star a = 1)
    {b c : (X).left ⟶ (X).left}
    (hb : ∀ z, R.point (cmActionFock E Unit a z) = R.point z ≫ b)
    (hc : ∀ z, R.point (cmActionFock E Unit (1+a) z) = R.point z ≫ c)
    {r : (((M.chart × M.chart) × M.chart) × M.chart) → PointFn (X).left}
    (frame : let L := M.line.pull π
      (((L.mul L).mul (L.pull b)).mul (L.pull c).inv).IsFrame r)
    {i : M.chart} (hi : LandsIn (C.point 0) (M.line.opens i))
    {v : ℂ → V} (hv : AnalyticAt ℂ v 0) (v₀ : v 0 = 0)
    {u} (hu : IsTaylorArc (fun z ↦ R.point (v z)) u) :
    C.basisTaylor i (fun z ↦ cmActionFock E Unit (1+a) (v z)) =
      C.basisTaylor i v ^ 2 * C.basisTaylor i (fun z ↦ cmActionFock E Unit a (v z)) *
        (PowerSeries.C (r (((i,i),i),i) _ (R.point 0))⁻¹ * r (((i,i),i),i) _ u) := by
  obtain ⟨d,hd,eqn⟩ := R.frame.traceOne_evaluation R.holo R.period R.signed a tr b c hb hc frame
  exact R.frame.traceOne_taylor R.holo a b c hb hc frame (R.lands.mpr hi)
    ⟨d,hd,fun z ↦ eqn z i⟩ hv v₀ hu

/-- Equality of projected Taylor arcs and the prescribed action on constants
determine the full formal point in the native complex fibre. -/
theorem FibreReading.map_arc {D : SignedCharts ι M E} {σ : ℂ ≃+* ℂ}
    {E' : Type} [Field E'] [CMType E'] [WeilData E']
    {B : SignedCharts (σ.toRingHom.comp ι) M E'}
    (A : FibreReading (ι := ι) D (RingEquiv.refl ℂ)) (T : FibreReading (ι := ι) B σ)
    {v : ℂ → V} {w : ℂ → InfinitePlace E' × Unit → ℂ} {x y}
    (hx : IsTaylorArc (fun z ↦ A.point (v z)) x) (hy : IsTaylorArc (fun z ↦ T.point (w z)) y)
    (h : specMap (PowerSeries.map σ.toRingHom) ≫ x ≫ π = y ≫ π) :
    specMap (PowerSeries.map σ.toRingHom) ≫ x = y := by
  apply (Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase ι)).isPullback.hom_ext
  · exact (Category.assoc ..).trans h
  · rw [Category.assoc,A.arc_base hx,T.arc_base hy]
    have one : specMap (RingEquiv.refl ℂ).toRingHom = 𝟙 _ := Spec.map_id _
    rw [one,Category.comp_id,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    ext c n
    exact congrArg (PowerSeries.coeff n) (PowerSeries.map_C σ.toRingHom c)

variable {E₀ : Type} [Field E₀] [CMType E₀] [WeilData E₀]
  {G : GeometricFibreChart ι M E₀}

private theorem FibreReading.exists_native_point (z : V) :
    ∃ w, R.point z = specMap τ.toRingHom ≫ (G.uniformization.expMap w).left := by
  have inv (ρ : ℂ ≃+* ℂ) : specMap ρ.toRingHom ≫ specMap ρ.symm.toRingHom = 𝟙 _ := by
    rw [← Spec.map_comp]
    convert Spec.map_id (CommRingCat.of ℂ) using 2
    ext x
    exact ρ.apply_symm_apply x
  let x : ComplexPoint (X) := Over.homMk (specMap τ.symm.toRingHom ≫ R.point z) (by
    rw [Category.assoc,R.base]
    exact inv τ.symm)
  obtain ⟨w,hw⟩ := G.uniformization.surjective x
  refine ⟨w,?_⟩
  rw [hw]
  change _ = _ ≫ _ ≫ _
  rw [← Category.assoc,inv,Category.id_comp]

/-- A native algebraic lift of an integral scalar acts by that scalar on
the conjugate reading. This also identifies maps originally specified only
through their values at native complex points. -/
theorem FibreReading.transport_scalar
    [ModuleObj (𝓞 E₀) M.group] (a : 𝓞 E₀)
    (native : ∀ z, G.chart.expMap (cmActionFock E₀ Unit a z) = a • G.chart.expMap z)
    {T : V → V} (target : ∀ z, C.expMap (T z) = a • C.expMap z)
    (b : (X).left ⟶ (X).left)
    (hb : ∀ z, (G.uniformization.expMap (cmActionFock E₀ Unit a z)).left =
      (G.uniformization.expMap z).left ≫ b) (z : V) : R.point (T z) = R.point z ≫ b := by
  obtain ⟨w,hw⟩ := R.exists_native_point (G := G) z
  rw [hw,Category.assoc,← hb]
  apply (Variety.isGroupBaseChange_counit (A := M.group) (O := 𝓞 E₀) (complexBase ι)).isPullback.hom_ext
  · have matchPt : C.point z = specMap τ.toRingHom ≫ G.chart.point w := by
      rw [← R.project, hw, Category.assoc, G.project_point]
    change R.point _ ≫ π = (_ ≫ _) ≫ π
    rw [Category.assoc, G.project_point, R.project]
    have right (K' : K →+* ℂ) (x : Over.mk (complexBase K') ⟶ M.group) :
        (a • x).left = x.left ≫ (a • 𝟙 M.group).left := by simp [← Over.comp_left,ModuleObj.comp_smul]
    change (C.expMap (T z)).left = _ ≫ (G.chart.expMap _).left
    rw [target,native,right,right,← Category.assoc,← matchPt]
  · rw [R.base,Category.assoc,Over.w]
    exact (Category.comp_id _).symm

end ERH.VacuumDescent.CubicalFibreModel

import New.Derivatives.Vacuum.MarkedTraceOneFibre
import New.Derivatives.Vacuum.OriginCubicalTaylor

/-! # The origin basis on two conjugate CM charts

The native theta powers give one algebraic trace-one graph frame. Read it
twice on the native complex fibre, using the prescribed action on constants.
Along matched formal rays this frame and the doubling frame have conjugate
Taylor factors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField New New.Space New.Variety
open New.MarkedFrame

namespace ERH.VacuumDescent.CubicalFibreModel

private theorem signedCharts_point_zero {L F : Type} [Field L] [Field F] [CMType F] [WeilData F]
    {σ : L →+* ℂ} {N : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    (C : SignedCharts σ N F) : C.point 0 = complexBase σ ≫ N.origin := by
  let π : Over.mk (complexBase σ) ⟶ Over.mk (𝟙 _) := Over.homMk (complexBase σ)
  have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group) = 0 := by simp
  change (C.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ N.group)).left
  rw [map_zero, h]

private theorem regularFactor_map {Y : Scheme.{0}} {U : Y.Opens} (r : PointFn Y)
    (hr : r.IsRegularOn U) (τ : ℂ ≃+* ℂ)
    {v w : ℂ → (Spec (CommRingCat.of ℂ) ⟶ Y)} {x y}
    (hx : IsTaylorArc v x) (hy : IsTaylorArc w y) (hU : LandsIn (v 0) U)
    (eqn : specMap (PowerSeries.map τ.toRingHom) ≫ x = y) :
    PowerSeries.map τ.toRingHom (PowerSeries.C (r _ (v 0))⁻¹ * r _ x) =
      PowerSeries.C (r _ (w 0))⁻¹ * r _ y := by
  let m := PowerSeries.map τ.toRingHom
  have comm : specMap PowerSeries.constantCoeff ≫ specMap m =
      specMap τ.toRingHom ≫ specMap PowerSeries.constantCoeff := by
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    ext
    rfl
  have centre : specMap τ.toRingHom ≫ v 0 = w 0 := by
    rw [← hx.at_zero,← Category.assoc,← comm,Category.assoc,eqn,hy.at_zero]
  have hc := hr (CommRingCat.ofHom τ.toRingHom) _ hU
  have ht := hr (CommRingCat.ofHom m) _ (hx _ _ hr hU).1
  rw [centre] at hc
  rw [eqn] at ht
  rw [ht,hc,map_mul,PowerSeries.map_C,map_inv₀]
  rfl

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
  {ι : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {σ : ℂ ≃+* ℂ} {pe : PlaceEmbedding E} [WeilData (WithPlaceEmbedding E pe)]
local notation "V" => InfinitePlace E × Unit → ℂ
local notation "V'" => InfinitePlace (WithPlaceEmbedding E pe) × Unit → ℂ
local notation "X" => Functor.obj (Over.pullback (complexBase ι)) (CubicalFibreModel.group M)
local notation "π" => Limits.pullback.fst (Over.hom (CubicalFibreModel.group M)) (complexBase ι)

/-- On arbitrary matched rays, both the doubling and the trace-one comparison
are read from algebraic frames on the native side. -/
theorem GeometricFibreChart.matched_basis_factors (G : GeometricFibreChart ι M E)
    (D : GeometricFibreChart (σ.toRingHom.comp ι) M (WithPlaceEmbedding E pe))
    [ModuleObj (𝓞 E) M.group] (hG : G.IsCMMarked) (hD : D.IsCMMarked)
    (law : HasTraceOnePicardLaw (M.line.pull π) (atGeneric (O := ℂ) G.uniformization.expMap))
    {i : M.chart} (hi : LandsIn (G.chart.point 0) (M.line.opens i))
    {v : ℂ → V} {w : ℂ → V'} (hv : AnalyticAt ℂ v 0) (hw : AnalyticAt ℂ w 0)
    (v₀ : v 0 = 0) (w₀ : w 0 = 0)
    (arc : ∀ t u, IsTaylorArc (fun z ↦ G.chart.point (v z)) t →
      IsTaylorArc (fun z ↦ D.chart.point (w z)) u → specMap (PowerSeries.map σ.toRingHom) ≫ t = u) :
    let a := traceOneStarInt E
    let S := G.chart.basisTaylor i
    let T := D.chart.basisTaylor i
    (∃ r : PowerSeries ℂ, S (fun z ↦ 2 • v z) = S v ^ 4 * r ∧
      T (fun z ↦ 2 • w z) = T w ^ 4 * PowerSeries.map σ.toRingHom r) ∧
    (∃ r : PowerSeries ℂ,
      S (fun z ↦ cmActionFock E Unit (1+a) (v z)) =
        S v ^ 2 * S (fun z ↦ cmActionFock E Unit a (v z)) * r ∧
      T (fun z ↦ cmActionFock (WithPlaceEmbedding E pe) Unit (1+a : 𝓞 E) (w z)) =
        T w ^ 2 * T (fun z ↦ cmActionFock (WithPlaceEmbedding E pe) Unit a (w z)) *
          PowerSeries.map σ.toRingHom r) := by
  intro a S T
  let A := G.nativeReading
  let B := D.conjugateReading σ
  obtain ⟨x,hx⟩ := exists_taylorArc ((A.holo (v 0)).comp hv)
  obtain ⟨y,hy⟩ := exists_taylorArc ((B.holo (w 0)).comp hw)
  have project {J : Type} [Field J] [CMType J] [WeilData J] {η : K →+* ℂ}
      {C : SignedCharts η M J} {τ : ℂ ≃+* ℂ} (R : FibreReading (ι := ι) C τ)
      {v : ℂ → InfinitePlace J × Unit → ℂ} {x} (hx : IsTaylorArc (fun z ↦ R.point (v z)) x) :
      IsTaylorArc (fun z ↦ C.point (v z)) (x ≫ π) := by
    simpa only [R.project] using hx.comp π
  have hx' := project A hx
  have hy' := project B hy
  have eqn := arc _ _ hx' hy'
  have eF := FibreReading.map_arc A B hx hy eqn
  have ho : specMap σ.toRingHom ≫ G.chart.point 0 = D.chart.point 0 := by
    rw [signedCharts_point_zero G.chart, signedCharts_point_zero D.chart, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hi' : LandsIn (D.chart.point 0) (M.line.opens i) := ho ▸ hi.comp _
  constructor
  · let f := M.frame 2 (fun _ ↦ i,i)
    have hf := (M.cubical 2).1.1 (fun _ ↦ i,i)
    have hU := G.chart.frame_lands (N := 2) hi (by simpa using hi)
    have hmap := regularFactor_map f hf σ hx' hy' (v₀ ▸ hU) eqn
    simp only [v₀,w₀] at hmap
    exact ⟨_, G.chart.basisTaylor_double i hi hv v₀ hx',
      hmap.symm ▸ D.chart.basisTaylor_double i hi' hw w₀ hy'⟩
  · obtain ⟨b,c,hb,hc,pic⟩ := law
    let L := M.line.pull π
    have hp : ((L.mul L).mul (L.pull b)).picClass = (L.pull c).picClass := pic
    obtain ⟨r,hr⟩ := LineBundle.picClass_eq_iff.mp hp
    have hbc : ∀ z, A.point (cmActionFock E Unit a z) = A.point z ≫ b := hb
    have hcc (z : V) : A.point (cmActionFock E Unit (1+a) z) = A.point z ≫ c := by
      have e : cmActionFock E Unit (1+a) z = z + cmActionFock E Unit a z := by simp
      exact e ▸ hc z
    have src (d : 𝓞 E) (z : V) : G.chart.expMap (cmActionFock E Unit d z) = d • G.chart.expMap z := by
      rw [G.exp_eq]; exact hG d z
    have dst (d : 𝓞 E) (z : V') :
        D.chart.expMap (cmActionFock (WithPlaceEmbedding E pe) Unit d z) = d • D.chart.expMap z := by
      rw [D.exp_eq]; exact hD d z
    have hb' := B.transport_scalar a (src a) (dst a) b hbc
    have hc' := B.transport_scalar (1+a) (src _) (dst _) c hcc
    have tr : a + star a = 1 := by rw [star_traceOneStarInt]; abel
    have e₁ := A.traceFactor a tr hbc hcc hr hi hv v₀ hx
    have e₂ := B.traceFactor a tr hb' hc' hr hi' hw w₀ hy
    let j := (((i,i),i),i)
    have hiA := A.lands.mpr hi
    have hU : LandsIn (A.point 0) ((((L.mul L).mul (L.pull b)).mul (L.pull c).inv).opens j) :=
      landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨landsIn_inf.mpr ⟨hiA,hiA⟩,
        landsIn_preimage.mpr ((hbc 0) ▸ (by simpa only [map_zero] using hiA))⟩,
        landsIn_preimage.mpr ((hcc 0) ▸ (by simpa only [map_zero] using hiA))⟩
    have hmap := regularFactor_map (r j) (hr.1.1 j) σ hx hy (v₀ ▸ hU) eF
    simp only [v₀,w₀] at hmap
    exact ⟨_, e₁, hmap.symm ▸ e₂⟩

/-- Trace-one separation removes the free quadratic coefficient in the conjugacy
of the origin frame. Only first-order agreement of the marked group tangents
is required. -/
theorem GeometricFibreChart.map_basisTaylor_of_traceOne
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] [NumberField K]
    (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    [WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)]
    (G : GeometricFibreChart ι M (P.E s))
    (D : GeometricFibreChart (σ.toRingHom.comp ι) M
      (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    [ModuleObj (𝓞 (P.E s)) M.group] (hG : G.IsCMMarked) (hD : D.IsCMMarked)
    (law : HasTraceOnePicardLaw (M.line.pull π) (atGeneric (O := ℂ) G.uniformization.expMap))
    (d : InfinitePlace (P.E s) → ℂ) {i : M.chart} (hi : LandsIn (G.chart.point 0) (M.line.opens i)) :
    let e := placeEquivOfRingEquiv (P.E s) σ
    let transport := fun (v : InfinitePlace (P.E s) × Unit → ℂ) p ↦
      σ (v (e.symm p.1,p.2)) * d (e.symm p.1)
    (∀ v t u, IsTaylorArc (fun z : ℂ ↦ G.chart.point (z • v)) t →
      IsTaylorArc (fun z : ℂ ↦ D.chart.point (z • transport v)) u →
      specMap (FormalRay.trunc 2) ≫ specMap (PowerSeries.map σ.toRingHom) ≫ t =
        specMap (FormalRay.trunc 2) ≫ u) →
    ∀ v, PowerSeries.map σ.toRingHom (G.chart.basisTaylor i (fun z ↦ z • v)) =
      D.chart.basisTaylor i (fun z ↦ z • transport v) := by
  intro e transport first
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let a := traceOneStarInt (P.E s)
  let b : P.Φ s × Unit → ℂ := fun p ↦ Φ p.1 (a : P.E s)
  let L : (P.Φ s × Unit → ℂ) →L[ℂ] (InfinitePlace E' × Unit → ℂ) :=
    ContinuousLinearMap.pi fun p ↦ d (e.symm p.1) • ContinuousLinearMap.proj (e.symm p.1,p.2)
  let F (z) := G.chart.basis z i / G.chart.basis 0 i
  let H (z) := D.chart.basis (L z) i / D.chart.basis 0 i
  have ho : specMap σ.toRingHom ≫ G.chart.point 0 = D.chart.point 0 := by
    rw [signedCharts_point_zero G.chart, signedCharts_point_zero D.chart, ← Category.assoc, ← Spec.map_comp]; rfl
  have hi' : LandsIn (D.chart.point 0) (M.line.opens i) := ho ▸ hi.comp _
  have h₁ : AnalyticAt ℂ F 0 := (G.chart.analytic 0 i hi).div_const
  have h₂ : AnalyticAt ℂ H 0 :=
    ((D.chart.analytic 0 i hi').comp_of_eq (L.analyticAt 0) L.map_zero).div_const
  have F₀ : F 0 = 1 := div_self (G.chart.nonzero 0 i hi)
  have H₀ : H 0 = 1 := by simpa only [H,L.map_zero] using div_self (D.chart.nonzero 0 i hi')
  let C (v : P.Φ s × Unit → ℂ) := G.chart.basisTaylor i (fun z ↦ z • v)
  let B (v : P.Φ s × Unit → ℂ) := D.chart.basisTaylor i (fun z ↦ z • transport v)
  have line (v : P.Φ s × Unit → ℂ) :
      (taylorAtZero fun z : ℂ ↦ H (z • (σ ∘ v))) = B v := by
    apply congrArg taylorAtZero
    funext z
    change D.chart.basis (L (z • _)) i / _ = D.chart.basis (z • _) i / _
    rw [map_smul]
    have eq : L (σ ∘ v) = transport v := funext fun p ↦ mul_comm _ _
    rw [eq]
  have beta (v : P.Φ s × Unit → ℂ) (r : 𝓞 (P.E s)) :
      transport (cmActionFock (P.E s) Unit r v) = cmActionFock E' Unit r (transport v) := by
    funext p
    change σ (Φ (e.symm p.1) (r : P.E s) * v (e.symm p.1, p.2)) * d (e.symm p.1) =
      σ (Φ (e.symm p.1) (r : P.E s)) * (σ (v (e.symm p.1, p.2)) * d (e.symm p.1))
    rw [map_mul, mul_assoc]
  have twice (v : P.Φ s × Unit → ℂ) : transport (2 • v) = 2 • transport v := by
    ext p
    simp only [transport,two_nsmul, Pi.add_apply,map_add,add_mul]
  have beta₁ (v : P.Φ s × Unit → ℂ) : cmActionFock (P.E s) Unit a v = b * v := rfl
  have beta₂ (v : P.Φ s × Unit → ℂ) : cmActionFock (P.E s) Unit (1+a) v = (1+b) * v := by
    ext p; simp [b,cmActionFock_apply,add_mul]
  have pair (v : P.Φ s × Unit → ℂ) :
      (∃ r : PowerSeries ℂ, C (2 • v) = C v ^ 4 * r ∧ B (2 • v) = B v ^ 4 * PowerSeries.map σ.toRingHom r) ∧
      (∃ r : PowerSeries ℂ, C ((1+b)*v) = C v ^ 2 * C (b*v) * r ∧
        B ((1+b)*v) = B v ^ 2 * B (b*v) * PowerSeries.map σ.toRingHom r) := by
    have scale {J : Type} (w : J → ℂ) (z : ℂ) : (2*z) • w = 2 • (z • w) := by
      ext j; simp [two_mul,add_mul]
    obtain ⟨u,h⟩ := G.matched_basis_factors D hG hD law hi
      (v := fun z : ℂ ↦ z • v) (w := fun z : ℂ ↦ z • transport v)
      (analyticAt_id.smul analyticAt_const) (analyticAt_id.smul analyticAt_const)
      (zero_smul ..) (zero_smul ..) (fun t u ht hu ↦ G.chart.map_originTaylorArc_of_tangent σ.toRingHom
        D.chart (scale v) (scale _) (zero_smul ..) (zero_smul ..) ht hu (first v t u ht hu))
    constructor
    · simpa only [C,B,twice,smul_comm (2 : ℕ)] using u
    · simpa only [C,B,← beta₁,← beta₂,beta,map_smul] using h
  have all := map_taylor_of_traceOne_factors σ h₁ h₂ F₀ H₀ b
    (fun p q ↦ markedTraceOne_separates P s p.1 q.1)
  dsimp only at all
  simp only [line] at all
  exact all (fun w ↦ (pair w).1) (fun w ↦ (pair w).2)

end ERH.VacuumDescent.CubicalFibreModel

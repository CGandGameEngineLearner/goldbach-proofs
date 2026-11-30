import Lib.CM.Colmez.BaseChangeChart
import Lib.Shimura.AbelianScheme.CMOrderCoefficients
import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Derivatives.Vacuum.JointStageRealization

/-!
# The coordinate series of an étale chart through the integral zero, at every place

Let `G` be a marked principal CM stage over the integers of a number field `K`, and `z` étale
coordinates of its group on an open `V` that contains the whole integral zero section (the chart
of the joint stage contract `ERH.JointStageChartData`). Let `X₀` be power series over `K` whose
restrictions to every complex line are the Taylor series of the coordinates `z` along the
exponential of the stage at scales `t` (the contract's `hX₀_reads`). Then, at every prime `p` at
which the marked axes `t τ • e_τ` are integral Lie vectors of the model over the valuation ring:

* `…MarkedPrincipalCMStage.norm_coeff_chartSeries_le_one`: the coefficients of the `X₀ τ` in
  degrees `< p` are `p`-integral.

No splitting hypothesis on `p` enters, and the chart is arbitrary: it may come from an existence
theorem. The proof takes the matched formal point of the model at the place in the pulled-back
chart: its complex centre is the Taylor point of the scaled exponential, its integral centre is
the formal point along the chart, and its parameters are the series `X₀`
(`New.MarkedFrame.exists_matchedFormalPoint_param_eq_series`). The ring of the
smooth chart of the formal group law in these parameters is closed under the marked derivatives
and its elements are integral at the origin.

The integrality of the marked axes at a place is stated without a theta model
(`ERH.ThetaModel.IsIntegralMarkedTangentAt`). It follows from integral tangents over the integers
of the coefficient field, for arbitrary scales
(`…MarkedPrincipalCMStage.isIntegralMarkedTangentAt_of_integralTangents`), and these pass to a
base change of the stage (`…MarkedPrincipalCMStage.integralTangents_of_isBaseChangeOf`).

On the joint stage contract this gives:

* `ERH.JointStageChartData.norm_coeff_X₀_le_one`: the same statement for the chart of the contract
  (in degree one this is the tangent payload `JointStageTangentData`, which has its own producer
  and is not restated here; the degrees `2, …, p - 1` are what the split-unit conditions add);
* `ERH.JointStageChartData.splitUnitAt`, `ERH.JointStageChartData.split_unit`: the split-unit
  conditions for `(U₀, X₀)` from the frame bound (second clause) and the unit Jacobian (fourth
  clause). These two clauses remain premises: the first is a statement about the frame of the
  line, the second says that the marked axes are a basis of the integral tangent module;
* `ERH.JointStageChartData.isIntegralMarkedTangentAt`,
  `ERH.JointStageChartData.split_unit_of_canonicalIntegralTangents`: the same from the integral
  tangents of the canonical stage `ERH.canonicalCMStage P s` at the scales of the chart, in the
  form of the premise of `ERH.DivisibilityAssembly.hasIntegralMarkedTangents_canonicalCMStageOver`.
-/

noncomputable section

open New New.MarkedFrame New.Variety New.ModelDescent NumberField MvPowerSeries AlgebraicGeometry
  CategoryTheory PointFn ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory Topology

namespace New.MarkedFrame

open CommRingCat

variable {S : Scheme.{0}} {A : Over S} [AddObj A] {O : Type} [CommRing O] [ValuativeArc O]
  {f : Spec ⟨O⟩ ⟶ S} {Ap : Over (Spec ⟨O⟩)} [IsAbelianScheme Ap] {q : (Over.map f).obj Ap ⟶ A}
  {p : ℕ} [Fact p.Prime] [PadicPlace p] {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
  {V : A.left.Opens} {z : Y → Γ(A.left, V)} {β : O →+* valRingCp p}

/-- **The matched formal point at a place whose parameters are the field series of a chart of
the global model.** Let `A` be a commutative group scheme over a base, `Ap` an abelian scheme
over a valuation ring of `ℂ` that is a base change of `A`, with a uniformisation `U`, and `z`
étale coordinates of `A` on an open that receives the zero section of `Ap`. Let `e'` be the
family of complex points of `A` through which the exponential of `Ap` factors, `x'` the Taylor
point of `w ↦ e' (t * w)`, and `T` power series over a field `K` with an embedding `σ` into `ℂ`,
without constant terms, whose images are the coordinates `z y` read on `x'` up to constants. If
the derivatives of the `z y` along the exponential in the scaled coordinate directions are
`p`-integral, the model at the place has a matched formal point with
`M.param y = (T y).map (ιₚ.comp σ)`. -/
theorem exists_matchedFormalPoint_param_eq_series (hq : AdditiveModelChange f q)
    (U : Uniformisation Ap (X → ℂ)) (t : X → ℂ) (hz : IsEtaleChart A.hom V z)
    (hgood : LandsIn ((0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left ≫ q.left) V)
    (hβ : ∀ a : O, (β a : ℂ_[p]) = ιₚ (algebraMap O ℂ a))
    (htan : ∀ i y, ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (z y) ⟨ℂ⟩
      (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left)) 0)‖ ≤ 1)
    {e' : (X → ℂ) → (Spec ⟨ℂ⟩ ⟶ A.left)} (he' : ∀ w, atGeneric U.expMap w ≫ q.left = e' w)
    {x' : Spec (of (MvPowerSeries X ℂ)) ⟶ A.left} (hx' : IsTaylorPoint (fun w ↦ e' (t * w)) x')
    {K : Type} [Field K] (σ : K →+* ℂ) (T : Y → MvPowerSeries X K) (c : Y → K)
    (hT : ∀ y, (T y).map σ = ofSection (z y) _ x' - C (σ (c y)))
    (hT0 : ∀ y, constantCoeff (T y) = 0) :
    ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p Y,
      ∀ y, M.param y = (T y).map (ιₚ.comp σ) := by
  let zero : Spec ⟨O⟩ ⟶ Ap.left := (0 : 𝟙_ (Over (Spec ⟨O⟩)) ⟶ Ap).left
  -- the pulled-back chart, on an affine open containing the zero section
  have hzG : IsEtaleChart Ap.hom (q.left ⁻¹ᵁ V) (pullChart q z) := IsEtaleChart.baseChange hq hz
  have h₀G : LandsIn zero (q.left ⁻¹ᵁ V) := landsIn_preimage.2 hgood
  obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset
    (x := zero (IsLocalRing.closedPoint O)) (landsIn_iff_mem.mp h₀G)
  have hWle' : W ≤ q.left ⁻¹ᵁ V := hWle
  let zW : Y → Γ(Ap.left, W) := fun y ↦ Ap.left.presheaf.map (homOfLE hWle').op (pullChart q z y)
  have hzW : IsEtaleChart Ap.hom W zW := IsEtaleChart.mono hWle' hzG
  have h₀W : LandsIn zero W := landsIn_iff_mem.mpr hxW
  have hval (y : Y) {C' : CommRingCat} (x : Spec C' ⟶ Ap.left) (hx : LandsIn x W) :
      ofSection (zW y) C' x = ofSection (z y) C' (x ≫ q.left) := by
    change ofSection (Ap.left.presheaf.map (homOfLE hWle').op (pullChart q z y)) C' x = _
    rw [ofSection_map (s := pullChart q z y) (homOfLE hWle').op hx]
    exact ofSection_pull (p := q) (z y) C' x
  have hU0 : LandsIn (atGeneric U.expMap 0) W := by
    rw [atGeneric_expMap_zero]
    exact h₀W.comp _
  obtain ⟨M, hx, hparam⟩ := exists_matchedFormalPoint U t hW hzW h₀W hβ
    (fun x hx i y ↦ by
      rw [constantCoeff_pderiv_chartParam_eq_deriv β h₀W hx i y]
      have hev : ∀ᶠ c : ℂ in 𝓝 0, LandsIn (atGeneric U.expMap (c • Pi.single i (t i))) W := by
        have h1 := ((U.immersive 0).1 (isRegularOn_ofSection (zW y)) hU0).1
        have hcont : Filter.Tendsto (fun c : ℂ ↦ c • (Pi.single i (t i) : X → ℂ)) (𝓝 0) (𝓝 0) :=
          (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ _)
        exact hcont.eventually h1
      have hfun : (fun c : ℂ ↦ ofSection (zW y) ⟨ℂ⟩ (atGeneric U.expMap (c • Pi.single i (t i))))
          =ᶠ[𝓝 0] fun c ↦ ofSection (z y) ⟨ℂ⟩
            (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left) :=
        hev.mono fun c hc ↦ hval y _ hc
      rw [hfun.deriv_eq]
      exact htan i y)
  refine ⟨M, fun y ↦ ?_⟩
  have hxW' : LandsIn M.complexPoint W := by
    have h0 : LandsIn ((fun w : X → ℂ ↦ atGeneric U.expMap (t * w)) 0) W := by
      change LandsIn (atGeneric U.expMap (t * 0)) W
      rw [mul_zero]
      exact hU0
    exact (hx h0).1
  have hzeroW : LandsIn (integralZero (A := Ap) β) W := h₀W.comp _
  -- the parameter in the global coordinates
  have hglobal : M.param y = MvPowerSeries.map ιₚ (ofSection (z y) _ (M.complexPoint ≫ q.left)) -
      C ((ofSection (z y) _ (integralZero (A := Ap) β ≫ q.left) : valRingCp p) : ℂ_[p]) := by
    rw [hparam]
    change MvPowerSeries.map ιₚ (ofSection (zW y) _ M.complexPoint) -
      C ((ofSection (zW y) _ (integralZero (A := Ap) β) : valRingCp p) : ℂ_[p]) = _
    rw [hval y _ hxW', hval y _ hzeroW]
  -- the two Taylor points of the same family
  have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap (t * w) ≫ q.left) = fun w ↦ e' (t * w) :=
    funext fun w ↦ he' (t * w)
  have hxq : M.complexPoint ≫ q.left = x' := by
    have h1 := hx.comp_hom q.left
    rw [hfam] at h1
    exact h1.unique hx'
  have hmap : MvPowerSeries.map ιₚ ((T y).map σ) = (T y).map (ιₚ.comp σ) := by
    ext n
    simp only [coeff_map, RingHom.comp_apply]
  have h1 : M.param y = (T y).map (ιₚ.comp σ) + C (ιₚ (σ (c y)) -
      ((ofSection (z y) _ (integralZero (A := Ap) β ≫ q.left) : valRingCp p) : ℂ_[p])) := by
    rw [hglobal, hxq, ← hmap, hT y, map_sub, map_sub, MvPowerSeries.map_C]
    ring
  have h2 := congrArg constantCoeff h1
  rw [M.centered y, map_add, constantCoeff_map, hT0 y, map_zero, zero_add, constantCoeff_C]
    at h2
  rw [h1, ← h2, map_zero, add_zero]

end New.MarkedFrame

namespace ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The Taylor series of a function minus a constant. -/
private lemma taylorAtZero_sub_const (f : ℂ → ℂ) (c : ℂ) :
    taylorAtZero (fun z ↦ f z - c) = taylorAtZero f - PowerSeries.C c := by
  ext n
  rcases n with _ | n
  · simp [coeff_taylorAtZero]
  · have hC : PowerSeries.coeff (n + 1) (PowerSeries.C c) = 0 := by
      simp
    have hd : deriv (fun z ↦ f z - c) = deriv f := funext fun z ↦ deriv_sub_const c
    rw [map_sub, coeff_taylorAtZero, coeff_taylorAtZero, hC, sub_zero, iteratedDeriv_succ',
      iteratedDeriv_succ', hd]

/-! ### Integral tangents of the marked axes, without a theta model

The two statements of this section are the landed
`MarkedPrincipalCMStage.hasIntegralMarkedTangents_of_isBaseChangeOf` (`MarkedLieReading.lean`) and
`ERH.ThetaModel.IsIntegralMarkedTangentAt.of_hasIntegralMarkedTangents`
(`CMCartierMarkedStage.lean`) with the scales `t` as a free parameter in place of the upper scales
of a theta model over the coefficient field, by the same proofs. They are needed where the
integrality of the marked axes is used before a theta model exists (the payloads of the model
factory). -/

section Tangents

open New.Arakelov CommRingCat ERH.ThetaModel

open scoped Classical in
/-- **Integral tangents of the marked axes pass to a base change of the stage**, for arbitrary
scales `t`. -/
theorem integralTangents_of_isBaseChangeOf {M : IntermediateField ℚ ℂ} [NumberField M]
    (G : MarkedPrincipalCMStage P s K) (W : MarkedPrincipalCMStage P s M)
    (hbc : letI := G.action; (W.toIntegralCMStage P s).IsBaseChangeOf G.principal.group)
    (t : P.Φ s → ℂ)
    (htan : ∀ j : P.Φ s × Unit,
      ∃ x : Over.mk (intDualBase K) ⟶ G.principal.group,
        IsIntegralTangent G.principal.group x ∧
        IsJet (fun a ↦ (G.chart.expMap a).left) 0
          (LinearMap.applyₗ (Pi.single j (t j.1) : P.Φ s × Unit → ℂ))
          (specMap (dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left)) :
    ∀ j : P.Φ s × Unit,
      ∃ y : Over.mk (intDualBase M) ⟶ W.principal.group,
        IsIntegralTangent W.principal.group y ∧
        IsJet (fun a ↦ (W.chart.expMap a).left) 0
          (LinearMap.applyₗ (Pi.single j (t j.1) : P.Φ s × Unit → ℂ))
          (specMap (dualMap (M.val.toRingHom.comp (algebraMap (𝓞 M) M))) ≫ y.left) := by
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let _ : ModuleObj (𝓞 (P.E s)) W.principal.group := W.action
  obtain ⟨hKM, π, hπ, hmark⟩ := exists_markedBaseChange_of_isBaseChangeOf G W hbc
  let α : 𝓞 K →+* 𝓞 M := ringOfIntegersIncl hKM
  have hb : specMap (dualMap α) ≫ intDualBase K = intDualBase M ≫ specMap α := by
    rw [intDualBase, intDualBase, ← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp,
      dualMap_comp_inlHom]
  intro j
  let v : P.Φ s × Unit → ℂ := Pi.single j (t j.1)
  obtain ⟨x, hx, hjet⟩ := htan j
  obtain ⟨y, hy, _⟩ := hπ.existsUnique_push_eq (u := intDualBase M) rfl (dualRestrict α hb x)
  have hy_int : IsIntegralTangent W.principal.group y :=
    (hπ.isInfinitesimal_push_iff (dualFst (𝓞 M)) rfl y).1 (hy ▸ isInfinitesimal_dualRestrict α hb hx)
  have hhol : HolomorphicAt (fun a ↦ (W.chart.expMap a).left) 0 := W.chart.holomorphic 0
  obtain ⟨j₀, hj₀⟩ := hhol.exists_isJet (M := ℂ) (LinearMap.applyₗ v)
  have hj₀_eq : j₀ = specMap (dualMap (M.val.toRingHom.comp (algebraMap (𝓞 M) M))) ≫ y.left := by
    apply hπ.isPullback.hom_ext
    · have hyp : y.left ≫ π.left = specMap (dualMap α) ≫ x.left := congrArg Over.Hom.left hy
      rw [Category.assoc, hyp, ← Spec.map_comp_assoc, ← ofHom_comp, ← dualMap_comp]
      have hcomp_eq : (M.val.toRingHom.comp (algebraMap (𝓞 M) M)).comp α =
          K.val.toRingHom.comp (algebraMap (𝓞 K) K) := by
        ext a; rfl
      rw [hcomp_eq]
      have hjet_comp : IsJet (X := G.principal.group.left) (fun a ↦ (G.chart.expMap a).left) 0
          (LinearMap.applyₗ v) (j₀ ≫ π.left) := by
        have h1 := hj₀.comp_hom π.left
        simpa only [Function.comp_def, hmark] using h1
      exact hjet_comp.unique hjet
    · have hbase (a : P.Φ s × Unit → ℂ) :
          (W.chart.expMap a).left ≫ (W.principal.model W.parallelogram).group.hom = complexBase M.val.toRingHom :=
        Over.w (W.chart.expMap a)
      have h1 := hj₀.comp_base_eq hbase
      change j₀ ≫ W.principal.group.hom = _ at h1
      change j₀ ≫ W.principal.group.hom = _
      rw [h1, Category.assoc, Over.w y]
      change specMap (TrivSqZeroExt.inlHom ℂ ℂ) ≫ complexBase M.val.toRingHom =
        specMap (dualMap (M.val.toRingHom.comp (algebraMap (𝓞 M) M))) ≫ intDualBase M
      rw [complexBase, intDualBase, ← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp,
        dualMap_comp_inlHom]
  exact ⟨y, hy_int, hj₀_eq ▸ hj₀⟩

open scoped Classical in
/-- **Integral tangents of the marked axes over the integers of the coefficient field are
integral Lie vectors of the model at every place**, for arbitrary scales `t`. -/
theorem isIntegralMarkedTangentAt_of_integralTangents (G : MarkedPrincipalCMStage P s K)
    (t : P.Φ s → ℂ)
    (htan : ∀ j : P.Φ s × Unit,
      ∃ x : Over.mk (intDualBase K) ⟶ G.principal.group,
        IsIntegralTangent G.principal.group x ∧
        IsJet (fun a ↦ (G.chart.expMap a).left) 0
          (LinearMap.applyₗ (Pi.single j (t j.1) : P.Φ s × Unit → ℂ))
          (specMap (dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ x.left))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    IsIntegralMarkedTangentAt G t p := by
  intro j
  let D₀ := G.principal
  let A := (Over.pullback (integralBase K.val.toRingHom p)).obj D₀.group
  let U := principalCartierUniformisation D₀ G.uniformisation p
  let π_int : A.left ⟶ D₀.group.left :=
    Limits.pullback.fst D₀.group.hom (integralBase K.val.toRingHom p)
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase K.val.toRingHom) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) (integralBase K.val.toRingHom p) (A := D₀.group)
  obtain ⟨j_fc, hj_fc_bc, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫
      integralBase K.val.toRingHom p = complexBase K.val.toRingHom)
  let U₀ : Uniformisation A (P.Φ s × Unit → ℂ) :=
    Variety.uniformisationOfComplexFibre hj_fc_bc G.uniformisation
  have hU_eq (v : P.Φ s → ℂ) : atGeneric U.expMap v = atGeneric U₀.expMap (fun a ↦ v a.1) := by
    rw [principalCartierUniformisation_generic D₀ G.uniformisation hj_fc,
      Variety.uniformisationOfComplexFibre_generic hj_fc_bc G.uniformisation]
  have hproj_exp₀ (v : P.Φ s × Unit → ℂ) :
      atGeneric U₀.expMap v ≫ π_int = (G.chart.expMap v).left := by
    rw [Variety.uniformisationOfComplexFibre_generic hj_fc_bc G.uniformisation, Category.assoc]
    change (G.uniformisation.expMap v).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj (integralBase K.val.toRingHom p)).counit.app D₀.group).left) = _
    rw [hj_fc]; rfl
  obtain ⟨y, hy, hjet⟩ := htan (j, ())
  have hjet₀ : IsJet (fun v : P.Φ s × Unit → ℂ ↦ atGeneric U₀.expMap v ≫ π_int) 0
      (LinearMap.applyₗ (Pi.single (j, ()) (t j) : P.Φ s × Unit → ℂ))
      (specMap (New.Arakelov.dualMap (K.val.toRingHom.comp (algebraMap (𝓞 K) K))) ≫ y.left) := by
    simp_rw [hproj_exp₀]; exact hjet
  obtain ⟨v_t, hv_inf, hv_t⟩ :=
    integralLieVector_of_integral_tangent K.val.toRingHom U₀ (Pi.single (j, ()) (t j)) y hy hjet₀
  refine ⟨v_t, hv_inf, fun W hW f ↦ ?_⟩
  have hvec (c : ℂ) :
      atGeneric U.expMap (c • (Pi.single j (t j) : P.Φ s → ℂ)) =
        atGeneric U₀.expMap (c • (Pi.single (j, ()) (t j) : P.Φ s × Unit → ℂ)) := by
    rw [hU_eq]; congr 1; ext ⟨k, ⟨⟩⟩
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  change (PointFn.ofSection f _ v_t.left).snd.val =
    deriv (fun c : ℂ ↦ PointFn.ofSection f (CommRingCat.of ℂ)
      (atGeneric U.expMap (c • (Pi.single j (t j) : P.Φ s → ℂ)))) 0
  simp_rw [hvec]
  exact hv_t W hW f

end Tangents

/-- **The coordinate series of an étale chart through the integral zero are `p`-integral in
degrees `< p`**, at every prime at which the marked axes are integral Lie vectors. -/
theorem norm_coeff_chartSeries_le_one (G : MarkedPrincipalCMStage P s K) (t : P.Φ s → ℂ)
    {V : G.principal.group.left.Opens} (z : P.Φ s → Γ(G.principal.group.left, V))
    (hz : IsEtaleChart G.principal.group.hom V z)
    (h0_V : LandsIn
      (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left V)
    (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K) (hX₀ : ∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0)
    (hX₀_reads : ∀ (j : P.Φ s) (v : P.Φ s → ℂ),
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z j) _ (G.chart.point (fun y ↦ t y.1 * (c * v y.1))) -
          PointFn.ofSection (z j) _ (G.chart.point 0)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hlie : ERH.ThetaModel.IsIntegralMarkedTangentAt G t p)
    (τ : P.Φ s) (α : P.Φ s →₀ ℕ) (hα : α.degree < p) :
    ‖ιₚ (K.val (coeff α (X₀ τ)))‖ ≤ 1 := by
  classical
  let D₀ := G.principal
  let σ : K →+* ℂ := K.val.toRingHom
  let f := integralBase σ p
  let A := (Over.pullback f).obj D₀.group
  let q : (Over.map f).obj A ⟶ D₀.group := (Over.mapPullbackAdj f).counit.app D₀.group
  let U := ERH.ThetaModel.principalCartierUniformisation D₀ G.uniformisation p
  let β := New.Parameters.embValRingToValRingCp (p := p)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := p)
  let o : Spec (CommRingCat.of (𝓞 K)) ⟶ D₀.group.left :=
    (0 : Over.mk (𝟙 (Spec (CommRingCat.of (𝓞 K)))) ⟶ D₀.group).left
  -- the model at the place is an additive base change of the stage
  let : ModuleObj ℤ D₀.group := New.instModuleObjInt
  have hH_c := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := D₀.group)
  have hH_i := Variety.isGroupBaseChange_counit (O := ℤ) f (A := D₀.group)
  obtain ⟨j_fc, -, hj_fc⟩ := IsGroupBaseChange.exists_factorThrough hH_i hH_c
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := p)) ≫ f =
      complexBase σ)
  have hq : AdditiveModelChange f q := AdditiveModelChange.of_linear hH_i
  -- the exponential of the model at the place projects to the exponential of the stage chart
  let e' : (P.Φ s → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ D₀.group.left) :=
    fun w ↦ G.chart.point (fun y ↦ w y.1)
  have he' (w : P.Φ s → ℂ) : atGeneric U.expMap w ≫ q.left = e' w := by
    rw [ERH.ThetaModel.principalCartierUniformisation_generic D₀ G.uniformisation hj_fc,
      Category.assoc]
    change (G.uniformisation.expMap (fun i ↦ w i.1)).left ≫
      (j_fc.left ≫ ((Over.mapPullbackAdj f).counit.app D₀.group).left) = _
    rw [hj_fc]
    rfl
  -- the zero section of the model at the place maps to the integral zero section
  have hzero : (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ q.left =
      f ≫ o := by
    have pushed := congrArg CommaMorphism.left (hH_i.push_zero (u := 𝟙 _) (Category.id_comp f))
    exact pushed.trans (New.Arakelov.comp_zeroSection _).symm
  have hgood : LandsIn
      ((0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left ≫ q.left) V := by
    rw [hzero]
    exact h0_V.comp _
  have h₀ : LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := p))))) ⟶ A).left
      (q.left ⁻¹ᵁ V) := landsIn_preimage.2 hgood
  -- the marked axes have integral derivatives in the pulled-back coordinates
  have htan (i y : P.Φ s) : ‖ιₚ (deriv (fun c : ℂ ↦ ofSection (z y) ⟨ℂ⟩
      (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left)) 0)‖ ≤ 1 := by
    obtain ⟨v, -, readv⟩ := hlie i
    have h1 := readv (q.left ⁻¹ᵁ V) h₀ (pullChart q z y)
    have hfun : (fun c : ℂ ↦ ofSection (pullChart q z y) ⟨ℂ⟩
        (atGeneric U.expMap (c • Pi.single i (t i)))) =
        fun c ↦ ofSection (z y) ⟨ℂ⟩ (atGeneric U.expMap (c • Pi.single i (t i)) ≫ q.left) :=
      funext fun c ↦ ofSection_pull (p := q) (z y) _ _
    rw [hfun] at h1
    rw [← h1]
    exact (ofSection (pullChart q z y) _ v.left).snd.property
  -- the Taylor point of the scaled exponential, pushed to the stage
  obtain ⟨x, hx⟩ := exists_isTaylorPoint _ (holomorphicAt_expMap_mul U t)
  have hx' : IsTaylorPoint (fun w ↦ e' (t * w)) (x ≫ q.left) := by
    have h1 := hx.comp_hom q.left
    have hfam : (fun w : P.Φ s → ℂ ↦ atGeneric U.expMap (t * w) ≫ q.left) =
        fun w ↦ e' (t * w) := funext fun w ↦ he' (t * w)
    rwa [hfam] at h1
  -- the origin of the complex fibre
  have hpoint0 : G.chart.point 0 = complexBase σ ≫ o := SignedCharts.point_zero G.chart
  have h0' : LandsIn (e' (t * 0)) V := by
    change LandsIn (G.chart.point (fun y ↦ (t * (0 : P.Φ s → ℂ)) y.1)) V
    have hz0 : (fun y : P.Φ s × Unit ↦ (t * (0 : P.Φ s → ℂ)) y.1) = 0 := by
      funext y
      simp
    rw [hz0, hpoint0]
    exact h0_V.comp _
  -- the field series are the coordinates read on the Taylor point, up to constants
  let c (y : P.Φ s) : K := algebraMap (𝓞 K) K (ofSection (z y) (CommRingCat.of (𝓞 K)) o)
  have hconst (y : P.Φ s) : ofSection (z y) (CommRingCat.of ℂ) (G.chart.point 0) = σ (c y) := by
    rw [hpoint0]
    exact (isRegularOn_ofSection (z y)) (CommRingCat.ofHom (σ.comp (algebraMap (𝓞 K) K))) o h0_V
  have hT (y : P.Φ s) :
      (X₀ y).map σ = ofSection (z y) _ (x ≫ q.left) - C (σ (c y)) := by
    refine eq_of_forall_alongLine fun v ↦ ?_
    have h_read := (hx' h0').2 (ofSection (z y)) (isRegularOn_ofSection _) v
    rw [map_sub, alongLine_C, h_read, ← hconst y, ← taylorAtZero_sub_const]
    exact hX₀_reads y v
  -- the matched formal point at the place, with parameters the field series
  obtain ⟨M, hparam⟩ :=
    exists_matchedFormalPoint_param_eq_series hq U t hz hgood hβ htan
      (e' := e') he' hx' σ X₀ c hT hX₀
  let R := SmoothChart.ofGroupLaw M.param M.centered M.law M.addition M.tangent
  have hmem : M.param τ ∈ R.ring := by
    rw [← coordinatePullback_X M.param M.centered τ]
    exact SmoothChart.ofGroupLaw_mem _ _ _ _ _ _
  have h3 := norm_coeff_le_one_of_pderiv_closed (R.ring : Set (MvPowerSeries (P.Φ s) ℂ_[p]))
    R.eval_integral R.deriv_mem α hα _ hmem
  rw [hparam τ, coeff_map] at h3
  exact h3

end ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} {s : ℕ}

/-- **The coordinate series of the joint stage chart are `p`-integral in degrees `< p`**, at
every prime at which the marked axes of the chart data are integral Lie vectors. -/
theorem JointStageChartData.norm_coeff_X₀_le_one (C : JointStageChartData P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (hlie : ERH.ThetaModel.IsIntegralMarkedTangentAt C.stage C.s_upper p)
    (τ : P.Φ s) (α : P.Φ s →₀ ℕ) (hα : α.degree < p) :
    ‖ιₚ (C.chartField.val (coeff α (C.X₀ τ)))‖ ≤ 1 :=
  C.stage.norm_coeff_chartSeries_le_one C.s_upper C.z C.hz C.h0_V C.X₀ C.hX₀ C.hX₀_reads p hlie
    τ α hα

/-- **The split-unit conditions for the joint stage chart at a prime.** The third clause (the
coordinate series) is proved; the second (the frame series) and the fourth (the unit Jacobian)
are premises. -/
theorem JointStageChartData.splitUnitAt (C : JointStageChartData P s)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hlie : ERH.ThetaModel.IsIntegralMarkedTangentAt C.stage C.s_upper p)
    (hU : ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (C.chartField.val (coeff α C.U₀))‖ ≤ 1)
    (hdet : ‖ιₚ (C.chartField.val
      (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) :
    ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ := by
  refine ⟨?_, hU, fun τ α hα ↦ C.norm_coeff_X₀_le_one p hlie τ α hα, hdet⟩
  change ‖ιₚ (C.chartField.val (constantCoeff C.U₀))‖ = 1
  rw [C.hU₀_one, map_one, map_one, norm_one]

/-- **The field `split_unit` of the split-level payload of the joint stage contract**, from the
integrality of the marked axes, the frame bound and the unit Jacobian at the completely split
primes. -/
theorem JointStageChartData.split_unit (C : JointStageChartData P s)
    (hlie : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.ThetaModel.IsIntegralMarkedTangentAt C.stage C.s_upper p)
    (hU : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (C.chartField.val (coeff α C.U₀))‖ ≤ 1)
    (hdet : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ‖ιₚ (C.chartField.val
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ :=
  fun {p} _ _ hsp ↦ C.splitUnitAt (hlie p hsp) (hU p hsp) (hdet p hsp)

/-! ### From the integral tangents of the canonical stage

The integral tangents of the marked axes are supplied on the canonical stage
`ERH.canonicalCMStage P s`, in the form of the premise of
`ERH.DivisibilityAssembly.hasIntegralMarkedTangents_canonicalCMStageOver`. They give the
integrality of the marked axes of the joint stage chart at every place, hence the third clause of
the split-unit conditions, with no theta model. -/

/-- **The marked axes of the joint stage chart are integral Lie vectors at every place**, from
the integral tangents of the canonical stage at the scales of the chart. -/
theorem JointStageChartData.isIntegralMarkedTangentAt (C : JointStageChartData P s)
    (htan : ∀ j : P.Φ s × Unit,
      ∃ x : Over.mk (New.Arakelov.intDualBase (ERH.canonicalCMStageField P s)) ⟶
          (ERH.canonicalCMStage P s).principal.group,
        New.Arakelov.IsIntegralTangent (ERH.canonicalCMStage P s).principal.group x ∧
        New.IsJet (fun a ↦ ((ERH.canonicalCMStage P s).chart.expMap a).left) 0
          (LinearMap.applyₗ (Pi.single j (C.s_upper j.1) : P.Φ s × Unit → ℂ))
          (specMap (New.Arakelov.dualMap
            ((ERH.canonicalCMStageField P s).val.toRingHom.comp
              (algebraMap (𝓞 (ERH.canonicalCMStageField P s)) (ERH.canonicalCMStageField P s)))) ≫
            x.left))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ERH.ThetaModel.IsIntegralMarkedTangentAt C.stage C.s_upper p :=
  MarkedPrincipalCMStage.isIntegralMarkedTangentAt_of_integralTangents C.stage C.s_upper
    (MarkedPrincipalCMStage.integralTangents_of_isBaseChangeOf (ERH.canonicalCMStage P s) C.stage
      (ERH.canonicalCMStageOver_isBaseChangeOf P s C.chartField C.le_chartField) C.s_upper htan) p

/-- **The field `split_unit` of the split-level payload from the integral tangents of the
canonical stage**, the frame bound and the unit Jacobian at the completely split primes. -/
theorem JointStageChartData.split_unit_of_canonicalIntegralTangents (C : JointStageChartData P s)
    (htan : ∀ j : P.Φ s × Unit,
      ∃ x : Over.mk (New.Arakelov.intDualBase (ERH.canonicalCMStageField P s)) ⟶
          (ERH.canonicalCMStage P s).principal.group,
        New.Arakelov.IsIntegralTangent (ERH.canonicalCMStage P s).principal.group x ∧
        New.IsJet (fun a ↦ ((ERH.canonicalCMStage P s).chart.expMap a).left) 0
          (LinearMap.applyₗ (Pi.single j (C.s_upper j.1) : P.Φ s × Unit → ℂ))
          (specMap (New.Arakelov.dualMap
            ((ERH.canonicalCMStageField P s).val.toRingHom.comp
              (algebraMap (𝓞 (ERH.canonicalCMStageField P s)) (ERH.canonicalCMStageField P s)))) ≫
            x.left))
    (hU : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (C.chartField.val (coeff α C.U₀))‖ ≤ 1)
    (hdet : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ‖ιₚ (C.chartField.val
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀ :=
  C.split_unit (fun p _ _ _ ↦ C.isIntegralMarkedTangentAt htan p) hU hdet

/-- The statement `JointStageChartData.split_unit` has the type of the field `split_unit` of
`JointStageSplitLevelData`, and the premise `htan` has the type of the premise of
`ERH.DivisibilityAssembly.hasIntegralMarkedTangents_canonicalCMStageOver`. -/
example (C : JointStageChartData P s) (L : JointStageSplitLevelData P s C)
    (TM : ERH.ThetaModel P s) (hs : TM.s_upper = C.s_upper)
    (htan : ∀ j : P.Φ s × Unit,
      let v := (Pi.single j (TM.s_upper j.1) : P.Φ s × Unit → ℂ)
      ∃ x : Over.mk (New.Arakelov.intDualBase (ERH.canonicalCMStageField P s)) ⟶
          (ERH.canonicalCMStage P s).principal.group,
        New.Arakelov.IsIntegralTangent (ERH.canonicalCMStage P s).principal.group x ∧
        New.IsJet (fun a ↦ ((ERH.canonicalCMStage P s).chart.expMap a).left) 0
          (LinearMap.applyₗ v)
          (specMap (New.Arakelov.dualMap
            ((ERH.canonicalCMStageField P s).val.toRingHom.comp
              (algebraMap (𝓞 (ERH.canonicalCMStageField P s)) (ERH.canonicalCMStageField P s)))) ≫
            x.left))
    (hU : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (C.chartField.val (coeff α C.U₀))‖ ≤ 1)
    (hdet : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      ‖ιₚ (C.chartField.val
        (Matrix.of fun τ τ' : P.Φ s ↦ coeff (Finsupp.single τ' 1) (C.X₀ τ)).det)‖ = 1) :
    JointStageSplitLevelData P s C :=
  ⟨C.split_unit_of_canonicalIntegralTangents (hs ▸ htan) hU hdet, L.oneCopy_level_lower⟩

end ERH

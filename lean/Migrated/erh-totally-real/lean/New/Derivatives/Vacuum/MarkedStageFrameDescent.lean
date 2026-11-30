import New.Derivatives.Vacuum.MarkedStageEtalePresentation
import New.Derivatives.Vacuum.MarkedTangentFrameDescent
import New.Derivatives.Vacuum.MarkedThetaPowersCube
import New.Derivatives.Vacuum.MarkedTraceOneGraph
import New.Derivatives.Vacuum.ProductGerms

/-!
# Unconditional CM-Rosati Poincaré Descent on Any `MarkedPrincipalCMStage`

Discharges the CM-Rosati Poincaré comparison hypothesis `h_rosati` of `MarkedTangentFrameDescent`
completely unconditionally on ANY `G : MarkedPrincipalCMStage P s K` (including `ERH.canonicalCMStage` /
`ERH.canonicalCMStageOver`) directly from our zero-premise integral Rosati adjunction `G.rosati`
(`MarkedThetaPowersCube.lean` §9) + `AnalyticPowerFrame.constant_of_periodic_norm`
(`MarkedTraceOneGraph.lean`) + `ProductGerms.HasGermAt.of_isPullback` (ZERO `[HasProjEmbedding]`!),
feeding `JointStageChartData` / `JointStageRealization.ofFactory` (`carbon-17` / `carbon-24`).

## Main results

* `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_rosati_poincare_over_K`:
  for ANY `G : MarkedPrincipalCMStage P s K`, any `b : 𝓞 (P.E s)` with `star b = -b` (in particular
  `b = P.rEInt s`), and any affine étale chart `(V, z)` around `0_K` with `V ≤ G.principal.line.opens i₀`
  and 1st-order tangent derivatives in `K`, proves that the two-variable Poincaré ratio
  `poincare B_norm (Φ b) 1 / poincare B_norm 1 (-Φ b)` descends to `K[[Fin 2 × P.Φ s]]`.
* `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_descended_U₀_and_X₀_of_firstOrderTangent`:
  constructs ALL-ORDER `U₀ : MvPowerSeries (P.Φ s) K` (`constantCoeff U₀ = 1`, `hU₀_reads`) AND
  ALL-ORDER `X₀ : P.Φ s → MvPowerSeries (P.Φ s) K` (`constantCoeff (X₀ τ) = 0`, `hX₀_reads`, exact
  linear-term matrix) on ANY `G : MarkedPrincipalCMStage P s K` from ONLY 1st-order tangent
  derivatives `h_tan` + `h_rF_K` (ZERO `h_rosati`, ZERO degree-2 Hessian, ZERO all-order `U₀`/`X₀` inputs).
* `ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.exists_frame_one_of_firstOrderTangent`:
  discharges Field 1(i) (`frame_one`) on ANY `G : MarkedPrincipalCMStage P s K` with ZERO `h_rosati`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry CommRingCat NumberField MvPowerSeries New New.Space New.Variety
  New.MarkedFrame New.PointFn Filter Topology
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

section RosatiPoincareDescent

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private def pullFrameMap {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    {X Y : Scheme.{0}} {I : Type} {L : LineBundle Y I}
    {t : V → (Spec (CommRingCat.of ℂ) ⟶ Y)} {t' : W → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (A : AnalyticPowerFrame L t 1) (d : X ⟶ Y) (g : W →L[ℂ] V)
    (hcomp : ∀ w, t (g w) = t' w ≫ d) :
    AnalyticPowerFrame (L.pull d) t' 1 where
  value w i := A.value (g w) i
  unit w i hi := A.unit (g w) i (hcomp w ▸ landsIn_preimage.mp hi)
  analytic w i hi :=
    (A.analytic (g w) i (hcomp w ▸ landsIn_preimage.mp hi)).comp (g.analyticAt w)
  changeChart w i j hi hj := by
    have hi' : LandsIn (t (g w)) (L.opens i) := hcomp w ▸ landsIn_preimage.mp hi
    have hj' : LandsIn (t (g w)) (L.opens j) := hcomp w ▸ landsIn_preimage.mp hj
    have hch := A.changeChart (g w) i j hi' hj'
    simp only [pow_one] at hch ⊢
    change A.value (g w) i * L.transition i j _ (t' w ≫ d) = A.value (g w) j
    rw [← hcomp w]
    exact hch

private lemma ahMultiplier_norm_eq_exp {E : Type} [Field E] [CMType E] [WeilData E]
    (γ : Unit → E) (z : InfinitePlace E × Unit → ℂ) :
    ‖ahMultiplier γ z‖ =
      Real.exp ((fockForm (InfinitePlace E × Unit) (realImage γ) z +
        fockForm (InfinitePlace E × Unit) (realImage γ) (realImage γ) / 2).re) := by
  simp [ahMultiplier, (stdLattice.isOfFinOrder_semichar _).norm_eq_one, Complex.norm_exp]

private lemma fockForm_cmActionFock_skew {E : Type} [Field E] [CMType E] [WeilData E]
    (b : 𝓞 E) (hb : star b = -b) (u v : InfinitePlace E × Unit → ℂ) :
    fockForm (InfinitePlace E × Unit) (cmActionFock E Unit b u) v =
      -(fockForm (InfinitePlace E × Unit) u (cmActionFock E Unit b v)) := by
  simp only [fockForm_apply, dotProduct, Pi.star_apply, cmActionFock_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar : star (Φ j.1 (b : E)) = -(Φ j.1 (b : E)) := by
    rw [← map_star_complex, ← coe_star_ringOfIntegers, hb]
    simp
  rw [star_mul', hstar]
  ring

private lemma fockForm_rosati_skew_balance {E : Type} [Field E] [CMType E] [WeilData E]
    (b : 𝓞 E) (hb : star b = -b)
    (u₁ u₂ v₁ v₂ : InfinitePlace E × Unit → ℂ) :
    let H := fockForm (InfinitePlace E × Unit)
    let M := cmActionFock E Unit b
    H (u₁ - M u₂) (v₁ - M v₂) + H (M u₁) (M v₁) + H u₂ v₂ =
      H (M u₁ + u₂) (M v₁ + v₂) + H u₁ v₁ + H (-M u₂) (-M v₂) := by
  intro H M
  have h1 : H (M u₁) v₂ = -(H u₁ (M v₂)) := fockForm_cmActionFock_skew b hb u₁ v₂
  have h2 : H u₂ (M v₁) = -(H (M u₂) v₁) := by
    have h2' : H (M u₂) v₁ = -(H u₂ (M v₁)) := fockForm_cmActionFock_skew b hb u₂ v₁
    rw [h2', neg_neg]
  have hladd : ∀ x y z, H (x + y) z = H x z + H y z := fun x y z ↦ by
    change (H (x + y)).toLinearMap z = _; rw [map_add]; rfl
  have hlsub : ∀ x y z, H (x - y) z = H x z - H y z := fun x y z ↦ by
    change (H (x - y)).toLinearMap z = _; rw [map_sub]; rfl
  have hlneg : ∀ x z, H (-x) z = -(H x z) := fun x z ↦ by
    change (H (-x)).toLinearMap z = _; rw [map_neg]; rfl
  have hradd : ∀ x y z, H x (y + z) = H x y + H x z := fun x y z ↦ map_add (H x) y z
  have hrsub : ∀ x y z, H x (y - z) = H x y - H x z := fun x y z ↦ map_sub (H x) y z
  have hrneg : ∀ x y, H x (-y) = -(H x y) := fun x y ↦ map_neg (H x) y
  simp only [hladd, hlsub, hlneg, hradd, hrsub, hrneg, h1, h2]
  ring

private def prodLattice {V : Type} [FinComplexSpace V] (Λ : Submodule ℤ V) :
    Submodule ℤ (V × V) :=
  Λ.prod Λ

private instance instDiscreteTopology_prodLattice {V : Type} [FinComplexSpace V]
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    DiscreteTopology (prodLattice Λ) := by
  let e : prodLattice Λ ≃ₜ Λ × Λ :=
    { toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
        · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have h : IsOpen ({e x} : Set (Λ × Λ)) := isOpen_discrete _
  have heq : e ⁻¹' {e x} = {x} := Set.ext fun y ↦ by simp
  exact heq ▸ h.preimage e.continuous

private instance instIsZLattice_prodLattice {V : Type} [FinComplexSpace V]
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    IsZLattice ℝ (prodLattice Λ) := by
  refine ⟨?_⟩
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  have hx : x ∈ Submodule.span ℝ (Λ : Set V) := by rw [IsZLattice.span_top (K := ℝ)]; trivial
  have hy : y ∈ Submodule.span ℝ (Λ : Set V) := by rw [IsZLattice.span_top (K := ℝ)]; trivial
  have h1 : (x, (0 : V)) ∈ Submodule.span ℝ (prodLattice Λ : Set (V × V)) := by
    refine Submodule.span_induction
      (p := fun u _ ↦ (u, (0 : V)) ∈ Submodule.span ℝ (prodLattice Λ : Set (V × V)))
      ?_ ?_ ?_ ?_ hx
    · intro u hu; exact Submodule.subset_span ⟨hu, Λ.zero_mem⟩
    · exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ h₁ h₂; simpa only [Prod.mk_add_mk, add_zero] using Submodule.add_mem _ h₁ h₂
    · intro r u _ h₁; simpa only [Prod.smul_mk, smul_zero] using Submodule.smul_mem _ r h₁
  have h2 : ((0 : V), y) ∈ Submodule.span ℝ (prodLattice Λ : Set (V × V)) := by
    refine Submodule.span_induction
      (p := fun u _ ↦ ((0 : V), u) ∈ Submodule.span ℝ (prodLattice Λ : Set (V × V)))
      ?_ ?_ ?_ ?_ hy
    · intro u hu; exact Submodule.subset_span ⟨Λ.zero_mem, hu⟩
    · exact Submodule.zero_mem _
    · intro u₁ u₂ _ _ h₁ h₂; simpa only [Prod.mk_add_mk, add_zero] using Submodule.add_mem _ h₁ h₂
    · intro r u _ h₁; simpa only [Prod.smul_mk, smul_zero] using Submodule.smul_mem _ r h₁
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using Submodule.add_mem _ h1 h2

/-- The 6-factor CM-Rosati Poincaré comparison line bundle on `G.principal.group ⊗ G.principal.group`
for a skew-adjoint CM integer `b : 𝓞 (P.E s)` (`star b = -b`). -/
def rosatiPoincareLine {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) (b : 𝓞 (P.E s)) :
    let A := G.principal.group
    LineBundle (A ⊗ A).left
      (((G.principal.chart × G.principal.chart) × G.principal.chart) ×
       ((G.principal.chart × G.principal.chart) × G.principal.chart)) :=
  letI := G.action
  let A := G.principal.group
  let L := G.principal.line
  let d (a c : 𝓞 (P.E s)) : A ⊗ A ⟶ A := a • fst A A + c • snd A A
  let L_num := ((L.pull (d b 1).left).mul (L.pull (d 1 0).left)).mul (L.pull (d 0 (-b)).left)
  let L_den := ((L.pull (d 1 (-b)).left).mul (L.pull (d b 0).left)).mul (L.pull (d 0 1).left)
  L_den.mul L_num.inv

/-- `rosatiPoincareLine G b` is trivial in `Pic (G.principal.group ⊗ G.principal.group)` over
`Spec (𝓞 K)` for every skew-adjoint `b : 𝓞 (P.E s)` (`star b = -b`), directly from our zero-premise
integral Rosati adjunction `G.rosati` (`MarkedThetaPowersCube.lean` §9). -/
theorem rosatiPoincareLine_picClass_eq_zero {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (b : 𝓞 (P.E s)) (hb : star b = -b) :
    (rosatiPoincareLine G b).picClass = 0 := by
  let _ := G.action
  let A := G.principal.group
  let L := G.principal.line
  have hros := G.rosati P s b (fst A A) (snd A A)
  rw [hb] at hros
  have hinv (ι : Type) (M : LineBundle (A ⊗ A).left ι) : M.inv.picClass = -M.picClass := rfl
  dsimp only [rosatiPoincareLine]
  simp only [LineBundle.picClass_mul, hinv, ← Pic.pull_picClass]
  simp only [Pic.pairing, Pic.atPoint] at hros
  simp only [zero_smul, one_smul, zero_add, add_zero]
  linear_combination (norm := module) -hros

private lemma alongLine_pull_fin2 {X : Type} [Fintype X] (a b : X → ℂ)
    (F : MvPowerSeries X ℂ) (v : Fin 2 × X → ℂ) :
    alongLine v (New.MarkedFrame.pull ![a, b] F) =
      alongLine (fun i : X ↦ a i * v (0, i) + b i * v (1, i)) F := by
  have hv : HasSubst (fun i : Fin 2 × X ↦ linearSeries fun _ : Unit ↦ v i) :=
    hasSubst_of_constantCoeff_zero (by simp [linearSeries])
  rw [alongLine_eq_subst, alongLine_eq_subst, New.MarkedFrame.pull, substAlgHom_apply,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp)) hv]
  congr 1
  funext x
  rw [← coe_substAlgHom hv, map_sum, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_smul, substAlgHom_apply, subst_X hv]
  ext d
  simp [linearSeries]
  ring

private lemma isTaylorPoint_prod_of_isTaylorPoint {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K) (s_upper : P.Φ s → ℂ)
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ G.principal.group.left}
    (hx : IsTaylorPoint (fun w : P.Φ s → ℂ ↦
      G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * w y.1)) x)
    (x_K : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K)) ⟶ G.principal.group.left)
    (hxK_f : x_K ≫ G.principal.group.hom =
      specMap ((C (σ := P.Φ s) (R := K)).comp (algebraMap (𝓞 K) K)))
    (hx_eq : specMap (MvPowerSeries.map K.val.toRingHom) ≫ x_K = x) :
    let r0K : MvPowerSeries (P.Φ s) K →+* MvPowerSeries (Fin 2 × P.Φ s) K :=
      (MvPowerSeries.rename (fun τ : P.Φ s ↦ ((0 : Fin 2), τ))).toRingHom
    let r1K : MvPowerSeries (P.Φ s) K →+* MvPowerSeries (Fin 2 × P.Φ s) K :=
      (MvPowerSeries.rename (fun τ : P.Φ s ↦ ((1 : Fin 2), τ))).toRingHom
    let x₂K : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × P.Φ s) K)) ⟶
        (G.principal.group ⊗ G.principal.group).left :=
      pullback.lift (specMap r0K ≫ x_K) (specMap r1K ≫ x_K) (by
        rw [Category.assoc, Category.assoc, hxK_f]
        simp only [specMap, ← Spec.map_comp]
        congr 1; exact CommRingCat.hom_ext (RingHom.ext fun r ↦ by simp [r0K, r1K]))
    let x₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × P.Φ s) ℂ)) ⟶
        (G.principal.group ⊗ G.principal.group).left :=
      specMap (MvPowerSeries.map K.val.toRingHom) ≫ x₂K
    IsTaylorPoint (fun w : Fin 2 × P.Φ s → ℂ ↦
      pullback.lift
        (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * w (0, y.1)))
        (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * w (1, y.1)))
        ((Over.w (G.chart.expMap _)).trans (Over.w (G.chart.expMap _)).symm)) x₂ := by
  intro r0K r1K x₂K x₂
  let φ₂ (w : Fin 2 × P.Φ s → ℂ) :
      Spec (CommRingCat.of ℂ) ⟶ (G.principal.group ⊗ G.principal.group).left :=
    pullback.lift (f := G.principal.group.hom) (g := G.principal.group.hom)
      (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * w (0, y.1)))
      (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * w (1, y.1)))
      ((Over.w (G.chart.expMap _)).trans (Over.w (G.chart.expMap _)).symm)
  have hpb : IsPullback
      (pullback.fst G.principal.group.hom G.principal.group.hom)
      (pullback.snd G.principal.group.hom G.principal.group.hom)
      G.principal.group.hom G.principal.group.hom :=
    IsPullback.of_hasPullback G.principal.group.hom G.principal.group.hom
  let p0 : (Fin 2 × P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y ↦ s_upper y.1 • ContinuousLinearMap.proj (0, y.1)
  let p1 : (Fin 2 × P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y ↦ s_upper y.1 • ContinuousLinearMap.proj (1, y.1)
  have hhol_fst : HolomorphicAt (fun w : Fin 2 × P.Φ s → ℂ ↦
      φ₂ w ≫ pullback.fst G.principal.group.hom G.principal.group.hom) 0 := by
    have heq : (fun w ↦ φ₂ w ≫ pullback.fst G.principal.group.hom G.principal.group.hom) =
        fun w ↦ G.chart.point (p0 w) := funext fun w ↦ pullback.lift_fst _ _ _
    rw [heq]
    exact (G.chart.holomorphic (p0 0)).comp (p0.analyticAt 0)
  have hhol_snd : HolomorphicAt (fun w : Fin 2 × P.Φ s → ℂ ↦
      φ₂ w ≫ pullback.snd G.principal.group.hom G.principal.group.hom) 0 := by
    have heq : (fun w ↦ φ₂ w ≫ pullback.snd G.principal.group.hom G.principal.group.hom) =
        fun w ↦ G.chart.point (p1 w) := funext fun w ↦ pullback.lift_snd _ _ _
    rw [heq]
    exact (G.chart.holomorphic (p1 0)).comp (p1.analyticAt 0)
  have hhol₂ : HolomorphicAt φ₂ 0 := HasGermAt.of_isPullback hpb hhol_fst hhol_snd
  obtain ⟨x₂', hx₂'⟩ := exists_isTaylorPoint φ₂ hhol₂
  let r0C : MvPowerSeries (P.Φ s) ℂ →+* MvPowerSeries (Fin 2 × P.Φ s) ℂ :=
    (MvPowerSeries.rename (fun τ : P.Φ s ↦ ((0 : Fin 2), τ))).toRingHom
  let r1C : MvPowerSeries (P.Φ s) ℂ →+* MvPowerSeries (Fin 2 × P.Φ s) ℂ :=
    (MvPowerSeries.rename (fun τ : P.Φ s ↦ ((1 : Fin 2), τ))).toRingHom
  have hcomm0 : specMap (MvPowerSeries.map K.val.toRingHom) ≫ specMap r0K =
      specMap r0C ≫ specMap (MvPowerSeries.map K.val.toRingHom) := by
    simp only [specMap, ← Spec.map_comp]
    congr 1; exact CommRingCat.hom_ext (RingHom.ext fun f ↦ by
      ext d; simp [r0K, r0C, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_map])
  have hcomm1 : specMap (MvPowerSeries.map K.val.toRingHom) ≫ specMap r1K =
      specMap r1C ≫ specMap (MvPowerSeries.map K.val.toRingHom) := by
    simp only [specMap, ← Spec.map_comp]
    congr 1; exact CommRingCat.hom_ext (RingHom.ext fun f ↦ by
      ext d; simp [r1K, r1C, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_map])
  have hx₂_fst : x₂ ≫ pullback.fst G.principal.group.hom G.principal.group.hom = specMap r0C ≫ x := by
    change (specMap (MvPowerSeries.map K.val.toRingHom) ≫ x₂K) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hcomm0, Category.assoc, hx_eq]
  have hx₂_snd : x₂ ≫ pullback.snd G.principal.group.hom G.principal.group.hom = specMap r1C ≫ x := by
    change (specMap (MvPowerSeries.map K.val.toRingHom) ≫ x₂K) ≫ _ = _
    rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hcomm1, Category.assoc, hx_eq]
  have hfst_eq : x₂' ≫ pullback.fst G.principal.group.hom G.principal.group.hom = specMap r0C ≫ x := by
    refine IsTaylorPoint.unique (hx₂'.comp_hom (pullback.fst G.principal.group.hom G.principal.group.hom)) ?_
    have heq : (fun w : Fin 2 × P.Φ s → ℂ ↦
        φ₂ w ≫ pullback.fst G.principal.group.hom G.principal.group.hom) =
        fun w ↦ G.chart.point (fun y : P.Φ s × Unit ↦
          s_upper y.1 * (∑ k : Fin 2, (![1, 0] : Fin 2 → P.Φ s → ℂ) k y.1 * w (k, y.1))) :=
      funext fun w ↦ (pullback.lift_fst _ _ _).trans (by congr 1; ext y; simp [Fin.sum_univ_two])
    have hsub : (New.MarkedFrame.pull (![1, 0] : Fin 2 → P.Φ s → ℂ)).toRingHom = r0C := by
      refine RingHom.ext fun f ↦ ?_
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, New.MarkedFrame.pull, substAlgHom_apply]
      change _ = MvPowerSeries.rename (fun τ : P.Φ s ↦ ((0 : Fin 2), τ)) f
      rw [rename_eq_subst]
      congr 1; funext τ; simp [Fin.sum_univ_two]
    rw [heq, ← hsub]
    exact hx.pull (![1, 0] : Fin 2 → P.Φ s → ℂ)
  have hsnd_eq : x₂' ≫ pullback.snd G.principal.group.hom G.principal.group.hom = specMap r1C ≫ x := by
    refine IsTaylorPoint.unique (hx₂'.comp_hom (pullback.snd G.principal.group.hom G.principal.group.hom)) ?_
    have heq : (fun w : Fin 2 × P.Φ s → ℂ ↦
        φ₂ w ≫ pullback.snd G.principal.group.hom G.principal.group.hom) =
        fun w ↦ G.chart.point (fun y : P.Φ s × Unit ↦
          s_upper y.1 * (∑ k : Fin 2, (![0, 1] : Fin 2 → P.Φ s → ℂ) k y.1 * w (k, y.1))) :=
      funext fun w ↦ (pullback.lift_snd _ _ _).trans (by congr 1; ext y; simp [Fin.sum_univ_two])
    have hsub : (New.MarkedFrame.pull (![0, 1] : Fin 2 → P.Φ s → ℂ)).toRingHom = r1C := by
      refine RingHom.ext fun f ↦ ?_
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, New.MarkedFrame.pull, substAlgHom_apply]
      change _ = MvPowerSeries.rename (fun τ : P.Φ s ↦ ((1 : Fin 2), τ)) f
      rw [rename_eq_subst]
      congr 1; funext τ; simp [Fin.sum_univ_two]
    rw [heq, ← hsub]
    exact hx.pull (![0, 1] : Fin 2 → P.Φ s → ℂ)
  have hxeq : x₂' = x₂ := pullback.hom_ext (hfst_eq.trans hx₂_fst.symm) (hsnd_eq.trans hx₂_snd.symm)
  exact hxeq ▸ hx₂'

/-- **Zero-`h_rosati` CM-Rosati Poincaré comparison over `K` on ANY `MarkedPrincipalCMStage P s K`:**
for any skew-adjoint `b : 𝓞 (P.E s)` (`star b = -b`), any affine étale chart `(V, z)` around `0_K`
with `V ≤ G.principal.line.opens i₀`, and any `s_upper : P.Φ s → ℂ` with 1st-order tangent
derivatives in `K`, proves that the two-variable Poincaré ratio
`poincare B_norm (Φ b) 1 / poincare B_norm 1 (-Φ b)` descends to `K[[Fin 2 × P.Φ s]]`! -/
theorem MarkedPrincipalCMStage.exists_rosati_poincare_over_K {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] (G : MarkedPrincipalCMStage P s K)
    (b : 𝓞 (P.E s)) (hb : star b = -b)
    (s_upper : P.Φ s → ℂ) (i₀ : G.principal.chart)
    {V : G.principal.group.left.Opens} (hV : IsAffineOpen V) (hV_le : V ≤ G.principal.line.opens i₀)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : ι → Γ(G.principal.group.left, V)) (hz : IsEtaleChart G.principal.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left) V)
    (h_tan : ∀ (τ : P.Φ s) (j : ι),
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K)
    (B_norm : (MvPowerSeries (P.Φ s) ℂ)ˣ)
    (hB_norm : ∀ v : P.Φ s → ℂ, alongLine v (B_norm : MvPowerSeries (P.Φ s) ℂ) =
      taylorAtZero (fun c : ℂ ↦
        G.chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / G.chart.basis 0 i₀)) :
    ∃ R_K : MvPowerSeries (Fin 2 × P.Φ s) K,
      (poincare B_norm (fun τ : P.Φ s ↦ Φ τ (b : P.E s)) 1 /
        poincare B_norm 1 (-(fun τ : P.Φ s ↦ Φ τ (b : P.E s))) :
        (MvPowerSeries (Fin 2 × P.Φ s) ℂ)ˣ) = R_K.map K.val.toRingHom := by
  let _ : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let A := G.principal.group
  let L := G.principal.line
  let W := InfinitePlace (P.E s) × Unit → ℂ
  let d (a c : 𝓞 (P.E s)) : A ⊗ A ⟶ A := a • fst A A + c • snd A A
  let P_ros := rosatiPoincareLine G b
  obtain ⟨f, hf⟩ : ∃ f, P_ros.IsFrame f :=
    LineBundle.exists_isFrame_of_picClass_eq_zero (rosatiPoincareLine_picClass_eq_zero G b hb)
  -- Step 1: Product complex map `t₂ : W × W → (Spec ℂ ⟶ (A ⊗ A).left)` and its `AnalyticPowerFrame`.
  let t₂ (p : W × W) : Spec (CommRingCat.of ℂ) ⟶ (A ⊗ A).left :=
    pullback.lift (f := A.hom) (g := A.hom) (G.chart.point p.1) (G.chart.point p.2)
      ((Over.w (G.chart.expMap p.1)).trans (Over.w (G.chart.expMap p.2)).symm)
  have ht₂_hol (p : W × W) : HolomorphicAt t₂ p := by
    have hpb : IsPullback (pullback.fst A.hom A.hom) (pullback.snd A.hom A.hom) A.hom A.hom :=
      IsPullback.of_hasPullback A.hom A.hom
    have h1 : HolomorphicAt (fun q : W × W ↦ t₂ q ≫ pullback.fst A.hom A.hom) p := by
      have heq : (fun q : W × W ↦ t₂ q ≫ pullback.fst A.hom A.hom) = fun q ↦ G.chart.point q.1 :=
        funext fun q ↦ pullback.lift_fst _ _ _
      rw [heq]
      exact (G.chart.holomorphic p.1).comp ((ContinuousLinearMap.fst ℂ W W).analyticAt p)
    have h2 : HolomorphicAt (fun q : W × W ↦ t₂ q ≫ pullback.snd A.hom A.hom) p := by
      have heq : (fun q : W × W ↦ t₂ q ≫ pullback.snd A.hom A.hom) = fun q ↦ G.chart.point q.2 :=
        funext fun q ↦ pullback.lift_snd _ _ _
      rw [heq]
      exact (G.chart.holomorphic p.2).comp ((ContinuousLinearMap.snd ℂ W W).analyticAt p)
    exact HasGermAt.of_isPullback hpb h1 h2
  let e_cm : W →+ (Over.mk (complexBase K.val.toRingHom) ⟶ A) := G.chart.expMap
  have hcm_exp (a : 𝓞 (P.E s)) (w : W) :
      e_cm (cmActionFock (P.E s) Unit a w) = a • e_cm w :=
    G.cm_marked a w
  let gMap (a c : 𝓞 (P.E s)) : (W × W) →L[ℂ] W :=
    (cmActionFock (P.E s) Unit a).comp (ContinuousLinearMap.fst ℂ W W) +
    (cmActionFock (P.E s) Unit c).comp (ContinuousLinearMap.snd ℂ W W)
  have ht₂_d (a c : 𝓞 (P.E s)) (p : W × W) : G.chart.point (gMap a c p) = t₂ p ≫ (d a c).left := by
    let pOver : Over.mk (complexBase K.val.toRingHom) ⟶ A ⊗ A :=
      CartesianMonoidalCategory.lift (e_cm p.1) (e_cm p.2)
    have hpOver_left : pOver.left = t₂ p := by
      apply pullback.hom_ext
      · exact (congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst (e_cm p.1) (e_cm p.2))).trans
          (pullback.lift_fst _ _ _).symm
      · exact (congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd (e_cm p.1) (e_cm p.2))).trans
          (pullback.lift_snd _ _ _).symm
    rw [← hpOver_left, ← Over.comp_left]
    apply congrArg Over.Hom.left
    change e_cm (cmActionFock (P.E s) Unit a p.1 + cmActionFock (P.E s) Unit c p.2) =
      pOver ≫ (a • fst A A + c • snd A A)
    rw [map_add, hcm_exp, hcm_exp, comp_add, ModuleObj.comp_smul, ModuleObj.comp_smul,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  let F₁ : AnalyticPowerFrame L G.chart.point 1 :=
    { value := G.chart.basis
      unit := fun z i hi ↦ G.chart.nonzero z i hi
      analytic := fun z i hi ↦ G.chart.analytic z i hi
      changeChart := fun z i j hi hj ↦ by
        simp only [pow_one]
        exact G.chart.transition z i j hi hj }
  let F_d (a c : 𝓞 (P.E s)) : AnalyticPowerFrame (L.pull (d a c).left) t₂ 1 :=
    pullFrameMap F₁ (d a c).left (gMap a c) (ht₂_d a c)
  let F_num := ((F_d b 1).tensor (F_d 1 0)).tensor (F_d 0 (-b))
  let F_den := ((F_d 1 (-b)).tensor (F_d b 0)).tensor (F_d 0 1)
  let F_ros : AnalyticPowerFrame P_ros t₂ 1 := F_den.tensor F_num.dual
  -- Step 2: Periodicity of `t₂` and periodic norm of `F_ros` under `prodLattice (realLattice (P.E s) Unit)`.
  have hper_pt (w l : W) (hl : l ∈ realLattice (P.E s) Unit) : G.chart.point (w + l) = G.chart.point w := by
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
    change (G.chart.expMap (w + realImage γ)).left = (G.chart.expMap w).left
    rw [map_add, G.chart.period γ hγ, add_zero]
  have ht₂_per (p l : W × W) (hl : l ∈ prodLattice (realLattice (P.E s) Unit)) : t₂ (p + l) = t₂ p := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans ((hper_pt p.1 l.1 hl.1).trans (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans ((hper_pt p.2 l.2 hl.2).trans (pullback.lift_snd _ _ _).symm)
  have hF_ros_norm (p l : W × W) (hl : l ∈ prodLattice (realLattice (P.E s) Unit))
      (j : (((G.principal.chart × G.principal.chart) × G.principal.chart) ×
            ((G.principal.chart × G.principal.chart) × G.principal.chart)))
      (hj : LandsIn (t₂ p) (P_ros.opens j)) :
      ‖F_ros.value (p + l) j‖ = ‖F_ros.value p j‖ := by
    obtain ⟨γ₁, hγ₁, h1eq⟩ := mem_realLattice.mp hl.1
    obtain ⟨γ₂, hγ₂, h2eq⟩ := mem_realLattice.mp hl.2
    obtain ⟨hden, hnum⟩ := landsIn_inf.mp hj
    obtain ⟨hden12, hden3⟩ := landsIn_inf.mp hden
    obtain ⟨hden1, hden2⟩ := landsIn_inf.mp hden12
    obtain ⟨hnum12, hnum3⟩ := landsIn_inf.mp hnum
    obtain ⟨hnum1, hnum2⟩ := landsIn_inf.mp hnum12
    have hland (a c : 𝓞 (P.E s)) {i' : G.principal.chart}
        (h : LandsIn (t₂ p) ((L.pull (d a c).left).opens i')) :
        LandsIn (G.chart.point (gMap a c p)) (L.opens i') :=
      ht₂_d a c p ▸ landsIn_preimage.mp h
    have hg_add (a c : 𝓞 (P.E s)) :
        gMap a c (p + l) = gMap a c p + realImage ((a : P.E s) • γ₁ + (c : P.E s) • γ₂) := by
      rw [map_add]
      congr 1
      change cmActionFock (P.E s) Unit a l.1 + cmActionFock (P.E s) Unit c l.2 =
        realImageHom (E := P.E s) (n := Unit) ((a : P.E s) • γ₁ + (c : P.E s) • γ₂)
      rw [← h1eq, ← h2eq, map_add]
      exact congrArg₂ (· + ·) (cmActionFock_realImage (P.E s) Unit a γ₁)
        (cmActionFock_realImage (P.E s) Unit c γ₂)
    have hmem_lat (a c : 𝓞 (P.E s)) :
        (a : P.E s) • γ₁ + (c : P.E s) • γ₂ ∈ idealLattice (P.E s) Unit := by
      have hsmul : ∀ (r : 𝓞 (P.E s)) (γ : Unit → P.E s), γ ∈ idealLattice (P.E s) Unit →
          (r : P.E s) • γ ∈ idealLattice (P.E s) Unit := fun r γ hγ ↦ by
        rw [mem_idealLattice] at hγ ⊢
        intro u
        rw [finiteImage_smul_apply]
        exact mul_mem (algebraMap_mem_Ô.2 r.2) (hγ u)
      exact (idealLattice (P.E s) Unit).add_mem (hsmul a γ₁ hγ₁) (hsmul c γ₂ hγ₂)
    have hauto (a c : 𝓞 (P.E s)) {i' : G.principal.chart}
        (h : LandsIn (t₂ p) ((L.pull (d a c).left).opens i')) :
        G.chart.basis (gMap a c (p + l)) i' =
          ahMultiplier ((a : P.E s) • γ₁ + (c : P.E s) • γ₂) (gMap a c p) *
            G.chart.basis (gMap a c p) i' := by
      rw [hg_add a c]
      exact G.chart.automorphy _ (hmem_lat a c) (gMap a c p) i' (hland a c h)
    have hmul_norm :
        ‖ahMultiplier (((1 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((-b : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 1 (-b) p)‖ *
        ‖ahMultiplier ((b : P.E s) • γ₁ + ((0 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap b 0 p)‖ *
        ‖ahMultiplier (((0 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((1 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 0 1 p)‖ =
        ‖ahMultiplier ((b : P.E s) • γ₁ + ((1 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap b 1 p)‖ *
        ‖ahMultiplier (((1 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((0 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 1 0 p)‖ *
        ‖ahMultiplier (((0 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((-b : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 0 (-b) p)‖ := by
      simp only [ahMultiplier_norm_eq_exp, ← Real.exp_add]
      refine congrArg Real.exp ?_
      have hre : ∀ (z₁ z₂ z₃ w₁ w₂ w₃ : ℂ), z₁ + z₂ + z₃ = w₁ + w₂ + w₃ →
          z₁.re + z₂.re + z₃.re = w₁.re + w₂.re + w₃.re := by
        intro z₁ z₂ z₃ w₁ w₂ w₃ h
        have := congrArg Complex.re h
        simpa only [Complex.add_re] using this
      apply hre
      let H := fockForm (InfinitePlace (P.E s) × Unit)
      let M := cmActionFock (P.E s) Unit b
      let u₁ : W := realImage γ₁
      let u₂ : W := realImage γ₂
      let v₁ : W := p.1
      let v₂ : W := p.2
      have hbal1 : H (u₁ - M u₂) (v₁ - M v₂) + H (M u₁) (M v₁) + H u₂ v₂ =
          H (M u₁ + u₂) (M v₁ + v₂) + H u₁ v₁ + H (-M u₂) (-M v₂) :=
        fockForm_rosati_skew_balance b hb u₁ u₂ v₁ v₂
      have hbal2 : H (u₁ - M u₂) (u₁ - M u₂) + H (M u₁) (M u₁) + H u₂ u₂ =
          H (M u₁ + u₂) (M u₁ + u₂) + H u₁ u₁ + H (-M u₂) (-M u₂) :=
        fockForm_rosati_skew_balance b hb u₁ u₂ u₁ u₂
      have hrm (a c : 𝓞 (P.E s)) :
          realImage ((a : P.E s) • γ₁ + (c : P.E s) • γ₂) =
          cmActionFock (P.E s) Unit a u₁ + cmActionFock (P.E s) Unit c u₂ := by
        change realImageHom (E := P.E s) (n := Unit) ((a : P.E s) • γ₁ + (c : P.E s) • γ₂) = _
        rw [map_add]
        exact congrArg₂ (· + ·) (cmActionFock_realImage (P.E s) Unit a γ₁).symm
          (cmActionFock_realImage (P.E s) Unit c γ₂).symm
      have hgm (a c : 𝓞 (P.E s)) :
          gMap a c p = cmActionFock (P.E s) Unit a v₁ + cmActionFock (P.E s) Unit c v₂ := rfl
      have h10 : cmActionFock (P.E s) Unit 1 u₁ + cmActionFock (P.E s) Unit 0 u₂ = u₁ := by
        simp [map_one, map_zero]
      have h01 : cmActionFock (P.E s) Unit 0 u₁ + cmActionFock (P.E s) Unit 1 u₂ = u₂ := by
        simp [map_one, map_zero]
      have hb0 : cmActionFock (P.E s) Unit b u₁ + cmActionFock (P.E s) Unit 0 u₂ = M u₁ := by
        simp [map_zero, M]
      have h0nb : cmActionFock (P.E s) Unit 0 u₁ + cmActionFock (P.E s) Unit (-b) u₂ = -M u₂ := by
        simp [map_zero, map_neg, M]
      have hb1 : cmActionFock (P.E s) Unit b u₁ + cmActionFock (P.E s) Unit 1 u₂ = M u₁ + u₂ := by
        simp [map_one, M]
      have h1nb : cmActionFock (P.E s) Unit 1 u₁ + cmActionFock (P.E s) Unit (-b) u₂ = u₁ - M u₂ := by
        simp [map_one, map_neg, sub_eq_add_neg, M]
      have hv10 : cmActionFock (P.E s) Unit 1 v₁ + cmActionFock (P.E s) Unit 0 v₂ = v₁ := by
        simp [map_one, map_zero]
      have hv01 : cmActionFock (P.E s) Unit 0 v₁ + cmActionFock (P.E s) Unit 1 v₂ = v₂ := by
        simp [map_one, map_zero]
      have hvb0 : cmActionFock (P.E s) Unit b v₁ + cmActionFock (P.E s) Unit 0 v₂ = M v₁ := by
        simp [map_zero, M]
      have hv0nb : cmActionFock (P.E s) Unit 0 v₁ + cmActionFock (P.E s) Unit (-b) v₂ = -M v₂ := by
        simp [map_zero, map_neg, M]
      have hvb1 : cmActionFock (P.E s) Unit b v₁ + cmActionFock (P.E s) Unit 1 v₂ = M v₁ + v₂ := by
        simp [map_one, M]
      have hv1nb : cmActionFock (P.E s) Unit 1 v₁ + cmActionFock (P.E s) Unit (-b) v₂ = v₁ - M v₂ := by
        simp [map_one, map_neg, sub_eq_add_neg, M]
      rw [hrm 1 (-b), hrm b 0, hrm 0 1, hrm b 1, hrm 1 0, hrm 0 (-b),
        hgm 1 (-b), hgm b 0, hgm 0 1, hgm b 1, hgm 1 0, hgm 0 (-b),
        h1nb, hb0, h01, hb1, h10, h0nb, hv1nb, hvb0, hv01, hvb1, hv10, hv0nb]
      change (H (u₁ - M u₂) (v₁ - M v₂) + H (u₁ - M u₂) (u₁ - M u₂) / 2) +
          (H (M u₁) (M v₁) + H (M u₁) (M u₁) / 2) +
          (H u₂ v₂ + H u₂ u₂ / 2) =
        (H (M u₁ + u₂) (M v₁ + v₂) + H (M u₁ + u₂) (M u₁ + u₂) / 2) +
          (H u₁ v₁ + H u₁ u₁ / 2) +
          (H (-M u₂) (-M v₂) + H (-M u₂) (-M u₂) / 2)
      linear_combination hbal1 + hbal2 / 2
    change ‖((G.chart.basis (gMap 1 (-b) (p + l)) j.1.1.1 * G.chart.basis (gMap b 0 (p + l)) j.1.1.2) *
        G.chart.basis (gMap 0 1 (p + l)) j.1.2) *
      ((G.chart.basis (gMap b 1 (p + l)) j.2.1.1 * G.chart.basis (gMap 1 0 (p + l)) j.2.1.2) *
        G.chart.basis (gMap 0 (-b) (p + l)) j.2.2)⁻¹‖ =
      ‖((G.chart.basis (gMap 1 (-b) p) j.1.1.1 * G.chart.basis (gMap b 0 p) j.1.1.2) *
        G.chart.basis (gMap 0 1 p) j.1.2) *
      ((G.chart.basis (gMap b 1 p) j.2.1.1 * G.chart.basis (gMap 1 0 p) j.2.1.2) *
        G.chart.basis (gMap 0 (-b) p) j.2.2)⁻¹‖
    rw [hauto 1 (-b) hden1, hauto b 0 hden2, hauto 0 1 hden3,
      hauto b 1 hnum1, hauto 1 0 hnum2, hauto 0 (-b) hnum3]
    simp only [norm_mul, norm_inv]
    have hnz (δ : Unit → P.E s) (y : W) : ‖ahMultiplier δ y‖ ≠ 0 := by
      simp [ahMultiplier, semichar_ne_zero]
    have hgoal :
        (‖ahMultiplier (((1 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((-b : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 1 (-b) p)‖ *
          ‖ahMultiplier ((b : P.E s) • γ₁ + ((0 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap b 0 p)‖ *
          ‖ahMultiplier (((0 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((1 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 0 1 p)‖) *
        (‖ahMultiplier ((b : P.E s) • γ₁ + ((1 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap b 1 p)‖ *
          ‖ahMultiplier (((1 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((0 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 1 0 p)‖ *
          ‖ahMultiplier (((0 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((-b : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 0 (-b) p)‖)⁻¹ = 1 := by
      rw [hmul_norm, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (hnz _ _) (hnz _ _)) (hnz _ _))]
    generalize ‖ahMultiplier (((1 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((-b : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 1 (-b) p)‖ = m1 at hgoal ⊢
    generalize ‖ahMultiplier ((b : P.E s) • γ₁ + ((0 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap b 0 p)‖ = m2 at hgoal ⊢
    generalize ‖ahMultiplier (((0 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((1 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 0 1 p)‖ = m3 at hgoal ⊢
    generalize ‖ahMultiplier ((b : P.E s) • γ₁ + ((1 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap b 1 p)‖ = n1 at hgoal ⊢
    generalize ‖ahMultiplier (((1 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((0 : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 1 0 p)‖ = n2 at hgoal ⊢
    generalize ‖ahMultiplier (((0 : 𝓞 (P.E s)) : P.E s) • γ₁ + ((-b : 𝓞 (P.E s)) : P.E s) • γ₂) (gMap 0 (-b) p)‖ = n3 at hgoal ⊢
    generalize ‖G.chart.basis (gMap 1 (-b) p) j.1.1.1‖ = c1
    generalize ‖G.chart.basis (gMap b 0 p) j.1.1.2‖ = c2
    generalize ‖G.chart.basis (gMap 0 1 p) j.1.2‖ = c3
    generalize ‖G.chart.basis (gMap b 1 p) j.2.1.1‖ = d1
    generalize ‖G.chart.basis (gMap 1 0 p) j.2.1.2‖ = d2
    generalize ‖G.chart.basis (gMap 0 (-b) p) j.2.2‖ = d3
    have hcalc : ((m1 * c1) * (m2 * c2) * (m3 * c3)) *
        (((n1 * d1) * (n2 * d2) * (n3 * d3))⁻¹) =
        ((m1 * m2 * m3) * (n1 * n2 * n3)⁻¹) *
        ((c1 * c2 * c3) * (d1 * d2 * d3)⁻¹) := by
      simp only [mul_inv]; ring
    rw [hcalc, hgoal, one_mul]
  -- Step 3: Apply Liouville (`AnalyticPowerFrame.constant_of_periodic_norm`) to `F_ros` & `f`.
  obtain ⟨c_const, hc_const_ne, hconst⟩ :=
    F_ros.constant_of_periodic_norm (prodLattice (realLattice (P.E s) Unit)) ht₂_hol ht₂_per
      hF_ros_norm hf
  -- Step 4: Construct the `K`-rational product formal point `x₂K` and `R_K`.
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] W :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let e_s : (P.Φ s → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ A) :=
    G.chart.expMap.comp scaleMap.toLinearMap.toAddMonoidHom
  have he_s_hol (w : P.Φ s → ℂ) : HolomorphicAt (fun u ↦ (e_s u).left) w :=
    (G.chart.holomorphic (scaleMap w)).comp (g := scaleMap) (v₀ := w) (scaleMap.analyticAt w)
  obtain ⟨x, x_K, -, hx, hxK_f, -, hxK_const, hx_eq, -, -⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent e_s he_s_hol hV hz h0_V h_tan
  let r0K : MvPowerSeries (P.Φ s) K →+* MvPowerSeries (Fin 2 × P.Φ s) K :=
    (MvPowerSeries.rename (fun τ : P.Φ s ↦ ((0 : Fin 2), τ))).toRingHom
  let r1K : MvPowerSeries (P.Φ s) K →+* MvPowerSeries (Fin 2 × P.Φ s) K :=
    (MvPowerSeries.rename (fun τ : P.Φ s ↦ ((1 : Fin 2), τ))).toRingHom
  let x₂K : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × P.Φ s) K)) ⟶ (A ⊗ A).left :=
    pullback.lift (specMap r0K ≫ x_K) (specMap r1K ≫ x_K) (by
      rw [Category.assoc, Category.assoc, hxK_f]
      simp only [specMap, ← Spec.map_comp]
      congr 1; exact CommRingCat.hom_ext (RingHom.ext fun r ↦ by simp [r0K, r1K]))
  let x₂ : Spec (CommRingCat.of (MvPowerSeries (Fin 2 × P.Φ s) ℂ)) ⟶ (A ⊗ A).left :=
    specMap (MvPowerSeries.map K.val.toRingHom) ≫ x₂K
  have hx₂_taylor := isTaylorPoint_prod_of_isTaylorPoint G s_upper hx x_K hxK_f hx_eq
  let j₀ : (((G.principal.chart × G.principal.chart) × G.principal.chart) ×
            ((G.principal.chart × G.principal.chart) × G.principal.chart)) :=
    (((i₀, i₀), i₀), ((i₀, i₀), i₀))
  let oK : Spec (CommRingCat.of K) ⟶ A.left :=
    specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ A).left
  have hoK_w : oK ≫ A.hom = specMap (algebraMap (𝓞 K) K) := by
    change (specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ _ ⟶ A).left) ≫ A.hom = _
    rw [Category.assoc, show (0 : 𝟙_ _ ⟶ A).left ≫ A.hom = 𝟙 _ from Over.w (0 : 𝟙_ _ ⟶ A)]
    exact Category.comp_id _
  let o₂K : Spec (CommRingCat.of K) ⟶ (A ⊗ A).left :=
    pullback.lift oK oK (hoK_w.trans hoK_w.symm)
  have hpt0 : G.chart.point 0 = specMap K.val.toRingHom ≫ oK := by
    let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K.val.toRingHom)
    have h1 : G.chart.point 0 = complexBase K.val.toRingHom ≫ (0 : 𝟙_ _ ⟶ A).left := by
      change (G.chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ A)).left
      rw [map_zero, New.comp_zero π]; rfl
    rw [h1]
    change complexBase K.val.toRingHom ≫ (0 : 𝟙_ _ ⟶ A).left =
      specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ _ ⟶ A).left
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
  have ho₂C : t₂ (0, 0) = specMap K.val.toRingHom ≫ o₂K := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (hpt0.trans
        (by rw [Category.assoc]; exact congrArg (specMap K.val.toRingHom ≫ ·) (pullback.lift_fst _ _ _).symm))
    · exact (pullback.lift_snd _ _ _).trans (hpt0.trans
        (by rw [Category.assoc]; exact congrArg (specMap K.val.toRingHom ≫ ·) (pullback.lift_snd _ _ _).symm))
  have hoK_d (a c : 𝓞 (P.E s)) : o₂K ≫ (d a c).left = oK := by
    let oOver : Over.mk (specMap (algebraMap (𝓞 K) K)) ⟶ A := Over.homMk oK hoK_w
    have hoOver_zero : oOver = 0 := by
      apply Over.OverMorphism.ext
      change oK = (CartesianMonoidalCategory.toUnit (Over.mk (specMap (algebraMap (𝓞 K) K))) ≫
        (0 : 𝟙_ _ ⟶ A)).left
      rfl
    let o₂Over : Over.mk (specMap (algebraMap (𝓞 K) K)) ⟶ A ⊗ A :=
      CartesianMonoidalCategory.lift oOver oOver
    have ho₂Over_left : o₂Over.left = o₂K := by
      apply pullback.hom_ext
      · exact (congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst oOver oOver)).trans
          (pullback.lift_fst _ _ _).symm
      · exact (congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd oOver oOver)).trans
          (pullback.lift_snd _ _ _).symm
    rw [← ho₂Over_left, ← Over.comp_left]
    change (o₂Over ≫ (a • fst A A + c • snd A A)).left = oOver.left
    rw [comp_add, ModuleObj.comp_smul, ModuleObj.comp_smul,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, hoOver_zero,
      smul_zero, smul_zero, add_zero]
  have ho₂K_j₀ : LandsIn o₂K (P_ros.opens j₀) := by
    have h0L : LandsIn oK (L.opens i₀) := h0_V.mono hV_le
    have h1 (a c : 𝓞 (P.E s)) : LandsIn o₂K ((L.pull (d a c).left).opens i₀) :=
      landsIn_preimage.2 (hoK_d a c ▸ h0L)
    exact landsIn_inf.2 ⟨landsIn_inf.2 ⟨landsIn_inf.2 ⟨h1 1 (-b), h1 b 0⟩, h1 0 1⟩,
      landsIn_inf.2 ⟨landsIn_inf.2 ⟨h1 b 1, h1 1 0⟩, h1 0 (-b)⟩⟩
  have ho₂C_j₀ : LandsIn (t₂ (0, 0)) (P_ros.opens j₀) := ho₂C ▸ ho₂K_j₀.comp _
  have hconst_x₂K : specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × P.Φ s) (R := K)) ≫ x₂K = o₂K := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      refine (congrArg (specMap _ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
      rw [← Category.assoc]
      have hcc : specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × P.Φ s) (R := K)) ≫ specMap r0K =
          specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := K)) := by
        simp only [specMap, ← Spec.map_comp]; congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun g ↦ by simp [r0K])
      rw [hcc, hxK_const]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc]
      refine (congrArg (specMap _ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      rw [← Category.assoc]
      have hcc : specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × P.Φ s) (R := K)) ≫ specMap r1K =
          specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := K)) := by
        simp only [specMap, ← Spec.map_comp]; congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun g ↦ by simp [r1K])
      rw [hcc, hxK_const]
      exact (pullback.lift_snd _ _ _).symm
  have hx₂K_j₀ : LandsIn x₂K (P_ros.opens j₀) := by
    refine ((IsLocalRing.closedPoint_mem_iff (x₂K ⁻¹ᵁ P_ros.opens j₀)).1 ?_).ge
    have hpt : (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × P.Φ s) (R := K)))
        (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint (MvPowerSeries (Fin 2 × P.Φ s) K) := by
      have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := Fin 2 × P.Φ s) (R := K)) :=
        ⟨fun g hg ↦ (MvPowerSeries.isUnit_iff_constantCoeff).2 hg⟩
      apply PrimeSpectrum.ext
      change Ideal.comap (MvPowerSeries.constantCoeff) (IsLocalRing.maximalIdeal K) = _
      exact ((IsLocalRing.local_hom_tfae _).out 1 5).mp hloc
    change x₂K (IsLocalRing.closedPoint _) ∈ P_ros.opens j₀
    rw [← hpt]
    change (specMap (MvPowerSeries.constantCoeff (σ := Fin 2 × P.Φ s) (R := K)) ≫ x₂K)
      (IsLocalRing.closedPoint K) ∈ P_ros.opens j₀
    rw [hconst_x₂K]
    exact ho₂K_j₀ (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (CommRingCat.of K)).Opens) from trivial)
  let c₀ : K := f j₀ _ o₂K
  have hc₀_val : K.val c₀ = f j₀ _ (t₂ (0, 0)) := by
    rw [ho₂C]
    exact (hf.1.1 j₀ (ofHom K.val.toRingHom) o₂K ho₂K_j₀).symm
  have hf0_ne : f j₀ _ (t₂ (0, 0)) ≠ 0 := (hf.2 j₀ _ _ ho₂C_j₀).ne_zero
  refine ⟨C c₀⁻¹ * f j₀ _ x₂K, ?_⟩
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change alongLine v _ = alongLine v _
  -- Compute LHS along `v`.
  let φ_b : P.Φ s → ℂ := fun τ ↦ Φ τ (b : P.E s)
  have hi₀ : LandsIn (G.chart.point 0) (L.opens i₀) := hpt0 ▸ (h0_V.mono hV_le).comp _
  have hB0_ne : G.chart.basis 0 i₀ ≠ 0 := G.chart.nonzero 0 i₀ hi₀
  have hB_pull (α γ : P.Φ s → ℂ) :
      alongLine v (New.MarkedFrame.pull ![α, γ] (B_norm : MvPowerSeries (P.Φ s) ℂ)) =
        taylorAtZero (fun c : ℂ ↦
          G.chart.basis (fun y : P.Φ s × Unit ↦
            s_upper y.1 * (c * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀) := by
    rw [alongLine_pull_fin2, hB_norm]
  have hB_pull_an (α γ : P.Φ s → ℂ) :
      AnalyticAt ℂ (fun c : ℂ ↦
        G.chart.basis (fun y : P.Φ s × Unit ↦
          s_upper y.1 * (c * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1)))) i₀ /
        G.chart.basis 0 i₀) 0 := by
    let lin : ℂ →L[ℂ] W :=
      ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦
        (s_upper y.1 * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1))) • ContinuousLinearMap.id ℂ ℂ
    have heq : (fun c : ℂ ↦ G.chart.basis (fun y ↦
        s_upper y.1 * (c * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1)))) i₀ / G.chart.basis 0 i₀) =
        fun c ↦ G.chart.basis (lin c) i₀ / G.chart.basis 0 i₀ := by
      funext c
      refine congrArg (· / G.chart.basis 0 i₀) (congrArg (G.chart.basis · i₀) (funext fun y ↦ ?_))
      change s_upper y.1 * (c * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1))) =
        (s_upper y.1 * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1))) * c
      ring
    rw [heq]
    exact ((G.chart.analytic 0 i₀ hi₀).comp_of_eq (lin.analyticAt 0) (map_zero lin)).div_const
  have hB_pull_0 (α γ : P.Φ s → ℂ) :
      G.chart.basis (fun y : P.Φ s × Unit ↦
        s_upper y.1 * (0 * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1)))) i₀ /
      G.chart.basis 0 i₀ = 1 := by
    have h0 : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1)))) = 0 := by
      ext y; simp
    rw [h0, div_self hB0_ne]
  have hL_poincare :
      alongLine v ((poincare B_norm φ_b 1 / poincare B_norm 1 (-φ_b) :
          (MvPowerSeries (Fin 2 × P.Φ s) ℂ)ˣ) : MvPowerSeries (Fin 2 × P.Φ s) ℂ) =
      taylorAtZero (fun c : ℂ ↦
        let w₀ : W := fun y ↦ s_upper y.1 * (c * v (0, y.1))
        let w₁ : W := fun y ↦ s_upper y.1 * (c * v (1, y.1))
        ((G.chart.basis (gMap b 1 (w₀, w₁)) i₀ / G.chart.basis 0 i₀) /
          ((G.chart.basis (gMap b 0 (w₀, w₁)) i₀ / G.chart.basis 0 i₀) *
           (G.chart.basis (gMap 0 1 (w₀, w₁)) i₀ / G.chart.basis 0 i₀))) /
        ((G.chart.basis (gMap 1 (-b) (w₀, w₁)) i₀ / G.chart.basis 0 i₀) /
          ((G.chart.basis (gMap 1 0 (w₀, w₁)) i₀ / G.chart.basis 0 i₀) *
           (G.chart.basis (gMap 0 (-b) (w₀, w₁)) i₀ / G.chart.basis 0 i₀)))) := by
    let Lv := Units.map (alongLine v).toMonoidHom
    have hdiv_t : ∀ (u₁ u₂ : (PowerSeries ℂ)ˣ) (g₁ g₂ : ℂ → ℂ),
        AnalyticAt ℂ g₁ 0 → AnalyticAt ℂ g₂ 0 → g₂ 0 ≠ 0 →
        (u₁ : PowerSeries ℂ) = taylorAtZero g₁ → (u₂ : PowerSeries ℂ) = taylorAtZero g₂ →
        ((u₁ / u₂ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = taylorAtZero (fun c ↦ g₁ c / g₂ c) := by
      intro u₁ u₂ g₁ g₂ hg₁ hg₂ hg₂0 hu₁ hu₂
      have hu₂_inv : ((u₂⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = taylorAtZero g₂⁻¹ := by
        have hmul_1 : ((u₂⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * taylorAtZero g₂ = 1 := by
          rw [← hu₂]; exact_mod_cast Units.inv_mul u₂
        have hmul_2 : taylorAtZero g₂⁻¹ * taylorAtZero g₂ = 1 := by
          rw [← taylorAtZero_mul (hg₂.inv hg₂0) hg₂,
            show (1 : PowerSeries ℂ) = PowerSeries.C 1 from (map_one PowerSeries.C).symm,
            ← taylorAtZero_const 1]
          refine taylorAtZero_eq_of_germ ?_
          filter_upwards [hg₂.continuousAt.eventually_ne hg₂0] with c hc
          simp [inv_mul_cancel₀ hc]
        have hu2_ne : taylorAtZero g₂ ≠ 0 := by
          rw [← hu₂]; exact Units.ne_zero u₂
        exact mul_right_cancel₀ hu2_ne (hmul_1.trans hmul_2.symm)
      change (u₁ : PowerSeries ℂ) * (u₂⁻¹ : (PowerSeries ℂ)ˣ) = _
      rw [hu₁, hu₂_inv, ← taylorAtZero_mul hg₁ (hg₂.inv hg₂0)]
      simp only [div_eq_mul_inv]; rfl
    have hP_t (α γ : P.Φ s → ℂ) :
        ((Lv (poincare B_norm α γ) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
        taylorAtZero (fun c : ℂ ↦
          (G.chart.basis (fun y ↦ s_upper y.1 * (c * (α y.1 * v (0, y.1) + γ y.1 * v (1, y.1)))) i₀ /
            G.chart.basis 0 i₀) /
          ((G.chart.basis (fun y ↦ s_upper y.1 * (c * (α y.1 * v (0, y.1) + 0 * v (1, y.1)))) i₀ /
            G.chart.basis 0 i₀) *
           (G.chart.basis (fun y ↦ s_upper y.1 * (c * (0 * v (0, y.1) + γ y.1 * v (1, y.1)))) i₀ /
            G.chart.basis 0 i₀))) := by
      have h1 : Lv (poincare B_norm α γ) =
          Lv (pullUnit ![α, γ] B_norm) / (Lv (pullUnit ![α, 0] B_norm) * Lv (pullUnit ![0, γ] B_norm)) := by
        simp only [poincare, map_div, map_mul]
      rw [h1]
      apply hdiv_t _ _ _ _ (hB_pull_an α γ) ((hB_pull_an α 0).mul (hB_pull_an 0 γ))
      · change (G.chart.basis (fun y ↦ s_upper y.1 * (0 * (α y.1 * v (0, y.1) + (0 : P.Φ s → ℂ) y.1 * v (1, y.1)))) i₀ / G.chart.basis 0 i₀) *
          (G.chart.basis (fun y ↦ s_upper y.1 * (0 * ((0 : P.Φ s → ℂ) y.1 * v (0, y.1) + γ y.1 * v (1, y.1)))) i₀ / G.chart.basis 0 i₀) ≠ 0
        rw [hB_pull_0 α 0, hB_pull_0 0 γ]; norm_num
      · exact hB_pull α γ
      · change alongLine v (New.MarkedFrame.pull ![α, 0] B_norm) * alongLine v (New.MarkedFrame.pull ![0, γ] B_norm) = _
        rw [hB_pull α 0, hB_pull 0 γ, ← taylorAtZero_mul (hB_pull_an α 0) (hB_pull_an 0 γ)]; rfl
    have h2 : alongLine v ((poincare B_norm φ_b 1 / poincare B_norm 1 (-φ_b) :
          (MvPowerSeries (Fin 2 × P.Φ s) ℂ)ˣ) : MvPowerSeries (Fin 2 × P.Φ s) ℂ) =
        ((Lv (poincare B_norm φ_b 1) / Lv (poincare B_norm 1 (-φ_b)) : (PowerSeries ℂ)ˣ) :
          PowerSeries ℂ) := by
      change (Lv (poincare B_norm φ_b 1 / poincare B_norm 1 (-φ_b))).val = _
      rw [map_div]
    rw [h2]
    have hP1_an : AnalyticAt ℂ (fun c : ℂ ↦
        (G.chart.basis (fun y ↦ s_upper y.1 * (c * (φ_b y.1 * v (0, y.1) + (1 : P.Φ s → ℂ) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀) /
        ((G.chart.basis (fun y ↦ s_upper y.1 * (c * (φ_b y.1 * v (0, y.1) + (0 : P.Φ s → ℂ) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀) *
         (G.chart.basis (fun y ↦ s_upper y.1 * (c * ((0 : P.Φ s → ℂ) y.1 * v (0, y.1) + (1 : P.Φ s → ℂ) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀))) 0 :=
      (hB_pull_an φ_b 1).div ((hB_pull_an φ_b 0).mul (hB_pull_an 0 1)) (by
        rw [hB_pull_0 φ_b 0, hB_pull_0 0 1]; norm_num)
    have hP2_an : AnalyticAt ℂ (fun c : ℂ ↦
        (G.chart.basis (fun y ↦ s_upper y.1 * (c * ((1 : P.Φ s → ℂ) y.1 * v (0, y.1) + (-φ_b) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀) /
        ((G.chart.basis (fun y ↦ s_upper y.1 * (c * ((1 : P.Φ s → ℂ) y.1 * v (0, y.1) + (0 : P.Φ s → ℂ) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀) *
         (G.chart.basis (fun y ↦ s_upper y.1 * (c * ((0 : P.Φ s → ℂ) y.1 * v (0, y.1) + (-φ_b) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀))) 0 :=
      (hB_pull_an 1 (-φ_b)).div ((hB_pull_an 1 0).mul (hB_pull_an 0 (-φ_b))) (by
        rw [hB_pull_0 1 0, hB_pull_0 0 (-φ_b)]; norm_num)
    have hP2_0_ne : (G.chart.basis (fun y ↦ s_upper y.1 * (0 * ((1 : P.Φ s → ℂ) y.1 * v (0, y.1) + (-φ_b) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀) /
        ((G.chart.basis (fun y ↦ s_upper y.1 * (0 * ((1 : P.Φ s → ℂ) y.1 * v (0, y.1) + (0 : P.Φ s → ℂ) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀) *
         (G.chart.basis (fun y ↦ s_upper y.1 * (0 * ((0 : P.Φ s → ℂ) y.1 * v (0, y.1) + (-φ_b) y.1 * v (1, y.1)))) i₀ /
          G.chart.basis 0 i₀)) ≠ 0 := by
      rw [hB_pull_0 1 (-φ_b), hB_pull_0 1 0, hB_pull_0 0 (-φ_b)]; norm_num
    rw [hdiv_t _ _ _ _ hP1_an hP2_an hP2_0_ne (hP_t φ_b 1) (hP_t 1 (-φ_b))]
    congr 1; funext c
    have hgm_eq (a' c' : 𝓞 (P.E s)) :
        gMap a' c' (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v (0, y.1)),
                    fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v (1, y.1))) =
        fun y : P.Φ s × Unit ↦ s_upper y.1 *
          (c * (Φ y.1 (a' : P.E s) * v (0, y.1) + Φ y.1 (c' : P.E s) * v (1, y.1))) := by
      funext y
      change cmActionFock (P.E s) Unit a' (fun y ↦ s_upper y.1 * (c * v (0, y.1))) y +
        cmActionFock (P.E s) Unit c' (fun y ↦ s_upper y.1 * (c * v (1, y.1))) y = _
      simp only [cmActionFock_apply]
      ring
    simp only [hgm_eq, map_one, map_zero, map_neg, Pi.one_apply, Pi.zero_apply, Pi.neg_apply, φ_b]
  -- Compute RHS along `v`.
  have hmap_rhs : (C c₀⁻¹ * f j₀ _ x₂K).map K.val.toRingHom =
      C (f j₀ _ (t₂ (0, 0)))⁻¹ * f j₀ _ x₂ := by
    rw [map_mul, MvPowerSeries.map_C, map_inv₀]
    change C (K.val c₀)⁻¹ * _ = _
    rw [hc₀_val]
    congr 1
    exact (hf.1.1 j₀ (ofHom (MvPowerSeries.map K.val.toRingHom)) x₂K hx₂K_j₀).symm
  rw [hmap_rhs, map_mul, alongLine_C]
  have h0_φ₂ : LandsIn (pullback.lift (f := G.principal.group.hom) (g := G.principal.group.hom)
      (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : Fin 2 × P.Φ s → ℂ) (0, y.1)))
      (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : Fin 2 × P.Φ s → ℂ) (1, y.1)))
      ((Over.w (G.chart.expMap _)).trans (Over.w (G.chart.expMap _)).symm)) (P_ros.opens j₀) := by
    have h0_eq : pullback.lift (f := G.principal.group.hom) (g := G.principal.group.hom)
        (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : Fin 2 × P.Φ s → ℂ) (0, y.1)))
        (G.chart.point (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : Fin 2 × P.Φ s → ℂ) (1, y.1)))
        ((Over.w (G.chart.expMap _)).trans (Over.w (G.chart.expMap _)).symm) = t₂ (0, 0) := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans ((by congr 1; funext y; simp : _ = G.chart.point 0).trans
          (pullback.lift_fst _ _ _).symm)
      · exact (pullback.lift_snd _ _ _).trans ((by congr 1; funext y; simp : _ = G.chart.point 0).trans
          (pullback.lift_snd _ _ _).symm)
    exact h0_eq.symm ▸ ho₂C_j₀
  rw [(hx₂_taylor h0_φ₂).2 (f j₀) (hf.1.1 j₀) v, hL_poincare]
  let curve (c : ℂ) : W × W :=
    (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v (0, y.1)),
     fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v (1, y.1)))
  have hcurve_an : AnalyticAt ℂ curve 0 := by
    refine AnalyticAt.prod ?_ ?_
    · let l0 : ℂ →L[ℂ] W := ContinuousLinearMap.pi fun y ↦ (s_upper y.1 * v (0, y.1)) • ContinuousLinearMap.id ℂ ℂ
      have : (fun c : ℂ ↦ fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v (0, y.1))) = l0 := by
        funext c; funext y; change s_upper y.1 * (c * v (0, y.1)) = (s_upper y.1 * v (0, y.1)) * c; ring
      rw [this]; exact l0.analyticAt 0
    · let l1 : ℂ →L[ℂ] W := ContinuousLinearMap.pi fun y ↦ (s_upper y.1 * v (1, y.1)) • ContinuousLinearMap.id ℂ ℂ
      have : (fun c : ℂ ↦ fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * v (1, y.1))) = l1 := by
        funext c; funext y; change s_upper y.1 * (c * v (1, y.1)) = (s_upper y.1 * v (1, y.1)) * c; ring
      rw [this]; exact l1.analyticAt 0
  have hcurve0 : curve 0 = (0, 0) :=
    Prod.ext (funext fun y ↦ by change s_upper y.1 * (0 * v (0, y.1)) = 0; simp)
      (funext fun y ↦ by change s_upper y.1 * (0 * v (1, y.1)) = 0; simp)
  have hhol_0 := ht₂_hol (0, 0) (hf.1.1 j₀) ho₂C_j₀
  have hfc_an : AnalyticAt ℂ (fun c : ℂ ↦ f j₀ _ (t₂ (curve c))) 0 :=
    hhol_0.2.comp_of_eq hcurve_an hcurve0
  have hfc_ev : ∀ᶠ c : ℂ in 𝓝 0, LandsIn (t₂ (curve c)) (P_ros.opens j₀) := by
    have hcont : ContinuousAt curve 0 := hcurve_an.continuousAt
    rw [ContinuousAt, hcurve0] at hcont
    exact hcont.eventually hhol_0.1
  rw [← taylorAtZero_const]
  change _ = taylorAtZero (fun _ : ℂ ↦ (f j₀ (CommRingCat.of ℂ) (t₂ (0, 0)))⁻¹) *
    taylorAtZero (fun c : ℂ ↦ f j₀ (CommRingCat.of ℂ) (t₂ (curve c)))
  rw [← taylorAtZero_mul analyticAt_const hfc_an]
  refine taylorAtZero_eq_of_germ ?_
  filter_upwards [hfc_ev] with c hc
  have h_eq_c := hconst (curve c) j₀ hc
  have h_eq_0 := hconst (0, 0) j₀ ho₂C_j₀
  have hval_0 : F_ros.value (0, 0) j₀ = 1 := by
    have hg0 (a' c' : 𝓞 (P.E s)) : gMap a' c' (0, 0) = 0 := map_zero (gMap a' c')
    change ((G.chart.basis (gMap 1 (-b) (0, 0)) i₀ * G.chart.basis (gMap b 0 (0, 0)) i₀) *
        G.chart.basis (gMap 0 1 (0, 0)) i₀) *
      ((G.chart.basis (gMap b 1 (0, 0)) i₀ * G.chart.basis (gMap 1 0 (0, 0)) i₀) *
        G.chart.basis (gMap 0 (-b) (0, 0)) i₀)⁻¹ = 1
    rw [hg0, hg0, hg0, hg0, hg0, hg0]
    have h3 : G.chart.basis 0 i₀ * G.chart.basis 0 i₀ * G.chart.basis 0 i₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hB0_ne hB0_ne) hB0_ne
    exact mul_inv_cancel₀ h3
  rw [hval_0, one_mul] at h_eq_0
  have hF_ne : F_ros.value (curve c) j₀ ≠ 0 := F_ros.unit (curve c) j₀ hc
  have hfc_eq : (f j₀ _ (t₂ (0, 0)))⁻¹ * f j₀ _ (t₂ (curve c)) = (F_ros.value (curve c) j₀)⁻¹ := by
    rw [h_eq_0]
    have h1 : f j₀ _ (t₂ (curve c)) = c_const * (F_ros.value (curve c) j₀)⁻¹ := by
      apply mul_left_cancel₀ hF_ne
      rw [h_eq_c, mul_left_comm, mul_inv_cancel₀ hF_ne, mul_one]
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hc_const_ne, one_mul]
  change _ = (f j₀ _ (t₂ (0, 0)))⁻¹ * f j₀ _ (t₂ (curve c))
  rw [hfc_eq]
  change _ = (((G.chart.basis (gMap 1 (-b) (curve c)) i₀ * G.chart.basis (gMap b 0 (curve c)) i₀) *
      G.chart.basis (gMap 0 1 (curve c)) i₀) *
    ((G.chart.basis (gMap b 1 (curve c)) i₀ * G.chart.basis (gMap 1 0 (curve c)) i₀) *
      G.chart.basis (gMap 0 (-b) (curve c)) i₀)⁻¹)⁻¹
  obtain ⟨hden, hnum⟩ := landsIn_inf.mp hc
  obtain ⟨hden12, hden3⟩ := landsIn_inf.mp hden
  obtain ⟨hden1, hden2⟩ := landsIn_inf.mp hden12
  obtain ⟨hnum12, hnum3⟩ := landsIn_inf.mp hnum
  obtain ⟨hnum1, hnum2⟩ := landsIn_inf.mp hnum12
  have hnz_f (a' c' : 𝓞 (P.E s)) (h : LandsIn (t₂ (curve c)) ((L.pull (d a' c').left).opens i₀)) :
      G.chart.basis (gMap a' c' (curve c)) i₀ ≠ 0 :=
    G.chart.nonzero _ i₀ (show LandsIn (G.chart.point (gMap a' c' (curve c))) (L.opens i₀) from
      ht₂_d a' c' (curve c) ▸ landsIn_preimage.mp h)
  have h1 := hnz_f 1 (-b) hden1
  have h2 := hnz_f b 0 hden2
  have h3 := hnz_f 0 1 hden3
  have h4 := hnz_f b 1 hnum1
  have h5 := hnz_f 1 0 hnum2
  have h6 := hnz_f 0 (-b) hnum3
  dsimp only [curve] at h1 h2 h3 h4 h5 h6 ⊢
  generalize G.chart.basis 0 i₀ = b0 at hB0_ne ⊢
  generalize G.chart.basis (gMap 1 (-b) (fun y ↦ s_upper y.1 * (c * v (0, y.1)), fun y ↦ s_upper y.1 * (c * v (1, y.1)))) i₀ = b1 at h1 ⊢
  generalize G.chart.basis (gMap b 0 (fun y ↦ s_upper y.1 * (c * v (0, y.1)), fun y ↦ s_upper y.1 * (c * v (1, y.1)))) i₀ = b2 at h2 ⊢
  generalize G.chart.basis (gMap 0 1 (fun y ↦ s_upper y.1 * (c * v (0, y.1)), fun y ↦ s_upper y.1 * (c * v (1, y.1)))) i₀ = b3 at h3 ⊢
  generalize G.chart.basis (gMap b 1 (fun y ↦ s_upper y.1 * (c * v (0, y.1)), fun y ↦ s_upper y.1 * (c * v (1, y.1)))) i₀ = b4 at h4 ⊢
  generalize G.chart.basis (gMap 1 0 (fun y ↦ s_upper y.1 * (c * v (0, y.1)), fun y ↦ s_upper y.1 * (c * v (1, y.1)))) i₀ = b5 at h5 ⊢
  generalize G.chart.basis (gMap 0 (-b) (fun y ↦ s_upper y.1 * (c * v (0, y.1)), fun y ↦ s_upper y.1 * (c * v (1, y.1)))) i₀ = b6 at h6 ⊢
  field_simp [hB0_ne, h1, h2, h3, h4, h5, h6]

private lemma exists_doubling_quotient_over_K' {P : Parameters k} {s : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (s_upper : P.Φ s → ℂ)
    (i : G.principal.chart)
    (h0_i_K : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ (G.principal.model G.parallelogram).origin)
      (G.principal.line.opens i))
    {x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ G.principal.group.left}
    {x_K : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) K)) ⟶ G.principal.group.left}
    (hx : IsTaylorPoint (fun w : P.Φ s → ℂ ↦ G.chart.point (fun y ↦ s_upper y.1 * w y.1)) x)
    (hxK_const : specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := K)) ≫ x_K =
      specMap (algebraMap (𝓞 K) K) ≫ (G.principal.model G.parallelogram).origin)
    (hx_eq : specMap (MvPowerSeries.map K.val.toRingHom) ≫ x_K = x)
    (B_norm : MvPowerSeries (P.Φ s) ℂ)
    (hB_norm : ∀ v : P.Φ s → ℂ, alongLine v B_norm =
      taylorAtZero fun c : ℂ ↦
        G.chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i / G.chart.basis 0 i) :
    ∃ Q_K : MvPowerSeries (P.Φ s) K,
      constantCoeff Q_K = 1 ∧
      rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm = B_norm ^ 4 * Q_K.map K.val.toRingHom := by
  let M := G.principal.model G.parallelogram
  have hpt0 : G.chart.point 0 = specMap K.val.toRingHom ≫ (specMap (algebraMap (𝓞 K) K) ≫ M.origin) := by
    let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K.val.toRingHom)
    have h : π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group) = 0 := New.comp_zero π
    have h1 : G.chart.point 0 = complexBase K.val.toRingHom ≫ M.origin := by
      change (G.chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ M.group)).left
      rw [map_zero, h]
    rw [h1]
    change complexBase K.val.toRingHom ≫ M.origin = _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
  have hi : LandsIn (G.chart.point 0) (M.line.opens i) := hpt0 ▸ h0_i_K.comp _
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y : P.Φ s × Unit ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let W2 : PointFn M.X := M.frame 2 (fun _ ↦ i, i)
  have h0_dbl_K : LandsIn (specMap (algebraMap (𝓞 K) K) ≫ M.origin)
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)) := by
    refine landsIn_inf.2 ⟨(landsIn_iInf _).2 fun _ ↦ h0_i_K, landsIn_preimage.2 ?_⟩
    have hmul0 : (specMap (algebraMap (𝓞 K) K) ≫ M.origin) ≫ M.multiple 2 =
        specMap (algebraMap (𝓞 K) K) ≫ M.origin := by
      have h0 : M.origin ≫ M.multiple 2 = M.origin := by
        change ((0 : 𝟙_ _ ⟶ M.group) ≫ (2 • 𝟙 M.group)).left = (0 : 𝟙_ _ ⟶ M.group).left
        rw [comp_nsmul, Category.comp_id, nsmul_zero]
      rw [Category.assoc, h0]
    rwa [hmul0]
  have hxK_dbl : LandsIn x_K
      (((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)) := by
    let U_dbl : M.X.Opens :=
      ((M.line.pow (2 ^ 2)).mul (M.line.pull (M.multiple 2)).inv).opens (fun _ ↦ i, i)
    refine ((IsLocalRing.closedPoint_mem_iff (x_K ⁻¹ᵁ U_dbl)).1 ?_).ge
    have hpt : (specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := K)))
        (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint (MvPowerSeries (P.Φ s) K) := by
      have hloc : IsLocalHom (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := K)) :=
        ⟨fun g hg ↦ (MvPowerSeries.isUnit_iff_constantCoeff).2 hg⟩
      apply PrimeSpectrum.ext
      change Ideal.comap MvPowerSeries.constantCoeff (IsLocalRing.maximalIdeal K) = _
      exact ((IsLocalRing.local_hom_tfae _).out 1 5).mp hloc
    change x_K (IsLocalRing.closedPoint (MvPowerSeries (P.Φ s) K)) ∈ U_dbl
    rw [← hpt]
    change (specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := K)) ≫ x_K)
      (IsLocalRing.closedPoint K) ∈ U_dbl
    rw [hxK_const]
    exact h0_dbl_K (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (CommRingCat.of K)).Opens) from trivial)
  let w2_0 : K := W2 _ (specMap (algebraMap (𝓞 K) K) ≫ M.origin)
  let Q_K : MvPowerSeries (P.Φ s) K := C w2_0⁻¹ * W2 _ x_K
  have hw2_0_ne : w2_0 ≠ 0 := ((M.cubical 2).2 (fun _ ↦ i, i) _ _ h0_dbl_K).ne_zero
  have hQ0 : constantCoeff Q_K = 1 := by
    simp only [Q_K, map_mul, constantCoeff_C]
    have h1 : constantCoeff (W2 _ x_K) = w2_0 := by
      change constantCoeff (W2 _ x_K) = W2 _ (specMap (algebraMap (𝓞 K) K) ≫ M.origin)
      rw [← hxK_const]
      exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom (constantCoeff (σ := P.Φ s) (R := K))) x_K hxK_dbl).symm
    rw [h1, inv_mul_cancel₀ hw2_0_ne]
  refine ⟨Q_K, hQ0, mvPowerSeries_eq_of_forall_line fun v ↦ ?_⟩
  change alongLine v _ = alongLine v _
  have h_lhs : alongLine v (rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm) =
      G.chart.basisTaylor i (fun c ↦ 2 • scaleMap (c • v)) := by
    have h1 : alongLine v (rescale (fun _ : P.Φ s ↦ (2 : ℂ)) B_norm) = alongLine ((2 : ℂ) • v) B_norm := by
      simp only [alongLine, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        rescale_rescale]
      congr 2
    rw [h1, hB_norm ((2 : ℂ) • v)]
    change taylorAtZero _ = taylorAtZero _
    congr 1; funext c
    have h_arg : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (c * ((2 : ℂ) • v) y.1)) =
        2 • scaleMap (c • v) := by
      ext y
      simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, scaleMap,
        ContinuousLinearMap.pi_apply, FunLike.coe_smul, ContinuousLinearMap.proj_apply]
      ring
    rw [h_arg]
  have h_arc : IsTaylorArc (fun c : ℂ ↦ G.chart.point (scaleMap (c • v)))
      (specMap (alongLine v) ≫ x) := by
    intro U f hf hU
    have hU' : LandsIn (G.chart.point (fun y ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1)) U := by
      have h0 : (fun y : P.Φ s × Unit ↦ s_upper y.1 * (0 : P.Φ s → ℂ) y.1) = 0 := by ext y; simp
      have h0' : scaleMap ((0 : ℂ) • v) = 0 := by simp
      rwa [h0, ← h0']
    refine ⟨(hx hU').1.comp _, ?_⟩
    rw [hf (ofHom (alongLine v)) x (hx hU').1]
    exact (hx hU').2 f hf v
  have h_w_an : AnalyticAt ℂ (fun c : ℂ ↦ scaleMap (c • v)) 0 := by
    have : (fun c : ℂ ↦ scaleMap (c • v)) = fun c ↦ c • scaleMap v :=
      funext fun c ↦ map_smul scaleMap c v
    rw [this]; fun_prop
  have h_dbl_line := G.chart.basisTaylor_double i hi h_w_an (by simp) h_arc
  have h_rhs : alongLine v (B_norm ^ 4 * Q_K.map K.val.toRingHom) =
      G.chart.basisTaylor i (fun c ↦ scaleMap (c • v)) ^ 4 *
        (PowerSeries.C (W2 _ (G.chart.point 0))⁻¹ * W2 _ (specMap (alongLine v) ≫ x)) := by
    rw [map_mul, map_pow, hB_norm v]
    congr 1
    have hQ_map : Q_K.map K.val.toRingHom = C (W2 _ (G.chart.point 0))⁻¹ * W2 _ x := by
      simp only [Q_K, map_mul, map_C, map_inv₀]
      have hW_x : (W2 _ x_K).map K.val.toRingHom = W2 _ x := by
        rw [← hx_eq]
        exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom (MvPowerSeries.map K.val.toRingHom)) x_K hxK_dbl).symm
      have hW_0 : K.val.toRingHom w2_0 = W2 _ (G.chart.point 0) := by
        rw [hpt0]
        exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom K.val.toRingHom) _ h0_dbl_K).symm
      rw [hW_x, hW_0]
    rw [hQ_map, map_mul, alongLine_C]
    congr 1
    exact ((M.cubical 2).1.1 (fun _ ↦ i, i) (ofHom (alongLine v)) x
      (hx_eq ▸ hxK_dbl.comp _)).symm
  rw [h_lhs, h_rhs]
  exact h_dbl_line

/-- **Unconditional all-order `U₀` and `X₀` descent from 1st-order tangents ALONE on ANY
`MarkedPrincipalCMStage P s K` (ZERO `h_rosati`, ZERO degree-2 Hessian, ZERO all-order inputs!):**
constructs BOTH `U₀ : MvPowerSeries (P.Φ s) K` (`constantCoeff U₀ = 1`, `hU₀_reads`) AND
`X₀ : P.Φ s → MvPowerSeries (P.Φ s) K` (`constantCoeff (X₀ τ) = 0`, `hX₀_reads`, exact linear-term
matrix) directly from 1st-order tangent derivatives `h_tan` + `h_rF_K`! -/
theorem MarkedPrincipalCMStage.exists_descended_U₀_and_X₀_of_firstOrderTangent
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    (s_upper : P.Φ s → ℂ) (i₀ : G.principal.chart)
    {V : G.principal.group.left.Opens} (hV : IsAffineOpen V) (hV_le : V ≤ G.principal.line.opens i₀)
    (z : P.Φ s → Γ(G.principal.group.left, V)) (hz : IsEtaleChart G.principal.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left) V)
    (h_tan : ∀ (τ j : P.Φ s),
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K)
    (h_rF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K) :
    ∃ (U₀ : MvPowerSeries (P.Φ s) K) (X₀ : P.Φ s → MvPowerSeries (P.Φ s) K),
      constantCoeff U₀ = 1 ∧
      (∀ v : P.Φ s → ℂ,
        rename (fun _ : P.Φ s ↦ ()) (rescale v (U₀.map K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            G.chart.basis (fun y ↦ s_upper y.1 * (c * v y.1)) i₀ / G.chart.basis 0 i₀)) ∧
      (∀ τ : P.Φ s, constantCoeff (X₀ τ) = 0) ∧
      (∀ (j : P.Φ s) (v : P.Φ s → ℂ),
        rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K.val.toRingHom)) =
          taylorAtZero (fun c : ℂ ↦
            PointFn.ofSection (z j) _ (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
              PointFn.ofSection (z j) _ (G.chart.point 0))) ∧
      (∀ τ τ' : P.Φ s,
        K.val (coeff (Finsupp.single τ' 1) (X₀ τ)) =
          deriv (fun c : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
            (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ' (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0) := by
  let scaleMap : (P.Φ s → ℂ) →L[ℂ] (InfinitePlace (P.E s) × Unit → ℂ) :=
    ContinuousLinearMap.pi fun y ↦ s_upper y.1 • ContinuousLinearMap.proj y.1
  let e_s : (P.Φ s → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ G.principal.group) :=
    G.chart.expMap.comp scaleMap.toLinearMap.toAddMonoidHom
  have he_s_hol (w : P.Φ s → ℂ) : HolomorphicAt (fun u ↦ (e_s u).left) w :=
    (G.chart.holomorphic (scaleMap w)).comp (g := scaleMap) (v₀ := w) (scaleMap.analyticAt w)
  obtain ⟨x, x_K, l, hx, -, -, hxK_const, hx_eq, -, hl_read⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent e_s he_s_hol hV hz h0_V h_tan
  have hpt0 : G.chart.point 0 = specMap K.val.toRingHom ≫
      (specMap (algebraMap (𝓞 K) K) ≫ (0 : 𝟙_ _ ⟶ G.principal.group).left) := by
    let π : Over.mk (complexBase K.val.toRingHom) ⟶ Over.mk (𝟙 _) :=
      Over.homMk (complexBase K.val.toRingHom)
    have h1 : G.chart.point 0 = complexBase K.val.toRingHom ≫ (0 : 𝟙_ _ ⟶ G.principal.group).left := by
      change (G.chart.expMap 0).left = (π ≫ (0 : Over.mk (𝟙 _) ⟶ G.principal.group)).left
      rw [map_zero, New.comp_zero π]; rfl
    rw [h1]
    change complexBase K.val.toRingHom ≫ _ = specMap K.val.toRingHom ≫ specMap (algebraMap (𝓞 K) K) ≫ _
    rw [← Category.assoc, complexBase, specMap, specMap, specMap, ← Spec.map_comp]; rfl
  have hi₀ : LandsIn (G.chart.point 0) (G.principal.line.opens i₀) := hpt0 ▸ (h0_V.mono hV_le).comp _
  have hB_an : AnalyticAt ℂ (fun w : P.Φ s → ℂ ↦ G.chart.basis (scaleMap w) i₀ / G.chart.basis 0 i₀) 0 :=
    ((G.chart.analytic 0 i₀ hi₀).comp_of_eq (scaleMap.analyticAt 0) (map_zero scaleMap)).div_const
  obtain ⟨B_norm, hB_norm⟩ := exists_lineTaylor hB_an
  have hB0 : constantCoeff B_norm = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff (hB_norm 0)
    rw [constantCoeff_alongLine, constantCoeff_taylorAtZero] at h1
    simp only [smul_zero, map_zero, div_self (G.chart.nonzero 0 i₀ hi₀)] at h1
    exact h1
  have hB_unit : IsUnit B_norm :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB0]; exact isUnit_one)
  obtain ⟨Q_K, hQ0, h_dbl⟩ :=
    exists_doubling_quotient_over_K' G s_upper i₀ (h0_V.mono hV_le) hx hxK_const hx_eq
      B_norm hB_norm
  obtain ⟨R_K, hR_K⟩ :=
    G.exists_rosati_poincare_over_K (P.rEInt s) P.star_rEInt s_upper i₀ hV hV_le z hz h0_V
      h_tan hB_unit.unit (fun v ↦ hB_norm v)
  have hphi_rE (τ : P.Φ s) : Φ τ ((P.rEInt s : P.E s)) = P.hostEmb (P.placeRow s τ) P.rF := by
    rw [P.coe_rEInt, Parameters.rE, P.phi_algebraMap_F]
  have hR_K' :
      (poincare hB_unit.unit (fun τ : P.Φ s ↦ P.hostEmb (P.placeRow s τ) P.rF) 1 /
        poincare hB_unit.unit 1 (-(fun τ : P.Φ s ↦ P.hostEmb (P.placeRow s τ) P.rF)) :
        (MvPowerSeries (Fin 2 × P.Φ s) ℂ)ˣ) = R_K.map K.val.toRingHom := by
    simpa only [hphi_rE] using hR_K
  have ha_ne (τ₁ τ₂ : P.Φ s) :
      P.hostEmb (P.placeRow s τ₁) P.rF + P.hostEmb (P.placeRow s τ₂) P.rF ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [Complex.add_im, Complex.zero_im, P.hostEmb_rF, P.hostEmb_rF] at him
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    have hpos1 : 0 < Real.sqrt (((P.placeRow s τ₁).embedding (P.δ : k)).re) :=
      Real.sqrt_pos.2 (P.δ_totPos (P.placeRow s τ₁).embedding)
    have hpos2 : 0 < Real.sqrt (((P.placeRow s τ₂).embedding (P.δ : k)).re) :=
      Real.sqrt_pos.2 (P.δ_totPos (P.placeRow s τ₂).embedding)
    linarith
  obtain ⟨U₀, hU₀_map⟩ := exists_descend_of_doubling_and_rosati hB_unit.unit hB0 hQ0 h_dbl
    (fun τ ↦ P.hostEmb (P.placeRow s τ) P.rF) (fun τ ↦ h_rF_K _) ha_ne R_K hR_K'
  have hU₀_one : constantCoeff U₀ = 1 := by
    apply K.val.injective
    change K.val.toRingHom (constantCoeff U₀) = 1
    rw [← MvPowerSeries.constantCoeff_map, hU₀_map]
    exact hB0
  let X₀ (j : P.Φ s) : MvPowerSeries (P.Φ s) K := l j - C (constantCoeff (l j))
  have hX₀_zero (j : P.Φ s) : constantCoeff (X₀ j) = 0 := by
    simp [X₀]
  have hX₀_reads (j : P.Φ s) (v : P.Φ s → ℂ) :
      rename (fun _ : P.Φ s ↦ ()) (rescale v ((X₀ j).map K.val.toRingHom)) =
        taylorAtZero (fun c : ℂ ↦
          PointFn.ofSection (z j) _ (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
            PointFn.ofSection (z j) _ (G.chart.point 0)) := by
    have h0_l : K.val (constantCoeff (l j)) = PointFn.ofSection (z j) _ (G.chart.point 0) := by
      have h1 := congrArg PowerSeries.constantCoeff (hl_read j 0)
      change PowerSeries.constantCoeff (alongLine 0 ((l j).map K.val.toRingHom)) = _ at h1
      rw [constantCoeff_alongLine, MvPowerSeries.constantCoeff_map, constantCoeff_taylorAtZero] at h1
      have hz0 : (e_s ((0 : ℂ) • (0 : P.Φ s → ℂ))).left = G.chart.point 0 := by
        rw [smul_zero]
        change (G.chart.expMap (scaleMap 0)).left = G.chart.point 0
        rw [map_zero]
      rw [hz0] at h1
      exact h1
    have hmap : (X₀ j).map K.val.toRingHom =
        (l j).map K.val.toRingHom - C (PointFn.ofSection (z j) _ (G.chart.point 0)) := by
      simp only [X₀, map_sub, MvPowerSeries.map_C]
      congr 1
      exact congrArg C h0_l
    rw [hmap, map_sub, map_sub, hl_read j v]
    have hC_line : rename (fun _ : P.Φ s ↦ ()) (rescale v
        (C (PointFn.ofSection (z j) (CommRingCat.of ℂ) (G.chart.point 0)))) =
        taylorAtZero (fun _ : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (G.chart.point 0)) := by
      change alongLine v (C _) = _
      rw [alongLine_C, taylorAtZero_const]
    rw [hC_line]
    have he0_V : LandsIn (e_s 0).left V := by
      change LandsIn (G.chart.point (scaleMap 0)) V
      rw [map_zero, hpt0]
      exact h0_V.comp _
    have hlj_an0 : AnalyticAt ℂ (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (e_s (c • v)).left) 0 :=
      ((he_s_hol 0 (isRegularOn_ofSection (z j)) he0_V).2).comp_of_eq
        (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v)
    have hlj_eq : (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (e_s (c • v)).left) =
        fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) := by
      funext c
      exact congrArg (PointFn.ofSection (z j) (CommRingCat.of ℂ))
        (congrArg G.chart.point (funext fun y ↦ rfl))
    have hlj_an : AnalyticAt ℂ (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1)))) 0 :=
      hlj_eq ▸ hlj_an0
    rw [hlj_eq]
    symm
    refine eq_sub_of_add_eq ?_
    have hsub_eq : (fun c : ℂ ↦
        PointFn.ofSection (z j) (CommRingCat.of ℂ) (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1))) -
          PointFn.ofSection (z j) (CommRingCat.of ℂ) (G.chart.point 0)) =
        (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ s_upper y.1 * (c * v y.1)))) -
        (fun _ : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ) (G.chart.point 0)) := rfl
    rw [hsub_eq, ← taylorAtZero_add (hlj_an.sub analyticAt_const) analyticAt_const]
    exact congrArg taylorAtZero (funext fun c ↦ sub_add_cancel _ _)
  have hX₀_lin (τ τ' : P.Φ s) :
      K.val (coeff (Finsupp.single τ' 1) (X₀ τ)) =
        deriv (fun c : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ' (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) (hX₀_reads τ (Pi.single τ' (1 : ℂ)))
    have hLHS : PowerSeries.coeff 1
        (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ' (1 : ℂ)) ((X₀ τ).map K.val.toRingHom))) =
        K.val (coeff (Finsupp.single τ' 1) (X₀ τ)) := by
      change PowerSeries.coeff 1 (alongLine (Pi.single τ' (1 : ℂ)) ((X₀ τ).map K.val.toRingHom)) =
        K.val.toRingHom (coeff (Finsupp.single τ' 1) (X₀ τ))
      rw [← MvPowerSeries.coeff_map, show PowerSeries.coeff 1 (alongLine (Pi.single τ' (1 : ℂ)) ((X₀ τ).map K.val.toRingHom)) =
          coeff (Finsupp.single τ' 1) ((X₀ τ).map K.val.toRingHom) from by
        change MvPowerSeries.coeff (Finsupp.single () 1)
          (rename (fun _ : P.Φ s ↦ ()) (rescale (Pi.single τ' (1 : ℂ)) ((X₀ τ).map K.val.toRingHom))) = _
        rw [coeff_rename, Finset.sum_eq_single (Finsupp.single τ' 1)]
        · rw [coeff_rescale, Finsupp.prod_single_index (by simp), pow_one, Pi.single_eq_same, one_mul]
        · intro d hd_mem hd_ne
          have hsum : ∑ i : P.Φ s, d i = 1 := by
            have hdom : Finsupp.mapDomain (fun _ : P.Φ s ↦ ()) d = Finsupp.single () 1 := by
              simpa using hd_mem
            have hv := congrArg (fun f : Unit →₀ ℕ ↦ f ()) hdom
            rw [Finsupp.single_eq_same, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hv
            simpa [Finset.sum_apply] using hv
          obtain ⟨i, hi_pos⟩ : ∃ i, d i ≠ 0 := by
            by_contra hall; push Not at hall; simp [hall] at hsum
          have hi_ne : i ≠ τ' := by
            rintro rfl
            apply hd_ne
            ext j
            by_cases hj : j = i
            · subst hj
              have hle : d j ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
              simp only [Finsupp.single_eq_same]; omega
            · have hle : d i + d j ≤ 1 := hsum ▸ Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hj)
              simp only [Finsupp.single_eq_of_ne hj]; omega
          rw [coeff_rescale, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi_pos), zero_mul]
          rw [Pi.single_eq_of_ne hi_ne, zero_pow hi_pos]
        · intro hnot
          exfalso; apply hnot
          simp [Finsupp.mapDomain_single]]
    have hRHS : PowerSeries.coeff 1 (taylorAtZero (fun c : ℂ ↦
        PointFn.ofSection (z τ) _ (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ' (1 : ℂ) : P.Φ s → ℂ) y.1))) -
          PointFn.ofSection (z τ) _ (G.chart.point 0))) =
        deriv (fun c : ℂ ↦ PointFn.ofSection (z τ) (CommRingCat.of ℂ)
          (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ' (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 := by
      simp [taylorAtZero, deriv_sub_const]
    exact hLHS.symm.trans (h1.trans hRHS)
  exact ⟨U₀, X₀, hU₀_one, fun v ↦ by rw [hU₀_map]; exact hB_norm v, hX₀_zero, hX₀_reads, hX₀_lin⟩

/-- **Zero-`h_rosati` Field 1(i) (`frame_one`) on ANY `MarkedPrincipalCMStage P s K`:**
discharges `∃ F₁ : MvPowerSeries (P.Φ s × Unit) K, F₁.map K.val = a • jetSeriesPi s_upper vacElem`
from 1st-order tangent derivatives ALONE (ZERO `h_rosati`, ZERO `h_hess`)! -/
theorem MarkedPrincipalCMStage.exists_frame_one_of_firstOrderTangent
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : MarkedPrincipalCMStage P s K)
    {a : ℂ} (hF : G.chart.sectionFunction G.principal.section =
      a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem)
    (s_upper : P.Φ s → ℂ) (i₀ : G.principal.chart)
    {V : G.principal.group.left.Opens} (hV : IsAffineOpen V) (hV_le : V ≤ G.principal.line.opens i₀)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : ι → Γ(G.principal.group.left, V)) (hz : IsEtaleChart G.principal.group.hom V z)
    (h0_V : LandsIn (specMap (algebraMap (𝓞 K) K) ≫
      (0 : 𝟙_ (Over (Spec (CommRingCat.of (𝓞 K)))) ⟶ G.principal.group).left) V)
    (h_tan : ∀ (τ : P.Φ s) (j : ι),
      deriv (fun c : ℂ ↦ PointFn.ofSection (z j) (CommRingCat.of ℂ)
        (G.chart.point (fun y ↦ s_upper y.1 * (c * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) y.1)))) 0 ∈ K)
    (h_rF_K : ∀ ρ : InfinitePlace k, P.hostEmb ρ P.rF ∈ K) :
    ∃ F₁ : MvPowerSeries (P.Φ s × Unit) K,
      F₁.map K.val.toRingHom =
        a • (stdSpace (P.E s) Unit).jetSeriesPi s_upper (stdSpace (P.E s) Unit).vacElem := by
  refine exists_frame_one_of_signedCharts_firstOrderTangent_rosati G.principal.isSection G.chart
    hF s_upper i₀ V hV hV_le z hz h0_V h_tan h_rF_K fun B_norm hB_norm ↦ ?_
  obtain ⟨R_K, hR_K⟩ :=
    G.exists_rosati_poincare_over_K (P.rEInt s) P.star_rEInt s_upper i₀ hV hV_le z hz h0_V
      h_tan B_norm hB_norm
  have hphi_rE (τ : P.Φ s) : Φ τ ((P.rEInt s : P.E s)) = P.hostEmb (P.placeRow s τ) P.rF := by
    rw [P.coe_rEInt, Parameters.rE, P.phi_algebraMap_F]
  exact ⟨R_K, by simpa only [hphi_rE] using hR_K⟩

end RosatiPoincareDescent

end ERH.VacuumDescent.CubicalFibreModel

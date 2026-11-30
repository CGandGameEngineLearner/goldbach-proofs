import New.Derivatives.Vacuum.CubicalLineComparison
import New.Derivatives.Vacuum.MarkedSectionTaylor

/-! # Reading the signed cube on the marked formal point

Pull the Taylor series of a single local analytic basis to the seven nonempty faces
of the cube. The square of their alternating product is the normalized Taylor series
of the algebraic cube frame. -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry New New.Space New.Variety New.MarkedFrame NumberField
open MvPowerSeries Filter Topology

namespace ERH.VacuumDescent.CubicalFibreModel

variable {X : Type} [Fintype X] {R : Type} [CommRing R]

private def faceVars (S : Finset (Fin 3)) (i : X) : MvPowerSeries (Fin 3 × X) R :=
  ∑ j ∈ S, MvPowerSeries.X (j,i)

private theorem faceVars_subst (S : Finset (Fin 3)) : HasSubst (faceVars (R := R) (X := X) S) :=
  hasSubst_of_constantCoeff_zero (by simp [faceVars])

private def faceUnit (u : (MvPowerSeries X R)ˣ) (S : Finset (Fin 3)) :=
  Units.map (substAlgHom (faceVars_subst (X := X) (R := R) S)).toMonoidHom u

private theorem faceUnit_val (u : (MvPowerSeries X R)ˣ) (S : Finset (Fin 3)) :
    (faceUnit u S).val = u.val.subst (faceVars S) := substAlgHom_apply _ _

private def faceSum (S : Finset (Fin 3)) (v : Fin 3 × X → ℂ) : X → ℂ :=
  ∑ j ∈ S, fun i ↦ v (j,i)

private theorem alongLine_face (u : (MvPowerSeries X ℂ)ˣ) (S : Finset (Fin 3)) (v : Fin 3 × X → ℂ) :
    alongLine v (faceUnit u S).val = alongLine (faceSum S v) u.val := by
  have hv : HasSubst (fun i : Fin 3 × X ↦ linearSeries fun _ : Unit ↦ v i) :=
    hasSubst_of_constantCoeff_zero (by simp [linearSeries])
  rw [alongLine_eq_subst, alongLine_eq_subst, faceUnit_val]
  rw [subst_comp_subst_apply (faceVars_subst S) hv]
  congr 1
  funext i
  simp only [faceVars, ← coe_substAlgHom hv, map_sum, substAlgHom_apply, subst_X hv]
  simp [linearSeries, faceSum, Finset.sum_apply, Finset.sum_smul]

private def lieCube (u : (MvPowerSeries X R)ˣ) := CubicalMultiplication.ternaryQuotient (faceUnit u)

/-- Multiplicative Taylor readings for local analytic functions on one complex line. -/
private structure TaylorUnit (F : (PowerSeries ℂ)ˣ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ g 0
  nonzero : g 0 ≠ 0
  reads : F.val = taylorAtZero g

namespace TaylorUnit

private theorem mul {F G f g} (h : TaylorUnit F f) (k : TaylorUnit G g) :
    TaylorUnit (F*G) (fun z ↦ f z * g z) :=
  ⟨h.analytic.mul k.analytic, mul_ne_zero h.nonzero k.nonzero,
    (congrArg₂ (· * ·) h.reads k.reads).trans (taylorAtZero_mul h.analytic k.analytic).symm⟩

private theorem div {F G f g} (h : TaylorUnit F f) (k : TaylorUnit G g) :
    TaylorUnit (F/G) (fun z ↦ f z / g z) := by
  have ha : AnalyticAt ℂ (fun z ↦ f z / g z) 0 := h.analytic.div k.analytic k.nonzero
  refine ⟨ha, div_ne_zero h.nonzero k.nonzero, ?_⟩
  apply G.isUnit.mul_left_inj.mp
  calc
    (F / G).val * G.val = F.val := congrArg Units.val (div_mul_cancel F G)
    _ = taylorAtZero f := h.reads
    _ = taylorAtZero (fun z ↦ (f z / g z) * g z) :=
      taylorAtZero_eq_of_germ ((k.analytic.continuousAt.eventually_ne k.nonzero).mono fun _ hw ↦
        (div_mul_cancel₀ _ hw).symm)
    _ = taylorAtZero (fun z ↦ f z / g z) * G.val := by rw [taylorAtZero_mul ha k.analytic, k.reads]

private theorem pow {F f} (h : TaylorUnit F f) (n : ℕ) : TaylorUnit (F^n) (fun z ↦ f z ^ n) :=
  ⟨h.analytic.pow n, pow_ne_zero _ h.nonzero, (congrArg (· ^ n) h.reads).trans (taylorAtZero_pow h.analytic n).symm⟩

end TaylorUnit

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
variable {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} (C : SignedCharts σ M E)

local notation "V₁" => InfinitePlace E × Unit → ℂ
local notation "T₃" => M.group ⊗ (M.group ⊗ M.group)

/-- A marked Lie direction for each of the three vectors in the product. -/
def SignedCharts.cubePoint (A : (X → ℂ) →ₗ[ℂ] V₁) (v : Fin 3 × X → ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ (T₃).left :=
  (C.lift₃ fun j ↦ A (fun i ↦ v (j,i))).left

private theorem SignedCharts.taylor_cube_on_line (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (v : Fin 3 × X → ℂ) :
    let B (S : Finset (Fin 3)) (z : ℂ) := C.basis (z • A (faceSum S v)) i / C.basis 0 i
    TaylorUnit (Units.map (alongLine v).toMonoidHom ((lieCube u)^2))
      (fun z ↦ ((B .univ z * B {0} z * B {1} z * B {2} z) / (B {0,1} z * B {0,2} z * B {1,2} z)) ^ 2) := by
  let B (S : Finset (Fin 3)) (z : ℂ) := C.basis (z • A (faceSum S v)) i / C.basis 0 i
  let L := Units.map (alongLine v).toMonoidHom
  have hf (S : Finset (Fin 3)) : TaylorUnit (L (faceUnit u S)) (B S) := by
    have hp : AnalyticAt ℂ (fun z : ℂ ↦ z • A (faceSum S v)) 0 := analyticAt_id.smul analyticAt_const
    refine ⟨((C.analytic 0 i hi).comp_of_eq hp (by simp)).div_const, ?_, (alongLine_face u S v).trans (hu _)⟩
    simp [B, C.nonzero 0 i hi]
  change TaylorUnit (L ((lieCube u)^2)) _
  simp only [lieCube, CubicalMultiplication.ternaryQuotient, map_pow, map_div, map_mul]
  exact (((((hf _).mul (hf _)).mul (hf _)).mul (hf _)).div (((hf _).mul (hf _)).mul (hf _))).pow 2

private lemma normalized_cube {a : ℂ} (ha : a ≠ 0) (b c d e g h k : ℂ) :
    (b/a * (c/a) * (d/a) * (e/a)) / (g/a * (h/a) * (k/a)) =
      (b*c*d*e)/(g*h*k*a) := by
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- Taylor comparison with the integral line before the change to algebraic formal
parameters. The only analytic basis reading is for the single original chart. -/
theorem SignedCharts.squaredCubeFrame_taylor
    {f} (hf : (tripleLine M).IsFrame f) (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) ℂ)) ⟶ (T₃).left)
    (hq : ReadsMarkedGerms (C.cubePoint A) 1 q) (hqj : LandsIn q ((tripleLine M).opens (diagonalCubeIndex i))) :
    f (diagonalCubeIndex i) _ q = MvPowerSeries.C (f (diagonalCubeIndex i) _ (C.lift₃ 0).left) * ((lieCube u)^2).val := by
  let j := diagonalCubeIndex i
  have hj := C.lands_diagonal_zero i hi
  have he : C.cubePoint A 0 = (C.lift₃ 0).left := by
    change (C.lift₃ (fun _ : Fin 3 ↦ A (0 : X → ℂ))).left = _
    rw [map_zero]
    rfl
  let d := f j _ (C.lift₃ 0).left
  have hd : d ≠ 0 := (hf.2 j _ _ hj).ne_zero
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change alongLine v (f j _ q) = alongLine v (MvPowerSeries.C d * _)
  rw [hq _ (hf.1.1 j) (he ▸ hj) hqj, map_mul]
  have hdc : alongLine v (MvPowerSeries.C d) = PowerSeries.C d := by
    simp [alongLine, rescale_eq_subst, subst_C]
    rfl
  have T := C.taylor_cube_on_line i hi A u hu v
  rw [hdc, ← taylorAtZero_const, show alongLine v ((lieCube u)^2).val = _ from T.reads,
    ← taylorAtZero_mul analyticAt_const T.analytic]
  let W (t : ℂ) (k : Fin 3) : V₁ := t • A (fun i ↦ v (k,i))
  have hW : AnalyticAt ℂ W 0 := AnalyticAt.pi fun _ ↦ analyticAt_id.smul analyticAt_const
  have hz : W 0 = 0 := funext fun _ ↦ zero_smul ℂ _
  have hpath (t : ℂ) : C.cubePoint A (t • (1 * v)) = (C.lift₃ (W t)).left := by
    rw [one_mul]
    unfold SignedCharts.cubePoint
    congr 2
    funext k
    exact map_smul A t (fun i ↦ v (k,i))
  have hjW : LandsIn (C.lift₃ (W 0)).left (M.tripleLine.opens j) := by rw [hz]; exact hj
  have near := (((C.holomorphic_lift₃ (W 0)).comp hW) (hf.1.1 j) hjW).1
  apply taylorAtZero_eq_of_germ
  filter_upwards [near] with t ht
  rw [hpath]
  have h := C.squaredCubeFrame_ratio hf i hi (W t) ht
  have h' := (div_eq_iff hd).mp h
  rw [h', mul_comm _ d]
  congr 2
  simp only [faceSum, Fin.sum_univ_three, Finset.sum_insert, Finset.sum_singleton, Fin.isValue,
    Fin.reduceEq, Finset.mem_singleton, not_false_eq_true, map_add, smul_add, W]
  exact (normalized_cube (C.nonzero 0 i hi) _ _ _ _ _ _ _).symm

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]
variable (Z : X → MvPowerSeries X ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)

private def blockVars (a : Fin 3 × X) : MvPowerSeries (Fin 3 × X) ℂ_[p] :=
  rename (Prod.mk a.1) (Z a.2)

include hZ in
omit [PadicPlace p] in
private theorem blockVars_subst : HasSubst (blockVars Z) :=
  hasSubst_of_constantCoeff_zero (by simp [blockVars, constantCoeff_rename, hZ])

/-- Change scalars to the chosen p-adic field and substitute the same logarithm in
each of the three independent blocks. -/
def cubeLogPullback : MvPowerSeries (Fin 3 × X) ℂ →+* MvPowerSeries (Fin 3 × X) ℂ_[p] :=
  (substAlgHom (blockVars_subst Z hZ)).toRingHom.comp (MvPowerSeries.map ιₚ)

private theorem cubeLogPullback_C (a : ℂ) : cubeLogPullback Z hZ (MvPowerSeries.C a) = MvPowerSeries.C (ιₚ a) := by
  simp [cubeLogPullback, subst_C]

/-- Pulling back a single block `rename (Prod.mk a) f` along `cubeLogPullback Z hZ` factors through
`f.map ιₚ` substituted by `Z`. -/
theorem cubeLogPullback_rename (a : Fin 3) (f : MvPowerSeries X ℂ) :
    cubeLogPullback Z hZ (MvPowerSeries.rename (Prod.mk a) f) =
      MvPowerSeries.rename (Prod.mk a) ((f.map ιₚ).subst Z) := by
  unfold cubeLogPullback
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
  rw [← MvPowerSeries.rename_map, rename_eq_subst, rename_eq_subst,
    subst_comp_subst_apply (HasSubst.X_comp (Prod.mk a)) (blockVars_subst Z hZ),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ) (HasSubst.X_comp (Prod.mk a))]
  congr 1; funext τ
  rw [Function.comp_apply, subst_X (blockVars_subst Z hZ)]
  dsimp only [blockVars]
  exact rename_eq_subst (Prod.mk a) (Z τ)

private theorem cubeLogPullback_face (u : (MvPowerSeries X ℂ)ˣ) (S : Finset (Fin 3)) :
    Units.map (cubeLogPullback Z hZ).toMonoidHom (faceUnit u S) =
      CubicalMultiplication.blockFrame Z hZ (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) S := by
  apply Units.ext
  change substAlgHom (blockVars_subst Z hZ) ((MvPowerSeries.map ιₚ) (faceUnit u S).val) = _
  rw [substAlgHom_apply, faceUnit_val, CubicalMultiplication.blockFrame_val]
  change ((MvPowerSeries.map ιₚ) (u.val.subst (faceVars S))).subst (blockVars Z) =
    ((MvPowerSeries.map ιₚ) u.val).subst (CubicalMultiplication.blockLog Z S)
  rw [MvPowerSeries.map_subst (faceVars_subst S)]
  have hf (i : X) : (MvPowerSeries.map ιₚ) (faceVars (R := ℂ) S i) = faceVars S i := by simp [faceVars]
  simp_rw [hf]
  rw [subst_comp_subst_apply (faceVars_subst S) (blockVars_subst Z hZ)]
  congr 1
  funext i
  simp only [faceVars, ← coe_substAlgHom (blockVars_subst Z hZ), map_sum, substAlgHom_apply,
    subst_X (blockVars_subst Z hZ), blockVars, CubicalMultiplication.blockLog]

private theorem cubeLogPullback_lieCube (u : (MvPowerSeries X ℂ)ˣ) :
    Units.map (cubeLogPullback Z hZ).toMonoidHom (lieCube u) =
      CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z hZ
        (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u)) := by
  simp only [lieCube, CubicalMultiplication.ternaryQuotient, map_div, map_mul, cubeLogPullback_face]

/-- Read the ternary comparison on an integral formal point. Its complex formal
point reads all regular functions of the signed covering map. The comparison of
test points after applying the chart logarithm is independent of the theta line. -/
theorem SignedCharts.hasIntegralCube_of_markedPoints
    (hp : 3 ≤ p) (par : M.line.picClass.ParallelogramLaw)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) ℂ)) ⟶ (T₃).left)
    (hq : ReadsMarkedGerms (C.cubePoint A) 1 q) (hqj : LandsIn q ((tripleLine M).opens (diagonalCubeIndex i)))
    (t : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) (valRingCp p))) ⟶ (T₃).left)
    (ht : LandsIn t ((tripleLine M).opens (diagonalCubeIndex i)))
    (hmatch : specMap (cubeLogPullback Z hZ) ≫ q = specMap seriesToCp ≫ t) :
    CubicalMultiplication.HasIntegralCube Z hZ (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) := by
  let j := diagonalCubeIndex i
  let h := M.exists_squaredCubeFrame (proj₃ M 0) (proj₃ M 1) (proj₃ M 2) par
  let g := h.choose j
  let d := g _ (C.lift₃ 0).left
  let b := Units.map (MvPowerSeries.map ιₚ).toMonoidHom u
  let F := CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z hZ b)
  have hc : constantCoeff u.val = 1 := by
    have he := congrArg PowerSeries.constantCoeff (hu 0)
    simp [alongLine, C.nonzero 0 i hi] at he
    exact (constantCoeff_C _).symm.trans he
  have h₀ : constantCoeff b.val = 1 := by
    change constantCoeff ((MvPowerSeries.map ιₚ) u.val) = 1
    rw [constantCoeff_map, hc, map_one]
  have htay := C.squaredCubeFrame_taylor h.choose_spec i hi A u hu q hq hqj
  have hreg := h.choose_spec.1.1 j
  let W := (h.choose_spec.2 j _ t ht).unit
  have hW : seriesToCp W.val = MvPowerSeries.C (ιₚ d) * F.val ^ 2 := by
    calc
      seriesToCp W.val = g _ (specMap seriesToCp ≫ t) := (hreg (CommRingCat.ofHom seriesToCp) t ht).symm
      _ = g _ (specMap (cubeLogPullback Z hZ) ≫ q) := congrArg (g _) hmatch.symm
      _ = cubeLogPullback Z hZ (g _ q) := hreg (CommRingCat.ofHom _) q hqj
      _ = _ := by
        change cubeLogPullback Z hZ (h.choose j _ q) = _
        rw [htay, map_mul, cubeLogPullback_C]
        congr 1
        exact congrArg Units.val ((map_pow (Units.map (cubeLogPullback Z hZ).toMonoidHom) (lieCube u) 2).trans
          (congrArg (·^2) (cubeLogPullback_lieCube Z hZ u)))
  let e := Units.map constantCoeff.toMonoidHom W
  let a := Units.map (valRingCp p).subtype.toMonoidHom e
  have ha : a.val = ιₚ d := by
    have hF : constantCoeff F.val = 1 := CubicalMultiplication.ternaryQuotient_origin Z hZ b h₀
    simpa [a, e, seriesToCp, constantCoeff_map, hF] using congrArg constantCoeff hW
  apply M.hasIntegralCube_of_squaredFrame (proj₃ M 0) (proj₃ M 1) (proj₃ M 2) hp par t j ht Z hZ b h₀
  change F.val ^ 2 = seriesToCp (W / Units.map MvPowerSeries.C.toMonoidHom e).val
  change F.val ^ 2 = seriesToCp (W.val * (Units.map MvPowerSeries.C.toMonoidHom e⁻¹).val)
  rw [map_mul, hW]
  change _ = _ * (MvPowerSeries.map (valRingCp p).subtype) (MvPowerSeries.C (e⁻¹).val)
  rw [map_C, ← ha]
  change _ = MvPowerSeries.C a.val * F.val ^ 2 * MvPowerSeries.C (a⁻¹).val
  rw [mul_right_comm, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]

private theorem alongLine_rescale (a v : X → ℂ) (F : MvPowerSeries X ℂ) :
    alongLine v (rescale a F) = alongLine (a * v) F := by
  have ha : HasSubst (a • (MvPowerSeries.X : X → MvPowerSeries X ℂ)) :=
    hasSubst_of_constantCoeff_zero (by simp)
  have hv : HasSubst (fun i : X ↦ linearSeries fun _ : Unit ↦ v i) :=
    hasSubst_of_constantCoeff_zero (by simp [linearSeries])
  rw [alongLine_eq_subst, alongLine_eq_subst, rescale_eq_subst, subst_comp_subst_apply ha hv]
  congr 1
  funext i
  change (a i • (MvPowerSeries.X i : MvPowerSeries X ℂ)).subst (fun j ↦ linearSeries fun _ : Unit ↦ v j) = _
  rw [← coe_substAlgHom hv, map_smul, substAlgHom_apply, subst_X hv]
  ext n
  simp only [linearSeries, Pi.mul_apply, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Taylor comparison for any global frame of `symmetryLine M = [-1]^* L ⊗ L⁻¹` on a single chart `i`. -/
theorem SignedCharts.symmetryFrame_taylor
    {f} (hf : (symmetryLine M).IsFrame f) (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries X ℂ)) ⟶ M.group.left)
    (hq : ReadsMarkedGerms (fun w ↦ C.point (A w)) 1 q)
    (hqj : LandsIn q ((symmetryLine M).opens (i, i))) :
    f (i, i) _ q = MvPowerSeries.C (f (i, i) _ (C.point 0)) *
      (u / Units.map (rescale (fun _ : X ↦ (-1 : ℂ))).toMonoidHom u).val := by
  have hneg_pt (w : V₁) : C.point w ≫ (-𝟙 M.group).left = C.point (-w) := by
    have hcomp : C.expMap w ≫ (-𝟙 M.group) = -C.expMap w := by
      apply eq_neg_of_add_eq_zero_left
      calc C.expMap w ≫ (-𝟙 M.group) + C.expMap w
          = C.expMap w ≫ (-𝟙 M.group) + C.expMap w ≫ 𝟙 M.group := by rw [Category.comp_id]
        _ = C.expMap w ≫ (-𝟙 M.group + 𝟙 M.group) := (comp_add _ _ _).symm
        _ = 0 := by rw [neg_add_cancel, comp_zero]
    change (C.expMap w ≫ (-𝟙 M.group)).left = (C.expMap (-w)).left
    rw [hcomp, map_neg]
  have hz : LandsIn (C.point 0) ((symmetryLine M).opens (i, i)) := by
    simp only [symmetryLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
      New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hneg_pt, neg_zero]
    exact ⟨hi, hi⟩
  let d := f (i, i) _ (C.point 0)
  have hd : d ≠ 0 := (hf.2 (i, i) _ _ hz).ne_zero
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change alongLine v (f (i, i) _ q) = alongLine v (MvPowerSeries.C d * _)
  rw [hq _ (hf.1.1 (i, i)) (by simpa only [map_zero] using hz) hqj, map_mul]
  have hdc : alongLine v (MvPowerSeries.C d) = PowerSeries.C d := by
    simp [alongLine, rescale_eq_subst, subst_C]; rfl
  let L := Units.map (alongLine v).toMonoidHom
  have hT1 : TaylorUnit (L u) (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i) := by
    refine ⟨((C.analytic 0 i hi).comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)).div_const,
      ?_, hu v⟩
    simp [C.nonzero 0 i hi]
  have hT2 : TaylorUnit (L (Units.map (rescale (fun _ : X ↦ (-1 : ℂ))).toMonoidHom u))
      (fun c : ℂ ↦ C.basis (-(c • A v)) i / C.basis 0 i) := by
    have hsmul (c : ℂ) : c • A ((fun _ : X ↦ (-1 : ℂ)) * v) = -(c • A v) := by
      have hneg : (fun _ : X ↦ (-1 : ℂ)) * v = -v := by ext x; simp
      rw [hneg, map_neg, smul_neg]
    refine ⟨((C.analytic 0 i hi).comp_of_eq (analyticAt_id.smul analyticAt_const).neg (by simp)).div_const,
      ?_, ?_⟩
    · simp [C.nonzero 0 i hi]
    · change alongLine v (rescale (fun _ : X ↦ (-1 : ℂ)) u.val) = _
      rw [alongLine_rescale, hu]
      simp_rw [hsmul]
  have hT := hT1.div hT2
  have hT_eq : alongLine v (u / Units.map (rescale (fun _ : X ↦ (-1 : ℂ))).toMonoidHom u).val =
      taylorAtZero (fun c : ℂ ↦ (C.basis (c • A v) i / C.basis 0 i) / (C.basis (-(c • A v)) i / C.basis 0 i)) := by
    have h1 : (L (u / Units.map (rescale (fun _ : X ↦ (-1 : ℂ))).toMonoidHom u)).val =
        (L u / L (Units.map (rescale (fun _ : X ↦ (-1 : ℂ))).toMonoidHom u)).val :=
      congrArg Units.val (map_div L _ _)
    exact h1.trans hT.reads
  rw [hdc, ← taylorAtZero_const, hT_eq, ← taylorAtZero_mul analyticAt_const hT.analytic]
  let W : ℂ → V₁ := fun c ↦ c • A v
  have hW : AnalyticAt ℂ W 0 := analyticAt_id.smul analyticAt_const
  have hzW : LandsIn (C.point (W 0)) ((symmetryLine M).opens (i, i)) := by simpa [W] using hz
  have near := (((C.holomorphic (W 0)).comp hW) (hf.1.1 (i, i)) hzW).1
  apply taylorAtZero_eq_of_germ
  filter_upwards [near] with c hc
  rw [one_mul, map_smul]
  have h := (div_eq_iff hd).mp (C.symmetryFrame_ratio hf i hi (c • A v) hc)
  rw [h, mul_comm _ d]

/-- Taylor comparison for any global frame of `rosatiDiagLine M α` on a single chart `i`. -/
theorem SignedCharts.rosatiDiagFrame_taylor [ModuleObj (𝓞 E) M.group]
    (hcm : ∀ (a : 𝓞 E) z, C.expMap (cmDiag (a : E) z) = a • C.expMap z) (α : 𝓞 E)
    {f} (hf : (rosatiDiagLine (E := E) M α).IsFrame f) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (InfinitePlace E → ℂ) →ₗ[ℂ] V₁)
    (hA_cm : ∀ (a : E) (v : InfinitePlace E → ℂ), cmDiag a (A v) = A (fun τ ↦ Φ τ a * v τ))
    (u : (MvPowerSeries (InfinitePlace E) ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (InfinitePlace E) ℂ)) ⟶ M.group.left)
    (hq : ReadsMarkedGerms (fun w ↦ C.point (A w)) 1 q)
    (hqj : LandsIn q ((rosatiDiagLine (E := E) M α).opens ((i, (i, i)), (i, (i, i))))) :
    let u_of (a : 𝓞 E) := Units.map (rescale (fun τ : InfinitePlace E ↦ Φ τ (a : E))).toMonoidHom u
    let j₀ := ((i, (i, i)), (i, (i, i)))
    f j₀ _ q = MvPowerSeries.C (f j₀ _ (C.point 0)) *
      ((u_of (1 + star α * α) / (u * u_of (star α * α))) /
        (u_of (2 * α) / (u_of α * u_of α))).val := by
  have hpt (a : 𝓞 E) (w : V₁) : C.point w ≫ (a • 𝟙 M.group).left = C.point (cmDiag (a : E) w) := by
    change (C.expMap w ≫ (a • 𝟙 M.group)).left = (C.expMap (cmDiag (a : E) w)).left
    rw [ModuleObj.comp_smul, Category.comp_id, hcm]
  let j₀ := ((i, (i, i)), (i, (i, i)))
  have hz : LandsIn (C.point 0) ((rosatiDiagLine (E := E) M α).opens j₀) := by
    simp only [rosatiDiagLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
      New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hpt, map_zero, j₀]
    exact ⟨⟨hi, hi, hi⟩, ⟨hi, hi, hi⟩⟩
  let d := f j₀ _ (C.point 0)
  have hd : d ≠ 0 := (hf.2 j₀ _ _ hz).ne_zero
  apply mvPowerSeries_eq_of_forall_line
  intro v
  change alongLine v (f j₀ _ q) = alongLine v (MvPowerSeries.C d * _)
  rw [hq _ (hf.1.1 j₀) (by simpa only [map_zero] using hz) hqj, map_mul]
  have hdc : alongLine v (MvPowerSeries.C d) = PowerSeries.C d := by
    simp [alongLine, rescale_eq_subst, subst_C]; rfl
  let L := Units.map (alongLine v).toMonoidHom
  let u_of (a : 𝓞 E) := Units.map (rescale (fun τ : InfinitePlace E ↦ Φ τ (a : E))).toMonoidHom u
  have hTa (a : 𝓞 E) : TaylorUnit (L (u_of a))
      (fun c : ℂ ↦ C.basis (cmDiag (a : E) (c • A v)) i / C.basis 0 i) := by
    have hsmul (c : ℂ) : c • A ((fun τ ↦ Φ τ (a : E)) * v) = cmDiag (a : E) (c • A v) := by
      rw [map_smul, hA_cm]; rfl
    have hcm_an : AnalyticAt ℂ (fun c : ℂ ↦ cmDiag (a : E) (c • A v)) 0 :=
      AnalyticAt.comp (f := fun c : ℂ ↦ c • A v) (g := cmDiag (a : E))
        ((cmDiag (a : E)).analyticAt (x := (0 : ℂ) • A v)) (analyticAt_id.smul analyticAt_const)
    refine ⟨((C.analytic 0 i hi).comp_of_eq hcm_an (by simp)).div_const, ?_, ?_⟩
    · simp [C.nonzero 0 i hi]
    · change alongLine v (rescale (fun τ ↦ Φ τ (a : E)) u.val) = _
      rw [alongLine_rescale, hu]
      simp_rw [hsmul]
  have hT1 : TaylorUnit (L u) (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i) := by
    refine ⟨((C.analytic 0 i hi).comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp)).div_const,
      ?_, hu v⟩
    simp [C.nonzero 0 i hi]
  have hT := ((hTa (1 + star α * α)).div (hT1.mul (hTa (star α * α)))).div
    ((hTa (2 * α)).div ((hTa α).mul (hTa α)))
  have hT_eq : alongLine v ((u_of (1 + star α * α) / (u * u_of (star α * α))) /
      (u_of (2 * α) / (u_of α * u_of α))).val =
      taylorAtZero (fun c : ℂ ↦
        ((C.basis (cmDiag ((1 + star α * α : 𝓞 E) : E) (c • A v)) i / C.basis 0 i) /
          ((C.basis (c • A v) i / C.basis 0 i) *
            (C.basis (cmDiag ((star α * α : 𝓞 E) : E) (c • A v)) i / C.basis 0 i))) /
        ((C.basis (cmDiag ((2 * α : 𝓞 E) : E) (c • A v)) i / C.basis 0 i) /
          ((C.basis (cmDiag (α : E) (c • A v)) i / C.basis 0 i) *
            (C.basis (cmDiag (α : E) (c • A v)) i / C.basis 0 i)))) := by
    have h1 : (L ((u_of (1 + star α * α) / (u * u_of (star α * α))) /
        (u_of (2 * α) / (u_of α * u_of α)))).val =
        ((L (u_of (1 + star α * α)) / (L u * L (u_of (star α * α)))) /
          (L (u_of (2 * α)) / (L (u_of α) * L (u_of α)))).val :=
      congrArg Units.val (by simp only [map_div, map_mul])
    exact h1.trans hT.reads
  rw [hdc, ← taylorAtZero_const, hT_eq, ← taylorAtZero_mul analyticAt_const hT.analytic]
  let W : ℂ → V₁ := fun c ↦ c • A v
  have hW : AnalyticAt ℂ W 0 := analyticAt_id.smul analyticAt_const
  have hzW : LandsIn (C.point (W 0)) ((rosatiDiagLine (E := E) M α).opens j₀) := by simpa [W] using hz
  have near := (((C.holomorphic (W 0)).comp hW) (hf.1.1 j₀) hzW).1
  apply taylorAtZero_eq_of_germ
  filter_upwards [near] with c hc
  rw [one_mul, map_smul]
  have h := (div_eq_iff hd).mp (C.rosatiDiagFrame_ratio hcm α hf i hi (c • A v) hc)
  rw [h, mul_comm _ d]

/-- The full cube on the signed line gives its normalized ternary unit on the matched
Cartier chart in every residue characteristic. -/
theorem SignedCharts.hasIntegralCube_of_cubeLaw
    (hcube : M.line.picClass.CubeLaw)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i))
    (A : (X → ℂ) →ₗ[ℂ] V₁) (u : (MvPowerSeries X ℂ)ˣ)
    (hu : ∀ v, alongLine v u.val = taylorAtZero (fun c : ℂ ↦ C.basis (c • A v) i / C.basis 0 i))
    (q : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) ℂ)) ⟶ (T₃).left)
    (hq : ReadsMarkedGerms (C.cubePoint A) 1 q) (hqj : LandsIn q ((tripleLine M).opens (diagonalCubeIndex i)))
    (t : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × X) (valRingCp p))) ⟶ (T₃).left)
    (ht : LandsIn t ((tripleLine M).opens (diagonalCubeIndex i)))
    (hmatch : specMap (cubeLogPullback Z hZ) ≫ q = specMap seriesToCp ≫ t) :
    CubicalMultiplication.HasIntegralCube Z hZ (Units.map (MvPowerSeries.map ιₚ).toMonoidHom u) := by
  let j := diagonalCubeIndex i
  obtain ⟨f,hf,hsq⟩ := M.exists_cubeFrame_with_square (proj₃ M 0) (proj₃ M 1) (proj₃ M 2) hcube
  let squared : _ → PointFn (T₃).left := fun (j : (Fin 2 → ((M.chart × M.chart) × M.chart) × M.chart) × (Fin 2 → ((M.chart × M.chart) × M.chart) × M.chart)) R t ↦ ∏ a : Fin 2, f (j.1 a,j.2 a) R t
  let g := squared j
  let d : ℂ := g _ (C.lift₃ 0).left
  let b := Units.map (MvPowerSeries.map (σ := X) ιₚ).toMonoidHom u
  let F := CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z hZ b)
  have hc : constantCoeff u.val = 1 := by
    have he := congrArg PowerSeries.constantCoeff (hu 0)
    simp [alongLine, C.nonzero 0 i hi] at he
    exact (constantCoeff_C _).symm.trans he
  have h₀ : constantCoeff b.val = 1 := by
    change constantCoeff ((MvPowerSeries.map ιₚ) u.val) = 1
    rw [constantCoeff_map, hc, map_one]
  have htay := C.squaredCubeFrame_taylor (f := squared) hsq i hi A u hu q hq hqj
  have hreg := hsq.1.1 j
  let W := (hf.2 (j.1 0,j.2 0) _ t (landsIn_inf.mpr ⟨(landsIn_iInf _).mp (landsIn_inf.mp ht).1 0, (landsIn_iInf _).mp (landsIn_inf.mp ht).2 0⟩)).unit
  have hW : (seriesToCp W.val)^2 = MvPowerSeries.C (ιₚ d) * F.val ^ 2 := by
    calc
      (seriesToCp W.val)^2 = seriesToCp (g _ t) := by
        change (seriesToCp (f (j.1 0,j.2 0) _ t)) ^ 2 = seriesToCp (∏ a : Fin 2, f (j.1 a,j.2 a) _ t)
        simp [j, diagonalCubeIndex]
      _ = g _ (specMap seriesToCp ≫ t) := (hreg (CommRingCat.ofHom seriesToCp) t ht).symm
      _ = g _ (specMap (cubeLogPullback Z hZ) ≫ q) := congrArg (g _) hmatch.symm
      _ = cubeLogPullback Z hZ (g _ q) := hreg (CommRingCat.ofHom _) q hqj
      _ = _ := by
        change cubeLogPullback Z hZ (squared j _ q) = _
        rw [htay, map_mul, cubeLogPullback_C]
        congr 1
        exact congrArg Units.val ((map_pow (Units.map (cubeLogPullback Z hZ).toMonoidHom) (lieCube u) 2).trans
          (congrArg (·^2) (cubeLogPullback_lieCube Z hZ u)))
  have hF : constantCoeff F.val = 1 := CubicalMultiplication.ternaryQuotient_origin Z hZ b h₀
  let w := Units.map seriesToCp.toMonoidHom W
  let v := w / F
  have square : v.val ^ 2 = MvPowerSeries.C (ιₚ d) := by
    apply (F ^ 2).isUnit.mul_left_inj.mp
    change v.val ^ 2 * F.val ^ 2 = _
    rw [← mul_pow, ← Units.val_mul, div_mul_cancel]
    exact hW
  have value : v.val = MvPowerSeries.C (constantCoeff v.val) := by
    have a : constantCoeff v.val ^ 2 = ιₚ d := by simpa using congrArg constantCoeff square
    have eq : v.val ^ 2 = (MvPowerSeries.C (constantCoeff v.val)) ^ 2 := by rw [← map_pow, a, square]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
    · exact h
    · have hneg : constantCoeff v.val = -constantCoeff v.val := by simpa using congrArg constantCoeff h
      exact h.trans (by rw [← map_neg, ← hneg])
  let e := Units.map constantCoeff.toMonoidHom W
  let pc := Units.map (MvPowerSeries.C (σ := Fin 3 × X)).toMonoidHom e
  refine ⟨W / pc, ?_⟩
  rw [map_div, div_eq_iff_eq_mul]
  change w = F * Units.map seriesToCp.toMonoidHom pc
  have hcF : Units.map constantCoeff.toMonoidHom F = 1 := Units.ext hF
  have hcc : constantCoeff v.val = (valRingCp p).subtype e.val := by
    change (Units.map constantCoeff.toMonoidHom (w / F)).val = _
    rw [map_div, hcF, div_one]
    exact constantCoeff_map ..
  have v_eq : v = Units.map seriesToCp.toMonoidHom pc := by
    apply Units.ext
    rw [value, hcc]
    exact (MvPowerSeries.map_C ..).symm
  rw [← v_eq, mul_comm, div_mul_cancel]

end ERH.VacuumDescent.CubicalFibreModel

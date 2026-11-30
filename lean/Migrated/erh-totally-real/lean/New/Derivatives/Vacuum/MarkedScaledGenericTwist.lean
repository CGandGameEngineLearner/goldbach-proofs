import Lib.CM.Colmez.BaseChangeLieLattice
import Lib.CM.Colmez.ChartLinear
import Lib.CM.Colmez.GenericFibreHeight
import Lib.CM.Colmez.TangentMap
import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.IntegralCMStageCyclicLie
import New.Derivatives.Vacuum.MarkedPolarizedGenericTwist
import New.Derivatives.Vacuum.MarkedScaledEndpoint
import New.Derivatives.Vacuum.TateReciprocityWeilData

/-!
# Dual-Chart-Free `ScaledReciprocity`: Unconditional Local Cyclicity, `bottomCMVariety` Height, and Generic-Fibre / Integral Polarized CM Twists

Combines `erh-23`'s dual-chart-free `MarkedScaledReciprocity`, `carbon-22`'s `MarkedThetaPowersCube`,
`erh-15`/`carbon-4`'s `IntegralCMStageCyclicLie`, `carbon-27`'s unconditional
`BottomCMModel.bottomCMVariety`, `carbon-5`'s `MarkedScaleEquivariance`, and `carbon-1`'s
`TateReciprocityWeilData` (§§9–12) to discharge the remaining open geometric hypotheses on
`ScaledReciprocity`:

1. **§1 (`exists_linearChart_of_gl`):**
   Transforms any generic-fibre `IsLieChart A (genericBase F) V z m` by an arbitrary `B : GL ι F`
   into `z' := linearChart hV w_sec z` with:
   * `IsLieChart A (genericBase F) V' z' (fun a ↦ B⁻¹.val * m a * B.val)`,
   * `lieLattice A z' = (lieLattice A z).map ((Matrix.toLin' B⁻¹.val).restrictScalars (𝓞 F))`, and
   * exact complex-fibre derivative `fderiv ℂ (ofSection (z' i) ∘ e) 0 v = (B⁻¹.val.map σ *ᵥ chartDeriv z σ e v) i`
     for every holomorphic additive `e : (ι → ℂ) →+ (Over.mk (Arakelov.complexBase σ) ⟶ A)` (ZERO immersion hyp).

2. **§2 (Unconditional `h_cyc` & `bottomCMVariety` stage height on `ScaledReciprocity`):**
   * `MarkedPrincipalCMStage.toIntegralCMStage`: packages any `(S, powers)` unconditionally into
     `IntegralCMStage P s K` via `MarkedThetaPowersCube.integralCubeLaw_of_markedThetaPowers`.
   * `scaledReciprocity_markedAxisLattice_cyclic`: proves **UNCONDITIONALLY** (ZERO `h_cyc_K`,
     ZERO `h_rows`, ZERO `dual`, ZERO `CubeLaw`!) that `markedAxisLattice R.extendsModel R.matrix
     (lieLattice S.principal.group w)` is locally cyclic over `𝓞 (P.E s) ⊗ 𝓞 R.field` modulo every
     maximal ideal `Q` of `𝓞 R.field`.
   * `scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive`: discharges
     `2 * coordinateLatticeDegree w + (2 / [R.field : ℚ]) * log |Nm(det R.matrix)| = stageDiscrCorrection P s`
     from marked-axis primitivity `h_eig` ALONE!
   * `faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety`: drops ALL 8
     host-variety binders `(A_F, κ, N_F, hN_F, hN_par, u₀, hu₀_smul, hu₀_L)` via unconditional
     `ERH.BottomCMModel.bottomCMVariety P`.

3. **§3 (Dual-Chart-Free `ScaledReciprocity` Polarized Generic-Fibre Twists & Integral Isogenies):**
   * `PolarizedReading.scaleRatio_of_nsmul_polar`: generalizes `PolarizedReading.scaleRatio` from
     `f^* L' = q • L` to `m • (f^* L') = (m * q) • L` for any `m ≠ 0` (e.g. `m = 2` for symmetric /
     Galois automorphisms).
   * `scaledReciprocity_hasAxisComparisons_of_genericFibre_cmTwist`: from ONE `q = 1` polarized
     `g`-twisted generic-fibre comparison `(X, p_X, q_X)` over `Spec L` (`L ≥ R.field`) and
     `h_eig₁, h_eig₂` on `markedAxisLattice`, directly proves `R.HasAxisComparisons i₁ i₂` (ZERO
     `dual`, ZERO `∀ emb`, ZERO `tangentMap`, ZERO `a`, ZERO `|Nm(a)|² = 1`!).
   * `exists_scaledReciprocity_polarizedHom_rows_of_integral_cmIsogeny` &
     `avg_log_scale_sub_of_scaledReciprocity_integral_cmIsogeny`: arbitrary-degree `q ≥ 1` integral
     polarized CM isogenies `f₀ : B_L ⟶ A_L` directly on `R : S.ScaledReciprocity w` (proving
     `a : 𝓞 L`, `(a : L) ≠ 0` automatically from `q ≠ 0` + `PolarizedReading.scaleRatio`).

4. **§4 (Ultimate Dual-Chart-Free, `h_cyc`-Free, `hostVariety`-Free Eventual-Stage Callers):**
   * `eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_primitive`
   * `eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_perm`
   * `eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_genericFibre_cmTwist`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix New New.Variety New.Arakelov
  New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open ERH.MarkedPolarizedGenericTwist ERH.TateReciprocity
open scoped Classical MonoidalCategory

namespace ERH.MarkedScaledGenericTwist

/-! ## §1. General `GL`-Linear Chart Transformation -/

section LinearChartGL

/-- Coordinates of an integral tangent vector in a `linearChart` are `W *ᵥ lieCoords A z y`. -/
lemma lieCoords_linearChart
    {F : Type} [Field F] [NumberField F]
    {A : Over (Spec (of (𝓞 F)))} [AddObj A]
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {V V' : A.left.Opens} (hV : V' ≤ V)
    {z : ι → Γ(A.left, V)} {w : ι' → ι → Γ(A.left, V')}
    (hc : ∀ i j, IsBaseConstant (w i j))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of F ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 F))⦄,
      Spec.map φ ≫ genericBase F = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    {W : Matrix ι' ι F}
    (hW : ∀ i j, PointFn.ofSection (w i j) (of F) (0 : Over.mk (genericBase F) ⟶ A).left = W i j)
    {y : Over.mk (intDualBase F) ⟶ A} (hy : IsIntegralTangent A y) :
    lieCoords A (linearChart hV w z) y = W *ᵥ lieCoords A z y := by
  funext i
  unfold lieCoords
  rw [tangentCoords_linearChart hV hc h0 (inlHom_comp_genericBase F)
    hy.isInfinitesimal_genericTangent i, TrivSqZeroExt.snd_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hW i j]
  change (TrivSqZeroExt.inl (W i j) * tangentCoords z (genericTangent A y) j).snd =
    W i j * (tangentCoords z (genericTangent A y) j).snd
  simp [TrivSqZeroExt.snd_mul]

/-- The Lie lattice of a `linearChart` is the image of `lieLattice A z` under `W`. -/
lemma lieLattice_linearChart
    {F : Type} [Field F] [NumberField F]
    {A : Over (Spec (of (𝓞 F)))} [AddObj A]
    {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    {V V' : A.left.Opens} (hV : V' ≤ V)
    {z : ι → Γ(A.left, V)} {w : ι' → ι → Γ(A.left, V')}
    (hc : ∀ i j, IsBaseConstant (w i j))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of F ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 F))⦄,
      Spec.map φ ≫ genericBase F = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    {W : Matrix ι' ι F}
    (hW : ∀ i j, PointFn.ofSection (w i j) (of F) (0 : Over.mk (genericBase F) ⟶ A).left = W i j) :
    lieLattice A (linearChart hV w z) =
      (lieLattice A z).map ((Matrix.toLin' W).restrictScalars (𝓞 F)) := by
  unfold lieLattice
  rw [Submodule.map_span]
  congr 1
  ext c
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨lieCoords A z y, ⟨y, hy, rfl⟩, (lieCoords_linearChart hV hc h0 hW hy).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, lieCoords_linearChart hV hc h0 hW hy⟩

/-- **General `GL`-linear chart transformation over a number field `F`:**
Given any `hz : IsLieChart A (genericBase F) V z m` and any `B : GL ι F`, constructs `V' ≤ V`
and base-constant sections `w_sec` with value `B⁻¹` at the generic zero point so that
`z' := linearChart hV w_sec z` satisfies:
1. `IsLieChart A (genericBase F) V' z' (fun a ↦ B⁻¹.val * m a * B.val)`,
2. `lieLattice A z' = (lieLattice A z).map ((Matrix.toLin' B⁻¹.val).restrictScalars (𝓞 F))`, and
3. for EVERY `σ : F →+* ℂ`, EVERY holomorphic additive `e : (ι → ℂ) →+ (Over.mk (Arakelov.complexBase σ) ⟶ A)`,
   and EVERY `v : ι → ℂ`,
   `fderiv ℂ (fun x ↦ PointFn.ofSection (z' i) (of ℂ) (e x).left) 0 v = (B⁻¹.val.map σ *ᵥ chartDeriv z σ e v) i`. -/
theorem exists_linearChart_of_gl
    {F : Type} [Field F] [NumberField F]
    {A : Over (Spec (of (𝓞 F)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of F)}
    (hz : IsLieChart A (genericBase F) V z m)
    (B : GL ι F) :
    ∃ (V' : A.left.Opens) (hV : V' ≤ V) (w_sec : ι → ι → Γ(A.left, V')),
      let z' := linearChart hV w_sec z
      IsLieChart A (genericBase F) V' z' (fun a ↦ B⁻¹.val * m a * B.val) ∧
      (∀ {O' : Type} [Ring O'] [ModuleObj O' A] {m' : O' → Matrix ι ι (of F)},
        IsLieChart A (genericBase F) V z m' →
        IsLieChart A (genericBase F) V' z' (fun a ↦ B⁻¹.val * m' a * B.val)) ∧
      lieLattice A z' = (lieLattice A z).map ((Matrix.toLin' B⁻¹.val).restrictScalars (𝓞 F)) ∧
      (∀ (σ : F →+* ℂ) (e : (ι → ℂ) →+ (Over.mk (Arakelov.complexBase σ) ⟶ A)),
        HolomorphicAt (fun x ↦ (e x).left) 0 →
        ∀ (i : ι) (v : ι → ℂ),
          fderiv ℂ (fun x ↦ PointFn.ofSection (z' i) (of ℂ) (e x).left) 0 v =
            (B⁻¹.val.map σ *ᵥ chartDeriv z σ e v) i) ∧
      (∀ (σ : F →+* ℂ) (x : Spec (of ℂ) ⟶ A.left),
        x ≫ A.hom = Arakelov.complexBase σ → LandsIn x V →
        LandsIn x V' ∧ ∀ i,
          PointFn.ofSection (z' i) (of ℂ) x =
            ∑ j, σ (B⁻¹.val i j) * PointFn.ofSection (z j) (of ℂ) x) := by
  let W : Matrix ι ι F := B⁻¹.val
  let U : Matrix ι ι F := B.val
  have hWU : W * U = 1 := by simp [W, U]
  have hUW : U * W = 1 := by simp [W, U]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F))
    (Sum.elim (fun q : ι × ι ↦ W q.1 q.2) (fun q : ι × ι ↦ U q.1 q.2))
  let d : 𝓞 F := b
  have hd0 : algebraMap (𝓞 F) F d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)).2 (nonZeroDivisors.ne_zero b.2)
  choose a ha using fun (i j : ι) ↦ hb (Sum.inl (i, j))
  choose a' ha' using fun (j i : ι) ↦ hb (Sum.inr (j, i))
  have haW (i j : ι) : algebraMap (𝓞 F) F (a i j) = algebraMap (𝓞 F) F d * W i j := by
    rw [ha i j, Algebra.smul_def]; rfl
  have haU (j i : ι) : algebraMap (𝓞 F) F (a' j i) = algebraMap (𝓞 F) F d * U j i := by
    rw [ha' j i, Algebra.smul_def]; rfl
  have hprod (P Q : Matrix ι ι F) (hPQ : P * Q = 1) (p q : ι → ι → 𝓞 F)
      (hp : ∀ i j, algebraMap (𝓞 F) F (p i j) = algebraMap (𝓞 F) F d * P i j)
      (hq : ∀ i j, algebraMap (𝓞 F) F (q i j) = algebraMap (𝓞 F) F d * Q i j) (i i' : ι) :
      ∑ j, p i j * q j i' = if i = i' then d * d else 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 F) F
    have h3 := congrFun (congrFun hPQ i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at h3
    rw [map_sum]
    simp only [map_mul, hp, hq]
    have h4 : ∑ j, algebraMap (𝓞 F) F d * P i j * (algebraMap (𝓞 F) F d * Q j i') =
        algebraMap (𝓞 F) F d * algebraMap (𝓞 F) F d * ∑ j, P i j * Q j i' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h4, h3]
    by_cases h : i = i'
    · subst h; simp
    · simp [h]
  obtain ⟨V', hV, w_sec, w'_sec, hc, hland, hval, hp1, hp2⟩ := exists_matrix_sections V a a' d
    (hprod W U hWU a a' haW haU) (hprod U W hUW a' a haU haW)
  have h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of F ⟶ C⦄ ⦃t' : Spec C ⟶ Spec (of (𝓞 F))⦄,
      Spec.map φ ≫ genericBase F = t' → LandsIn (0 : Over.mk t' ⟶ A).left V' := by
    intro C φ t' ht'
    refine hland _ (ofHom (algebraMap (𝓞 F) F) ≫ φ) ?_ (hz.zero_landsIn ht') ?_
    · refine (Over.w (0 : Over.mk t' ⟶ A)).trans ?_
      rw [← ht', Spec.map_comp]; rfl
    · exact (isUnit_iff_ne_zero.2 hd0).map φ.hom
  have hW (i j : ι) :
      PointFn.ofSection (w_sec i j) (of F) (0 : Over.mk (genericBase F) ⟶ A).left = W i j := by
    have h0s := h0 (φ := 𝟙 (of F)) (by rw [Spec.map_id, Category.id_comp])
    have h3 := hval i j (0 : Over.mk (genericBase F) ⟶ A).left (ofHom (algebraMap (𝓞 F) F))
      (Over.w (0 : Over.mk (genericBase F) ⟶ A)) h0s
    change _ * algebraMap (𝓞 F) F d = algebraMap (𝓞 F) F (a i j) at h3
    rw [haW] at h3
    exact mul_right_cancel₀ hd0 (h3.trans (mul_comm _ _))
  have hz_any : ∀ {O' : Type} [Ring O'] [ModuleObj O' A] {m' : O' → Matrix ι ι (of F)},
      IsLieChart A (genericBase F) V z m' →
      IsLieChart A (genericBase F) V' (linearChart hV w_sec z) (fun a ↦ B⁻¹.val * m' a * B.val) := by
    intro O' _ _ m' hz'
    refine IsLieChart.linear hV hz' hc hp1 hp2 h0 fun a ↦ ?_
    have hWm : Matrix.of (fun i j ↦
        PointFn.ofSection (w_sec i j) (of F) (0 : Over.mk (genericBase F) ⟶ A).left) = W :=
      Matrix.ext hW
    rw [hWm]
    change (W * m' a * U) * W = W * m' a
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUW, Matrix.mul_one]
  have hz' : IsLieChart A (genericBase F) V' (linearChart hV w_sec z)
      (fun a ↦ B⁻¹.val * m a * B.val) := hz_any hz
  have hlat : lieLattice A (linearChart hV w_sec z) =
      (lieLattice A z).map ((Matrix.toLin' W).restrictScalars (𝓞 F)) :=
    lieLattice_linearChart hV hc h0 hW
  have hpt (σ : F →+* ℂ) (x : Spec (of ℂ) ⟶ A.left) (hx : x ≫ A.hom = Arakelov.complexBase σ)
      (hxV : LandsIn x V) :
      LandsIn x V' ∧ ∀ i,
        PointFn.ofSection (linearChart hV w_sec z i) (of ℂ) x =
          ∑ j, σ (W i j) * PointFn.ofSection (z j) (of ℂ) x := by
    let χ : of (𝓞 F) ⟶ of ℂ := ofHom (σ.comp (algebraMap (𝓞 F) F))
    have hdσ : σ (algebraMap (𝓞 F) F d) ≠ 0 := (map_ne_zero σ).2 hd0
    have hxV' : LandsIn x V' := hland x χ hx hxV (isUnit_iff_ne_zero.2 hdσ)
    refine ⟨hxV', fun i ↦ ?_⟩
    rw [ofSection_linearChart hV w_sec z i hxV']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval_ij := hval i j x χ hx hxV'
    change PointFn.ofSection (w_sec i j) (of ℂ) x * σ (algebraMap (𝓞 F) F d) =
      σ (algebraMap (𝓞 F) F (a i j)) at hval_ij
    rw [haW, map_mul] at hval_ij
    have hw_eq : PointFn.ofSection (w_sec i j) (of ℂ) x = σ (W i j) :=
      mul_right_cancel₀ hdσ (hval_ij.trans (mul_comm _ _))
    rw [hw_eq]
  refine ⟨V', hV, w_sec, hz', fun {O'} _ _ {m'} hz'' ↦ hz_any hz'', hlat, fun σ e he i v ↦ ?_, hpt⟩
  have h0V : LandsIn (e 0).left V := by
    have hzero : e 0 = 0 := map_zero e
    rw [hzero]
    exact hz.zero_landsIn (specMap_comp_genericBase σ)
  have hnhds : ∀ᶠ x in nhds (0 : ι → ℂ), LandsIn (e x).left V :=
    (he (PointFn.isRegularOn_ofSection (0 : Γ(A.left, V))) h0V).1
  have hev : (fun x ↦ PointFn.ofSection (linearChart hV w_sec z i) (of ℂ) (e x).left) =ᶠ[nhds 0]
      (fun x ↦ ∑ j, σ (W i j) * PointFn.ofSection (z j) (of ℂ) (e x).left) := by
    filter_upwards [hnhds] with x hx
    exact (hpt σ (e x).left (Over.w (e x)) hx).2 i
  have hdiff (j : ι) :
      DifferentiableAt ℂ (fun x ↦ PointFn.ofSection (z j) (of ℂ) (e x).left) 0 :=
    ((he (PointFn.isRegularOn_ofSection (z j)) h0V).2).differentiableAt
  have hsum_hasFDeriv :
      HasFDerivAt (fun x ↦ ∑ j, σ (W i j) * PointFn.ofSection (z j) (of ℂ) (e x).left)
        (∑ j, σ (W i j) • fderiv ℂ (fun x ↦ PointFn.ofSection (z j) (of ℂ) (e x).left) 0) 0 := by
    have h1 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset ι))
      (A := fun j x ↦ σ (W i j) * PointFn.ofSection (z j) (of ℂ) (e x).left)
      (A' := fun j ↦ σ (W i j) • fderiv ℂ (fun x ↦ PointFn.ofSection (z j) (of ℂ) (e x).left) 0)
      (fun j _ ↦ (hdiff j).hasFDerivAt.const_mul (σ (W i j)))
    exact h1
  rw [hev.fderiv_eq, hsum_hasFDeriv.fderiv]
  simp only [chartDeriv, Matrix.mulVec, dotProduct, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
  rfl

end LinearChartGL

/-! ## §2. Unconditional `IntegralCMStage` Local Cyclicity & `bottomCMVariety` Height on `ScaledReciprocity` -/

section UnconditionalScaledCyclicity

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Any `MarkedPrincipalCMStage P s K` equipped with `HasMarkedThetaPowers` is unconditionally an
`IntegralCMStage P s K` via `MarkedThetaPowersCube.integralCubeLaw_of_markedThetaPowers`. -/
def toIntegralCMStage
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    IntegralCMStage P s K :=
  ⟨S, S.principal.integralCubeLaw_of_markedThetaPowers P s S.uniformisation S.lattice powers⟩

/-- **Unconditional local cyclicity of `markedAxisLattice` on `ScaledReciprocity` (ZERO `h_cyc_K`,
ZERO `h_rows`, ZERO `dual`, ZERO `CubeLaw`!):**
Base-changes `S.toIntegralCMStage powers` to `R.field`, transforms `pullChart p_F w` by `R.matrix`
via `exists_linearChart_of_gl` into a diagonal eigen-chart whose Lie lattice equals
`markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w)`, and invokes
`IntegralCMStage.exists_generator_lieLattice`! -/
theorem scaledReciprocity_markedAxisLattice_cyclic
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (Q : Ideal (𝓞 R.field)) (hQ : Q.IsMaximal) :
    ∃ u ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w),
      markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ≤
        Submodule.span (𝓞 R.field)
          (Set.range fun a : 𝓞 (P.E s) ↦
            fun τ ↦ scaledReciprocity_cmEmbedding hw R τ a * u τ) ⊔
          Q • markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) := by
  let : NumberField R.field := R.numberField
  let : Algebra TM.K R.field := (IntermediateField.inclusion R.extendsModel).toAlgebra
  let inc : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let M : IntegralCMStage P s TM.K := toIntegralCMStage S powers
  obtain ⟨M_F, hbc_raw, -, -⟩ := M.exists_overfield_with_same_section_over R.extendsModel
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let : ModuleObj (𝓞 (P.E s)) M_F.principal.group := M_F.action
  obtain ⟨j_eq, π_raw, hπ_raw⟩ := hbc_raw
  have hbase : specMap (ringOfIntegersIncl j_eq) = intBase TM.K R.field := rfl
  let p_F : (Over.map (intBase TM.K R.field)).obj M_F.principal.group ⟶ S.principal.group :=
    Over.homMk π_raw.left (hbase ▸ Over.w π_raw)
  have hp_F : IsGroupBaseChange (R := 𝓞 (P.E s)) (intBase TM.K R.field) p_F := by
    have hπ_eq : π_raw.left = p_F.left := rfl
    cases hbase
    have : p_F = π_raw := Over.OverMorphism.ext rfl
    rwa [this]
  have hw_F : IsLieChart M_F.principal.group (genericBase R.field) (p_F.left ⁻¹ᵁ U)
      (pullChart p_F w) (fun a ↦ (m a).map (ofHom inc)) :=
    isLieChart_pullChart hp_F hw
  obtain ⟨V', hV', w_sec, hz_F_raw, -, hlat_F, -, -⟩ := exists_linearChart_of_gl hw_F R.matrix
  let emb := scaledReciprocity_cmEmbedding hw R
  have hm_diag (a : 𝓞 (P.E s)) :
      R.matrix⁻¹.val * (m a).map (ofHom inc) * R.matrix.val =
        Matrix.diagonal (fun τ ↦ (emb τ a : R.field)) := by
    ext i j
    have hact := S.scaledTangent_action hw R.native a (Pi.single j 1)
    have hL : (fun τ : P.Φ s ↦ Φ τ (a : P.E s) * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) τ) =
        Pi.single j (Φ j (a : P.E s)) := by
      ext τ; by_cases h : τ = j <;> simp [h]
    rw [hL] at hact
    have hmul := congrArg (R.matrix⁻¹.val.map R.field.val *ᵥ ·) hact
    have hBinv : R.matrix⁻¹.val.map R.field.val * R.matrix.val.map R.field.val = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec] at hmul
    have hm_eq : (m a).map TM.K.val = ((m a).map (ofHom inc)).map R.field.val := by
      ext r c; rfl
    rw [hm_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    have h_entry := congrFun hmul i
    have hRHS : ((R.matrix⁻¹.val * (m a).map (ofHom inc) * R.matrix.val).map R.field.val *ᵥ
        Pi.single j 1) i = R.field.val ((R.matrix⁻¹.val * (m a).map (ofHom inc) * R.matrix.val) i j) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hRHS] at h_entry
    change R.field.val _ = R.field.val _
    rw [← h_entry]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, Matrix.diagonal_apply_eq]
      rfl
    · simp [Pi.single_eq_of_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hlat_eq :
      lieLattice M_F.principal.group (linearChart hV' w_sec (pullChart p_F w)) =
        markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) := by
    rw [hlat_F, lieLattice_baseChange hp_F powers.relativeDimension hw]
    rfl
  have : Q.IsMaximal := hQ
  have hgen := M_F.exists_generator_lieLattice emb hz_F_raw hm_diag Q
  simpa only [hlat_eq] using hgen

/-- **Unconditional `(L1)+(L2)` finite-correction discharge on `ScaledReciprocity` (ZERO `h_cyc_K`,
ZERO `h_rows`, ZERO `dual`, ZERO `integ`, ZERO `CubeLaw`!):**
From marked-axis primitivity `h_eig` ALONE, proves `erh-23`'s exact finite-correction identity:
`2 * coordinateLatticeDegree w + (2 / [R.field : ℚ]) * Real.log |Nm(det R.matrix)| = stageDiscrCorrection P s`. -/
theorem scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (h_eig : ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    2 * ERH.MarkedCotangent.coordinateLatticeDegree (A := S.principal.group) w +
      (2 / (Module.finrank ℚ R.field : ℝ)) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  exact finiteCorrection_eq_stageDiscrCorrection_of_cyclic_markedAxisLattice P s R.extendsModel
    (scaledReciprocity_cmEmbedding hw R) (fun _ _ ↦ rfl) powers.relativeDimension hw R.matrix
    (S.scaledTangent_action hw R.native)
    (scaledReciprocity_markedAxisLattice_cyclic S powers hw R) h_eig

/-- **Host-variety-free stage Faltings height equality on `MarkedPrincipalCMStage`:**
Instantiates `TateReciprocity.faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety`
directly with the unconditional `ERH.BottomCMModel.bottomCMVariety P`, dropping all 8 host-variety
binders `(A_F, κ, N_F, hN_F, hN_par, u₀, hu₀_smul, hu₀_L)`! -/
theorem faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety
    {P : Parameters k} (M_bot : ERH.BottomCMModelFamily P)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (Arakelov.complexBase σ_bot)).obj (ERH.BottomCMModel.bottomCMVariety P) ⟶
      M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt
      (ERH.BottomCMModel.bottomCMVariety P) _ New.instModuleObjInt p_0)
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType := by
  obtain ⟨hN_F, hN_par, -, hu₀_smul, hu₀_L⟩ := ERH.BottomCMModel.bottomCMVariety_spec P
  exact faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety M_bot hN_F hN_par
    (ERH.BottomCMModel.bottomCMUniformisation P) hu₀_smul hu₀_L σ_bot hp_0 S powers

end UnconditionalScaledCyclicity

/-! ## §3. Dual-Chart-Free `ScaledReciprocity` Polarized Twists & Integral Isogenies -/

section ScaledPolarizedTwists

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

private lemma riemannForm_cancel_nsmul_of_thetaCoords
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Over (Spec (of ℂ))} [AddObj A] [AddObj B]
    {u : Uniformisation A (ι → ℂ)} {v : Uniformisation B (ι → ℂ)}
    {J : Type} {N : LineBundle B.left J}
    {H' : RealComplexForm (ι → ℂ)} {χ'₀ : (ι → ℂ) → ℂ} {θ'₀ : (ι → ℂ) → J → ℂ}
    (C'₀ : HasThetaCoords v.lattice (atGeneric (O := ℂ) v.expMap) N H' χ'₀ θ'₀)
    {f : A ⟶ B} [IsAdditive f] (Q : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (hexp : ∀ z : ι → ℂ, v.expMap (Q z) = u.expMap z ≫ f)
    (lat : ∀ l ∈ u.lattice, Q l ∈ v.lattice)
    (m d q : ℕ) (hm : m ≠ 0)
    {H : RealComplexForm (ι → ℂ)} {χ : (ι → ℂ) → ℂ} {θ : (ι → ℂ) → (Fin m → J) → ℂ}
    (C : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap)
      ((N.pow m).pull f.left) ((m * (d + 1) * q) • H) χ θ)
    (L_src L_dst : RealComplexForm (ι → ℂ))
    (hH' : H' = (d + 1) • L_dst) (hH : H = L_src)
    (x : ι → ℂ) :
    L_dst.riemannForm (Q x) (Q (Complex.I • x)) =
      (q : ℝ) * L_src.riemannForm x (Complex.I • x) := by
  subst hH' hH
  have forms := (((C'₀.pow m).pull Q (fun z ↦ congrArg Over.Hom.left (hexp z)) lat).riemannForm_eq_of_isFrame
    C (LineBundle.IsIsomorphic.refl _).choose_spec u.holomorphicAt u.atGeneric_add_of_mem).1
  have eqn := congrArg (fun B : LinearMap.BilinForm ℝ (ι → ℂ) ↦ B x (Complex.I • x)) forms
  change (m • (d + 1) • L_dst).riemannForm (Q x) (Q (Complex.I • x)) =
    ((m * (d + 1) * q) • H).riemannForm x (Complex.I • x) at eqn
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc] at eqn
  have hdm : (m : ℝ) * ((d + 1 : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
  exact mul_left_cancel₀ hdm (by simpa [mul_assoc] using eqn)

private theorem scaleRatio_of_nsmul_polar_core
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η η' : TM.K →+* ℂ} {Z Z' : Matrix (P.Φ s) (P.Φ s) ℂ} {t t' : P.Φ s → ℂ}
    (R : S.PolarizedReading (TM := TM) w η Z t)
    (R' : S.PolarizedReading (TM := TM) w η' Z' t')
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (f : (Over.pullback (CubicalFibreModel.complexBase η)).obj S.principal.group ⟶
      (Over.pullback (CubicalFibreModel.complexBase η')).obj S.principal.group)
    [IsAdditive f] (m q : ℕ) (hm : m ≠ 0)
    (polar : m • Pic.pull f.left (S.principal.line.pull
        ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η')).counit.app S.principal.group).left).picClass =
      (m * q) • (S.principal.line.pull
        ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left).picClass)
    (i j : P.Φ s) (a : ℂ) (axis : R.tangentMap R' f (Pi.single i 1) = Pi.single j a) :
    ‖a‖ ^ 2 * ‖t' j‖ ^ 2 = q * ‖t i‖ ^ 2 := by
  let u := R.periods.uniformisation
  let v := R'.periods.uniformisation
  let Q := R.tangentMap R' f
  have lat (l : P.Φ s → ℂ) (hl : l ∈ u.lattice) : Q l ∈ v.lattice := by
    apply (v.eq_zero_iff _).mpr
    rw [R.exp_tangentMap R' f, (u.eq_zero_iff _).mp hl, AddMonObj.zero_comp]
  obtain ⟨d, J, N, cls, gen⟩ := powers.conjugateGeneratedPower S.parallelogram η'
  obtain ⟨χ'₀, θ'₀, ⟨C'₀⟩⟩ := R'.weil.thetaCoords_lieForm R'.calibrated gen cls
  have gen_m : (N.pow m).IsLinearSystem := (C'₀.pow m).isLinearSystem
  have pulled : ((N.pow m).pull f.left).picClass = (m * (d + 1) * q) •
      (S.principal.line.pull ((Over.mapPullbackAdj (CubicalFibreModel.complexBase η)).counit.app S.principal.group).left).picClass := by
    rw [← Pic.pull_picClass, LineBundle.picClass_pow, cls, map_nsmul, map_nsmul,
      smul_comm m (d + 1), polar, smul_smul, Nat.mul_comm (d + 1) (m * q)]
    rw [Nat.mul_assoc, Nat.mul_comm q (d + 1), ← Nat.mul_assoc]
  obtain ⟨χ, θ, ⟨C⟩⟩ := R.weil.thetaCoords_lieForm R.calibrated (gen_m.pull f.left) pulled
  have h := riemannForm_cancel_nsmul_of_thetaCoords C'₀ Q (R.exp_tangentMap R' f) lat m d q hm C
    R.weil.lieForm R'.weil.lieForm rfl rfl (Pi.single i 1)
  rw [map_smul, show Q (Pi.single i 1) = Pi.single j a from axis] at h
  have comp := congrArg (Real.pi * ·) h
  rw [R'.weil.lieForm_axis, mul_left_comm] at comp
  change _ = q * (Real.pi * R.weil.lieForm.riemannForm (Pi.single i 1) (Complex.I • Pi.single i 1)) at comp
  rw [R.weil.lieForm_axis, R.scale_eq, R'.scale_eq] at comp
  rw [norm_one, one_pow, one_mul] at comp
  exact comp

/-- Generalization of `PolarizedReading.scaleRatio` from `f^* L' = q • L` to any nonzero multiple
`m • f^* L' = (m * q) • L` (e.g. `m = 2` for symmetric/Galois automorphisms). -/
theorem scaleRatio_of_nsmul_polar
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {η η' : TM.K →+* ℂ} {Z Z' : Matrix (P.Φ s) (P.Φ s) ℂ} {t t' : P.Φ s → ℂ}
    (R : S.PolarizedReading (TM := TM) w η Z t)
    (R' : S.PolarizedReading (TM := TM) w η' Z' t')
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
      (Over.pullback (Arakelov.complexBase η')).obj S.principal.group)
    [IsAdditive f] (m q : ℕ) (hm : m ≠ 0)
    (polar : m • Pic.pull f.left (S.principal.line.pull
        ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
      (m * q) • (S.principal.line.pull
        ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass)
    (i j : P.Φ s) (a : ℂ) (axis : R.tangentMap R' f (Pi.single i 1) = Pi.single j a) :
    ‖a‖ ^ 2 * ‖t' j‖ ^ 2 = q * ‖t i‖ ^ 2 :=
  scaleRatio_of_nsmul_polar_core R R' powers f m q hm polar i j a axis

/-- Helper: lifts `h_eig` from `markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w)`
over `R.field` to `lieLattice A_L z_L` over `L ≥ R.field` where `z_L = linearChart ... R.matrix⁻¹ (pullChart p_ext w)`. -/
private theorem primitive_eigenline_scaled_baseChange
    {K F L : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] [NumberField L]
    (leKF : K ≤ F) (leFL : F ≤ L)
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {A_L : Over (Spec (of (𝓞 L)))} [AddObj A_L]
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O A_L]
    {p_ext : (Over.map (letI := (IntermediateField.inclusion (leKF.trans leFL)).toAlgebra;
      intBase K L)).obj A_L ⟶ A}
    (hp_ext : letI := (IntermediateField.inclusion (leKF.trans leFL)).toAlgebra
      IsGroupBaseChange (intBase K L) (R := O) p_ext)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : A.left.Opens} {w : ι → Γ(A.left, U)} {m : O → Matrix ι ι (of K)}
    (hw : IsLieChart A (genericBase K) U w m)
    (B : GL ι F)
    {V' : A_L.left.Opens} {z_L : ι → Γ(A_L.left, V')}
    (hlat_L : letI := (IntermediateField.inclusion leFL).toAlgebra
      lieLattice A_L z_L =
        (lieLattice A_L (pullChart p_ext w)).map
          ((Matrix.toLin' (B⁻¹.val.map (IntermediateField.inclusion leFL).toRingHom)).restrictScalars (𝓞 L)))
    (i : ι)
    (h_eig : ∀ y : F,
      Pi.single i y ∈ markedAxisLattice leKF B (lieLattice A w) ↔
        y ∈ (algebraMap (𝓞 F) F).range)
    (c : L) :
    c • Pi.single i (1 : L) ∈ lieLattice A_L z_L ↔ IsIntegral ℤ c := by
  let : Algebra K L := (IntermediateField.inclusion (leKF.trans leFL)).toAlgebra
  let : Algebra K F := (IntermediateField.inclusion leKF).toAlgebra
  let : Algebra F L := (IntermediateField.inclusion leFL).toAlgebra
  have hKL_eq : (IntermediateField.inclusion (leKF.trans leFL)).toRingHom =
      (IntermediateField.inclusion leFL).toRingHom.comp (IntermediateField.inclusion leKF).toRingHom :=
    rfl
  let B_L : GL ι L := Units.map (IntermediateField.inclusion leFL).toRingHom.mapMatrix.toMonoidHom B
  -- Step 1: Identify `lieLattice A_L z_L` with `extLattice (coordMap F L ι) (markedAxisLattice leKF B (lieLattice A w))`.
  have hlat_ext : lieLattice A_L z_L =
      extLattice (K' := L) (coordMap F L ι) (markedAxisLattice leKF B (lieLattice A w)) := by
    rw [hlat_L, lieLattice_baseChange hp_ext hsm hw]
    unfold extLattice markedAxisLattice
    rw [Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨B⁻¹.val *ᵥ (coordMap K F ι v), ?_, ?_⟩
      · exact ⟨coordMap K F ι v, Submodule.subset_span ⟨v, hv, rfl⟩, rfl⟩
      · funext r
        change algebraMap F L (∑ i, B⁻¹.val r i * algebraMap K F (v i)) =
          ∑ i, (IntermediateField.inclusion leFL).toRingHom (B⁻¹.val r i) * algebraMap K L (v i)
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        rfl
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy' : ∀ y ∈ Submodule.span (𝓞 F) (coordMap K F ι '' (lieLattice A w : Set (ι → K))),
          coordMap F L ι (B⁻¹.val *ᵥ y) ∈
            Submodule.span (𝓞 L)
              (((Matrix.toLin' (B⁻¹.val.map (IntermediateField.inclusion leFL).toRingHom)).restrictScalars (𝓞 L)) ''
                ((fun c : ι → K ↦ algebraMap K L ∘ c) '' (lieLattice A w : Set (ι → K)))) := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨v, hv, rfl⟩
          refine Submodule.subset_span ⟨algebraMap K L ∘ v, ⟨v, hv, rfl⟩, ?_⟩
          funext r
          change ∑ i, (IntermediateField.inclusion leFL).toRingHom (B⁻¹.val r i) * algebraMap K L (v i) =
            algebraMap F L (∑ i, B⁻¹.val r i * algebraMap K F (v i))
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul]
          rfl
        · simp only [Matrix.mulVec_zero]
          change (0 : ι → L) ∈ _
          exact Submodule.zero_mem _
        · intro x₁ x₂ _ _ hx₁ hx₂
          rw [Matrix.mulVec_add]
          have hadd : coordMap F L ι (B⁻¹.val *ᵥ x₁ + B⁻¹.val *ᵥ x₂) =
              coordMap F L ι (B⁻¹.val *ᵥ x₁) + coordMap F L ι (B⁻¹.val *ᵥ x₂) := by
            funext r; exact map_add (algebraMap F L) _ _
          rw [hadd]
          exact Submodule.add_mem _ hx₁ hx₂
        · intro r x _ hx
          have hsmul : coordMap F L ι (B⁻¹.val *ᵥ (r • x)) =
              (ringOfIntegersMap (IntermediateField.inclusion leFL).toRingHom r) •
                coordMap F L ι (B⁻¹.val *ᵥ x) := by
            funext j
            change algebraMap F L ((B⁻¹.val *ᵥ (r • x)) j) =
              (algebraMap F L (r : F)) * algebraMap F L ((B⁻¹.val *ᵥ x) j)
            rw [← map_mul]
            congr 1
            have : B⁻¹.val *ᵥ (r • x) = (r : F) • (B⁻¹.val *ᵥ x) := by
              change B⁻¹.val *ᵥ ((r : F) • x) = _
              exact Matrix.mulVec_smul _ _ _
            rw [this, Pi.smul_apply, smul_eq_mul]
          rw [hsmul]
          exact Submodule.smul_mem _ _ hx
      exact hy' y hy
  -- Step 2: Apply `single_mem_extLattice_iff` (via `coordMap` scalar extension on a Dedekind domain).
  have hsingle : c • Pi.single i (1 : L) = Pi.single (M := fun _ : ι ↦ L) i c := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  rw [hsingle, hlat_ext]
  -- Let `E := markedAxisLattice leKF B (lieLattice A w)`. We show `Pi.single i c ∈ extLattice E ↔ IsIntegral ℤ c`.
  let E : Submodule (𝓞 F) (ι → F) := markedAxisLattice leKF B (lieLattice A w)
  have hE_single : ∀ y : F, Pi.single i y ∈ E ↔ y ∈ (algebraMap (𝓞 F) F).range := h_eig
  constructor
  · intro hc
    have : Module.Projective (𝓞 F) (𝓞 L) := New.Arakelov.projective_ringOfIntegers F L
    obtain ⟨d, hd0, hd⟩ := New.exists_denominator_of_fg E
      (markedAxisLattice_fg leKF B (lieLattice_fg hsm hw))
    have hmem : c ∈ Submodule.span (𝓞 L) (algebraMap F L '' {y : F | Pi.single i y ∈ E}) :=
      New.mem_span_of_single_mem_span RingOfIntegers.coe_injective E hd0 hd hc
    have hset : {y : F | Pi.single i y ∈ E} = (algebraMap (𝓞 F) F).range := Set.ext hE_single
    rw [hset] at hmem
    refine Submodule.span_induction (p := fun x _ ↦ IsIntegral ℤ x) ?_ isIntegral_zero
      (fun _ _ _ _ hx hy ↦ hx.add hy) (fun r x _ hx ↦ r.2.mul hx) hmem
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact IsIntegral.map (IntermediateField.inclusion leFL) y.2
  · intro hc
    have h1 : (Pi.single i (1 : F) : ι → F) ∈ E := (hE_single 1).2 ⟨1, map_one _⟩
    let cO : 𝓞 L := ⟨c, hc⟩
    have hmem : cO • coordMap F L ι (Pi.single i (1 : F)) ∈
        extLattice (K' := L) (coordMap F L ι) E :=
      Submodule.smul_mem _ cO (Submodule.subset_span ⟨Pi.single i 1, h1, rfl⟩)
    have heq : cO • coordMap F L ι (Pi.single i (1 : F)) = Pi.single i c := by
      funext j
      by_cases hji : j = i
      · subst hji
        change (cO : L) * algebraMap F L ((Pi.single j (1 : F) : ι → F) j) = (Pi.single j c : ι → L) j
        simp [cO]
        rfl
      · simp [coordMap, Pi.single_eq_of_ne hji]
    rwa [heq] at hmem

/-- **Dual-chart-free generic-fibre `m_pol`-polarized CM-twist rows on `ScaledReciprocity`:**
From ANY algebraic Lie chart `w` over `TM.K`, `R : S.ScaledReciprocity w`, and ONE single
`m_pol`-polarized `g`-twisted generic-fibre comparison `(X, p_X, q_X)` over a number field
`L ≥ R.field`, constructs `a ∈ L` (`a ≠ 0`, `|Nm_{L/ℚ}(a)|² = 1`) and, for every `emb : L →ₐ[ℚ] ℂ`,
an additive isomorphism `f : M_η ⟶ M_{η'}` preserving `m_pol • L.picClass` whose tangent satisfies
`(R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i₁ 1) = Pi.single i₂ (emb a)`. -/
theorem exists_scaledReciprocity_nsmul_polarizedHom_rows_of_genericFibre_cmTwist
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    [UniversallyClosed A_L.hom] [UniversallyClosed B_L.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hsmB : SmoothOfRelativeDimension d B_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    {X : Over (Spec (of L))} [AddObj X] [ModuleObj (𝓞 (P.E s)) X]
    {p_X : (Over.map (genericBase L)).obj X ⟶ B_L}
    {q_X : (Over.map (genericBase L)).obj X ⟶ A_L}
    (hp_X : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X)
    (hq_X : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q_X)
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion (R.extendsModel.trans le)).toRingHom)))
    (m_pol : ℕ)
    (hpol : m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      m_pol • (S.principal.line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : R.field,
      Pi.single i₁ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_eig₂ : ∀ y : R.field,
      Pi.single i₂ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      α ((IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₁ (a : P.E s))) =
        (IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₂ (g (a : P.E s)))) :
    ∃ (a : L), a ≠ 0 ∧ |(Algebra.norm ℚ a : ℝ)| ^ 2 = (1 : ℝ) ^ Module.finrank ℚ L ∧
      ∀ emb : L →ₐ[ℚ] ℂ,
        let ρ := emb.comp (IntermediateField.inclusion le)
        let ρ' := (emb.comp α.symm.toAlgHom).comp (IntermediateField.inclusion le)
        let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
        let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
        ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
            (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
          ∃ _ : IsAdditive f,
            m_pol • Pic.pull f.left (S.principal.line.pull
              ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
              m_pol • (S.principal.line.pull
                ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass ∧
            (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i₁ 1) =
              Pi.single i₂ (emb a) := by
  let extK : TM.K ≤ L := R.extendsModel.trans le
  let : Algebra TM.K L := (IntermediateField.inclusion extK).toAlgebra
  let : Algebra R.field L := (IntermediateField.inclusion le).toAlgebra
  let incK : TM.K →+* L := (IntermediateField.inclusion extK).toRingHom
  let incF : R.field →+* L := (IntermediateField.inclusion le).toRingHom
  let incKF : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let cmEmb := scaledReciprocity_cmEmbedding hw R
  -- Step 1: Diagonalize `pullChart p_ext w` on `A_L` via `B_L := R.matrix` mapped to `L`.
  let B_L_gl : GL (P.Φ s) L := Units.map incF.mapMatrix.toMonoidHom R.matrix
  have hB_inv_eq : B_L_gl⁻¹.val = R.matrix⁻¹.val.map incF := rfl
  have hm_conj_F (a : 𝓞 (P.E s)) :
      R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val =
        Matrix.diagonal (fun τ ↦ (cmEmb τ a : R.field)) := by
    ext i j
    have hact := S.scaledTangent_action hw R.native a (Pi.single j 1)
    have hL : (fun τ : P.Φ s ↦ Φ τ (a : P.E s) * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) τ) =
        Pi.single j (Φ j (a : P.E s)) := by
      ext τ; by_cases h : τ = j <;> simp [h]
    rw [hL] at hact
    have hmul := congrArg (R.matrix⁻¹.val.map R.field.val *ᵥ ·) hact
    have hBinv : R.matrix⁻¹.val.map R.field.val * R.matrix.val.map R.field.val = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec] at hmul
    have hm_eq : (m a).map TM.K.val = ((m a).map (ofHom incKF)).map R.field.val := by
      ext r c; rfl
    rw [hm_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    have h_entry := congrFun hmul i
    have hRHS : ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val).map R.field.val *ᵥ
        Pi.single j 1) i = R.field.val ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val) i j) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hRHS] at h_entry
    change R.field.val _ = R.field.val _
    rw [← h_entry]
    by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same, Matrix.diagonal_apply_eq]; rfl
    · simp [Pi.single_eq_of_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hm_conj_L (a : 𝓞 (P.E s)) :
      B_L_gl⁻¹.val * (m a).map (ofHom incK) * B_L_gl.val =
        Matrix.diagonal (fun τ ↦ incF (cmEmb τ a)) := by
    have h1 : (m a).map (ofHom incK) = ((m a).map (ofHom incKF)).map incF := by
      ext r c; rfl
    rw [h1, hB_inv_eq]
    change R.matrix⁻¹.val.map incF * ((m a).map (ofHom incKF)).map incF * R.matrix.val.map incF = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, hm_conj_F a]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hz_A_raw : letI := hModA
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m a).map (ofHom incK)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom TM.K L _ _ _ _
      S.principal.group A_L _ _ (𝓞 (P.E s)) _ S.action hModA (P.Φ s) _ _ U w m incK p_ext hp_ext hw
  obtain ⟨V_A, hV_A, w_sec, hz_A_lin, hz_A_any, hlat_A, hder_A, -⟩ := by
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA
    exact exists_linearChart_of_gl hz_A_raw B_L_gl
  let z_A : P.Φ s → Γ(A_L.left, V_A) := linearChart hV_A w_sec (pullChart p_ext w)
  let χA : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ incF (cmEmb τ a)
  let χB : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ α (incF (cmEmb τ a))
  let χtw : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ incF (cmEmb τ (g a))
  have hz_A : letI := hModA
      IsLieChart A_L (genericBase L) V_A z_A (fun a ↦ Matrix.diagonal (χA a)) := by
    have hfn : (fun a : 𝓞 (P.E s) ↦ B_L_gl⁻¹.val * (m a).map (ofHom incK) * B_L_gl.val) =
        (fun a ↦ Matrix.diagonal (χA a)) := funext hm_conj_L
    exact hfn ▸ hz_A_lin
  have hz_tw_A : letI := hModA_tw
      IsLieChart A_L (genericBase L) V_A z_A (fun a ↦ Matrix.diagonal (χtw a)) := by
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    have h1 := hz_A_any hz_tw
    have hfn : (fun a : 𝓞 (P.E s) ↦
        B_L_gl⁻¹.val * (m (ringOfIntegersMap g.toRingHom a)).map (ofHom incK) * B_L_gl.val) =
        (fun a ↦ Matrix.diagonal (χtw a)) := by
      funext a
      rw [hm_conj_L (ringOfIntegersMap g.toRingHom a)]
      rfl
    exact hfn ▸ h1
  have hz_B_raw : letI := hModB
      IsLieChart B_L (genericBase L) (p_bc.left ⁻¹ᵁ V_A) (pullChart p_bc z_A)
        (fun a ↦ (Matrix.diagonal (χA a)).map (ofHom α.toRingHom)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ V_A z_A
      (fun a ↦ Matrix.diagonal (χA a)) α.toRingHom p_bc hp_bc hz_A
  have hmB (a : 𝓞 (P.E s)) :
      (Matrix.diagonal (χA a)).map (ofHom α.toRingHom) = Matrix.diagonal (χB a) := by
    ext j i
    by_cases hji : j = i
    · subst hji; simp [χA, χB]
    · simp [hji]
  have hχ_sep : ∀ j : P.Φ s, j ≠ i₂ → ∃ a : 𝓞 (P.E s), χtw a j ≠ χtw a i₂ := by
    intro j hj
    obtain ⟨b, hb⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (E := P.E s)
      (Equiv.refl (P.Φ s)) (j, ()) (i₂, ()) (fun h ↦ hj (congrArg Prod.fst h))
    let a : 𝓞 (P.E s) := ringOfIntegersMap g.symm.toRingHom b
    refine ⟨a, fun heq ↦ hb ?_⟩
    have hval : (χtw a j : ℂ) = (χtw a i₂ : ℂ) := congrArg L.val heq
    have hga : (g (a : P.E s) : P.E s) = (b : P.E s) := by
      change g (g.symm (b : P.E s)) = (b : P.E s)
      exact g.apply_symm_apply _
    simpa [χtw, incF, cmEmb, scaledReciprocity_cmEmbedding, hga] using hval
  -- Step 2: Propagate marked-axis primitivity `h_eig₁, h_eig₂` to `z_A` and `pullChart p_bc z_A`.
  have hprim₁_A : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice A_L z_A ↔ IsIntegral ℤ c :=
    @primitive_eigenline_scaled_baseChange TM.K R.field L _ _ _ R.extendsModel le
      S.principal.group _ A_L _ (𝓞 (P.E s)) _ S.action hModA p_ext hp_ext _
      powers.relativeDimension (P.Φ s) _ _ U w m hw R.matrix V_A z_A hlat_A i₁ h_eig₁
  have hprim₂_A : ∀ c : L, c • Pi.single i₂ (1 : L) ∈ lieLattice A_L z_A ↔ IsIntegral ℤ c :=
    @primitive_eigenline_scaled_baseChange TM.K R.field L _ _ _ R.extendsModel le
      S.principal.group _ A_L _ (𝓞 (P.E s)) _ S.action hModA p_ext hp_ext _
      powers.relativeDimension (P.Φ s) _ _ U w m hw R.matrix V_A z_A hlat_A i₂ h_eig₂
  have hprim_B : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice B_L (pullChart p_bc z_A) ↔
      IsIntegral ℤ c :=
    @ERH.MarkedScaleEquivariance.primitive_eigenline_baseChange_of_ringEquiv L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ V_A z_A
      (fun a ↦ Matrix.diagonal (χA a)) α.toRingEquiv p_bc hp_bc d hsmA hz_A i₁ hprim₁_A
  -- Step 3: Obtain the integral unit `u : (𝓞 L)ˣ` on the generic-fibre tangent equivalence.
  obtain ⟨u, hu_eq⟩ :=
    @ERH.MarkedScaleEquivariance.exists_unit_genTangentEquiv_single_of_diagonal_primitive L _ _
      B_L A_L _ _ X _ (𝓞 (P.E s)) _ hModB hModA_tw _ p_X q_X (P.Φ s) (P.Φ s) _ _ _ _
      (p_bc.left ⁻¹ᵁ V_A) (pullChart p_bc z_A) V_A z_A
      (fun a ↦ (Matrix.diagonal (χA a)).map (ofHom α.toRingHom))
      (fun a ↦ Matrix.diagonal (χtw a))
      _ _ hp_X hq_X d d hsmB hsmA hz_B_raw hz_tw_A χB χtw hmB (fun _ ↦ rfl) i₁ i₂ hΦ_eq hχ_sep
      hprim_B hprim₂_A
  let u_symm : (𝓞 L)ˣ := Units.map (ringOfIntegersMap α.symm.toRingHom).toMonoidHom u
  let a : L := (u_symm : 𝓞 L)
  have ha_eq : a = α.symm ((u : 𝓞 L) : L) := rfl
  have ha_ne : a ≠ 0 := by
    rw [ha_eq]
    exact (map_ne_zero α.symm).2 (fun h0 ↦ u.ne_zero (Subtype.ext h0))
  have ha_norm : |(Algebra.norm ℚ a : ℝ)| ^ 2 = (1 : ℝ) ^ Module.finrank ℚ L := by
    rw [ERH.MarkedScaleEquivariance.abs_ratNorm_unit_eq_one u_symm, one_pow, one_pow]
  refine ⟨a, ha_ne, ha_norm, fun emb ↦ ?_⟩
  -- Step 4: Base change `(X, p_X, q_X)` along `emb₀ := emb.comp α.symm` to obtain `f : M_η ⟶ M_{η'}`.
  let emb₀ : L →ₐ[ℚ] ℂ := emb.comp α.symm.toAlgHom
  let ρ : R.field →ₐ[ℚ] ℂ := emb.comp (IntermediateField.inclusion le)
  let ρ' : R.field →ₐ[ℚ] ℂ := emb₀.comp (IntermediateField.inclusion le)
  let η : TM.K →+* ℂ := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  let η' : TM.K →+* ℂ := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
  have hη_eq : η = (emb.comp (IntermediateField.inclusion extK)).toRingHom := rfl
  have hη'_eq : η' = (emb₀.comp (IntermediateField.inclusion extK)).toRingHom := rfl
  have hα_comp : (emb₀.comp α.toAlgHom).comp (IntermediateField.inclusion extK) =
      emb.comp (IntermediateField.inclusion extK) := by
    ext x; simp [emb₀]
  have hbase_p :
      specMap emb₀.toRingHom ≫ genericBase L ≫ intBaseOfRingHom α.toRingHom ≫ intBase TM.K L =
        Arakelov.complexBase η := by
    rw [hη_eq, complexBase_comp_alpha_ext_eq extK α emb₀, hα_comp]
  have hbase_q :
      specMap emb₀.toRingHom ≫ genericBase L ≫ intBase TM.K L = Arakelov.complexBase η' := by
    rw [hη'_eq]; exact complexBase_comp_ext_eq extK emb₀
  have hbase_X_B : specMap emb₀.toRingHom ≫ genericBase L = Arakelov.complexBase emb₀.toRingHom :=
    specMap_comp_genericBase emb₀.toRingHom
  let X_ℂ := (Over.pullback (specMap emb₀.toRingHom)).obj X
  let c_X := (Over.mapPullbackAdj (specMap emb₀.toRingHom)).counit.app X
  have hw_cX : c_X.left ≫ X.hom = X_ℂ.hom ≫ specMap emb₀.toRingHom := Over.w c_X
  obtain ⟨e₁, e₂, hX_to_B, he₁_add, he₂_add, he₁_left, he₂_left, hhX_left⟩ :=
    exists_complexFibre_isos_of_genericFibre hbase_p hbase_q hbase_X_B
      (IsGroupBaseChange.toInt hp_ext) (IsGroupBaseChange.toInt hp_bc)
      (IsGroupBaseChange.toInt hp_X) (IsGroupBaseChange.toInt hq_X)
  let f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
      (Over.pullback (Arakelov.complexBase η')).obj S.principal.group := e₁.hom ≫ e₂.hom
  have hf_add : IsAdditive f := inferInstance
  have hf_polar :
      m_pol • Pic.pull f.left (S.principal.line.pull
        ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
        m_pol • (S.principal.line.pull
          ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass := by
    rw [← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_comp]
    have hL : f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left =
        (e₁.hom.left ≫ c_X.left) ≫ (q_X.left ≫ p_ext.left) := by
      change (e₁.hom.left ≫ e₂.hom.left) ≫ _ = _
      rw [Category.assoc, he₂_left, Category.assoc]
    have hR : ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left =
        (e₁.hom.left ≫ c_X.left) ≫ (p_X.left ≫ p_bc.left ≫ p_ext.left) := by
      rw [← he₁_left, Category.assoc]
    calc m_pol • Pic.pull (f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left)
          S.principal.line.picClass
        = Pic.pull (e₁.hom.left ≫ c_X.left)
            (m_pol • Pic.pull (q_X.left ≫ p_ext.left) S.principal.line.picClass) := by
          rw [hL, Pic.pull_comp, map_nsmul]
      _ = Pic.pull (e₁.hom.left ≫ c_X.left)
            (m_pol • Pic.pull (p_X.left ≫ p_bc.left ≫ p_ext.left) S.principal.line.picClass) :=
          congrArg (Pic.pull (e₁.hom.left ≫ c_X.left))
            ((congrArg (m_pol • ·) (Pic.pull_picClass _ _)).trans
              (hpol.trans (congrArg (m_pol • ·) (Pic.pull_picClass _ _).symm)))
      _ = m_pol • Pic.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left
            S.principal.line.picClass := by
          rw [map_nsmul, ← Pic.pull_comp, ← hR]
  -- Step 5: Compute `(R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i₁ 1) = Pi.single i₂ (emb a)`
  -- using exact cancellation `R.matrix⁻¹.map ρ * R.matrix.map ρ = 1` and `R.matrix⁻¹.map ρ' * R.matrix.map ρ' = 1`!
  refine ⟨f, hf_add, hf_polar, ?_⟩
  let T := (R.reading ρ).periods
  let T' := (R.reading ρ').periods
  let Q := (R.reading ρ).tangentMap (R.reading ρ') f
  let e_B : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb₀.toRingHom) ⟶ B_L) :=
    hX_to_B.comp ((IsAddMonHom.addMonoidHom e₁.hom (𝟙_ _)).comp T.uniformisation.expMap)
  have he_B_left (z : P.Φ s → ℂ) :
      (e_B z).left = (T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left ≫ p_X.left :=
    hhX_left (T.uniformisation.expMap z ≫ e₁.hom)
  have he_B_hol : HolomorphicAt (fun z ↦ (e_B z).left) 0 := by
    have hfun : (fun z ↦ (e_B z).left) =
        fun z ↦ atGeneric T.uniformisation.expMap z ≫ (e₁.hom.left ≫ c_X.left ≫ p_X.left) := by
      funext z
      rw [he_B_left]
      change ((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_X.left ≫ p_X.left =
        (ValuativeArc.genericPt ≫ (T.uniformisation.expMap z).left) ≫
          e₁.hom.left ≫ c_X.left ≫ p_X.left
      have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by
        simp [ValuativeArc.genericPt]
      rw [hgp, Category.id_comp, Category.assoc]
    rw [hfun]
    exact (T.uniformisation.holomorphicAt 0).comp_hom _
  -- Push `e_B` to `A_L` via `p_bc` (base morphism `emb`, restricting to `ρ`) to evaluate `fderiv` in `pullChart p_bc z_A`.
  have hbase_emb_bc : Arakelov.complexBase emb₀.toRingHom ≫ intBaseOfRingHom α.toRingHom =
      Arakelov.complexBase emb.toRingHom := by
    change Spec.map (ofHom (emb₀.toRingHom.comp (algebraMap (𝓞 L) L))) ≫
        Spec.map (ofHom (ringOfIntegersMap α.toRingHom)) =
      Spec.map (ofHom (emb.toRingHom.comp (algebraMap (𝓞 L) L)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    change emb (α.symm (α (x : L))) = emb (x : L)
    simp
  let e_A_src : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb.toRingHom) ⟶ A_L) :=
    letI := hModA; letI := hModB
    (hp_bc.pushAddEquiv hbase_emb_bc).toAddMonoidHom.comp e_B
  have he_A_src_left (z : P.Φ s → ℂ) : (e_A_src z).left = (e_B z).left ≫ p_bc.left := rfl
  have he_A_src_hol : HolomorphicAt (fun z ↦ (e_A_src z).left) 0 := by
    have hfun : (fun z ↦ (e_A_src z).left) = fun z ↦ (e_B z).left ≫ p_bc.left := funext he_A_src_left
    rw [hfun]
    exact he_B_hol.comp_hom _
  have he_A_src_w (k : P.Φ s) (z : P.Φ s → ℂ) :
      PointFn.ofSection (pullChart p_ext w k) (of ℂ) (e_A_src z).left =
        PointFn.ofSection (w k) (of ℂ)
          ((markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation z).left) := by
    rw [ofSection_pull (p := p_ext) (w k), he_A_src_left]
    have h1 : ((e_B z).left ≫ p_bc.left) ≫ p_ext.left =
        (T.uniformisation.expMap z).left ≫
          ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left := by
      rw [he_B_left]
      change ((((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_X.left ≫ p_X.left) ≫
          p_bc.left) ≫ p_ext.left = _
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
      exact congrArg ((T.uniformisation.expMap z).left ≫ ·) he₁_left
    have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
      (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η))
      (T.uniformisation.expMap z)
    rw [h1]
    exact congrArg (PointFn.ofSection (w k) (of ℂ)) h2.symm
  have hder_B (k : P.Φ s) :
      fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_bc z_A k) (of ℂ) (e_B z).left) 0
          (Pi.single i₁ 1) =
        if k = i₁ then 1 else 0 := by
    have hfun : (fun z ↦ PointFn.ofSection (pullChart p_bc z_A k) (of ℂ) (e_B z).left) =
        fun z ↦ PointFn.ofSection (z_A k) (of ℂ) (e_A_src z).left := by
      funext z
      rw [ofSection_pull (p := p_bc) (z_A k), he_A_src_left]
    rw [hfun, hder_A emb.toRingHom e_A_src he_A_src_hol k (Pi.single i₁ 1)]
    have hchart_eq :
        chartDeriv (pullChart p_ext w) emb.toRingHom e_A_src (Pi.single i₁ 1) =
          R.matrix.val.map ρ *ᵥ Pi.single i₁ 1 := by
      funext l
      have hfl : (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_src z).left) =
          fun z ↦ PointFn.ofSection (w l) (of ℂ)
            ((markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation z).left) :=
        funext (he_A_src_w l)
      change fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_src z).left) 0
        (Pi.single i₁ 1) = _
      rw [hfl]
      exact congrFun (T.deriv (Pi.single i₁ 1)) l
    rw [hchart_eq, Matrix.mulVec_mulVec]
    have hB_map : B_L_gl⁻¹.val.map emb.toRingHom = R.matrix⁻¹.val.map ρ := by
      ext r c; rfl
    have hcancel : R.matrix⁻¹.val.map ρ * R.matrix.val.map ρ = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hB_map, hcancel, Matrix.one_mulVec, Pi.single_apply]
  -- Now evaluate `complexPush` along `e_B` in chart `z_A` to recover `Q (Pi.single i₁ 1)`.
  let e_A_dst : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb₀.toRingHom) ⟶ A_L) :=
    letI := hModB; letI := hModA_tw
    (complexPush hp_X hq_X emb₀.toRingHom).toAddMonoidHom.comp e_B
  have hpush_left (z : P.Φ s → ℂ) :
      (e_A_dst z).left ≫ p_ext.left =
        (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation (Q z)).left := by
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    let yX : Over.mk (Spec.map (ofHom emb₀.toRingHom)) ⟶ X :=
      Over.homMk ((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) (by
        change ((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) ≫ X.hom = _
        rw [Category.assoc, hw_cX]
        change (T.uniformisation.expMap z ≫ e₁.hom).left ≫ X_ℂ.hom ≫ specMap emb₀.toRingHom = _
        rw [← Category.assoc, Over.w (T.uniformisation.expMap z ≫ e₁.hom)]
        change 𝟙 (Spec (of ℂ)) ≫ specMap emb₀.toRingHom = _
        rw [Category.id_comp]; rfl)
    have hlift : complexLift hp_X emb₀.toRingHom (e_B z) = yX := by
      have huniq := hp_X.existsUnique_push_eq (specMap_comp_genericBase emb₀.toRingHom) (e_B z)
      refine huniq.unique (hp_X.pushPoint_pushAddEquiv_symm _ _) ?_
      apply Over.OverMorphism.ext
      change yX.left ≫ p_X.left = (e_B z).left
      rw [he_B_left]
      exact Category.assoc _ _ _
    change (complexPush hp_X hq_X emb₀.toRingHom (e_B z)).left ≫ p_ext.left = _
    rw [complexPush_left, hlift]
    change (((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) ≫ q_X.left) ≫ p_ext.left = _
    have hf_eq : (T.uniformisation.expMap z ≫ f).left ≫
        ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left =
        (T.uniformisation.expMap z ≫ e₁.hom).left ≫ (e₂.hom.left ≫
          ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left) := by
      change ((T.uniformisation.expMap z).left ≫ e₁.hom.left ≫ e₂.hom.left) ≫ _ = _
      rw [Category.assoc, Category.assoc]; rfl
    have hexp := (R.reading ρ).exp_tangentMap (R.reading ρ') f z
    have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
      (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η'))
      (T'.uniformisation.expMap (Q z))
    refine Eq.trans ?_ h2.symm
    rw [hexp]
    change _ = (T.uniformisation.expMap z ≫ f).left ≫
      ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left
    rw [hf_eq, he₂_left, Category.assoc, Category.assoc]
  have he_A_dst_hol : HolomorphicAt (fun z ↦ (e_A_dst z).left) 0 := by
    have hfun : (fun z ↦ (e_A_dst z).left) =
        fun z ↦ atGeneric T.uniformisation.expMap z ≫ (e₁.hom.left ≫ c_X.left ≫ q_X.left) := by
      funext z
      let : ModuleObj (𝓞 (P.E s)) B_L := hModB
      let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
      let yX : Over.mk (Spec.map (ofHom emb₀.toRingHom)) ⟶ X :=
        Over.homMk ((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) (by
          change ((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_X.left) ≫ X.hom = _
          rw [Category.assoc, hw_cX]
          change (T.uniformisation.expMap z ≫ e₁.hom).left ≫ X_ℂ.hom ≫ specMap emb₀.toRingHom = _
          rw [← Category.assoc, Over.w (T.uniformisation.expMap z ≫ e₁.hom)]
          change 𝟙 (Spec (of ℂ)) ≫ specMap emb₀.toRingHom = _
          rw [Category.id_comp]; rfl)
      have hlift : complexLift hp_X emb₀.toRingHom (e_B z) = yX := by
        have huniq := hp_X.existsUnique_push_eq (specMap_comp_genericBase emb₀.toRingHom) (e_B z)
        refine huniq.unique (hp_X.pushPoint_pushAddEquiv_symm _ _) ?_
        apply Over.OverMorphism.ext
        change yX.left ≫ p_X.left = (e_B z).left
        rw [he_B_left]
        exact Category.assoc _ _ _
      change (complexPush hp_X hq_X emb₀.toRingHom (e_B z)).left = _
      rw [complexPush_left, hlift]
      change ((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_X.left ≫ q_X.left =
        (ValuativeArc.genericPt ≫ (T.uniformisation.expMap z).left) ≫
          e₁.hom.left ≫ c_X.left ≫ q_X.left
      have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by
        simp [ValuativeArc.genericPt]
      rw [hgp, Category.id_comp, Category.assoc]
    rw [hfun]
    exact (T.uniformisation.holomorphicAt 0).comp_hom _
  have hLHS (j : P.Φ s) :
      fderiv ℂ (fun z ↦ PointFn.ofSection (z_A j) (of ℂ) (e_A_dst z).left) 0 (Pi.single i₁ 1) =
        Q (Pi.single i₁ 1) j := by
    rw [hder_A emb₀.toRingHom e_A_dst he_A_dst_hol j (Pi.single i₁ 1)]
    have hchart_eq :
        chartDeriv (pullChart p_ext w) emb₀.toRingHom e_A_dst (Pi.single i₁ 1) =
          R.matrix.val.map ρ' *ᵥ Q (Pi.single i₁ 1) := by
      funext l
      have hfl : (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_dst z).left) =
          (fun y ↦ PointFn.ofSection (w l) (of ℂ)
            ((markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left)) ∘ Q := by
        funext z
        rw [ofSection_pull (p := p_ext) (w l), hpush_left z]
        rfl
      change fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_dst z).left) 0
        (Pi.single i₁ 1) = _
      have hhol_T' : HolomorphicAt (fun y ↦
          (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left) 0 := by
        have hfun : (fun y ↦
            (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left) =
            fun y ↦ atGeneric T'.uniformisation.expMap y ≫
              ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left := by
          funext y
          have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
            (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η'))
            (T'.uniformisation.expMap y)
          have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by
            simp [ValuativeArc.genericPt]
          refine h2.trans ?_
          change _ = (ValuativeArc.genericPt ≫ (T'.uniformisation.expMap y).left) ≫ _
          rw [hgp, Category.id_comp]
        rw [hfun]
        exact (T'.uniformisation.holomorphicAt 0).comp_hom _
      have h0U' : LandsIn (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation 0).left U := by
        let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
        rw [map_zero]
        exact hw.zero_landsIn (specMap_comp_genericBase η')
      have hdiff_g : DifferentiableAt ℂ (fun y ↦ PointFn.ofSection (w l) (of ℂ)
          ((markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left)) (Q 0) := by
        rw [map_zero]
        exact ((hhol_T' (PointFn.isRegularOn_ofSection (w l)) h0U').2).differentiableAt
      have hcomp_fd := (hdiff_g.hasFDerivAt.comp 0 Q.hasFDerivAt).fderiv
      rw [hfl, hcomp_fd, ContinuousLinearMap.comp_apply, map_zero]
      exact congrFun (T'.deriv (Q (Pi.single i₁ 1))) l
    rw [hchart_eq, Matrix.mulVec_mulVec]
    have hB_map : B_L_gl⁻¹.val.map emb₀.toRingHom = R.matrix⁻¹.val.map ρ' := by
      ext r c; rfl
    have hcancel : R.matrix⁻¹.val.map ρ' * R.matrix.val.map ρ' = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hB_map, hcancel, Matrix.one_mulVec]
  let : ModuleObj (𝓞 (P.E s)) B_L := hModB
  let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
  have hchain := fderiv_chart_genPush_eq_mulVec hp_X hq_X hz_B_raw hz_tw_A emb₀.toRingHom e_B
    he_B_hol (Pi.single i₁ 1)
  funext j
  have hchain_j := congrFun hchain j
  change Q (Pi.single i₁ 1) j = _
  rw [← hLHS j]
  change fderiv ℂ (fun z ↦ PointFn.ofSection (z_A j) (of ℂ)
    (complexPush hp_X hq_X emb₀.toRingHom (e_B z)).left) 0 (Pi.single i₁ 1) = _
  rw [hchain_j]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hder_B]
  rw [Finset.sum_eq_single i₁]
  · simp only [↓reduceIte, mul_one, LinearMap.toMatrix'_apply]
    change emb₀ ((genTangentEquiv hp_X hq_X hz_B_raw hz_tw_A (genDualBase_eq L) (Pi.single i₁ 1)) j) =
      (Pi.single i₂ (emb a) : P.Φ s → ℂ) j
    rw [hu_eq]
    by_cases hji : j = i₂
    · subst hji; simp [emb₀, ha_eq]
    · simp [Pi.single_eq_of_ne hji]
  · intro r _ hri; simp [hri]
  · intro h; exact absurd (Finset.mem_univ i₁) h

/-- **Dual-chart-free generic-fibre polarized CM-twist bridge directly into `ScaledReciprocity.HasAxisComparisons`:**
From ANY algebraic Lie chart `w` over `TM.K` (`ZERO dual`!), `R : S.ScaledReciprocity w`, and ONE
single `q = 1` polarized `g`-twisted generic-fibre comparison `(X, p_X, q_X)` over a number field
`L ≥ R.field` (with `α : L ≃ₐ[ℚ] L`, `g : P.E s ≃ₐ[P.F] P.E s` matching `α (cmEmb i₁ b) = cmEmb i₂ (g b)`),
and marked-axis primitivity `h_eig₁, h_eig₂` on `markedAxisLattice`, proves **`R.HasAxisComparisons i₁ i₂`**
(eliminating `dual`, `∀ emb`, `tangentMap`, `a`, and `|Nm_{L/ℚ}(a)|² = 1` completely)! -/
theorem scaledReciprocity_hasAxisComparisons_of_genericFibre_cmTwist
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    [UniversallyClosed A_L.hom] [UniversallyClosed B_L.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hsmB : SmoothOfRelativeDimension d B_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    {X : Over (Spec (of L))} [AddObj X] [ModuleObj (𝓞 (P.E s)) X]
    {p_X : (Over.map (genericBase L)).obj X ⟶ B_L}
    {q_X : (Over.map (genericBase L)).obj X ⟶ A_L}
    (hp_X : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X)
    (hq_X : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q_X)
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion (R.extendsModel.trans le)).toRingHom)))
    (hpol : (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      (S.principal.line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : R.field,
      Pi.single i₁ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_eig₂ : ∀ y : R.field,
      Pi.single i₂ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      α ((IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₁ (a : P.E s))) =
        (IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₂ (g (a : P.E s)))) :
    R.HasAxisComparisons i₁ i₂ := by
  obtain ⟨a, ha_ne, ha_norm, hgeom⟩ :=
    exists_scaledReciprocity_nsmul_polarizedHom_rows_of_genericFibre_cmTwist S powers hw R le α g
      hsmA hsmB hModA hModB hModA_tw hp_ext hp_bc hp_X hq_X hz_tw 1 (by simpa using hpol)
      i₁ i₂ h_eig₁ h_eig₂ hΦ_eq
  let r : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ emb.comp α.symm.toAlgHom
      invFun := fun emb ↦ emb.comp α.toAlgHom
      left_inv := fun emb ↦ by ext x; simp
      right_inv := fun emb ↦ by ext x; simp }
  refine ⟨L, inferInstance, le, r, 1, a, one_ne_zero, ha_ne, ha_norm, fun emb ↦ ?_⟩
  obtain ⟨f, hadd, hpol_c, htan⟩ := hgeom emb
  exact ⟨f, hadd, by rwa [one_smul] at hpol_c, htan⟩

/-- **Direct averaged log-scale equality on `ScaledReciprocity` from ONE generic-fibre
`m_pol`-polarized CM twist (`m_pol ≠ 0`):** -/
theorem scaledReciprocity_avg_log_scale_eq_of_genericFibre_nsmul_cmTwist
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    [UniversallyClosed A_L.hom] [UniversallyClosed B_L.hom]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hsmB : SmoothOfRelativeDimension d B_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    {X : Over (Spec (of L))} [AddObj X] [ModuleObj (𝓞 (P.E s)) X]
    {p_X : (Over.map (genericBase L)).obj X ⟶ B_L}
    {q_X : (Over.map (genericBase L)).obj X ⟶ A_L}
    (hp_X : letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X)
    (hq_X : letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q_X)
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion (R.extendsModel.trans le)).toRingHom)))
    (m_pol : ℕ) (hm_pol : m_pol ≠ 0)
    (hpol : m_pol • (S.principal.line.pull (q_X.left ≫ p_ext.left)).picClass =
      m_pol • (S.principal.line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : R.field,
      Pi.single i₁ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_eig₂ : ∀ y : R.field,
      Pi.single i₂ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      α ((IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₁ (a : P.E s))) =
        (IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₂ (g (a : P.E s)))) :
    avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i₂‖ ^ 2)) =
      avgOverComplexEmbs R.field (fun ρ ↦ Real.log (‖R.scale ρ i₁‖ ^ 2)) := by
  obtain ⟨a, ha_ne, ha_norm, hgeom⟩ :=
    exists_scaledReciprocity_nsmul_polarizedHom_rows_of_genericFibre_cmTwist S powers hw R le α g
      hsmA hsmB hModA hModB hModA_tw hp_ext hp_bc hp_X hq_X hz_tw m_pol hpol
      i₁ i₂ h_eig₁ h_eig₂ hΦ_eq
  let inc := IntermediateField.inclusion le
  let r : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ emb.comp α.symm.toAlgHom
      invFun := fun emb ↦ emb.comp α.toAlgHom
      left_inv := fun emb ↦ by ext x; simp
      right_inv := fun emb ↦ by ext x; simp }
  let μ (v : P.Φ s) (ρ : R.field →ₐ[ℚ] ℂ) : ℝ := Real.log (‖R.scale ρ v‖ ^ 2)
  have hpt (emb : L →ₐ[ℚ] ℂ) :
      Real.log (‖emb a‖ ^ 2) + μ i₂ ((r emb).comp inc) = μ i₁ (emb.comp inc) := by
    obtain ⟨f, hadd, hpol_c, htan⟩ := hgeom emb
    have hpol_q : m_pol • Pic.pull f.left (S.principal.line.pull
        ((Over.mapPullbackAdj (Arakelov.complexBase
          (((r emb).comp inc).comp (IntermediateField.inclusion R.extendsModel)).toRingHom)).counit.app
          S.principal.group).left).picClass =
        (m_pol * 1) • (S.principal.line.pull
          ((Over.mapPullbackAdj (Arakelov.complexBase
            ((emb.comp inc).comp (IntermediateField.inclusion R.extendsModel)).toRingHom)).counit.app
            S.principal.group).left).picClass := by
      simpa using hpol_c
    have heqn := scaleRatio_of_nsmul_polar (R.reading (emb.comp inc)) (R.reading ((r emb).comp inc))
      powers f m_pol 1 hm_pol hpol_q i₁ i₂ (emb a) htan
    rw [Nat.cast_one, one_mul] at heqn
    simpa only [μ,
      Real.log_mul (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 ((map_ne_zero emb).2 ha_ne)))
        (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (R.nonzero _ _)))] using congrArg Real.log heqn
  have havg := congrArg (avgOverComplexEmbs L) (funext hpt)
  change avgOverComplexEmbs L ((fun e ↦ Real.log (‖e a‖ ^ 2)) + fun e ↦ μ i₂ ((r e).comp inc)) =
    avgOverComplexEmbs L (fun e ↦ μ i₁ (e.comp inc)) at havg
  have hreindex : avgOverComplexEmbs L (fun e ↦ μ i₂ ((r e).comp inc)) =
      avgOverComplexEmbs L (fun e ↦ μ i₂ (e.comp inc)) :=
    congrArg (· / (Module.finrank ℚ L : ℝ)) (Equiv.sum_comp r (fun e ↦ μ i₂ (e.comp inc)))
  have hnorm1 : |(Algebra.norm ℚ a : ℝ)| = 1 := by
    have hsq : |(Algebra.norm ℚ a : ℝ)| ^ 2 = 1 := by simpa using ha_norm
    nlinarith [abs_nonneg (Algebra.norm ℚ a : ℝ)]
  rw [New.avgOverComplexEmbs_add, hreindex, ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq ha_ne,
    hnorm1, Real.log_one, mul_zero, zero_add, New.avgOverComplexEmbs_comap le (μ i₂),
    New.avgOverComplexEmbs_comap le (μ i₁)] at havg
  exact havg

/-- **Dual-chart-free arbitrary-degree `q ≥ 1` integral polarized CM isogeny → `ScaledReciprocity` rows
(ZERO `dual`, ZERO `∀ emb`, ZERO `tangentMap`, ZERO `a ≠ 0` hypothesis!):**
From ONE single `q`-polarized `g`-twisted integral homomorphism `f₀ : B_L ⟶ A_L` over `Spec (𝓞 L)`
(`L ≥ R.field`, `q ≠ 0`), constructs `a : 𝓞 L`, proves `(a : L) ≠ 0` automatically from `q ≠ 0` +
`PolarizedReading.scaleRatio`, and constructs for EVERY `emb : L →ₐ[ℚ] ℂ` an additive `q`-polarized
complex-fibre morphism `f : M_η ⟶ M_{η'}` satisfying
`(R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i₁ 1) = Pi.single i₂ (emb (a : L))`. -/
theorem exists_scaledReciprocity_polarizedHom_rows_of_integral_cmIsogeny
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    (f₀ : B_L ⟶ A_L) [IsAdditive f₀]
    (hf₀_smul : letI := hModB; letI := hModA_tw
      ∀ {T : Over (Spec (of (𝓞 L)))} (a : 𝓞 (P.E s)) (y : T ⟶ B_L), (a • y) ≫ f₀ = a • (y ≫ f₀))
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion (R.extendsModel.trans le)).toRingHom)))
    (q : ℕ) (hq : q ≠ 0)
    (hpol : (S.principal.line.pull (f₀.left ≫ p_ext.left)).picClass =
      q • (S.principal.line.pull (p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : R.field,
      Pi.single i₁ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_eig₂ : ∀ y : R.field,
      Pi.single i₂ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      α ((IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₁ (a : P.E s))) =
        (IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₂ (g (a : P.E s)))) :
    ∃ a : 𝓞 L, (a : L) ≠ 0 ∧
      ∀ emb : L →ₐ[ℚ] ℂ,
        let ρ := emb.comp (IntermediateField.inclusion le)
        let ρ' := (emb.comp α.symm.toAlgHom).comp (IntermediateField.inclusion le)
        let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
        let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
        ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
            (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
          ∃ _ : IsAdditive f,
            Pic.pull f.left (S.principal.line.pull
              ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
              q • (S.principal.line.pull
                ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass ∧
            (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i₁ 1) =
              Pi.single i₂ (emb (a : L)) := by
  let extK : TM.K ≤ L := R.extendsModel.trans le
  let : Algebra TM.K L := (IntermediateField.inclusion extK).toAlgebra
  let : Algebra R.field L := (IntermediateField.inclusion le).toAlgebra
  let incK : TM.K →+* L := (IntermediateField.inclusion extK).toRingHom
  let incF : R.field →+* L := (IntermediateField.inclusion le).toRingHom
  let incKF : TM.K →+* R.field := (IntermediateField.inclusion R.extendsModel).toRingHom
  let cmEmb := scaledReciprocity_cmEmbedding hw R
  let B_L_gl : GL (P.Φ s) L := Units.map incF.mapMatrix.toMonoidHom R.matrix
  have hB_inv_eq : B_L_gl⁻¹.val = R.matrix⁻¹.val.map incF := rfl
  have hm_conj_F (a : 𝓞 (P.E s)) :
      R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val =
        Matrix.diagonal (fun τ ↦ (cmEmb τ a : R.field)) := by
    ext i j
    have hact := S.scaledTangent_action hw R.native a (Pi.single j 1)
    have hL : (fun τ : P.Φ s ↦ Φ τ (a : P.E s) * (Pi.single j (1 : ℂ) : P.Φ s → ℂ) τ) =
        Pi.single j (Φ j (a : P.E s)) := by
      ext τ; by_cases h : τ = j <;> simp [h]
    rw [hL] at hact
    have hmul := congrArg (R.matrix⁻¹.val.map R.field.val *ᵥ ·) hact
    have hBinv : R.matrix⁻¹.val.map R.field.val * R.matrix.val.map R.field.val = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec] at hmul
    have hm_eq : (m a).map TM.K.val = ((m a).map (ofHom incKF)).map R.field.val := by
      ext r c; rfl
    rw [hm_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul] at hmul
    have h_entry := congrFun hmul i
    have hRHS : ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val).map R.field.val *ᵥ
        Pi.single j 1) i = R.field.val ((R.matrix⁻¹.val * (m a).map (ofHom incKF) * R.matrix.val) i j) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hRHS] at h_entry
    change R.field.val _ = R.field.val _
    rw [← h_entry]
    by_cases hij : i = j
    · subst hij; simp only [Pi.single_eq_same, Matrix.diagonal_apply_eq]; rfl
    · simp [Pi.single_eq_of_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hm_conj_L (a : 𝓞 (P.E s)) :
      B_L_gl⁻¹.val * (m a).map (ofHom incK) * B_L_gl.val =
        Matrix.diagonal (fun τ ↦ incF (cmEmb τ a)) := by
    have h1 : (m a).map (ofHom incK) = ((m a).map (ofHom incKF)).map incF := by
      ext r c; rfl
    rw [h1, hB_inv_eq]
    change R.matrix⁻¹.val.map incF * ((m a).map (ofHom incKF)).map incF * R.matrix.val.map incF = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, hm_conj_F a]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hz_A_raw : letI := hModA
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m a).map (ofHom incK)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom TM.K L _ _ _ _
      S.principal.group A_L _ _ (𝓞 (P.E s)) _ S.action hModA (P.Φ s) _ _ U w m incK p_ext hp_ext hw
  obtain ⟨V_A, hV_A, w_sec, hz_A_lin, hz_A_any, hlat_A, hder_A, -⟩ := by
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA
    exact exists_linearChart_of_gl hz_A_raw B_L_gl
  let z_A : P.Φ s → Γ(A_L.left, V_A) := linearChart hV_A w_sec (pullChart p_ext w)
  let χA : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ incF (cmEmb τ a)
  let χB : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ α (incF (cmEmb τ a))
  let χtw : 𝓞 (P.E s) → P.Φ s → L := fun a τ ↦ incF (cmEmb τ (g a))
  have hz_A : letI := hModA
      IsLieChart A_L (genericBase L) V_A z_A (fun a ↦ Matrix.diagonal (χA a)) := by
    have hfn : (fun a : 𝓞 (P.E s) ↦ B_L_gl⁻¹.val * (m a).map (ofHom incK) * B_L_gl.val) =
        (fun a ↦ Matrix.diagonal (χA a)) := funext hm_conj_L
    exact hfn ▸ hz_A_lin
  have hz_tw_A : letI := hModA_tw
      IsLieChart A_L (genericBase L) V_A z_A (fun a ↦ Matrix.diagonal (χtw a)) := by
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    have h1 := hz_A_any hz_tw
    have hfn : (fun a : 𝓞 (P.E s) ↦
        B_L_gl⁻¹.val * (m (ringOfIntegersMap g.toRingHom a)).map (ofHom incK) * B_L_gl.val) =
        (fun a ↦ Matrix.diagonal (χtw a)) := by
      funext a; rw [hm_conj_L (ringOfIntegersMap g.toRingHom a)]; rfl
    exact hfn ▸ h1
  have hz_B_raw : letI := hModB
      IsLieChart B_L (genericBase L) (p_bc.left ⁻¹ᵁ V_A) (pullChart p_bc z_A)
        (fun a ↦ (Matrix.diagonal (χA a)).map (ofHom α.toRingHom)) :=
    @ERH.MarkedScaleEquivariance.isLieChart_pullChart_ringHom L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ V_A z_A
      (fun a ↦ Matrix.diagonal (χA a)) α.toRingHom p_bc hp_bc hz_A
  have hmB (a : 𝓞 (P.E s)) :
      (Matrix.diagonal (χA a)).map (ofHom α.toRingHom) = Matrix.diagonal (χB a) := by
    ext j i
    by_cases hji : j = i
    · subst hji; simp [χA, χB]
    · simp [hji]
  have hχ_sep : ∀ j : P.Φ s, j ≠ i₂ → ∃ a : 𝓞 (P.E s), χtw a j ≠ χtw a i₂ := by
    intro j hj
    obtain ⟨b, hb⟩ := New.Arakelov.pairwise_distinct_cmEmb_ringOfIntegers (E := P.E s)
      (Equiv.refl (P.Φ s)) (j, ()) (i₂, ()) (fun h ↦ hj (congrArg Prod.fst h))
    let a : 𝓞 (P.E s) := ringOfIntegersMap g.symm.toRingHom b
    refine ⟨a, fun heq ↦ hb ?_⟩
    have hval : (χtw a j : ℂ) = (χtw a i₂ : ℂ) := congrArg L.val heq
    have hga : (g (a : P.E s) : P.E s) = (b : P.E s) := by
      change g (g.symm (b : P.E s)) = (b : P.E s)
      exact g.apply_symm_apply _
    simpa [χtw, incF, cmEmb, scaledReciprocity_cmEmbedding, hga] using hval
  have hprim₁_A : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice A_L z_A ↔ IsIntegral ℤ c :=
    @primitive_eigenline_scaled_baseChange TM.K R.field L _ _ _ R.extendsModel le
      S.principal.group _ A_L _ (𝓞 (P.E s)) _ S.action hModA p_ext hp_ext _
      powers.relativeDimension (P.Φ s) _ _ U w m hw R.matrix V_A z_A hlat_A i₁ h_eig₁
  have hprim₂_A : ∀ c : L, c • Pi.single i₂ (1 : L) ∈ lieLattice A_L z_A ↔ IsIntegral ℤ c :=
    @primitive_eigenline_scaled_baseChange TM.K R.field L _ _ _ R.extendsModel le
      S.principal.group _ A_L _ (𝓞 (P.E s)) _ S.action hModA p_ext hp_ext _
      powers.relativeDimension (P.Φ s) _ _ U w m hw R.matrix V_A z_A hlat_A i₂ h_eig₂
  have hprim_B : ∀ c : L, c • Pi.single i₁ (1 : L) ∈ lieLattice B_L (pullChart p_bc z_A) ↔
      IsIntegral ℤ c :=
    @ERH.MarkedScaleEquivariance.primitive_eigenline_baseChange_of_ringEquiv L L _ _ _ _
      A_L B_L _ _ (𝓞 (P.E s)) _ hModA hModB (P.Φ s) _ _ V_A z_A
      (fun a ↦ Matrix.diagonal (χA a)) α.toRingEquiv p_bc hp_bc d hsmA hz_A i₁ hprim₁_A
  let Tmap : (P.Φ s → L) →ₗ[L] (P.Φ s → L) :=
    letI := hModB; letI := hModA_tw
    tangentMapₗ f₀ z_A hz_B_raw hz_tw_A (genDualBase_eq L)
  have hT_zero (j : P.Φ s) (hj : j ≠ i₂) : Tmap (Pi.single i₁ 1) j = 0 := by
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    obtain ⟨b, hb⟩ := hχ_sep j hj
    have hmul := ERH.MarkedScaleEquivariance.tangentMap_mulVec_of_smul f₀ hf₀_smul hz_B_raw
      hz_tw_A b (Pi.single i₁ 1)
    have hL : ((Matrix.diagonal (χA b)).map (ofHom α.toRingHom)).mulVec (Pi.single i₁ (1 : L)) =
        χB b i₁ • Pi.single i₁ 1 := by
      rw [hmB b]
      ext r
      by_cases hri : r = i₁
      · subst hri; simp [Matrix.mulVec_diagonal]
      · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne hri]
    have h_eq : χB b i₁ • Tmap (Pi.single i₁ 1) =
        (Matrix.diagonal (χtw b)).mulVec (Tmap (Pi.single i₁ 1)) := by
      calc χB b i₁ • Tmap (Pi.single i₁ 1)
          = Tmap (χB b i₁ • Pi.single i₁ 1) := (Tmap.map_smul _ _).symm
        _ = Tmap (((Matrix.diagonal (χA b)).map (ofHom α.toRingHom)).mulVec (Pi.single i₁ 1)) := by
            rw [← hL]
        _ = (Matrix.diagonal (χtw b)).mulVec (Tmap (Pi.single i₁ 1)) := hmul
    have hj_eq := congrFun h_eq j
    have hΦb : χB b i₁ = χtw b i₂ := hΦ_eq b
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hΦb] at hj_eq
    have hsub : (χtw b j - χtw b i₂) * Tmap (Pi.single i₁ 1) j = 0 := by linear_combination -hj_eq
    exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hb)
  let a₀ : L := Tmap (Pi.single i₁ 1) i₂
  have hT_single : Tmap (Pi.single i₁ 1) = a₀ • Pi.single i₂ 1 := by
    ext j
    by_cases hji : j = i₂
    · subst hji; simp [a₀]
    · simp [hT_zero j hji, Pi.single_eq_of_ne hji]
  have ha₀_int : IsIntegral ℤ a₀ := by
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    have h1 : Pi.single i₁ (1 : L) ∈ lieLattice B_L (pullChart p_bc z_A) := by
      simpa using (hprim_B 1).2 isIntegral_one
    have h2 : a₀ • Pi.single i₂ (1 : L) ∈ lieLattice A_L z_A := by
      rw [← hT_single]
      exact map_tangentMap_lieLattice_le f₀ hz_B_raw hz_tw_A ⟨Pi.single i₁ 1, h1, rfl⟩
    exact (hprim₂_A a₀).1 h2
  let a_O : 𝓞 L := ringOfIntegersMap α.symm.toRingHom ⟨a₀, ha₀_int⟩
  have ha_val : (a_O : L) = α.symm a₀ := rfl
  have hgeom (emb : L →ₐ[ℚ] ℂ) :
      let ρ := emb.comp (IntermediateField.inclusion le)
      let ρ' := (emb.comp α.symm.toAlgHom).comp (IntermediateField.inclusion le)
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      ∃ f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
          (Over.pullback (Arakelov.complexBase η')).obj S.principal.group,
        ∃ _ : IsAdditive f,
          Pic.pull f.left (S.principal.line.pull
            ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
            q • (S.principal.line.pull
              ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass ∧
          (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i₁ 1) =
            Pi.single i₂ (emb (a_O : L)) := by
    let emb₀ : L →ₐ[ℚ] ℂ := emb.comp α.symm.toAlgHom
    let ρ : R.field →ₐ[ℚ] ℂ := emb.comp (IntermediateField.inclusion le)
    let ρ' : R.field →ₐ[ℚ] ℂ := emb₀.comp (IntermediateField.inclusion le)
    let η : TM.K →+* ℂ := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
    let η' : TM.K →+* ℂ := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
    have hη_eq : η = (emb.comp (IntermediateField.inclusion extK)).toRingHom := rfl
    have hη'_eq : η' = (emb₀.comp (IntermediateField.inclusion extK)).toRingHom := rfl
    have hα_comp : (emb₀.comp α.toAlgHom).comp (IntermediateField.inclusion extK) =
        emb.comp (IntermediateField.inclusion extK) := by
      ext x; simp [emb₀]
    have hbase_p :
        Arakelov.complexBase emb₀.toRingHom ≫ intBaseOfRingHom α.toRingHom ≫ intBase TM.K L =
          Arakelov.complexBase η := by
      rw [hη_eq, ← specMap_comp_genericBase emb₀.toRingHom, Category.assoc,
        complexBase_comp_alpha_ext_eq extK α emb₀, hα_comp]
    have hbase_q :
        Arakelov.complexBase emb₀.toRingHom ≫ intBase TM.K L = Arakelov.complexBase η' := by
      rw [hη'_eq, ← specMap_comp_genericBase emb₀.toRingHom, Category.assoc,
        complexBase_comp_ext_eq extK emb₀]
    let B_ℂ := (Over.pullback (Arakelov.complexBase emb₀.toRingHom)).obj B_L
    let A_ℂ := (Over.pullback (Arakelov.complexBase emb₀.toRingHom)).obj A_L
    let c_B := (Over.mapPullbackAdj (Arakelov.complexBase emb₀.toRingHom)).counit.app B_L
    let c_A := (Over.mapPullbackAdj (Arakelov.complexBase emb₀.toRingHom)).counit.app A_L
    obtain ⟨e₁, e₂, hB_to_B, he₁_add, he₂_add, he₁_left, he₂_left, hhB_left⟩ :=
      exists_complexFibre_isos_of_integral_hom hbase_p hbase_q
        (IsGroupBaseChange.toInt hp_ext) (IsGroupBaseChange.toInt hp_bc)
    let f_ℂ : B_ℂ ⟶ A_ℂ := (Over.pullback (Arakelov.complexBase emb₀.toRingHom)).map f₀
    have hf_ℂ_counit : f_ℂ.left ≫ c_A.left = c_B.left ≫ f₀.left := by
      have hnat := (Over.mapPullbackAdj (Arakelov.complexBase emb₀.toRingHom)).counit.naturality f₀
      exact congrArg CommaMorphism.left hnat
    have hf_ℂ_add : IsAdditive f_ℂ := by
      let : ModuleObj ℤ A_L := New.instModuleObjInt
      let : ModuleObj ℤ B_L := New.instModuleObjInt
      have hc_B := IsGroupBaseChange.toInt
        (Variety.isGroupBaseChange_counit (O := ℤ) (Arakelov.complexBase emb₀.toRingHom) (A := B_L))
      have hc_A := IsGroupBaseChange.toInt
        (Variety.isGroupBaseChange_counit (O := ℤ) (Arakelov.complexBase emb₀.toRingHom) (A := A_L))
      let : ModuleObj ℤ B_ℂ := New.instModuleObjInt
      let : ModuleObj ℤ A_ℂ := New.instModuleObjInt
      have hnat_pt {U : Over (Spec (of ℂ))} (x : U ⟶ B_ℂ) :
          hc_A.pointEquiv (x ≫ f_ℂ) = hc_B.pointEquiv x ≫ f₀ := by
        apply Over.OverMorphism.ext
        rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply]
        change (x.left ≫ f_ℂ.left) ≫ c_A.left = (x.left ≫ c_B.left) ≫ f₀.left
        rw [Category.assoc, Category.assoc, hf_ℂ_counit]
      have hadd_pt {U : Over (Spec (of ℂ))} (x y : U ⟶ B_ℂ) :
          (x + y) ≫ f_ℂ = x ≫ f_ℂ + y ≫ f_ℂ := by
        apply hc_A.pointEquiv.injective
        rw [hnat_pt (x + y), map_add, map_add, AddMonObj.add_comp, hnat_pt x, hnat_pt y]
      have hzero_pt {U : Over (Spec (of ℂ))} : (0 : U ⟶ B_ℂ) ≫ f_ℂ = 0 := by
        apply hc_A.pointEquiv.injective
        rw [hnat_pt 0, map_zero, map_zero, AddMonObj.zero_comp]
      refine ⟨?_, ?_⟩
      · simpa [Hom.zero_def] using hzero_pt (U := 𝟙_ (Over (Spec (of ℂ))))
      · have h := hadd_pt (U := B_ℂ ⊗ B_ℂ)
          (CartesianMonoidalCategory.fst B_ℂ B_ℂ) (CartesianMonoidalCategory.snd B_ℂ B_ℂ)
        simpa [Hom.add_def, Category.assoc, CartesianMonoidalCategory.lift_map] using h
    let f : (Over.pullback (Arakelov.complexBase η)).obj S.principal.group ⟶
        (Over.pullback (Arakelov.complexBase η')).obj S.principal.group := e₁.hom ≫ f_ℂ ≫ e₂.hom
    have hf_add : IsAdditive f := inferInstance
    have hf_polar :
        Pic.pull f.left (S.principal.line.pull
          ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
          q • (S.principal.line.pull
            ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left).picClass := by
      rw [← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_comp]
      have hL : f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left =
          (e₁.hom.left ≫ c_B.left) ≫ (f₀.left ≫ p_ext.left) := by
        change (e₁.hom.left ≫ f_ℂ.left ≫ e₂.hom.left) ≫ _ = _
        rw [Category.assoc, Category.assoc, he₂_left, ← Category.assoc f_ℂ.left c_A.left,
          hf_ℂ_counit, Category.assoc, Category.assoc]
      have hR : ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left =
          (e₁.hom.left ≫ c_B.left) ≫ (p_bc.left ≫ p_ext.left) := by
        rw [← he₁_left, Category.assoc]
      calc Pic.pull (f.left ≫ ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left)
            S.principal.line.picClass
          = Pic.pull (e₁.hom.left ≫ c_B.left)
              (Pic.pull (f₀.left ≫ p_ext.left) S.principal.line.picClass) := by
            rw [hL, Pic.pull_comp]
        _ = Pic.pull (e₁.hom.left ≫ c_B.left)
              (q • Pic.pull (p_bc.left ≫ p_ext.left) S.principal.line.picClass) :=
            congrArg (Pic.pull (e₁.hom.left ≫ c_B.left))
              ((Pic.pull_picClass _ _).trans (hpol.trans (congrArg (q • ·) (Pic.pull_picClass _ _).symm)))
        _ = q • Pic.pull ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left
              S.principal.line.picClass := by
            rw [map_nsmul, ← Pic.pull_comp, ← hR]
    refine ⟨f, hf_add, hf_polar, ?_⟩
    let T := (R.reading ρ).periods
    let T' := (R.reading ρ').periods
    let Q := (R.reading ρ).tangentMap (R.reading ρ') f
    let e_B : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb₀.toRingHom) ⟶ B_L) :=
      hB_to_B.comp ((IsAddMonHom.addMonoidHom e₁.hom (𝟙_ _)).comp T.uniformisation.expMap)
    have he_B_left (z : P.Φ s → ℂ) :
        (e_B z).left = (T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_B.left :=
      hhB_left (T.uniformisation.expMap z ≫ e₁.hom)
    have he_B_hol : HolomorphicAt (fun z ↦ (e_B z).left) 0 := by
      have hfun : (fun z ↦ (e_B z).left) =
          fun z ↦ atGeneric T.uniformisation.expMap z ≫ (e₁.hom.left ≫ c_B.left) := by
        funext z
        rw [he_B_left]
        change ((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_B.left =
          (ValuativeArc.genericPt ≫ (T.uniformisation.expMap z).left) ≫ e₁.hom.left ≫ c_B.left
        have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by
          simp [ValuativeArc.genericPt]
        rw [hgp, Category.id_comp, Category.assoc]
      rw [hfun]
      exact (T.uniformisation.holomorphicAt 0).comp_hom _
    have hbase_emb_bc : Arakelov.complexBase emb₀.toRingHom ≫ intBaseOfRingHom α.toRingHom =
        Arakelov.complexBase emb.toRingHom := by
      change Spec.map (ofHom (emb₀.toRingHom.comp (algebraMap (𝓞 L) L))) ≫
          Spec.map (ofHom (ringOfIntegersMap α.toRingHom)) =
        Spec.map (ofHom (emb.toRingHom.comp (algebraMap (𝓞 L) L)))
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      ext x
      change emb (α.symm (α (x : L))) = emb (x : L)
      simp
    let e_A_src : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb.toRingHom) ⟶ A_L) :=
      letI := hModA; letI := hModB
      (hp_bc.pushAddEquiv hbase_emb_bc).toAddMonoidHom.comp e_B
    have he_A_src_left (z : P.Φ s → ℂ) : (e_A_src z).left = (e_B z).left ≫ p_bc.left := rfl
    have he_A_src_hol : HolomorphicAt (fun z ↦ (e_A_src z).left) 0 := by
      have hfun : (fun z ↦ (e_A_src z).left) = fun z ↦ (e_B z).left ≫ p_bc.left := funext he_A_src_left
      rw [hfun]
      exact he_B_hol.comp_hom _
    have he_A_src_w (l : P.Φ s) (z : P.Φ s → ℂ) :
        PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_src z).left =
          PointFn.ofSection (w l) (of ℂ)
            ((markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation z).left) := by
      rw [ofSection_pull (p := p_ext) (w l), he_A_src_left]
      have h1 : ((e_B z).left ≫ p_bc.left) ≫ p_ext.left =
          (T.uniformisation.expMap z).left ≫
            ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app S.principal.group).left := by
        rw [he_B_left]
        change ((((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_B.left) ≫
            p_bc.left) ≫ p_ext.left = _
        rw [Category.assoc, Category.assoc, Category.assoc]
        exact congrArg ((T.uniformisation.expMap z).left ≫ ·) he₁_left
      have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
        (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η))
        (T.uniformisation.expMap z)
      rw [h1]
      exact congrArg (PointFn.ofSection (w l) (of ℂ)) h2.symm
    have hder_B (r : P.Φ s) :
        fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_bc z_A r) (of ℂ) (e_B z).left) 0
            (Pi.single i₁ 1) =
          if r = i₁ then 1 else 0 := by
      have hfun : (fun z ↦ PointFn.ofSection (pullChart p_bc z_A r) (of ℂ) (e_B z).left) =
          fun z ↦ PointFn.ofSection (z_A r) (of ℂ) (e_A_src z).left := by
        funext z
        rw [ofSection_pull (p := p_bc) (z_A r), he_A_src_left]
      rw [hfun, hder_A emb.toRingHom e_A_src he_A_src_hol r (Pi.single i₁ 1)]
      have hchart_eq :
          chartDeriv (pullChart p_ext w) emb.toRingHom e_A_src (Pi.single i₁ 1) =
            R.matrix.val.map ρ *ᵥ Pi.single i₁ 1 := by
        funext l
        have hfl : (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_src z).left) =
            fun z ↦ PointFn.ofSection (w l) (of ℂ)
              ((markedExpMap (M := S.principal.model S.parallelogram) T.uniformisation z).left) :=
          funext (he_A_src_w l)
        change fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_src z).left) 0
          (Pi.single i₁ 1) = _
        rw [hfl]
        exact congrFun (T.deriv (Pi.single i₁ 1)) l
      rw [hchart_eq, Matrix.mulVec_mulVec]
      have hB_map : B_L_gl⁻¹.val.map emb.toRingHom = R.matrix⁻¹.val.map ρ := by
        ext r' c; rfl
      have hcancel : R.matrix⁻¹.val.map ρ * R.matrix.val.map ρ = 1 := by
        rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
          Matrix.map_one _ (map_zero _) (map_one _)]
      rw [hB_map, hcancel, Matrix.one_mulVec, Pi.single_apply]
    let e_A_dst : (P.Φ s → ℂ) →+ (Over.mk (Arakelov.complexBase emb₀.toRingHom) ⟶ A_L) :=
      (IsAddMonHom.addMonoidHom f₀ (Over.mk (Arakelov.complexBase emb₀.toRingHom))).comp e_B
    have hcomp_left (z : P.Φ s → ℂ) :
        (e_A_dst z).left ≫ p_ext.left =
          (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation (Q z)).left := by
      change ((e_B z).left ≫ f₀.left) ≫ p_ext.left = _
      rw [he_B_left]
      have h1 : (((T.uniformisation.expMap z ≫ e₁.hom).left ≫ c_B.left) ≫ f₀.left) ≫ p_ext.left =
          (T.uniformisation.expMap z ≫ f).left ≫
            ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left := by
        change (((T.uniformisation.expMap z).left ≫ e₁.hom.left) ≫ c_B.left) ≫ f₀.left ≫ p_ext.left =
          ((T.uniformisation.expMap z).left ≫ e₁.hom.left ≫ f_ℂ.left ≫ e₂.hom.left) ≫ _
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
          he₂_left, ← Category.assoc f_ℂ.left c_A.left, hf_ℂ_counit, Category.assoc]
      have hexp := (R.reading ρ).exp_tangentMap (R.reading ρ') f z
      have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
        (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η'))
        (T'.uniformisation.expMap (Q z))
      exact (h1.trans (by rw [← hexp]; rfl)).trans h2.symm
    have he_A_dst_hol : HolomorphicAt (fun z ↦ (e_A_dst z).left) 0 := by
      have hfun : (fun z ↦ (e_A_dst z).left) = fun z ↦ (e_B z).left ≫ f₀.left := rfl
      rw [hfun]
      exact he_B_hol.comp_hom _
    have hLHS (j : P.Φ s) :
        fderiv ℂ (fun z ↦ PointFn.ofSection (z_A j) (of ℂ) (e_A_dst z).left) 0 (Pi.single i₁ 1) =
          Q (Pi.single i₁ 1) j := by
      rw [hder_A emb₀.toRingHom e_A_dst he_A_dst_hol j (Pi.single i₁ 1)]
      have hchart_eq :
          chartDeriv (pullChart p_ext w) emb₀.toRingHom e_A_dst (Pi.single i₁ 1) =
            R.matrix.val.map ρ' *ᵥ Q (Pi.single i₁ 1) := by
        funext l
        have hfl : (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_dst z).left) =
            (fun y ↦ PointFn.ofSection (w l) (of ℂ)
              ((markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left)) ∘ Q := by
          funext z
          rw [ofSection_pull (p := p_ext) (w l), hcomp_left z]
          rfl
        change fderiv ℂ (fun z ↦ PointFn.ofSection (pullChart p_ext w l) (of ℂ) (e_A_dst z).left) 0
          (Pi.single i₁ 1) = _
        have hhol_T' : HolomorphicAt (fun y ↦
            (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left) 0 := by
          have hfun : (fun y ↦
              (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left) =
              fun y ↦ atGeneric T'.uniformisation.expMap y ≫
                ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app S.principal.group).left := by
            funext y
            have h2 := complexPointEquiv_left (M := S.principal.model S.parallelogram)
              (Variety.isGroupBaseChange_counit (A := S.principal.group) (O := ℤ) (Arakelov.complexBase η'))
              (T'.uniformisation.expMap y)
            have hgp : ValuativeArc.genericPt (O := ℂ) = 𝟙 (Spec (of ℂ)) := by
              simp [ValuativeArc.genericPt]
            refine h2.trans ?_
            change _ = (ValuativeArc.genericPt ≫ (T'.uniformisation.expMap y).left) ≫ _
            rw [hgp, Category.id_comp]
          rw [hfun]
          exact (T'.uniformisation.holomorphicAt 0).comp_hom _
        have h0U' : LandsIn (markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation 0).left U := by
          let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
          rw [map_zero]
          exact hw.zero_landsIn (specMap_comp_genericBase η')
        have hdiff_g : DifferentiableAt ℂ (fun y ↦ PointFn.ofSection (w l) (of ℂ)
            ((markedExpMap (M := S.principal.model S.parallelogram) T'.uniformisation y).left)) (Q 0) := by
          rw [map_zero]
          exact ((hhol_T' (PointFn.isRegularOn_ofSection (w l)) h0U').2).differentiableAt
        have hcomp_fd := (hdiff_g.hasFDerivAt.comp 0 Q.hasFDerivAt).fderiv
        rw [hfl, hcomp_fd, ContinuousLinearMap.comp_apply, map_zero]
        exact congrFun (T'.deriv (Q (Pi.single i₁ 1))) l
      rw [hchart_eq, Matrix.mulVec_mulVec]
      have hB_map : B_L_gl⁻¹.val.map emb₀.toRingHom = R.matrix⁻¹.val.map ρ' := by
        ext r c; rfl
      have hcancel : R.matrix⁻¹.val.map ρ' * R.matrix.val.map ρ' = 1 := by
        rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
          Matrix.map_one _ (map_zero _) (map_one _)]
      rw [hB_map, hcancel, Matrix.one_mulVec]
    let : ModuleObj (𝓞 (P.E s)) B_L := hModB
    let : ModuleObj (𝓞 (P.E s)) A_L := hModA_tw
    have hchain := fderiv_chart_comp_hom_eq_mulVec f₀ hz_B_raw hz_tw_A emb₀.toRingHom e_B he_B_hol
      (Pi.single i₁ 1)
    funext j
    have hchain_j := congrFun hchain j
    rw [← hLHS j]
    change fderiv ℂ (fun z ↦ PointFn.ofSection (z_A j) (of ℂ) ((e_B z ≫ f₀).left)) 0
      (Pi.single i₁ 1) = _
    rw [hchain_j]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hder_B]
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, mul_one, LinearMap.toMatrix'_apply]
      change emb₀ ((Tmap (Pi.single i₁ 1)) j) = (Pi.single i₂ (emb (a_O : L)) : P.Φ s → ℂ) j
      rw [hT_single]
      by_cases hji : j = i₂
      · subst hji; simp [emb₀, ha_val]
      · simp [Pi.single_eq_of_ne hji]
    · intro r _ hri; simp [hri]
    · intro h; exact absurd (Finset.mem_univ i₁) h
  -- Prove `(a_O : L) ≠ 0` automatically from `q ≠ 0` + `PolarizedReading.scaleRatio` at `L.val`!
  have ha_ne : (a_O : L) ≠ 0 := by
    intro h0
    let emb_id : L →ₐ[ℚ] ℂ := L.val
    obtain ⟨f, hadd, hpol_c, htan⟩ := hgeom emb_id
    have hsr := (R.reading (emb_id.comp (IntermediateField.inclusion le))).scaleRatio
      (R.reading ((emb_id.comp α.symm.toAlgHom).comp (IntermediateField.inclusion le)))
      powers f q hpol_c i₁ i₂ (emb_id (a_O : L)) htan
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero, zero_mul] at hsr
    have hpos : (q : ℝ) * ‖R.scale (emb_id.comp (IntermediateField.inclusion le)) i₁‖ ^ 2 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 hq)
        (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (R.nonzero _ _)))
    exact hpos hsr.symm
  exact ⟨a_O, ha_ne, hgeom⟩

/-- **Exact averaged log-scale difference on `ScaledReciprocity` from ONE arbitrary-degree `q ≥ 1`
integral polarized CM isogeny `f₀ : B_L ⟶ A_L` (ZERO `dual`, ZERO `∀ emb`, ZERO `tangentMap`,
ZERO `a ≠ 0` hypothesis!):** -/
theorem avg_log_scale_sub_of_scaledReciprocity_integral_cmIsogeny
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
    {A_L B_L : Over (Spec (of (𝓞 L)))} [AddObj A_L] [AddObj B_L]
    {d : ℕ} (hsmA : SmoothOfRelativeDimension d A_L.hom)
    (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
    (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
    {p_ext : (Over.map (letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra;
      intBase TM.K L)).obj A_L ⟶ S.principal.group}
    (hp_ext : letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra
      letI := S.action; letI := hModA
      IsGroupBaseChange (intBase TM.K L) (R := 𝓞 (P.E s)) p_ext)
    {p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L}
    (hp_bc : letI := hModA; letI := hModB
      IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
    (f₀ : B_L ⟶ A_L) [IsAdditive f₀]
    (hf₀_smul : letI := hModB; letI := hModA_tw
      ∀ {T : Over (Spec (of (𝓞 L)))} (a : 𝓞 (P.E s)) (y : T ⟶ B_L), (a • y) ≫ f₀ = a • (y ≫ f₀))
    (hz_tw : letI := hModA_tw
      IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
        (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
          (ofHom (IntermediateField.inclusion (R.extendsModel.trans le)).toRingHom)))
    (q : ℕ) (hq : q ≠ 0)
    (hpol : (S.principal.line.pull (f₀.left ≫ p_ext.left)).picClass =
      q • (S.principal.line.pull (p_bc.left ≫ p_ext.left)).picClass)
    (i₁ i₂ : P.Φ s)
    (h_eig₁ : ∀ y : R.field,
      Pi.single i₁ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (h_eig₂ : ∀ y : R.field,
      Pi.single i₂ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range)
    (hΦ_eq : ∀ a : 𝓞 (P.E s),
      α ((IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₁ (a : P.E s))) =
        (IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₂ (g (a : P.E s)))) :
    ∃ a : 𝓞 L, (a : L) ≠ 0 ∧
      let μ (ρ : R.field →ₐ[ℚ] ℂ) (r : P.Φ s) := Real.log (‖R.scale ρ r‖ ^ 2)
      avgOverComplexEmbs R.field (fun ρ ↦ μ ρ i₂) - avgOverComplexEmbs R.field (fun ρ ↦ μ ρ i₁) =
        Real.log q - 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a : L) : ℝ)| := by
  obtain ⟨a, ha_ne, hgeom⟩ :=
    exists_scaledReciprocity_polarizedHom_rows_of_integral_cmIsogeny S powers hw R le α g hsmA
      hModA hModB hModA_tw hp_ext hp_bc f₀ hf₀_smul hz_tw q hq hpol i₁ i₂ h_eig₁ h_eig₂ hΦ_eq
  refine ⟨a, ha_ne, ?_⟩
  let inc := IntermediateField.inclusion le
  let r : Equiv.Perm (L →ₐ[ℚ] ℂ) :=
    { toFun := fun emb ↦ emb.comp α.symm.toAlgHom
      invFun := fun emb ↦ emb.comp α.toAlgHom
      left_inv := fun emb ↦ by ext x; simp
      right_inv := fun emb ↦ by ext x; simp }
  let μ (v : P.Φ s) (ρ : R.field →ₐ[ℚ] ℂ) : ℝ := Real.log (‖R.scale ρ v‖ ^ 2)
  have hpt (emb : L →ₐ[ℚ] ℂ) :
      Real.log (‖emb (a : L)‖ ^ 2) + μ i₂ ((r emb).comp inc) = Real.log q + μ i₁ (emb.comp inc) := by
    obtain ⟨f, hadd, hpol_c, haxis⟩ := hgeom emb
    have heqn := (R.reading (emb.comp inc)).scaleRatio (R.reading ((r emb).comp inc))
      powers f q hpol_c i₁ i₂ (emb (a : L)) haxis
    simpa only [μ,
      Real.log_mul (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 ((map_ne_zero emb).2 ha_ne)))
        (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (R.nonzero _ _))),
      Real.log_mul (Nat.cast_ne_zero.2 hq)
        (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (R.nonzero _ _)))] using congrArg Real.log heqn
  have havg := congrArg (avgOverComplexEmbs L) (funext hpt)
  change avgOverComplexEmbs L ((fun e ↦ Real.log (‖e (a : L)‖ ^ 2)) + fun e ↦ μ i₂ ((r e).comp inc)) =
    avgOverComplexEmbs L ((fun _ ↦ Real.log (q : ℝ)) + fun e ↦ μ i₁ (e.comp inc)) at havg
  have hreindex : avgOverComplexEmbs L (fun e ↦ μ i₂ ((r e).comp inc)) =
      avgOverComplexEmbs L (fun e ↦ μ i₂ (e.comp inc)) :=
    congrArg (· / (Module.finrank ℚ L : ℝ)) (Equiv.sum_comp r (fun e ↦ μ i₂ (e.comp inc)))
  rw [New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_add, New.avgOverComplexEmbs_const,
    hreindex, ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq ha_ne,
    New.avgOverComplexEmbs_comap le (μ i₂), New.avgOverComplexEmbs_comap le (μ i₁)] at havg
  linarith

end ScaledPolarizedTwists

/-! ## §4. Ultimate Dual-Chart-Free, `h_cyc`-Free, `hostVariety`-Free Eventual-Stage Callers -/

section UltimateScaledEndpoints

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Ultimate dual-chart-free, `cube_fib`-free, `h_cyc`-free, `h_rows`-free, `HasHeight`-free,
`e_prod`-free, `hostVariety`-free eventual-stage `ERH.HasOneSidedConjugateDatum` caller:**
Simultaneously eliminates ALL of:
* `cube_fib`, `law : ParallelogramLaw`, & `CubeLaw` (`MarkedThetaPowersCube`),
* `dual` & `integ` & `hL1` (`MarkedScaledReciprocity`),
* `h_cyc_K`, `h_rows`, & `stageDiscrCorrection` (unconditional `scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive` via `IntegralCMStageCyclicLie`), AND
* `HasHeight`, `HasProjEmbedding`, `e_prod`, & all 8 host-variety binders `(A_F, ..., hu₀_L)`
  (`faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety`)! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_primitive
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (Arakelov.complexBase σ_bot)).obj (ERH.BottomCMModel.bottomCMVariety P) ⟶
      M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt
      (ERH.BottomCMModel.bottomCMVariety P) _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          (∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s, R.HasAxisComparisons i₀ j) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ i, avgOverComplexEmbs F (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, h_eig, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let R := S.scaledReciprocity (powers s) (hvac s) hw
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) i := Real.log (‖R.scale η i‖ ^ 2)
      have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_primitive
        S (powers s) hw R h_eig
      have hstage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_bottomCMVariety
        M_bot σ_bot hp_0 S (powers s)
      have hdet := R.detHeight (powers s) hw
      have hcombined : ∑ i, avgOverComplexEmbs R.field (fun η ↦ μ η i) =
          2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
        refine hdet.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨fun i ↦ ?_, R.raw⟩⟩
      exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
        P s M_bot hAvg μ
        (fun a b ↦ (R.equal_average (powers s) (rows a)).trans
          (R.equal_average (powers s) (rows b)).symm)
        hcombined i
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

/-- **Orbit-telescoping upgrade of `eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_primitive`:**
ALSO eliminates the arithmetic norm identity `|Nm(a)| ^ 2 = q ^ [L : ℚ]` via `TateReciprocity.scaledReciprocity_hasAxisComparisons_of_perm`! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (Arakelov.complexBase σ_bot)).obj (ERH.BottomCMModel.bottomCMVariety P) ⟶
      M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt
      (ERH.BottomCMModel.bottomCMVariety P) _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          (∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let ρ := emb.comp (IntermediateField.inclusion le)
                let ρ' := (r emb).comp (IntermediateField.inclusion le)
                let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                ∃ f : (Over.pullback (Arakelov.complexBase η)).obj (D₀ s).group ⟶
                    (Over.pullback (Arakelov.complexBase η')).obj (D₀ s).group,
                  ∃ hadd : IsAdditive f,
                    letI := hadd
                    Pic.pull f.left ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (Arakelov.complexBase η')).counit.app (D₀ s).group).left).picClass =
                      q • ((D₀ s).line.pull
                        ((Over.mapPullbackAdj (Arakelov.complexBase η)).counit.app (D₀ s).group).left).picClass ∧
                    (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
                      Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_primitive
    P TM D₀ u lat powers hvac M_bot hAvg σ_bot hp_0 (s₁ := s₁) fun s hs ↦ ?_
  obtain ⟨action, cm, U, w, m, hw, h_eig, i₀, rows⟩ := h_geom s hs
  let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  let S : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨D₀ s, action, law, u s, lat s, cm, (powers s).signedDivisor (lat s) law⟩
  let R := S.scaledReciprocity (powers s) (hvac s) hw
  refine ⟨action, cm, U, w, m, hw, h_eig, i₀, fun j ↦ ?_⟩
  obtain ⟨L, _, le, r, π, q, a, hπj, hq, ha, hnorm_orb, hgeom⟩ := rows j
  simpa [hπj] using scaledReciprocity_hasAxisComparisons_of_perm R (powers s) le r π q hq a ha
    hnorm_orb hgeom i₀

/-- **Generic-fibre CM-twist upgrade of `eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_primitive`:**
ALSO eliminates `∀ emb`, `tangentMap`, `a`, and `|Nm(a)|² = 1` via `scaledReciprocity_hasAxisComparisons_of_genericFibre_cmTwist`! -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_genericFibre_cmTwist
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (Arakelov.complexBase σ_bot)).obj (ERH.BottomCMModel.bottomCMVariety P) ⟶
      M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt
      (ERH.BottomCMModel.bottomCMVariety P) _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          (∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
              (α : L ≃ₐ[ℚ] L) (g : P.E s ≃ₐ[P.F] P.E s)
              (A_L B_L : Over (Spec (of (𝓞 L)))) (_ : AddObj A_L) (_ : AddObj B_L)
              (_ : UniversallyClosed A_L.hom) (_ : UniversallyClosed B_L.hom)
              (d : ℕ) (_ : SmoothOfRelativeDimension d A_L.hom)
              (_ : SmoothOfRelativeDimension d B_L.hom)
              (hModA : ModuleObj (𝓞 (P.E s)) A_L) (hModB : ModuleObj (𝓞 (P.E s)) B_L)
              (hModA_tw : ModuleObj (𝓞 (P.E s)) A_L)
              (p_ext : (Over.map (letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra;
                intBase T.K L)).obj A_L ⟶ (D₀ s).group)
              (_ : letI := (IntermediateField.inclusion (R.extendsModel.trans le)).toAlgebra
                letI := action; letI := hModA
                IsGroupBaseChange (intBase T.K L) (R := 𝓞 (P.E s)) p_ext)
              (p_bc : (Over.map (intBaseOfRingHom α.toRingHom)).obj B_L ⟶ A_L)
              (_ : letI := hModA; letI := hModB
                IsGroupBaseChange (intBaseOfRingHom α.toRingHom) (R := 𝓞 (P.E s)) p_bc)
              (X : Over (Spec (of L))) (_ : AddObj X) (_ : ModuleObj (𝓞 (P.E s)) X)
              (p_X : (Over.map (genericBase L)).obj X ⟶ B_L)
              (q_X : (Over.map (genericBase L)).obj X ⟶ A_L),
              (letI := hModB; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) p_X) ∧
              (letI := hModA_tw; IsGroupBaseChange (R := 𝓞 (P.E s)) (genericBase L) q_X) ∧
              (letI := hModA_tw;
                IsLieChart A_L (genericBase L) (p_ext.left ⁻¹ᵁ U) (pullChart p_ext w)
                  (fun a ↦ (m (ringOfIntegersMap g.toRingHom a)).map
                    (ofHom (IntermediateField.inclusion (R.extendsModel.trans le)).toRingHom))) ∧
              ((D₀ s).line.pull (q_X.left ≫ p_ext.left)).picClass =
                ((D₀ s).line.pull (p_X.left ≫ p_bc.left ≫ p_ext.left)).picClass ∧
              ∀ a : 𝓞 (P.E s),
                α ((IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R i₀ (a : P.E s))) =
                  (IntermediateField.inclusion le) (scaledReciprocity_cmEmbedding hw R j (g (a : P.E s)))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_bottomCMVariety_and_primitive
    P TM D₀ u lat powers hvac M_bot hAvg σ_bot hp_0 (s₁ := s₁) fun s hs ↦ ?_
  obtain ⟨action, cm, U, w, m, hw, h_eig, i₀, rows⟩ := h_geom s hs
  let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  let S : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨D₀ s, action, law, u s, lat s, cm, (powers s).signedDivisor (lat s) law⟩
  let R := S.scaledReciprocity (powers s) (hvac s) hw
  refine ⟨action, cm, U, w, m, hw, h_eig, i₀, fun j ↦ ?_⟩
  obtain ⟨L, _, le, α, g, A_L, B_L, _, _, _, _, d, hsmA, hsmB, hModA, hModB, hModA_tw,
    p_ext, hp_ext, p_bc, hp_bc, X, _, _, p_X, q_X, hp_X, hq_X, hz_tw, hpol, hΦ_eq⟩ := rows j
  exact scaledReciprocity_hasAxisComparisons_of_genericFibre_cmTwist S (powers s) hw R le α g
    hsmA hsmB hModA hModB hModA_tw hp_ext hp_bc hp_X hq_X hz_tw hpol i₀ j (h_eig i₀) (h_eig j) hΦ_eq

end UltimateScaledEndpoints

end ERH.MarkedScaledGenericTwist

end



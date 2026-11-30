import Lib.Shimura.AbelianScheme.EtaleChartChange
import Lib.GroupScheme.Tate.FormalInverse
import Lib.Shimura.WeakNeron.TorsionPolarization.ProjectiveCoordinates
import New.Derivatives.Vacuum.IntegralModelChartSeries
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import New.Derivatives.Vacuum.MarkedTangentFrameDescent
import New.Derivatives.Vacuum.TameThetaSpecialization
import New.Derivatives.Sharpness.CubicalLevelSections
import New.Reduction.PhysicalCMModel
import New.Derivatives.Vacuum.MarkedSignedClearedChart
import Lib.Shimura.WeakNeron.TorsionPolarization.AffineSection
import New.Derivatives.Vacuum.PrimitiveChartExists
import Lib.CM.Colmez.PeriodChartChange
import Lib.General.Algebra.RationalEigenframe

/-! # Integral tangent vectors in the CM directions of the marked exponential -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Arakelov Matrix
open scoped Classical MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}

/-- Clear a rational tangent vector into the integral Lie lattice, in a generic
chart of the given smooth model. -/
private theorem exists_multiple_in_lattice {F : IntermediateField ℚ ℂ} [NumberField F]
    {A : Over (Spec (.of (𝓞 F)))} [AddObj A] {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left,V)}
    {m : O → Matrix ι ι F} {n : ℕ} (dim : SmoothOfRelativeDimension n A.hom)
    (chart : IsLieChart A (genericBase F) V z m) (v : ι → F) :
    ∃ c : F, c ≠ 0 ∧ c • v ∈ lieLattice A z := by
  obtain ⟨d, hd, hmem⟩ := ERH.exists_single_mem_lieLattice_of_smooth dim chart
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) v
  choose r hr using hb
  have hdF : (d : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd
  have hbF : ((b.val : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero b.2)
  refine ⟨(d : F) * (b.val : F), mul_ne_zero hdF hbF, ?_⟩
  have eq : ((d : F) * (b.val : F)) • v = ∑ i, r i • (Pi.single i (d : F) : ι → F) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, Algebra.smul_def, hr]
      change _ = ((b.val : F) * v j) * (d : F)
      ring
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  exact eq ▸ Submodule.sum_mem _ (fun i _ ↦ (lieLattice A z).smul_mem (r i) (hmem i))

/-- On the chosen integral model, integral dual-number points in a common chart
realize nonzero multiples of all the marked complex tangent directions. -/
theorem PhysicalCMFibre.IntegralModel.exists_integralTangentDirections {D : PhysicalCMFibre P s}
    (M : D.IntegralModel) :
    let G := M.stage
    letI := G.action
    let π := ((Over.mapPullbackAdj (complexBase M.F.val.toRingHom)).counit.app G.principal.group).left
    ∃ (V : G.principal.group.left.Opens) (z : Fin (Fintype.card (P.Φ s)) → Γ(G.principal.group.left,V))
      (m : 𝓞 (P.E s) → Matrix _ _ M.F), IsLieChart G.principal.group (genericBase M.F) V z m ∧
      ∀ τ : P.Φ s, ∃ (t : ℂ) (y : Over.mk (intDualBase M.F) ⟶ G.principal.group),
        t ≠ 0 ∧ IsIntegralTangent G.principal.group y ∧
        ∀ i, ((lieCoords G.principal.group z y i : M.F) : ℂ) =
          fderiv ℂ (fun w ↦ PointFn.ofSection (z i) _ (atGeneric G.uniformisation.expMap w ≫ π))
            0 (Pi.single (τ, ()) t) := by
  classical
  intro G π
  let := G.action
  obtain ⟨V, z, m, charts⟩ := exists_isLieChart (O := 𝓞 (P.E s)) M.dimension (genericBase M.F)
  have hz : IsLieChart G.principal.group (genericBase M.F) V z m := by
    simpa using (charts (φ := 𝟙 _) (t := genericBase M.F) (by simp))
  have base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) (complexBase M.F.val.toRingHom)
  let F (a : 𝓞 (P.E s)) : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun j ↦ Φ j.1 (a : P.E s) • ContinuousLinearMap.proj j
  obtain ⟨T, deriv, intertwine⟩ := G.uniformisation.exists_lieChartDerivative
    (F := F) G.complexCM (charts (specMap_comp_genericBase M.F.val.toRingHom)) base (by simp)
  refine ⟨V, z, m, hz, fun τ ↦ ?_⟩
  let e : P.Φ s × Unit → ℂ := Pi.single (τ, ()) 1
  have diagonal (a : 𝓞 (P.E s)) : F a e = Φ τ (a : P.E s) • e := by
    ext ⟨j, u⟩
    cases u
    by_cases eq : j = τ
    · subst j; simp [F, e]
    · simp [F, e, eq]
  have ev (a : 𝓞 (P.E s)) :
      (m a).map M.F.val.toRingHom *ᵥ T e = Φ τ (a : P.E s) • T e := by
    exact (intertwine a e).symm.trans ((congrArg T (diagonal a)).trans (T.map_smul _ _))
  obtain ⟨v, c, hc, read⟩ := exists_rational_multiple_of_eigen (fun a ↦ m a)
    (fun a ↦ M.typeEmbedding τ (a : P.E s)) (T e)
    (by intro h; have he := T.injective (h.trans T.map_zero.symm); simpa [e] using congrFun he (τ, ()))
    (fun a i ↦ congrFun (ev a) i) (by
      intro w hw
      let b := T.symm w
      have weight (a : 𝓞 (P.E s)) : F a b = Φ τ (a : P.E s) • b := by
        apply T.injective
        rw [intertwine, map_smul, T.apply_symm_apply]
        exact funext (hw a)
      refine ⟨b (τ, ()), ?_⟩
      rw [← T.map_smul]
      conv_lhs => rw [← T.apply_symm_apply w]
      apply congrArg T
      funext ⟨j, u⟩
      cases u
      by_cases h : j = τ
      · subst j; simp [e, b]
      · obtain ⟨a, ha⟩ := exists_distinguishing_integer (P := P) (s := s) h
        have wj := congrFun (weight a) (j, ())
        change Φ j (a : P.E s) * b (j, ()) = Φ τ (a : P.E s) * b (j, ()) at wj
        have zero := (mul_eq_zero.mp (sub_mul (Φ j (a : P.E s)) (Φ τ (a : P.E s)) (b (j, ())) ▸ sub_eq_zero.mpr wj)).resolve_left (sub_ne_zero.mpr ha)
        simpa [e, h] using zero)
  obtain ⟨d, hd, hmem⟩ := exists_multiple_in_lattice M.dimension hz v
  obtain ⟨y, hy, coords⟩ := (mem_lieLattice_iff G.principal.group z hz).mp hmem
  refine ⟨(d : ℂ) * c, y, mul_ne_zero (M.F.val.toRingHom.injective.ne hd) hc, hy, fun i ↦ ?_⟩
  rw [← deriv, coords]
  have single : Pi.single (τ, ()) ((d : ℂ) * c) = ((d : ℂ) * c) • e := by
    ext j
    by_cases h : j = (τ, ())
    · subst j; simp [e]
    · simp [e, h]
  rw [single, map_smul, Pi.smul_apply]
  change (M.F.val.toRingHom (d * v i)) = (d : ℂ) * c * (T e i)
  rw [map_mul, mul_assoc]
  exact congrArg ((d : ℂ) * ·) (read i).symm

/-- An integral tangent point realizing the derivative in one étale chart
realizes the complex first jet on every regular germ at the marked origin. -/
private theorem isJet_of_tangentCoordinates {K : IntermediateField ℚ ℂ} [NumberField K]
    {A : Over (Spec (.of (𝓞 K)))} [AddObj A] {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left,V)} {m : O → Matrix ι ι K}
    (hz : IsLieChart A (genericBase K) V z m)
    {W : Type} [FinComplexSpace W] (e : W →+ (Over.mk (complexBase K.val.toRingHom) ⟶ A))
    (hol : HolomorphicAt (fun v ↦ (e v).left) 0) (v : W) (y : Over.mk (intDualBase K) ⟶ A)
    (hy : IsIntegralTangent A y)
    (coords : ∀ i, ((lieCoords A z y i : K) : ℂ) =
      fderiv ℂ (fun w ↦ PointFn.ofSection (z i) _ (e w).left) 0 v) :
    IsJet (fun w ↦ (e w).left) 0 (LinearMap.applyₗ v)
      (specMap (dualMap K.val.toRingHom) ≫ (genericTangent A y).left) := by
  obtain ⟨t, ht, x, jet, hx, deriv⟩ := exists_tangent_of_jet (O := O) K.val.toRingHom e hol v
  let ht' : Spec.map ((𝟙 (CommRingCat.of K) ≫ CommRingCat.ofHom K.val.toRingHom) ≫
      CommRingCat.ofHom (TrivSqZeroExt.inlHom ℂ ℂ)) ≫ genericBase K = t := by simpa using ht
  have eq := eq_tangentOf hz ht' hx
  have coordEq : (fun i ↦ (tangentCoords z x i).snd) = K.val.toRingHom ∘ lieCoords A z y :=
    funext fun i ↦ (deriv z hz i).trans (coords i).symm
  rw [coordEq, tangentOf_baseChange K.val.toRingHom hz (genDualBase_eq K) ht'] at eq
  have gen := eq_tangentOf hz (genDualBase_eq K) (hy.isInfinitesimal_genericTangent)
  change genericTangent A y = tangentOf hz (genDualBase_eq K) (lieCoords A z y) at gen
  rw [← gen] at eq
  have proj : x.left = specMap (dualMap K.val.toRingHom) ≫ (genericTangent A y).left :=
    congrArg CommaMorphism.left eq
  rw [← proj]
  exact jet

section FieldCoordinates

open CategoryTheory.Limits New.Variety ERH.VacuumDescent

open CommRingCat in
/-- The comparison to the number-field fibre as a base change of the underlying
additive groups, using integer multiplication on their points. -/
abbrev NumberFieldGroupComparison
    {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (of K))} [AddObj A]
    {A' : Over (Spec (of ℂ))} [IsAbelianScheme A']
    (π : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ A) :=
  IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) π

open CommRingCat in
private theorem numberFieldGroupComparison_of_order
    {K O : Type} [Field K] [Algebra K ℂ] [Ring O]
    {A : Over (Spec (of K))} [AddObj A] [ModuleObj O A]
    {A' : Over (Spec (of ℂ))} [IsAbelianScheme A'] [ModuleObj O A']
    {π : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ A}
    (h : IsGroupBaseChange (R := O) (specMap (algebraMap K ℂ)) π) :
    NumberFieldGroupComparison π := by
  have cart := h.isPullback
  let points (Y : Over (Spec (of ℂ))) := (h.pointEquiv (T := Y)).toLinearMap.toAddMonoidHom
  let : ModuleObj ℤ A := New.instModuleObjInt
  let : ModuleObj ℤ A' := New.instModuleObjInt
  exact ⟨cart, fun {Y} ↦ (points Y).toIntLinearMap.isLinear⟩

open Arakelov New.MarkedFrame CommRingCat PointFn in
/-- The integral model's marked CM eigenchart gives a rational tangent on the
number-field fibre at its inverse-period scale, before choosing a theta model. -/
theorem IntegralCMStage.rationalLieVectors_of_periodChart
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    {V : G.principal.group.left.Opens} {z : P.Φ s × Unit → Γ(G.principal.group.left,V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s × Unit) (P.Φ s × Unit) (of K)}
    (hz : letI := G.action; IsLieChart G.principal.group (genericBase K) V z m)
    (hm : ∀ a, (m a).map K.val.toRingHom = Matrix.diagonal (fun j ↦ Φ j.1 (a : P.E s))) :
    let f := genericBase K
    let A := G.principal.group
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    let t (i : P.Φ s × Unit) := (chartDeriv z K.val.toRingHom e (Pi.single i 1) i)⁻¹
    ∃ π : (Over.map (specMap (algebraMap K ℂ))).obj ((Over.pullback (CubicalFibreModel.complexBase K.val.toRingHom)).obj A) ⟶ (Over.pullback f).obj A,
      NumberFieldGroupComparison π ∧
      π.left ≫ pullback.fst A.hom f = ((Over.mapPullbackAdj (CubicalFibreModel.complexBase K.val.toRingHom)).counit.app A).left ∧
      ∀ i, t i ≠ 0 ∧ IsRationalLieVector G.uniformisation π (Pi.single i (t i)) := by
  intro f A e t
  let : ModuleObj (𝓞 (P.E s)) A := G.action
  let σ := K.val.toRingHom
  let b := CubicalFibreModel.complexBase σ
  let : ModuleObj (𝓞 (P.E s)) ((Over.pullback b).obj A) :=
    New.instModuleObjObjOverSchemePullback b
  let : ModuleObj (𝓞 (P.E s)) ((Over.pullback f).obj A) :=
    New.instModuleObjObjOverSchemePullback f
  let U := G.uniformisation
  let ρ := (Over.mapPullbackAdj f).counit.app A
  have bc := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) b
  have proj (v) : (e v).left = atGeneric U.expMap v ≫ ((Over.mapPullbackAdj b).counit.app A).left :=
    complexPointEquiv_left _ _
  have hol : HolomorphicAt (fun v ↦ (e v).left) 0 := by
    rw [funext proj]
    exact (U.holomorphicAt 0).comp_hom _
  have imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 := by
    rw [funext proj]
    exact U.isHolomorphicImmersionAt_of_isPullback bc.isPullback 0
  let D := chartDeriv z σ e
  have off (i j : P.Φ s × Unit) (h : j ≠ i) : D (Pi.single i 1) j = 0 := by
    obtain ⟨a,ha⟩ := pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl _) i j (Ne.symm h)
    have act : cmActionFock (P.E s) Unit a (Pi.single i 1) = Φ i.1 (a : P.E s) • Pi.single i 1 := by
      ext l
      by_cases hl : l = i <;> simp [hl]
    have eq := congrFun (fderiv_chart_of_equivariant hz σ e hol a
      (cmActionFock (P.E s) Unit a) (G.cm_marked a) (Pi.single i 1)) j
    rw [act,hm a,Matrix.mulVec_diagonal] at eq
    simp only [ContinuousLinearMap.map_smul, smul_eq_mul] at eq
    exact (mul_eq_zero.mp (sub_mul _ _ _ |>.trans (sub_eq_zero.mpr eq))).resolve_left (sub_ne_zero.mpr ha)
  have nz (i : P.Φ s × Unit) : D (Pi.single i 1) i ≠ 0 := by
    intro h
    have hzero : D (Pi.single i 1) = D 0 := by
      rw [map_zero]
      ext j
      by_cases eq : j = i
      · simpa [eq] using h
      · exact off i j eq
    have impossible := congrFun ((chartDeriv_injective hz σ e imm) hzero) i
    simp at impossible
  obtain ⟨π,hπ,hf⟩ := ModelDescent.factor_linear_base_change (specMap σ) f
    (ModelDescent.spMap_comp_eq rfl) bc
  have hπZ : NumberFieldGroupComparison π :=
    numberFieldGroupComparison_of_order (O := 𝓞 (P.E s)) hπ
  have intBC := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) f
  have genChart : IsLieChart ((Over.pullback f).obj A) (𝟙 _) (ρ.left ⁻¹ᵁ V) (pullChart ρ z) m := by
    apply IsLieChart.baseChange intBC
    simpa using hz
  have h₀ : LandsIn (0 : 𝟙_ _ ⟶ (Over.pullback f).obj A).left (ρ.left ⁻¹ᵁ V) :=
    genChart.zero_landsIn (φ := 𝟙 _) (by simp)
  refine ⟨π,hπZ,hf,fun i ↦ ⟨inv_ne_zero (nz i),?_⟩⟩
  apply isRationalLieVector_of_coords U hπZ genChart.isEtaleChart h₀ _ (Pi.single i 1)
  intro j
  have eq (v) : ofSection ((pullChart ρ z) j) (of ℂ) (atGeneric U.expMap v ≫ π.left) =
      ofSection (z j) (of ℂ) (e v).left := by
    change ofSection (ρ.left.app V (z j)) _ _ = _
    rw [ofSection_pull,Category.assoc,show π.left ≫ ρ.left = _ from hf,← proj]
  rw [funext eq]
  change D (Pi.single i (t i)) j = σ ((Pi.single i 1 : _ → K) j)
  have scale : (Pi.single i (t i) : _ → ℂ) = t i • Pi.single i 1 := by
    ext l
    by_cases hl : l = i <;> simp [hl]
  rw [scale,map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hj : j = i
  · subst j
    rw [Pi.single_eq_same,map_one]
    exact inv_mul_cancel₀ (nz i)
  · rw [off _ _ hj,Pi.single_eq_of_ne hj,map_zero,mul_zero]

open Arakelov New.MarkedFrame CommRingCat MvPowerSeries in
/-- An affine chart of the number-field fibre read on the actual scaled
exponential, with its descended centred parameters and nonsingular Jacobian. -/
def IntegralCMStage.HasFieldCoordinates
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    (t : P.Φ s × Unit → ℂ) : Prop :=
    let f := genericBase K
    let A := G.principal.group
    let Aₖ := (Over.pullback f).obj A
    let A' := (Over.pullback (CubicalFibreModel.complexBase K.val.toRingHom)).obj A
    ∃ (π : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ Aₖ)
      (W : Aₖ.left.Opens) (u : P.Φ s → Γ(Aₖ.left,W))
      (x : Spec (of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ A'.left)
      (X : P.Φ s → MvPowerSeries (P.Φ s) K),
      NumberFieldGroupComparison π ∧
      π.left ≫ pullback.fst A.hom f = ((Over.mapPullbackAdj (CubicalFibreModel.complexBase K.val.toRingHom)).counit.app A).left ∧
      IsAffineOpen W ∧ IsEtaleChart Aₖ.hom W u ∧ LandsIn (0 : 𝟙_ _ ⟶ Aₖ).left W ∧
      IsTaylorPoint (fun w ↦ atGeneric G.uniformisation.expMap (t * w)) x ∧
      (∀ j, (X j).map K.val.toRingHom = rename Prod.fst (rationalChartSeries u π x j)) ∧
      (∀ j, constantCoeff (X j) = 0) ∧
      IsUnit (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (X i)).det

open Arakelov New.MarkedFrame CommRingCat PointFn MvPowerSeries in
/-- Construct affine formal parameters over the stage field at the canonical
period scales, with an invertible linear term. The power series are read on
the Taylor point of the fixed uniformisation. -/
theorem IntegralCMStage.fieldCoordinates_of_periodChart
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K] (G : IntegralCMStage P s K)
    {V : G.principal.group.left.Opens} {z : P.Φ s × Unit → Γ(G.principal.group.left,V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s × Unit) (P.Φ s × Unit) (of K)}
    (hz : letI := G.action; IsLieChart G.principal.group (genericBase K) V z m)
    (hm : ∀ a, (m a).map K.val.toRingHom = Matrix.diagonal (fun j ↦ Φ j.1 (a : P.E s)))
    (i_cm : (Over.pullback (CubicalFibreModel.complexBase K.val.toRingHom)).obj G.principal.group ≅ P.cmVariety s) :
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    let t (i : P.Φ s × Unit) := (chartDeriv z K.val.toRingHom e (Pi.single i 1) i)⁻¹
    G.HasFieldCoordinates t := by
  intro e t
  dsimp only [IntegralCMStage.HasFieldCoordinates]
  let f := genericBase K
  let A := G.principal.group
  let Aₖ := (Over.pullback f).obj A
  obtain ⟨π,hπ,fac,rational⟩ := G.rationalLieVectors_of_periodChart hz hm
  let : ModuleObj (𝓞 (P.E s)) A := G.action
  let : ModuleObj (𝓞 (P.E s)) ((Over.pullback f).obj A) :=
    New.instModuleObjObjOverSchemePullback f
  have gen := New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) f
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) Aₖ.hom := by
    exact MorphismProperty.of_isPullback gen.isPullback (smoothOfRelativeDimension_of_cmVariety P s A i_cm)
  let o := (0 : 𝟙_ _ ⟶ Aₖ).left
  obtain ⟨V,z₀,hV,chart₀⟩ := exists_isEtaleChart (o (IsLocalRing.closedPoint K)) dim
  obtain ⟨W,hW,ho,sub⟩ := exists_isAffineOpen_mem_and_subset hV
  let u := (fun j ↦ Aₖ.left.presheaf.map (homOfLE sub).op (z₀ j)) ∘ Fintype.equivFin (P.Φ s)
  have hu : IsEtaleChart Aₖ.hom W u := (chart₀.mono sub).reindex _
  have h₀ : LandsIn o W := landsIn_iff_mem.mpr ho
  obtain ⟨x,hx⟩ := exists_isTaylorPoint _ (G.uniformisation.holomorphicAt 0)
  have point := hx.reparam t
  obtain ⟨X,mapX,conX,indX⟩ := exists_map_eq_rationalChartSeries_of_isRationalLieVector
    G.uniformisation hπ hW hu h₀ (by simp) t (fun j ↦ (rational j).1) (fun j ↦ (rational j).2) point
  let Y (i : P.Φ s) := rename Prod.fst (X i)
  have entry (i j : P.Φ s) : coeff (Finsupp.single j 1) (Y i) =
      coeff (Finsupp.single (j,()) 1) (X i) := by
    dsimp only [Y]
    rw [coeff_rename,Finset.sum_eq_single (Finsupp.single (j,()) 1)]
    · intro d hd hne
      apply (hne ?_).elim
      apply Finsupp.mapDomain_injective (f := Prod.fst)
        (fun a b h ↦ Prod.ext h (Subsingleton.elim _ _))
      simpa using (Set.Finite.mem_toFinset _).mp hd
    · intro h
      exact (h ((Set.Finite.mem_toFinset _).mpr (by simp))).elim
  refine ⟨π,W,u,_,Y,hπ,fac,hW,hu,h₀,point,?_,?_,(Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_row_iff_isUnit.1 (Fintype.linearIndependent_iff.2 ?_))⟩
  · intro j
    dsimp only [Y]
    rw [← rename_map]
    exact congrArg (rename Prod.fst) (mapX j)
  · intro j
    dsimp only [Y]
    rw [constantCoeff_rename,conX]
  · intro a eq j
    have zero := indX a (by
      rintro ⟨l,⟨⟩⟩
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,entry] using congrFun eq l)
    exact congrFun zero j

end FieldCoordinates

/-- The primitive marked chart used to read the endpoint exponential. Its
period matrix and its integral axes refer to the same coordinates. -/
structure PhysicalCMFibre.IntegralModel.PrimitiveCoordinates {D : PhysicalCMFibre P s}
    (M : D.IntegralModel) where
  domain : M.stage.principal.group.left.Opens
  coords : P.Φ s × Unit → Γ(M.stage.principal.group.left, domain)
  chart : letI := M.stage.action
          IsLieChart M.stage.principal.group (genericBase M.F) domain coords
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal (fun i ↦ M.typeEmbedding i.1 (a : P.E s)))
  saturation : ∀ i (c : M.F), c • (Pi.single i 1 : _ → M.F) ∈ lieLattice M.stage.principal.group coords ↔
    IsIntegral ℤ c
  scale : P.Φ s → ℂ
  nonzero : ∀ τ, scale τ ≠ 0
  period : IsPeriodDatum M.stage.principal.group coords M.F.val.toRingHom (Matrix.diagonal (fun j ↦ scale j.1)) 1
  differential : let e := markedExpMap (M := M.stage.principal.model M.stage.parallelogram) M.stage.uniformisation
    ∀ w i, fderiv ℂ (fun v ↦ PointFn.ofSection (coords i) (.of ℂ) (e v).left) 0
      ((Matrix.diagonal (fun j ↦ scale j.1)).mulVec w) = w i


namespace PhysicalCMFibre.IntegralModel.PrimitiveCoordinates

variable {D : PhysicalCMFibre P s} {M : D.IntegralModel}

/-- The finite-place lattice in a marked eigendirection controls the change
between the periods of two primitive charts on the same group. -/
private theorem integral_scale_ratio (B C : M.PrimitiveCoordinates) (τ : P.Φ s) :
    ∃ a : 𝓞 M.F, M.F.val (a : M.F) = B.scale τ / C.scale τ := by
  let G := M.stage
  let := G.action
  let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
  let i : P.Φ s × Unit := (τ, ())
  let E := chartChangeEquiv C.coords B.chart C.chart (genDualBase_eq M.F)
  let a := E (Pi.single i 1) i
  let r := B.scale τ / C.scale τ
  have hol : HolomorphicAt (fun v ↦ (e v).left) 0 :=
    (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase M.F.val.toRingHom)
      (A := (G.principal.model G.parallelogram).group)) G.uniformisation).1 0
  have read (H : M.PrimitiveCoordinates) (x : ℂ) (j : P.Φ s × Unit) :
      fderiv ℂ (fun v ↦ PointFn.ofSection (H.coords j) (.of ℂ) (e v).left) 0
        (Pi.single i (H.scale τ * x)) = (Pi.single i x : P.Φ s × Unit → ℂ) j := by
    have h := H.differential (Pi.single i x) j
    have diag : (Matrix.diagonal (fun l : P.Φ s × Unit ↦ H.scale l.1)).mulVec (Pi.single i x) =
        Pi.single i (H.scale τ * x) := by
      funext l
      rw [Matrix.mulVec_diagonal]
      by_cases hl : l = i
      · subst l; simp [i]
      · simp [hl]
    rwa [diag] at h
  have div : C.scale τ * r = B.scale τ := by
    dsimp only [r]
    rw [mul_comm, div_mul_cancel₀ _ (C.nonzero τ)]
  have chain := fderiv_chart_eq_mulVec B.chart C.chart M.F.val.toRingHom e hol (Pi.single i (B.scale τ))
  have hb : (fun l ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (B.coords l) (.of ℂ) (e v).left)
      0 (Pi.single i (B.scale τ))) = Pi.single i 1 :=
    funext fun l ↦ by simpa only [mul_one] using read B 1 l
  have hc : (fun l ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (C.coords l) (.of ℂ) (e v).left)
      0 (Pi.single i (B.scale τ))) = Pi.single i r :=
    funext fun l ↦ by simpa only [div] using read C r l
  have colMap := (hc.symm.trans chain).trans
    (congrArg (((LinearMap.toMatrix' E.toLinearMap).map M.F.val.toRingHom).mulVec) hb)
  rw [Matrix.mulVec_single_one] at colMap
  have coord (j) : M.F.val (E (Pi.single i 1) j) = (Pi.single i r : P.Φ s × Unit → ℂ) j := by
    have h := (congrFun colMap j).symm
    simp only [Matrix.col, Matrix.transpose_apply, Matrix.map_apply, LinearMap.toMatrix'_apply] at h
    exact h
  have ha : M.F.val a = r := by simpa only [Pi.single_eq_same] using coord i
  have col : E (Pi.single i 1) = a • Pi.single i (1 : M.F) := by
    funext j
    apply M.F.val.injective
    by_cases he : j = i
    · subst j; simp [a]
    · simpa [he] using coord j
  have mem : Pi.single i (1 : M.F) ∈ lieLattice G.principal.group B.coords := by
    simpa using (B.saturation i 1).mpr isIntegral_one
  have image : E (Pi.single i 1) ∈ lieLattice G.principal.group C.coords := by
    rw [← map_chartChangeEquiv_lieLattice C.coords B.chart C.chart]
    exact Submodule.mem_map.mpr ⟨_, mem, rfl⟩
  rw [col] at image
  exact ⟨⟨a, (C.saturation i a).mp image⟩, ha⟩

/-- Periods of primitive charts on the same marked group differ by a global
unit, one for each CM direction. -/
theorem exists_scale_unit (B C : M.PrimitiveCoordinates) (τ : P.Φ s) :
    ∃ u : (𝓞 M.F)ˣ, M.F.val (u.val : M.F) * C.scale τ = B.scale τ := by
  obtain ⟨a, ha⟩ := B.integral_scale_ratio C τ
  obtain ⟨b, hb⟩ := C.integral_scale_ratio B τ
  have prod : a * b = 1 := by
    apply Subtype.ext
    apply M.F.val.injective
    change M.F.val ((a : M.F) * (b : M.F)) = M.F.val 1
    rw [map_mul, map_one, ha, hb]
    field_simp [B.nonzero τ, C.nonzero τ]
  exact ⟨⟨a, b, prod, (mul_comm ..).trans prod⟩, by
    change M.F.val (a : M.F) * C.scale τ = _
    exact (eq_div_iff (C.nonzero τ)).mp ha⟩

end PhysicalCMFibre.IntegralModel.PrimitiveCoordinates

/-- The common integral model fixes one primitive chart and one period table
for both the local exponential and the geometric height. -/
def physicalPrimitiveCoordinates (P : Parameters k) (s : ℕ) : (physicalIntegralModel P s).PrimitiveCoordinates :=
  Classical.choice (by
    let M := physicalIntegralModel P s
    let G := M.stage
    let := G.action
    obtain ⟨V, z, hz, sat⟩ := physicalIntegralModel_primitiveEigenChart P s
    let hp := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase M.F.val.toRingHom)
      (A := G.principal.group)
    let χ (a : 𝓞 (P.E s)) (i : P.Φ s × Unit) := Φ i.1 (a : P.E s)
    let e := (fibrePointEquiv hp).toAddMonoidHom.comp G.uniformisation.expMap
    let u (i : P.Φ s × Unit) := (fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (.of ℂ) (e v).left) 0 (Pi.single i 1))⁻¹
    obtain ⟨hu, per, read⟩ := isPeriodDatum_diagonal_one_of_realLattice_with_derivative
      hz hp G.uniformisation G.lattice χ (fun _ ↦ Matrix.diagonal_map (map_zero _)) (fun a v ↦ by
        refine (congrArg G.uniformisation.expMap ?_).trans (G.complexCM a v)
        funext i
        rw [Matrix.mulVec_diagonal]
        rfl) (pairwise_distinct_cmEmb_ringOfIntegers (Equiv.refl (P.Φ s)))
    change IsPeriodDatum G.principal.group z M.F.val.toRingHom (Matrix.diagonal u) 1 at per
    have ueq : (fun j : P.Φ s × Unit ↦ u (j.1, ())) = u := funext fun ⟨_, ()⟩ ↦ rfl
    refine ⟨{ domain := V, coords := z, chart := hz, saturation := sat, scale := fun τ ↦ u (τ, ()),
              nonzero := fun τ ↦ hu (τ, ()), period := ueq.symm ▸ per, differential := ?_ }⟩
    intro f w i
    rw [ueq]
    have equal (v) : (f v).left = (e v).left := by
      let h := Variety.isGroupBaseChange_counit (complexBase M.F.val.toRingHom)
        (A := (G.principal.model G.parallelogram).group)
      change (complexPointEquiv (M := G.principal.model G.parallelogram) h (G.uniformisation.expMap v)).left =
        (fibrePointEquiv hp (G.uniformisation.expMap v)).left
      exact (complexPointEquiv_left h (G.uniformisation.expMap v)).trans
        (fibrePointEquiv_left hp (G.uniformisation.expMap v)).symm
    rw [show (fun v ↦ PointFn.ofSection (z i) (.of ℂ) (f v).left) =
      (fun v ↦ PointFn.ofSection (z i) (.of ℂ) (e v).left) from
        funext fun v ↦ congrArg (PointFn.ofSection (z i) (.of ℂ)) (equal v)]
    exact read w i)

/-- Every other primitive eigenchart of the selected integral group can retain
the public period table by a global integral unit in each marked direction. -/
theorem physicalPrimitiveCoordinates_units (P : Parameters k) (s : ℕ)
    (C : (physicalIntegralModel P s).PrimitiveCoordinates) :
    ∃ u : P.Φ s → (𝓞 (physicalIntegralModel P s).F)ˣ, ∀ τ,
      (physicalIntegralModel P s).F.val ((u τ).val : (physicalIntegralModel P s).F) * C.scale τ =
        (physicalPrimitiveCoordinates P s).scale τ := by
  choose u hu using (physicalPrimitiveCoordinates P s).exists_scale_unit C
  exact ⟨u, hu⟩

/-- The series used for the ordinary coordinates are defined over the model
field at the selected primitive period scales. Their constant terms vanish
and their Jacobian is invertible. -/
theorem physicalPrimitiveCoordinates_fieldCoordinates (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel P s).stage.HasFieldCoordinates (fun i ↦ (physicalPrimitiveCoordinates P s).scale i.1) := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let C := physicalPrimitiveCoordinates P s
  let := G.action
  let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
  obtain field := G.fieldCoordinates_of_periodChart C.chart (fun _ ↦ Matrix.diagonal_map (map_zero _)) M.marking
  change G.HasFieldCoordinates (fun i ↦ (chartDeriv C.coords M.F.val.toRingHom e (Pi.single i 1) i)⁻¹) at field
  convert field using 1
  funext i
  have vec : (Matrix.diagonal (fun j : P.Φ s × Unit ↦ C.scale j.1)).mulVec (Pi.single i 1) =
      C.scale i.1 • Pi.single i 1 := by
    ext j
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  have unit := C.differential (Pi.single i 1) i
  rw [vec, ContinuousLinearMap.map_smul, smul_eq_mul, Pi.single_eq_same] at unit
  exact eq_inv_of_mul_eq_one_left unit

open New.MarkedFrame CommRingCat PointFn MvPowerSeries in
/-- The centred Taylor series in the primitive eigenchart itself, over its
coefficient field and in the variables of the ordinary theta constructor. -/
theorem physicalPrimitiveCoordinates_series (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let D := physicalPrimitiveCoordinates P s
    let t (j : P.Φ s × Unit) := D.scale j.1
    let π := pullback.fst G.principal.group.hom (CubicalFibreModel.complexBase M.F.val.toRingHom)
    ∃ (x : Spec (of (MvPowerSeries (P.Φ s × Unit) ℂ)) ⟶ _) (X : P.Φ s → MvPowerSeries (P.Φ s) M.F),
      IsTaylorPoint (fun w ↦ atGeneric G.uniformisation.expMap (t * w)) x ∧
      (∀ i, (X i).map M.F.val.toRingHom = rename Prod.fst
        (ofSection (D.coords (i, ())) _ (x ≫ π) - C (M.F.val
          (ofSection (D.coords (i, ())) (of M.F) (0 : Over.mk (genericBase M.F) ⟶ G.principal.group).left)))) ∧
      (∀ i, constantCoeff (X i) = 0) ∧
      (Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (X i)) = 1 := by
  intro M G D t π
  let := G.action
  let σ := M.F.val.toRingHom
  let h := New.ModelDescent.AdditiveModelChange.of_linear (Variety.isGroupBaseChange_counit
    (O := 𝓞 (P.E s)) (CubicalFibreModel.complexBase σ) (A := G.principal.group))
  let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
  have proj (w) : (e w).left = atGeneric G.uniformisation.expMap w ≫ π :=
    complexPointEquiv_left (M := G.principal.model G.parallelogram)
      (Variety.isGroupBaseChange_counit (CubicalFibreModel.complexBase σ)) _
  have origin : LandsIn (0 : Over.mk (genericBase M.F) ⟶ G.principal.group).left D.domain :=
    D.chart.zero_landsIn (φ := 𝟙 (of M.F)) (by rw [Spec.map_id, Category.id_comp])
  obtain ⟨x,hx⟩ := exists_isTaylorPoint _ (G.uniformisation.holomorphicAt 0)
  have point := hx.reparam t
  let c (i j : P.Φ s × Unit) : M.F := if i = j then 1 else 0
  obtain ⟨T, read, cent, linear⟩ := exists_series_of_chart_integralModel h G.uniformisation
    D.chart.1 origin rfl t (fun j ↦ D.nonzero j.1) c (fun i j ↦ by
      have vec : (Matrix.diagonal t).mulVec (Pi.single j 1) = Pi.single j (t j) := by
        ext l
        rw [Matrix.mulVec_diagonal]
        by_cases eq : l = j <;> simp [eq]
      have deriv := D.differential (Pi.single j 1) i
      change fderiv ℂ (fun w ↦ ofSection (D.coords i) (of ℂ) (e w).left) 0
        ((Matrix.diagonal t).mulVec (Pi.single j 1)) = _ at deriv
      simp_rw [proj] at deriv
      rw [vec] at deriv
      exact deriv.trans (by by_cases eq : i = j <;> simp [c, eq])) point
  let X (i : P.Φ s) := rename Prod.fst (T (i, ()))
  refine ⟨_,X,point,fun i ↦ ?_,fun i ↦ ?_,?_⟩
  · dsimp only [X]
    rw [← rename_map]
    exact congrArg (rename Prod.fst) (read (i, ()))
  · dsimp only [X]
    rw [constantCoeff_rename, cent]
  · apply Matrix.ext
    intro i j
    change coeff (Finsupp.single j 1) (rename Prod.fst (T (i, ()))) = _
    rw [coeff_rename, Finset.sum_eq_single (Finsupp.single (j, ()) 1)]
    · simpa [c, Matrix.one_apply] using linear (i, ()) (j, ())
    · intro d hd ne
      apply (ne ?_).elim
      apply Finsupp.mapDomain_injective (f := Prod.fst)
        (fun a b h ↦ Prod.ext h (Subsingleton.elim _ _))
      simpa using (Set.Finite.mem_toFinset _).mp hd
    · intro hd
      exact (hd ((Set.Finite.mem_toFinset _).mpr (by simp))).elim

/-- The coordinate series of the fixed primitive chart, indexed as in the
receiver's theta model. -/
def physicalPrimitiveSeries (P : Parameters k) (s : ℕ) :
    P.Φ s → MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F :=
  (physicalPrimitiveCoordinates_series P s).choose_spec.choose

/-- Construct the marked stage using the actual primitive series in the
ordinary chart and upper factorization. The ordinary section, split-place
chart, rank-one descent and upper factorization are the remaining inputs. -/
def physicalThetaStageOfPrimitiveSplitUnits (P : Parameters k) (s : ℕ)
    (U : MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F) (hU : MvPowerSeries.constantCoeff U ≠ 0) :=
  let M := physicalIntegralModel P s
  let D := physicalPrimitiveCoordinates P s
  let X := physicalPrimitiveSeries P s
  have hX := (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec
  fun splitUnit sections rankOne upper ↦ M.stage.splitMarkedStage {
    t := D.scale, ht := D.nonzero, U := U, hU := hU, X := X, hX := hX.2.2.1,
    hJ := by rw [show (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)) = 1 from hX.2.2.2,
      Matrix.det_one]; exact isUnit_one
    splitUnit := splitUnit, sections := sections, rankOne := rankOne, upper := @upper } M.half

/-- A chart-based caller uses the same selected coordinates and split-unit constructor. -/
def physicalThetaStageOfPrimitiveSeries (P : Parameters k) (s : ℕ)
    (U : MvPowerSeries (P.Φ s) (physicalIntegralModel P s).F) (hU : MvPowerSeries.constantCoeff U ≠ 0) :=
  let M := physicalIntegralModel P s
  let X := physicalPrimitiveSeries P s
  fun (charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
    Nonempty (VacuumDescent.OrdinaryFrameChart (M.stage.principal.model M.stage.parallelogram)
      (U.map (ιₚ.comp M.F.val.toRingHom)) (fun j ↦ (X j).map (ιₚ.comp M.F.val.toRingHom)))) ↦
    physicalThetaStageOfPrimitiveSplitUnits P s U hU (fun p _ _ hs ↦ (charts p hs).elim fun C ↦
      C.splitUnitAt _ U X (VacuumDescent.ne_two_of_splitsCompletely P s hs))

/-- In every residue characteristic and for every embedding, the selected
primitive coordinate series have unit linear coefficients on the CM axes. -/
theorem physicalPrimitiveSeries_linear (P : Parameters k) (s : ℕ) {R : Type} [CommRing R]
    (f : (physicalIntegralModel P s).F →+* R) :
    (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (((physicalPrimitiveSeries P s) i).map f)) = 1 := by
  have h := congrArg (fun T : Matrix (P.Φ s) (P.Φ s) (physicalIntegralModel P s).F ↦ T.map f)
    (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.2
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun T : Matrix (P.Φ s) (P.Φ s) R ↦ T i j) h
  simpa [physicalPrimitiveSeries, MvPowerSeries.coeff_map, Matrix.map_apply, Matrix.one_apply] using hij

/-- In the selected primitive chart, the jet in a marked direction reads the
corresponding standard integral basis vector on the entire chart. -/
theorem physicalPrimitiveCoordinates_jets (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let C := physicalPrimitiveCoordinates P s
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    ∀ τ : P.Φ s, ∃ y : Over.mk (intDualBase M.F) ⟶ G.principal.group,
      IsIntegralTangent G.principal.group y ∧ lieCoords G.principal.group C.coords y = Pi.single (τ, ()) 1 ∧
      IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ (Pi.single (τ, ()) (C.scale τ)))
        (specMap (dualMap M.F.val.toRingHom) ≫ (genericTangent G.principal.group y).left) := by
  intro M G C e τ
  let := G.action
  have mem : Pi.single (τ, ()) (1 : M.F) ∈ lieLattice G.principal.group C.coords := by
    simpa only [one_smul] using (C.saturation (τ, ()) 1).mpr isIntegral_one
  obtain ⟨y, hy, coords⟩ := (mem_lieLattice_iff G.principal.group C.coords C.chart).mp mem
  have hol : HolomorphicAt (fun v ↦ (e v).left) 0 :=
    (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase M.F.val.toRingHom)
      (A := (G.principal.model G.parallelogram).group)) G.uniformisation).1 0
  refine ⟨y, hy, coords, isJet_of_tangentCoordinates C.chart e hol _ y hy ?_⟩
  intro i
  have scaled : (Matrix.diagonal (fun j : P.Φ s × Unit ↦ C.scale j.1)).mulVec (Pi.single (τ, ()) 1) =
      Pi.single (τ, ()) (C.scale τ) := by
    ext j
    rw [Matrix.mulVec_diagonal]
    by_cases h : j = (τ, ())
    · subst j; simp
    · simp [h]
  rw [coords, ← scaled]
  refine Eq.trans ?_ (C.differential (Pi.single (τ, ()) 1) i).symm
  by_cases h : i = (τ, ())
  · subst i; simp
  · simp [h]

/-- One rational integer separates the denominators of finitely many jet
coefficients at a prescribed set of residue characteristics, simultaneously at
all embeddings. On the exceptional set its complement clears, elsewhere it clears. -/
theorem exists_jet_coefficient_multiplier {F : Type} [Field F] [NumberField F]
    (S : Finset ℕ) (values : Finset F) :
    ∃ t : ℤ, ∀ (p : ℕ) [Fact p.Prime] (σ : F →+* ℂ_[p]) (a : F), a ∈ values →
      ‖σ (((if p ∈ S then 1 - t else t : ℤ) : F) * a)‖ ≤ 1 := by
  classical
  obtain ⟨u, hu, clear⟩ := exists_integral_multiples ℤ ℚ values
  let n := u.natAbs ^ 2
  have hn : n ≠ 0 := pow_ne_zero _ (Int.natAbs_ne_zero.mpr hu)
  have n_cast : (n : ℤ) = u ^ 2 := by simp [n, sq_abs]
  have hint (a : F) (ha : a ∈ values) : IsIntegral ℤ ((n : F) * a) := by
    have eq : (n : F) = (u : F) ^ 2 := by exact_mod_cast n_cast
    rw [eq, pow_two, mul_assoc]
    exact (isIntegral_intCast u).mul (by simpa only [zsmul_eq_mul] using clear a ha)
  let modulus (p : ℕ) := p ^ n.factorization p
  let target (p : ℕ) : ℕ := if p ∈ S then 1 else 0
  let crt := Nat.chineseRemainderOfFinset target modulus n.primeFactors
    (fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq ↦ Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq)
  refine ⟨crt.val, ?_⟩
  intro p hp σ a ha
  let z : ℤ := if p ∈ S then 1 - (crt.val : ℤ) else (crt.val : ℤ)
  have dvd : (modulus p : ℤ) ∣ z := by
    by_cases mem : p ∈ n.primeFactors
    · have eq := crt.property p mem
      by_cases bad : p ∈ S
      · simpa [z, target, bad] using Nat.modEq_iff_dvd.mp eq
      · simpa [z, target, bad] using Nat.modEq_iff_dvd.mp eq.symm
    · have nd : ¬ p ∣ n := fun h ↦ mem (Nat.mem_primeFactors.mpr ⟨hp.out, h, hn⟩)
      simp [modulus, Nat.factorization_eq_zero_of_not_dvd nd]
  obtain ⟨b, hb⟩ := dvd
  let r := n / modulus p
  have factor : modulus p * r = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have nr : ‖(r : ℂ_[p])‖ = 1 := (Nat.coprime_ordCompl hp.out hn).norm_natCast_eq_one ℂ_[p]
  have eq : (r : F) * ((z : F) * a) = (b : F) * ((n : F) * a) := by
    have prod : (modulus p : F) * (r : F) = (n : F) := by exact_mod_cast factor
    rw [hb, Int.cast_mul, Int.cast_natCast, ← prod]
    ring
  have le := norm_le_one_of_isIntegral σ (eq.symm ▸ (isIntegral_intCast b).mul (hint a ha))
  simpa only [map_mul, map_natCast, norm_mul, nr, one_mul] using le

open MvPowerSeries in
private theorem norm_coeff_aeval_of_integral_jets {F ι : Type} [Field F] [Fintype ι]
    {p : ℕ} [Fact p.Prime] (σ : F →+* ℂ_[p]) (W : MvPolynomial ι F)
    (hW : ∀ e, ‖σ (W.coeff e)‖ ≤ 1) (A : ι → MvPowerSeries ι F)
    (h0 : ∀ j, constantCoeff (A j) = 0)
    (hg : ∀ j (e : ι →₀ ℕ), e.degree < p → ‖σ (coeff e (A j))‖ ≤ 1)
    (d : ι →₀ ℕ) (hd : d.degree < p) : ‖σ (coeff d (MvPolynomial.aeval A W))‖ ≤ 1 := by
  let Wint : MvPowerSeries ι (valRingCp p) := fun e ↦ ⟨σ (W.coeff e), hW e⟩
  have liftW : (W : MvPowerSeries ι F).map σ = Wint.map (valRingCp p).subtype := by
    ext e
    simp only [coeff_map, MvPolynomial.coeff_coe]
    rfl
  rw [← subst_coe, ← coeff_map, map_subst (hasSubst_of_constantCoeff_zero h0), liftW]
  exact Parameters.norm_coeff_subst_valRing_le_one_of_lt Wint _
    (fun j ↦ by simp [h0]) (fun j e he ↦ by rw [coeff_map]; exact hg j e he) hd

open MvPowerSeries Tate.FormalInverse in
/-- One polynomial change of parameters over the number field repairs all the requested
exceptional jets at once. Outside that finite set it preserves the existing bounds, at
each embedding separately. Its constant and linear terms are those of the identity. -/
theorem exists_polynomial_integral_jets {F ι : Type} [Field F] [NumberField F]
    [Fintype ι] [DecidableEq ι] (A : ι → MvPowerSeries ι F)
    (h0 : ∀ i, constantCoeff (A i) = 0) (h1 : jac A = 1) (S : Finset ℕ) :
    ∃ Q : ι → MvPolynomial ι F,
      (∀ i (d : ι →₀ ℕ), d.degree ≤ 1 → (Q i).coeff d = (MvPolynomial.X i).coeff d) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : F →+* ℂ_[p]),
        (p ∉ S → ∀ i (d : ι →₀ ℕ), d.degree < p → ‖σ (coeff d (A i))‖ ≤ 1) →
        ∀ i (d : ι →₀ ℕ), d.degree < p → ‖σ (coeff d (MvPolynomial.aeval A (Q i)))‖ ≤ 1 := by
  classical
  obtain ⟨B, hB0, hB1, _, hBA⟩ := exists_inverse_of_jac_eq_one h0 h1
  let n := S.sup id + 2
  let D := (Finsupp.finite_of_degree_le (σ := ι) n).toFinset
  let values := Finset.univ.biUnion fun i ↦ D.image (fun d ↦ coeff d (A i)) ∪ D.image (fun d ↦ coeff d (B i))
  obtain ⟨t, clear⟩ := exists_jet_coefficient_multiplier S values
  let Q (i : ι) := MvPolynomial.C ((1 - t : ℤ) : F) * MvPolynomial.X i +
    MvPolynomial.C (t : F) * (B i).truncTotal n
  have idjet (i : ι) (d : ι →₀ ℕ) (hd : d.degree ≤ 1) : coeff d (B i) = coeff d (MvPowerSeries.X i) := by
    apply sub_eq_zero.mp
    change coeff d (B i - MvPowerSeries.X i) = 0
    apply coeff_eq_zero_of_degree_le_one _ _ hd
    · simp [hB0]
    · intro j
      exact sub_eq_zero.mpr (congrFun (congrFun (hB1.trans jac_X.symm) i) j)
  have invjet (i : ι) (d : ι →₀ ℕ) (hd : d.degree < n) :
      coeff d (MvPolynomial.aeval A ((B i).truncTotal n)) = coeff d (MvPowerSeries.X i) := by
    have h := truncTotal_subst_eq_truncTotal_truncTotal_subst (k := n) (f := B i) h0
    rw [hBA, subst_coe] at h
    exact (coeff_truncTotal _ hd).symm.trans
      ((congrArg (fun q : MvPolynomial ι F ↦ q.coeff d) h.symm).trans (coeff_truncTotal _ hd))
  refine ⟨Q, ?_, ?_⟩
  · intro i d hd
    change (_ + _ : MvPolynomial ι F).coeff d = _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      coeff_truncTotal _ (show d.degree < n by dsimp [n]; omega), idjet i d hd]
    rw [← MvPolynomial.coe_X, MvPolynomial.coeff_coe]
    push_cast
    ring
  · intro p hp σ hg i d hd
    have readQ : MvPolynomial.aeval A (Q i) = C ((1 - t : ℤ) : F) * A i +
        C (t : F) * MvPolynomial.aeval A ((B i).truncTotal n) := by
      simp [Q]
    by_cases bad : p ∈ S
    · have hpN : p ≤ S.sup id := Finset.le_sup (f := id) bad
      have hn : d.degree < n := by dsimp [n]; omega
      rw [readQ, map_add, coeff_C_mul, coeff_C_mul, invjet i d hn, map_add]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      refine max_le ?_ ?_
      · have mem : coeff d (A i) ∈ values := Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _
            ((Set.Finite.mem_toFinset _).mpr hn.le))⟩
        simpa only [ite_eq_left bad] using clear p σ _ mem
      · rw [coeff_X]
        split_ifs <;> simp [IsUltrametricDist.norm_intCast_le_one]
    · have qint (e : ι →₀ ℕ) : ‖σ ((t : F) * ((B i).truncTotal n).coeff e)‖ ≤ 1 := by
        by_cases he : e.degree < n
        · rw [coeff_truncTotal _ he]
          have mem : coeff e (B i) ∈ values := Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
              ((Set.Finite.mem_toFinset _).mpr he.le))⟩
          simpa only [ite_eq_right bad] using clear p σ _ mem
        · simp [coeff_truncTotal_eq_zero _ (le_of_not_gt he)]
      let W : MvPolynomial ι F := MvPolynomial.C (t : F) * (B i).truncTotal n
      have hW := norm_coeff_aeval_of_integral_jets σ W (fun e ↦ by
        simpa only [W, MvPolynomial.coeff_C_mul] using qint e) A h0 (hg bad) d hd
      change ‖σ (coeff d (MvPolynomial.aeval A (MvPolynomial.C _ * MvPolynomial.X i + W)))‖ ≤ 1
      rw [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
        map_add, coeff_C_mul, map_add, map_mul, map_intCast]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (Parameters.norm_mul_le_one_of_le_one (by rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ _) (hg bad i d hd)) hW)

open MvPowerSeries Tate.FormalInverse in
/-- A single polynomial unit at the generic origin adjusts a normalized line frame.
Its product with the original frame is integral through degree `p - 1` at the
exceptional primes and preserves integral jets at every other reading. -/
theorem exists_polynomial_integral_frame_jets {F ι : Type} [Field F] [NumberField F]
    [Fintype ι] [DecidableEq ι] (A : ι → MvPowerSeries ι F)
    (h0 : ∀ i, constantCoeff (A i) = 0) (h1 : jac A = 1)
    (U : MvPowerSeries ι F) (hU : constantCoeff U = 1) (S : Finset ℕ) :
    ∃ R : MvPolynomial ι F, R.coeff 0 = 1 ∧ constantCoeff (U * MvPolynomial.aeval A R) = 1 ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : F →+* ℂ_[p]),
        (p ∉ S → (∀ i (d : ι →₀ ℕ), d.degree < p → ‖σ (coeff d (A i))‖ ≤ 1) ∧
          ∀ d : ι →₀ ℕ, d.degree < p → ‖σ (coeff d U)‖ ≤ 1) →
        ∀ d : ι →₀ ℕ, d.degree < p → ‖σ (coeff d (U * MvPolynomial.aeval A R))‖ ≤ 1 := by
  classical
  obtain ⟨B, hB0, _, _, hBA⟩ := exists_inverse_of_jac_eq_one h0 h1
  let u : IsUnit U := isUnit_iff_constantCoeff.mpr (hU ▸ isUnit_one)
  let V : MvPowerSeries ι F := ↑u.unit⁻¹
  have uv : U * V = 1 := u.mul_val_inv
  let n := S.sup id + 2
  let W := ((V.subst B).truncTotal n)
  have back : (V.subst B).subst A = V := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hB0) (hasSubst_of_constantCoeff_zero h0),
      funext hBA, subst_self]
    rfl
  have truncW : (MvPolynomial.aeval A W).truncTotal n = V.truncTotal n := by
    rw [← back, truncTotal_subst_eq_truncTotal_truncTotal_subst (f := V.subst B) h0, subst_coe]
  have unitjet (d : ι →₀ ℕ) (hd : d.degree < n) :
      coeff d (U * MvPolynomial.aeval A W) = coeff d 1 := by
    rw [← coeff_truncTotal_mul_truncTotal_eq_coeff_mul _ _ hd, truncW,
      coeff_truncTotal_mul_truncTotal_eq_coeff_mul, uv]
    exact hd
  let D := (Finsupp.finite_of_degree_le (σ := ι) n).toFinset
  obtain ⟨t, clear⟩ := exists_jet_coefficient_multiplier S (D.image (fun d ↦ coeff d U) ∪ W.coeffs)
  let R := MvPolynomial.C ((1-t : ℤ) : F) + MvPolynomial.C (t : F) * W
  have formula : U * MvPolynomial.aeval A R =
      C ((1-t : ℤ) : F) * U + C (t : F) * (U * MvPolynomial.aeval A W) := by
    simp only [R, map_add, map_mul, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
    ring
  have cc : constantCoeff (U * MvPolynomial.aeval A R) = 1 := by
    have hz := unitjet 0 (by simp [n])
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_one] at hz
    rw [formula, map_add, map_mul, map_mul, constantCoeff_C, constantCoeff_C, hU, hz]
    push_cast
    ring
  refine ⟨R, ?_, cc, ?_⟩
  · rw [map_mul, hU, one_mul, ← subst_coe, ERH.VacuumDescent.constantCoeff_subst_at_origin h0] at cc
    exact cc
  intro p hp σ hg d hd
  by_cases bad : p ∈ S
  · have hpN : p ≤ S.sup id := Finset.le_sup (f := id) bad
    have hn : d.degree < n := by dsimp [n]; omega
    rw [formula, map_add, coeff_C_mul, coeff_C_mul, unitjet d hn, map_add]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ?_ ?_
    · simpa only [ite_eq_left bad] using clear p σ _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hn.le)))
    · rw [coeff_one]
      split_ifs <;> simp [IsUltrametricDist.norm_intCast_le_one]
  · obtain ⟨hA, hu⟩ := hg bad
    let T := MvPolynomial.C (t : F) * W
    have hT (e : ι →₀ ℕ) : ‖σ (T.coeff e)‖ ≤ 1 := by
      rw [show T = MvPolynomial.C (t : F) * W from rfl, MvPolynomial.coeff_C_mul]
      by_cases nz : W.coeff e = 0
      · simp [nz]
      · simpa only [ite_eq_right bad] using clear p σ _ (Finset.mem_union_right _ (W.coeff_mem_coeffs e nz))
    have eval (e : ι →₀ ℕ) (he : e.degree < p) : ‖σ (coeff e (MvPolynomial.aeval A R))‖ ≤ 1 := by
      change ‖σ (coeff e (MvPolynomial.aeval A (MvPolynomial.C _ + T)))‖ ≤ 1
      rw [map_add, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, map_add, map_add]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      refine max_le ?_ (norm_coeff_aeval_of_integral_jets σ T hT A h0 hA e he)
      rw [coeff_C]
      split_ifs
      · rw [map_intCast, map_intCast]
        exact IsUltrametricDist.norm_intCast_le_one _ _
      · simp
    rw [← coeff_map, map_mul]
    exact Parameters.norm_coeff_mul_le_one_of_lt (fun e he ↦ by rw [coeff_map]; exact hu e he)
      (fun e he ↦ by rw [coeff_map]; exact eval e he) hd

/-- On the selected physical CM series the correction fixes its marked tangent basis.
At the exceptional primes it works simultaneously for every embedding of the stage field. -/
theorem physicalPrimitiveSeries_polynomialIntegralJets (P : Parameters k) (s : ℕ) (S : Finset ℕ) :
    let F := (physicalIntegralModel P s).F
    let A := physicalPrimitiveSeries P s
    ∃ Q : P.Φ s → MvPolynomial (P.Φ s) F,
      (∀ i (d : P.Φ s →₀ ℕ), d.degree ≤ 1 → (Q i).coeff d = (MvPolynomial.X i).coeff d) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : F →+* ℂ_[p]),
        (p ∉ S → ∀ i (d : P.Φ s →₀ ℕ), d.degree < p → ‖σ (MvPowerSeries.coeff d (A i))‖ ≤ 1) →
        ∀ i (d : P.Φ s →₀ ℕ), d.degree < p →
          ‖σ (MvPowerSeries.coeff d (MvPolynomial.aeval A (Q i)))‖ ≤ 1 := by
  exact exists_polynomial_integral_jets _ (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.1
    (physicalPrimitiveCoordinates_series P s).choose_spec.choose_spec.2.2.2 S

/-- Normalize a given raw chart on the physical group at the already chosen
periods. The inverse matrix reads the raw functions at every generic point
and its columns are the raw coordinates of the global primitive tangents. -/
theorem physicalPrimitiveCoordinates_chartFromRaw (P : Parameters k) (s : ℕ)
    {V : (physicalIntegralModel P s).stage.principal.group.left.Opens}
    (z : P.Φ s × Unit → Γ((physicalIntegralModel P s).stage.principal.group.left,V))
    {m : 𝓞 (P.E s) → Matrix (P.Φ s × Unit) (P.Φ s × Unit) (physicalIntegralModel P s).F}
    (hz : let M := physicalIntegralModel P s
          letI := M.stage.action
          IsLieChart M.stage.principal.group (genericBase M.F) V z m) :
    let M := physicalIntegralModel P s
    let G := M.stage
    letI := G.action
    let C := physicalPrimitiveCoordinates P s
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    ∃ (B : Matrix (P.Φ s × Unit) (P.Φ s × Unit) M.F) (W : G.principal.group.left.Opens)
      (sub : W ≤ V) (w : P.Φ s × Unit → P.Φ s × Unit → Γ(G.principal.group.left,W)),
      B.det ≠ 0 ∧ IsLieChart G.principal.group (genericBase M.F) W (linearChart sub w z)
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun j ↦ M.typeEmbedding j.1 (a : P.E s)) ∧
      IsGenericChartExpansion z (linearChart sub w z) B ∧
      (∀ i j, fderiv ℂ (fun v ↦ PointFn.ofSection (linearChart sub w z i) (.of ℂ) (e v).left)
        0 (Pi.single j 1) = if i = j then (C.scale j.1)⁻¹ else 0) ∧
      ∀ τ : P.Φ s, ∃ y : Over.mk (intDualBase M.F) ⟶ G.principal.group,
        IsIntegralTangent G.principal.group y ∧ lieCoords G.principal.group C.coords y = Pi.single (τ, ()) 1 ∧
        ∀ i, lieCoords G.principal.group z y i = B i (τ, ()) := by
  intro M G C e
  let := G.action
  let E := chartChangeEquiv z C.chart hz (genDualBase_eq M.F)
  let B := LinearMap.toMatrix' E.toLinearMap
  let χ (a : 𝓞 (P.E s)) (i : P.Φ s × Unit) := M.typeEmbedding i.1 (a : P.E s)
  have det : B.det ≠ 0 := by
    dsimp only [B]
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' E).ne_zero
  have commute (a : 𝓞 (P.E s)) : m a * B = B * Matrix.diagonal (χ a) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    have ht := chartChangeAt_mulVec z C.chart hz (genDualBase_eq M.F) a v
    have idmap (N : Matrix (P.Φ s × Unit) (P.Φ s × Unit) M.F) :
        N.map (CommRingCat.Hom.hom (𝟙 (CommRingCat.of M.F))) = N := rfl
    rw [idmap, idmap] at ht
    exact ht.symm
  have hol : HolomorphicAt (fun v ↦ (e v).left) 0 :=
    (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase M.F.val.toRingHom)
      (A := (G.principal.model G.parallelogram).group)) G.uniformisation).1 0
  have jac (i j) : M.F.val.toRingHom (B i j) = C.scale j.1 *
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (.of ℂ) (e v).left) 0 (Pi.single j 1) := by
    let v := (Matrix.diagonal (fun l : P.Φ s × Unit ↦ C.scale l.1)).mulVec (Pi.single j 1)
    have norm : (fun l ↦ fderiv ℂ (fun w ↦ PointFn.ofSection (C.coords l) (.of ℂ) (e w).left)
        0 v) = Pi.single j 1 := funext (C.differential (Pi.single j 1))
    have read := fderiv_chart_eq_mulVec C.chart hz M.F.val.toRingHom e hol v
    have colMap := read.trans (congrArg ((B.map M.F.val.toRingHom).mulVec) norm)
    rw [Matrix.mulVec_single_one] at colMap
    have line : v = C.scale j.1 • (Pi.single j 1 : P.Φ s × Unit → ℂ) := by
      ext l
      dsimp only [v]
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases h : l = j
      · subst l; rfl
      · simp [h]
    have h := (congrFun colMap i).symm
    simp only [line, ContinuousLinearMap.map_smul, smul_eq_mul, Matrix.col, Matrix.transpose_apply, Matrix.map_apply] at h
    exact h
  obtain ⟨W, sub, w, chart, inv, deriv⟩ :=
    exists_eigenChart_of_matrix hz M.F.val.toRingHom e hol χ B (fun i ↦ C.scale i.1)
      (fun i ↦ C.nonzero i.1) det commute jac
  refine ⟨B, W, sub, w, det, chart, inv, deriv, fun τ ↦ ?_⟩
  obtain ⟨y, hy, coord, _⟩ := physicalPrimitiveCoordinates_jets P s τ
  refine ⟨y, hy, coord, fun i ↦ ?_⟩
  rw [lieCoords_eq_chartChange z C.chart hy, coord]
  rfl

/-- A single finite collection of raw charts covers the integral zero section.
On each chart the generic inverse substitution for its normalized coordinates
has entries in the corresponding localization of the number ring. All charts
use the selected CM periods, including over primes of ramification. -/
theorem physicalPrimitiveCoordinates_integralChartCover (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let C := physicalPrimitiveCoordinates P s
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    letI := G.action
    ∃ (J : Type) (_ : Finite J) (g : J → 𝓞 M.F) (ρ : ∀ j, Localization.Away (g j) →+* M.F)
      (V : J → G.principal.group.left.Opens) (z : ∀ j, P.Φ s × Unit → Γ(G.principal.group.left,V j)),
      Ideal.span (Set.range g) = ⊤ ∧ ∀ j,
        (ρ j).comp (algebraMap (𝓞 M.F) (Localization.Away (g j))) = algebraMap (𝓞 M.F) M.F ∧
        LandsIn (0 : Over.mk (algDualBase M.F (Localization.Away (g j))) ⟶ G.principal.group).left (V j) ∧
        IsEtaleChart G.principal.group.hom (V j) (z j) ∧
        ∃ (B : Matrix (P.Φ s × Unit) (P.Φ s × Unit) M.F) (W : G.principal.group.left.Opens)
          (sub : W ≤ V j) (w : P.Φ s × Unit → P.Φ s × Unit → Γ(G.principal.group.left,W)),
          B.det ≠ 0 ∧ (∀ i l, B i l ∈ Set.range (ρ j)) ∧
          IsLieChart G.principal.group (genericBase M.F) W (linearChart sub w (z j))
            (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun i ↦ M.typeEmbedding i.1 (a : P.E s)) ∧
          IsGenericChartExpansion (z j) (linearChart sub w (z j)) B ∧
          ∀ i l, fderiv ℂ (fun v ↦ PointFn.ofSection (linearChart sub w (z j) i) (.of ℂ) (e v).left) 0
            (Pi.single l 1) = if i = l then (C.scale l.1)⁻¹ else 0 := by
  intro M G C e
  let := G.action
  obtain ⟨J, finite, g, ρ, V, z, m, cover⟩ := exists_isChartCover (O := 𝓞 (P.E s)) M.dimension
  let idx : P.Φ s × Unit ≃ Fin (Fintype.card (P.Φ s)) :=
    (Equiv.prodUnique (P.Φ s) Unit).trans (Fintype.equivFin _)
  refine ⟨J, finite, g, ρ, V, fun j ↦ z j ∘ idx, cover.span_eq_top, fun j ↦ ?_⟩
  have raw := (cover.isLieChart j).reindex idx
  obtain ⟨B, W, sub, w, det, chart, inv, deriv, cols⟩ :=
    physicalPrimitiveCoordinates_chartFromRaw P s (z j ∘ idx) raw
  refine ⟨cover.comp_algebraMap j, cover.zero_landsIn j, raw.isEtaleChart, B, W, sub, w, det,
    fun i l ↦ ?_, chart, inv, deriv⟩
  obtain ⟨τ, ⟨⟩⟩ := l
  obtain ⟨y, hy, read, col⟩ := cols τ
  have mem : Pi.single (τ, ()) (1 : M.F) ∈ lieLattice G.principal.group C.coords :=
    (mem_lieLattice_iff G.principal.group C.coords C.chart).mpr ⟨y, hy, read⟩
  have loc := (mem_lieLattice_iff_of_isChartCover cover C.chart).mp mem j (idx i)
  have eq := congrFun (lieCoords_eq_chartChange (z j) C.chart hy) (idx i)
  rw [read] at eq
  rw [← col i]
  exact eq.symm ▸ loc

open CommRingCat PointFn MvPowerSeries in
/-- On an occupied étale chart over a local coefficient ring, prescribe the
raw coordinates of a based point by an integral matrix of linear terms. -/
private theorem exists_based_rawPoint {ι : Type} [Fintype ι] {S R : Type}
    [CommRing S] [CommRing R] [IsLocalRing R] {A : Over (Spec (of S))}
    {V : A.left.Opens} {z : ι → Γ(A.left,V)} (et : IsEtaleChart A.hom V z)
    {b : S →+* R} {o : Spec (of R) ⟶ A.left} (base : o ≫ A.hom = specMap b)
    (land : LandsIn o V) (B : Matrix ι ι R) :
    ∃ x : Spec (of (MvPowerSeries ι R)) ⟶ A.left,
      x ≫ A.hom = specMap (C.comp b) ∧ specMap constantCoeff ≫ x = o ∧ LandsIn x V ∧
      ∀ i, ofSection (z i) _ x = C (ofSection (z i) _ o) + ∑ l, C (B i l) * MvPowerSeries.X l := by
  obtain ⟨W, aff, mem, inc⟩ := exists_isAffineOpen_mem_and_subset (landsIn_iff_mem.mp land)
  have occ : LandsIn o W := landsIn_iff_mem.mpr mem
  let u i := A.left.presheaf.map (homOfLE inc).op (z i)
  let L i : MvPowerSeries ι R := C (ofSection (z i) _ o) + ∑ l, C (B i l) * MvPowerSeries.X l
  have con i : constantCoeff (L i) = ofSection (u i) _ o := by
    rw [show ofSection (u i) _ o = ofSection (z i) _ o from ofSection_map _ _ occ]
    simp [L]
  obtain ⟨x, ⟨xb, xw, val, xo⟩, _⟩ :=
    existsUnique_formalPoint_of_coords aff (et.mono inc) base occ L con
  exact ⟨x, xb, xo, xw.mono inc, fun i ↦ (ofSection_map (z i) (homOfLE inc).op xw).symm.trans (val i)⟩

open CommRingCat PointFn MvPowerSeries New.MarkedFrame in
/-- Read the normalized generic functions on a based integral point. Only the
generic matrix is inverted; its integral lift gives the raw coordinates. -/
private theorem normalized_reading_of_linear_point {F : IntermediateField ℚ ℂ} [NumberField F]
    {R L ι O : Type} [CommRing R] [Field L] [Fintype ι] [DecidableEq ι] [Ring O]
    {A : Over (Spec (of (𝓞 F)))} [AddObj A] [ModuleObj O A]
    {V W : A.left.Opens} {z : ι → Γ(A.left,V)} {u : ι → Γ(A.left,W)}
    {m : O → Matrix ι ι F} (chart : IsLieChart A (genericBase F) W u m)
    {N : Matrix ι ι F} (det : N.det ≠ 0) (inv : IsGenericChartExpansion z u N)
    {b : 𝓞 F →+* R} (γ : R →+* L) (σ : F →+* L)
    (fac : γ.comp b = σ.comp (algebraMap (𝓞 F) F))
    {B : Matrix ι ι R} (coeffs : ∀ i j, γ (B i j) = σ (N i j))
    {x : Spec (of (MvPowerSeries ι R)) ⟶ A.left}
    (base : x ≫ A.hom = specMap (C.comp b))
    (origin : specMap constantCoeff ≫ x = (0 : Over.mk (specMap b) ⟶ A).left)
    (land : LandsIn x V)
    (raw : ∀ i, ofSection (z i) _ x =
      C (ofSection (z i) _ (0 : Over.mk (specMap b) ⟶ A).left) + ∑ j, C (B i j) * MvPowerSeries.X j) :
    let y := specMap (MvPowerSeries.map γ) ≫ x
    let o := specMap γ ≫ (0 : Over.mk (specMap b) ⟶ A).left
    ∀ i, ofSection (u i) _ y = C (ofSection (u i) _ o) + MvPowerSeries.X i := by
  intro y o
  let φ : F →+* MvPowerSeries ι L := C.comp σ
  have compSpec {T D H : Type} [CommRing T] [CommRing D] [CommRing H] (f : T →+* D) (h : D →+* H) :
      specMap h ≫ specMap f = specMap (h.comp f) := (Spec.map_comp _ _).symm
  have fo : specMap γ ≫ specMap b = specMap σ ≫ genericBase F := by
    change specMap γ ≫ specMap b = specMap σ ≫ specMap (algebraMap (𝓞 F) F)
    rw [compSpec, compSpec, fac]
  have ob : o ≫ A.hom = specMap σ ≫ genericBase F := by
    rw [show o = _ from rfl, Category.assoc, Over.w]
    exact fo
  have ow : LandsIn o W := by
    change LandsIn (specMap γ ≫ (0 : Over.mk (specMap b) ⟶ A).left) W
    rw [comp_zero_left (A := A) _ fo]
    exact chart.zero_landsIn (φ := ofHom σ) rfl
  have yo : specMap constantCoeff ≫ y = o := by
    have maps : specMap (constantCoeff (σ := ι) (R := L)) ≫ specMap (MvPowerSeries.map γ) =
        specMap γ ≫ specMap constantCoeff := by
      rw [compSpec, compSpec]
      exact congrArg specMap (RingHom.ext fun f ↦ constantCoeff_map γ f)
    change _ ≫ _ ≫ x = _ ≫ _
    rw [← Category.assoc, maps, Category.assoc, origin]
  have yw : LandsIn y W := landsIn_of_constantCoeff (yo.symm ▸ ow)
  have yb : y ≫ A.hom = specMap φ ≫ genericBase F := by
    change (specMap (MvPowerSeries.map γ) ≫ x) ≫ A.hom = specMap φ ≫ specMap _
    rw [Category.assoc, base, compSpec, compSpec]
    apply congrArg specMap
    apply RingHom.ext
    intro r
    change (C (b r)).map γ = C (σ ((algebraMap (𝓞 F) F) r))
    rw [map_C]
    exact congrArg C (DFunLike.congr_fun fac r)
  let v := specMap (C (σ := ι)) ≫ o
  have vb : v ≫ A.hom = specMap φ ≫ genericBase F := by
    change (specMap C ≫ o) ≫ A.hom = _
    rw [Category.assoc, ob, ← Category.assoc, compSpec]
  have R0 := (origin ▸ land.comp (specMap constantCoeff) : LandsIn (0 : Over.mk (specMap b) ⟶ A).left V)
  have line (i : ι) : ofSection (z i) _ y =
      ofSection (z i) _ v + ∑ j, φ (N i j) * MvPowerSeries.X j := by
    dsimp only [y,v,o]
    rw [isRegularOn_ofSection _ _ _ land, isRegularOn_ofSection _ _ _ (R0.comp (specMap γ)),
      isRegularOn_ofSection _ _ _ R0, raw]
    change (MvPowerSeries.map γ) (_ + _) = _ + _
    simp only [map_add, map_C, map_sum, map_mul, map_X]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ congrArg (· * MvPowerSeries.X j) (congrArg C (coeffs i j)))
  have iy := inv (ofHom φ) y yb yw
  have iv := inv (ofHom φ) v vb (ow.comp _)
  let Aφ := N.map φ
  have unit : IsUnit Aφ := ((Matrix.isUnit_iff_isUnit_det N).2 det.isUnit).map φ.mapMatrix
  have eq : (fun i ↦ ofSection (u i) _ y) =
      (fun i ↦ ofSection (u i) _ v) + (MvPowerSeries.X : ι → MvPowerSeries ι L) := by
    apply Matrix.mulVec_injective_of_isUnit unit
    rw [Matrix.mulVec_add]
    calc
      _ = (fun i ↦ ofSection (z i) _ y) := iy.symm
      _ = (fun i ↦ ofSection (z i) _ v) + Aφ.mulVec MvPowerSeries.X := funext line
      _ = _ := congrArg (· + Aφ.mulVec MvPowerSeries.X) iv
  intro i
  have atZero : ofSection (u i) _ v = C (ofSection (u i) _ o) := isRegularOn_ofSection _ _ _ ow
  simpa only [Pi.add_apply,atZero] using congrFun eq i

open CommRingCat PointFn MvPowerSeries TrivSqZeroExt in
/-- At every local coefficient ring, one member of the physical cover supplies
a based integral point. Its raw coordinates are linear in the parameters with
the same matrix that recovers the raw chart from its normalized generic chart. -/
theorem physicalPrimitiveCoordinates_localLinearPoint (P : Parameters k) (s : ℕ)
    {R : Type} [CommRing R] [IsLocalRing R] (b : 𝓞 (physicalIntegralModel P s).F →+* R) :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    letI := M.stage.action
    let o := (0 : Over.mk (specMap b) ⟶ A).left
    ∃ (g : 𝓞 M.F) (ρ : Localization.Away g →+* M.F) (β : Localization.Away g →+* R)
      (B : Matrix (P.Φ s × Unit) (P.Φ s × Unit) (Localization.Away g))
      (V : A.left.Opens) (z : P.Φ s × Unit → Γ(A.left,V))
      (W : A.left.Opens) (sub : W ≤ V) (w : P.Φ s × Unit → P.Φ s × Unit → Γ(A.left,W))
      (x : Spec (of (MvPowerSeries (P.Φ s × Unit) R)) ⟶ A.left),
      ρ.comp (algebraMap (𝓞 M.F) _) = algebraMap (𝓞 M.F) M.F ∧
      β.comp (algebraMap (𝓞 M.F) _) = b ∧ (B.map ρ).det ≠ 0 ∧
      IsEtaleChart A.hom V z ∧
      IsLieChart A (genericBase M.F) W (linearChart sub w z)
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun i ↦ M.typeEmbedding i.1 (a : P.E s)) ∧
      IsGenericChartExpansion z (linearChart sub w z) (B.map ρ) ∧
      (∀ i l, fderiv ℂ (fun v ↦ ofSection (linearChart sub w z i) (of ℂ)
        ((markedExpMap (M := M.stage.principal.model M.stage.parallelogram) M.stage.uniformisation) v).left)
        0 (Pi.single l 1) = if i = l then ((physicalPrimitiveCoordinates P s).scale l.1)⁻¹ else 0) ∧
      x ≫ A.hom = specMap (C.comp b) ∧ specMap constantCoeff ≫ x = o ∧ LandsIn x V ∧
      (∀ i, ofSection (z i) _ x = C (ofSection (z i) _ o) + ∑ l, C (β (B i l)) * MvPowerSeries.X l) ∧
      ∀ (L : Type) [Field L] (γ : R →+* L) (σ : M.F →+* L),
        γ.comp b = σ.comp (algebraMap (𝓞 M.F) M.F) → ∀ i,
        ofSection (linearChart sub w z i) _ (specMap (MvPowerSeries.map γ) ≫ x) =
          C (ofSection (linearChart sub w z i) _ (specMap γ ≫ o)) + MvPowerSeries.X i := by
  intro M A o
  let := M.stage.action
  obtain ⟨J, _, g, ρ, V, z, span, cover⟩ := physicalPrimitiveCoordinates_integralChartCover P s
  obtain ⟨j, unit⟩ : ∃ j, IsUnit (b (g j)) := by
    by_contra! h
    have le : Ideal.span (Set.range g) ≤ (IsLocalRing.maximalIdeal R).comap b :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    rw [span, top_le_iff] at le
    have one : (1 : 𝓞 M.F) ∈ (IsLocalRing.maximalIdeal R).comap b := by rw [le]; exact Submodule.mem_top
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ one (isUnit_one.map b))
  let S := Localization.Away (g j)
  let β : S →+* R := IsLocalization.Away.lift (g j) unit
  have fac : β.comp (algebraMap (𝓞 M.F) S) = b := IsLocalization.Away.lift_comp _ _
  obtain ⟨ρfac, dualOcc, et, N, W, sub, w, det, integral, chart, inv, deriv⟩ := cover j
  choose B hB using integral
  have eq : Matrix.map B (ρ j) = N := Matrix.ext hB
  let a := Spec.map (dualFst S ≫ ofHom β)
  have baseEq : a ≫ algDualBase M.F S = specMap b := by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change β (dualMap (algebraMap (𝓞 M.F) S) (inl r)).fst = b r
    simpa [dualMap] using DFunLike.congr_fun fac r
  have land : LandsIn o (V j) := by
    change LandsIn (0 : Over.mk (specMap b) ⟶ A).left (V j)
    rw [← comp_zero_left (A := A) a baseEq]
    exact dualOcc.comp a
  obtain ⟨x, xb, xo, xv, vals⟩ := exists_based_rawPoint et (Over.w (0 : Over.mk (specMap b) ⟶ A)) land
    (Matrix.map B β)
  refine ⟨g j, ρ j, β, B, V j, z j, W, sub, w, x, ρfac, fac, eq ▸ det, et, chart,
    eq ▸ inv, deriv, xb, xo, xv, vals, ?_⟩
  intro L _ γ σ compatible
  have same : γ.comp β = σ.comp (ρ j) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (g j))
    rw [RingHom.comp_assoc, RingHom.comp_assoc, fac, ρfac, compatible]
  apply normalized_reading_of_linear_point chart det inv γ σ compatible _ xb xo xv vals
  intro i l
  exact (DFunLike.congr_fun same (B i l)).trans (congrArg σ (hB i l))

/-- On the endpoint's chosen integral group, the complexifications of actual
integral dual-number points are first jets of the marked exponential in every
CM direction. A single integral point for each direction reads every germ. -/
theorem physicalIntegralModel_markedJets (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    ∀ τ : P.Φ s, ∃ (t : ℂ) (y : Over.mk (intDualBase M.F) ⟶ G.principal.group),
      t ≠ 0 ∧ IsIntegralTangent G.principal.group y ∧
      IsJet (fun w ↦ (e w).left) 0 (LinearMap.applyₗ (Pi.single (τ, ()) t))
        (specMap (dualMap M.F.val.toRingHom) ≫ (genericTangent G.principal.group y).left) := by
  intro M G e τ
  obtain ⟨y, hy, _, jet⟩ := physicalPrimitiveCoordinates_jets P s τ
  exact ⟨(physicalPrimitiveCoordinates P s).scale τ, y, (physicalPrimitiveCoordinates P s).nonzero τ, hy, jet⟩

open CommRingCat TrivSqZeroExt CartesianMonoidalCategory

attribute [local instance] ERH.ThetaModel.PointedCMBase.abelian

open New.MarkedFrame MvPowerSeries PointFn in
/-- On the actual pointed valuation-ring group, at every prime and place, there
is a based integral point whose normalized generic coordinates are the variables.
The chosen chart has the prescribed primitive periods. -/
theorem physicalPrimitiveCoordinates_placeParameters (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let A := G.principal.group
    letI := G.action
    let f := integralBase M.F.val.toRingHom p
    let Ap := (Over.pullback f).obj A
    let q := ((Over.mapPullbackAdj f).counit.app A).left
    let β := Parameters.embValRingToValRingCp (p := p)
    let o := integralZero (A := Ap) β
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    ∃ (W : A.left.Opens) (u : P.Φ s × Unit → Γ(A.left,W))
      (Y : Spec (of (MvPowerSeries (P.Φ s × Unit) (valRingCp p))) ⟶ Ap.left),
      IsLieChart A (genericBase M.F) W u
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun i ↦ M.typeEmbedding i.1 (a : P.E s)) ∧
      (∀ i l, fderiv ℂ (fun v ↦ ofSection (u i) (of ℂ) (e v).left) 0 (Pi.single l 1) =
        if i = l then ((physicalPrimitiveCoordinates P s).scale l.1)⁻¹ else 0) ∧
      Y ≫ Ap.hom = specMap (C.comp β) ∧ specMap constantCoeff ≫ Y = o ∧
      ∀ i, ofSection (u i) _ (specMap (MvPowerSeries.map (valRingCp p).subtype) ≫ Y ≫ q) =
        C (ofSection (u i) _ (specMap (valRingCp p).subtype ≫ o ≫ q)) + MvPowerSeries.X i := by
  intro M G A f Ap q β o e
  let := G.action
  let kₚ := (M.F.val.toRingHom.comp (algebraMap (𝓞 M.F) M.F)).codRestrict (embValRing (p := p)).toSubring
    (norm_ringOfIntegers_le (ιₚ.comp M.F.val.toRingHom))
  let b := β.comp kₚ
  have fac : specMap β ≫ f = specMap b := (Spec.map_comp _ _).symm
  obtain ⟨_, _, _, _, V, z, W, sub, w, x, _, _, _, _, chart, _, deriv, xb, xo, _, _, generic⟩ :=
    physicalPrimitiveCoordinates_localLinearPoint P s b
  let h := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) f
  let sq := h.isPullback
  have compat : x ≫ A.hom = specMap (C.comp β) ≫ f := xb.trans (Spec.map_comp (ofHom kₚ) (ofHom (C.comp β)))
  let Y := sq.lift x (specMap (C.comp β)) compat
  have fst : Y ≫ q = x := sq.lift_fst ..
  have snd : Y ≫ Ap.hom = specMap (C.comp β) := sq.lift_snd ..
  have oEq : o = (0 : Over.mk (specMap β) ⟶ Ap).left := by
    have h0 : toUnit (Over.mk (specMap β)) ≫ (0 : 𝟙_ _ ⟶ Ap) = 0 := comp_zero _
    exact congrArg CommaMorphism.left h0
  have oq : o ≫ q = (0 : Over.mk (specMap b) ⟶ A).left := by
    rw [oEq]
    exact congrArg CommaMorphism.left (h.push_zero fac)
  have red : specMap constantCoeff ≫ Y = o := by
    apply sq.hom_ext
    · change (_ ≫ Y) ≫ q = o ≫ q
      rw [Category.assoc, fst, oq, xo]
    · change (_ ≫ Y) ≫ Ap.hom = o ≫ Ap.hom
      rw [Category.assoc, snd, oEq, Over.w]
      change specMap constantCoeff ≫ specMap (C.comp β) = specMap β
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      exact RingHom.ext fun a ↦ constantCoeff_C (σ := P.Φ s × Unit) (β a)
  refine ⟨W, linearChart sub w z, Y, chart, deriv, snd, red, fun i ↦ ?_⟩
  rw [fst, oq]
  exact generic ℂ_[p] (valRingCp p).subtype (ιₚ.comp M.F.val.toRingHom) rfl i

/-- The square-zero coordinate of a jet is the ordinary derivative along
the corresponding complex line. -/
private theorem snd_ofSection_jet {W : Type} [FinComplexSpace W] {S : Scheme}
    {e : W → (Spec (.of ℂ) ⟶ S)} {y : Spec (.of (TrivSqZeroExt ℂ ℂ)) ⟶ S}
    (he : HolomorphicAt e 0) (w : W) (jet : IsJet e 0 (LinearMap.applyₗ w) y)
    {V : S.Opens} (hV : LandsIn (e 0) V) (a : Γ(S,V)) :
    (PointFn.ofSection a _ y).snd = deriv (fun c : ℂ ↦ PointFn.ofSection a _ (e (c • w))) 0 := by
  let g := fun z ↦ PointFn.ofSection a (.of ℂ) (e z)
  have hg : AnalyticAt ℂ g 0 := (he (PointFn.isRegularOn_ofSection a) hV).2
  have atZero : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • w) := by
    simpa only [zero_smul] using hg.differentiableAt.hasFDerivAt
  let L := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w
  have eq : (fun c : ℂ ↦ c • w) = L := funext fun _ ↦ by simp [L]
  have line : HasDerivAt (fun c : ℂ ↦ c • w) w 0 := by
    rw [eq]
    simpa [L] using (L.hasFDerivAt (x := 0)).hasDerivAt
  refine Eq.trans ?_ (atZero.comp_hasDerivAt 0 line).deriv.symm
  simpa only [snd_add, snd_inl, snd_inr, zero_add, LinearMap.applyₗ_apply_apply,
    ContinuousLinearMap.coe_coe] using congrArg TrivSqZeroExt.snd (jet.ofSection_eq hV a)

/-- A marked global integral jet specializes to an integral Lie vector of the
pointed model at every finite reading. The direction is unchanged. -/
theorem IntegralCMStage.isIntegralLieVector_of_markedJet {K : IntermediateField ℚ ℂ} [NumberField K]
    (G : IntegralCMStage P s K) (w : P.Φ s × Unit → ℂ)
    (y : Over.mk (intDualBase K) ⟶ G.principal.group) (hy : IsIntegralTangent G.principal.group y)
    (jet : IsJet (fun v ↦ (markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation v).left)
      0 (LinearMap.applyₗ w) (specMap (dualMap K.val.toRingHom) ≫ (genericTangent G.principal.group y).left))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    New.MarkedFrame.IsIntegralLieVector (G.pointedBase p).uniformisation w := by
  let := G.action
  let R := embValRing (p := p)
  let ρ : 𝓞 K →+* R := (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict R.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp K.val.toRingHom))
  let σ : R →+* ℂ := R.subtype
  let f := integralBase K.val.toRingHom p
  let A := (Over.pullback f).obj G.principal.group
  let π := ((Over.mapPullbackAdj f).counit.app G.principal.group).left
  let U := (G.overPlace p).choose
  change New.MarkedFrame.IsIntegralLieVector (A := A) U w
  let b := specMap (inlHom R R)
  have hb : specMap (dualMap ρ) ≫ intDualBase K = b ≫ f := by
    change Spec.map (ofHom (dualMap ρ)) ≫ Spec.map (ofHom _) = Spec.map (ofHom _) ≫ Spec.map (ofHom ρ)
    rw [← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp, dualMap_comp_inlHom]
  have base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := G.principal.group) f
  obtain ⟨v, hv, -⟩ := base.existsUnique_push_eq (u := b) rfl (dualRestrict ρ hb y)
  have inf : IsInfinitesimal (dualFst R) v := (base.isInfinitesimal_push_iff _ rfl v).mp
    (hv ▸ isInfinitesimal_dualRestrict ρ hb hy)
  have proj : v.left ≫ π = specMap (dualMap ρ) ≫ y.left := congrArg CommaMorphism.left hv
  obtain ⟨t, ht⟩ := (U.holomorphicAt 0).exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  have mark := (G.overPlace p).choose_spec.2.1
  have projected := ht.comp_hom π
  change IsJet (fun z ↦ atGeneric U.expMap z ≫ π) _ _ _ at projected
  rw [show (fun z ↦ atGeneric U.expMap z ≫ π) = _ from funext mark] at projected
  have hπ := projected.unique jet
  have dualComp : specMap (dualMap σ) ≫ specMap (dualMap ρ) =
      specMap (dualMap K.val.toRingHom) ≫ specMap (dualIncl K) := by
    have inc : dualIncl K = dualMap (algebraMap (𝓞 K) K) := RingHom.ext fun _ ↦ rfl
    have coeff : σ.comp ρ = K.val.toRingHom.comp (algebraMap (𝓞 K) K) := rfl
    simp only [inc, specMap, ← Spec.map_comp, ← ofHom_comp, ← dualMap_comp, coeff]
  have localJet : t = specMap (dualMap σ) ≫ v.left := by
    apply base.isPullback.hom_ext
    · change t ≫ π = (specMap (dualMap σ) ≫ v.left) ≫ π
      rw [Category.assoc, proj, ← Category.assoc, dualComp, Category.assoc]
      exact hπ
    · have htbase := ht.comp_base_eq (s := A.hom) (b := ValuativeArc.genericPt (O := R))
          (fun z ↦ Over.w (toUnit (Over.mk (ValuativeArc.genericPt (O := R))) ≫ U.expMap z))
      rw [htbase, Category.assoc, Over.w v]
      change Spec.map (ofHom (inlHom ℂ ℂ)) ≫ Spec.map (ofHom σ) =
        Spec.map (ofHom (dualMap σ)) ≫ Spec.map (ofHom (inlHom R R))
      rw [← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp, dualMap_comp_inlHom]
  refine ⟨v, inf, fun V hV a ↦ ?_⟩
  have h0 : LandsIn (atGeneric U.expMap 0) V := by
    simpa only [atGeneric, map_zero, Over.comp_left] using hV.comp (toUnit (Over.mk (ValuativeArc.genericPt (O := R)))).left
  have hv0 : LandsIn (0 : Over.mk b ⟶ A).left V := by
    have eq : (toUnit (Over.mk b) ≫ (0 : 𝟙_ (Over (Spec (of R))) ⟶ A)) = 0 := comp_zero _
    rw [← eq]
    exact hV.comp _
  have hvV : LandsIn v.left V := (inferInstance : IsSqZeroExt (dualFst R)).landsIn_of_comp
    (by rw [inf.map_comp_left]; exact hv0.comp _)
  have read := snd_ofSection_jet (U.holomorphicAt 0) w ht h0 a
  rw [localJet] at read
  have eval := PointFn.isRegularOn_ofSection a (ofHom (dualMap σ)) v.left hvV
  rw [show PointFn.ofSection a _ (specMap (dualMap σ) ≫ v.left) = _ from eval] at read
  exact (snd_dualMap σ _).symm.trans read

/-- One nonzero scale in each marked direction works simultaneously for all
primes and all choices of the embedding at the prime on the chosen group. -/
theorem physicalIntegralModel_localLieVectors (P : Parameters k) (s : ℕ) :
    let G := (physicalIntegralModel P s).stage
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s),
      New.MarkedFrame.IsIntegralLieVector (G.pointedBase p).uniformisation
        (Pi.single (τ, ()) ((physicalPrimitiveCoordinates P s).scale τ)) := by
  intro G p hp place τ
  obtain ⟨y, hy, _, jet⟩ := physicalPrimitiveCoordinates_jets P s τ
  exact G.isIntegralLieVector_of_markedJet _ y hy jet p

open MvPowerSeries New.MarkedFrame

/-- The complex directional derivative of each regular germ at the generic
origin is the image of the coefficient of the generic dual-number point. -/
private theorem deriv_mem_of_integralJet {K : IntermediateField ℚ ℂ} [NumberField K]
    {A : Over (Spec (.of (𝓞 K)))} [IsAbelianScheme A]
    {X : Type} [Fintype X] (e : (X → ℂ) →+ (Over.mk (complexBase K.val.toRingHom) ⟶ A))
    (hol : HolomorphicAt (fun v ↦ (e v).left) 0) (w : X → ℂ)
    (y : Over.mk (intDualBase K) ⟶ A) (hy : IsIntegralTangent A y)
    (jet : IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ w)
      (specMap (dualMap K.val.toRingHom) ≫ (genericTangent A y).left))
    {V : A.left.Opens} (hV : LandsIn (genericBase K ≫ zeroSection A) V) (a : Γ(A.left,V)) :
    deriv (fun c : ℂ ↦ PointFn.ofSection a (.of ℂ) (e (c • w)).left) 0 ∈ K := by
  have he : LandsIn (e 0).left V := by
    rw [map_zero, ← comp_zeroSection]
    change LandsIn (Arakelov.complexBase K.val.toRingHom ≫ zeroSection A) V
    rw [← specMap_comp_genericBase K.val.toRingHom, Category.assoc]
    exact hV.comp _
  have hz : LandsIn (0 : Over.mk (genDualBase K) ⟶ A).left V := by
    rw [← comp_zeroSection, ← inlHom_comp_genericBase K, Category.assoc]
    exact hV.comp _
  have inf := hy.isInfinitesimal_genericTangent
  have lands : LandsIn (genericTangent A y).left V :=
    (inferInstance : IsSqZeroExt (dualFst K)).landsIn_of_comp
      (by rw [inf.map_comp_left]; exact hz.comp _)
  have read := snd_ofSection_jet hol w jet he a
  have eval := PointFn.isRegularOn_ofSection a (ofHom (dualMap K.val.toRingHom))
    (genericTangent A y).left lands
  rw [show PointFn.ofSection a _ (specMap (dualMap K.val.toRingHom) ≫ (genericTangent A y).left) = _ from eval] at read
  rw [← read]
  change (dualMap K.val.toRingHom (PointFn.ofSection a _ (genericTangent A y).left)).snd ∈ K
  rw [snd_dualMap]
  exact Subtype.prop _

/-- The same scales that give integral local Lie vectors at every place also
define a formal point over the model's coefficient field, to all orders. -/
theorem physicalIntegralModel_formalPoint (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let e := markedExpMap (M := G.principal.model G.parallelogram) G.uniformisation
    let t := (physicalPrimitiveCoordinates P s).scale
    ∃ x : Spec (.of (MvPowerSeries (P.Φ s × Unit) M.F)) ⟶ G.principal.group.left,
      x ≫ G.principal.group.hom = specMap (MvPowerSeries.C.comp (algebraMap (𝓞 M.F) M.F)) ∧
      specMap MvPowerSeries.constantCoeff ≫ x = genericBase M.F ≫ zeroSection G.principal.group ∧
      IsTaylorPoint (fun z ↦ (e (fun i ↦ t i.1 * z i)).left) (specMap (MvPowerSeries.map M.F.val.toRingHom) ≫ x) := by
  classical
  intro M G e t
  choose y hy coords jet using physicalPrimitiveCoordinates_jets P s
  let := G.action
  let A := G.principal.group
  let o := genericBase M.F ≫ zeroSection A
  obtain ⟨V, z, hv, hz⟩ := exists_isEtaleChart (o (IsLocalRing.closedPoint M.F)) M.dimension
  obtain ⟨W, hW, h₀, sub⟩ := exists_isAffineOpen_mem_and_subset hv
  let z' := fun j ↦ A.left.presheaf.map (homOfLE sub).op (z j)
  have hw : LandsIn o W := landsIn_iff_mem.mpr h₀
  have hol : ∀ z, HolomorphicAt (fun u ↦ (e u).left) z :=
    (markedExpMapOfBaseChange_spec (Variety.isGroupBaseChange_counit (complexBase M.F.val.toRingHom)
      (A := (G.principal.model G.parallelogram).group)) G.uniformisation).1
  let scale : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    ContinuousLinearMap.pi fun i ↦ t i.1 • ContinuousLinearMap.proj i
  let family := e.comp scale.toLinearMap.toAddMonoidHom
  have hf z : HolomorphicAt (fun u ↦ (family u).left) z := (hol (scale z)).comp (g := scale) (v₀ := z) (scale.analyticAt z)
  have tangent (i : P.Φ s × Unit) (j) :
      deriv (fun c : ℂ ↦ PointFn.ofSection (z' j) (.of ℂ) (family (c • Pi.single i 1)).left) 0 ∈ M.F := by
    rcases i with ⟨τ, u⟩
    cases u
    have axis : scale (Pi.single (τ, ()) 1) = Pi.single (τ, ()) (t τ) := by
      ext j
      by_cases h : j = (τ, ())
      · subst j; simp [scale]
      · simp [scale, h]
    change deriv (fun c : ℂ ↦ PointFn.ofSection (z' j) _ (e (scale (c • Pi.single (τ, ()) 1))).left) 0 ∈ M.F
    simp only [map_smul, axis]
    exact deriv_mem_of_integralJet e (hol 0) _ (y τ) (hy τ) (jet τ) hw (z' j)
  obtain ⟨x, xF, _, tx, liesOver, _, origin, extF, _⟩ :=
    exists_formalPoint_descent_of_firstOrderTangent family hf hW (hz.mono sub) hw tangent
  exact ⟨xF, liesOver, origin, extF.symm ▸ tx⟩

/-- A formal point over the place with its actual base and origin, in the
marked coordinates of a given scaled exponential. -/
def HasBasedMatchedPoint {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {X : Type} [Fintype X] {A : Over (Spec (.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (X → ℂ)) (t : X → ℂ) (d : ℕ) : Prop :=
  ∃ M : MatchedFormalPoint (atGeneric U.expMap) t p (Fin d),
    IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) M.complexPoint ∧
    M.integralPoint ≫ A.hom = specMap (MvPowerSeries.C.comp Parameters.embValRingToValRingCp) ∧
    specMap MvPowerSeries.constantCoeff ≫ M.integralPoint = integralZero (A := A) Parameters.embValRingToValRingCp

private theorem basedMatchedPoint_of_integralLie {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {X : Type} [Fintype X] [DecidableEq X] {A : Over (Spec (.of (embValRing (p := p))))} [IsAbelianScheme A]
    (U : Uniformisation A (X → ℂ)) (t : X → ℂ) {d : ℕ} (dim : SmoothOfRelativeDimension d A.hom)
    (lie : ∀ i, IsIntegralLieVector U (Pi.single i (t i))) : HasBasedMatchedPoint U t d := by
  obtain ⟨V, z, aff, chart, h₀⟩ := exists_isAffineOpen_isEtaleChart_zero dim
  obtain ⟨M, hx, _, hb, ho⟩ := exists_matchedFormalPoint_over U t (β := Parameters.embValRingToValRingCp)
    aff chart h₀ Parameters.embValRingToValRingCp_spec (by
      intro x hx i j
      rw [constantCoeff_pderiv_chartParam_eq_deriv Parameters.embValRingToValRingCp h₀ hx i j]
      obtain ⟨v, _, read⟩ := lie i
      rw [← read V h₀ (z j)]
      exact (PointFn.ofSection (z j) _ v.left).snd.property)
  exact ⟨M, hx, hb, ho⟩

/-- The same nonzero scales give a based matched formal point on the pointed
integral group at every finite reading. -/
theorem physicalIntegralModel_matchedFormalPoints (P : Parameters k) (s : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
      HasBasedMatchedPoint (((physicalIntegralModel P s).stage.pointedBase p).uniformisation)
        (fun j ↦ (physicalPrimitiveCoordinates P s).scale j.1) (Fintype.card (P.Φ s)) := by
  intro p hp place
  let M := physicalIntegralModel P s
  let G := M.stage
  let B := G.pointedBase p
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) B.scheme.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom (integralBase M.F.val.toRingHom p)) M.dimension
  exact basedMatchedPoint_of_integralLie B.uniformisation _ dim (fun ⟨τ, ()⟩ ↦ physicalIntegralModel_localLieVectors P s p τ)


/-- A projective power on the generic fibre of the selected integral group,
with its exact signed class and its own coefficient field. -/
theorem physicalIntegralModel_genericProjective (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let A := G.principal.group
    let η := specMap (algebraMap (𝓞 M.F) M.F)
    let X := (Over.pullback η).obj A
    ∃ (q : ℕ) (_ : 0 < q) (I : Type) (_ : Finite I) (H : LineBundle X.left I),
      H.picClass = q • Pic.pull (pullback.fst A.hom η) G.principal.line.picClass ∧ H.IsProjEmbedding X.hom := by
  intro M G A η X
  let := G.action
  let L := G.principal.line
  let π := pullback.fst A.hom η
  let ηC := complexBase M.F.val.toRingHom
  have : IsLinear (R := 𝓞 (P.E s)) M.marking.hom := M.cmLinear
  have : IsLinear (R := 𝓞 (P.E s)) M.marking.symm.hom := by
    change IsLinear (R := 𝓞 (P.E s)) M.marking.inv
    refine { toIsAddMonHom := inferInstance, smul_id_comp := fun c ↦ ?_ }
    rw [← cancel_mono M.marking.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      IsLinear.smul_comp, Iso.inv_hom_id]
  have base := ModelDescent.change_source_by_iso
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) ηC) M.marking.symm
  obtain ⟨r, hr, comp⟩ := ModelDescent.factor_linear_base_change (specMap M.F.val.toRingHom) η
    (ModelDescent.spMap_comp_eq rfl) base
  have signed : Pic.pull r.left (L.pull π).picClass = (physicalSignedLine P s).line.picClass := by
    rw [← Pic.pull_picClass, ← Pic.pull_comp, comp]
    exact M.signed
  exact numberField_projectivePower_of_signedClass P s X hr (L.pull π) signed

/-- A tensor power of the signed line embeds the generic fibre over the
coefficient field of this stage. -/
def MarkedPrincipalCMStage.HasProjectiveGenericFibre {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) : Prop :=
  let A := G.principal.group
  let b := specMap (algebraMap (𝓞 F) F)
  let X := (Over.pullback b).obj A
  ∃ (d : ℕ) (J : Type) (_ : Finite J) (H : LineBundle X.left J),
    H.picClass = d • Pic.pull (pullback.fst A.hom b) G.principal.line.picClass ∧ H.IsProjEmbedding X.hom

/-- Descend the projective presentation in the physical marking from the
complex fibre to the same number field, without extending coefficients. -/
theorem MarkedPrincipalCMStage.hasProjectiveGenericFibre_of_markedPowers
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    (powers : HasMarkedThetaPowers (E := P.E s) G.principal G.uniformisation) :
    G.HasProjectiveGenericFibre := by
  let A := G.principal.group
  let L := G.principal.line
  let b := specMap (algebraMap (𝓞 F) F)
  let X := (Over.pullback b).obj A
  let π := pullback.fst A.hom b
  let C := (Over.pullback (complexBase F.val.toRingHom)).obj A
  let := G.action
  have cart := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) (complexBase F.val.toRingHom)
  obtain ⟨r, hr, comp⟩ := ModelDescent.factor_linear_base_change (specMap F.val.toRingHom) b
    (ModelDescent.spMap_comp_eq rfl) cart
  let Y := ThetaPushforward.schemeOver (S := ℂ) X
  let e : C ≅ Y := Over.isoMk hr.isPullback.isoPullback hr.isPullback.isoPullback_hom_snd
  obtain ⟨_, d, J, fin, H, cls, embed, _⟩ := powers
  have back : e.inv.left ≫ r.left = ThetaPushforward.projection (S := ℂ) X := hr.isPullback.isoPullback_inv_fst
  have proj : r.left ≫ π = ((Over.mapPullbackAdj (complexBase F.val.toRingHom)).counit.app A).left := comp
  have c : (ThetaPushforward.lineOver (S := ℂ) X ((L.pull π).pow d)).picClass = (H.pull e.inv.left).picClass := by
    change Pic.pull (ThetaPushforward.projection (S := ℂ) X) ((L.pull π).pow d).picClass = Pic.pull e.inv.left H.picClass
    rw [cls, LineBundle.picClass_pow, map_nsmul, map_nsmul]
    apply congrArg (d • ·)
    change Pic.pull _ (Pic.pull π L.picClass) = Pic.pull e.inv.left (Pic.pull _ L.picClass)
    rw [← Pic.pull_comp, ← Pic.pull_comp, ← proj, ← Category.assoc, back]
  have : IsIntegral X.left := isIntegral_left_of_isAbelianScheme X
  have emb : (H.pull e.inv.left).IsProjEmbedding Y.hom := Over.w e.inv ▸ embed.comp e.inv.left
  obtain ⟨T, _, M, eqn, ge⟩ := ThetaPushforward.exists_embedding_of_geometric_class X ((L.pull π).pow d)
    (H.pull e.inv.left) c emb
  exact ⟨d, T, inferInstance, M, eqn.trans (LineBundle.picClass_pow ..), ge⟩

private theorem physicalIntegralModel_hasProjectiveGenericFibre (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.HasProjectiveGenericFibre := by
  obtain ⟨q, _, I, fin, H, cls, emb⟩ := physicalIntegralModel_genericProjective P s
  exact ⟨q, I, fin, H, cls, emb⟩

/-- At each point of the selected integral group, including points of every
exceptional fibre, choose an affine nonvanishing locus of an integral section.
A positive power of the physical signed line divided by that auxiliary line
already has a nonzero integral section on the same group. -/
theorem MarkedPrincipalCMStage.affineTwist {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (seed : G.HasProjectiveGenericFibre) (n : ℕ) (hn : n ≠ 0) :
    let A := G.principal.group
    let L := G.principal.line
    ∀ x : A.left, ∃ (U : A.left.Opens) (B : LineBundle A.left A.left) (u : B.H0 (𝓞 F)),
      x ∈ U ∧ IsAffineOpen U ∧ WeakNeron.TorsionPolarization.NonvanishingOn B u.val U ∧
      ∃ (a : ℕ) (_ : 0 < a) (_ : a.Coprime n) (v : ((L.pow a).mul B.inv).H0 (𝓞 F)), v ≠ 0 := by
  intro A L x
  have : IsIntegral A.left := isIntegral_left_of_isAbelianScheme A
  have : A.left.IsSeparated := by
    rw [A.left.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  obtain ⟨_, ⟨U, aff, rfl⟩, hit, _⟩ :=
    A.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨B, u, cut, _⟩ := WeakNeron.TorsionPolarization.exists_affine_section (𝓞 F) U aff ⟨x,hit⟩
    (uniqueFactorizationMonoid_stalk_of_smooth A.hom)
  refine ⟨U, B, u, hit, aff, cut, ?_⟩
  let X := ThetaPushforward.schemeOver (S := F) A
  let π : X.left ⟶ A.left := ThetaPushforward.projection (S := F) A
  have : IsIntegral X.left := isIntegral_left_of_isAbelianScheme X
  have generic : ∃ (q : ℕ) (I : Type) (_ : Finite I) (H : LineBundle X.left I),
      H.picClass = q • Pic.pull π L.picClass ∧ H.IsProjEmbedding X.hom :=
    seed
  obtain ⟨q, I, _, H, ch, emb⟩ := generic
  let level := fun m : ℕ ↦ 1 + m*q*n
  obtain ⟨m, _, J, T, ct, t, ht⟩ := Variety.exists_effective_projective_twist (emb.pow hn)
    ((L.pull π).mul (B.pull π).inv)
  let N := (L.pow (level m)).mul B.inv
  have c : (N.pull π).picClass = T.picClass := by
    change T.picClass = (L.pull π).picClass + -(B.pull π).picClass + m • (H.pow n).picClass at ct
    change Pic.pull π ((L.pow (level m)).picClass + -B.picClass) = _
    rw [LineBundle.picClass_pow, map_add, map_neg, map_nsmul, ct, LineBundle.picClass_pow, ch,
      ← Pic.pull_picClass, ← Pic.pull_picClass]
    simp only [level, add_smul, one_smul, smul_smul, show m * (n*q) = m*q*n by ring]
    abel
  obtain ⟨φ, lift⟩ := Variety.exists_isSectionLift (X := X) (N := N.pull π) (L := T) (𝟙 X)
    (by simpa using c)
  have ne : φ t ≠ 0 := fun eq ↦ ht (lift.injective (eq.trans (map_zero φ).symm))
  obtain ⟨v, hv⟩ := ThetaPushforward.exists_nonzero_of_geometric_section (F := F) A N (φ t) ne
  exact ⟨level m, by dsimp [level]; omega, (Nat.coprime_add_mul_right_left 1 n (m*q)).mpr (Nat.coprime_one_left _), v, hv⟩

/-- Apply the marked-stage construction to the selected physical group. -/
theorem physicalIntegralModel_affineTwist (P : Parameters k) (s n : ℕ) (hn : n ≠ 0) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let A := G.principal.group
    let L := G.principal.line
    ∀ x : A.left, ∃ (U : A.left.Opens) (B : LineBundle A.left A.left) (u : B.H0 (𝓞 M.F)),
      x ∈ U ∧ IsAffineOpen U ∧ WeakNeron.TorsionPolarization.NonvanishingOn B u.val U ∧
      ∃ (a : ℕ) (_ : 0 < a) (_ : a.Coprime n) (v : ((L.pow a).mul B.inv).H0 (𝓞 M.F)), v ≠ 0 :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.affineTwist
    (physicalIntegralModel_hasProjectiveGenericFibre P s) n hn

open CubePerf PointFn in
/-- On an abelian DVR model, a line with a nonzero integral section has
an integral section which is a unit when read at the generic point of the
special fibre. Its reduction is consequently nonzero. -/
private theorem primitiveSectionOnDvr {R I : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (A : Over (Spec (.of R))) [IsAbelianScheme A] (L : LineBundle A.left I) (v : L.H0 R) (hv : v ≠ 0) :
    let ρ := IsLocalRing.residue R
    let Z := (Over.pullback (specMap ρ)).obj A
    letI := IsAbelianScheme.isIntegral_over_field Z
    let z := Z.left.fromSpecResidueField (genericPoint Z.left)
    let π := pullback.fst A.hom (specMap ρ)
    ∃ (w : L.H0 R) (a : I), LandsIn (z ≫ π) (L.opens a) ∧
      IsUnit (w.val a _ (z ≫ π)) ∧ HasNonzeroSpecialFibre A w := by
  intro ρ Z z π
  have : IsIntegral Z.left := IsAbelianScheme.isIntegral_over_field Z
  have : IsIntegral A.left := isIntegral_left_of_isAbelianScheme A
  choose c hc using fun j ↦ (v.prop.1.1 j).exists_ofSection
  let t : Sec L := ⟨c, fun j k ↦ eq_of_ofSection_eq fun B x hx ↦ by
    obtain ⟨hj, hk⟩ := landsIn_inf.mp hx
    simpa only [rs, ofSection_map _ _ hx, map_mul, Pi.mul_apply, ofSection_transUnit L j k hx,
      hc j B x hj, hc k B x hk] using v.prop.1.2 j k B x hj hk⟩
  have nonzero : ∃ b, t.f b ≠ 0 := by
    by_contra! empty
    apply hv
    apply Variety.H0_ext
    intro b _ _ S y hy
    rw [← hc b S y hy, show c b = 0 from empty b, map_zero]
    rfl
  obtain ⟨b, hb⟩ := nonzero
  have cart : IsPullback π Z.hom A.hom (specMap ρ) := IsPullback.of_hasPullback ..
  obtain ⟨u, a, ha⟩ := DvrExt.exists_section_unit_at_generic_special cart L t hb
  let w : L.H0 R := ⟨fun j ↦ ofSection (u.f j),
    ⟨fun _ ↦ isRegularOn_ofSection _, fun j k B x hj hk ↦ by
      have hx := landsIn_inf.mpr ⟨hj, hk⟩
      have eq := congrArg (fun r ↦ ofSection r B x) (u.compat j k)
      simpa only [rs, ofSection_map _ _ hx, map_mul, Pi.mul_apply, ofSection_transUnit L j k hx] using eq⟩,
    fun _ _ _ h ↦ ofSection_eq_zero h _⟩
  have hit : LandsIn (z ≫ π) (A.left.basicOpen (u.f a)) := by
    apply landsIn_iff_mem.mpr
    change π (Z.left.fromSpecResidueField (genericPoint Z.left) _) ∈ _
    exact (congrArg (fun y : Z.left ↦ π y ∈ A.left.basicOpen (u.f a))
      (Z.left.fromSpecResidueField_apply (genericPoint Z.left) _)).mpr ha
  have chart := hit.mono (A.left.basicOpen_le _)
  have unit : IsUnit (w.val a _ (z ≫ π)) := (landsIn_basicOpen chart _).mp hit
  refine ⟨w, a, chart, unit, fun zero ↦ ?_⟩
  exact unit.ne_zero (congrArg (fun s : (L.pull π).H0 (X := Z.left) (IsLocalRing.ResidueField R) ↦ s.val a _ z) zero)

/-- At every finite prime of the coefficient field, the chosen signed power
divided by an affine auxiliary line has an integral section nonzero on the
special fibre. Both sections are units at its generic point. -/
theorem MarkedPrincipalCMStage.primitiveAffineTwist {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (seed : G.HasProjectiveGenericFibre) (n : ℕ) (hn : n ≠ 0) :
    let A := G.principal.group
    let L := G.principal.line
    ∀ (v : PrimeSpectrum (𝓞 F)) (_ : v.asIdeal ≠ ⊥),
      let R := Localization.AtPrime v.asIdeal
      let j := algebraMap (𝓞 F) R
      let Y := (Over.pullback (specMap j)).obj A
      let π := pullback.fst A.hom (specMap j)
      let Z := (Over.pullback (specMap (IsLocalRing.residue R))).obj Y
      letI := IsAbelianScheme.isIntegral_over_field Z
      let ξ := Z.left.fromSpecResidueField (genericPoint Z.left) ≫ pullback.fst Y.hom _
      ∃ (U : A.left.Opens) (B : LineBundle A.left A.left) (u : B.H0 (𝓞 F)),
        IsAffineOpen U ∧ LandsIn (ξ ≫ π) U ∧ WeakNeron.TorsionPolarization.NonvanishingOn B u.val U ∧
        ∃ (d : ℕ) (_ : 0 < d) (_ : d.Coprime n),
          let N := ((L.pow d).mul B.inv).pull π
          ∃ (w : N.H0 (X := Y.left) R) (a : _), LandsIn ξ (N.opens a) ∧
            IsUnit (w.val a _ ξ) ∧ HasNonzeroSpecialFibre Y w := by
  intro A L v hv R j Y π Z ξ
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) hv R
  let x := (ξ ≫ π) (IsLocalRing.closedPoint _)
  obtain ⟨U, B, u, hit, aff, cut, d, pos, prime, t, ht⟩ := G.affineTwist seed n hn x
  refine ⟨U, B, u, aff, landsIn_iff_mem.mpr hit, cut, d, pos, prime, ?_⟩
  let C := (L.pow d).mul B.inv
  let f := specMap j
  have inj : Function.Injective j := IsLocalization.injective R v.asIdeal.primeCompl_le_nonZeroDivisors
  have : IsDominant f := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (by change RingHom.ker j ≤ _; rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]; exact bot_le)⟩
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  let t' := Variety.pullSections (X := A) (X' := Y) j pullback.condition (M := C.pull π) rfl
  have ht' := (Variety.isSectionLift_pullSections (X := A) (X' := Y) (L := C) j pullback.condition rfl).injective
  exact primitiveSectionOnDvr Y (C.pull π) (t' t) (fun h ↦ ht (ht' (h.trans (map_zero t').symm)))

/-- Apply the marked-stage construction to the selected physical group. -/
theorem physicalIntegralModel_primitiveAffineTwist (P : Parameters k) (s n : ℕ) (hn : n ≠ 0) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let A := G.principal.group
    let L := G.principal.line
    ∀ (v : PrimeSpectrum (𝓞 M.F)) (_ : v.asIdeal ≠ ⊥),
      let R := Localization.AtPrime v.asIdeal
      let j := algebraMap (𝓞 M.F) R
      let Y := (Over.pullback (specMap j)).obj A
      let π := pullback.fst A.hom (specMap j)
      let Z := (Over.pullback (specMap (IsLocalRing.residue R))).obj Y
      letI := IsAbelianScheme.isIntegral_over_field Z
      let ξ := Z.left.fromSpecResidueField (genericPoint Z.left) ≫ pullback.fst Y.hom _
      ∃ (U : A.left.Opens) (B : LineBundle A.left A.left) (u : B.H0 (𝓞 M.F)),
        IsAffineOpen U ∧ LandsIn (ξ ≫ π) U ∧ WeakNeron.TorsionPolarization.NonvanishingOn B u.val U ∧
        ∃ (d : ℕ) (_ : 0 < d) (_ : d.Coprime n),
          let N := ((L.pow d).mul B.inv).pull π
          ∃ (w : N.H0 (X := Y.left) R) (a : _), LandsIn ξ (N.opens a) ∧
            IsUnit (w.val a _ ξ) ∧ HasNonzeroSpecialFibre Y w :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.primitiveAffineTwist
    (physicalIntegralModel_hasProjectiveGenericFibre P s) n hn

open PointFn WeakNeron.TorsionPolarization in
/-- The unit locus of a line section is affine over the ambient scheme.
On each trivializing chart it is the basic open of the local coefficient. -/
theorem sectionUnitLocus {X : Scheme.{0}} {I : Type} (L : LineBundle X I) {u : I → PointFn X}
    (hu : L.IsSection u) : ∃ W : X.Opens, IsAffineHom W.ι ∧ NonvanishingOn L u W := by
  choose r hr using fun j ↦ (hu.1 j).exists_ofSection
  let W := ⨆ j, X.basicOpen (r j)
  have eq (j : I) : W ⊓ L.opens j = X.basicOpen (r j) := by
    refine le_antisymm ?_ (le_inf (le_iSup (fun k ↦ X.basicOpen (r k)) j) (X.basicOpen_le _))
    intro x hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx.1
    let t := X.fromSpecStalk x
    have hj' := landsIn_fromSpecStalk hx.2
    have hk' := landsIn_fromSpecStalk ((X.basicOpen_le (r k)) hk)
    have unit := (landsIn_basicOpen hk' (r k)).mp (landsIn_fromSpecStalk hk)
    rw [hr k _ _ hk'] at unit
    have h : IsUnit (u j _ t) := (hu.2 j k _ t hj' hk') ▸ (L.isUnit_transition hj' hk').mul unit
    have inside := (landsIn_basicOpen hj' (r j)).mpr ((hr j _ _ hj').symm ▸ h)
    simpa only [landsIn_iff_mem, Scheme.fromSpecStalk_closedPoint] using inside
  refine ⟨W, ?_, fun j B t hj ↦ ?_⟩
  · refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
    obtain ⟨j, hj⟩ := L.isOpenCover.exists_mem x
    obtain ⟨V, aff, mem, sub⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hj
    refine ⟨V, mem, aff, ?_⟩
    rw [← W.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι]
    have heq : W ⊓ V = X.basicOpen (CubePerf.rs X sub (r j)) := by
      rw [show X.basicOpen (CubePerf.rs X sub (r j)) = V ⊓ X.basicOpen (r j) from X.basicOpen_res ..,
        ← eq, inf_comm W (L.opens j), ← inf_assoc, inf_eq_left.mpr sub, inf_comm]
    rw [heq]
    exact aff.basicOpen _
  · rw [← hr j B t hj, ← landsIn_basicOpen hj, ← eq, landsIn_inf, and_iff_left hj]

open WeakNeron.TorsionPolarization in
/-- The product of two sections cuts out the intersection of their unit loci,
on points over every test ring. -/
private theorem productUnitLocus {R I J : Type} [CommRing R] (X : Over (Spec (.of R)))
    {L : LineBundle X.left I} {N : LineBundle X.left J} (u : L.H0 R) (v : N.H0 R)
    {U V : X.left.Opens} (hu : NonvanishingOn L u.val U) (hv : NonvanishingOn N v.val V) :
    ∃ w : (L.mul N).H0 R, NonvanishingOn (L.mul N) w.val (U ⊓ V) := by
  let f (i : I × J) := u.val i.1 * v.val i.2
  have sec : f ∈ (L.mul N).H0 R := by
    refine ⟨⟨fun i ↦ (u.prop.1.1 i.1).mul (v.prop.1.1 i.2), fun i j B t hi hj ↦ ?_⟩,
      fun i B t ht ↦ ?_⟩
    · obtain ⟨hi₁,hi₂⟩ := landsIn_inf.mp hi
      obtain ⟨hj₁,hj₂⟩ := landsIn_inf.mp hj
      change u.val i.1 B t * v.val i.2 B t = (L.transition i.1 j.1 B t * N.transition i.2 j.2 B t) * _
      rw [u.prop.1.2 _ _ _ t hi₁ hj₁, v.prop.1.2 _ _ _ t hi₂ hj₂]
      change _ = _ * (u.val j.1 B t * v.val j.2 B t)
      ring
    · change u.val i.1 B t * v.val i.2 B t = 0
      by_cases h : LandsIn t (L.opens i.1)
      · exact mul_eq_zero_of_right _ (v.prop.2 _ _ _ (fun h' ↦ ht (landsIn_inf.mpr ⟨h,h'⟩)))
      · exact mul_eq_zero_of_left (u.prop.2 _ _ _ h) _
  refine ⟨⟨f,sec⟩,fun i B t h ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := landsIn_inf.mp h
  change LandsIn t (U ⊓ V) ↔ IsUnit (u.val i.1 B t * v.val i.2 B t)
  rw [landsIn_inf, IsUnit.mul_iff, hu _ _ _ h₁, hv _ _ _ h₂]

/-- At every finite prime, some power of the physical signed line has an
integral section with affine nonvanishing locus meeting the closed fibre.
The point in that locus is the generic point of the actual special fibre. -/
theorem MarkedPrincipalCMStage.affinePowerAtPrime {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (seed : G.HasProjectiveGenericFibre) (n : ℕ) (hn : n ≠ 0) :
    let A := G.principal.group
    ∀ (v : PrimeSpectrum (𝓞 F)) (_ : v.asIdeal ≠ ⊥),
      let R := Localization.AtPrime v.asIdeal
      let j := algebraMap (𝓞 F) R
      let Y := (Over.pullback (specMap j)).obj A
      let π := pullback.fst A.hom (specMap j)
      let Z := (Over.pullback (specMap (IsLocalRing.residue R))).obj Y
      letI := IsAbelianScheme.isIntegral_over_field Z
      let ξ := Z.left.fromSpecResidueField (genericPoint Z.left) ≫ pullback.fst Y.hom _
      ∃ (d : ℕ) (_ : 0 < d) (_ : d.Coprime n) (J : Type) (H : LineBundle Y.left J) (t : H.H0 R) (W : Y.left.Opens),
        H.picClass = d • Pic.pull π G.principal.line.picClass ∧ IsAffineOpen W ∧ LandsIn ξ W ∧
        WeakNeron.TorsionPolarization.NonvanishingOn H t.val W := by
  intro A v h R j Y π Z ξ
  obtain ⟨U, B, u, aff, hit, cut, d, pos, prime, w, a, ha, unit, _⟩ :=
    G.primitiveAffineTwist seed n hn v h
  let N := ((G.principal.line.pow d).mul B.inv).pull π
  let B' := B.pull π
  let u' : B'.H0 (X := Y.left) R := Variety.pullSections (X := A) (X' := Y) j pullback.condition rfl u
  have cut' : WeakNeron.TorsionPolarization.NonvanishingOn B' u'.val (π ⁻¹ᵁ U) :=
    fun i C y hy ↦ landsIn_preimage.trans (cut i C (y ≫ π) (landsIn_preimage.mp hy))
  obtain ⟨V, iV, cuts⟩ := sectionUnitLocus N w.prop.1
  obtain ⟨t, ht⟩ := productUnitLocus Y u' w cut' cuts
  have square : IsPullback π Y.hom A.hom (specMap j) := IsPullback.of_hasPullback ..
  have : IsAffineHom π := MorphismProperty.of_isPullback square.flip inferInstance
  have af := ((aff.preimage π).preimage V.ι).image_of_isOpenImmersion V.ι
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at af
  refine ⟨d,pos,prime,_,B'.mul N,t,_,?_,af,landsIn_inf.mpr ⟨landsIn_preimage.mpr hit, (cuts a _ ξ ha).mpr unit⟩,ht⟩
  change Pic.pull π B.picClass + Pic.pull π ((G.principal.line.pow d).picClass + -B.picClass) = _
  rw [LineBundle.picClass_pow, map_add, map_neg, map_nsmul]
  abel

/-- Apply the marked-stage construction to the selected physical group. -/
theorem physicalIntegralModel_affinePowerAtPrime (P : Parameters k) (s n : ℕ) (hn : n ≠ 0) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let A := G.principal.group
    ∀ (v : PrimeSpectrum (𝓞 M.F)) (_ : v.asIdeal ≠ ⊥),
      let R := Localization.AtPrime v.asIdeal
      let j := algebraMap (𝓞 M.F) R
      let Y := (Over.pullback (specMap j)).obj A
      let π := pullback.fst A.hom (specMap j)
      let Z := (Over.pullback (specMap (IsLocalRing.residue R))).obj Y
      letI := IsAbelianScheme.isIntegral_over_field Z
      let ξ := Z.left.fromSpecResidueField (genericPoint Z.left) ≫ pullback.fst Y.hom _
      ∃ (d : ℕ) (_ : 0 < d) (_ : d.Coprime n) (J : Type) (H : LineBundle Y.left J) (t : H.H0 R) (W : Y.left.Opens),
        H.picClass = d • Pic.pull π G.principal.line.picClass ∧ IsAffineOpen W ∧ LandsIn ξ W ∧
        WeakNeron.TorsionPolarization.NonvanishingOn H t.val W :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.affinePowerAtPrime
    (physicalIntegralModel_hasProjectiveGenericFibre P s) n hn

open IsLocalRing Polynomial in
private theorem henselianValuationOfAlgClosed {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K) :
    HenselianLocalRing V := by
  constructor
  intro f hf x hx _
  have split : f.Splits := (IsAlgClosed.splits (f.map (algebraMap V K))).of_splits_map_of_injective
    Subtype.val_injective (fun a ha ↦ IsIntegrallyClosed.algebraMap_eq_of_integral
      ⟨f, hf, (eval₂_eq_eval_map _).trans (isRoot_of_mem_roots ha)⟩)
  have root : (f.map (residue V)).IsRoot (residue V x) := by
    rw [IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply, residue_eq_zero_iff]
    exact hx
  have mem := (mem_roots (hf.map (residue V)).ne_zero).mpr root
  rw [split.roots_map_of_ne_zero (hf.map (residue V)).ne_zero] at mem
  obtain ⟨y,hy,eqn⟩ := Multiset.mem_map.mp mem
  exact ⟨y, isRoot_of_mem_roots hy, (residue_eq_zero_iff _).mp (by rw [map_sub, eqn, sub_self])⟩

open IsLocalRing in
private theorem factorAtClosedPrime {O V : Type} [CommRing O] [CommRing V] [IsLocalRing V]
    (ρ : O →+* V) :
    let v := PrimeSpectrum.comap ρ (closedPoint V)
    ∃ φ : Localization.AtPrime v.asIdeal →+* V, IsLocalHom φ ∧
      φ.comp (algebraMap O _) = ρ := by
  intro v
  let R := Localization.AtPrime v.asIdeal
  have units (y : v.asIdeal.primeCompl) : IsUnit (ρ y) := notMem_maximalIdeal.mp y.property
  let φ : R →+* V := IsLocalization.lift (M := v.asIdeal.primeCompl) units
  have eqn : φ.comp (algebraMap O R) = ρ := IsLocalization.lift_comp _
  refine ⟨φ, ((local_hom_tfae φ).out 1 5).mpr ?_, eqn⟩
  apply (Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := v.asIdeal)).mp
  change ((maximalIdeal V).comap φ).comap (algebraMap O R) = _
  rw [Ideal.comap_comap, eqn]
  rfl

open WeakNeron.TorsionPolarization IsLocalRing in
/-- At every finite reading, a tame power of the physical signed line has an
affine section locus meeting the closed fibre of the actual valuation-ring
model. The finite prime used for normalization is the centre of that reading. -/
theorem MarkedPrincipalCMStage.affinePowerAtPlace {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (seed : G.HasProjectiveGenericFibre) (n : ℕ) (hn : n ≠ 0)
    (σ : F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let A := G.principal.group
    let V := embValRing (p := p)
    let b := integralBase σ p
    let B := (Over.pullback b).obj A
    let π := pullback.fst A.hom b
    let z := pullback.fst B.hom (specMap (residue V))
    ∃ (d : ℕ) (_ : 0 < d) (_ : d.Coprime n) (J : Type) (H : LineBundle B.left J)
      (u : H.H0 V) (W : B.left.Opens), H.picClass = d • Pic.pull π G.principal.line.picClass ∧
        IsAffineOpen W ∧ (∃ x, x ∈ z ⁻¹ᵁ W) ∧ NonvanishingOn H u.val W := by
  intro A V b B π z
  let := G.action
  let ρ : 𝓞 F →+* V := (σ.comp (algebraMap (𝓞 F) F)).codRestrict V.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp σ))
  let v := PrimeSpectrum.comap ρ (closedPoint V)
  have hv : v.asIdeal ≠ ⊥ := by
    have mem : (p : 𝓞 F) ∈ v.asIdeal := by
      change ρ (p : 𝓞 F) ∈ maximalIdeal V
      rw [map_natCast, Valuation.mem_maximalIdeal_iff]
      change ‖ιₚ (p : ℂ)‖ < 1
      simpa using norm_p_lt_one (p := p)
    intro zero
    rw [zero, Ideal.mem_bot] at mem
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) mem
  let R := Localization.AtPrime v.asIdeal
  let j := specMap (algebraMap (𝓞 F) R)
  let Y := (Over.pullback j).obj A
  let r := specMap (residue R)
  let Z := (Over.pullback r).obj Y
  let y := pullback.fst Y.hom r
  have : IsIntegral Z.left := IsAbelianScheme.isIntegral_over_field Z
  obtain ⟨φ, loc, fac⟩ := factorAtClosedPrime ρ
  obtain ⟨h, square, proj⟩ := ModelDescent.factor_linear_base_change (specMap φ) j (d := b)
    (ModelDescent.spMap_comp_eq fac) (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) b)
  obtain ⟨d, pos, prime, J, H, u, W, cls, aff, meets, cut⟩ := G.affinePowerAtPrime seed n hn v hv
  have : IsAffineHom h.left := MorphismProperty.of_isPullback square.isPullback.flip inferInstance
  let g := Z.left.fromSpecResidueField (genericPoint Z.left)
  let x := g (closedPoint _)
  have atPoint : y x ∈ W := landsIn_iff_mem.mp meets
  have image : Y.hom (y x) = closedPoint R := by
    have q : Y.hom (y x) = r (Z.hom x) := congr($(pullback.condition (f := Y.hom) (g := r)) x)
    rw [q, Subsingleton.elim (Z.hom x) (closedPoint _)]
    exact comap_closedPoint (residue R)
  obtain ⟨w, hw, hw'⟩ := Scheme.exists_preimage_of_isPullback square.isPullback (y x) (closedPoint V)
    (image.trans (comap_closedPoint φ).symm)
  have hz : w ∈ Set.range z := by
    rw [show Set.range z = _ from WeakNeron.LocalPoints.range_fst_residue B.hom]
    exact hw'
  obtain ⟨t, rfl⟩ := hz
  let H' := H.pull h.left
  let u' : H'.H0 (X := B.left) V := Variety.pullSections (X := Y) (X' := B) φ square.isPullback.w rfl u
  refine ⟨d,pos,prime,J,H',u',h.left ⁻¹ᵁ W,?_,aff.preimage _,⟨t,show h.left (z t) ∈ W by rwa [hw]⟩,
    fun i S a ha ↦ landsIn_preimage.trans (cut i S (a ≫ h.left) (landsIn_preimage.mp ha))⟩
  change Pic.pull h.left H.picClass = _
  rw [cls, map_nsmul, ← Pic.pull_comp, proj]
  rfl

open WeakNeron.TorsionPolarization IsLocalRing in
/-- Apply the marked-stage construction to the selected physical group. -/
theorem physicalIntegralModel_affinePowerAtPlace (P : Parameters k) (s n : ℕ) (hn : n ≠ 0)
    (σ : (physicalIntegralModel P s).F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let V := embValRing (p := p)
    let b := integralBase σ p
    let B := (Over.pullback b).obj A
    let π := pullback.fst A.hom b
    let z := pullback.fst B.hom (specMap (residue V))
    ∃ (d : ℕ) (_ : 0 < d) (_ : d.Coprime n) (J : Type) (H : LineBundle B.left J)
      (u : H.H0 V) (W : B.left.Opens), H.picClass = d • Pic.pull π M.stage.principal.line.picClass ∧
        IsAffineOpen W ∧ (∃ x, x ∈ z ⁻¹ᵁ W) ∧ NonvanishingOn H u.val W :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.affinePowerAtPlace
    (physicalIntegralModel_hasProjectiveGenericFibre P s) n hn σ p

open WeakNeron.TorsionPolarization AddGrpObj in
private theorem affineCoverOfSignedSection {F : Type} [CommRing F] [IsLocalRing F]
    (A : Over (Spec (.of F))) [IsAbelianScheme A] {I : Type} (L : LineBundle A.left I)
    (par : L.picClass.ParallelogramLaw) (m : ℕ) (hm : m ≠ 0) {d : ℕ} {J : Type} (H : LineBundle A.left J)
    (cls : H.picClass = d • L.picClass) (u : H.H0 F) {U : A.left.Opens}
    (aff : IsAffineOpen U) (cut : NonvanishingOn H u.val U)
    {T : Type} [Finite T] (a : T → (𝟙_ _ ⟶ A)) (cover : TopologicalSpace.IsOpenCover fun j ↦
      (translation (a j)).left ⁻¹ᵁ U ⊓ (translation (-(m • a j))).left ⁻¹ᵁ U) :
    ∃ (T : Type) (_ : Finite T) (W : T → A.left.Opens), TopologicalSpace.IsOpenCover W ∧
      ∀ j, IsAffineOpen (W j) ∧ ∃ (N : LineBundle A.left (Fin (m+1) → J)) (t : N.H0 F),
        N.picClass = ((m+1)*d) • L.picClass ∧ NonvanishingOn N t.val (W j) := by
  refine ⟨T, inferInstance, _, cover, fun j ↦ ?_⟩
  let f (a : 𝟙_ _ ⟶ A) := (translation a).left
  have iso (a : 𝟙_ _ ⟶ A) : IsIso (f a) :=
    inferInstanceAs (IsIso ((Over.forget _).map (translation a)))
  have separated : A.left.IsSeparated := by
    rw [A.left.isSeparated_iff, ← terminal.comp_from A.hom]
    infer_instance
  refine ⟨(aff.preimage (f (a j))).inf (aff.preimage (f (-(m • (a j))))), ?_⟩
  let points : Fin (m+1) → (𝟙_ _ ⟶ A) := Fin.cons (-(m • (a j))) (fun _ ↦ (a j))
  let maps (i : Fin (m+1)) := f (points i)
  let N := LineBundle.pi fun i ↦ H.pull (maps i)
  let t := productOfPullbacks (A := A) H maps u.prop.1
  have parH : Pic.ParallelogramLaw (A := A) H.picClass := by
    intro T x y
    have h := congrArg (d • ·) (par x y)
    simpa only [Pic.atPoint, cls, map_nsmul, nsmul_add, smul_comm d 2] using h
  have cl : N.picClass = (m+1) • H.picClass := by
    simpa [N, maps, points, f, Fin.sum_univ_succ, Pic.atPoint] using balanced_translate_class H parH (a j) m
  refine ⟨N, t, by rw [cl, cls, smul_smul], ?_⟩
  intro i B y hy
  have units (b : Fin (m+1)) : IsUnit (u.val (i b) B (y ≫ maps b)) ↔ LandsIn y (maps b ⁻¹ᵁ U) :=
    (cut _ _ _ (landsIn_preimage.mp ((landsIn_iInf _).mp hy b))).symm.trans landsIn_preimage.symm
  change _ ↔ IsUnit (if LandsIn y (N.opens i) then ∏ b, u.val (i b) B (y ≫ maps b) else 0)
  rw [ite_eq_left hy, IsUnit.prod_iff, landsIn_inf]
  simp only [Finset.mem_univ, forall_const, units]
  constructor
  · rintro ⟨ha,hb⟩ b
    exact Fin.cases (by simpa [maps,points] using hb) (fun l ↦ by simpa [maps,points] using ha) b
  · intro h
    let l : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    exact ⟨by simpa [maps,points] using h l.succ, by simpa [maps,points] using h 0⟩

open WeakNeron.TorsionPolarization PointFn in
/-- Changing the line by a Picard isomorphism preserves the entire unit locus
of a section, including its values on nonreduced test rings. -/
private theorem transportSectionLocus {R I J : Type} [CommRing R] (A : Over (Spec (.of R)))
    (L : LineBundle A.left I) (N : LineBundle A.left J) (eqn : L.picClass = N.picClass)
    (u : N.H0 R) {W : A.left.Opens} (cut : NonvanishingOn N u.val W) :
    ∃ t : L.H0 R, NonvanishingOn L t.val W := by
  obtain ⟨φ, f, unit, read⟩ := Variety.exists_isSectionLift (X := A) (N := L) (L := N)
    (𝟙 A) (by simpa using eqn)
  obtain ⟨V, _, cutV⟩ := sectionUnitLocus L (φ u).prop.1
  obtain ⟨_, hu⟩ := unit
  suffices V = W by exact ⟨φ u, this ▸ cutV⟩
  ext x
  let y := A.left.fromSpecStalk x
  obtain ⟨i, hi⟩ := L.exists_landsIn y
  obtain ⟨j, hj⟩ := N.exists_landsIn y
  have val := read u i j _ y hi (by simpa using hj)
  simp only [Over.id_left, Category.comp_id] at val
  have hunit := hu (i,j) _ y (landsIn_inf.mpr ⟨hi, by simpa using hj⟩)
  have equiv : LandsIn y V ↔ LandsIn y W := by
    rw [cutV i _ y hi, cut j _ y hj, val, IsUnit.mul_iff, and_iff_right hunit]
  simpa [y, landsIn_iff_mem] using equiv

open WeakNeron.TorsionPolarization PointFn ProjSpace in
private theorem finitePolarizationOfAffineCover {R I T : Type} [CommRing R] [Finite T]
    (A : Over (Spec (.of R))) [IsProper A.hom] (L : LineBundle A.left I)
    (W : T → A.left.Opens) (cover : TopologicalSpace.IsOpenCover W)
    (aff : ∀ i, IsAffineOpen (W i)) (sections : ∀ i, ∃ u : L.H0 R, NonvanishingOn L u.val (W i)) :
    ∃ f : A.left ⟶ ProjSpace T ⨯ Spec (.of R), IsFinite f ∧ f ≫ Limits.prod.snd = A.hom ∧
      Pic.pull (f ≫ Limits.prod.fst) (hyperplaneBundle T).picClass = L.picClass := by
  choose u cut using sections
  obtain ⟨g, cls, hg⟩ := L.exists_picClass_eq_pull_hyperplane (𝟙 A.left)
    (s := fun i ↦ (u i).val) (fun i ↦ (u i).prop.1) (by
      intro i K _ y hy
      obtain ⟨t, ht⟩ := exists_landsIn_of_isOpenCover cover y
      simpa using ⟨t, ((cut t i _ y (by simpa using hy)).mp ht).ne_zero⟩)
  let f := Limits.prod.lift g A.hom
  let N := (hyperplaneBundle T).pull (Limits.prod.fst : ProjSpace T ⨯ Spec (.of R) ⟶ ProjSpace T)
  have c (i : T) : f ⁻¹ᵁ (N.opens i) = W i := by
    ext x
    let y := A.left.fromSpecStalk x
    obtain ⟨j,hj⟩ := L.exists_landsIn y
    have h : LandsIn y (((hyperplaneBundle T).pull g).opens i) ↔ LandsIn y (W i) :=
      ((hg j _ y hj).landsIn_iff_isUnit i).trans (cut i j _ y hj).symm
    have pre : f ⁻¹ᵁ (N.opens i) = ((hyperplaneBundle T).pull g).opens i := by
      simp only [N, LineBundle.pull_opens, ← Scheme.Hom.comp_preimage, f, Limits.prod.lift_fst]
    rw [pre]
    simpa [y, landsIn_iff_mem] using h
  have fstAff : IsAffineHom (Limits.prod.fst : ProjSpace T ⨯ Spec (.of R) ⟶ ProjSpace T) :=
    MorphismProperty.of_isPullback (.flip (.of_hasBinaryProduct' (ProjSpace T) (Spec (.of R)))) inferInstance
  have hAff : IsAffineHom f := isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ by
    obtain ⟨i, hi⟩ := N.isOpenCover.exists_mem x
    exact ⟨_, hi, (isAffineOpen_chart i).preimage _, c i ▸ aff i⟩
  have sndProper : IsProper (Limits.prod.snd : ProjSpace T ⨯ Spec (.of R) ⟶ _) :=
    isProjEmbedding_projSpace.isProper
  have comp : IsProper (f ≫ Limits.prod.snd) := by simpa [f] using (inferInstance : IsProper A.hom)
  refine ⟨f, IsFinite.iff_isProper_and_isAffineHom.mpr ⟨IsProper.of_comp f Limits.prod.snd, hAff⟩,
    Limits.prod.lift_snd .., ?_⟩
  rw [show f ≫ Limits.prod.fst = g from Limits.prod.lift_fst ..]
  exact cls.symm

open WeakNeron.TorsionPolarization in
/-- On every geometric special fibre of the chosen integral group a common
positive power of the signed class has a finite cover by affine section loci.
The representatives of this class are the two opposite translates. -/
theorem physicalIntegralModel_geometricAffineCover (P : Parameters k) (s n : ℕ) (hn : n ≠ 0) :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let L := M.stage.principal.line
    ∀ (v : PrimeSpectrum (𝓞 M.F)) (_ : v.asIdeal ≠ ⊥),
      let R := Localization.AtPrime v.asIdeal
      let j := specMap (algebraMap (𝓞 M.F) R)
      let Y := (Over.pullback j).obj A
      let r := specMap (IsLocalRing.residue R)
      let Z := (Over.pullback r).obj Y
      let F := AlgebraicClosure (IsLocalRing.ResidueField R)
      let e := specMap (algebraMap (IsLocalRing.ResidueField R) F)
      let B := (Over.pullback e).obj Z
      let p := pullback.fst Z.hom e ≫ pullback.fst Y.hom r ≫ pullback.fst A.hom j
      ∃ (m : ℕ) (_ : 0 < m) (_ : m.Coprime n) (T : Type) (_ : Finite T) (W : T → B.left.Opens),
        TopologicalSpace.IsOpenCover W ∧ ∀ t, IsAffineOpen (W t) ∧
        ∃ (I : Type) (N : LineBundle B.left I) (u : N.H0 F),
          N.picClass = m • Pic.pull p L.picClass ∧ NonvanishingOn N u.val (W t) := by
  intro M A L v hv R j Y r Z F e B p
  obtain ⟨d, hd, prime, J, H, u, U, cls, aff, hit, cut⟩ := physicalIntegralModel_affinePowerAtPrime P s n hn v hv
  let z : Z.left ⟶ Y.left := pullback.fst Y.hom r
  let b : B.left ⟶ Z.left := pullback.fst Z.hom e
  let a : Y.left ⟶ A.left := pullback.fst A.hom j
  have sqz : IsPullback z Z.hom Y.hom r := IsPullback.of_hasPullback ..
  have sqb : IsPullback b B.hom Z.hom e := IsPullback.of_hasPullback ..
  have : IsAffineHom z := MorphismProperty.of_isPullback sqz.flip inferInstance
  have : IsAffineHom b := MorphismProperty.of_isPullback sqb.flip inferInstance
  have : Surjective b := MorphismProperty.of_isPullback sqb.flip inferInstance
  let U' : B.left.Opens := b ⁻¹ᵁ (z ⁻¹ᵁ U)
  have : IsIntegral Z.left := IsAbelianScheme.isIntegral_over_field Z
  let η := genericPoint Z.left
  have pre : LandsIn (Z.left.fromSpecResidueField η) (z ⁻¹ᵁ U) := landsIn_preimage.mp hit
  have nonempty : (U' : Set B.left).Nonempty := by
    have ne : ((z ⁻¹ᵁ U : Z.left.Opens) : Set Z.left).Nonempty := ⟨_, landsIn_iff_mem.mp pre⟩
    exact ne.preimage b.surjective
  let H' := (H.pull z).pull b
  let L' := ((L.pull a).pull z).pull b
  have par := parallelogram_baseChange e ((L.pull a).pull z)
    (parallelogram_baseChange r (L.pull a) (parallelogram_baseChange j L M.stage.parallelogram))
  let u₁ : (H.pull z).H0 (X := Z.left) _ := Variety.pullSections (X := Y) (X' := Z)
    (IsLocalRing.residue R) pullback.condition rfl u
  let u₂ : H'.H0 (X := B.left) F := Variety.pullSections (X := Z) (X' := B)
    (algebraMap (IsLocalRing.ResidueField R) F) pullback.condition rfl u₁
  have cut₂ : NonvanishingOn H' u₂.val U' := fun i C y hy ↦ landsIn_preimage.trans
    (landsIn_preimage.trans (cut i C ((y ≫ b) ≫ z) (landsIn_preimage.mp (landsIn_preimage.mp hy))))
  have cl : H'.picClass = d • L'.picClass := by
    change Pic.pull b (Pic.pull z H.picClass) = d • Pic.pull b (Pic.pull z (Pic.pull a L.picClass))
    rw [cls, map_nsmul, map_nsmul]
  obtain ⟨J₀, translated⟩ := exists_weighted_translate_cover (A := B) hn nonempty
  obtain ⟨T, fin, W, cover, all⟩ := affineCoverOfSignedSection B L' par n hn H' cl u₂
    ((aff.preimage z).preimage b) cut₂ (fun j : J₀ ↦ j.val) translated
  refine ⟨(n+1)*d, mul_pos (Nat.succ_pos _) hd, (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)).mul_left prime,
    T, fin, W, cover, fun i ↦ ?_⟩
  obtain ⟨hi, N, t, eqn, ht⟩ := all i
  refine ⟨hi, _, N, t, eqn.trans ?_, ht⟩
  change ((n+1)*d) • Pic.pull b (Pic.pull z (Pic.pull a L.picClass)) = _
  rw [← Pic.pull_comp, ← Pic.pull_comp]
  rfl

/-- The geometric fibre of the actual signed group at every finite prime has
a finite map to relative projective space whose hyperplane class is a positive
multiple of the chosen polarization. -/
theorem physicalIntegralModel_finitePolarization (P : Parameters k) (s n : ℕ) (hn : n ≠ 0) :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let L := M.stage.principal.line
    ∀ (v : PrimeSpectrum (𝓞 M.F)) (_ : v.asIdeal ≠ ⊥),
      let R := Localization.AtPrime v.asIdeal
      let j := specMap (algebraMap (𝓞 M.F) R)
      let Y := (Over.pullback j).obj A
      let r := specMap (IsLocalRing.residue R)
      let Z := (Over.pullback r).obj Y
      let F := AlgebraicClosure (IsLocalRing.ResidueField R)
      let e := specMap (algebraMap (IsLocalRing.ResidueField R) F)
      let B := (Over.pullback e).obj Z
      let p := pullback.fst Z.hom e ≫ pullback.fst Y.hom r ≫ pullback.fst A.hom j
      ∃ (m : ℕ) (_ : 0 < m) (_ : m.Coprime n) (T : Type) (_ : Finite T)
        (f : B.left ⟶ ProjSpace T ⨯ Spec (.of F)), IsFinite f ∧ f ≫ Limits.prod.snd = B.hom ∧
        Pic.pull (f ≫ Limits.prod.fst) (ProjSpace.hyperplaneBundle T).picClass = m • Pic.pull p L.picClass := by
  intro M A L v hv R j Y r Z F e B p
  obtain ⟨m, hm, prime, T, _, W, cover, all⟩ := physicalIntegralModel_geometricAffineCover P s n hn v hv
  let N := (L.pull p).pow m
  have cls : N.picClass = m • Pic.pull p L.picClass := LineBundle.picClass_pow ..
  obtain ⟨f, fin, base, hyper⟩ := finitePolarizationOfAffineCover B N W cover (fun i ↦ (all i).1) (fun i ↦ by
    obtain ⟨_, H, u, same, cut⟩ := (all i).2
    exact transportSectionLocus B N H (cls.trans same.symm) u cut)
  exact ⟨m, hm, prime, T, inferInstance, f, fin, base, hyper.trans cls⟩

open WeakNeron.TorsionPolarization in
/-- At every finite reading of every embedding, a tame power of the signed
line is the hyperplane class of a finite map on the entire valuation-ring
model. Its translation sections lift from the geometric closed fibre. -/
theorem MarkedPrincipalCMStage.finitePolarizationAtPlace {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (seed : G.HasProjectiveGenericFibre) (n : ℕ) (hn : n ≠ 0)
    (σ : F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let A := G.principal.group
    let V := embValRing (p := p)
    let b := integralBase σ p
    let B := (Over.pullback b).obj A
    let L := G.principal.line.pull (pullback.fst A.hom b)
    ∃ (m : ℕ) (_ : 0 < m) (_ : m.Coprime n) (T : Type) (_ : Finite T)
      (f : B.left ⟶ ProjSpace T ⨯ Spec (.of V)), IsFinite f ∧ f ≫ Limits.prod.snd = B.hom ∧
        Pic.pull (f ≫ Limits.prod.fst) (ProjSpace.hyperplaneBundle T).picClass = m • L.picClass := by
  intro A V b B L
  let : HenselianLocalRing V := henselianValuationOfAlgClosed V
  let : IsAlgClosed (IsLocalRing.ResidueField V) :=
    ((Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
      (IsLocalRing.residue_surjective (R := V))).isAlgClosed
  obtain ⟨d, pos, prime, J, H, u, U, cls, aff, hit, cut⟩ :=
    G.affinePowerAtPlace seed n hn σ p
  obtain ⟨T, _, a, translated⟩ := exists_weighted_translate_cover_local B hn U hit
  obtain ⟨I, _, W, cover, all⟩ := affineCoverOfSignedSection B L
    (parallelogram_baseChange b G.principal.line G.parallelogram) n hn H cls u aff cut a translated
  let m := (n+1)*d
  let N := L.pow m
  have eqn : N.picClass = m • L.picClass := LineBundle.picClass_pow ..
  obtain ⟨f, fin, baseEq, hyp⟩ := finitePolarizationOfAffineCover B N W cover (fun i ↦ (all i).1) (fun i ↦ by
    obtain ⟨H',u',same,cut'⟩ := (all i).2
    exact transportSectionLocus B N H' (eqn.trans same.symm) u' cut')
  exact ⟨m,mul_pos (Nat.succ_pos _) pos,(Nat.coprime_self_add_left.mpr (Nat.coprime_one_left n)).mul_left prime,
    I,inferInstance,f,fin,baseEq,hyp.trans eqn⟩

open WeakNeron.TorsionPolarization in
/-- Apply the marked-stage construction to the selected physical group. -/
theorem physicalIntegralModel_finitePolarizationAtPlace (P : Parameters k) (s n : ℕ) (hn : n ≠ 0)
    (σ : (physicalIntegralModel P s).F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let A := M.stage.principal.group
    let V := embValRing (p := p)
    let b := integralBase σ p
    let B := (Over.pullback b).obj A
    let L := M.stage.principal.line.pull (pullback.fst A.hom b)
    ∃ (m : ℕ) (_ : 0 < m) (_ : m.Coprime n) (T : Type) (_ : Finite T)
      (f : B.left ⟶ ProjSpace T ⨯ Spec (.of V)), IsFinite f ∧ f ≫ Limits.prod.snd = B.hom ∧
        Pic.pull (f ≫ Limits.prod.fst) (ProjSpace.hyperplaneBundle T).picClass = m • L.picClass :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.finitePolarizationAtPlace
    (physicalIntegralModel_hasProjectiveGenericFibre P s) n hn σ p

/-- On the named integral group, one level prime to the residue characteristic
gives projective coordinates for the multiplication pullback of the chosen
signed line at every finite reading outside a common finite set. -/
theorem physicalIntegralModel_cofiniteProjective (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let G := M.stage
    ∃ (N q : ℕ), N ≠ 0 ∧ 0 < q ∧ ∀ (σ : M.F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ N →
      p.Coprime q ∧
      let f := integralBase σ p
      let A := (Over.pullback f).obj G.principal.group
      let L := G.principal.line.pull (pullback.fst G.principal.group.hom f)
      ∃ (I : Type) (_ : Finite I) (H : LineBundle A.left I), H.IsProjEmbedding A.hom ∧
        H.picClass = (L.pull (q • 𝟙 A).left).picClass := by
  classical
  intro M G
  let := G.action
  let A := G.principal.group
  let L := G.principal.line
  let π := pullback.fst A.hom (specMap (algebraMap (𝓞 M.F) M.F))
  obtain ⟨q, pos, I, fin, H, hc, emb⟩ := physicalIntegralModel_genericProjective P s
  have cls : (H.pow q).picClass = q ^ 2 • Pic.pull π L.picClass := by
    rw [LineBundle.picClass_pow, hc, smul_smul, pow_two]
  obtain ⟨N, hN, good⟩ := cofinite_projectivePower_on_model (O := 𝓞 (P.E s)) A L (q ^ 2) (H.pow q) (emb.pow pos.ne') cls
  refine ⟨N*q, q, mul_ne_zero hN pos.ne', pos, fun σ p hp place prime ↦ ?_⟩
  have hq : ¬p ∣ q := fun h ↦ prime (dvd_mul_of_dvd_right h N)
  obtain ⟨J, embedding, same⟩ := good σ p (fun h ↦ prime (dvd_mul_of_dvd_left h q))
  refine ⟨hp.out.coprime_iff_not_dvd.mpr hq, _, inferInstance, J, embedding, ?_⟩
  change J.picClass = Pic.pull _ (L.pull _).picClass
  rw [Variety.pull_nsmul_eq_sq_smul (parallelogram_baseChange (integralBase σ p) L G.parallelogram)]
  exact same


open WeakNeron.TorsionPolarization in
/-- On the full valuation-ring model, some multiplication level prime to
the residue characteristic embeds the group by the pullback of its signed
line. This holds for all embeddings of the selected model field. -/
theorem MarkedPrincipalCMStage.projectiveAtPlace {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (seed : G.HasProjectiveGenericFibre)
    (σ : F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let b := integralBase σ p
    let B := (Over.pullback b).obj G.principal.group
    let L := G.principal.line.pull (pullback.fst G.principal.group.hom b)
    ∃ (q : ℕ) (_ : 0 < q) (_ : p.Coprime q) (I : Type) (_ : Finite I) (H : LineBundle B.left I),
      H.IsProjEmbedding B.hom ∧ H.picClass = (L.pull (q • 𝟙 B).left).picClass := by
  intro b B L
  have hp := (Fact.out : p.Prime)
  obtain ⟨d, pos, prime, T, _, f, hf, base, cls⟩ :=
    G.finitePolarizationAtPlace seed p hp.ne_zero σ p
  let V := embValRing (p := p)
  let e := specMap V.subtype
  let Y := (Over.pullback e).obj B
  have : IsIntegral Y.left := IsAbelianScheme.isIntegral_over_field Y
  let j : Y.left ⟶ B.left := pullback.fst B.hom e
  have : IsSchemeTheoreticallyDominant e :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  have : IsSchemeTheoreticallyDominant j :=
    .of_isPullback (IsPullback.of_hasPullback B.hom e).flip
  have : IsReduced B.left := IsSchemeTheoreticallyDominant.isReduced j
  have : IrreducibleSpace B.left := by
    have h := (IrreducibleSpace.isIrreducible_univ Y.left).image j j.continuous.continuousOn
    rw [Set.image_univ] at h
    have hd := h.closure
    rw [j.denseRange.closure_range] at hd
    exact (irreducibleSpace_def _).2 hd
  have : IsIntegral B.left := isIntegral_of_irreducibleSpace_of_isReduced _
  let g := f ≫ Limits.prod.fst
  let C := (ProjSpace.hyperplaneBundle T).pull g
  have : IsAffineHom (Limits.prod.fst : ProjSpace T ⨯ Spec (.of V) ⟶ ProjSpace T) :=
    MorphismProperty.of_isPullback (.flip (.of_hasBinaryProduct' (ProjSpace T) (Spec (.of V)))) inferInstance
  obtain ⟨bound, embed⟩ := exists_projective_powers_of_affine_system B C
    (ProjSpace.isLinearSystem_hyperplaneBundle.pull g) (fun i ↦ (ProjSpace.isAffineOpen_chart i).preimage g)
  let m := 1 + bound*p
  have large : bound ≤ m := by have := Nat.le_mul_of_pos_right bound hp.pos; dsimp [m]; omega
  obtain ⟨I, _, H, eqn, embedding⟩ := embed m large
  let q := m*d
  have hq : 0 < q := Nat.mul_pos (by dsimp [m]; omega) pos
  have cop : m.Coprime p := (Nat.coprime_add_mul_right_left 1 p bound).mpr (Nat.coprime_one_left _)
  refine ⟨q,hq,(cop.mul_left prime).symm,_,inferInstance,H.pow q,embedding.pow hq.ne',?_⟩
  change (H.pow q).picClass = Pic.pull _ L.picClass
  rw [Variety.pull_nsmul_eq_sq_smul (parallelogram_baseChange b G.principal.line G.parallelogram),
    LineBundle.picClass_pow, eqn, show C.picClass = d • L.picClass from cls, smul_smul m d, smul_smul, pow_two]

open WeakNeron.TorsionPolarization in
/-- Apply the marked-stage construction to the selected physical group. -/
theorem physicalIntegralModel_projectiveAtPlace (P : Parameters k) (s : ℕ)
    (σ : (physicalIntegralModel P s).F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let M := physicalIntegralModel P s
    let G := M.stage
    let b := integralBase σ p
    let B := (Over.pullback b).obj G.principal.group
    let L := G.principal.line.pull (pullback.fst G.principal.group.hom b)
    ∃ (q : ℕ) (_ : 0 < q) (_ : p.Coprime q) (I : Type) (_ : Finite I) (H : LineBundle B.left I),
      H.IsProjEmbedding B.hom ∧ H.picClass = (L.pull (q • 𝟙 B).left).picClass :=
  (physicalIntegralModel P s).stage.toMarkedPrincipalCMStage.projectiveAtPlace
    (physicalIntegralModel_hasProjectiveGenericFibre P s) σ p

open PointFn Variety in
/-- Express the homogeneous coordinates of a projective presentation after
flat base change in regular functions of the original framed open. -/
private theorem relativeProjectiveCoordinates {R S I J : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : g.Flat) (X : Over (Spec (.of R))) (Y : Over (Spec (.of S)))
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] (π : Y.left ⟶ X.left)
    (cart : IsPullback π Y.hom X.hom (specMap g)) (L : LineBundle X.left I)
    (H : LineBundle Y.left J) (lin : H.IsLinearSystem) (cls : (L.pull π).picClass = H.picClass)
    {U : X.left.Opens} {w : I → PointFn U} (hw : (L.pull U.ι).IsFrame w) :
    ∃ (n : J → ℕ) (c : ∀ j, Fin (n j) → S) (r : ∀ j, Fin (n j) → Γ(U,⊤)),
      ∀ (B : CommRingCat) [IsLocalRing B] (y : Spec B ⟶ Y.left) (x : Spec B ⟶ U),
        x ≫ U.ι = y ≫ π → H.IsHomogeneousCoords y
          (fun j ↦ ∑ t, (Spec.preimage (y ≫ Y.hom)).hom (c j t) * ofSection (r j t) B x) := by
  classical
  obtain ⟨φ,f,hf,ev⟩ := exists_isSectionLift (X := Y) (L := H) (N := L.pull π) (𝟙 Y) (by simpa using cls)
  choose n c u hu using fun j : J ↦ CubePerf.DedekindUniq.exists_sum_sections_of_flat g hg X Y π cart L
    (φ (coordSection lin j))
  choose r hr using fun j (t : Fin (n j)) ↦ hw.exists_eq_mul ((u j t).property.1.pull U.ι)
  refine ⟨n,c,r,?_⟩
  intro B _ y x same
  obtain ⟨i,hi⟩ := (L.pull U.ι).exists_landsIn x
  obtain ⟨j,hj⟩ := H.exists_landsIn y
  have hi' : LandsIn y ((L.pull π).opens i) := landsIn_preimage.mpr (same ▸ landsIn_preimage.mp hi)
  have hiH : LandsIn (y ≫ Over.Hom.left (𝟙 Y)) (H.opens j) := by simpa using hj
  have uf := hf.2 (i,j) B y (landsIn_inf.mpr ⟨hi',landsIn_preimage.mpr hiH⟩)
  have uw := hw.2 i B x hi
  let v := Ring.inverse (w i B x) * f (i,j) B y
  have uv : IsUnit v := uw.ringInverse.mul uf
  have eqn (k : J) : (∑ t, (Spec.preimage (y ≫ Y.hom)).hom (c k t) * ofSection (r k t) B x) =
      v * H.transition j k B y := by
    have e := ev (coordSection lin k) i j B y hi' hiH
    simp only [Over.id_left,Category.comp_id,coordSection_val] at e
    have values (t : Fin (n k)) : (u k t).val i B (y ≫ π) = ofSection (r k t) B x * w i B x := by
      rw [← same]
      exact hr k t i B x hi
    apply uw.mul_right_cancel
    rw [Finset.sum_mul]
    have sumEq : (∑ t, (Spec.preimage (y ≫ Y.hom)).hom (c k t) * ofSection (r k t) B x * w i B x) =
        (φ (coordSection lin k)).val i B y := by
      rw [hu k i B y hi']
      exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_assoc,values t]
    rw [sumEq,e]
    dsimp only [v]
    calc
      _ = (Ring.inverse (w i B x) * w i B x) * (f (i,j) B y * H.transition j k B y) := by
        rw [Ring.inverse_mul_cancel _ uw,one_mul]
      _ = _ := by ring
  have h := (lin.isHomogeneousCoords_transition hj).smul uv
  exact (funext eqn).symm ▸ h

open PointFn Variety in
/-- On one neighborhood of the full arithmetic identity, finitely many
regular functions defined over the model integers separate local test points
after passage to each valuation ring. The functions may depend on the place.
This includes all square-zero tangent tests in the special fibre. -/
theorem physicalIntegralModel_separatingFunctions_of_framedPower (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let D := M.stage.principal
    ∀ {I : Type} (N : LineBundle D.group.left I) {d : ℕ}, 0 < d → N.picClass = d • D.line.picClass →
      ∀ (U : D.group.left.Opens) (w : I → PointFn U), (N.pull U.ι).IsFrame w →
      ∀ (σ : M.F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p],
        let b := integralBase σ p
        ∃ (T : Type) (_ : Finite T) (r : T → Γ(U,⊤)),
          ∀ (B : CommRingCat) [IsLocalRing B] (a : Spec B ⟶ Spec (.of (embValRing (p := p))))
            (x x' : Spec B ⟶ U), (x ≫ U.ι) ≫ D.group.hom = a ≫ b →
            (x' ≫ U.ι) ≫ D.group.hom = a ≫ b →
            (∀ j, ofSection (r j) B x = ofSection (r j) B x') → x = x' := by
  classical
  intro M D I N d hd classN U w frame σ p _ _ b
  let Y := (Over.pullback b).obj D.group
  let π := pullback.fst D.group.hom b
  let V := embValRing (p := p)
  let g : 𝓞 M.F →+* V := (σ.comp (algebraMap (𝓞 M.F) M.F)).codRestrict embValRing.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp σ))
  have flat : g.Flat := by
    let := g.toAlgebra
    have inj : Function.Injective g := fun x y h ↦ Subtype.ext (σ.injective (congrArg (fun t : V ↦ (t : ℂ)) h))
    let : Module.IsTorsionFree (𝓞 M.F) V := Module.IsTorsionFree.of_smul_eq_zero fun a v h ↦ by
      change g a * v = 0 at h
      exact (mul_eq_zero.mp h).imp_left fun h ↦ inj (h.trans (map_zero g).symm)
    exact inferInstanceAs (Module.Flat (𝓞 M.F) V)
  obtain ⟨q,_,_,J,_,H,embed,cls⟩ := physicalIntegralModel_projectiveAtPlace P s σ p
  have powers : ((D.line.pow (q^2)).pull π).picClass = H.picClass := by
    rw [cls]
    change _ = Pic.pull (q • 𝟙 Y).left (D.line.pull π).picClass
    rw [pull_nsmul_eq_sq_smul (parallelogram_baseChange b D.line M.stage.parallelogram)]
    simp only [π,← Pic.pull_picClass,LineBundle.picClass_pow,map_nsmul]
  have cart : IsPullback π Y.hom D.group.hom (specMap g) := IsPullback.of_hasPullback _ _
  have : CompactSpace D.group.left := QuasiCompact.compactSpace_of_compactSpace D.group.hom
  have : QuasiSeparatedSpace D.group.left := (quasiSeparated_iff_quasiSeparatedSpace D.group.hom).mp inferInstance
  have equal : ((N.pow (q^2)).pull π).picClass = (H.pow d).picClass := by
    rw [LineBundle.picClass_pow, ← powers]
    simp only [← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul, classN, smul_comm d (q^2)]
  obtain ⟨n,c,r,hr⟩ := relativeProjectiveCoordinates g flat D.group Y π cart (N.pow (q^2))
    (H.pow d) (embed.pow hd.ne').isLinearSystem equal (origin_power_frame N frame (q^2))
  refine ⟨(j : Fin d → J) × Fin (n j),inferInstance,fun v ↦ r v.1 v.2,?_⟩
  intro B _ a x x' hx hx' reads
  let y := cart.lift (x ≫ U.ι) a hx
  let y' := cart.lift (x' ≫ U.ι) a hx'
  have hy : y ≫ π = x ≫ U.ι := cart.lift_fst ..
  have hy' : y' ≫ π = x' ≫ U.ι := cart.lift_fst ..
  have same : y ≫ Y.hom = y' ≫ Y.hom := (cart.lift_snd ..).trans (cart.lift_snd ..).symm
  have eqn : (fun j ↦ ∑ t, (Spec.preimage (y ≫ Y.hom)).hom (c j t) * ofSection (r j t) B x) =
      (fun j ↦ ∑ t, (Spec.preimage (y' ≫ Y.hom)).hom (c j t) * ofSection (r j t) B x') := by
    rw [same]
    exact funext fun j ↦ Finset.sum_congr rfl fun t _ ↦ congrArg (_ * ·) (reads ⟨j,t⟩)
  have equal := (embed.pow hd.ne').eq_of_isHomogeneousCoords same (hr B y x hy.symm) (eqn.symm ▸ hr B y' x' hy'.symm) ((H.pow d).exists_landsIn y)
  exact (cancel_mono U.ι).mp (hy.symm.trans ((congrArg (· ≫ π) equal).trans hy'))

open PointFn Variety in
/-- On one neighborhood of the full arithmetic identity, finitely many
regular functions defined over the model integers separate local test points
after passage to each valuation ring. The functions may depend on the place.
This includes all square-zero tangent tests in the special fibre. -/
theorem physicalIntegralModel_separatingFunctions_of_frame (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let D := M.stage.principal
    ∀ (U : D.group.left.Opens) (w : D.chart → PointFn U), (D.line.pull U.ι).IsFrame w →
      ∀ (σ : M.F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p],
        let b := integralBase σ p
        ∃ (T : Type) (_ : Finite T) (r : T → Γ(U,⊤)),
          ∀ (B : CommRingCat) [IsLocalRing B] (a : Spec B ⟶ Spec (.of (embValRing (p := p))))
            (x x' : Spec B ⟶ U), (x ≫ U.ι) ≫ D.group.hom = a ≫ b →
            (x' ≫ U.ι) ≫ D.group.hom = a ≫ b →
            (∀ j, ofSection (r j) B x = ofSection (r j) B x') → x = x' := by
  intro M D
  exact physicalIntegralModel_separatingFunctions_of_framedPower P s D.line Nat.one_pos (one_smul _ _).symm

open PointFn TrivSqZeroExt CommRingCat in
/-- Projective functions separating dual-number points span all cotangent
directions in any occupied étale chart, including in positive characteristic. -/
private theorem cotangentSpan_of_pointSeparation {S X : Scheme.{0}} (f : X ⟶ S)
    {K I T : Type} [Field K] [Fintype I] [DecidableEq I] {W : X.Opens}
    (u : Spec (.of K) ⟶ X) (occupied : LandsIn u W)
    (coord : I → Γ(X,W)) (chart : IsEtaleChart f W coord) (r : T → Γ(X,⊤))
    (separate : ∀ x y : Spec (.of (TrivSqZeroExt K K)) ⟶ X,
      x ≫ f = specMap (inlHom K K) ≫ u ≫ f → y ≫ f = specMap (inlHom K K) ≫ u ≫ f →
      (∀ j, ofSection (r j) _ x = ofSection (r j) _ y) → x = y) :
    ∃ v : Spec (.of (TrivSqZeroExt K (I → K))) ⟶ X,
      Variety.sqZeroReduction K (I → K) ≫ v = u ∧ v ≫ f = specMap (inlHom K (I → K)) ≫ u ≫ f ∧
      (∀ i, ofSection (coord i) (.of (TrivSqZeroExt K (I → K))) v =
          ((ofSection (coord i) (.of K) u, Pi.basisFun K I i) : TrivSqZeroExt K (I → K))) ∧
      Submodule.span K (Set.range fun j ↦ (ofSection (r j) (.of (TrivSqZeroExt K (I → K))) v).snd) = ⊤ := by
  let A := TrivSqZeroExt K (I → K)
  let B := TrivSqZeroExt K K
  let red : of A ⟶ of K := ofHom (fstHom K K (I → K)).toRingHom
  let inc : of K ⟶ of A := ofHom (inlHom K (I → K))
  have comp : inc ≫ red = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun a ↦ (rfl : (inl a : TrivSqZeroExt K (I → K)).fst = a))
  let t := Spec.map inc ≫ u ≫ f
  obtain ⟨v,⟨based,values⟩,_⟩ := chart (ψ := red) (t := t) u
    (fun i ↦ ((ofSection (coord i) (.of K) u, Pi.basisFun K I i) : A)) occupied
    (by dsimp only [t]; rw [← Category.assoc,← Spec.map_comp,comp,Spec.map_id,Category.id_comp])
    (funext fun _ ↦ rfl)
  have lands : LandsIn v.left W := (isSqZeroExt_fstHom (R := K) (M := I → K)).landsIn_of_comp
    (by change LandsIn (Spec.map red ≫ v.left) W; rwa [based])
  let N := Submodule.span K (Set.range fun j ↦ (ofSection (r j) _ v.left).snd)
  refine ⟨v.left,based,v.w,fun i ↦ congrFun values i,Submodule.dualAnnihilator_eq_bot_iff.mp ?_⟩
  apply le_antisymm _ bot_le
  intro φ hφ
  change φ = 0
  have overBase : v.left ≫ f = t := v.w
  let push (ell : (I → K) →ₗ[K] K) := specMap (TrivSqZeroExt.map ell).toRingHom ≫ v.left
  have pushBase (ell : (I → K) →ₗ[K] K) : push ell ≫ f = specMap (inlHom K K) ≫ u ≫ f := by
    have incl : inc ≫ ofHom (TrivSqZeroExt.map ell).toRingHom = ofHom (inlHom K K) :=
      CommRingCat.hom_ext (RingHom.ext fun a ↦ TrivSqZeroExt.map_inl ell a)
    dsimp only [push]
    rw [Category.assoc,overBase]
    change Spec.map _ ≫ Spec.map inc ≫ u ≫ f = _
    rw [← Category.assoc,← Spec.map_comp,incl]
  have eval {W' : X.Opens} (h : LandsIn v.left W') (b : Γ(X,W')) (ell : (I → K) →ₗ[K] K) :
      ofSection b (.of B) (push ell) = TrivSqZeroExt.map ell (ofSection b (.of A) v.left) :=
    isRegularOn_ofSection b (ofHom (TrivSqZeroExt.map ell).toRingHom) v.left h
  have same : push φ = push 0 := by
    apply separate _ _ (pushBase _) (pushBase _)
    intro j
    rw [eval landsIn_top,eval landsIn_top]
    apply TrivSqZeroExt.ext
    · simp
    · exact (TrivSqZeroExt.snd_map ..).trans (((Submodule.mem_dualAnnihilator φ).mp hφ _
        (Submodule.subset_span ⟨j,rfl⟩)).trans (by simp))
  apply (Pi.basisFun K I).ext
  intro i
  have eqn := congrArg (fun m ↦ (ofSection (coord i) (.of B) m).snd) same
  have vi : ofSection (coord i) (.of A) v.left = ((ofSection (coord i) (.of K) u,Pi.basisFun K I i) : A) :=
    congrFun values i
  rw [eval lands,eval lands,TrivSqZeroExt.snd_map,TrivSqZeroExt.snd_map,vi] at eqn
  exact eqn

open PointFn in
/-- A finite list of global regular functions tests equality of the values of
all global functions on pairs over the same base. The affine charts of the
relative square need only have noetherian rings of functions. -/
private theorem finite_functions_on_pairs {X S : Scheme.{0}} (f : X ⟶ S)
    [CompactSpace (pullback f f : Scheme.{0})] [IsLocallyNoetherian (pullback f f : Scheme.{0})] :
    ∃ F : Finset Γ(X,⊤), ∀ (B : CommRingCat) [IsLocalRing B] (x y : Spec B ⟶ X),
      x ≫ f = y ≫ f → (∀ r ∈ F, ofSection r B x = ofSection r B y) →
      ∀ r : Γ(X,⊤), ofSection r B x = ofSection r B y := by
  classical
  let Z : Scheme.{0} := pullback f f
  let p : Z ⟶ X := pullback.fst f f
  let q : Z ⟶ X := pullback.snd f f
  choose W aff mem _ using fun t : Z ↦ exists_isAffineOpen_mem_and_subset (x := t) (U := ⊤) trivial
  obtain ⟨D,cover⟩ := isCompact_univ.elim_finite_subcover (fun t : Z ↦ (W t : Set Z))
    (fun t ↦ (W t).isOpen) (fun t _ ↦ Set.mem_iUnion.mpr ⟨t,mem t⟩)
  let δ (t : Z) (r : Γ(X,⊤)) : Γ(Z,W t) :=
    Z.presheaf.map (homOfLE (le_top : W t ≤ ⊤)).op (p.appTop r - q.appTop r)
  have pick (t : Z) : ∃ F : Finset Γ(X,⊤),
      Ideal.span (Set.range (δ t)) = Ideal.span (δ t '' (F : Set Γ(X,⊤))) := by
    have : IsNoetherianRing Γ(Z,W t) := IsLocallyNoetherian.component_noetherian ⟨W t,aff t⟩
    obtain ⟨G,sub,gen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
      (IsNoetherian.noetherian (Ideal.span (Set.range (δ t))))
    choose r hr using fun i : G ↦ sub i.property
    refine ⟨Finset.univ.image r,?_⟩
    rw [show Ideal.span (Set.range (δ t)) = Ideal.span (G : Set Γ(Z,W t)) from gen]
    apply congrArg Ideal.span
    ext a
    constructor
    · intro ha
      exact ⟨r ⟨a,ha⟩,Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩,hr ⟨a,ha⟩⟩
    · rintro ⟨_, hb,rfl⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      exact hr j ▸ j.property
  choose F hF using pick
  refine ⟨D.biUnion F,?_⟩
  intro B _ x y base same r
  let h : Spec B ⟶ Z := pullback.lift x y base
  obtain ⟨t,htD,hit⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ (h (IsLocalRing.closedPoint B))))
  have hit' : LandsIn h (W t) := landsIn_iff_mem.mpr hit
  let e := (evalSection h hit').hom
  have eval (b : Γ(X,⊤)) : e (δ t b) = ofSection b B x - ofSection b B y := by
    change (evalSection h hit') _ = _
    rw [← ofSection_eq hit']
    dsimp only [δ]
    rw [ofSection_map _ _ hit',ofSection_eq landsIn_top,map_sub,← ofSection_eq landsIn_top,← ofSection_eq landsIn_top,
      ofSection_appTop,ofSection_appTop]
    rw [show h ≫ p = x from pullback.lift_fst ..,show h ≫ q = y from pullback.lift_snd ..]
  have bound : Ideal.span (Set.range (δ t)) ≤ RingHom.ker e := by
    rw [hF t]
    apply Ideal.span_le.mpr
    rintro _ ⟨b,hb,rfl⟩
    exact RingHom.mem_ker.mpr ((eval b).trans (sub_eq_zero.mpr (same b (Finset.mem_biUnion.mpr ⟨t,htD,hb⟩))))
  exact sub_eq_zero.mp ((eval r).symm.trans (RingHom.mem_ker.mp (bound (Ideal.subset_span ⟨r,rfl⟩))))

/-- Extract independent rows, retaining their labels in the original family. -/
private theorem cotangent_minor {K I T : Type} [Field K] [Fintype I] [DecidableEq I]
    (v : T → I → K) (gen : Submodule.span K (Set.range v) = ⊤) :
    ∃ j : I ↪ T, IsUnit (Matrix.of fun i ↦ v (j i)) := by
  obtain ⟨J,a,inj,span,ind⟩ := exists_linearIndependent' K v
  let b := Module.Basis.mk ind (span.trans gen).ge
  let e := (Pi.basisFun K I).indexEquiv b
  exact ⟨⟨a ∘ e,inj.comp e.injective⟩,Matrix.linearIndependent_row_iff_isUnit.mp (ind.comp e e.injective)⟩

open PointFn TrivSqZeroExt CommRingCat in
/-- On the framed arithmetic neighborhood one finite family of integer
functions simultaneously spans every relative cotangent space at every place,
in any étale coordinates and over every extension of its residue field. -/
theorem physicalIntegralModel_originCotangent (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let D := M.stage.principal
    let L := D.model M.stage.parallelogram
    ∃ (U : D.group.left.Opens) (z : Spec (.of (𝓞 M.F)) ⟶ U) (w : D.chart → PointFn U)
      (c : Γ(U,⊤)) (H : (P.Φ s × Unit → ℂ) → ℂ),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      (∀ i (B : CommRingCat) (b : Spec B ⟶ Spec (.of (𝓞 M.F))), LandsIn (b ≫ L.origin) (D.line.opens i) →
        w i B (b ≫ z) = D.rigidification i B b) ∧
      (∀ i (B : CommRingCat) (x : Spec B ⟶ U), LandsIn (x ≫ U.ι) (D.line.opens i) →
        D.section i B (x ≫ U.ι) = ofSection c B x * w i B x) ∧
      (∀ a, LandsIn (M.stage.chart.point a) U → AnalyticAt ℂ H a ∧ H a ≠ 0) ∧
      (∀ a (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = M.stage.chart.point a →
        H a * ofSection c _ x = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∃ (T : Type) (_ : Finite T) (r : T → Γ(U,⊤)), ∀ (σ : M.F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p],
        let f := U.ι ≫ D.group.hom
        ∀ (K : Type) [Field K]
          (a : Spec (.of K) ⟶ Spec (.of (embValRing (p := p)))) (u : Spec (.of K) ⟶ U),
          u ≫ f = a ≫ integralBase σ p → ∀ (I : Type) [Fintype I] [DecidableEq I]
          (W : (U : Scheme).Opens) (coord : I → Γ((U : Scheme),W)), LandsIn u W → IsEtaleChart f W coord →
          ∃ v : Spec (.of (TrivSqZeroExt K (I → K))) ⟶ U,
            Variety.sqZeroReduction K (I → K) ≫ v = u ∧ v ≫ f = specMap (inlHom K (I → K)) ≫ u ≫ f ∧
            (∀ i, ofSection (coord i) (.of (TrivSqZeroExt K (I → K))) v =
              ((ofSection (coord i) (.of K) u, Pi.basisFun K I i) : TrivSqZeroExt K (I → K))) ∧
            let d := fun j ↦ (ofSection (r j) (.of (TrivSqZeroExt K (I → K))) v).snd
            Submodule.span K (Set.range d) = ⊤ ∧ ∃ j : I ↪ T, IsUnit (Matrix.of fun i ↦ d (j i)) := by
  intro M D L
  obtain ⟨U,z,w,c,H,fac,frame,one,rigid,read,analytic,_,_,_,vac,_⟩ := physicalIntegralModel_arithmeticOriginVacuum P s
  refine ⟨U,z,w,c,H,fac,frame,one,rigid,read,analytic,vac,?_⟩
  let f := U.ι ≫ D.group.hom
  have : IsLocallyNoetherian D.group.left := LocallyOfFiniteType.isLocallyNoetherian D.group.hom
  have : IsLocallyNoetherian (U : Scheme) := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have : CompactSpace D.group.left := QuasiCompact.compactSpace_of_compactSpace D.group.hom
  have : CompactSpace (U : Scheme) := QuasiCompact.compactSpace_of_compactSpace U.ι
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (U.ι ≫ D.group.hom))
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType (U.ι ≫ D.group.hom))
  have : CompactSpace (pullback f f : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f f)
  obtain ⟨F,allReads⟩ := finite_functions_on_pairs f
  refine ⟨F,inferInstance,Subtype.val,?_⟩
  intro σ p _ _ f' K _ a u hu I _ _ W coord occupied chart
  obtain ⟨T,_,r,sep⟩ := physicalIntegralModel_separatingFunctions_of_frame P s U w frame σ p
  obtain ⟨v,base,lies,values,span⟩ := cotangentSpan_of_pointSeparation f u occupied coord chart
    (fun j : F ↦ j.val) (by
      intro x y hx hy agree
      let B := TrivSqZeroExt K K
      let : IsLocalRing B := isLocalRing_dualNumber K
      apply sep (.of B) (specMap (inlHom K K) ≫ a) x y _ _ (fun j ↦ allReads _ x y (hx.trans hy.symm)
        (fun v hv ↦ agree ⟨v,hv⟩) (r j))
      · rw [Category.assoc]
        exact hx.trans (by rw [hu,Category.assoc])
      · rw [Category.assoc]
        exact hy.trans (by rw [hu,Category.assoc])
    )
  exact ⟨v,base,lies,values,span,cotangent_minor _ span⟩

open PointFn TrivSqZeroExt CommRingCat in
/-- A minor detected by the universal tangent vector gives an étale chart
through the reading whose functions are the given global functions. -/
private theorem etale_global_functions_of_tangent_basis {X S : Scheme.{0}} {f : X ⟶ S}
    {K I : Type} [Field K] [Fintype I] [DecidableEq I] {W : X.Opens} (aff : IsAffineOpen W)
    {coord : I → Γ(X,W)} (chart : IsEtaleChart f W coord) (u : Spec (.of K) ⟶ X) (hit : LandsIn u W)
    (v : Spec (.of (TrivSqZeroExt K (I → K))) ⟶ X) (based : Variety.sqZeroReduction K (I → K) ≫ v = u)
    (overBase : v ≫ f = specMap (inlHom K (I → K)) ≫ u ≫ f)
    (reads : ∀ i, ofSection (coord i) (.of (TrivSqZeroExt K (I → K))) v =
      ((ofSection (coord i) (.of K) u, Pi.basisFun K I i) : TrivSqZeroExt K (I → K)))
    (r : I → Γ(X,⊤)) (minor : IsUnit (Matrix.of fun i ↦ (ofSection (r i) (.of (TrivSqZeroExt K (I → K))) v).snd)) :
    ∃ W' : X.Opens, LandsIn u W' ∧
      IsEtaleChart f W' (fun i ↦ X.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op (r i)) := by
  let A := TrivSqZeroExt K (I → K)
  let inc : of K ⟶ of A := ofHom (inlHom K (I → K))
  let red : of A ⟶ of K := ofHom (fstHom K K (I → K)).toRingHom
  let y₀ : Over.mk (Spec.map inc ≫ u ≫ f) ⟶ Over.mk f := Over.homMk (Spec.map inc ≫ u) (Category.assoc ..)
  let y₁ : Over.mk (Spec.map inc ≫ u ≫ f) ⟶ Over.mk f := Over.homMk v overBase
  have h₀ : LandsIn y₀.left W := hit.comp _
  have hv : LandsIn v W := (isSqZeroExt_fstHom (R := K) (M := I → K)).landsIn_of_comp (based.symm ▸ hit)
  have comp : inc ≫ red = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  have reduction : Spec.map red ≫ y₁.left = Spec.map red ≫ y₀.left := by
    change Spec.map red ≫ v = Spec.map red ≫ Spec.map inc ≫ u
    rw [← Category.assoc,← Spec.map_comp,comp,Spec.map_id,Category.id_comp]
    exact based
  have value (b : Γ(X,W)) : ofSection b (.of A) y₀.left = inl (ofSection b (.of K) u) :=
    isRegularOn_ofSection b inc u hit
  let z (i) := X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r i)
  let J := Matrix.of fun i j ↦ chart.gradient aff j (z i)
  let e := (evalSection u hit).hom
  have entry (i j : I) : (ofSection (r i) (.of A) v).snd j = e (J i j) := by
    have diff (k : I) : ofSection (coord k) (.of A) y₁.left - ofSection (coord k) (.of A) y₀.left =
        (inr (Pi.basisFun K I k) : A) := by
      change ofSection (coord k) (.of A) v - _ = _
      rw [reads,value]
      apply TrivSqZeroExt.ext
      · change _ - _ = (0 : K)
        exact sub_self _
      · change (Pi.basisFun K I k) - 0 = _
        exact sub_zero _
    have expansion := chart.ofSection_eq_add_gradient aff y₀ y₁ h₀ reduction (z i)
    change ofSection (z i) (.of A) v = _ at expansion
    rw [show ofSection (z i) (.of A) v = ofSection (r i) (.of A) v from ofSection_map _ _ hv] at expansion
    rw [expansion,value,snd_add,snd_inl,zero_add,snd_sum,Finset.sum_apply]
    have term (k : I) : ((ofSection (coord k) (.of A) y₁.left - ofSection (coord k) (.of A) y₀.left) *
        ofSection (chart.gradient aff k (z i)) (.of A) y₀.left).snd j =
        if j = k then e (J i k) else 0 := by
      rw [diff,value,inr_mul_inl,snd_inr,Pi.basisFun_apply]
      by_cases h : j = k
      · subst k
        simp [J,e,ofSection_eq hit]
      · simp [h]
    simp only [term,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have matrix : e.mapMatrix J = Matrix.of fun i ↦ (ofSection (r i) (.of A) v).snd := Matrix.ext fun i j ↦ (entry i j).symm
  have det : IsUnit (ofSection J.det (.of K) u) := by
    rw [ofSection_eq hit]
    change IsUnit (e J.det)
    rw [RingHom.map_det,matrix]
    exact (Matrix.isUnit_iff_isUnit_det _).mp minor
  refine ⟨X.basicOpen J.det,(landsIn_basicOpen hit _).mpr det,?_⟩
  have chart' := chart.of_basicOpen_jacobian aff z
  convert chart' using 1
  funext i
  exact X.presheaf.map_comp_apply (homOfLE (le_top : W ≤ ⊤)).op (homOfLE (X.basicOpen_le J.det)).op (r i)

open PointFn TrivSqZeroExt CommRingCat in
/-- A finite family fixed over the integers gives étale coordinates near every
field-valued reading of the arithmetic framed open. Only the subset of the
family used at the reading depends on the point. -/
theorem physicalIntegralModel_originEtaleCharts (P : Parameters k) (s : ℕ) :
    let M := physicalIntegralModel P s
    let D := M.stage.principal
    let L := D.model M.stage.parallelogram
    ∃ (U : D.group.left.Opens) (z : Spec (.of (𝓞 M.F)) ⟶ U) (w : D.chart → PointFn U)
      (c : Γ(U,⊤)) (H : (P.Φ s × Unit → ℂ) → ℂ),
      z ≫ U.ι = L.origin ∧ (D.line.pull U.ι).IsFrame w ∧ H 0 = 1 ∧
      (∀ i (B : CommRingCat) (b : Spec B ⟶ Spec (.of (𝓞 M.F))), LandsIn (b ≫ L.origin) (D.line.opens i) →
        w i B (b ≫ z) = D.rigidification i B b) ∧
      (∀ i (B : CommRingCat) (x : Spec B ⟶ U), LandsIn (x ≫ U.ι) (D.line.opens i) →
        D.section i B (x ≫ U.ι) = ofSection c B x * w i B x) ∧
      (∀ a, LandsIn (M.stage.chart.point a) U → AnalyticAt ℂ H a ∧ H a ≠ 0) ∧
      (∀ a (x : Spec (.of ℂ) ⟶ U), x ≫ U.ι = M.stage.chart.point a →
        H a * ofSection c _ x = P.vacuumScale s * entireTheta (stdSpace (P.E s) Unit).vacElem a) ∧
      ∃ (T : Type) (_ : Finite T) (r : T → Γ(U,⊤)), ∀ (σ : M.F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p],
        let f := U.ι ≫ D.group.hom
        ∀ (K : Type) [Field K] (a : Spec (.of K) ⟶ Spec (.of (embValRing (p := p)))) (u : Spec (.of K) ⟶ U),
          u ≫ f = a ≫ integralBase σ p → ∃ (W : (U : Scheme).Opens) (j : Fin (Fintype.card (P.Φ s)) ↪ T),
            LandsIn u W ∧ IsEtaleChart f W (fun i ↦ (U : Scheme).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (r (j i))) := by
  intro M D L
  obtain ⟨U,z,w,c,H,fac,frame,one,rigid,read,analytic,vac,T,fin,r,cotan⟩ := physicalIntegralModel_originCotangent P s
  refine ⟨U,z,w,c,H,fac,frame,one,rigid,read,analytic,vac,T,fin,r,?_⟩
  intro σ p _ _ f K _ a u hu
  let d := Fintype.card (P.Φ s)
  have : SmoothOfRelativeDimension d D.group.hom := M.dimension
  have dim : SmoothOfRelativeDimension d f := by
    simpa only [Nat.zero_add] using smoothOfRelativeDimension_comp 0 d U.ι D.group.hom
  let v₀ := u (IsLocalRing.closedPoint K)
  obtain ⟨W,y,mem,chart⟩ := exists_isEtaleChart v₀ dim
  obtain ⟨V,aff,mem',sub⟩ := exists_isAffineOpen_mem_and_subset mem
  let y' (i : Fin d) := (U : Scheme).presheaf.map (homOfLE sub).op (y i)
  have hit : LandsIn u V := landsIn_iff_mem.mpr mem'
  obtain ⟨v,based,lies,values,_,j,minor⟩ := cotan σ p K a u hu (Fin d) V y' hit (chart.mono sub)
  obtain ⟨W',inW,et⟩ := etale_global_functions_of_tangent_basis aff (chart.mono sub) u hit v based lies values
    (fun i ↦ r (j i)) minor
  exact ⟨W',j,inW,et⟩

open Filter in
/-- At every reading, all sections of sufficiently high powers along one tame
square progression lift from the special fibre of the chosen model. -/
theorem physicalIntegralModel_eventually_surjectiveReduction (P : Parameters k) (s : ℕ)
    (σ : (physicalIntegralModel P s).F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    let G := (physicalIntegralModel P s).stage
    let b := integralBase σ p
    let B := (Over.pullback b).obj G.principal.group
    let L := G.principal.line.pull (pullback.fst G.principal.group.hom b)
    ∃ q : ℕ, 0 < q ∧ p.Coprime q ∧ ∀ᶠ n : ℕ in atTop,
      Function.Surjective (ThetaPushforward.reduceLine B (L.pow (n * q ^ 2))) := by
  intro G b B L
  obtain ⟨q, pos, prime, I, _, H, emb, cls⟩ := physicalIntegralModel_projectiveAtPlace P s σ p
  exact ⟨q, pos, prime, ThetaPushforward.eventually_surjective_reduceLine_of_multiplication B L
    (parallelogram_baseChange b G.principal.line G.parallelogram) emb cls⟩

open New.Variety in
/-- At every finite reading of every embedding of the selected model field,
all sections of every positive tensor power of its signed line lift.
The multiplication used in the trace is chosen independently of the power. -/
theorem physicalIntegralModel_surjective_specialization (P : Parameters k) (s : ℕ)
    (σ : (physicalIntegralModel P s).F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {n : ℕ} (hn : 0 < n) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let b := integralBase σ p
    let A := (Over.pullback b).obj G.principal.group
    let L := G.principal.line.pull (pullback.fst G.principal.group.hom b)
    Function.Surjective (ThetaPushforward.reduceLine A (L.pow n)) := by
  intro M G b A L
  obtain ⟨q, hq, tame, J, _, H, emb, cls⟩ := physicalIntegralModel_projectiveAtPlace P s σ p
  have dim : SmoothOfRelativeDimension (Fintype.card (P.Φ s)) A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback G.principal.group.hom b) M.dimension
  have unit : IsUnit (q : embValRing (p := p)) := by
    rw [← IsLocalRing.notMem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
    change ¬ ‖ιₚ (q : ℂ)‖ < 1
    rw [map_natCast, tame.norm_natCast_eq_one ℂ_[p]]
    exact lt_irrefl _
  exact ThetaPushforward.surjective_reduceLine_of_tame_embedding A dim L
    (parallelogram_baseChange b G.principal.line G.parallelogram) emb hq unit cls hn

/-- The same surjectivity holds on the marked geometric fibre in which
the division-point coordinates of the theta stage are evaluated. -/
theorem physicalIntegralModel_specializePower_surjective (P : Parameters k) (s : ℕ)
    (σ : (physicalIntegralModel P s).F →+* ℂ) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    {n : ℕ} (hn : 0 < n) :
    let G := (physicalIntegralModel P s).stage
    Function.Surjective (specializePower (σ := σ) (M := G.principal.model G.parallelogram) (p := p) (N := n)) := by
  intro G
  let M := G.principal.model G.parallelogram
  unfold specializePower
  apply ThetaPushforward.surjective_pullSections_of_reduceLine _ (fibreToPlace_isPullback σ M p)
  exact physicalIntegralModel_surjective_specialization P s σ p hn

/-- A single set of original division labels interpolates all the integral,
complex and geometric special-fibre sections in the selected power. -/
theorem physicalIntegralModel_completeDivisionInterpolation (P : Parameters k) (s p n : ℕ)
    [Fact p.Prime] [PadicPlace p] (hn : 2 ≤ n) (tame : p.Coprime n) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let C := G.chart
    ∃ q B A, C.IsDivisionInterpolationAt G.principal.isSection p n q B A ∧
      Function.Bijective (C.residueDivisionReadings G.principal.isSection p n q) := by
  intro M G C
  obtain ⟨q, B, A, h⟩ := physicalIntegralModel_divisionInterpolation P s p n hn tame
  have surj := physicalIntegralModel_specializePower_surjective P s M.F.val.toRingHom p (n := n) (by omega)
  obtain ⟨e, he⟩ := h.2.2.1
  refine ⟨q, B, A, h, h.2.2.2.mp surj, fun x ↦ ?_⟩
  exact ⟨(e.symm x).val, (he _).symm.trans (e.apply_symm_apply x)⟩

/-- The special-fibre section module has exactly the complex theta rank at
every tame level of the selected stage. -/
theorem physicalIntegralModel_residuePower_finrank (P : Parameters k) (s p n : ℕ)
    [Fact p.Prime] [PadicPlace p] (hn : 2 ≤ n) (tame : p.Coprime n) :
    let M := physicalIntegralModel P s
    let G := M.stage
    let κ := IsLocalRing.ResidueField (embValRing (p := p))
    let W := (fibrePower M.F.val.toRingHom (G.principal.model G.parallelogram) p n).H0 κ
    Module.Finite κ W ∧ Module.finrank κ W = n ^ Fintype.card (P.Φ s) := by
  intro M G κ W
  obtain ⟨q, _, _, _, bij⟩ := physicalIntegralModel_completeDivisionInterpolation P s p n hn tame
  let e := LinearEquiv.ofBijective (G.chart.residueDivisionReadings G.principal.isSection p n q) bij
  refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans ?_⟩
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit, mul_one]

/-- In every positive degree, including degrees divisible by the residue
characteristic, the section space of the marked geometric fibre is finite
and has dimension at most the principal complex theta rank. -/
theorem physicalIntegralModel_principalPowerDimension (P : Parameters k) (s p n : ℕ)
    [Fact p.Prime] [PadicPlace p] [NeZero n] :
    let M := physicalIntegralModel P s
    let G := M.stage
    PrincipalPowerDimension M.F.val.toRingHom (G.principal.model G.parallelogram) (P.E s) p n := by
  intro M G
  exact G.chart.principalPowerDimension_of_lifting
    (Variety.isGroupBaseChange_counit (O := ℤ) (A := G.principal.group) (complexBase M.F.val.toRingHom))
    G.uniformisation rfl n (physicalIntegralModel_specializePower_surjective P s M.F.val.toRingHom p
      (Nat.pos_of_ne_zero (NeZero.ne n)))

/-- The full space of sections in the comparison power has the required dimension,
including the cubic comparison in residue characteristic two. -/
theorem physicalIntegralModel_powerDimension (P : Parameters k) (s : ℕ) :
    (physicalIntegralModel P s).stage.HasPowerDimension := by
  apply IntegralCMStage.hasPowerDimension_of_lifting
  intro p _ _
  exact physicalIntegralModel_specializePower_surjective P s _ p (by split <;> decide)

/-- The theta action on the residue fibre of the signed section uses the Weil
pairing of the same marked group. -/
theorem physicalIntegralModel_reducedTheta (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let G := (physicalIntegralModel P s).stage
    Nonempty ((G.chart.torsionCharts G.principal.isSection).ReducedThetaStructure p (if p = 2 then 3 else 2)) :=
  (physicalIntegralModel P s).stage.reducedTheta (physicalIntegralModel_powerDimension P s) p

open New.ThetaTori in
/-- At each finite place one integral frame compares every projective tuple
of the tame multiplication system with the physical signed basis. At the
primitive formal point its normalized value is an integral unit with
constant term one on every chart occupied by the integral origin. -/
theorem physicalIntegralModel_projectiveFrameComparison (P : Parameters k) (s p : ℕ)
    [Fact p.Prime] [PadicPlace p] :
    let G := (physicalIntegralModel P s).stage
    let B := G.pointedBase p
    let U := B.uniformisation
    let e := atGeneric U.expMap
    ∃ (q : ℕ) (_ : 0 < q) (_ : p.Coprime q) (J : Type) (_ : Finite J) (N : LineBundle B.scheme.left J),
      N.IsProjEmbedding B.scheme.hom ∧
      N.picClass = (B.line.pull (q • 𝟙 B.scheme).left).picClass ∧
      (∃ θ χ, Nonempty (HasThetaCoords U.lattice e N (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ)) ∧
      ∃ T : MatchedFormalPoint e (fun j ↦ (physicalPrimitiveCoordinates P s).scale j.1) p (Fin (Fintype.card (P.Φ s))),
        IsTaylorPoint (fun v ↦ e ((fun j ↦ (physicalPrimitiveCoordinates P s).scale j.1) * v)) T.complexPoint ∧
        T.integralPoint ≫ B.scheme.hom = specMap (MvPowerSeries.C.comp Parameters.embValRingToValRingCp) ∧
        specMap MvPowerSeries.constantCoeff ≫ T.integralPoint = integralZero (A := B.scheme) Parameters.embValRingToValRingCp ∧
        let K := (B.line.pull (q • 𝟙 B.scheme).left).mul N.inv
        ∃ w, K.IsFrame w ∧
          (∀ {θ χ}, HasThetaCoords U.lattice e N (pullForm (q • ContinuousLinearMap.id ℂ _) (fockForm _)) χ θ →
            (∀ γ ∈ idealLattice (P.E s) Unit, χ (realImage γ) = (stdLattice.semichar (finiteImage (q • γ)))⁻¹) ∧
            ∀ z i j i₀ j₀, LandsIn (e (q • z)) (B.line.opens i) → LandsIn (e z) (N.opens j) →
              LandsIn (e 0) (B.line.opens i₀) → LandsIn (e 0) (N.opens j₀) →
              (θ 0 j₀)⁻¹ * θ z j = ((G.chart.basis 0 i₀)⁻¹ * G.chart.basis (q • z) i) *
                ((w (i₀,j₀) (.of ℂ) (e 0))⁻¹ * w (i,j) (.of ℂ) (e z))) ∧
          (∃ ij, LandsIn (U.expMap 0).left (K.opens ij)) ∧
          ∀ ij, LandsIn (U.expMap 0).left (K.opens ij) →
            ∃ u : (MvPowerSeries (Fin (Fintype.card (P.Φ s))) (valRingCp p))ˣ,
              constantCoeff u.val = 1 ∧ coordinatePullback T.param T.centered u.val =
                (MvPowerSeries.C ((w ij (.of ℂ) (e 0))⁻¹) * w ij (.of (MvPowerSeries (P.Φ s × Unit) ℂ)) T.complexPoint).map ιₚ := by
  dsimp only
  let M := physicalIntegralModel P s
  let G := M.stage
  obtain ⟨q, pos, primeTo, I, _, H, embed, cls⟩ := physicalIntegralModel_projectiveAtPlace P s M.F.val.toRingHom p
  let B := G.pointedBase p
  let U := B.uniformisation
  let C := G.chart
  let f := integralBase M.F.val.toRingHom p
  let π := pullback.fst G.principal.group.hom f
  have proj (w) : atGeneric U.expMap w ≫ π = C.point w := by
    change atGeneric (G.overPlace p).choose.expMap w ≫ π = _
    exact ((G.overPlace p).choose_spec.2.1 w).trans
      (complexPointEquiv_left (Variety.isGroupBaseChange_counit
        (complexBase M.F.val.toRingHom) (A := (G.principal.model G.parallelogram).group)) _).symm
  have lands (w : P.Φ s × Unit → ℂ) (i : G.principal.chart) :
      LandsIn (atGeneric U.expMap w) (B.line.opens i) ↔ LandsIn (C.point w) (G.principal.line.opens i) :=
    landsIn_preimage.trans (proj w ▸ Iff.rfl)
  let F : ERH.VacuumDescent.AppellHumbertLine.CoverFrame (atGeneric U.expMap) B.line := {
    value := C.basis
    nonzero := fun w i hi ↦ C.nonzero w i ((lands w i).mp hi)
    analytic := fun w i hi ↦ C.analytic w i ((lands w i).mp hi)
    transition := fun w i j hi hj ↦ by
      change C.basis w i * G.principal.line.transition i j _ (atGeneric U.expMap w ≫ π) = _
      rw [proj]
      exact C.transition w i j ((lands w i).mp hi) ((lands w j).mp hj) }
  have aut (γ) (hγ : γ ∈ idealLattice (P.E s) Unit) (z i)
      (hi : LandsIn (atGeneric U.expMap z) (B.line.opens i)) :
      F.value (z + realImage γ) i = ahMultiplier γ z * F.value z i :=
    C.automorphy γ hγ z i ((lands z i).mp hi)
  obtain ⟨θ, χ, coords, _⟩ := F.exists_markedThetaCoords U B.lattice_eq aut embed.isLinearSystem q cls
  obtain ⟨w, hw, all⟩ := F.exists_commonMarkedComparison U B.lattice_eq aut cls embed.isLinearSystem
  obtain ⟨T, hx, hbase, origin⟩ := physicalIntegralModel_matchedFormalPoints P s p
  let K := (B.line.pull (q • 𝟙 B.scheme).left).mul H.inv
  refine ⟨q, pos, primeTo, I, inferInstance, H, embed, cls, ⟨θ,χ,coords⟩,
    T, hx, hbase, origin, w, hw, (fun coords ↦ all coords), K.exists_landsIn (U.expMap 0).left, ?_⟩
  intro ij openAt
  change LandsIn (U.expMap 0).left (K.opens ij) at openAt
  have hc : LandsIn T.complexPoint (K.opens ij) := by
    apply landsIn_of_constantCoeff
    rw [hx.constantCoeff_comp, mul_zero]
    exact openAt.comp _
  have hi : LandsIn T.integralPoint (K.opens ij) := by
    apply landsIn_of_constantCoeff
    rw [origin]
    rw [map_zero] at openAt
    exact openAt.comp _
  exact T.normalizedRegularUnit_one (hw.1.1 ij) (openAt.comp _) hc hi (hw.2 ij _ _ hi)

/-- A compared frame for every nonzero marked level on the actual integral model,
at the primitive scales of its CM eigenaxes. -/
theorem physicalIntegralModel_comparedTranslates (P : Parameters k) (s : ℕ)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (δ : 𝓞 (P.E s)) (hδ : δ ≠ 0) :
    Parameters.HasComparedMarkedTranslates (P := P) (p := p) (physicalPrimitiveCoordinates P s).scale δ := by
  let M := physicalIntegralModel P s
  let G := M.stage
  let B := G.pointedBase p
  obtain ⟨q, _, primeTo, I, _, H, embed, cls, ⟨θ, χ, ⟨theta⟩⟩, point, hx, base, origin, _, _, compare, _⟩ :=
    physicalIntegralModel_projectiveFrameComparison P s p
  have character := (compare theta).1
  let := B.abelian
  let := B.action
  exact Parameters.comparedMarkedTranslates_of_one_chart_presentation
    (physicalPrimitiveCoordinates P s).scale P.hasIntegralVacuum_of_physicalCMFibre theta B.lattice_eq
    primeTo embed cls (.of_cubeLaw_of_isSymmetric B.cube (Pic.isSymmetric_of_pull_neg B.symmetric))
    character (G.overPlace p).choose_spec.2.2.1 (fun a x y ↦ G.pointedBase_rosati p M.marking M.marked a x y)
    point (MarkedFrame.CenteredAtIdentity.of_isTaylorPoint hx) Parameters.embValRingToValRingCp base origin hδ

/-- The source profile of the selected primitive integral CM directions. -/
def physicalPrimitiveSourceProfile (P : Parameters k) : P.SourceProfile :=
  ⟨fun s ↦ (physicalPrimitiveCoordinates P s).scale, fun s ↦ (physicalPrimitiveCoordinates P s).nonzero⟩

/-- Polynomial jets of every standard datum are integral at every prime on
the selected profile, with the endpoint's discriminant clearer. -/
theorem physicalPrimitiveSourceProfile_integrality (P : Parameters k) :
    P.HasStandardDataIntegrality (physicalPrimitiveSourceProfile P) := by
  refine ⟨fun {s n _ _ ε V _ p _ _ δ} hδ {f} hf Q ↦ ?_⟩
  obtain ⟨frame, ⟨G⟩, sections⟩ := physicalIntegralModel_comparedTranslates P s p
    (algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ)
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 P.F) (𝓞 (P.E s)))).mpr hδ)
  exact Parameters.norm_jet_rescale_of_markedDerivatives
    (Parameters.integralMarkedTranslateDerivatives_of_rankOne V
      (Parameters.integralMarkedTranslateDerivatives_of_comparisons _ G (MarkedFrame.SmoothChart.maximal p _) sections)) hf Q

/-- The selected model gives marked endpoint sections at every finite reading
for any theta model using its primitive upper scales. -/
theorem physicalIntegralModel_markedSections (P : Parameters k) (s : ℕ)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (TM : ThetaModel P s)
    (ht : TM.s_upper = (physicalPrimitiveCoordinates P s).scale)
    (δ : 𝓞 (P.E s)) (hδ : δ ≠ 0) : TM.HasMarkedEndpointSections (p := p) δ := by
  obtain ⟨frame, G, sections⟩ := physicalIntegralModel_comparedTranslates P s p δ hδ
  exact Or.inr ⟨1, δ, (one_mul δ).symm, isCoprime_one_right, frame, MarkedFrame.SmoothChart.maximal p _, G, ht.symm ▸ sections⟩

/-- Away from a single finite set the native marked-section caller obtains
its tame projective chart, signed coordinates, Rosati pairing and integral
tangents from the physical model, using the selected upper scales. -/
theorem physicalIntegralModel_cofiniteMarkedSections (P : Parameters k) (s : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬p ∣ N →
      ∀ (TM : ThetaModel P s), TM.s_upper = (physicalPrimitiveCoordinates P s).scale →
      ∀ δ : 𝓞 (P.E s), δ ≠ 0 → TM.HasMarkedEndpointSections (p := p) δ := by
  exact ⟨1,one_ne_zero,fun p _ _ _ ↦ physicalIntegralModel_markedSections P s p⟩

end ERH.VacuumDescent.CubicalFibreModel

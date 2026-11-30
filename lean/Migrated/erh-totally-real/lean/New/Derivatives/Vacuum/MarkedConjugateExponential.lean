import New.Derivatives.Vacuum.MarkedEmbeddingScales
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-! # The exponential in the algebraic coordinates of each conjugate CM fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Arakelov New.Space New.Variety
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ThetaModel P s}

/-- The exponential, lattice and signed basis of the specified integral stage. -/
def MarkedPrincipalCMStage.geometricChart (S : MarkedPrincipalCMStage P s TM.K) :
    GeometricFibreChart TM.K.val.toRingHom (S.principal.model S.parallelogram) (P.E s) where
  uniformization := S.uniformisation
  lattice_eq := S.lattice
  chart := signedChartsOfMarkedUniformisation (P := P) (n := s)
    (M := S.principal.model S.parallelogram) S.uniformisation S.lattice S.principal.isSection S.divisor
  exp_eq := rfl

variable {K : IntermediateField ℚ ℂ} [NumberField K] {E : Type} [Field E] [CMType E] [WeilData E]
  {D : PrincipalThetaModel K} {ι : K →+* ℂ}
  {u : Uniformisation ((Over.pullback (complexBase ι)).obj D.group) (InfinitePlace E × Unit → ℂ)}

/-- A projective embedding from the native marked powers pulls across the
field automorphism. Every conjugate fibre therefore admits a Lie exponential
of the actual dimension. -/
theorem HasMarkedThetaPowers.exists_conjugateUniformisation (powers : HasMarkedThetaPowers (E := E) D u)
    (par : D.line.picClass.ParallelogramLaw) (η : K →+* ℂ) :
    Nonempty (Uniformisation ((Over.pullback (complexBase η)).obj D.group) (InfinitePlace E → ℂ)) := by
  let σ := liftToEmbedding ι η
  have coeff : σ.toRingHom.comp ι = η := liftToEmbedding_comp ι η
  rw [← coeff]
  obtain ⟨f,H,_,_⟩ := exists_conjugateFibreProjection (M := D.model par) (η := ι) σ
  let Y := (Over.pullback (complexBase (σ.toRingHom.comp ι))).obj D.group
  let : IsAbelianScheme Y := isAbelianScheme_pullback _ _
  have hd : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) D.group.hom := powers.relativeDimension
  obtain ⟨_,_,J,_,N,_,emb,_⟩ := powers
  have hd' : SmoothOfRelativeDimension (Fintype.card (InfinitePlace E)) Y.hom :=
    inferInstanceAs (SmoothOfRelativeDimension _ (Limits.pullback.snd D.group.hom _))
  obtain ⟨v⟩ := (emb.of_isPullback H.isPullback).nonempty_uniformisation hd'
  exact ⟨v.ofLinearEquiv (LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin (InfinitePlace E)).symm).toContinuousLinearEquiv⟩

variable {M : CubicalFibreModel (Spec (of (𝓞 K)))} {R : Type} [Ring R] [ModuleObj R M.group]
  {I : Type} [Fintype I] {U : M.X.Opens} {w : I → Γ(M.X,U)} {m : R → Matrix I I (of K)}

omit [NumberField K] [ModuleObj R M.group] in
private theorem immersiveMarkedExp (η : K →+* ℂ)
    (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (I → ℂ)) :
    IsHolomorphicImmersionAt (fun x ↦ (markedExpMap (M := M) u x).left) 0 := by
  let base := isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)
  have pts : (fun x ↦ (markedExpMap (M := M) u x).left) = fun x ↦ atGeneric u.expMap x ≫
      ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left := by
    funext x
    exact complexPointEquiv_left (M := M) base _
  rw [pts]
  exact u.isHolomorphicImmersionAt_of_isPullback base.isPullback 0

/-- In the algebraic Lie chart the exponential is equivariant for the
embedded matrix of each integral endomorphism, with identity derivative. -/
theorem exists_chartNormalizedExponential (hw : IsLieChart M.group (genericBase K) U w m)
    (η : K →+* ℂ) (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (I → ℂ)) :
    ∃ v : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (I → ℂ),
      (∀ x, chartDeriv w η (markedExpMap (M := M) v) x = x) ∧
      ∀ (a : R) x, markedExpMap (M := M) v (((m a).map η).mulVec x) = a • markedExpMap v x := by
  let e := markedExpMap (M := M) u
  let Y := (Over.pullback (complexBase η)).obj M.group
  let base := isGroupBaseChange_counit (A := M.group) (O := R) (complexBase η)
  have imm := immersiveMarkedExp (M := M) η u
  let J := (chartDeriv w η e).linearEquivOfInjective (chartDeriv_injective hw η e imm) rfl
  let T := J.symm.toContinuousLinearEquiv
  let v := u.ofLinearEquiv T
  have hU : LandsIn (e 0).left U := by
    rw [map_zero]
    exact hw.zero_landsIn (specMap_comp_genericBase η)
  have deriv (x : I → ℂ) : chartDeriv w η (markedExpMap (M := M) v) x = x := by
    funext i
    change fderiv ℂ ((fun z ↦ PointFn.ofSection (w i) (of ℂ) (e z).left) ∘ T) 0 x = x i
    have diff := (imm.1 (PointFn.isRegularOn_ofSection (w i)) hU).2.differentiableAt
    rw [fderiv_comp 0 (by simpa using diff) T.differentiableAt, T.fderiv, map_zero]
    exact congrFun (J.apply_symm_apply x) i
  refine ⟨v,deriv,?_⟩
  intro a
  let γ : (I → ℂ) →+ ComplexPoint ((Over.pullback (complexBase η)).obj M.group) :=
    AddMonoidHom.mk' (fun x ↦ a • v.expMap x) fun x y ↦ by simp [smul_add]
  have hol : HolomorphicAt (atGeneric γ) 0 := by
    have h : atGeneric γ = fun x ↦ atGeneric v.expMap x ≫ (a • 𝟙 Y).left := by
      funext x
      change (a • v.expMap x).left = (v.expMap x ≫ (a • 𝟙 Y)).left
      rw [ModuleObj.comp_smul, Category.comp_id]
    rw [h]
    exact (v.holomorphicAt 0).comp_hom _
  obtain ⟨L,hL⟩ := v.universal γ hol
  let ev := markedExpMap (M := M) v
  have act (x : I → ℂ) : ev (L x) = a • ev x := by
    change (complexBaseIso η).hom ≫ base.pointEquiv (v.expMap (L x)) =
      a • ((complexBaseIso η).hom ≫ base.pointEquiv (v.expMap x))
    rw [hL]
    change _ ≫ base.pointEquiv (a • v.expMap x) = _
    rw [map_smul,ModuleObj.comp_smul]
  have hv := (immersiveMarkedExp (M := M) η v).1
  intro x
  have h := fderiv_chart_of_equivariant hw η ev hv a L act x
  change chartDeriv w η ev (L x) = ((m a).map η).mulVec (chartDeriv w η ev x) at h
  rw [deriv,deriv] at h
  exact h ▸ act x

end ERH.VacuumDescent.CubicalFibreModel

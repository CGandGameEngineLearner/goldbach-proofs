import Lib.CM.Colmez.UniformisationPeriodDatum
import Lib.CM.Colmez.HodgeDualPair
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear

/-!
# A uniformisation of the complex fibre whose period matrix in a chart is the identity

Let `A` be a commutative group scheme over `Spec 𝓞 K`, `z` a chart at the origin of its generic
fibre, `σ : K →+* ℂ`, and `A'` the fibre of `A` over `ℂ` at `σ`. A uniformisation `u` of `A'` by
`ℂ^ι` gives a family `e_u` of points of `A` over the complex base (the exponential map of `u`
followed by the bijection `fibrePointEquiv`). A period datum on that family
(`New.Arakelov.IsPeriodDatumOn`) is a matrix `P` and a real `κ`, where `P` is the inverse of the
derivative at `0` of the chart coordinates along the family, and `κ ^ #ι = π ^ #ι / covol` for
the period lattice of `u`.

* `exists_isPeriodDatumOn_of_uniformisation`: the family `e_u` and the period lattice of `u`
  carry a period datum `(P, κ)` with `det P ≠ 0` and `κ > 0`. (The statement
  `exists_isPeriodDatum_of_uniformisation` hides the family and the lattice; here they are named.)
* `IsPeriodDatumOn.matrix_unique`: the period matrix of a period datum on a family is determined
  by the family: it is the inverse of the derivative of the chart coordinates along the family.
* `exists_uniformisation_periodMatrix_one`: the complex fibre has a uniformisation `v` whose
  period matrix in the chart is the identity: replace `u` by `v = u ∘ P`, the uniformisation `u`
  precomposed with the linear isomorphism `w ↦ P w` of `ℂ^ι`. Then the chart coordinates along
  `e_v` have derivative the identity at `0`: the uniformising coordinates of `v` are the chart
  coordinates `z` to first order at the origin.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MonoidalCategory

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {σ : K →+* ℂ}
  {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj O A']
  {p : (Over.map (complexBase σ)).obj A' ⟶ A}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)}

/-- **A uniformisation of the complex fibre gives a period datum on that uniformisation.** The
family is the exponential map of the uniformisation, read on the points of `A` over the complex
base, and the lattice is the period lattice of the uniformisation. -/
theorem exists_isPeriodDatumOn_of_uniformisation (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) p) (u : Uniformisation A' (ι → ℂ)) :
    ∃ (P : Matrix ι ι ℂ) (κ : ℝ), P.det ≠ 0 ∧ 0 < κ ∧
      IsPeriodDatumOn A z σ ((fibrePointEquiv hp).toAddMonoidHom.comp u.expMap) u.lattice P κ := by
  let e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A) :=
    (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
  have h_left (v : ι → ℂ) : (e v).left = atGeneric u.expMap v ≫ p.left := by
    change (fibrePointEquiv hp (u.expMap v)).left = _
    rw [fibrePointEquiv_left]
    rfl
  have h_fun : (fun v ↦ (e v).left) = fun v ↦ atGeneric u.expMap v ≫ p.left := funext h_left
  have h_ker (w : ι → ℂ) : e w = 0 ↔ w ∈ u.lattice := by
    change fibrePointEquiv hp (u.expMap w) = 0 ↔ _
    rw [map_eq_zero_iff _ (fibrePointEquiv hp).injective, u.eq_zero_iff]
  have h_surj : Function.Surjective e := (fibrePointEquiv hp).surjective.comp u.surjective
  have h_hol (w : ι → ℂ) : HolomorphicAt (fun v ↦ (e v).left) w := by
    rw [h_fun]
    exact (u.holomorphicAt w).comp_hom p.left
  have h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 := by
    rw [h_fun]
    exact u.isHolomorphicImmersionAt_of_isPullback hp.isPullback 0
  have h_univ : ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A)),
      HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : W →L[ℂ] (ι → ℂ), ∀ v, e (F v) = γ v := by
    intro W _ γ hγ
    -- the family of points of the fibre
    let γ' : W →+ ComplexPoint A' := (fibrePointEquiv hp).symm.toAddMonoidHom.comp γ
    have hγ'_left (v : W) : (γ' v).left ≫ p.left = (γ v).left := by
      rw [← fibrePointEquiv_left hp]
      exact congrArg CommaMorphism.left ((fibrePointEquiv hp).apply_symm_apply (γ v))
    have hγ'_hol : HolomorphicAt (atGeneric γ') 0 := by
      refine HasGermAt.of_complexFibre hp.isPullback (φ := fun v ↦ (γ' v).left)
        (fun v ↦ ?_) ?_
      · simp
      · rw [show (fun v ↦ (γ' v).left ≫ p.left) = fun v ↦ (γ v).left from funext hγ'_left]
        exact hγ
    obtain ⟨F, hF⟩ := u.universal γ' hγ'_hol
    refine ⟨F, fun v ↦ ?_⟩
    change fibrePointEquiv hp (u.expMap (F v)) = γ v
    rw [hF v]
    exact (fibrePointEquiv hp).apply_symm_apply (γ v)
  obtain ⟨D, hD, hD_pos⟩ := exists_fundamentalDomain u.lattice
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_pow_eq_pi_pow_div_volume hD hD_pos
  -- the inverse of the derivative
  let J := LinearEquiv.ofInjectiveEndo (chartDeriv z σ e)
    (chartDeriv_injective (O := O) hz σ e h_imm)
  have hJ (w : ι → ℂ) : chartDeriv z σ e (J.symm w) = w := J.apply_symm_apply w
  refine ⟨LinearMap.toMatrix' (J.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)), κ, ?_, hκ_pos,
    D, h_ker, h_surj, h_hol, hD, hκ, fun w i ↦ ?_, inferInstance, h_univ⟩
  · have h_mul : LinearMap.toMatrix' (J.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) *
        LinearMap.toMatrix' (J : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    exact Matrix.det_ne_zero_of_right_inverse h_mul
  · rw [LinearMap.toMatrix'_mulVec, ← chartDeriv_apply]
    exact congrFun (hJ w) i

omit [NumberField K] [DecidableEq ι] in
/-- The derivative of the chart coordinates along the family of a period datum is a left inverse
of the period matrix. -/
theorem IsPeriodDatumOn.chartDeriv_mulVec {e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {Λ : Submodule ℤ (ι → ℂ)} {P : Matrix ι ι ℂ} {κ : ℝ}
    (h : IsPeriodDatumOn A z σ e Λ P κ) (w : ι → ℂ) :
    chartDeriv z σ e (P.mulVec w) = w := by
  obtain ⟨D, -, -, -, -, -, h_der, -⟩ := h
  exact funext fun i ↦ (chartDeriv_apply z σ e _ i).trans (h_der w i)

omit [NumberField K] in
/-- The period matrix of a period datum on a family is determined by the family: it is the
inverse of the derivative at `0` of the chart coordinates along the family. -/
theorem IsPeriodDatumOn.matrix_unique {e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {Λ Λ' : Submodule ℤ (ι → ℂ)} {P P' : Matrix ι ι ℂ} {κ κ' : ℝ}
    (h : IsPeriodDatumOn A z σ e Λ P κ) (h' : IsPeriodDatumOn A z σ e Λ' P' κ') : P' = P := by
  -- the derivative is a left inverse of `P`, hence (finite dimension) a right inverse
  have h1 : chartDeriv z σ e * Matrix.toLin' P = 1 :=
    LinearMap.ext fun w ↦ h.chartDeriv_mulVec w
  have h2 : Matrix.toLin' P * chartDeriv z σ e = 1 := mul_eq_one_comm.1 h1
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  have h3 : Matrix.toLin' P (chartDeriv z σ e (P'.mulVec w)) = P'.mulVec w :=
    LinearMap.congr_fun h2 (P'.mulVec w)
  rw [h'.chartDeriv_mulVec] at h3
  rw [Matrix.toLin'_apply, ← h3]

/-- **The complex fibre has a uniformisation whose period matrix in the chart is the identity.**
If `P` is the period matrix of a uniformisation `u`, the uniformisation `u ∘ P` has period
matrix `1`. -/
theorem exists_uniformisation_periodMatrix_one (hz : IsLieChart A (genericBase K) V z m)
    (hp : IsGroupBaseChange (complexBase σ) p) (u : Uniformisation A' (ι → ℂ)) :
    ∃ (v : Uniformisation A' (ι → ℂ)) (κ : ℝ), 0 < κ ∧
      IsPeriodDatumOn A z σ ((fibrePointEquiv hp).toAddMonoidHom.comp v.expMap) v.lattice
        (1 : Matrix ι ι ℂ) κ := by
  obtain ⟨P, κ₀, -, -, hu⟩ := exists_isPeriodDatumOn_of_uniformisation hz hp u
  -- the linear isomorphism `w ↦ P w`
  have h_inj : Function.Injective (Matrix.toLin' P) := fun a b hab ↦ by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hab
    rw [← hu.chartDeriv_mulVec a, hab, hu.chartDeriv_mulVec b]
  let T : (ι → ℂ) ≃L[ℂ] (ι → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (Matrix.toLin' P) h_inj).toContinuousLinearEquiv
  have hT (a : ι → ℂ) : T a = P.mulVec a := rfl
  obtain ⟨Q, κ, -, hκ, hv⟩ := exists_isPeriodDatumOn_of_uniformisation hz hp (u.ofLinearEquiv T)
  refine ⟨u.ofLinearEquiv T, κ, hκ, ?_⟩
  -- the derivative along `u ∘ T` is the derivative along `u` composed with `T`
  have h_comp (a : ι → ℂ) :
      chartDeriv z σ ((fibrePointEquiv hp).toAddMonoidHom.comp (u.ofLinearEquiv T).expMap) a =
        chartDeriv z σ ((fibrePointEquiv hp).toAddMonoidHom.comp u.expMap) (T a) := by
    funext i
    rw [chartDeriv_apply, chartDeriv_apply]
    have h_fd := T.comp_right_fderiv (x := 0) (f := fun x ↦
      PointFn.ofSection (z i) (of ℂ) (((fibrePointEquiv hp).toAddMonoidHom.comp u.expMap) x).left)
    rw [map_zero] at h_fd
    exact DFunLike.congr_fun h_fd a
  have hQ (w : ι → ℂ) : Q.mulVec w = w := by
    have h1 := hv.chartDeriv_mulVec w
    rwa [h_comp, hT, hu.chartDeriv_mulVec] at h1
  have hQ1 : Q = 1 := Matrix.toLin'.injective (LinearMap.ext fun w ↦ by
    rw [Matrix.toLin'_apply, hQ, Matrix.toLin'_one, LinearMap.id_apply])
  rwa [hQ1] at hv

end New.Arakelov

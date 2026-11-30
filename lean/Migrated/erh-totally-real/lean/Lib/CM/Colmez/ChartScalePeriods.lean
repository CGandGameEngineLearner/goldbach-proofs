import Lib.CM.Colmez.ChartScale
import Lib.CM.Colmez.PeriodChartChange

/-!
# Period data in a rescaled chart

Let `z` be a chart at the origin of the generic fibre of a commutative group scheme `A` over
`Spec 𝓞 K`, and `u i * z i` the chart rescaled by unit functions constant along the base
(`New.scaleChart`), with values `G i` at the origin of the generic fibre. Then

* the change of chart is the diagonal matrix `diag G`
  (`toMatrix_chartChangeEquiv_scaleChart`);
* along a family of complex points over `σ`, additive and holomorphic at `0`, the derivative at
  `0` of the `j`-th rescaled coordinate is `σ (G j)` times the derivative of the `j`-th coordinate
  (`fderiv_scaleChart`);
* a period datum `(P, κ)` of `(A, z)` at `σ` gives the period datum `(P · diag σ(G)⁻¹, κ)` of the
  rescaled chart, with the same uniformisation (`IsPeriodDatum.scaleChart`).

So the inverse derivatives `t` of a diagonal period datum become `σ (G j)⁻¹ t j`: for the
primitive chart `G j = (β j)⁻¹` (`PrimitiveChart.lean`) they become `σ (β j) t j`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V V' : A.left.Opens} {z : ι → Γ(A.left, V)} {m m' : O → Matrix ι ι (of K)}
  {u : ι → Γ(A.left, V')}

omit [DecidableEq ι] in
/-- **The change of chart to the rescaled chart** multiplies the coordinates by the values of the
`u i` at the origin of the generic fibre. -/
theorem chartChange_scaleChart (hV : V' ≤ V) (hz : IsLieChart A (genericBase K) V z m)
    (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    (c : ι → K) :
    chartChange (scaleChart hV u z) hz (genDualBase_eq K) c =
      fun j ↦ PointFn.ofSection (u j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left * c j := by
  funext j
  have h := snd_tangentCoords_tangentOf hz (genDualBase_eq K) c j
  simp only [chartChange]
  rw [tangentCoords_scaleChart hV hc h0 (genDualBase_eq K)
    (isInfinitesimal_tangentOf hz (genDualBase_eq K) c) j]
  simp [h]

/-- The matrix of the change of chart to the rescaled chart is diagonal. -/
theorem toMatrix_chartChangeEquiv_scaleChart (hV : V' ≤ V)
    (hz : IsLieChart A (genericBase K) V z m) (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    (hz' : IsLieChart A (genericBase K) V' (scaleChart hV u z) m') :
    LinearMap.toMatrix' (chartChangeEquiv (scaleChart hV u z) hz hz' (genDualBase_eq K) :
        (ι → K) →ₗ[K] (ι → K)) =
      Matrix.diagonal
        (fun j ↦ PointFn.ofSection (u j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left) := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change chartChange (scaleChart hV u z) hz (genDualBase_eq K) (Pi.single j 1) i = _
  rw [chartChange_scaleChart hV hz hc h0]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

variable {W : Type} [FinComplexSpace W]

/-- **The derivative of a rescaled coordinate** along an additive family of complex points,
holomorphic at `0`. -/
theorem fderiv_scaleChart (hV : V' ≤ V) (hz : IsLieChart A (genericBase K) V z m)
    (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    (hz' : IsLieChart A (genericBase K) V' (scaleChart hV u z) m') (σ : K →+* ℂ)
    (e : W →+ (Over.mk (complexBase σ) ⟶ A)) (he : HolomorphicAt (fun v ↦ (e v).left) 0)
    (w : W) (j : ι) :
    fderiv ℂ (fun v ↦ PointFn.ofSection (scaleChart hV u z j) (of ℂ) (e v).left) 0 w =
      σ (PointFn.ofSection (u j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left) *
        fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (of ℂ) (e v).left) 0 w := by
  have h := congrFun (fderiv_chart_eq_mulVec hz hz' σ e he w) j
  rw [toMatrix_chartChangeEquiv_scaleChart hV hz hc h0 hz',
    Matrix.diagonal_map (map_zero σ), Matrix.mulVec_diagonal] at h
  exact h

/-- **A period datum in the rescaled chart**: the same uniformisation, with the period matrix
multiplied on the right by the inverse of the diagonal matrix of the conjugates of the values of
the `u i`. -/
theorem IsPeriodDatum.scaleChart (hV : V' ≤ V) (hz : IsLieChart A (genericBase K) V z m)
    (hu : ∀ i, IsUnit (u i)) (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    (hz' : IsLieChart A (genericBase K) V' (scaleChart hV u z) m') {σ : K →+* ℂ}
    {Pm : Matrix ι ι ℂ} {κ : ℝ} (h : IsPeriodDatum A z σ Pm κ) :
    IsPeriodDatum A (scaleChart hV u z) σ
      (Pm * Matrix.diagonal (fun i ↦
        (σ (PointFn.ofSection (u i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left))⁻¹)) κ := by
  obtain ⟨e, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_disc, h_univ⟩ := h
  refine ⟨e, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, fun w i ↦ ?_, h_disc, h_univ⟩
  have h0s : LandsIn (0 : Over.mk (genericBase K) ⟶ A).left V' :=
    h0 (φ := 𝟙 (of K)) (by rw [Spec.map_id, Category.id_comp])
  have hG : σ (PointFn.ofSection (u i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left) ≠ 0 :=
    (map_ne_zero σ).2 (isUnit_ofSection (hu i) h0s).ne_zero
  rw [fderiv_scaleChart hV hz hc h0 hz' σ e (h_hol 0) _ i, ← Matrix.mulVec_mulVec, h_der,
    Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ hG, one_mul]

/-! ### Rescaling by the inverses of given elements of `K`

The form in which `New.Arakelov.exists_primitive_chart_of_generators` gives the unit functions:
`u i` has the value `(β i)⁻¹` on the generic fibre, stated as `u i (x) * φ (β i) = 1` at the
points `x` of `V'` over `Spec φ ≫ genericBase K`. -/

section Inverse

variable {β : ι → K}

omit [Fintype ι] [DecidableEq ι] in
/-- The value at the origin of the generic fibre of a function with value `(β i)⁻¹` on the
generic fibre. -/
theorem ofSection_zero_eq_inv
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    (hval : ∀ (i : ι) ⦃C : CommRingCat⦄ (φ : of K ⟶ C) (x : Spec C ⟶ A.left),
      x ≫ A.hom = Spec.map φ ≫ genericBase K → LandsIn x V' →
      PointFn.ofSection (u i) C x * φ (β i) = 1) (i : ι) :
    PointFn.ofSection (u i) (of K) (0 : Over.mk (genericBase K) ⟶ A).left = (β i)⁻¹ := by
  have h1 := hval i (𝟙 (of K)) (0 : Over.mk (genericBase K) ⟶ A).left
    (by rw [Spec.map_id, Category.id_comp]; exact Over.w (0 : Over.mk (genericBase K) ⟶ A))
    (h0 (φ := 𝟙 (of K)) (by rw [Spec.map_id, Category.id_comp]))
  exact eq_inv_of_mul_eq_one_left h1

/-- **The derivative of a coordinate rescaled by `(β j)⁻¹`** is the derivative of the coordinate
divided by `σ (β j)`. -/
theorem fderiv_scaleChart_inv (hV : V' ≤ V) (hz : IsLieChart A (genericBase K) V z m)
    (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    (hval : ∀ (i : ι) ⦃C : CommRingCat⦄ (φ : of K ⟶ C) (x : Spec C ⟶ A.left),
      x ≫ A.hom = Spec.map φ ≫ genericBase K → LandsIn x V' →
      PointFn.ofSection (u i) C x * φ (β i) = 1)
    (hz' : IsLieChart A (genericBase K) V' (scaleChart hV u z) m') (σ : K →+* ℂ)
    (e : W →+ (Over.mk (complexBase σ) ⟶ A)) (he : HolomorphicAt (fun v ↦ (e v).left) 0)
    (w : W) (j : ι) :
    fderiv ℂ (fun v ↦ PointFn.ofSection (scaleChart hV u z j) (of ℂ) (e v).left) 0 w =
      (σ (β j))⁻¹ * fderiv ℂ (fun v ↦ PointFn.ofSection (z j) (of ℂ) (e v).left) 0 w := by
  rw [fderiv_scaleChart hV hz hc h0 hz' σ e he w j, ofSection_zero_eq_inv h0 hval j, map_inv₀]

/-- **A period datum in the chart rescaled by `(β i)⁻¹`**: the same uniformisation, with the
period matrix multiplied on the right by `diag σ(β)`. -/
theorem IsPeriodDatum.scaleChart_inv (hV : V' ≤ V) (hz : IsLieChart A (genericBase K) V z m)
    (hu : ∀ i, IsUnit (u i)) (hc : ∀ i, IsBaseConstant (u i))
    (h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t → LandsIn (0 : Over.mk t ⟶ A).left V')
    (hval : ∀ (i : ι) ⦃C : CommRingCat⦄ (φ : of K ⟶ C) (x : Spec C ⟶ A.left),
      x ≫ A.hom = Spec.map φ ≫ genericBase K → LandsIn x V' →
      PointFn.ofSection (u i) C x * φ (β i) = 1)
    (hz' : IsLieChart A (genericBase K) V' (New.scaleChart hV u z) m') {σ : K →+* ℂ}
    {Pm : Matrix ι ι ℂ} {κ : ℝ} (h : IsPeriodDatum A z σ Pm κ) :
    IsPeriodDatum A (New.scaleChart hV u z) σ (Pm * Matrix.diagonal (fun i ↦ σ (β i))) κ := by
  have h1 := IsPeriodDatum.scaleChart hV hz hu hc h0 hz' h
  have h2 : (fun i ↦ (σ (PointFn.ofSection (u i) (of K)
      (0 : Over.mk (genericBase K) ⟶ A).left))⁻¹) = fun i ↦ σ (β i) :=
    funext fun i ↦ by rw [ofSection_zero_eq_inv h0 hval i, map_inv₀, inv_inv]
  rwa [h2] at h1

end Inverse

end New.Arakelov

import Lib.CM.Colmez.PeriodChartChange

/-!
# The period matrix intertwines the ring action

Let `A` be a commutative group scheme over `Spec 𝓞 K` with an action of a ring `O`, `z` a chart
at the origin of its generic fibre in which `a ∈ O` acts on tangent vectors by the matrix `m a`
(`New.IsLieChart`), `σ : K →+* ℂ`, and `e` an additive family of points of `A` over the complex
base, holomorphic at `0`.

* `fderiv_chart_smul`: the derivative at `0` of the chart coordinates along the family `a • e`
  is `σ(m a)` applied to their derivative along `e`.
* `mul_eq_mul_of_equivariant`: if `e (R v) = a • e v` for a matrix `R` (the action of `a` on the
  uniformising space) and `P` is inverse to the derivative of the chart along `e` (as in a
  period datum), then `R * P = P * σ(m a)`.
* `eq_zero_of_equivariant_diagonal`: if the action is diagonal in the chart and on the
  uniformising space, by the same characters `χ i`, and the characters are pairwise distinct,
  then `P` is diagonal: the marked directions of the chart are the coordinate directions of
  the uniformising space, and the period matrix is a table of scales, one for each direction.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {P : Type} [FinComplexSpace P]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)}

omit [NumberField K] [Fintype ι] [DecidableEq ι] in
/-- Multiplication by `a` on points is composition with the endomorphism `a • 𝟙 A`. -/
lemma smul_eq_comp_smul_id {T : Over (Spec (of (𝓞 K)))} (a : O) (x : T ⟶ A) :
    a • x = x ≫ (a • 𝟙 A) := by
  rw [ModuleObj.comp_smul, Category.comp_id]

omit [DecidableEq ι] in
/-- **The derivative of the chart along `a • e`.** -/
theorem fderiv_chart_smul (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : P →+ (Over.mk (complexBase σ) ⟶ A)) (he : HolomorphicAt (fun v ↦ (e v).left) 0)
    (a : O) (w : P) :
    (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (a • e v).left) 0 w) =
      ((m a).map σ).mulVec
        (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) := by
  -- the family `a • e`
  let e' : P →+ (Over.mk (complexBase σ) ⟶ A) :=
    AddMonoidHom.mk' (fun v ↦ a • e v) fun u v ↦ by rw [map_add, smul_add]
  have h_e' (v : P) : (e' v).left = (e v).left ≫ (a • 𝟙 A).left := by
    change (a • e v).left = _
    rw [smul_eq_comp_smul_id]
    rfl
  have he' : HolomorphicAt (fun v ↦ (e' v).left) 0 := by
    rw [show (fun v ↦ (e' v).left) = fun v ↦ (e v).left ≫ (a • 𝟙 A).left from funext h_e']
    exact he.comp_hom (a • 𝟙 A).left
  obtain ⟨t, ht, y, hjet, hy, h_coords⟩ := exists_tangent_of_jet (O := O) σ e he w
  obtain ⟨t', ht', y', hjet', -, h_coords'⟩ := exists_tangent_of_jet (O := O) σ e' he' w
  subst ht
  subst ht'
  -- the jet of `a • e` is `a` times the jet of `e`
  have h_y : y' = a • y := by
    apply Over.OverMorphism.ext
    rw [smul_eq_comp_smul_id]
    refine IsJet.unique hjet' ?_
    have h := hjet.comp_hom (a • 𝟙 A).left
    rwa [← show (fun v ↦ (e' v).left) = fun v ↦ (e v).left ≫ (a • 𝟙 A).left from
      funext h_e'] at h
  funext i
  have h1 := h_coords' z hz i
  rw [h_y, hz.tangentCoords_smul rfl hy a] at h1
  change fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e' v).left) 0 w = _
  rw [← h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_snd hz rfl hy k, h_coords z hz k]
  change ((inl (σ (m a i k)) : TrivSqZeroExt ℂ ℂ) * inr _).snd = _
  simp [mul_comm]

omit [DecidableEq ι] in
/-- The derivative of the chart along `e` in the direction `R v`, when `e ∘ R = a • e`. -/
theorem fderiv_chart_of_equivariant (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : P →+ (Over.mk (complexBase σ) ⟶ A)) (he : HolomorphicAt (fun v ↦ (e v).left) 0)
    (a : O) (R : P →L[ℂ] P) (hR : ∀ v, e (R v) = a • e v) (w : P) :
    (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (R w)) =
      ((m a).map σ).mulVec
        (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) := by
  rw [← fderiv_chart_smul hz σ e he a w]
  funext i
  have h_zero_in : LandsIn (e 0).left V := by
    rw [map_zero]
    exact hz.zero_landsIn (specMap_comp_genericBase σ)
  have h_diff : DifferentiableAt ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) (R 0) := by
    rw [map_zero]
    exact (he (PointFn.isRegularOn_ofSection (z i)) h_zero_in).2.differentiableAt
  have h_fun : (fun v ↦ PointFn.ofSection (z i) (of ℂ) (a • e v).left) =
      (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) ∘ R := by
    funext v
    simp [hR]
  rw [h_fun, fderiv_comp 0 h_diff R.differentiableAt, R.fderiv, map_zero]
  rfl

/-- **The period matrix intertwines the action.** If `e (R v) = a • e v` and `P` is inverse to
the derivative at `0` of the chart coordinates along `e`, then `R * P = P * σ(m a)`. -/
theorem mul_eq_mul_of_equivariant (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) {Pm : Matrix ι ι ℂ} (hP : Pm.det ≠ 0)
    (h_der : ∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (Pm.mulVec w) = w i)
    (a : O) (R : Matrix ι ι ℂ) (hR : ∀ v, e (R.mulVec v) = a • e v) :
    R * Pm = Pm * (m a).map σ := by
  -- the derivative is multiplication by the inverse of `Pm`
  have hJ (v : ι → ℂ) : (fun i ↦ fderiv ℂ (fun u ↦ PointFn.ofSection (z i) (of ℂ) (e u).left) 0 v) =
      Pm⁻¹.mulVec v := by
    have hv : v = Pm.mulVec (Pm⁻¹.mulVec v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hP), Matrix.one_mulVec]
    funext i
    conv_lhs => rw [hv]
    exact h_der _ i
  have h_eq (w : ι → ℂ) : Pm⁻¹.mulVec (R.mulVec (Pm.mulVec w)) = ((m a).map σ).mulVec w := by
    have h := fderiv_chart_of_equivariant hz σ e he a (Matrix.toLin' R).toContinuousLinearMap
      (fun v ↦ by simpa using hR v) (Pm.mulVec w)
    have h2 : Pm⁻¹.mulVec (Pm.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hP), Matrix.one_mulVec]
    rw [hJ, hJ, h2] at h
    exact h
  have h_mat : Pm⁻¹ * (R * Pm) = (m a).map σ := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h_eq w
  calc R * Pm = Pm * (Pm⁻¹ * (R * Pm)) := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit hP), Matrix.one_mul]
    _ = Pm * (m a).map σ := by rw [h_mat]

/-- **The period matrix is diagonal for a diagonal action with distinct characters.** -/
theorem eq_zero_of_equivariant_diagonal (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) {Pm : Matrix ι ι ℂ} (hP : Pm.det ≠ 0)
    (h_der : ∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (Pm.mulVec w) = w i)
    (χ : O → ι → ℂ) (hm : ∀ a, (m a).map σ = Matrix.diagonal (χ a))
    (hR : ∀ a v, e ((Matrix.diagonal (χ a)).mulVec v) = a • e v)
    {i j : ι} (hij : ∃ a, χ a i ≠ χ a j) : Pm i j = 0 := by
  obtain ⟨a, ha⟩ := hij
  have h := mul_eq_mul_of_equivariant hz σ e he hP h_der a (Matrix.diagonal (χ a)) (hR a)
  rw [hm a] at h
  have h_ij := congrFun (congrFun h i) j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h_ij
  have h0 : (χ a i - χ a j) * Pm i j = 0 := by linear_combination h_ij
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 ha)

end New.Arakelov

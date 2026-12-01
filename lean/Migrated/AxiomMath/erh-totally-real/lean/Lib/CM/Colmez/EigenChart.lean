import Lib.CM.Colmez.ChartLinear
import Lib.CM.Colmez.PeriodAction
import Lib.CM.Colmez.PeriodDatumExists
import Lib.General.Algebra.RationalEigenframe

/-!
# A chart at the origin in which a diagonalisable action is diagonal

Let `A` be a commutative group scheme over `Spec 𝓞 K` with an action of a ring `O`, `z` a chart at
the origin of its generic fibre (`New.IsLieChart`, matrices `m a` over `K`), `σ : K →+* ℂ`, and
`e : ℂ^ι → A_σ(ℂ)` an additive family of complex points, a holomorphic immersion at `0`, on
which `a ∈ O` acts through the diagonal matrix `diag (σ (χ a i))`, with characters `χ a i` in
`K` that are pairwise distinct.

* `New.Arakelov.exists_eigenmatrix`: there are an invertible matrix `U` over `K` and non-zero
  complex scales `t` with `m a * U = U * diag (χ a)` and `σ (U i s) = t s * d(z_i ∘ e)_0 (e_s)`:
  the columns of the derivative of the chart along `e` are, up to the scales, eigenvectors of the
  action with coordinates in `K`.
* `New.Arakelov.exists_eigenChart`: the chart `U⁻¹ z` (on a smaller open) is a chart at the
  origin of the generic fibre in which **`a` acts by the diagonal matrix `diag (χ a)`**, and
  the derivative of its `i`-th coordinate along `e` is `(t i)⁻¹ dw_i`: the period matrix of
  `(A, U⁻¹ z)` at `σ` is the diagonal matrix of the scales `t`.

This produces the eigen-chart assumed in the determinant identity of the marked scales (the
hypothesis `(m a).map σ = diagonal (χ a)` of the diagonal period datum) from an arbitrary chart.

## Relation to the literature

Known: over a field containing the reflex data, the tangent space of a CM abelian variety is
the direct sum of the eigenlines of the CM type, and the periods are the coordinates of rational
eigenvectors in the frame of the uniformisation (Shimura, *Abelian varieties with complex
multiplication and modular functions*, §32).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}

/-- **Rational eigenvectors of the tangent action in a chart.** For a chart `z` with matrices
`m a` and a family `e` on which the action is diagonal with pairwise distinct characters `χ` in
`K`, there are an invertible matrix `U` over `K` and non-zero scales `t` with
`m a * U = U * diag (χ a)` and `σ (U i s) = t s * d(z_i ∘ e)_0 (e_s)`. -/
theorem exists_eigenmatrix (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0) (χ : O → ι → K)
    (hR : ∀ a v, e ((Matrix.diagonal fun i ↦ σ (χ a i)).mulVec v) = a • e v)
    (hχ : ∀ i j, i ≠ j → ∃ a, χ a i ≠ χ a j) :
    ∃ (U : Matrix ι ι K) (t : ι → ℂ), (∀ s, t s ≠ 0) ∧ U.det ≠ 0 ∧
      (∀ a, m a * U = U * Matrix.diagonal (χ a)) ∧
      ∀ i s, σ (U i s) =
        t s * fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (Pi.single s 1) := by
  let _ : Algebra K ℂ := σ.toAlgebra
  have : Countable K := ((Module.Basis.ofVectorSpace ℚ K).equivFun.toEquiv.injective).countable
  have hσ (x : K) : algebraMap K ℂ x = σ x := rfl
  let D : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := chartDeriv z σ e
  let J : ι → ι → ℂ := fun i s ↦ D (Pi.single s 1) i
  have hDinj : Function.Injective D := chartDeriv_injective (O := O) hz σ e h_imm
  have hDsurj : Function.Surjective D := LinearMap.injective_iff_surjective.1 hDinj
  have hD (μ : ι → ℂ) (i : ι) : D μ i = ∑ s, μ s * J i s := by
    have h1 : μ = ∑ s, μ s • (Pi.single s (1 : ℂ) : ι → ℂ) := pi_eq_sum_univ' μ
    conv_lhs => rw [h1]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hspan : ∀ w : ι → ℂ, ∃ μ : ι → ℂ, ∀ i, w i = ∑ s, μ s * J i s := fun w ↦ by
    obtain ⟨μ, hμ⟩ := hDsurj w
    exact ⟨μ, fun i ↦ by rw [← hD, hμ]⟩
  have hindep : ∀ μ : ι → ℂ, (∀ i, ∑ s, μ s * J i s = 0) → μ = 0 := fun μ hμ ↦
    hDinj ((funext fun i ↦ (hD μ i).trans (hμ i) : D μ = 0).trans (map_zero D).symm)
  -- the columns of `J` are eigenvectors
  have hev : ∀ (a : O) (i s : ι), ∑ k, algebraMap K ℂ (m a i k) * J k s =
      algebraMap K ℂ (χ a s) * J i s := by
    intro a i s
    let R : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
      (Matrix.toLin' (Matrix.diagonal fun i ↦ σ (χ a i))).toContinuousLinearMap
    have hRv (v : ι → ℂ) : R v = (Matrix.diagonal fun i ↦ σ (χ a i)).mulVec v := rfl
    have h1 := congrFun (fderiv_chart_of_equivariant hz σ e h_imm.1 a R
      (fun v ↦ by rw [hRv]; exact hR a v) (Pi.single s 1)) i
    have h2 : R (Pi.single s 1) = σ (χ a s) • (Pi.single s (1 : ℂ) : ι → ℂ) := by
      rw [hRv]
      funext j
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = s
      · subst hj
        simp
      · simp [hj]
    rw [h2, map_smul, smul_eq_mul] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h1
    exact h1.symm
  obtain ⟨t, ht, hK⟩ := exists_scale_rational_frame J hspan hindep (fun a i k ↦ m a i k) χ hev hχ
  choose u hu using hK
  have hu' (i s : ι) : σ (u i s) = t s * J i s := hu i s
  refine ⟨Matrix.of u, t, ht, ?_, fun a ↦ ?_, fun i s ↦ hu' i s⟩
  · -- the determinant
    intro hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hv0
    have h1 := hindep (fun s ↦ t s * σ (v s)) fun i ↦ by
      have h2 := congrArg σ (congrFun hv i)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_mul, hu',
        Pi.zero_apply, map_zero] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    funext s
    have h3 := congrFun h1 s
    exact σ.injective (((mul_eq_zero.1 h3).resolve_left (ht s)).trans (map_zero σ).symm)
  · ext i s
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    apply σ.injective
    simp only [Matrix.of_apply, map_sum, map_mul, hu']
    have h1 := hev a i s
    simp only [hσ] at h1
    calc ∑ k, σ (m a i k) * (t s * J k s) = t s * ∑ k, σ (m a i k) * J k s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = t s * J i s * σ (χ a s) := by rw [h1]; ring

/-- The original coordinates are constant linear combinations of the new
coordinates on every algebra over the generic field. This includes points
over power-series algebras and dual numbers. -/
def IsGenericChartExpansion {V₀ V₁ : A.left.Opens} (z₀ : ι → Γ(A.left, V₀))
    (z₁ : ι → Γ(A.left, V₁)) (B : Matrix ι ι K) : Prop :=
  ∀ {C : CommRingCat} (φ : of K ⟶ C) (x : Spec C ⟶ A.left),
    x ≫ A.hom = Spec.map φ ≫ genericBase K → LandsIn x V₁ →
    (fun i ↦ PointFn.ofSection (z₀ i) C x) =
      (B.map φ.hom).mulVec (fun i ↦ PointFn.ofSection (z₁ i) C x)

/-- Diagonalize in a prescribed rational basis. The inverse substitution holds
on every generic algebra, with exactly the input matrix and period table. -/
theorem exists_eigenChart_of_matrix (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)) (hol : HolomorphicAt (fun v ↦ (e v).left) 0)
    (χ : O → ι → K) (U : Matrix ι ι K) (t : ι → ℂ) (ht : ∀ s, t s ≠ 0) (hdet : U.det ≠ 0)
    (hmU : ∀ a, m a * U = U * Matrix.diagonal (χ a))
    (hUJ : ∀ i s, σ (U i s) =
      t s * fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (Pi.single s 1)) :
    ∃ (V' : A.left.Opens) (hV : V' ≤ V) (w : ι → ι → Γ(A.left, V')),
      IsLieChart A (genericBase K) V' (linearChart hV w z) (fun a ↦ Matrix.diagonal (χ a)) ∧
      IsGenericChartExpansion z (linearChart hV w z) U ∧
      ∀ i s, fderiv ℂ (fun v ↦ PointFn.ofSection (linearChart hV w z i) (of ℂ) (e v).left) 0
        (Pi.single s 1) = if i = s then (t s)⁻¹ else 0 := by
  have hUu : IsUnit U.det := isUnit_iff_ne_zero.2 hdet
  let W : Matrix ι ι K := U⁻¹
  have hWU : W * U = 1 := Matrix.nonsing_inv_mul U hUu
  have hUW : U * W = 1 := Matrix.mul_nonsing_inv U hUu
  -- a common denominator of the entries of `W` and `U`
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 K))
    (Sum.elim (fun q : ι × ι ↦ W q.1 q.2) (fun q : ι × ι ↦ U q.1 q.2))
  let d : 𝓞 K := b
  have hd0 : algebraMap (𝓞 K) K d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).2 (nonZeroDivisors.ne_zero b.2)
  choose a ha using fun (i j : ι) ↦ hb (Sum.inl (i, j))
  choose a' ha' using fun (j i : ι) ↦ hb (Sum.inr (j, i))
  have haW (i j : ι) : algebraMap (𝓞 K) K (a i j) = algebraMap (𝓞 K) K d * W i j := by
    rw [ha i j, Algebra.smul_def]
    rfl
  have haU (j i : ι) : algebraMap (𝓞 K) K (a' j i) = algebraMap (𝓞 K) K d * U j i := by
    rw [ha' j i, Algebra.smul_def]
    rfl
  have hprod (P Q : Matrix ι ι K) (hPQ : P * Q = 1) (p q : ι → ι → 𝓞 K)
      (hp : ∀ i j, algebraMap (𝓞 K) K (p i j) = algebraMap (𝓞 K) K d * P i j)
      (hq : ∀ i j, algebraMap (𝓞 K) K (q i j) = algebraMap (𝓞 K) K d * Q i j) (i i' : ι) :
      ∑ j, p i j * q j i' = if i = i' then d * d else 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have h3 := congrFun (congrFun hPQ i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at h3
    rw [map_sum]
    simp only [map_mul, hp, hq]
    have h4 : ∑ j, algebraMap (𝓞 K) K d * P i j * (algebraMap (𝓞 K) K d * Q j i') =
        algebraMap (𝓞 K) K d * algebraMap (𝓞 K) K d * ∑ j, P i j * Q j i' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h4, h3]
    by_cases h : i = i'
    · subst h
      simp
    · simp [h]
  obtain ⟨V', hV, w, w', hc, hland, hval, hp1, hp2⟩ := exists_matrix_sections V a a' d
    (hprod W U hWU a a' haW haU) (hprod U W hUW a' a haU haW)
  -- the zero points over the generic point lie in `V'`
  have h0 : ∀ ⦃C : CommRingCat⦄ ⦃φ : of K ⟶ C⦄ ⦃t' : Spec C ⟶ Spec (of (𝓞 K))⦄,
      Spec.map φ ≫ genericBase K = t' → LandsIn (0 : Over.mk t' ⟶ A).left V' := by
    intro C φ t' ht'
    refine hland _ (ofHom (algebraMap (𝓞 K) K) ≫ φ) ?_ (hz.zero_landsIn ht') ?_
    · refine (Over.w (0 : Over.mk t' ⟶ A)).trans ?_
      rw [← ht', Spec.map_comp]
      rfl
    · exact (isUnit_iff_ne_zero.2 hd0).map φ.hom
  -- the values of `w` at the zero point over the generic point
  have hW (i j : ι) :
      PointFn.ofSection (w i j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left = W i j := by
    have h0s := h0 (φ := 𝟙 (of K)) (by rw [Spec.map_id, Category.id_comp])
    have h3 := hval i j (0 : Over.mk (genericBase K) ⟶ A).left (ofHom (algebraMap (𝓞 K) K))
      (Over.w (0 : Over.mk (genericBase K) ⟶ A)) h0s
    change _ * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K (a i j) at h3
    rw [haW] at h3
    exact mul_right_cancel₀ hd0 (h3.trans (mul_comm _ _))
  have hz' : IsLieChart A (genericBase K) V' (linearChart hV w z)
      (fun a ↦ Matrix.diagonal (χ a)) := by
    refine IsLieChart.linear hV hz hc hp1 hp2 h0 fun a ↦ ?_
    have hWm : Matrix.of (fun i j ↦
        PointFn.ofSection (w i j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left) = W :=
      Matrix.ext hW
    rw [hWm]
    calc Matrix.diagonal (χ a) * W = W * U * (Matrix.diagonal (χ a) * W) := by
          rw [hWU, Matrix.one_mul]
      _ = W * (U * Matrix.diagonal (χ a)) * W := by simp only [Matrix.mul_assoc]
      _ = W * (m a * U) * W := by rw [hmU a]
      _ = W * m a * (U * W) := by simp only [Matrix.mul_assoc]
      _ = W * m a := by rw [hUW, Matrix.mul_one]
  have expand : IsGenericChartExpansion z (linearChart hV w z) U := by
    intro C φ x base hx
    let o := (0 : Over.mk (Spec.map φ ≫ genericBase K) ⟶ A).left
    have ho : LandsIn o V' := h0 rfl
    have hval' (i j : ι) : PointFn.ofSection (w i j) C x = φ (W i j) := by
      rw [hc i j x o hx ho (base.trans (Over.w (0 : Over.mk _ ⟶ A)).symm)]
      exact (ofSection_zero_comp (w i j) (h0 (φ := 𝟙 _) (by simp)) (φ := φ) rfl).trans (congrArg φ (hW i j))
    have read : (fun i ↦ PointFn.ofSection (linearChart hV w z i) C x) =
        (W.map φ.hom).mulVec (fun j ↦ PointFn.ofSection (z j) C x) := by
      funext i
      simp only [ofSection_linearChart hV w z i hx, hval', Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [read, Matrix.mulVec_mulVec, ← Matrix.map_mul, hUW, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  refine ⟨V', hV, w, hz', expand, fun i s ↦ ?_⟩
  -- the derivative of the new chart, through the jet of `e`
  obtain ⟨tt, htt, y, -, hy, h_coords⟩ :=
    exists_tangent_of_jet (O := O) σ e hol (Pi.single s (1 : ℂ))
  rw [← h_coords (linearChart hV w z) hz' i, tangentCoords_linearChart hV hc h0 htt hy i, snd_sum]
  have h4 (j : ι) : ((ofHom σ ≫ ofHom (inlHom ℂ ℂ))
      (PointFn.ofSection (w i j) (of K) (0 : Over.mk (genericBase K) ⟶ A).left) *
        tangentCoords z y j).snd = σ (W i j) * (σ (U j s) / t s) := by
    have h8 : (tangentCoords z y j).snd = σ (U j s) / t s := by
      rw [h_coords z hz j, hUJ j s, mul_div_cancel_left₀ _ (ht s)]
    rw [hW, ← h8]
    change ((inl (σ (W i j)) : TrivSqZeroExt ℂ ℂ) * tangentCoords z y j).snd = _
    simp [mul_comm]
  simp only [h4]
  have h6 := congrArg σ (congrFun (congrFun hWU i) s)
  rw [Matrix.mul_apply, map_sum] at h6
  simp only [map_mul] at h6
  have h7 : ∑ j, σ (W i j) * (σ (U j s) / t s) = (∑ j, σ (W i j) * σ (U j s)) / t s := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h7, h6, Matrix.one_apply]
  by_cases h : i = s
  · subst h
    simp
  · simp [h]

/-- The eigenchart and its diagonal derivative in the marked directions. -/
theorem exists_eigenChart (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0) (χ : O → ι → K)
    (hR : ∀ a v, e ((Matrix.diagonal fun i ↦ σ (χ a i)).mulVec v) = a • e v)
    (hχ : ∀ i j, i ≠ j → ∃ a, χ a i ≠ χ a j) :
    ∃ (V' : A.left.Opens) (hV : V' ≤ V) (w : ι → ι → Γ(A.left, V')) (t : ι → ℂ),
      (∀ s, t s ≠ 0) ∧
      IsLieChart A (genericBase K) V' (linearChart hV w z) (fun a ↦ Matrix.diagonal (χ a)) ∧
      ∀ i s, fderiv ℂ (fun v ↦ PointFn.ofSection (linearChart hV w z i) (of ℂ) (e v).left) 0
        (Pi.single s 1) = if i = s then (t s)⁻¹ else 0 := by
  obtain ⟨U, t, ht, det, commute, jac⟩ := exists_eigenmatrix hz σ e h_imm χ hR hχ
  obtain ⟨V', sub, w, chart, _, deriv⟩ := exists_eigenChart_of_matrix hz σ e h_imm.1 χ U t ht det commute jac
  exact ⟨V', sub, w, t, ht, chart, deriv⟩

end New.Arakelov

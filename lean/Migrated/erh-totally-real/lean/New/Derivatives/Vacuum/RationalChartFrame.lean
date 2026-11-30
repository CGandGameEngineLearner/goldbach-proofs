import New.Derivatives.Vacuum.RationalExponentialChart
import Lib.General.Algebra.RationalEigenframe

/-!
# Scales of the exponential for which an étale chart is rational

Let `A` be a commutative group scheme over a countable field `K ⊆ ℂ` with complex fibre `A'`,
uniformised by `U`, and `z` étale coordinates of `A` at the zero section. This file studies how the
series of `New.MarkedFrame.rationalChartSeries` depend on the scales `t` of the Lie coordinates.

* `New.MarkedFrame.rationalChartSeries_rescale`: the series at the scales `t` are the series at
  the scales `1` with `X` replaced by `t X`; in particular their linear terms are `t s * J i s`,
  `J` the linear terms at the scales `1` (`coeff_single_rationalChartSeries`).
* `New.MarkedFrame.exists_scale_rationalChartSeries`: if the columns of `J` span, are independent
  and are common eigenvectors of matrices over `K` with eigenvalues in `K` separating the columns,
  there are non-zero scales `t` for which all the coefficients of the chart series lie in `K`,
  with `K`-independent linear terms.

The eigenvector hypothesis is what the complex multiplications provide
(`New.MarkedFrame.exists_matrix_linear_rationalChartSeries`): the scales are then the inverses of
the periods of a `K`-rational eigen-frame of the tangent space.

## Relation to the literature

Known: the periods of a CM abelian variety are the transcendental factors by which a rational
eigen-frame of the tangent space differs from the frame of the complex uniformisation (Shimura,
*Abelian varieties with complex multiplication and modular functions*, §32).
-/

noncomputable section

namespace New.MarkedFrame

open CategoryTheory AlgebraicGeometry MvPowerSeries CommRingCat PointFn
open scoped MonoidalCategory

variable {K : Type} [Field K] [Algebra K ℂ] {A : Over (Spec (of K))} [AddObj A]
  {A' : Over (Spec (of ℂ))} [IsAbelianScheme A']
  {p : (Over.map (specMap (algebraMap K ℂ))).obj A' ⟶ A}
  {X ι : Type} [Fintype X] [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  (U : Uniformisation A' (X → ℂ)) (t : X → ℂ)

omit [Fintype ι] in
/-- The Taylor point of the exponential, pushed to `A`, lands in every open that contains the zero
section. -/
lemma landsIn_taylorPoint_comp
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) : LandsIn (x ≫ p.left) V := by
  let b : of K ⟶ of ℂ := ofHom (algebraMap K ℂ)
  let x₀ : Spec (of K) ⟶ A.left := (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left
  have h₀' : LandsIn (Spec.map b ≫ x₀) V := h₀.comp _
  have hzero : atGeneric U.expMap 0 ≫ p.left = Spec.map b ≫ x₀ := by
    rw [atGeneric_eq]
    change (U.expMap 0).left ≫ p.left = _
    rw [map_zero]
    have := h.pullSection_comp (0 : 𝟙_ (Over (Spec (of K))) ⟶ A)
    rwa [map_zero] at this
  have hconst : specMap (constantCoeff (σ := X) (R := ℂ)) ≫ x ≫ p.left = Spec.map b ≫ x₀ := by
    rw [← Category.assoc, hx.constantCoeff_comp]
    simpa using hzero
  exact landsIn_of_constantCoeff (by rw [hconst]; exact h₀')

/-- The Taylor point at the scales `t` is the Taylor point at the scales `1` at `t X`. -/
theorem taylorPoint_eq_rescale_comp {x₁ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx₁ : IsTaylorPoint (fun w ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) x₁)
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) :
    x = specMap (rescale t) ≫ x₁ := by
  refine hx.unique ?_
  have h := hx₁.reparam t
  have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * (t * w))) =
      fun w ↦ atGeneric U.expMap (t * w) := by
    funext w
    rw [one_mul]
  rwa [hfam] at h

omit [Fintype ι] in
/-- **The chart series at the scales `t`** are the chart series at the scales `1` at `t X`. -/
theorem rationalChartSeries_rescale
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x₁ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx₁ : IsTaylorPoint (fun w ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) x₁)
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) (i : ι) :
    rationalChartSeries z p x i = rescale t (rationalChartSeries z p x₁ i) := by
  have hV₁ := landsIn_taylorPoint_comp U 1 h h₀ hx₁ (V := V)
  have h1 := isRegularOn_ofSection (z i) (ofHom (rescale t)) (x₁ ≫ p.left) hV₁
  change ofSection (z i) _ (specMap (rescale t) ≫ x₁ ≫ p.left) =
    rescale t (ofSection (z i) _ (x₁ ≫ p.left)) at h1
  have hC : rescale t (C (algebraMap K ℂ (chartZero z i))) =
      (C (algebraMap K ℂ (chartZero z i)) : MvPowerSeries X ℂ) := by
    classical
    ext n
    rw [coeff_rescale, coeff_C]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  change ofSection (z i) _ (x ≫ p.left) - C (algebraMap K ℂ (chartZero z i)) =
    rescale t (ofSection (z i) _ (x₁ ≫ p.left) - C (algebraMap K ℂ (chartZero z i)))
  rw [map_sub, hC, taylorPoint_eq_rescale_comp U t hx₁ hx, Category.assoc, h1]

omit [Fintype ι] in
/-- The linear terms of the chart series at the scales `t`. -/
theorem coeff_single_rationalChartSeries
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x₁ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx₁ : IsTaylorPoint (fun w ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) x₁)
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) (i : ι) (s : X) :
    coeff (Finsupp.single s 1) (rationalChartSeries z p x i) =
      t s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i) := by
  classical
  rw [rationalChartSeries_rescale U t h h₀ hx₁ hx, coeff_rescale]
  have hprod : ((Finsupp.single s 1 : X →₀ ℕ).prod fun s m ↦ t s ^ m) = t s := by
    rw [Finsupp.prod_single_index (by simp)]
    exact pow_one _
  rw [hprod]

/-! ### The differential of the chart along the exponential -/

omit [Fintype ι] in
/-- The zero point of the complex fibre, pushed to `A`, lands in every open that contains the zero
section. -/
lemma landsIn_exp_zero_comp
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V) :
    LandsIn (atGeneric U.expMap 0 ≫ p.left) V := by
  have hzero : atGeneric U.expMap 0 ≫ p.left =
      Spec.map (ofHom (algebraMap K ℂ)) ≫ (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left := by
    rw [atGeneric_eq]
    change (U.expMap 0).left ≫ p.left = _
    rw [map_zero]
    have := h.pullSection_comp (0 : 𝟙_ (Over (Spec (of K))) ⟶ A)
    rwa [map_zero] at this
  rw [hzero]
  exact h₀.comp _

open TrivSqZeroExt in
omit [Fintype ι] in
/-- **The differential of an étale chart along the exponential is injective.** If the derivatives
at `0` of all the chart coordinates along the exponential vanish in the direction `v`, then
`v = 0`: the jet of the exponential in the direction `v` and the constant jet have the same
coordinates, so they are equal, and the exponential is an immersion. -/
theorem eq_zero_of_fderiv_chart_eq_zero
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V) (v : X → ℂ)
    (hv : ∀ i, fderiv ℂ (fun w ↦ ofSection (z i) (of ℂ) (atGeneric U.expMap w ≫ p.left)) 0 v =
      0) : v = 0 := by
  obtain ⟨h_hol, h_imm⟩ := U.isHolomorphicImmersionAt_of_isPullback h.isPullback 0
  refine h_imm v ?_
  let φ : (X → ℂ) → (Spec (of ℂ) ⟶ A.left) := fun w ↦ atGeneric U.expMap w ≫ p.left
  let b : Spec (of ℂ) ⟶ Spec (of K) := specMap (algebraMap K ℂ)
  have hbase (w : X → ℂ) : φ w ≫ A.hom = b := by
    change ((U.expMap w).left ≫ p.left) ≫ A.hom = b
    rw [Category.assoc, Over.w p]
    change (U.expMap w).left ≫ A'.hom ≫ b = b
    rw [← Category.assoc, Over.w (U.expMap w)]
    exact Category.id_comp _
  have hφ0 : LandsIn (φ 0) V := landsIn_exp_zero_comp U h h₀
  obtain ⟨τ, hτ⟩ := h_hol.exists_isJet (M := ℂ) (LinearMap.applyₗ v)
  let cst : Spec (of (TrivSqZeroExt ℂ ℂ)) ⟶ Spec (of ℂ) :=
    specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))
  let ψ : of (TrivSqZeroExt ℂ ℂ) ⟶ of ℂ := ofHom (fstHom ℂ ℂ ℂ).toRingHom
  have hτb : τ ≫ A.hom = cst ≫ b := hτ.comp_base_eq hbase
  have hψc : Spec.map ψ ≫ cst = 𝟙 _ := by
    change Spec.map ψ ≫ Spec.map (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) = _
    rw [← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
    simp [ψ]
  have hx : φ 0 ≫ A.hom = Spec.map ψ ≫ cst ≫ b := by
    rw [← Category.assoc, hψc, Category.id_comp, hbase]
  obtain ⟨y, -, huniq⟩ := hz (ψ := ψ) (t := cst ≫ b) (φ 0)
    (fun i ↦ inl (ofSection (z i) (of ℂ) (φ 0))) hφ0 hx (by funext i; simp [ψ])
  have h1 := huniq (Over.homMk τ hτb) ⟨hτ.fst_comp, funext fun i ↦ by
    change ofSection (z i) _ τ = _
    rw [hτ.ofSection_eq hφ0 (z i)]
    change inl _ + inr (fderiv ℂ (fun w ↦ ofSection (z i) (of ℂ) (φ w)) 0 v) = _
    rw [hv i, inr_zero, add_zero]⟩
  have h2 := huniq (Over.homMk (cst ≫ φ 0) (by
      change (cst ≫ φ 0) ≫ A.hom = cst ≫ b
      rw [Category.assoc, hbase])) ⟨by
        change Spec.map ψ ≫ cst ≫ φ 0 = φ 0
        rw [← Category.assoc, hψc, Category.id_comp], funext fun i ↦ by
    have h3 := isRegularOn_ofSection (z i) (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) (φ 0) hφ0
    exact h3.trans (by simp [algebraMap_eq_inl])⟩
  have hτeq : τ = cst ≫ φ 0 := congrArg CommaMorphism.left (h1.trans h2.symm)
  change IsJet φ 0 (LinearMap.applyₗ v) (cst ≫ φ 0)
  rw [← hτeq]
  exact hτ

omit [Fintype ι] in
/-- The derivative of a function regular near the zero section along a line of the exponential
is the value of its differential at `0` on the direction of the line. -/
lemma deriv_ofSection_exp_smul
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V) (s : Γ(A.left, V)) (v : X → ℂ) :
    deriv (fun c : ℂ ↦ ofSection s (of ℂ) (atGeneric U.expMap (c • v) ≫ p.left)) 0 =
      fderiv ℂ (fun w ↦ ofSection s (of ℂ) (atGeneric U.expMap w ≫ p.left)) 0 v := by
  have hφ0 : LandsIn (atGeneric U.expMap 0 ≫ p.left) V := landsIn_exp_zero_comp U h h₀
  let g : (X → ℂ) → ℂ := fun w ↦ ofSection s (of ℂ) (atGeneric U.expMap w ≫ p.left)
  have hg : DifferentiableAt ℂ g 0 :=
    (((U.immersive 0).1.comp_hom p.left) (isRegularOn_ofSection s) hφ0).2.differentiableAt
  have hlin : HasDerivAt (fun c : ℂ ↦ c • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have hd : HasDerivAt (fun c : ℂ ↦ g (c • v)) (fderiv ℂ g 0 v) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hlin (zero_smul ℂ v).symm
  exact hd.deriv

/-- The linear term of the restriction of a series without constant term to a line. -/
lemma coeff_one_alongLine (v : X → ℂ) (F : MvPowerSeries X ℂ) (hF : constantCoeff F = 0) :
    PowerSeries.coeff 1 (alongLine v F) = ∑ s, v s * coeff (Finsupp.single s 1) F := by
  rw [alongLine_eq_subst]
  have h := coeff_single_subst (K := ℂ) (S := ℂ) (c := fun i ↦ linearSeries fun _ : Unit ↦ v i)
    (fun i ↦ constantCoeff_linearSeries _) F hF ()
  change MvPowerSeries.coeff (Finsupp.single () 1) _ = _
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [linearSeries, MvPowerSeries.coeff_X, mul_comm]

omit [Fintype ι] in
/-- **The linear terms of the chart series are the differential of the chart along the
exponential.** -/
theorem sum_mul_coeff_single_rationalChartSeries
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x₁ : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx₁ : IsTaylorPoint (fun w ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) x₁) (i : ι)
    (v : X → ℂ) :
    ∑ s, v s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i) =
      fderiv ℂ (fun w ↦ ofSection (z i) (of ℂ) (atGeneric U.expMap w ≫ p.left)) 0 v := by
  rw [← coeff_one_alongLine v _ (constantCoeff_rationalChartSeries U 1 h h₀ hx₁ i)]
  have hx := hx₁
  have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) =
      fun w ↦ atGeneric U.expMap w := funext fun w ↦ by rw [one_mul]
  rw [hfam] at hx
  have hφ0 : LandsIn (atGeneric U.expMap 0 ≫ p.left) V := landsIn_exp_zero_comp U h h₀
  obtain ⟨-, hline⟩ := hx.comp_hom p.left hφ0
  have h1 := hline (ofSection (z i)) (isRegularOn_ofSection (z i)) v
  change PowerSeries.coeff 1 (alongLine v (ofSection (z i) _ (x₁ ≫ p.left) -
    C (algebraMap K ℂ (chartZero z i)))) = _
  have hC1 : PowerSeries.coeff 1 (PowerSeries.C (algebraMap K ℂ (chartZero z i))) = 0 := by
    simp
  rw [map_sub, alongLine_C, h1, map_sub, hC1, sub_zero,
    coeff_taylorAtZero, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
  exact deriv_ofSection_exp_smul U h h₀ (z i) v

omit [Fintype ι] in
/-- **The linear terms of the chart series at the scales `t`** are the derivatives of the chart
coordinates along the exponential in the scaled coordinate directions. -/
theorem coeff_single_rationalChartSeries_eq_fderiv [DecidableEq X]
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x) (i : ι) (s : X) :
    coeff (Finsupp.single s 1) (rationalChartSeries z p x i) =
      fderiv ℂ (fun w ↦ ofSection (z i) (of ℂ) (atGeneric U.expMap w ≫ p.left)) 0
        (Pi.single s (t s)) := by
  have hhol : HolomorphicAt (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) 0 := by
    have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) =
        fun w ↦ atGeneric U.expMap w := funext fun w ↦ by rw [one_mul]
    rw [hfam]
    exact (U.immersive 0).1
  obtain ⟨x₁, hx₁⟩ := exists_isTaylorPoint _ hhol
  rw [← sum_mul_coeff_single_rationalChartSeries U h h₀ hx₁ i,
    coeff_single_rationalChartSeries U t h h₀ hx₁ hx,
    Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [Pi.single_eq_of_ne hs'])
      (fun hs ↦ absurd (Finset.mem_univ s) hs), Pi.single_eq_same]

/-- **The linear terms of the chart series form an invertible matrix**, for a chart with as many
coordinates as the space of the uniformisation: their columns span and are independent, and
their rows are independent. -/
theorem linear_rationalChartSeries_invertible
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    (hcard : Fintype.card ι = Fintype.card X)
    {x₁ : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx₁ : IsTaylorPoint (fun w ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) x₁) :
    (∀ w : ι → ℂ, ∃ μ : X → ℂ, ∀ i, w i =
      ∑ s, μ s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i)) ∧
    (∀ μ : X → ℂ,
      (∀ i, ∑ s, μ s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i) = 0) → μ = 0) ∧
    ∀ a : ι → ℂ,
      (∀ s, ∑ k, a k * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k) = 0) → a = 0 := by
  classical
  let J : ι → X → ℂ := fun i s ↦ coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i)
  let D : (X → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun μ i ↦ ∑ s, μ s * J i s
      map_add' := by
        intro a b
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        funext i
        simp [Finset.mul_sum, mul_assoc] }
  have hD (μ : X → ℂ) (i : ι) : D μ i = ∑ s, μ s * J i s := rfl
  have hDinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro μ hμ
    refine eq_zero_of_fderiv_chart_eq_zero U h hz h₀ μ fun i ↦ ?_
    rw [← sum_mul_coeff_single_rationalChartSeries U h h₀ hx₁ i μ]
    exact congrFun hμ i
  have hfin : Module.finrank ℂ (X → ℂ) = Module.finrank ℂ (ι → ℂ) := by simp [hcard]
  have hDsurj : Function.Surjective D :=
    (LinearMap.linearEquivOfInjective D hDinj hfin).surjective
  refine ⟨fun w ↦ ?_, fun μ hμ ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨μ, hμ⟩ := hDsurj w
    exact ⟨μ, fun i ↦ (congrFun hμ i).symm⟩
  · exact hDinj ((funext hμ : D μ = 0).trans (map_zero D).symm)
  · funext k
    obtain ⟨μ, hμ⟩ := hDsurj (Pi.single k 1)
    have h1 : a k = ∑ j, a j * (Pi.single k (1 : ℂ) : ι → ℂ) j := by simp [Pi.single_apply]
    rw [h1, ← hμ]
    simp only [hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs : ∑ j, a j * J j s = 0 := ha s
    calc ∑ j, a j * (μ s * J j s) = μ s * ∑ j, a j * J j s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hs, mul_zero]

variable {𝒜 : Type*}

/-- **Scales for which the chart is rational.** Let `J` be the linear terms of the chart series at
the scales `1`. If the columns of `J` span, are linearly independent, and are common eigenvectors
of matrices `M a` over `K` with eigenvalues `χ a s` in `K` that separate the columns, then there
are non-zero scales `t` such that the chart series of every Taylor point of `w ↦ exp (t * w)` have
all their coefficients in `K`, and their linear terms are linearly independent over `K`. -/
theorem exists_scale_rationalChartSeries [Countable K]
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    {x₁ : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx₁ : IsTaylorPoint (fun w ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) x₁)
    (hspan : ∀ w : ι → ℂ, ∃ μ : X → ℂ, ∀ i, w i =
      ∑ s, μ s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i))
    (hindep : ∀ μ : X → ℂ,
      (∀ i, ∑ s, μ s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i) = 0) → μ = 0)
    (hrows : ∀ a : ι → ℂ,
      (∀ s, ∑ k, a k * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k) = 0) → a = 0)
    (M : 𝒜 → ι → ι → K) (χ : 𝒜 → X → K)
    (hev : ∀ a i s, ∑ k, algebraMap K ℂ (M a i k) *
        coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k) =
      algebraMap K ℂ (χ a s) * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i))
    (hsep : ∀ s s', s ≠ s' → ∃ a, χ a s ≠ χ a s') :
    ∃ t : X → ℂ, (∀ s, t s ≠ 0) ∧
      ∀ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left,
        IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
        (∀ i e, coeff e (rationalChartSeries z p x i) ∈ (algebraMap K ℂ).range) ∧
        ∀ a : ι → K, (∀ s : X, ∑ k, algebraMap K ℂ (a k) *
          coeff (Finsupp.single s 1) (rationalChartSeries z p x k) = 0) → a = 0 := by
  obtain ⟨t, ht, hK⟩ := exists_scale_rational_frame
    (fun i s ↦ coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i)) hspan hindep M χ hev hsep
  refine ⟨t, ht, fun x hx ↦ ?_⟩
  have hlinear (i : ι) (s : X) := coeff_single_rationalChartSeries U t h h₀ hx₁ hx (z := z) i s
  have hJ : ∀ a : ι → K, (∀ s : X, ∑ k, algebraMap K ℂ (a k) *
      coeff (Finsupp.single s 1) (rationalChartSeries z p x k) = 0) → a = 0 := by
    intro a ha
    have h1 := hrows (fun k ↦ algebraMap K ℂ (a k)) fun s ↦ by
      have h2 := ha s
      simp only [hlinear] at h2
      have h3 : ∑ k, algebraMap K ℂ (a k) *
          (t s * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k)) =
          t s * ∑ k, algebraMap K ℂ (a k) *
            coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h3] at h2
      exact (mul_eq_zero.1 h2).resolve_left (ht s)
    funext k
    exact (algebraMap K ℂ).injective ((congrFun h1 k).trans (map_zero _).symm)
  refine ⟨fun i e ↦ coeff_rationalChartSeries_mem_range U t h hV hz h₀ hx (fun i s ↦ ?_) hJ i e, hJ⟩
  rw [hlinear]
  exact hK i s

/-- **Scales for which the chart is rational, for a chart of the right dimension.** If the chart
has as many coordinates as the space of the uniformisation, the linear terms `J` of the chart
series at the scales `1` form an invertible matrix (`eq_zero_of_fderiv_chart_eq_zero`). So if
the columns of `J` are common eigenvectors of matrices over `K` with eigenvalues in `K` that
separate the columns, there are non-zero scales for which the chart series have all their
coefficients in `K`, with `K`-independent linear terms. -/
theorem exists_scale_rationalChartSeries_of_card [Countable K]
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    (hcard : Fintype.card ι = Fintype.card X)
    {x₁ : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left}
    (hx₁ : IsTaylorPoint (fun w ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) x₁)
    (M : 𝒜 → ι → ι → K) (χ : 𝒜 → X → K)
    (hev : ∀ a i s, ∑ k, algebraMap K ℂ (M a i k) *
        coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ k) =
      algebraMap K ℂ (χ a s) * coeff (Finsupp.single s 1) (rationalChartSeries z p x₁ i))
    (hsep : ∀ s s', s ≠ s' → ∃ a, χ a s ≠ χ a s') :
    ∃ t : X → ℂ, (∀ s, t s ≠ 0) ∧
      ∀ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left,
        IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
        (∀ i e, coeff e (rationalChartSeries z p x i) ∈ (algebraMap K ℂ).range) ∧
        ∀ a : ι → K, (∀ s : X, ∑ k, algebraMap K ℂ (a k) *
          coeff (Finsupp.single s 1) (rationalChartSeries z p x k) = 0) → a = 0 := by
  obtain ⟨hspan, hindep, hrows⟩ := linear_rationalChartSeries_invertible U h hz h₀ hcard hx₁
  exact exists_scale_rationalChartSeries U h hV hz h₀ hx₁ hspan hindep hrows M χ hev hsep

/-- **A rational chart of the exponential from complex multiplications.** Let `A` be a
commutative group scheme over a countable field `K ⊆ ℂ` with étale coordinates `z` at the zero
section, as many as the dimension of the uniformisation `U` of its complex fibre `A'`. Let
`r a` be endomorphisms of `A` fixing the zero section, lying under endomorphisms `r' a` of `A'`
that act on the Lie coordinates by multipliers `χ a s` in `K`, and suppose that these multipliers
separate the coordinates. Then there are non-zero scales `t` such that the coordinates `z` along
`w ↦ exp (t * w)` are power series over `K` without constant term, with linearly independent
linear terms. -/
theorem exists_scale_map_eq_rationalChartSeries [Countable K]
    (h : IsGroupBaseChange (R := ℤ) (specMap (algebraMap K ℂ)) p)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of K))) ⟶ A).left V)
    (hcard : Fintype.card ι = Fintype.card X)
    (χ : 𝒜 → X → K) (r : 𝒜 → (A ⟶ A)) (r' : 𝒜 → (A' ⟶ A'))
    (hr : ∀ a (v : X → ℂ),
      U.expMap ((fun s ↦ algebraMap K ℂ (χ a s)) * v) = U.expMap v ≫ r' a)
    (hrr : ∀ a, (r' a).left ≫ p.left = p.left ≫ (r a).left)
    (hr0 : ∀ a, (0 : 𝟙_ (Over (Spec (of K))) ⟶ A) ≫ r a = 0)
    (hsep : ∀ s s', s ≠ s' → ∃ a, χ a s ≠ χ a s') :
    ∃ t : X → ℂ, (∀ s, t s ≠ 0) ∧
      ∀ x : Spec (of (MvPowerSeries X ℂ)) ⟶ A'.left,
        IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
        ∃ T : ι → MvPowerSeries X K,
          (∀ i, (T i).map (algebraMap K ℂ) = rationalChartSeries z p x i) ∧
          (∀ i, constantCoeff (T i) = 0) ∧
          ∀ a : ι → K, (∀ s : X, ∑ k, a k * coeff (Finsupp.single s 1) (T k) = 0) → a = 0 := by
  have hhol : HolomorphicAt (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) 0 := by
    have hfam : (fun w : X → ℂ ↦ atGeneric U.expMap ((1 : X → ℂ) * w)) =
        fun w ↦ atGeneric U.expMap w := funext fun w ↦ by rw [one_mul]
    rw [hfam]
    exact (U.immersive 0).1
  obtain ⟨x₁, hx₁⟩ := exists_isTaylorPoint _ hhol
  choose M hM using fun a ↦ exists_matrix_linear_rationalChartSeries U 1 h hV hz h₀ hx₁
    (fun s ↦ algebraMap K ℂ (χ a s)) (r a) (r' a) (hr a) (hrr a) (hr0 a)
  obtain ⟨t, ht, hall⟩ := exists_scale_rationalChartSeries_of_card U h hV hz h₀ hcard hx₁ M χ
    (fun a i s ↦ hM a i s) hsep
  refine ⟨t, ht, fun x hx ↦ ?_⟩
  obtain ⟨hK, hJ⟩ := hall x hx
  obtain ⟨T, hT, hT0⟩ := exists_map_eq_rationalChartSeries U t h hV hz h₀ hx
    (fun i s ↦ hK i _) hJ
  refine ⟨T, hT, hT0, fun a ha ↦ hJ a fun s ↦ ?_⟩
  have h1 := congrArg (algebraMap K ℂ) (ha s)
  rw [map_sum, map_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← hT k, coeff_map]

end New.MarkedFrame

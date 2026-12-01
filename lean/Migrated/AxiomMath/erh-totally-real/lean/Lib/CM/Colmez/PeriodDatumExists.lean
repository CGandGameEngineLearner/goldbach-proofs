import Lib.CM.Colmez.PeriodChartChange

/-!
# Existence of period data from a uniformising family (the existence half of the Faltings height)

Let `A` be a commutative group scheme over `Spec 𝓞 K`, `z` a chart at the origin of its generic
fibre, `σ : K →+* ℂ`. A *period datum* (`New.Arakelov.IsPeriodDatum`, erh-14) is a matrix `P` and a
real `κ` attached to a uniformising family of the complex fibre. This file proves that such a
family has one:

* `exists_fundamentalDomain`: a lattice of full rank in `ℂ^ι` has a fundamental domain of finite
  non-zero volume (Mathlib's `ZSpan.fundamentalDomain` of a basis);
* `exists_pow_eq_pi_pow_div_volume`: there is `κ > 0` with `κ ^ #ι = π ^ #ι / vol D`, also when
  `ι` is empty (then `vol D = 1`);
* `chartDeriv_injective`: the derivative `w ↦ (d(z_i ∘ e)_0 w)_i` of the chart coordinates along
  a family that is a holomorphic immersion at `0` is injective;
* `exists_isPeriodDatum`: a uniformising family (additive, surjective, kernel a lattice of full
  rank, holomorphic, immersive at `0`, universal) has a period datum `(P, κ)` with `det P ≠ 0`,
  `κ > 0`. These are the fields of `New.Uniformisation` read on the points over the complex
  base;
* `exists_isFaltingsHeight`: with such a family at every embedding of `K`, some real number is
  the Faltings height of `A` computed in the chart `z` (`IsFaltingsHeight`).

Not proved here: that the complex fibres of a given abelian scheme have such families (the
complex uniformisation, T7), nor the passage from a `New.Uniformisation` of the fibre over `ℂ` to a
family of points over the complex base with the last two properties.
-/

noncomputable section

namespace New.Arakelov

open MeasureTheory

variable {ι : Type} [Fintype ι]

/-- **A lattice of full rank in `ℂ^ι` has a fundamental domain of finite non-zero volume.** -/
lemma exists_fundamentalDomain (Λ : Submodule ℤ (ι → ℂ)) [IsFullRankLattice Λ] :
    ∃ D : Set (ι → ℂ), IsAddFundamentalDomain Λ.toAddSubgroup D volume ∧
      0 < (volume D).toReal := by
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let b := Module.Free.chooseBasis ℤ Λ
  refine ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ),
    ZLattice.isAddFundamentalDomain b volume, ENNReal.toReal_pos ?_ ?_⟩
  · exact ZSpan.measure_fundamentalDomain_ne_zero (b.ofZLatticeBasis ℝ Λ)
  · exact (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ Λ)).measure_lt_top.ne

/-- In dimension zero a fundamental domain has volume one. -/
lemma volume_eq_one_of_isEmpty [IsEmpty ι] {Λ : Submodule ℤ (ι → ℂ)} {D : Set (ι → ℂ)}
    (hD : IsAddFundamentalDomain Λ.toAddSubgroup D volume) : volume D = 1 := by
  have h_univ : (volume : Measure (ι → ℂ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_of_empty]
    simp
  have h_ne : volume D ≠ 0 := by
    apply hD.measure_ne_zero
    intro h
    rw [h] at h_univ
    simp at h_univ
  have hD_ne : D.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, measure_empty] at h_ne
    exact h_ne rfl
  obtain ⟨x, hx⟩ := hD_ne
  have hD_univ : D = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    rwa [Subsingleton.elim y x]
  rw [hD_univ, h_univ]

/-- **The constant `κ`**: `κ > 0` with `κ ^ #ι = π ^ #ι / vol D`, for a fundamental domain `D` of
finite non-zero volume. -/
lemma exists_pow_eq_pi_pow_div_volume {Λ : Submodule ℤ (ι → ℂ)} {D : Set (ι → ℂ)}
    (hD : IsAddFundamentalDomain Λ.toAddSubgroup D volume) (h_pos : 0 < (volume D).toReal) :
    ∃ κ : ℝ, 0 < κ ∧
      κ ^ Fintype.card ι = Real.pi ^ Fintype.card ι / (volume D).toReal := by
  have hx : 0 < Real.pi ^ Fintype.card ι / (volume D).toReal :=
    div_pos (pow_pos Real.pi_pos _) h_pos
  by_cases h_card : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h_card
    refine ⟨1, one_pos, ?_⟩
    rw [h_card, pow_zero, pow_zero, volume_eq_one_of_isEmpty hD, ENNReal.toReal_one, div_one]
  · refine ⟨(Real.pi ^ Fintype.card ι / (volume D).toReal) ^ ((Fintype.card ι : ℝ)⁻¹),
      Real.rpow_pos_of_pos hx _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 h_card), Real.rpow_one]

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {m : O → Matrix ι ι (of K)}

omit [Fintype ι] in
/-- The origin over the dual numbers `ℂ[ε]` is the constant point at the origin over `ℂ`. -/
lemma zero_left_eq_specMap_comp (σ : K →+* ℂ)
    {t : Spec (of (TrivSqZeroExt ℂ ℂ)) ⟶ Spec (of (𝓞 K))}
    (ht : Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) ≫ genericBase K = t) :
    (0 : Over.mk t ⟶ A).left = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫
      (0 : Over.mk (complexBase σ) ⟶ A).left := by
  have hb : t = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ := by
    rw [← ht, Spec.map_comp, Category.assoc, specMap_comp_genericBase]
  subst hb
  exact congrArg CommaMorphism.left
    (comp_zero (Over.homMk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) :
      Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ) ⟶
        Over.mk (complexBase σ))).symm

/-- The derivative at `0` of the chart coordinates along a family `e`, as a linear map
`w ↦ (d(z_i ∘ e)_0 w)_i`. -/
def chartDeriv (z : ι → Γ(A.left, V)) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i ↦
    (fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 : (ι → ℂ) →L[ℂ] ℂ)

omit [Fintype ι] [NumberField K] in
lemma chartDeriv_apply (z : ι → Γ(A.left, V)) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)) (w : ι → ℂ) (i : ι) :
    chartDeriv z σ e w i = fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w :=
  rfl

/-- **The derivative of the chart coordinates along an immersive family is injective.** If all
the derivatives `d(z_i ∘ e)_0 w` vanish, the jet of `e` at `0` along `w` is the zero tangent
vector (it has coordinates `0` in the chart), so `e` is constant to first order along `w`, and
`w = 0`. -/
theorem chartDeriv_injective (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0) :
    Function.Injective (chartDeriv z σ e) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  apply h_imm.2 w
  obtain ⟨t, ht, y, h_jet, hy, h_coords⟩ := exists_tangent_of_jet (O := O) σ e h_imm.1 w
  -- the jet is the zero tangent vector
  have h_zero_inf : IsInfinitesimal (dualFst ℂ) (0 : Over.mk t ⟶ A) := comp_zero _
  have hy0 : y = 0 :=
    (existsUnique_tangent hz ht (0 : ι → ℂ)).unique
      ⟨hy, fun i ↦ (h_coords z hz i).trans (congrFun hw i)⟩
      ⟨h_zero_inf, fun i ↦ by rw [tangentCoords_zero]; rfl⟩
  -- hence the constant point is the jet
  have h_const : specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (e 0).left = y.left := by
    rw [map_zero, hy0, zero_left_eq_specMap_comp σ ht]
  change IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ w)
    (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (e 0).left)
  rw [h_const]
  exact h_jet

variable [DecidableEq ι]

/-- **Existence of a period datum.** Let `z` be a chart at the origin of the generic fibre of `A`
and `e : ℂ^ι → A_σ(ℂ)` a uniformising family of the complex fibre at `σ`: additive, surjective,
with kernel a lattice `Λ` of full rank, holomorphic at every point, a holomorphic immersion at
`0`, and universal among additive families holomorphic at `0`. Then `(A, z)` has a period datum
at `σ`: a matrix `P` of non-zero determinant and a real `κ > 0` with `IsPeriodDatum A z σ P κ`. -/
theorem exists_isPeriodDatum (hz : IsLieChart A (genericBase K) V z m) (σ : K →+* ℂ)
    (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)) (Λ : Submodule ℤ (ι → ℂ))
    [IsFullRankLattice Λ] (h_ker : ∀ w, e w = 0 ↔ w ∈ Λ) (h_surj : Function.Surjective e)
    (h_hol : ∀ w, HolomorphicAt (fun v ↦ (e v).left) w)
    (h_imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0)
    (h_univ : ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A)),
      HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : W →L[ℂ] (ι → ℂ), ∀ v, e (F v) = γ v) :
    ∃ (P : Matrix ι ι ℂ) (κ : ℝ), P.det ≠ 0 ∧ 0 < κ ∧ IsPeriodDatum A z σ P κ := by
  obtain ⟨D, hD, hD_pos⟩ := exists_fundamentalDomain Λ
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_pow_eq_pi_pow_div_volume hD hD_pos
  -- the inverse of the derivative
  let J := LinearEquiv.ofInjectiveEndo (chartDeriv z σ e) (chartDeriv_injective (O := O) hz σ e h_imm)
  have hJ (w : ι → ℂ) : chartDeriv z σ e (J.symm w) = w := J.apply_symm_apply w
  refine ⟨LinearMap.toMatrix' (J.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)), κ, ?_, hκ_pos,
    e, Λ, D, h_ker, h_surj, h_hol, hD, hκ, fun w i ↦ ?_, inferInstance, h_univ⟩
  · have h_mul : LinearMap.toMatrix' (J.symm : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) *
        LinearMap.toMatrix' (J : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) = 1 := by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
    exact Matrix.det_ne_zero_of_right_inverse h_mul
  · rw [LinearMap.toMatrix'_mulVec, ← chartDeriv_apply]
    exact congrFun (hJ w) i

/-- **Existence of the Faltings height in a chart.** If the complex fibre of `A` at every
embedding `σ : K →+* ℂ` has a uniformising family by `ℂ^ι` (as in `exists_isPeriodDatum`), then
some real number is the Faltings height of `A` computed in the chart `z`. -/
theorem exists_isFaltingsHeight (hz : IsLieChart A (genericBase K) V z m)
    (h : ∀ σ : K →+* ℂ, ∃ (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
      (Λ : Submodule ℤ (ι → ℂ)) (_ : IsFullRankLattice Λ),
      (∀ w, e w = 0 ↔ w ∈ Λ) ∧ Function.Surjective e ∧
      (∀ w, HolomorphicAt (fun v ↦ (e v).left) w) ∧
      IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 ∧
      ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A)),
        HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : W →L[ℂ] (ι → ℂ), ∀ v, e (F v) = γ v) :
    ∃ x : ℝ, IsFaltingsHeight A z x := by
  have h' (σ : K →+* ℂ) : ∃ (P : Matrix ι ι ℂ) (κ : ℝ),
      P.det ≠ 0 ∧ 0 < κ ∧ IsPeriodDatum A z σ P κ := by
    obtain ⟨e, Λ, hΛ, h1, h2, h3, h4, h5⟩ := h σ
    exact exists_isPeriodDatum (O := O) hz σ e Λ h1 h2 h3 h4 h5
  choose P κ hP hκ hPD using h'
  exact ⟨faltingsHeightInChart A z P hP κ hκ, P, hP, κ, hκ, hPD, rfl⟩

end New.Arakelov

import New.Derivatives.Vacuum.CommutatorKernelConjugate

/-!
# A linear relation between Riemann forms passes to the conjugates

Let `Y₁`, `Y₂` be complex abelian varieties with line bundles `N₁`, `N₂` satisfying the
parallelogram law, and let `D₁`, `D₂` be their conjugates by an automorphism `σ` of `ℂ`. Choose
uniformisations of all four, and let `E_{Y₁}`, `E_{Y₂}`, `E_{D₁}`, `E_{D₂}` be the Riemann forms
of the line bundles and of their conjugates. Let `ρ, ρ' : Y₂ ⟶ Y₁` be two morphisms with conjugates
`ρD, ρD' : D₂ ⟶ D₁`, and let `R, R'`, `RD, RD'` be complex linear lifts of them to the
uniformising spaces. If

`m · E_{Y₂}(a, b) = E_{Y₁}(R a, R' b)` for all `a`, `b`,

then the same relation holds for the conjugates:

`m · E_{D₂}(a, b) = E_{D₁}(RD a, RD' b)` for all `a`, `b`   (`riemannForm_transfer`).

The proof: the difference `G` of the two sides at `D` is a real bilinear form. For periods `l`,
`l'` and `n ≥ 1`, the points `l / n`, `l' / n` are `n`-division points, and they are the conjugates
of division points `a`, `b` of `Y₂`. By `power_riemannPhase_conj`, applied to both abelian
varieties, the phase `exp(2πi · n · G(l / n, l' / n))` is the conjugate of the corresponding phase
at `Y`, which is `1` by hypothesis. So `G(l, l') / n` is an integer for every `n ≥ 1`, hence
`G(l, l') = 0`; and the periods span the uniformising space over the reals
(`bilin_eq_of_division_integral`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

section Phase

variable {V : Type} [FinComplexSpace V]

/-- The Riemann phase of `n • B` is the standard character at `n` times the Riemann form. -/
theorem nsmul_riemannPhase_eq (B : RealComplexForm V) (n : ℕ) (a b : V) :
    (n • B).riemannPhase a b =
      ((Real.fourierChar ((n : ℝ) * B.riemannForm a b) : Circle) : ℂ) := by
  have hform : (n • B).riemannForm a b = (n : ℝ) * B.riemannForm a b := by
    rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul]
  unfold RealComplexForm.riemannPhase
  rw [hform]

/-- The `m`-th power of the Riemann phase of `n • B` is the standard character at `m · n` times
the Riemann form. -/
theorem nsmul_riemannPhase_pow (B : RealComplexForm V) (n m : ℕ) (a b : V) :
    (n • B).riemannPhase a b ^ m =
      ((Real.fourierChar ((m : ℝ) * ((n : ℝ) * B.riemannForm a b)) : Circle) : ℂ) := by
  rw [nsmul_riemannPhase_eq, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]

end Phase

/-- **A relation between bilinear forms that is integral on all division points of a lattice
holds everywhere.** Let `E₂`, `E₁` be real bilinear forms on `W₂`, `W₁`, let `T`, `T'` be linear
maps from `W₂` to `W₁`, and let `L` be a lattice of full rank in `W₂`. If for every `n ≥ 1` and
all `l`, `l'` in `L` the number `n · (m · E₂(l / n, l' / n) − E₁(T (l / n), T' (l' / n)))` is an
integer, then `m · E₂(a, b) = E₁(T a, T' b)` for all `a`, `b`. -/
theorem bilin_eq_of_division_integral {W₂ W₁ : Type} [FinComplexSpace W₂] [FinComplexSpace W₁]
    (E₂ : LinearMap.BilinForm ℝ W₂) (E₁ : LinearMap.BilinForm ℝ W₁) (T T' : W₂ →L[ℂ] W₁)
    (L : Submodule ℤ W₂) [DiscreteTopology L] [IsZLattice ℝ L] (m : ℝ)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ l ∈ L, ∀ l' ∈ L, ∃ k : ℤ,
      m * ((n : ℝ) * E₂ ((n : ℝ)⁻¹ • l) ((n : ℝ)⁻¹ • l')) -
        (n : ℝ) * E₁ (T ((n : ℝ)⁻¹ • l)) (T' ((n : ℝ)⁻¹ • l')) = k) (a b : W₂) :
    m * E₂ a b = E₁ (T a) (T' b) := by
  have hT : ∀ (c : ℝ) (x : W₂), T (c • x) = c • T x := fun c x ↦ T.map_smul_of_tower c x
  have hT' : ∀ (c : ℝ) (x : W₂), T' (c • x) = c • T' x := fun c x ↦ T'.map_smul_of_tower c x
  -- The relation on the lattice.
  have key : ∀ l ∈ L, ∀ l' ∈ L, m * E₂ l l' = E₁ (T l) (T' l') := by
    intro l hl l' hl'
    have hdiv : ∀ n : ℕ, n ≠ 0 →
        ∃ k : ℤ, m * E₂ l l' - E₁ (T l) (T' l') = (n : ℝ) * k := by
      intro n hn
      obtain ⟨k, hk⟩ := h n hn l hl l' hl'
      refine ⟨k, ?_⟩
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [hT, hT'] at hk
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hk
      rw [← hk]
      field_simp
    obtain ⟨k₁, hk₁⟩ := hdiv 1 one_ne_zero
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = k₁.natAbs + 1 := ⟨_, rfl⟩
    obtain ⟨k₂, hk₂⟩ := hdiv N (by omega)
    rw [Nat.cast_one, one_mul] at hk₁
    have hk : k₁ = (N : ℤ) * k₂ := by
      exact_mod_cast hk₁.symm.trans hk₂
    have hk0 : k₁ = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨k₂, hk⟩ (by rw [Int.abs_eq_natAbs]; omega)
    rw [hk0, Int.cast_zero] at hk₁
    exact sub_eq_zero.mp hk₁
  have span_top : ∀ x : W₂, x ∈ Submodule.span ℝ (L : Set W₂) :=
    Submodule.eq_top_iff'.mp IsZLattice.span_top
  -- Extend in the second variable, then in the first.
  have h1 : ∀ l ∈ L, ∀ y ∈ Submodule.span ℝ (L : Set W₂), m * E₂ l y = E₁ (T l) (T' y) := by
    intro l hl y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact key l hl x hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, map_add, mul_add, hx, hy]
    | smul c x _ hx => rw [hT', map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, hx]
  have h2 : ∀ x ∈ Submodule.span ℝ (L : Set W₂), m * E₂ x b = E₁ (T x) (T' b) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h1 x hx b (span_top b)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, mul_add, hx, hy]
    | smul c x _ hx =>
      rw [hT, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_left_comm, hx]
  exact h2 a (span_top a)

/-- **A linear relation between Riemann forms passes to the conjugates.** -/
theorem riemannForm_transfer
    {Y₁ D₁ Y₂ D₂ : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y₁] [IsAbelianScheme Y₂]
    [AddObj D₁] [AddObj D₂] [ModuleObj ℤ Y₁] [ModuleObj ℤ D₁] [ModuleObj ℤ Y₂] [ModuleObj ℤ D₂]
    {I₁ I₂ : Type} {N₁ : LineBundle Y₁.left I₁} {N₂ : LineBundle Y₂.left I₂}
    {V₁ W₁ V₂ W₂ : Type} [FinComplexSpace V₁] [FinComplexSpace W₁] [FinComplexSpace V₂]
    [FinComplexSpace W₂]
    (par₁ : N₁.picClass.ParallelogramLaw) (par₂ : N₂.picClass.ParallelogramLaw) (σ : ℂ ≃+* ℂ)
    {f₁ : (Over.map (specMap σ.toRingHom)).obj D₁ ⟶ Y₁}
    (H₁ : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) f₁)
    {f₂ : (Over.map (specMap σ.toRingHom)).obj D₂ ⟶ Y₂}
    (H₂ : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) f₂)
    (u₁ : Uniformisation Y₁ V₁) (v₁ : Uniformisation D₁ W₁)
    (u₂ : Uniformisation Y₂ V₂) (v₂ : Uniformisation D₂ W₂)
    -- frames of `N₁` at `u₁` and of its conjugate at `v₁`
    (FY₁ : AnalyticPowerFrame N₁ (atGeneric (O := ℂ) u₁.expMap) 1)
    {BY₁ : RealComplexForm V₁} {χY₁ : V₁ → ℂ} (dataY₁ : IsAppellHumbert (L := u₁.lattice) BY₁ χY₁)
    (shiftY₁ : ∀ l ∈ u₁.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₁.expMap z) (N₁.opens i) →
      FY₁.value (z + l) i = χY₁ l * exp (BY₁ l z + BY₁ l l / 2) * FY₁.value z i)
    {ND₁ : LineBundle D₁.left I₁} (hND₁ : ND₁ = N₁.pull f₁.left)
    (FD₁ : AnalyticPowerFrame ND₁ (atGeneric (O := ℂ) v₁.expMap) 1)
    {BD₁ : RealComplexForm W₁} {χD₁ : W₁ → ℂ} (dataD₁ : IsAppellHumbert (L := v₁.lattice) BD₁ χD₁)
    (shiftD₁ : ∀ l ∈ v₁.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) v₁.expMap z) (ND₁.opens i) →
      FD₁.value (z + l) i = χD₁ l * exp (BD₁ l z + BD₁ l l / 2) * FD₁.value z i)
    -- frames of `N₂` at `u₂` and of its conjugate at `v₂`
    (FY₂ : AnalyticPowerFrame N₂ (atGeneric (O := ℂ) u₂.expMap) 1)
    {BY₂ : RealComplexForm V₂} {χY₂ : V₂ → ℂ} (dataY₂ : IsAppellHumbert (L := u₂.lattice) BY₂ χY₂)
    (shiftY₂ : ∀ l ∈ u₂.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u₂.expMap z) (N₂.opens i) →
      FY₂.value (z + l) i = χY₂ l * exp (BY₂ l z + BY₂ l l / 2) * FY₂.value z i)
    {ND₂ : LineBundle D₂.left I₂} (hND₂ : ND₂ = N₂.pull f₂.left)
    (FD₂ : AnalyticPowerFrame ND₂ (atGeneric (O := ℂ) v₂.expMap) 1)
    {BD₂ : RealComplexForm W₂} {χD₂ : W₂ → ℂ} (dataD₂ : IsAppellHumbert (L := v₂.lattice) BD₂ χD₂)
    (shiftD₂ : ∀ l ∈ v₂.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) v₂.expMap z) (ND₂.opens i) →
      FD₂.value (z + l) i = χD₂ l * exp (BD₂ l z + BD₂ l l / 2) * FD₂.value z i)
    -- two morphisms `Y₂ ⟶ Y₁`, their conjugates, and complex linear lifts of all four
    (ρ ρ' : Y₂ ⟶ Y₁) (ρD ρD' : D₂ ⟶ D₁)
    (hρ : ρD.left ≫ f₁.left = f₂.left ≫ ρ.left) (hρ' : ρD'.left ≫ f₁.left = f₂.left ≫ ρ'.left)
    (R R' : V₂ →L[ℂ] V₁) (hR : ∀ a, u₁.expMap (R a) = u₂.expMap a ≫ ρ)
    (hR' : ∀ a, u₁.expMap (R' a) = u₂.expMap a ≫ ρ')
    (RD RD' : W₂ →L[ℂ] W₁) (hRD : ∀ a, v₁.expMap (RD a) = v₂.expMap a ≫ ρD)
    (hRD' : ∀ a, v₁.expMap (RD' a) = v₂.expMap a ≫ ρD')
    (m : ℕ)
    (hY : ∀ a b, (m : ℝ) * BY₂.riemannForm a b = BY₁.riemannForm (R a) (R' b)) :
    ∀ a b, (m : ℝ) * BD₂.riemannForm a b = BD₁.riemannForm (RD a) (RD' b) := by
  have hiso : IsIso (specMap σ.toRingHom) := isIso_specMap_ringEquiv σ
  refine bilin_eq_of_division_integral (L := v₂.lattice) BD₂.riemannForm BD₁.riemannForm RD RD'
    (m : ℝ) ?_
  intro n hn l hl l' hl'
  -- The division points `l / n`, `l' / n` are the conjugates of division points `a`, `b` of `Y₂`.
  have ha'0 := nsmul_expMap_inv_smul v₂ hn hl
  have hb'0 := nsmul_expMap_inv_smul v₂ hn hl'
  obtain ⟨x, hx⟩ := H₂.pullSection_surjective (v₂.expMap ((n : ℝ)⁻¹ • l))
  obtain ⟨a, rfl⟩ := u₂.surjective x
  obtain ⟨y, hy⟩ := H₂.pullSection_surjective (v₂.expMap ((n : ℝ)⁻¹ • l'))
  obtain ⟨b, rfl⟩ := u₂.surjective y
  have hinj := pullSection_injective H₂
  have ha : n • u₂.expMap a = 0 := hinj (by rw [map_nsmul, hx, ha'0, map_zero])
  have hb : n • u₂.expMap b = 0 := hinj (by rw [map_nsmul, hy, hb'0, map_zero])
  -- Their images in `Y₁` are division points, with conjugates the images in `D₁`.
  have tors : ∀ (τ : Y₂ ⟶ Y₁) (T : V₂ →L[ℂ] V₁), (∀ c, u₁.expMap (T c) = u₂.expMap c ≫ τ) →
      ∀ c, n • u₂.expMap c = 0 → n • u₁.expMap (T c) = 0 := by
    intro τ T hT c hc
    rw [← map_nsmul, ← map_nsmul, hT, map_nsmul, hc, ← map_zero u₂.expMap, ← hT, map_zero,
      map_zero]
  have conj : ∀ (τ : Y₂ ⟶ Y₁) (τD : D₂ ⟶ D₁), τD.left ≫ f₁.left = f₂.left ≫ τ.left →
      ∀ (T : V₂ →L[ℂ] V₁) (TD : W₂ →L[ℂ] W₁), (∀ c, u₁.expMap (T c) = u₂.expMap c ≫ τ) →
      (∀ c, v₁.expMap (TD c) = v₂.expMap c ≫ τD) → ∀ (c : V₂) (c' : W₂),
      H₂.pullSection (u₂.expMap c) = v₂.expMap c' →
      v₁.expMap (TD c') = H₁.pullSection (u₁.expMap (T c)) := by
    intro τ τD hτ T TD hT hTD c c' hc
    rw [hTD, hT, pullSection_comp_hom H₂ H₁ τ τD hτ, hc]
  have key₂ := power_riemannPhase_conj par₂ σ.toRingHom H₂ u₂ v₂ FY₂ dataY₂ shiftY₂ hND₂ FD₂
    dataD₂ shiftD₂ ha hb hx.symm hy.symm
  have key₁ := power_riemannPhase_conj par₁ σ.toRingHom H₁ u₁ v₁ FY₁ dataY₁ shiftY₁ hND₁ FD₁
    dataD₁ shiftD₁ (tors ρ R hR a ha) (tors ρ' R' hR' b hb) (conj ρ ρD hρ R RD hR hRD a _ hx)
    (conj ρ' ρD' hρ' R' RD' hR' hRD' b _ hy)
  -- The relation between the phases at `Y` passes to `D`.
  have hpow : (n • BD₂).riemannPhase ((n : ℝ)⁻¹ • l) ((n : ℝ)⁻¹ • l') ^ m =
      (n • BD₁).riemannPhase (RD ((n : ℝ)⁻¹ • l)) (RD' ((n : ℝ)⁻¹ • l')) := by
    rw [key₂, key₁, ← map_pow, nsmul_riemannPhase_pow, nsmul_riemannPhase_eq,
      mul_left_comm (m : ℝ), hY]
  rw [nsmul_riemannPhase_pow, nsmul_riemannPhase_eq, Circle.coe_inj] at hpow
  exact New.fourierChar_eq_one_iff.mp (by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, hpow, mul_inv_cancel])

end ERH.VacuumDescent.CubicalFibreModel

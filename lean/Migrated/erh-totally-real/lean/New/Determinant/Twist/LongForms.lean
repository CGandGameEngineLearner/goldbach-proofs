import New.Congruences.FitTwistsExist
import New.Determinant.AuxiliaryForms.SpanningForms
import New.OneLift.LiftVolumeHeight
import New.Reduction.IntegralTargetForms
import New.UpperBound.Size.ArchimedeanSize

/-!
# Theorem C: integral forms are long

The main result `New.Data.integral_forms_long` bounds from below the covolume plus twice the index
of a family of target forms that spans almost all of the target. The target forms are a twisted
lattice, and the bound follows from `New.TwistedLattice.covolume_add_index_nonneg_of_covolumeLe`
with four inputs:
auxiliary forms that complete a family to a basis, a family of twists `ξ_ι`, the injectivity of the
lifts `Θ_ξ`, and the height of `Z(1) / Z(ξ_ι)`. The determinant colength budget
`New.Data.determinant_colength_budget_le` (PR `#1258` §§1, 5, 6 eq. (10)) bounds the doubled
exceptional-cycle (`4 f a / p + 1 / m`, `p < x₁`) and terminal-level (`m f b`, `p = N`) index
contribution by `7560 d f a log² b ≤ d · errorUnit` (and `1512 B₁ d f a log² b` for arbitrary
translate budget `B₁ ≥ 0`, giving `1512` at `B₁ = 1` from `enough_forms`), and
`New.Data.integral_forms_long_of_sourceColength` absorbs it directly into the determinant lower
bound.

In comments, `d` is the dimension `D.targetDim` of the target `D.targetForms`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.liftDeterminant ξ j` is `Z_j(ξ ^ j)`,
  the same determinant for the `j`-th single lift.
* `HeightLe c y`: the family `y` of complex numbers, one for each pair `ι` of a prime `l` and an
  isomorphism `ℂ ≃ ℚ̄_l` (`PrimePadicIso`), has height at most `c`.
* `D.HasSmallRatios θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and inverse ratios of Hecke values of height at most `x₁`.
-/

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}

/-! ### Auxiliary forms -/

variable (D) in
/-- A target form `y` is auxiliary for the scalars `γ ϑ` and all-extension profile `(F, a)` if its
lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift
`D.Θ 1 y` has squared norm at most `exp (a (σ|_F))`. -/
structure IsAuxiliaryForm (F : IntermediateField ℚ ℂ) [NumberField F] (a : (F →ₐ[ℚ] ℂ) → ℝ)
    (γ : D.MFoldTwist → ℂ) (y : D.targetForms) : Prop where
  /-- The form `γ ϑ • Θ_ϑ y` is integral at `ι : ℂ ≃ ℚ̄_l` whenever the norm `ϑ.normQ` of the
  modulus of `ϑ` is prime to `l = ι.1`. -/
  smul_lift_mem_integralForms (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ y ∈ integralForms ι.place
  /-- The conjugate of `Θ₁ y` by each automorphism `σ` of `ℂ` has squared norm at most
  `exp (a (σ|_F))`. -/
  normSqAt_lift_le (σ : ℂ ≃+* ℂ) :
    (D.Θ 1 y).normSqAt σ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)

variable (D) in
/-- **Per-place auxiliary forms (arbitrary nonzero `{s₀ : D.Φ → ℂ}` and clearing integer `{a : ℕ}`,
`native-last-path-join.md` §§3–5, `single-lift-bound-closure.md` §§2–5):** for ANY nonzero per-place
profile `s₀ : D.Φ → ℂ` whose last-path edge kernels are cleared by `a` with
`M * (a ^ m * a ^ m) ∣ M * (D.liftDenominator ^ m * D.liftDenominator ^ m)`, consumes
`ERH.HasConjugateDatum P D.towerExp s₀` directly with unchanged mean bound
`avgOverComplexEmbs F a ≤ 2 * D.x₁ ^ 2 * D.b ^ 2`. -/
theorem exists_span_isAuxiliaryForm_eq_top_of_raises {s₀ : D.Φ → ℂ} {a : ℕ}
    (hs₀ : ∀ τ : D.Φ, s₀ τ ≠ 0)
    (h_edge : ∀ {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.normQ →
      ∀ (S : EdgeTuple ϑ) (z : Bool) {j : ℕ}, j < D.m →
        (a : ℂ) • lastPathEdgeDatum S z j ∈ (lastPathKernel ϑ z j s₀).raises 1 1 1)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp s₀)
    (hclear : ∀ M : ℕ, M * (a ^ D.m * a ^ D.m) ∣
      M * (D.liftDenominator ^ D.m * D.liftDenominator ^ D.m) := by exact fun _ ↦ dvd_rfl) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (a_aux : (F →ₐ[ℚ] ℂ) → ℝ)
      (e : ℤ) (γ : D.MFoldTwist → ℂ),
      avgOverComplexEmbs F a_aux ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 ∧
      (∀ ϑ : D.MFoldTwist, γ ϑ ≠ 0) ∧
      γ 1 = 1 ∧
      (∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) ∧
      span ℂ {y : D.targetForms | D.IsAuxiliaryForm F a_aux γ y} = ⊤ := by
  obtain ⟨F_emb, hF_emb, a_short, scalar, ha_short, h_modulus, h_span⟩ :=
    D.exists_span_short_lifts_eq_top_of_raises hs₀ h_edge h_vac h_conj hclear
  set F : D.MFoldTwist → ℝ := ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j
  have hF (ϑ : D.MFoldTwist) :
      F ϑ = ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
    simp only [F, Finset.prod_apply]
  have hF_one : F 1 = 1 := by
    rw [hF]
    exact prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).apply_one
  have hF_nonneg (ϑ : D.MFoldTwist) : 0 ≤ F ϑ := by
    rw [hF]
    exact prod_nonneg fun i hi ↦ prod_nonneg fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).nonneg ϑ
  obtain ⟨e, he⟩ : ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      ‖(scalar ϑ / scalar 1 : ℂ)‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * F ϑ :=
    h_modulus.exists_norm_div_eq hF_one hF_nonneg (scalar 1).ne_zero
  have hγ_norm (ϑ : D.MFoldTwist) : ‖(scalar ϑ / scalar 1 : ℂ)‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
    rw [he, hF]
  let a_aux (emb : F_emb →ₐ[ℚ] ℂ) : ℝ := D.x ^ 99 + a_short emb
  have h_exponent_le : D.x ^ 99 + D.x ^ 202 * D.b ^ 2 ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 :=
    D.le_of_hasLogBound
  have ha_mean : avgOverComplexEmbs F_emb a_aux ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 := by
    have h_eq : a_aux = (fun _ ↦ D.x ^ 99) + a_short := rfl
    have h_avg : avgOverComplexEmbs F_emb a_aux = D.x ^ 99 + avgOverComplexEmbs F_emb a_short := by
      rw [h_eq, avgOverComplexEmbs_add, avgOverComplexEmbs_const]
    linarith
  refine ⟨F_emb, hF_emb, a_aux, e, fun ϑ ↦ scalar ϑ / scalar 1, ha_mean,
    fun ϑ ↦ div_ne_zero (scalar ϑ).ne_zero (scalar 1).ne_zero, div_self (scalar 1).ne_zero,
    hγ_norm, ?_⟩
  have h_onto : Submodule.map (D.goodProjTranslate 1) ⊤ = ⊤ := by
    simp [range_smul, NeZero.ne, End.one_eq_id]
  rw [← h_span, ← span_image] at h_onto
  refine eq_top_mono (span_mono ?_) h_onto
  rintro _ ⟨ψ, ⟨h_int, h_short⟩, rfl⟩
  refine ⟨fun ι ϑ hϑ ↦ ?_, fun σ ↦ ?_⟩
  · exact goodProjTranslate_mem_integralForms ι.place (h_int ϑ ι.1 ι.place hϑ) 1
  · exact normSqAt_goodProjTranslate_le (h_short σ)

variable (D) in
/-- **Rank-one native auxiliary forms (`erh-23` `#1735` + `erh-22` `#1670`):**
Consumes ONLY rank-one marked translate derivatives
`Parameters.IntegralMarkedTranslateDerivatives (stdSpace D.E Unit) s₀ (D.M ^ D.natB) P.markedDiscrClearer`
at any nonzero per-place profile `s₀`, routing directly through `lastPathEdgeDatum_mem_raises_of_rankOne`
and `D.nativeLastPathClearing_dvd`. -/
theorem exists_span_isAuxiliaryForm_eq_top_of_rankOne {s₀ : D.Φ → ℂ} (hs₀ : ∀ τ : D.Φ, s₀ τ ≠ 0)
    (h₁ : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      Parameters.IntegralMarkedTranslateDerivatives (p := p) (stdSpace D.E Unit) s₀
        ((D.M ^ D.natB : ℕ) : NumberField.RingOfIntegers D.E) P.markedDiscrClearer)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp s₀) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (a : (F →ₐ[ℚ] ℂ) → ℝ)
      (e : ℤ) (γ : D.MFoldTwist → ℂ),
      avgOverComplexEmbs F a ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 ∧
      (∀ ϑ : D.MFoldTwist, γ ϑ ≠ 0) ∧
      γ 1 = 1 ∧
      (∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) ∧
      span ℂ {y : D.targetForms | D.IsAuxiliaryForm F a γ y} = ⊤ :=
  D.exists_span_isAuxiliaryForm_eq_top_of_raises hs₀
    (fun hp S z _ hj ↦ lastPathEdgeDatum_mem_raises_of_rankOne hp S z hj dvd_rfl h₁)
    h_vac h_conj D.nativeLastPathClearing_dvd

variable (D) in
/-- **Auxiliary forms (carrier profile `D.sourceProfile`, delegating directly to
`exists_span_isAuxiliaryForm_eq_top_of_rankOne` and `D.nativeLastPathClearing_dvd`).** -/
theorem exists_span_isAuxiliaryForm_eq_top (h_div : P.HasStandardDataIntegrality D.src)
    (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (a : (F →ₐ[ℚ] ℂ) → ℝ)
      (e : ℤ) (γ : D.MFoldTwist → ℂ),
      avgOverComplexEmbs F a ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 ∧
      (∀ ϑ : D.MFoldTwist, γ ϑ ≠ 0) ∧
      γ 1 = 1 ∧
      (∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) ∧
      span ℂ {y : D.targetForms | D.IsAuxiliaryForm F a γ y} = ⊤ :=
  D.exists_span_isAuxiliaryForm_eq_top_of_rankOne D.sourceProfile_ne_zero
    (fun {_} _ _ ↦ integralMarkedTranslateDerivatives_of_hasStandardDataIntegrality h_div
      (pow_ne_zero _ (NeZero.ne _)))
    h_vac h_conj

/-- Let `ξ_ι = θ ι` be a family of `m`-fold twists, one for each `ι : ℂ ≃ ℚ̄_l`. Assume the family
has small ratios: `Nm Q(ξ_ι) = (θ ι).normQ` is prime to `l`, and the inverse ratios of Hecke
L-values have height at most `x₁`. Let `e` be an integer. Then the inverse of the product of
`Nm Q(ξ_ι) ^ (e / 2)` and the `m²` numbers `D.turnRatio i j ξ_ι` (for `i, j < m`) has height at most
`m² t x₁`. -/
lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (D.m * D.m * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j (θ ι) : ℝ) : ℂ)⁻¹ := by
  refine (hθ.heightLe_inv_rpow_mul_prod e isRamifiedRatio_turnRatio_of_mem).mono
    (le_of_eq (by simp)) fun ι ↦ le_of_eq ?_
  rw [prod_product]

/-- The cost of completing a family to a basis: if `n ≥ (1 - 4 / b²) d` and `d = n + n'`, where
`d = D.targetDim`, then `n' (2 x₁² b² + b) ≤ d b`. That is, `n'` forms, each costing `2 x₁² b² + b`,
cost at most `d b` in total. -/
lemma mul_completion_cost_le {n n' : ℕ} (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (h_card : D.targetDim = n + n') :
    n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ D.targetDim * D.b := by
  -- There are at most `4 d / b²` forms, and the factor `b⁻²` cancels the `b²` in their cost.
  have hb : 0 < D.b := HasLogBound.pos D
  have h_dim : (D.targetDim : ℝ) = n + n' := mod_cast h_card
  have h_few : (n' : ℝ) ≤ 4 / D.b ^ 2 * D.targetDim := by linarith
  have h_cost : 4 * (2 * D.x₁ ^ 2 + D.b⁻¹) ≤ D.b := D.le_of_hasLogBound
  calc n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b)
      ≤ 4 / D.b ^ 2 * D.targetDim * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by gcongr
    _ = D.targetDim * (4 * (2 * D.x₁ ^ 2 + D.b⁻¹)) := by field
    _ ≤ D.targetDim * D.b := by gcongr

/-! ### The inverse ratio -/

private lemma logX_le_towerExp_of_data {P : Parameters kBase} (D : Data P) :
    D.logX ≤ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  have h_two : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h_m : exp (D.logX / 2) ≤ (2 : ℝ) ^ (e + 1) := by
    have h := (Set.mem_Icc.1 D.m_mem).1
    rw [hm] at h
    exact_mod_cast h
  have h_pow : (2 : ℝ) ^ (e + 1) ≤ exp ((e + 1 : ℕ) * 1) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h_two _
  have h_le : D.logX / 2 ≤ (e + 1 : ℕ) * 1 := exp_le_exp.1 (h_m.trans h_pow)
  have h_e : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  rw [hs]
  push_cast at h_le ⊢
  linarith

/-- **Single lifts at good twists (eventual-stage `h_conj`, matching `MainInequality.star_inequality`
& `ERH.main` `c0ebfe1e77e`).** Assuming `ERH.Target2_oddClasses kBase`, `ERH.LowerWitness S`, and
an eventual-stage conjugate datum `h_conj : ∀ P, ∃ s₀, ∀ s ≥ s₀, ERH.HasConjugateDatum P s ((S P).val s)`,
for every `P : Parameters kBase` there is a threshold `C` such that for every datum `D : Data P`
with `D.src = S P` and `C ≤ D.logX`, there is a family of `m`-fold twists `ξ_ι = θ ι`, one for each
prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family
`Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / m - k D.directionAmount)`. -/
theorem exists_hasSmallRatios_heightLe_liftDeterminant_div
    (S : ∀ P : Parameters kBase, P.SourceProfile)
    (h_div : ∀ P : Parameters kBase, P.HasStandardDataIntegrality (S P))
    (h_vac : ∀ P : Parameters kBase, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters kBase, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses kBase)
    (h_lw : ERH.LowerWitness S) (P : Parameters kBase) :
    ∃ C : ℕ, ∀ (D : Data P), D.src = S P → (C : ℝ) ≤ D.logX →
      ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j ∈ Icc 1 D.m,
        HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
          fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- Every regular family serves above `max C s₀`.
  obtain ⟨C, hC⟩ := exists_isRegularFamily h_div h_odd
  obtain ⟨s₀, hs₀⟩ := h_conj P
  refine ⟨max C s₀, fun D hsrc hC_le ↦ ?_⟩
  have hC_D : (C : ℝ) ≤ D.logX := (Nat.cast_le.2 (le_max_left C s₀)).trans hC_le
  have hs₀_D : s₀ ≤ D.towerExp := by
    exact_mod_cast ((Nat.cast_le.2 (le_max_right C s₀)).trans hC_le).trans (logX_le_towerExp_of_data D)
  obtain ⟨θ, hθ⟩ := hC D hsrc hC_D
  refine ⟨θ, hθ.toHasSmallRatios, fun j hj ↦ ?_⟩
  have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
    rw [denominatorBudget, errorUnit]
    field_simp
  rw [← h_budget, ← mul_sub]
  have h_divD : P.HasStandardDataIntegrality D.src := hsrc ▸ h_div P
  have h_conjD : ERH.HasConjugateDatum P D.towerExp D.sourceProfile := by
    simpa only [Data.sourceProfile, hsrc] using hs₀ D.towerExp hs₀_D
  exact heightLe_liftDeterminant_ratio (h_vac P) h_conjD h_divD h_lw hsrc hθ
    ⟨j, mem_Icc.1 hj⟩

variable (D) in
/-- The inverted factorisation of the Gram determinant `D.chainDeterminant ϑ` of the lift `D.Θ ϑ`:
for an integer `e` independent of the `m`-fold twist `ϑ`, the quotient
`D.chainDeterminant 1 / D.chainDeterminant ϑ` is the product of the same quotients for the Gram
determinants `D.liftDeterminant` of the single lifts, times the `D.targetDim`-th power of the
inverse of a scalar. The scalar is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2`,
times the numbers `D.quotientRatio i j ϑ` for `1 ≤ i < j ≤ m`, each the product of `D.t` ratios of
Hecke L-values of the character `D.untwistedLiftChar j / D.untwistedLiftChar i` at `ϑ ^ (j - i)`;
the characters `D.untwistedLiftChar j` of `U(1)(𝔸)` are those of the lifts at the trivial twist. -/
lemma exists_chainDeterminant_one_div_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant 1 / D.chainDeterminant ϑ =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹ ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant ϑ j := by
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq
  refine ⟨e, fun ϑ ↦ ?_⟩
  obtain ⟨-, -, h_ratio⟩ := h_factor ϑ
  rw [← inv_div, h_ratio, mul_inv, inv_pow, ← prod_inv_distrib]
  simp only [inv_div]

/-- **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each
`ι : ℂ ≃ ℚ̄_l`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family
`D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quotients of Gram determinants of the `j`-th
single lift has height at most `d (f a log⁴ b / m - k D.directionAmount)`. Then the family
`Z(1) / Z(ξ_ι)` has height at most `d (b + f a log⁴ b - D.mainAmount)`, where
`D.mainAmount = m k D.directionAmount`. -/
lemma heightLe_chainDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
    HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι) := by
  -- Add the heights of the factors of `Z(1) / Z(ξ_ι)`.
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  -- The power of `Nm Q` costs nothing, and each of the at most `m² t` inverse ratios of Hecke
  -- values costs `x₁`.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹ := by
    have h_cost : D.m * D.m * (D.t * D.x₁) ≤ D.b := D.le_of_hasLogBound
    exact (hθ.heightLe_inv_rpow_mul_prod_quotientRatio e).mono h_cost fun _ ↦ le_rfl
  -- The `m` bounds for the single lifts add up, as `m k D.directionAmount = D.mainAmount`.
  have h_lifts : HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 - D.mainAmount))
      (∏ j ∈ Icc 1 D.m, fun ι : PrimePadicIso ↦
        D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) := by
    have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    refine (HeightLe.prod h_single).mono (le_of_eq ?_) fun _ ↦ le_rfl
    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mainAmount]
    field_simp
  refine ((h_scalar.pow D.targetDim).mul h_lifts).mono (le_of_eq (by ring)) fun ι ↦ le_of_eq ?_
  rw [h_factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]

/-! ### The lower bound -/

/-- **Per-place Theorem C under arbitrary common lower-chain rescaling `T'_ϑ = lam • T_ϑ`,
arbitrary nonzero per-place profile `{s₀ : D.Φ → ℂ}`, and clearing integer `{a : ℕ}`
(`native-last-path-join.md` §§3–5, `single-lift-bound-closure.md` §§2–5, PR `#1426` §3; LIVE on `Main`):**
given edge clearing `h_edge` on `lastPathKernel ϑ z j s₀`, `ERH.HasConjugateDatum P D.towerExp s₀`,
a small-ratios twist family `θ`, and single-lift determinant height bounds `h_single`, linearly
independent target forms `y : Fin n → D.targetForms` (`n ≥ (1 - 4 / b²) d`) with index at most `δ`
and covolume at most `c` in `D.targetLattice.scaleLift lam` satisfy
`D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ`. -/
theorem integral_forms_long_of_scaledLowerChain_of_raises {P : Parameters kBase} {D : Data P}
    {s₀ : D.Φ → ℂ} {a : ℕ} (hs₀ : ∀ τ : D.Φ, s₀ τ ≠ 0)
    (h_edge : ∀ {ϑ : D.MFoldTwist} {p : ℕ} [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.normQ →
      ∀ (S : EdgeTuple ϑ) (z : Bool) {j : ℕ}, j < D.m →
        (a : ℂ) • lastPathEdgeDatum S z j ∈ (lastPathKernel ϑ z j s₀).raises 1 1 1)
    (h_vac : P.HasIntegralVacuum) (h_conj : ERH.HasConjugateDatum P D.towerExp s₀)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
    {lam : ℂ} (hlam : lam ≠ 0)
    {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : (D.targetLattice.scaleLift lam).IndexLe y δ)
    (hc : (D.targetLattice.scaleLift lam).CovolumeLe y c)
    (hclear : ∀ M : ℕ, M * (a ^ D.m * a ^ D.m) ∣
      M * (D.liftDenominator ^ D.m * D.liftDenominator ^ D.m) := by exact fun _ ↦ dvd_rfl) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  obtain ⟨F_aux, _, a_aux, e, γ, ha_aux, hγ_ne, -, hγ_norm, h_span⟩ :=
    D.exists_span_isAuxiliaryForm_eq_top_of_raises hs₀ h_edge h_vac h_conj hclear
  have hy_smul : LinearIndependent ℂ (fun i : Fin n ↦ lam • y i) :=
    hy.units_smul (fun _ ↦ Units.mk0 lam hlam)
  obtain ⟨n', z, hz, h_indep_smul, h_card⟩ := exists_extend_basis_of_span_eq_top hy_smul h_span
  let z' : Fin n' → D.targetForms := fun i ↦ lam⁻¹ • z i
  have h_elim_eq : Sum.elim y z' = fun k : Fin n ⊕ Fin n' ↦ lam⁻¹ • Sum.elim (fun i ↦ lam • y i) z k := by
    ext (i | i) <;> simp [z', smul_smul, inv_mul_cancel₀ hlam]
  have h_indep : LinearIndependent ℂ (Sum.elim y z') := by
    rw [h_elim_eq]
    exact h_indep_smul.units_smul (fun _ ↦ Units.mk0 lam⁻¹ (inv_ne_zero hlam))
  have h_inj : ∀ ϑ : D.MFoldTwist, Function.Injective ((D.targetLattice.scaleLift lam).lift ϑ) := by
    intro ϑ v₁ v₂ h_eq
    exact injective_lift_targetLattice ϑ (smul_right_injective _ hlam h_eq)
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm F_aux a_aux γ (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.1 ϑ.normQ) :
      γ ϑ • (D.targetLattice.scaleLift lam).lift ϑ (z' i) ∈
        (D.targetLattice.scaleLift lam).lattice ϑ ι :=
    (D.targetLattice.scaleLift_auxiliary_mem hlam).2
      ((hz_aux i).smul_lift_mem_integralForms ι ϑ hϑ)
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      (D.targetLattice.scaleLift lam).normSqAt (z' i) σ ≤
        exp (a_aux (σ.toRingHom.comp F_aux.val.toRingHom).toRatAlgHom) := by
    rw [D.targetLattice.scaleLift_normSqAt hlam]
    exact (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  have hz_cov : (D.targetLattice.scaleLift lam).CovolumeLe z' (n' * (2 * D.x₁ ^ 2 * D.b ^ 2)) :=
    TwistedLattice.covolumeLe_of_mean_normSqAt_le F_aux ha_aux hz_short
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
    refine ((hθ.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono (mod_cast h_cost)
      fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  have h_volume : HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount))
      fun ι : PrimePadicIso ↦
        (D.targetLattice.scaleLift lam).volume 1 / (D.targetLattice.scaleLift lam).volume (θ ι) := by
    simp only [D.targetLattice.scaleLift_volume_ratio hlam, volume_targetLattice]
    exact heightLe_chainDeterminant_one_div hθ h_single
  have h_nonneg : 0 ≤ c + 2 * δ + n' * (2 * D.x₁ ^ 2 * D.b ^ 2) + n' * D.b +
      D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount) :=
    TwistedLattice.covolume_add_index_nonneg_of_covolumeLe h_inj h_indep h_card
      hθ.coprime hc hδ hγ_ne hz_int hz_cov h_scalar h_volume
  have h_completion : n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ D.targetDim * D.b :=
    mul_completion_cost_le hn h_card
  have h_b_le_error : D.targetDim * D.b ≤ D.targetDim * (D.f * D.a * D.logB ^ 4) :=
    mul_le_mul_of_nonneg_left D.le_of_hasLogBound D.targetDim.cast_nonneg
  linarith

/-- **Rank-one native Theorem C under arbitrary common lower-chain rescaling `T'_ϑ = lam • T_ϑ`
(`erh-23` `#1735` + `erh-22` `#1670`):**
Consumes ONLY rank-one marked translate derivatives
`Parameters.IntegralMarkedTranslateDerivatives (stdSpace D.E Unit) s₀ (D.M ^ D.natB) P.markedDiscrClearer`
at any nonzero per-place profile `s₀`, routing directly through `lastPathEdgeDatum_mem_raises_of_rankOne`
and `D.nativeLastPathClearing_dvd`. -/
theorem integral_forms_long_of_scaledLowerChain_of_rankOne {P : Parameters kBase} {D : Data P}
    {s₀ : D.Φ → ℂ} (hs₀ : ∀ τ : D.Φ, s₀ τ ≠ 0)
    (h₁ : ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
      Parameters.IntegralMarkedTranslateDerivatives (p := p) (stdSpace D.E Unit) s₀
        ((D.M ^ D.natB : ℕ) : NumberField.RingOfIntegers D.E) P.markedDiscrClearer)
    (h_vac : P.HasIntegralVacuum) (h_conj : ERH.HasConjugateDatum P D.towerExp s₀)
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j)
    {lam : ℂ} (hlam : lam ≠ 0)
    {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : (D.targetLattice.scaleLift lam).IndexLe y δ)
    (hc : (D.targetLattice.scaleLift lam).CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ :=
  integral_forms_long_of_scaledLowerChain_of_raises hs₀
    (fun hp S z _ hj ↦ lastPathEdgeDatum_mem_raises_of_rankOne hp S z hj dvd_rfl h₁)
    h_vac h_conj hθ h_single hlam hy hn hδ hc D.nativeLastPathClearing_dvd

/-- **Theorem C under arbitrary common lower-chain rescaling `T'_ϑ = lam • T_ϑ` (carrier profile
`D.sourceProfile`, delegating directly to `integral_forms_long_of_scaledLowerChain_of_rankOne` and
`D.nativeLastPathClearing_dvd`).** -/
theorem integral_forms_long_of_scaledLowerChain {P : Parameters kBase} {D : Data P}
    (h_div : P.HasStandardDataIntegrality D.src)
    (h_vac : P.HasIntegralVacuum) (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist}
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (hθ : D.IsRegularFamily θ)
    {lam : ℂ} (hlam : lam ≠ 0)
    {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : (D.targetLattice.scaleLift lam).IndexLe y δ)
    (hc : (D.targetLattice.scaleLift lam).CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  have h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := fun j hj ↦ by
    have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
      rw [denominatorBudget, errorUnit]
      field_simp
    rw [← h_budget, ← mul_sub]
    exact heightLe_liftDeterminant_ratio h_vac h_conj h_div h_lw hsrc hθ ⟨j, mem_Icc.1 hj⟩
  exact integral_forms_long_of_scaledLowerChain_of_rankOne D.sourceProfile_ne_zero
    (fun {_} _ _ ↦ integralMarkedTranslateDerivatives_of_hasStandardDataIntegrality h_div
      (pow_ne_zero _ (NeZero.ne _)))
    h_vac h_conj hθ.toHasSmallRatios h_single hlam hy hn hδ hc

/-- **Theorem C (threshold-free, given a regular family `θ`).** For every datum `D : Data P`
carrying a regular family `θ`, independent target forms `y_1, …, y_n` with `n ≥ (1 - 4 / b²) d`,
index at most `δ`, and covolume at most `c` satisfy
`c + 2 δ ≥ d (D.mainAmount - 3 f a log⁴ b)`. -/
theorem integral_forms_long_of_regularFamily {P : Parameters kBase} {D : Data P}
    (h_div : P.HasStandardDataIntegrality D.src)
    (h_vac : P.HasIntegralVacuum) (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist}
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (hθ : D.IsRegularFamily θ)
    {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  have hδ₁ : (D.targetLattice.scaleLift 1).IndexLe y δ := by
    simpa using (D.targetLattice.scaleLift_indexLe_iff (lam := 1) one_ne_zero (y := y) (δ := δ)).2 hδ
  have hc₁ : (D.targetLattice.scaleLift 1).CovolumeLe y c := by
    simpa using (D.targetLattice.scaleLift_covolumeLe_iff (lam := 1) one_ne_zero (y := y) (c := c)).2 hc
  exact integral_forms_long_of_scaledLowerChain h_div h_vac h_conj h_lw hsrc hθ one_ne_zero hy hn hδ₁ hc₁

/-! ### The determinant's colength budget for exceptional cycles -/

variable (D) in
/-- On the scales of admissible data (valid already on PR `#1258` §7's `b ≥ x₁ ^ 6`), the
per-source-dimension colength budget `D.sourceColengthBudget` from exceptional cycles
(`4 f a / p + 1 / m`, `p < x₁`) and the terminal level (`m f b`, `p = N`) is at most
`126 * D.f * D.a * D.logB`. -/
lemma sourceColengthBudget_le : D.sourceColengthBudget ≤ 126 * D.f * D.a * D.logB := by
  have h1 : D.logX₁ + 1 ≤ D.logB := D.le_of_hasLogBound
  have h2 : D.x₁ * D.logX₁ / D.m ≤ 2 * D.f * D.a * D.logB := D.le_of_hasLogBound
  have hfa_nn : 0 ≤ (D.f : ℝ) * D.a := by positivity
  rw [sourceColengthBudget]
  nlinarith

variable (D) in
/-- **Determinant colength budget for exceptional cycles and terminal level (PR `#1258`
`determinant-next-obstacle.md` §§1, 5, 6 eq. (10), parametric translate budget `B₁ ≥ 0`).**
For any family of translates with total source dimension
`M_src ≤ B₁ * D.targetDim * log (1 + 2 * D.b ^ 2)`, the doubled index contribution
`2 * (M_src * (2 * D.sourceColengthBudget))` entering Theorem C from the sharp per-source-dimension
exceptional-cycle cost `4 * f * a / p + 1 / m` (`p < x₁`) and terminal-level cost `m * f * b`
(`p = N`) is at most `1512 * B₁ * D.targetDim * D.f * D.a * D.logB ^ 2` (specializing to `1512`
at `B₁ = 1` from `enough_forms` and `7560` at `B₁ = 5`). -/
theorem determinant_colength_budget_le_sq {M_src B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hM : M_src ≤ B₁ * D.targetDim * log (1 + 2 * D.b ^ 2)) :
    2 * (M_src * (2 * D.sourceColengthBudget)) ≤
      1512 * B₁ * D.targetDim * D.f * D.a * D.logB ^ 2 := by
  have hb_pos : 0 < D.b := HasLogBound.pos D
  have h_logB_nn : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_b_cube : 1 + 2 * D.b ^ 2 ≤ D.b ^ 3 := D.le_of_hasLogBound
  have h_log : log (1 + 2 * D.b ^ 2) ≤ 3 * D.logB := by
    calc log (1 + 2 * D.b ^ 2) ≤ log (D.b ^ 3) := log_le_log (by positivity) h_b_cube
      _ = 3 * D.logB := by simp [b]
  have h_bud_nn : 0 ≤ D.sourceColengthBudget := by
    have : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
    positivity
  have h_bud : D.sourceColengthBudget ≤ 126 * D.f * D.a * D.logB := D.sourceColengthBudget_le
  have hM' : M_src ≤ B₁ * D.targetDim * (3 * D.logB) := hM.trans (by gcongr)
  calc 2 * (M_src * (2 * D.sourceColengthBudget))
      ≤ 2 * ((B₁ * D.targetDim * (3 * D.logB)) * (2 * D.sourceColengthBudget)) := by gcongr
    _ ≤ 2 * ((B₁ * D.targetDim * (3 * D.logB)) * (2 * (126 * D.f * D.a * D.logB))) := by gcongr
    _ = 1512 * B₁ * D.targetDim * D.f * D.a * D.logB ^ 2 := by ring

variable (D) in
/-- **Determinant colength budget fits strictly inside `D.targetDim * D.errorUnit`
(PR `#1258` §§1, 5, 6 eq. (10), sharpened to `4`).**
Under `M_src ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2)`, the doubled exceptional-cycle and
terminal source-index colength contribution `2 * (M_src * (2 * D.sourceColengthBudget))`
is at most `D.targetDim * D.errorUnit = D.targetDim * (D.f * D.a * D.logB ^ 3)`. -/
theorem determinant_colength_budget_le {M_src : ℝ}
    (hM : M_src ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2)) :
    2 * (M_src * (2 * D.sourceColengthBudget)) ≤ D.targetDim * D.errorUnit := by
  have h7560 : (7560 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  calc 2 * (M_src * (2 * D.sourceColengthBudget))
      ≤ 1512 * 5 * D.targetDim * D.f * D.a * D.logB ^ 2 :=
        D.determinant_colength_budget_le_sq (by norm_num) hM
    _ = D.targetDim * (D.f * D.a * D.logB ^ 2 * 7560) := by ring
    _ ≤ D.targetDim * (D.f * D.a * D.logB ^ 2 * D.logB) := by gcongr
    _ = D.targetDim * D.errorUnit := by rw [errorUnit]; ring

/-- **Theorem C with exceptional-cycle colength budget absorbed (PR `#1258` §§1, 5, 6 eq. (10)).**
For any datum `D : Data P` carrying a regular family `θ`, linearly independent target forms
`y : Fin n → D.targetForms` (`n ≥ (1 - 4 / b²) d`) with covolume `hc` and index bounded by
`M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx` (for `M_src ≤ 5 d log (1 + 2 b²)`
accounting for `#t` translates of source forms paying `4 f a / p + 1 / m` at exceptional primes
`p < x₁` and `m f b` at `p = N`, plus any extra per-dimension index budget `E_idx`), the
determinant lower bound absorbs the entire source-index colength budget via
`determinant_colength_budget_le`:
`D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4) - D.errorUnit) ≤ c + 2 * (D.targetDim * E_idx)`. -/
theorem integral_forms_long_of_sourceColength {P : Parameters kBase} {D : Data P}
    (h_div : P.HasStandardDataIntegrality D.src) (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist}
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (hθ : D.IsRegularFamily θ)
    {n : ℕ} {y : Fin n → D.targetForms} {M_src E_idx c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hM : M_src ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (hδ : D.targetLattice.IndexLe y (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx))
    (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4) - D.errorUnit) ≤
      c + 2 * (D.targetDim * E_idx) := by
  have h_long := integral_forms_long_of_regularFamily h_div h_vac h_conj h_lw hsrc hθ hy hn hδ hc
  have h_budget := D.determinant_colength_budget_le hM
  linarith

/-! ### Gauge covariance charges on Theorem C (PR `#1426` `physical-column-gauge-covariance.md` §§2, 4) -/

variable (D) in
/-- Upper rank-one vacuum-homogeneity exponent `D_X = ∑_{j < m} n_j n_{j+1}` (PR `#1426`
`physical-column-gauge-covariance.md` §2 eq. (6), §4 line 111). -/
def upperVacuumExponent : ℕ :=
  ∑ j ∈ Finset.range D.m, D.n j * D.n (j + 1)

variable (D) in
/-- On every admissible datum `D : Data P`, the upper vacuum-homogeneity exponent satisfies
`D_X = ∑_{j < m} n_j n_{j+1} ≤ 2400 * x ^ (23 / 2)` (PR `#1426` §4 line 111). -/
lemma upperVacuumExponent_le :
    (D.upperVacuumExponent : ℝ) ≤ 2400 * D.x ^ (23 / 2 : ℝ) := by
  have hx_pos : 0 < D.x := HasLogBound.pos D
  have hx_ge16 : (16 : ℝ) ≤ D.x := D.le_of_hasLogBound
  have hsqrt_ge4 : (4 : ℝ) ≤ √D.x := by
    rw [show (4 : ℝ) = √(16 : ℝ) by norm_num]
    exact Real.sqrt_le_sqrt hx_ge16
  have hm_le : (D.m : ℝ) ≤ 2 * √D.x := by
    have hsq : (D.m : ℝ) ^ 2 ≤ (2 * √D.x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx_pos.le]; norm_num; exact D.m_sq_mem_Icc.2
    exact le_of_sq_le_sq hsq (by positivity)
  have hr_le : (D.r : ℝ) ≤ 3 * D.x ^ 5 := by
    simpa [Data.x, ← Real.exp_nat_mul] using D.r_mem.2
  have hk_le : (D.k : ℝ) ≤ D.r := mod_cast D.k_le_r
  have ht_eq : (D.t : ℝ) = 5 * D.r := by rw [Data.t]; push_cast; rfl
  have hnm_le : (D.n D.m : ℝ) ≤ 34 * (√D.x * D.x ^ 5) := by
    have hnm_eq : (D.n D.m : ℝ) = D.k + D.m * (D.t + 1) := by
      rw [Data.n]; push_cast; ring
    have h1 : (D.r : ℝ) ≤ 3 * D.x ^ 5 := hr_le
    have h2 : (D.r : ℝ) ≤ √D.x * D.x ^ 5 := by nlinarith [pow_nonneg hx_pos.le 5]
    have h3 : (1 : ℝ) ≤ D.x ^ 5 := by
      have : (1 : ℝ) ≤ D.x := by linarith
      exact one_le_pow₀ this
    have h4 : (D.t : ℝ) + 1 ≤ 16 * D.x ^ 5 := by linarith
    have h5 : (D.m : ℝ) * (D.t + 1) ≤ (2 * √D.x) * (16 * D.x ^ 5) :=
      mul_le_mul hm_le h4 (by positivity) (by positivity)
    nlinarith
  have hsum_le : (D.upperVacuumExponent : ℝ) ≤ D.m * (D.n D.m : ℝ) ^ 2 := by
    rw [upperVacuumExponent]
    push_cast
    calc ∑ j ∈ Finset.range D.m, (D.n j : ℝ) * D.n (j + 1)
        ≤ ∑ _j ∈ Finset.range D.m, (D.n D.m : ℝ) * D.n D.m := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjm : j < D.m := Finset.mem_range.1 hj
          have h1 : (D.n j : ℝ) ≤ D.n D.m := mod_cast D.n_mono hjm.le
          have h2 : (D.n (j + 1) : ℝ) ≤ D.n D.m := mod_cast D.n_mono hjm
          exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = D.m * (D.n D.m : ℝ) ^ 2 := by simp [sq]
  have hrpow : (2 * √D.x) * (34 * (√D.x * D.x ^ 5)) ^ 2 = 2312 * D.x ^ (23 / 2 : ℝ) := by
    have h_exp : √D.x * (√D.x * D.x ^ 5) ^ 2 = D.x ^ (23 / 2 : ℝ) := by
      have h_alg : √D.x * (√D.x * D.x ^ 5) ^ 2 = D.x ^ (11 : ℕ) * √D.x := by
        rw [mul_pow, Real.sq_sqrt hx_pos.le]
        ring
      rw [h_alg, Real.sqrt_eq_rpow, ← Real.rpow_natCast D.x 11, ← Real.rpow_add hx_pos]
      congr 1
      norm_num
    calc (2 * √D.x) * (34 * (√D.x * D.x ^ 5)) ^ 2
        = 2312 * (√D.x * (√D.x * D.x ^ 5) ^ 2) := by ring
      _ = 2312 * D.x ^ (23 / 2 : ℝ) := by rw [h_exp]
  calc (D.upperVacuumExponent : ℝ)
      ≤ D.m * (D.n D.m : ℝ) ^ 2 := hsum_le
    _ ≤ (2 * √D.x) * (34 * (√D.x * D.x ^ 5)) ^ 2 :=
        mul_le_mul hm_le (pow_le_pow_left₀ (Nat.cast_nonneg _) hnm_le 2) (by positivity) (by positivity)
    _ = 2312 * D.x ^ (23 / 2 : ℝ) := hrpow
    _ ≤ 2400 * D.x ^ (23 / 2 : ℝ) := by gcongr; norm_num

variable (D) in
/-- **Sufficient content-absorption criterion (PR `#1426` §4 line 111):**
since `D_X ≤ 2400 * x ^ (23 / 2)` and `x ^ (10 ^ 6) ≤ x₁ ≤ b`, any prescribed integral section
content bound `δ_S ≤ D.f * D.x ^ C_exp` with fixed exponent `C_exp ≤ 10 ^ 5` satisfies
`2 * D_X * δ_S ≤ D.errorUnit = D.f * D.a * D.logB ^ 3`. -/
lemma two_mul_upperVacuumExponent_mul_le_errorUnit {C_exp : ℕ} (hC : C_exp ≤ 10 ^ 5)
    {δ_S : ℝ} (hδ_S : δ_S ≤ D.f * D.x ^ C_exp) :
    2 * (D.upperVacuumExponent : ℝ) * δ_S ≤ D.errorUnit := by
  have hx_ge1 : (1 : ℝ) ≤ D.x := D.le_of_hasLogBound
  have hpow_le : D.x ^ C_exp ≤ D.x ^ (10 ^ 5 : ℕ) :=
    pow_le_pow_right₀ hx_ge1 hC
  have h_half_le : D.x ^ (23 / 2 : ℝ) ≤ D.x ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
  have h_abs : 4800 * D.f * D.x ^ (12 + 10 ^ 5 : ℕ) ≤ D.errorUnit := by
    have h_small : 4800 * D.x ^ (12 + 10 ^ 5 : ℕ) ≤ D.a * D.logB ^ 3 := D.le_of_hasLogBound
    rw [errorUnit]
    calc 4800 * (D.f : ℝ) * D.x ^ (12 + 10 ^ 5 : ℕ)
        = (D.f : ℝ) * (4800 * D.x ^ (12 + 10 ^ 5 : ℕ)) := by ring
      _ ≤ (D.f : ℝ) * (D.a * D.logB ^ 3) := by gcongr
      _ = D.f * D.a * D.logB ^ 3 := by ring
  calc 2 * (D.upperVacuumExponent : ℝ) * δ_S
      ≤ 2 * (D.upperVacuumExponent : ℝ) * (D.f * D.x ^ C_exp) := by gcongr
    _ ≤ 2 * (2400 * D.x ^ (23 / 2 : ℝ)) * (D.f * D.x ^ (10 ^ 5 : ℕ)) := by
        have hDX := D.upperVacuumExponent_le
        gcongr
    _ ≤ 2 * (2400 * D.x ^ (12 : ℕ)) * (D.f * D.x ^ (10 ^ 5 : ℕ)) := by gcongr
    _ = 4800 * D.f * D.x ^ (12 + 10 ^ 5 : ℕ) := by rw [pow_add]; ring
    _ ≤ D.errorUnit := h_abs

/-- **Theorem C with prescribed integral section content `S = c_S S₀` (PR `#1426`
`physical-column-gauge-covariance.md` §4 eq. (8)):**
replacing the primitive section `S₀` by an integral section `S = c_S S₀` (`c_S ≠ 0`, globally
integral `‖ι c_S‖ ≤ 1`, mean archimedean height `≤ δ_S` over `F_S ⊆ ℂ`) scales the upper columns
by `c_S ^ D_X` with **zero index penalty** (`IndexLe.smul_of_integral`) and exact covolume shift
`n * (2 * D_X * δ_S)` (`CovolumeLe.smul_pow_mean`). -/
theorem integral_forms_long_of_prescribedContent {P : Parameters kBase} {D : Data P}
    (h_div : P.HasStandardDataIntegrality D.src) (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist}
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (hθ : D.IsRegularFamily θ)
    {n : ℕ} {y : Fin n → D.targetForms} {M_src E_idx c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hM : M_src ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (hδ : D.targetLattice.IndexLe y (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx))
    (hc : D.targetLattice.CovolumeLe y c)
    (F_S : IntermediateField ℚ ℂ) [NumberField F_S] {c_S : ℂ} (hc_ne : c_S ≠ 0)
    (hc_int : ∀ ι : PrimePadicIso, ‖ι.iso c_S‖ ≤ 1)
    {a_S : (F_S →ₐ[ℚ] ℂ) → ℝ} {δ_S : ℝ}
    (ha_S_mean : avgOverComplexEmbs F_S a_S ≤ δ_S)
    (hc_S : ∀ σ : ℂ ≃+* ℂ, ‖σ c_S‖ ≤ exp (a_S (σ.toRingHom.comp F_S.val.toRingHom).toRatAlgHom)) :
    let y_S : Fin n → D.targetForms := fun i ↦ (c_S ^ D.upperVacuumExponent) • y i
    D.targetLattice.IndexLe y_S (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx) ∧
      D.targetLattice.CovolumeLe y_S (c + n * (2 * D.upperVacuumExponent * δ_S)) ∧
      D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4) - D.errorUnit) ≤
        c + n * (2 * D.upperVacuumExponent * δ_S) + 2 * (D.targetDim * E_idx) := by
  intro y_S
  have h_pow_ne : c_S ^ D.upperVacuumExponent ≠ 0 := pow_ne_zero _ hc_ne
  have h_pow_int : ∀ ι : PrimePadicIso, ‖ι.iso (c_S ^ D.upperVacuumExponent)‖ ≤ 1 := fun ι ↦ by
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hc_int ι)
  have hy_S : LinearIndependent ℂ y_S := hy.units_smul (fun _ ↦ Units.mk0 _ h_pow_ne)
  have hδ_S : D.targetLattice.IndexLe y_S (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx) :=
    hδ.smul_of_integral h_pow_int
  have hc_S' : D.targetLattice.CovolumeLe y_S (c + n * (2 * D.upperVacuumExponent * δ_S)) :=
    hc.smul_pow_mean F_S D.upperVacuumExponent ha_S_mean hc_S
  exact ⟨hδ_S, hc_S', integral_forms_long_of_sourceColength h_div h_vac h_conj h_lw hsrc hθ
    hy_S hn hM hδ_S hc_S'⟩

/-- **Theorem C with prescribed integral section content absorbed inside `D.errorUnit`
(PR `#1426` §4 eq. (8) & line 111):**
whenever the prescribed section content satisfies `δ_S ≤ D.f * D.x ^ C_exp` (`C_exp ≤ 10 ^ 5`),
the charge `n * (2 * D_X * δ_S)` is at most `D.targetDim * D.errorUnit`, yielding
`D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4) - 2 * D.errorUnit) ≤ c + 2 * (D.targetDim * E_idx)`. -/
theorem integral_forms_long_of_prescribedContent_absorbed {P : Parameters kBase} {D : Data P}
    (h_div : P.HasStandardDataIntegrality D.src) (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist}
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (hθ : D.IsRegularFamily θ)
    {n : ℕ} {y : Fin n → D.targetForms} {M_src E_idx c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hM : M_src ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (hδ : D.targetLattice.IndexLe y (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx))
    (hc : D.targetLattice.CovolumeLe y c)
    (F_S : IntermediateField ℚ ℂ) [NumberField F_S] {c_S : ℂ} (hc_ne : c_S ≠ 0)
    (hc_int : ∀ ι : PrimePadicIso, ‖ι.iso c_S‖ ≤ 1)
    {a_S : (F_S →ₐ[ℚ] ℂ) → ℝ} {δ_S : ℝ} {C_exp : ℕ} (hC : C_exp ≤ 10 ^ 5)
    (hδ_bound : δ_S ≤ D.f * D.x ^ C_exp)
    (ha_S_mean : avgOverComplexEmbs F_S a_S ≤ δ_S)
    (hc_S : ∀ σ : ℂ ≃+* ℂ, ‖σ c_S‖ ≤ exp (a_S (σ.toRingHom.comp F_S.val.toRingHom).toRatAlgHom)) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4) - 2 * D.errorUnit) ≤
      c + 2 * (D.targetDim * E_idx) := by
  have h_base := (integral_forms_long_of_prescribedContent h_div h_vac h_conj h_lw hsrc hθ
    hy hn hM hδ hc F_S hc_ne hc_int ha_S_mean hc_S).2.2
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using hy.fintype_card_le_finrank
  have h_charge : 2 * (D.upperVacuumExponent : ℝ) * δ_S ≤ D.errorUnit :=
    D.two_mul_upperVacuumExponent_mul_le_errorUnit hC hδ_bound
  have h_err_nn : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
  have h_mul : (n : ℝ) * (2 * D.upperVacuumExponent * δ_S) ≤ D.targetDim * D.errorUnit :=
    calc (n : ℝ) * (2 * D.upperVacuumExponent * δ_S)
        ≤ (n : ℝ) * D.errorUnit := mul_le_mul_of_nonneg_left h_charge (Nat.cast_nonneg n)
      _ ≤ D.targetDim * D.errorUnit := mul_le_mul_of_nonneg_right hn_le h_err_nn
  linarith

/-- **Theorem C with explicit arithmetic multiplier `c_ar = N ^ t_N * T₀` retained on both sides
(PR `#1426` `physical-column-gauge-covariance.md` §4 eq. (7)):**
scaling columns `y` by the positive integer multiplier `c_ar = D.N ^ t_N * T₀` preserves `IndexLe`
with zero index penalty (any improved finite-test colength being recomputed on the same scaled
columns `c_ar • y`) and retains the exact archimedean charge `n * (2 * t_N * log D.N + 2 * log T₀)`. -/
theorem integral_forms_long_of_arithmeticMultiplier {P : Parameters kBase} {D : Data P}
    (h_div : P.HasStandardDataIntegrality D.src) (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile)
    {θ : PrimePadicIso → D.MFoldTwist}
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    (hθ : D.IsRegularFamily θ)
    {n : ℕ} {y : Fin n → D.targetForms} {M_src E_idx c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hM : M_src ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2))
    (hδ : D.targetLattice.IndexLe y (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx))
    (hc : D.targetLattice.CovolumeLe y c)
    (t_N : ℕ) {T₀ : ℕ} (hT₀ : T₀ ≠ 0) :
    let c_ar : ℂ := ((D.N ^ t_N * T₀ : ℕ) : ℂ)
    let y_ar : Fin n → D.targetForms := fun i ↦ c_ar • y i
    D.targetLattice.IndexLe y_ar (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx) ∧
      D.targetLattice.CovolumeLe y_ar (c + n * (2 * t_N * log D.N + 2 * log T₀)) ∧
      D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4) - D.errorUnit) ≤
        c + n * (2 * t_N * log D.N + 2 * log T₀) + 2 * (D.targetDim * E_idx) := by
  intro c_ar y_ar
  have hN_pos : (0 : ℝ) < D.N := Nat.cast_pos.2 D.N_prime.pos
  have hT_pos : (0 : ℝ) < T₀ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT₀)
  have hc_ne : c_ar ≠ 0 := by
    simp only [c_ar, Nat.cast_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ D.N_prime.ne_zero) hT₀
  have hc_int : ∀ ι : PrimePadicIso, ‖ι.iso c_ar‖ ≤ 1 := fun ι ↦ by
    have : Fact (ι.prime : ℕ).Prime := ⟨ι.prime.prop⟩
    simp only [c_ar, map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one (PadicAlgCl ι.prime) _
  have hy_ar : LinearIndependent ℂ y_ar := hy.units_smul (fun _ ↦ Units.mk0 _ hc_ne)
  have hδ_ar : D.targetLattice.IndexLe y_ar
      (M_src * (2 * D.sourceColengthBudget) + D.targetDim * E_idx) :=
    hδ.smul_of_integral hc_int
  let : NumberField (⊥ : IntermediateField ℚ ℂ) := numberField_bot
  have hc_ar_bound : ∀ σ : ℂ ≃+* ℂ, ‖σ c_ar‖ ≤ exp (t_N * log D.N + log T₀) := fun σ ↦ by
    have h_val : ‖σ c_ar‖ = (D.N : ℝ) ^ t_N * (T₀ : ℝ) := by
      change ‖σ ((D.N ^ t_N * T₀ : ℕ) : ℂ)‖ = _
      rw [map_natCast, Complex.norm_natCast]
      push_cast
      rfl
    rw [h_val, Real.exp_add, Real.exp_nat_mul, Real.exp_log hN_pos, Real.exp_log hT_pos]
  have hc_ar : D.targetLattice.CovolumeLe y_ar (c + n * (2 * t_N * log D.N + 2 * log T₀)) := by
    have h := hc.smul_pow_mean (⊥ : IntermediateField ℚ ℂ) (c_S := c_ar) 1
      (a_S := fun _ ↦ t_N * log D.N + log T₀) (δ_S := t_N * log D.N + log T₀)
      (avgOverComplexEmbs_const ⊥ _).le hc_ar_bound
    have h_eq : (fun i : Fin n ↦ (c_ar ^ 1) • y i) = y_ar := by ext i; simp [y_ar]
    rw [h_eq] at h
    convert h using 2
    push_cast
    ring
  exact ⟨hδ_ar, hc_ar, integral_forms_long_of_sourceColength h_div h_vac h_conj h_lw hsrc hθ
    hy_ar hn hM hδ_ar hc_ar⟩

/-- **Theorem C: integral forms are long (eventual-stage `h_conj`, matching
`MainInequality.star_inequality` & `ERH.main` `c0ebfe1e77e`).** Assuming
`ERH.Target2_oddClasses kBase`, `ERH.LowerWitness S`, and an eventual-stage conjugate datum
`h_conj : ∀ P, ∃ s₀, ∀ s ≥ s₀, ERH.HasConjugateDatum P s ((S P).val s)`, for every
`P : Parameters kBase` there is a threshold `C` such that for every datum `D : Data P` with
`D.src = S P` and `C ≤ D.logX` and independent target forms `y_1, …, y_n` with
`n ≥ (1 - 4 / b²) d`: `c + 2 δ ≥ d (D.mainAmount - 3 f a log⁴ b)`. -/
theorem integral_forms_long
    (S : ∀ P : Parameters kBase, P.SourceProfile)
    (h_div : ∀ P : Parameters kBase, P.HasStandardDataIntegrality (S P))
    (h_vac : ∀ P : Parameters kBase, P.HasIntegralVacuum)
    (h_conj : ∀ P : Parameters kBase, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasConjugateDatum P s ((S P).val s))
    (h_odd : ERH.Target2_oddClasses kBase)
    (h_lw : ERH.LowerWitness S) (P : Parameters kBase) :
    ∃ C : ℕ, ∀ {D : Data P}, D.src = S P → (C : ℝ) ≤ D.logX →
      ∀ {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ},
        LinearIndependent ℂ y → (1 - 4 / D.b ^ 2) * D.targetDim ≤ n →
        D.targetLattice.IndexLe y δ → D.targetLattice.CovolumeLe y c →
        D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  obtain ⟨C, hC⟩ := exists_isRegularFamily h_div h_odd
  obtain ⟨s₀, hs₀⟩ := h_conj P
  refine ⟨max C s₀, fun {D} hsrc hC_le {n} {y} {δ} {c} hy hn hδ hc ↦ ?_⟩
  have hC_D : (C : ℝ) ≤ D.logX := (Nat.cast_le.2 (le_max_left C s₀)).trans hC_le
  have hs₀_D : s₀ ≤ D.towerExp := by
    exact_mod_cast ((Nat.cast_le.2 (le_max_right C s₀)).trans hC_le).trans (logX_le_towerExp_of_data D)
  obtain ⟨θ, hθ⟩ := hC D hsrc hC_D
  have h_divD : P.HasStandardDataIntegrality D.src := hsrc ▸ h_div P
  have h_conjD : ERH.HasConjugateDatum P D.towerExp D.sourceProfile := by
    simpa only [Data.sourceProfile, hsrc] using hs₀ D.towerExp hs₀_D
  exact integral_forms_long_of_regularFamily h_divD (h_vac P) h_conjD h_lw hsrc hθ hy hn hδ hc

end New.Data

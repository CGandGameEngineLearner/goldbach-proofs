import New.Derivatives.Vacuum.ConjugateDatum
import New.Derivatives.Vacuum.CubicalConjugateHeight
import New.Derivatives.Vacuum.CyclicLieLatticeIndex
import New.Derivatives.Vacuum.FirstMapVacuumBound
import New.Derivatives.Vacuum.MarkedSectionTaylor
import New.Derivatives.Vacuum.TightFrames

/-! # Rational-torsion 1-variable Taylor reduction of two-space jet conjugation (`h_act`)

This file reduces the finite-adelic multivariate jet-conjugation obligation
`∀ x : n → 𝔸f E, Space.IsJetConjugateToPi σ e s₀ t (V.ϱ (finVec x) f) (V'.ϱ (finVec (β ∘ x)) f')`
occurring in `ERH.ConjugateDatum.hasOneSidedConjugateDatum_of_actualClass_and_yuanZhang` (`h_act`)
to 1-variable holomorphic Taylor series along natural-number directions `v : InfinitePlace E × n → ℕ`
at rational torsion translates `γ : n → E`, and connects it directly to the `SignedCharts` /
`ActualClassChart` cubical-fibre models of `CubicalConjugateHeight.lean`:

* `New.mvPowerSeries_eq_of_forall_nat_line`: multivariate power series over a characteristic-zero
  domain are determined by their 1-variable restrictions along `ℕ`-valued directions `v : σ → ℕ`.
* `New.Space.isJetConjugateToPi_iff_forall_nat_lineTaylor`: `IsJetConjugateToPi σ e a a' f f'`
  holds iff the 1-variable `taylorAtZero` series of `entireTheta f` and `entireTheta f'` agree
  under `σ` along every `ℕ`-valued direction `v : InfinitePlace E × n → ℕ`.
* `New.Space.isJetConjugateToPi_rho_finVec_iff_ratTranslates`: eliminates all finite adeles
  `x : n → 𝔸f E` in favor of rational vectors `γ : n → E` (`x = finiteImage γ`).
* `New.Space.isJetConjugateToPi_rho_finVec_of_ratShift_nat_lineTaylor`: general-`k` analogue of
  `CMLattice.complex_multiplication_theta_principal` + `IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq`,
  reducing all-`x` finite-adelic `IsJetConjugateToPi` to 1-variable `ratShift` Taylor series on
  rational approximations `γ'` near `β ∘ finiteImage γ`.
* `ERH.ConjugateDatum.exists_finitePart_isJetConjugateToPi_of_signedCharts_nat_lineTaylor`:
  eliminates `∃ F₁ ∈ V₁'.finitePart` on `CubicalFibreModel` / `SignedCharts`, explicitly constructing
  `F₁ := ((σ₁ a)⁻¹ * C'.vacuumCoefficient (integralSection hS)) • V₁'.vacElem`.
* `ERH.ConjugateDatum.taylorAtZero_ratShift_eq_of_formalArc`: derives the 1-variable `ratShift`
  Taylor-series conjugation from formal-arc conjugation `specMap (PowerSeries.map σ₁) ≫ t_arc = t_arc'`
  on `M.X` plus the signed basis-and-shift factor conjugation along the arc.
* `ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_signedCharts_yuanZhang_and_cubicalSections`:
  eliminates `x : Unit → 𝔸f (P.E s)`, `(F₁, F₂)`, and multivariate `IsJetConjugateToPi` from `h_act`.

Next consumer: `ERH.ConjugateDatum` (`ConjugateDatum.lean`, `carbon-5`), `EndpointInputs.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean`, `carbon-7`), and Team E #10 (`E23`/`E7`/`E21`/`E22`, CM reciprocity for `h_act`).
-/

noncomputable section

open Complex MvPowerSeries NumberField Finset Fintype

namespace New

/-- Two multivariate power series over a characteristic-zero integral domain in finitely many
variables are equal if their 1-variable restrictions `rename (fun _ ↦ ()) (rescale (fun i ↦ v i) ·)`
agree along every natural-number direction `v : σ → ℕ`. -/
theorem mvPowerSeries_eq_of_forall_nat_line {σ R : Type*} [Fintype σ]
    [CommRing R] [IsDomain R] [CharZero R] {S T : MvPowerSeries σ R}
    (h_line : ∀ v : σ → ℕ,
      rename (fun _ : σ ↦ ()) (rescale (fun i ↦ (v i : R)) S) =
        rename (fun _ : σ ↦ ()) (rescale (fun i ↦ (v i : R)) T)) : S = T := by
  classical
  ext α
  let deg : (σ →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  let A : Finset (σ →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (deg α)).toFinset
  have hα : α ∈ A := by simp [A]
  have h_eval (v : σ → ℕ) (U : MvPowerSeries σ R) :
      (U.truncFinset R A).eval (fun i ↦ (v i : R)) =
        (rename (fun _ : σ ↦ ()) (rescale (fun i ↦ (v i : R)) U)).coeff (deg α) := by
    simp [A, deg, truncFinset, coeff_rename, MvPolynomial.eval_monomial, mul_comm]
  have h_trunc : S.truncFinset R A = T.truncFinset R A := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → R))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose v hv using fun i : σ ↦ hx i (Set.mem_univ i)
    rw [← funext hv, h_eval, h_eval, h_line]
  rw [← coeff_truncFinset_of_mem S hα, ← coeff_truncFinset_of_mem T hα, h_trunc]

namespace Space

variable {E E' : Type} [Field E] [CMType E] [WeilData E] [Field E'] [CMType E'] [WeilData E']
  {n : Type} [Fintype n] [DecidableEq n]

/-- **1-variable `ℕ`-direction Taylor criterion for two-space, per-place `IsJetConjugateToPi`:**
for finite-part vectors `f ∈ V.finitePart` and `f' ∈ V'.finitePart` on `ε = 1`, `σ`-conjugation
of all multivariate scaled jets is equivalent to `σ`-conjugation of the 1-variable `taylorAtZero`
series of `entireTheta f` and `entireTheta f'` along every natural-number direction
`v : InfinitePlace E × n → ℕ`. -/
theorem isJetConjugateToPi_iff_forall_nat_lineTaylor
    {V : Space E n 1} {V' : Space E' n 1}
    {f : 𝒮 V} (hf : f ∈ V.finitePart) {f' : 𝒮 V'} (hf' : f' ∈ V'.finitePart)
    (σ : ℂ →+* ℂ) (e : InfinitePlace E ≃ InfinitePlace E')
    (a : InfinitePlace E → ℂ) (a' : InfinitePlace E' → ℂ) :
    IsJetConjugateToPi σ e a a' f f' ↔
      ∀ v : InfinitePlace E × n → ℕ,
        (taylorAtZero (fun z : ℂ ↦ entireTheta f (fun p ↦ a p.1 * (z * (v p : ℂ))))).map σ =
          taylorAtZero (fun z : ℂ ↦
            entireTheta f' (fun q ↦ a' q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))) := by
  have h_along_rename {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y) (w : Y → ℂ)
      (S : MvPowerSeries X ℂ) :
      New.MarkedFrame.alongLine w (rename g S) = New.MarkedFrame.alongLine (w ∘ g) S := by
    have h0 (u : Y → ℂ) : HasSubst (fun i : Y ↦ linearSeries fun _ : Unit ↦ u i) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by simp [linearSeries]
    rw [New.MarkedFrame.alongLine_eq_subst, New.MarkedFrame.alongLine_eq_subst,
      rename_eq_subst, subst_comp_subst_apply (.X_comp _) (h0 w)]
    congr 1
    funext x
    exact subst_X (h0 w) (g x)
  have h_lhs (v : InfinitePlace E × n → ℕ) :
      (taylorAtZero (fun z : ℂ ↦ entireTheta f (fun p ↦ a p.1 * (z * (v p : ℂ))))).map σ =
        rename (fun _ : InfinitePlace E × n ↦ ())
          (rescale (fun p ↦ (v p : ℂ)) ((V.jetSeriesPi a f).map σ)) := by
    rw [taylor_line_eq_subst_jetSeriesPi hf a (fun p ↦ (v p : ℂ)),
      ← New.MarkedFrame.alongLine_eq_subst]
    change MvPowerSeries.map σ (rename (fun _ ↦ ()) (rescale (fun p ↦ (v p : ℂ)) (V.jetSeriesPi a f))) = _
    rw [← rename_map, map_rescale]
    congr 1
    ext α
    simp [MvPowerSeries.coeff_rescale]
  have h_rhs (v : InfinitePlace E × n → ℕ) :
      taylorAtZero (fun z : ℂ ↦
          entireTheta f' (fun q ↦ a' q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))) =
        rename (fun _ : InfinitePlace E × n ↦ ())
          (rescale (fun p ↦ (v p : ℂ))
            ((V'.jetSeriesPi a' f').rename (Prod.map e.symm id))) := by
    rw [taylor_line_eq_subst_jetSeriesPi hf' a' (fun q ↦ (v (e.symm q.1, q.2) : ℂ)),
      ← New.MarkedFrame.alongLine_eq_subst]
    exact (h_along_rename (Prod.map e.symm id) (fun p ↦ (v p : ℂ)) (V'.jetSeriesPi a' f')).symm
  constructor
  · intro h v
    rw [h_lhs v, h_rhs v, h]
  · intro h
    refine mvPowerSeries_eq_of_forall_nat_line fun v ↦ ?_
    rw [← h_lhs v, ← h_rhs v]
    exact h v

/-- **Elimination of finite adeles `x : n → 𝔸f E` in favor of rational torsion points `γ : n → E`:**
for finite-part vectors `f ∈ V.finitePart`, `f' ∈ V'.finitePart` and any continuous additive
transport `β : 𝔸f E →+ 𝔸f E'`, `IsJetConjugateToPi` holds on all finite-adelic translates `x` iff
it holds on all rational translates `x = finiteImage γ`. -/
theorem isJetConjugateToPi_rho_finVec_iff_ratTranslates
    {s : n → ℤˣ} {V : Space E n s} {V' : Space E' n s}
    {f : 𝒮 V} (hf : f ∈ V.finitePart) {f' : 𝒮 V'} (hf' : f' ∈ V'.finitePart)
    (σ : ℂ →+* ℂ) (e : InfinitePlace E ≃ InfinitePlace E')
    (a : InfinitePlace E → ℂ) (a' : InfinitePlace E' → ℂ)
    {β : 𝔸f E →+ 𝔸f E'} (hβ : Continuous β) :
    (∀ x : n → 𝔸f E,
      IsJetConjugateToPi σ e a a' (V.ϱ (finVec x) f) (V'.ϱ (finVec (β ∘ x)) f')) ↔
    ∀ γ : n → E,
      IsJetConjugateToPi σ e a a'
        (V.ϱ (finVec (finiteImage γ)) f) (V'.ϱ (finVec (β ∘ finiteImage γ)) f') := by
  refine ⟨fun h γ ↦ h (finiteImage γ), fun h x ↦ ?_⟩
  have hβ_pi : Continuous (fun y : n → 𝔸f E ↦ β ∘ y) :=
    continuous_pi fun i ↦ hβ.comp (continuous_apply i)
  have h_open : IsOpen {y : n → 𝔸f E |
      V.ϱ (finVec y) f = V.ϱ (finVec x) f ∧
        V'.ϱ (finVec (β ∘ y)) f' = V'.ϱ (finVec (β ∘ x)) f'} :=
    ((isLocallyConstant_rho_finVec hf).isOpen_fiber _).inter
      (((isLocallyConstant_rho_finVec hf').comp_continuous hβ_pi).isOpen_fiber _)
  obtain ⟨γ, hγ1, hγ2⟩ := denseRange_finiteImage.exists_mem_open h_open ⟨x, rfl, rfl⟩
  rw [← hγ1, ← hγ2]
  exact h γ

/-- **General-`k` rational-torsion 1-variable Taylor reduction of finite-adelic `IsJetConjugateToPi`:**
generalizes `CMLattice.complex_multiplication_theta_principal` +
`IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq` to arbitrary CM fields `E, E'` and arbitrary
per-place scales `(a, a')`. To prove `IsJetConjugateToPi` on EVERY finite-adelic translate
`x : n → 𝔸f E`, it suffices to check 1-variable `taylorAtZero` conjugation of `ratShift (-γ)`
along `ℕ`-valued directions on rational approximations `γ'` in a neighborhood of
`β ∘ finiteImage γ`. -/
theorem isJetConjugateToPi_rho_finVec_of_ratShift_nat_lineTaylor
    {V : Space E n 1} [V.IsStd] {V' : Space E' n 1} [V'.IsStd]
    {f : 𝒮 V} (hf : f ∈ V.finitePart) {f' : 𝒮 V'} (hf' : f' ∈ V'.finitePart)
    (σ : ℂ →+* ℂ) (e : InfinitePlace E ≃ InfinitePlace E')
    (a : InfinitePlace E → ℂ) (a' : InfinitePlace E' → ℂ)
    {β : 𝔸f E →+ 𝔸f E'} (hβ : Continuous β)
    (h_rat : ∀ γ : n → E, ∃ U ∈ nhds (β ∘ finiteImage γ), ∀ γ' : n → E',
      finiteImage γ' ∈ U → ∀ v : InfinitePlace E × n → ℕ,
        (taylorAtZero (fun z : ℂ ↦
            ratShift (-γ) (entireTheta f) (fun p ↦ a p.1 * (z * (v p : ℂ))))).map σ =
          taylorAtZero (fun z : ℂ ↦
            ratShift (-γ') (entireTheta f')
              (fun q ↦ a' q.1 * (z * (v (e.symm q.1, q.2) : ℂ))))) :
    ∀ x : n → 𝔸f E,
      IsJetConjugateToPi σ e a a' (V.ϱ (finVec x) f) (V'.ϱ (finVec (β ∘ x)) f') := by
  rw [isJetConjugateToPi_rho_finVec_iff_ratTranslates hf hf' σ e a a' hβ]
  intro γ
  obtain ⟨U, hU, hU_eq⟩ := h_rat γ
  have h_fib : {y : n → 𝔸f E' |
      V'.ϱ (finVec y) f' = V'.ϱ (finVec (β ∘ finiteImage γ)) f'} ∈
        nhds (β ∘ finiteImage γ) :=
    ((isLocallyConstant_rho_finVec hf').isOpen_fiber _).mem_nhds rfl
  obtain ⟨γ', hγ'_U, hγ'_rho⟩ :=
    denseRange_finiteImage.mem_nhds (Filter.inter_mem hU h_fib)
  change V'.ϱ (finVec (finiteImage γ')) f' = V'.ϱ (finVec (β ∘ finiteImage γ)) f' at hγ'_rho
  rw [← hγ'_rho]
  refine (isJetConjugateToPi_iff_forall_nat_lineTaylor
    (rho_finVec_mem_finitePart _ hf) (rho_finVec_mem_finitePart _ hf') σ e a a').2 fun v ↦ ?_
  have h1 : entireTheta (V.ϱ (finVec (finiteImage γ)) f) = ratShift (-γ) (entireTheta f) := by
    rw [entireTheta_translate_finiteImage γ V (B := fockForm (InfinitePlace E × n)) (fun _ _ ↦ rfl),
      ratShift, realImage_neg]
  have h2 : entireTheta (V'.ϱ (finVec (finiteImage γ')) f') = ratShift (-γ') (entireTheta f') := by
    rw [entireTheta_translate_finiteImage γ' V' (B := fockForm (InfinitePlace E' × n)) (fun _ _ ↦ rfl),
      ratShift, realImage_neg]
  rw [h1, h2]
  exact hU_eq γ' hγ'_U v

end Space

end New

namespace ERH.ConjugateDatum

open CategoryTheory AlgebraicGeometry NumberField New New.Space
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

/-- **Direct bridge from `CubicalFibreModel` / `SignedCharts` (`CubicalConjugateHeight.lean`) to
rank-one finite-adelic `IsJetConjugateToPi` (`h_act`):**
Given a signed chart `C` on `E` whose section function equals `a • V₁.entireTheta V₁.vacElem`
(`a ≠ 0`), and a conjugate signed chart `C'` on `E'` for the same integral section `S`, explicitly
constructs `F₁ := ((σ₁ a)⁻¹ * C'.vacuumCoefficient (integralSection hS)) • V₁'.vacElem ∈ V₁'.finitePart`
and proves `∀ x : Unit → 𝔸f E, IsJetConjugateToPi σ₁ e s₀ t₁ (V₁.ϱ (finVec x) V₁.vacElem) (V₁'.ϱ (finVec (β ∘ x)) F₁)`
solely from the 1-variable `ratShift` Taylor conjugation of `C.sectionFunction S` and
`C'.sectionFunction S` along `ℕ`-valued directions at rational torsion points. -/
theorem exists_finitePart_isJetConjugateToPi_of_signedCharts_nat_lineTaylor
    {L E E' : Type} [Field L] [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    {ι : L →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (C : SignedCharts ι M E) (σ₁ : ℂ ≃+* ℂ) (C' : SignedCharts (σ₁.toRingHom.comp ι) M E')
    {a : ℂ} (ha : a ≠ 0)
    (h_vac_eq : C.sectionFunction S = a • (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem)
    (e : InfinitePlace E ≃ InfinitePlace E')
    (s₀ : InfinitePlace E → ℂ) (t₁ : InfinitePlace E' → ℂ)
    {β : 𝔸f E →+ 𝔸f E'} (hβ : Continuous β)
    (h_rat : ∀ γ : Unit → E, ∃ U ∈ nhds (β ∘ finiteImage γ), ∀ γ' : Unit → E',
      finiteImage γ' ∈ U → ∀ v : InfinitePlace E × Unit → ℕ,
        (taylorAtZero (fun z : ℂ ↦
            ratShift (-γ) (C.sectionFunction S) (fun p ↦ s₀ p.1 * (z * (v p : ℂ))))).map
            (σ₁ : ℂ →+* ℂ) =
          taylorAtZero (fun z : ℂ ↦
            ratShift (-γ') (C'.sectionFunction S)
              (fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ))))) :
    ∃ F₁ : 𝒮 (stdSpace E' Unit),
      F₁ ∈ (stdSpace E' Unit).finitePart ∧
      ∀ x : Unit → 𝔸f E,
        Space.IsJetConjugateToPi (σ₁ : ℂ →+* ℂ) e s₀ t₁
          ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)
          ((stdSpace E' Unit).ϱ (finVec (β ∘ x)) F₁) := by
  let V₁ : Space E Unit 1 := stdSpace E Unit
  let V₁' : Space E' Unit 1 := stdSpace E' Unit
  have h_c'_spec := (V₁'.isThetaFunction_iff.mp (C'.isThetaFunction hS)).choose_spec
  let c' : ℂ := (V₁'.isThetaFunction_iff.mp (C'.isThetaFunction hS)).choose
  let F₁ : 𝒮 V₁' := ((σ₁ a)⁻¹ * c') • V₁'.vacElem
  have hF₁_mem : F₁ ∈ V₁'.finitePart :=
    SMulMemClass.smul_mem _ V₁'.vacElem_mem_finitePart
  have h_eth_F₁ : V₁'.entireTheta F₁ = (σ₁ a)⁻¹ • C'.sectionFunction S := by
    ext z
    rw [← h_c'_spec]
    simp [F₁, V₁', c', entireTheta, mul_div_assoc, mul_assoc]
  refine ⟨F₁, hF₁_mem, Space.isJetConjugateToPi_rho_finVec_of_ratShift_nat_lineTaylor
    V₁.vacElem_mem_finitePart hF₁_mem (σ₁ : ℂ →+* ℂ) e s₀ t₁ hβ fun γ ↦ ?_⟩
  obtain ⟨U, hU, hU_eq⟩ := h_rat γ
  refine ⟨U, hU, fun γ' hγ' v ↦ ?_⟩
  have h_lhs_fn :
      (fun z : ℂ ↦ ratShift (-γ) (C.sectionFunction S) (fun p ↦ s₀ p.1 * (z * (v p : ℂ)))) =
      fun z : ℂ ↦ a * ratShift (-γ) (V₁.entireTheta V₁.vacElem) (fun p ↦ s₀ p.1 * (z * (v p : ℂ))) := by
    ext z
    rw [h_vac_eq, map_smul]
    rfl
  have h_rhs_fn :
      (fun z : ℂ ↦ ratShift (-γ') (V₁'.entireTheta F₁)
          (fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))) =
      fun z : ℂ ↦ (σ₁ a)⁻¹ * ratShift (-γ') (C'.sectionFunction S)
          (fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ))) := by
    ext z
    rw [h_eth_F₁, map_smul]
    rfl
  have h_scale_taylor (c : ℂ) (g : ℂ → ℂ) :
      taylorAtZero (fun z ↦ c * g z) = PowerSeries.C c * taylorAtZero g := by
    ext k
    simp [coeff_taylorAtZero, iteratedDeriv_const_mul_field, mul_div_assoc]
  have h_eq := hU_eq γ' hγ' v
  rw [h_lhs_fn, h_scale_taylor, map_mul, PowerSeries.map_C] at h_eq
  rw [h_rhs_fn, h_scale_taylor, ← h_eq, ← mul_assoc, ← map_mul]
  have hinv : (σ₁ a)⁻¹ * (σ₁ : ℂ →+* ℂ) a = 1 :=
    inv_mul_cancel₀ ((map_ne_zero σ₁).2 ha)
  rw [hinv, map_one, one_mul]

/-- The combined Appell–Humbert shift and signed-basis holomorphic factor along the 1-variable line
`z ↦ realImage (-γ) + fun p ↦ s₀ p.1 * (z * (v p : ℂ))` in chart `i`. -/
noncomputable def signedLineFactor
    {L E : Type} [Field L] [Field E] [CMType E] [WeilData E]
    {ι : L →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    (C : SignedCharts ι M E) (s₀ : InfinitePlace E → ℂ)
    (γ : Unit → E) (v : InfinitePlace E × Unit → ℕ) (i : M.chart) (z : ℂ) : ℂ :=
  Complex.exp (-((fockForm (InfinitePlace E × Unit)) (realImage (-γ)) (realImage (-γ)) / 2) +
    -(fockForm (InfinitePlace E × Unit)) (realImage (-γ))
      (fun p ↦ s₀ p.1 * (z * (v p : ℂ)))) *
  C.basis (realImage (-γ) + fun p ↦ s₀ p.1 * (z * (v p : ℂ))) i

/-- **Scheme-theoretic formal-arc → 1-variable `ratShift` Taylor conjugation:**
along a holomorphic line `arc(z) = C.point (realImage (-γ) + s₀ · z v)` and its conjugate
`arc'(z) = C'.point (realImage (-γ') + t₁ · z (v ∘ e⁻¹))` represented by formal arcs
`t_arc, t_arc' : Spec (of (PowerSeries ℂ)) ⟶ M.X` (e.g. from `SignedOrdinaryDoubling.IsTaylorArc`),
if `specMap (PowerSeries.map σ₁) ≫ t_arc = t_arc'` and the signed basis-and-shift factor
`signedLineFactor` conjugates under `σ₁`, then the 1-variable `ratShift` Taylor series of
`C.sectionFunction S` conjugates under `σ₁` to that of `C'.sectionFunction S`. -/
theorem taylorAtZero_ratShift_eq_of_formalArc
    {L E E' : Type} [Field L] [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    {ι : L →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 L)))}
    {S : M.chart → PointFn M.X} (hS : M.line.IsSection S)
    (C : SignedCharts ι M E) (σ₁ : ℂ ≃+* ℂ) (C' : SignedCharts (σ₁.toRingHom.comp ι) M E')
    (e : InfinitePlace E ≃ InfinitePlace E')
    (s₀ : InfinitePlace E → ℂ) (t₁ : InfinitePlace E' → ℂ)
    (γ : Unit → E) (γ' : Unit → E') (v : InfinitePlace E × Unit → ℕ)
    {i : M.chart}
    (t_arc t_arc' : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ M.X)
    (ht_lands : LandsIn t_arc (M.line.opens i))
    (ht_eq : S i _ t_arc = taylorAtZero fun z : ℂ ↦
      S i _ (C.point (realImage (-γ) + fun p ↦ s₀ p.1 * (z * (v p : ℂ)))))
    (ht'_eq : S i _ t_arc' = taylorAtZero fun z : ℂ ↦
      S i _ (C'.point (realImage (-γ') +
        fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))))
    (h_arc_conj : specMap (PowerSeries.map (σ₁ : ℂ →+* ℂ)) ≫ t_arc = t_arc')
    (h_hol_S : AnalyticAt ℂ (fun z : ℂ ↦ S i _ (C.point (realImage (-γ) +
      fun p ↦ s₀ p.1 * (z * (v p : ℂ))))) 0)
    (h_hol_S' : AnalyticAt ℂ (fun z : ℂ ↦ S i _ (C'.point (realImage (-γ') +
      fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ))))) 0)
    (h_near : ∀ᶠ z in nhds (0 : ℂ),
      LandsIn (C.point (realImage (-γ) + fun p ↦ s₀ p.1 * (z * (v p : ℂ)))) (M.line.opens i))
    (h_near' : ∀ᶠ z in nhds (0 : ℂ),
      LandsIn (C'.point (realImage (-γ') +
        fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))) (M.line.opens i))
    (h_factor_hol : AnalyticAt ℂ (signedLineFactor C s₀ γ v i) 0)
    (h_factor_hol' : AnalyticAt ℂ (signedLineFactor C' t₁ γ' (fun q ↦ v (e.symm q.1, q.2)) i) 0)
    (h_factor_conj :
      (taylorAtZero (signedLineFactor C s₀ γ v i)).map (σ₁ : ℂ →+* ℂ) =
        taylorAtZero (signedLineFactor C' t₁ γ' (fun q ↦ v (e.symm q.1, q.2)) i)) :
    (taylorAtZero (fun z : ℂ ↦
        ratShift (-γ) (C.sectionFunction S) (fun p ↦ s₀ p.1 * (z * (v p : ℂ))))).map
        (σ₁ : ℂ →+* ℂ) =
      taylorAtZero (fun z : ℂ ↦
        ratShift (-γ') (C'.sectionFunction S)
          (fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))) := by
  have hs := hS.1 i (CommRingCat.ofHom (PowerSeries.map (σ₁ : ℂ →+* ℂ))) t_arc ht_lands
  change S i _ (specMap (PowerSeries.map (σ₁ : ℂ →+* ℂ)) ≫ t_arc) =
    (S i _ t_arc).map (σ₁ : ℂ →+* ℂ) at hs
  rw [h_arc_conj, ht_eq, ht'_eq] at hs
  have h_germ :
      (fun z : ℂ ↦ ratShift (-γ) (C.sectionFunction S) (fun p ↦ s₀ p.1 * (z * (v p : ℂ)))) =ᶠ[nhds 0]
      fun z : ℂ ↦
        signedLineFactor C s₀ γ v i z *
        S i _ (C.point (realImage (-γ) + fun p ↦ s₀ p.1 * (z * (v p : ℂ)))) := by
    refine h_near.mono fun z hz ↦ ?_
    dsimp only
    rw [ratShift, RealComplexForm.thetaShift_apply,
      add_comm (fun p ↦ s₀ p.1 * (z * (v p : ℂ))) (realImage (-γ)),
      C.sectionFunction_eq hS hz, signedLineFactor, mul_assoc]
  have h_germ' :
      (fun z : ℂ ↦ ratShift (-γ') (C'.sectionFunction S)
          (fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))) =ᶠ[nhds 0]
      fun z : ℂ ↦
        signedLineFactor C' t₁ γ' (fun q ↦ v (e.symm q.1, q.2)) i z *
        S i _ (C'.point (realImage (-γ') +
          fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))) := by
    refine h_near'.mono fun z hz ↦ ?_
    dsimp only
    rw [ratShift, RealComplexForm.thetaShift_apply,
      add_comm (fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ))) (realImage (-γ')),
      C'.sectionFunction_eq hS hz, signedLineFactor, mul_assoc]
  rw [New.MarkedFrame.taylorAtZero_eq_of_germ h_germ, taylorAtZero_mul h_factor_hol h_hol_S,
    New.MarkedFrame.taylorAtZero_eq_of_germ h_germ', taylorAtZero_mul h_factor_hol' h_hol_S',
    map_mul, h_factor_conj, hs]

open scoped Classical nonZeroDivisors in
/-- **Full `SignedCharts` + 1-variable `ℕ`-direction `ratShift` Taylor reduction of
`ERH.ConjugateDatum.eventually_hasOneSidedConjugateDatum_of_actualClass_yuanZhang_and_cubicalSections`:**
eliminates ALL finite-adelic variables `x : Unit → 𝔸f (P.E s)`, ALL multivariate jet-conjugation
predicates `Space.IsJetConjugateToPi`, AND both finite-part witnesses `(F₁, F₂)` from `h_act`,
reducing `h_act` directly to conjugate `SignedCharts` on the SAME integral cubical model
`(sections s).model` with 1-variable `ℕ`-direction `ratShift` Taylor conjugation at rational
torsion points `γ : Unit → P.E s` (for Team E #10 = E23, E7, E21, E22 & Team Conjugate Datum). -/
theorem eventually_hasOneSidedConjugateDatum_of_signedCharts_yuanZhang_and_cubicalSections
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k}
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (sections : ∀ s : ℕ,
      ERH.VacuumDescent.CubicalFibreModel.ThetaModelSection P s (TM s) (H P.vacuumBottomCMType))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {h_mark : ∀ Φ : P.BottomCMType, Φ.1 → ℝ}
    (hMark : ERH.YuanZhangMarked P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))) h_mark)
    (Φ_bot : P.BottomCMType) (τ_bot : Φ_bot.1)
    (hμ_mark : ∀ (s : ℕ) (τ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * h_mark Φ_bot τ_bot + Real.log (NumberField.rootDiscr (P.E s) / NumberField.rootDiscr P.F))
    (h_act_charts : ∀ (s : ℕ) (σ : ℂ ≃+* ℂ),
      ∃ (σ₁ : ℂ ≃+* ℂ),
        (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
        let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
        let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
        let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
        ∀ (W₁ W₂ : WeilData E'),
          letI := W₁
          (∀ z : 𝔸f (P.E s),
            σ₁ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) →
          (∀ z : 𝔸f (P.E s),
            σ' (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₂ z) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ₁ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) →
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ' (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₂ _ x) →
          (∀ w : InfinitePlace E',
            ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) →
          ∃ (t₁ t₂ : InfinitePlace E' → ℂ)
            (C₁' : SignedCharts (σ₁.toRingHom.comp (TM s).K.val.toRingHom) (sections s).model E')
            (C₂' : @SignedCharts (TM s).K _ (σ'.toRingHom.comp (TM s).K.val.toRingHom)
              (sections s).model E' _ _ W₂),
            (∀ τ, t₁ τ ≠ 0) ∧ (∀ τ, t₂ τ ≠ 0) ∧
            (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
              μ_emb s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom τ) ∧
            (∀ τ : P.Φ s,
              (μ_emb s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom τ +
                μ_emb s (starRingAut.toRingHom.comp
                  (σ.toRingHom.comp (F s).val.toRingHom)).toRatAlgHom τ) / 2 ≤
                Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
            (∀ γ : Unit → P.E s, ∃ U ∈ nhds (finiteImage (E := P.E s) γ : Unit → 𝔸f E'),
              ∀ γ' : Unit → E', finiteImage γ' ∈ U → ∀ v : P.Φ s × Unit → ℕ,
                (taylorAtZero (fun z : ℂ ↦
                    ratShift (-γ) ((sections s).chart.sectionFunction (sections s).S)
                      (fun p ↦ (TM s).s_upper p.1 * (z * (v p : ℂ))))).map (σ₁ : ℂ →+* ℂ) =
                  taylorAtZero (fun z : ℂ ↦
                    ratShift (-γ') (C₁'.sectionFunction (sections s).S)
                      (fun q ↦ t₁ q.1 * (z * (v (e.symm q.1, q.2) : ℂ))))) ∧
            (letI := W₂; ∀ γ : Unit → P.E s, ∃ U ∈ nhds (finiteImage (E := P.E s) γ : Unit → 𝔸f E'),
              ∀ γ' : Unit → E', finiteImage γ' ∈ U → ∀ v : P.Φ s × Unit → ℕ,
                (taylorAtZero (fun z : ℂ ↦
                    ratShift (-γ) ((sections s).chart.sectionFunction (sections s).S)
                      (fun p ↦ (TM s).s_upper p.1 * (z * (v p : ℂ))))).map (σ' : ℂ →+* ℂ) =
                  taylorAtZero (fun z : ℂ ↦
                    ratShift (-γ') (C₂'.sectionFunction (sections s).S)
                      (fun q ↦ t₂ q.1 * (z * (v (e.symm q.1, q.2) : ℂ)))))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine eventually_hasOneSidedConjugateDatum_of_actualClass_yuanZhang_and_cubicalSections
    TM J hJ H hAvg sections F μ_emb hMark Φ_bot τ_bot hμ_mark fun s σ ↦ ?_
  obtain ⟨σ₁, hσ₁, h_charts⟩ := h_act_charts s σ
  refine ⟨σ₁, hσ₁, fun W₁ W₂ hsd₁ hsd₂ hsemi₁ hsemi₂ hrate₁ ↦ ?_⟩
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ₁).toPlaceEmbedding
  let σ' : ℂ ≃+* ℂ := starRingAut * σ₁ * starRingAut
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ₁
  let : WeilData E' := W₁
  obtain ⟨t₁, t₂, C₁', C₂', ht₁, ht₂, hμ₁, hμ₂, hrat₁, hrat₂⟩ :=
    h_charts W₁ W₂ hsd₁ hsd₂ hsemi₁ hsemi₂ hrate₁
  have hvac_eq : (sections s).chart.sectionFunction (sections s).S =
      (TM s).a • (stdSpace (P.E s) Unit).entireTheta (stdSpace (P.E s) Unit).vacElem :=
    (sections s).vacuum_eq
  obtain ⟨F₁, hF₁_mem, hJ₁⟩ :=
    exists_finitePart_isJetConjugateToPi_of_signedCharts_nat_lineTaylor
      (sections s).section_mem (sections s).chart σ₁ C₁' (TM s).ha_ne hvac_eq e (TM s).s_upper t₁
      (β := AddMonoidHom.id (𝔸f (P.E s))) continuous_id hrat₁
  obtain ⟨F₂, hF₂_mem, hJ₂⟩ :=
    @exists_finitePart_isJetConjugateToPi_of_signedCharts_nat_lineTaylor
      (TM s).K (P.E s) E' _ _ _ _ _ _ W₂ (TM s).K.val.toRingHom (sections s).model (sections s).S
      (sections s).section_mem (sections s).chart σ' C₂' (TM s).a (TM s).ha_ne hvac_eq e
      (TM s).s_upper t₂ (AddMonoidHom.id (𝔸f (P.E s))) continuous_id hrat₂
  exact ⟨t₁, t₂, F₁, F₂, ht₁, ht₂, hμ₁, hμ₂, hF₁_mem, hF₂_mem, hJ₁, hJ₂⟩

end ERH.ConjugateDatum

namespace ERH.FirstMapVacuumBound

open Complex NumberField CategoryTheory AlgebraicGeometry New New.Space New.WeilData Fintype
open scoped Classical nonZeroDivisors

/-- **Profile-uniform, model-free eventual `ERH.HasOneSidedConjugateDatum` directly from
non-vacuous `RawOneSidedCMThetaConjugation` (`∃ W`) + `hμ_avg`:**
consumes `ERH.FirstMapVacuumBound.exists_firstMap_torsionBound` (self-bootstrapped from
`carbon-17`'s `P.HasIntegralVacuum` at stage `0` + Lagrange 4-square tight frame +
algebraic-integer log-mean positivity) and `ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_rawShimura`
for **every** `S : P.SourceProfile`, with **zero** `ERH.ThetaModel`, **zero** `h_prim`, **zero**
`ThetaModelSection`, **zero** `SerreTensorHeight`, and **zero** archimedean stage-bound hypotheses.
Matches `ERH.main`'s exact `h_conj` quantifier structure over stages, embeddings, and translated jets. -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (S : P.SourceProfile)
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_avg : ∀ s : ℕ, s₁ ≤ s → ∀ τ : P.Φ s,
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) = -Real.log (P.bigOmega s))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  obtain ⟨s₁', hs₁'⟩ := exists_firstMap_torsionBound P
  refine ⟨max s₁' s₁, fun s hs ↦ ?_⟩
  have hs₁'_le : s₁' ≤ s := (le_max_left s₁' s₁).trans hs
  have hs₁_le : s₁ ≤ s := (le_max_right s₁' s₁).trans hs
  obtain ⟨K_v, _, M_v, hM_v_avg, h_tor_v⟩ := hs₁' s hs₁'_le
  let F_tot : IntermediateField ℚ ℂ := F s ⊔ K_v
  have _ : NumberField F_tot :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup (F s) K_v }
  have hle_F : F s ≤ F_tot := le_sup_left
  have hle_K : K_v ≤ F_tot := le_sup_right
  let μ_tot : (F_tot →ₐ[ℚ] ℂ) → P.Φ s → ℝ :=
    fun emb τ ↦ μ_emb s (emb.comp (IntermediateField.inclusion hle_F)) τ
  let M_tot : (F_tot →ₐ[ℚ] ℂ) → ℕ → ℝ :=
    fun emb C ↦ M_v (emb.comp (IntermediateField.inclusion hle_K)) C
  have hcomp_F (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_F) =
        (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hcomp_K (σ : ℂ ≃+* ℂ) :
      (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom.comp (IntermediateField.inclusion hle_K) =
        (σ.toRingHom.comp K_v.val.toRingHom).toRatAlgHom :=
    AlgHom.ext fun _ ↦ rfl
  have hM_tot_avg (C : ℕ) :
      avgOverComplexEmbs F_tot (fun emb ↦ M_tot emb C) ≤ P.constantBound * (P.q₁ s * C + 1) ^ 2 := by
    rw [avgOverComplexEmbs_comap hle_K (fun emb ↦ M_v emb C)]
    exact hM_v_avg C
  have hμ_tot_eq (τ : P.Φ s) :
      avgOverComplexEmbs F_tot (fun emb ↦ μ_tot emb τ) = -Real.log (P.bigOmega s) := by
    rw [avgOverComplexEmbs_comap hle_F (fun emb ↦ μ_emb s emb τ)]
    exact hμ_avg s hs₁_le τ
  have h_raw_tot : ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) F_tot μ_tot := by
    intro σ
    obtain ⟨π₀, b₀, W_raw, h1, h2, h3, h4, h5, t_raw, ht_raw, hμ_raw, hJ_raw⟩ := h_raw s hs₁_le σ
    refine ⟨π₀, b₀, W_raw, h1, h2, h3, h4, h5, t_raw, ht_raw, fun τ ↦ ?_, hJ_raw⟩
    simpa only [μ_tot, hcomp_F σ] using hμ_raw τ
  have h_torsion_tot : P.HasIntegralVacuum → ∀ σ : ℂ ≃+* ℂ, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      (∀ γ : Unit → P.E s,
        ‖σ (ratShift γ (P.vacuumScale s • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ M₁) ∧
      ∀ C : ℕ, M₁ ^ C *
        Real.exp (((Core.numInfPlaces (P.E s) : ℝ) * C + 1 / 2) *
          Real.log (1 / (1 - Real.exp (-ERH.VacuumDescent.uniformGaussianRate P / 4)))) ≤
        Real.exp (M_tot (σ.toRingHom.comp F_tot.val.toRingHom).toRatAlgHom C) := by
    intro h_vac σ
    simpa only [M_tot, hcomp_K σ] using h_tor_v h_vac σ
  let inc : F_tot →ₐ[ℚ] conjClosure F_tot := IntermediateField.inclusion (le_conjClosure F_tot)
  exact ⟨conjClosure F_tot, inferInstance,
    fun emb τ ↦ μ_tot (emb.comp inc) τ,
    fun emb C ↦ M_tot (emb.comp inc) C,
    fun τ ↦ (avgOverComplexEmbs_comap (le_conjClosure F_tot)
      (fun emb ↦ μ_tot emb τ)).trans (hμ_tot_eq τ),
    fun C ↦ (avgOverComplexEmbs_comap (le_conjClosure F_tot)
      (fun emb ↦ M_tot emb C)).le.trans (hM_tot_avg C),
    ERH.ConjugateDatum.hasOneSidedConjugateDatumAt_of_rawShimura (S.ne_zero s)
      (fun τ ↦ (hμ_tot_eq τ).ge) h_torsion_tot h_raw_tot⟩

/-- **Profile-uniform, model-free eventual `ERH.HasOneSidedConjugateDatum` from
`RawOneSidedCMThetaConjugation` (`∃ W`) + `detHeight` + `YuanZhangAveraged`:**
directly feeds `ERH.main_of_thetaModel_cubicalSections` (`EndpointInputs.lean`), decoupling
`h_conj` completely from `h_prim`, `TM.torsion_readings`, `TM.frame`, and `StageConjugateBound`. -/
theorem eventually_hasOneSidedConjugateDatum_of_rawShimura_and_detHeight
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (S : P.SourceProfile)
    (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : P.BottomCMType → ERH.VacuumDescent.SerreTensorHeight P.F)
    (hAvg : ERH.YuanZhangAveraged P (fun Φ ↦
      (H Φ).height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F))))
    (F : ℕ → IntermediateField ℚ ℂ) [∀ s, NumberField (F s)]
    (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    {s₁ : ℕ}
    (hμ_const : ∀ s : ℕ, s₁ ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂))
    (hμ_det : ∀ s : ℕ, s₁ ≤ s →
      ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        2 * (H P.vacuumBottomCMType).height
            (ModuleCat.of (𝓞 P.F) (ERH.VacuumDescent.halfIdealModule P s)) +
          (1 / 2 : ℝ) * Real.log ((NumberField.discr (P.E s)).natAbs : ℝ) -
          (Module.finrank P.F (P.E s) : ℝ) / 2 *
            Real.log (((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)))
    (h_raw : ∀ s : ℕ, s₁ ≤ s →
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (F s) (μ_emb s)) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) :=
  eventually_hasOneSidedConjugateDatum_of_rawShimura S F μ_emb
    (fun s hs τ ↦ ERH.ConjugateDatum.avgOverComplexEmbs_eq_neg_log_bigOmega_of_detHeight P s
      (μ_emb s) J hJ H hAvg (hμ_const s hs) (hμ_det s hs) τ)
    h_raw

/-- **Unconditional `k = ℚ` non-vacuity check:** `exists_firstMap_allowance_of_hasIntegralVacuum`
instantiates unconditionally on `P.hasIntegralVacuum_rat` for every `P : Parameters ℚ`. -/
theorem exists_firstMap_allowance_rat (P : Parameters ℚ) :
    ∃ s₁ : ℕ, ∀ s : ℕ, s₁ ≤ s →
      ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (_ : IsGalois ℚ K')
        (M_emb : (K' →ₐ[ℚ] ℂ) → ℕ → ℝ),
        (∀ C : ℕ, avgOverComplexEmbs K' (fun η ↦ M_emb η C) ≤
          P.constantBound * ((P.q₁ s : ℝ) * (C : ℝ) + 1) ^ 2) ∧
        ∀ (σ : ℂ ≃+* ℂ)
          {E' : Type} [Field E'] [CMType E'] [WeilData E']
          (φE : P.E s ≃+* E') {σ₁ : ℂ ≃+* ℂ}
          (_ : ∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖)
          (e : P.Φ s ≃ InfinitePlace E')
          (b : (Ô E')ˣ)
          {a_rate : ℝ} (_ : ERH.VacuumDescent.uniformGaussianRate P ≤ a_rate)
          (_ : ∀ w : InfinitePlace E', a_rate ≤ Real.pi * (Φ w (WeilData.j : E')).im)
          {m : Type} [Fintype m] [DecidableEq m] {ε : m → ℤˣ}
          (W : Space (P.E s) m ε) [W.IsStd] (W' : Space E' m ε) [W'.IsStd]
          {s₀ : P.Φ s → ℂ} {t : InfinitePlace E' → ℂ}
          {Λ : 𝒮 W →ₛₗ[(σ₁ : ℂ →+* ℂ)] 𝒮 W'}
          (_ : W.IsJetConjugationToPi W' (σ₁ : ℂ →+* ℂ) e s₀ t
            ((AddMonoidHom.mulLeft b.val.val).comp (adeleMap φE.toRingHom).toAddMonoidHom) Λ)
          (x : m → 𝔸f (P.E s)) (g : Gf (P.E s) m) (y : m → 𝔸 E'),
          ‖Λ (W.ϱ (finVec x) (W.ω (1, g) (P.intVacuum W))) y‖ ≤
            Real.exp (M_emb (σ.toRingHom.comp K'.val.toRingHom).toRatAlgHom (card m)) :=
  exists_firstMap_allowance_of_hasIntegralVacuum P.hasIntegralVacuum_rat

end ERH.FirstMapVacuumBound

namespace ERH.CyclicLieLattice

open New NumberField

/-- **Endpoint `h_conj_yz` witness tied directly to the model's own objects (`EF-PLAN-001` Cycle 147):**
given `M_bot : ERH.BottomCMModelFamily P`, eventual stage cyclic eigen-chart models
`E_s : ∀ s, s₁ ≤ s → StageCyclicEigenModel P s M_bot`, and **ONLY** the single reciprocity conjunct
`h_raw : ∀ s (hs : s₁ ≤ s), RawOneSidedCMThetaConjugation P s (S.val s) (E_s s hs).L (E_s s hs).scaleTable`,
produces the exact 3-conjunct `h_conj_yz` witness of `EndpointInputs.ERH.main_of_thetaModel_cubicalSections`,
discharging BOTH the averaged-equality conjunct (`hμ_const`, `C/END-21`) AND the height-sum conjunct
(`hμ_det`, `C/END-22`) directly from `E_s`! -/
theorem exists_h_conj_yz_of_stageCyclicEigenModel
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (S : P.SourceProfile)
    (M_bot : ERH.BottomCMModelFamily P)
    (s₁ : ℕ) (E_s : ∀ s : ℕ, s₁ ≤ s → StageCyclicEigenModel P s M_bot)
    (h_raw : ∀ (s : ℕ) (hs : s₁ ≤ s),
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s)
        (E_s s hs).L (E_s s hs).scaleTable) :
    ∃ (F : ℕ → IntermediateField ℚ ℂ) (_ : ∀ s, NumberField (F s))
      (μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
      (s₁' : ℕ),
      (∀ s : ℕ, s₁' ≤ s → ∀ (τ₁ τ₂ : P.Φ s),
        avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₁) =
          avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ₂)) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ∑ τ : P.Φ s, avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
          2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s) ∧
      (∀ s : ℕ, s₁' ≤ s →
        ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s) (F s) (μ_emb s)) := by
  let F : ℕ → IntermediateField ℚ ℂ := fun s ↦
    if hs : s₁ ≤ s then (E_s s hs).L else (E_s s₁ le_rfl).L
  have hNF : ∀ s : ℕ, NumberField (F s) := fun s ↦ by
    by_cases hs : s₁ ≤ s
    · let e : (E_s s hs).L ≃ₐ[ℚ] F s := IntermediateField.equivOfEq (by simp [F, hs])
      have : FiniteDimensional ℚ (F s) := e.toLinearEquiv.finiteDimensional
      exact {}
    · let e : (E_s s₁ le_rfl).L ≃ₐ[ℚ] F s := IntermediateField.equivOfEq (by simp [F, hs])
      have : FiniteDimensional ℚ (F s) := e.toLinearEquiv.finiteDimensional
      exact {}
  let μ_emb : ∀ s : ℕ, (F s →ₐ[ℚ] ℂ) → P.Φ s → ℝ := fun s ↦
    if hs : s₁ ≤ s then
      fun emb τ ↦ (E_s s hs).scaleTable
        (emb.comp (IntermediateField.equivOfEq (show (E_s s hs).L = F s by simp [F, hs])).toAlgHom) τ
    else fun _ _ ↦ 0
  have hμ_avg_eq (s : ℕ) (hs : s₁ ≤ s) (τ : P.Φ s) :
      letI : NumberField (F s) := hNF s
      avgOverComplexEmbs (F s) (fun emb ↦ μ_emb s emb τ) =
        avgOverComplexEmbs (E_s s hs).L (fun emb ↦ (E_s s hs).scaleTable emb τ) := by
    let : NumberField (F s) := hNF s
    have hEq : (E_s s hs).L = F s := by simp [F, hs]
    let eEq : (E_s s hs).L ≃ₐ[ℚ] F s := IntermediateField.equivOfEq hEq
    let eEmb : (F s →ₐ[ℚ] ℂ) ≃ ((E_s s hs).L →ₐ[ℚ] ℂ) :=
      { toFun := fun emb ↦ emb.comp eEq.toAlgHom
        invFun := fun emb ↦ emb.comp eEq.symm.toAlgHom
        left_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp
        right_inv := fun emb ↦ AlgHom.ext fun x ↦ by simp }
    have hfun : (fun emb : F s →ₐ[ℚ] ℂ ↦ μ_emb s emb τ) =
        fun emb ↦ (E_s s hs).scaleTable (eEmb emb) τ := by
      ext emb; simp [μ_emb, hs, eEmb, eEq]
    dsimp only [avgOverComplexEmbs]
    rw [hfun, Equiv.sum_comp eEmb (fun emb ↦ (E_s s hs).scaleTable emb τ),
      LinearEquiv.finrank_eq eEq.toLinearEquiv]
  refine ⟨F, hNF, μ_emb, s₁, fun s hs τ₁ τ₂ ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hμ_avg_eq s hs τ₁, hμ_avg_eq s hs τ₂]
    exact (E_s s hs).hμ_const τ₁ τ₂
  · rw [Finset.sum_congr rfl fun τ _ ↦ hμ_avg_eq s hs τ]
    exact (E_s s hs).hμ_det
  · intro σ
    obtain ⟨π₀, b₀, W_raw, h1, h2, h3, h4, h5, t_raw, ht_raw, hμ_raw, hJ_raw⟩ := h_raw s hs σ
    refine ⟨π₀, b₀, W_raw, h1, h2, h3, h4, h5, t_raw, ht_raw, fun τ ↦ ?_, hJ_raw⟩
    have hEq : (E_s s hs).L = F s := by simp [F, hs]
    have hcomp :
        ((σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom).comp
          (IntermediateField.equivOfEq hEq).toAlgHom =
        (σ.toRingHom.comp (E_s s hs).L.val.toRingHom).toRatAlgHom :=
      AlgHom.ext fun x ↦ rfl
    have hval : μ_emb s (σ.toRingHom.comp (F s).val.toRingHom).toRatAlgHom τ =
        (E_s s hs).scaleTable (σ.toRingHom.comp (E_s s hs).L.val.toRingHom).toRatAlgHom τ := by
      simp only [μ_emb, dite_eq_left hs]
      rw [hcomp]
    rw [hval]
    exact hμ_raw τ

/-- **End-to-end model-tied `ERH.HasOneSidedConjugateDatum` (`EF-PLAN-001` Cycle 147, ZERO free
`F`, ZERO free `μ_emb`, ZERO `hμ_const`, ZERO `hμ_det`, ZERO `h_int`, ZERO `h_idx`, 100% Record-92-free!):**
ties `F` and `μ_emb` directly to `StageCyclicEigenModel` (`E_s`) and `M_bot : BottomCMModelFamily`,
leaving ONLY the single reciprocity conjunct `h_raw : RawOneSidedCMThetaConjugation` assumed! -/
theorem eventually_hasOneSidedConjugateDatum_of_stageCyclicEigenModel_and_rawShimura
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} (S : P.SourceProfile)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (s₁ : ℕ) (E_s : ∀ s : ℕ, s₁ ≤ s → StageCyclicEigenModel P s M_bot)
    (h_raw : ∀ (s : ℕ) (hs : s₁ ≤ s),
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (S.val s)
        (E_s s hs).L (E_s s hs).scaleTable) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (S.val s) := by
  obtain ⟨F, hNF, μ_emb, s₁', hμ_const, hμ_det, h_raw'⟩ :=
    exists_h_conj_yz_of_stageCyclicEigenModel S M_bot s₁ E_s h_raw
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura S F μ_emb
    (fun s hs τ ↦ ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s M_bot hAvg (μ_emb s) (hμ_const s hs) (hμ_det s hs) τ)
    h_raw'

end ERH.CyclicLieLattice

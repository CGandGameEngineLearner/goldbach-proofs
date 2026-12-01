import New.Derivatives.Vacuum.RatFieldThreeTangentBasis
import New.Derivatives.Vacuum.GeneralThetaModel
import New.Derivatives.Vacuum.ThetaModelOfRankOneFrame
import New.Derivatives.Sharpness.ProductJetFrame

/-!
# General-`k` Field 3 (`level`) for `ERH.ThetaModel`

Generalises the zero-scheme Field 3 (`level`) machinery of `RatFieldThreeTangentBasis.lean` and
`StandardDataProducts.lean` from `k = ℚ` to **every totally real number field `k`** and **arbitrary
per-place source profile `s_upper : P.Φ s → ℂ`**:

1. **Per-place Theorem A (`exists_cubic_tangent_basis_of_degreeN_unit_jacobian_profile`):**
   upgrades `exists_cubic_tangent_basis_of_degreeN_unit_jacobian` on ANY principally polarized
   complex torus `(V / L, H₁, χ₁)` from a single scalar `s_unit : ℂ` to an arbitrary nonzero
   per-place profile `s_prof : X → ℂ` via diagonal coordinate transport `z ↦ fun σ ↦ s_prof σ * z σ`.
2. **General-torus degree-`q` cube-monomial jet surjectivity
   (`exists_degreeQ_monomial_jet_surj_of_cubic_tangent_basis`):**
   from a cubic tangent basis `s₀, s_dir τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3)` with `p`-adic unit
   scaled Jacobian and a degree-`1` section `Θ₁` with `thetaNorm = 1`, constructs for every
   `q ≥ 3 * D + 2` explicit sections `M β ∈ (q • H₁).thetaSpace (χ₁ ^ q)` (`thetaNorm ≤ 1`) whose
   `D`-truncated Taylor jets at `s_prof` span all integral monomials over `valRingCp p` (zero
   schemes, zero cohomology).
3. **General-`k` tower pullback of Theorem B (`exists_tower_degreeN_sections_unit_jacobian_of_host`
   & `exists_cubic_tangent_basis_of_host`):**
   for EVERY totally real `k`, stage `s`, and prime ideal `𝔮 ⊆ 𝓞 P.F` with `𝔮 * starIdeal 𝔮 = (q)`
   (`q ≠ p`, `¬ p ∣ P.q₁ s`, `¬ (p : ℤ) ∣ NumberField.discr k`), pulls a stage-independent host
   tangent datum on `ℂ ^ InfinitePlace k` up the cyclotomic tower along the `P.q₁ s` row-frame maps
   `A_j`, proving the exact block-Vandermonde unit-determinant identity for per-place profile
   `t σ * σ_host (P.placeRow s σ)` and feeding it directly into per-place Theorem A.
4. **General-`k` 1-copy → 12-copy Field 3 equality, mixed-row `β` valuation dichotomy, per-place
   unit-rescaling, and unified `ERH.ThetaModel.ofHostFrameAndOneCopyLevel` constructor.**
-/

noncomputable section

namespace New

section PerPlaceProfileTangentBasis

open Complex NNReal ThetaTori ThetaTori.LatticeForm Submodule

/-- Diagonal continuous `ℂ`-linear equivalence scaling coordinate `σ` by `s_prof σ ≠ 0`. -/
private def diagScale {X : Type} [Fintype X] (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0) :
    (X → ℂ) ≃L[ℂ] (X → ℂ) where
  toFun z σ := s_prof σ * z σ
  invFun z σ := (s_prof σ)⁻¹ * z σ
  map_add' x y := funext fun σ ↦ mul_add (s_prof σ) (x σ) (y σ)
  map_smul' c x := funext fun σ ↦ by simp [mul_left_comm]
  left_inv z := funext fun σ ↦ inv_mul_cancel_left₀ (hs σ) (z σ)
  right_inv z := funext fun σ ↦ mul_inv_cancel_left₀ (hs σ) (z σ)
  continuous_toFun := continuous_pi fun σ ↦ continuous_const.mul (continuous_apply σ)
  continuous_invFun := continuous_pi fun σ ↦ continuous_const.mul (continuous_apply σ)

private lemma diagScale_apply {X : Type} [Fintype X] (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0)
    (z : X → ℂ) (σ : X) : diagScale s_prof hs z σ = s_prof σ * z σ := rfl

private lemma diagScale_symm_apply {X : Type} [Fintype X] (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0)
    (z : X → ℂ) (σ : X) : (diagScale s_prof hs).symm z σ = (s_prof σ)⁻¹ * z σ := rfl

private lemma diagScale_single {X : Type} [Fintype X] [DecidableEq X]
    (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0) (σ : X) (t : ℂ) :
    diagScale s_prof hs (Pi.single σ t) = Pi.single σ (s_prof σ * t) := by
  ext τ
  rw [diagScale_apply]
  by_cases h : τ = σ
  · subst h; simp
  · simp [h]

private lemma diagScale_symm_single {X : Type} [Fintype X] [DecidableEq X]
    (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0) (σ : X) (t : ℂ) :
    (diagScale s_prof hs).symm (Pi.single σ t) = Pi.single σ ((s_prof σ)⁻¹ * t) := by
  ext τ
  rw [diagScale_symm_apply]
  by_cases h : τ = σ
  · subst h; simp
  · simp [h]

private lemma pullForm_diagScale_riemannForm {X : Type} [Fintype X]
    (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0) (B : RealComplexForm (X → ℂ)) (u v : X → ℂ) :
    RealComplexForm.riemannForm (RealComplexForm.pullForm (diagScale s_prof hs : (X → ℂ) →L[ℂ] (X → ℂ)) B) u v =
      B.riemannForm (diagScale s_prof hs u) (diagScale s_prof hs v) := by
  rw [riemannForm_def, riemannForm_def,
    RealComplexForm.pullForm_apply_apply, RealComplexForm.pullForm_apply_apply]
  rfl

private lemma isFullRankLattice_comap_diagScale {X : Type} [Fintype X]
    {L : Submodule ℤ (X → ℂ)} [IsFullRankLattice L]
    (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0) :
    IsFullRankLattice (L.comap ((diagScale s_prof hs).toLinearMap.restrictScalars ℤ)) := by
  let e : (X → ℂ) ≃L[ℝ] (X → ℂ) := (diagScale s_prof hs).restrictScalars ℝ
  let L' : Submodule ℤ (X → ℂ) := L.comap ((diagScale s_prof hs).toLinearMap.restrictScalars ℤ)
  have hL'_eq : (L' : Set (X → ℂ)) = e.symm '' (L : Set (X → ℂ)) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      Set.mem_image, L', e]
    constructor
    · intro hx; exact ⟨diagScale s_prof hs x, hx, (diagScale s_prof hs).symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  have h_disc : DiscreteTopology L' := by
    have h_inv_mem (y : L) : e.symm y.1 ∈ L' := by
      change diagScale s_prof hs ((diagScale s_prof hs).symm y.1) ∈ L
      rw [(diagScale s_prof hs).apply_symm_apply]; exact y.2
    let φ : L' ≃ₜ L :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, h_inv_mem y⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦ x.2)
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk h_inv_mem }
    exact discreteTopology_iff_isOpen_singleton.2 fun x ↦ by
      have h1 : IsOpen (φ ⁻¹' {φ x}) := (isOpen_discrete {φ x}).preimage φ.continuous
      have h2 : φ ⁻¹' {φ x} = {x} := by ext y; simp [φ.injective.eq_iff]
      rwa [h2] at h1
  have h_span : Submodule.span ℝ (L' : Set (X → ℂ)) = ⊤ := by
    rw [hL'_eq]
    change Submodule.span ℝ ((e.symm.toLinearEquiv.toLinearMap : (X → ℂ) →ₗ[ℝ] (X → ℂ)) '' (L : Set (X → ℂ))) = ⊤
    rw [← Submodule.map_span, IsZLattice.span_top (K := ℝ) (L := L), Submodule.map_top,
      LinearEquiv.range]
  have : DiscreteTopology L' := h_disc
  have : IsZLattice ℝ L' := { span_top := h_span }
  exact { toDiscreteTopology := h_disc, toIsZLattice := inferInstance }

private lemma hasMultiplicativeNorm_comap_diagScale {X : Type} [Fintype X]
    {L : Submodule ℤ (X → ℂ)} {v : Valuation ℂ ℝ≥0}
    (h_mult : HasMultiplicativeNorm v L)
    (s_prof : X → ℂ) (hs : ∀ σ, s_prof σ ≠ 0) :
    HasMultiplicativeNorm v (L.comap ((diagScale s_prof hs).toLinearMap.restrictScalars ℤ)) := by
  let D := diagScale s_prof hs
  let L' : Submodule ℤ (X → ℂ) := L.comap (D.toLinearMap.restrictScalars ℤ)
  have h_tor_iff (x : X → ℂ) : x ∈ torsionPoints L' ↔ D x ∈ torsionPoints L := by
    constructor
    · rintro ⟨n, hn, hnx⟩
      refine ⟨n, hn, ?_⟩
      rw [← map_nsmul]; exact hnx
    · rintro ⟨n, hn, hnx⟩
      refine ⟨n, hn, ?_⟩
      change D (n • x) ∈ L
      rw [map_nsmul]; exact hnx
  let eTor : torsionPoints L' ≃ torsionPoints L :=
    { toFun := fun x ↦ ⟨D x.1, (h_tor_iff x.1).1 x.2⟩
      invFun := fun y ↦ ⟨D.symm y.1, (h_tor_iff _).2 (by rw [D.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (D.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (D.apply_symm_apply y.1) }
  have h_size_push {B' : LatticeForm L'} {φ : torsionPoints L' → ℝ≥0} (hφ : φ ∈ B'.sizes v) :
      ∃ B : LatticeForm L, φ ∘ eTor.symm ∈ B.sizes v := by
    rcases hφ with @⟨χ', f', h_amp', hf'⟩
    let B : LatticeForm L := RealComplexForm.pullForm (D.symm : (X → ℂ) →L[ℂ] (X → ℂ)) B'
    have hB (u w : X → ℂ) : B u w = B' (D.symm u) (D.symm w) := rfl
    let χ : (X → ℂ) → ℂ := fun l ↦ χ' (D.symm l)
    let f : (X → ℂ) → ℂ := fun z ↦ f' (D.symm z)
    have h_symm_mem {l : X → ℂ} (hl : l ∈ L) : D.symm l ∈ L' := by
      change D (D.symm l) ∈ L; rw [D.apply_symm_apply]; exact hl
    have h_rf_B (u w : X → ℂ) : B.riemannForm u w = B'.riemannForm (D.symm u) (D.symm w) := by
      rw [riemannForm_def, riemannForm_def, hB, hB]
    have h_amp : IsAmpleType B χ :=
      { isAppellHumbert :=
          { re_symm := fun u w ↦ by rw [hB, hB]; exact h_amp'.isAppellHumbert.re_symm _ _
            norm_eq_one := fun l hl ↦ h_amp'.isAppellHumbert.norm_eq_one _ (h_symm_mem hl)
            semicharacter := fun l hl m hm ↦ by
              change χ' (D.symm (l + m)) = _
              rw [map_add, h_amp'.isAppellHumbert.semicharacter _ (h_symm_mem hl) _ (h_symm_mem hm),
                ← h_rf_B m l] }
        isPosRiemann :=
          { riemannForm_pos := fun u hu ↦ by
              have hu' : D.symm u ≠ 0 := fun h0 ↦ hu (by
                have := congrArg D h0; rw [D.apply_symm_apply, map_zero] at this; exact this)
              have h_pos := h_amp'.isPosRiemann.riemannForm_pos (D.symm u) hu'
              change 0 < B.riemannForm u (Complex.I • u)
              rw [h_rf_B, map_smul]
              exact h_pos }
        finite_order := by
          obtain ⟨n, hn, hord⟩ := h_amp'.finite_order
          exact ⟨n, hn, fun l hl ↦ hord _ (h_symm_mem hl)⟩ }
    have hf : f ∈ B.thetaSpace χ := by
      refine ⟨(differentiable_of_mem_thetaSpace hf').comp D.symm.differentiable, fun l hl z ↦ ?_⟩
      change f' (D.symm (z + l)) = χ' (D.symm l) * Complex.exp (B l z + B l l / 2) * f' (D.symm z)
      rw [map_add, hB, hB]
      exact apply_add_of_mem_thetaSpace hf' (h_symm_mem hl) (D.symm z)
    refine ⟨B, ?_⟩
    have h_eq_fn : B'.sizeAt v f' ∘ eTor.symm = B.sizeAt v f := by
      funext y
      simp only [Function.comp_apply, LatticeForm.sizeAt, RealComplexForm.thetaShift_apply,
        hB, map_zero, zero_add]
      rfl
    rw [h_eq_fn]
    exact LatticeForm.sizes.of_mem_thetaSpace h_amp hf
  intro B' C' φ ψ hφ hψ
  obtain ⟨B, hB⟩ := h_size_push hφ
  obtain ⟨C, hC⟩ := h_size_push hψ
  have h_sup_eq (g : torsionPoints L' → ℝ≥0) :
      iSup g = iSup (g ∘ eTor.symm) := (Equiv.iSup_comp (g := g) eTor.symm).symm
  have h_mul_eq : (φ * ψ) ∘ eTor.symm = (φ ∘ eTor.symm) * (ψ ∘ eTor.symm) := rfl
  rw [h_sup_eq (φ * ψ), h_sup_eq φ, h_sup_eq ψ, h_mul_eq]
  exact h_mult hB hC

/-- **Per-place Theorem A (`exists_cubic_tangent_basis_of_degreeN_unit_jacobian_profile`):**
on ANY principally polarized complex torus `(V / L, H₁, χ₁)` (`V = X → ℂ`) with symmetric
multiplier `χ₁^2 = 1` and multiplicative `p`-adic theta norm at `v = padicPlaceValuation p`,
and ANY nonzero per-place scale profile `s_prof : X → ℂ`, upgrades
`exists_cubic_tangent_basis_of_degreeN_unit_jacobian` from constant `s_unit : ℂ` to per-place
`s_prof : X → ℂ`. -/
theorem exists_cubic_tangent_basis_of_degreeN_unit_jacobian_profile
    {X : Type} [Fintype X] [DecidableEq X]
    {L : Submodule ℤ (X → ℂ)} [IsFullRankLattice L]
    {H₁ : LatticeForm L} {χ₁ : (X → ℂ) → ℂ}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (h_unim : H₁.dualLattice = L)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L)
    (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1)
    {Θ₁ : (X → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    (s_prof : X → ℂ) (hs_prof : ∀ σ : X, s_prof σ ≠ 0)
    (h_grad_int : ∀ (a : torsionPoints L) (m : ℕ), p.Coprime m → m • (a : X → ℂ) ∈ L →
      ∀ σ : X,
        ‖ιₚ (s_prof σ * deriv (fun t : ℂ ↦ H₁.thetaShift (a : X → ℂ) Θ₁ (Pi.single σ t)) 0)‖ ≤ 1)
    {N M_d q₁ : ℕ} (hN_pos : 0 < N) (hN_cop : p.Coprime N)
    (hMd_pos : 0 < M_d) (hq₁_pos : 0 < q₁) (hq₁_cop : p.Coprime q₁)
    {G₀ : (X → ℂ) → ℂ} (hG₀_mem : G₀ ∈ (N • H₁).thetaSpace (χ₁ ^ N))
    (hG₀_norm : (N • H₁).thetaNorm (padicPlaceValuation p) G₀ = 1)
    {G : X → (X → ℂ) → ℂ} (hG_mem : ∀ τ, G τ ∈ (N • H₁).thetaSpace (χ₁ ^ N))
    (hG_norm : ∀ τ, (N • H₁).thetaNorm (padicPlaceValuation p) (G τ) ≤ 1)
    {P_deriv : (X → ℂ) → ℂ} (hPd_mem : P_deriv ∈ (M_d • H₁).thetaSpace (χ₁ ^ M_d))
    (hPd_norm : (M_d • H₁).thetaNorm (padicPlaceValuation p) P_deriv = 1)
    {H_θ : (X → ℂ) → ℂ} (hHθ_mem : H_θ ∈ (q₁ • H₁).thetaSpace (χ₁ ^ q₁))
    (hHθ_norm : (q₁ • H₁).thetaNorm (padicPlaceValuation p) H_θ ≤ 1)
    (hHθ_zero : padicPlaceValuation p (H_θ 0) = 1)
    (h_jac : ∀ (b₀ : torsionPoints L) (m : ℕ), p.Coprime m → m • (b₀ : X → ℂ) ∈ L →
      (N • H₁).sizeAt (padicPlaceValuation p) G₀ b₀ = 1 →
      (M_d • H₁).sizeAt (padicPlaceValuation p) P_deriv b₀ = 1 →
      ‖ιₚ (Matrix.of fun τ σ : X ↦
        s_prof σ * deriv (fun t : ℂ ↦
          (N • H₁).thetaShift (b₀ : X → ℂ) (G τ) (Pi.single σ t) /
            (N • H₁).thetaShift (b₀ : X → ℂ) G₀ (Pi.single σ t)) 0).det‖ = 1) :
    ∃ (s₀ : (X → ℂ) → ℂ) (s : X → (X → ℂ) → ℂ),
      s₀ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) ∧
      (3 • H₁).thetaNorm (padicPlaceValuation p) s₀ ≤ 1 ∧
      ‖ιₚ (s₀ 0)‖ = 1 ∧
      (∀ τ : X, s τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3) ∧
        (3 • H₁).thetaNorm (padicPlaceValuation p) (s τ) ≤ 1 ∧
        s τ 0 = 0) ∧
      ‖ιₚ (Matrix.of fun τ σ : X ↦
        s_prof σ * deriv (fun t : ℂ ↦ s τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0).det‖ = 1 := by
  let D := diagScale s_prof hs_prof
  let L' : Submodule ℤ (X → ℂ) := L.comap (D.toLinearMap.restrictScalars ℤ)
  have : IsFullRankLattice L' := isFullRankLattice_comap_diagScale s_prof hs_prof
  let H₁' : LatticeForm L' := RealComplexForm.pullForm (D : (X → ℂ) →L[ℂ] (X → ℂ)) H₁
  have hH₁' (u v : X → ℂ) : H₁' u v = H₁ (D u) (D v) := rfl
  let χ₁' : (X → ℂ) → ℂ := fun l ↦ χ₁ (D l)
  have h_nsmul_pull (k : ℕ) (u v : X → ℂ) : (k • H₁') u v = (k • H₁) (D u) (D v) := by
    simp [hH₁']
  have h_chi_pow (k : ℕ) (l : X → ℂ) : (χ₁' ^ k) l = (χ₁ ^ k) (D l) := rfl
  have h_pull_mem {k : ℕ} {f : (X → ℂ) → ℂ} (hf : f ∈ (k • H₁).thetaSpace (χ₁ ^ k)) :
      (fun z ↦ f (D z)) ∈ (k • H₁').thetaSpace (χ₁' ^ k) := by
    refine ⟨(differentiable_of_mem_thetaSpace hf).comp D.differentiable, fun l hl z ↦ ?_⟩
    dsimp only
    rw [map_add, h_nsmul_pull, h_nsmul_pull, h_chi_pow]
    exact apply_add_of_mem_thetaSpace hf hl (D z)
  have h_push_mem {k : ℕ} {f' : (X → ℂ) → ℂ} (hf' : f' ∈ (k • H₁').thetaSpace (χ₁' ^ k)) :
      (fun z ↦ f' (D.symm z)) ∈ (k • H₁).thetaSpace (χ₁ ^ k) := by
    refine ⟨(differentiable_of_mem_thetaSpace hf').comp D.symm.differentiable, fun l hl z ↦ ?_⟩
    have hl' : D.symm l ∈ L' := by change D (D.symm l) ∈ L; rw [D.apply_symm_apply]; exact hl
    have h1 := apply_add_of_mem_thetaSpace hf' hl' (D.symm z)
    rw [h_nsmul_pull, h_nsmul_pull, h_chi_pow, D.apply_symm_apply, D.apply_symm_apply] at h1
    change f' (D.symm (z + l)) = _
    rw [map_add]
    exact h1
  have h_tor_iff (x : X → ℂ) : x ∈ torsionPoints L' ↔ D x ∈ torsionPoints L := by
    constructor
    · rintro ⟨n, hn, hnx⟩; refine ⟨n, hn, ?_⟩; rw [← map_nsmul]; exact hnx
    · rintro ⟨n, hn, hnx⟩; refine ⟨n, hn, ?_⟩; change D (n • x) ∈ L; rw [map_nsmul]; exact hnx
  let eTor : torsionPoints L' ≃ torsionPoints L :=
    { toFun := fun x ↦ ⟨D x.1, (h_tor_iff x.1).1 x.2⟩
      invFun := fun y ↦ ⟨D.symm y.1, (h_tor_iff _).2 (by rw [D.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (D.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (D.apply_symm_apply y.1) }
  have heTor (a : torsionPoints L') : (eTor a : X → ℂ) = D a.1 := rfl
  have h_shift_pull (k : ℕ) (f : (X → ℂ) → ℂ) (a z : X → ℂ) :
      (k • H₁').thetaShift a (fun w ↦ f (D w)) z = (k • H₁).thetaShift (D a) f (D z) := by
    rw [RealComplexForm.thetaShift_apply, RealComplexForm.thetaShift_apply, h_nsmul_pull,
      h_nsmul_pull, map_add]
  have h_size_pull (k : ℕ) (f : (X → ℂ) → ℂ) (a : torsionPoints L') :
      LatticeForm.sizeAt (L := L') (padicPlaceValuation p) (k • H₁') (fun w ↦ f (D w)) a =
        LatticeForm.sizeAt (L := L) (padicPlaceValuation p) (k • H₁) f (eTor a) := by
    rw [LatticeForm.sizeAt, LatticeForm.sizeAt, h_shift_pull, map_zero, heTor]
  have h_norm_pull (k : ℕ) (f : (X → ℂ) → ℂ) :
      LatticeForm.thetaNorm (L := L') (k • H₁') (padicPlaceValuation p) (fun w ↦ f (D w)) =
        LatticeForm.thetaNorm (L := L) (k • H₁) (padicPlaceValuation p) f := by
    have h_fn : LatticeForm.sizeAt (L := L') (padicPlaceValuation p) (k • H₁') (fun w ↦ f (D w)) =
        LatticeForm.sizeAt (L := L) (padicPlaceValuation p) (k • H₁) f ∘ eTor :=
      funext fun a ↦ h_size_pull k f a
    change iSup (LatticeForm.sizeAt (L := L') (padicPlaceValuation p) (k • H₁') (fun w ↦ f (D w))) =
      iSup (LatticeForm.sizeAt (L := L) (padicPlaceValuation p) (k • H₁) f)
    rw [h_fn]
    exact Equiv.iSup_comp (g := LatticeForm.sizeAt (L := L) (padicPlaceValuation p) (k • H₁) f) eTor
  have h_norm_push (k : ℕ) (f' : (X → ℂ) → ℂ) :
      LatticeForm.thetaNorm (L := L) (k • H₁) (padicPlaceValuation p) (fun w ↦ f' (D.symm w)) =
        LatticeForm.thetaNorm (L := L') (k • H₁') (padicPlaceValuation p) f' := by
    have h1 := h_norm_pull k (fun w ↦ f' (D.symm w))
    have h_eq : (fun w ↦ f' (D.symm (D w))) = f' := funext fun w ↦ congrArg f' (D.symm_apply_apply w)
    rw [h_eq] at h1
    exact h1.symm
  have h_unim' : H₁'.dualLattice = L' := by
    ext x
    constructor
    · intro hx
      change D x ∈ L
      rw [← h_unim]
      intro l hl
      have hl' : D.symm l ∈ L' := by change D (D.symm l) ∈ L; rw [D.apply_symm_apply]; exact hl
      obtain ⟨n, hn⟩ := hx (D.symm l) hl'
      refine ⟨n, ?_⟩
      rw [pullForm_diagScale_riemannForm, D.apply_symm_apply] at hn
      exact hn
    · intro hx l hl
      change D x ∈ L at hx
      rw [← h_unim] at hx
      obtain ⟨n, hn⟩ := hx (D l) hl
      refine ⟨n, ?_⟩
      rw [pullForm_diagScale_riemannForm]
      exact hn
  have h_amp' : IsAmpleType H₁' χ₁' :=
    { isAppellHumbert :=
        { re_symm := fun u v ↦ by rw [hH₁', hH₁']; exact h_amp.isAppellHumbert.re_symm (D u) (D v)
          norm_eq_one := fun l hl ↦ h_amp.isAppellHumbert.norm_eq_one (D l) hl
          semicharacter := fun l hl m hm ↦ by
            change χ₁ (D (l + m)) = _
            rw [map_add, h_amp.isAppellHumbert.semicharacter (D l) hl (D m) hm,
              ← pullForm_diagScale_riemannForm] }
      isPosRiemann :=
        { riemannForm_pos := fun u hu ↦ by
            have hu' : D u ≠ 0 := fun h0 ↦ hu (by
              have := congrArg D.symm h0; rw [D.symm_apply_apply, map_zero] at this; exact this)
            change 0 < H₁'.riemannForm u (Complex.I • u)
            rw [pullForm_diagScale_riemannForm, map_smul]
            exact h_amp.isPosRiemann.riemannForm_pos (D u) hu' }
      finite_order := by
        obtain ⟨n, hn, hord⟩ := h_amp.finite_order
        exact ⟨n, hn, fun l hl ↦ hord (D l) hl⟩ }
  have h_mult' : HasMultiplicativeNorm (padicPlaceValuation p) L' :=
    hasMultiplicativeNorm_comap_diagScale h_mult s_prof hs_prof
  have h_symm' : ∀ l ∈ L', χ₁' l ^ 2 = 1 := fun l hl ↦ h_symm (D l) hl
  have h_deriv_scale (f : ℂ → ℂ) (c : ℂ) :
      deriv (fun t : ℂ ↦ f (c * t)) 0 = c * deriv f 0 := by
    have h1 := deriv_comp_mul_left c (f := f) (x := 0)
    simpa [mul_zero] using h1
  have h_deriv_pull (g : (X → ℂ) → ℂ) (σ : X) :
      deriv (fun t : ℂ ↦ g (D (Pi.single σ t))) 0 =
        s_prof σ * deriv (fun t : ℂ ↦ g (Pi.single σ t)) 0 := by
    have hfn : (fun t : ℂ ↦ g (D (Pi.single σ t))) =
        fun t : ℂ ↦ (fun w : ℂ ↦ g (Pi.single σ w)) (s_prof σ * t) := by
      funext t; rw [diagScale_single]
    rw [hfn]
    exact h_deriv_scale (fun w : ℂ ↦ g (Pi.single σ w)) (s_prof σ)
  have hΘ₁'_mem : (fun w ↦ Θ₁ (D w)) ∈ H₁'.thetaSpace χ₁' := by
    have h := h_pull_mem (k := 1) (by simpa [one_smul] using hΘ₁_mem)
    simpa [one_smul] using h
  have hΘ₁'_norm : H₁'.thetaNorm (padicPlaceValuation p) (fun w ↦ Θ₁ (D w)) = 1 := by
    have h := h_norm_pull 1 Θ₁
    rw [one_smul, one_smul] at h
    exact h.trans hΘ₁_norm
  obtain ⟨s₀', s', hs₀'_mem, hs₀'_norm, hs₀'_zero, hs'_spec, hjac'⟩ :=
    exists_cubic_tangent_basis_of_degreeN_unit_jacobian (L := L') (H₁ := H₁') (χ₁ := χ₁')
      h_unim' h_amp' h_mult' h_symm'
      hΘ₁'_mem hΘ₁'_norm (1 : ℂ)
      (fun a m hm ham σ ↦ by
        have h_ord : m • (eTor a : X → ℂ) ∈ L := by
          change m • D a.1 ∈ L; rw [← map_nsmul]; exact ham
        have h_eq : deriv (fun t : ℂ ↦ H₁'.thetaShift (a : X → ℂ) (fun w ↦ Θ₁ (D w)) (Pi.single σ t)) 0 =
            s_prof σ * deriv (fun t : ℂ ↦ H₁.thetaShift (eTor a : X → ℂ) Θ₁ (Pi.single σ t)) 0 := by
          have hfn : (fun t : ℂ ↦ H₁'.thetaShift (a : X → ℂ) (fun w ↦ Θ₁ (D w)) (Pi.single σ t)) =
              fun t : ℂ ↦ H₁.thetaShift (eTor a : X → ℂ) Θ₁ (D (Pi.single σ t)) := by
            funext t
            have h1 := h_shift_pull 1 Θ₁ (a : X → ℂ) (Pi.single σ t)
            rw [one_smul, one_smul] at h1
            rw [heTor]; exact h1
          rw [hfn, h_deriv_pull]
        simpa [one_mul, h_eq] using h_grad_int (eTor a) m hm h_ord σ)
      hN_pos hN_cop hMd_pos hq₁_pos hq₁_cop
      (h_pull_mem hG₀_mem) ((h_norm_pull N G₀).trans hG₀_norm)
      (fun τ ↦ h_pull_mem (hG_mem τ)) (fun τ ↦ (h_norm_pull N (G τ)).trans_le (hG_norm τ))
      (h_pull_mem hPd_mem) ((h_norm_pull M_d P_deriv).trans hPd_norm)
      (h_pull_mem hHθ_mem) ((h_norm_pull q₁ H_θ).trans_le hHθ_norm)
      (by simpa [map_zero] using hHθ_zero)
      (fun b₀ m hm hb₀ hG0 hPd ↦ by
        have h_ord : m • (eTor b₀ : X → ℂ) ∈ L := by
          change m • D b₀.1 ∈ L; rw [← map_nsmul]; exact hb₀
        have hG0' : (N • H₁).sizeAt (padicPlaceValuation p) G₀ (eTor b₀) = 1 :=
          (h_size_pull N G₀ b₀).symm.trans hG0
        have hPd' : (M_d • H₁).sizeAt (padicPlaceValuation p) P_deriv (eTor b₀) = 1 :=
          (h_size_pull M_d P_deriv b₀).symm.trans hPd
        have h_mat :
            (Matrix.of fun τ σ : X ↦
              (1 : ℂ) * deriv (fun t : ℂ ↦
                (N • H₁').thetaShift (b₀ : X → ℂ) (fun w ↦ G τ (D w)) (Pi.single σ t) /
                  (N • H₁').thetaShift (b₀ : X → ℂ) (fun w ↦ G₀ (D w)) (Pi.single σ t)) 0) =
            Matrix.of fun τ σ : X ↦
              s_prof σ * deriv (fun t : ℂ ↦
                (N • H₁).thetaShift (eTor b₀ : X → ℂ) (G τ) (Pi.single σ t) /
                  (N • H₁).thetaShift (eTor b₀ : X → ℂ) G₀ (Pi.single σ t)) 0 := by
          ext τ σ
          simp only [Matrix.of_apply, one_mul]
          have hfn : (fun t : ℂ ↦
              (N • H₁').thetaShift (b₀ : X → ℂ) (fun w ↦ G τ (D w)) (Pi.single σ t) /
                (N • H₁').thetaShift (b₀ : X → ℂ) (fun w ↦ G₀ (D w)) (Pi.single σ t)) =
              fun t : ℂ ↦
                (fun z : X → ℂ ↦
                  (N • H₁).thetaShift (eTor b₀ : X → ℂ) (G τ) z /
                    (N • H₁).thetaShift (eTor b₀ : X → ℂ) G₀ z) (D (Pi.single σ t)) := by
            funext t
            rw [h_shift_pull, h_shift_pull, heTor]
          rw [hfn]
          exact h_deriv_pull (fun z : X → ℂ ↦
            (N • H₁).thetaShift (eTor b₀ : X → ℂ) (G τ) z /
              (N • H₁).thetaShift (eTor b₀ : X → ℂ) G₀ z) σ
        rw [h_mat]
        exact h_jac (eTor b₀) m hm h_ord hG0' hPd')
  refine ⟨fun z ↦ s₀' (D.symm z), fun τ z ↦ s' τ (D.symm z),
    h_push_mem hs₀'_mem, (h_norm_push 3 s₀').trans_le hs₀'_norm,
    by simpa [map_zero] using hs₀'_zero,
    fun τ ↦ ⟨h_push_mem (hs'_spec τ).1, (h_norm_push 3 (s' τ)).trans_le (hs'_spec τ).2.1,
      by simpa [map_zero] using (hs'_spec τ).2.2⟩, ?_⟩
  have h_mat_out :
      (Matrix.of fun τ σ : X ↦
        s_prof σ * deriv (fun t : ℂ ↦ s' τ (D.symm (Pi.single σ t)) / s₀' (D.symm (Pi.single σ t))) 0) =
      Matrix.of fun τ σ : X ↦
        (1 : ℂ) * deriv (fun t : ℂ ↦ s' τ (Pi.single σ t) / s₀' (Pi.single σ t)) 0 := by
    ext τ σ
    simp only [Matrix.of_apply, one_mul]
    have hfn : (fun t : ℂ ↦ s' τ (D.symm (Pi.single σ t)) / s₀' (D.symm (Pi.single σ t))) =
        fun t : ℂ ↦ (fun w : ℂ ↦ s' τ (Pi.single σ w) / s₀' (Pi.single σ w)) ((s_prof σ)⁻¹ * t) := by
      funext t; rw [diagScale_symm_single]
    rw [hfn, h_deriv_scale (fun w : ℂ ↦ s' τ (Pi.single σ w) / s₀' (Pi.single σ w)) (s_prof σ)⁻¹,
      ← mul_assoc, mul_inv_cancel₀ (hs_prof σ), one_mul]
  rw [h_mat_out]
  exact hjac'

end PerPlaceProfileTangentBasis


section DegreeQMonomialJetSurj

open Complex NNReal ThetaTori ThetaTori.LatticeForm Submodule MvPowerSeries

/-- For every `m ≥ 2`, there exist `c₂, c₃ : ℕ` with `2 * c₂ + 3 * c₃ = m`. -/
private lemma exists_two_mul_add_three_mul_eq {m : ℕ} (hm : 2 ≤ m) :
    ∃ c₂ c₃ : ℕ, 2 * c₂ + 3 * c₃ = m := by
  by_cases he : m % 2 = 0
  · exact ⟨m / 2, 0, by omega⟩
  · exact ⟨(m - 3) / 2, 1, by omega⟩

/-- If `Θ₁ ∈ H₁.thetaSpace χ₁` with `χ₁ ^ 2 = 1` on `L`, then `z ↦ Θ₁ (-z)` also lies in
`H₁.thetaSpace χ₁`. -/
private lemma comp_neg_mem_thetaSpace_of_symm {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {H₁ : LatticeForm L} {χ₁ : V → ℂ}
    (h_amp : IsAmpleType H₁ χ₁) (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1)
    {Θ₁ : V → ℂ} (hΘ₁ : Θ₁ ∈ H₁.thetaSpace χ₁) :
    (fun z : V ↦ Θ₁ (-z)) ∈ H₁.thetaSpace χ₁ := by
  refine ⟨(differentiable_of_mem_thetaSpace hΘ₁).comp differentiable_id.neg, fun l hl z ↦ ?_⟩
  have hneg_l : -l ∈ L := L.neg_mem hl
  have h_add : -(z + l) = -z + (-l) := by abel
  dsimp only
  rw [h_add, apply_add_of_mem_thetaSpace hΘ₁ hneg_l (-z)]
  have h_chi_neg : χ₁ (-l) = χ₁ l := by
    have h1 := h_amp.isAppellHumbert.semicharacter l hl (-l) hneg_l
    have h_zero : l + -l = 0 := add_neg_cancel l
    have h_chi0 : χ₁ 0 = 1 := by
      have h0 := h_amp.isAppellHumbert.semicharacter 0 L.zero_mem 0 L.zero_mem
      simp only [add_zero, map_zero] at h0
      have hne : χ₁ 0 ≠ 0 := by
        have hn := h_amp.isAppellHumbert.norm_eq_one 0 L.zero_mem
        intro hz; rw [hz, norm_zero] at hn; exact zero_ne_one hn
      exact mul_left_cancel₀ hne (by simpa using h0.symm)
    have h_rf : H₁.riemannForm (-l) l = 0 := by
      rw [riemannForm_def]; simp [map_neg]
    rw [h_zero, h_chi0, h_rf] at h1
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1
    have h_sq : χ₁ l * χ₁ l = 1 := by rw [← sq]; exact h_symm l hl
    have h_ne : χ₁ l ≠ 0 := fun h0 ↦ by simp [h0] at h_sq
    exact mul_left_cancel₀ h_ne (h1.symm.trans h_sq.symm)
  have h_form : H₁ (-l) (-z) + H₁ (-l) (-l) / 2 = H₁ l z + H₁ l l / 2 := by
    simp [map_neg]
  rw [h_chi_neg, h_form]

/-- Power membership in `thetaSpace`: `f ∈ (d • H₁).thetaSpace (χ₁ ^ d)` implies
`f ^ k ∈ ((d * k) • H₁).thetaSpace (χ₁ ^ (d * k))`. -/
private lemma pow_mem_thetaSpace {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {H₁ : LatticeForm L} {χ₁ : V → ℂ} {d : ℕ} {f : V → ℂ}
    (hf : f ∈ (d • H₁).thetaSpace (χ₁ ^ d)) (k : ℕ) :
    f ^ k ∈ ((d * k) • H₁).thetaSpace (χ₁ ^ (d * k)) := by
  induction k with
  | zero =>
    rw [pow_zero, mul_zero, zero_smul, pow_zero]
    refine ⟨differentiable_const 1, fun l _ z ↦ by simp⟩
  | succ k ih =>
    have hmul := thetaSpace.mul ih hf
    have hform : (d * k) • H₁ + d • H₁ = (d * (k + 1)) • H₁ := by
      rw [← add_smul, mul_add, mul_one]
    have hchi : χ₁ ^ (d * k) * χ₁ ^ d = χ₁ ^ (d * (k + 1)) := by
      rw [← pow_add, mul_add, mul_one]
    rwa [← pow_succ, hform, hchi] at hmul

/-- Power `sizeAt` identity: `((d * k) • H₁).sizeAt v (f ^ k) x = (d • H₁).sizeAt v f x ^ k`. -/
private lemma sizeAt_pow {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {H₁ : LatticeForm L} {v : Valuation ℂ ℝ≥0}
    (d : ℕ) (f : V → ℂ) (k : ℕ) (x : torsionPoints L) :
    ((d * k) • H₁).sizeAt v (f ^ k) x = (d • H₁).sizeAt v f x ^ k := by
  induction k with
  | zero =>
    simp [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
  | succ k ih =>
    have hform : (d * (k + 1)) • H₁ = (d * k) • H₁ + d • H₁ := by
      rw [mul_add, mul_one, add_smul]
    rw [hform, pow_succ, sizeAt_mul, Pi.mul_apply, ih, pow_succ]

/-- Power `thetaNorm` bound: `(d • H₁).thetaNorm v f ≤ 1 → ((d * k) • H₁).thetaNorm v (f ^ k) ≤ 1`. -/
private lemma thetaNorm_pow_le_one {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L] {H₁ : LatticeForm L} {χ₁ : V → ℂ} {v : Valuation ℂ ℝ≥0}
    {d : ℕ} (hd : d ≠ 0) (h_amp : IsAmpleType H₁ χ₁) {f : V → ℂ}
    (hf_mem : f ∈ (d • H₁).thetaSpace (χ₁ ^ d))
    (hf_norm : (d • H₁).thetaNorm v f ≤ 1) (k : ℕ) :
    ((d * k) • H₁).thetaNorm v (f ^ k) ≤ 1 := by
  rw [LatticeForm.thetaNorm]
  refine ciSup_le fun w ↦ ?_
  rw [sizeAt_pow]
  have hle : (d • H₁).sizeAt v f w ≤ 1 :=
    (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := d • H₁) ⟨h_amp.nsmul hd, hf_mem⟩) w).trans hf_norm
  exact pow_le_one' hle k

/-- Construct a degree-`2` section `s₂ ∈ (2 • H₁).thetaSpace (χ₁ ^ 2)` with `thetaNorm s₂ ≤ 1`
and `‖ιₚ (s₂ 0)‖ = 1` as `H₁.thetaShift b₂ Θ₁ * H₁.thetaShift (-b₂) Θ₁` at a prime-to-`p` torsion
point `b₂` (`6 • b₂ ∈ L`), given `p.Coprime 6` and any cubic `s₀ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3)`
with `thetaNorm s₀ ≤ 1` and `‖ιₚ (s₀ 0)‖ = 1`. -/
theorem exists_degTwo_unit_section_of_cubic_unit
    {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} [IsFullRankLattice L]
    {H₁ : LatticeForm L} {χ₁ : V → ℂ}
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] (hp6 : p.Coprime 6)
    (h_unim : H₁.dualLattice = L)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L)
    (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1)
    {Θ₁ : V → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    {s₀ : V → ℂ} (hs₀_mem : s₀ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3))
    (hs₀_norm : (3 • H₁).thetaNorm (padicPlaceValuation p) s₀ ≤ 1)
    (hs₀_zero : ‖ιₚ (s₀ 0)‖ = 1) :
    ∃ b₂ : torsionPoints L, 6 • (b₂ : V) ∈ L ∧
      let s₂ : V → ℂ := H₁.thetaShift (b₂ : V) Θ₁ * H₁.thetaShift (-(b₂ : V)) Θ₁
      s₂ ∈ (2 • H₁).thetaSpace (χ₁ ^ 2) ∧
      (2 • H₁).thetaNorm (padicPlaceValuation p) s₂ ≤ 1 ∧
      ‖ιₚ (s₂ 0)‖ = 1 := by
  let v := padicPlaceValuation p
  let Θ_neg : V → ℂ := fun z ↦ Θ₁ (-z)
  have hΘneg_mem : Θ_neg ∈ H₁.thetaSpace χ₁ := comp_neg_mem_thetaSpace_of_symm h_amp h_symm hΘ₁_mem
  have h_size_neg (x : torsionPoints L) : H₁.sizeAt v Θ_neg x = H₁.sizeAt v Θ₁ (-x) := by
    simp [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, Θ_neg, map_neg]
  have hΘneg_norm : H₁.thetaNorm v Θ_neg = 1 := by
    have h1 : H₁.sizeAt v Θ_neg = H₁.sizeAt v Θ₁ ∘ Equiv.neg (torsionPoints L) :=
      funext h_size_neg
    change iSup (H₁.sizeAt v Θ_neg) = 1
    rw [h1]
    exact (Equiv.iSup_comp (g := H₁.sizeAt v Θ₁) (Equiv.neg (torsionPoints L))).trans hΘ₁_norm
  have h_prod_mem : Θ₁ * Θ_neg ∈ (2 • H₁).thetaSpace (χ₁ ^ 2) := by
    have h := thetaSpace.mul hΘ₁_mem hΘneg_mem
    rwa [← two_smul ℕ H₁, ← sq] at h
  have h_prod_norm : (2 • H₁).thetaNorm v (Θ₁ * Θ_neg) = 1 := by
    have h_eq : (2 • H₁).sizeAt v (Θ₁ * Θ_neg) = H₁.sizeAt v Θ₁ * H₁.sizeAt v Θ_neg := by
      ext x
      rw [two_smul ℕ H₁, sizeAt_mul, Pi.mul_apply]
    have hm := h_mult (LatticeForm.sizes.of_mem_thetaSpace h_amp hΘ₁_mem)
      (LatticeForm.sizes.of_mem_thetaSpace h_amp hΘneg_mem)
    rw [LatticeForm.thetaNorm, h_eq, hm]
    change H₁.thetaNorm v Θ₁ * H₁.thetaNorm v Θ_neg = 1
    rw [hΘ₁_norm, hΘneg_norm, mul_one]
  -- Cube `Θ₁ * Θ_neg` to degree `6` and compare with `s₀ ^ 2 ∈ H(6)` via `exists_dualLattice_sizeAt_eq_one_of_unit_at_zero`.
  have hP6_mem : (Θ₁ * Θ_neg) ^ 3 ∈ (6 • H₁).thetaSpace (χ₁ ^ 6) := by
    simpa using pow_mem_thetaSpace (d := 2) h_prod_mem 3
  have hP6_norm : (6 • H₁).thetaNorm v ((Θ₁ * Θ_neg) ^ 3) = 1 := by
    have h2 : (2 • H₁).sizeAt v (Θ₁ * Θ_neg) ∈ (2 • H₁).sizes v :=
      LatticeForm.sizes.of_mem_thetaSpace (h_amp.nsmul (by norm_num)) h_prod_mem
    have h4_mem : (Θ₁ * Θ_neg) ^ 2 ∈ (4 • H₁).thetaSpace (χ₁ ^ 4) := by
      simpa using pow_mem_thetaSpace (d := 2) h_prod_mem 2
    have h4 : (4 • H₁).sizeAt v ((Θ₁ * Θ_neg) ^ 2) ∈ (4 • H₁).sizes v :=
      LatticeForm.sizes.of_mem_thetaSpace (h_amp.nsmul (by norm_num)) h4_mem
    have h4_norm : (4 • H₁).thetaNorm v ((Θ₁ * Θ_neg) ^ 2) = 1 := by
      have h_eq : (4 • H₁).sizeAt v ((Θ₁ * Θ_neg) ^ 2) =
          (2 • H₁).sizeAt v (Θ₁ * Θ_neg) * (2 • H₁).sizeAt v (Θ₁ * Θ_neg) := by
        ext x
        rw [show (4 : ℕ) • H₁ = 2 • H₁ + 2 • H₁ by rw [← add_smul], sq, sizeAt_mul, Pi.mul_apply]
      rw [LatticeForm.thetaNorm, h_eq, h_mult h2 h2]
      change (2 • H₁).thetaNorm v (Θ₁ * Θ_neg) * (2 • H₁).thetaNorm v (Θ₁ * Θ_neg) = 1
      rw [h_prod_norm, mul_one]
    have h6_eq : (6 • H₁).sizeAt v ((Θ₁ * Θ_neg) ^ 3) =
        (4 • H₁).sizeAt v ((Θ₁ * Θ_neg) ^ 2) * (2 • H₁).sizeAt v (Θ₁ * Θ_neg) := by
      ext x
      rw [show (6 : ℕ) • H₁ = 4 • H₁ + 2 • H₁ by rw [← add_smul], pow_succ, sizeAt_mul, Pi.mul_apply]
    rw [LatticeForm.thetaNorm, h6_eq, h_mult h4 h2]
    change (4 • H₁).thetaNorm v ((Θ₁ * Θ_neg) ^ 2) * (2 • H₁).thetaNorm v (Θ₁ * Θ_neg) = 1
    rw [h4_norm, h_prod_norm, mul_one]
  have hs0_sq_mem : s₀ ^ 2 ∈ (6 • H₁).thetaSpace (χ₁ ^ 6) := by
    simpa using pow_mem_thetaSpace (d := 3) hs₀_mem 2
  have hs0_sq_norm : (6 • H₁).thetaNorm v (s₀ ^ 2) ≤ 1 := by
    simpa using thetaNorm_pow_le_one (d := 3) (by norm_num) h_amp hs₀_mem hs₀_norm 2
  have hs0_sq_zero : v ((s₀ ^ 2) 0) = 1 := by
    rw [Pi.pow_apply, map_pow, padicPlaceValuation_eq_one_iff.2 hs₀_zero, one_pow]
  obtain ⟨b₂, hb₂_mem, hb₂_6⟩ := exists_dualLattice_sizeAt_eq_one_of_unit_at_zero h_unim h_amp h_mult
    (K' := 6) (by norm_num) hp6 hP6_mem hP6_norm hs0_sq_mem hs0_sq_norm hs0_sq_zero
  have hb₂ : (2 • H₁).sizeAt v (Θ₁ * Θ_neg) b₂ = 1 := by
    have h1 : (2 • H₁).sizeAt v (Θ₁ * Θ_neg) b₂ ^ 3 = 1 := by
      simpa using (sizeAt_pow (v := v) 2 (Θ₁ * Θ_neg) 3 b₂).symm.trans hb₂_6
    have h2 : (((2 • H₁).sizeAt v (Θ₁ * Θ_neg) b₂ : ℝ≥0) : ℝ) ^ 3 = 1 := by
      exact_mod_cast h1
    exact NNReal.coe_inj.1 ((pow_eq_one_iff_of_nonneg (NNReal.coe_nonneg _) (by norm_num)).1 h2)
  have h_le (x : torsionPoints L) : H₁.sizeAt v Θ₁ x ≤ 1 :=
    (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := H₁) ⟨h_amp, hΘ₁_mem⟩) x).trans hΘ₁_norm.le
  have hb₂_mul : H₁.sizeAt v Θ₁ b₂ * H₁.sizeAt v Θ₁ (-b₂) = 1 := by
    rw [two_smul ℕ H₁, sizeAt_mul, Pi.mul_apply, h_size_neg] at hb₂
    exact hb₂
  have hb₂_pos : H₁.sizeAt v Θ₁ b₂ = 1 := by
    by_contra hne
    have hlt : H₁.sizeAt v Θ₁ b₂ < 1 := lt_of_le_of_ne (h_le b₂) hne
    have h1 : H₁.sizeAt v Θ₁ b₂ * H₁.sizeAt v Θ₁ (-b₂) < 1 :=
      (mul_le_mul_of_nonneg_left (h_le (-b₂)) zero_le).trans_lt (by simpa using hlt)
    exact h1.ne hb₂_mul
  have hb₂_neg : H₁.sizeAt v Θ₁ (-b₂) = 1 := by
    rw [hb₂_pos, one_mul] at hb₂_mul; exact hb₂_mul
  refine ⟨b₂, hb₂_mem, ?_, ?_, ?_⟩
  · have h1 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem (b₂ : V)
    have h2 := h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem (-(b₂ : V))
    have h12 := thetaSpace.mul h1 h2
    have h_chi : ((fun l ↦ χ₁ l * H₁.riemannPhase l (b₂ : V)) *
        fun l ↦ χ₁ l * H₁.riemannPhase l (-(b₂ : V))) = χ₁ ^ 2 := by
      ext l
      simp only [Pi.mul_apply, Pi.pow_apply]
      have h_ph : H₁.riemannPhase l (b₂ : V) * H₁.riemannPhase l (-(b₂ : V)) = 1 := by
        simp only [RealComplexForm.riemannPhase, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
          ← map_add, add_neg_cancel, map_zero, AddChar.map_zero_eq_one, Circle.coe_one]
      calc χ₁ l * H₁.riemannPhase l (b₂ : V) * (χ₁ l * H₁.riemannPhase l (-(b₂ : V)))
          = χ₁ l ^ 2 * (H₁.riemannPhase l (b₂ : V) * H₁.riemannPhase l (-(b₂ : V))) := by ring
        _ = χ₁ l ^ 2 := by rw [h_ph, mul_one]
    rwa [← two_smul ℕ H₁, h_chi] at h12
  · rw [LatticeForm.thetaNorm]
    refine ciSup_le fun w ↦ ?_
    have hneg_b₂ : -(b₂ : V) = ((-b₂ : torsionPoints L) : V) := rfl
    rw [two_smul ℕ H₁, sizeAt_mul, Pi.mul_apply,
      h_amp.isAppellHumbert.sizeAt_thetaShift b₂ w,
      hneg_b₂, h_amp.isAppellHumbert.sizeAt_thetaShift (-b₂) w]
    exact mul_le_one' (h_le _) (h_le _)
  · rw [← padicPlaceValuation_eq_one_iff]
    change v (H₁.thetaShift (b₂ : V) Θ₁ 0 * H₁.thetaShift (-(b₂ : V)) Θ₁ 0) = 1
    rw [map_mul]
    exact by rw [show v (H₁.thetaShift (b₂ : V) Θ₁ 0) = 1 from hb₂_pos,
      show v (H₁.thetaShift (-(b₂ : V)) Θ₁ 0) = 1 from hb₂_neg, one_mul]

/-- The Taylor series of a product of two entire functions along lines is the product of their
line Taylor series. -/
private lemma isLineTaylor_mul {X : Type} [Fintype X] {f g : (X → ℂ) → ℂ}
    {Sf Sg : MvPowerSeries X ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hSf : IsLineTaylor f Sf) (hSg : IsLineTaylor g Sg) :
    IsLineTaylor (f * g) (Sf * Sg) := by
  intro v
  have h_sub : HasSubst (fun i : X ↦ v i • (PowerSeries.X : PowerSeries ℂ)) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X]
  have hf' : Differentiable ℂ (fun t : ℂ ↦ f (t • v)) := hf.comp (differentiable_id.smul_const v)
  have hg' : Differentiable ℂ (fun t : ℂ ↦ g (t • v)) := hg.comp (differentiable_id.smul_const v)
  have h_eq : (fun t : ℂ ↦ (f * g) (t • v)) = fun t ↦ f (t • v) * g (t • v) := rfl
  rw [h_eq, taylorAtZero_mul (hf'.analyticAt 0) (hg'.analyticAt 0), hSf v, hSg v,
    ← MvPowerSeries.subst_mul h_sub]

/-- The Taylor series of a power of an entire function along lines is the power of its line Taylor
series. -/
private lemma isLineTaylor_pow {X : Type} [Fintype X] {f : (X → ℂ) → ℂ} {Sf : MvPowerSeries X ℂ}
    (hf : Differentiable ℂ f) (hSf : IsLineTaylor f Sf) (k : ℕ) :
    IsLineTaylor (f ^ k) (Sf ^ k) := by
  induction k with
  | zero =>
    intro v
    simp only [pow_zero]
    have h_sub : HasSubst (fun i : X ↦ v i • (PowerSeries.X : PowerSeries ℂ)) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X]
    change taylorAtZero (fun _ : ℂ ↦ (1 : ℂ)) = _
    rw [taylorAtZero_const]
    have hC1 : (PowerSeries.C (1 : ℂ) : PowerSeries ℂ) = 1 := map_one _
    rw [hC1, ← MvPowerSeries.coe_substAlgHom h_sub, map_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact isLineTaylor_mul (hf.pow k) hf ih hSf

/-- First partial derivative extraction from `IsLineTaylor`: if `IsLineTaylor f S`, then
`coeff (Finsupp.single σ 1) S = deriv (fun t : ℂ ↦ f (Pi.single σ t)) 0`. -/
private lemma coeff_single_of_isLineTaylor {X : Type} [Fintype X] [DecidableEq X]
    {f : (X → ℂ) → ℂ} {S : MvPowerSeries X ℂ} (hS : IsLineTaylor f S) (σ : X) :
    MvPowerSeries.coeff (Finsupp.single σ 1) S = deriv (fun t : ℂ ↦ f (Pi.single σ t)) 0 := by
  let eσ : X → ℂ := Pi.single σ (1 : ℂ)
  have h := congrArg (PowerSeries.coeff 1) (hS eσ)
  have h_line : (fun t : ℂ ↦ f (t • eσ)) = fun t : ℂ ↦ f (Pi.single σ t) := by
    funext t
    congr 1; ext τ
    by_cases hτσ : τ = σ
    · subst hτσ; simp [eσ]
    · simp [eσ, hτσ]
  rw [h_line, coeff_taylorAtZero] at h
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at h
  have h_sub_arg : (fun i : X ↦ (eσ i) • (PowerSeries.X : PowerSeries ℂ)) =
      fun i : X ↦ if i = σ then (PowerSeries.X : PowerSeries ℂ) else 0 := by
    funext i
    by_cases hi : i = σ
    · subst hi; simp [eσ]
    · simp [eσ, hi]
  have h_coeff : PowerSeries.coeff 1
      (S.subst (fun i : X ↦ (eσ i) • (PowerSeries.X : PowerSeries ℂ))) =
      MvPowerSeries.coeff (Finsupp.single σ 1) S := by
    rw [h_sub_arg]
    have hs : HasSubst (fun i : X ↦ if i = σ then (PowerSeries.X : PowerSeries ℂ) else 0) :=
      hasSubst_of_constantCoeff_zero fun i ↦ by split_ifs <;> simp [PowerSeries.X]
    change MvPowerSeries.coeff (Finsupp.single () 1)
      (S.subst (fun i : X ↦ if i = σ then (PowerSeries.X : PowerSeries ℂ) else 0)) = _
    rw [MvPowerSeries.coeff_subst hs]
    rw [finsum_eq_single _ (Finsupp.single σ 1)]
    · simp only [Finsupp.prod_single_index, pow_zero, pow_one, ite_true, smul_eq_mul]
      have hX1 : MvPowerSeries.coeff (Finsupp.single () 1) (PowerSeries.X : PowerSeries ℂ) = 1 := by
        change PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℂ) = 1
        simp [PowerSeries.coeff_X]
      rw [hX1, mul_one]
    · intro d hd
      by_cases hsupp : ∀ i ∈ d.support, i = σ
      · have hd_eq : d = Finsupp.single σ (d σ) := by
          ext i
          by_cases hi : i = σ
          · subst hi; simp
          · simp only [Finsupp.single_apply, ite_eq_right (Ne.symm hi)]
            by_contra h0
            exact hi (hsupp i (Finsupp.mem_support_iff.2 h0))
        have h_ne1 : d σ ≠ 1 := fun h1 ↦ hd (by rw [hd_eq, h1])
        have h_prod_single : (d.prod fun j k ↦
            (if j = σ then (PowerSeries.X : PowerSeries ℂ) else 0) ^ k) =
            (PowerSeries.X : PowerSeries ℂ) ^ d σ := by
          rw [hd_eq, Finsupp.prod_single_index (by simp)]
          simp
        rw [h_prod_single, smul_eq_mul]
        have h_xp : MvPowerSeries.coeff (Finsupp.single () 1)
            ((PowerSeries.X : PowerSeries ℂ) ^ d σ) = 0 := by
          change PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℂ) ^ d σ) = 0
          simp [PowerSeries.coeff_X_pow, Ne.symm h_ne1]
        rw [h_xp, mul_zero]
      · push Not at hsupp
        obtain ⟨i, hi_supp, hi_ne⟩ := hsupp
        have hi_pos : d i ≠ 0 := Finsupp.mem_support_iff.1 hi_supp
        have h_prod0 : (d.prod fun j k ↦
            (if j = σ then (PowerSeries.X : PowerSeries ℂ) else 0) ^ k) = 0 := by
          rw [Finsupp.prod]
          refine Finset.prod_eq_zero hi_supp ?_
          rw [ite_eq_right hi_ne, zero_pow hi_pos]
        rw [h_prod0, map_zero, smul_zero]
  exact h_coeff.symm.trans h.symm


/-- **Theorem C (Zero-scheme degree-`q` cube-monomial jet surjectivity on ANY principally
polarized complex torus):**
given a principally polarized torus `(L, H₁, χ₁)` (`V = X → ℂ`) with `HasMultiplicativeNorm` and
`χ₁^2 = 1`, `p.Coprime 6`, `3 * D + 2 ≤ q`, `D < p`, a nonzero per-place profile `s_prof : X → ℂ`,
`Θ₁ ∈ H₁.thetaSpace χ₁` with `thetaNorm Θ₁ = 1`, and a cubic tangent basis
`s₀, s_dir τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3)` (`thetaNorm ≤ 1`, `‖ιₚ (s₀ 0)‖ = 1`, `s_dir τ 0 = 0`,
`p`-adic unit scaled Jacobian det) whose Taylor series at `s_prof` (along with prime-to-`p`
torsion shifts of `Θ₁`) have `p`-integral coefficients through degree `D`, constructs for every
`β : JetIdx X D` an explicit section `M β ∈ (q • H₁).thetaSpace (χ₁ ^ q)` with `thetaNorm ≤ 1`
and line Taylor series `S_M β` at `s_prof` whose `D`-jets span EVERY integral monomial
`jetTrunc D (monomial α.1 1)` over `valRingCp p`. -/
theorem exists_degreeQ_monomial_jet_surj_of_cubic_tangent_basis
    {X : Type} [Fintype X] [DecidableEq X]
    {L : Submodule ℤ (X → ℂ)} [IsFullRankLattice L]
    {H₁ : LatticeForm L} {χ₁ : (X → ℂ) → ℂ}
    {p q D : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hp6 : p.Coprime 6) (hDq : 3 * D + 2 ≤ q)
    (h_unim : H₁.dualLattice = L)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L)
    (h_symm : ∀ l ∈ L, χ₁ l ^ 2 = 1)
    (s_prof : X → ℂ)
    {Θ₁ : (X → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    {s₀ : (X → ℂ) → ℂ} (hs₀_mem : s₀ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3))
    (hs₀_norm : (3 • H₁).thetaNorm (padicPlaceValuation p) s₀ ≤ 1)
    (hs₀_zero : ‖ιₚ (s₀ 0)‖ = 1)
    {s_dir : X → (X → ℂ) → ℂ}
    (hs_mem : ∀ τ : X, s_dir τ ∈ (3 • H₁).thetaSpace (χ₁ ^ 3))
    (hs_norm : ∀ τ : X, (3 • H₁).thetaNorm (padicPlaceValuation p) (s_dir τ) ≤ 1)
    (hs_zero : ∀ τ : X, s_dir τ 0 = 0)
    (h_jac : ‖ιₚ (Matrix.of fun τ σ : X ↦
      s_prof σ * deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0).det‖ = 1)
    {S₀ : MvPowerSeries X ℂ}
    (hS₀_tay : IsLineTaylor (fun z ↦ s₀ (fun σ ↦ s_prof σ * z σ)) S₀)
    (hS₀_int : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α S₀)‖ ≤ 1)
    {S_dir : X → MvPowerSeries X ℂ}
    (hS_tay : ∀ τ : X, IsLineTaylor (fun z ↦ s_dir τ (fun σ ↦ s_prof σ * z σ)) (S_dir τ))
    (hS_int : ∀ (τ : X) (α : X →₀ ℕ), α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α (S_dir τ))‖ ≤ 1)
    (hΘ_jet_int : ∀ (b : torsionPoints L), 6 • (b : X → ℂ) ∈ L →
      ∃ S_b : MvPowerSeries X ℂ,
        IsLineTaylor (fun z ↦ H₁.thetaShift (b : X → ℂ) Θ₁ (fun σ ↦ s_prof σ * z σ)) S_b ∧
        ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α S_b)‖ ≤ 1) :
    ∃ (M : JetModuleCriterion.JetIdx X D → (X → ℂ) → ℂ)
      (S_M : JetModuleCriterion.JetIdx X D → MvPowerSeries X ℂ),
      (∀ β, M β ∈ (q • H₁).thetaSpace (χ₁ ^ q) ∧
        (q • H₁).thetaNorm (padicPlaceValuation p) (M β) ≤ 1 ∧
        IsLineTaylor (fun z ↦ M β (fun σ ↦ s_prof σ * z σ)) (S_M β)) ∧
      ∀ α : JetModuleCriterion.JetIdx X D,
        JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
          Submodule.span (valRingCp p)
            (Set.range fun β : JetModuleCriterion.JetIdx X D ↦
              JetModuleCriterion.jetTrunc D ((S_M β).map ιₚ)) := by
  classical
  -- Step 1: Build degree-`2` unit section `s₂` and degree-`(q - 3 * D)` unit section `h_rem`.
  obtain ⟨b₂, hb₂_mem, hs₂_mem, hs₂_norm, hs₂_zero⟩ :=
    exists_degTwo_unit_section_of_cubic_unit hp6 h_unim h_amp h_mult h_symm
      hΘ₁_mem hΘ₁_norm hs₀_mem hs₀_norm hs₀_zero
  let s₂ : (X → ℂ) → ℂ := H₁.thetaShift (b₂ : X → ℂ) Θ₁ * H₁.thetaShift (-(b₂ : X → ℂ)) Θ₁
  have hneg_b₂ : 6 • (-(b₂ : X → ℂ)) ∈ L := by
    rw [smul_neg]; exact L.neg_mem hb₂_mem
  obtain ⟨S_b₂, hSb₂_tay, hSb₂_int⟩ := hΘ_jet_int b₂ hb₂_mem
  obtain ⟨S_nb₂, hSnb₂_tay, hSnb₂_int⟩ := hΘ_jet_int (-b₂) hneg_b₂
  let S₂ : MvPowerSeries X ℂ := S_b₂ * S_nb₂
  have h_scale_diff : Differentiable ℂ (fun z : X → ℂ ↦ fun σ ↦ s_prof σ * z σ) :=
    differentiable_pi.2 fun σ ↦ (differentiable_const _).mul (differentiable_apply σ)
  have hS₂_tay : IsLineTaylor (fun z ↦ s₂ (fun σ ↦ s_prof σ * z σ)) S₂ :=
    isLineTaylor_mul
      ((differentiable_of_mem_thetaSpace (h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem _)).comp h_scale_diff)
      ((differentiable_of_mem_thetaSpace (h_amp.isAppellHumbert.thetaShift_mem hΘ₁_mem _)).comp h_scale_diff)
      hSb₂_tay hSnb₂_tay
  have h_int_mul {A B : MvPowerSeries X ℂ}
      (hA : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α A)‖ ≤ 1)
      (hB : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α B)‖ ≤ 1) :
      ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α (A * B))‖ ≤ 1 := by
    intro α hα
    rw [MvPowerSeries.coeff_mul, map_sum]
    have h_sum_le : ∀ (s : Finset ((X →₀ ℕ) × (X →₀ ℕ))),
        (∀ x ∈ s, ‖ιₚ (MvPowerSeries.coeff x.1 A * MvPowerSeries.coeff x.2 B)‖ ≤ 1) →
        ‖∑ x ∈ s, ιₚ (MvPowerSeries.coeff x.1 A * MvPowerSeries.coeff x.2 B)‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (hs a (Finset.mem_insert_self a s))
            (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)))
    refine h_sum_le _ fun p_ad hp_ad ↦ ?_
    have hadd : p_ad.1 + p_ad.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.1 hp_ad
    have hd1 : p_ad.1.degree ≤ D := by
      have : p_ad.1.degree + p_ad.2.degree = α.degree := by rw [← map_add, hadd]
      omega
    have hd2 : p_ad.2.degree ≤ D := by
      have : p_ad.1.degree + p_ad.2.degree = α.degree := by rw [← map_add, hadd]
      omega
    rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hB p_ad.2 hd2) (norm_nonneg _)).trans
      (by simpa using hA p_ad.1 hd1)
  have h_int_pow {A : MvPowerSeries X ℂ}
      (hA : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α A)‖ ≤ 1) (k : ℕ) :
      ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α (A ^ k))‖ ≤ 1 := by
    induction k with
    | zero =>
      intro α _
      rw [pow_zero, MvPowerSeries.coeff_one]
      split_ifs <;> simp
    | succ k ih =>
      rw [pow_succ]
      exact h_int_mul ih hA
  have hS₂_int : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α S₂)‖ ≤ 1 :=
    h_int_mul hSb₂_int hSnb₂_int
  obtain ⟨c₂, c₃, hc_eq⟩ := exists_two_mul_add_three_mul_eq (m := q - 3 * D) (by omega)
  let h_rem : (X → ℂ) → ℂ := s₂ ^ c₂ * s₀ ^ c₃
  let S_h : MvPowerSeries X ℂ := S₂ ^ c₂ * S₀ ^ c₃
  have hh_mem : h_rem ∈ ((q - 3 * D) • H₁).thetaSpace (χ₁ ^ (q - 3 * D)) := by
    have h1 := pow_mem_thetaSpace (d := 2) hs₂_mem c₂
    have h2 := pow_mem_thetaSpace (d := 3) hs₀_mem c₃
    have h12 := thetaSpace.mul h1 h2
    have hf : (2 * c₂) • H₁ + (3 * c₃) • H₁ = (q - 3 * D) • H₁ := by rw [← add_smul, hc_eq]
    have hc : χ₁ ^ (2 * c₂) * χ₁ ^ (3 * c₃) = χ₁ ^ (q - 3 * D) := by rw [← pow_add, hc_eq]
    rwa [hf, hc] at h12
  have hh_norm : ((q - 3 * D) • H₁).thetaNorm (padicPlaceValuation p) h_rem ≤ 1 := by
    rw [LatticeForm.thetaNorm]
    refine ciSup_le fun w ↦ ?_
    have hf : (q - 3 * D) • H₁ = (2 * c₂) • H₁ + (3 * c₃) • H₁ := by rw [← add_smul, hc_eq]
    rw [hf, sizeAt_mul, Pi.mul_apply]
    have h1 : ((2 * c₂) • H₁).sizeAt (padicPlaceValuation p) (s₂ ^ c₂) w ≤ 1 := by
      rw [sizeAt_pow]
      exact pow_le_one'
        ((le_ciSup (bddAbove_of_mem_sizes (v := padicPlaceValuation p) (B := 2 • H₁)
          ⟨h_amp.nsmul (by norm_num), hs₂_mem⟩) w).trans hs₂_norm) _
    have h2 : ((3 * c₃) • H₁).sizeAt (padicPlaceValuation p) (s₀ ^ c₃) w ≤ 1 := by
      rw [sizeAt_pow]
      exact pow_le_one'
        ((le_ciSup (bddAbove_of_mem_sizes (v := padicPlaceValuation p) (B := 3 • H₁)
          ⟨h_amp.nsmul (by norm_num), hs₀_mem⟩) w).trans hs₀_norm) _
    exact mul_le_one' h1 h2
  have hh_zero : ‖ιₚ (h_rem 0)‖ = 1 := by
    change ‖ιₚ (s₂ 0 ^ c₂ * s₀ 0 ^ c₃)‖ = 1
    rw [map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, hs₂_zero, hs₀_zero,
      one_pow, one_pow, mul_one]
  have hSh_tay : IsLineTaylor (fun z ↦ h_rem (fun σ ↦ s_prof σ * z σ)) S_h :=
    isLineTaylor_mul
      (((differentiable_of_mem_thetaSpace hs₂_mem).comp h_scale_diff).pow c₂)
      (((differentiable_of_mem_thetaSpace hs₀_mem).comp h_scale_diff).pow c₃)
      (isLineTaylor_pow ((differentiable_of_mem_thetaSpace hs₂_mem).comp h_scale_diff) hS₂_tay c₂)
      (isLineTaylor_pow ((differentiable_of_mem_thetaSpace hs₀_mem).comp h_scale_diff) hS₀_tay c₃)
  have hSh_int : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖ιₚ (MvPowerSeries.coeff α S_h)‖ ≤ 1 :=
    h_int_mul (h_int_pow hS₂_int c₂) (h_int_pow hS₀_int c₃)
  -- Step 2: Build the monomial sections `M β = h_rem * s₀ ^ (D - |β|) * ∏ τ, s_dir τ ^ β τ`.
  let M (β : JetModuleCriterion.JetIdx X D) : (X → ℂ) → ℂ :=
    h_rem * s₀ ^ (D - β.1.degree) * (β.1.prod fun τ k ↦ s_dir τ ^ k)
  let S_M (β : JetModuleCriterion.JetIdx X D) : MvPowerSeries X ℂ :=
    S_h * S₀ ^ (D - β.1.degree) * (β.1.prod fun τ k ↦ S_dir τ ^ k)
  have h0_size (w : torsionPoints L) :
      ((0 : ℕ) • H₁).sizeAt (padicPlaceValuation p) (1 : (X → ℂ) → ℂ) w = 1 := by
    rw [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, zero_smul]
    simp
  have h_prod_spec (α : X →₀ ℕ) :
      (α.prod fun τ k ↦ s_dir τ ^ k) ∈ ((3 * α.degree) • H₁).thetaSpace (χ₁ ^ (3 * α.degree)) ∧
      ((3 * α.degree) • H₁).thetaNorm (padicPlaceValuation p) (α.prod fun τ k ↦ s_dir τ ^ k) ≤ 1 ∧
      IsLineTaylor (fun z ↦ (α.prod fun τ k ↦ s_dir τ ^ k) (fun σ ↦ s_prof σ * z σ))
        (α.prod fun τ k ↦ S_dir τ ^ k) := by
    induction α using Finsupp.induction with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [Finsupp.prod_zero_index, map_zero, mul_zero, zero_smul, pow_zero]
        exact ⟨differentiable_const 1, fun _ _ _ ↦ by simp⟩
      · simp only [Finsupp.prod_zero_index, map_zero, mul_zero]
        rw [LatticeForm.thetaNorm]
        exact ciSup_le fun w ↦ (h0_size w).le
      · simp only [Finsupp.prod_zero_index]
        intro v
        have h_sub : HasSubst (fun i : X ↦ v i • (PowerSeries.X : PowerSeries ℂ)) :=
          hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X]
        change taylorAtZero (fun _ : ℂ ↦ (1 : ℂ)) = _
        rw [taylorAtZero_const]
        have hC1 : (PowerSeries.C (1 : ℂ) : PowerSeries ℂ) = 1 := map_one _
        rw [hC1, ← MvPowerSeries.coe_substAlgHom h_sub, map_one]
    | single_add τ k γ hτ hk ih =>
      have hprod_f : ((Finsupp.single τ k + γ).prod fun i m ↦ s_dir i ^ m) =
          s_dir τ ^ k * (γ.prod fun i m ↦ s_dir i ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
          Finsupp.prod_single_index (by simp)]
      have hprod_S : ((Finsupp.single τ k + γ).prod fun i m ↦ S_dir i ^ m) =
          S_dir τ ^ k * (γ.prod fun i m ↦ S_dir i ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
          Finsupp.prod_single_index (by simp)]
      have hdeg : 3 * (Finsupp.single τ k + γ).degree = 3 * k + 3 * γ.degree := by
        rw [map_add, Finsupp.degree_single, Nat.mul_add]
      rw [hprod_f, hprod_S, hdeg]
      have hk_mem := pow_mem_thetaSpace (d := 3) (hs_mem τ) k
      refine ⟨?_, ?_, ?_⟩
      · have hm := thetaSpace.mul hk_mem ih.1
        rwa [← add_smul, ← pow_add] at hm
      · rw [LatticeForm.thetaNorm]
        refine ciSup_le fun w ↦ ?_
        rw [add_smul, sizeAt_mul, Pi.mul_apply]
        have h1 : ((3 * k) • H₁).sizeAt (padicPlaceValuation p) (s_dir τ ^ k) w ≤ 1 := by
          rw [sizeAt_pow]
          exact pow_le_one'
            ((le_ciSup (bddAbove_of_mem_sizes (v := padicPlaceValuation p) (B := 3 • H₁)
              ⟨h_amp.nsmul (by norm_num), hs_mem τ⟩) w).trans (hs_norm τ)) _
        have h2 : ((3 * γ.degree) • H₁).sizeAt (padicPlaceValuation p)
            (γ.prod fun i m ↦ s_dir i ^ m) w ≤ 1 := by
          by_cases hγ0 : γ.degree = 0
          · have hγz : γ = 0 := by
              ext i
              by_contra hi
              have h_le : γ i ≤ γ.degree :=
                Finset.single_le_sum (f := fun j ↦ γ j) (fun _ _ ↦ Nat.zero_le _)
                  (Finsupp.mem_support_iff.2 hi)
              have h_pos : 0 < γ i := Nat.pos_of_ne_zero hi
              omega
            subst hγz
            simp only [map_zero, mul_zero, Finsupp.prod_zero_index]
            exact (h0_size w).le
          · exact (le_ciSup (bddAbove_of_mem_sizes (v := padicPlaceValuation p) (B := (3 * γ.degree) • H₁)
              ⟨h_amp.nsmul (mul_ne_zero (by norm_num) hγ0), ih.1⟩) w).trans ih.2.1
        exact mul_le_one' h1 h2
      · exact isLineTaylor_mul
          (((differentiable_of_mem_thetaSpace (hs_mem τ)).comp h_scale_diff).pow k)
          ((differentiable_of_mem_thetaSpace ih.1).comp h_scale_diff)
          (isLineTaylor_pow ((differentiable_of_mem_thetaSpace (hs_mem τ)).comp h_scale_diff) (hS_tay τ) k)
          ih.2.2
  have hM_spec (β : JetModuleCriterion.JetIdx X D) :
      M β ∈ (q • H₁).thetaSpace (χ₁ ^ q) ∧
      (q • H₁).thetaNorm (padicPlaceValuation p) (M β) ≤ 1 ∧
      IsLineTaylor (fun z ↦ M β (fun σ ↦ s_prof σ * z σ)) (S_M β) := by
    have hβ_deg : q - 3 * D + 3 * (D - β.1.degree) + 3 * β.1.degree = q := by
      have := β.2; omega
    have h1 := pow_mem_thetaSpace (d := 3) hs₀_mem (D - β.1.degree)
    have h2 := h_prod_spec β.1
    refine ⟨?_, ?_, ?_⟩
    · have hm := thetaSpace.mul (thetaSpace.mul hh_mem h1) h2.1
      rwa [← add_smul, ← add_smul, ← pow_add, ← pow_add, hβ_deg] at hm
    · rw [LatticeForm.thetaNorm]
      refine ciSup_le fun w ↦ ?_
      dsimp only [M]
      rw [← hβ_deg, add_smul, add_smul, sizeAt_mul, Pi.mul_apply, sizeAt_mul, Pi.mul_apply]
      have ha : ((q - 3 * D) • H₁).sizeAt (padicPlaceValuation p) h_rem w ≤ 1 :=
        (le_ciSup (bddAbove_of_mem_sizes (v := padicPlaceValuation p) (B := (q - 3 * D) • H₁)
          ⟨h_amp.nsmul (by omega), hh_mem⟩) w).trans hh_norm
      have hb : ((3 * (D - β.1.degree)) • H₁).sizeAt (padicPlaceValuation p) (s₀ ^ (D - β.1.degree)) w ≤ 1 := by
        rw [sizeAt_pow]
        exact pow_le_one'
          ((le_ciSup (bddAbove_of_mem_sizes (v := padicPlaceValuation p) (B := 3 • H₁)
            ⟨h_amp.nsmul (by norm_num), hs₀_mem⟩) w).trans hs₀_norm) _
      have hc : ((3 * β.1.degree) • H₁).sizeAt (padicPlaceValuation p)
          (β.1.prod fun τ k ↦ s_dir τ ^ k) w ≤ 1 := by
        by_cases h0 : β.1.degree = 0
        · have hβz : β.1 = 0 := by
            ext i; by_contra hi
            have h_le : β.1 i ≤ β.1.degree :=
              Finset.single_le_sum (f := fun j ↦ β.1 j) (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.2 hi)
            have h_pos : 0 < β.1 i := Nat.pos_of_ne_zero hi
            omega
          rw [hβz, map_zero, mul_zero, Finsupp.prod_zero_index]
          exact (h0_size w).le
        · exact (le_ciSup (bddAbove_of_mem_sizes (v := padicPlaceValuation p) (B := (3 * β.1.degree) • H₁)
            ⟨h_amp.nsmul (mul_ne_zero (by norm_num) h0), h2.1⟩) w).trans h2.2.1
      exact mul_le_one' (mul_le_one' ha hb) hc
    · have hdh : Differentiable ℂ (fun z : X → ℂ ↦ h_rem (fun σ ↦ s_prof σ * z σ)) :=
        (differentiable_of_mem_thetaSpace hh_mem).comp h_scale_diff
      have hds0 : Differentiable ℂ (fun z : X → ℂ ↦ s₀ (fun σ ↦ s_prof σ * z σ)) :=
        (differentiable_of_mem_thetaSpace hs₀_mem).comp h_scale_diff
      have hd2 : Differentiable ℂ (fun z : X → ℂ ↦ (β.1.prod fun τ k ↦ s_dir τ ^ k) (fun σ ↦ s_prof σ * z σ)) :=
        (differentiable_of_mem_thetaSpace h2.1).comp h_scale_diff
      have ht_pow : IsLineTaylor ((fun z : X → ℂ ↦ s₀ (fun σ ↦ s_prof σ * z σ)) ^ (D - β.1.degree))
          (S₀ ^ (D - β.1.degree)) :=
        isLineTaylor_pow hds0 hS₀_tay (D - β.1.degree)
      have ht_12 : IsLineTaylor
          ((fun z : X → ℂ ↦ h_rem (fun σ ↦ s_prof σ * z σ)) *
            (fun z : X → ℂ ↦ s₀ (fun σ ↦ s_prof σ * z σ)) ^ (D - β.1.degree))
          (S_h * S₀ ^ (D - β.1.degree)) :=
        isLineTaylor_mul hdh (hds0.pow (D - β.1.degree)) hSh_tay ht_pow
      have h_fn_M : (fun z : X → ℂ ↦ M β (fun σ ↦ s_prof σ * z σ)) =
          ((fun z : X → ℂ ↦ h_rem (fun σ ↦ s_prof σ * z σ)) *
            (fun z : X → ℂ ↦ s₀ (fun σ ↦ s_prof σ * z σ)) ^ (D - β.1.degree)) *
          (fun z : X → ℂ ↦ (β.1.prod fun τ k ↦ s_dir τ ^ k) (fun σ ↦ s_prof σ * z σ)) := by
        funext z; rfl
      rw [h_fn_M]
      exact isLineTaylor_mul (hdh.mul (hds0.pow (D - β.1.degree))) hd2 ht_12 h2.2.2
  -- Step 3: Show `jetFrameLattice D f_frame T = integralJetSpace X D` via `jetFrameLattice_eq_integralJetSpace_of_truncUnit`.
  let S₀_p : MvPowerSeries X ℂ_[p] := S₀.map ιₚ
  let S_h_p : MvPowerSeries X ℂ_[p] := S_h.map ιₚ
  let S_dir_p (τ : X) : MvPowerSeries X ℂ_[p] := (S_dir τ).map ιₚ
  have h_zero_prof : (fun σ : X ↦ s_prof σ * (0 : X → ℂ) σ) = 0 := funext fun _ ↦ mul_zero _
  have hS₀_c0 : MvPowerSeries.constantCoeff S₀ = s₀ 0 := by
    rw [hS₀_tay.constantCoeff_eq, h_zero_prof]
  have hSh_c0 : MvPowerSeries.constantCoeff S_h = h_rem 0 := by
    rw [hSh_tay.constantCoeff_eq, h_zero_prof]
  have hSdir_c0 (τ : X) : MvPowerSeries.constantCoeff (S_dir τ) = 0 := by
    rw [(hS_tay τ).constantCoeff_eq, h_zero_prof, hs_zero τ]
  have hS₀p_c0 : ‖MvPowerSeries.constantCoeff S₀_p‖ = 1 := by
    rw [MvPowerSeries.constantCoeff_map, hS₀_c0]; exact hs₀_zero
  have hS₀p_unit : IsUnit S₀_p :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (norm_ne_zero_iff.1 (by simp [hS₀p_c0])))
  obtain ⟨S₀_inv, hS₀_mul⟩ := hS₀p_unit.exists_right_inv
  have hS₀inv_mul : S₀_inv * S₀_p = 1 := mul_comm S₀_p S₀_inv ▸ hS₀_mul
  let cut (F : MvPowerSeries X ℂ_[p]) (hF : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖MvPowerSeries.coeff α F‖ ≤ 1) :
      MvPowerSeries X (valRingCp p) :=
    fun α ↦ if h : α.degree ≤ D then ⟨MvPowerSeries.coeff α F, hF α h⟩ else 0
  have hcut_coeff (F : MvPowerSeries X ℂ_[p]) (hF : ∀ α : X →₀ ℕ, α.degree ≤ D → ‖MvPowerSeries.coeff α F‖ ≤ 1)
      (α : X →₀ ℕ) (hα : α.degree ≤ D) :
      ((MvPowerSeries.coeff α (cut F hF) : valRingCp p) : ℂ_[p]) = MvPowerSeries.coeff α F := by
    change ((cut F hF α : valRingCp p) : ℂ_[p]) = _
    simp [cut, hα]
  let S₀_int : MvPowerSeries X (valRingCp p) :=
    cut S₀_p (fun α hα ↦ by rw [MvPowerSeries.coeff_map]; exact hS₀_int α hα)
  have hS₀_int_unit : IsUnit S₀_int := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_integer_iff_norm_eq_one,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      hcut_coeff S₀_p _ 0 (by simp), MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact hS₀p_c0
  obtain ⟨S₀_int_inv, hS₀_int_mul⟩ := hS₀_int_unit.exists_right_inv
  have h_inv_agree (α : X →₀ ℕ) (hα : α.degree ≤ D) :
      MvPowerSeries.coeff α S₀_inv = ((MvPowerSeries.coeff α S₀_int_inv : valRingCp p) : ℂ_[p]) := by
    have h_trunc_S₀ : JetModuleCriterion.jetTrunc D (S₀_int.map (valRingCp p).subtype) =
        JetModuleCriterion.jetTrunc D S₀_p := by
      ext β
      change MvPowerSeries.coeff β.1 (S₀_int.map (valRingCp p).subtype) = MvPowerSeries.coeff β.1 S₀_p
      rw [MvPowerSeries.coeff_map]
      exact hcut_coeff S₀_p _ β.1 β.2
    have h1 : LevelPrimeJetImage.seriesOnJet D S₀_p =
        LevelPrimeJetImage.seriesOnJet D (S₀_int.map (valRingCp p).subtype) := by
      apply (LevelPrimeJetImage.jetRingCoeffs_bijective D).1
      rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet]
      exact h_trunc_S₀.symm
    have h_inv_jet : LevelPrimeJetImage.seriesOnJet D S₀_inv =
        LevelPrimeJetImage.seriesOnJet D (S₀_int_inv.map (valRingCp p).subtype) := by
      have h_mul1 : LevelPrimeJetImage.seriesOnJet D S₀_inv * LevelPrimeJetImage.seriesOnJet D S₀_p = 1 := by
        rw [← map_mul, hS₀inv_mul, map_one]
      have h_mul2 : LevelPrimeJetImage.seriesOnJet D (S₀_int.map (valRingCp p).subtype) *
          LevelPrimeJetImage.seriesOnJet D (S₀_int_inv.map (valRingCp p).subtype) = 1 := by
        rw [← map_mul, ← map_mul, hS₀_int_mul, map_one, map_one]
      calc LevelPrimeJetImage.seriesOnJet D S₀_inv
          = LevelPrimeJetImage.seriesOnJet D S₀_inv * 1 := (mul_one _).symm
        _ = LevelPrimeJetImage.seriesOnJet D S₀_inv *
              (LevelPrimeJetImage.seriesOnJet D S₀_p *
                LevelPrimeJetImage.seriesOnJet D (S₀_int_inv.map (valRingCp p).subtype)) := by
              rw [← h1] at h_mul2; rw [← h_mul2]
        _ = (LevelPrimeJetImage.seriesOnJet D S₀_inv * LevelPrimeJetImage.seriesOnJet D S₀_p) *
              LevelPrimeJetImage.seriesOnJet D (S₀_int_inv.map (valRingCp p).subtype) := (mul_assoc _ _ _).symm
        _ = LevelPrimeJetImage.seriesOnJet D (S₀_int_inv.map (valRingCp p).subtype) := by
              rw [h_mul1, one_mul]
    have h2 := congrFun (congrArg (LevelPrimeJetImage.jetRingCoeffs D) h_inv_jet) ⟨α, hα⟩
    rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet] at h2
    simpa [JetModuleCriterion.jetTrunc_apply, MvPowerSeries.coeff_map] using h2
  let f_frame : MvPowerSeries X ℂ_[p] := S_h_p * S₀_p ^ D
  let T (τ : X) : MvPowerSeries X ℂ_[p] := S_dir_p τ * S₀_inv
  have hT0 (τ : X) : MvPowerSeries.constantCoeff (T τ) = 0 := by
    simp [T, S_dir_p, hSdir_c0 τ]
  let Sh_int : MvPowerSeries X (valRingCp p) :=
    cut S_h_p (fun α hα ↦ by rw [MvPowerSeries.coeff_map]; exact hSh_int α hα)
  let Sdir_int (τ : X) : MvPowerSeries X (valRingCp p) :=
    cut (S_dir_p τ) (fun α hα ↦ by rw [MvPowerSeries.coeff_map]; exact hS_int τ α hα)
  let f_int : MvPowerSeries X (valRingCp p) := Sh_int * S₀_int ^ D
  let T_int (τ : X) : MvPowerSeries X (valRingCp p) := Sdir_int τ * S₀_int_inv
  have hf_int_unit : IsUnit (MvPowerSeries.constantCoeff f_int) := by
    dsimp only [f_int]
    rw [map_mul, map_pow, isUnit_integer_iff_norm_eq_one]
    change ‖((MvPowerSeries.constantCoeff Sh_int : valRingCp p) : ℂ_[p]) *
        ((MvPowerSeries.constantCoeff S₀_int : valRingCp p) : ℂ_[p]) ^ D‖ = 1
    rw [norm_mul, norm_pow]
    have h1 : ‖((MvPowerSeries.constantCoeff Sh_int : valRingCp p) : ℂ_[p])‖ = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hcut_coeff S_h_p _ 0 (by simp),
        MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_map, hSh_c0]
      exact hh_zero
    have h2 : ‖((MvPowerSeries.constantCoeff S₀_int : valRingCp p) : ℂ_[p])‖ = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hcut_coeff S₀_p _ 0 (by simp),
        MvPowerSeries.coeff_zero_eq_constantCoeff]
      exact hS₀p_c0
    rw [h1, h2, one_pow, mul_one]
  have hf_agree : ∀ α : X →₀ ℕ, α.degree ≤ D →
      MvPowerSeries.coeff α f_frame = MvPowerSeries.coeff α (f_int.map (valRingCp p).subtype) := by
    intro α hα
    have h1 : LevelPrimeJetImage.seriesOnJet D S_h_p =
        LevelPrimeJetImage.seriesOnJet D (Sh_int.map (valRingCp p).subtype) := by
      apply (LevelPrimeJetImage.jetRingCoeffs_bijective D).1
      rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet]
      ext β; simpa [JetModuleCriterion.jetTrunc_apply, MvPowerSeries.coeff_map] using
        (hcut_coeff S_h_p _ β.1 β.2).symm
    have h2 : LevelPrimeJetImage.seriesOnJet D S₀_p =
        LevelPrimeJetImage.seriesOnJet D (S₀_int.map (valRingCp p).subtype) := by
      apply (LevelPrimeJetImage.jetRingCoeffs_bijective D).1
      rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet]
      ext β; simpa [JetModuleCriterion.jetTrunc_apply, MvPowerSeries.coeff_map] using
        (hcut_coeff S₀_p _ β.1 β.2).symm
    have heq : LevelPrimeJetImage.seriesOnJet D f_frame =
        LevelPrimeJetImage.seriesOnJet D (f_int.map (valRingCp p).subtype) := by
      simp only [f_frame, f_int, map_mul, map_pow, h1, h2]
    have h3 := congrFun (congrArg (LevelPrimeJetImage.jetRingCoeffs D) heq) ⟨α, hα⟩
    rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet] at h3
    exact h3
  have hT_int0 (τ : X) : MvPowerSeries.constantCoeff (T_int τ) = 0 := by
    rw [map_mul]
    have h1 : MvPowerSeries.constantCoeff (Sdir_int τ) = 0 := by
      apply Subtype.ext
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hcut_coeff (S_dir_p τ) _ 0 (by simp),
        MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_map, hSdir_c0 τ, map_zero]
      rfl
    rw [h1, zero_mul]
  have hT_agree (τ : X) (α : X →₀ ℕ) (hα : α.degree ≤ D) :
      MvPowerSeries.coeff α (T τ) = MvPowerSeries.coeff α ((T_int τ).map (valRingCp p).subtype) := by
    have h1 : LevelPrimeJetImage.seriesOnJet D (S_dir_p τ) =
        LevelPrimeJetImage.seriesOnJet D ((Sdir_int τ).map (valRingCp p).subtype) := by
      apply (LevelPrimeJetImage.jetRingCoeffs_bijective D).1
      rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet]
      ext β; simpa [JetModuleCriterion.jetTrunc_apply, MvPowerSeries.coeff_map] using
        (hcut_coeff (S_dir_p τ) _ β.1 β.2).symm
    have h2 : LevelPrimeJetImage.seriesOnJet D S₀_inv =
        LevelPrimeJetImage.seriesOnJet D (S₀_int_inv.map (valRingCp p).subtype) := by
      apply (LevelPrimeJetImage.jetRingCoeffs_bijective D).1
      rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet]
      ext β; simpa [JetModuleCriterion.jetTrunc_apply, MvPowerSeries.coeff_map] using
        h_inv_agree β.1 β.2
    have heq : LevelPrimeJetImage.seriesOnJet D (T τ) =
        LevelPrimeJetImage.seriesOnJet D ((T_int τ).map (valRingCp p).subtype) := by
      simp only [T, T_int, map_mul, h1, h2]
    have h3 := congrFun (congrArg (LevelPrimeJetImage.jetRingCoeffs D) heq) ⟨α, hα⟩
    rw [LevelPrimeJetImage.jetRingCoeffs_seriesOnJet, LevelPrimeJetImage.jetRingCoeffs_seriesOnJet] at h3
    exact h3
  -- Handle `D = 0` directly from `‖ιₚ (h_rem 0)‖ = 1`; for `1 ≤ D`, apply `jetFrameLattice_eq_integralJetSpace_of_truncUnit`.
  by_cases hD0 : D = 0
  · refine ⟨M, S_M, hM_spec, fun α ↦ ?_⟩
    have hα0 : α.1 = 0 := by
      ext i; by_contra hi
      have h_le : α.1 i ≤ α.1.degree :=
        Finset.single_le_sum (f := fun j ↦ α.1 j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.2 hi)
      have h_pos : 0 < α.1 i := Nat.pos_of_ne_zero hi
      have := α.2; omega
    have h_inv_le : ‖(ιₚ (h_rem 0))⁻¹‖ ≤ 1 := by rw [norm_inv, hh_zero, inv_one]
    let u_inv : valRingCp p := ⟨(ιₚ (h_rem 0))⁻¹, h_inv_le⟩
    have h_eq : u_inv • JetModuleCriterion.jetTrunc D ((S_M ⟨0, by simp⟩).map ιₚ) =
        JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) := by
      ext γ
      have hγ0 : γ.1 = 0 := by
        ext i; by_contra hi
        have h_le : γ.1 i ≤ γ.1.degree :=
          Finset.single_le_sum (f := fun j ↦ γ.1 j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hi)
        have h_pos : 0 < γ.1 i := Nat.pos_of_ne_zero hi
        have := γ.2; omega
      change (ιₚ (h_rem 0))⁻¹ * MvPowerSeries.coeff γ.1 ((S_M ⟨0, by simp⟩).map ιₚ) =
        MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))
      rw [hγ0, hα0, MvPowerSeries.coeff_monomial, ite_eq_left rfl,
        MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_map]
      have hSM0 : MvPowerSeries.constantCoeff (S_M ⟨0, by simp⟩) = h_rem 0 := by
        simp [S_M, hD0, hSh_c0]
      rw [hSM0, inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hh_zero]))]
    rw [← h_eq]
    exact Submodule.smul_mem _ u_inv (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)
  · have h1_le_D : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hJ_int : IsUnit (Matrix.of fun τ σ : X ↦ MvPowerSeries.coeff (Finsupp.single σ 1) (T_int τ)).det := by
      rw [isUnit_integer_iff_norm_eq_one]
      let J := Matrix.of fun τ σ : X ↦ MvPowerSeries.coeff (Finsupp.single σ 1) (T_int τ)
      change ‖(valRingCp p).subtype J.det‖ = 1
      rw [RingHom.map_det]
      have h_map_J : ((valRingCp p).subtype.mapMatrix J) =
          ιₚ.mapMatrix (Matrix.of fun τ σ : X ↦
            s_prof σ * deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0) := by
        ext τ σ
        change (valRingCp p).subtype (MvPowerSeries.coeff (Finsupp.single σ 1) (T_int τ)) = _
        rw [← MvPowerSeries.coeff_map,
          ← hT_agree τ (Finsupp.single σ 1) (by simpa using h1_le_D)]
        have h_coeff_T : MvPowerSeries.coeff (Finsupp.single σ 1) (T τ) =
            MvPowerSeries.coeff (Finsupp.single σ 1) (S_dir_p τ) * MvPowerSeries.constantCoeff S₀_inv := by
          dsimp only [T]
          rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single σ 1, 0)]
          · simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
          · intro q hq hne
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
            have hq1_deg : q.1.degree + q.2.degree = 1 := by rw [← map_add, hadd]; simp
            by_cases h10 : q.1 = 0
            · rw [h10, MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.constantCoeff_map,
                hSdir_c0 τ, map_zero, zero_mul]
            · have hq1_pos : 0 < q.1.degree := by
                rw [Nat.pos_iff_ne_zero]; intro hd; apply h10; ext x
                by_contra hx
                have h_le : q.1 x ≤ q.1.degree :=
                  Finset.single_le_sum (f := fun j ↦ q.1 j) (fun _ _ ↦ Nat.zero_le _)
                    (Finsupp.mem_support_iff.2 hx)
                have h_pos : 0 < q.1 x := Nat.pos_of_ne_zero hx
                omega
              have hq2_zero : q.2 = 0 := by
                ext x; by_contra hx
                have h_le : q.2 x ≤ q.2.degree :=
                  Finset.single_le_sum (f := fun j ↦ q.2 j) (fun _ _ ↦ Nat.zero_le _)
                    (Finsupp.mem_support_iff.2 hx)
                have h_pos : 0 < q.2 x := Nat.pos_of_ne_zero hx
                omega
              rw [hq2_zero, add_zero] at hadd
              exact absurd (Prod.ext hadd hq2_zero) hne
          · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero _)) h
        have h_inv_c0 : MvPowerSeries.constantCoeff S₀_inv = (ιₚ (s₀ 0))⁻¹ := by
          have h1 := congrArg MvPowerSeries.constantCoeff hS₀_mul
          rw [map_mul, map_one, MvPowerSeries.constantCoeff_map, hS₀_c0] at h1
          have hne : ιₚ (s₀ 0) ≠ 0 := norm_ne_zero_iff.1 (by simp [hs₀_zero])
          exact mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)
        have h_lin_dir : MvPowerSeries.coeff (Finsupp.single σ 1) (S_dir τ) =
            s_prof σ * deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t)) 0 := by
          rw [coeff_single_of_isLineTaylor (hS_tay τ) σ]
          have hfn : (fun t : ℂ ↦ s_dir τ (fun i ↦ s_prof i * (Pi.single σ t : X → ℂ) i)) =
              fun t : ℂ ↦ (fun w : ℂ ↦ s_dir τ (Pi.single σ w)) (s_prof σ * t) := by
            funext t; congr 1; ext i
            by_cases hi : i = σ
            · subst hi; simp
            · simp [hi]
          rw [hfn]
          simpa [mul_zero] using deriv_comp_mul_left (s_prof σ) (f := fun w : ℂ ↦ s_dir τ (Pi.single σ w)) (x := 0)
        have h_quot_deriv :
            deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0 =
              deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t)) 0 / s₀ 0 := by
          have hs0_ne : s₀ 0 ≠ 0 := fun h0 ↦ by simp [h0] at hs₀_zero
          have h_sing_diff : Differentiable ℂ (fun t : ℂ ↦ (Pi.single σ t : X → ℂ)) :=
            differentiable_pi.2 fun i ↦ by
              by_cases hi : i = σ
              · subst hi; simp
              · simp [hi, differentiable_const]
          have hd1 : DifferentiableAt ℂ (fun t : ℂ ↦ s_dir τ (Pi.single σ t)) 0 :=
            ((differentiable_of_mem_thetaSpace (hs_mem τ)).comp h_sing_diff).differentiableAt
          have hd2 : DifferentiableAt ℂ (fun t : ℂ ↦ s₀ (Pi.single σ t)) 0 :=
            ((differentiable_of_mem_thetaSpace hs₀_mem).comp h_sing_diff).differentiableAt
          rw [deriv_fun_div hd1 hd2 (by simpa [Pi.single_zero] using hs0_ne)]
          simp [Pi.single_zero, hs_zero τ, sq, div_mul_eq_div_div, mul_div_cancel_right₀ _ hs0_ne]
        rw [h_coeff_T]
        dsimp only [S_dir_p]
        change MvPowerSeries.coeff (Finsupp.single σ 1) ((S_dir τ).map ιₚ) *
            MvPowerSeries.constantCoeff S₀_inv =
          ιₚ (s_prof σ * deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0)
        rw [MvPowerSeries.coeff_map, h_lin_dir, h_inv_c0, h_quot_deriv,
          map_mul, map_mul, map_div₀, div_eq_mul_inv]
        ring
      rw [h_map_J, ← RingHom.map_det]
      exact h_jac
    refine ⟨M, S_M, hM_spec, fun α ↦ ?_⟩
    -- Compare `S_M β` with `f_frame * β.1.prod (T τ ^ k)`.
    have hSM_eq (β : JetModuleCriterion.JetIdx X D) :
        (S_M β).map ιₚ = f_frame * (β.1.prod fun τ k ↦ (T τ) ^ k) := by
      have h_prod_T : (β.1.prod fun τ k ↦ (T τ) ^ k) =
          (β.1.prod fun τ k ↦ (S_dir_p τ) ^ k) * S₀_inv ^ β.1.degree := by
        induction β.1 using Finsupp.induction with
        | zero => simp
        | single_add τ k γ hτ hk ih =>
          have h1 : ((Finsupp.single τ k + γ).prod fun i m ↦ (T i) ^ m) =
              (T τ) ^ k * (γ.prod fun i m ↦ (T i) ^ m) := by
            rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
              Finsupp.prod_single_index (by simp)]
          have h2 : ((Finsupp.single τ k + γ).prod fun i m ↦ (S_dir_p i) ^ m) =
              (S_dir_p τ) ^ k * (γ.prod fun i m ↦ (S_dir_p i) ^ m) := by
            rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add]),
              Finsupp.prod_single_index (by simp)]
          rw [h1, h2, ih, map_add, Finsupp.degree_single, pow_add, show T τ = S_dir_p τ * S₀_inv from rfl,
            mul_pow]
          ring
      have h_pow_cancel : S₀_p ^ D * S₀_inv ^ β.1.degree = S₀_p ^ (D - β.1.degree) := by
        calc S₀_p ^ D * S₀_inv ^ β.1.degree
            = S₀_p ^ ((D - β.1.degree) + β.1.degree) * S₀_inv ^ β.1.degree := by
                rw [Nat.sub_add_cancel β.2]
          _ = S₀_p ^ (D - β.1.degree) * (S₀_p * S₀_inv) ^ β.1.degree := by
                rw [pow_add, mul_assoc, mul_pow]
          _ = S₀_p ^ (D - β.1.degree) := by rw [hS₀_mul, one_pow, mul_one]
      have h_map_prod : (β.1.prod fun τ k ↦ S_dir τ ^ k).map ιₚ =
          β.1.prod fun τ k ↦ (S_dir_p τ) ^ k := by
        rw [Finsupp.prod, Finsupp.prod, map_prod]
        refine Finset.prod_congr rfl fun τ _ ↦ by rw [map_pow]
      simp only [S_M, map_mul, map_pow, h_map_prod, f_frame, h_prod_T]
      change S_h_p * S₀_p ^ (D - β.1.degree) * (β.1.prod fun τ k ↦ S_dir_p τ ^ k) = _
      calc S_h_p * S₀_p ^ (D - β.1.degree) * (β.1.prod fun τ k ↦ S_dir_p τ ^ k)
          = S_h_p * (S₀_p ^ D * S₀_inv ^ β.1.degree) * (β.1.prod fun τ k ↦ S_dir_p τ ^ k) := by
              rw [h_pow_cancel]
        _ = S_h_p * S₀_p ^ D * ((β.1.prod fun τ k ↦ S_dir_p τ ^ k) * S₀_inv ^ β.1.degree) := by ring
    have h_eq_lat :
        Submodule.span (valRingCp p)
          (Set.range fun β : JetModuleCriterion.JetIdx X D ↦
            JetModuleCriterion.jetTrunc D ((S_M β).map ιₚ)) =
        JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_frame hT0 := by
      rw [JetModuleCriterion.jetFrameLattice_eq_span_basis]
      congr 1
      ext v
      simp only [Set.mem_range, JetModuleCriterion.jetFrameBasis, hSM_eq]
    rw [h_eq_lat,
      LevelPrimeJetImage.jetFrameLattice_eq_integralJetSpace_of_truncUnit D hT0 hf_int_unit hf_agree
        hT_int0 hT_agree hJ_int]
    intro γ _
    change JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) γ ∈
      LinearMap.range (Algebra.linearMap (valRingCp p) ℂ_[p])
    rw [JetModuleCriterion.jetTrunc_apply, MvPowerSeries.coeff_monomial]
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

end DegreeQMonomialJetSurj

/-! ### Section 3: General-`k` Host → Tower Pullback (Theorem B & Combined Theorem AB for every totally real `k`) -/

section GeneralKTowerPullback

open Complex NNReal NumberField ComplexConjugate ThetaTori ThetaTori.LatticeForm Submodule
open Space WeilData Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **General-`k` block-Vandermonde `p`-adic unit determinant lemma:**
for EVERY totally real number field `k`, stage `s`, prime `p ∤ P.q₁ s`, per-place `p`-adic unit
multipliers `t : P.Φ s → ℂ`, and ANY `j`-indexed family of `r × r` host Jacobian matrices
`J : Fin [P.E s : P.F] → Matrix (InfinitePlace k) (InfinitePlace k) ℂ` each having `p`-adic unit
determinant, the full `(r · d) × (r · d)` tower matrix
`M_{τ₀, σ} = J (towerIndex τ₀).2 (towerIndex τ₀).1 (placeRow σ) * (t σ * conj (Φ σ ζ) ^ (towerIndex τ₀).2)`
has `p`-adic unit determinant (`‖ιₚ M.det‖ = 1`). -/
theorem norm_det_rowVandermonde_block_eq_one
    (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hp_q₁ : ¬ p ∣ P.q₁ s) (t : P.Φ s → ℂ) (ht : ∀ τ : P.Φ s, ‖ιₚ (t τ)‖ = 1)
    (J : Fin (Module.finrank P.F (P.E s)) → Matrix (InfinitePlace k) (InfinitePlace k) ℂ)
    (hJ : ∀ j, ‖ιₚ (J j).det‖ = 1) :
    ‖ιₚ (Matrix.of fun τ₀ σ : P.Φ s ↦
      J (P.towerIndex s τ₀).2 (P.towerIndex s τ₀).1 (P.placeRow s σ) *
        (t σ * conj (Φ σ (P.ζ s)) ^ (P.towerIndex s τ₀).2.val)).det‖ = 1 := by
  classical
  let d : ℕ := Module.finrank P.F (P.E s)
  let e : P.Φ s ≃ InfinitePlace k × Fin d := P.towerIndex s
  have hrow_card (ρ : InfinitePlace k) :
      Fintype.card {τ : P.Φ s // P.placeRow s τ = ρ} = d := by
    rw [Fintype.card_subtype, P.card_row s ρ]
  let rowEquiv (ρ : InfinitePlace k) : {τ : P.Φ s // P.placeRow s τ = ρ} ≃ Fin d :=
    Fintype.equivFinOfCardEq (hrow_card ρ)
  let e_row : P.Φ s ≃ InfinitePlace k × Fin d :=
    { toFun := fun τ ↦ (P.placeRow s τ, rowEquiv (P.placeRow s τ) ⟨τ, rfl⟩)
      invFun := fun x ↦ ((rowEquiv x.1).symm x.2).1
      left_inv := fun τ ↦ by simp
      right_inv := fun ⟨ρ, i⟩ ↦ by
        dsimp only
        set y := (rowEquiv ρ).symm i with hy
        rcases y with ⟨τ, hτ⟩
        have hτ' : P.placeRow s τ = ρ := hτ
        subst hτ'
        refine Prod.ext rfl ?_
        have hi : rowEquiv (P.placeRow s τ) ⟨τ, rfl⟩ = i := by
          change rowEquiv (P.placeRow s τ) ⟨τ, hτ⟩ = i
          rw [hy, Equiv.apply_symm_apply]
        exact hi }
  have he_row_fst (ρ : InfinitePlace k) (i : Fin d) :
      P.placeRow s (e_row.symm (ρ, i)) = ρ := ((rowEquiv ρ).symm i).2
  let M : Matrix (P.Φ s) (P.Φ s) ℂ :=
    Matrix.of fun τ₀ σ ↦
      J (e τ₀).2 (e τ₀).1 (P.placeRow s σ) * (t σ * conj (Φ σ (P.ζ s)) ^ (e τ₀).2.val)
  let M' : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    M.submatrix e.symm e_row.symm
  have hM'_det_norm : ‖ιₚ M'.det‖ = ‖ιₚ M.det‖ := by
    let σ : Equiv.Perm (InfinitePlace k × Fin d) := e.symm.trans e_row
    have h_eq : M' = (M.submatrix e.symm e.symm).submatrix id σ.symm := by
      ext a b; simp [M', σ]
    rw [h_eq, Matrix.det_permute', Matrix.det_submatrix_equiv_self, map_mul, norm_mul]
    have hsign : ‖ιₚ (Equiv.Perm.sign σ.symm : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h1 | h1 <;> simp [h1]
    rw [hsign, one_mul]
  change ‖ιₚ M.det‖ = 1
  rw [← hM'_det_norm]
  let A : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    Matrix.of fun a b ↦ if a.2 = b.2 then J a.2 a.1 b.1 else 0
  let B : Matrix (InfinitePlace k × Fin d) (InfinitePlace k × Fin d) ℂ :=
    Matrix.of fun a b ↦
      if a.1 = b.1 then
        t (e_row.symm b) * conj (Φ (e_row.symm b) (P.ζ s)) ^ a.2.val
      else 0
  have hM'_eq : M' = A * B := by
    ext ⟨ρ₀, j₀⟩ ⟨ρ', i⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have h_inner (ρ : InfinitePlace k) :
        ∑ j : Fin d, A (ρ₀, j₀) (ρ, j) * B (ρ, j) (ρ', i) =
          if ρ = ρ' then
            J j₀ ρ₀ ρ' * (t (e_row.symm (ρ', i)) * conj (Φ (e_row.symm (ρ', i)) (P.ζ s)) ^ j₀.val)
          else 0 := by
      rw [Finset.sum_eq_single j₀]
      · dsimp only [A, B, Matrix.of_apply]
        simp only [ite_true]
        split_ifs with hρ
        · subst hρ; rfl
        · simp
      · intro j _ hj; simp [A, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    simp_rw [h_inner]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, M', Matrix.submatrix_apply, M, Matrix.of_apply,
      he_row_fst, Equiv.apply_symm_apply]
  have hA_det : A.det = ∏ j : Fin d, (J j).det := by
    have hA_blk : A = Matrix.blockDiagonal J := by
      ext ⟨ρ₀, j₀⟩ ⟨ρ, j⟩
      simp [A, Matrix.blockDiagonal_apply]
    rw [hA_blk, Matrix.det_blockDiagonal]
  have hA_norm : ‖ιₚ A.det‖ = 1 := by
    rw [hA_det, map_prod, norm_prod]
    exact Finset.prod_eq_one fun j _ ↦ hJ j
  let zRow (ρ : InfinitePlace k) (i : Fin d) : ℂ := conj (Φ (e_row.symm (ρ, i)) (P.ζ s))
  let Bblock (ρ : InfinitePlace k) : Matrix (Fin d) (Fin d) ℂ :=
    (Matrix.vandermonde (zRow ρ)).transpose * Matrix.diagonal (fun i : Fin d ↦ t (e_row.symm (ρ, i)))
  have hB_blk : B.submatrix (Equiv.prodComm (Fin d) (InfinitePlace k))
      (Equiv.prodComm (Fin d) (InfinitePlace k)) = Matrix.blockDiagonal Bblock := by
    ext ⟨j, ρ⟩ ⟨i, ρ'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, B,
      Matrix.of_apply, Matrix.blockDiagonal_apply]
    split_ifs with hρ
    · subst hρ
      dsimp only [Bblock]
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
      dsimp only [zRow]
      ring
    · rfl
  have hB_det : B.det = ∏ ρ : InfinitePlace k, (Bblock ρ).det := by
    rw [← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin d) (InfinitePlace k)), hB_blk,
      Matrix.det_blockDiagonal]
  have hB_norm : ‖ιₚ B.det‖ = 1 := by
    rw [hB_det, map_prod, norm_prod]
    refine Finset.prod_eq_one fun ρ _ ↦ ?_
    rw [show (Bblock ρ).det = (Matrix.vandermonde (zRow ρ)).det *
        ∏ i : Fin d, t (e_row.symm (ρ, i)) by
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]]
    rw [Matrix.det_vandermonde, map_mul, map_prod, map_prod, norm_mul, norm_prod, norm_prod]
    have h_t_prod : (∏ i : Fin d, ‖ιₚ (t (e_row.symm (ρ, i)))‖) = 1 :=
      Finset.prod_eq_one fun i _ ↦ ht _
    have h_v_prod : ∏ i : Fin d, ‖ιₚ (∏ i' ∈ Finset.Ioi i, (zRow ρ i' - zRow ρ i))‖ = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [map_prod, norm_prod]
      refine Finset.prod_eq_one fun i' hi' ↦ ?_
      have hne_idx : i' ≠ i := (Finset.mem_Ioi.1 hi').ne'
      have hpow (r : Fin d) : zRow ρ r ^ P.q₁ s = 1 := by
        simp only [zRow, ← map_pow]
        rw [isPrimitiveRoot_zeta.pow_eq_one, map_one, map_one]
      have hne_z : zRow ρ i' ≠ zRow ρ i := by
        intro heq
        have hphi : Φ (e_row.symm (ρ, i')) (P.ζ s) = Φ (e_row.symm (ρ, i)) (P.ζ s) :=
          (starRingEnd ℂ).injective heq
        have hτ : e_row.symm (ρ, i') = e_row.symm (ρ, i) :=
          eq_of_phi_eq_of_isPrimitiveRoot isPrimitiveRoot_zeta
            ((he_row_fst ρ i').trans (he_row_fst ρ i).symm) hphi
        exact hne_idx (Prod.mk.inj (e_row.symm.injective hτ)).2
      exact Parameters.norm_iota_sub_eq_one_of_pow_eq_one hp_q₁ (hpow i') (hpow i) hne_z
    rw [h_v_prod, h_t_prod, mul_one]
  rw [hM'_eq, Matrix.det_mul, map_mul, norm_mul, hA_norm, hB_norm, mul_one]

/-- The relative degree `[P.E s : P.F]` is at most `P.q₁ s`. -/
private lemma finrank_E_le_q₁ (P : Parameters k) (s : ℕ) :
    Module.finrank P.F (P.E s) ≤ P.q₁ s := by
  have hζ : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := isPrimitiveRoot_zeta
  have hdeg : Module.finrank P.F (P.E s) = (minpoly P.F (P.ζ s)).natDegree := by
    rw [← hζ.powerBasis_dim P.F, PowerBasis.finrank]
  rw [hdeg]
  have hdvd : minpoly P.F (P.ζ s) ∣ Polynomial.X ^ P.q₁ s - 1 := by
    refine minpoly.dvd P.F (P.ζ s) ?_
    simp [hζ.pow_eq_one]
  have hne : (Polynomial.X : Polynomial P.F) ^ P.q₁ s - 1 ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C 1 (NeZero.ne (P.q₁ s))).ne_zero
  calc (minpoly P.F (P.ζ s)).natDegree
      ≤ ((Polynomial.X : Polynomial P.F) ^ P.q₁ s - 1).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
    _ = P.q₁ s := by simpa using Polynomial.natDegree_X_pow_sub_C (R := P.F) (n := P.q₁ s) (a := (1 : P.F))

/-- Product of `ℝ≥0` numbers `≤ 1` equals `1` implies every factor equals `1`. -/
private lemma prod_eq_one_of_le_one_nnreal' {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ≥0}
    (hle : ∀ i, f i ≤ 1) (hprod : ∏ i, f i = 1) (i : ι) : f i = 1 := by
  by_contra hne
  have hlt : f i < 1 := lt_of_le_of_ne (hle i) hne
  have h_lt : (∏ j, f j) < 1 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact (mul_le_mul_of_nonneg_left (Finset.prod_le_one fun j _ ↦ hle j) zero_le).trans_lt
      (by simpa using hlt)
  exact h_lt.ne hprod

/-- **General-`k` Theorem B (`exists_tower_degreeN_sections_unit_jacobian_of_host`):**
for EVERY totally real number field `k`, stage `s`, primes `p ≠ q` (`¬ p ∣ P.q₁ s`,
`¬ (p : ℤ) ∣ NumberField.discr k`), and prime ideal `𝔮 ⊆ 𝓞 P.F` with `𝔮 * starIdeal 𝔮 = (q)`,
pulls a stage-independent host tangent datum `(θ_host, g₀_host, g_host, P_host)` on
`(L_host, H_host, χ_host)` in `InfinitePlace k → ℂ` up the cyclotomic tower along the `P.q₁ s`
row-frame maps `A_j` to produce sections `H_θ`, `G₀`, `G_τ`, `P_deriv` on `(L_q, H₁, χ₁)` in
`P.Φ s → ℂ` satisfying every hypothesis of per-place Theorem A for `s_prof σ = t σ * σ_host (placeRow s σ)`. -/
theorem exists_tower_degreeN_sections_unit_jacobian_of_host
    (P : Parameters k) (s p q : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hp_q₁ : ¬ p ∣ P.q₁ s) (hp_disc : ¬ (p : ℤ) ∣ NumberField.discr k)
    (𝔮 : Ideal (𝓞 P.F)) (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {((q : 𝓞 P.F))})
    {L_q : Submodule ℤ (P.Φ s → ℂ)} [IsFullRankLattice L_q]
    {H₁ : LatticeForm L_q} {χ₁ : (P.Φ s → ℂ) → ℂ}
    (hL_q : ∀ l ∈ L_q, ∃ γ : P.E s,
      (∃ a : Ô (P.E s),
        a ∈ (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) ∧
        (a : 𝔸f (P.E s)) = finiteImage id γ) ∧
      l = fun τ : P.Φ s ↦ P.hostScale (P.placeRow s τ) * Φ τ γ)
    (hH₁_eq : ∀ u v : P.Φ s → ℂ, H₁ u v = (q : ℂ)⁻¹ * (star u ⬝ᵥ v))
    (hχ₁_eq : ∀ l ∈ L_q,
      χ₁ l = ThetaTori.canonicalMultiplier H₁
        (ContinuousLinearMap.pi fun τ : P.Φ s ↦
          conj (Φ τ (WeilData.traceOne : P.E s)) • ContinuousLinearMap.proj τ) l)
    {L_host : Submodule ℤ (InfinitePlace k → ℂ)} [IsFullRankLattice L_host]
    {H_host : LatticeForm L_host} {χ_host : (InfinitePlace k → ℂ) → ℂ}
    (hL_host : ∀ c : 𝓞 P.F, c ∈ 𝔮 → P.hostImage (c : P.F) ∈ L_host)
    (hH_host : ∀ u v : InfinitePlace k → ℂ, H_host u v = (q : ℂ)⁻¹ * (star u ⬝ᵥ v))
    (hχ_host : ∀ l ∈ L_host, χ_host l = ThetaTori.canonicalMultiplier H_host P.hostTwist l)
    (h_amp_host : IsAmpleType H_host χ_host)
    (σ_host : InfinitePlace k → ℂ) (t : P.Φ s → ℂ) (ht_unit : ∀ σ : P.Φ s, ‖ιₚ (t σ)‖ = 1)
    {d₀ N_h M_h : ℕ} (hd₀_pos : 0 < d₀) (hNh_pos : 0 < N_h) (hMh_pos : 0 < M_h)
    {θ_host : (InfinitePlace k → ℂ) → ℂ}
    (hθ_mem : θ_host ∈ (d₀ • H_host : LatticeForm L_host).thetaSpace (χ_host ^ d₀))
    (hθ_norm : (d₀ • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) θ_host ≤ 1)
    (hθ_zero : padicPlaceValuation p (θ_host 0) = 1)
    {g₀_host : (InfinitePlace k → ℂ) → ℂ}
    (hg₀_mem : g₀_host ∈ (N_h • H_host : LatticeForm L_host).thetaSpace (χ_host ^ N_h))
    (hg₀_norm : (N_h • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) g₀_host ≤ 1)
    (hg₀_zero : padicPlaceValuation p (g₀_host 0) = 1)
    {g_host : InfinitePlace k → (InfinitePlace k → ℂ) → ℂ}
    (hg_mem : ∀ ρ, g_host ρ ∈ (N_h • H_host : LatticeForm L_host).thetaSpace (χ_host ^ N_h))
    (hg_norm : ∀ ρ, (N_h • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) (g_host ρ) ≤ 1)
    {P_host : (InfinitePlace k → ℂ) → ℂ}
    (hPh_mem : P_host ∈ (M_h • H_host : LatticeForm L_host).thetaSpace (χ_host ^ M_h))
    (hPh_norm : (M_h • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) P_host ≤ 1)
    (hPh_zero : padicPlaceValuation p (P_host 0) = 1)
    (h_host_jac : ∀ w₀ : torsionPoints L_host,
      (N_h • H_host : LatticeForm L_host).sizeAt (padicPlaceValuation p) g₀_host w₀ = 1 →
      (M_h • H_host : LatticeForm L_host).sizeAt (padicPlaceValuation p) P_host w₀ = 1 →
      ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
        σ_host ρ' * deriv (fun x : ℂ ↦
          (N_h • H_host).thetaShift (w₀ : InfinitePlace k → ℂ) (g_host ρ) (Pi.single ρ' x) /
            (N_h • H_host).thetaShift (w₀ : InfinitePlace k → ℂ) g₀_host (Pi.single ρ' x)) 0).det‖ = 1) :
    let D_k : ℕ := (NumberField.discr k).natAbs
    let mult : ℕ := D_k ^ 2 * P.q₁ s
    ∃ (H_θ : (P.Φ s → ℂ) → ℂ) (G₀ : (P.Φ s → ℂ) → ℂ)
      (G : P.Φ s → (P.Φ s → ℂ) → ℂ) (P_deriv : (P.Φ s → ℂ) → ℂ),
      H_θ ∈ ((d₀ * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (d₀ * mult)) ∧
      ((d₀ * mult) • H₁ : LatticeForm L_q).thetaNorm (padicPlaceValuation p) H_θ ≤ 1 ∧
      padicPlaceValuation p (H_θ 0) = 1 ∧
      G₀ ∈ ((N_h * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (N_h * mult)) ∧
      ((N_h * mult) • H₁ : LatticeForm L_q).thetaNorm (padicPlaceValuation p) G₀ = 1 ∧
      (∀ τ : P.Φ s,
        G τ ∈ ((N_h * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (N_h * mult)) ∧
        ((N_h * mult) • H₁ : LatticeForm L_q).thetaNorm (padicPlaceValuation p) (G τ) ≤ 1) ∧
      P_deriv ∈ ((M_h * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (M_h * mult)) ∧
      ((M_h * mult) • H₁ : LatticeForm L_q).thetaNorm (padicPlaceValuation p) P_deriv = 1 ∧
      ∀ (b₀ : torsionPoints L_q),
        ((N_h * mult) • H₁ : LatticeForm L_q).sizeAt (padicPlaceValuation p) G₀ b₀ = 1 →
        ((M_h * mult) • H₁ : LatticeForm L_q).sizeAt (padicPlaceValuation p) P_deriv b₀ = 1 →
        ‖ιₚ (Matrix.of fun τ₀ σ : P.Φ s ↦
          (t σ * σ_host (P.placeRow s σ)) * deriv (fun x : ℂ ↦
            ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ₀) (Pi.single σ x) /
              ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ x)) 0).det‖ = 1 := by
  classical
  intro D_k mult
  let v := padicPlaceValuation p
  have hDk_ne : D_k ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
  have hDk_cop : p.Coprime D_k := by
    refine hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ hp_disc ?_
    exact Int.natCast_dvd.2 hdvd
  have hDk_norm : ‖ιₚ (D_k : ℂ)‖ = 1 := by
    rw [map_natCast]; exact hDk_cop.norm_natCast_eq_one ℂ_[p]
  have hq₁_ne : P.q₁ s ≠ 0 := NeZero.ne _
  have hstar_ne : starIdeal 𝔮 ≠ ⊥ := by
    intro hbot
    rw [hbot, mul_bot] at h𝔮
    have hq_mem : (q : 𝓞 P.F) ∈ (⊥ : Ideal (𝓞 P.F)) := h𝔮 ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [Ideal.mem_bot] at hq_mem
    exact hq.ne_zero (Nat.cast_eq_zero.1 hq_mem)
  -- Define the `P.q₁ s` row-frame maps `A j : (P.Φ s → ℂ) →L[ℂ] (InfinitePlace k → ℂ)`.
  let A (j : Fin (P.q₁ s)) : (P.Φ s → ℂ) →L[ℂ] (InfinitePlace k → ℂ) :=
    ContinuousLinearMap.pi fun ρ : InfinitePlace k ↦
      (D_k : ℂ) • ∑ τ : P.Φ s,
        (if P.placeRow s τ = ρ then conj (Φ τ (P.ζ s ^ j.val)) else 0) • ContinuousLinearMap.proj τ
  have hA_apply (j : Fin (P.q₁ s)) (z : P.Φ s → ℂ) (ρ : InfinitePlace k) :
      A j z ρ = (D_k : ℂ) * ∑ τ : P.Φ s,
        if P.placeRow s τ = ρ then conj (Φ τ (P.ζ s ^ j.val)) * z τ else 0 := by
    simp only [A, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, ite_mul, zero_mul]
  have hA_single (j : Fin (P.q₁ s)) (σ : P.Φ s) (x : ℂ) :
      A j (Pi.single σ x) =
        Pi.single (P.placeRow s σ) ((D_k : ℂ) * conj (Φ σ (P.ζ s ^ j.val)) * x) := by
    ext ρ
    rw [hA_apply]
    by_cases hρ : P.placeRow s σ = ρ
    · subst hρ
      rw [Finset.sum_eq_single σ]
      · simp [mul_assoc]
      · intro τ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ σ) h
    · rw [Pi.single_eq_of_ne (Ne.symm hρ)]
      have hsum0 : (∑ τ : P.Φ s, if P.placeRow s τ = ρ then
          conj (Φ τ (P.ζ s ^ j.val)) * (Pi.single σ x : P.Φ s → ℂ) τ else 0) = 0 := by
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        by_cases hτσ : τ = σ
        · subst hτσ; simp [hρ]
        · simp [hτσ]
      rw [hsum0, mul_zero]
  -- Lattice preservation: `A j l ∈ L_host` for every `l ∈ L_q`.
  have hA_lat (j : Fin (P.q₁ s)) {l : P.Φ s → ℂ} (hl : l ∈ L_q) : A j l ∈ L_host := by
    obtain ⟨γ, ⟨a, ha_mem, ha_eq⟩, rfl⟩ := hL_q l hl
    have hx_O : finiteImage id γ ∈ Ô (P.E s) := ha_eq ▸ a.2
    let y : P.E s := P.ζ s ^ j.val
    have hy_O : finiteImage id y ∈ Ô (P.E s) := by
      have hy_coe : y = ((P.zetaInt s ^ j.val : 𝓞 (P.E s)) : P.E s) := by
        simp [y]
      rw [hy_coe]
      exact finiteImage_coe_mem _
    obtain ⟨c, hc⟩ := P.exists_integers_eq_discr_mul_trace_mul_star hx_O hy_O
    have hc_mem : c ∈ 𝔮 := by
      have h_mul_le : Ideal.span {c} * starIdeal 𝔮 ≤ 𝔮 * starIdeal 𝔮 := by
        rw [Ideal.mul_le]
        intro r hr b hb
        rw [Ideal.mem_span_singleton] at hr
        obtain ⟨k_r, rfl⟩ := hr
        rw [h𝔮, Ideal.mem_span_singleton]
        let bE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) b
        have hba_mem : algebraMap (𝓞 (P.E s)) (Ô (P.E s)) bE * a ∈
            Ideal.span {(algebraMap (𝓞 (P.E s)) (Ô (P.E s)) (q : 𝓞 (P.E s)))} := by
          have h1 : algebraMap (𝓞 (P.E s)) (Ô (P.E s)) bE ∈
              ((starIdeal 𝔮).map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map
                (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) :=
            Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hb)
          have h2 := Ideal.mul_mem_mul h1 ha_mem
          rw [← Ideal.map_mul, ← Ideal.map_mul, mul_comm (starIdeal 𝔮) 𝔮, h𝔮,
            Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
            map_natCast] at h2
          exact h2
        rw [Ideal.mem_span_singleton] at hba_mem
        obtain ⟨a', ha'⟩ := hba_mem
        have hqE_ne : (q : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
        have h_bx_O : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ)) ∈ Ô (P.E s) := by
          have hb_coe : ((bE : 𝓞 (P.E s)) : P.E s) = algebraMap P.F (P.E s) (b : P.F) := rfl
          have h_fin_eq : finiteImage id (algebraMap P.F (P.E s) (b : P.F) * γ) =
              algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) * (a' : 𝔸f (P.E s)) := by
            have h1 : finiteImage id (algebraMap P.F (P.E s) (b : P.F) * γ) =
                algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (b : P.F)) * finiteImage id γ := by
              rw [P.finiteImage_id_eq_inv_alpha_mul, P.finiteImage_id_eq_inv_alpha_mul, map_mul]
              ring
            rw [h1, ← ha_eq, ← hb_coe]
            have h2 := congrArg Subtype.val ha'
            simpa [map_natCast] using h2
          have h_inv : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ)) =
              (a' : 𝔸f (P.E s)) := by
            have h1 : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ)) =
                algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
                  finiteImage id (algebraMap P.F (P.E s) (b : P.F) * γ) := by
              rw [P.finiteImage_id_eq_inv_alpha_mul, P.finiteImage_id_eq_inv_alpha_mul, map_mul]
              ring
            rw [h1, h_fin_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hqE_ne, map_one, one_mul]
          rw [h_inv]
          exact a'.2
        obtain ⟨d_int, hd_int⟩ := P.exists_integers_eq_discr_mul_trace_mul_star h_bx_O hy_O
        have h_qd : (q : P.F) * (d_int : P.F) = (b : P.F) * (c : P.F) := by
          have hqF_ne : (q : P.F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
          have h_alg : ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ)) * star y =
              algebraMap P.F (P.E s) ((q : P.F)⁻¹ * (b : P.F)) * (γ * star y) := by
            simp only [map_mul, map_inv₀, map_natCast]; ring
          rw [hd_int, h_alg, ← Algebra.smul_def, map_smul, smul_eq_mul, hc]
          field_simp [hqF_ne]
        have h_qd_O : (q : 𝓞 P.F) * d_int = b * c := Subtype.ext h_qd
        exact ⟨k_r * d_int, by linear_combination k_r * h_qd_O.symm⟩
      have h_dvd : 𝔮 * starIdeal 𝔮 ∣ Ideal.span {c} * starIdeal 𝔮 := Ideal.dvd_iff_le.2 h_mul_le
      have h_dvd' : 𝔮 ∣ Ideal.span {c} := (mul_dvd_mul_iff_right hstar_ne).1 h_dvd
      exact (Ideal.dvd_iff_le.1 h_dvd') (Ideal.subset_span (Set.mem_singleton c))
    -- `A j l` equals `P.hostImage (c : P.F)` directly since `exists_integers_eq_discr_mul_trace_mul_star` uses `D_k = |discr k|`.
    have h_eq : A j (fun τ ↦ P.hostScale (P.placeRow s τ) * Φ τ γ) = P.hostImage (c : P.F) := by
      ext ρ
      rw [hA_apply]
      have hsum : (∑ τ : P.Φ s,
          if P.placeRow s τ = ρ then conj (Φ τ y) * (P.hostScale (P.placeRow s τ) * Φ τ γ) else 0) =
          P.hostScale ρ * P.hostEmb ρ (Algebra.trace P.F (P.E s) (γ * star y)) := by
        rw [← P.sum_phi_row ρ (γ * star y), Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [mul_ite, mul_zero]
        split_ifs with hρ
        · rw [hρ, map_mul, map_star_complex]
          change conj (Φ τ y) * (P.hostScale ρ * Φ τ γ) = P.hostScale ρ * (Φ τ γ * conj (Φ τ y))
          ring
        · rfl
      rw [show (∑ τ : P.Φ s, if P.placeRow s τ = ρ then
            conj (Φ τ (P.ζ s ^ j.val)) * (P.hostScale (P.placeRow s τ) * Φ τ γ) else 0) =
          P.hostScale ρ * P.hostEmb ρ (Algebra.trace P.F (P.E s) (γ * star y)) from hsum]
      have hc_emb : P.hostEmb ρ (c : P.F) =
          (D_k : ℂ) * P.hostEmb ρ (Algebra.trace P.F (P.E s) (γ * star y)) := by
        rw [hc, map_mul, map_natCast]
      rw [Parameters.hostImage, hc_emb]
      ring
    rw [h_eq]
    exact hL_host c hc_mem
  -- Row orthogonality: `∑ j, pullForm (A j) (m • H_host) = (m * mult) • H₁`.
  have h_pull_form (m : ℕ) :
      ∑ j : Fin (P.q₁ s), RealComplexForm.pullForm (A j) (m • H_host) = (m * mult) • H₁ := by
    ext x y
    simp only [sum_apply, _root_.smul_apply, nsmul_eq_mul,
      RealComplexForm.pullForm_apply_apply]
    rw [hH₁_eq]
    have h_term (j : Fin (P.q₁ s)) :
        (m : ℂ) * H_host (A j x) (A j y) =
          (m : ℂ) * (q : ℂ)⁻¹ * (D_k : ℂ) ^ 2 *
            ∑ τ : P.Φ s, ∑ σ : P.Φ s,
              if P.placeRow s τ = P.placeRow s σ then
                conj (x τ) * y σ * (Φ τ (P.ζ s ^ j.val) * conj (Φ σ (P.ζ s ^ j.val)))
              else 0 := by
      rw [hH_host, dotProduct]
      simp_rw [Pi.star_apply, RCLike.star_def, hA_apply, map_mul, map_sum, Complex.conj_natCast]
      have h_inner (ρ : InfinitePlace k) :
          (D_k : ℂ) * (∑ τ : P.Φ s, conj (if P.placeRow s τ = ρ then conj (Φ τ (P.ζ s ^ j.val)) * x τ else 0)) *
            ((D_k : ℂ) * ∑ σ : P.Φ s, if P.placeRow s σ = ρ then conj (Φ σ (P.ζ s ^ j.val)) * y σ else 0) =
          (D_k : ℂ) ^ 2 * ∑ τ : P.Φ s, ∑ σ : P.Φ s,
            if P.placeRow s τ = ρ ∧ P.placeRow s σ = ρ then
              conj (x τ) * y σ * (Φ τ (P.ζ s ^ j.val) * conj (Φ σ (P.ζ s ^ j.val)))
            else 0 := by
        have hsq : ∀ (a b : ℂ), (D_k : ℂ) * a * ((D_k : ℂ) * b) = (D_k : ℂ) ^ 2 * (a * b) := by
          intro a b; ring
        rw [hsq]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases h1 : P.placeRow s τ = ρ <;> by_cases h2 : P.placeRow s σ = ρ
        · simp only [h1, h2, and_self, ite_true, map_mul, starRingEnd_self_apply]
          ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      simp_rw [h_inner, ← Finset.mul_sum]
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hrow : P.placeRow s τ = P.placeRow s σ
      · rw [ite_eq_left hrow, Finset.sum_eq_single (P.placeRow s τ)]
        · simp [hrow]
        · intro ρ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hrow]
        refine Finset.sum_eq_zero fun ρ _ ↦ ?_
        rw [ite_eq_right]; intro ⟨h1, h2⟩; exact hrow (h1.trans h2.symm)
    simp_rw [h_term, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_orth (τ : P.Φ s) :
        ∑ j : Fin (P.q₁ s), ∑ σ : P.Φ s,
          (if P.placeRow s τ = P.placeRow s σ then
            conj (x τ) * y σ * (Φ τ (P.ζ s ^ j.val) * conj (Φ σ (P.ζ s ^ j.val)))
          else 0) =
        (P.q₁ s : ℂ) * (conj (x τ) * y τ) := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single τ]
      · simp only [ite_true]
        have h_one (j : Fin (P.q₁ s)) : Φ τ (P.ζ s ^ j.val) * conj (Φ τ (P.ζ s ^ j.val)) = 1 := by
          rw [Complex.mul_conj']
          have hnorm : ‖Φ τ (P.ζ s ^ j.val)‖ = 1 :=
            (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq₁_ne).1 (by
              rw [← norm_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, isPrimitiveRoot_zeta.pow_eq_one,
                one_pow, map_one, norm_one])
          rw [hnorm, Complex.ofReal_one, one_pow]
        simp_rw [h_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · intro σ _ hne
        by_cases hrow : P.placeRow s τ = P.placeRow s σ
        · simp only [hrow, ite_true, ← Finset.mul_sum]
          let ω : ℂ := Φ τ (P.ζ s) * conj (Φ σ (P.ζ s))
          have hω_pow : ω ^ P.q₁ s = 1 := by
            simp only [ω, mul_pow, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one, one_mul]
          have hω_ne : ω ≠ 1 := by
            intro h1
            have hnorm_σ : ‖Φ σ (P.ζ s)‖ = 1 :=
              (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq₁_ne).1 (by
                rw [← norm_pow, ← map_pow, isPrimitiveRoot_zeta.pow_eq_one, map_one, norm_one])
            have h_eq_phi : Φ τ (P.ζ s) = Φ σ (P.ζ s) := by
              have hmul := congrArg (· * Φ σ (P.ζ s)) h1
              have hconj : conj (Φ σ (P.ζ s)) * Φ σ (P.ζ s) = 1 := by
                rw [mul_comm, Complex.mul_conj']; simp [hnorm_σ]
              simpa [ω, mul_assoc, hconj] using hmul
            exact hne (eq_of_phi_eq_of_isPrimitiveRoot isPrimitiveRoot_zeta hrow h_eq_phi).symm
          have hsum0 : (∑ j : Fin (P.q₁ s), Φ τ (P.ζ s ^ j.val) * conj (Φ σ (P.ζ s ^ j.val))) = 0 := by
            have heq : (∑ j : Fin (P.q₁ s), Φ τ (P.ζ s ^ j.val) * conj (Φ σ (P.ζ s ^ j.val))) =
                ∑ j ∈ Finset.range (P.q₁ s), ω ^ j := by
              have hterm : ∀ j : Fin (P.q₁ s),
                  Φ τ (P.ζ s ^ j.val) * conj (Φ σ (P.ζ s ^ j.val)) = ω ^ j.val := fun j ↦ by
                simp only [ω, mul_pow, map_pow]
              simp_rw [hterm]
              exact Fin.sum_univ_eq_sum_range (fun j ↦ ω ^ j) (P.q₁ s)
            rw [heq]
            exact (mul_eq_zero.1 (by rw [geom_sum_mul, hω_pow, sub_self])).resolve_right (sub_ne_zero.2 hω_ne)
          rw [hsum0, mul_zero]
        · simp [hrow]
      · intro h; exact absurd (Finset.mem_univ τ) h
    simp_rw [h_orth, ← Finset.mul_sum]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, mult, Nat.cast_mul, Nat.cast_pow]
    ring
  -- Commutation of `A j` with the canonical twist: `A j (towerTwist z) = P.hostTwist (A j z)`.
  let towerTwist : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ) :=
    ContinuousLinearMap.pi fun τ : P.Φ s ↦
      conj (Φ τ (WeilData.traceOne : P.E s)) • ContinuousLinearMap.proj τ
  have hA_twist (j : Fin (P.q₁ s)) (z : P.Φ s → ℂ) :
      A j (towerTwist z) = P.hostTwist (A j z) := by
    ext ρ
    rw [Parameters.hostTwist_apply, hA_apply, hA_apply, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs with hρ
    · subst hρ
      change conj (Φ τ (P.ζ s ^ j.val)) * (conj (Φ τ (WeilData.traceOne : P.E s)) * z τ) = _
      rw [P.phi_traceOne τ]
      ring
    · simp
  -- Multiplier pullback: `∏ j, (χ_host ^ m) (A j l) = (χ₁ ^ (m * mult)) l`.
  have h_pull_chi (m : ℕ) {l : P.Φ s → ℂ} (hl : l ∈ L_q) :
      ∏ j : Fin (P.q₁ s), (χ_host ^ m) (A j l) = (χ₁ ^ (m * mult)) l := by
    have h_each (j : Fin (P.q₁ s)) :
        (χ_host ^ m) (A j l) =
          Complex.exp (Real.pi * Complex.I *
            (((m • H_host).riemannForm (P.hostTwist (A j l)) (A j l) : ℝ) : ℂ)) := by
      change χ_host (A j l) ^ m = _
      rw [hχ_host (A j l) (hA_lat j hl), ThetaTori.canonicalMultiplier, ← Complex.exp_nat_mul]
      congr 1
      rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_natCast]
      ring
    simp_rw [h_each, ← Complex.exp_sum, ← hA_twist]
    have h_sum_rf : ∑ j : Fin (P.q₁ s),
        Real.pi * Complex.I * (((m • H_host).riemannForm (A j (towerTwist l)) (A j l) : ℝ) : ℂ) =
        Real.pi * Complex.I * ((((m * mult) • H₁).riemannForm (towerTwist l) l : ℝ) : ℂ) := by
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]
      congr 2
      rw [← h_pull_form m, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [riemannForm_def, riemannForm_def, RealComplexForm.pullForm_apply_apply,
        RealComplexForm.pullForm_apply_apply]
    rw [h_sum_rf]
    change _ = χ₁ l ^ (m * mult)
    rw [hχ₁_eq l hl, ThetaTori.canonicalMultiplier, ← Complex.exp_nat_mul]
    congr 1
    rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    ring
  -- General pullback lemma for a family of `P.q₁ s` host sections of degree `m`.
  have hA_tor (j : Fin (P.q₁ s)) (x : torsionPoints L_q) : A j (x : P.Φ s → ℂ) ∈ torsionPoints L_host := by
    rcases x.2 with ⟨n, hn, hnx⟩
    exact ⟨n, hn, by rw [← map_nsmul]; exact hA_lat j hnx⟩
  let torMap (j : Fin (P.q₁ s)) (x : torsionPoints L_q) : torsionPoints L_host := ⟨A j x.1, hA_tor j x⟩
  have h_pull_mem (m : ℕ) (f : Fin (P.q₁ s) → (InfinitePlace k → ℂ) → ℂ)
      (hf : ∀ j, f j ∈ (m • H_host : LatticeForm L_host).thetaSpace (χ_host ^ m)) :
      (fun z : P.Φ s → ℂ ↦ ∏ j : Fin (P.q₁ s), f j (A j z)) ∈
        ((m * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (m * mult)) := by
    refine ⟨?_, fun l hl z ↦ ?_⟩
    · have h_diff (j : Fin (P.q₁ s)) : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ f j (A j z)) :=
        (differentiable_of_mem_thetaSpace (hf j)).comp (A j).differentiable
      have h_fin : ∀ t : Finset (Fin (P.q₁ s)),
          Differentiable ℂ (fun z : P.Φ s → ℂ ↦ ∏ j ∈ t, f j (A j z)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert j t hj ih =>
          have h_eq : (fun z : P.Φ s → ℂ ↦ ∏ i ∈ insert j t, f i (A i z)) =
              fun z ↦ f j (A j z) * ∏ i ∈ t, f i (A i z) := funext fun z ↦ Finset.prod_insert hj
          rw [h_eq]
          exact (h_diff j).mul ih
      exact h_fin Finset.univ
    · dsimp only
      have h_fac (j : Fin (P.q₁ s)) :
          f j (A j (z + l)) =
            (χ_host ^ m) (A j l) *
              Complex.exp ((m • H_host) (A j l) (A j z) + (m • H_host) (A j l) (A j l) / 2) *
              f j (A j z) := by
        rw [map_add]
        exact apply_add_of_mem_thetaSpace (hf j) (hA_lat j hl) (A j z)
      simp_rw [h_fac, Finset.prod_mul_distrib, h_pull_chi m hl, ← Complex.exp_sum]
      have h_exp : ∑ j : Fin (P.q₁ s),
          ((m • H_host) (A j l) (A j z) + (m • H_host) (A j l) (A j l) / 2) =
          ((m * mult) • H₁) l z + ((m * mult) • H₁) l l / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
        have h1 := congrFun (congrArg DFunLike.coe
          (congrFun (congrArg DFunLike.coe (h_pull_form m)) l)) z
        have h2 := congrFun (congrArg DFunLike.coe
          (congrFun (congrArg DFunLike.coe (h_pull_form m)) l)) l
        simp only [sum_apply, RealComplexForm.pullForm_apply_apply] at h1 h2
        rw [h1, h2]
      rw [h_exp]
  have h_pull_sizeAt (m : ℕ) (f : Fin (P.q₁ s) → (InfinitePlace k → ℂ) → ℂ) (x : torsionPoints L_q) :
      ((m * mult) • H₁ : LatticeForm L_q).sizeAt v (fun z ↦ ∏ j : Fin (P.q₁ s), f j (A j z)) x =
        ∏ j : Fin (P.q₁ s), (m • H_host : LatticeForm L_host).sizeAt v (f j) (torMap j x) := by
    simp only [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, map_zero, zero_add]
    have h_exp : ((m * mult) • H₁) (x : P.Φ s → ℂ) (x : P.Φ s → ℂ) =
        ∑ j : Fin (P.q₁ s), (m • H_host) (A j (x : P.Φ s → ℂ)) (A j (x : P.Φ s → ℂ)) := by
      have h1 := congrFun (congrArg DFunLike.coe
        (congrFun (congrArg DFunLike.coe (h_pull_form m)) (x : P.Φ s → ℂ))) (x : P.Φ s → ℂ)
      simpa only [sum_apply, RealComplexForm.pullForm_apply_apply] using h1.symm
    rw [h_exp, Finset.sum_div, ← Finset.sum_neg_distrib]
    simp only [add_zero, neg_zero, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
    rfl
  have h_pull_norm_le (m : ℕ) (hm : m ≠ 0) (f : Fin (P.q₁ s) → (InfinitePlace k → ℂ) → ℂ)
      (hf : ∀ j, f j ∈ (m • H_host : LatticeForm L_host).thetaSpace (χ_host ^ m))
      (hfn : ∀ j, (m • H_host : LatticeForm L_host).thetaNorm v (f j) ≤ 1) :
      ((m * mult) • H₁ : LatticeForm L_q).thetaNorm v (fun z ↦ ∏ j : Fin (P.q₁ s), f j (A j z)) ≤ 1 := by
    rw [LatticeForm.thetaNorm]
    refine ciSup_le fun x ↦ ?_
    rw [h_pull_sizeAt]
    refine Finset.prod_le_one fun j _ ↦ ?_
    exact (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := m • H_host)
      ⟨h_amp_host.nsmul hm, hf j⟩) (torMap j x)).trans (hfn j)
  -- Construct `H_θ`, `G₀`, `G τ₀`, `P_deriv`.
  let d := Module.finrank P.F (P.E s)
  have hd_le : d ≤ P.q₁ s := finrank_E_le_q₁ P s
  let jOf (τ₀ : P.Φ s) : Fin (P.q₁ s) := ⟨(P.towerIndex s τ₀).2.val, lt_of_lt_of_le (P.towerIndex s τ₀).2.isLt hd_le⟩
  let H_θ : (P.Φ s → ℂ) → ℂ := fun z ↦ ∏ j : Fin (P.q₁ s), θ_host (A j z)
  let G₀ : (P.Φ s → ℂ) → ℂ := fun z ↦ ∏ j : Fin (P.q₁ s), g₀_host (A j z)
  let G (τ₀ : P.Φ s) : (P.Φ s → ℂ) → ℂ := fun z ↦
    ∏ j : Fin (P.q₁ s), (if j = jOf τ₀ then g_host (P.towerIndex s τ₀).1 else g₀_host) (A j z)
  let P_deriv : (P.Φ s → ℂ) → ℂ := fun z ↦ ∏ j : Fin (P.q₁ s), P_host (A j z)
  have hHθ_mem : H_θ ∈ ((d₀ * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (d₀ * mult)) :=
    h_pull_mem d₀ (fun _ ↦ θ_host) (fun _ ↦ hθ_mem)
  have hHθ_norm : ((d₀ * mult) • H₁ : LatticeForm L_q).thetaNorm v H_θ ≤ 1 :=
    h_pull_norm_le d₀ hd₀_pos.ne' (fun _ ↦ θ_host) (fun _ ↦ hθ_mem) (fun _ ↦ hθ_norm)
  have hHθ_zero : v (H_θ 0) = 1 := by
    dsimp only [H_θ]
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ ↦ by rw [map_zero]; exact hθ_zero
  have hG₀_mem : G₀ ∈ ((N_h * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (N_h * mult)) :=
    h_pull_mem N_h (fun _ ↦ g₀_host) (fun _ ↦ hg₀_mem)
  have hG₀_norm_le : ((N_h * mult) • H₁ : LatticeForm L_q).thetaNorm v G₀ ≤ 1 :=
    h_pull_norm_le N_h hNh_pos.ne' (fun _ ↦ g₀_host) (fun _ ↦ hg₀_mem) (fun _ ↦ hg₀_norm)
  have hG₀_norm : ((N_h * mult) • H₁ : LatticeForm L_q).thetaNorm v G₀ = 1 := by
    refine le_antisymm hG₀_norm_le ?_
    have h0 : ((N_h * mult) • H₁ : LatticeForm L_q).sizeAt v G₀ 0 = 1 := by
      rw [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
      simp only [ZeroMemClass.coe_zero, map_zero, zero_div, add_zero, neg_zero, Complex.exp_zero,
        one_mul]
      dsimp only [G₀]
      rw [map_prod]
      exact Finset.prod_eq_one fun j _ ↦ by rw [map_zero]; exact hg₀_zero
    have h_bdd : BddAbove (Set.range (((N_h * mult) • H₁ : LatticeForm L_q).sizeAt v G₀)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [h_pull_sizeAt]
      exact Finset.prod_le_one fun j _ ↦
        (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := N_h • H_host)
          ⟨h_amp_host.nsmul hNh_pos.ne', hg₀_mem⟩) (torMap j x)).trans hg₀_norm
    exact h0 ▸ le_ciSup h_bdd 0
  have hG_mem (τ₀ : P.Φ s) : G τ₀ ∈ ((N_h * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (N_h * mult)) :=
    h_pull_mem N_h _ fun j ↦ by split_ifs <;> [exact hg_mem _; exact hg₀_mem]
  have hG_norm (τ₀ : P.Φ s) : ((N_h * mult) • H₁ : LatticeForm L_q).thetaNorm v (G τ₀) ≤ 1 :=
    h_pull_norm_le N_h hNh_pos.ne' _ (fun j ↦ by split_ifs <;> [exact hg_mem _; exact hg₀_mem])
      (fun j ↦ by split_ifs <;> [exact hg_norm _; exact hg₀_norm])
  have hPd_mem : P_deriv ∈ ((M_h * mult) • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ (M_h * mult)) :=
    h_pull_mem M_h (fun _ ↦ P_host) (fun _ ↦ hPh_mem)
  have hPd_norm_le : ((M_h * mult) • H₁ : LatticeForm L_q).thetaNorm v P_deriv ≤ 1 :=
    h_pull_norm_le M_h hMh_pos.ne' (fun _ ↦ P_host) (fun _ ↦ hPh_mem) (fun _ ↦ hPh_norm)
  have hPd_norm : ((M_h * mult) • H₁ : LatticeForm L_q).thetaNorm v P_deriv = 1 := by
    refine le_antisymm hPd_norm_le ?_
    have h0 : ((M_h * mult) • H₁ : LatticeForm L_q).sizeAt v P_deriv 0 = 1 := by
      rw [LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
      simp only [ZeroMemClass.coe_zero, map_zero, zero_div, add_zero, neg_zero, Complex.exp_zero,
        one_mul]
      dsimp only [P_deriv]
      rw [map_prod]
      exact Finset.prod_eq_one fun j _ ↦ by rw [map_zero]; exact hPh_zero
    have h_bdd : BddAbove (Set.range (((M_h * mult) • H₁ : LatticeForm L_q).sizeAt v P_deriv)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [h_pull_sizeAt]
      exact Finset.prod_le_one fun j _ ↦
        (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := M_h • H_host)
          ⟨h_amp_host.nsmul hMh_pos.ne', hPh_mem⟩) (torMap j x)).trans hPh_norm
    exact h0 ▸ le_ciSup h_bdd 0
  refine ⟨H_θ, G₀, G, P_deriv, hHθ_mem, hHθ_norm, hHθ_zero, hG₀_mem, hG₀_norm,
    fun τ₀ ↦ ⟨hG_mem τ₀, hG_norm τ₀⟩, hPd_mem, hPd_norm, fun b₀ hG₀_b₀ hPd_b₀ ↦ ?_⟩
  -- Extract `sizeAt = 1` for every host factor `A j b₀`.
  have hg₀_b₀ (j : Fin (P.q₁ s)) : (N_h • H_host : LatticeForm L_host).sizeAt v g₀_host (torMap j b₀) = 1 := by
    have hprod : ∏ j' : Fin (P.q₁ s), (N_h • H_host : LatticeForm L_host).sizeAt v g₀_host (torMap j' b₀) = 1 := by
      rw [← h_pull_sizeAt N_h (fun _ ↦ g₀_host) b₀]; exact hG₀_b₀
    exact prod_eq_one_of_le_one_nnreal' (fun j' ↦
      (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := N_h • H_host)
        ⟨h_amp_host.nsmul hNh_pos.ne', hg₀_mem⟩) (torMap j' b₀)).trans hg₀_norm) hprod j
  have hPh_b₀ (j : Fin (P.q₁ s)) : (M_h • H_host : LatticeForm L_host).sizeAt v P_host (torMap j b₀) = 1 := by
    have hprod : ∏ j' : Fin (P.q₁ s), (M_h • H_host : LatticeForm L_host).sizeAt v P_host (torMap j' b₀) = 1 := by
      rw [← h_pull_sizeAt M_h (fun _ ↦ P_host) b₀]; exact hPd_b₀
    exact prod_eq_one_of_le_one_nnreal' (fun j' ↦
      (le_ciSup (bddAbove_of_mem_sizes (v := v) (B := M_h • H_host)
        ⟨h_amp_host.nsmul hMh_pos.ne', hPh_mem⟩) (torMap j' b₀)).trans hPh_norm) hprod j
  -- Compute each entry of the tower Jacobian matrix and apply `norm_det_rowVandermonde_block_eq_one`.
  let J_host (j : Fin d) : Matrix (InfinitePlace k) (InfinitePlace k) ℂ :=
    Matrix.of fun ρ ρ' ↦
      σ_host ρ' * deriv (fun x : ℂ ↦
        (N_h • H_host).thetaShift (A ⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩ b₀.1) (g_host ρ) (Pi.single ρ' x) /
          (N_h • H_host).thetaShift (A ⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩ b₀.1) g₀_host (Pi.single ρ' x)) 0
  have hJ_unit (j : Fin d) : ‖ιₚ (J_host j).det‖ = 1 :=
    h_host_jac (torMap ⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩ b₀)
      (hg₀_b₀ ⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩)
      (hPh_b₀ ⟨j.val, lt_of_lt_of_le j.isLt hd_le⟩)
  have h_entry (τ₀ σ : P.Φ s) :
      (t σ * σ_host (P.placeRow s σ)) * deriv (fun x : ℂ ↦
        ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ₀) (Pi.single σ x) /
          ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ x)) 0 =
      J_host (P.towerIndex s τ₀).2 (P.towerIndex s τ₀).1 (P.placeRow s σ) *
        (((D_k : ℂ) * t σ) * conj (Φ σ (P.ζ s)) ^ (P.towerIndex s τ₀).2.val) := by
    have h_g0_ne (j : Fin (P.q₁ s)) :
        (N_h • H_host).thetaShift (A j b₀.1) g₀_host 0 ≠ 0 := by
      have h1 := hg₀_b₀ j
      intro h0
      rw [LatticeForm.sizeAt] at h1
      change v ((N_h • H_host).thetaShift (A j b₀.1) g₀_host 0) = 1 at h1
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have h_ev : (fun x : ℂ ↦
        ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ₀) (Pi.single σ x) /
          ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ x)) =ᶠ[nhds 0]
        fun x : ℂ ↦
          (N_h • H_host).thetaShift (A (jOf τ₀) b₀.1) (g_host (P.towerIndex s τ₀).1)
            (Pi.single (P.placeRow s σ) ((D_k : ℂ) * conj (Φ σ (P.ζ s ^ (jOf τ₀).val)) * x)) /
          (N_h • H_host).thetaShift (A (jOf τ₀) b₀.1) g₀_host
            (Pi.single (P.placeRow s σ) ((D_k : ℂ) * conj (Φ σ (P.ζ s ^ (jOf τ₀).val)) * x)) := by
      have h_open (j : Fin (P.q₁ s)) :
          ∀ᶠ x : ℂ in nhds 0, g₀_host (A j (Pi.single σ x) + A j b₀.1) ≠ 0 := by
        have h_cont : Continuous (fun x : ℂ ↦ g₀_host (A j (Pi.single σ x) + A j b₀.1)) := by
          have h_sing : Continuous (fun x : ℂ ↦ (Pi.single σ x : P.Φ s → ℂ)) :=
            continuous_pi fun τ ↦ by
              by_cases hτσ : τ = σ
              · subst hτσ
                have h_id : (fun x : ℂ ↦ (Pi.single τ x : P.Φ s → ℂ) τ) = id :=
                  funext fun x ↦ Pi.single_eq_same (M := fun _ ↦ ℂ) τ x
                rw [h_id]; exact continuous_id
              · have h_z : (fun x : ℂ ↦ (Pi.single σ x : P.Φ s → ℂ) τ) = fun _ ↦ 0 :=
                  funext fun x ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hτσ x
                rw [h_z]; exact continuous_const
          exact (differentiable_of_mem_thetaSpace hg₀_mem).continuous.comp
            (((A j).continuous.comp h_sing).add continuous_const)
        have h0 : g₀_host (A j (Pi.single σ (0 : ℂ)) + A j b₀.1) ≠ 0 := by
          rw [Pi.single_zero, map_zero, zero_add]
          intro hz
          apply h_g0_ne j
          rw [RealComplexForm.thetaShift_apply, zero_add, hz, mul_zero]
        exact h_cont.continuousAt.eventually_ne h0
      filter_upwards [Filter.eventually_all.2 h_open] with x hx
      rw [RealComplexForm.thetaShift_apply, RealComplexForm.thetaShift_apply,
        mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
      rw [RealComplexForm.thetaShift_apply, RealComplexForm.thetaShift_apply,
        mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
      have hG_eq : G τ₀ (Pi.single σ x + b₀.1) =
          g_host (P.towerIndex s τ₀).1 (A (jOf τ₀) (Pi.single σ x) + A (jOf τ₀) b₀.1) *
            ∏ j ∈ Finset.univ.erase (jOf τ₀), g₀_host (A j (Pi.single σ x) + A j b₀.1) := by
        dsimp only [G]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (jOf τ₀))]
        simp only [↓reduceIte, map_add]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.1 hj).1]
      have hG0_eq : G₀ (Pi.single σ x + b₀.1) =
          g₀_host (A (jOf τ₀) (Pi.single σ x) + A (jOf τ₀) b₀.1) *
            ∏ j ∈ Finset.univ.erase (jOf τ₀), g₀_host (A j (Pi.single σ x) + A j b₀.1) := by
        dsimp only [G₀]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (jOf τ₀))]
        simp only [map_add]
      have hprod_ne : (∏ j ∈ Finset.univ.erase (jOf τ₀), g₀_host (A j (Pi.single σ x) + A j b₀.1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ ↦ hx j
      rw [hG_eq, hG0_eq, mul_div_mul_right _ _ hprod_ne, hA_single]
    rw [h_ev.deriv_eq]
    have h_scale := deriv_comp_mul_left ((D_k : ℂ) * conj (Φ σ (P.ζ s ^ (jOf τ₀).val)))
      (f := fun y : ℂ ↦
        (N_h • H_host).thetaShift (A (jOf τ₀) b₀.1) (g_host (P.towerIndex s τ₀).1) (Pi.single (P.placeRow s σ) y) /
          (N_h • H_host).thetaShift (A (jOf τ₀) b₀.1) g₀_host (Pi.single (P.placeRow s σ) y))
      (x := 0)
    simp only [mul_zero] at h_scale
    rw [h_scale]
    simp only [J_host, Matrix.of_apply, jOf, map_pow]
    ring
  have h_mat_eq :
      (Matrix.of fun τ₀ σ : P.Φ s ↦
        (t σ * σ_host (P.placeRow s σ)) * deriv (fun x : ℂ ↦
          ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) (G τ₀) (Pi.single σ x) /
            ((N_h * mult) • H₁).thetaShift (b₀ : P.Φ s → ℂ) G₀ (Pi.single σ x)) 0) =
      Matrix.of fun τ₀ σ : P.Φ s ↦
        J_host (P.towerIndex s τ₀).2 (P.towerIndex s τ₀).1 (P.placeRow s σ) *
          (((D_k : ℂ) * t σ) * conj (Φ σ (P.ζ s)) ^ (P.towerIndex s τ₀).2.val) := by
    ext τ₀ σ; exact h_entry τ₀ σ
  rw [h_mat_eq]
  exact norm_det_rowVandermonde_block_eq_one P s p hp_q₁ (fun σ ↦ (D_k : ℂ) * t σ)
    (fun σ ↦ by rw [map_mul, norm_mul, hDk_norm, ht_unit σ, one_mul]) J_host hJ_unit

/-- **Combined General-`k` Theorem AB (`exists_cubic_tangent_basis_of_host`):**
for EVERY totally real number field `k`, stage `s`, primes `p ≠ q` (`¬ p ∣ P.q₁ s`,
`¬ (p : ℤ) ∣ NumberField.discr k`), and prime ideal `𝔮 * starIdeal 𝔮 = (q)`, feeds
`exists_tower_degreeN_sections_unit_jacobian_of_host` directly into per-place Theorem A
(`exists_cubic_tangent_basis_of_degreeN_unit_jacobian_profile`) to produce the cubic tangent basis
`s₀, s_dir τ ∈ (3 • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ 3)` (`thetaNorm ≤ 1`, `‖ιₚ (s₀ 0)‖ = 1`, `s_dir τ 0 = 0`,
`p`-adic unit scaled Jacobian det at per-place profile `t σ * σ_host (P.placeRow s σ)`). -/
theorem exists_cubic_tangent_basis_of_host
    (P : Parameters k) (s p q : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hp_q₁ : ¬ p ∣ P.q₁ s) (hp_disc : ¬ (p : ℤ) ∣ NumberField.discr k)
    (𝔮 : Ideal (𝓞 P.F)) (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {((q : 𝓞 P.F))})
    {L_q : Submodule ℤ (P.Φ s → ℂ)} [IsFullRankLattice L_q]
    {H₁ : LatticeForm L_q} {χ₁ : (P.Φ s → ℂ) → ℂ}
    (hL_q : ∀ l ∈ L_q, ∃ γ : P.E s,
      (∃ a : Ô (P.E s),
        a ∈ (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) ∧
        (a : 𝔸f (P.E s)) = finiteImage id γ) ∧
      l = fun τ : P.Φ s ↦ P.hostScale (P.placeRow s τ) * Φ τ γ)
    (hH₁_eq : ∀ u v : P.Φ s → ℂ, H₁ u v = (q : ℂ)⁻¹ * (star u ⬝ᵥ v))
    (hχ₁_eq : ∀ l ∈ L_q,
      χ₁ l = ThetaTori.canonicalMultiplier H₁
        (ContinuousLinearMap.pi fun τ : P.Φ s ↦
          conj (Φ τ (WeilData.traceOne : P.E s)) • ContinuousLinearMap.proj τ) l)
    (h_unim : H₁.dualLattice = L_q)
    (h_amp : IsAmpleType H₁ χ₁)
    (h_mult : HasMultiplicativeNorm (padicPlaceValuation p) L_q)
    (h_symm : ∀ l ∈ L_q, χ₁ l ^ 2 = 1)
    {Θ₁ : (P.Φ s → ℂ) → ℂ} (hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁)
    (hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1)
    {L_host : Submodule ℤ (InfinitePlace k → ℂ)} [IsFullRankLattice L_host]
    {H_host : LatticeForm L_host} {χ_host : (InfinitePlace k → ℂ) → ℂ}
    (hL_host : ∀ c : 𝓞 P.F, c ∈ 𝔮 → P.hostImage (c : P.F) ∈ L_host)
    (hH_host : ∀ u v : InfinitePlace k → ℂ, H_host u v = (q : ℂ)⁻¹ * (star u ⬝ᵥ v))
    (hχ_host : ∀ l ∈ L_host, χ_host l = ThetaTori.canonicalMultiplier H_host P.hostTwist l)
    (h_amp_host : IsAmpleType H_host χ_host)
    (σ_host : InfinitePlace k → ℂ) (hσ_ne : ∀ ρ, σ_host ρ ≠ 0)
    (t : P.Φ s → ℂ) (ht_unit : ∀ σ : P.Φ s, ‖ιₚ (t σ)‖ = 1)
    (h_grad_int : ∀ (a : torsionPoints L_q) (m : ℕ), p.Coprime m → m • (a : P.Φ s → ℂ) ∈ L_q →
      ∀ σ : P.Φ s,
        ‖ιₚ ((t σ * σ_host (P.placeRow s σ)) *
          deriv (fun x : ℂ ↦ H₁.thetaShift (a : P.Φ s → ℂ) Θ₁ (Pi.single σ x)) 0)‖ ≤ 1)
    {d₀ N_h M_h : ℕ} (hd₀_pos : 0 < d₀) (hd₀_cop : p.Coprime d₀)
    (hNh_pos : 0 < N_h) (hNh_cop : p.Coprime N_h) (hMh_pos : 0 < M_h)
    {θ_host : (InfinitePlace k → ℂ) → ℂ}
    (hθ_mem : θ_host ∈ (d₀ • H_host : LatticeForm L_host).thetaSpace (χ_host ^ d₀))
    (hθ_norm : (d₀ • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) θ_host ≤ 1)
    (hθ_zero : padicPlaceValuation p (θ_host 0) = 1)
    {g₀_host : (InfinitePlace k → ℂ) → ℂ}
    (hg₀_mem : g₀_host ∈ (N_h • H_host : LatticeForm L_host).thetaSpace (χ_host ^ N_h))
    (hg₀_norm : (N_h • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) g₀_host ≤ 1)
    (hg₀_zero : padicPlaceValuation p (g₀_host 0) = 1)
    {g_host : InfinitePlace k → (InfinitePlace k → ℂ) → ℂ}
    (hg_mem : ∀ ρ, g_host ρ ∈ (N_h • H_host : LatticeForm L_host).thetaSpace (χ_host ^ N_h))
    (hg_norm : ∀ ρ, (N_h • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) (g_host ρ) ≤ 1)
    {P_host : (InfinitePlace k → ℂ) → ℂ}
    (hPh_mem : P_host ∈ (M_h • H_host : LatticeForm L_host).thetaSpace (χ_host ^ M_h))
    (hPh_norm : (M_h • H_host : LatticeForm L_host).thetaNorm (padicPlaceValuation p) P_host ≤ 1)
    (hPh_zero : padicPlaceValuation p (P_host 0) = 1)
    (h_host_jac : ∀ w₀ : torsionPoints L_host,
      (N_h • H_host : LatticeForm L_host).sizeAt (padicPlaceValuation p) g₀_host w₀ = 1 →
      (M_h • H_host : LatticeForm L_host).sizeAt (padicPlaceValuation p) P_host w₀ = 1 →
      ‖ιₚ (Matrix.of fun ρ ρ' : InfinitePlace k ↦
        σ_host ρ' * deriv (fun x : ℂ ↦
          (N_h • H_host).thetaShift (w₀ : InfinitePlace k → ℂ) (g_host ρ) (Pi.single ρ' x) /
            (N_h • H_host).thetaShift (w₀ : InfinitePlace k → ℂ) g₀_host (Pi.single ρ' x)) 0).det‖ = 1) :
    ∃ (s₀ : (P.Φ s → ℂ) → ℂ) (s_dir : P.Φ s → (P.Φ s → ℂ) → ℂ),
      s₀ ∈ (3 • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ 3) ∧
      (3 • H₁ : LatticeForm L_q).thetaNorm (padicPlaceValuation p) s₀ ≤ 1 ∧
      ‖ιₚ (s₀ 0)‖ = 1 ∧
      (∀ τ : P.Φ s, s_dir τ ∈ (3 • H₁ : LatticeForm L_q).thetaSpace (χ₁ ^ 3) ∧
        (3 • H₁ : LatticeForm L_q).thetaNorm (padicPlaceValuation p) (s_dir τ) ≤ 1 ∧
        s_dir τ 0 = 0) ∧
      ‖ιₚ (Matrix.of fun τ σ : P.Φ s ↦
        (t σ * σ_host (P.placeRow s σ)) *
          deriv (fun x : ℂ ↦ s_dir τ (Pi.single σ x) / s₀ (Pi.single σ x)) 0).det‖ = 1 := by
  obtain ⟨H_θ, G₀, G, P_deriv, hHθ_mem, hHθ_norm, hHθ_zero, hG₀_mem, hG₀_norm, hG_spec,
    hPd_mem, hPd_norm, h_jac⟩ :=
    exists_tower_degreeN_sections_unit_jacobian_of_host P s p q hq hp_q₁ hp_disc 𝔮 h𝔮
      hL_q hH₁_eq hχ₁_eq hL_host hH_host hχ_host h_amp_host σ_host t ht_unit
      hd₀_pos hNh_pos hMh_pos hθ_mem hθ_norm hθ_zero hg₀_mem hg₀_norm hg₀_zero
      hg_mem hg_norm hPh_mem hPh_norm hPh_zero h_host_jac
  have hDk_pos : 0 < (NumberField.discr k).natAbs :=
    Int.natAbs_pos.2 (NumberField.discr_ne_zero k)
  have hDk_cop : p.Coprime (NumberField.discr k).natAbs :=
    hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ hp_disc (Int.natCast_dvd.2 hdvd)
  have hq₁_pos : 0 < P.q₁ s := NeZero.pos _
  have hq₁_cop : p.Coprime (P.q₁ s) := hp.out.coprime_iff_not_dvd.2 hp_q₁
  have hmult_pos : 0 < (NumberField.discr k).natAbs ^ 2 * P.q₁ s :=
    Nat.mul_pos (pow_pos hDk_pos 2) hq₁_pos
  have hmult_cop : p.Coprime ((NumberField.discr k).natAbs ^ 2 * P.q₁ s) :=
    (hDk_cop.pow_right 2).mul_right hq₁_cop
  have hs_ne : ∀ σ : P.Φ s, t σ * σ_host (P.placeRow s σ) ≠ 0 := fun σ ↦
    mul_ne_zero (fun h0 ↦ by have := ht_unit σ; simp [h0] at this) (hσ_ne _)
  exact exists_cubic_tangent_basis_of_degreeN_unit_jacobian_profile h_unim h_amp h_mult h_symm
    hΘ₁_mem hΘ₁_norm (fun σ ↦ t σ * σ_host (P.placeRow s σ)) hs_ne h_grad_int
    (Nat.mul_pos hNh_pos hmult_pos) (hNh_cop.mul_right hmult_cop)
    (Nat.mul_pos hMh_pos hmult_pos) (Nat.mul_pos hd₀_pos hmult_pos) (hd₀_cop.mul_right hmult_cop)
    hG₀_mem hG₀_norm (fun τ ↦ (hG_spec τ).1) (fun τ ↦ (hG_spec τ).2)
    hPd_mem hPd_norm hHθ_mem hHθ_norm hHθ_zero
    (fun b₀ _ _ _ h1 h2 ↦ h_jac b₀ h1 h2)

end GeneralKTowerPullback

/-! ### Section 4: General-`k` Per-Place Unit-Rescaling, Mixed-Row `β` Valuation Dichotomy, & Uniform-Sign Field 3 Reduction -/

section GeneralKLevelReduction

open Complex NumberField RingOfIntegers Ideal Space ComplexConjugate

/-- Helper: `rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)` as a `ℂ_[p]`-linear map on
truncated `D`-jet spaces. -/
private noncomputable def renameUnitJetMapGen {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) :
    JetModuleCriterion.JetSpace (InfinitePlace E × Unit × Unit) D ℂ_[p] →ₗ[ℂ_[p]]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] where
  toFun v α := v ⟨α.1.mapDomain (fun τ ↦ (τ, (), ())), by
    let emb : InfinitePlace E ↪ InfinitePlace E × Unit × Unit :=
      ⟨fun τ ↦ (τ, (), ()), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hdeg : (α.1.mapDomain emb).degree = α.1.degree := by
      rw [← Finsupp.embDomain_eq_mapDomain emb]
      change (Finsupp.embDomain emb α.1).sum (fun _ k ↦ k) = α.1.sum (fun _ k ↦ k)
      exact Finsupp.sum_embDomain
    exact hdeg ▸ α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma renameUnitJetMapGen_jetTrunc {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) (F : MvPowerSeries (InfinitePlace E × Unit × Unit) ℂ_[p]) :
    renameUnitJetMapGen (E := E) (p := p) D (JetModuleCriterion.jetTrunc D F) =
      JetModuleCriterion.jetTrunc D
        (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1) F) := by
  let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
    { toFun := fun τ ↦ (τ, (), ())
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  ext α
  change MvPowerSeries.coeff (α.1.mapDomain e) F =
    MvPowerSeries.coeff α.1 (MvPowerSeries.rename e.symm.toEmbedding F)
  have h_eq : α.1 = Finsupp.embDomain e.symm.toEmbedding (α.1.mapDomain e) := by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
      Finsupp.mapDomain_id]
  conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]

/-- **Per-place unit-variable rescaling invariance for 1-copy monomial jet surjectivity:**
for ANY CM field `E`, ANY per-place profile `s_prof : InfinitePlace E → ℂ`, and ANY per-place
`p`-adic unit profile `u : InfinitePlace E → ℂ` (`∀ τ, ‖ιₚ (u τ)‖ = 1`), if
`jetTrunc D (monomial α.1 1)` lies in the `valRingCp p`-span of the renamed `jetSeriesPi s_prof`
jets of a family `S` of vectors in `𝒮 W₁`, then it also lies in the `valRingCp p`-span of the
renamed `jetSeriesPi (fun τ ↦ u τ * s_prof τ)` jets of `S`. -/
theorem jetTrunc_monomial_mem_span_unit_rescale_profile {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (D : ℕ)
    (s_prof u : InfinitePlace E → ℂ) (hu : ∀ τ : InfinitePlace E, ‖ιₚ (u τ)‖ = 1)
    (S : Set (𝒮 ((stdSpace E Unit).hom (stdSpace E Unit))))
    (α : JetModuleCriterion.JetIdx (InfinitePlace E) D)
    (hmem :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
            ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
              (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
                ((W₁.jetSeriesPi s_prof F).map ιₚ))}) :
    let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
    JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun τ ↦ u τ * s_prof τ) F).map ιₚ))} := by
  intro W₁
  let R_u : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] :=
    (LevelPrimeJetImage.jetRescaleMap D (fun τ : InfinitePlace E ↦ ιₚ (u τ))).restrictScalars
      (valRingCp p)
  have h_mapped := Submodule.apply_mem_span_image_of_mem_span R_u hmem
  have h_img_sub :
      R_u '' {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((W₁.jetSeriesPi s_prof F).map ιₚ))} ⊆
      {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
            ((W₁.jetSeriesPi (fun τ ↦ u τ * s_prof τ) F).map ιₚ))} := by
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    refine ⟨F, hF, ?_⟩
    change LevelPrimeJetImage.jetRescaleMap D (fun τ ↦ ιₚ (u τ)) (JetModuleCriterion.jetTrunc D _) = _
    rw [LevelPrimeJetImage.jetRescaleMap_jetTrunc]
    congr 1
    have h_res : W₁.jetSeriesPi (fun τ ↦ u τ * s_prof τ) F =
        MvPowerSeries.rescale (fun x : InfinitePlace E × Unit × Unit ↦ u x.1)
          (W₁.jetSeriesPi s_prof F) :=
      W₁.jetSeriesPi_mul_eq_rescale u s_prof F
    rw [h_res]
    ext β
    let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
      { toFun := fun τ ↦ (τ, (), ())
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
    have h_eq : β = Finsupp.embDomain e.symm.toEmbedding (β.mapDomain e) := by
      rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
        show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
        Finsupp.mapDomain_id]
    rw [MvPowerSeries.coeff_rescale]
    change (β.prod fun τ k ↦ ιₚ (u τ) ^ k) *
        MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding
          ((W₁.jetSeriesPi s_prof F).map ιₚ)) =
      MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding
        ((MvPowerSeries.rescale (fun x : InfinitePlace E × Unit × Unit ↦ u x.1)
          (W₁.jetSeriesPi s_prof F)).map ιₚ))
    conv_lhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
    conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, MvPowerSeries.coeff_rescale, map_mul,
      map_finsuppProd]
    have h_prod : (β.prod fun τ k ↦ ιₚ (u τ) ^ k) =
        ((β.mapDomain e).prod fun x k ↦ ιₚ (u x.1 ^ k)) := by
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add])]
      exact Finsupp.prod_congr fun τ _ ↦ (map_pow ιₚ (u τ) _).symm
    rw [← h_eq, h_prod]
  have h_in : R_u (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun τ ↦ u τ * s_prof τ) F).map ιₚ))} :=
    Submodule.span_mono h_img_sub h_mapped
  have hu_ne (τ : InfinitePlace E) : ιₚ (u τ) ≠ 0 := fun h0 ↦ by have := hu τ; simp [h0] at this
  have h_prod_norm : ‖α.1.prod fun τ k ↦ (ιₚ (u τ))⁻¹ ^ k‖ = 1 := by
    rw [Finsupp.prod, norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ by rw [norm_pow, norm_inv, hu τ, inv_one, one_pow]
  let inv_u : valRingCp p := ⟨α.1.prod fun τ k ↦ (ιₚ (u τ))⁻¹ ^ k, h_prod_norm.le⟩
  have h_cancel : inv_u •
      R_u (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) := by
    ext γ
    change (α.1.prod fun τ k ↦ (ιₚ (u τ))⁻¹ ^ k) * ((γ.1.prod fun τ k ↦ ιₚ (u τ) ^ k) *
        MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))
    rw [MvPowerSeries.coeff_monomial]
    split_ifs with hγα
    · rw [hγα, mul_one, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun τ _ ↦ by rw [← mul_pow, inv_mul_cancel₀ (hu_ne τ), one_pow]
    · simp
  rw [← h_cancel]
  exact Submodule.smul_mem _ inv_u h_in

namespace Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **General-`k` per-row valuation dichotomy for a split level element `β : 𝓞 P.F`:**
for EVERY totally real field `k`, stage `s`, distinct primes `p₀ ≠ p₁` splitting completely in
`P.E s`, `p ∈ {p₀, p₁}`, and `β : 𝓞 P.F` with `β * star β = p₀ * p₁`, at EVERY real place
`ρ : InfinitePlace k` EITHER `(‖ιₚ (hostEmb ρ β)‖ = 1 ∧ ‖ιₚ (hostEmb ρ (star β))‖ = p⁻¹)` OR
`(‖ιₚ (hostEmb ρ β)‖ = p⁻¹ ∧ ‖ιₚ (hostEmb ρ (star β))‖ = 1)`. -/
theorem norm_iota_hostEmb_beta_dichotomy (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (ρ : InfinitePlace k) :
    (‖ιₚ (P.hostEmb ρ (β : P.F))‖ = 1 ∧
        ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ = (p : ℝ)⁻¹) ∨
      (‖ιₚ (P.hostEmb ρ (β : P.F))‖ = (p : ℝ)⁻¹ ∧
        ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ = 1) := by
  let q : ℕ := if p = p₀ then p₁ else p₀
  have hq_facts : q.Prime ∧ p ≠ q ∧ SplitsCompletely (P.E s) p ∧ p₀ * p₁ = p * q := by
    rcases hp_lvl with rfl | rfl
    · rw [show q = p₁ from ite_eq_left rfl]; exact ⟨hp₁, hne, hspl₀, rfl⟩
    · rw [show q = p₀ from ite_eq_right hne.symm]; exact ⟨hp₀, hne.symm, hspl₁, mul_comm p₀ p⟩
  obtain ⟨hq, hpq, hsplit_p, hpq_mul⟩ := hq_facts
  have hq_norm : ‖ιₚ (q : ℂ)‖ = 1 := by
    rw [map_natCast]; exact ((Nat.coprime_primes hp.out hq).2 hpq).norm_natCast_eq_one ℂ_[p]
  have hp_norm : ‖ιₚ (p : ℂ)‖ = (p : ℝ)⁻¹ := by
    rw [map_natCast, New.norm_p_eq_inv]
  have h_prod : ‖ιₚ (P.hostEmb ρ (β : P.F))‖ * ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ =
      (p : ℝ)⁻¹ := by
    rw [← norm_mul, ← map_mul, ← map_mul]
    have hmul : (β : P.F) * ((star β : 𝓞 P.F) : P.F) = ((p * q : ℕ) : P.F) := by
      have := congrArg (algebraMap (𝓞 P.F) P.F) hβ_norm
      simpa [hpq_mul] using this
    rw [hmul, map_natCast, Nat.cast_mul, map_mul, norm_mul, hp_norm, hq_norm, mul_one]
  have hle_β : ‖ιₚ (P.hostEmb ρ (β : P.F))‖ ≤ 1 :=
    New.norm_iota_le_one_of_isIntegral (β.2.map (P.hostEmb ρ).toIntAlgHom) p
  have hle_sβ : ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ ≤ 1 :=
    New.norm_iota_le_one_of_isIntegral ((star β).2.map (P.hostEmb ρ).toIntAlgHom) p
  -- Pick a place `τ : P.Φ s` in row `ρ` and show `βE` and `star βE` cannot BOTH lie in the induced prime above `p`.
  obtain ⟨τ, hτ_row⟩ : ∃ τ : P.Φ s, P.placeRow s τ = ρ :=
    InfinitePlace.comap_surjective (K := P.E s) ρ
  let ψ : 𝓞 (P.E s) →+* valRingCp p :=
    (ιₚ.comp (Φ τ) |>.comp (algebraMap (𝓞 (P.E s)) (P.E s))).codRestrict (valRingCp p)
      fun x ↦ New.norm_iota_le_one_of_isIntegral (x.2.map (Φ τ).toIntAlgHom) p
  let 𝔓 : Ideal (𝓞 (P.E s)) := Ideal.comap ψ (IsLocalRing.maximalIdeal (valRingCp p))
  have h𝔓_prime : 𝔓.IsPrime := Ideal.IsPrime.comap ψ
  have hp_in_P : (p : 𝓞 (P.E s)) ∈ 𝔓 := by
    change ψ (p : 𝓞 (P.E s)) ∈ IsLocalRing.maximalIdeal (valRingCp p)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
    have h1 : ((ψ (p : 𝓞 (P.E s)) : valRingCp p) : ℂ_[p]) = (p : ℂ_[p]) := by simp [ψ]
    rw [h1, New.norm_p_eq_inv]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)).ne
  have h𝔓_ne_bot : 𝔓 ≠ ⊥ := by
    intro hbot
    have hp_mem := hp_in_P
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hp_mem)
  let w : FinPlace (P.E s) := ⟨𝔓, h𝔓_prime, h𝔓_ne_bot⟩
  have hw_p : (p : 𝓞 (P.E s)) ∈ w.asIdeal := hp_in_P
  have hmem_w_iff (x : 𝓞 (P.E s)) : x ∈ w.asIdeal ↔ ‖ιₚ (Φ τ (x : P.E s))‖ < 1 := by
    change ψ x ∈ IsLocalRing.maximalIdeal (valRingCp p) ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one]
    have hval : ((ψ x : valRingCp p) : ℂ_[p]) = ιₚ (Φ τ (x : P.E s)) := rfl
    rw [hval]
    have hle : ‖ιₚ (Φ τ (x : P.E s))‖ ≤ 1 :=
      New.norm_iota_le_one_of_isIntegral (x.2.map (Φ τ).toIntAlgHom) p
    exact ⟨fun hne ↦ lt_of_le_of_ne hle hne, fun hlt ↦ hlt.ne⟩
  let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  let sβE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star β)
  have h_not_both : ¬ (βE ∈ w.asIdeal ∧ sβE ∈ w.asIdeal) := by
    rintro ⟨h1, h2⟩
    have hmul_sq : βE * sβE ∈ w.asIdeal ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_mul h1 h2
    have h_pq_sq : ((p : 𝓞 (P.E s)) * (q : 𝓞 (P.E s))) ∈ w.asIdeal ^ 2 := by
      have h_eq : βE * sβE = (p : 𝓞 (P.E s)) * (q : 𝓞 (P.E s)) := by
        dsimp only [βE, sβE]
        rw [← map_mul, hβ_norm, hpq_mul, map_natCast, Nat.cast_mul]
      rwa [← h_eq]
    have hcop_pq : IsCoprime (p : ℤ) (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.2 ((Nat.coprime_primes hp.out hq).2 hpq)
    obtain ⟨u, v, huv⟩ := hcop_pq
    have hp_sq : (p : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2 := by
      have h1_eq : (p : 𝓞 (P.E s)) =
          (u : 𝓞 (P.E s)) * ((p : 𝓞 (P.E s)) * (p : 𝓞 (P.E s))) +
          (v : 𝓞 (P.E s)) * ((p : 𝓞 (P.E s)) * (q : 𝓞 (P.E s))) := by
        have h_cast : (u : 𝓞 (P.E s)) * (p : 𝓞 (P.E s)) + (v : 𝓞 (P.E s)) * (q : 𝓞 (P.E s)) = 1 := by
          have := congrArg (Int.castRingHom (𝓞 (P.E s))) huv
          simpa using this
        linear_combination (p : 𝓞 (P.E s)) * h_cast.symm
      rw [h1_eq]
      exact add_mem (Ideal.mul_mem_left _ _ (by rw [sq]; exact Ideal.mul_mem_mul hw_p hw_p))
        (Ideal.mul_mem_left _ _ h_pq_sq)
    exact hsplit_p.notMem_sq hw_p hp_sq
  have h_emb_β : Φ τ (βE : P.E s) = P.hostEmb ρ (β : P.F) := by
    change Φ τ (algebraMap P.F (P.E s) (β : P.F)) = _
    rw [P.phi_algebraMap_F s τ, hτ_row]
  have h_emb_sβ : Φ τ (sβE : P.E s) = P.hostEmb ρ ((star β : 𝓞 P.F) : P.F) := by
    change Φ τ (algebraMap P.F (P.E s) ((star β : 𝓞 P.F) : P.F)) = _
    rw [P.phi_algebraMap_F s τ, hτ_row]
  by_cases h1 : ‖ιₚ (P.hostEmb ρ (β : P.F))‖ = 1
  · left
    refine ⟨h1, ?_⟩
    rw [h1, one_mul] at h_prod
    exact h_prod
  · right
    have hβ_lt : ‖ιₚ (P.hostEmb ρ (β : P.F))‖ < 1 := lt_of_le_of_ne hle_β h1
    have hβ_mem : βE ∈ w.asIdeal := (hmem_w_iff βE).2 (by rwa [h_emb_β])
    have hsβ_notMem : sβE ∉ w.asIdeal := fun h2 ↦ h_not_both ⟨hβ_mem, h2⟩
    have hsβ_ge : 1 ≤ ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ := by
      rw [hmem_w_iff, h_emb_sβ, not_lt] at hsβ_notMem
      exact hsβ_notMem
    have hsβ_eq : ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ = 1 := le_antisymm hle_sβ hsβ_ge
    refine ⟨?_, hsβ_eq⟩
    rw [hsβ_eq, mul_one] at h_prod
    exact h_prod

/-- **Exact `p`-adic norm of `D_β = ∏ τ : P.Φ s, Φ τ (algebraMap β)` for EVERY totally real `k`:**
`‖ιₚ D_β‖ = (p : ℝ)⁻¹ ^ ([P.E s : P.F] * #{ρ : InfinitePlace k | ‖ιₚ (hostEmb ρ β)‖ < 1})`. -/
theorem norm_iota_prod_phi_beta_eq (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F)) :
    ‖ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖ =
      ((p : ℝ)⁻¹) ^ (Module.finrank P.F (P.E s) *
        (Finset.univ.filter fun ρ : InfinitePlace k ↦ ‖ιₚ (P.hostEmb ρ (β : P.F))‖ < 1).card) := by
  classical
  rw [map_prod, norm_prod]
  have h_row_prod :
      (∏ τ : P.Φ s, ‖ιₚ (Φ τ (algebraMap P.F (P.E s) (β : P.F)))‖) =
      ∏ ρ : InfinitePlace k,
        ∏ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ P.placeRow s τ = ρ),
          ‖ιₚ (P.hostEmb ρ (β : P.F))‖ := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := P.placeRow s) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun ρ _ ↦ Finset.prod_congr rfl fun τ hτ ↦ ?_
    rw [P.phi_algebraMap_F s τ, (Finset.mem_filter.1 hτ).2]
  rw [h_row_prod]
  have h_each_row (ρ : InfinitePlace k) :
      (∏ _τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ P.placeRow s τ = ρ),
          ‖ιₚ (P.hostEmb ρ (β : P.F))‖) =
      if ‖ιₚ (P.hostEmb ρ (β : P.F))‖ < 1 then
        ((p : ℝ)⁻¹) ^ Module.finrank P.F (P.E s)
      else 1 := by
    rw [Finset.prod_const, P.card_row s ρ]
    rcases norm_iota_hostEmb_beta_dichotomy P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm ρ with
      ⟨h1, -⟩ | ⟨hp_inv, -⟩
    · rw [h1, ite_eq_right (lt_irrefl 1), one_pow]
    · have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      rw [hp_inv, ite_eq_left hlt]
  simp_rw [h_each_row, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← pow_mul]

/-- **General-`k` uniform-sign Case A / Case B + per-place unit-rescaling reduction for 1-copy
Field 3 (`level`):**
for EVERY totally real `k`, stage `s`, arbitrary per-place profile `s_upper : P.Φ s → ℂ`,
primitive scalar `a : ℂ`, `‖c_v‖ = 1`, and any split level element `β` with uniform `p`-adic
valuation across `InfinitePlace k` (`(∀ ρ, ‖ιₚ (hostEmb ρ β)‖ = 1) ∨ (∀ ρ, ‖ιₚ (hostEmb ρ (star β))‖ = 1)`),
reduces 1-copy Field 3 monomial surjectivity at `𝔪.ideal = (βE)` directly to prime-to-`p` 1-copy
surjectivity on `I_q • 𝔞₀` at per-place profile `s_upper`. -/
theorem oneCopy_level_surj_of_primeToP_uniformSign (P : Parameters k) (s : ℕ)
    (a : ℂ) (s_upper : P.Φ s → ℂ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (ha_prim : ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1)
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (h_unif : (∀ ρ : InfinitePlace k, ‖ιₚ (P.hostEmb ρ (β : P.F))‖ = 1) ∨
      (∀ ρ : InfinitePlace k, ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ = 1))
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (D : ℕ) (hD : 3 * D + 2 ≤ min p₀ p₁) (c_v : ℂ_[p]) (hc_v : ‖c_v‖ = 1)
    (h_primeToP_surj :
      ∀ {q : ℕ}, q.Prime → p ≠ q → SplitsCompletely (P.E s) q →
        ∀ (𝔮 : Ideal (𝓞 P.F)),
          𝔮 * starIdeal 𝔮 = Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) →
          3 * D + 2 ≤ min p q →
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            let I_q : Ideal (𝓞 (P.E s)) := 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
              JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
                    ∃ F : 𝒮 W₁,
                      (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                      IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I_q) (entireTheta F) ∧
                      w = JetModuleCriterion.jetTrunc D
                        (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                          ((W₁.jetSeriesPi s_upper F).map ιₚ))})
    (α : JetModuleCriterion.JetIdx (P.Φ s) D) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
  classical
  intro D_β W₁
  let q : ℕ := if p = p₀ then p₁ else p₀
  have hq_facts : q.Prime ∧ p ≠ q ∧ SplitsCompletely (P.E s) p ∧ SplitsCompletely (P.E s) q ∧
      p₀ * p₁ = p * q ∧ 3 * D + 2 ≤ min p q := by
    rcases hp_lvl with rfl | rfl
    · rw [show q = p₁ from ite_eq_left rfl]; exact ⟨hp₁, hne, hspl₀, hspl₁, rfl, hD⟩
    · rw [show q = p₀ from ite_eq_right hne.symm]
      exact ⟨hp₀, hne.symm, hspl₁, hspl₀, mul_comm p₀ p, by rwa [min_comm]⟩
  obtain ⟨hq, hpq, hsplit_p, hsplit_q, hpq_mul, hD_pq⟩ := hq_facts
  have hM_ne : p₀ * p₁ ≠ 0 := mul_ne_zero hp₀.ne_zero hp₁.ne_zero
  let 𝔮_β : Ideal (𝓞 P.F) := Ideal.span ({β, (q : 𝓞 P.F)} : Set (𝓞 P.F))
  have hβ_mem_q : β ∈ 𝔮_β := Ideal.subset_span (by simp)
  have hq_mem_q : (q : 𝓞 P.F) ∈ 𝔮_β := Ideal.subset_span (by simp)
  have hstar_q_eq : star (q : 𝓞 P.F) = (q : 𝓞 P.F) := by simp
  have hβ_cop' : IsCoprime β (star β) := by
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]; exact hβ_cop
  obtain ⟨u₁, u₂, hu_eq⟩ := id hβ_cop'
  have h_q_mul_star : 𝔮_β * starIdeal 𝔮_β = Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      intro x hx y hy
      have hy_mem : star y ∈ 𝔮_β := mem_starIdeal_iff.1 hy
      rw [Ideal.mem_span_pair] at hx hy_mem
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨b₁, b₂, hb_eq⟩ := hy_mem
      have hy_eq : y = star b₁ * star β + star b₂ * (q : 𝓞 P.F) := by
        have := congrArg star hb_eq
        simpa [star_add, star_mul, mul_comm, hstar_q_eq] using this.symm
      rw [hy_eq]
      have hβ_pq : β * star β = (q : 𝓞 P.F) * (p : 𝓞 P.F) := by
        rw [hβ_norm, hpq_mul, Nat.cast_mul, mul_comm]
      rw [Ideal.mem_span_singleton]
      refine ⟨a₁ * star b₁ * (p : 𝓞 P.F) + a₁ * star b₂ * β + a₂ * star b₁ * star β +
          a₂ * star b₂ * (q : 𝓞 P.F), ?_⟩
      linear_combination a₁ * star b₁ * hβ_pq
    · rw [Ideal.span_singleton_le_iff_mem]
      have h_eq : (q : 𝓞 P.F) = (u₁ * β) * (q : 𝓞 P.F) + (u₂ * (q : 𝓞 P.F)) * star β := by
        linear_combination (q : 𝓞 P.F) * hu_eq.symm
      rw [h_eq]
      exact add_mem
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ u₁ hβ_mem_q)
          (mem_starIdeal_iff.2 (by rw [hstar_q_eq]; exact hq_mem_q)))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ u₂ hq_mem_q)
          (mem_starIdeal_iff.2 (by rw [star_star]; exact hβ_mem_q)))
  let ι_FE : 𝓞 P.F →+* 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s))
  have hstar_ι (x : 𝓞 P.F) : star (ι_FE x) = ι_FE (star x) := by
    apply RingOfIntegers.ext
    apply (Φ (Classical.choice inferInstance : P.Φ s)).injective
    change Φ _ (star (algebraMap P.F (P.E s) (x : P.F))) =
      Φ _ (algebraMap P.F (P.E s) ((star x : 𝓞 P.F) : P.F))
    rw [map_star_complex, P.phi_algebraMap_F, P.phi_algebraMap_F]
    exact (map_star_complex (P.hostEmb _) (x : P.F)).symm
  let βE : 𝓞 (P.E s) := ι_FE β
  have hβ_ne0 : β ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hβ_norm; exact hM_ne (Nat.cast_eq_zero.1 hβ_norm.symm)
  have hβE_ne0 : βE ≠ 0 := fun h0 ↦ hβ_ne0 <| RingOfIntegers.coe_injective <|
    (algebraMap P.F (P.E s)).injective <| by
      have h1 := congrArg (fun z : 𝓞 (P.E s) ↦ (z : P.E s)) h0
      simpa [βE, ι_FE] using h1
  have : NeZero βE := ⟨hβE_ne0⟩
  have hβE_M : βE * star βE = ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
    rw [hstar_ι, ← map_mul, hβ_norm, map_natCast]
  have hβE_cop : IsCoprime βE (star βE) := by rw [hstar_ι]; exact hβ_cop'.map ι_FE
  have hβE_ne_star : βE ≠ star βE := by
    intro heq
    have htop : Ideal.span ({βE} : Set (𝓞 (P.E s))) = ⊤ := by
      have h1 : Ideal.span ({βE} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star βE} : Set (𝓞 (P.E s))) = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff βE (star βE)).2 hβE_cop)
      rwa [← heq, sup_idem] at h1
    have hunit : IsUnit βE := Ideal.span_singleton_eq_top.1 htop
    have hunit_M : IsUnit ((p₀ * p₁ : ℕ) : 𝓞 (P.E s)) := by
      rw [← hβE_M]; exact hunit.mul (heq ▸ hunit)
    have h_abs := Ideal.absNorm_span_singleton ((p₀ * p₁ : ℕ) : 𝓞 (P.E s))
    have h_topM : Ideal.span ({((p₀ * p₁ : ℕ) : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) = ⊤ :=
      Ideal.span_singleton_eq_top.2 hunit_M
    rw [h_topM, Ideal.absNorm_top, Algebra.norm_natCast, RingOfIntegers.rank] at h_abs
    have hgt : 1 < (p₀ * p₁) ^ Module.finrank ℚ (P.E s) :=
      one_lt_pow₀ (by nlinarith [hp₀.two_le, hp₁.two_le]) Module.finrank_pos.ne'
    have h_nat : (p₀ * p₁) ^ Module.finrank ℚ (P.E s) = 1 := by
      have h1 : (((p₀ * p₁ : ℕ) : ℤ) ^ Module.finrank ℚ (P.E s)).natAbs = 1 := by
        simpa [Nat.cast_mul] using h_abs.symm
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact h1
    omega
  let I_E : Ideal (𝓞 (P.E s)) := 𝔮_β.map ι_FE
  have hβE_mem_I : βE ∈ I_E := Ideal.mem_map_of_mem ι_FE hβ_mem_q
  have hI_ne : I_E ≠ ⊥ := fun hbot ↦ hβE_ne0 (Ideal.mem_bot.1 (hbot ▸ hβE_mem_I))
  have hstar_IE : starIdeal I_E = (starIdeal 𝔮_β).map ι_FE := by
    rw [starIdeal, starIdeal, Ideal.map_map, Ideal.map_map]
    congr 1; apply RingHom.ext; intro x; exact hstar_ι x
  have hI_mul_star : I_E * starIdeal I_E = Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s))) := by
    rw [hstar_IE, ← Ideal.map_mul, h_q_mul_star, Ideal.map_span, Set.image_singleton, map_natCast]
  have hp_not_dvd_IE : ¬ p ∣ Ideal.absNorm I_E := by
    have h_prod : Ideal.absNorm I_E * Ideal.absNorm I_E = q ^ Module.finrank ℚ (P.E s) := by
      calc Ideal.absNorm I_E * Ideal.absNorm I_E
          = Ideal.absNorm I_E * Ideal.absNorm (starIdeal I_E) := by rw [absNorm_starIdeal]
        _ = Ideal.absNorm (I_E * starIdeal I_E) := (map_mul Ideal.absNorm I_E (starIdeal I_E)).symm
        _ = Ideal.absNorm (Ideal.span ({(q : 𝓞 (P.E s))} : Set (𝓞 (P.E s)))) := by rw [hI_mul_star]
        _ = q ^ Module.finrank ℚ (P.E s) := by
            rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank]
            simp
    intro hdvd
    have hp_dvd_qpow : p ∣ q ^ Module.finrank ℚ (P.E s) := h_prod ▸ hdvd.mul_right _
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 (hp.out.dvd_of_dvd_pow hp_dvd_qpow))
  have ha_prim_W₁ : ∃ z₀ : Unit × Unit → 𝔸f (P.E s),
      ‖ιₚ (a * W₁.vacElem (finVec z₀))‖ = 1 := by
    obtain ⟨x₀, hx₀⟩ := ha_prim
    refine ⟨fun _ ↦ x₀ (), ?_⟩
    have hv_eq : W₁.vacElem (finVec fun _ : Unit × Unit ↦ x₀ ()) =
        (stdSpace (P.E s) Unit).vacElem (finVec x₀) := by
      rw [W₁.vacElem_apply_eq_prod_lineTheta (fun y ↦ by
            simp [vecAtPoint, IsStd.point_eq_one, signedSpace, homSigns, pairSign]),
        (stdSpace (P.E s) Unit).vacElem_apply_eq_prod_lineTheta
          (fun y ↦ by simp [vecAtPoint, stdSpace, signedSpace])]
      simp [finVec, homSigns, pairSign]
    rw [hv_eq]
    exact hx₀
  let T_ren : JetModuleCriterion.JetSpace (P.Φ s × Unit × Unit) D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] :=
    (renameUnitJetMapGen (E := P.E s) (p := p) D).restrictScalars (valRingCp p)
  rcases h_unif with hβ_unit | hstar_unit
  · -- **Case B (`∀ ρ, ‖ιₚ (hostEmb ρ β)‖ = 1`):** `‖ιₚ D_β‖ = 1` and `𝔪'` sub-modulus reduction.
    have hDβ_unit : ‖ιₚ D_β‖ = 1 := by
      dsimp only [D_β]
      rw [map_prod, norm_prod]
      exact Finset.prod_eq_one fun τ _ ↦ by rw [P.phi_algebraMap_F s τ]; exact hβ_unit _
    have hc_ratio_le : ‖c_v / ιₚ D_β‖ ≤ 1 := by rw [norm_div, hc_v, hDβ_unit, div_one]
    have h_m_le_IE : 𝔪.ideal ≤ I_E := by
      rw [h𝔪, Ideal.span_singleton_le_iff_mem]; exact hβE_mem_I
    obtain ⟨𝔪', h𝔪'_eq⟩ : ∃ 𝔪' : Modulus (P.E s), 𝔪'.ideal = I_E :=
      ⟨{ ideal := I_E
         ne_bot := hI_ne
         not_le_star := fun w hw hw_st ↦
           𝔪.not_le_star w (h_m_le_IE.trans hw) (h_m_le_IE.trans hw_st) }, rfl⟩
    have h_le : 𝔪.ideal ≤ 𝔪'.ideal := h𝔪'_eq.symm ▸ h_m_le_IE
    have hp_m' : ¬ p ∣ Fintype.card 𝔪'.ResidueRing := by
      have hcard : Fintype.card 𝔪'.ResidueRing = Ideal.absNorm I_E := by
        rw [← Nat.card_eq_fintype_card, ← h𝔪'_eq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
      rwa [hcard]
    have h_base := h_primeToP_surj hq hpq hsplit_q 𝔮_β h_q_mul_star hD_pq α
    have h_base' : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
            ∃ F ∈ {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) 𝔪'.ideal) (entireTheta F)},
              w = JetModuleCriterion.jetTrunc D
                (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((W₁.jetSeriesPi s_upper F).map ιₚ))} := by
      refine Submodule.span_mono ?_ h_base
      rintro _ ⟨F, hF_int, hF_per, rfl⟩
      exact ⟨F, ⟨hF_int, h𝔪'_eq.symm ▸ hF_per⟩, rfl⟩
    have h_rescaled := jetTrunc_monomial_mem_span_unit_rescale_profile D s_upper
      (fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)))
      (fun τ ↦ by rw [P.phi_algebraMap_F s τ]; exact hβ_unit _)
      {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
        IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) 𝔪'.ideal) (entireTheta F)}
      α h_base'
    have h_in_Lspan :
        JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
          Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
            JetModuleCriterion.jetTrunc D
              (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                ((a • W₁.jetSeriesPi
                    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                      (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
      refine Submodule.span_le.2 ?_ h_rescaled
      rintro _ ⟨F, ⟨hF_int, hF_per⟩, rfl⟩
      have h_mem_m' := Space.jetTrunc_mem_span_modDatum_of_isThetaFunction_ideal (n := Unit)
        (n' := Unit) 𝔪' hp_m'
        (by simpa only [Fintype.card_unique, mul_one, pow_one] using ha_prim_W₁)
        hF_int hF_per D (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
      have h_mem_m := span_jetTrunc_modDatum_le_of_ideal_le (stdSpace (P.E s) Unit)
        (stdSpace (P.E s) Unit) h_le D a
        (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
        (by simpa only [Fintype.card_unique, mul_one, pow_one] using h_mem_m')
      have h_ren := Submodule.apply_mem_span_image_of_mem_span T_ren h_mem_m
      rw [show T_ren (JetModuleCriterion.jetTrunc D _) = _ from
        renameUnitJetMapGen_jetTrunc D _] at h_ren
      refine Submodule.span_mono ?_ h_ren
      rintro _ ⟨_, ⟨y₁, rfl⟩, rfl⟩
      exact ⟨y₁, (renameUnitJetMapGen_jetTrunc D _).symm⟩
    exact Submodule.smul_mem _ (⟨c_v / ιₚ D_β, hc_ratio_le⟩ : valRingCp p) h_in_Lspan
  · -- **Case A (`∀ ρ, ‖ιₚ (hostEmb ρ (star β))‖ = 1`):** `Space.smul_jetTrunc_mem_span_modDatum_of_isThetaFunction_starIdeal`.
    have h_star_q_mul : starIdeal 𝔮_β * starIdeal (starIdeal 𝔮_β) =
        Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) := by
      rw [starIdeal_starIdeal, mul_comm, h_q_mul_star]
    have h_base := h_primeToP_surj hq hpq hsplit_q (starIdeal 𝔮_β) h_star_q_mul hD_pq α
    have h_base' : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
        Submodule.span (valRingCp p)
          {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
            ∃ F ∈ {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) (starIdeal I_E))
                  (entireTheta F)},
              w = JetModuleCriterion.jetTrunc D
                (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                  ((W₁.jetSeriesPi s_upper F).map ιₚ))} := by
      refine Submodule.span_mono ?_ h_base
      rintro _ ⟨F, hF_int, hF_per, rfl⟩
      exact ⟨F, ⟨hF_int, hstar_IE ▸ hF_per⟩, rfl⟩
    have h_rescaled := jetTrunc_monomial_mem_span_unit_rescale_profile D s_upper
      (fun τ : P.Φ s ↦ Φ τ (star (βE : P.E s)))
      (fun τ ↦ by
        have h1 : Φ τ (star (βE : P.E s)) = P.hostEmb (P.placeRow s τ) ((star β : 𝓞 P.F) : P.F) := by
          have : star (βE : P.E s) = ((star βE : 𝓞 (P.E s)) : P.E s) := rfl
          rw [this, hstar_ι]; exact P.phi_algebraMap_F s τ _
        rw [h1]; exact hstar_unit _)
      {F : 𝒮 W₁ | (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
        IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) (starIdeal I_E)) (entireTheta F)}
      α h_base'
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      rw [smul_add]; exact add_mem hx hy) (fun r x _ hx ↦ by
      rw [smul_comm]; exact Submodule.smul_mem _ r hx) h_rescaled
    rintro _ ⟨F, ⟨hF_int, hF_per⟩, rfl⟩
    have h_bridge := Space.smul_jetTrunc_mem_span_modDatum_of_isThetaFunction_starIdeal
      (n := Unit) (n' := Unit) hβE_ne_star hβE_cop hM_ne hβE_M h𝔪 hI_ne hβE_mem_I hp_not_dvd_IE
      D a s_upper hc_v.le
      (by simpa only [Fintype.card_unique, mul_one, pow_one] using ha_prim_W₁)
      hF_int hF_per
    have h_ren := Submodule.apply_mem_span_image_of_mem_span T_ren h_bridge
    have h_lhs_ren :
        T_ren ((c_v / ιₚ (∏ τ : P.Φ s, Φ τ (βE : P.E s))) ^ (Fintype.card Unit * Fintype.card Unit) •
            JetModuleCriterion.jetTrunc D
              ((W₁.jetSeriesPi (fun τ ↦ Φ τ (star (βE : P.E s)) * s_upper τ) F).map ιₚ)) =
          (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D
            (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
              ((W₁.jetSeriesPi (fun τ ↦ Φ τ (star (βE : P.E s)) * s_upper τ) F).map ιₚ)) := by
      have h_pow : (Fintype.card Unit * Fintype.card Unit) = 1 := by simp
      rw [h_pow, pow_one]
      change renameUnitJetMapGen D ((c_v / ιₚ D_β) • _) = _
      rw [map_smul, renameUnitJetMapGen_jetTrunc]
    rw [h_lhs_ren] at h_ren
    refine Submodule.span_mono ?_ h_ren
    rintro _ ⟨_, ⟨y₁, rfl⟩, rfl⟩
    refine ⟨y₁, ?_⟩
    have h_pow : (Fintype.card Unit * Fintype.card Unit) = 1 := by simp
    have h_coe : (βE : P.E s) = algebraMap P.F (P.E s) (β : P.F) := rfl
    change JetModuleCriterion.jetTrunc D _ = renameUnitJetMapGen D (JetModuleCriterion.jetTrunc D _)
    rw [h_pow, pow_one, h_coe]
    exact (renameUnitJetMapGen_jetTrunc D _).symm

/-- **General-`k` `t`-copy Field 3 (`level`) exact equality from 1-copy upper integrality +
prime-to-`p` 1-copy surjectivity (via `GeneralThetaModel.span_jetTrunc_modDatum_eq_of_oneCopy`):**
for EVERY totally real `k`, stage `s`, copy count `t` (in particular `t = 12`), and any
`ERH.SplitUnitAt` frame `(U, X)`, combines `oneCopy_level_surj_of_primeToP_uniformSign` directly
with `GeneralThetaModel.span_jetTrunc_modDatum_eq_of_oneCopy`. -/
theorem span_jetTrunc_modDatum_eq_of_primeToP_uniformSign (P : Parameters k) (s : ℕ)
    {K : Type} [CommRing K] {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (t m D : ℕ) (a : ℂ) (s_upper : P.Φ s → ℂ)
    {ι : K →+* ℂ_[p]} {U : MvPowerSeries (P.Φ s) K}
    {X : P.Φ s → MvPowerSeries (P.Φ s) K}
    (hX₀ : ∀ τ, MvPowerSeries.constantCoeff (X τ) = 0)
    (hsplit : ERH.SplitUnitAt ι U X)
    (ha_prim : ∃ x : Unit → 𝔸f (P.E s), ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ = 1)
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (h_unif : (∀ ρ : InfinitePlace k, ‖ιₚ (P.hostEmb ρ (β : P.F))‖ = 1) ∨
      (∀ ρ : InfinitePlace k, ‖ιₚ (P.hostEmb ρ ((star β : 𝓞 P.F) : P.F))‖ = 1))
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (hD : 3 * D + 2 ≤ min p₀ p₁) (c_v : ℂ_[p]) (hc_v : ‖c_v‖ = 1)
    (h_one_upper :
      let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
      let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
      ∀ (y₁ : Matrix Unit Unit 𝔪.ResidueRing) (α : P.Φ s →₀ ℕ), α.degree ≤ D →
        ∃ r : valRingCp p,
          MvPowerSeries.coeff α (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) = (c_v / ιₚ D_β) * (r : ℂ_[p]))
    (h_primeToP_surj :
      ∀ {q : ℕ}, q.Prime → p ≠ q → SplitsCompletely (P.E s) q →
        ∀ (𝔮 : Ideal (𝓞 P.F)),
          𝔮 * starIdeal 𝔮 = Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)) →
          3 * D + 2 ≤ min p q →
            let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
            let I_q : Ideal (𝓞 (P.E s)) := 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
              JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
                    ∃ F : 𝒮 W₁,
                      (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
                      IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I_q) (entireTheta F) ∧
                      w = JetModuleCriterion.jetTrunc D
                        (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                          ((W₁.jetSeriesPi s_upper F).map ιₚ))}) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let c_ratio : ℂ_[p] := c_v / ιₚ D_β
    let f_pow : MvPowerSeries (P.Φ s × Fin t × Unit) ℂ_[p] :=
      ∏ b : Fin t, MvPowerSeries.rename (fun τ ↦ (τ, b, ())) ((U.map ι) ^ m)
    let X_t : P.Φ s × Fin t × Unit → MvPowerSeries (P.Φ s × Fin t × Unit) ℂ_[p] :=
      fun y ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2.1, ())) ((X y.1).map ι)
    Submodule.span (valRingCp p) (Set.range fun y₀ : Matrix (Fin t) Unit 𝔪.ResidueRing ↦
      JetModuleCriterion.jetTrunc D
        ((a ^ t • ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) (Fin t))).jetSeriesPi
            (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
            (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) (Fin t)) 𝔪
              (Pi.single y₀ 1) Fock.vacVector)).map ιₚ)) =
    Submodule.map
      ((LinearMap.lsmul ℂ_[p] (JetModuleCriterion.JetSpace (P.Φ s × Fin t × Unit) D ℂ_[p])
        (c_ratio ^ t)).restrictScalars (valRingCp p))
      (JetModuleCriterion.jetFrameLattice (R := valRingCp p) D f_pow (T := X_t)
        (fun y ↦ by simp [X_t, hX₀])) := by
  have hDp : D < p := by
    have h1 := le_min_iff.1 hD
    rcases hp_lvl with rfl | rfl <;> omega
  exact ERH.SplitUnitAt.span_jetTrunc_modDatum_eq_of_oneCopy 𝔪 t m D hDp a
    (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
    (c_v / ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))))
    hX₀ hsplit h_one_upper
    (fun α ↦ oneCopy_level_surj_of_primeToP_uniformSign P s a s_upper ha_prim hp₀ hp₁ hne hp_lvl
      hspl₀ hspl₁ hβ_norm hβ_cop h_unif 𝔪 h𝔪 D hD c_v hc_v h_primeToP_surj α)

end Parameters

end GeneralKLevelReduction

end New

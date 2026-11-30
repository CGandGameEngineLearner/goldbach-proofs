import New.Derivatives.Vacuum.JetIntegrality
import New.Derivatives.Vacuum.ShortVectors
import New.Derivatives.Vacuum.PhysicalThetaTransport

/-!
# The field `upper` of `ERH.ThetaModel` over every totally real base, from the host field

For `k = ℚ` the field `upper` is `New.Parameters.exists_jetSeriesPi_map_eq_ratUnitSeries_pow_mul`
(`StandardDataProducts.lean`); its proof goes through the elliptic curve with complex multiplication
by `P.F = ℚ(√-d)`. For `[k : ℚ] > 1` there is no such curve. This file carries out the step of that
proof that goes up the cyclotomic tower `P.E s = P.F(ζ)` for every totally real `k`, and leaves one
statement about the host field `P.F = k(√-δ)` alone.

* `ERH.HostTheta P`: a frame of the host — a scale profile `σ`, a power series `U` with
  `U 0 ≠ 0` (a formal generator of the line bundle at the origin) and formal coordinates `Y`. No
  stage of the tower, no hermitian space, no prime.
* `ERH.HostSection P b₀`: a theta function `Θ` on `ℂ ^ InfinitePlace k` for the lattice of
  `b₀ 𝓞 P.F` in Fock's coordinates, with `Θ 0 = 1`.
* `ERH.HostTheta.IsIntegralAt T p`: the constant term of `U` is a `p`-adic unit; `U (K z)` is
  `U (z) ^ K²` times an integral series in the coordinates; the group law and the multiplications
  by `𝓞 P.F ⊗ ℤ_(p)` are integral in the coordinates; and for some `b₀` prime to `p` there is a
  section for `b₀ 𝓞 P.F` whose translates by points of order prime to `p`, taken at an isogeny of
  degree prime to `p`, are `U ^ N` times integral series in the coordinates
  (`ERH.HostTheta.HasShiftAt`). The section may depend on `p`; the frame does not.
* `ERH.HostTheta.upper`: from these, the conclusion of the field `upper` on `P.E s`, for the unit
  series `T.towerUnit s t`, the coordinate series `T.towerCoord s t` and the profile
  `t τ * T.σ (row of τ)`, for every scalar `a` with `p`-integral readings of rank one.
* `ERH.HostTheta.thetaModel_upper`: the same in the exact shape of the field, for series descended
  to a number field `K`.
* `ERH.ThetaModel.ofHostTheta`: the constructor `ERH.ThetaModel.ofPrimitiveOrdinaryCharts` with its
  argument `upper` supplied.

The proof follows the rational one. The powers of `ζ`, each taken `q₁` times, are a relative tight
frame of length `q₁²` over `P.F` (`New.Parameters.isRelativeTightFrame_pow`); the product of copies
of `Θ` along the frame is a theta function for `q₁ D b₀ 𝔞₀ⁿ`, `D = |disc k|`
(`New.Parameters.isThetaFunction_frameProduct`; the relative traces of `𝔞₀` have denominator `D` by
`New.Parameters.exists_integers_eq_discr_mul_trace_mul_star`), hence the theta function of a vector
`F` (Fourier inversion). The vacuum is an integral combination of translates of `F`
(`New.Parameters.exists_smul_vacElem_eq_sum`), the jets of a translate are products of the series of
translates of `Θ` (`New.Space.jetSeriesPi_eq_prod_of_entireTheta_lineTaylor`), and the forms of all
powers of `ζ` are combinations over `𝓞 P.F` of the forms of the first `[P.E s : P.F]` powers
(`New.Parameters.exists_zeta_pow_eq_sum`).

The five private lemmas `…_rel` are copies of general lemmas of `StandardDataProducts.lean`
(lines 123–256), which this file does not import.
-/

open NumberField ComplexConjugate

noncomputable section

/-! ## Taylor series in several variables, along lines -/

namespace New

open MvPowerSeries Finset

/-- `S` is the Taylor series at `0` of the function `G` of several complex variables: on every line
`t ↦ t • v` through `0`, the Taylor series of `G` is `S` with `v i * X` substituted for the variable
of index `i`. By `New.mvPowerSeries_eq_of_forall_line` there is at most one such `S`. -/
def IsLineTaylor {σ : Type*} [Fintype σ] (G : (σ → ℂ) → ℂ) (S : MvPowerSeries σ ℂ) : Prop :=
  ∀ v : σ → ℂ, taylorAtZero (fun t : ℂ ↦ G (t • v)) =
    S.subst fun i : σ ↦ v i • (PowerSeries.X : PowerSeries ℂ)

/-- The Taylor series at `0` of a finite product of entire functions is the product of their Taylor
series. -/
lemma taylorAtZero_finsetProd {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    taylorAtZero (fun t ↦ ∏ i ∈ s, f i t) = ∏ i ∈ s, taylorAtZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [taylorAtZero_const]
  | insert i s hi ih =>
    have h_eq : (fun t ↦ ∏ j ∈ insert i s, f j t) = fun t ↦ f i t * ∏ j ∈ s, f j t := by
      funext t; exact Finset.prod_insert hi
    have h_diff_rest : Differentiable ℂ (fun t ↦ ∏ j ∈ s, f j t) := by
      have h' : ∀ j ∈ s, Differentiable ℂ (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      fun_prop
    rw [h_eq, taylorAtZero_mul ((hf i (Finset.mem_insert_self i s)).analyticAt 0)
      (h_diff_rest.analyticAt 0),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.prod_insert hi]

/-- The restriction of a power series to the line spanned by `v`, as a substitution. -/
lemma line_eq_subst {σ : Type*} [Fintype σ] (v : σ → ℂ) (U : MvPowerSeries σ ℂ) :
    rename (fun _ : σ ↦ ()) (rescale v U) =
      U.subst fun i : σ ↦ v i • (PowerSeries.X : PowerSeries ℂ) := by
  simp [PowerSeries.X, subst_comp_subst_apply, rename_eq_subst, rescale_eq_subst,
    subst_smul, subst_X, hasSubst_of_constantCoeff_zero]

/-- A function has at most one Taylor series along lines. -/
lemma IsLineTaylor.unique {σ : Type*} [Fintype σ] {G : (σ → ℂ) → ℂ} {S S' : MvPowerSeries σ ℂ}
    (h : IsLineTaylor G S) (h' : IsLineTaylor G S') : S = S' :=
  mvPowerSeries_eq_of_forall_line fun v ↦ by rw [line_eq_subst, line_eq_subst, ← h v, ← h' v]

/-- Substituting series without constant term does not change the constant term. -/
lemma constantCoeff_subst_of_constantCoeff_zero {σ τ A : Type*} [CommRing A]
    {a : σ → MvPowerSeries τ A} (ha : HasSubst a) (ha0 : ∀ i : σ, constantCoeff (a i) = 0)
    (S : MvPowerSeries σ A) : constantCoeff (S.subst a) = constantCoeff S := by
  have h_sub : constantCoeff ((S - .C (constantCoeff S)).subst a) = 0 :=
    constantCoeff_subst_eq_zero ha ha0 (by simp)
  rwa [subst_sub ha, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h_sub

/-- The constant term of the Taylor series is the value at `0`. -/
lemma IsLineTaylor.constantCoeff_eq {σ : Type*} [Fintype σ] {G : (σ → ℂ) → ℂ}
    {S : MvPowerSeries σ ℂ} (h : IsLineTaylor G S) : constantCoeff S = G 0 := by
  have h0 := congrArg (MvPowerSeries.constantCoeff (σ := Unit)) (h 0)
  rw [constantCoeff_subst_of_constantCoeff_zero
    (hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X]) (fun i ↦ by simp [PowerSeries.X])]
    at h0
  rw [← h0]
  simp only [smul_zero, taylorAtZero_const]
  exact PowerSeries.constantCoeff_C (G 0)

/-- The Taylor series of `u ↦ G (c • u)` is the Taylor series of `G` with all variables scaled by
`c`. -/
lemma IsLineTaylor.comp_smul {σ : Type*} [Fintype σ] {G : (σ → ℂ) → ℂ} {S : MvPowerSeries σ ℂ}
    (h : IsLineTaylor G S) (c : ℂ) :
    IsLineTaylor (fun u ↦ G (c • u)) (rescale (fun _ : σ ↦ c) S) := by
  intro v
  have h1 := h (c • v)
  have h2 : (fun t : ℂ ↦ G (c • t • v)) = fun t : ℂ ↦ G (t • c • v) := by
    funext t
    rw [smul_comm]
  rw [h2, h1, rescale_eq_subst, subst_comp_subst_apply (.smul_X _)
    (hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X])]
  congr 1
  funext i
  rw [Pi.smul_apply', subst_smul (hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X]),
    subst_X (hasSubst_of_constantCoeff_zero fun i ↦ by simp [PowerSeries.X]), Pi.smul_apply,
    smul_smul, smul_eq_mul]

namespace Space

open NumberField (InfinitePlace)

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {V : Space E n 1} {f : 𝒮 V}

/-- Product formula for `V.jetSeriesPi` with factors of several variables: if `V` has all signs `1`,
`f ∈ V.finitePart`, and `entireTheta f (fun p ↦ c p.1 * z p) = ∏ i, G i (fun ρ ↦ μ i ρ ⬝ᵥ z)` for
all `z`, where every `G i` is entire with Taylor series `S i`, then `V.jetSeriesPi c f` is the
product of the `S i` evaluated at the linear forms `linearSeries (μ i ρ)`. -/
lemma jetSeriesPi_eq_prod_of_entireTheta_lineTaylor (hf : f ∈ V.finitePart) {I R : Type*}
    [Fintype I] [Fintype R] {G : I → (R → ℂ) → ℂ} {S : I → MvPowerSeries R ℂ}
    {c : InfinitePlace E → ℂ} {μ : I → R → InfinitePlace E × n → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i)) (hS : ∀ i : I, IsLineTaylor (G i) (S i))
    (h_prod : ∀ z : InfinitePlace E × n → ℂ,
      entireTheta f (fun p ↦ c p.1 * z p) = ∏ i : I, G i (fun ρ ↦ μ i ρ ⬝ᵥ z)) :
    V.jetSeriesPi c f = ∏ i : I, (S i).subst fun ρ : R ↦ linearSeries (μ i ρ) := by
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  let line : MvPowerSeries (InfinitePlace E × n) ℂ →+* PowerSeries ℂ :=
    (rename fun _ ↦ ()).toRingHom.comp (rescale v)
  have h_line (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      line U = U.subst fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) := by
    simp [line, PowerSeries.X, subst_comp_subst_apply, rename_eq_subst, rescale_eq_subst,
      subst_smul, subst_X, hasSubst_of_constantCoeff_zero]
  have h_form (i : I) (ρ : R) : line (linearSeries (μ i ρ)) = (μ i ρ ⬝ᵥ v) • PowerSeries.X := by
    simp [line, linearSeries, rescale_eq_subst, ← coe_substAlgHom,
      hasSubst_of_constantCoeff_zero, smul_smul, ← sum_smul, dotProduct, PowerSeries.X]
  have h_factor (i : I) : line ((S i).subst fun ρ : R ↦ linearSeries (μ i ρ)) =
      (S i).subst fun ρ : R ↦ (μ i ρ ⬝ᵥ v) • (PowerSeries.X : PowerSeries ℂ) := by
    rw [h_line, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (by simp [linearSeries]))
      (hasSubst_of_constantCoeff_zero (by simp [PowerSeries.X]))]
    congr 1
    funext ρ
    rw [← h_line, h_form]
  have hG_line (i : I) : Differentiable ℂ fun t : ℂ ↦ G i (t • fun ρ ↦ μ i ρ ⬝ᵥ v) :=
    (hG i).comp (by fun_prop)
  calc line (V.jetSeriesPi c f)
    _ = taylorAtZero fun t : ℂ ↦ entireTheta f (fun p ↦ c p.1 * (t * v p)) := by
      simp [taylor_line_eq_subst_jetSeriesPi hf, h_line, linearSeries, PowerSeries.X]
    _ = taylorAtZero fun t : ℂ ↦ ∏ i, G i (t • fun ρ ↦ μ i ρ ⬝ᵥ v) := by
      congr 1
      ext t
      have h := h_prod (t • v)
      have h1 : (fun p : InfinitePlace E × n ↦ c p.1 * (t • v) p) = fun p ↦ c p.1 * (t * v p) :=
        rfl
      have h2 (i : I) : (fun ρ ↦ μ i ρ ⬝ᵥ (t • v)) = t • fun ρ ↦ μ i ρ ⬝ᵥ v := by
        funext ρ
        simp [dotProduct_smul]
      rw [h1] at h
      simp only [h2] at h
      exact h
    _ = ∏ i, taylorAtZero fun t : ℂ ↦ G i (t • fun ρ ↦ μ i ρ ⬝ᵥ v) :=
      taylorAtZero_finsetProd _ _ fun i _ ↦ hG_line i
    _ = line (∏ i, (S i).subst fun ρ : R ↦ linearSeries (μ i ρ)) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [h_factor, hS i]

end Space

end New

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## The embeddings of the host field `P.F` in the CM type -/

section HostEmbedding

variable (P : Parameters k)

/-- Two complex embeddings of `P.F = k(√-δ)` that agree on `k` and at `√-δ` are equal. -/
lemma ringHom_ext_F {ψ₁ ψ₂ : P.F →+* ℂ}
    (hk : ∀ a : k, ψ₁ (algebraMap k P.F a) = ψ₂ (algebraMap k P.F a))
    (hr : ψ₁ P.rF = ψ₂ P.rF) : ψ₁ = ψ₂ := by
  ext y
  have hy : y ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
  · rintro _ rfl; exact hr
  · exact hk
  · rintro _ _ _ _ ha hb; simp [map_add, ha, hb]
  · rintro _ _ _ _ ha hb; simp [map_mul, ha, hb]

/-- An embedding of `P.F` that restricts to the real place `ρ` of `k` and has `√-δ` in the upper
half plane sends `√-δ` to `i √(ρ δ)`. -/
lemma map_rF_eq_of_im_pos {ψ : P.F →+* ℂ} {ρ : InfinitePlace k}
    (hψ : ψ.comp (algebraMap k P.F) = ρ.embedding) (hpos : 0 < (ψ P.rF).im) :
    ψ P.rF = Complex.I * (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ) := by
  have hconj := P.conj_map_rF_eq_neg ψ
  have hre : (ψ P.rF).re = 0 := by
    have h1 := congrArg Complex.re hconj.1
    simp only [Complex.conj_re, Complex.neg_re] at h1
    linarith
  have hsq : (ψ P.rF) ^ 2 = -ρ.embedding (P.δ : k) := by
    rw [← map_pow, P.rF_sq, map_neg]
    exact congrArg Neg.neg (RingHom.congr_fun hψ (P.δ : k))
  have him_sq : (ψ P.rF).im ^ 2 = (ρ.embedding (P.δ : k)).re := by
    have h1 := congrArg Complex.re hsq
    rw [sq, Complex.mul_re, hre, Complex.neg_re] at h1
    nlinarith
  have him_eq : (ψ P.rF).im = Real.sqrt (ρ.embedding (P.δ : k)).re := by
    rw [← him_sq, Real.sqrt_sq hpos.le]
  apply Complex.ext
  · simp [hre]
  · simp [him_eq]

lemma exists_hostEmb (ρ : InfinitePlace k) :
    ∃ φ : P.F →+* ℂ, φ.comp (algebraMap k P.F) = ρ.embedding ∧
      φ P.rF = Complex.I * (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ) := by
  let : Algebra k ℂ := ρ.embedding.toRatAlgHom.toAlgebra
  have : IsScalarTower ℚ k ℂ := .of_algebraMap_eq' ρ.embedding.toRatAlgHom.comp_algebraMap.symm
  let φ : P.F →ₐ[k] ℂ := IsAlgClosed.lift
  have hφ_k : φ.toRingHom.comp (algebraMap k P.F) = ρ.embedding := by
    ext a; exact φ.commutes a
  rcases lt_or_gt_of_ne (P.conj_map_rF_eq_neg φ.toRingHom).2 with h | h
  · have hc : ((starRingEnd ℂ).comp φ.toRingHom).comp (algebraMap k P.F) = ρ.embedding := by
      ext a
      change starRingEnd ℂ (φ (algebraMap k P.F a)) = ρ.embedding a
      rw [φ.commutes]
      exact RingHom.congr_fun
        (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ρ.embedding)) a
    refine ⟨(starRingEnd ℂ).comp φ.toRingHom, hc, P.map_rF_eq_of_im_pos hc ?_⟩
    change 0 < (starRingEnd ℂ (φ.toRingHom P.rF)).im
    rw [Complex.conj_im]
    linarith
  · exact ⟨φ.toRingHom, hφ_k, P.map_rF_eq_of_im_pos hφ_k h⟩

/-- The embedding of the host field `P.F = k(√-δ)` in `ℂ` that restricts to the real place `ρ` of
`k` and sends `√-δ` to the upper half plane. These embeddings are the CM type of `P.F` under the
CM types of all the fields `P.E s`; see `phi_algebraMap_F`. -/
def hostEmb (ρ : InfinitePlace k) : P.F →+* ℂ := (P.exists_hostEmb ρ).choose

lemma hostEmb_comp (ρ : InfinitePlace k) : (P.hostEmb ρ).comp (algebraMap k P.F) = ρ.embedding :=
  (P.exists_hostEmb ρ).choose_spec.1

lemma hostEmb_algebraMap (ρ : InfinitePlace k) (a : k) :
    P.hostEmb ρ (algebraMap k P.F a) = ρ.embedding a :=
  RingHom.congr_fun (P.hostEmb_comp ρ) a

lemma hostEmb_rF (ρ : InfinitePlace k) :
    P.hostEmb ρ P.rF = Complex.I * (Real.sqrt (ρ.embedding (P.δ : k)).re : ℂ) :=
  (P.exists_hostEmb ρ).choose_spec.2

/-- The embedding `Φ τ` of `P.E s` restricts on `P.F` to the embedding of the row of `τ`. -/
lemma phi_algebraMap_F (s : ℕ) (τ : P.Φ s) (x : P.F) :
    Φ τ (algebraMap P.F (P.E s) x) = P.hostEmb (P.placeRow s τ) x := by
  have h : (Φ τ).comp (algebraMap P.F (P.E s)) = P.hostEmb (P.placeRow s τ) := by
    refine P.ringHom_ext_F (fun a ↦ ?_) ?_
    · rw [P.hostEmb_algebraMap]
      have h1 := RingHom.congr_fun (P.placeRow_embedding s τ) a
      simpa [IsScalarTower.algebraMap_apply k P.F (P.E s)] using h1.symm
    · change Φ τ (P.rE s) = _
      rw [P.phi_rE s τ, P.hostEmb_rF]
  exact RingHom.congr_fun h x

end HostEmbedding

/-! ## The lattice of the host field in Fock's coordinates -/

section HostImage

open Complex Finset Space WeilData

variable (P : Parameters k)

/-- The scale `√(2π / √(ρ δ))` of Fock's coordinates at the real place `ρ` of `k`: the real image
of `γ` at a place `τ` of `P.E s` in the row `ρ` is `hostScale ρ * Φ τ γ` (`realImage_eq`). -/
def hostScale (ρ : InfinitePlace k) : ℂ :=
  (Real.sqrt (2 * Real.pi * (Real.sqrt (ρ.embedding (P.δ : k)).re)⁻¹) : ℂ)

/-- The image of `x : P.F` in Fock's coordinates on `ℂ ^ InfinitePlace k`. -/
def hostImage (x : P.F) (ρ : InfinitePlace k) : ℂ := P.hostScale ρ * P.hostEmb ρ x

/-- Multiplication of the coordinate at `ρ` by `conj (φ_ρ β)`, for `β = (1 + √-δ) / 2`. -/
def hostTwist : (InfinitePlace k → ℂ) →L[ℂ] (InfinitePlace k → ℂ) :=
  ContinuousLinearMap.pi fun ρ ↦
    conj (P.hostEmb ρ (P.betaF : P.F)) • ContinuousLinearMap.proj ρ

lemma hostTwist_apply (u : InfinitePlace k → ℂ) (ρ : InfinitePlace k) :
    P.hostTwist u ρ = conj (P.hostEmb ρ (P.betaF : P.F)) * u ρ := rfl

lemma hostImage_add (x y : P.F) : P.hostImage (x + y) = P.hostImage x + P.hostImage y := by
  funext ρ
  simp [hostImage, mul_add]

lemma hostImage_neg (x : P.F) : P.hostImage (-x) = -P.hostImage x := by
  funext ρ
  simp [hostImage]

lemma hostImage_zero : P.hostImage 0 = 0 := by
  funext ρ
  simp [hostImage]

variable {P} {s : ℕ} {n : Type}

lemma realImage_eq (γ : n → P.E s) (x : InfinitePlace (P.E s) × n) :
    realImage γ x = P.hostScale (P.placeRow s x.1) * Φ x.1 (γ x.2) := by
  have h_im : (Φ x.1 (WeilData.j : P.E s)).im =
      (Real.sqrt ((P.placeRow s x.1).embedding (P.δ : k)).re)⁻¹ := by
    rw [P.phi_weilData_j, Complex.div_ofReal_im, Complex.I_im, one_div]
  simp only [realImage_apply, val_scaleIdele_fst, h_im, hostScale]
  rw [div_eq_mul_inv, inv_inv, mul_comm]

lemma phi_traceOne (τ : P.Φ s) :
    Φ τ (WeilData.traceOne : P.E s) = P.hostEmb (P.placeRow s τ) (P.betaF : P.F) := by
  rw [P.traceOne_eq_betaFInE]
  exact P.phi_algebraMap_F s τ _

/-- The sum of `Φ τ z` over the places `τ` of `P.E s` in the row `ρ` is the image of the trace of
`z` to `P.F`. -/
lemma sum_phi_row (ρ : InfinitePlace k) (z : P.E s) :
    ∑ τ : P.Φ s, (if P.placeRow s τ = ρ then Φ τ z else 0) =
      P.hostEmb ρ (Algebra.trace P.F (P.E s) z) := by
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : P.Φ s, P.placeRow s v₀ = ρ :=
    InfinitePlace.comap_surjective (K := P.E s) ρ
  rw [← P.phi_algebraMap_F s v₀, emb_trace_F_eq_sum_placeRow, Finset.sum_filter]

end HostImage

end New.Parameters

/-! ## Integral power series in formal coordinates of several variables, taken at linear forms

`Y ρ` are power series without constant term in the variables indexed by `R` (formal coordinates at
the origin of a formal group of dimension `|R|`). A form is a matrix `ν : R → X → ℂ_[p]`, read as
the linear map `ℂ_[p] ^ X → ℂ_[p] ^ R`; `atForm S ν` is the series `S (ν z)`. For a family of forms
`μ j`, `formRing Y hY μ` is the ring of the series `G (Y (μ j z))` with `G` integral. This is the
analogue in several variables of `New.CMLattice.multiSeriesRing`. -/

namespace New

open MvPowerSeries

section FormRing

variable {p : ℕ} [Fact p.Prime] {R J X : Type} [Fintype R] [Fintype J] [Fintype X]

/-- The series `S (ν z)`: the linear forms `∑ x, ν ρ x * z x` substituted for the variables of
`S`. -/
def atForm (S : MvPowerSeries R ℂ_[p]) (ν : R → X → ℂ_[p]) : MvPowerSeries X ℂ_[p] :=
  S.subst fun ρ : R ↦ linearSeries (ν ρ)

lemma hasSubst_forms (ν : R → X → ℂ_[p]) : HasSubst fun ρ : R ↦ linearSeries (ν ρ) :=
  hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries (ν ρ)

lemma atForm_mul (S S' : MvPowerSeries R ℂ_[p]) (ν : R → X → ℂ_[p]) :
    atForm (S * S') ν = atForm S ν * atForm S' ν := by
  simp only [atForm, ← coe_substAlgHom (hasSubst_forms ν), map_mul]

lemma atForm_pow (S : MvPowerSeries R ℂ_[p]) (ν : R → X → ℂ_[p]) (m : ℕ) :
    atForm (S ^ m) ν = atForm S ν ^ m := by
  simp only [atForm, ← coe_substAlgHom (hasSubst_forms ν), map_pow]

lemma atForm_one (ν : R → X → ℂ_[p]) : atForm (1 : MvPowerSeries R ℂ_[p]) ν = 1 := by
  simp only [atForm, ← coe_substAlgHom (hasSubst_forms ν), map_one]

/-- Scaling the variables of `S (ν z)` scales the columns of the form. -/
lemma rescale_atForm (a : X → ℂ_[p]) (S : MvPowerSeries R ℂ_[p]) (ν : R → X → ℂ_[p]) :
    rescale a (atForm S ν) = atForm S fun ρ ↦ a * ν ρ := by
  have ha : HasSubst (a • (MvPowerSeries.X : X → MvPowerSeries X ℂ_[p])) := .smul_X a
  have h_linear (ρ : R) : (linearSeries (ν ρ)).subst (a • MvPowerSeries.X) =
      linearSeries (a * ν ρ) := by
    simp only [linearSeries, ← coe_substAlgHom ha, map_sum, map_smul, substAlgHom_X,
      Pi.smul_apply', Pi.mul_apply, smul_smul, mul_comm]
  rw [rescale_eq_subst, atForm, subst_comp_subst_apply (hasSubst_forms ν) ha]
  simp only [h_linear, atForm]

/-- A series at a form, taken at a second linear substitution `z = A z'`, is the series at the
composed form. -/
lemma atForm_atForm {X' : Type} [Fintype X'] (S : MvPowerSeries R ℂ_[p]) (ν : R → X → ℂ_[p])
    (A : X → X' → ℂ_[p]) :
    (atForm S ν).subst (fun x : X ↦ linearSeries (A x)) =
      atForm S fun ρ x' ↦ ∑ x : X, ν ρ x * A x x' := by
  have h_linear (ρ : R) : (linearSeries (ν ρ)).subst (fun x : X ↦ linearSeries (A x)) =
      linearSeries fun x' ↦ ∑ x : X, ν ρ x * A x x' := by
    have h1 : (linearSeries (ν ρ)).subst (fun x : X ↦ linearSeries (A x)) =
        ∑ x : X, ν ρ x • linearSeries (A x) := by
      rw [linearSeries, ← coe_substAlgHom (hasSubst_forms A), map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, substAlgHom_X]
    rw [h1]
    simp only [linearSeries, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [atForm, subst_comp_subst_apply (hasSubst_forms ν) (hasSubst_forms A)]
  simp only [h_linear, atForm]

/-- A complex series at complex linear forms, read in `ℂ_[p]`, is the series read in `ℂ_[p]` at
the forms read in `ℂ_[p]`. -/
lemma map_subst_linearSeries (φ : ℂ →+* ℂ_[p]) (S : MvPowerSeries R ℂ) (ν : R → X → ℂ) :
    (S.subst fun ρ : R ↦ linearSeries (ν ρ)).map φ = atForm (S.map φ) fun ρ x ↦ φ (ν ρ x) := by
  have h : HasSubst fun ρ : R ↦ linearSeries (ν ρ) :=
    hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries (ν ρ)
  rw [MvPowerSeries.map_subst h, atForm]
  congr 1
  funext ρ
  simp [linearSeries, smul_eq_C_mul]

/-- Renaming the variables `τ` of a series at a form to `(τ, c)` extends the form by zero. -/
lemma rename_atForm {n : Type} [Fintype n] [DecidableEq n] (c : n) (S : MvPowerSeries R ℂ_[p])
    (ν : R → X → ℂ_[p]) :
    rename (fun τ : X ↦ (τ, c)) (atForm S ν) =
      atForm S fun ρ (x : X × n) ↦ if x.2 = c then ν ρ x.1 else 0 := by
  have hX : HasSubst (MvPowerSeries.X ∘ fun τ : X ↦ (τ, c) : X → MvPowerSeries (X × n) ℂ_[p]) :=
    .X_comp _
  rw [rename_eq_subst, atForm, subst_comp_subst_apply (hasSubst_forms ν) hX, atForm]
  congr 1
  funext ρ
  rw [linearSeries, ← coe_substAlgHom hX, map_sum, linearSeries, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul, substAlgHom_X, Function.comp_apply]
  simp [ite_smul]

/-- A series with all variables scaled by `c`, at a form, is the series at the form scaled by
`c`. -/
lemma atForm_rescale (c : ℂ_[p]) (S : MvPowerSeries R ℂ_[p]) (ν : R → X → ℂ_[p]) :
    atForm (rescale (fun _ : R ↦ c) S) ν = atForm S fun ρ x ↦ c * ν ρ x := by
  rw [atForm, rescale_eq_subst, subst_comp_subst_apply (.smul_X _) (hasSubst_forms ν), atForm]
  congr 1
  funext ρ
  rw [Pi.smul_apply', subst_smul (hasSubst_forms ν), subst_X (hasSubst_forms ν)]
  simp [linearSeries, Finset.smul_sum, smul_smul]

variable (Y : R → MvPowerSeries R ℂ_[p]) (hY : ∀ ρ : R, constantCoeff (Y ρ) = 0)

include hY in
lemma constantCoeff_atForm_coord (ν : R → X → ℂ_[p]) (ρ : R) :
    constantCoeff (atForm (Y ρ) ν) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_forms ν) (fun ρ' ↦ constantCoeff_linearSeries (ν ρ'))
    (hY ρ)

include hY in
lemma hasSubst_coord : HasSubst Y := hasSubst_of_constantCoeff_zero hY

include hY in
lemma hasSubst_formGens (μ : J → R → X → ℂ_[p]) :
    HasSubst fun x : J × R ↦ atForm (Y x.2) (μ x.1) :=
  hasSubst_of_constantCoeff_zero fun x ↦ constantCoeff_atForm_coord Y hY (μ x.1) x.2

/-- The ring `𝒪[[Y_ρ (μ_j z)]]` of integral power series in the coordinates at the forms `μ j`. -/
def formRing (μ : J → R → X → ℂ_[p]) : Subring (MvPowerSeries X ℂ_[p]) :=
  ((substAlgHom (hasSubst_formGens Y hY μ)).toRingHom.comp (seriesToCp (p := p))).range

variable {Y hY} {μ : J → R → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}

lemma mem_formRing_iff : H ∈ formRing Y hY μ ↔ ∃ G : MvPowerSeries (J × R) (valRingCp p),
    (seriesToCp G).subst (fun x : J × R ↦ atForm (Y x.2) (μ x.1)) = H := by
  simp only [formRing, RingHom.mem_range, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_substAlgHom]

lemma C_mem_formRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) : MvPowerSeries.C c ∈ formRing Y hY μ :=
  mem_formRing_iff.2 ⟨MvPowerSeries.C ⟨c, hc⟩, by
    rw [map_C, subst_C, Subring.subtype_apply]⟩

lemma smul_mem_formRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (hH : H ∈ formRing Y hY μ) :
    c • H ∈ formRing Y hY μ := by
  rw [smul_eq_C_mul]
  exact mul_mem (C_mem_formRing hc) hH

variable (Y hY μ) in
include hY in
/-- Substituting the coordinates at the forms into a series does not change its constant term. -/
lemma constantCoeff_subst_formGens (G : MvPowerSeries (J × R) ℂ_[p]) :
    constantCoeff (G.subst fun x : J × R ↦ atForm (Y x.2) (μ x.1)) = constantCoeff G := by
  have hy := hasSubst_formGens Y hY μ
  have h_sub : constantCoeff ((G - .C (constantCoeff G)).subst
      fun x : J × R ↦ atForm (Y x.2) (μ x.1)) = 0 :=
    constantCoeff_subst_eq_zero hy
      (fun x ↦ constantCoeff_atForm_coord Y hY (μ x.1) x.2) (by simp)
  rwa [subst_sub hy, subst_C, map_sub, constantCoeff_C, sub_eq_zero] at h_sub

/-- An element of the ring whose constant term has norm one is a unit of the ring. -/
lemma exists_mul_eq_one_of_mem_formRing (hH : H ∈ formRing Y hY μ)
    (h_unit : ‖constantCoeff H‖ = 1) : ∃ K ∈ formRing Y hY μ, H * K = 1 := by
  obtain ⟨G, rfl⟩ := mem_formRing_iff.1 hH
  rw [constantCoeff_subst_formGens Y hY, constantCoeff_map] at h_unit
  obtain ⟨G', hG'⟩ := (isUnit_iff_constantCoeff.2
    (isUnit_integer_iff_norm_eq_one.2 h_unit) : IsUnit G).exists_right_inv
  refine ⟨_, mem_formRing_iff.2 ⟨G', rfl⟩, ?_⟩
  rw [← coe_substAlgHom (hasSubst_formGens Y hY μ), ← map_mul, ← map_mul, hG', map_one,
    map_one]

/-- The coordinates at a form of the family lie in the ring. -/
lemma atForm_coord_mem_formRing (j : J) (ρ : R) : atForm (Y ρ) (μ j) ∈ formRing Y hY μ :=
  mem_formRing_iff.2 ⟨MvPowerSeries.X (j, ρ), by
    rw [map_X, subst_X (hasSubst_formGens Y hY μ)]⟩

/-- An integral series in the coordinates, taken at one form of the family, lies in the ring. -/
lemma atForm_subst_mem_formRing (G : MvPowerSeries R (valRingCp p)) (j : J) :
    atForm ((seriesToCp G).subst Y) (μ j) ∈ formRing Y hY μ := by
  refine mem_formRing_iff.2 ⟨rename (fun ρ : R ↦ (j, ρ)) G, ?_⟩
  have h_map : seriesToCp (rename (fun ρ : R ↦ (j, ρ)) G) =
      rename (fun ρ : R ↦ (j, ρ)) (seriesToCp G) := by
    ext d
    simp [coeff_rename]
  rw [h_map, rename_eq_subst, subst_comp_subst_apply (.X_comp _) (hasSubst_formGens Y hY μ),
    atForm, subst_comp_subst_apply (hasSubst_coord Y hY) (hasSubst_forms (μ j))]
  congr 1
  funext ρ
  rw [Function.comp_apply, subst_X (hasSubst_formGens Y hY μ), atForm]

/-- The ring of a family of forms contains the ring of a second family if it contains the
coordinates at the forms of the second family. -/
lemma formRing_le_of_forall_mem {J' : Type} [Fintype J'] {μ' : J' → R → X → ℂ_[p]}
    (h_gen : ∀ (j : J') (ρ : R), atForm (Y ρ) (μ' j) ∈ formRing Y hY μ) :
    formRing Y hY μ' ≤ formRing Y hY μ := by
  intro H hH
  obtain ⟨G, rfl⟩ := mem_formRing_iff.1 hH
  choose B hB using fun x : J' × R ↦ mem_formRing_iff.1 (h_gen x.1 x.2)
  have hB0 (x : J' × R) : MvPowerSeries.constantCoeff (B x) = 0 := by
    apply Subtype.ext
    have h1 := congrArg MvPowerSeries.constantCoeff (hB x)
    rw [constantCoeff_subst_formGens Y hY, constantCoeff_atForm_coord Y hY,
      MvPowerSeries.constantCoeff_map] at h1
    exact h1
  have hB_subst : MvPowerSeries.HasSubst B := hasSubst_of_constantCoeff_zero hB0
  refine mem_formRing_iff.2 ⟨G.subst B, ?_⟩
  have h_map : seriesToCp (G.subst B) = (seriesToCp G).subst (fun x ↦ seriesToCp (B x)) :=
    MvPowerSeries.map_subst hB_subst G
  rw [h_map, MvPowerSeries.subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun x ↦ by simp [seriesToCp, hB0 x])
    (hasSubst_formGens Y hY μ)]
  congr 1
  funext x
  exact hB x

/-- Scaling the variables of an element of the ring gives an element of the ring of the scaled
forms. -/
lemma rescale_mem_formRing (a : X → ℂ_[p]) (hH : H ∈ formRing Y hY μ) :
    rescale a H ∈ formRing Y hY (fun j ρ ↦ a * μ j ρ) := by
  obtain ⟨G, rfl⟩ := mem_formRing_iff.1 hH
  refine mem_formRing_iff.2 ⟨G, ?_⟩
  rw [rescale_eq_subst, subst_comp_subst_apply (hasSubst_formGens Y hY μ) (.smul_X _)]
  simp only [← rescale_eq_subst, rescale_atForm]

omit [Fintype R] in
/-- Scaling all variables by `0` leaves the constant term. -/
lemma rescale_zero_eq_C (f : MvPowerSeries X ℂ_[p]) :
    rescale (0 : X → ℂ_[p]) f = MvPowerSeries.C (constantCoeff f) := by
  classical
  ext d
  rw [coeff_rescale, coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
    obtain ⟨x, hx⟩ : ∃ x : X, d x ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hx) (by simp [hx]), zero_mul]

/-- The coordinates at the zero form vanish. -/
lemma atForm_coord_zero_mem (ρ : R) :
    atForm (Y ρ) (0 : R → X → ℂ_[p]) ∈ formRing Y hY μ := by
  have h : atForm (Y ρ) (0 : R → X → ℂ_[p]) = 0 := by
    have h1 := rescale_atForm (0 : X → ℂ_[p]) (Y ρ) (0 : R → X → ℂ_[p])
    have h2 : (fun ρ' : R ↦ (0 : X → ℂ_[p]) * (0 : R → X → ℂ_[p]) ρ') = 0 := by
      funext ρ'
      simp
    rw [h2, rescale_zero_eq_C, constantCoeff_atForm_coord Y hY, map_zero] at h1
    exact h1.symm
  rw [h]
  exact zero_mem _

/-- If the group law is integral in the coordinates `Y`, the coordinates at a sum of two forms lie
in every ring that contains the coordinates at the two forms. -/
lemma atForm_coord_add_mem
    (hadd : ∀ ρ : R, ∃ G : MvPowerSeries (Fin 2 × R) (valRingCp p),
      (Y ρ).subst (fun ρ' : R ↦
        (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') : MvPowerSeries (Fin 2 × R) ℂ_[p])) =
        (seriesToCp G).subst fun x : Fin 2 × R ↦ rename (fun ρ' : R ↦ (x.1, ρ')) (Y x.2))
    {ν₁ ν₂ : R → X → ℂ_[p]} (h₁ : ∀ ρ : R, atForm (Y ρ) ν₁ ∈ formRing Y hY μ)
    (h₂ : ∀ ρ : R, atForm (Y ρ) ν₂ ∈ formRing Y hY μ) (ρ : R) :
    atForm (Y ρ) (ν₁ + ν₂) ∈ formRing Y hY μ := by
  obtain ⟨G, hG⟩ := hadd ρ
  let ν : Fin 2 → R → X → ℂ_[p] := ![ν₁, ν₂]
  let L : Fin 2 × R → MvPowerSeries X ℂ_[p] := fun x ↦ linearSeries (ν x.1 x.2)
  have hL : HasSubst L := hasSubst_of_constantCoeff_zero fun x ↦ constantCoeff_linearSeries _
  have hsum : HasSubst (fun ρ' : R ↦
      (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') : MvPowerSeries (Fin 2 × R) ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun ρ' ↦ by simp
  have h_lhs : ((Y ρ).subst (fun ρ' : R ↦
      (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
        MvPowerSeries (Fin 2 × R) ℂ_[p]))).subst L = atForm (Y ρ) (ν₁ + ν₂) := by
    rw [subst_comp_subst_apply hsum hL, atForm]
    congr 1
    funext ρ'
    rw [subst_add hL, subst_X hL, subst_X hL]
    simp [L, ν, linearSeries, add_smul, Finset.sum_add_distrib]
  have h_ren : HasSubst fun x : Fin 2 × R ↦ rename (fun ρ' : R ↦ (x.1, ρ')) (Y x.2) :=
    hasSubst_of_constantCoeff_zero fun x ↦ by rw [constantCoeff_rename, hY]
  have h_rhs : ((seriesToCp G).subst
      fun x : Fin 2 × R ↦ rename (fun ρ' : R ↦ (x.1, ρ')) (Y x.2)).subst L =
      (seriesToCp G).subst fun x : Fin 2 × R ↦ atForm (Y x.2) (ν x.1) := by
    rw [subst_comp_subst_apply h_ren hL]
    congr 1
    funext x
    rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) hL, atForm]
    congr 1
    funext ρ'
    rw [Function.comp_apply, subst_X hL]
  have h_pair : atForm (Y ρ) (ν₁ + ν₂) ∈ formRing Y hY ν := by
    rw [← h_lhs, hG, h_rhs]
    exact mem_formRing_iff.2 ⟨G, rfl⟩
  refine formRing_le_of_forall_mem (μ' := ν) (fun j ρ' ↦ ?_) h_pair
  fin_cases j
  · exact h₁ ρ'
  · exact h₂ ρ'

/-- If the coordinates of `a z` (the coordinate at `ρ` scaled by `a ρ`) are integral series in the
coordinates of `z`, then the coordinates at a form with rows scaled by `a` lie in every ring that
contains the coordinates at the form. -/
lemma atForm_coord_scale_mem (a : R → ℂ_[p])
    (ha : ∀ ρ : R, ∃ G : MvPowerSeries R (valRingCp p),
      (Y ρ).subst (fun ρ' : R ↦
        (MvPowerSeries.C (a ρ') * MvPowerSeries.X ρ' : MvPowerSeries R ℂ_[p])) =
        (seriesToCp G).subst Y)
    {ν : R → X → ℂ_[p]} (h : ∀ ρ : R, atForm (Y ρ) ν ∈ formRing Y hY μ) (ρ : R) :
    atForm (Y ρ) (fun ρ' x ↦ a ρ' * ν ρ' x) ∈ formRing Y hY μ := by
  obtain ⟨G, hG⟩ := ha ρ
  have hs : HasSubst (fun ρ' : R ↦
      (MvPowerSeries.C (a ρ') * MvPowerSeries.X ρ' : MvPowerSeries R ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun ρ' ↦ by simp
  have h_lhs : ((Y ρ).subst (fun ρ' : R ↦
      (MvPowerSeries.C (a ρ') * MvPowerSeries.X ρ' : MvPowerSeries R ℂ_[p]))).subst
        (fun ρ' : R ↦ linearSeries (ν ρ')) = atForm (Y ρ) (fun ρ' x ↦ a ρ' * ν ρ' x) := by
    rw [subst_comp_subst_apply hs (hasSubst_forms ν), atForm]
    congr 1
    funext ρ'
    rw [← smul_eq_C_mul, subst_smul (hasSubst_forms ν), subst_X (hasSubst_forms ν)]
    simp [linearSeries, Finset.smul_sum, smul_smul]
  have h_mem : atForm (Y ρ) (fun ρ' x ↦ a ρ' * ν ρ' x) ∈ formRing Y hY (fun _ : Unit ↦ ν) := by
    rw [← h_lhs, hG]
    exact atForm_subst_mem_formRing (μ := fun _ : Unit ↦ ν) G ()
  exact formRing_le_of_forall_mem (μ' := fun _ : Unit ↦ ν) (fun _ ρ' ↦ h ρ') h_mem

/-- The coordinates at a finite sum of forms lie in every ring that contains the coordinates at
the summands, if the group law is integral. -/
lemma atForm_coord_sum_mem
    (hadd : ∀ ρ : R, ∃ G : MvPowerSeries (Fin 2 × R) (valRingCp p),
      (Y ρ).subst (fun ρ' : R ↦
        (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') : MvPowerSeries (Fin 2 × R) ℂ_[p])) =
        (seriesToCp G).subst fun x : Fin 2 × R ↦ rename (fun ρ' : R ↦ (x.1, ρ')) (Y x.2))
    {ι : Type} (t : Finset ι) (ν : ι → R → X → ℂ_[p])
    (h : ∀ i ∈ t, ∀ ρ : R, atForm (Y ρ) (ν i) ∈ formRing Y hY μ) (ρ : R) :
    atForm (Y ρ) (∑ i ∈ t, ν i) ∈ formRing Y hY μ := by
  classical
  induction t using Finset.induction_on generalizing ρ with
  | empty => simpa using atForm_coord_zero_mem (Y := Y) (hY := hY) (μ := μ) ρ
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact atForm_coord_add_mem hadd (h i (Finset.mem_insert_self i t))
      (fun ρ' ↦ ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) ρ') ρ

end FormRing

end New

/-- **The frame of the host field** `P.F = k(√-δ)`: a scale profile `σ` of Fock's coordinates on
`ℂ ^ InfinitePlace k`, a power series `U` with `U 0 ≠ 0` (a formal generator, at the origin, of the
line bundle of the theta functions of the host, read in the coordinates `σ z`), and formal
coordinates `Y ρ` at the origin. Nothing here depends on a stage `s` of the tower, on a hermitian
space or on a prime. `U` is not required to be the Taylor series of a global theta function: in
dimension `> 1` a global section normalised at the origin need not be integral at every prime of
good reduction, a formal generator can be. At `k = ℚ` the Taylor series of the function `θ` of the
CM curve, with `σ = areaScale / cmPeriod` and `Y = translatedY`, is such a frame. -/
structure ERH.HostTheta {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) where
  /-- The scale profile: the series below are in the coordinates `σ z`. -/
  σ : InfinitePlace k → ℂ
  σ_ne : ∀ ρ : InfinitePlace k, σ ρ ≠ 0
  /-- The frame: a power series with nonzero constant term. -/
  U : MvPowerSeries (InfinitePlace k) ℂ
  constantCoeff_U : MvPowerSeries.constantCoeff U ≠ 0
  /-- The formal coordinates at the origin. -/
  Y : InfinitePlace k → MvPowerSeries (InfinitePlace k) ℂ
  constantCoeff_Y : ∀ ρ : InfinitePlace k, MvPowerSeries.constantCoeff (Y ρ) = 0

/-- **A theta function of the host field** for the lattice `b₀ 𝓞 P.F`, in Fock's coordinates on
`ℂ ^ InfinitePlace k`: an entire function `Θ` with `Θ 0 = 1` that the normalised translations by
the points of `b₀ 𝓞 P.F` fix (canonical multiplier of `β = (1 + √-δ) / 2`). For `b₀ = 1` this is a
global theta function normalised at the origin; in general it may be a translate of one by a point
of order `b₀`, divided by its value at the origin. -/
structure ERH.HostSection {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (b₀ : ℕ) where
  /-- The theta function, in Fock's coordinates. -/
  Θ : (InfinitePlace k → ℂ) → ℂ
  differentiable : Differentiable ℂ Θ
  apply_zero : Θ 0 = 1
  normalizedShift_eq : ∀ x : 𝓞 P.F,
    New.ThetaTori.normalizedShift (New.fockForm (InfinitePlace k)) P.hostTwist
      (P.hostImage ((b₀ : P.F) * (x : P.F))) Θ = Θ

open New in
/-- The translates of the section `S`, at the isogenies of degree prime to `p`, are powers of the
frame `T.U` times integral power series in the coordinates: for an integer `δ` of `P.F` with
`δ δ̄ = N` prime to `p` and a point `y` with `δ y` integral, the Taylor series of the translate of
`S.Θ` by `y`, taken at `δ̄ σ z`, is `U ^ N` times an integral power series in `Y`. -/
def ERH.HostTheta.HasShiftAt {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (T : ERH.HostTheta P) (p : ℕ)
    [Fact p.Prime] [New.PadicPlace p] {b₀ : ℕ} (S : ERH.HostSection P b₀) : Prop :=
  ∀ (δ : 𝓞 P.F) (N : ℕ), δ * star δ = (N : 𝓞 P.F) → p.Coprime N →
    ∀ y : P.F, (∃ c : 𝓞 P.F, (c : P.F) = (δ : P.F) * y) →
    ∃ S' : MvPowerSeries (InfinitePlace k) ℂ,
      New.IsLineTaylor (fun u ↦ (New.fockForm (InfinitePlace k)).thetaShift (P.hostImage y) S.Θ
        fun ρ ↦ P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) * (T.σ ρ * u ρ)) S' ∧
      ∃ H : MvPowerSeries (InfinitePlace k) (New.valRingCp p),
        S'.map ιₚ = (T.U.map ιₚ) ^ N *
          (New.seriesToCp H).subst fun ρ ↦ (T.Y ρ).map ιₚ

open New in
/-- **Integrality of the frame of the host field at a `p`-adic place.** Statements about the field
`P.F` alone:
* `unit`: the constant term of the frame is a `p`-adic unit;
* `frame`: for `K` prime to `p`, the frame at `K z` is its `K²`-th power times an integral power
  series in the coordinates `Y` (the line bundle is symmetric);
* `add`: the coordinates of `z₁ + z₂` are integral power series in the coordinates of `z₁` and of
  `z₂` (the formal group law is integral);
* `smul`: the coordinates of `(c / N) z`, `c` an integer of `P.F` and `N` prime to `p`, are
  integral power series in the coordinates of `z`;
* `exists_section`: for some `b₀` prime to `p` there is a theta function for `b₀ 𝓞 P.F`,
  normalised at the origin, whose translates at isogenies of degree prime to `p` are powers of the
  frame times integral series (`ERH.HostTheta.HasShiftAt`). The section may depend on `p`. -/
structure ERH.HostTheta.IsIntegralAt {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (T : ERH.HostTheta P) (p : ℕ)
    [Fact p.Prime] [New.PadicPlace p] : Prop where
  unit : ‖ιₚ (MvPowerSeries.constantCoeff T.U)‖ = 1
  frame : ∀ K : ℕ, p.Coprime K → ∃ H : MvPowerSeries (InfinitePlace k) (New.valRingCp p),
    MvPowerSeries.rescale (fun _ : InfinitePlace k ↦ (K : ℂ_[p])) (T.U.map ιₚ) =
      (T.U.map ιₚ) ^ (K * K) * (New.seriesToCp H).subst fun ρ ↦ (T.Y ρ).map ιₚ
  add : ∀ ρ : InfinitePlace k, ∃ G : MvPowerSeries (Fin 2 × InfinitePlace k) (New.valRingCp p),
    ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
      (MvPowerSeries.X (0, ρ') + MvPowerSeries.X (1, ρ') :
        MvPowerSeries (Fin 2 × InfinitePlace k) ℂ_[p])) =
      (New.seriesToCp G).subst fun x : Fin 2 × InfinitePlace k ↦
        MvPowerSeries.rename (fun ρ' : InfinitePlace k ↦ (x.1, ρ')) ((T.Y x.2).map ιₚ)
  smul : ∀ (c : 𝓞 P.F) (N : ℕ), p.Coprime N → ∀ ρ : InfinitePlace k,
    ∃ G : MvPowerSeries (InfinitePlace k) (New.valRingCp p),
      ((T.Y ρ).map ιₚ).subst (fun ρ' : InfinitePlace k ↦
        (MvPowerSeries.C (ιₚ (P.hostEmb ρ' (c : P.F)) / (N : ℂ_[p])) * MvPowerSeries.X ρ' :
          MvPowerSeries (InfinitePlace k) ℂ_[p])) =
        (New.seriesToCp G).subst fun ρ' ↦ (T.Y ρ').map ιₚ
  exists_section : ∃ (b₀ : ℕ) (S : ERH.HostSection P b₀), p.Coprime b₀ ∧ T.HasShiftAt p S

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-! ## The degree of `P.E s` over the host field and powers of the root of unity -/

section TowerDegree

variable (P : Parameters k) (s : ℕ)

/-- The places of `P.E s` are as many as the real places of `k` times the degree `[P.E s : P.F]`. -/
lemma card_Phi_eq :
    Fintype.card (P.Φ s) = Fintype.card (InfinitePlace k) * Module.finrank P.F (P.E s) := by
  have h1 : Module.finrank ℚ (P.E s) = 2 * Fintype.card (P.Φ s) := by
    simp [finrank_eq_two_mul_card_infinitePlace, Core.numInfPlaces]
  have h2 : Module.finrank ℚ k = Fintype.card (InfinitePlace k) := by
    rw [← InfinitePlace.sum_mult_eq]
    simp [InfinitePlace.mult, IsTotallyReal.isReal]
  have h3 : Module.finrank ℚ (P.E s) =
      Module.finrank ℚ k * Module.finrank k P.F * Module.finrank P.F (P.E s) := by
    rw [Module.finrank_mul_finrank ℚ k P.F, Module.finrank_mul_finrank ℚ P.F (P.E s)]
  rw [h1, h2, P.finrank_k_F] at h3
  nlinarith

/-- A bijection between the places of `P.E s` and the pairs of a real place of `k` and an index
below the degree `[P.E s : P.F]`; it only serves to index the coordinates. -/
def towerIndex : P.Φ s ≃ InfinitePlace k × Fin (Module.finrank P.F (P.E s)) :=
  Fintype.equivOfCardEq (by simp [P.card_Phi_eq s])

/-- Every power of the root of unity `ζ` of `P.E s` is a combination of the first `[P.E s : P.F]`
powers with coefficients in the integers of `P.F`. -/
lemma exists_zeta_pow_eq_sum (r : ℕ) :
    ∃ a : Fin (Module.finrank P.F (P.E s)) → 𝓞 P.F,
      P.ζ s ^ r = ∑ j, algebraMap P.F (P.E s) (a j : P.F) * P.ζ s ^ j.val := by
  have hζ : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := isPrimitiveRoot_zeta
  have h_int : IsIntegral (𝓞 P.F) (P.ζ s) :=
    (hζ.isIntegral (NeZero.pos (P.q₁ s))).tower_top
  set f : Polynomial (𝓞 P.F) := minpoly (𝓞 P.F) (P.ζ s) with hf
  have h_monic : f.Monic := minpoly.monic h_int
  have h_deg : f.natDegree = Module.finrank P.F (P.E s) := by
    have h1 : minpoly P.F (P.ζ s) = f.map (algebraMap (𝓞 P.F) P.F) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' P.F h_int
    rw [← h_monic.natDegree_map (algebraMap (𝓞 P.F) P.F), ← h1, ← hζ.powerBasis_dim P.F,
      PowerBasis.finrank]
  have h_root : Polynomial.aeval (P.ζ s) f = 0 := minpoly.aeval _ _
  let rem : Polynomial (𝓞 P.F) := Polynomial.X ^ r %ₘ f
  have h_eval : Polynomial.aeval (P.ζ s) rem = P.ζ s ^ r := by
    have h_div := Polynomial.modByMonic_add_div (Polynomial.X ^ r) f
    have h_ap := congrArg (Polynomial.aeval (P.ζ s)) h_div
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, h_root, zero_mul, add_zero] at h_ap
    exact h_ap
  have h_rem_lt : rem.natDegree < Module.finrank P.F (P.E s) := by
    by_cases h0 : rem = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact Module.finrank_pos
    · rw [← h_deg]
      exact Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt _ h_monic)
  refine ⟨fun j ↦ rem.coeff j.val, ?_⟩
  rw [← h_eval, Polynomial.aeval_eq_sum_range' h_rem_lt, ← Fin.sum_univ_eq_sum_range
    (fun i ↦ rem.coeff i • P.ζ s ^ i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def]
  rfl

end TowerDegree

/-! ## Products of copies of the host theta function along a relative tight frame -/

section FrameProduct

open Complex Finset Space WeilData ThetaTori
open scoped Pointwise

variable {P : Parameters k} {s : ℕ} {n I : Type} [Fintype n] [Fintype I] {b₀ : ℕ}

/-- The linear map `ℂ ^ (Φ × n) → ℂ ^ InfinitePlace k` of the frame vector `w j` in the coordinate
`c`, for `i = (j, c)`: its component at the row `ρ` is
`z ↦ b⁻¹ * ∑ τ in the row ρ, conj (Φ τ (w j)) * z (τ, c)`. -/
def frameMap (w : I → P.E s) (b : ℕ) (i : I × n) :
    (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] (InfinitePlace k → ℂ) :=
  ContinuousLinearMap.pi fun ρ ↦ ∑ τ : P.Φ s,
    (if P.placeRow s τ = ρ then (b : ℂ)⁻¹ * conj (Φ τ (w i.1)) else 0) •
      ContinuousLinearMap.proj (τ, i.2)

omit [Fintype n] [Fintype I] in
lemma frameMap_apply (w : I → P.E s) (b : ℕ) (i : I × n) (z : InfinitePlace (P.E s) × n → ℂ)
    (ρ : InfinitePlace k) :
    frameMap w b i z ρ = ∑ τ : P.Φ s,
      if P.placeRow s τ = ρ then (b : ℂ)⁻¹ * conj (Φ τ (w i.1)) * z (τ, i.2) else 0 := by
  simp only [frameMap, ContinuousLinearMap.pi_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ite_mul, zero_mul]

omit [Fintype n] [Fintype I] in
/-- The frame map takes the real image of a rational vector `γ` to the image of a relative trace. -/
lemma frameMap_realImage (w : I → P.E s) (b : ℕ) (i : I × n) (γ : n → P.E s) :
    frameMap w b i (realImage γ) = P.hostImage (P.relTraceMap s (w i.1) (γ i.2) / b) := by
  funext ρ
  change _ = P.hostScale ρ * P.hostEmb ρ _
  rw [frameMap_apply, map_div₀, map_natCast, relTraceMap, ← sum_phi_row, sum_div, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  split_ifs with h
  · rw [realImage_eq, h, map_mul, map_star_complex]
    simp only [RCLike.star_def]
    ring
  · simp

omit [Fintype n] [Fintype I] in
/-- The frame maps intertwine the twists by `conj (Φ τ traceOne)` and by `conj (φ_ρ β)`. -/
lemma frameMap_twist (w : I → P.E s) (b : ℕ) (i : I × n) (u : InfinitePlace (P.E s) × n → ℂ) :
    frameMap w b i (fun x ↦ conj (Φ x.1 (traceOne : P.E s)) * u x) =
      P.hostTwist (frameMap w b i u) := by
  funext ρ
  simp only [frameMap_apply, hostTwist_apply, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  split_ifs with h
  · rw [phi_traceOne, h]
    ring
  · simp

omit [Fintype n] [Fintype I] in
private lemma sum_fiber_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (r : α → β)
    (a c : α → ℂ) :
    ∑ ρ : β, (∑ τ : α, if r τ = ρ then a τ else 0) * (∑ σ' : α, if r σ' = ρ then c σ' else 0) =
      ∑ τ : α, ∑ σ' : α, if r τ = r σ' then a τ * c σ' else 0 := by
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ' _ ↦ ?_
  simp [ite_mul, mul_ite, eq_comm]

/-- Isometry: along a relative tight frame of length `b²`, the pull-backs of the standard hermitian
form of `ℂ ^ InfinitePlace k` by the frame maps sum to the standard hermitian form. -/
lemma sum_pullForm_frameMap {w : I → P.E s} {b : ℕ} (hb : b ≠ 0)
    (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    (u v : InfinitePlace (P.E s) × n → ℂ) :
    (∑ i : I × n, RealComplexForm.pullForm (frameMap w b i) (fockForm (InfinitePlace k))) u v =
      star u ⬝ᵥ v := by
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have h_term (j : I) (c : n) :
      RealComplexForm.pullForm (frameMap w b (j, c)) (fockForm (InfinitePlace k)) u v =
        ∑ τ : P.Φ s, ∑ σ' : P.Φ s, if P.placeRow s τ = P.placeRow s σ' then
          conj ((b : ℂ)⁻¹ * conj (Φ τ (w j)) * u (τ, c)) *
            ((b : ℂ)⁻¹ * conj (Φ σ' (w j)) * v (σ', c)) else 0 := by
    rw [RealComplexForm.pullForm_apply_apply, fockForm_apply, dotProduct, ← sum_fiber_mul]
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp only [Pi.star_apply, frameMap_apply]
    rw [RCLike.star_def, map_sum]
    congr 1
    exact sum_congr rfl fun τ _ ↦ by split_ifs <;> simp
  have h_frame (c : n) (τ σ' : P.Φ s) :
      ∑ j : I, (if P.placeRow s τ = P.placeRow s σ' then
        conj ((b : ℂ)⁻¹ * conj (Φ τ (w j)) * u (τ, c)) *
          ((b : ℂ)⁻¹ * conj (Φ σ' (w j)) * v (σ', c)) else 0) =
        if τ = σ' then conj (u (τ, c)) * v (τ, c) else 0 := by
    by_cases h_row : P.placeRow s τ = P.placeRow s σ'
    · have h_sum := hw τ σ' h_row
      simp only [Int.cast_one, one_mul, Nat.cast_mul] at h_sum
      have h_eq (j : I) : conj ((b : ℂ)⁻¹ * conj (Φ τ (w j)) * u (τ, c)) *
          ((b : ℂ)⁻¹ * conj (Φ σ' (w j)) * v (σ', c)) =
          (b : ℂ)⁻¹ * (b : ℂ)⁻¹ * conj (u (τ, c)) * v (σ', c) *
            (Φ τ (w j) * conj (Φ σ' (w j))) := by
        simp only [map_mul, map_inv₀, map_natCast, Complex.conj_conj]
        ring
      simp only [h_row, ite_true, h_eq, ← mul_sum, h_sum]
      split_ifs with h
      · subst h
        field_simp
        push_cast
        ring
      · simp
    · have h_ne : τ ≠ σ' := fun h ↦ h_row (h ▸ rfl)
      simp [h_row, h_ne]
  rw [_root_.sum_apply, _root_.sum_apply, Fintype.sum_prod_type]
  simp only [h_term]
  rw [sum_comm]
  have h_c (c : n) : ∑ j : I, ∑ τ : P.Φ s, ∑ σ' : P.Φ s,
      (if P.placeRow s τ = P.placeRow s σ' then
        conj ((b : ℂ)⁻¹ * conj (Φ τ (w j)) * u (τ, c)) *
          ((b : ℂ)⁻¹ * conj (Φ σ' (w j)) * v (σ', c)) else 0) =
      ∑ τ : P.Φ s, conj (u (τ, c)) * v (τ, c) := by
    rw [sum_comm]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [sum_comm, sum_congr rfl fun σ' _ ↦ h_frame c τ σ']
    simp
  simp only [h_c, dotProduct, Fintype.sum_prod_type_right, Pi.star_apply, RCLike.star_def]

/-- Multiplication of the coordinate at `(τ, c)` by `conj (Φ τ traceOne)`. -/
def weilTwist (P : Parameters k) (s : ℕ) (n : Type) :
    (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] (InfinitePlace (P.E s) × n → ℂ) :=
  ContinuousLinearMap.pi fun x ↦
    conj (Φ x.1 (traceOne : P.E s)) • ContinuousLinearMap.proj x

omit [Fintype n] in
lemma weilTwist_apply (u : InfinitePlace (P.E s) × n → ℂ) (x : InfinitePlace (P.E s) × n) :
    weilTwist P s n u x = conj (Φ x.1 (traceOne : P.E s)) * u x := rfl

/-- The product of copies of the host theta function along a frame, as a function on
`ℂ ^ (Φ × n)`. -/
def frameProduct (S : ERH.HostSection P b₀) (w : I → P.E s) (b : ℕ) :
    (InfinitePlace (P.E s) × n → ℂ) → ℂ :=
  ∏ i : I × n, S.Θ ∘ frameMap w b i

lemma differentiable_frameProduct (S : ERH.HostSection P b₀) (w : I → P.E s) (b : ℕ) :
    Differentiable ℂ (frameProduct (n := n) S w b) := by
  have h : frameProduct (n := n) S w b = fun z ↦ ∏ i : I × n, S.Θ (frameMap w b i z) := by
    ext z
    simp [frameProduct]
  rw [h]
  have hT := S.differentiable
  fun_prop

/-- A twisted translate of the product along the frame is the product of the twisted translates of
the factors. -/
lemma thetaShift_frameProduct (S : ERH.HostSection P b₀) {w : I → P.E s} {b : ℕ} (hb : b ≠ 0)
    (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    (u : InfinitePlace (P.E s) × n → ℂ) :
    (fockForm (InfinitePlace (P.E s) × n)).thetaShift u (frameProduct S w b) =
      ∏ i : I × n,
        (fockForm (InfinitePlace k)).thetaShift (frameMap w b i u) S.Θ ∘ frameMap w b i := by
  have h_form : fockForm (InfinitePlace (P.E s) × n) =
      ∑ i : I × n, RealComplexForm.pullForm (frameMap w b i) (fockForm (InfinitePlace k)) :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦
      (sum_pullForm_frameMap hb hw x y).symm
  rw [h_form, frameProduct, thetaShift_prod]

/-- The product along a relative tight frame `w` of length `b²` in the lattice `𝔞₀`, of copies of
a theta function for `b₀ 𝓞 P.F`, is a theta function for the lattice `b D b₀ 𝔞₀ⁿ`, where
`D = |disc k|`. -/
lemma isThetaFunction_frameProduct [DecidableEq n] (S : ERH.HostSection P b₀) {w : I → P.E s}
    {b : ℕ} (hb : b ≠ 0) (hw : P.IsRelativeTightFrame s w (fun _ ↦ 1) ((b * b : ℕ) : ℤ))
    (hw_int : ∀ j : I, finiteImage id (w j) ∈ Ô (P.E s)) :
    IsThetaFunction
      (star (((b * (NumberField.discr k).natAbs * b₀ : ℕ) : P.E s)) • idealLattice (P.E s) n)
      (frameProduct (n := n) S w b) := by
  refine ⟨differentiable_frameProduct S w b, ?_⟩
  rintro - ⟨γ, hγ, rfl⟩
  change signedShift (star (((b * (NumberField.discr k).natAbs * b₀ : ℕ) : P.E s)) • γ)
    (frameProduct S w b) = frameProduct S w b
  have hb' : (b : P.F) ≠ 0 := Nat.cast_ne_zero.2 hb
  generalize hγ' : star (((b * (NumberField.discr k).natAbs * b₀ : ℕ) : P.E s)) • γ = γ'
  rw [← normalizedShift_realImage (b := weilTwist P s n) (fun u x ↦ weilTwist_apply u x) γ',
    normalizedShift, LinearMap.smul_apply]
  generalize hu : realImage γ' = u
  -- The frame maps take `u` to points of the lattice `b₀ 𝓞 P.F`.
  have h_pt (i : I × n) : ∃ c : 𝓞 P.F,
      frameMap w b i u = P.hostImage ((b₀ : P.F) * (c : P.F)) := by
    obtain ⟨c, hc⟩ := exists_integers_eq_discr_mul_trace_mul_star (hγ i.2) (hw_int i.1)
    refine ⟨c, ?_⟩
    rw [← hu, frameMap_realImage, hc]
    congr 1
    have h1 : γ' i.2 = ((b * (NumberField.discr k).natAbs * b₀ : ℕ) : P.F) • γ i.2 := by
      rw [← hγ', Pi.smul_apply, star_natCast, smul_eq_mul, Algebra.smul_def, map_natCast]
    rw [relTraceMap, h1, mul_smul_comm, map_smul, smul_eq_mul, mul_comm (star (w i.1)),
      Nat.cast_mul, Nat.cast_mul]
    field_simp
  have h_shift (i : I × n) : (fockForm (InfinitePlace k)).thetaShift (frameMap w b i u) S.Θ =
      canonicalMultiplier (fockForm (InfinitePlace k)) P.hostTwist (frameMap w b i u) • S.Θ := by
    obtain ⟨c, hc⟩ := h_pt i
    have hχ : canonicalMultiplier (fockForm (InfinitePlace k)) P.hostTwist (frameMap w b i u) ≠
        0 := Complex.exp_ne_zero _
    have h := S.normalizedShift_eq c
    rw [← hc, normalizedShift, LinearMap.smul_apply] at h
    conv_rhs => rw [← h]
    rw [smul_smul, mul_inv_cancel₀ hχ, one_smul]
  -- The canonical multipliers of the factors multiply to that of the standard form.
  have h_mult : ∏ i : I × n,
      canonicalMultiplier (fockForm (InfinitePlace k)) P.hostTwist (frameMap w b i u) =
      canonicalMultiplier (fockForm (InfinitePlace (P.E s) × n)) (weilTwist P s n) u := by
    have h_form : fockForm (InfinitePlace (P.E s) × n) =
        ∑ i : I × n, RealComplexForm.pullForm (frameMap w b i) (fockForm (InfinitePlace k)) :=
      ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦
        (sum_pullForm_frameMap hb hw x y).symm
    have h_tw (i : I × n) : frameMap w b i (weilTwist P s n u) =
        P.hostTwist (frameMap w b i u) := frameMap_twist w b i u
    simp only [canonicalMultiplier]
    rw [← Complex.exp_sum]
    congr 1
    conv_rhs => rw [h_form]
    simp only [map_sum, LinearMap.sum_apply, riemannForm_pullForm, h_tw, Complex.ofReal_sum,
      mul_sum]
  have hχE : canonicalMultiplier (fockForm (InfinitePlace (P.E s) × n)) (weilTwist P s n) u ≠ 0 :=
    Complex.exp_ne_zero _
  rw [thetaShift_frameProduct S hb hw]
  simp only [h_shift]
  have h_prod : (∏ i : I × n,
      (canonicalMultiplier (fockForm (InfinitePlace k)) P.hostTwist (frameMap w b i u) • S.Θ) ∘
        frameMap w b i) =
      canonicalMultiplier (fockForm (InfinitePlace (P.E s) × n)) (weilTwist P s n) u •
        frameProduct (n := n) S w b := by
    ext z
    simp [frameProduct, ← h_mult, Finset.prod_mul_distrib]
  rw [h_prod, smul_smul, inv_mul_cancel₀ hχE, one_smul]

end FrameProduct

/-! ## The vector of the frame of roots of unity and the expansion of the vacuum -/

section Tower

open Complex Finset Space WeilData ThetaTori Fintype
open scoped Pointwise

variable {P : Parameters k} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {b₀ : ℕ}

/-- The frame of the powers `ζ ^ j`, `j < q₁`, each repeated `q₁` times. -/
def zetaFrame (P : Parameters k) (s : ℕ) (i : Fin (P.q₁ s) × Fin (P.q₁ s)) : P.E s :=
  P.ζ s ^ i.1.val

lemma isRelativeTightFrame_zetaFrame :
    P.IsRelativeTightFrame s (P.zetaFrame s) (fun _ ↦ 1) ((P.q₁ s * P.q₁ s : ℕ) : ℤ) := by
  intro σ τ h_row
  have h1 := row_orthogonality_pow (isPrimitiveRoot_zeta (P := P) (s := s)) h_row
  simp only [Int.cast_one, one_mul, zetaFrame]
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h1]
  split_ifs <;> simp

lemma finiteImage_zetaFrame_mem (i : Fin (P.q₁ s) × Fin (P.q₁ s)) :
    finiteImage id (P.zetaFrame s i) ∈ Ô (P.E s) := by
  have h_int : IsIntegral ℤ (P.ζ s ^ i.1.val) :=
    ((isPrimitiveRoot_zeta (P := P) (s := s)).isIntegral (NeZero.pos _)).pow _
  exact finiteImage_coe_mem (⟨_, h_int⟩ : 𝓞 (P.E s))

/-- There is a vector of the finite part whose theta function is the product of copies of a theta
function of the host along the frame of roots of unity; its theta function is a theta function for
the lattice `q₁ D b₀ 𝔞₀ⁿ`, `D = |disc k|`, and its theta value is `1`. -/
lemma exists_frameVector (S : ERH.HostSection P b₀) (hb₀ : b₀ ≠ 0) {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) [V.IsStd] :
    ∃ F ∈ V.finitePart, entireTheta F = frameProduct S (P.zetaFrame s) (P.q₁ s) ∧
      IsThetaFunction
        (star (((P.q₁ s * (NumberField.discr k).natAbs * b₀ : ℕ) : P.E s)) •
          idealLattice (P.E s) n)
        (entireTheta F) ∧ V.θ F = 1 := by
  have hq : P.q₁ s ≠ 0 := NeZero.ne _
  have hθ := isThetaFunction_frameProduct (n := n) S hq isRelativeTightFrame_zetaFrame
    finiteImage_zetaFrame_mem
  have hN : P.q₁ s * (NumberField.discr k).natAbs * b₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k))) hb₀
  obtain ⟨F, hF, hΘ⟩ : ∃ F ∈ V.finitePart,
      entireTheta F = frameProduct S (P.zetaFrame s) (P.q₁ s) := by
    generalize P.q₁ s * (NumberField.discr k).natAbs * b₀ = N at hθ hN
    exact V.exists_entireTheta_eq_of_isThetaFunction (δ := (N : P.E s)) (N := N * N)
      (by simp) (mul_ne_zero hN hN) (by simp) hθ
  refine ⟨F, hF, hΘ, hΘ ▸ hθ, ?_⟩
  rw [← entireTheta_zero, hΘ]
  simp [frameProduct, S.apply_zero]

/-- The theta function of a rational translate of the vector of the frame is the product of the
translates of the theta function of the host by the relative traces. -/
lemma entireTheta_translate_frameVector (S : ERH.HostSection P b₀) {ε : n → ℤˣ}
    {V : Space (P.E s) n ε} [V.IsStd] {F : 𝒮 V}
    (hF : entireTheta F = frameProduct S (P.zetaFrame s) (P.q₁ s)) (γ : n → P.E s)
    (z : InfinitePlace (P.E s) × n → ℂ) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) F) z =
      ∏ i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n,
        (fockForm (InfinitePlace k)).thetaShift
          (P.hostImage (-(P.relTraceMap s (P.zetaFrame s i.1) (γ i.2)) / (P.q₁ s : P.F))) S.Θ
          (frameMap (P.zetaFrame s) (P.q₁ s) i z) := by
  have hq : P.q₁ s ≠ 0 := NeZero.ne _
  rw [entireTheta_translate_finiteImage γ V (B := fockForm _) (fun l z ↦ fockForm_apply l z), hF,
    thetaShift_frameProduct S hq isRelativeTightFrame_zetaFrame]
  simp only [Finset.prod_apply, Function.comp_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [map_neg, frameMap_realImage, ← hostImage_neg, neg_div]

variable {p : ℕ} [Fact p.Prime]

private lemma ne_zero_of_coprime_rel {m : ℕ} (hm : p.Coprime m) : m ≠ 0 := by
  rintro rfl
  simp [(Fact.out : p.Prime).ne_one] at hm

omit [Fact p.Prime] [Fintype n] [DecidableEq n] in
private lemma mem_integralAfter_of_nsmul_mem_rel {δ : 𝓞 (P.E s)} {ν : ℕ} (hν : p.Coprime ν)
    {y : n → 𝔸f (P.E s)} (hy : ν • y ∈ stdLattice (P.E s) n) :
    y ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal := by
  intro c u hu
  have h_unit : Valued.v (ν : LocField u) = 1 := by
    simpa using v_algebraMap_eq_one (u.isPrime.notMem_of_isCoprime_of_mem hν.cast hu)
  have h_int : ν • y ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal :=
    integralAfter.stdLattice_le hy
  simpa [mul_left_comm, h_unit] using h_int c u hu

omit [DecidableEq n] in
private lemma exists_coprime_mul_mem_of_mem_integralAfter_rel {x : n → 𝔸f (P.E s)}
    (hx : x ∈ integralAfter (1 : 𝓞 (P.E s)) fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ m : ℕ, p.Coprime m ∧ ∀ c : n, m * x c ∈ Ô (P.E s) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m₀, hm₀, h_clear⟩ := exists_forall_mul_mem_Ô x
  obtain ⟨e, m, hm, rfl⟩ : ∃ e m : ℕ, ¬p ∣ m ∧ m₀ = p ^ e * m :=
    WfDvdMonoid.max_power_factor hm₀ hp
  refine ⟨m, hp.coprime_iff_not_dvd.2 hm, fun c ↦ mem_Ô.2 fun u ↦ ?_⟩
  by_cases hu : ↑p ∈ u.asIdeal
  · simpa using nsmul_mem hx m c u hu
  · have h_unit : Valued.v (p : LocField u) = 1 := by simpa using v_algebraMap_eq_one hu
    simpa [h_unit] using mem_Ô.1 (h_clear c) u

private lemma exists_rho_finiteImage_eq_and_coprime_mul_mem_rel
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {F : 𝒮 V} (hF : F ∈ V.finitePart)
    {δ : 𝓞 (P.E s)}
    {x : n → 𝔸f (P.E s)} (hx : x ∈ integralAfter δ fun u : FinPlace (P.E s) ↦ ↑p ∈ u.asIdeal) :
    ∃ (γ : n → P.E s) (m : ℕ),
      V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec x) F ∧
      p.Coprime m ∧
      ∀ c : n, finiteImage id (m * ((δ : P.E s) * γ c)) ∈ Ô (P.E s) := by
  obtain ⟨γ, hγ, h_translate⟩ := exists_finiteImage_approx hF x
  have h_int : finiteImage γ ∈ integralAfter δ fun u ↦ ↑p ∈ u.asIdeal := by
    simpa only [sub_add_cancel] using add_mem (integralAfter.stdLattice_le hγ) hx
  have h_scaled : finiteImage (fun c ↦ (δ : P.E s) * γ c) ∈
      integralAfter (1 : 𝓞 (P.E s)) fun u ↦ ↑p ∈ u.asIdeal := fun c u hu ↦ by
    simpa [finiteImage, mul_left_comm, mul_assoc] using h_int c u hu
  obtain ⟨m, hm, h_clear⟩ := exists_coprime_mul_mem_of_mem_integralAfter_rel h_scaled
  exact ⟨γ, m, h_translate, hm, fun c ↦ by simpa [finiteImage, mul_left_comm] using h_clear c⟩

variable [PadicPlace p]

private lemma exists_finHeisenbergOp_rho_eq_smul_rel {ε : n → ℤˣ} {V : Space (E P s) n ε}
    (x y : n → 𝔸f (P.E s)) (F : 𝒮 V) :
    ∃ c : embValRing, V.finHeisenbergOp x (V.ϱ (finVec y) F) = c • V.ϱ (finVec (x + y)) F := by
  let z : 𝔸f (P.E s) :=
    stdLattice.traceOneAdele * stdLattice.half * star x ⬝ᵥ x + stdLattice.half * star y ⬝ᵥ x
  refine ⟨⟨stdLattice.selfDualAddChar (P.E s) z, (norm_map_selfDualAddChar ιₚ z).le⟩, ?_⟩
  rw [finHeisenbergOp, stdLattice.semichar, _root_.smul_apply, rho_finVec_rho_finVec,
    smul_smul,
    ← AddChar.map_add_eq_mul, Subring.smul_def]

/-- The values at finite points of the vacuum of rank `n`, scaled by `a ^ n`, are integral if those
of the vacuum of rank one, scaled by `a`, are. -/
lemma norm_smul_vacElem_le_one {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd] {a : ℂ}
    (ha : ∀ x : Unit → 𝔸f (P.E s), ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    (x : n → 𝔸f (P.E s)) : ‖ιₚ ((a ^ card n • V.vacElem) (finVec x))‖ ≤ 1 := by
  have h_prod : (a ^ card n • V.vacElem) (finVec x) =
      ∏ i : n, a * (stdSpace (P.E s) Unit).vacElem (finVec fun _ : Unit ↦ x i) := by
    simp [vacElem_apply_eq_prod_lineTheta, IsStd.signs_eq_one V, IsStd.point_eq_one,
      finVec, signedSpace, vecAtPoint, Finset.prod_mul_distrib]
  rw [h_prod, map_prod, norm_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ha _

/-- Fourier inversion: a vector `c₀ • vac` with integral values at finite points is a combination,
with integral coefficients, of translates of a vector `F` with theta value `1` whose theta function
is a theta function for `b 𝔞₀ⁿ`, `b` prime to `p`; the translations are by points `y` with `b y`
integral. -/
lemma exists_smul_vacElem_eq_sum {ε : n → ℤˣ} {V : Space (P.E s) n ε} [V.IsStd] {c₀ : ℂ}
    (hc₀ : ∀ x : n → 𝔸f (P.E s), ‖ιₚ ((c₀ • V.vacElem) (finVec x))‖ ≤ 1)
    {b : ℕ} (hb : p.Coprime b) {F : 𝒮 V} (hF_value : V.θ F = 1)
    (hF_theta : IsThetaFunction (star ((b : ℕ) : P.E s) • idealLattice (P.E s) n)
      (entireTheta F)) :
    ∃ (J : Type) (_ : Fintype J) (y : J → n → 𝔸f (P.E s)) (c : J → embValRing),
      (∀ j : J, b • y j ∈ stdLattice (P.E s) n) ∧
      c₀ • V.vacElem = ∑ j : J, c j • V.ϱ (finVec (y j)) F := by
  have hb_ne : b ≠ 0 := ne_zero_of_coprime_rel hb
  have hbb_ne : b * b ≠ 0 := mul_self_ne_zero.2 hb_ne
  obtain ⟨Y, Γ, _, _, pt, period, coeff, hpt, hperiod, -, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients (δ := (b : P.E s)) (by simp) hbb_ne (by simp) hF_theta
  set M : ℂ := (((b * b) ^ card (InfinitePlace (P.E s) × n) : ℕ) : ℂ) with hM
  have hM_cop : p.Coprime ((b * b) ^ card (InfinitePlace (P.E s) × n)) :=
    (hb.mul_right hb).pow_right _
  have hM_ne : M ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hbb_ne)
  have h_values : ∑ i : Y, coeff i * V.vacElem (finVec (finiteImage (pt i))) = M := by
    simpa only [map_sum, map_smul, theta_rho, hF_value, smul_eq_mul, mul_one, hM, Nat.cast_pow]
      using congrArg V.θ h_inversion
  let M_inv : embValRing := ⟨M⁻¹, by
    change ‖ιₚ M⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv, hM, map_natCast, hM_cop.norm_natCast_eq_one, inv_one]⟩
  let a (i : Y) : embValRing := ⟨(c₀ • V.vacElem) (finVec (finiteImage (pt i))), hc₀ _⟩
  have h_term (i : Y) : (M⁻¹ * (c₀ • V.vacElem) (finVec (finiteImage (pt i)))) •
      coeff i • V.vacElem =
      (M⁻¹ * (coeff i * V.vacElem (finVec (finiteImage (pt i))))) • (c₀ • V.vacElem) := by
    simp only [Space.smul_apply]
    module
  have h_vacuum : c₀ • V.vacElem = ∑ i : Y, (M_inv * a i) •
      ∑ j : Γ, V.finHeisenbergOp (finiteImage (period j))
        (V.ϱ (finVec (finiteImage (-pt i))) F) := by
    have h_eq : c₀ • V.vacElem = ∑ i : Y,
        (M⁻¹ * (c₀ • V.vacElem) (finVec (finiteImage (pt i)))) • coeff i • V.vacElem := by
      simp only [h_term, ← Finset.sum_smul, ← Finset.mul_sum, h_values, inv_mul_cancel₀ hM_ne,
        one_smul]
    refine h_eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [h_average i]
    rfl
  choose r hr using fun x : Y × Γ ↦
    exists_finHeisenbergOp_rho_eq_smul_rel (finiteImage (period x.2)) (finiteImage (-pt x.1)) F
  refine ⟨Y × Γ, inferInstance, fun x ↦ finiteImage (period x.2 - pt x.1),
    fun x ↦ M_inv * a x.1 * r x, fun x ↦ ?_, ?_⟩
  · rw [← map_nsmul, ← mem_idealLattice, smul_sub, ← Nat.cast_smul_eq_nsmul (P.E s) b (pt x.1)]
    exact sub_mem (nsmul_mem (hperiod x.2) b) (hpt x.1)
  · simp only [h_vacuum, Fintype.sum_prod_type, Finset.smul_sum, mul_smul, sub_eq_add_neg, map_add]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hr (i, j)]

end Tower

/-! ## The field `upper` on the tower, from the integrality of the host theta function -/

section Upper

open Complex Finset Space WeilData ThetaTori Fintype MvPowerSeries
open scoped Pointwise

variable {P : Parameters k} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {b₀ : ℕ}

/-- The coefficients of the linear map `ℂ ^ Φ → ℂ ^ InfinitePlace k` of `w : P.E s` with the
profile `a`: the component at the row `ρ` is `z ↦ ∑ τ in the row ρ, a τ * conj (Φ τ w) * z τ`. -/
def rowForm (P : Parameters k) (s : ℕ) (a : P.Φ s → ℂ) (w : P.E s) (ρ : InfinitePlace k)
    (τ : P.Φ s) : ℂ :=
  if P.placeRow s τ = ρ then a τ * conj (Φ τ w) else 0

/-- The form `rowForm a w` in the coordinate `c` of `ℂ ^ (Φ × n)`. -/
def towerForm (a : P.Φ s → ℂ) (w : P.E s) (c : n) (ρ : InfinitePlace k) (x : P.Φ s × n) : ℂ :=
  if x.2 = c then P.rowForm s a w ρ x.1 else 0

/-- The unit series of the tower: the product over `j < q₁` of the `q₁`-th powers of the series `U`
of the host theta function at the forms of `ζ ^ j`, with the profile `t / q₁`. -/
def _root_.ERH.HostTheta.towerUnit (T : ERH.HostTheta P) (s : ℕ) (t : P.Φ s → ℂ) :
    MvPowerSeries (P.Φ s) ℂ :=
  ∏ j : Fin (P.q₁ s), (T.U.subst fun ρ : InfinitePlace k ↦
    linearSeries (P.rowForm s (fun τ ↦ t τ / (P.q₁ s : ℂ)) (P.ζ s ^ j.val) ρ)) ^ P.q₁ s

/-- The coordinate series of the tower: for the place with index `(ρ, j)`, the coordinate `Y ρ` of
the host at the form of `ζ ^ j`, `j < [P.E s : P.F]`, with the profile `t`. -/
def _root_.ERH.HostTheta.towerCoord (T : ERH.HostTheta P) (s : ℕ) (t : P.Φ s → ℂ) (τ₀ : P.Φ s) :
    MvPowerSeries (P.Φ s) ℂ :=
  (T.Y (P.towerIndex s τ₀).1).subst fun ρ : InfinitePlace k ↦
    linearSeries (P.rowForm s t (P.ζ s ^ (P.towerIndex s τ₀).2.val) ρ)

lemma _root_.ERH.HostTheta.constantCoeff_towerCoord (T : ERH.HostTheta P) (s : ℕ) (t : P.Φ s → ℂ)
    (τ₀ : P.Φ s) : constantCoeff (T.towerCoord s t τ₀) = 0 :=
  constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _)
    (fun _ ↦ constantCoeff_linearSeries _) (T.constantCoeff_Y _)

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The coordinates of the host, read in `ℂ_[p]`. -/
def _root_.ERH.HostTheta.Yp (T : ERH.HostTheta P) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (ρ : InfinitePlace k) : MvPowerSeries (InfinitePlace k) ℂ_[p] :=
  (T.Y ρ).map ιₚ

lemma _root_.ERH.HostTheta.constantCoeff_Yp (T : ERH.HostTheta P) (ρ : InfinitePlace k) :
    constantCoeff (T.Yp p ρ) = 0 := by
  rw [ERH.HostTheta.Yp, constantCoeff_map, T.constantCoeff_Y, map_zero]

/-- The forms of the frame of roots of unity, read in `ℂ_[p]`, with the profile `t / (q₁ K)`. -/
def frameForms (t : P.Φ s → ℂ) (K : ℕ) (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n)
    (ρ : InfinitePlace k) (x : P.Φ s × n) : ℂ_[p] :=
  ιₚ (towerForm (fun τ ↦ t τ / ((P.q₁ s * K : ℕ) : ℂ)) (P.zetaFrame s i.1) i.2 ρ x)

/-- The forms of the first `[P.E s : P.F]` powers of `ζ`, read in `ℂ_[p]`, with the profile `t`. -/
def basisForms (t : P.Φ s → ℂ) (x : Fin (Module.finrank P.F (P.E s)) × n)
    (ρ : InfinitePlace k) (y : P.Φ s × n) : ℂ_[p] :=
  ιₚ (towerForm t (P.ζ s ^ x.1.val) x.2 ρ y)

/-- The vectors of a Weil model whose jet series at a profile, read in `ℂ_[p]`, is a fixed series
`Θ` times an element of the ring of integral series in the coordinates at a family of forms. -/
def jetMultiples {ε : n → ℤˣ} (V : Space (P.E s) n ε) (prof : P.Φ s → ℂ) {R J : Type}
    [Fintype R] [Fintype J] (Y : R → MvPowerSeries R ℂ_[p]) (hY : ∀ ρ : R, constantCoeff (Y ρ) = 0)
    (μ : J → R → P.Φ s × n → ℂ_[p]) (Θ : MvPowerSeries (P.Φ s × n) ℂ_[p]) :
    Submodule embValRing (𝒮 V) where
  carrier := {g : 𝒮 V | ∃ H ∈ formRing Y hY μ, (V.jetSeriesPi prof g).map ιₚ = Θ * H}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro g g' ⟨H, hH, hg⟩ ⟨H', hH', hg'⟩
    exact ⟨H + H', add_mem hH hH', by rw [map_add, map_add, hg, hg', mul_add]⟩
  smul_mem' := by
    rintro a g ⟨H, hH, hg⟩
    refine ⟨ιₚ a • H, smul_mem_formRing a.2 hH, ?_⟩
    rw [mul_smul_comm, ← hg]
    change MvPowerSeries.map ιₚ (V.jetSeriesPi prof ((a : ℂ) • g)) =
      ιₚ a • MvPowerSeries.map ιₚ (V.jetSeriesPi prof g)
    simp [MvPowerSeries.smul_eq_C_mul]

/-- **Jets of a translate of the vector of the frame.** Let `δ δ̄ = M` and `K` be prime to `p`, and
let `γ` be a rational vector such that `K δ` takes the relative traces `Tr (ζ^-j γ_c) / q₁` to
integers of `P.F`. The jet series of the translate by `γ` of the vector of the frame, at the
profile `Φ τ (δ̄) * (t τ * σ)`, read in `ℂ_[p]`, is the `M`-th power of the product of the
`U (form) ^ K²` over the forms of the frame with profile `t / (q₁ K)`, times an integral series in
the coordinates at these forms. -/
lemma jetSeriesPi_translate_frameVector_mem (T : ERH.HostTheta P) (S₀ : ERH.HostSection P b₀)
    (hS₀ : T.HasShiftAt p S₀)
    (t : P.Φ s → ℂ) {ε : n → ℤˣ} {V : Space (P.E s) n ε} [hV : V.IsStd] {F : 𝒮 V}
    (hF_mem : F ∈ V.finitePart)
    (hF : entireTheta F = frameProduct S₀ (P.zetaFrame s) (P.q₁ s))
    {δ : 𝓞 P.F} {M : ℕ} (hδM : δ * star δ = (M : 𝓞 P.F)) (hpM : p.Coprime M)
    {K : ℕ} (hK : p.Coprime K) (γ : n → P.E s)
    (hy : ∀ i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n, ∃ e : 𝓞 P.F,
      (e : P.F) = (((K : 𝓞 P.F) * δ : 𝓞 P.F) : P.F) *
        (-(P.relTraceMap s (P.zetaFrame s i.1) (γ i.2)) / (P.q₁ s : P.F))) :
    V.ϱ (finVec (finiteImage γ)) F ∈ jetMultiples V
      (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
        (t τ * T.σ (P.placeRow s τ)))
      (T.Yp p) T.constantCoeff_Yp (frameForms t K)
      ((∏ i, atForm (T.U.map ιₚ) (frameForms t K i) ^ (K * K)) ^ M) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  have hK_ne : K ≠ 0 := ne_zero_of_coprime_rel hK
  have hq_ne : P.q₁ s ≠ 0 := NeZero.ne _
  have hδK : ((K : 𝓞 P.F) * δ) * star ((K : 𝓞 P.F) * δ) = ((K * K * M : ℕ) : 𝓞 P.F) := by
    rw [star_mul', star_natCast, mul_mul_mul_comm, hδM]
    push_cast
    ring
  have hcop : p.Coprime (K * K * M) := (hK.mul_right hK).mul_right hpM
  have h_star (ρ : InfinitePlace k) :
      P.hostEmb ρ ((star ((K : 𝓞 P.F) * δ) : 𝓞 P.F) : P.F) =
        (K : ℂ) * P.hostEmb ρ ((star δ : 𝓞 P.F) : P.F) := by
    rw [star_mul', star_natCast]
    simp
  choose S hS H hH using fun i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n ↦
    hS₀ ((K : 𝓞 P.F) * δ) (K * K * M) hδK hcop _ (hy i)
  let G (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n) : (InfinitePlace k → ℂ) → ℂ := fun u ↦
    (fockForm (InfinitePlace k)).thetaShift
      (P.hostImage (-(P.relTraceMap s (P.zetaFrame s i.1) (γ i.2)) / (P.q₁ s : P.F))) S₀.Θ
      fun ρ ↦ P.hostEmb ρ ((star ((K : 𝓞 P.F) * δ) : 𝓞 P.F) : P.F) * (T.σ ρ * u ρ)
  let μ (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n) (ρ : InfinitePlace k) :
      P.Φ s × n → ℂ :=
    towerForm (fun τ ↦ t τ / ((P.q₁ s * K : ℕ) : ℂ)) (P.zetaFrame s i.1) i.2 ρ
  have h_lin : Differentiable ℂ (fun u : InfinitePlace k → ℂ ↦ fun ρ ↦
      P.hostEmb ρ ((star ((K : 𝓞 P.F) * δ) : 𝓞 P.F) : P.F) * (T.σ ρ * u ρ)) := by
    fun_prop
  have hG (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n) : Differentiable ℂ (G i) :=
    Differentiable.comp (differentiable_thetaShift _ _ S₀.differentiable) h_lin
  have h_prod (z : InfinitePlace (P.E s) × n → ℂ) :
      entireTheta (V.ϱ (finVec (finiteImage γ)) F)
        (fun x ↦ (Φ x.1 (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
          (t x.1 * T.σ (P.placeRow s x.1))) * z x) =
        ∏ i, G i (fun ρ ↦ μ i ρ ⬝ᵥ z) := by
    rw [entireTheta_translate_frameVector S₀ hF γ]
    refine prod_congr rfl fun i _ ↦ ?_
    have h_arg : frameMap (P.zetaFrame s) (P.q₁ s) i
        (fun x ↦ (Φ x.1 (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
          (t x.1 * T.σ (P.placeRow s x.1))) * z x) =
        fun ρ ↦ P.hostEmb ρ ((star ((K : 𝓞 P.F) * δ) : 𝓞 P.F) : P.F) *
          (T.σ ρ * (μ i ρ ⬝ᵥ z)) := by
      funext ρ
      rw [frameMap_apply, h_star]
      simp only [μ, towerForm, rowForm, dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      split_ifs with h
      · rw [phi_algebraMap_F, h, zetaFrame]
        have h1 : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq_ne
        have h2 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK_ne
        push_cast
        field_simp
      · simp
    rw [h_arg]
  have h_jet := jetSeriesPi_eq_prod_of_entireTheta_lineTaylor (G := G) (S := S)
    (c := fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
      (t τ * T.σ (P.placeRow s τ))) (μ := μ)
    (rho_finVec_mem_finitePart _ hF_mem) hG hS h_prod
  have h_form (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n) :
      (fun (ρ : InfinitePlace k) (x : P.Φ s × n) ↦ ιₚ (μ i ρ x)) = frameForms t K i := rfl
  have hYp : (fun ρ : InfinitePlace k ↦ (T.Y ρ).map ιₚ) = T.Yp p := rfl
  have h_factor (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n) :
      ((S i).subst fun ρ : InfinitePlace k ↦ linearSeries (μ i ρ)).map ιₚ =
        atForm (T.U.map ιₚ) (frameForms t K i) ^ (K * K * M) *
          atForm ((seriesToCp (H i)).subst (T.Yp p)) (frameForms t K i) := by
    rw [map_subst_linearSeries, hH, atForm_mul, atForm_pow, h_form, hYp]
  have h_map : (V.jetSeriesPi (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
      (t τ * T.σ (P.placeRow s τ))) (V.ϱ (finVec (finiteImage γ)) F)).map ιₚ =
      (∏ i, atForm (T.U.map ιₚ) (frameForms t K i) ^ (K * K * M)) *
        ∏ i, atForm ((seriesToCp (H i)).subst (T.Yp p)) (frameForms t K i) := by
    rw [h_jet, map_prod, ← Finset.prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ h_factor i
  have h_pow : (∏ i, atForm (T.U.map ιₚ) (frameForms (n := n) t K i) ^ (K * K)) ^ M =
      ∏ i, atForm (T.U.map ιₚ) (frameForms (n := n) t K i) ^ (K * K * M) := by
    rw [← Finset.prod_pow]
    exact prod_congr rfl fun i _ ↦ (pow_mul _ _ _).symm
  exact ⟨∏ i, atForm ((seriesToCp (H i)).subst (T.Yp p)) (frameForms t K i),
    prod_mem fun i _ ↦ atForm_subst_mem_formRing (H i) i, by rw [h_map, h_pow]⟩

/-- The series `U` of the host at `K` times a form is `U ^ K²` at the form, up to a unit of the
ring of integral series in the coordinates at the form (`K` prime to `p`). -/
lemma exists_atForm_U_pow_sq_eq (T : ERH.HostTheta P) (hT : T.IsIntegralAt p) {K : ℕ}
    (hK : p.Coprime K) {X : Type} [Fintype X] (ν : InfinitePlace k → X → ℂ_[p]) :
    ∃ u ∈ formRing (T.Yp p) T.constantCoeff_Yp (fun _ : Unit ↦ ν),
      atForm (T.U.map ιₚ) ν ^ (K * K) =
        atForm (T.U.map ιₚ) (fun ρ x ↦ (K : ℂ_[p]) * ν ρ x) * u := by
  obtain ⟨H, h_map⟩ := hT.frame K hK
  have h_at : atForm (T.U.map ιₚ) (fun ρ x ↦ (K : ℂ_[p]) * ν ρ x) =
      atForm (T.U.map ιₚ) ν ^ (K * K) * atForm ((seriesToCp H).subst (T.Yp p)) ν := by
    rw [← atForm_rescale, h_map, atForm_mul, atForm_pow]
    rfl
  set v : MvPowerSeries X ℂ_[p] := atForm ((seriesToCp H).subst (T.Yp p)) ν with hv
  have hv_mem : v ∈ formRing (T.Yp p) T.constantCoeff_Yp (fun _ : Unit ↦ ν) :=
    atForm_subst_mem_formRing (μ := fun _ : Unit ↦ ν) H ()
  have h_cc (ν' : InfinitePlace k → X → ℂ_[p]) :
      ‖constantCoeff (atForm (T.U.map ιₚ) ν')‖ = 1 := by
    rw [atForm, constantCoeff_subst_of_constantCoeff_zero (hasSubst_forms ν')
      (fun ρ ↦ constantCoeff_linearSeries _), constantCoeff_map]
    exact hT.unit
  have hv_cc : ‖constantCoeff v‖ = 1 := by
    have h := congrArg (fun x ↦ ‖constantCoeff x‖) h_at
    simp only [map_mul, map_pow, norm_mul, norm_pow, h_cc, one_pow, one_mul] at h
    exact h.symm
  obtain ⟨u, hu_mem, hu⟩ := exists_mul_eq_one_of_mem_formRing hv_mem hv_cc
  exact ⟨u, hu_mem, by rw [h_at, mul_assoc, hu, mul_one]⟩

/-- The coordinates at the forms of the frame of roots of unity are integral series in the
coordinates at the forms of the first `[P.E s : P.F]` powers of `ζ`. -/
lemma atForm_coord_frameForms_mem (T : ERH.HostTheta P) (hT : T.IsIntegralAt p) (t : P.Φ s → ℂ)
    {K : ℕ} (hK : p.Coprime (P.q₁ s * K)) (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n)
    (ρ₀ : InfinitePlace k) :
    atForm (T.Yp p ρ₀) (frameForms t K i) ∈
      formRing (T.Yp p) T.constantCoeff_Yp (basisForms (n := n) t) := by
  obtain ⟨a, ha⟩ := P.exists_zeta_pow_eq_sum s i.1.1.val
  have hN_ne : ((P.q₁ s * K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_coprime_rel hK)
  have hN_ne' : ((P.q₁ s * K : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_coprime_rel hK)
  have h_form : frameForms t K i = ∑ j : Fin (Module.finrank P.F (P.E s)),
      fun (ρ : InfinitePlace k) (x : P.Φ s × n) ↦
        (ιₚ (P.hostEmb ρ ((star (a j) : 𝓞 P.F) : P.F)) / ((P.q₁ s * K : ℕ) : ℂ_[p])) *
          basisForms t (j, i.2) ρ x := by
    funext ρ x
    simp only [Finset.sum_apply, frameForms, basisForms, towerForm, rowForm, zetaFrame]
    by_cases hx : x.2 = i.2
    · by_cases hr : P.placeRow s x.1 = ρ
      · simp only [hx, hr, ite_true]
        rw [ha, map_sum, map_sum, Finset.mul_sum, map_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        have h1 : Φ x.1 (algebraMap P.F (P.E s) (a j : P.F) * P.ζ s ^ j.val) =
            P.hostEmb ρ (a j : P.F) * Φ x.1 (P.ζ s ^ j.val) := by
          rw [map_mul, phi_algebraMap_F, hr]
        have h2 : P.hostEmb ρ ((star (a j) : 𝓞 P.F) : P.F) = conj (P.hostEmb ρ (a j : P.F)) := by
          rw [coe_star_ringOfIntegers, map_star_complex]
          rfl
        rw [h1, h2]
        simp only [map_mul, map_div₀, map_natCast]
        field_simp
      · simp [hx, hr]
    · simp [hx]
  rw [h_form]
  refine atForm_coord_sum_mem hT.add Finset.univ _ (fun j _ ρ ↦ ?_) ρ₀
  exact atForm_coord_scale_mem
    (fun ρ ↦ ιₚ (P.hostEmb ρ ((star (a j) : 𝓞 P.F) : P.F)) / ((P.q₁ s * K : ℕ) : ℂ_[p]))
    (fun ρ ↦ hT.smul (star (a j)) (P.q₁ s * K) hK ρ)
    (fun ρ ↦ atForm_coord_mem_formRing (μ := basisForms (n := n) t) (j, i.2) ρ) ρ

/-- An integral series in the coordinates at the forms of the first `[P.E s : P.F]` powers of `ζ`
is an integral series in the coordinate series of the tower, copied in each coordinate of `n`. -/
lemma exists_eq_subst_towerCoord (T : ERH.HostTheta P) (t : P.Φ s → ℂ)
    {E : MvPowerSeries (P.Φ s × n) ℂ_[p]}
    (hE : E ∈ formRing (T.Yp p) T.constantCoeff_Yp (basisForms (n := n) t)) :
    ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
      E = (H.map (valRingCp p).subtype).subst fun y : P.Φ s × n ↦
        rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((T.towerCoord s t y.1).map ιₚ) := by
  obtain ⟨G, rfl⟩ := mem_formRing_iff.1 hE
  let ε : (Fin (Module.finrank P.F (P.E s)) × n) × InfinitePlace k → P.Φ s × n :=
    fun x ↦ ((P.towerIndex s).symm (x.2, x.1.1), x.1.2)
  let tgt : P.Φ s × n → MvPowerSeries (P.Φ s × n) ℂ_[p] := fun y ↦
    rename (fun τ' : P.Φ s ↦ (τ', y.2)) ((T.towerCoord s t y.1).map ιₚ)
  have h_tgt (x : (Fin (Module.finrank P.F (P.E s)) × n) × InfinitePlace k) :
      tgt (ε x) = atForm (T.Yp p x.2) (basisForms t x.1) := by
    simp only [tgt, ε, ERH.HostTheta.towerCoord, Equiv.apply_symm_apply]
    rw [map_subst_linearSeries, rename_atForm]
    congr 1
    funext ρ y
    simp only [basisForms, towerForm]
    rw [apply_ite (ιₚ : ℂ →+* ℂ_[p]), map_zero]
  have h_tgt_subst : HasSubst tgt := hasSubst_of_constantCoeff_zero fun y ↦ by
    simp only [tgt]
    rw [constantCoeff_rename, constantCoeff_map, T.constantCoeff_towerCoord, map_zero]
  have h_map : seriesToCp (rename ε G) = rename ε (seriesToCp G) := by
    ext d
    simp [coeff_rename]
  refine ⟨rename ε G, ?_⟩
  change _ = (seriesToCp (rename ε G)).subst tgt
  rw [h_map, rename_eq_subst, subst_comp_subst_apply (.X_comp _) h_tgt_subst]
  congr 1
  funext x
  rw [Function.comp_apply, subst_X h_tgt_subst, h_tgt]

/-- The unit series of the tower, copied in each coordinate of `n`, is the product of the series
`U` of the host at `K` times the forms of the frame with profile `t / (q₁ K)`. -/
lemma prod_rename_towerUnit_eq (T : ERH.HostTheta P) (t : P.Φ s → ℂ) {K : ℕ} (hK : K ≠ 0) :
    ∏ c : n, rename (fun τ : P.Φ s ↦ (τ, c)) ((T.towerUnit s t).map (ιₚ : ℂ →+* ℂ_[p])) =
      ∏ i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n,
        atForm (T.U.map ιₚ) (fun ρ x ↦ (K : ℂ_[p]) * frameForms t K i ρ x) := by
  have hq : ((P.q₁ s : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hK' : (K : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hK
  rw [Fintype.prod_prod_type_right]
  refine prod_congr rfl fun c _ ↦ ?_
  simp only [ERH.HostTheta.towerUnit, map_prod, map_pow]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun j₁ _ ↦ ?_
  have h_const (j₂ : Fin (P.q₁ s)) :
      atForm (T.U.map ιₚ) (fun ρ x ↦ (K : ℂ_[p]) * frameForms t K ((j₁, j₂), c) ρ x) =
        rename (fun τ : P.Φ s ↦ (τ, c)) ((T.U.subst fun ρ : InfinitePlace k ↦ linearSeries
          (P.rowForm s (fun τ ↦ t τ / (P.q₁ s : ℂ)) (P.ζ s ^ j₁.val) ρ)).map
            (ιₚ : ℂ →+* ℂ_[p])) := by
    rw [map_subst_linearSeries, rename_atForm]
    congr 1
    funext ρ x
    simp only [frameForms, towerForm, rowForm, zetaFrame]
    by_cases hx : x.2 = c
    · by_cases hr : P.placeRow s x.1 = ρ
      · simp only [hx, hr, ite_true, map_mul, map_div₀, map_natCast, Nat.cast_mul]
        field_simp
      · simp [hx, hr]
    · simp [hx]
  rw [Finset.prod_congr rfl fun j₂ _ ↦ h_const j₂, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **The field `upper` on the tower from the integrality of the host theta function.**
Let `T` be a theta function of the host field `P.F` that is integral at the `p`-adic place, with
`p` prime to `q₁`, to `M` and to the discriminant of `k`. Let `a` be a scalar such that the values
of `a • vac` of rank one at finite points are `p`-integral. For every standard space `V`, every
integer `δ` of `P.F` with `δ δ̄ = M` and every finite translate `x` with `δ x` integral above `p`,
the jet series of `a ^ |n| • T_x vac` at the profile `Φ τ (δ̄) * (t τ * σ)`, read in `ℂ_[p]`, is
the `M`-th power of the unit series of the tower (copied in each coordinate) times an integral
power series in the coordinate series of the tower. -/
theorem _root_.ERH.HostTheta.upper (T : ERH.HostTheta P) (hT : T.IsIntegralAt p)
    (t : P.Φ s → ℂ) {a : ℂ}
    (ha : ∀ x : Unit → 𝔸f (P.E s),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd] {δ : 𝓞 P.F} {M : ℕ}
    (hδM : δ * star δ = (M : 𝓞 P.F)) (hpM : ¬ p ∣ M) (hp_q₁ : ¬ p ∣ P.q₁ s)
    (hp_disc : ¬ (p : ℤ) ∣ NumberField.discr k) {x : n → 𝔸f (P.E s)}
    (hx : ∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
      Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
        (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) :
    ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
      ((a ^ Fintype.card n • V.jetSeriesPi
          (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
            (t τ * T.σ (P.placeRow s τ)))
          (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
        (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i)) ((T.towerUnit s t).map ιₚ)) ^ M) *
        (H.map (valRingCp p).subtype).subst
          (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
            ((T.towerCoord s t y.1).map ιₚ)) := by
  classical
  have hp : p.Prime := Fact.out
  have hq : p.Coprime (P.q₁ s) := (Nat.Prime.coprime_iff_not_dvd hp).2 hp_q₁
  have hD : p.Coprime (NumberField.discr k).natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 fun h ↦ hp_disc (Int.natCast_dvd.2 h)
  have hMc : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd hp).2 hpM
  have hq_ne : P.q₁ s ≠ 0 := NeZero.ne _
  have hD_ne : (NumberField.discr k).natAbs ≠ 0 := ne_zero_of_coprime_rel hD
  have hN : p.Coprime (P.q₁ s * (NumberField.discr k).natAbs) := hq.mul_right hD
  obtain ⟨b₀, S₀, hb₀, hS₀⟩ := hT.exists_section
  have hN' : p.Coprime (P.q₁ s * (NumberField.discr k).natAbs * b₀) := hN.mul_right hb₀
  obtain ⟨F, hF_mem, hF, hF_theta, hF_val⟩ :=
    exists_frameVector S₀ (ne_zero_of_coprime_rel hb₀) V
  obtain ⟨J, _, y, cJ, hy, h_vac⟩ := exists_smul_vacElem_eq_sum (c₀ := a ^ card n)
    (norm_smul_vacElem_le_one ha) hN' hF_val hF_theta
  let δE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) δ
  have hx_mem : x ∈ integralAfter δE fun u ↦ ↑p ∈ u.asIdeal := fun i u hu ↦ hx i u hu
  choose γ m h_eq hm hγ using fun j : J ↦
    exists_rho_finiteImage_eq_and_coprime_mul_mem_rel hF_mem
      (add_mem hx_mem (mem_integralAfter_of_nsmul_mem_rel (δ := δE) hN' (hy j)))
  let K : ℕ := (∏ j : J, m j) * (P.q₁ s * (NumberField.discr k).natAbs)
  have hK : p.Coprime K := (Nat.Coprime.prod_right fun j _ ↦ hm j).mul_right hN
  have hK_ne : K ≠ 0 := ne_zero_of_coprime_rel hK
  -- The points by which the factors are translated are killed by `K δ`.
  have h_int (j : J) (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n) : ∃ e : 𝓞 P.F,
      (e : P.F) = (((K : 𝓞 P.F) * δ : 𝓞 P.F) : P.F) *
        (-(P.relTraceMap s (P.zetaFrame s i.1) (γ j i.2)) / (P.q₁ s : P.F)) := by
    obtain ⟨e, he⟩ := exists_integers_eq_discr_mul_trace_mul_star (hγ j i.2)
      (finiteImage_zetaFrame_mem i.1)
    obtain ⟨L, hL⟩ : ∃ L : ℕ, ∏ j' : J, m j' = m j * L :=
      Finset.dvd_prod_of_mem m (Finset.mem_univ j)
    refine ⟨-((L : 𝓞 P.F) * e), ?_⟩
    have h_tr : Algebra.trace P.F (P.E s)
        ((m j : P.E s) * ((δE : P.E s) * γ j i.2) * star (P.zetaFrame s i.1)) =
        (m j : P.F) * (δ : P.F) * P.relTraceMap s (P.zetaFrame s i.1) (γ j i.2) := by
      have h1 : (m j : P.E s) * ((δE : P.E s) * γ j i.2) * star (P.zetaFrame s i.1) =
          ((m j : P.F) * (δ : P.F)) • (star (P.zetaFrame s i.1) * γ j i.2) := by
        rw [Algebra.smul_def, map_mul, map_natCast]
        change (m j : P.E s) * (algebraMap P.F (P.E s) (δ : P.F) * γ j i.2) * _ = _
        ring
      rw [h1, map_smul, smul_eq_mul, relTraceMap]
    have hq' : (P.q₁ s : P.F) ≠ 0 := Nat.cast_ne_zero.2 hq_ne
    have hK_eq : (K : P.F) = (m j : P.F) * L * ((P.q₁ s : P.F) *
        ((NumberField.discr k).natAbs : P.F)) := by
      simp only [K, hL]
      push_cast
      ring
    have hc1 : ((-((L : 𝓞 P.F) * e) : 𝓞 P.F) : P.F) = -((L : P.F) * (e : P.F)) := by simp
    have hc2 : (((K : 𝓞 P.F) * δ : 𝓞 P.F) : P.F) = (K : P.F) * (δ : P.F) := by simp
    rw [hc1, hc2, he, h_tr, hK_eq]
    field_simp
  -- All translates lie in the module of multiples.
  let prof : P.Φ s → ℂ := fun τ ↦
    Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) * (t τ * T.σ (P.placeRow s τ))
  let Θ : MvPowerSeries (P.Φ s × n) ℂ_[p] :=
    (∏ i, atForm (T.U.map ιₚ) (frameForms (n := n) t K i) ^ (K * K)) ^ M
  let Msub : Submodule embValRing (𝒮 V) :=
    jetMultiples V prof (T.Yp p) T.constantCoeff_Yp (frameForms (n := n) t K) Θ
  have h_mem_j (j : J) : V.ϱ (finVec (x + y j)) F ∈ Msub := by
    rw [← h_eq j]
    exact jetSeriesPi_translate_frameVector_mem T S₀ hS₀ t hF_mem hF hδM hMc hK (γ j) (h_int j)
  have hf_mem : V.finHeisenbergOp x (a ^ card n • V.vacElem) ∈ Msub := by
    rw [h_vac, map_sum]
    refine sum_mem fun j _ ↦ ?_
    obtain ⟨c, hc⟩ := exists_finHeisenbergOp_rho_eq_smul_rel x (y j) F
    rw [(V.finHeisenbergOp x).map_smul_of_tower, hc]
    exact Msub.smul_mem (cJ j) (Msub.smul_mem c (h_mem_j j))
  obtain ⟨H₁, hH₁_mem, hH₁_eq⟩ := hf_mem
  -- Pass from `U (form) ^ K²` to `U (K form)`, at the cost of units of the ring.
  choose u hu_mem hu_eq using fun i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n ↦
    exists_atForm_U_pow_sq_eq T hT hK (frameForms (n := n) t K i)
  have hu_mem' (i : (Fin (P.q₁ s) × Fin (P.q₁ s)) × n) :
      u i ∈ formRing (T.Yp p) T.constantCoeff_Yp (frameForms (n := n) t K) :=
    formRing_le_of_forall_mem (μ' := fun _ : Unit ↦ frameForms (n := n) t K i)
      (fun _ ρ ↦ atForm_coord_mem_formRing i ρ) (hu_mem i)
  have hΘ : Θ = (∏ i, atForm (T.U.map ιₚ) (fun ρ x ↦ (K : ℂ_[p]) * frameForms t K i ρ x)) ^ M *
      (∏ i, u i) ^ M := by
    simp only [Θ, hu_eq, Finset.prod_mul_distrib, mul_pow]
  have hE_mem : (∏ i, u i) ^ M * H₁ ∈
      formRing (T.Yp p) T.constantCoeff_Yp (basisForms (n := n) t) :=
    formRing_le_of_forall_mem
      (fun i ρ ↦ atForm_coord_frameForms_mem T hT t (hq.mul_right hK) i ρ)
      (mul_mem (pow_mem (prod_mem fun i _ ↦ hu_mem' i) M) hH₁_mem)
  obtain ⟨H, hH⟩ := exists_eq_subst_towerCoord T t hE_mem
  refine ⟨H, ?_⟩
  have h_lhs : a ^ card n • V.jetSeriesPi prof (V.finHeisenbergOp x V.vacElem) =
      V.jetSeriesPi prof (V.finHeisenbergOp x (a ^ card n • V.vacElem)) := by
    rw [map_smul, map_smul]
  change MvPowerSeries.map ιₚ (a ^ card n • V.jetSeriesPi prof (V.finHeisenbergOp x V.vacElem)) = _
  rw [h_lhs, hH₁_eq, hΘ, mul_assoc, ← hH, Finset.prod_pow, prod_rename_towerUnit_eq T t hK_ne]

lemma _root_.ERH.HostTheta.constantCoeff_towerUnit_ne (T : ERH.HostTheta P) (s : ℕ)
    (t : P.Φ s → ℂ) : constantCoeff (T.towerUnit s t) ≠ 0 := by
  simp only [ERH.HostTheta.towerUnit, map_prod, map_pow]
  refine Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ ?_
  rw [constantCoeff_subst_of_constantCoeff_zero
    (hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries _)
    (fun ρ ↦ constantCoeff_linearSeries _)]
  exact T.constantCoeff_U

omit [Fintype n] [DecidableEq n] [Fact p.Prime] [PadicPlace p] in
/-- **The field `upper` of `ERH.ThetaModel`, in the shape of the field**, for a model whose unit
and coordinate series are the series of the tower of a host theta function `T` (descended to the
number field `K`), whose profile is `s_upper τ = t τ * T.σ (row of τ)`, and whose scalar `a` has
`p`-integral readings: it follows from the integrality of `T` at the good primes. The hypotheses
that remain are about the host field alone (`hT`) and about the scalar (`ha`, which is the field
`torsion_readings` of the same model). -/
theorem _root_.ERH.HostTheta.thetaModel_upper (T : ERH.HostTheta P) {s : ℕ} (t : P.Φ s → ℂ)
    (K : IntermediateField ℚ ℂ) {a : ℂ}
    (ha : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (a * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1)
    (U : MvPowerSeries (P.Φ s) K) (hU : U.map K.val.toRingHom = T.towerUnit s t)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K)
    (hX : ∀ τ : P.Φ s, (X τ).map K.val.toRingHom = T.towerCoord s t τ)
    (hT : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ P.q₁ s → p ≠ P.d →
      ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p) :
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
      (V : Space (P.E s) n ε) [V.IsStd] {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {δ : 𝓞 P.F} {M : ℕ}, M ≠ 0 → δ * star δ = (M : 𝓞 P.F) →
      ¬ p ∣ M → ¬ p ∣ P.q₁ s → p ≠ P.d → ¬ (p : ℤ) ∣ NumberField.discr k →
      ∀ {x : n → 𝔸f (P.E s)},
        (∀ (i : n) (w : FinPlace (P.E s)), ↑p ∈ w.asIdeal →
          Valued.v (evalAt w (algebraMap (P.E s) (𝔸f (P.E s))
            (algebraMap P.F (P.E s) (δ : P.F)) * x i)) ≤ 1) →
        ∃ H : MvPowerSeries (P.Φ s × n) (valRingCp p),
          ((a ^ Fintype.card n • V.jetSeriesPi
              (fun τ ↦ Φ τ (algebraMap P.F (P.E s) ((star δ : 𝓞 P.F) : P.F)) *
                (t τ * T.σ (P.placeRow s τ)))
              (V.finHeisenbergOp x V.vacElem)).map ιₚ) =
            (∏ i : n, (MvPowerSeries.rename (fun τ ↦ (τ, i))
              (U.map (ιₚ.comp K.val.toRingHom))) ^ M) *
            (H.map (valRingCp p).subtype).subst
              (fun y : P.Φ s × n ↦ MvPowerSeries.rename (fun τ' ↦ (τ', y.2))
                ((X y.1).map (ιₚ.comp K.val.toRingHom))) := by
  intro n _ _ ε V _ p _ _ δ M _ hδM hpM hp_q₁ hp_d hp_disc x hx
  have hU' : U.map (ιₚ.comp K.val.toRingHom) = (T.towerUnit s t).map (ιₚ : ℂ →+* ℂ_[p]) := by
    rw [← hU]
    ext d
    simp
  have hX' (τ : P.Φ s) : (X τ).map (ιₚ.comp K.val.toRingHom) =
      (T.towerCoord s t τ).map (ιₚ : ℂ →+* ℂ_[p]) := by
    rw [← hX]
    ext d
    simp
  obtain ⟨H, hH⟩ := T.upper (hT p hp_q₁ hp_d hp_disc) t (ha p) V hδM hpM hp_q₁ hp_disc hx
  exact ⟨H, by simp only [hU', hX']; exact hH⟩

omit [Fintype n] [DecidableEq n] [Fact p.Prime] [PadicPlace p] in
/-- **Caller.** `ERH.ThetaModel.ofPrimitiveOrdinaryCharts` with its argument `upper` supplied from
a host theta function: the model with profile `t τ * T.σ (row of τ)`, unit series `U` and
coordinate series `X` descending the series of the tower of `T` to `K`. The arguments that remain
open are `frame` and `level`. -/
noncomputable def _root_.ERH.ThetaModel.ofHostTheta (T : ERH.HostTheta P) {s : ℕ}
    (t : P.Φ s → ℂ) (ht : ∀ τ : P.Φ s, t τ ≠ 0)
    (K : IntermediateField ℚ ℂ) [NumberField K] {a : ℂ} (ha : P.IsVacuumScale s a)
    (v : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hv : v ≠ 0)
    (U : MvPowerSeries (P.Φ s) K) (hU : U.map K.val.toRingHom = T.towerUnit s t)
    (X : P.Φ s → MvPowerSeries (P.Φ s) K)
    (hX : ∀ τ : P.Φ s, (X τ).map K.val.toRingHom = T.towerCoord s t τ)
    (hJ : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (X i)).det)
    (Mc : ERH.VacuumDescent.CubicalFibreModel (AlgebraicGeometry.Spec (CommRingCat.of (𝓞 K))))
    (charts : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], SplitsCompletely (P.E s) p →
      Nonempty (ERH.VacuumDescent.OrdinaryFrameChart Mc (U.map (ιₚ.comp K.val.toRingHom))
        (fun j ↦ (X j).map (ιₚ.comp K.val.toRingHom))))
    (hT : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ¬ p ∣ P.q₁ s → p ≠ P.d →
      ¬ (p : ℤ) ∣ NumberField.discr k → T.IsIntegralAt p) :=
  fun frame level ↦
    ERH.ThetaModel.ofPrimitiveOrdinaryCharts K ha (fun τ ↦ t τ * T.σ (P.placeRow s τ))
      (fun τ ↦ mul_ne_zero (ht τ) (T.σ_ne _)) v hv U
      (fun h0 ↦ by
        have h1 := congrArg constantCoeff hU
        rw [constantCoeff_map, h0, map_zero] at h1
        exact T.constantCoeff_towerUnit_ne s t h1.symm)
      X
      (fun τ ↦ by
        have h1 := congrArg constantCoeff (hX τ)
        rw [constantCoeff_map, T.constantCoeff_towerCoord] at h1
        exact (map_eq_zero_iff K.val.toRingHom K.val.toRingHom.injective).1 h1)
      hJ Mc charts frame
      (T.thetaModel_upper t K (fun p _ _ x ↦ ha.norm_le_one p x) U hU X hX hT) level

omit [Fintype n] [DecidableEq n] [Fact p.Prime] [PadicPlace p] in
/-- **Descent of the series of the tower.** If the series `U` and the coordinates `Y` of the host
have coefficients in a subfield `K` of `ℂ` that contains the values of the profile `t` and the
conjugates of the `Φ τ (ζ ^ j)`, then the unit series and the coordinate series of the tower have
coefficients in `K`: these are the hypotheses `hU`, `hX` of `ERH.HostTheta.thetaModel_upper`. -/
theorem _root_.ERH.HostTheta.exists_towerSeries_descent (T : ERH.HostTheta P) (s : ℕ)
    (t : P.Φ s → ℂ) (K : IntermediateField ℚ ℂ)
    (U₀ : MvPowerSeries (InfinitePlace k) K) (hU₀ : U₀.map K.val.toRingHom = T.U)
    (Y₀ : InfinitePlace k → MvPowerSeries (InfinitePlace k) K)
    (hY₀ : ∀ ρ : InfinitePlace k, (Y₀ ρ).map K.val.toRingHom = T.Y ρ)
    (ht : ∀ τ : P.Φ s, t τ ∈ K)
    (hζ : ∀ (τ : P.Φ s) (j : ℕ), conj (Φ τ (P.ζ s ^ j)) ∈ K) :
    ∃ (U : MvPowerSeries (P.Φ s) K) (X : P.Φ s → MvPowerSeries (P.Φ s) K),
      U.map K.val.toRingHom = T.towerUnit s t ∧
      ∀ τ : P.Φ s, (X τ).map K.val.toRingHom = T.towerCoord s t τ := by
  -- A series over `K` at forms with coefficients in `K` is a series over `K`.
  have h_subst (S₀ : MvPowerSeries (InfinitePlace k) K) (c : InfinitePlace k → P.Φ s → ℂ)
      (hc : ∀ ρ τ, c ρ τ ∈ K) :
      (S₀.subst fun ρ : InfinitePlace k ↦ linearSeries fun τ : P.Φ s ↦ (⟨c ρ τ, hc ρ τ⟩ : K)).map
          K.val.toRingHom =
        (S₀.map K.val.toRingHom).subst fun ρ : InfinitePlace k ↦ linearSeries (c ρ) := by
    rw [MvPowerSeries.map_subst
      (hasSubst_of_constantCoeff_zero fun ρ ↦ constantCoeff_linearSeries _)]
    congr 1
    funext ρ
    simp [linearSeries, smul_eq_C_mul]
  have h_row (a : P.Φ s → ℂ) (ha : ∀ τ, a τ ∈ K) (j : ℕ) (ρ : InfinitePlace k) (τ : P.Φ s) :
      P.rowForm s a (P.ζ s ^ j) ρ τ ∈ K := by
    unfold rowForm
    split_ifs
    · exact mul_mem (ha τ) (hζ τ j)
    · exact zero_mem _
  have ht' : ∀ τ : P.Φ s, t τ / (P.q₁ s : ℂ) ∈ K := fun τ ↦ div_mem (ht τ) (natCast_mem K _)
  refine ⟨∏ j : Fin (P.q₁ s), (U₀.subst fun ρ : InfinitePlace k ↦ linearSeries fun τ : P.Φ s ↦
      (⟨_, h_row _ ht' j.val ρ τ⟩ : K)) ^ P.q₁ s,
    fun τ₀ ↦ (Y₀ (P.towerIndex s τ₀).1).subst fun ρ : InfinitePlace k ↦
      linearSeries fun τ : P.Φ s ↦ (⟨_, h_row t ht (P.towerIndex s τ₀).2.val ρ τ⟩ : K), ?_, ?_⟩
  · rw [ERH.HostTheta.towerUnit, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, h_subst, hU₀]
  · intro τ₀
    rw [ERH.HostTheta.towerCoord, h_subst, hY₀]

end Upper

end New.Parameters

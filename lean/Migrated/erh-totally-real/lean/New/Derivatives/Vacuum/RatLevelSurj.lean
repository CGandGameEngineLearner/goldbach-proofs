import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Lib.Shimura.ThetaNormality.NormalGeneration
import New.Derivatives.Field.HalfIdealTransport
import New.Derivatives.Vacuum.RatFieldThreeTangentBasis
import New.Derivatives.Vacuum.StandardDataProducts

/-!
# Prime-to-`p` 1-Copy Level-Prime Jet Surjectivity for `ERH.thetaModel_rat` (Field 3 Part 2)

For `P : Parameters ℚ`, `s : ℕ`, distinct split primes `p ≠ q` in `P.E s`, a prime ideal `𝔮` of
`𝓞 P.F` with `𝔮 * star 𝔮 = (q)` and `I_q = 𝔮 𝓞 (P.E s)`, and `3 * D + 2 ≤ min p q`:
1. Constructs the principally polarized lattice `(L_q, B_q)` (`L_q = realImage (I_q • 𝔞₀)`,
   `B_q = q⁻¹ • fockForm`) and `IsHermitianAction` by `R = 𝓞 (QuadField P.d)` with `β = star betaK`,
   proving `HasMultiplicativeNorm` and `HasGoodReduction` at `p` via
   `New.ThetaTori.hasMultiplicativeNorm_of_expanding` (using `c = π^m` with `(π) = 𝔭^h`).
2. Builds `C' : CMLattice P.d` (`C'.latticeModule = u • 𝔮`, `‖ιₚ (u / cmPeriod)‖ = 1`), extracts
   the normalized degree-1 theta function `Θ_q ∈ B_q.thetaSpace χ_q` (`thetaNorm = 1`, prime-to-`p`
   unit reading `γ₀`, degree-`< p` Taylor integrality on `(2 q₁)⁻¹ L_q`), and constructs the
   degree-3 `C'` Vandermonde sections `g_i` with unit Jacobian determinant.
3. Proves prime-to-`p` `d`-torsion detection, `s₀ ∈ H(3)` and `h ∈ H(q - 3 D)` with norm `1` at `0`,
   and the telescoping tangent-separation lemma giving `s_τ ∈ H(3)` with unit Jacobian determinant
   via `NormalGeneration.normBall_pow`.
4. Applies `LevelPrimeJetImage.map_jetTrunc_graded_eq_top_of_cubeMonomials` + Cramer inversion over
   `valRingCp p` to prove prime-to-`p` 1-copy Field 3 surjectivity.
-/

noncomputable section

namespace New.Parameters

open NumberField RingOfIntegers Ideal Complex ComplexConjugate Fintype Finset Submodule
open IsDedekindDomain.HeightOneSpectrum
open scoped Pointwise NNReal nonZeroDivisors

/-! ## Section 1: Valuation `padicValC`, principally polarized `(L_q, B_q)`, and good reduction -/

section GoodReductionLq

/-- The `p`-adic valuation on `ℂ` induced by `[PadicPlace p]`, valued in `ℝ≥0`. -/
def padicValC (p : ℕ) [Fact p.Prime] [PadicPlace p] : Valuation ℂ ℝ≥0 where
  toFun z := ‖ιₚ z‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' x y := by
    rw [map_add]
    exact_mod_cast IsUltrametricDist.norm_add_le_max (ιₚ x) (ιₚ y)

@[simp] lemma padicValC_apply {p : ℕ} [Fact p.Prime] [PadicPlace p] (z : ℂ) :
    (padicValC p z : ℝ) = ‖ιₚ z‖ := rfl

lemma padicValC_le_one_iff {p : ℕ} [Fact p.Prime] [PadicPlace p] (z : ℂ) :
    padicValC p z ≤ 1 ↔ ‖ιₚ z‖ ≤ 1 := by
  exact_mod_cast Iff.rfl

lemma padicValC_eq_one_iff {p : ℕ} [Fact p.Prime] [PadicPlace p] (z : ℂ) :
    padicValC p z = 1 ↔ ‖ιₚ z‖ = 1 := by
  rw [← NNReal.coe_inj, padicValC_apply, NNReal.coe_one]

lemma padicValC_lt_one_iff {p : ℕ} [Fact p.Prime] [PadicPlace p] (z : ℂ) :
    padicValC p z < 1 ↔ ‖ιₚ z‖ < 1 := by
  exact_mod_cast Iff.rfl

/-- Complex-conjugate ideal helper aliases (reusing `New.starIdeal` & `New.idealMulLattice` from
`StandardDataProducts.lean`). -/
lemma smul_mem_idealMulLattice_of_mem_ideal {E n : Type} [Field E] [CMType E] [WeilData E]
    {I : Ideal (𝓞 E)} {c : 𝓞 E} (hc : c ∈ I) {γ : n → E} (hγ : γ ∈ idealLattice E n) :
    (c : E) • γ ∈ idealMulLattice E n I := by
  intro i
  have hi : finiteImage γ i ∈ Ô E := mem_idealLattice.1 hγ i
  refine ⟨algebraMap (𝓞 E) (Ô E) c * ⟨finiteImage γ i, hi⟩,
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc), ?_⟩
  simp
  rfl

lemma smul_idealLattice_le_idealMulLattice {E n : Type} [Field E] [CMType E] [WeilData E]
    {I : Ideal (𝓞 E)} {q : ℕ} (hq : (q : 𝓞 E) ∈ I) :
    (q : E) • idealLattice E n ≤ idealMulLattice E n I := by
  rintro _ ⟨γ, hγ, rfl⟩
  have h1 := smul_mem_idealMulLattice_of_mem_ideal (E := E) (n := n) hq hγ
  simpa using h1

lemma mul_mem_idealMulLattice {E n : Type} [Field E] [CMType E] [WeilData E]
    {I : Ideal (𝓞 E)} (c : 𝓞 E) {γ : n → E} (hγ : γ ∈ idealMulLattice E n I) :
    (c : E) • γ ∈ idealMulLattice E n I := by
  intro i
  obtain ⟨a, ha, hax⟩ := hγ i
  refine ⟨algebraMap (𝓞 E) (Ô E) c * a, Ideal.mul_mem_left _ _ ha, ?_⟩
  simp [hax]
  rfl

/-- Real image of `idealMulLattice (P.E s) Unit I` in `ℂ^{P.Φ s × Unit}`. -/
def realIdealLattice (P : Parameters ℚ) (s : ℕ) (I : Ideal (𝓞 (P.E s))) :
    Submodule ℤ (P.Φ s × Unit → ℂ) :=
  ((idealMulLattice (P.E s) Unit I).map realImageHom).toIntSubmodule

lemma realIdealLattice_le_realLattice (P : Parameters ℚ) (s : ℕ) (I : Ideal (𝓞 (P.E s))) :
    realIdealLattice P s I ≤ realLattice (P.E s) Unit := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨γ, idealMulLattice_le_idealLattice I hγ, rfl⟩

lemma nsmul_realLattice_le_realIdealLattice (P : Parameters ℚ) (s : ℕ) {I : Ideal (𝓞 (P.E s))}
    {q : ℕ} (hq : (q : 𝓞 (P.E s)) ∈ I) :
    (q : ℤ) • realLattice (P.E s) Unit ≤ realIdealLattice P s I := by
  rintro _ ⟨x, ⟨γ, hγ, rfl⟩, rfl⟩
  refine ⟨(q : P.E s) • γ, smul_idealLattice_le_idealMulLattice hq ⟨γ, hγ, rfl⟩, ?_⟩
  ext ⟨τ, u⟩
  change Φ τ ((q : P.E s) * γ u) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ =
    (q : ℤ) • (Φ τ (γ u) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ)
  rw [map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_div_assoc]

/-- `realIdealLattice P s I` is a full-rank lattice whenever `(q : 𝓞 (P.E s)) ∈ I` with `q ≠ 0`. -/
lemma isFullRankLattice_realIdealLattice (P : Parameters ℚ) (s : ℕ) {I : Ideal (𝓞 (P.E s))}
    {q : ℕ} (hq_ne : q ≠ 0) (hq : (q : 𝓞 (P.E s)) ∈ I) :
    IsFullRankLattice (realIdealLattice P s I) := by
  have hle : realIdealLattice P s I ≤ realLattice (P.E s) Unit :=
    realIdealLattice_le_realLattice P s I
  have : DiscreteTopology (realIdealLattice P s I) :=
    DiscreteTopology.of_continuous_injective
      (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
      (Submodule.inclusion_injective hle)
  have : IsZLattice ℝ (realIdealLattice P s I) := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := realLattice (P.E s) Unit),
      Submodule.span_le]
    intro x hx
    have hqx : (q : ℝ) • x ∈ realIdealLattice P s I := by
      have h1 : (q : ℤ) • x ∈ realIdealLattice P s I :=
        nsmul_realLattice_le_realIdealLattice P s hq (Submodule.smul_mem_pointwise_smul x (q : ℤ) _ hx)
      have h2 : (q : ℝ) • x = (q : ℤ) • x := by
        ext i; simp [Complex.real_smul, zsmul_eq_mul]
      rwa [h2]
    have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq_ne
    have h_eq : x = (q : ℝ)⁻¹ • ((q : ℝ) • x) := by rw [smul_smul, inv_mul_cancel₀ hq_r, one_smul]
    rw [h_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hqx)
  infer_instance

/-- `m • L` is a full-rank lattice whenever `L` is a full-rank lattice and `m ≠ 0`. -/
lemma isFullRankLattice_nsmul {V : Type*} [FinComplexSpace V] (L : Submodule ℤ V)
    [IsFullRankLattice L] {m : ℕ} (hm : m ≠ 0) :
    IsFullRankLattice ((m : ℤ) • L) := by
  have hle : (m : ℤ) • L ≤ L := by
    rintro _ ⟨x, hx, rfl⟩; exact L.smul_mem (m : ℤ) hx
  have : DiscreteTopology ↥((m : ℤ) • L) :=
    DiscreteTopology.of_continuous_injective
      (f := Submodule.inclusion hle) (continuous_subtype_val.subtype_mk _)
      (Submodule.inclusion_injective hle)
  have : IsZLattice ℝ ((m : ℤ) • L) := by
    refine ⟨?_⟩
    rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := L), Submodule.span_le]
    intro x hx
    have hmx : (m : ℝ) • x ∈ (m : ℤ) • L := by
      have h1 : (m : ℤ) • x ∈ (m : ℤ) • L := Submodule.smul_mem_pointwise_smul x (m : ℤ) L hx
      have h2 : (m : ℝ) • x = (m : ℤ) • x := by
        rw [← Int.cast_natCast (R := ℝ), Int.cast_smul_eq_zsmul ℝ]
      rwa [h2]
    have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have h_eq : x = (m : ℝ)⁻¹ • ((m : ℝ) • x) := by rw [smul_smul, inv_mul_cancel₀ hm_r, one_smul]
    rw [h_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmx)
  infer_instance

/-- The scaled Hermitian form `B_q := q⁻¹ • fockForm` on `ℂ^{P.Φ s × Unit}`. -/
def scaledFockForm (P : Parameters ℚ) (s q : ℕ) (L : Submodule ℤ (P.Φ s × Unit → ℂ)) :
    ThetaTori.LatticeForm L :=
  ((q : ℝ)⁻¹ : ℝ) • fockForm (P.Φ s × Unit)

lemma scaledFockForm_apply (P : Parameters ℚ) (s q : ℕ) (L : Submodule ℤ (P.Φ s × Unit → ℂ))
    (u v : P.Φ s × Unit → ℂ) :
    scaledFockForm P s q L u v = ((q : ℝ)⁻¹ : ℝ) • (star u ⬝ᵥ v) := rfl

lemma riemannForm_scaledFockForm (P : Parameters ℚ) (s q : ℕ) (L : Submodule ℤ (P.Φ s × Unit → ℂ))
    (u v : P.Φ s × Unit → ℂ) :
    (scaledFockForm P s q L).riemannForm u v =
      (q : ℝ)⁻¹ * (fockForm (P.Φ s × Unit)).riemannForm u v := by
  change ((((q : ℝ)⁻¹ : ℝ) • (star u ⬝ᵥ v) - ((q : ℝ)⁻¹ : ℝ) • (star v ⬝ᵥ u)).im) / (2 * Real.pi) =
    (q : ℝ)⁻¹ * ((star u ⬝ᵥ v - star v ⬝ᵥ u).im / (2 * Real.pi))
  rw [← smul_sub, Complex.smul_im, smul_eq_mul, mul_div_assoc]

lemma nsmul_scaledFockForm (P : Parameters ℚ) (s : ℕ) {q : ℕ} (hq : q ≠ 0)
    (L : Submodule ℤ (P.Φ s × Unit → ℂ)) :
    (q : ℕ) • scaledFockForm P s q L = fockForm (P.Φ s × Unit) := by
  ext u v
  simp only [smul_apply, nsmul_eq_mul, scaledFockForm_apply, fockForm_apply,
    Complex.real_smul]
  have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hcast : (((q : ℝ)⁻¹ : ℝ) : ℂ) = (q : ℂ)⁻¹ := by push_cast; rfl
  rw [hcast, ← mul_assoc, mul_inv_cancel₀ hq_c, one_mul]

/-- The `𝓞 (QuadField P.d)` scalar action on `ℂ^{P.Φ s × Unit}`. -/
def quadIntAction (P : Parameters ℚ) (s : ℕ) :
    𝓞 (QuadField P.d) →+* (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) where
  toFun a := (((a : QuadField P.d) : ℂ) • ContinuousLinearMap.id ℂ (P.Φ s × Unit → ℂ))
  map_one' := by ext u x; simp
  map_mul' a b := by
    ext u x
    change (((a * b : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) * u x =
      (((a : QuadField P.d) : ℂ) * (((b : QuadField P.d) : ℂ) * u x))
    push_cast
    ring
  map_zero' := by ext u x; simp
  map_add' a b := by ext u x; simp [add_mul]

@[simp] lemma quadIntAction_apply (P : Parameters ℚ) (s : ℕ) (a : 𝓞 (QuadField P.d))
    (u : P.Φ s × Unit → ℂ) :
    quadIntAction P s a u = (((a : QuadField P.d) : ℂ) • u) := rfl

/-- The canonical multiplier `χ_q` of `B_q` with `β = star (betaK P.d)`, defined independently of
proof terms so typechecking never unfolds `IsHermitianAction`. -/
def scaledFockMultiplier (P : Parameters ℚ) (s q : ℕ) : (P.Φ s × Unit → ℂ) → ℂ :=
  ThetaTori.canonicalMultiplier (scaledFockForm P s q ⊥)
    (quadIntAction P s (star (QuadField.betaK P.d)))

/-- Equality `QuadField P.d = P.F` for `P : Parameters ℚ`. -/
lemma quadField_eq_F_rat (P : Parameters ℚ) : QuadField P.d = P.F := by
  have hle : QuadField P.d ≤ P.F := by
    rw [QuadField, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact P.I_mul_sqrt_d_mem_F_rat
  exact IntermediateField.eq_of_le_of_finrank_eq hle
    ((QuadField.finrank_eq_two P.d).trans P.finrank_rat_F.symm)

/-- Ring-of-integers element in `𝓞 (P.E s)` coming from `a : 𝓞 (QuadField P.d)`. -/
def quadIntToE (P : Parameters ℚ) (s : ℕ) (a : 𝓞 (QuadField P.d)) : 𝓞 (P.E s) :=
  algebraMap (𝓞 P.F) (𝓞 (P.E s))
    ⟨⟨((a : QuadField P.d) : ℂ), quadField_eq_F_rat P ▸ a.1.2⟩,
      (isIntegral_algebraMap_iff (B := ℂ)).1 (a.2.map (QuadField P.d).val.toRingHom.toIntAlgHom)⟩

lemma phi_quadIntToE (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) (a : 𝓞 (QuadField P.d)) :
    Φ τ (quadIntToE P s a : P.E s) = ((a : QuadField P.d) : ℂ) := by
  have h1 : (quadIntToE P s a : P.E s) =
      algebraMap P.F (P.E s) ⟨((a : QuadField P.d) : ℂ), quadField_eq_F_rat P ▸ a.1.2⟩ := rfl
  rw [h1, P.phi_algebraMap_F_rat]

lemma quadIntAction_realImage (P : Parameters ℚ) (s : ℕ) (a : 𝓞 (QuadField P.d))
    (γ : Unit → P.E s) :
    quadIntAction P s a (realImage γ) = realImage ((quadIntToE P s a : P.E s) • γ) := by
  ext ⟨τ, u⟩
  simp only [quadIntAction, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
    realImage_apply, map_mul, phi_quadIntToE]
  ring

/-- `ratRiemannForm γ₁ γ₂` is divisible by `q` whenever `γ₁, γ₂ ∈ idealMulLattice I` and
`I * starIdeal I = Ideal.span {q}`. -/
lemma exists_int_ratRiemannForm_eq_mul_of_mem_idealMulLattice (P : Parameters ℚ) (s : ℕ)
    {I : Ideal (𝓞 (P.E s))} {q : ℕ} (hq : q ≠ 0)
    (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 (P.E s))})
    {γ₁ γ₂ : Unit → P.E s}
    (h₁ : γ₁ ∈ idealMulLattice (P.E s) Unit I)
    (h₂ : γ₂ ∈ idealMulLattice (P.E s) Unit I) :
    ∃ n : ℤ, (fockForm (P.Φ s × Unit)).riemannForm (realImage γ₁) (realImage γ₂) = (q : ℝ) * n := by
  have hq_E : (q : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hq
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := h₁ ()
  obtain ⟨a₂, ha₂_mem, ha₂_eq⟩ := h₂ ()
  have hstar_a₂ : star a₂ ∈ (starIdeal I).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) := by
    have h_map : ∀ x ∈ I.map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))),
        star x ∈ (starIdeal I).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
        rw [star_add]; exact add_mem hu hv) (fun r u _ hu ↦ by
        rw [smul_eq_mul, star_mul']; exact Ideal.mul_mem_left _ _ hu) hx
      rintro _ ⟨c, hc, rfl⟩
      have hsc : star c ∈ starIdeal I := mem_starIdeal_iff.2 (by simpa using hc)
      have h_eq : star (algebraMap (𝓞 (P.E s)) (Ô (P.E s)) c) =
          algebraMap (𝓞 (P.E s)) (Ô (P.E s)) (star c) := by
        apply Subtype.ext
        change star (algebraMap (P.E s) (𝔸f (P.E s)) (c : P.E s)) =
          algebraMap (P.E s) (𝔸f (P.E s)) ((star c : 𝓞 (P.E s)) : P.E s)
        simp
      rw [h_eq]
      exact Ideal.mem_map_of_mem _ hsc
    exact h_map a₂ ha₂_mem
  have hprod_mem : star a₂ * a₁ ∈ (Ideal.span {(q : 𝓞 (P.E s))}).map
      (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) := by
    rw [← hIq, Ideal.map_mul, mul_comm]
    exact Ideal.mul_mem_mul hstar_a₂ ha₁_mem
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hprod_mem
  obtain ⟨r, hr⟩ := hprod_mem
  have h_phase : ratPhase ((q : P.E s)⁻¹ • γ₁) γ₂ = 1 := by
    rw [ratPhase_eq]
    have h_dot : star (finiteImage γ₂) ⬝ᵥ finiteImage ((q : P.E s)⁻¹ • γ₁) = (r : 𝔸f (P.E s)) := by
      simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, finiteImage_smul_apply,
        ← ha₁_eq, ← ha₂_eq]
      have hr_val := congrArg Subtype.val hr
      change star (a₂ : 𝔸f (P.E s)) * (a₁ : 𝔸f (P.E s)) =
        algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) * (r : 𝔸f (P.E s)) at hr_val
      have hq_inv : algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
          algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hq_E, map_one]
      calc star (a₂ : 𝔸f (P.E s)) * (algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ * (a₁ : 𝔸f (P.E s)))
          = algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
              (star (a₂ : 𝔸f (P.E s)) * (a₁ : 𝔸f (P.E s))) := by ring
        _ = algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
              (algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) * (r : 𝔸f (P.E s))) := by rw [hr_val]
        _ = (r : 𝔸f (P.E s)) := by rw [← mul_assoc, hq_inv, one_mul]
    rw [h_dot]
    exact stdLattice.selfDualAddChar_eq_one_of_mem r.2
  rw [ratPhase, Complex.exp_eq_one_iff] at h_phase
  obtain ⟨n, hn⟩ := h_phase
  refine ⟨n, ?_⟩
  have h_real : ratRiemannForm ((q : P.E s)⁻¹ • γ₁) γ₂ = (n : ℝ) := by
    have h1 : (ratRiemannForm ((q : P.E s)⁻¹ • γ₁) γ₂ : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ two_pi_I_ne_zero
      linear_combination hn
    exact_mod_cast h1
  have h_smul : realImage ((q : P.E s)⁻¹ • γ₁) = ((q : ℝ)⁻¹ : ℝ) • realImage γ₁ := by
    ext ⟨τ, u⟩
    simp only [realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    ring
  have h_rf : ratRiemannForm ((q : P.E s)⁻¹ • γ₁) γ₂ =
      (q : ℝ)⁻¹ * (fockForm (P.Φ s × Unit)).riemannForm (realImage γ₁) (realImage γ₂) := by
    rw [ratRiemannForm, h_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h_rf] at h_real
  have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  field_simp [hq_r] at h_real ⊢
  linarith

/-- `IsHermitianAction` of `R = 𝓞 (QuadField P.d)` on `(L_q, B_q)` with `β = star (betaK P.d)`. -/
lemma isHermitianAction_scaledFockForm (P : Parameters ℚ) (s : ℕ)
    {I : Ideal (𝓞 (P.E s))} {q : ℕ} (hq_pos : 0 < q)
    (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 (P.E s))}) :
    ThetaTori.IsHermitianAction (realIdealLattice P s I)
      (scaledFockForm P s q (realIdealLattice P s I)) (quadIntAction P s)
      (star (QuadField.betaK P.d)) where
  map_mem a := by
    rintro _ ⟨γ, hγ, rfl⟩
    change quadIntAction P s a (realImage γ) ∈ realIdealLattice P s I
    rw [quadIntAction_realImage]
    exact ⟨_, mul_mem_idealMulLattice _ hγ, rfl⟩
  conj_symm x y := by
    rw [scaledFockForm_apply, scaledFockForm_apply, Complex.real_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    congr 1
    simp [dotProduct, map_sum, mul_comm]
  pos x hx := by
    rw [scaledFockForm_apply, Complex.smul_re, smul_eq_mul]
    exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hq_pos))
      (by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
        simpa [dotProduct, normSq_apply] using
          Finset.sum_pos' (fun j _ ↦ normSq_nonneg (x j)) ⟨i, Finset.mem_univ i, normSq_pos.2 hi⟩)
  adjoint a x y := by
    rw [scaledFockForm_apply, scaledFockForm_apply]
    have hstar : (((star a : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) =
        star (((a : QuadField P.d) : ℂ)) :=
      map_star_complex (QuadField P.d).val.toRingHom (a : QuadField P.d)
    change ((q : ℝ)⁻¹ : ℝ) • (star ((((a : QuadField P.d) : ℂ) • x)) ⬝ᵥ y) =
      ((q : ℝ)⁻¹ : ℝ) • (star x ⬝ᵥ ((((star a : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) • y))
    rw [hstar, star_smul, smul_dotProduct, dotProduct_smul]
  riemannForm_integral := by
    rintro _ ⟨γ₁, h₁, rfl⟩ _ ⟨γ₂, h₂, rfl⟩
    obtain ⟨n, hn⟩ := exists_int_ratRiemannForm_eq_mul_of_mem_idealMulLattice P s hq_pos.ne' hIq h₁ h₂
    refine ⟨n, ?_⟩
    have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq_pos.ne'
    change (scaledFockForm P s q (realIdealLattice P s I)).riemannForm (realImage γ₁) (realImage γ₂) = _
    rw [riemannForm_scaledFockForm, hn, inv_mul_cancel_left₀ hq_r]
  star_eq_one_sub := by
    rw [star_star]
    apply Subtype.ext
    apply (QuadField P.d).val.injective
    change ((QuadField.betaK P.d : QuadField P.d) : ℂ) =
      1 - ((star (QuadField.betaK P.d) : QuadField P.d) : ℂ)
    have hstar : ((star (QuadField.betaK P.d) : QuadField P.d) : ℂ) =
        conj (((QuadField.betaK P.d : QuadField P.d) : ℂ)) :=
      map_star_complex (QuadField P.d).val.toRingHom _
    rw [hstar]
    change quadGen P.d = 1 - conj (quadGen P.d)
    simp only [quadGen, map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring

/-- The canonical multiplier `scaledFockMultiplier P s q` raised to the `q`-th power
agrees with `(semichar (finiteImage γ))⁻¹` on `realImage γ`. -/
lemma scaledFockMultiplier_pow_q_eq_inv_semichar (P : Parameters ℚ) (s : ℕ)
    {q : ℕ} (hq_pos : 0 < q) (γ : Unit → P.E s) :
    scaledFockMultiplier P s q (realImage γ) ^ q =
      (stdLattice.semichar (finiteImage γ))⁻¹ := by
  have h_star_beta : (((star (QuadField.betaK P.d) : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) =
      conj (quadGen P.d) :=
    map_star_complex (QuadField P.d).val.toRingHom (QuadField.betaK P.d : QuadField P.d)
  have h_rf_q : (q : ℂ) * ((scaledFockForm P s q ⊥).riemannForm
        (quadIntAction P s (star (QuadField.betaK P.d)) (realImage γ)) (realImage γ) : ℂ) =
      ((fockForm (P.Φ s × Unit)).riemannForm
        (quadIntAction P s (star (QuadField.betaK P.d)) (realImage γ)) (realImage γ) : ℂ) := by
    rw [riemannForm_scaledFockForm]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), one_mul]
  rw [scaledFockMultiplier, ThetaTori.canonicalMultiplier, ← Complex.exp_nat_mul]
  have h_exp_eq : (q : ℂ) * (Real.pi * Complex.I *
      ((scaledFockForm P s q ⊥).riemannForm
        (quadIntAction P s (star (QuadField.betaK P.d)) (realImage γ)) (realImage γ) : ℂ)) =
      Real.pi * Complex.I * ((fockForm (P.Φ s × Unit)).riemannForm
        (quadIntAction P s (star (QuadField.betaK P.d)) (realImage γ)) (realImage γ) : ℂ) := by
    linear_combination (Real.pi * Complex.I) * h_rf_q
  rw [h_exp_eq]
  refine canonicalMultiplier_realImage (b := quadIntAction P s (star (QuadField.betaK P.d)))
    (fun u x ↦ ?_) γ
  change (((star (QuadField.betaK P.d) : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) * u x =
    conj (Φ x.1 (WeilData.traceOne : P.E s)) * u x
  rw [h_star_beta, P.traceOne_eq_betaFInE, P.phi_betaFInE_rat]
  rfl

/-- **Exact degree-`q` transfer to `IsThetaFunction (idealMulLattice I)`:**
every `F ∈ (q • B_q).thetaSpace (L := L_q) (scaledFockMultiplier P s q ^ q)` satisfies
`IsThetaFunction (idealMulLattice (P.E s) Unit I) F`! -/
lemma isThetaFunction_of_mem_thetaSpace_pow_q (P : Parameters ℚ) (s : ℕ)
    {I : Ideal (𝓞 (P.E s))} {q : ℕ} (hq_pos : 0 < q)
    {F : (P.Φ s × Unit → ℂ) → ℂ}
    (hF : F ∈ ((q : ℕ) • scaledFockForm P s q (realIdealLattice P s I)).thetaSpace
      (scaledFockMultiplier P s q ^ q)) :
    IsThetaFunction (idealMulLattice (P.E s) Unit I) F := by
  refine ⟨hF.1, fun γ hγ ↦ ?_⟩
  ext z
  have hl_mem : realImage γ ∈ realIdealLattice P s I := ⟨γ, hγ, rfl⟩
  have h_per := hF.2 (realImage γ) hl_mem z
  have h_qB_apply (u v : P.Φ s × Unit → ℂ) :
      ((q : ℕ) • scaledFockForm P s q (realIdealLattice P s I)) u v =
        fockForm (P.Φ s × Unit) u v := by
    rw [nsmul_scaledFockForm P s hq_pos.ne']
  rw [h_qB_apply, h_qB_apply] at h_per
  have h_chi : (scaledFockMultiplier P s q ^ q) (realImage γ) =
      (stdLattice.semichar (finiteImage γ))⁻¹ := by
    rw [Pi.pow_apply]
    exact scaledFockMultiplier_pow_q_eq_inv_semichar P s hq_pos γ
  rw [h_chi] at h_per
  have h_semi_ne : stdLattice.semichar (finiteImage γ) ≠ 0 := by
    rw [semichar_finiteImage_eq_exp]
    exact Complex.exp_ne_zero _
  change stdLattice.semichar (finiteImage γ) *
      (Complex.exp (-(fockForm (P.Φ s × Unit) (realImage γ) z +
        fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) / 2)) *
        F (z + realImage γ)) = F z
  rw [h_per]
  set s_ch : ℂ := stdLattice.semichar (finiteImage γ)
  set w_exp : ℂ := fockForm (P.Φ s × Unit) (realImage γ) z +
    fockForm (P.Φ s × Unit) (realImage γ) (realImage γ) / 2
  have h_exp : Complex.exp (-w_exp) * Complex.exp w_exp = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc s_ch * (Complex.exp (-w_exp) * (s_ch⁻¹ * Complex.exp w_exp * F z))
      = (s_ch * s_ch⁻¹) * (Complex.exp (-w_exp) * Complex.exp w_exp) * F z := by ring
    _ = F z := by rw [mul_inv_cancel₀ h_semi_ne, h_exp, one_mul, one_mul]

/-- The dual lattice of `realIdealLattice P s I` for `scaledFockForm P s q` equals
`realIdealLattice P s I` (`B_q` is a principal polarization on `L_q`). -/
lemma dualLattice_scaledFockForm_eq_self (P : Parameters ℚ) (s : ℕ)
    {I : Ideal (𝓞 (P.E s))} {q : ℕ} (hq_pos : 0 < q)
    (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 (P.E s))}) :
    (scaledFockForm P s q (realIdealLattice P s I)).dualLattice = realIdealLattice P s I := by
  have h_herm := isHermitianAction_scaledFockForm P s hq_pos hIq
  have h_le_dual : realIdealLattice P s I ≤
      (scaledFockForm P s q (realIdealLattice P s I)).dualLattice :=
    h_herm.isAppellHumbert.le_dualLattice
  apply le_antisymm _ h_le_dual
  intro x hx
  have hq_mem : (q : 𝓞 (P.E s)) ∈ I := by
    have h_le : Ideal.span {(q : 𝓞 (P.E s))} ≤ I := by
      rw [← hIq]; exact Ideal.mul_le_left (I := I) (J := starIdeal I)
    exact h_le (Ideal.subset_span rfl)
  have h_qx_dual : ∀ γ₀ ∈ idealLattice (P.E s) Unit,
      ∃ n : ℤ, (fockForm (P.Φ s × Unit)).riemannForm x (realImage γ₀) = n := by
    intro γ₀ hγ₀
    have hqγ₀ : (q : P.E s) • γ₀ ∈ idealMulLattice (P.E s) Unit I :=
      smul_idealLattice_le_idealMulLattice hq_mem ⟨γ₀, hγ₀, rfl⟩
    obtain ⟨n, hn⟩ := hx (realImage ((q : P.E s) • γ₀)) ⟨_, hqγ₀, rfl⟩
    refine ⟨n, ?_⟩
    have h_smul : realImage ((q : P.E s) • γ₀) = (q : ℝ) • realImage γ₀ := by
      ext ⟨τ, u⟩
      simp only [realImage_apply, Pi.smul_apply, map_mul, map_natCast, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_natCast]
      exact mul_div_assoc _ _ _
    have h_rf : (scaledFockForm P s q (realIdealLattice P s I)).riemannForm x
        (realImage ((q : P.E s) • γ₀)) =
        (fockForm (P.Φ s × Unit)).riemannForm x (realImage γ₀) := by
      rw [h_smul, map_smul, smul_eq_mul, riemannForm_scaledFockForm, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), one_mul]
    rwa [← h_rf]
  have hx_real : x ∈ realLattice (P.E s) Unit := by
    have h_dual_eq : RealComplexForm.dualLattice (L := realLattice (P.E s) Unit)
        (fockForm (P.Φ s × Unit)) = realLattice (P.E s) Unit := by
      apply le_antisymm
      · intro y hy
        have : IsPosRiemann (fockForm (P.Φ s × Unit)) := isPosRiemann_fockForm
        have h_AH : IsAppellHumbert (L := realLattice (P.E s) Unit) (fockForm (P.Φ s × Unit))
            (ThetaTori.canonicalMultiplier (fockForm (P.Φ s × Unit))
              (quadIntAction P s (star (QuadField.betaK P.d)))) := by
          have h1 := isHermitianAction_scaledFockForm P s one_pos
            (I := ⊤) (by rw [Ideal.top_mul, Nat.cast_one, Ideal.span_singleton_one]; ext a; simp [mem_starIdeal_iff])
          have h_L : realIdealLattice P s ⊤ = realLattice (P.E s) Unit := by
            ext z
            change (∃ γ ∈ idealMulLattice (P.E s) Unit ⊤, realImage γ = z) ↔
              (∃ γ ∈ idealLattice (P.E s) Unit, realImage γ = z)
            refine exists_congr fun γ ↦ and_congr_left fun _ ↦ ?_
            constructor
            · exact fun h ↦ idealMulLattice_le_idealLattice ⊤ h
            · intro h i
              refine ⟨⟨finiteImage γ i, mem_idealLattice.1 h i⟩, ?_, rfl⟩
              rw [Ideal.map_top]; exact Submodule.mem_top
          have h_B : scaledFockForm P s 1 (realIdealLattice P s ⊤) = fockForm (P.Φ s × Unit) := by
            simpa using nsmul_scaledFockForm P s one_ne_zero (realIdealLattice P s ⊤)
          rw [← h_L, ← h_B]
          exact h1.isAppellHumbert
        obtain ⟨m, hm_ne, hm_mem⟩ := h_AH.exists_nsmul_mem_of_mem_dualLattice
        obtain ⟨γ₀, hγ₀, hmy⟩ := hm_mem y hy
        let γ : Unit → P.E s := (m : P.E s)⁻¹ • γ₀
        have hy_eq : realImage γ = y := by
          have h1 : (m : ℝ) • realImage γ = (m : ℝ) • y := by
            have h2 : (m : ℝ) • realImage γ = realImage γ₀ := by
              ext ⟨τ, u⟩
              simp only [γ, realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
                map_natCast, Complex.real_smul, Complex.ofReal_natCast]
              have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm_ne
              field_simp [hm_c]
            have hmy' : realImage γ₀ = (m : ℝ) • y := by
              change realImage γ₀ = m • y at hmy
              rw [hmy]; ext i; simp [Complex.real_smul]
            rw [h2, hmy']
          exact smul_right_injective _ (Nat.cast_ne_zero.2 hm_ne) h1
        refine ⟨γ, mem_idealLattice_iff_ratPhase.2 fun γ' hγ' ↦ ?_, hy_eq⟩
        obtain ⟨n, hn⟩ := hy (realImage γ') ⟨γ', hγ', rfl⟩
        rw [ratPhase, ratRiemannForm, hy_eq, hn]
        simp [mul_comm _ (n : ℂ)]
      · intro y ⟨γ, hγ, hy_eq⟩ z ⟨γ', hγ', hz_eq⟩
        have hph : ratPhase γ γ' = 1 := mem_idealLattice_iff_ratPhase.1 hγ γ' hγ'
        rw [ratPhase, Complex.exp_eq_one_iff] at hph
        obtain ⟨n, hn⟩ := hph
        refine ⟨n, ?_⟩
        rw [← hy_eq, ← hz_eq]
        have h1 : (ratRiemannForm γ γ' : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ two_pi_I_ne_zero; linear_combination hn
        exact_mod_cast h1
    rw [← h_dual_eq]
    rintro _ ⟨γ₀, hγ₀, rfl⟩
    exact h_qx_dual γ₀ hγ₀
  obtain ⟨γ, hγ_lat, hx_eq⟩ := hx_real
  have hx_eq' : realImage γ = x := hx_eq
  subst hx_eq'
  refine ⟨γ, ?_, rfl⟩
  intro u
  have hu : u = () := Subsingleton.elim u ()
  subst hu
  have h_mem_qO (c : 𝓞 (P.E s)) (hc : c ∈ I) :
      algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
        (algebraMap (P.E s) (𝔸f (P.E s)) (star c : P.E s) * finiteImage γ ()) ∈ Ô (P.E s) := by
    have h_test : ∀ z ∈ stdLattice (P.E s) Unit,
        stdLattice.selfDualAddChar (P.E s) (star z ⬝ᵥ fun _ : Unit ↦
          algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
            (algebraMap (P.E s) (𝔸f (P.E s)) (star c : P.E s) * finiteImage γ ())) = 1 := by
      have h_closed : IsClosed {z : Unit → 𝔸f (P.E s) |
          z ∈ stdLattice (P.E s) Unit →
            stdLattice.selfDualAddChar (P.E s) (star z ⬝ᵥ fun _ : Unit ↦
              algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
                (algebraMap (P.E s) (𝔸f (P.E s)) (star c : P.E s) * finiteImage γ ())) = 1} :=
        isClosed_imp stdLattice.isOpen_stdLattice (isClosed_eq (by fun_prop) continuous_const)
      refine fun z hz ↦ denseRange_finiteImage.induction_on z h_closed ?_ hz
      intro γ₀ hγ₀_std
      have hγ₀ : γ₀ ∈ idealLattice (P.E s) Unit := mem_idealLattice.2 hγ₀_std
      have hcγ₀ : (c : P.E s) • γ₀ ∈ idealMulLattice (P.E s) Unit I :=
        smul_mem_idealMulLattice_of_mem_ideal hc hγ₀
      obtain ⟨n, hn⟩ := hx (realImage ((c : P.E s) • γ₀)) ⟨_, hcγ₀, rfl⟩
      have h_rf : (q : ℝ)⁻¹ * ratRiemannForm γ ((c : P.E s) • γ₀) = n := by
        simpa [riemannForm_scaledFockForm, ratRiemannForm] using hn
      have h_ph : ratPhase ((q : P.E s)⁻¹ • γ) ((c : P.E s) • γ₀) = 1 := by
        rw [ratPhase]
        have h_smul : realImage ((q : P.E s)⁻¹ • γ) = ((q : ℝ)⁻¹ : ℝ) • realImage γ := by
          ext ⟨τ, _⟩
          simp only [realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast,
            Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
          ring
        have h1 : ratRiemannForm ((q : P.E s)⁻¹ • γ) ((c : P.E s) • γ₀) = n := by
          rw [ratRiemannForm, h_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact h_rf
        rw [h1]
        simp [mul_comm _ (n : ℂ)]
      rw [ratPhase_eq] at h_ph
      convert h_ph using 2
      have h_st_c : star (algebraMap (P.E s) (𝔸f (P.E s)) (c : P.E s)) =
          algebraMap (P.E s) (𝔸f (P.E s)) (star c : P.E s) := by simp
      simp only [dotProduct, Fintype.sum_unique, Pi.star_apply, finiteImage_smul_apply,
        star_mul', h_st_c]
      ring
    have h_vec : (fun _ : Unit ↦ algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
        (algebraMap (P.E s) (𝔸f (P.E s)) (star c : P.E s) * finiteImage γ ())) ∈ stdLattice (P.E s) Unit :=
      stdLattice.mem_stdLattice_iff_selfDualAddChar.2 h_test
    exact h_vec ()
  have h_one_mem : (q : 𝓞 (P.E s)) ∈ I * starIdeal I := by
    rw [hIq]; exact Ideal.subset_span rfl
  let xO : Ô (P.E s) := ⟨finiteImage γ (), mem_idealLattice.1 hγ_lat ()⟩
  refine ⟨xO, ?_, rfl⟩
  have h_gen : ∀ y ∈ I * starIdeal I,
      algebraMap (𝓞 (P.E s)) (Ô (P.E s)) y * xO ∈
        (Ideal.span {(q : 𝓞 (P.E s))}).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) *
          I.map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have hb' : star b ∈ I := mem_starIdeal_iff.1 hb
      let t : Ô (P.E s) := ⟨algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
          (algebraMap (P.E s) (𝔸f (P.E s)) ((star (star b) : 𝓞 (P.E s)) : P.E s) * finiteImage γ ()),
        h_mem_qO (star b) hb'⟩
      have h_eq : algebraMap (𝓞 (P.E s)) (Ô (P.E s)) (a * b) * xO =
          algebraMap (𝓞 (P.E s)) (Ô (P.E s)) (q : 𝓞 (P.E s)) *
            (algebraMap (𝓞 (P.E s)) (Ô (P.E s)) a * t) := by
        apply Subtype.ext
        have h_coe (r : 𝓞 (P.E s)) : ((algebraMap (𝓞 (P.E s)) (Ô (P.E s)) r : Ô (P.E s)) : 𝔸f (P.E s)) =
            algebraMap (P.E s) (𝔸f (P.E s)) (r : P.E s) := rfl
        simp only [Subring.coe_mul, h_coe, xO, t, star_star]
        have hq_mul : algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) *
            algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), map_one]
        have h_ab : ((a * b : 𝓞 (P.E s)) : P.E s) = (a : P.E s) * (b : P.E s) := rfl
        have h_qc : ((q : 𝓞 (P.E s)) : P.E s) = (q : P.E s) := by simp
        rw [h_ab, map_mul, h_qc]
        calc algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) *
              algebraMap (P.E s) (𝔸f (P.E s)) (b : P.E s) * finiteImage γ ()
            = 1 * (algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) *
                (algebraMap (P.E s) (𝔸f (P.E s)) (b : P.E s) * finiteImage γ ())) := by ring
          _ = _ := by rw [← hq_mul]; ring
      rw [h_eq]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
        (Ideal.mul_mem_right t _ (Ideal.mem_map_of_mem _ ha))
    · intro a b ha hb
      rw [map_add, add_mul]
      exact add_mem ha hb
  have hq_prod := h_gen (q : 𝓞 (P.E s)) h_one_mem
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_mul] at hq_prod
  obtain ⟨w, hw_mem, hw_eq⟩ := hq_prod
  have hw_eq_x : w = xO := by
    apply Subtype.ext
    have hval := congrArg Subtype.val hw_eq
    change algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) * (w : 𝔸f (P.E s)) =
      algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) * finiteImage γ () at hval
    have h_mul := congrArg (algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ * ·) hval
    have hq_inv : algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
        algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'), map_one]
    simpa only [← mul_assoc, hq_inv, one_mul] using h_mul
  rwa [← hw_eq_x]

/-- Helper: if `SplitsCompletely (P.E s) p`, then `p ≠ 2` and `p ≠ P.d`. -/
lemma splitsCompletely_ne_two_and_ne_d (P : Parameters ℚ) (s : ℕ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hsplit : SplitsCompletely (P.E s) p) :
    p ≠ 2 ∧ p ≠ P.d := by
  let w₀ : FinPlace (P.E s) := placeOfEmb (ιₚ.comp (Φ (P.basePlaceE s)))
  have hp_w₀ : (p : 𝓞 (P.E s)) ∈ w₀.asIdeal := natCast_mem_placeOfEmb _
  have hp_not_sq : (p : 𝓞 (P.E s)) ∉ w₀.asIdeal ^ 2 := (hsplit w₀ hp_w₀).2
  refine ⟨?_, ?_⟩
  · intro h2
    subst h2
    have h4_dvd : 4 ∣ P.q₁ s :=
      (show 4 ∣ 18480 by decide).trans (P.dvd_18480.trans (dvd_mul_right _ _))
    obtain ⟨m, hm⟩ := h4_dvd
    let i_int : 𝓞 (P.E s) := P.zetaInt s ^ m
    have hi_pow4 : i_int ^ 4 = 1 := by
      apply Subtype.ext
      change (P.ζ s ^ m) ^ 4 = 1
      rw [← pow_mul, mul_comm, ← hm, P.isPrimitiveRoot_zeta.pow_eq_one]
    have hi_sq_ne : i_int ^ 2 ≠ 1 := by
      intro h1
      have h1' : P.ζ s ^ (2 * m) = 1 := by
        have := congrArg Subtype.val h1
        change (P.ζ s ^ m) ^ 2 = 1 at this
        rwa [← pow_mul, mul_comm] at this
      have hd : P.q₁ s ∣ 2 * m := P.isPrimitiveRoot_zeta.dvd_of_pow_eq_one (2 * m) h1'
      have hm_pos : 0 < m := by have hq : 0 < P.q₁ s := NeZero.pos (P.q₁ s); omega
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    have hi_sq : i_int ^ 2 = -1 := by
      have h0 : (i_int ^ 2 - 1) * (i_int ^ 2 + 1) = 0 := by linear_combination hi_pow4
      rcases mul_eq_zero.1 h0 with h1 | h2
      · exact absurd (sub_eq_zero.1 h1) hi_sq_ne
      · exact eq_neg_of_add_eq_zero_left h2
    have h_sq_eq : (1 - i_int) ^ 2 = -(2 : 𝓞 (P.E s)) * i_int := by
      calc (1 - i_int) ^ 2 = 1 - 2 * i_int + i_int ^ 2 := by ring
        _ = 1 - 2 * i_int + (-1) := by rw [hi_sq]
        _ = -(2 : 𝓞 (P.E s)) * i_int := by ring
    have h_1i_mem : 1 - i_int ∈ w₀.asIdeal := by
      apply w₀.isPrime.mem_of_pow_mem 2
      rw [h_sq_eq, neg_mul]
      exact w₀.asIdeal.neg_mem (w₀.asIdeal.mul_mem_right i_int hp_w₀)
    have h2_sq : (2 : 𝓞 (P.E s)) ∈ w₀.asIdeal ^ 2 := by
      have h2_eq : (2 : 𝓞 (P.E s)) = (1 - i_int) ^ 2 * i_int := by
        rw [h_sq_eq]
        calc (2 : 𝓞 (P.E s)) = -(2 : 𝓞 (P.E s)) * i_int ^ 2 := by rw [hi_sq]; ring
          _ = -(2 : 𝓞 (P.E s)) * i_int * i_int := by ring
      rw [h2_eq, sq, sq]
      exact Ideal.mul_mem_right i_int _ (Ideal.mul_mem_mul h_1i_mem h_1i_mem)
    exact hp_not_sq h2_sq
  · intro hpd_eq
    have h_rE_sq : P.rEInt s ^ 2 = -(P.d : 𝓞 (P.E s)) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 (P.E s)) (P.E s)
      rw [map_pow, map_neg, map_natCast,
        show algebraMap (𝓞 (P.E s)) (P.E s) (P.rEInt s) = P.rE s from P.coe_rEInt,
        Parameters.rE, ← map_pow, P.rF_sq, map_neg]
      congr 1
      have hδ : (P.δ : ℚ) = (P.d : ℚ) := by
        have h1 := congrArg (algebraMap (𝓞 ℚ) ℚ) P.δ_eq_d_rat
        simpa using h1
      rw [show (P.δ : ℚ) = (P.d : ℚ) from hδ]
      simp only [map_natCast]
    have h_rE_mem : P.rEInt s ∈ w₀.asIdeal := by
      apply w₀.isPrime.mem_of_pow_mem 2
      rw [h_rE_sq, ← hpd_eq]
      exact w₀.asIdeal.neg_mem hp_w₀
    have h_p_sq : (p : 𝓞 (P.E s)) ∈ w₀.asIdeal ^ 2 := by
      rw [hpd_eq, show (P.d : 𝓞 (P.E s)) = -(P.rEInt s ^ 2) by rw [h_rE_sq, neg_neg], sq, sq]
      exact (w₀.asIdeal * w₀.asIdeal).neg_mem (Ideal.mul_mem_mul h_rE_mem h_rE_mem)
    exact hp_not_sq h_p_sq

/-- **Expanding element `π ∈ 𝓞 (QuadField P.d)` at a split prime `p` (`SplitsCompletely (P.E s) p`):**
produces `h > 0` and `π : 𝓞 (QuadField P.d)` with `¬ IsUnit π`, `IsCoprime π (star π)`,
`π ∣ p ^ h`, `‖ιₚ (star π : ℂ)‖ = 1`, and `1 < ‖(π : ℂ)‖`. -/
lemma exists_expanding_quadInt_of_splitsCompletely (P : Parameters ℚ) (s : ℕ) {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] (hsplit : SplitsCompletely (P.E s) p) :
    ∃ (π : 𝓞 (QuadField P.d)) (h : ℕ), 0 < h ∧ ¬ IsUnit π ∧ IsCoprime π (star π) ∧
      π ∣ (p : 𝓞 (QuadField P.d)) ^ h ∧ ‖ιₚ ((star π : QuadField P.d) : ℂ)‖ = 1 ∧
      1 < ‖((π : QuadField P.d) : ℂ)‖ := by
  classical
  obtain ⟨hp2, hpd⟩ := splitsCompletely_ne_two_and_ne_d P s hsplit
  let wQ : FinPlace (QuadField P.d) := placeOfEmb (ιₚ.comp (QuadField P.d).val.toRingHom)
  let 𝔭 : Ideal (𝓞 (QuadField P.d)) := wQ.asIdeal
  have hp_mem : (p : 𝓞 (QuadField P.d)) ∈ 𝔭 := natCast_mem_placeOfEmb _
  have h_cop_p : 𝔭 ⊔ starIdeal 𝔭 = ⊤ := by
    have h_ne : 𝔭 ≠ starIdeal 𝔭 := by
      intro h_eq
      let wE : FinPlace (P.E s) := placeOfEmb (ιₚ.comp (Φ (P.basePlaceE s)))
      have hp_wE : (p : 𝓞 (P.E s)) ∈ wE.asIdeal := natCast_mem_placeOfEmb _
      have h_card : Fintype.card (𝓞 (P.E s) ⧸ wE.asIdeal) = p := by
        have h1 : Fintype.card (𝓞 (P.E s) ⧸ wE.asIdeal) = wE.asIdeal.absNorm := by
          rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
        rw [h1]
        exact (hsplit wE hp_wE).1
      have h_char : CharP (𝓞 (P.E s) ⧸ wE.asIdeal) p := by
        refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
        rw [← map_natCast (Ideal.Quotient.mk wE.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
        exact hp_wE
      have h_surj : Function.Surjective (Int.castRingHom (𝓞 (P.E s) ⧸ wE.asIdeal)) := by
        let f : ZMod p →+* (𝓞 (P.E s) ⧸ wE.asIdeal) := ZMod.castHom dvd_rfl _
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by rw [ZMod.card, h_card]⟩
        intro y
        obtain ⟨x, rfl⟩ := hf_bij.2 y
        exact ⟨(x.val : ℤ), by simp [f]⟩
      obtain ⟨r, hr⟩ := h_surj (Ideal.Quotient.mk wE.asIdeal (P.rEInt s))
      have hr_mem : P.rEInt s - (r : 𝓞 (P.E s)) ∈ wE.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_intCast]
        exact sub_eq_zero.2 hr.symm
      let sqd : 𝓞 (QuadField P.d) :=
        ⟨⟨Complex.I * √P.d, IntermediateField.mem_adjoin_simple_self ℚ _⟩,
          (isIntegral_algebraMap_iff (B := ℂ)).1 ⟨Polynomial.X ^ 2 + Polynomial.C (P.d : ℤ),
            Polynomial.monic_X_pow_add_C _ two_ne_zero, by
              simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
                Polynomial.eval₂_natCast, eq_intCast, Int.cast_natCast]
              change ((Complex.I * √P.d : ℂ) ^ 2) + (P.d : ℂ) = 0
              rw [mul_pow, Complex.I_sq, neg_one_mul,
                show ((√P.d : ℝ) : ℂ) ^ 2 = (P.d : ℂ) by
                  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg _)]
              ring⟩⟩
      let a : 𝓞 (QuadField P.d) := sqd - (r : 𝓞 (QuadField P.d))
      have h_rE_val : Φ (P.basePlaceE s) (P.rEInt s : P.E s) = Complex.I * √P.d := by
        have h_sq : Φ (P.basePlaceE s) (P.rE s) ^ 2 = -(P.d : ℂ) := by
          rw [← map_pow, Parameters.rE, ← map_pow, P.rF_sq, map_neg]
          have hδ : (P.δ : ℚ) = (P.d : ℚ) := by
            have h1 := congrArg (algebraMap (𝓞 ℚ) ℚ) P.δ_eq_d_rat
            simpa using h1
          rw [show (P.δ : ℚ) = (P.d : ℚ) from hδ]
          simp [map_natCast]
        have h_pos : 0 < (Φ (P.basePlaceE s) (P.rE s)).im := P.phi_rE_im_pos s (P.basePlaceE s)
        have h_fac : (Φ (P.basePlaceE s) (P.rE s) - Complex.I * √P.d) *
            (Φ (P.basePlaceE s) (P.rE s) + Complex.I * √P.d) = 0 := by
          have hsq2 : (Complex.I * √P.d : ℂ) ^ 2 = -(P.d : ℂ) := by
            rw [mul_pow, Complex.I_sq, neg_one_mul,
              show ((√P.d : ℝ) : ℂ) ^ 2 = (P.d : ℂ) by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg _)]
          linear_combination h_sq - hsq2
        rcases mul_eq_zero.1 h_fac with h1 | h2
        · rw [P.coe_rEInt]; exact sub_eq_zero.1 h1
        · exfalso
          have heq : Φ (P.basePlaceE s) (P.rE s) = -(Complex.I * √P.d) := eq_neg_of_add_eq_zero_left h2
          rw [heq] at h_pos
          simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at h_pos
          linarith [Real.sqrt_nonneg (P.d : ℝ)]
      have ha_val : ((a : QuadField P.d) : ℂ) =
          Φ (P.basePlaceE s) ((P.rEInt s - (r : 𝓞 (P.E s)) : 𝓞 (P.E s)) : P.E s) := by
        have hsub : ((P.rEInt s - (r : 𝓞 (P.E s)) : 𝓞 (P.E s)) : P.E s) =
            (P.rEInt s : P.E s) - (r : P.E s) := rfl
        change Complex.I * √P.d - (r : ℂ) = _
        rw [hsub, map_sub, h_rE_val, map_intCast]
      have ha_mem : a ∈ 𝔭 := by
        rw [show 𝔭 = wQ.asIdeal from rfl, mem_placeOfEmb]
        change ‖ιₚ ((a : QuadField P.d) : ℂ)‖ < 1
        rw [ha_val]
        exact (mem_placeOfEmb _ _).1 hr_mem
      have hstar_a_mem : star a ∈ 𝔭 := by
        rw [h_eq]; exact mem_starIdeal_iff.2 (by simpa using ha_mem)
      have hdiff_mem : a - star a ∈ 𝔭 := sub_mem ha_mem hstar_a_mem
      have h2sqd_eq : a - star a = (2 : 𝓞 (QuadField P.d)) * sqd := by
        apply Subtype.ext; apply (QuadField P.d).val.injective
        have h_st : ((star sqd : QuadField P.d) : ℂ) = -(Complex.I * √P.d) := by
          have h1 : (QuadField P.d).val.toRingHom (star (sqd : QuadField P.d)) =
              conj ((QuadField P.d).val.toRingHom (sqd : QuadField P.d)) :=
            map_star_complex (QuadField P.d).val.toRingHom (sqd : QuadField P.d)
          change (QuadField P.d).val.toRingHom (star (sqd : QuadField P.d)) = _
          rw [h1]
          change conj (Complex.I * √P.d) = _
          rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
        have h_st_a : (((star a : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) =
            -(Complex.I * √P.d) - (r : ℂ) := by
          have hsub : star a = star sqd - (r : 𝓞 (QuadField P.d)) := by
            simp [a, star_sub]
          rw [hsub]
          change ((star sqd : QuadField P.d) : ℂ) - (r : ℂ) = _
          rw [h_st]
        change (Complex.I * √P.d - (r : ℂ)) - (((star a : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) =
          (2 : ℂ) * (Complex.I * √P.d)
        rw [h_st_a]; ring
      have h4d_mem : ((4 * P.d : ℕ) : 𝓞 (QuadField P.d)) ∈ 𝔭 := by
        have hsq : (a - star a) ^ 2 = -((4 * P.d : ℕ) : 𝓞 (QuadField P.d)) := by
          rw [h2sqd_eq]
          apply Subtype.ext; apply (QuadField P.d).val.injective
          change ((2 : ℂ) * (Complex.I * √P.d)) ^ 2 = -((4 * P.d : ℕ) : ℂ)
          rw [mul_pow, mul_pow, Complex.I_sq,
            show ((√P.d : ℝ) : ℂ) ^ 2 = (P.d : ℂ) by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast; ring
        have hmem2 : (a - star a) ^ 2 ∈ 𝔭 := by
          rw [sq]; exact Ideal.mul_mem_left _ _ hdiff_mem
        rw [hsq] at hmem2
        exact neg_mem_iff.1 hmem2
      have hp_dvd : p ∣ 4 * P.d := (wQ.natCast_mem_iff_dvd hp_mem).1 h4d_mem
      rcases hp.out.dvd_mul.1 hp_dvd with h4 | hd
      · have h2 : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)
      · exact hpd ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hd)
    have hm2 : (starIdeal 𝔭).IsMaximal := by
      have h_comap : starIdeal 𝔭 = 𝔭.comap (starRingAut (R := 𝓞 (QuadField P.d))).toRingHom := by
        ext x; simp [mem_starIdeal_iff]
      rw [h_comap]
      exact Ideal.comap_isMaximal_of_surjective _ (starRingAut (R := 𝓞 (QuadField P.d))).surjective
    exact wQ.isMaximal.coprime_of_ne hm2 h_ne
  let cl : ClassGroup (𝓞 (QuadField P.d)) := ClassGroup.mk0 ⟨𝔭, mem_nonZeroDivisors_of_ne_zero wQ.ne_bot⟩
  let h : ℕ := orderOf cl
  have hh_pos : 0 < h := orderOf_pos cl
  have hcl_pow : cl ^ h = 1 := pow_orderOf_eq_one cl
  have h_princ : Submodule.IsPrincipal (𝔭 ^ h) := by
    have h1 : ClassGroup.mk0 ⟨𝔭 ^ h, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h wQ.ne_bot)⟩ = 1 := by
      simpa [cl, ← map_pow] using hcl_pow
    exact (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h wQ.ne_bot))).1 h1
  obtain ⟨π, hπ_span⟩ := h_princ
  have hπ_eq : Ideal.span {π} = 𝔭 ^ h := hπ_span.symm
  have hπ_not_unit : ¬ IsUnit π := by
    intro hu
    have htop : 𝔭 ^ h = ⊤ := hπ_eq.symm.trans (Ideal.span_singleton_eq_top.2 hu)
    have hle : 𝔭 ^ h ≤ 𝔭 := Ideal.pow_le_self hh_pos.ne'
    exact wQ.isMaximal.ne_top (top_le_iff.1 (htop ▸ hle))
  have h_star_span : Ideal.span {star π} = starIdeal 𝔭 ^ h := by
    have h1 := congrArg starIdeal hπ_eq
    change Ideal.map (starRingAut (R := 𝓞 (QuadField P.d))).toRingHom (Ideal.span {π}) =
      Ideal.map (starRingAut (R := 𝓞 (QuadField P.d))).toRingHom (𝔭 ^ h) at h1
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow] at h1
    exact h1
  have h_cop_pi : IsCoprime π (star π) := by
    rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq, hπ_eq, h_star_span]
    exact Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 h_cop_p).pow)
  have h_dvd : π ∣ (p : 𝓞 (QuadField P.d)) ^ h := by
    rw [← Ideal.mem_span_singleton, hπ_eq]
    exact Ideal.pow_mem_pow hp_mem h
  have h_star_norm : ‖ιₚ ((star π : QuadField P.d) : ℂ)‖ = 1 := by
    have hle : ‖ιₚ ((star π : QuadField P.d) : ℂ)‖ ≤ 1 :=
      norm_le_one_of_isIntegral ιₚ ((star π).2.map (QuadField P.d).val.toRingHom.toIntAlgHom)
    refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
    have hmem : star π ∈ 𝔭 := (mem_placeOfEmb _ _).2 hlt
    have hmem1 : π ∈ 𝔭 := (Ideal.pow_le_self hh_pos.ne') (hπ_eq ▸ Ideal.subset_span rfl)
    obtain ⟨u, v, huv⟩ := h_cop_pi
    have h1_mem : (1 : 𝓞 (QuadField P.d)) ∈ 𝔭 := huv ▸ add_mem (Ideal.mul_mem_left _ _ hmem1)
      (Ideal.mul_mem_left _ _ hmem)
    exact wQ.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have h_norm_gt : 1 < ‖((π : QuadField P.d) : ℂ)‖ := by
    have h_abs : (Ideal.span {π}).absNorm = p ^ h := by
      have h_p_norm : 𝔭.absNorm = p := by
        have hdvd_p : 𝔭 ∣ Ideal.span {(p : 𝓞 (QuadField P.d))} :=
          Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_mem)
        have h_abs_p : (Ideal.span {(p : 𝓞 (QuadField P.d))}).absNorm = p ^ 2 := by
          rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank,
            QuadField.finrank_eq_two, Int.natAbs_pow, Int.natAbs_natCast]
        have h_dvd_abs := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd_p)
        rw [h_abs_p] at h_dvd_abs
        have h_cop_mul : 𝔭 * starIdeal 𝔭 ∣ Ideal.span {(p : 𝓞 (QuadField P.d))} := by
          have hd2 : starIdeal 𝔭 ∣ Ideal.span {(p : 𝓞 (QuadField P.d))} :=
            Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (by
              rw [mem_starIdeal_iff, star_natCast]; exact hp_mem))
          exact (Ideal.isCoprime_iff_sup_eq.2 h_cop_p).mul_dvd hdvd_p hd2
        have h_prod_dvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h_cop_mul)
        rw [map_mul, h_abs_p] at h_prod_dvd
        have h_star_abs : (starIdeal 𝔭).absNorm = 𝔭.absNorm := by
          let e : (𝓞 (QuadField P.d) ⧸ 𝔭) ≃+* (𝓞 (QuadField P.d) ⧸ starIdeal 𝔭) :=
            Ideal.quotientEquiv 𝔭 (starIdeal 𝔭) (starRingAut (R := 𝓞 (QuadField P.d))) rfl
          rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
            Submodule.cardQuot_apply]
          exact Nat.card_congr e.symm.toEquiv
        rw [h_star_abs, ← sq] at h_prod_dvd
        have h_ne1 : 𝔭.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.2 wQ.isMaximal.ne_top
        have h_le_p : 𝔭.absNorm ≤ p := by
          have hsq_le : 𝔭.absNorm ^ 2 ≤ p ^ 2 := Nat.le_of_dvd (pow_pos hp.out.pos 2) h_prod_dvd
          nlinarith
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).1 h_dvd_abs
        rcases k with _ | _ | k
        · rw [pow_zero] at hk; exact absurd hk h_ne1
        · simpa using hk
        · have : p ^ 2 ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.out.pos (by omega)
          nlinarith [hp.out.two_le]
      rw [hπ_eq, map_pow, h_p_norm]
    have h_sq_norm : ‖((π : QuadField P.d) : ℂ)‖ ^ 2 = (p : ℝ) ^ h := by
      have h_norm_int : (Algebra.norm ℤ π).natAbs = p ^ h := by
        rw [← Ideal.absNorm_span_singleton, h_abs]
      have h_norm_eq : ((Algebra.norm ℤ π : ℤ) : ℂ) =
          ((π : QuadField P.d) : ℂ) * conj ((π : QuadField P.d) : ℂ) := by
        have h1 : Algebra.norm ℚ (π : QuadField P.d) = (Algebra.norm ℤ π : ℚ) :=
          (Algebra.coe_norm_int π).symm
        have h2 := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := QuadField P.d) ℂ (π : QuadField P.d)
        have h_card : Fintype.card (QuadField P.d →ₐ[ℚ] ℂ) = 2 := by
          rw [AlgHom.card, QuadField.finrank_eq_two]
        let σ₁ : QuadField P.d →ₐ[ℚ] ℂ := (QuadField P.d).val
        let σ₂ : QuadField P.d →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp σ₁
        have hne : σ₁ ≠ σ₂ := fun heq ↦ by
          have h_ap := AlgHom.congr_fun heq
            ⟨Complex.I * √P.d, IntermediateField.mem_adjoin_simple_self ℚ _⟩
          have h1 : σ₁ ⟨Complex.I * √P.d, IntermediateField.mem_adjoin_simple_self ℚ _⟩ =
              Complex.I * √P.d := rfl
          have h2 : σ₂ ⟨Complex.I * √P.d, IntermediateField.mem_adjoin_simple_self ℚ _⟩ =
              -(Complex.I * √P.d) := by
            change conj (Complex.I * √P.d) = _
            rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
          rw [h1, h2] at h_ap
          have hI : (Complex.I * √P.d : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
            (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 P.d_prime.pos)).ne')
          apply hI
          linear_combination h_ap / 2
        have huniv : ({σ₁, σ₂} : Finset (QuadField P.d →ₐ[ℚ] ℂ)) = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [Finset.card_pair hne, Finset.card_univ, h_card]
        rw [← huniv, Finset.prod_pair hne] at h2
        have h_lhs : (algebraMap ℚ ℂ) (Algebra.norm ℚ (π : QuadField P.d)) =
            ((Algebra.norm ℤ π : ℤ) : ℂ) := by
          rw [h1]; norm_cast
        rw [← h_lhs, h2]
        rfl
      have h_eq_r : (Algebra.norm ℤ π : ℝ) = ‖((π : QuadField P.d) : ℂ)‖ ^ 2 := by
        have h1 : ((Algebra.norm ℤ π : ℤ) : ℂ) = ((‖((π : QuadField P.d) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          rw [h_norm_eq, Complex.mul_conj', Complex.ofReal_pow]
        exact_mod_cast h1
      have h_pos_norm : (0 : ℤ) ≤ Algebra.norm ℤ π := by
        have h1 : (0 : ℝ) ≤ (Algebra.norm ℤ π : ℝ) := by rw [h_eq_r]; positivity
        exact_mod_cast h1
      have h_nat : (Algebra.norm ℤ π : ℝ) = ((Algebra.norm ℤ π).natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg h_pos_norm]
      rw [← h_eq_r, h_nat, h_norm_int]
      push_cast; rfl
    have h_gt1 : (1 : ℝ) < (p : ℝ) ^ h :=
      one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) hh_pos.ne'
    nlinarith [norm_nonneg ((π : QuadField P.d) : ℂ)]
  exact ⟨π, h, hh_pos, hπ_not_unit, h_cop_pi, h_dvd, h_star_norm, h_norm_gt⟩

/-- **Step 3: Analytic good reduction (`HasMultiplicativeNorm`) for BOTH `L_q` and `m • L_q`**
at every prime `p` splitting completely in `P.E s` with `p ∤ m` (in particular `m = 1` and
`m = P.q₁ s`), proved via `New.ThetaTori.hasMultiplicativeNorm_of_expanding`. -/
theorem hasMultiplicativeNorm_nsmul_realIdealLattice (P : Parameters ℚ) (s : ℕ)
    {p q m : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit_p : SplitsCompletely (P.E s) p)
    (hq_pos : 0 < q) (hm_ne : m ≠ 0) (hp_m : ¬ p ∣ m)
    {I : Ideal (𝓞 (P.E s))} (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 (P.E s))}) :
    let L : Submodule ℤ (P.Φ s × Unit → ℂ) := (m : ℤ) • realIdealLattice P s I
    ThetaTori.HasMultiplicativeNorm (padicValC p) L := by
  intro L
  have hq_mem : (q : 𝓞 (P.E s)) ∈ I := by
    have h_le : Ideal.span {(q : 𝓞 (P.E s))} ≤ I := by
      rw [← hIq]; exact Ideal.mul_le_left (I := I) (J := starIdeal I)
    exact h_le (Ideal.subset_span rfl)
  have : IsFullRankLattice (realIdealLattice P s I) :=
    isFullRankLattice_realIdealLattice P s hq_pos.ne' hq_mem
  have : IsFullRankLattice L := isFullRankLattice_nsmul (realIdealLattice P s I) hm_ne
  let B_L : ThetaTori.LatticeForm L := scaledFockForm P s q L
  have h_herm0 := isHermitianAction_scaledFockForm P s hq_pos hIq
  have h_herm : ThetaTori.IsHermitianAction L B_L (quadIntAction P s) (star (QuadField.betaK P.d)) :=
    { map_mem := fun a ↦ by
        rintro _ ⟨x, hx, rfl⟩
        change quadIntAction P s a ((m : ℤ) • x) ∈ L
        rw [map_zsmul]
        exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ (h_herm0.map_mem a x hx)
      conj_symm := h_herm0.conj_symm
      pos := h_herm0.pos
      adjoint := h_herm0.adjoint
      riemannForm_integral := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        obtain ⟨n, hn⟩ := h_herm0.riemannForm_integral x hx y hy
        refine ⟨(m : ℤ) * (m : ℤ) * n, ?_⟩
        change B_L.riemannForm ((m : ℤ) • x) ((m : ℤ) • y) = _
        have h1 : B_L.riemannForm ((m : ℤ) • x) ((m : ℤ) • y) =
            (m : ℝ) * ((m : ℝ) * B_L.riemannForm x y) := by
          rw [map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
          push_cast; ring
        have h_eq : B_L.riemannForm x y = (n : ℝ) := hn
        rw [h1, h_eq]; push_cast; ring
      star_eq_one_sub := h_herm0.star_eq_one_sub }
  have h_dual : ∀ a ∈ B_L.dualLattice, (m * m) • a ∈ L := by
    intro a ha
    have hma_dual : (m : ℤ) • a ∈ (scaledFockForm P s q (realIdealLattice P s I)).dualLattice := by
      intro l hl
      obtain ⟨n, hn⟩ := ha ((m : ℤ) • l) (Submodule.smul_mem_pointwise_smul l (m : ℤ) _ hl)
      refine ⟨n, ?_⟩
      have h1 : (scaledFockForm P s q (realIdealLattice P s I)).riemannForm ((m : ℤ) • a) l =
          (m : ℝ) * (scaledFockForm P s q (realIdealLattice P s I)).riemannForm a l := by
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; push_cast; rfl
      have h2 : B_L.riemannForm a ((m : ℤ) • l) =
          (m : ℝ) * (scaledFockForm P s q (realIdealLattice P s I)).riemannForm a l := by
        rw [map_zsmul, zsmul_eq_mul]; push_cast; rfl
      rw [h1, ← h2, hn]
    rw [dualLattice_scaledFockForm_eq_self P s hq_pos hIq] at hma_dual
    have h_eq : (m * m) • a = (m : ℤ) • ((m : ℤ) • a) := by
      rw [smul_smul]; norm_cast
    rw [h_eq]
    exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ hma_dual
  have hp_m2 : ¬ p ∣ m * m := hp.out.not_dvd_mul hp_m hp_m
  have hvp_lt : padicValC p (p : ℂ) < 1 := by
    rw [padicValC_lt_one_iff, map_natCast, New.norm_p_eq_inv]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨π, h, hh_pos, hπ_not_unit, hπ_cop, hπ_dvd, hπ_star_norm, hπ_gt⟩ :=
    exists_expanding_quadInt_of_splitsCompletely P s hsplit_p
  refine ThetaTori.hasMultiplicativeNorm_of_expanding h_herm hp_m2 h_dual hp.out hvp_lt ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have h_inv_lt : ‖((π : QuadField P.d) : ℂ)‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hπ_gt
  have h_inv_nn : 0 ≤ ‖((π : QuadField P.d) : ℂ)‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε h_inv_lt
  let n_exp : ℕ := k + 1
  have hn_pos : 0 < n_exp := Nat.succ_pos k
  let c : 𝓞 (QuadField P.d) := π ^ n_exp
  have hc_ne_C : ((c : QuadField P.d) : ℂ) ≠ 0 := by
    have hπ_ne : ((π : QuadField P.d) : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
    change ((π : QuadField P.d) : ℂ) ^ n_exp ≠ 0
    exact pow_ne_zero _ hπ_ne
  let e : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ) :=
    (((c : QuadField P.d) : ℂ)⁻¹) • ContinuousLinearMap.id ℂ (P.Φ s × Unit → ℂ)
  refine ⟨e, hball ?_, c, h * n_exp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    have h_norm_e : ‖e‖ ≤ ‖(((c : QuadField P.d) : ℂ)⁻¹)‖ := by
      rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
      intro x
      simp only [e, smul_apply, ContinuousLinearMap.id_apply, norm_smul]
      exact le_rfl
    have h_pow_lt : ‖(((c : QuadField P.d) : ℂ)⁻¹)‖ < ε := by
      have h_eq : ‖(((c : QuadField P.d) : ℂ)⁻¹)‖ = (‖((π : QuadField P.d) : ℂ)‖⁻¹) ^ n_exp := by
        change ‖(((π : QuadField P.d) : ℂ) ^ n_exp)⁻¹‖ = _
        rw [norm_inv, norm_pow, inv_pow]
      rw [h_eq]
      exact (pow_le_pow_of_le_one h_inv_nn h_inv_lt.le (Nat.le_succ k)).trans_lt hk
    exact h_norm_e.trans_lt h_pow_lt
  · intro x
    ext i
    simp only [quadIntAction, e, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hc_ne_C, one_mul]
  · intro hu
    exact hπ_not_unit ((isUnit_pow_iff hn_pos.ne').1 hu)
  · simpa [c] using hπ_cop.pow
  · rw [pow_mul]
    exact pow_dvd_pow_of_dvd hπ_dvd n_exp
  · rw [padicValC_eq_one_iff]
    change ‖ιₚ (LinearMap.det ((quadIntAction P s (star c) :
      (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ)) : (P.Φ s × Unit → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ)))‖ = 1
    have h_det : LinearMap.det ((quadIntAction P s (star c) :
        (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ)) : (P.Φ s × Unit → ℂ) →ₗ[ℂ] (P.Φ s × Unit → ℂ)) =
        (((star c : QuadField P.d) : ℂ)) ^ Module.finrank ℂ (P.Φ s × Unit → ℂ) := by
      change LinearMap.det ((((star c : QuadField P.d) : ℂ) • LinearMap.id (R := ℂ)
        (M := P.Φ s × Unit → ℂ))) = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    rw [h_det, map_pow, norm_pow]
    have h_sc : ‖ιₚ ((star c : QuadField P.d) : ℂ)‖ = 1 := by
      have h_eq : ((star c : QuadField P.d) : ℂ) = ((star π : QuadField P.d) : ℂ) ^ n_exp := by
        simp [c]
      rw [h_eq, map_pow, norm_pow, hπ_star_norm, one_pow]
    rw [h_sc, one_pow]

end GoodReductionLq

/-! ## Section 2: `HasMvTaylor`, CM curve `C'` for `𝔮`, `S_q`, `g_sec`, `Θ_q`, and degree `< p` Taylor integrality -/

section CMCurveAndThetaQ

/-- Line restriction `F ↦ F(t • v)` as a ring homomorphism `MvPowerSeries X ℂ →+* PowerSeries ℂ`. -/
def lineMap {X : Type} [Fintype X] (v : X → ℂ) : MvPowerSeries X ℂ →+* PowerSeries ℂ :=
  (MvPowerSeries.rename fun _ : X ↦ ()).toRingHom.comp (MvPowerSeries.rescale v)

/-- `HasMvTaylor f F` says that `F : MvPowerSeries X ℂ` is the multivariate Taylor series at `0` of
`f : (X → ℂ) → ℂ`, characterized uniquely by agreement along every complex line `t ↦ f (t • v)`. -/
def HasMvTaylor {X : Type} [Fintype X] (f : (X → ℂ) → ℂ) (F : MvPowerSeries X ℂ) : Prop :=
  ∀ v : X → ℂ, lineMap v F = taylorAtZero fun t : ℂ ↦ f (t • v)

lemma HasMvTaylor.unique {X : Type} [Fintype X] {f : (X → ℂ) → ℂ} {F₁ F₂ : MvPowerSeries X ℂ}
    (h₁ : HasMvTaylor f F₁) (h₂ : HasMvTaylor f F₂) : F₁ = F₂ :=
  mvPowerSeries_eq_of_forall_line fun v ↦ (h₁ v).trans (h₂ v).symm

lemma lineMap_C {X : Type} [Fintype X] (v : X → ℂ) (c : ℂ) :
    lineMap v (MvPowerSeries.C c) = PowerSeries.C c := by
  classical
  have h1 : MvPowerSeries.rescale v (MvPowerSeries.C c) = MvPowerSeries.C c := by
    ext α
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  change (MvPowerSeries.rename fun _ : X ↦ ()) ((MvPowerSeries.rescale v) (MvPowerSeries.C c)) =
    MvPowerSeries.C c
  rw [h1, MvPowerSeries.rename_C]

lemma HasMvTaylor.const {X : Type} [Fintype X] (c : ℂ) :
    HasMvTaylor (fun _ : X → ℂ ↦ c) (MvPowerSeries.C c) := fun v ↦ by
  rw [lineMap_C, taylorAtZero_const]

lemma HasMvTaylor.zero {X : Type} [Fintype X] :
    HasMvTaylor (0 : (X → ℂ) → ℂ) (0 : MvPowerSeries X ℂ) := by
  rw [← map_zero MvPowerSeries.C]
  exact HasMvTaylor.const (X := X) 0

lemma HasMvTaylor.one {X : Type} [Fintype X] :
    HasMvTaylor (1 : (X → ℂ) → ℂ) (1 : MvPowerSeries X ℂ) := by
  rw [← map_one MvPowerSeries.C]
  exact HasMvTaylor.const (X := X) 1

lemma HasMvTaylor.add {X : Type} [Fintype X] {f g : (X → ℂ) → ℂ} {F G : MvPowerSeries X ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hF : HasMvTaylor f F) (hG : HasMvTaylor g G) :
    HasMvTaylor (f + g) (F + G) := fun v ↦ by
  have h1 : Differentiable ℂ (fun t : ℂ ↦ f (t • v)) := hf.comp (differentiable_id.smul_const v)
  have h2 : Differentiable ℂ (fun t : ℂ ↦ g (t • v)) := hg.comp (differentiable_id.smul_const v)
  rw [map_add, hF v, hG v, ← taylorAtZero_add (h1.analyticAt 0) (h2.analyticAt 0)]
  rfl

lemma HasMvTaylor.mul {X : Type} [Fintype X] {f g : (X → ℂ) → ℂ} {F G : MvPowerSeries X ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hF : HasMvTaylor f F) (hG : HasMvTaylor g G) :
    HasMvTaylor (f * g) (F * G) := fun v ↦ by
  have h1 : Differentiable ℂ (fun t : ℂ ↦ f (t • v)) := hf.comp (differentiable_id.smul_const v)
  have h2 : Differentiable ℂ (fun t : ℂ ↦ g (t • v)) := hg.comp (differentiable_id.smul_const v)
  rw [map_mul, hF v, hG v, ← taylorAtZero_mul (h1.analyticAt 0) (h2.analyticAt 0)]
  rfl

lemma HasMvTaylor.smul {X : Type} [Fintype X] (c : ℂ) {f : (X → ℂ) → ℂ} {F : MvPowerSeries X ℂ}
    (hf : Differentiable ℂ f) (hF : HasMvTaylor f F) :
    HasMvTaylor (c • f) (c • F) := by
  have h1 := (HasMvTaylor.const (X := X) c).mul (differentiable_const c) hf hF
  rw [MvPowerSeries.smul_eq_C_mul]
  exact h1

lemma HasMvTaylor.sub {X : Type} [Fintype X] {f g : (X → ℂ) → ℂ} {F G : MvPowerSeries X ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hF : HasMvTaylor f F) (hG : HasMvTaylor g G) :
    HasMvTaylor (f - g) (F - G) := by
  have h1 := hF.add hf (hg.const_smul (-1 : ℂ)) (hG.smul (-1 : ℂ) hg)
  simpa [sub_eq_add_neg] using h1

lemma HasMvTaylor.pow {X : Type} [Fintype X] {f : (X → ℂ) → ℂ} {F : MvPowerSeries X ℂ}
    (hf : Differentiable ℂ f) (hF : HasMvTaylor f F) :
    ∀ n : ℕ, HasMvTaylor (f ^ n) (F ^ n)
  | 0 => by simpa using HasMvTaylor.one (X := X)
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (HasMvTaylor.pow hf hF n).mul (hf.pow n) hf hF

private lemma differentiable_finset_prod_fn {X ι : Type} [Fintype X] (s : Finset ι)
    {f : ι → (X → ℂ) → ℂ} (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha iht =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (iht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma HasMvTaylor.finset_prod {X ι : Type} [Fintype X] (s : Finset ι)
    {f : ι → (X → ℂ) → ℂ} {F : ι → MvPowerSeries X ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (hF : ∀ i ∈ s, HasMvTaylor (f i) (F i)) :
    HasMvTaylor (∏ i ∈ s, f i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasMvTaylor.one (X := X)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hdiff_s : Differentiable ℂ (∏ j ∈ s, f j) :=
      differentiable_finset_prod_fn s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (hF i (Finset.mem_insert_self i s)).mul (hf i (Finset.mem_insert_self i s)) hdiff_s
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

lemma HasMvTaylor.finset_sum {X ι : Type} [Fintype X] (s : Finset ι)
    {f : ι → (X → ℂ) → ℂ} {F : ι → MvPowerSeries X ℂ}
    (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (hF : ∀ i ∈ s, HasMvTaylor (f i) (F i)) :
    HasMvTaylor (∑ i ∈ s, f i) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasMvTaylor.zero (X := X)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hdiff_s : Differentiable ℂ (∑ j ∈ s, f j) := by
      have h_eq : (∑ j ∈ s, f j) = fun z ↦ ∑ j ∈ s, f j z := by ext z; simp
      rw [h_eq]
      exact Differentiable.fun_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (hF i (Finset.mem_insert_self i s)).add (hf i (Finset.mem_insert_self i s)) hdiff_s
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)))

lemma HasMvTaylor.comp_linearForm {X : Type} [Fintype X] [DecidableEq X]
    {g : ℂ → ℂ} (μ : X → ℂ) :
    HasMvTaylor (fun z : X → ℂ ↦ g (∑ x : X, μ x * z x))
      ((taylorAtZero g).subst (linearSeries μ)) := fun v ↦ by
  have h_hs : MvPowerSeries.HasSubst (fun x : X ↦ v x • (PowerSeries.X : PowerSeries ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]
  have h_line_subst (U : MvPowerSeries X ℂ) :
      lineMap v U = U.subst (fun x ↦ v x • (PowerSeries.X : PowerSeries ℂ)) := by
    simp [lineMap, PowerSeries.X, MvPowerSeries.subst_comp_subst_apply, MvPowerSeries.rename_eq_subst,
      MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_smul, MvPowerSeries.subst_X,
      MvPowerSeries.hasSubst_of_constantCoeff_zero]
  rw [h_line_subst, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (hasSubst_linearSeries μ).const h_hs]
  have h_arg : (fun _ : Unit ↦ (linearSeries μ).subst
      fun x ↦ v x • (PowerSeries.X : PowerSeries ℂ)) =
      fun _ : Unit ↦ (∑ x : X, μ x * v x) • (PowerSeries.X : PowerSeries ℂ) := by
    funext _
    rw [linearSeries, ← MvPowerSeries.coe_substAlgHom h_hs, map_sum]
    have h_each (i : X) :
        MvPowerSeries.substAlgHom h_hs (μ i • (MvPowerSeries.X i : MvPowerSeries X ℂ)) =
          (μ i * v i) • (PowerSeries.X : PowerSeries ℂ) := by
      rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_smul h_hs, MvPowerSeries.subst_X h_hs,
        smul_smul]
    simp_rw [h_each, ← Finset.sum_smul]
  rw [h_arg]
  have h_resc : (taylorAtZero g).subst ((∑ x : X, μ x * v x) • (PowerSeries.X : PowerSeries ℂ)) =
      (taylorAtZero g).rescale (∑ x : X, μ x * v x) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_def]
  rw [← PowerSeries.subst_def, h_resc, ← taylorAtZero_comp_mul]
  congr 1; funext t
  simp [Finset.mul_sum, mul_left_comm, mul_comm]

lemma HasMvTaylor.constantCoeff_eq {X : Type} [Fintype X] {f : (X → ℂ) → ℂ}
    {F : MvPowerSeries X ℂ} (hF : HasMvTaylor f F) :
    MvPowerSeries.constantCoeff F = f 0 := by
  have h0 := congrArg PowerSeries.constantCoeff (hF 0)
  have h_lhs : PowerSeries.constantCoeff (lineMap (0 : X → ℂ) F) = MvPowerSeries.constantCoeff F := by
    change MvPowerSeries.constantCoeff ((MvPowerSeries.rename fun _ : X ↦ ())
      (MvPowerSeries.rescale (0 : X → ℂ) F)) = _
    rw [MvPowerSeries.constantCoeff_rename, ← MvPowerSeries.coeff_zero_eq_constantCoeff,
      MvPowerSeries.coeff_rescale]
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
  have h_rhs : PowerSeries.constantCoeff (taylorAtZero fun t : ℂ ↦ f (t • (0 : X → ℂ))) = f 0 := by
    simp [taylorAtZero]
  rw [h_lhs, h_rhs] at h0
  exact h0

lemma HasMvTaylor.coeff_single_one_eq_deriv {X : Type} [Fintype X] [DecidableEq X]
    {f : (X → ℂ) → ℂ} {F : MvPowerSeries X ℂ} (hF : HasMvTaylor f F) (x : X) :
    MvPowerSeries.coeff (Finsupp.single x 1) F =
      deriv (fun t : ℂ ↦ f (t • Pi.single x (1 : ℂ))) 0 := by
  have h1 := congrArg (PowerSeries.coeff 1) (hF (Pi.single x 1))
  have h_lhs : PowerSeries.coeff 1 (lineMap (Pi.single x (1 : ℂ)) F) =
      MvPowerSeries.coeff (Finsupp.single x 1) F := by
    change MvPowerSeries.coeff (Finsupp.single () 1)
      ((MvPowerSeries.rename fun _ : X ↦ ()) (MvPowerSeries.rescale (Pi.single x 1) F)) = _
    rw [MvPowerSeries.coeff_rename]
    rw [Finset.sum_eq_single (Finsupp.single x 1)]
    · simp [MvPowerSeries.coeff_rescale]
    · intro α hα_mem hα
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hα_mem
      rw [MvPowerSeries.coeff_rescale]
      have hdeg : α.degree = 1 := by
        have h_sum : (Finsupp.mapDomain (fun _ : X ↦ ()) α).degree = α.degree := by
          change (Finsupp.mapDomain (fun _ : X ↦ ()) α).sum (fun _ k ↦ k) = α.sum (fun _ k ↦ k)
          exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        rw [← h_sum, hα_mem]
        simp
      obtain ⟨y, hy⟩ : ∃ y : X, α = Finsupp.single y 1 := by
        obtain ⟨y, hy_pos⟩ : ∃ y : X, 0 < α y := by
          by_contra h0; push Not at h0
          have : α.degree = 0 := by
            rw [Finsupp.degree_eq_sum]; exact Finset.sum_eq_zero fun z _ ↦ Nat.eq_zero_of_le_zero (h0 z)
          omega
        have hle1 : α y ≤ 1 := by
          rw [← hdeg, Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)
        have hy1 : α y = 1 := by omega
        refine ⟨y, Finsupp.ext fun z ↦ ?_⟩
        by_cases hzy : z = y
        · subst hzy; simp [hy1]
        · rw [Finsupp.single_eq_of_ne hzy]
          by_contra hnz
          have hge : α y + α z ≤ α.degree := by
            rw [Finsupp.degree_eq_sum]
            have hsub : ({y, z} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : X ↦ α i) hsub
              fun _ _ _ ↦ Nat.zero_le _
            rw [Finset.sum_pair (Ne.symm hzy)] at hle
            exact hle
          omega
      have hyx : y ≠ x := fun heq ↦ hα (by rw [hy, heq])
      rw [hy]
      have hp0 : ((Finsupp.single y 1).prod fun s m ↦ ((Pi.single x (1 : ℂ) : X → ℂ) s) ^ m) = 0 := by
        rw [Finsupp.prod_single_index (h := fun s m ↦ ((Pi.single x (1 : ℂ) : X → ℂ) s) ^ m) (pow_zero _),
          Pi.single_eq_of_ne hyx, pow_one]
      rw [hp0, zero_mul]
    · intro hnot
      exfalso; apply hnot
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      simp [Finsupp.mapDomain_single]
  have h_rhs : PowerSeries.coeff 1 (taylorAtZero fun t : ℂ ↦ f (t • Pi.single x (1 : ℂ))) =
      deriv (fun t : ℂ ↦ f (t • Pi.single x (1 : ℂ))) 0 := by
    simp [taylorAtZero]
  rw [h_lhs, h_rhs] at h1
  exact h1

/-- **Step 2.1: CM curve `C'` for the prime ideal `𝔮` of norm `q` in `𝓞 P.F`**, with
`C'.area = ‖u‖^2 * q * √d / 2`, `u * x ∈ C'.Λ` for all `x ∈ 𝔮`, and `‖ιₚ (u / P.cmPeriod)‖ = 1`. -/
lemma exists_cmCurve_for_ideal (P : Parameters ℚ) {p q : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hpq : p ≠ q) (𝔮 : Ideal (𝓞 P.F))
    (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {(q : 𝓞 P.F)}) :
    ∃ (C' : CMLattice P.d) (u : ℂˣ),
      C'.area = ‖(u : ℂ)‖ ^ 2 * (q : ℝ) * √P.d / 2 ∧
      (∀ x : 𝓞 P.F, x ∈ 𝔮 → (u : ℂ) * ((x : P.F) : ℂ) ∈ C'.Λ) ∧
      ‖ιₚ ((u : ℂ) / P.cmPeriod)‖ = 1 := by
  let eQF : QuadField P.d ≃ₐ[ℚ] P.F := IntermediateField.equivOfEq (quadField_eq_F_rat P)
  let eOQF : 𝓞 (QuadField P.d) ≃+* 𝓞 P.F := NumberField.RingOfIntegers.mapRingEquiv eQF.toRingEquiv
  let 𝔮Q : Ideal (𝓞 (QuadField P.d)) := 𝔮.comap eOQF.toRingHom
  have heOQF_val (a : 𝓞 (QuadField P.d)) : ((eOQF a : P.F) : ℂ) = ((a : QuadField P.d) : ℂ) := rfl
  have heOQF_star (a : 𝓞 (QuadField P.d)) : eOQF (star a) = star (eOQF a) := by
    apply Subtype.ext; apply P.F.val.injective
    have h1 := map_star_complex (QuadField P.d).val.toRingHom (a : QuadField P.d)
    have h2 := map_star_complex P.F.val.toRingHom (eOQF a : P.F)
    change (QuadField P.d).val.toRingHom (star (a : QuadField P.d)) =
      P.F.val.toRingHom (star (eOQF a : P.F))
    rw [h1, h2]
    rfl
  have h𝔮Q_mul : 𝔮Q * starIdeal 𝔮Q = Ideal.span {(q : 𝓞 (QuadField P.d))} := by
    have h_map : 𝔮Q.map eOQF.toRingHom = 𝔮 := Ideal.map_comap_of_surjective _ eOQF.surjective _
    have h_smap : (starIdeal 𝔮Q).map eOQF.toRingHom = starIdeal 𝔮 := by
      ext y
      rw [Ideal.mem_map_iff_of_surjective eOQF.toRingHom eOQF.surjective, mem_starIdeal_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [mem_starIdeal_iff] at ha
        change star (eOQF a) ∈ 𝔮
        rw [← heOQF_star]; exact ha
      · intro hy
        refine ⟨eOQF.symm y, ?_, eOQF.apply_symm_apply y⟩
        rw [mem_starIdeal_iff]
        change eOQF (star (eOQF.symm y)) ∈ 𝔮
        rw [heOQF_star, eOQF.apply_symm_apply]; exact hy
    have h1 : (𝔮Q * starIdeal 𝔮Q).map eOQF.toRingHom =
        (Ideal.span {(q : 𝓞 (QuadField P.d))}).map eOQF.toRingHom := by
      rw [Ideal.map_mul, h_map, h_smap, h𝔮, Ideal.map_span, Set.image_singleton, map_natCast]
    ext a
    have hiff := congrArg (fun J : Ideal (𝓞 P.F) ↦ eOQF a ∈ J) h1
    rw [Ideal.mem_map_iff_of_surjective eOQF.toRingHom eOQF.surjective,
      Ideal.mem_map_iff_of_surjective eOQF.toRingHom eOQF.surjective] at hiff
    have hiff' : (∃ x ∈ 𝔮Q * starIdeal 𝔮Q, eOQF x = eOQF a) ↔
        (∃ x ∈ Ideal.span {(q : 𝓞 (QuadField P.d))}, eOQF x = eOQF a) := eq_iff_iff.1 hiff
    simpa only [eOQF.injective.eq_iff, exists_eq_right] using hiff'
  have hq_mem_𝔮Q : (q : 𝓞 (QuadField P.d)) ∈ 𝔮Q :=
    (Ideal.mul_le_left (I := 𝔮Q) (J := starIdeal 𝔮Q)) (h𝔮Q_mul ▸ Ideal.subset_span rfl)
  have h𝔮Q_ne : 𝔮Q ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mem_bot] at hq_mem_𝔮Q
    exact hq.ne_zero (Nat.cast_eq_zero.1 hq_mem_𝔮Q)
  have h𝔮Q_norm : 𝔮Q.absNorm = q := by
    have h_sq : 𝔮Q.absNorm ^ 2 = q ^ 2 := by
      have h1 := congrArg Ideal.absNorm h𝔮Q_mul
      rw [map_mul, absNorm_starIdeal, ← sq, Ideal.absNorm_span_singleton, Algebra.norm_natCast,
        RingOfIntegers.rank, QuadField.finrank_eq_two, Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact h1
    nlinarith
  let 𝔠 : (FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d))ˣ :=
    Units.mk0 (𝔮Q : FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d))
      (by simpa [FractionalIdeal.coeIdeal_eq_zero] using h𝔮Q_ne)
  obtain ⟨C', u, hC'_mod⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal 𝔠
  have h_area : C'.area = ‖(u : ℂ)‖ ^ 2 * (q : ℝ) * √P.d / 2 := by
    have h1 := QuadField.area_eq_of_eq_scaledIdeal hC'_mod
    have h_abs : (FractionalIdeal.absNorm 𝔠.val : ℝ) = (q : ℝ) := by
      change ((FractionalIdeal.absNorm (𝔮Q : FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d)) : ℚ) : ℝ) = _
      rw [FractionalIdeal.coeIdeal_absNorm, h𝔮Q_norm]; norm_cast
    simpa [h_abs] using h1
  have h_mem_C' : ∀ x : 𝓞 P.F, x ∈ 𝔮 → (u : ℂ) * ((x : P.F) : ℂ) ∈ C'.Λ := by
    intro x hx
    change (u : ℂ) * ((x : P.F) : ℂ) ∈ C'.latticeModule
    rw [hC'_mod, QuadField.mem_scaledIdeal]
    refine ⟨(eOQF.symm x : QuadField P.d), ?_, ?_⟩
    · change (eOQF.symm x : QuadField P.d) ∈ (𝔮Q : FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d))
      rw [FractionalIdeal.mem_coeIdeal]
      exact ⟨eOQF.symm x, by change eOQF (eOQF.symm x) ∈ 𝔮; rwa [eOQF.apply_symm_apply], rfl⟩
    · rw [← heOQF_val, eOQF.apply_symm_apply]
  have h_norm_unit : ‖ιₚ ((u : ℂ) / P.cmPeriod)‖ = 1 := by
    have h_map1 : ∀ z ∈ C'.Λ, ((P.cmPeriod : ℂ) / (u : ℂ)) * z ∈ P.cmCurve.Λ := by
      intro z hz
      change z ∈ C'.latticeModule at hz
      rw [hC'_mod, QuadField.mem_scaledIdeal] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      change y ∈ (𝔮Q : FractionalIdeal (𝓞 (QuadField P.d))⁰ (QuadField P.d)) at hy
      rw [FractionalIdeal.mem_coeIdeal] at hy
      obtain ⟨a, -, rfl⟩ := hy
      change ((P.cmPeriod : ℂ) / (u : ℂ)) * ((u : ℂ) * ((a : QuadField P.d) : ℂ)) ∈
        P.cmCurve.latticeModule
      rw [P.latticeModule_cmCurve, QuadField.mem_scaledIdeal]
      refine ⟨(a : QuadField P.d), (FractionalIdeal.mem_one_iff _).2 ⟨a, rfl⟩, ?_⟩
      field_simp [u.ne_zero]
    have h_map2 : ∀ z ∈ P.cmCurve.Λ, ((q : ℂ) * (u : ℂ) / (P.cmPeriod : ℂ)) * z ∈ C'.Λ := by
      intro z hz
      change z ∈ P.cmCurve.latticeModule at hz
      rw [P.latticeModule_cmCurve, QuadField.mem_scaledIdeal] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hy
      have hqa : eOQF ((q : 𝓞 (QuadField P.d)) * a) ∈ 𝔮 := by
        have h1 : (q : 𝓞 (QuadField P.d)) * a ∈ 𝔮Q := Ideal.mul_mem_right a 𝔮Q hq_mem_𝔮Q
        exact h1
      have h_mem := h_mem_C' _ hqa
      have h_eq : ((q : ℂ) * (u : ℂ) / (P.cmPeriod : ℂ)) * ((P.cmPeriod : ℂ) * ((a : QuadField P.d) : ℂ)) =
          (u : ℂ) * ((eOQF ((q : 𝓞 (QuadField P.d)) * a) : P.F) : ℂ) := by
        rw [heOQF_val]
        change ((q : ℂ) * (u : ℂ) / (P.cmPeriod : ℂ)) * ((P.cmPeriod : ℂ) * ((a : QuadField P.d) : ℂ)) =
          (u : ℂ) * ((q : ℂ) * ((a : QuadField P.d) : ℂ))
        field_simp [P.cmPeriod.ne_zero]
      rwa [h_eq]
    have hle1 : ‖ιₚ ((P.cmPeriod : ℂ) / (u : ℂ))‖ ≤ 1 := C'.norm_le_one_of_mapsTo_lattice h_map1
    have hle2 : ‖ιₚ ((q : ℂ) * (u : ℂ) / (P.cmPeriod : ℂ))‖ ≤ 1 :=
      P.cmCurve.norm_le_one_of_mapsTo_lattice h_map2
    have hq_norm : ‖ιₚ (q : ℂ)‖ = 1 := by
      rw [map_natCast]
      exact (hp.out.coprime_iff_not_dvd.2 fun hdvd ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).1 hdvd)).norm_natCast_eq_one ℂ_[p]
    have hle2' : ‖ιₚ ((u : ℂ) / (P.cmPeriod : ℂ))‖ ≤ 1 := by
      rw [mul_div_assoc, map_mul, norm_mul, hq_norm, one_mul] at hle2
      exact hle2
    have h_prod : ‖ιₚ ((P.cmPeriod : ℂ) / (u : ℂ))‖ * ‖ιₚ ((u : ℂ) / (P.cmPeriod : ℂ))‖ = 1 := by
      rw [← norm_mul, ← map_mul, div_mul_div_cancel₀ u.ne_zero, div_self P.cmPeriod.ne_zero,
        map_one, norm_one]
    refine le_antisymm hle2' ?_
    nlinarith [norm_nonneg (ιₚ ((u : ℂ) / (P.cmPeriod : ℂ)))]
  exact ⟨C', u, h_area, h_mem_C', h_norm_unit⟩

/-- Trace of `star (w) * γ ()` lies in `𝔮` whenever `w ∈ 𝔞₀` and `γ ∈ idealMulLattice I_q`
with `I_q = 𝔮 𝓞 (P.E s)` and `𝔮 * starIdeal 𝔮 = (q)`. -/
lemma trace_star_mul_mem_ideal_of_mem_idealMulLattice (P : Parameters ℚ) (s : ℕ)
    {q : ℕ} (hq_pos : 0 < q) (𝔮 : Ideal (𝓞 P.F))
    (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {(q : 𝓞 P.F)})
    {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s))
    {γ : Unit → P.E s} (hγ : γ ∈ idealMulLattice (P.E s) Unit (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s))))) :
    ∃ t : 𝓞 P.F, t ∈ 𝔮 ∧ (t : P.F) = Algebra.trace P.F (P.E s) (γ () * star y) := by
  have hγ_lat : finiteImage id (γ ()) ∈ Ô (P.E s) :=
    mem_idealLattice.1 (idealMulLattice_le_idealLattice _ hγ) ()
  obtain ⟨t, ht⟩ := P.exists_integers_eq_discr_mul_trace_mul_star hγ_lat hy
  rw [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, one_mul] at ht
  refine ⟨t, ?_, ht⟩
  -- For every `b ∈ starIdeal 𝔮`, `(b * t) ∈ Ideal.span {q} = 𝔮 * starIdeal 𝔮`.
  have h_mul_le : Ideal.span {t} * starIdeal 𝔮 ≤ 𝔮 * starIdeal 𝔮 := by
    rw [h𝔮, Ideal.mul_le]
    intro a ha b hb
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha
    suffices hbt : t * b ∈ Ideal.span {(q : 𝓞 P.F)} by
      have h_eq : t * r * b = (t * b) * r := by ring
      rw [h_eq]; exact Ideal.mul_mem_right r _ hbt
    have hb_in_E : algebraMap (𝓞 P.F) (𝓞 (P.E s)) b ∈
        starIdeal (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) := by
      rw [mem_starIdeal_iff]
      have hst : star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b) =
          algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star b) := by
        apply Subtype.ext; apply (Φ (P.basePlaceE s)).injective
        change Φ (P.basePlaceE s) (star (algebraMap P.F (P.E s) (b : P.F))) =
          Φ (P.basePlaceE s) (algebraMap P.F (P.E s) ((star b : 𝓞 P.F) : P.F))
        rw [map_star_complex, P.phi_algebraMap_F_rat, P.phi_algebraMap_F_rat]
        exact (map_star_complex P.F.val.toRingHom (b : P.F)).symm
      rw [hst]
      exact Ideal.mem_map_of_mem _ (mem_starIdeal_iff.1 hb)
    have h_map_mul : 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) *
        starIdeal (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) =
        Ideal.span {(q : 𝓞 (P.E s))} := by
      have h_smap : starIdeal (𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) =
          (starIdeal 𝔮).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := by
        have h_star_comm (c : 𝓞 P.F) :
            star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) c) = algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star c) := by
          apply Subtype.ext; apply (Φ (P.basePlaceE s)).injective
          change Φ (P.basePlaceE s) (star (algebraMap P.F (P.E s) (c : P.F))) =
            Φ (P.basePlaceE s) (algebraMap P.F (P.E s) ((star c : 𝓞 P.F) : P.F))
          rw [map_star_complex, P.phi_algebraMap_F_rat, P.phi_algebraMap_F_rat]
          exact (map_star_complex P.F.val.toRingHom (c : P.F)).symm
        apply le_antisymm
        · rw [starIdeal, Ideal.map_map, Ideal.map_le_iff_le_comap]
          intro c hc
          rw [Ideal.mem_comap]
          change star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) c) ∈ _
          rw [h_star_comm]
          exact Ideal.mem_map_of_mem _ (mem_starIdeal_iff.2 (by simpa using hc))
        · rw [Ideal.map_le_iff_le_comap]
          intro c hc
          rw [Ideal.mem_comap, mem_starIdeal_iff, h_star_comm]
          exact Ideal.mem_map_of_mem _ (mem_starIdeal_iff.1 hc)
      rw [h_smap, ← Ideal.map_mul, h𝔮, Ideal.map_span, Set.image_singleton, map_natCast]
    -- Therefore `(b : P.E s) * γ ()` is divisible by `q` in `𝔞₀`, so `(q⁻¹ * b) * γ () ∈ 𝔞₀`.
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := hγ ()
    have hprod_q : algebraMap (𝓞 (P.E s)) (Ô (P.E s)) (algebraMap (𝓞 P.F) (𝓞 (P.E s)) b) * a₀ ∈
        (Ideal.span {(q : 𝓞 (P.E s))}).map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) := by
      rw [← h_map_mul, Ideal.map_mul, mul_comm]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hb_in_E) ha₀_mem
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hprod_q
    obtain ⟨r₀, hr₀⟩ := hprod_q
    have h_div_mem : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ ())) ∈
        Ô (P.E s) := by
      have h_eq_r0 : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ ())) =
          (r₀ : 𝔸f (P.E s)) := by
        have hr₀_val := congrArg Subtype.val hr₀
        change algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (b : P.F)) *
            (a₀ : 𝔸f (P.E s)) =
          algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s) * (r₀ : 𝔸f (P.E s)) at hr₀_val
        have hfin : finiteImage id ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ ())) =
            algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
              (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (b : P.F)) *
                (a₀ : 𝔸f (P.E s))) := by
          rw [ha₀_eq]
          change (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val *
              algebraMap (P.E s) (𝔸f (P.E s)) ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ ())) =
            algebraMap (P.E s) (𝔸f (P.E s)) (q : P.E s)⁻¹ *
              (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (b : P.F)) *
                ((WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) (γ ())))
          rw [map_mul, map_mul]
          ring
        rw [hfin, hr₀_val, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hq_pos.ne'),
          map_one, one_mul]
      rw [h_eq_r0]
      exact r₀.2
    obtain ⟨t', ht'⟩ := P.exists_integers_eq_discr_mul_trace_mul_star h_div_mem hy
    rw [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, one_mul] at ht'
    rw [Ideal.mem_span_singleton]
    refine ⟨t', ?_⟩
    apply Subtype.ext
    change (t : P.F) * (b : P.F) = (q : P.F) * (t' : P.F)
    rw [ht, ht']
    have h_tr_pull : Algebra.trace P.F (P.E s)
        ((q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ ()) * star y) =
        ((q : P.F)⁻¹ * (b : P.F)) * Algebra.trace P.F (P.E s) (γ () * star y) := by
      have h1 : (q : P.E s)⁻¹ * (algebraMap P.F (P.E s) (b : P.F) * γ ()) * star y =
          algebraMap P.F (P.E s) ((q : P.F)⁻¹ * (b : P.F)) * (γ () * star y) := by
        rw [map_mul, map_inv₀, map_natCast]; ring
      rw [h1, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
    rw [h_tr_pull]
    field_simp [Nat.cast_ne_zero.2 hq_pos.ne']
  have hstar_ne : starIdeal 𝔮 ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.mul_bot] at h𝔮
    have hq_mem : (q : 𝓞 P.F) ∈ (⊥ : Ideal (𝓞 P.F)) := h𝔮 ▸ Ideal.subset_span rfl
    rw [Ideal.mem_bot] at hq_mem
    exact hq_pos.ne' (Nat.cast_eq_zero.1 hq_mem)
  have hdvd : 𝔮 * starIdeal 𝔮 ∣ Ideal.span {t} * starIdeal 𝔮 := Ideal.dvd_iff_le.2 h_mul_le
  have hdvd' : 𝔮 ∣ Ideal.span {t} := (mul_dvd_mul_iff_right hstar_ne).1 hdvd
  exact (Ideal.span_singleton_le_iff_mem 𝔮).1 (Ideal.le_of_dvd hdvd')

/-- `HasGoodReduction` for `(k • scaledFockForm P s q (m • L_q), scaledFockMultiplier ^ k)` at
`padicValC p` with any level `r > 1` prime to `p` whenever `p ∤ m` and `p ∤ k`. -/
lemma hasGoodReduction_nsmul_realIdealLattice (P : Parameters ℚ) (s : ℕ)
    {p q m k r : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit_p : SplitsCompletely (P.E s) p)
    (hq_pos : 0 < q) (hm_ne : m ≠ 0) (hp_m : ¬ p ∣ m)
    (hk_ne : k ≠ 0) (hp_k : ¬ p ∣ k) (hr_gt : 1 < r) (hp_r : ¬ p ∣ r)
    {I : Ideal (𝓞 (P.E s))} (hIq : I * starIdeal I = Ideal.span {(q : 𝓞 (P.E s))}) :
    let L : Submodule ℤ (P.Φ s × Unit → ℂ) := (m : ℤ) • realIdealLattice P s I
    ThetaTori.HasGoodReduction (k • scaledFockForm P s q L)
      (scaledFockMultiplier P s q ^ k) (padicValC p) r := by
  intro L
  have hq_mem : (q : 𝓞 (P.E s)) ∈ I :=
    (Ideal.mul_le_left (I := I) (J := starIdeal I)) (hIq ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice (realIdealLattice P s I) :=
    isFullRankLattice_realIdealLattice P s hq_pos.ne' hq_mem
  have : IsFullRankLattice L := isFullRankLattice_nsmul (realIdealLattice P s I) hm_ne
  have h_herm0 := isHermitianAction_scaledFockForm P s hq_pos hIq
  have h_herm : ThetaTori.IsHermitianAction L (scaledFockForm P s q L)
      (quadIntAction P s) (star (QuadField.betaK P.d)) :=
    { map_mem := fun a ↦ by
        rintro _ ⟨x, hx, rfl⟩
        change quadIntAction P s a ((m : ℤ) • x) ∈ L
        rw [map_zsmul]
        exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ (h_herm0.map_mem a x hx)
      conj_symm := h_herm0.conj_symm
      pos := h_herm0.pos
      adjoint := h_herm0.adjoint
      riemannForm_integral := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        obtain ⟨n, hn⟩ := h_herm0.riemannForm_integral x hx y hy
        refine ⟨(m : ℤ) * (m : ℤ) * n, ?_⟩
        change (scaledFockForm P s q L).riemannForm ((m : ℤ) • x) ((m : ℤ) • y) = _
        have h1 : (scaledFockForm P s q L).riemannForm ((m : ℤ) • x) ((m : ℤ) • y) =
            (m : ℝ) * ((m : ℝ) * (scaledFockForm P s q L).riemannForm x y) := by
          rw [map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
          push_cast; ring
        have h_eq : (scaledFockForm P s q L).riemannForm x y = (n : ℝ) := hn
        rw [h1, h_eq]; push_cast; ring
      star_eq_one_sub := h_herm0.star_eq_one_sub }
  have h_amp1 : ThetaTori.IsAmpleType (scaledFockForm P s q L) (scaledFockMultiplier P s q) :=
    h_herm.isAmpleType
  have h_amp : ThetaTori.IsAmpleType (k • scaledFockForm P s q L) (scaledFockMultiplier P s q ^ k) :=
    h_amp1.nsmul hk_ne
  have h_dual1 : ∀ a ∈ (scaledFockForm P s q L).dualLattice, (m * m) • a ∈ L := by
    intro a ha
    have hma_dual : (m : ℤ) • a ∈ (scaledFockForm P s q (realIdealLattice P s I)).dualLattice := by
      intro l hl
      obtain ⟨n, hn⟩ := ha ((m : ℤ) • l) (Submodule.smul_mem_pointwise_smul l (m : ℤ) _ hl)
      refine ⟨n, ?_⟩
      have h1 : (scaledFockForm P s q (realIdealLattice P s I)).riemannForm ((m : ℤ) • a) l =
          (m : ℝ) * (scaledFockForm P s q (realIdealLattice P s I)).riemannForm a l := by
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; push_cast; rfl
      have h2 : (scaledFockForm P s q L).riemannForm a ((m : ℤ) • l) =
          (m : ℝ) * (scaledFockForm P s q (realIdealLattice P s I)).riemannForm a l := by
        rw [map_zsmul, zsmul_eq_mul]; push_cast; rfl
      rw [h1, ← h2, hn]
    rw [dualLattice_scaledFockForm_eq_self P s hq_pos hIq] at hma_dual
    have h_eq : (m * m) • a = (m : ℤ) • ((m : ℤ) • a) := by rw [smul_smul]; norm_cast
    rw [h_eq]
    exact Submodule.smul_mem_pointwise_smul _ (m : ℤ) _ hma_dual
  have h_dual : ∃ N : ℕ, padicValC p (N : ℂ) = 1 ∧
      ∀ a ∈ (k • scaledFockForm P s q L).dualLattice, N • a ∈ L := by
    refine ⟨m * m * k, ?_, fun a ha ↦ ?_⟩
    · rw [padicValC_eq_one_iff, map_natCast]
      have h_ndvd : ¬ p ∣ m * m * k := hp.out.not_dvd_mul (hp.out.not_dvd_mul hp_m hp_m) hp_k
      exact (hp.out.coprime_iff_not_dvd.2 h_ndvd).norm_natCast_eq_one ℂ_[p]
    · rw [mul_smul]
      refine h_dual1 (k • a) fun l hl ↦ ?_
      obtain ⟨n, hn⟩ := ha l hl
      refine ⟨n, ?_⟩
      change (scaledFockForm P s q L).riemannForm (k • a) l = n
      have h_eq : (scaledFockForm P s q L).riemannForm (k • a) l =
          (k • scaledFockForm P s q L).riemannForm a l := by
        change ((scaledFockForm P s q L (k • a) l - scaledFockForm P s q L l (k • a)).im) / (2 * Real.pi) =
          (((k • scaledFockForm P s q L) a l - (k • scaledFockForm P s q L) l a).im) / (2 * Real.pi)
        simp only [smul_apply, map_nsmul]
      rw [h_eq, hn]
  have h_val_r : padicValC p (r : ℂ) = 1 := by
    rw [padicValC_eq_one_iff, map_natCast]
    exact (hp.out.coprime_iff_not_dvd.2 hp_r).norm_natCast_eq_one ℂ_[p]
  exact ⟨h_amp, h_dual, h_val_r, hr_gt,
    hasMultiplicativeNorm_nsmul_realIdealLattice P s hsplit_p hq_pos hm_ne hp_m hIq⟩

/-! ### Degree `< p` Taylor coefficient integrality helpers for arbitrary `C : CMLattice d` -/

private lemma norm_natCast_eq_one_lt {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (hn0 : 0 < n) (hnp : n < p) : ‖(n : ℂ_[p])‖ = 1 :=
  (hp.out.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hn0 hnp)).norm_natCast_eq_one ℂ_[p]

private lemma norm_fact_eq_one_lt {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hnp : n < p) :
    ‖((Nat.factorial n : ℕ) : ℂ_[p])‖ = 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, norm_mul,
      norm_natCast_eq_one_lt (Nat.succ_pos m) hnp, one_mul]
    exact ih (Nat.lt_of_succ_lt hnp)

private lemma norm_mul_le_one_cp {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans (by simpa using hy)

private lemma norm_coeff_xy_le_one_lt {d p : ℕ} [Fact p.Prime] [PrimeSevenModEight d] [PadicPlace p]
    (C : CMLattice d) :
    ∀ n : ℕ, n < p →
      ‖PowerSeries.coeff n (taylorVia ιₚ C.translatedX)‖ ≤ 1 ∧
      ‖PowerSeries.coeff n (taylorVia ιₚ C.translatedY)‖ ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnp
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, C.constantCoeff_taylorVia_translatedX,
        C.isSeriesGenerator_translatedY.constantCoeff_eq_zero]
      simp
    | succ m =>
      have hm_lt : m < p := Nat.lt_of_succ_lt hnp
      have hm1_norm : ‖((m + 1 : ℕ) : ℂ_[p])‖ = 1 := norm_natCast_eq_one_lt (Nat.succ_pos m) hnp
      have ha_le : ‖ιₚ C.a₁‖ ≤ 1 := C.norm_a₁_le_one
      have hx_le : ‖PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedX)‖ ≤ 1 := by
        have h_eq : ((m + 1 : ℕ) : ℂ_[p]) *
            PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedX) =
            2 * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) +
              ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedX) := by
          have h1 := congrArg (PowerSeries.coeff m) (C.derivative_taylorVia_translatedX ιₚ)
          rw [PowerSeries.coeff_derivative] at h1
          simp only [map_add, PowerSeries.coeff_C_mul] at h1
          have h2 : PowerSeries.coeff m (2 * taylorVia ιₚ C.translatedY) =
              2 * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) := by
            rw [show (2 : PowerSeries ℂ_[p]) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
          rw [h2] at h1; push_cast at h1 ⊢; linear_combination h1
        have h_rhs : ‖2 * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) +
            ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedX)‖ ≤ 1 := by
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · exact norm_mul_le_one_cp (natCast_mem (valRingCp p) 2) (ih m (Nat.lt_succ_self m) hm_lt).2
          · exact norm_mul_le_one_cp ha_le (ih m (Nat.lt_succ_self m) hm_lt).1
        have h_lhs := congrArg norm h_eq
        rw [norm_mul, hm1_norm, one_mul] at h_lhs
        exact h_lhs.le.trans h_rhs
      have hy_le : ‖PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedY)‖ ≤ 1 := by
        have h_eq : ((m + 1 : ℕ) : ℂ_[p]) *
            PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedY) =
            PowerSeries.coeff m (1 : PowerSeries ℂ_[p]) +
              3 * PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2) -
              ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedY) := by
          have h1 := congrArg (PowerSeries.coeff m) (C.derivative_taylorVia_translatedY ιₚ)
          rw [PowerSeries.coeff_derivative] at h1
          simp only [map_sub, map_add, PowerSeries.coeff_C_mul] at h1
          have h3 : PowerSeries.coeff m (3 * taylorVia ιₚ C.translatedX ^ 2) =
              3 * PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2) := by
            rw [show (3 : PowerSeries ℂ_[p]) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
          rw [h3] at h1; push_cast at h1 ⊢; linear_combination h1
        have h_sq_le : ‖PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2)‖ ≤ 1 := by
          rw [sq, PowerSeries.coeff_mul]
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
          have hsum : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
          exact norm_mul_le_one_cp (ih ab.1 (by omega) (by omega)).1 (ih ab.2 (by omega) (by omega)).1
        have h_one_le : ‖PowerSeries.coeff m (1 : PowerSeries ℂ_[p])‖ ≤ 1 := by cases m <;> simp
        have h_rhs : ‖PowerSeries.coeff m (1 : PowerSeries ℂ_[p]) +
            3 * PowerSeries.coeff m (taylorVia ιₚ C.translatedX ^ 2) -
            ιₚ C.a₁ * PowerSeries.coeff m (taylorVia ιₚ C.translatedY)‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h_one_le ?_)
            exact norm_mul_le_one_cp (natCast_mem (valRingCp p) 3) h_sq_le
          · rw [norm_neg]; exact norm_mul_le_one_cp ha_le (ih m (Nat.lt_succ_self m) hm_lt).2
        have h_lhs := congrArg norm h_eq
        rw [norm_mul, hm1_norm, one_mul] at h_lhs
        exact h_lhs.le.trans h_rhs
      exact ⟨hx_le, hy_le⟩

private lemma norm_coeff_theta_le_one_lt {d p : ℕ} [hp : Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] (C : CMLattice d) (hp2 : p ≠ 2) (hpd : p ≠ d) :
    ∀ n : ℕ, n < p → ‖PowerSeries.coeff n (taylorVia ιₚ C.θ)‖ ≤ 1 := by
  have h_g_le : ∀ n : ℕ, n < p → ‖PowerSeries.coeff n C.negLogTheta‖ ≤ 1 := by
    intro n hnp
    match n with
    | 0 => rw [PowerSeries.coeff_zero_eq_constantCoeff, C.constantCoeff_negLogTheta]; simp
    | 1 => simp [C.coeff_one_negLogTheta]
    | 2 =>
      have h_sq_d : ‖ιₚ (.I * √d)‖ = 1 := by
        have hsq : ‖ιₚ (.I * √d)‖ ^ 2 = 1 := by
          rw [← norm_pow, ← map_pow, mul_pow, Complex.I_sq, neg_one_mul,
            show ((√d : ℝ) : ℂ) ^ 2 = (d : ℂ) by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d),
            map_neg, map_natCast, norm_neg]
          exact ((hp.out.coprime_iff_not_dvd).2 fun hdvd ↦ hpd <|
            (Nat.prime_dvd_prime_iff_eq hp.out Fact.out).1 hdvd).norm_natCast_eq_one ℂ_[p]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq
      have h2_norm : ‖(2 : ℂ_[p])‖ = 1 :=
        (hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ hp2 <|
          (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 hdvd).norm_natCast_eq_one ℂ_[p]
      have h_bd := C.norm_sqrt_mul_coeff_two_negLogTheta_le_one (p := p)
      rwa [norm_mul, h_sq_d, one_mul, norm_mul, h2_norm, one_mul] at h_bd
    | m + 3 =>
      have h1 := congrArg (PowerSeries.coeff (m + 1)) (C.derivative_derivative_negLogTheta (p := p))
      simp only [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C,
        Nat.succ_ne_zero, ↓reduceIte, zero_add] at h1
      have h_eq : ((m + 3 : ℕ) : ℂ_[p]) * ((m + 2 : ℕ) : ℂ_[p]) *
          PowerSeries.coeff (m + 3) C.negLogTheta =
          PowerSeries.coeff (m + 1) (taylorVia ιₚ C.translatedX) := by
        push_cast at h1 ⊢; linear_combination h1
      have h_lhs := congrArg norm h_eq
      rw [norm_mul, norm_mul, norm_natCast_eq_one_lt (by omega) hnp,
        norm_natCast_eq_one_lt (by omega) (by omega), one_mul, one_mul] at h_lhs
      exact h_lhs.le.trans (norm_coeff_xy_le_one_lt C (m + 1) (by omega)).1
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnp
    cases n with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff, C.constantCoeff_taylorVia_theta]; simp
    | succ m =>
      have h1 := congrArg (PowerSeries.coeff m) (C.derivative_taylorVia_theta (p := p))
      have h_eq : ((m + 1 : ℕ) : ℂ_[p]) * PowerSeries.coeff (m + 1) (taylorVia ιₚ C.θ) =
          -(∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
            PowerSeries.coeff ab.1 (taylorVia ιₚ C.θ) *
              (PowerSeries.coeff (ab.2 + 1) C.negLogTheta * ((ab.2 + 1 : ℕ) : ℂ_[p]))) := by
        simpa [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, mul_comm] using h1
      have h_rhs : ‖-(∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff ab.1 (taylorVia ιₚ C.θ) *
            (PowerSeries.coeff (ab.2 + 1) C.negLogTheta * ((ab.2 + 1 : ℕ) : ℂ_[p])))‖ ≤ 1 := by
        rw [norm_neg]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
        have hsum : ab.1 + ab.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
        exact norm_mul_le_one_cp (ih ab.1 (by omega) (by omega))
          (norm_mul_le_one_cp (h_g_le (ab.2 + 1) (by omega)) (natCast_mem (valRingCp p) _))
      have h_lhs := congrArg norm h_eq
      rw [norm_mul, norm_natCast_eq_one_lt (Nat.succ_pos m) hnp, one_mul] at h_lhs
      exact h_lhs.le.trans h_rhs

private lemma norm_coeff_ps_mul_le_one_lt {p : ℕ} [Fact p.Prime] {F G : PowerSeries ℂ_[p]}
    (hF : ∀ n < p, ‖PowerSeries.coeff n F‖ ≤ 1) (hG : ∀ n < p, ‖PowerSeries.coeff n G‖ ≤ 1)
    {n : ℕ} (hn : n < p) : ‖PowerSeries.coeff n (F * G)‖ ≤ 1 := by
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
  exact norm_mul_le_one_cp (hF ab.1 (by omega)) (hG ab.2 (by omega))

private lemma norm_coeff_ps_pow_le_one_lt {p : ℕ} [Fact p.Prime] {F : PowerSeries ℂ_[p]}
    (hF : ∀ n < p, ‖PowerSeries.coeff n F‖ ≤ 1) (k : ℕ) :
    ∀ n < p, ‖PowerSeries.coeff n (F ^ k)‖ ≤ 1 := by
  induction k with
  | zero => intro n _; cases n <;> simp
  | succ k ih => intro n hn; rw [pow_succ]; exact norm_coeff_ps_mul_le_one_lt ih hF hn

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {y : PowerSeries R}
    (hy0 : PowerSeries.constantCoeff y = 0) :
    ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (y ^ k) = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, n, h => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    rcases Nat.eq_zero_or_pos ab.2 with h2 | h2
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hy0, mul_zero]
    · rw [coeff_pow_eq_zero_of_lt hy0 (by omega : ab.1 < k), zero_mul]

private lemma norm_coeff_mem_integralSeriesRing_le_one_lt {d p : ℕ} [Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] {C : CMLattice d} {R : PowerSeries ℂ_[p]}
    (hR : R ∈ C.integralSeriesRing) {n : ℕ} (hn : n < p) :
    ‖PowerSeries.coeff n R‖ ≤ 1 := by
  obtain ⟨H, hH_eq⟩ := C.mem_integralSeriesRing.1 hR
  rw [hH_eq]
  let y : PowerSeries ℂ_[p] := taylorVia ιₚ C.translatedY
  have hy0 : PowerSeries.constantCoeff y = 0 :=
    C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
  have hsub : PowerSeries.HasSubst y := PowerSeries.HasSubst.of_constantCoeff_zero hy0
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ ↦ ?_
    rw [smul_eq_mul]
    have hHk : ‖PowerSeries.coeff k (seriesToCp H)‖ ≤ 1 := by
      rw [seriesToCp, PowerSeries.coeff, MvPowerSeries.coeff_map]
      exact (PowerSeries.coeff k H).2
    exact norm_mul_le_one_cp hHk
      (norm_coeff_ps_pow_le_one_lt (fun m hm ↦ (norm_coeff_xy_le_one_lt C m hm).2) k n hn)
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hk (by rw [coeff_pow_eq_zero_of_lt hy0 (by omega), smul_zero])

/-- For any `C : CMLattice d`, prime `p` (`p ≠ 2, p ≠ d`), and `m`-torsion point `v` with `p ∤ m`
(`(m : ℂ) * v ∈ C.Λ`), every Taylor coefficient of `taylorVia ιₚ (C.twistedTranslate 1 v C.θ)` of
degree `< p` has `p`-adic norm `≤ 1`. -/
private lemma norm_coeff_twistedTranslate_theta_le_one_lt {d p : ℕ} [hp : Fact p.Prime]
    [PrimeSevenModEight d] [PadicPlace p] (C : CMLattice d) (hp2 : p ≠ 2) (hpd : p ≠ d)
    {m : ℕ} (hm_pos : 0 < m) (hp_m : ¬ p ∣ m) {v : ℂ} (hv : (m : ℂ) * v ∈ C.Λ)
    {n : ℕ} (hn : n < p) :
    ‖PowerSeries.coeff n (taylorVia ιₚ (C.twistedTranslate 1 v C.θ))‖ ≤ 1 := by
  have h_isog : C.IsIsogeny C.periodPair (conj (m : ℂ)) (m * m) := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have h1 : ((m : ℂ) : ℂ) ∈ quadInt d := natCast_mem (quadInt d) m
      simpa using C.mul_mem_of_quadInt h1 hx
    · simp
  obtain ⟨R, hR_mem, hR_eq⟩ := C.exists_rescale_twistedTranslate_eq_theta_pow_mul h_isog
    (Nat.cast_ne_zero.2 hm_pos.ne') hv
  have h_coeff := congrArg (PowerSeries.coeff n) hR_eq
  rw [PowerSeries.coeff_rescale] at h_coeff
  have hm_norm : ‖ιₚ (conj (m : ℂ))‖ = 1 := by
    simp only [map_natCast]
    exact (hp.out.coprime_iff_not_dvd.2 hp_m).norm_natCast_eq_one ℂ_[p]
  have h_lhs := congrArg norm h_coeff
  rw [norm_mul, norm_pow, hm_norm, one_pow, one_mul] at h_lhs
  rw [h_lhs]
  exact norm_coeff_ps_mul_le_one_lt
    (norm_coeff_ps_pow_le_one_lt (norm_coeff_theta_le_one_lt C hp2 hpd) (m * m))
    (fun k hk ↦ norm_coeff_mem_integralSeriesRing_le_one_lt hR_mem hk) hn

private lemma norm_coeff_subst_linear_le_one_lt {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]
    {F : PowerSeries ℂ_[p]} (hF : ∀ n < p, ‖PowerSeries.coeff n F‖ ≤ 1)
    {c : X → ℂ_[p]} (hc : ∀ x, ‖c x‖ ≤ 1) {α : X →₀ ℕ} (hα : α.degree < p) :
    ‖MvPowerSeries.coeff α (F.subst (linearSeries c))‖ ≤ 1 := by
  have h_chain := jet_subst_linearSeries (fun _ : Unit ↦ c) (MvPolynomial.monomial α 1) F
  have h_mon : linSubst (fun _ : Unit ↦ c) (MvPolynomial.monomial α 1) =
      (∏ x : X, c x ^ α x) • MvPolynomial.X () ^ α.degree := by
    simp only [linSubst, MvPolynomial.aeval_monomial]
    simp [Finsupp.prod_fintype, smul_pow, Finset.prod_smul, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum]
  rw [h_mon, MvPolynomial.X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jet_monomial,
    jet_monomial] at h_chain
  have h_prod_fact : ‖(∏ x : X, ((Nat.factorial (α x) : ℕ) : ℂ_[p]))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun x _ ↦ norm_fact_eq_one_lt ?_
    have hx_le : α x ≤ α.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    exact lt_of_le_of_lt hx_le hα
  have h_eq : (∏ x : X, ((Nat.factorial (α x) : ℕ) : ℂ_[p])) *
      MvPowerSeries.coeff α (F.subst (linearSeries c)) =
      (∏ x : X, c x ^ α x) * (((Nat.factorial α.degree : ℕ) : ℂ_[p]) * PowerSeries.coeff α.degree F) := by
    simpa [PowerSeries.subst_def, Finsupp.prod_fintype, PowerSeries.coeff, mul_comm, mul_left_comm,
      mul_assoc] using h_chain
  have h_lhs := congrArg norm h_eq
  rw [norm_mul, h_prod_fact, one_mul] at h_lhs
  rw [h_lhs]
  refine norm_mul_le_one_cp ?_ ?_
  · rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc x)
  · rw [norm_mul, norm_fact_eq_one_lt hα, one_mul]
    exact hF α.degree hα

private lemma norm_coeff_mv_mul_le_one_lt {p : ℕ} [Fact p.Prime] {X : Type}
    {F G : MvPowerSeries X ℂ_[p]}
    (hF : ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α F‖ ≤ 1)
    (hG : ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α G‖ ≤ 1)
    {α : X →₀ ℕ} (hα : α.degree < p) :
    ‖MvPowerSeries.coeff α (F * G)‖ ≤ 1 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
  have hsum : ab.1.degree + ab.2.degree = α.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hab]
  exact norm_mul_le_one_cp (hF ab.1 (by omega)) (hG ab.2 (by omega))

private lemma norm_coeff_mv_prod_le_one_lt {p : ℕ} [Fact p.Prime] {X ι : Type}
    (s : Finset ι) {F : ι → MvPowerSeries X ℂ_[p]}
    (hF : ∀ i ∈ s, ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α (F i)‖ ≤ 1) :
    ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α (∏ i ∈ s, F i)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α _
    rw [Finset.prod_empty, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | insert i s hi ih =>
    intro α hα
    rw [Finset.prod_insert hi]
    exact norm_coeff_mv_mul_le_one_lt (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) hα

private lemma idealMap_mul_starIdeal_rat (P : Parameters ℚ) (s : ℕ) {q : ℕ}
    (𝔮 : Ideal (𝓞 P.F)) (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {(q : 𝓞 P.F)}) :
    let I_q : Ideal (𝓞 (P.E s)) := 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
    I_q * starIdeal I_q = Ideal.span {(q : 𝓞 (P.E s))} := by
  intro I_q
  have h_smap : starIdeal I_q = (starIdeal 𝔮).map (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := by
    have h_sc (c : 𝓞 P.F) :
        star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) c) = algebraMap (𝓞 P.F) (𝓞 (P.E s)) (star c) := by
      apply Subtype.ext; apply (Φ (P.basePlaceE s)).injective
      change Φ (P.basePlaceE s) (star (algebraMap P.F (P.E s) (c : P.F))) =
        Φ (P.basePlaceE s) (algebraMap P.F (P.E s) ((star c : 𝓞 P.F) : P.F))
      rw [map_star_complex, P.phi_algebraMap_F_rat, P.phi_algebraMap_F_rat]
      exact (map_star_complex P.F.val.toRingHom (c : P.F)).symm
    apply le_antisymm
    · rw [starIdeal, Ideal.map_map, Ideal.map_le_iff_le_comap]
      intro c hc; rw [Ideal.mem_comap]
      change star (algebraMap (𝓞 P.F) (𝓞 (P.E s)) c) ∈ _
      rw [h_sc]; exact Ideal.mem_map_of_mem _ (mem_starIdeal_iff.2 (by simpa using hc))
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc; rw [Ideal.mem_comap, mem_starIdeal_iff, h_sc]
      exact Ideal.mem_map_of_mem _ (mem_starIdeal_iff.1 hc)
  rw [h_smap, ← Ideal.map_mul, h𝔮, Ideal.map_span, Set.image_singleton, map_natCast]

private lemma exists_thetaQ_of_S_q (P : Parameters ℚ) (s : ℕ)
    {p q : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hsplit_p : SplitsCompletely (P.E s) p)
    {I_q : Ideal (𝓞 (P.E s))} (hIq_mul : I_q * starIdeal I_q = Ideal.span {(q : 𝓞 (P.E s))})
    (S_q : (P.Φ s × Unit → ℂ) → ℂ)
    (hS_q_mem : S_q ∈ (scaledFockForm P s q ((P.q₁ s : ℤ) • realIdealLattice P s I_q)).thetaSpace
      (scaledFockMultiplier P s q))
    (hS_q_zero : S_q 0 = 1)
    (hS_q_norm : (scaledFockForm P s q ((P.q₁ s : ℤ) • realIdealLattice P s I_q)).thetaNorm
      (padicValC p) S_q = 1) :
    let L_q : Submodule ℤ (P.Φ s × Unit → ℂ) := realIdealLattice P s I_q
    let L₁ : Submodule ℤ (P.Φ s × Unit → ℂ) := (P.q₁ s : ℤ) • L_q
    let B_q : ThetaTori.LatticeForm L_q := scaledFockForm P s q L_q
    let B₁ : ThetaTori.LatticeForm L₁ := scaledFockForm P s q L₁
    let χ_q : (P.Φ s × Unit → ℂ) → ℂ := scaledFockMultiplier P s q
    ∃ Θ_q : (P.Φ s × Unit → ℂ) → ℂ,
      Θ_q ∈ B_q.thetaSpace χ_q ∧
      B_q.thetaNorm (padicValC p) Θ_q = 1 ∧
      (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ z, Θ_q (-z) = ε * Θ_q z) ∧
      (∃ u₀ : P.Φ s × Unit → ℂ, (P.q₁ s : ℤ) • u₀ ∈ L_q ∧
        padicValC p (B_q.thetaShift u₀ Θ_q 0) = 1) ∧
      (∀ u' ∈ B₁.dualLattice, (P.q₁ s : ℤ) • u' ∈ L_q) ∧
      Θ_q ∈ Submodule.span (padicValC p).valuationSubring
        (Set.range fun u' : B₁.dualLattice ↦ B₁.thetaShift u'.1 S_q) := by
  intro L_q L₁ B_q B₁ χ_q
  obtain ⟨hp2, _⟩ := splitsCompletely_ne_two_and_ne_d P s hsplit_p
  have hp_q₁ : ¬ p ∣ P.q₁ s := not_dvd_q₁_of_splitsCompletely P s hsplit_p
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ I_q :=
    (Ideal.mul_le_left (I := I_q) (J := starIdeal I_q)) (hIq_mul ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice L_q := isFullRankLattice_realIdealLattice P s hq.ne_zero hq_mem_Iq
  have : IsFullRankLattice L₁ := isFullRankLattice_nsmul L_q (NeZero.ne (P.q₁ s))
  have h_herm_q := isHermitianAction_scaledFockForm P s hq.pos hIq_mul
  have h_dim1 : Module.finrank ℂ (B_q.thetaSpace χ_q) = 1 := by
    have h_sq := (@IsAppellHumbert.finrank_sq_eq_relIndex (P.Φ s × Unit → ℂ) _ L_q _ B_q χ_q
      h_herm_q.isAppellHumbert (isPosRiemann_of_re_pos h_herm_q.pos)).2.1
    rw [dualLattice_scaledFockForm_eq_self P s hq.pos hIq_mul, AddSubgroup.relIndex_self] at h_sq
    nlinarith
  have h_nontriv : Nontrivial (B_q.thetaSpace χ_q) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ (B_q.thetaSpace χ_q))
  obtain ⟨⟨Θ₀, hΘ₀_mem⟩, hΘ₀_ne_sub⟩ := exists_ne (0 : B_q.thetaSpace χ_q)
  have hΘ₀_ne : Θ₀ ≠ 0 := fun h0 ↦ hΘ₀_ne_sub (Subtype.ext h0)
  have hΘ₀_mem1 : Θ₀ ∈ B₁.thetaSpace χ_q :=
    ⟨hΘ₀_mem.1, fun l hl z ↦ hΘ₀_mem.2 l (by
      obtain ⟨x, hx, rfl⟩ := hl; exact L_q.smul_mem (P.q₁ s : ℤ) hx) z⟩
  have h_G₁ : ThetaTori.HasGoodReduction B₁ χ_q (padicValC p) 2 := by
    have h := hasGoodReduction_nsmul_realIdealLattice P s hsplit_p hq.pos (NeZero.ne (P.q₁ s)) hp_q₁
      one_ne_zero (by simp [hp.out.ne_one]) one_lt_two
      (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)) hIq_mul
    simpa only [one_smul, pow_one] using h
  let M_Θ₀ : Submodule (padicValC p).valuationSubring ((P.Φ s × Unit → ℂ) → ℂ) :=
    Submodule.span (padicValC p).valuationSubring (Set.range fun u' : B₁.dualLattice ↦ B₁.thetaShift u'.1 Θ₀)
  obtain ⟨c_sc, x_sc, hx_sc_mem, hSq_eq, hSq_norm_eq⟩ :=
    h_G₁.exists_smul_thetaNorm_eq (M := M_Θ₀) hΘ₀_mem1 hΘ₀_ne le_rfl h_G₁.isAppellHumbert hΘ₀_mem1 hS_q_mem
      (fun u' hu' ↦ Submodule.subset_span ⟨⟨u', hu'⟩, rfl⟩)
  let Θ_q : (P.Φ s × Unit → ℂ) → ℂ := c_sc • Θ₀
  have hΘ_q_mem : Θ_q ∈ B_q.thetaSpace χ_q := (B_q.thetaSpace χ_q).smul_mem c_sc hΘ₀_mem
  have hΘ_q_mem1 : Θ_q ∈ B₁.thetaSpace χ_q := (B₁.thetaSpace χ_q).smul_mem c_sc hΘ₀_mem1
  have h_tor_eq : ThetaTori.torsionPoints L_q = ThetaTori.torsionPoints L₁ := by
    ext z
    constructor
    · rintro ⟨n, hn, hnz⟩
      exact ⟨P.q₁ s * n, mul_ne_zero (NeZero.ne _) hn, by
        rw [mul_smul]
        have h1 : (P.q₁ s : ℤ) • (n • z) ∈ L₁ := Submodule.smul_mem_pointwise_smul _ (P.q₁ s : ℤ) _ hnz
        simpa using h1⟩
    · rintro ⟨n, hn, hnz⟩
      obtain ⟨y, hy, hy_eq⟩ := hnz
      exact ⟨n, hn, by
        have h1 : n • z = (P.q₁ s : ℤ) • y := hy_eq.symm
        rw [h1]; exact L_q.smul_mem (P.q₁ s : ℤ) hy⟩
  have hΘ_q_norm1 : B₁.thetaNorm (padicValC p) Θ_q = 1 := by
    rw [show Θ_q = c_sc • Θ₀ from rfl, ThetaTori.thetaNorm_smul, ← hSq_norm_eq, hS_q_norm]
  have hΘ_q_norm : B_q.thetaNorm (padicValC p) Θ_q = 1 := by
    rw [← hΘ_q_norm1]
    have heq : Set.range (B_q.sizeAt (padicValC p) Θ_q) = Set.range (B₁.sizeAt (padicValC p) Θ_q) := by
      ext r
      constructor
      · rintro ⟨⟨z, hz⟩, rfl⟩; exact ⟨⟨z, h_tor_eq ▸ hz⟩, rfl⟩
      · rintro ⟨⟨z, hz⟩, rfl⟩; exact ⟨⟨z, h_tor_eq.symm ▸ hz⟩, rfl⟩
    change sSup (Set.range (B_q.sizeAt (padicValC p) Θ_q)) = sSup (Set.range (B₁.sizeAt (padicValC p) Θ_q))
    rw [heq]
  have hΘ_q_parity : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ z, Θ_q (-z) = ε * Θ_q z := by
    have hΘ_q_ne : Θ_q ≠ 0 := fun h0 ↦ by
      rw [h0, ThetaTori.thetaNorm_zero] at hΘ_q_norm; exact zero_ne_one hΘ_q_norm
    let Θ_neg : (P.Φ s × Unit → ℂ) → ℂ := fun z ↦ Θ_q (-z)
    have hΘ_neg_mem : Θ_neg ∈ B_q.thetaSpace χ_q := by
      refine ⟨hΘ_q_mem.1.comp differentiable_id.neg, fun l hl z ↦ ?_⟩
      have h_per := hΘ_q_mem.2 (-l) (neg_mem hl) (-z)
      have h_neg_add : -(z + l) = -z + (-l) := by abel
      have h_chi_neg : χ_q (-l) = χ_q l := by
        simp [χ_q, scaledFockMultiplier, ThetaTori.canonicalMultiplier]
      have h_B_neg (u₁ u₂ : P.Φ s × Unit → ℂ) : B_q (-u₁) (-u₂) = B_q u₁ u₂ := by
        simp [B_q, scaledFockForm_apply]
      change Θ_q (-(z + l)) = _
      rw [h_neg_add, h_per, h_chi_neg, h_B_neg, h_B_neg]
    have h_exists_c : ∃ ε : ℂ, Θ_neg = ε • Θ_q := by
      have : FiniteDimensional ℂ (B_q.thetaSpace χ_q) :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ (B_q.thetaSpace χ_q))
      have h_span : Submodule.span ℂ ({⟨Θ_q, hΘ_q_mem⟩} : Set (B_q.thetaSpace χ_q)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [h_dim1, finrank_span_singleton (show (⟨Θ_q, hΘ_q_mem⟩ : B_q.thetaSpace χ_q) ≠ 0 from
          fun h ↦ hΘ_q_ne (congrArg Subtype.val h))]
      have hmem : (⟨Θ_neg, hΘ_neg_mem⟩ : B_q.thetaSpace χ_q) ∈
          Submodule.span ℂ ({⟨Θ_q, hΘ_q_mem⟩} : Set (B_q.thetaSpace χ_q)) := by
        rw [h_span]; trivial
      obtain ⟨ε, hε⟩ := Submodule.mem_span_singleton.1 hmem
      exact ⟨ε, congrArg Subtype.val hε.symm⟩
    obtain ⟨ε, hε⟩ := h_exists_c
    have hε_apply (z : P.Φ s × Unit → ℂ) : Θ_q (-z) = ε * Θ_q z := congrFun hε z
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, Θ_q z₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hΘ_q_ne (funext h0)
    have hε_sq : ε ^ 2 = 1 := by
      have h1 : Θ_q z₀ = ε * (ε * Θ_q z₀) := by
        calc Θ_q z₀ = Θ_q (-(-z₀)) := by rw [neg_neg]
          _ = ε * Θ_q (-z₀) := hε_apply (-z₀)
          _ = ε * (ε * Θ_q z₀) := by rw [hε_apply z₀]
      have h2 : (ε ^ 2 - 1) * Θ_q z₀ = 0 := by linear_combination -h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hz₀)
    have hε_pm : ε = 1 ∨ ε = -1 := by
      have h0 : (ε - 1) * (ε + 1) = 0 := by linear_combination hε_sq
      rcases mul_eq_zero.1 h0 with h1 | h2
      · exact Or.inl (sub_eq_zero.1 h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    exact ⟨ε, hε_pm, hε_apply⟩
  have h_dual_q₁ : ∀ u' ∈ B₁.dualLattice, (P.q₁ s : ℤ) • u' ∈ L_q := by
    intro u' hu'
    have hmem : (P.q₁ s : ℤ) • u' ∈ B_q.dualLattice := by
      intro l hl
      obtain ⟨n, hn⟩ := hu' ((P.q₁ s : ℤ) • l) (Submodule.smul_mem_pointwise_smul l (P.q₁ s : ℤ) _ hl)
      refine ⟨n, ?_⟩
      have h1 : B_q.riemannForm ((P.q₁ s : ℤ) • u') l = (P.q₁ s : ℝ) * B_q.riemannForm u' l := by
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]; push_cast; rfl
      have h2 : B₁.riemannForm u' ((P.q₁ s : ℤ) • l) = (P.q₁ s : ℝ) * B_q.riemannForm u' l := by
        rw [map_zsmul, zsmul_eq_mul]; push_cast; rfl
      rw [h1, ← h2, hn]
    rwa [dualLattice_scaledFockForm_eq_self P s hq.pos hIq_mul] at hmem
  have h_unit_reading : ∃ u₀ : P.Φ s × Unit → ℂ, (P.q₁ s : ℤ) • u₀ ∈ L_q ∧
      padicValC p (B_q.thetaShift u₀ Θ_q 0) = 1 := by
    by_contra h_all
    push Not at h_all
    have h_lt (u' : B₁.dualLattice) : padicValC p (B₁.thetaShift u'.1 Θ_q 0) < 1 := by
      have hle : padicValC p (B₁.thetaShift u'.1 Θ_q 0) ≤ 1 := by
        have htor : u'.1 ∈ ThetaTori.torsionPoints L₁ :=
          ⟨P.q₁ s * P.q₁ s, mul_ne_zero (NeZero.ne _) (NeZero.ne _), by
            have h1 := h_dual_q₁ u'.1 u'.2
            have h2 : (P.q₁ s * P.q₁ s) • u'.1 = (P.q₁ s : ℤ) • ((P.q₁ s : ℤ) • u'.1) := by
              rw [smul_smul]; norm_cast
            rw [h2]; exact Submodule.smul_mem_pointwise_smul _ (P.q₁ s : ℤ) _ h1⟩
        have hbdd : BddAbove (Set.range (B₁.sizeAt (padicValC p) Θ_q)) :=
          ThetaTori.bddAbove_of_mem_sizes (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace h_G₁.toIsAmpleType hΘ_q_mem1)
        exact (le_ciSup hbdd ⟨u'.1, htor⟩).trans_eq hΘ_q_norm1
      exact lt_of_le_of_ne hle (h_all u'.1 (h_dual_q₁ u'.1 u'.2))
    have h_span_lt : ∀ y ∈ M_Θ₀, padicValC p (c_sc * y 0) < 1 := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp) (fun a b' _ _ ha hb' ↦ ?_) (fun r a _ ha ↦ ?_) hy
      · rintro _ ⟨u', rfl⟩
        have h1 : c_sc * B₁.thetaShift u'.1 Θ₀ 0 = B₁.thetaShift u'.1 Θ_q 0 := by
          simp [Θ_q, map_smul]
        rw [h1]; exact h_lt u'
      · rw [Pi.add_apply, mul_add]
        exact ((padicValC p).map_add _ _).trans_lt (max_lt ha hb')
      · change padicValC p (c_sc * (r.1 * a 0)) < 1
        rw [mul_left_comm, map_mul]
        calc padicValC p r.1 * padicValC p (c_sc * a 0)
            ≤ 1 * padicValC p (c_sc * a 0) := mul_le_mul_of_nonneg_right r.2 (NNReal.zero_le_coe.trans le_rfl)
          _ < 1 := by simpa using ha
    have h_lt1 := h_span_lt x_sc hx_sc_mem
    have h_eq1 : c_sc * x_sc 0 = 1 := by
      have := congrFun hSq_eq 0; simpa [hS_q_zero] using this.symm
    rw [h_eq1, map_one] at h_lt1
    exact lt_irrefl 1 h_lt1
  let M_Sq : Submodule (padicValC p).valuationSubring ((P.Φ s × Unit → ℂ) → ℂ) :=
    Submodule.span (padicValC p).valuationSubring (Set.range fun u' : B₁.dualLattice ↦ B₁.thetaShift u'.1 S_q)
  have hΘ_q_in_MSq : Θ_q ∈ M_Sq := by
    refine h_G₁.mem_of_mem_normBall hS_q_mem le_rfl h_G₁.isAppellHumbert hS_q_mem hΘ_q_mem1
      (fun u' hu' ↦ Submodule.subset_span ⟨⟨u', hu'⟩, rfl⟩) ?_
    rw [h_G₁.mem_normBall]
    exact ⟨hΘ_q_mem1, by rw [hΘ_q_norm1, hS_q_norm]⟩
  exact ⟨Θ_q, hΘ_q_mem, hΘ_q_norm, hΘ_q_parity, h_unit_reading, h_dual_q₁, hΘ_q_in_MSq⟩

private lemma exists_taylor_int_of_mem_span_shifts_S_q (P : Parameters ℚ) (s : ℕ)
    {p q : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hsplit_p : SplitsCompletely (P.E s) p)
    {I_q : Ideal (𝓞 (P.E s))} (hIq_mul : I_q * starIdeal I_q = Ideal.span {(q : 𝓞 (P.E s))})
    {C' : CMLattice P.d} {I_fr : Type} [Fintype I_fr]
    (A : I_fr × Unit → (P.Φ s × Unit → ℂ) →L[ℂ] ℂ)
    (μ : I_fr × Unit → P.Φ s → ℂ)
    (h_iso_sum : (∑ i : I_fr × Unit, pullForm (A i) ((1 : ℕ) • C'.hermitianForm)) =
      (scaledFockForm P s q (realIdealLattice P s I_q) : RealComplexForm (P.Φ s × Unit → ℂ)))
    (hA_mem : ∀ i {l}, l ∈ (P.q₁ s : ℤ) • realIdealLattice P s I_q → A i l ∈ C'.Λ)
    (hA_scale : ∀ i (z : P.Φ s → ℂ), A i (fun x ↦ P.jetScale s * z x.1) = ∑ σ : P.Φ s, μ i σ * z σ)
    (hμ_le : ∀ i σ, ‖ιₚ (μ i σ)‖ ≤ 1)
    {S_q Θ_q : (P.Φ s × Unit → ℂ) → ℂ}
    (hS_q_eq : S_q = ∏ i : I_fr × Unit, C'.θ ∘ A i)
    (hS_q_mem : S_q ∈ (scaledFockForm P s q ((P.q₁ s : ℤ) • realIdealLattice P s I_q)).thetaSpace
      (scaledFockMultiplier P s q))
    (h_dual_q₁ : ∀ u' ∈ (scaledFockForm P s q ((P.q₁ s : ℤ) • realIdealLattice P s I_q)).dualLattice,
      (P.q₁ s : ℤ) • u' ∈ realIdealLattice P s I_q)
    (hΘ_q_in : Θ_q ∈ Submodule.span (padicValC p).valuationSubring
      (Set.range fun u' : (scaledFockForm P s q ((P.q₁ s : ℤ) • realIdealLattice P s I_q)).dualLattice ↦
        (scaledFockForm P s q ((P.q₁ s : ℤ) • realIdealLattice P s I_q)).thetaShift u'.1 S_q))
    {m : ℕ} (hm_pos : 0 < m) (hp_m : ¬ p ∣ m)
    {t : P.Φ s × Unit → ℂ} (ht : (m : ℤ) • t ∈ realIdealLattice P s I_q) :
    ∃ T : MvPowerSeries (P.Φ s) ℂ,
      HasMvTaylor (fun z : P.Φ s → ℂ ↦
        (scaledFockForm P s q (realIdealLattice P s I_q)).thetaShift t Θ_q (fun x ↦ P.jetScale s * z x.1)) T ∧
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
  classical
  let L_q : Submodule ℤ (P.Φ s × Unit → ℂ) := realIdealLattice P s I_q
  let L₁ : Submodule ℤ (P.Φ s × Unit → ℂ) := (P.q₁ s : ℤ) • L_q
  let B_q : ThetaTori.LatticeForm L_q := scaledFockForm P s q L_q
  let B₁ : ThetaTori.LatticeForm L₁ := scaledFockForm P s q L₁
  let χ_q : (P.Φ s × Unit → ℂ) → ℂ := scaledFockMultiplier P s q
  obtain ⟨hp2, hpd⟩ := splitsCompletely_ne_two_and_ne_d P s hsplit_p
  have hp_q₁ : ¬ p ∣ P.q₁ s := not_dvd_q₁_of_splitsCompletely P s hsplit_p
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ I_q :=
    (Ideal.mul_le_left (I := I_q) (J := starIdeal I_q)) (hIq_mul ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice L_q := isFullRankLattice_realIdealLattice P s hq.ne_zero hq_mem_Iq
  have : IsFullRankLattice L₁ := isFullRankLattice_nsmul L_q (NeZero.ne (P.q₁ s))
  have h_herm_q := isHermitianAction_scaledFockForm P s hq.pos hIq_mul
  have h_G₁ : ThetaTori.HasGoodReduction B₁ χ_q (padicValC p) 2 := by
    have h := hasGoodReduction_nsmul_realIdealLattice P s hsplit_p hq.pos (NeZero.ne (P.q₁ s)) hp_q₁
      one_ne_zero (by simp [hp.out.ne_one]) one_lt_two
      (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)) hIq_mul
    simpa only [one_smul, pow_one] using h
  have h_gen_taylor (u' : B₁.dualLattice) :
      ∃ T : MvPowerSeries (P.Φ s) ℂ,
        HasMvTaylor (fun z : P.Φ s → ℂ ↦
          B_q.thetaShift t (B₁.thetaShift u'.1 S_q) (fun x ↦ P.jetScale s * z x.1)) T ∧
        ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
    have h_comp : B_q.thetaShift t (B₁.thetaShift u'.1 S_q) =
        Complex.exp (Real.pi * Complex.I * B_q.riemannForm t u'.1) • B_q.thetaShift (t + u'.1) S_q :=
      h_herm_q.isAppellHumbert.thetaShift_thetaShift t u'.1
    set ph : ℂ := Complex.exp (Real.pi * Complex.I * B_q.riemannForm t u'.1)
    have hph_norm : ‖ιₚ ph‖ = 1 := by
      have ht_tor : t ∈ ThetaTori.torsionPoints L_q := ⟨m, hm_pos.ne', by simpa using ht⟩
      have hu_tor : u'.1 ∈ ThetaTori.torsionPoints L_q :=
        ⟨P.q₁ s, NeZero.ne _, by simpa using h_dual_q₁ u'.1 u'.2⟩
      have h1 := h_herm_q.isAppellHumbert.valuation_exp_riemannForm (v := padicValC p)
        ⟨t, ht_tor⟩ ⟨u'.1, hu_tor⟩
      exact (padicValC_eq_one_iff ph).1 h1
    have h_sh_prod : B_q.thetaShift (t + u'.1) S_q =
        ∏ i : I_fr × Unit, C'.twistedTranslate 1 (A i (t + u'.1)) C'.θ ∘ A i := by
      have hB_eq : (B_q : RealComplexForm (P.Φ s × Unit → ℂ)) =
          ∑ i : I_fr × Unit, pullForm (A i) ((1 : ℕ) • C'.hermitianForm) := h_iso_sum.symm
      rw [hS_q_eq, hB_eq]
      exact thetaShift_prod (B := fun _ : I_fr × Unit ↦ (((1 : ℕ) • C'.hermitianForm : ThetaTori.LatticeForm C'.lattice) : RealComplexForm ℂ))
        (A := A) (f := fun _ ↦ C'.θ) (t + u'.1)
    let T_fac (i : I_fr × Unit) : MvPowerSeries (P.Φ s) ℂ :=
      (taylorAtZero (C'.twistedTranslate 1 (A i (t + u'.1)) C'.θ)).subst (linearSeries (μ i))
    let T : MvPowerSeries (P.Φ s) ℂ := ph • ∏ i : I_fr × Unit, T_fac i
    refine ⟨T, ?_, ?_⟩
    · have h_fun : (fun z : P.Φ s → ℂ ↦
          B_q.thetaShift t (B₁.thetaShift u'.1 S_q) (fun x ↦ P.jetScale s * z x.1)) =
          ph • ∏ i : I_fr × Unit, fun z : P.Φ s → ℂ ↦
            C'.twistedTranslate 1 (A i (t + u'.1)) C'.θ (∑ σ : P.Φ s, μ i σ * z σ) := by
        ext z; rw [h_comp, Pi.smul_apply, h_sh_prod]; simp [hA_scale]
      rw [h_fun]
      have h_diff_each (i : I_fr × Unit) :
          Differentiable ℂ (fun z : P.Φ s → ℂ ↦
            C'.twistedTranslate 1 (A i (t + u'.1)) C'.θ (∑ σ : P.Φ s, μ i σ * z σ)) := by
        have h_tw_diff : Differentiable ℂ (C'.twistedTranslate 1 (A i (t + u'.1)) C'.θ) := by
          have h_eq : C'.twistedTranslate 1 (A i (t + u'.1)) C'.θ =
              fun z ↦ Complex.exp (-((1 • C'.hermitianForm) (A i (t + u'.1)) z +
                (1 • C'.hermitianForm) (A i (t + u'.1)) (A i (t + u'.1)) / 2)) *
                C'.θ (z + A i (t + u'.1)) := by
            ext z; simp [CMLattice.twistedTranslate, RealComplexForm.thetaShift_apply, add_comm]
          rw [h_eq]
          have h_lin_B : Differentiable ℂ (fun z : ℂ ↦ (1 • C'.hermitianForm) (A i (t + u'.1)) z) :=
            ((1 • C'.hermitianForm) (A i (t + u'.1))).differentiable
          have hθd : Differentiable ℂ C'.θ := C'.differentiable_theta
          fun_prop
        exact h_tw_diff.comp (Differentiable.fun_sum fun σ _ ↦ (differentiable_apply σ).const_mul _)
      exact (HasMvTaylor.finset_prod Finset.univ (fun i _ ↦ h_diff_each i) fun i _ ↦
        HasMvTaylor.comp_linearForm (μ i)).smul ph
        (differentiable_finset_prod_fn Finset.univ fun i _ ↦ h_diff_each i)
    · intro α hα
      rw [MvPowerSeries.coeff_smul, map_mul, norm_mul, hph_norm, one_mul,
        ← MvPowerSeries.coeff_map, map_prod]
      refine norm_coeff_mv_prod_le_one_lt Finset.univ (fun i _ β hβ ↦ ?_) α hα
      dsimp only [T_fac]
      rw [PowerSeries.map_subst (hasSubst_linearSeries (μ i))]
      have h_lin_map : (linearSeries (μ i)).map ιₚ = linearSeries (fun σ ↦ ιₚ (μ i σ)) := by
        simp [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul]
      rw [h_lin_map]
      have h_tor_i : ((m * P.q₁ s ^ 2 : ℕ) : ℂ) * A i (t + u'.1) ∈ C'.Λ := by
        have h_mem_L1 : (m * P.q₁ s ^ 2 : ℤ) • (t + u'.1) ∈ L₁ := by
          have h1 : (m * P.q₁ s : ℤ) • (t + u'.1) ∈ L_q := by
            rw [smul_add]
            refine add_mem ?_ ?_
            · have h2 : (m * P.q₁ s : ℤ) • t = (P.q₁ s : ℤ) • ((m : ℤ) • t) := by
                rw [smul_smul]; ring_nf
              rw [h2]; exact L_q.smul_mem _ ht
            · have h2 : (m * P.q₁ s : ℤ) • u'.1 = (m : ℤ) • ((P.q₁ s : ℤ) • u'.1) := by
                rw [smul_smul]
              rw [h2]; exact L_q.smul_mem _ (h_dual_q₁ u'.1 u'.2)
          have h_eq : (m * P.q₁ s ^ 2 : ℤ) • (t + u'.1) =
              (P.q₁ s : ℤ) • ((m * P.q₁ s : ℤ) • (t + u'.1)) := by
            rw [smul_smul]; ring_nf
          rw [h_eq]
          exact Submodule.smul_mem_pointwise_smul _ (P.q₁ s : ℤ) _ h1
        have h_eq_A : ((m * P.q₁ s ^ 2 : ℕ) : ℂ) * A i (t + u'.1) =
            A i ((m * P.q₁ s ^ 2 : ℤ) • (t + u'.1)) := by
          rw [map_zsmul, zsmul_eq_mul]; push_cast; rfl
        rw [h_eq_A]
        exact hA_mem i h_mem_L1
      have hp_mq1 : ¬ p ∣ m * P.q₁ s ^ 2 := by
        refine hp.out.not_dvd_mul hp_m ?_
        rw [sq]; exact hp.out.not_dvd_mul hp_q₁ hp_q₁
      exact norm_coeff_subst_linear_le_one_lt
        (fun n hn ↦ norm_coeff_twistedTranslate_theta_le_one_lt C' hp2 hpd
          (mul_pos hm_pos (pow_pos (NeZero.pos (P.q₁ s)) 2)) hp_mq1 h_tor_i hn)
        (hμ_le i) hβ
  have h_MSq_taylor : ∀ y ∈ Submodule.span (padicValC p).valuationSubring
        (Set.range fun u' : B₁.dualLattice ↦ B₁.thetaShift u'.1 S_q),
      Differentiable ℂ y ∧
      ∃ T : MvPowerSeries (P.Φ s) ℂ,
        HasMvTaylor (fun z : P.Φ s → ℂ ↦ B_q.thetaShift t y (fun x ↦ P.jetScale s * z x.1)) T ∧
        ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨u', rfl⟩
      refine ⟨?_, h_gen_taylor u'⟩
      have hmem := h_G₁.isAppellHumbert.thetaShift_mem_of_mem_dualLattice u'.2 hS_q_mem
      exact hmem.1
    · refine ⟨differentiable_const 0, 0, ?_, fun _ _ ↦ by simp⟩
      simpa [map_zero] using HasMvTaylor.const (X := P.Φ s) 0
    · intro a b' _ _ ⟨ha_d, Ta, hTa, hTa_int⟩ ⟨hb_d, Tb, hTb, hTb_int⟩
      refine ⟨ha_d.add hb_d, Ta + Tb, ?_, fun α hα ↦ ?_⟩
      · have h_sh_d (f : (P.Φ s × Unit → ℂ) → ℂ) (hf : Differentiable ℂ f) :
            Differentiable ℂ (fun z : P.Φ s → ℂ ↦ B_q.thetaShift t f (fun x ↦ P.jetScale s * z x.1)) := by
          have h_lin : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ fun x : P.Φ s × Unit ↦ P.jetScale s * z x.1) :=
            differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _
          have h_sh_f : Differentiable ℂ (B_q.thetaShift t f) := by
            have h_eq : B_q.thetaShift t f = fun z ↦ Complex.exp (-(B_q t z + B_q t t / 2)) * f (z + t) := by
              ext z; simp [RealComplexForm.thetaShift_apply, add_comm]
            rw [h_eq]
            have h_B : Differentiable ℂ (fun z ↦ B_q t z) := (B_q t).differentiable
            have h_add : Differentiable ℂ (fun z ↦ f (z + t)) := hf.comp (differentiable_id.add_const t)
            fun_prop
          exact h_sh_f.comp h_lin
        have h_eq : (fun z : P.Φ s → ℂ ↦ B_q.thetaShift t (a + b') (fun x ↦ P.jetScale s * z x.1)) =
            (fun z ↦ B_q.thetaShift t a (fun x ↦ P.jetScale s * z x.1)) +
              (fun z ↦ B_q.thetaShift t b' (fun x ↦ P.jetScale s * z x.1)) := by
          ext z; simp [map_add]
        rw [h_eq]
        exact hTa.add (h_sh_d a ha_d) (h_sh_d b' hb_d) hTb
      · rw [map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hTa_int α hα) (hTb_int α hα))
    · intro r a _ ⟨ha_d, Ta, hTa, hTa_int⟩
      refine ⟨ha_d.const_smul r.1, r.1 • Ta, ?_, fun α hα ↦ ?_⟩
      · have h_sh_d : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ B_q.thetaShift t a (fun x ↦ P.jetScale s * z x.1)) := by
          have h_lin : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ fun x : P.Φ s × Unit ↦ P.jetScale s * z x.1) :=
            differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _
          have h_sh_f : Differentiable ℂ (B_q.thetaShift t a) := by
            have h_eq : B_q.thetaShift t a = fun z ↦ Complex.exp (-(B_q t z + B_q t t / 2)) * a (z + t) := by
              ext z; simp [RealComplexForm.thetaShift_apply, add_comm]
            rw [h_eq]
            have h_B : Differentiable ℂ (fun z ↦ B_q t z) := (B_q t).differentiable
            have h_add : Differentiable ℂ (fun z ↦ a (z + t)) := ha_d.comp (differentiable_id.add_const t)
            fun_prop
          exact h_sh_f.comp h_lin
        have h_eq : (fun z : P.Φ s → ℂ ↦ B_q.thetaShift t (r • a) (fun x ↦ P.jetScale s * z x.1)) =
            r.1 • (fun z ↦ B_q.thetaShift t a (fun x ↦ P.jetScale s * z x.1)) := by
          ext z; change B_q.thetaShift t (r.1 • a) _ = r.1 * _; rw [map_smul]; rfl
        rw [h_eq]
        exact hTa.smul r.1 h_sh_d
      · rw [MvPowerSeries.coeff_smul, map_mul]
        exact norm_mul_le_one_cp ((padicValC_le_one_iff r.1).1 r.2) (hTa_int α hα)
  exact (h_MSq_taylor Θ_q hΘ_q_in).2

/-- **Step 2 main theorem (`exists_thetaQ_and_taylor_int`):**
Constructs the normalized degree-1 theta function `Θ_q ∈ B_q.thetaSpace χ_q` (`thetaNorm = 1`,
`±`-parity, prime-to-`p` unit reading `u₀ ∈ q₁⁻¹ L_q`, and degree `< p` Taylor integrality on ALL
prime-to-`p` torsion shifts `m • t ∈ L_q`). -/
theorem exists_thetaQ_and_taylor_int (P : Parameters ℚ) (s : ℕ)
    {p q : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hpq : p ≠ q)
    (hsplit_p : SplitsCompletely (P.E s) p)
    (𝔮 : Ideal (𝓞 P.F))
    (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span {(q : 𝓞 P.F)}) :
    let I_q : Ideal (𝓞 (P.E s)) := 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
    let L_q : Submodule ℤ (P.Φ s × Unit → ℂ) := realIdealLattice P s I_q
    let B_q : ThetaTori.LatticeForm L_q := scaledFockForm P s q L_q
    let χ_q : (P.Φ s × Unit → ℂ) → ℂ := scaledFockMultiplier P s q
    ∃ Θ_q : (P.Φ s × Unit → ℂ) → ℂ,
      Θ_q ∈ B_q.thetaSpace χ_q ∧
      B_q.thetaNorm (padicValC p) Θ_q = 1 ∧
      (∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ z, Θ_q (-z) = ε * Θ_q z) ∧
      (∃ u₀ : P.Φ s × Unit → ℂ, (P.q₁ s : ℤ) • u₀ ∈ L_q ∧
        padicValC p (B_q.thetaShift u₀ Θ_q 0) = 1) ∧
      (∀ (m : ℕ), 0 < m → ¬ p ∣ m → ∀ t : P.Φ s × Unit → ℂ, (m : ℤ) • t ∈ L_q →
        ∃ T : MvPowerSeries (P.Φ s) ℂ,
          HasMvTaylor (fun z : P.Φ s → ℂ ↦ B_q.thetaShift t Θ_q (fun x ↦ P.jetScale s * z x.1)) T ∧
          ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1) := by
  intro I_q L_q B_q χ_q
  let L₁ : Submodule ℤ (P.Φ s × Unit → ℂ) := (P.q₁ s : ℤ) • L_q
  let B₁ : ThetaTori.LatticeForm L₁ := scaledFockForm P s q L₁
  have hp_q₁ : ¬ p ∣ P.q₁ s := not_dvd_q₁_of_splitsCompletely P s hsplit_p
  have hIq_mul : I_q * starIdeal I_q = Ideal.span {(q : 𝓞 (P.E s))} :=
    idealMap_mul_starIdeal_rat P s 𝔮 h𝔮
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ I_q :=
    (Ideal.mul_le_left (I := I_q) (J := starIdeal I_q)) (hIq_mul ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice L_q := isFullRankLattice_realIdealLattice P s hq.ne_zero hq_mem_Iq
  have : IsFullRankLattice L₁ := isFullRankLattice_nsmul L_q (NeZero.ne (P.q₁ s))
  -- Build `C'` and `u` for `𝔮`.
  obtain ⟨C', u, hC'_area, hC'_mem, hu_norm⟩ := exists_cmCurve_for_ideal P hq hpq 𝔮 h𝔮
  -- Tight frame `w : Fin (P.q₁ s) × Fin (P.q₁ s) → P.E s` of length `q₁ * q₁`.
  let I_fr := Fin (P.q₁ s) × Fin (P.q₁ s)
  let w : I_fr → P.E s := fun j ↦ P.ζ s ^ j.1.val
  have hw_frame : IsTightFrame w 1 (P.q₁ s * P.q₁ s) := by
    have h1 := isTightFrame_pow (P := P) (s := s) (P.isPrimitiveRoot_zeta (s := s))
    refine ⟨fun i ↦ h1.finiteImage_mem i.1, fun σ τ ↦ ?_⟩
    have hsum := h1.sum_mul_conj σ τ
    simp only [Pi.one_apply, Nat.cast_one, one_mul] at hsum ⊢
    rw [Fintype.sum_prod_type_right]
    simp_rw [show ∀ y : Fin (P.q₁ s),
      ∑ x : Fin (P.q₁ s), Φ σ (w (x, y)) * conj (Φ τ (w (x, y))) =
        if σ = τ then (P.q₁ s : ℂ) else 0 from fun _ ↦ hsum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero]
    rw [show (P.q₁ s : ℂ) * (P.q₁ s : ℂ) = ((P.q₁ s * P.q₁ s : ℕ) : ℂ) from (Nat.cast_mul _ _).symm]
  let b : ℂ := (u : ℂ) / (P.q₁ s : ℂ)
  let A (i : I_fr × Unit) : (P.Φ s × Unit → ℂ) →L[ℂ] ℂ :=
    resolutionLinearForm (b / P.areaScale) w i
  -- Exact Hermitian isometry: `∑ i, pullForm (A i) C'.hermitianForm = B_q`.
  have h_iso_sum : (∑ i : I_fr × Unit, pullForm (A i) ((1 : ℕ) • C'.hermitianForm)) =
      (B_q : RealComplexForm (P.Φ s × Unit → ℂ)) := by
    ext x y
    have h_area_sc : C'.area = ‖b * (Real.sqrt q : ℂ)‖ ^ 2 * (P.q₁ s * P.q₁ s : ℕ) * √P.d / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg q)]
      have hq1_ne : (P.q₁ s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne (P.q₁ s))
      have hb_norm : ‖b‖ ^ 2 = ‖(u : ℂ)‖ ^ 2 / (P.q₁ s : ℝ) ^ 2 := by
        simp [b, div_pow]
      have hq1_sq : ((P.q₁ s * P.q₁ s : ℕ) : ℝ) = (P.q₁ s : ℝ) ^ 2 := by
        rw [Nat.cast_mul, sq]
      rw [hb_norm, hC'_area, hq1_sq]
      field_simp [hq1_ne]
    have h_sum1 := sum_pullForm_resolutionLinearForm_apply (P := P) (s := s) (n := Unit)
      (C := C') (b := b * (Real.sqrt q : ℂ)) hw_frame h_area_sc x y
    have h_A_sc (i : I_fr × Unit) :
        resolutionLinearForm (b * (Real.sqrt q : ℂ) / P.areaScale) w i =
          (Real.sqrt q : ℂ) • A i := by
      ext z
      simp [A, resolutionLinearForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have h_pull_sc (i : I_fr × Unit) :
        pullForm (resolutionLinearForm (b * (Real.sqrt q : ℂ) / P.areaScale) w i)
            ((1 : ℕ) • C'.hermitianForm) x y =
          (q : ℂ) * pullForm (A i) ((1 : ℕ) • C'.hermitianForm) x y := by
      rw [h_A_sc i, one_smul]
      change (C'.hermitianForm : RealComplexForm ℂ) ((Real.sqrt q : ℝ) • A i x) ((Real.sqrt q : ℂ) • A i y) =
        (q : ℂ) * (C'.hermitianForm : RealComplexForm ℂ) (A i x) (A i y)
      rw [map_smul, map_smul, smul_apply, Complex.real_smul, smul_eq_mul]
      have hsq : ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) = (q : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
      calc (Real.sqrt q : ℂ) * ((Real.sqrt q : ℂ) * C'.hermitianForm (A i x) (A i y))
          = ((Real.sqrt q : ℂ) * (Real.sqrt q : ℂ)) * C'.hermitianForm (A i x) (A i y) := by ring
        _ = (q : ℂ) * C'.hermitianForm (A i x) (A i y) := by rw [hsq]
    have h_sum_eval (f : I_fr × Unit → RealComplexForm (P.Φ s × Unit → ℂ)) :
        (∑ i : I_fr × Unit, f i) x y = ∑ i : I_fr × Unit, f i x y := by
      simp
    rw [h_sum_eval] at h_sum1 ⊢
    simp_rw [Pi.one_apply, h_pull_sc, ← Finset.mul_sum] at h_sum1
    rw [scaledFockForm_apply, Complex.real_smul, show (((q : ℝ)⁻¹ : ℝ) : ℂ) = (q : ℂ)⁻¹ by push_cast; rfl]
    have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
    apply mul_left_cancel₀ hq_c
    rw [← mul_assoc, mul_inv_cancel₀ hq_c, one_mul, ← h_sum1]
  -- Periodicity: `A i` sends `L₁ = (P.q₁ s) • L_q` into `C'.Λ`.
  have hA_mem (i : I_fr × Unit) {l : P.Φ s × Unit → ℂ} (hl : l ∈ L₁) : A i l ∈ C'.Λ := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩ := hl
    have h_l_eq : (DistribSMul.toLinearMap ℤ (P.Φ s × Unit → ℂ) (P.q₁ s : ℤ)) (realImageHom γ) =
        (P.q₁ s : ℂ) • realImage γ := by
      ext p; simp [realImageHom]
    rw [h_l_eq, map_smul, smul_eq_mul]
    have h_real := resolutionLinearForm_realImage (P := P) (s := s) (b := b) (w := w) γ i
    change (P.q₁ s : ℂ) * A i (realImage γ) ∈ C'.Λ
    rw [show A i (realImage γ) = b * ∑ τ : P.Φ s, Φ τ (γ i.2) * conj (Φ τ (w i.1)) from h_real]
    have h_unit : i.2 = () := Subsingleton.elim _ _
    rw [h_unit]
    have h_tr_eq : ∑ τ : P.Φ s, Φ τ (γ ()) * conj (Φ τ (w i.1)) =
        ((Algebra.trace P.F (P.E s) (γ () * star (w i.1)) : P.F) : ℂ) := by
      rw [P.coe_trace_eq_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [map_mul, map_star_complex]; rfl
    obtain ⟨t, ht_mem, ht_eq⟩ := trace_star_mul_mem_ideal_of_mem_idealMulLattice P s hq.pos 𝔮 h𝔮
      (hw_frame.finiteImage_mem i.1) hγ
    rw [h_tr_eq, ← ht_eq, ← mul_assoc]
    have h_bq : (P.q₁ s : ℂ) * b = (u : ℂ) := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne (P.q₁ s)))
    rw [h_bq]
    exact hC'_mem t ht_mem
  -- Construct `S_q = ∏ i, C'.θ ∘ A i` (degree 1, `S_q 0 = 1`, `thetaNorm = 1`).
  let S_q : (P.Φ s × Unit → ℂ) → ℂ := ∏ i : I_fr × Unit, C'.θ ∘ A i
  have hθ_sec1 : C'.θ ∈ C'.sections 1 := by
    simpa [CMLattice.monomialSection] using C'.monomialSection_mem (1, 0, 0)
  have hS_q_mem : S_q ∈ B₁.thetaSpace χ_q := by
    have h_diff : Differentiable ℂ S_q :=
      differentiable_finset_prod_fn Finset.univ fun i _ ↦
        C'.differentiable_theta.comp (A i).differentiable
    refine ⟨h_diff, fun l hl z ↦ ?_⟩
    have h_norm_sh := normalizedShift_prod_comp_of_mem_lattice (P := P) (s := s) (n := Unit)
      (C := C') (m := fun _ ↦ 1) (f := fun _ ↦ C'.θ)
      (fun _ l' hl' ↦ thetaShift_of_mem hθ_sec1 hl')
      A (fun i ↦ hA_mem i hl)
    rw [h_iso_sum] at h_norm_sh
    have h_chi_eq : ThetaTori.canonicalMultiplier B_q (conj (quadGen P.d) • 1) l = χ_q l := by
      have h_star_beta : (((star (QuadField.betaK P.d) : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) =
          conj (quadGen P.d) :=
        map_star_complex (QuadField P.d).val.toRingHom (QuadField.betaK P.d : QuadField P.d)
      have h_b_eq : (conj (quadGen P.d) • (1 : (P.Φ s × Unit → ℂ) →L[ℂ] (P.Φ s × Unit → ℂ))) l =
          quadIntAction P s (star (QuadField.betaK P.d)) l := by
        ext p
        rw [smul_apply, one_apply_eq_self, Pi.smul_apply, quadIntAction_apply,
          Pi.smul_apply, h_star_beta]
      dsimp only [χ_q]
      rw [scaledFockMultiplier, ThetaTori.canonicalMultiplier, ThetaTori.canonicalMultiplier, h_b_eq]
      rfl
    have h_val := congrFun h_norm_sh z
    simp only [ThetaTori.normalizedShift, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      h_chi_eq, RealComplexForm.thetaShift_apply] at h_val
    have h_chi_ne : χ_q l ≠ 0 := by
      dsimp only [χ_q]
      rw [scaledFockMultiplier, ThetaTori.canonicalMultiplier]
      exact Complex.exp_ne_zero _
    set c_ch : ℂ := χ_q l
    set w_ex : ℂ := B₁ l z + B₁ l l / 2
    have h_neg : -(B_q l l / 2) + -(B_q l z) = -w_ex := by
      change -(B₁ l l / 2) + -(B₁ l z) = -(B₁ l z + B₁ l l / 2)
      ring
    rw [h_neg] at h_val
    have h_mul := congrArg ((c_ch * Complex.exp w_ex) * ·) h_val
    have h_exp1 : Complex.exp w_ex * Complex.exp (-w_ex) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h_simp : c_ch * Complex.exp w_ex * (c_ch⁻¹ * (Complex.exp (-w_ex) * S_q (z + l))) =
        S_q (z + l) := by
      calc _ = (c_ch * c_ch⁻¹) * (Complex.exp w_ex * Complex.exp (-w_ex)) * S_q (z + l) := by ring
        _ = S_q (z + l) := by rw [mul_inv_cancel₀ h_chi_ne, h_exp1, one_mul, one_mul]
    rw [h_simp] at h_mul
    exact h_mul
  have hS_q_size_le : ∀ t : ThetaTori.torsionPoints L₁, B₁.sizeAt (padicValC p) S_q t ≤ 1 := by
    intro t
    have h_sh : B₁.thetaShift t.1 S_q 0 = ∏ i : I_fr × Unit, C'.torsionValue 1 C'.θ (A i t.1) := by
      have h_eq : (B₁ : RealComplexForm (P.Φ s × Unit → ℂ)) =
          ∑ i : I_fr × Unit, pullForm (A i) ((1 : ℕ) • C'.hermitianForm) := h_iso_sum.symm
      rw [h_eq, thetaShift_prod]
      simp [CMLattice.torsionValue, CMLattice.twistedTranslate]
    rw [ThetaTori.LatticeForm.sizeAt, padicValC_le_one_iff, h_sh, map_prod, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    obtain ⟨m_t, hm_t_ne, hm_t_mem⟩ := t.2
    have h_tor : C'.IsTorsion (A i t.1) := ⟨m_t, hm_t_ne, by
      have h1 : (m_t : ℂ) * A i t.1 = A i (m_t • t.1) := by rw [map_nsmul, nsmul_eq_mul]
      rw [h1]; exact hA_mem i hm_t_mem⟩
    simpa [CMLattice.monomialSection] using
      C'.hasIntegralValues_monomialSection (1, 0, 0) (A i t.1) h_tor
  have hS_q_zero : S_q 0 = 1 := by simp [S_q]
  have hS_q_norm : B₁.thetaNorm (padicValC p) S_q = 1 := by
    apply le_antisymm (ciSup_le hS_q_size_le)
    have h0 : B₁.sizeAt (padicValC p) S_q 0 = 1 := by simp [ThetaTori.LatticeForm.sizeAt, hS_q_zero]
    have h_bdd : BddAbove (Set.range (B₁.sizeAt (padicValC p) S_q)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact hS_q_size_le t⟩
    exact h0 ▸ le_ciSup h_bdd 0
  -- Linear forms `μ i σ` of `A i` at scale `P.jetScale s`.
  let μ (i : I_fr × Unit) (σ : P.Φ s) : ℂ :=
    ((u : ℂ) / P.cmPeriod) * (P.periodFactor s / (P.q₁ s : ℂ) * conj (Φ σ (w i.1)))
  have hA_scale (i : I_fr × Unit) (z : P.Φ s → ℂ) :
      A i (fun x : P.Φ s × Unit ↦ P.jetScale s * z x.1) = ∑ σ : P.Φ s, μ i σ * z σ := by
    have h_sc : b / P.areaScale * P.jetScale s = ((u : ℂ) / P.cmPeriod) * (P.periodFactor s / (P.q₁ s : ℂ)) := by
      rw [P.jetScale_eq_div s (Module.finrank_self ℚ)]
      have hq1_ne : (P.q₁ s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne (P.q₁ s))
      dsimp only [b]
      field_simp [hq1_ne, P.areaScale.ne_zero, P.cmPeriod.ne_zero]
    simp only [A, resolutionLinearForm, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [μ]
    linear_combination (conj (Φ σ (w i.1)) * z σ) * h_sc
  have hμ_le (i : I_fr × Unit) (σ : P.Φ s) : ‖ιₚ (μ i σ)‖ ≤ 1 := by
    have hq1_norm : ‖ιₚ (P.q₁ s : ℂ)‖ = 1 := by
      rw [map_natCast]
      exact (hp.out.coprime_iff_not_dvd.2 hp_q₁).norm_natCast_eq_one ℂ_[p]
    have hζ_le : ‖ιₚ (conj (Φ σ (w i.1)))‖ ≤ 1 := by
      have hpow : conj (Φ σ (w i.1)) ^ P.q₁ s = 1 := by
        dsimp only [w]
        rw [← map_pow, ← map_pow, pow_right_comm, P.isPrimitiveRoot_zeta.pow_eq_one, one_pow,
          map_one, map_one]
      exact norm_le_one_of_isIntegral ιₚ ⟨Polynomial.X ^ P.q₁ s - 1,
        Polynomial.monic_X_pow_sub_C _ (NeZero.ne _), by simp [hpow]⟩
    dsimp only [μ]
    rw [map_mul, norm_mul, hu_norm, one_mul, map_mul, map_div₀, norm_mul, norm_div,
      P.norm_iota_periodFactor_eq_one s hp_q₁, hq1_norm, div_one, one_mul]
    exact hζ_le
  obtain ⟨Θ_q, hΘ_q_mem, hΘ_q_norm, hΘ_q_parity, h_unit_reading, h_dual_q₁, hΘ_q_in_MSq⟩ :=
    exists_thetaQ_of_S_q P s hq hsplit_p hIq_mul S_q hS_q_mem hS_q_zero hS_q_norm
  have hΘ_q_taylor_int : ∀ (m : ℕ), 0 < m → ¬ p ∣ m → ∀ t : P.Φ s × Unit → ℂ, (m : ℤ) • t ∈ L_q →
      ∃ T : MvPowerSeries (P.Φ s) ℂ,
        HasMvTaylor (fun z : P.Φ s → ℂ ↦ B_q.thetaShift t Θ_q (fun x ↦ P.jetScale s * z x.1)) T ∧
        ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 :=
    fun _ hm_pos hp_m _ ht ↦
      exists_taylor_int_of_mem_span_shifts_S_q P s hq hsplit_p hIq_mul A μ h_iso_sum
        (fun i _ hl ↦ hA_mem i hl) hA_scale hμ_le rfl hS_q_mem h_dual_q₁ hΘ_q_in_MSq hm_pos hp_m ht
  exact ⟨Θ_q, hΘ_q_mem, hΘ_q_norm, hΘ_q_parity, h_unit_reading, hΘ_q_taylor_int⟩

end CMCurveAndThetaQ

/-! ## Section 3: Degree-`< p` Taylor integrality, Schwartz lift, `primeToP_oneCopy_level_surj`, & `ERH.thetaModel_rat` -/

section PrimeToPLevelSurj

private lemma norm_coeff_mv_pow_le_one_lt {p : ℕ} [Fact p.Prime] {X : Type}
    {F : MvPowerSeries X ℂ_[p]}
    (hF : ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α F‖ ≤ 1) (k : ℕ) :
    ∀ α : X →₀ ℕ, α.degree < p → ‖MvPowerSeries.coeff α (F ^ k)‖ ≤ 1 := by
  classical
  induction k with
  | zero =>
    intro α _
    rw [pow_zero, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro α hα
    rw [pow_succ]
    exact norm_coeff_mv_mul_le_one_lt ih hF hα

private lemma thetaShift_pow_eq {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    (B : ThetaTori.LatticeForm L) (a : V) (f : V → ℂ) (k : ℕ) :
    (k • B).thetaShift a (f ^ k) = (B.thetaShift a f) ^ k := by
  ext z
  simp only [RealComplexForm.thetaShift_apply, Pi.pow_apply, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  have h1 : (k • B) a z = (k : ℂ) * B a z := by
    change ((k : ℕ) • B a) z = _; rw [smul_apply, nsmul_eq_mul]
  have h2 : (k • B) a a = (k : ℂ) * B a a := by
    change ((k : ℕ) • B a) a = _; rw [smul_apply, nsmul_eq_mul]
  rw [h1, h2]
  ring

/-- **Automatic degree-`< p` Taylor integrality in prime-to-`p` degree `k`:**
every `g ∈ (k • B_q).thetaSpace (χ_q ^ k)` with `(k • B_q).thetaNorm (padicValC p) g ≤ 1` (`0 < k`,
`¬ p ∣ k`) has a multivariate Taylor series at scale `P.jetScale s` whose coefficients of degree
`< p` all have `p`-adic norm `≤ 1` (via `HasGoodReduction.mem_of_mem_normBall` on `Θ_q ^ k`). -/
private lemma exists_taylor_int_of_thetaNorm_le_one (P : Parameters ℚ) (s : ℕ)
    {p q k : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hsplit_p : SplitsCompletely (P.E s) p)
    (hk_pos : 0 < k) (hp_k : ¬ p ∣ k)
    {I_q : Ideal (𝓞 (P.E s))} (hIq_mul : I_q * starIdeal I_q = Ideal.span {(q : 𝓞 (P.E s))})
    {Θ_q : (P.Φ s × Unit → ℂ) → ℂ}
    (hΘ_q_mem : Θ_q ∈ (scaledFockForm P s q (realIdealLattice P s I_q)).thetaSpace
      (scaledFockMultiplier P s q))
    (hΘ_q_norm : (scaledFockForm P s q (realIdealLattice P s I_q)).thetaNorm (padicValC p) Θ_q = 1)
    (hΘ_q_taylor : ∀ (m : ℕ), 0 < m → ¬ p ∣ m → ∀ t : P.Φ s × Unit → ℂ,
      (m : ℤ) • t ∈ realIdealLattice P s I_q →
      ∃ T : MvPowerSeries (P.Φ s) ℂ,
        HasMvTaylor (fun z : P.Φ s → ℂ ↦
          (scaledFockForm P s q (realIdealLattice P s I_q)).thetaShift t Θ_q
            (fun x ↦ P.jetScale s * z x.1)) T ∧
        ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1)
    {g : (P.Φ s × Unit → ℂ) → ℂ}
    (hg_mem : g ∈ (k • scaledFockForm P s q (realIdealLattice P s I_q)).thetaSpace
      (scaledFockMultiplier P s q ^ k))
    (hg_norm : (k • scaledFockForm P s q (realIdealLattice P s I_q)).thetaNorm (padicValC p) g ≤ 1) :
    ∃ T : MvPowerSeries (P.Φ s) ℂ,
      HasMvTaylor (fun z : P.Φ s → ℂ ↦ g (fun x ↦ P.jetScale s * z x.1)) T ∧
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
  let L_q : Submodule ℤ (P.Φ s × Unit → ℂ) := realIdealLattice P s I_q
  let B_q : ThetaTori.LatticeForm L_q := scaledFockForm P s q L_q
  let χ_q : (P.Φ s × Unit → ℂ) → ℂ := scaledFockMultiplier P s q
  obtain ⟨hp2, _⟩ := splitsCompletely_ne_two_and_ne_d P s hsplit_p
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ I_q :=
    (Ideal.mul_le_left (I := I_q) (J := starIdeal I_q)) (hIq_mul ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice L_q := isFullRankLattice_realIdealLattice P s hq.ne_zero hq_mem_Iq
  have h_one_L : ((1 : ℕ) : ℤ) • realIdealLattice P s I_q = realIdealLattice P s I_q := by
    ext x; simp
  have h_Gk : ThetaTori.HasGoodReduction (k • B_q) (χ_q ^ k) (padicValC p) 2 := by
    have h := hasGoodReduction_nsmul_realIdealLattice P s hsplit_p hq.pos one_ne_zero
      (by simp [hp.out.ne_one]) hk_pos.ne' hp_k one_lt_two
      (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)) hIq_mul
    rw [h_one_L] at h
    exact h
  have hΘk_mem : Θ_q ^ k ∈ (k • B_q).thetaSpace (χ_q ^ k) := thetaSpace.pow hΘ_q_mem k
  have hΘk_norm : (k • B_q).thetaNorm (padicValC p) (Θ_q ^ k) = 1 := by
    rw [ThetaTori.thetaNorm_pow, hΘ_q_norm, one_pow]
  let M_gen : Submodule (padicValC p).valuationSubring ((P.Φ s × Unit → ℂ) → ℂ) :=
    Submodule.span (padicValC p).valuationSubring
      (Set.range fun a : (k • B_q).dualLattice ↦ (k • B_q).thetaShift a.1 (Θ_q ^ k))
  have hg_in : g ∈ M_gen := by
    refine h_Gk.mem_of_mem_normBall hΘk_mem le_rfl h_Gk.isAppellHumbert hΘk_mem hg_mem
      (fun a ha ↦ Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩) ?_
    rw [h_Gk.mem_normBall, hΘk_norm]
    exact ⟨hg_mem, hg_norm⟩
  have h_herm_q := isHermitianAction_scaledFockForm P s hq.pos hIq_mul
  have h_span_taylor : ∀ y ∈ M_gen,
      Differentiable ℂ y ∧
      ∃ T : MvPowerSeries (P.Φ s) ℂ,
        HasMvTaylor (fun z : P.Φ s → ℂ ↦ y (fun x ↦ P.jetScale s * z x.1)) T ∧
        ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, rfl⟩
      have ha_mem : (k : ℤ) • a.1 ∈ L_q := by
        have h1 : k • a.1 ∈ B_q.dualLattice := ThetaTori.mem_dualLattice_nsmul.mp a.2
        rw [dualLattice_scaledFockForm_eq_self P s hq.pos hIq_mul] at h1
        simpa using h1
      obtain ⟨Ta, hTa, hTa_int⟩ := hΘ_q_taylor k hk_pos hp_k a.1 ha_mem
      have h_sh_diff : Differentiable ℂ ((k • B_q).thetaShift a.1 (Θ_q ^ k)) :=
        (h_Gk.isAppellHumbert.thetaShift_mem_of_mem_dualLattice a.2 hΘk_mem).1
      have h_sh1_diff : Differentiable ℂ (fun z : P.Φ s → ℂ ↦
          B_q.thetaShift a.1 Θ_q (fun x ↦ P.jetScale s * z x.1)) := by
        have h_lin : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ fun x : P.Φ s × Unit ↦ P.jetScale s * z x.1) :=
          differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _
        exact (h_herm_q.isAppellHumbert.thetaShift_mem hΘ_q_mem a.1).1.comp h_lin
      refine ⟨h_sh_diff, Ta ^ k, ?_, ?_⟩
      · have h_fun : (fun z : P.Φ s → ℂ ↦ (k • B_q).thetaShift a.1 (Θ_q ^ k) (fun x ↦ P.jetScale s * z x.1)) =
            (fun z : P.Φ s → ℂ ↦ B_q.thetaShift a.1 Θ_q (fun x ↦ P.jetScale s * z x.1)) ^ k := by
          ext z; rw [thetaShift_pow_eq]; rfl
        rw [h_fun]
        exact hTa.pow h_sh1_diff k
      · intro α hα
        rw [← MvPowerSeries.coeff_map, map_pow]
        exact norm_coeff_mv_pow_le_one_lt
          (fun β hβ ↦ by rw [MvPowerSeries.coeff_map]; exact hTa_int β hβ) k α hα
    · refine ⟨differentiable_const 0, 0, HasMvTaylor.zero, fun _ _ ↦ by simp⟩
    · intro u v _ _ ⟨hu_d, Tu, hTu, hTu_int⟩ ⟨hv_d, Tv, hTv, hTv_int⟩
      have h_lin : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ fun x : P.Φ s × Unit ↦ P.jetScale s * z x.1) :=
        differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _
      refine ⟨hu_d.add hv_d, Tu + Tv, hTu.add (hu_d.comp h_lin) (hv_d.comp h_lin) hTv, fun α hα ↦ ?_⟩
      rw [map_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hTu_int α hα) (hTv_int α hα))
    · intro r u _ ⟨hu_d, Tu, hTu, hTu_int⟩
      have h_lin : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ fun x : P.Φ s × Unit ↦ P.jetScale s * z x.1) :=
        differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _
      refine ⟨hu_d.const_smul r.1, r.1 • Tu, hTu.smul r.1 (hu_d.comp h_lin), fun α hα ↦ ?_⟩
      rw [MvPowerSeries.coeff_smul, map_mul]
      exact norm_mul_le_one_cp ((padicValC_le_one_iff r.1).1 r.2) (hTu_int α hα)
  exact (h_span_taylor g hg_in).2

/-- Transport `HasMultiplicativeNorm` along a continuous `ℂ`-linear equivalence matching lattices. -/
private lemma hasMultiplicativeNorm_of_equiv {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    {v : Valuation ℂ ℝ≥0} {L_V : Submodule ℤ V} {L_W : Submodule ℤ W}
    (e : V ≃L[ℂ] W) (heL : ∀ x : V, x ∈ L_V ↔ e x ∈ L_W)
    (h_mult : ThetaTori.HasMultiplicativeNorm v L_W) :
    ThetaTori.HasMultiplicativeNorm v L_V := by
  have heL_symm (y : W) : y ∈ L_W ↔ e.symm y ∈ L_V := by
    rw [heL, e.apply_symm_apply]
  let eTor : ThetaTori.torsionPoints L_V ≃ ThetaTori.torsionPoints L_W :=
    { toFun := fun x ↦ ⟨e x.1, let ⟨n, hn, hnx⟩ := x.2; ⟨n, hn, by
        rw [← map_nsmul]; exact (heL _).1 hnx⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, let ⟨n, hn, hny⟩ := y.2; ⟨n, hn, by
        rw [← map_nsmul]; exact (heL_symm _).1 hny⟩⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  have h_pull_sizes : ∀ {B : ThetaTori.LatticeForm L_V} {φ : ThetaTori.torsionPoints L_V → ℝ≥0},
      φ ∈ B.sizes v →
      ∃ B' : ThetaTori.LatticeForm L_W, (fun y : ThetaTori.torsionPoints L_W ↦ φ (eTor.symm y)) ∈ B'.sizes v := by
    intro B φ hφ
    rcases hφ with @⟨χ, f, h_amp, hf⟩
    let B' : ThetaTori.LatticeForm L_W := RealComplexForm.pullForm e.symm.toContinuousLinearMap B
    refine ⟨B', ?_⟩
    have h_B'_app (y₁ y₂ : W) : B' y₁ y₂ = B (e.symm y₁) (e.symm y₂) := rfl
    have h_rf (y₁ y₂ : W) : B'.riemannForm y₁ y₂ = B.riemannForm (e.symm y₁) (e.symm y₂) := rfl
    have h_amp' : ThetaTori.IsAmpleType B' (fun y ↦ χ (e.symm y)) := by
      refine ⟨⟨fun y₁ y₂ ↦ h_amp.isAppellHumbert.re_symm _ _,
        fun y hy ↦ h_amp.isAppellHumbert.norm_eq_one _ ((heL_symm _).1 hy),
        fun y₁ hy₁ y₂ hy₂ ↦ by
          rw [map_add, h_rf]
          exact h_amp.isAppellHumbert.semicharacter _ ((heL_symm _).1 hy₁) _ ((heL_symm _).1 hy₂)⟩,
        ⟨fun y hy ↦ by
          have hne : e.symm y ≠ 0 := fun h0 ↦ hy (by simpa using congrArg e h0)
          rw [h_rf, map_smul]
          exact h_amp.isPosRiemann.riemannForm_pos (e.symm y) hne⟩,
        ?_⟩
      obtain ⟨n, hn, hχn⟩ := h_amp.finite_order
      exact ⟨n, hn, fun y hy ↦ hχn _ ((heL_symm _).1 hy)⟩
    have hf' : (fun y ↦ f (e.symm y)) ∈ B'.thetaSpace (fun y ↦ χ (e.symm y)) := by
      refine ⟨hf.1.comp e.symm.differentiable, fun l hl z ↦ ?_⟩
      have hl' : e.symm l ∈ L_V := (heL_symm l).1 hl
      simpa only [map_add, h_B'_app] using hf.2 (e.symm l) hl' (e.symm z)
    have h_sz_eq : B'.sizeAt v (fun y ↦ f (e.symm y)) = fun y ↦ B.sizeAt v f (eTor.symm y) := by
      ext y
      simp only [ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, h_B'_app, zero_add, map_zero]
      rfl
    rw [← h_sz_eq]
    exact ThetaTori.LatticeForm.sizes.of_mem_thetaSpace h_amp' hf'
  intro B C φ ψ hφ hψ
  obtain ⟨B', hφ'⟩ := h_pull_sizes hφ
  obtain ⟨C', hψ'⟩ := h_pull_sizes hψ
  have hm := h_mult hφ' hψ'
  have h1 : iSup (fun y : ThetaTori.torsionPoints L_W ↦ φ (eTor.symm y)) = iSup φ :=
    eTor.symm.surjective.iSup_comp φ
  have h2 : iSup (fun y : ThetaTori.torsionPoints L_W ↦ ψ (eTor.symm y)) = iSup ψ :=
    eTor.symm.surjective.iSup_comp ψ
  have h12 : iSup ((fun y : ThetaTori.torsionPoints L_W ↦ φ (eTor.symm y)) *
      (fun y : ThetaTori.torsionPoints L_W ↦ ψ (eTor.symm y))) = iSup (φ * ψ) :=
    eTor.symm.surjective.iSup_comp (φ * ψ)
  rw [h1, h2, h12] at hm
  exact hm

private lemma isFullRankLattice_of_equiv {V W : Type} [FinComplexSpace V] [FinComplexSpace W]
    {L_V : Submodule ℤ V} {L_W : Submodule ℤ W} [IsFullRankLattice L_W]
    (e : V ≃L[ℂ] W) (heL : ∀ x : V, x ∈ L_V ↔ e x ∈ L_W) :
    IsFullRankLattice L_V := by
  let f : L_V → L_W := fun x ↦ ⟨e x.1, (heL x.1).1 x.2⟩
  have hf_cont : Continuous f := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun x y h ↦
    Subtype.ext (e.injective (congrArg Subtype.val h))
  have : DiscreteTopology L_V := DiscreteTopology.of_continuous_injective hf_cont hf_inj
  have : IsZLattice ℝ L_V := by
    refine ⟨?_⟩
    rw [eq_top_iff]
    intro x _
    have hex : e x ∈ Submodule.span ℝ (L_W : Set W) := by
      rw [IsZLattice.span_top (K := ℝ) (L := L_W)]; trivial
    let eR : W →ₗ[ℝ] V := e.symm.toLinearMap.restrictScalars ℝ
    have h_map := Submodule.apply_mem_span_image_of_mem_span eR hex
    have h_eq : eR (e x) = x := e.symm_apply_apply x
    rw [h_eq] at h_map
    refine Submodule.span_mono ?_ h_map
    rintro _ ⟨y, hy, rfl⟩
    exact (heL (e.symm y)).2 (by simpa using hy)
  infer_instance

/-- **Prime-to-`p` 1-copy level-prime jet surjectivity at `k = ℚ` (`h_primeToP_surj`):**
closes the single remaining hypothesis of `New.Parameters.ratThetaModel_of_primeToP_level_surj`. -/
theorem primeToP_oneCopy_level_surj (P : Parameters ℚ) (s : ℕ)
    {p q : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hq : q.Prime) (hpq : p ≠ q)
    (hsplit_p : SplitsCompletely (P.E s) p) (_hsplit_q : SplitsCompletely (P.E s) q)
    (𝔮 : Ideal (𝓞 P.F))
    (h𝔮 : 𝔮 * starIdeal 𝔮 = Ideal.span ({(q : 𝓞 P.F)} : Set (𝓞 P.F)))
    (D : ℕ) (hD : 3 * D + 2 ≤ min p q)
    (α_tgt : JetModuleCriterion.JetIdx (P.Φ s) D) :
    let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    let I_q : Ideal (𝓞 (P.E s)) := 𝔮.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
    JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α_tgt.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
          ∃ F : 𝒮 W₁,
            (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
            IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I_q) (W₁.entireTheta F) ∧
            w = JetModuleCriterion.jetTrunc D
              (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                ((W₁.jetSeriesPi (fun _ ↦ P.jetScale s) F).map ιₚ))} := by
  classical
  intro W₁ I_q
  have h_val_eq : padicPlaceValuation p = padicValC p := Valuation.ext fun _ ↦ rfl
  have hp_q₁ : ¬ p ∣ P.q₁ s := not_dvd_q₁_of_splitsCompletely P s hsplit_p
  have hp3 : ¬ p ∣ 3 := fun h3 ↦ hp_q₁ (h3.trans ((show 3 ∣ 12 by decide).trans P.twelve_dvd_q₁))
  have hDp : D < p := by have := le_min_iff.1 hD; omega
  have hDq : 3 * D + 2 ≤ q := (le_min_iff.1 hD).2
  have hIq_mul : I_q * starIdeal I_q = Ideal.span {(q : 𝓞 (P.E s))} :=
    idealMap_mul_starIdeal_rat P s 𝔮 h𝔮
  have hq_mem_Iq : (q : 𝓞 (P.E s)) ∈ I_q :=
    (Ideal.mul_le_left (I := I_q) (J := starIdeal I_q)) (hIq_mul ▸ Ideal.subset_span rfl)
  let L_q : Submodule ℤ (P.Φ s × Unit → ℂ) := realIdealLattice P s I_q
  let B_q : ThetaTori.LatticeForm L_q := scaledFockForm P s q L_q
  let χ_q : (P.Φ s × Unit → ℂ) → ℂ := scaledFockMultiplier P s q
  have : IsFullRankLattice L_q := isFullRankLattice_realIdealLattice P s hq.ne_zero hq_mem_Iq
  have h_herm_q := isHermitianAction_scaledFockForm P s hq.pos hIq_mul
  -- Step 1: Obtain `Θ_q` and its prime-to-`p` degree-`< p` Taylor integrality on `(L_q, B_q, χ_q)`.
  obtain ⟨Θ_q, hΘ_q_mem, hΘ_q_norm, ⟨ε_par, hε_pm, hΘ_q_neg⟩, ⟨u₀, hu₀_mem, hu₀_unit⟩, hΘ_q_taylor⟩ :=
    exists_thetaQ_and_taylor_int P s hq hpq hsplit_p 𝔮 h𝔮
  -- Step 2: Transport `(L_q, B_q, χ_q, Θ_q)` along `eU : (P.Φ s → ℂ) ≃L[ℂ] (P.Φ s × Unit → ℂ)`
  -- and call `New.exists_cubic_tangent_basis_of_ratPrimeIdeal`.
  let eU : (P.Φ s → ℂ) ≃L[ℂ] (P.Φ s × Unit → ℂ) :=
    (LinearEquiv.funCongrLeft ℂ ℂ
      ({ toFun := fun x : P.Φ s × Unit ↦ x.1
         invFun := fun τ : P.Φ s ↦ (τ, ())
         left_inv := fun x ↦ Prod.ext rfl (Subsingleton.elim _ _)
         right_inv := fun _ ↦ rfl } : P.Φ s × Unit ≃ P.Φ s)).toContinuousLinearEquiv
  have heU_apply (z : P.Φ s → ℂ) (x : P.Φ s × Unit) : eU z x = z x.1 := rfl
  have heU_symm_apply (z : P.Φ s × Unit → ℂ) (τ : P.Φ s) : eU.symm z τ = z (τ, ()) := rfl
  let L_q0 : Submodule ℤ (P.Φ s → ℂ) := L_q.comap (eU.toLinearMap.restrictScalars ℤ)
  have heU_L (x : P.Φ s → ℂ) : x ∈ L_q0 ↔ eU x ∈ L_q := Iff.rfl
  have : IsFullRankLattice L_q0 := isFullRankLattice_of_equiv eU heU_L
  let H₁ : ThetaTori.LatticeForm L_q0 := ((q : ℝ)⁻¹ : ℝ) • fockForm (P.Φ s)
  let χ₁ : (P.Φ s → ℂ) → ℂ := ThetaTori.canonicalMultiplier H₁ (conj (quadGen P.d) • 1)
  have hH₁_eq (u v : P.Φ s → ℂ) : H₁ u v = (q : ℂ)⁻¹ * (star u ⬝ᵥ v) := by
    change ((q : ℝ)⁻¹ : ℝ) • (star u ⬝ᵥ v) = _
    rw [Complex.real_smul]; push_cast; rfl
  have hH₁_eU (u v : P.Φ s → ℂ) : H₁ u v = B_q (eU u) (eU v) := by
    rw [hH₁_eq, scaledFockForm_apply, Complex.real_smul]
    have hdot : star (eU u) ⬝ᵥ eU v = star u ⬝ᵥ v := by
      simp [dotProduct, Fintype.sum_prod_type, heU_apply]
    rw [hdot]; push_cast; rfl
  have h_star_beta : (((star (QuadField.betaK P.d) : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) =
      conj (quadGen P.d) :=
    map_star_complex (QuadField P.d).val.toRingHom (QuadField.betaK P.d : QuadField P.d)
  have hχ₁_eU (u : P.Φ s → ℂ) : χ₁ u = χ_q (eU u) := by
    dsimp only [χ₁, χ_q, scaledFockMultiplier, ThetaTori.canonicalMultiplier]
    congr 2
    have h_rf : H₁.riemannForm ((conj (quadGen P.d) • (1 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ))) u) u =
        (scaledFockForm P s q ⊥).riemannForm (quadIntAction P s (star (QuadField.betaK P.d)) (eU u)) (eU u) := by
      have h_act : eU ((conj (quadGen P.d) • (1 : (P.Φ s → ℂ) →L[ℂ] (P.Φ s → ℂ))) u) =
          quadIntAction P s (star (QuadField.betaK P.d)) (eU u) := by
        ext x
        change conj (quadGen P.d) * u x.1 =
          (((star (QuadField.betaK P.d) : 𝓞 (QuadField P.d)) : QuadField P.d) : ℂ) * u x.1
        rw [h_star_beta]
      change ((H₁ _ _ - H₁ _ _).im) / (2 * Real.pi) = _
      rw [hH₁_eU, hH₁_eU, h_act]; rfl
    rw [h_rf]
  have hL_q0_desc : ∀ l ∈ L_q0, ∃ γ : P.E s,
      (∃ a : Ô (P.E s),
        a ∈ I_q.map (algebraMap (𝓞 (P.E s)) (Ô (P.E s))) ∧
        (a : 𝔸f (P.E s)) = finiteImage id γ) ∧
      l = fun τ : P.Φ s ↦ (P.areaScale : ℂ) * Φ τ γ := by
    intro l hl
    obtain ⟨γ, hγ, hγ_eq⟩ := hl
    refine ⟨γ (), ?_, ?_⟩
    · obtain ⟨a, ha_mem, ha_eq⟩ := hγ ()
      exact ⟨a, ha_mem, ha_eq⟩
    · ext τ
      have h1 : realImage γ (τ, ()) = l τ := congrFun hγ_eq (τ, ())
      have h_im : (Φ τ (WeilData.j : P.E s)).im = (Real.sqrt P.d)⁻¹ := by
        rw [P.phi_weilData_j, P.δ_eq_d_rat]
        have h_emb : (P.placeRow s τ).embedding ((P.d : 𝓞 ℚ) : ℚ) = (P.d : ℂ) := by
          rw [show ((P.d : 𝓞 ℚ) : ℚ) = (P.d : ℚ) from rfl, map_natCast]
        rw [h_emb, Complex.natCast_re, Complex.div_ofReal_im, Complex.I_im, one_div]
      have h_coord : realImage γ (τ, ()) = (P.areaScale : ℂ) * Φ τ (γ ()) := by
        simp [realImage_apply, WeilData.val_scaleIdele_fst, h_im, areaScale, field]
      exact h1.symm.trans h_coord
  have h_unim0 : H₁.dualLattice = L_q0 := by
    ext x
    rw [heU_L]
    dsimp only [L_q]
    rw [← dualLattice_scaledFockForm_eq_self P s hq.pos hIq_mul]
    constructor
    · intro hx y hy
      have hy0 : eU.symm y ∈ L_q0 := by rw [heU_L, eU.apply_symm_apply]; exact hy
      obtain ⟨n, hn⟩ := hx (eU.symm y) hy0
      refine ⟨n, ?_⟩
      change ((B_q (eU x) y - B_q y (eU x)).im) / (2 * Real.pi) = n
      have h_eq : B_q (eU x) y = H₁ x (eU.symm y) ∧ B_q y (eU x) = H₁ (eU.symm y) x :=
        ⟨by rw [hH₁_eU, eU.apply_symm_apply], by rw [hH₁_eU, eU.apply_symm_apply]⟩
      rw [h_eq.1, h_eq.2]; exact hn
    · intro hx y hy
      obtain ⟨n, hn⟩ := hx (eU y) hy
      refine ⟨n, ?_⟩
      change ((H₁ x y - H₁ y x).im) / (2 * Real.pi) = n
      rw [hH₁_eU, hH₁_eU]; exact hn
  have h_amp0 : ThetaTori.IsAmpleType H₁ χ₁ := by
    have ha := h_herm_q.isAmpleType
    have hrf (x y : P.Φ s → ℂ) : H₁.riemannForm x y = B_q.riemannForm (eU x) (eU y) := by
      change ((H₁ x y - H₁ y x).im) / (2 * Real.pi) = _
      rw [hH₁_eU, hH₁_eU]; rfl
    refine ⟨⟨fun x y ↦ by rw [hH₁_eU, hH₁_eU]; exact ha.isAppellHumbert.re_symm _ _,
      fun l hl ↦ by rw [hχ₁_eU]; exact ha.isAppellHumbert.norm_eq_one (eU l) hl,
      fun l₁ hl₁ l₂ hl₂ ↦ by
        rw [hχ₁_eU, hχ₁_eU, hχ₁_eU, map_add, hrf]
        exact ha.isAppellHumbert.semicharacter (eU l₁) hl₁ (eU l₂) hl₂⟩,
      ⟨fun x hx ↦ by
        rw [hrf, map_smul]
        exact ha.isPosRiemann.riemannForm_pos (eU x) (fun h0 ↦ hx (eU.injective (by simpa using h0)))⟩,
      ?_⟩
    obtain ⟨n, hn, hχn⟩ := ha.finite_order
    exact ⟨n, hn, fun l hl ↦ by rw [hχ₁_eU]; exact hχn (eU l) hl⟩
  have h_mult0 : ThetaTori.HasMultiplicativeNorm (padicPlaceValuation p) L_q0 := by
    have h_mult_q : ThetaTori.HasMultiplicativeNorm (padicValC p) L_q := by
      have h1 := hasMultiplicativeNorm_nsmul_realIdealLattice P s hsplit_p hq.pos one_ne_zero
        (by simp [hp.out.ne_one]) hIq_mul
      have hL1 : ((1 : ℕ) : ℤ) • realIdealLattice P s I_q = L_q := by ext x; simp [L_q]
      simpa only [hL1] using h1
    rw [h_val_eq]
    exact hasMultiplicativeNorm_of_equiv eU heU_L h_mult_q
  have h_symm0 : ∀ l ∈ L_q0, χ₁ l ^ 2 = 1 := by
    intro l hl
    rw [hχ₁_eU]
    have h_act_mem : quadIntAction P s (star (QuadField.betaK P.d)) (eU l) ∈ L_q :=
      h_herm_q.map_mem _ (eU l) hl
    obtain ⟨n, hn⟩ := h_herm_q.riemannForm_integral _ h_act_mem _ hl
    dsimp only [χ_q, scaledFockMultiplier, ThetaTori.canonicalMultiplier]
    rw [← Complex.exp_nat_mul]
    have h_rf : (scaledFockForm P s q ⊥).riemannForm (quadIntAction P s (star (QuadField.betaK P.d)) (eU l)) (eU l) = n := hn
    rw [h_rf, Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  let Θ₁ : (P.Φ s → ℂ) → ℂ := Θ_q ∘ eU
  have hΘ₁_mem : Θ₁ ∈ H₁.thetaSpace χ₁ := by
    refine ⟨hΘ_q_mem.1.comp eU.differentiable, fun l hl z ↦ ?_⟩
    change Θ_q (eU (z + l)) = χ₁ l * Complex.exp (H₁ l z + H₁ l l / 2) * Θ_q (eU z)
    rw [map_add, hΘ_q_mem.2 (eU l) hl (eU z), hχ₁_eU, hH₁_eU, hH₁_eU]
  have hΘ₁_norm : H₁.thetaNorm (padicPlaceValuation p) Θ₁ = 1 := by
    let eTor : ThetaTori.torsionPoints L_q0 ≃ ThetaTori.torsionPoints L_q :=
      { toFun := fun x ↦ ⟨eU x.1, let ⟨n, hn, hnx⟩ := x.2; ⟨n, hn, by rw [← map_nsmul]; exact hnx⟩⟩
        invFun := fun y ↦ ⟨eU.symm y.1, let ⟨n, hn, hny⟩ := y.2; ⟨n, hn, by
          rw [← map_nsmul]; simpa [heU_L] using hny⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eU.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eU.apply_symm_apply y) }
    have h_sz : H₁.sizeAt (padicPlaceValuation p) Θ₁ = fun x ↦ B_q.sizeAt (padicValC p) Θ_q (eTor x) := by
      ext x
      rw [h_val_eq]
      simp only [ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, zero_add, map_zero,
        Θ₁, Function.comp_apply, hH₁_eU]
      rfl
    rw [ThetaTori.LatticeForm.thetaNorm, h_sz, eTor.surjective.iSup_comp]
    exact hΘ_q_norm
  have h_grad_int : ∀ (a : ThetaTori.torsionPoints L_q0) (m : ℕ), p.Coprime m → m • (a : P.Φ s → ℂ) ∈ L_q0 →
      ∀ σ : P.Φ s,
        ‖ιₚ (P.jetScale s * deriv (fun t : ℂ ↦ H₁.thetaShift (a : P.Φ s → ℂ) Θ₁ (Pi.single σ t)) 0)‖ ≤ 1 := by
    intro a m hm_cop hm_mem σ
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hm_cop; simp [hp.out.ne_one] at hm_cop
    have hp_m : ¬ p ∣ m := hp.out.coprime_iff_not_dvd.1 hm_cop
    have hm_L : (m : ℤ) • eU a.1 ∈ L_q := by
      have h1 : (m : ℤ) • eU a.1 = eU (m • a.1) := by
        rw [natCast_zsmul, map_nsmul]
      rw [h1]; exact hm_mem
    obtain ⟨T, hT, hT_int⟩ := hΘ_q_taylor m hm_pos hp_m (eU a.1) hm_L
    have h1_lt : (Finsupp.single σ (1 : ℕ)).degree < p := by
      simp [hp.out.one_lt]
    have h_bd := hT_int (Finsupp.single σ 1) h1_lt
    rw [hT.coeff_single_one_eq_deriv σ] at h_bd
    have h_deriv_eq : deriv (fun t : ℂ ↦ B_q.thetaShift (eU a.1) Θ_q
          (fun x : P.Φ s × Unit ↦ P.jetScale s * (t • Pi.single σ (1 : ℂ)) x.1)) 0 =
        P.jetScale s * deriv (fun t : ℂ ↦ H₁.thetaShift a.1 Θ₁ (Pi.single σ t)) 0 := by
      have h_fn : (fun t : ℂ ↦ B_q.thetaShift (eU a.1) Θ_q
            (fun x : P.Φ s × Unit ↦ P.jetScale s * (t • Pi.single σ (1 : ℂ)) x.1)) =
          fun t : ℂ ↦ (fun u : ℂ ↦ H₁.thetaShift a.1 Θ₁ (Pi.single σ u)) (P.jetScale s * t) := by
        funext t
        have h_arg : (fun x : P.Φ s × Unit ↦ P.jetScale s * (t • Pi.single σ (1 : ℂ)) x.1) =
            eU (Pi.single σ (P.jetScale s * t)) := by
          ext ⟨τ, _⟩
          by_cases hτσ : τ = σ
          · subst hτσ; simp [heU_apply]
          · simp [heU_apply, Pi.single_eq_of_ne hτσ]
        rw [h_arg]
        simp only [RealComplexForm.thetaShift_apply, hH₁_eU, ← map_add, Θ₁, Function.comp_apply]
      rw [h_fn]
      have h_diff : DifferentiableAt ℂ (fun u : ℂ ↦ H₁.thetaShift a.1 Θ₁ (Pi.single σ u)) 0 := by
        have h_sh : Differentiable ℂ (H₁.thetaShift a.1 Θ₁) :=
          (h_amp0.isAppellHumbert.thetaShift_mem hΘ₁_mem a.1).1
        have h_pi : Differentiable ℂ (fun u : ℂ ↦ (Pi.single σ u : P.Φ s → ℂ)) :=
          differentiable_pi.2 fun τ ↦ by
            by_cases h : τ = σ
            · subst h; simp
            · simp [h]
        exact (h_sh.comp h_pi).differentiableAt
      have h_hd : HasDerivAt (fun t : ℂ ↦ (fun u : ℂ ↦ H₁.thetaShift a.1 Θ₁ (Pi.single σ u)) (P.jetScale s * t))
          (deriv (fun u : ℂ ↦ H₁.thetaShift a.1 Θ₁ (Pi.single σ u)) 0 * P.jetScale s) 0 := by
        have h1 : HasDerivAt (fun t : ℂ ↦ P.jetScale s * t) (P.jetScale s) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (P.jetScale s)
        have h2 : HasDerivAt (fun u : ℂ ↦ H₁.thetaShift a.1 Θ₁ (Pi.single σ u))
            (deriv (fun u : ℂ ↦ H₁.thetaShift a.1 Θ₁ (Pi.single σ u)) 0) (P.jetScale s * 0) := by
          simpa using h_diff.hasDerivAt
        exact h2.comp (0 : ℂ) h1
      rw [h_hd.deriv, mul_comm]
    rwa [h_deriv_eq] at h_bd
  obtain ⟨s₀, s_dir, hs₀_mem, hs₀_norm, hs₀_zero, hs_dir_spec, h_jac_unit⟩ :=
    New.exists_cubic_tangent_basis_of_ratPrimeIdeal P s p q hq hpq hp_q₁ 𝔮 h𝔮
      hL_q0_desc hH₁_eq (fun _ _ ↦ rfl) h_unim0 h_amp0 h_mult0 h_symm0 hΘ₁_mem hΘ₁_norm h_grad_int
  -- Step 3: Degree-`< p` Taylor integrality for `s₀` and `s_dir τ` (via `exists_taylor_int_of_thetaNorm_le_one`, `k = 3`).
  have h_lift_mem {k : ℕ} {g : (P.Φ s → ℂ) → ℂ} (hg : g ∈ (k • H₁).thetaSpace (χ₁ ^ k)) :
      (g ∘ eU.symm) ∈ (k • B_q).thetaSpace (χ_q ^ k) := by
    refine ⟨hg.1.comp eU.symm.differentiable, fun l hl z ↦ ?_⟩
    have hl0 : eU.symm l ∈ L_q0 := by rw [heU_L, eU.apply_symm_apply]; exact hl
    have h1 := hg.2 (eU.symm l) hl0 (eU.symm z)
    have h_chi : (χ₁ ^ k) (eU.symm l) = (χ_q ^ k) l := by
      simp only [Pi.pow_apply, hχ₁_eU, eU.apply_symm_apply]
    have h_form (x y : P.Φ s × Unit → ℂ) : (k • H₁) (eU.symm x) (eU.symm y) = (k • B_q) x y := by
      change ((k : ℕ) • H₁ (eU.symm x)) (eU.symm y) = ((k : ℕ) • B_q x) y
      simp only [smul_apply, nsmul_eq_mul, hH₁_eU, eU.apply_symm_apply]
    simpa only [Function.comp_apply, map_add, h_chi, h_form] using h1
  have h_lift_norm {k : ℕ} {g : (P.Φ s → ℂ) → ℂ} (hg : (k • H₁).thetaNorm (padicPlaceValuation p) g ≤ 1) :
      (k • B_q).thetaNorm (padicValC p) (g ∘ eU.symm) ≤ 1 := by
    let eTor : ThetaTori.torsionPoints L_q0 ≃ ThetaTori.torsionPoints L_q :=
      { toFun := fun x ↦ ⟨eU x.1, let ⟨n, hn, hnx⟩ := x.2; ⟨n, hn, by rw [← map_nsmul]; exact hnx⟩⟩
        invFun := fun y ↦ ⟨eU.symm y.1, let ⟨n, hn, hny⟩ := y.2; ⟨n, hn, by
          rw [← map_nsmul]; simpa [heU_L] using hny⟩⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eU.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (eU.apply_symm_apply y) }
    have h_sz : (k • B_q).sizeAt (padicValC p) (g ∘ eU.symm) =
        fun y ↦ (k • H₁).sizeAt (padicPlaceValuation p) g (eTor.symm y) := by
      ext y
      rw [h_val_eq]
      have h_form : (k • B_q) y.1 y.1 = (k • H₁) (eU.symm y.1) (eU.symm y.1) := by
        change ((k : ℕ) • B_q y.1) y.1 = ((k : ℕ) • H₁ (eU.symm y.1)) (eU.symm y.1)
        simp only [smul_apply, nsmul_eq_mul, hH₁_eU, eU.apply_symm_apply]
      simp only [ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply, zero_add, map_zero,
        Function.comp_apply, h_form]
      rfl
    rw [ThetaTori.LatticeForm.thetaNorm, h_sz, eTor.symm.surjective.iSup_comp]
    exact hg
  have h_taylor_s₀_raw := exists_taylor_int_of_thetaNorm_le_one P s hq hsplit_p (k := 3) (by decide) hp3
    hIq_mul hΘ_q_mem hΘ_q_norm hΘ_q_taylor (h_lift_mem hs₀_mem) (h_lift_norm hs₀_norm)
  obtain ⟨T_s₀, hT_s₀, hT_s₀_int⟩ : ∃ T : MvPowerSeries (P.Φ s) ℂ,
      HasMvTaylor (fun z : P.Φ s → ℂ ↦ s₀ (P.jetScale s • z)) T ∧
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
    obtain ⟨T, hT, hTint⟩ := h_taylor_s₀_raw
    have h_fn : (fun z : P.Φ s → ℂ ↦ (s₀ ∘ eU.symm) fun x ↦ P.jetScale s * z x.1) =
        fun z : P.Φ s → ℂ ↦ s₀ (P.jetScale s • z) :=
      funext fun z ↦ congrArg s₀ (funext fun _ ↦ rfl)
    exact ⟨T, h_fn ▸ hT, hTint⟩
  have h_taylor_s : ∀ τ : P.Φ s, ∃ T : MvPowerSeries (P.Φ s) ℂ,
      HasMvTaylor (fun z : P.Φ s → ℂ ↦ s_dir τ (P.jetScale s • z)) T ∧
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := fun τ ↦ by
    obtain ⟨T, hT, hTint⟩ := exists_taylor_int_of_thetaNorm_le_one P s hq hsplit_p (k := 3) (by decide) hp3
      hIq_mul hΘ_q_mem hΘ_q_norm hΘ_q_taylor (h_lift_mem (hs_dir_spec τ).1) (h_lift_norm (hs_dir_spec τ).2.1)
    have h_fn : (fun z : P.Φ s → ℂ ↦ (s_dir τ ∘ eU.symm) fun x ↦ P.jetScale s * z x.1) =
        fun z : P.Φ s → ℂ ↦ s_dir τ (P.jetScale s • z) :=
      funext fun z ↦ congrArg (s_dir τ) (funext fun _ ↦ rfl)
    exact ⟨T, h_fn ▸ hT, hTint⟩
  choose T_s hT_s hT_s_int using h_taylor_s
  -- Step 4: Construct residual nonvanishing `h ∈ ((q - 3 * D) • H₁).thetaSpace (χ₁ ^ (q - 3 * D))`
  -- with `thetaNorm ≤ 1`, `‖ιₚ (h 0)‖ = 1`, and degree-`< p` Taylor integrality.
  let u₀' : P.Φ s → ℂ := eU.symm u₀
  have hu₀'_mem : (P.q₁ s : ℤ) • u₀' ∈ L_q0 := by
    rw [heU_L, map_zsmul, eU.apply_symm_apply]; exact hu₀_mem
  let f₂ : (P.Φ s → ℂ) → ℂ := H₁.thetaShift u₀' Θ₁ * H₁.thetaShift (-u₀') Θ₁
  have hf₂_mem : f₂ ∈ (2 • H₁).thetaSpace (χ₁ ^ 2) := by
    have h1 := h_amp0.isAppellHumbert.thetaShift_mem hΘ₁_mem u₀'
    have h2 := h_amp0.isAppellHumbert.thetaShift_mem hΘ₁_mem (-u₀')
    have h_mul := thetaSpace.mul h1 h2
    have h_form : H₁ + H₁ = 2 • H₁ := (two_nsmul H₁).symm
    have h_chi : (fun l ↦ χ₁ l * H₁.riemannPhase l u₀') * (fun l ↦ χ₁ l * H₁.riemannPhase l (-u₀')) = χ₁ ^ 2 := by
      ext l
      simp only [Pi.mul_apply, Pi.pow_apply, sq]
      have hp_eq : H₁.riemannPhase l u₀' * H₁.riemannPhase l (-u₀') = 1 := by
        simp [RealComplexForm.riemannPhase, ← Complex.exp_add]
      calc χ₁ l * H₁.riemannPhase l u₀' * (χ₁ l * H₁.riemannPhase l (-u₀'))
          = (χ₁ l * χ₁ l) * (H₁.riemannPhase l u₀' * H₁.riemannPhase l (-u₀')) := by ring
        _ = χ₁ l * χ₁ l := by rw [hp_eq, mul_one]
    rwa [h_form, h_chi] at h_mul
  have hf₂_norm : (2 • H₁).thetaNorm (padicPlaceValuation p) f₂ ≤ 1 := by
    rw [ThetaTori.LatticeForm.thetaNorm]
    refine ciSup_le fun w ↦ ?_
    have h_f2 : 2 • H₁ = H₁ + H₁ := two_nsmul H₁
    rw [h_f2, ThetaTori.sizeAt_mul, Pi.mul_apply]
    let u₀_tor : ThetaTori.torsionPoints L_q0 := ⟨u₀', P.q₁ s, NeZero.ne _, by simpa using hu₀'_mem⟩
    have h_le (a : ThetaTori.torsionPoints L_q0) :
        H₁.sizeAt (padicPlaceValuation p) (H₁.thetaShift a.1 Θ₁) w ≤ 1 := by
      rw [h_amp0.isAppellHumbert.sizeAt_thetaShift a w]
      exact (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
        (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace h_amp0 hΘ₁_mem)) _).trans hΘ₁_norm.le
    exact mul_le_one' (h_le u₀_tor) (h_le (-u₀_tor))
  have h_diff_sc : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ P.jetScale s • z) :=
    differentiable_id.const_smul (P.jetScale s)
  have hu₀'_eq : eU u₀' = u₀ := eU.apply_symm_apply u₀
  have hf₂_zero : ‖ιₚ (f₂ 0)‖ = 1 := by
    have h_pos_val : H₁.thetaShift u₀' Θ₁ 0 = B_q.thetaShift u₀ Θ_q 0 := by
      simp only [RealComplexForm.thetaShift_apply, zero_add, map_zero, hH₁_eU, hu₀'_eq,
        Θ₁, Function.comp_apply]
    have h_neg_val : H₁.thetaShift (-u₀') Θ₁ 0 = ε_par * B_q.thetaShift u₀ Θ_q 0 := by
      have h_bneg : H₁ (-u₀') (-u₀') = B_q u₀ u₀ := by
        rw [hH₁_eU, map_neg, hu₀'_eq]; simp
      have h_tneg : Θ₁ (-u₀') = ε_par * Θ_q u₀ := by
        change Θ_q (eU (-u₀')) = _
        rw [map_neg, hu₀'_eq, hΘ_q_neg]
      simp only [RealComplexForm.thetaShift_apply, zero_add, map_zero, h_bneg, h_tneg]
      ring
    have hε_norm : ‖ιₚ ε_par‖ = 1 := by
      rcases hε_pm with rfl | rfl <;> simp
    have hu_n : ‖ιₚ (B_q.thetaShift u₀ Θ_q 0)‖ = 1 := (padicValC_eq_one_iff _).1 hu₀_unit
    change ‖ιₚ (H₁.thetaShift u₀' Θ₁ 0 * H₁.thetaShift (-u₀') Θ₁ 0)‖ = 1
    rw [h_pos_val, h_neg_val, map_mul, map_mul, norm_mul, norm_mul, hε_norm, hu_n, one_mul, one_mul]
  obtain ⟨T_f₂, hT_f₂, hT_f₂_int⟩ : ∃ T : MvPowerSeries (P.Φ s) ℂ,
      HasMvTaylor (fun z : P.Φ s → ℂ ↦ f₂ (P.jetScale s • z)) T ∧
      ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1 := by
    obtain ⟨T₁, hT₁, hT₁_int⟩ := hΘ_q_taylor (P.q₁ s) (NeZero.pos _) hp_q₁ u₀ hu₀_mem
    obtain ⟨T₂, hT₂, hT₂_int⟩ := hΘ_q_taylor (P.q₁ s) (NeZero.pos _) hp_q₁ (-u₀)
      (by rw [smul_neg]; exact neg_mem hu₀_mem)
    have h_sc_eU (z : P.Φ s → ℂ) : eU (P.jetScale s • z) = fun x : P.Φ s × Unit ↦ P.jetScale s * z x.1 := rfl
    have h1_eq : (fun z : P.Φ s → ℂ ↦ H₁.thetaShift u₀' Θ₁ (P.jetScale s • z)) =
        fun z ↦ B_q.thetaShift u₀ Θ_q (fun x ↦ P.jetScale s * z x.1) := by
      funext z
      rw [RealComplexForm.thetaShift_apply, RealComplexForm.thetaShift_apply, hH₁_eU, hH₁_eU]
      simp only [hu₀'_eq, map_add, h_sc_eU, Θ₁, Function.comp_apply]
    have h2_eq : (fun z : P.Φ s → ℂ ↦ H₁.thetaShift (-u₀') Θ₁ (P.jetScale s • z)) =
        fun z ↦ B_q.thetaShift (-u₀) Θ_q (fun x ↦ P.jetScale s * z x.1) := by
      funext z
      rw [RealComplexForm.thetaShift_apply, RealComplexForm.thetaShift_apply, hH₁_eU, hH₁_eU]
      simp only [map_add, map_neg, hu₀'_eq, h_sc_eU, Θ₁, Function.comp_apply]
    have h_d1 : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ H₁.thetaShift u₀' Θ₁ (P.jetScale s • z)) :=
      (h_amp0.isAppellHumbert.thetaShift_mem hΘ₁_mem u₀').1.comp h_diff_sc
    have h_d2 : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ H₁.thetaShift (-u₀') Θ₁ (P.jetScale s • z)) :=
      (h_amp0.isAppellHumbert.thetaShift_mem hΘ₁_mem (-u₀')).1.comp h_diff_sc
    refine ⟨T₁ * T₂, ?_, fun α hα ↦ ?_⟩
    · have hT₁' : HasMvTaylor (fun z : P.Φ s → ℂ ↦ H₁.thetaShift u₀' Θ₁ (P.jetScale s • z)) T₁ := by
        rw [h1_eq]; exact hT₁
      have hT₂' : HasMvTaylor (fun z : P.Φ s → ℂ ↦ H₁.thetaShift (-u₀') Θ₁ (P.jetScale s • z)) T₂ := by
        rw [h2_eq]; exact hT₂
      exact hT₁'.mul h_d1 h_d2 hT₂'
    · rw [← MvPowerSeries.coeff_map, map_mul]
      exact norm_coeff_mv_mul_le_one_lt
        (fun β hβ ↦ by rw [MvPowerSeries.coeff_map]; exact hT₁_int β hβ)
        (fun β hβ ↦ by rw [MvPowerSeries.coeff_map]; exact hT₂_int β hβ) hα
  let r_rem : ℕ := q - 3 * D
  obtain ⟨h_sec, hh_mem, hh_norm, hh_zero, T_h, hT_h, hT_h_int⟩ :
      ∃ (h_sec : (P.Φ s → ℂ) → ℂ),
        h_sec ∈ (r_rem • H₁).thetaSpace (χ₁ ^ r_rem) ∧
        (r_rem • H₁).thetaNorm (padicPlaceValuation p) h_sec ≤ 1 ∧
        ‖ιₚ (h_sec 0)‖ = 1 ∧
        ∃ T_h : MvPowerSeries (P.Φ s) ℂ,
          HasMvTaylor (fun z : P.Φ s → ℂ ↦ h_sec (P.jetScale s • z)) T_h ∧
          ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T_h)‖ ≤ 1 := by
    by_cases hev : r_rem % 2 = 0
    · let m : ℕ := r_rem / 2
      have hm_eq : 2 * m = r_rem := by omega
      have h_pow_mem : f₂ ^ m ∈ (r_rem • H₁).thetaSpace (χ₁ ^ r_rem) := by
        rw [← hm_eq, pow_mul, mul_comm 2 m, mul_smul]
        exact thetaSpace.pow hf₂_mem m
      have h_pow_norm : (r_rem • H₁).thetaNorm (padicPlaceValuation p) (f₂ ^ m) ≤ 1 := by
        rw [← hm_eq, mul_comm 2 m, mul_smul, ThetaTori.thetaNorm_pow]
        exact pow_le_one' hf₂_norm m
      have h_pow_zero : ‖ιₚ ((f₂ ^ m) 0)‖ = 1 := by
        change ‖ιₚ (f₂ 0 ^ m)‖ = 1; rw [map_pow, norm_pow, hf₂_zero, one_pow]
      refine ⟨f₂ ^ m, h_pow_mem, h_pow_norm, h_pow_zero, T_f₂ ^ m,
        hT_f₂.pow (hf₂_mem.1.comp h_diff_sc) m, fun α hα ↦ ?_⟩
      rw [← MvPowerSeries.coeff_map, map_pow]
      exact norm_coeff_mv_pow_le_one_lt
        (fun β hβ ↦ by rw [MvPowerSeries.coeff_map]; exact hT_f₂_int β hβ) m α hα
    · let m : ℕ := (r_rem - 3) / 2
      have hm_eq : 3 + 2 * m = r_rem := by omega
      have h_pow_mem : f₂ ^ m ∈ ((2 * m) • H₁).thetaSpace (χ₁ ^ (2 * m)) := by
        rw [pow_mul, mul_comm 2 m, mul_smul]
        exact thetaSpace.pow hf₂_mem m
      have h_pow_norm : ((2 * m) • H₁).thetaNorm (padicPlaceValuation p) (f₂ ^ m) ≤ 1 := by
        rw [mul_comm 2 m, mul_smul, ThetaTori.thetaNorm_pow]
        exact pow_le_one' hf₂_norm m
      have h_mul_mem : s₀ * f₂ ^ m ∈ (r_rem • H₁).thetaSpace (χ₁ ^ r_rem) := by
        rw [← hm_eq, add_smul, pow_add]
        exact thetaSpace.mul hs₀_mem h_pow_mem
      have h_mul_norm : (r_rem • H₁).thetaNorm (padicPlaceValuation p) (s₀ * f₂ ^ m) ≤ 1 := by
        rw [ThetaTori.LatticeForm.thetaNorm]
        refine ciSup_le fun w ↦ ?_
        rw [← hm_eq, add_smul, ThetaTori.sizeAt_mul, Pi.mul_apply]
        have h1 : (3 • H₁).sizeAt (padicPlaceValuation p) s₀ w ≤ 1 :=
          (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
            (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul (by decide)) hs₀_mem)) w).trans hs₀_norm
        have h2 : ((2 * m) • H₁).sizeAt (padicPlaceValuation p) (f₂ ^ m) w ≤ 1 := by
          rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
          · simp [hm0, ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
          · exact (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
              (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul (by omega)) h_pow_mem)) w).trans h_pow_norm
        exact mul_le_one' h1 h2
      have h_mul_zero : ‖ιₚ ((s₀ * f₂ ^ m) 0)‖ = 1 := by
        change ‖ιₚ (s₀ 0 * f₂ 0 ^ m)‖ = 1
        rw [map_mul, map_pow, norm_mul, norm_pow, hs₀_zero, hf₂_zero, one_pow, mul_one]
      have h_d_f2m : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ (f₂ ^ m) (P.jetScale s • z)) :=
        h_pow_mem.1.comp h_diff_sc
      refine ⟨s₀ * f₂ ^ m, h_mul_mem, h_mul_norm, h_mul_zero, T_s₀ * T_f₂ ^ m,
        hT_s₀.mul (hs₀_mem.1.comp h_diff_sc) h_d_f2m
          (hT_f₂.pow (hf₂_mem.1.comp h_diff_sc) m), fun α hα ↦ ?_⟩
      rw [← MvPowerSeries.coeff_map, map_mul, map_pow]
      exact norm_coeff_mv_mul_le_one_lt
        (fun β hβ ↦ by rw [MvPowerSeries.coeff_map]; exact hT_s₀_int β hβ)
        (norm_coeff_mv_pow_le_one_lt
          (fun β hβ ↦ by rw [MvPowerSeries.coeff_map]; exact hT_f₂_int β hβ) m) hα
  -- Step 5: Cube monomials `M_α ∈ (q • H₁).thetaSpace (χ₁ ^ q)` and their Schwartz lifts `F_α : 𝒮 W₁`.
  let M_fn (α : JetModuleCriterion.JetIdx (P.Φ s) D) : (P.Φ s → ℂ) → ℂ :=
    h_sec * s₀ ^ (D - α.1.degree) * (α.1.prod fun τ k ↦ (s_dir τ) ^ k)
  let T_M (α : JetModuleCriterion.JetIdx (P.Φ s) D) : MvPowerSeries (P.Φ s) ℂ :=
    T_h * T_s₀ ^ (D - α.1.degree) * (α.1.prod fun τ k ↦ (T_s τ) ^ k)
  have hM_spec (α : JetModuleCriterion.JetIdx (P.Φ s) D) :
      M_fn α ∈ (q • H₁).thetaSpace (χ₁ ^ q) ∧
      (q • H₁).thetaNorm (padicPlaceValuation p) (M_fn α) ≤ 1 ∧
      HasMvTaylor (fun z : P.Φ s → ℂ ↦ M_fn α (P.jetScale s • z)) (T_M α) := by
    have h_prod_sp : ∀ (β : P.Φ s →₀ ℕ),
        (β.prod fun τ k ↦ (s_dir τ) ^ k) ∈ ((3 * β.degree) • H₁).thetaSpace (χ₁ ^ (3 * β.degree)) ∧
        ((3 * β.degree) • H₁).thetaNorm (padicPlaceValuation p) (β.prod fun τ k ↦ (s_dir τ) ^ k) ≤ 1 ∧
        HasMvTaylor (fun z : P.Φ s → ℂ ↦ (β.prod fun τ k ↦ (s_dir τ) ^ k) (P.jetScale s • z))
          (β.prod fun τ k ↦ (T_s τ) ^ k) := by
      intro β
      induction β using Finsupp.induction with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [Finsupp.prod_zero_index, map_zero, mul_zero, zero_smul, pow_zero]
          exact ⟨differentiable_const 1, fun l _ z ↦ by simp⟩
        · simp only [Finsupp.prod_zero_index, map_zero, mul_zero, zero_smul]
          exact ciSup_le fun w ↦ by simp [ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
        · simpa [map_one] using HasMvTaylor.const (X := P.Φ s) 1
      | single_add τ k β hτ hk ih =>
        obtain ⟨hβ_mem, hβ_norm, hβ_tay⟩ := ih
        have h_prod_fn : ((Finsupp.single τ k + β).prod fun σ m ↦ (s_dir σ) ^ m) =
            (s_dir τ) ^ k * (β.prod fun σ m ↦ (s_dir σ) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        have h_prod_T : ((Finsupp.single τ k + β).prod fun σ m ↦ (T_s σ) ^ m) =
            (T_s τ) ^ k * (β.prod fun σ m ↦ (T_s σ) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        have h_deg : 3 * (Finsupp.single τ k + β).degree = 3 * k + 3 * β.degree := by
          simp [map_add, Nat.mul_add]
        have hτk_mem : (s_dir τ) ^ k ∈ ((3 * k) • H₁).thetaSpace (χ₁ ^ (3 * k)) := by
          rw [pow_mul, mul_comm 3 k, mul_smul]
          exact thetaSpace.pow (hs_dir_spec τ).1 k
        have hτk_norm : ((3 * k) • H₁).thetaNorm (padicPlaceValuation p) ((s_dir τ) ^ k) ≤ 1 := by
          rw [mul_comm 3 k, mul_smul, ThetaTori.thetaNorm_pow]
          exact pow_le_one' (hs_dir_spec τ).2.1 k
        rw [h_prod_fn, h_prod_T, h_deg]
        refine ⟨by rw [add_smul, pow_add]; exact thetaSpace.mul hτk_mem hβ_mem, ?_, ?_⟩
        · rw [ThetaTori.LatticeForm.thetaNorm]
          refine ciSup_le fun w ↦ ?_
          rw [add_smul, ThetaTori.sizeAt_mul, Pi.mul_apply]
          have h1 : ((3 * k) • H₁).sizeAt (padicPlaceValuation p) ((s_dir τ) ^ k) w ≤ 1 :=
            (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
              (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul (by omega)) hτk_mem)) w).trans hτk_norm
          have h2 : ((3 * β.degree) • H₁).sizeAt (padicPlaceValuation p) (β.prod fun σ m ↦ (s_dir σ) ^ m) w ≤ 1 := by
            rcases Nat.eq_zero_or_pos β.degree with h0 | hpos
            · have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).1 h0
              subst hβ0
              simp [ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
            · exact (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
                (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul (by omega)) hβ_mem)) w).trans hβ_norm
          exact mul_le_one' h1 h2
        · exact ((hT_s τ).pow ((hs_dir_spec τ).1.1.comp h_diff_sc) k).mul
            (hτk_mem.1.comp h_diff_sc)
            (hβ_mem.1.comp h_diff_sc) hβ_tay
    obtain ⟨hP_mem, hP_norm, hP_tay⟩ := h_prod_sp α.1
    have h_s0p_mem : s₀ ^ (D - α.1.degree) ∈ ((3 * (D - α.1.degree)) • H₁).thetaSpace (χ₁ ^ (3 * (D - α.1.degree))) := by
      rw [pow_mul, mul_comm 3 _, mul_smul]; exact thetaSpace.pow hs₀_mem _
    have h_s0p_norm : ((3 * (D - α.1.degree)) • H₁).thetaNorm (padicPlaceValuation p) (s₀ ^ (D - α.1.degree)) ≤ 1 := by
      rw [mul_comm 3 _, mul_smul, ThetaTori.thetaNorm_pow]; exact pow_le_one' hs₀_norm _
    have h_deg_sum : r_rem + 3 * (D - α.1.degree) + 3 * α.1.degree = q := by
      have := α.2; dsimp only [r_rem]; omega
    have h12_mem : h_sec * s₀ ^ (D - α.1.degree) ∈
        ((r_rem + 3 * (D - α.1.degree)) • H₁).thetaSpace (χ₁ ^ (r_rem + 3 * (D - α.1.degree))) := by
      rw [add_smul, pow_add]; exact thetaSpace.mul hh_mem h_s0p_mem
    have hM_mem : M_fn α ∈ (q • H₁).thetaSpace (χ₁ ^ q) := by
      rw [← h_deg_sum, add_smul, pow_add]; exact thetaSpace.mul h12_mem hP_mem
    have hM_norm : (q • H₁).thetaNorm (padicPlaceValuation p) (M_fn α) ≤ 1 := by
      rw [ThetaTori.LatticeForm.thetaNorm]
      refine ciSup_le fun w ↦ ?_
      rw [← h_deg_sum, add_smul, add_smul, ThetaTori.sizeAt_mul, Pi.mul_apply,
        ThetaTori.sizeAt_mul, Pi.mul_apply]
      have h1 : (r_rem • H₁).sizeAt (padicPlaceValuation p) h_sec w ≤ 1 :=
        (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
          (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul (by omega)) hh_mem)) w).trans hh_norm
      have h2 : ((3 * (D - α.1.degree)) • H₁).sizeAt (padicPlaceValuation p) (s₀ ^ (D - α.1.degree)) w ≤ 1 := by
        rcases Nat.eq_zero_or_pos (D - α.1.degree) with h0 | hpos
        · simp [h0, ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
        · exact (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
            (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul (by omega)) h_s0p_mem)) w).trans h_s0p_norm
      have h3 : ((3 * α.1.degree) • H₁).sizeAt (padicPlaceValuation p) (α.1.prod fun τ k ↦ (s_dir τ) ^ k) w ≤ 1 := by
        rcases Nat.eq_zero_or_pos α.1.degree with h0 | hpos
        · have hα0 : α.1 = 0 := (Finsupp.degree_eq_zero_iff α.1).1 h0
          simp [hα0, ThetaTori.LatticeForm.sizeAt, RealComplexForm.thetaShift_apply]
        · exact (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
            (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul (by omega)) hP_mem)) w).trans hP_norm
      exact mul_le_one' (mul_le_one' h1 h2) h3
    have hM_tay : HasMvTaylor (fun z : P.Φ s → ℂ ↦ M_fn α (P.jetScale s • z)) (T_M α) :=
      (hT_h.mul (hh_mem.1.comp h_diff_sc)
        (h_s0p_mem.1.comp h_diff_sc)
        (hT_s₀.pow (hs₀_mem.1.comp h_diff_sc) (D - α.1.degree))).mul
        (h12_mem.1.comp h_diff_sc)
        (hP_mem.1.comp h_diff_sc) hP_tay
    exact ⟨hM_mem, hM_norm, hM_tay⟩
  -- Lift each `M_fn α` to `F_α : 𝒮 W₁`!
  have h_exists_F (α : JetModuleCriterion.JetIdx (P.Φ s) D) :
      ∃ F : 𝒮 W₁,
        (∀ z : Unit × Unit → 𝔸f (P.E s), ‖ιₚ (F (finVec z))‖ ≤ 1) ∧
        IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I_q) (W₁.entireTheta F) ∧
        MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
          (W₁.jetSeriesPi (fun _ ↦ P.jetScale s) F) = T_M α := by
    obtain ⟨hM_mem, hM_norm, hM_tay⟩ := hM_spec α
    let M_W : (P.Φ s × (Unit × Unit) → ℂ) → ℂ := fun z ↦ M_fn α (fun τ ↦ z (τ, ((), ())))
    have hM_W_per : IsThetaFunction (idealMulLattice (P.E s) (Unit × Unit) I_q) M_W := by
      have hM_U : IsThetaFunction (idealMulLattice (P.E s) Unit I_q) (M_fn α ∘ eU.symm) :=
        isThetaFunction_of_mem_thetaSpace_pow_q P s hq.pos (h_lift_mem hM_mem)
      refine ⟨hM_mem.1.comp (differentiable_pi.2 fun τ ↦ differentiable_apply (τ, ((), ()))),
        fun γ hγ ↦ ?_⟩
      let γ₁ : Unit → P.E s := fun _ ↦ γ ((), ())
      have hγ₁ : γ₁ ∈ idealMulLattice (P.E s) Unit I_q := fun _ ↦ hγ ((), ())
      have h_per := congrFun (hM_U.2 γ₁ hγ₁)
      ext z
      let z₁ : P.Φ s × Unit → ℂ := fun x ↦ z (x.1, ((), ()))
      have h1 := h_per z₁
      have h_semi : stdLattice.semichar (finiteImage γ) = stdLattice.semichar (finiteImage γ₁) := by
        simp [stdLattice.semichar, dotProduct, Fintype.sum_prod_type, γ₁, finiteImage]
      have h_fock (u v : P.Φ s × (Unit × Unit) → ℂ) :
          fockForm (P.Φ s × (Unit × Unit)) u v =
            fockForm (P.Φ s × Unit) (fun x ↦ u (x.1, ((), ()))) (fun x ↦ v (x.1, ((), ()))) := by
        simp [fockForm_apply, dotProduct, Fintype.sum_prod_type]
      have h_ri : (fun x : P.Φ s × Unit ↦ realImage γ (x.1, ((), ()))) = realImage γ₁ := by
        ext ⟨τ, u⟩; simp [realImage_apply, γ₁]
      change stdLattice.semichar (finiteImage γ) *
          (Complex.exp (-(fockForm (P.Φ s × (Unit × Unit)) (realImage γ) z +
            fockForm (P.Φ s × (Unit × Unit)) (realImage γ) (realImage γ) / 2)) *
            M_W (z + realImage γ)) = M_W z
      rw [h_semi, h_fock (realImage γ) z, h_fock (realImage γ) (realImage γ), h_ri]
      have h_Mw : M_W (z + realImage γ) = (M_fn α ∘ eU.symm) (z₁ + realImage γ₁) := rfl
      rw [h_Mw]
      exact h1
    have hM_W_q : IsThetaFunction (star (q : P.E s) • idealLattice (P.E s) (Unit × Unit)) M_W := by
      refine ⟨hM_W_per.1, fun γ hγ ↦ hM_W_per.2 γ ?_⟩
      rw [star_natCast] at hγ
      exact smul_idealLattice_le_idealMulLattice hq_mem_Iq hγ
    obtain ⟨F, hF_fin, hF_ent⟩ := W₁.exists_entireTheta_eq_of_isThetaFunction
      (δ := (q : P.E s)) (N := q * q) (by rw [map_natCast]; exact natCast_mem (Ô (P.E s)) q)
      (mul_ne_zero hq.ne_zero hq.ne_zero) (by rw [star_natCast, Nat.cast_mul]) hM_W_q
    refine ⟨F, ?_, hF_ent.symm ▸ hM_W_per, ?_⟩
    · intro z
      obtain ⟨γ, hγ⟩ := (W₁.range_apply_finVec_eq_range_ratShift_entireTheta hF_fin).subset ⟨z, rfl⟩
      dsimp only at hγ
      rw [← hγ, hF_ent]
      let g_pt : P.Φ s → ℂ := fun τ ↦ realImage γ (τ, ((), ()))
      have hg_tor : g_pt ∈ ThetaTori.torsionPoints L_q0 := by
        obtain ⟨m₀, hm₀_ne, hm₀_int⟩ := exists_forall_mul_mem_Ô (finiteImage γ)
        refine ⟨q * m₀, mul_ne_zero hq.ne_zero hm₀_ne, ?_⟩
        rw [heU_L]
        let γ₁ : Unit → P.E s := fun _ ↦ ((q * m₀ : ℕ) : P.E s) * γ ((), ())
        have hγ₁_mem : γ₁ ∈ idealMulLattice (P.E s) Unit I_q := by
          have hm₀_lat : (fun _ : Unit ↦ (m₀ : P.E s) * γ ((), ())) ∈ idealLattice (P.E s) Unit := by
            rw [mem_idealLattice]; intro _
            have h1 := hm₀_int ((), ())
            change (m₀ : 𝔸f (P.E s)) * ((WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val *
              algebraMap (P.E s) (𝔸f (P.E s)) (γ ((), ()))) ∈ Ô (P.E s) at h1
            change (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val *
              algebraMap (P.E s) (𝔸f (P.E s)) ((m₀ : P.E s) * γ ((), ())) ∈ Ô (P.E s)
            rw [map_mul, map_natCast, mul_left_comm]
            exact h1
          have h_eq : γ₁ = (q : P.E s) • fun _ : Unit ↦ (m₀ : P.E s) * γ ((), ()) := by
            ext _; simp [γ₁, mul_assoc]
          rw [h_eq]
          exact smul_mem_idealMulLattice_of_mem_ideal hq_mem_Iq hm₀_lat
        refine ⟨γ₁, hγ₁_mem, ?_⟩
        ext ⟨τ, _⟩
        rw [heU_apply, Pi.smul_apply, nsmul_eq_mul]
        change Φ τ (((q * m₀ : ℕ) : P.E s) * γ ((), ())) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ =
          ((q * m₀ : ℕ) : ℂ) * (Φ τ (γ ((), ())) / (WeilData.scaleIdele (P.E s) : 𝔸 (P.E s)).1 τ)
        rw [map_mul, map_natCast, mul_div_assoc]
      have h_sh_eq : ratShift γ M_W 0 = (q • H₁).thetaShift g_pt (M_fn α) 0 := by
        simp only [ratShift, RealComplexForm.thetaShift_apply, zero_add, map_zero, M_W, g_pt]
        have h_f : fockForm (P.Φ s × (Unit × Unit)) (realImage γ) (realImage γ) = (q • H₁) g_pt g_pt := by
          change star (realImage γ) ⬝ᵥ realImage γ = ((q : ℕ) • H₁ g_pt) g_pt
          rw [smul_apply, nsmul_eq_mul, hH₁_eq, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq.ne_zero), one_mul]
          simp [dotProduct, Fintype.sum_prod_type, g_pt]
        rw [h_f]
      rw [h_sh_eq]
      have h_le : (q • H₁).sizeAt (padicPlaceValuation p) (M_fn α) ⟨g_pt, hg_tor⟩ ≤ 1 :=
        (le_ciSup (ThetaTori.bddAbove_of_mem_sizes
          (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace (h_amp0.nsmul hq.ne_zero) hM_mem))
          ⟨g_pt, hg_tor⟩).trans hM_norm
      exact padicPlaceValuation_le_one_iff.1 h_le
    · refine HasMvTaylor.unique (f := fun z : P.Φ s → ℂ ↦ M_fn α (P.jetScale s • z)) ?_ hM_tay
      intro v
      have h_hs : MvPowerSeries.HasSubst (fun τ : P.Φ s ↦ v τ • (PowerSeries.X : PowerSeries ℂ)) :=
        MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]
      have h_line (U : MvPowerSeries (P.Φ s) ℂ) :
          lineMap v U = U.subst (fun τ ↦ v τ • (PowerSeries.X : PowerSeries ℂ)) := by
        simp [lineMap, PowerSeries.X, MvPowerSeries.subst_comp_subst_apply,
          MvPowerSeries.rename_eq_subst, MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_smul,
          MvPowerSeries.subst_X, MvPowerSeries.hasSubst_of_constantCoeff_zero]
      rw [h_line, MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (.X_comp _) h_hs]
      have h_arg : (fun x : P.Φ s × Unit × Unit ↦
            ((MvPowerSeries.X ∘ fun x : P.Φ s × Unit × Unit ↦ x.1) x : MvPowerSeries (P.Φ s) ℂ).subst
              fun τ ↦ v τ • (PowerSeries.X : PowerSeries ℂ)) =
          fun x : P.Φ s × Unit × Unit ↦ v x.1 • (PowerSeries.X : PowerSeries ℂ) := by
        funext x; exact MvPowerSeries.subst_X h_hs x.1
      rw [h_arg]
      have h_lin : (fun x : P.Φ s × Unit × Unit ↦ v x.1 • (PowerSeries.X : PowerSeries ℂ)) =
          fun x : P.Φ s × Unit × Unit ↦ linearSeries (fun _ : Unit ↦ v x.1) :=
        funext fun x ↦ by simp [linearSeries, PowerSeries.X]
      rw [h_lin]
      exact (W₁.taylor_line_eq_subst_jetSeriesPi hF_fin (fun _ ↦ P.jetScale s) (fun x ↦ v x.1)).symm.trans
        (congrArg taylorAtZero (funext fun t ↦ congrFun hF_ent _))
  -- Step 6: Finish via `LevelPrimeJetImage.jetFrameLattice_eq_integralJetSpace_of_truncUnit`!
  let truncInt (T : MvPowerSeries (P.Φ s) ℂ)
      (hT : ∀ α : P.Φ s →₀ ℕ, α.degree < p → ‖ιₚ (MvPowerSeries.coeff α T)‖ ≤ 1) :
      MvPowerSeries (P.Φ s) (valRingCp p) :=
    fun α ↦ if hα : α.degree < p then ⟨ιₚ (MvPowerSeries.coeff α T), hT α hα⟩ else 0
  let S₀_int : MvPowerSeries (P.Φ s) (valRingCp p) := truncInt T_s₀ hT_s₀_int
  let S_int (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) := truncInt (T_s τ) (hT_s_int τ)
  let H_int : MvPowerSeries (P.Φ s) (valRingCp p) := truncInt T_h hT_h_int
  have hS₀_unit : IsUnit (MvPowerSeries.constantCoeff S₀_int) := by
    rw [isUnit_integer_iff_norm_eq_one]
    change ‖(if h0 : (0 : P.Φ s →₀ ℕ).degree < p then (⟨ιₚ (MvPowerSeries.coeff 0 T_s₀), _⟩ : valRingCp p) else 0).1‖ = 1
    simp only [map_zero, hp.out.pos, ↓reduceDIte, MvPowerSeries.coeff_zero_eq_constantCoeff, hT_s₀.constantCoeff_eq,
      smul_zero, hs₀_zero]
  have hH_unit : IsUnit (MvPowerSeries.constantCoeff H_int) := by
    rw [isUnit_integer_iff_norm_eq_one]
    change ‖(if h0 : (0 : P.Φ s →₀ ℕ).degree < p then (⟨ιₚ (MvPowerSeries.coeff 0 T_h), _⟩ : valRingCp p) else 0).1‖ = 1
    simp only [map_zero, hp.out.pos, ↓reduceDIte, MvPowerSeries.coeff_zero_eq_constantCoeff, hT_h.constantCoeff_eq,
      smul_zero, hh_zero]
  have hS_zero (τ : P.Φ s) : MvPowerSeries.constantCoeff (S_int τ) = 0 := by
    apply Subtype.ext
    change (if h0 : (0 : P.Φ s →₀ ℕ).degree < p then (⟨ιₚ (MvPowerSeries.coeff 0 (T_s τ)), _⟩ : valRingCp p) else 0).1 = 0
    simp only [map_zero, hp.out.pos, ↓reduceDIte, MvPowerSeries.coeff_zero_eq_constantCoeff,
      (hT_s τ).constantCoeff_eq, smul_zero, (hs_dir_spec τ).2.2, map_zero]
  have hS₀_ps_unit : IsUnit S₀_int := MvPowerSeries.isUnit_iff_constantCoeff.2 hS₀_unit
  let S₀_inv : MvPowerSeries (P.Φ s) (valRingCp p) := (hS₀_ps_unit.unit⁻¹ : (MvPowerSeries (P.Φ s) (valRingCp p))ˣ)
  have hS₀_mul_inv : S₀_int * S₀_inv = 1 := hS₀_ps_unit.unit.mul_inv
  let T_int (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp p) := S_int τ * S₀_inv
  let u_int : MvPowerSeries (P.Φ s) (valRingCp p) := H_int * S₀_int ^ D
  have hu_int_unit : IsUnit (MvPowerSeries.constantCoeff u_int) := by
    rw [map_mul, map_pow]; exact hH_unit.mul (hS₀_unit.pow D)
  have hT_int0 (τ : P.Φ s) : MvPowerSeries.constantCoeff (T_int τ) = 0 := by
    simp [T_int, hS_zero τ]
  -- Check `IsUnit (det (coeff (single σ 1) (T_int τ)))` from `h_jac_unit`!
  have hJ_unit : IsUnit (Matrix.of fun τ σ : P.Φ s ↦
      MvPowerSeries.coeff (Finsupp.single σ 1) (T_int τ)).det := by
    rw [isUnit_integer_iff_norm_eq_one]
    have h_det_val : ((Matrix.of fun τ σ : P.Φ s ↦
          MvPowerSeries.coeff (Finsupp.single σ 1) (T_int τ)).det : ℂ_[p]) =
        ιₚ (Matrix.of fun τ σ : P.Φ s ↦
          P.jetScale s * deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0).det := by
      change (valRingCp p).subtype _ = _
      rw [RingHom.map_det, RingHom.map_det]
      congr 1; ext τ σ
      change ((MvPowerSeries.coeff (Finsupp.single σ 1) (S_int τ * S₀_inv) : valRingCp p) : ℂ_[p]) = _
      have h_coeff_mul : MvPowerSeries.coeff (Finsupp.single σ 1) (S_int τ * S₀_inv) =
          MvPowerSeries.coeff (Finsupp.single σ 1) (S_int τ) * MvPowerSeries.constantCoeff S₀_inv := by
        rw [MvPowerSeries.coeff_mul]
        have h_ant : Finset.HasAntidiagonal.antidiagonal (Finsupp.single σ (1 : ℕ)) =
            {(0, Finsupp.single σ 1), (Finsupp.single σ 1, 0)} := by
          ext ⟨a, b⟩
          simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          constructor
          · intro hab
            have hdeg : a.degree + b.degree = 1 := by rw [← map_add, hab]; simp
            rcases Nat.eq_zero_or_pos a.degree with ha0 | ha1
            · left; have ha : a = 0 := (Finsupp.degree_eq_zero_iff a).1 ha0; subst ha; simp at hab; exact ⟨rfl, hab⟩
            · right; have hb0 : b.degree = 0 := by omega
              have hb : b = 0 := (Finsupp.degree_eq_zero_iff b).1 hb0; subst hb; simp at hab; exact ⟨hab, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        rw [h_ant, Finset.sum_pair (by intro h; have := congrArg (fun p ↦ p.1 σ) h; simp at this)]
        simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hS_zero τ]
      rw [h_coeff_mul, Subring.coe_mul]
      have h_inv_c : ((MvPowerSeries.constantCoeff S₀_inv : valRingCp p) : ℂ_[p]) = (ιₚ (s₀ 0))⁻¹ := by
        have h1 : MvPowerSeries.constantCoeff S₀_int * MvPowerSeries.constantCoeff S₀_inv = 1 := by
          rw [← map_mul, hS₀_mul_inv, map_one]
        have h2 : ((MvPowerSeries.constantCoeff S₀_int : valRingCp p) : ℂ_[p]) *
            ((MvPowerSeries.constantCoeff S₀_inv : valRingCp p) : ℂ_[p]) = 1 := by
          simpa only [Subring.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val h1
        have hs0_c : ((MvPowerSeries.constantCoeff S₀_int : valRingCp p) : ℂ_[p]) = ιₚ (s₀ 0) := by
          change (if h0 : (0 : P.Φ s →₀ ℕ).degree < p then (⟨ιₚ (MvPowerSeries.coeff 0 T_s₀), _⟩ : valRingCp p) else 0).1 = _
          simp only [map_zero, hp.out.pos, ↓reduceDIte, MvPowerSeries.coeff_zero_eq_constantCoeff,
            hT_s₀.constantCoeff_eq, smul_zero]
        rw [hs0_c] at h2
        exact eq_inv_of_mul_eq_one_right h2
      have h_s1_c : ((MvPowerSeries.coeff (Finsupp.single σ 1) (S_int τ) : valRingCp p) : ℂ_[p]) =
          ιₚ (P.jetScale s * deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t)) 0) := by
        have h1 : ((MvPowerSeries.coeff (Finsupp.single σ 1) (S_int τ) : valRingCp p) : ℂ_[p]) =
            ιₚ (MvPowerSeries.coeff (Finsupp.single σ 1) (T_s τ)) := by
          change (if h : (Finsupp.single σ (1 : ℕ)).degree < p then
            (⟨ιₚ (MvPowerSeries.coeff (Finsupp.single σ 1) (T_s τ)), _⟩ : valRingCp p) else 0).1 = _
          simp [hp.out.one_lt]
        rw [h1, (hT_s τ).coeff_single_one_eq_deriv σ]
        congr 1
        have h_fn : (fun t : ℂ ↦ s_dir τ (P.jetScale s • (t • Pi.single σ (1 : ℂ)))) =
            fun t : ℂ ↦ (fun u : ℂ ↦ s_dir τ (Pi.single σ u)) (P.jetScale s * t) := by
          funext t; congr 1; ext τ'
          by_cases h : τ' = σ
          · subst h; simp
          · simp [Pi.single_eq_of_ne h]
        rw [h_fn]
        have h_pi_diff : Differentiable ℂ (fun u : ℂ ↦ (Pi.single σ u : P.Φ s → ℂ)) :=
          differentiable_pi.2 fun τ' ↦ by
            by_cases h : τ' = σ
            · subst h; simp
            · simp [h]
        have h_d : DifferentiableAt ℂ (fun u : ℂ ↦ s_dir τ (Pi.single σ u)) 0 :=
          ((hs_dir_spec τ).1.1.comp h_pi_diff).differentiableAt
        have h_hd1 : HasDerivAt (fun t : ℂ ↦ P.jetScale s * t) (P.jetScale s) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_mul (P.jetScale s)
        have h_hd2 : HasDerivAt (fun u : ℂ ↦ s_dir τ (Pi.single σ u))
            (deriv (fun u : ℂ ↦ s_dir τ (Pi.single σ u)) 0) (P.jetScale s * 0) := by
          simpa using h_d.hasDerivAt
        have h_hd : HasDerivAt (fun t : ℂ ↦ (fun u : ℂ ↦ s_dir τ (Pi.single σ u)) (P.jetScale s * t))
            (deriv (fun u : ℂ ↦ s_dir τ (Pi.single σ u)) 0 * P.jetScale s) 0 :=
          h_hd2.comp (0 : ℂ) h_hd1
        rw [h_hd.deriv, mul_comm]
      have h_quot : deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t) / s₀ (Pi.single σ t)) 0 =
          deriv (fun t : ℂ ↦ s_dir τ (Pi.single σ t)) 0 / s₀ 0 := by
        have h_pi_diff : Differentiable ℂ (fun u : ℂ ↦ (Pi.single σ u : P.Φ s → ℂ)) :=
          differentiable_pi.2 fun τ' ↦ by
            by_cases h : τ' = σ
            · subst h; simp
            · simp [h]
        have hd1 : DifferentiableAt ℂ (fun t : ℂ ↦ s_dir τ (Pi.single σ t)) 0 :=
          ((hs_dir_spec τ).1.1.comp h_pi_diff).differentiableAt
        have hd0 : DifferentiableAt ℂ (fun t : ℂ ↦ s₀ (Pi.single σ t)) 0 :=
          (hs₀_mem.1.comp h_pi_diff).differentiableAt
        have hs0_ne : s₀ 0 ≠ 0 := fun h0 ↦ by simp [h0] at hs₀_zero
        rw [deriv_fun_div hd1 hd0 (by simpa [Pi.single_zero] using hs0_ne)]
        simp only [Pi.single_zero, (hs_dir_spec τ).2.2, zero_mul, sub_zero, sq]
        field_simp [hs0_ne]
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      rw [h_s1_c, h_inv_c, h_quot, ← mul_div_assoc, map_div₀, div_eq_mul_inv]
    rw [h_det_val]
    exact h_jac_unit
  let u_K : MvPowerSeries (P.Φ s) ℂ_[p] := u_int.map (valRingCp p).subtype
  let T_K (τ : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[p] := (T_int τ).map (valRingCp p).subtype
  have hTK0 (τ : P.Φ s) : MvPowerSeries.constantCoeff (T_K τ) = 0 := by
    simp [T_K, hT_int0 τ]
  have h_lat_eq := LevelPrimeJetImage.jetFrameLattice_eq_integralJetSpace_of_truncUnit
    (R := valRingCp p) (K := ℂ_[p]) D hTK0 hu_int_unit
    (fun α _ ↦ MvPowerSeries.coeff_map _ _ _) hT_int0
    (fun τ α _ ↦ MvPowerSeries.coeff_map _ _ _) hJ_unit
  have h_mon_mem : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α_tgt.1 (1 : ℂ_[p])) ∈
      JetModuleCriterion.jetFrameLattice (R := valRingCp p) D u_K hTK0 := by
    rw [show u_K = u_int.map (algebraMap (valRingCp p) ℂ_[p]) from rfl, h_lat_eq]
    intro β _
    change MvPowerSeries.coeff β.1 (MvPowerSeries.monomial α_tgt.1 (1 : ℂ_[p])) ∈
      LinearMap.range (Algebra.linearMap (valRingCp p) ℂ_[p])
    rw [MvPowerSeries.coeff_monomial]
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  rw [JetModuleCriterion.jetFrameLattice_eq_span_basis] at h_mon_mem
  refine Submodule.span_mono ?_ h_mon_mem
  rintro _ ⟨α, rfl⟩
  obtain ⟨F, hF_int, hF_per, hF_ser⟩ := h_exists_F α
  refine ⟨F, hF_int, hF_per, ?_⟩
  have h_map_ren : MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
        ((W₁.jetSeriesPi (fun _ ↦ P.jetScale s) F).map ιₚ) =
      (T_M α).map ιₚ := by
    rw [MvPowerSeries.rename_map, hF_ser]
  rw [h_map_ren]
  -- Show `jetTrunc D (u_K * ∏ τ, T_K τ ^ α.1 τ) = jetTrunc D ((T_M α).map ιₚ)`.
  have h_prod_int : u_int * (α.1.prod fun τ k ↦ (T_int τ) ^ k) =
      H_int * S₀_int ^ (D - α.1.degree) * (α.1.prod fun τ k ↦ (S_int τ) ^ k) := by
    have hT_prod : (α.1.prod fun τ k ↦ (T_int τ) ^ k) =
        (α.1.prod fun τ k ↦ (S_int τ) ^ k) * S₀_inv ^ α.1.degree := by
      induction α.1 using Finsupp.induction with
      | zero => simp
      | single_add τ k β hτ hk ih =>
        have h1 : ((Finsupp.single τ k + β).prod fun σ m ↦ (T_int σ) ^ m) =
            (T_int τ) ^ k * (β.prod fun σ m ↦ (T_int σ) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        have h2 : ((Finsupp.single τ k + β).prod fun σ m ↦ (S_int σ) ^ m) =
            (S_int τ) ^ k * (β.prod fun σ m ↦ (S_int σ) ^ m) := by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        rw [h1, h2, ih, show (Finsupp.single τ k + β).degree = k + β.degree by simp [map_add],
          pow_add, show T_int τ = S_int τ * S₀_inv from rfl, mul_pow]
        ring
    have hsD : S₀_int ^ D * S₀_inv ^ α.1.degree = S₀_int ^ (D - α.1.degree) := by
      have hsplit : S₀_int ^ D = S₀_int ^ (D - α.1.degree) * S₀_int ^ α.1.degree := by
        rw [← pow_add, Nat.sub_add_cancel α.2]
      rw [hsplit, mul_assoc, ← mul_pow, hS₀_mul_inv, one_pow, mul_one]
    dsimp only [u_int]
    rw [hT_prod]
    calc H_int * S₀_int ^ D * ((α.1.prod fun τ k ↦ (S_int τ) ^ k) * S₀_inv ^ α.1.degree)
        = H_int * (S₀_int ^ D * S₀_inv ^ α.1.degree) * (α.1.prod fun τ k ↦ (S_int τ) ^ k) := by ring
      _ = H_int * S₀_int ^ (D - α.1.degree) * (α.1.prod fun τ k ↦ (S_int τ) ^ k) := by rw [hsD]
  have h_eq_lt_mul : ∀ {A₁ A₂ : MvPowerSeries (P.Φ s) (valRingCp p)} {B₁ B₂ : MvPowerSeries (P.Φ s) ℂ_[p]},
      (∀ γ : P.Φ s →₀ ℕ, γ.degree ≤ D → MvPowerSeries.coeff γ (A₁.map (valRingCp p).subtype) = MvPowerSeries.coeff γ B₁) →
      (∀ γ : P.Φ s →₀ ℕ, γ.degree ≤ D → MvPowerSeries.coeff γ (A₂.map (valRingCp p).subtype) = MvPowerSeries.coeff γ B₂) →
      ∀ γ : P.Φ s →₀ ℕ, γ.degree ≤ D →
        MvPowerSeries.coeff γ ((A₁ * A₂).map (valRingCp p).subtype) = MvPowerSeries.coeff γ (B₁ * B₂) := by
    intro A₁ A₂ B₁ B₂ h₁ h₂ γ hγ
    rw [map_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hsum : ab.1.degree + ab.2.degree = γ.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hab]
    rw [h₁ ab.1 (by omega), h₂ ab.2 (by omega)]
  have h_eq_lt_pow : ∀ {A : MvPowerSeries (P.Φ s) (valRingCp p)} {B : MvPowerSeries (P.Φ s) ℂ_[p]},
      (∀ γ : P.Φ s →₀ ℕ, γ.degree ≤ D → MvPowerSeries.coeff γ (A.map (valRingCp p).subtype) = MvPowerSeries.coeff γ B) →
      ∀ (k : ℕ) (γ : P.Φ s →₀ ℕ), γ.degree ≤ D →
        MvPowerSeries.coeff γ ((A ^ k).map (valRingCp p).subtype) = MvPowerSeries.coeff γ (B ^ k) := by
    intro A B hA k
    induction k with
    | zero => intro γ _; simp
    | succ k ih => intro γ hγ; rw [pow_succ, pow_succ]; exact h_eq_lt_mul ih hA γ hγ
  have h_trunc_eq (T : MvPowerSeries (P.Φ s) ℂ)
      (hT : ∀ γ : P.Φ s →₀ ℕ, γ.degree < p → ‖ιₚ (MvPowerSeries.coeff γ T)‖ ≤ 1)
      (γ : P.Φ s →₀ ℕ) (hγ : γ.degree ≤ D) :
      MvPowerSeries.coeff γ ((truncInt T hT).map (valRingCp p).subtype) =
        MvPowerSeries.coeff γ (T.map ιₚ) := by
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
    change (if h : γ.degree < p then (⟨ιₚ (MvPowerSeries.coeff γ T), hT γ h⟩ : valRingCp p) else 0).1 = _
    simp [hγ.trans_lt hDp]
  have h_prod_eq : ∀ (β : P.Φ s →₀ ℕ) (γ : P.Φ s →₀ ℕ), γ.degree ≤ D →
      MvPowerSeries.coeff γ ((β.prod fun τ k ↦ (S_int τ) ^ k).map (valRingCp p).subtype) =
        MvPowerSeries.coeff γ ((β.prod fun τ k ↦ (T_s τ) ^ k).map ιₚ) := by
    intro β
    induction β using Finsupp.induction with
    | zero => intro γ _; simp
    | single_add τ k β hτ hk ih =>
      intro γ hγ
      have h1 : ((Finsupp.single τ k + β).prod fun σ m ↦ (S_int σ) ^ m) =
          (S_int τ) ^ k * (β.prod fun σ m ↦ (S_int σ) ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      have h2 : ((Finsupp.single τ k + β).prod fun σ m ↦ (T_s σ) ^ m) =
          (T_s τ) ^ k * (β.prod fun σ m ↦ (T_s σ) ^ m) := by
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      rw [h1, h2, map_mul (MvPowerSeries.map ιₚ), map_pow (MvPowerSeries.map ιₚ)]
      exact h_eq_lt_mul (h_eq_lt_pow (h_trunc_eq (T_s τ) (hT_s_int τ)) k) ih γ hγ
  ext γ
  change MvPowerSeries.coeff γ.1 (u_K * α.1.prod fun τ k ↦ (T_K τ) ^ k) =
    MvPowerSeries.coeff γ.1 ((T_M α).map ιₚ)
  have h_map_prod : u_K * (α.1.prod fun τ k ↦ (T_K τ) ^ k) =
      (u_int * (α.1.prod fun τ k ↦ (T_int τ) ^ k)).map (valRingCp p).subtype := by
    simp only [u_K, T_K, map_mul, Finsupp.prod, map_prod, map_pow]
  rw [h_map_prod, h_prod_int]
  dsimp only [T_M]
  rw [map_mul (MvPowerSeries.map ιₚ), map_mul (MvPowerSeries.map ιₚ), map_pow (MvPowerSeries.map ιₚ)]
  exact h_eq_lt_mul (h_eq_lt_mul (h_trunc_eq T_h hT_h_int)
    (h_eq_lt_pow (h_trunc_eq T_s₀ hT_s₀_int) (D - α.1.degree))) (h_prod_eq α.1) γ.1 γ.2

/-- **Unconditional `ERH.ThetaModel P s` for every `P : Parameters ℚ` and every stage `s : ℕ`**
(no assumed fields, zero `sorry`, standard axioms). -/
noncomputable def thetaModel_rat (P : Parameters ℚ) (s : ℕ) : ERH.ThetaModel P s :=
  P.ratThetaModel_of_primeToP_level_surj s (fun hq hpq hsp hsq 𝔮 h𝔮 D hD α ↦
    P.primeToP_oneCopy_level_surj s hq hpq hsp hsq 𝔮 h𝔮 D hD α)

@[simp] lemma thetaModel_rat_a (P : Parameters ℚ) (s : ℕ) :
    (P.thetaModel_rat s).a = P.vacuumScale s := rfl

@[simp] lemma thetaModel_rat_s_upper (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) :
    (P.thetaModel_rat s).s_upper τ = P.jetScale s := rfl

@[simp] lemma thetaModel_rat_v (P : Parameters ℚ) (s : ℕ) :
    (P.thetaModel_rat s).v = 1 := rfl

lemma thetaModel_rat_U (P : Parameters ℚ) (s : ℕ) :
    (P.thetaModel_rat s).U.map (P.thetaModel_rat s).K.val.toRingHom = P.ratUnitSeries s :=
  (exists_ratThetaModel_fields_1_2_4_5_6 P s).choose_spec.choose_spec.choose_spec.choose_spec.1

lemma thetaModel_rat_X (P : Parameters ℚ) (s : ℕ) (τ : P.Φ s) :
    ((P.thetaModel_rat s).X τ).map (P.thetaModel_rat s).K.val.toRingHom = P.ratCoordSeries s τ :=
  (exists_ratThetaModel_fields_1_2_4_5_6 P s).choose_spec.choose_spec.choose_spec.choose_spec.2.1 τ

lemma thetaModel_rat_primitive (P : Parameters ℚ) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (P.thetaModel_rat s).F_vac 0)‖ = 1 :=
  (P.exists_ratShift_norm_eq_one_and_vacuumMeanBound_of_hasIntegralVacuum
    P.hasIntegralVacuum_rat P.thetaModel_rat P.thetaModel_rat_a).1 s p

/-- **Unconditional `ERH.VacuumMeanBound P (P.thetaModel_rat)` for every `P : Parameters ℚ`.** -/
theorem vacuumMeanBound_rat (P : Parameters ℚ) :
    ERH.VacuumMeanBound P P.thetaModel_rat :=
  P.vacuumMeanBound_of_ratThetaModel P.thetaModel_rat P.thetaModel_rat_a

end PrimeToPLevelSurj

end New.Parameters

end

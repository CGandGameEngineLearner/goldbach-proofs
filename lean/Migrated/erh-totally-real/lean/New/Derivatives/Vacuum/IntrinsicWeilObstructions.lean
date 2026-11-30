import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.ClassField.Places.DecompositionCompletion
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.TotallyRealBase
import Lib.Weil.DualPair.GaloisLawTo
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Formal obstructions to the elliptic-curve route on intrinsic hosts (`[k : ℚ] ≥ 2`) and Steinitz height algebra (M7)

This file records, as Lean-checked theorems, the exact mathematical obstructions showing why the
rational-host elliptic-curve machinery (`CMLattice P.d`, `IsResolutionProduct` / `IsThetaProduct`,
single-CM-type `PreservesCMType` / `HasJetConjugateTranslates`, and single-scalar `Space.jetSeries`)
cannot work on the intrinsic CM host `F = k(√−δ)` when `[k : ℚ] ≥ 2`, together with the Steinitz
Dedekind-domain isomorphism underlying the linear-in-dimension replacement (`E-19556` / Proposition V):

1. `ERH.IntrinsicWeil.no_proper_cmSubfield_of_primeNorm` (**Obstruction 1 — no 1-dim CM subfield**):
   for every totally real `k`, every totally positive `δ : 𝓞 k` whose principal ideal `(δ)` has prime
   norm `P` unramified in `k`, and every proper subfield `k₀ ⊊ k`, there is NO `δ₀ ∈ k₀` and
   `c ∈ k` with `(δ : k) = δ₀ * c ^ 2`. Hence `F = k(√−δ)` contains no proper CM subfield (in
   particular no imaginary quadratic subfield when `[k : ℚ] ≥ 2`), so `(F, Φ_F)` is primitive and
   `A_F` is a simple `[k : ℚ]`-dimensional CM abelian variety.
2. `ERH.IntrinsicWeil.inducedCMType_takes_both_signs_on_fourthRoot` (**Obstruction 1b — cyclotomic
   imaginary quadratic subfields do not induce `Φ_s`**): if `E` carries a primitive 4th root of
   unity `i_E` inverted by a CM-type-preserving automorphism (as in `E_s = F(ζ_{q₁})` with `4 ∣ q₁`
   and `Φ_s` induced from `Φ_F`), then `Φ_s` takes both `+I` and `-I` on `i_E`, so `Φ_s` is not
   induced from `ℚ(i)`. Together with Obstruction 1, no 1-dimensional `CMLattice` over any imaginary
   quadratic subfield of `E_s` can supply an `IsResolutionProduct` / `IsThetaProduct`.
3. `ERH.IntrinsicWeil.not_exists_preservesCMType_of_intrinsic_host` (**Obstruction 2 —
   unsatisfiability of `HasJetConjugateTranslates` on `origin/erh-host`**): for every totally real
   `k` with `2 ≤ [k : ℚ]` and every totally positive `δ : 𝓞 k` with `(δ)` of prime norm `P`
   unramified in `k`, there exists `σ : ℂ ≃+* ℂ` such that NO norm-preserving `σ₁ : ℂ ≃+* ℂ`
   (`∀ z, ‖σ z‖ = ‖σ₁ z‖`) maps every upper-half-plane root `I * √(ς δ).re` into the upper
   half-plane `{z : ℂ | 0 < z.im}`. Hence `origin/erh-host`'s single-CM-type
   `New.Parameters.HasJetConjugateTranslates` is literally unsatisfiable whenever `[k : ℚ] ≥ 2`,
   forcing two-space conjugation (`Lib.Weil.DualPair.GaloisLawTo`).
4. `ERH.IntrinsicWeil.not_exists_single_jetScale_of_transcendental_ratio` (**Obstruction 3 —
   Theorem S (S4), `E-10163`**): if two places `τ₁, τ₂` have transcendental scale ratio
   `ξ = s τ₂ / s τ₁` over `ℚ` (forced on simple `A_F` for `[k : ℚ] ≥ 2` by Wüstholz / Shiga–Wolfart
   1995 Prop. 2), then no single scalar `a₀ : ℂˣ` makes equal-degree mixed-profile jets both
   algebraic, and there exists `σ : ℂ ≃+* ℂ` fixing all algebraic numbers with `σ ξ = ξ + 1` for
   which no single-scalar two-space conjugation with algebraic target coefficients exists — forcing
   per-place `Space.jetSeriesPi` and `Space.IsJetConjugationToPi`.
5. `ERH.IntrinsicWeil.steinitz_pow_linearEquiv_free` (**Replacement algebra — Steinitz `E-19556`**):
   over any Dedekind domain `R`, if `J : Fin d → FractionalIdeal (nonZeroDivisors R) K` are nonzero
   fractional ideals whose `h`-th powers are principal (`h > 0`), then
   `(Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → Fin d → R)` and
   `(Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → Fin d → ↥(I_F : Submodule R K))`
   for any nonzero fractional ideal `I_F` with `I_F ^ h` principal, giving `A_{E_s}^h ≃ A_F^{d h}`
   and the exact induced Faltings height `h_{YZ}(A_{E_s}) = d · h_{YZ}(A_F)`.
-/

noncomputable section

namespace ERH.IntrinsicWeil

open NumberField RingOfIntegers Ideal IsDedekindDomain HeightOneSpectrum Complex Real Finset
  New

/-! ## Shared helpers: norm of totally positive `δ`, unramifiedness in `galoisClosureC k`, and non-squareness of conjugate products -/

private lemma algebra_norm_pos_of_totPos {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {δ : 𝓞 k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) :
    0 < Algebra.norm ℤ δ := by
  have h_real (ψ : k →+* ℂ) : ψ (δ : k) = ((ψ (δ : k)).re : ℂ) := by
    have h_conj_eq : starRingEnd ℂ (ψ (δ : k)) = ψ (δ : k) :=
      RingHom.congr_fun
        (NumberField.ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal ψ))
        (δ : k)
    have h_im : (ψ (δ : k)).im = 0 := by
      have h1 := congrArg Complex.im h_conj_eq
      simp only [Complex.conj_im] at h1
      linarith
    exact Complex.ext rfl (by simpa using h_im)
  have h_prod : ((Algebra.norm ℚ (δ : k) : ℚ) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, ((σ (δ : k)).re : ℂ) := by
    have h0 := Algebra.norm_eq_prod_embeddings ℚ ℂ (δ : k)
    have h_alg : algebraMap ℚ ℂ (Algebra.norm ℚ (δ : k)) = ((Algebra.norm ℚ (δ : k) : ℚ) : ℂ) := rfl
    rw [← h_alg, h0]
    exact Finset.prod_congr rfl fun σ _ ↦ h_real σ.toRingHom
  have h_norm_re : (Algebra.norm ℚ (δ : k) : ℝ) = ∏ σ : k →ₐ[ℚ] ℂ, (σ (δ : k)).re := by
    rw [← Complex.ofReal_prod] at h_prod
    have h1 := congrArg Complex.re h_prod
    rw [Complex.ofReal_re, Complex.ratCast_re] at h1
    exact h1
  have h_pos_rat : (0 : ℝ) < (Algebra.norm ℚ (δ : k) : ℝ) := by
    rw [h_norm_re]
    exact Finset.prod_pos fun σ _ ↦ hδ_pos σ.toRingHom
  have h_int : ((Algebra.norm ℤ δ : ℤ) : ℚ) = Algebra.norm ℚ (δ : k) :=
    Algebra.coe_norm_int δ
  have h_pos_int : (0 : ℝ) < (Algebra.norm ℤ δ : ℝ) := by
    rwa [← Rat.cast_intCast, h_int]
  exact_mod_cast h_pos_int

private lemma natCast_notMem_sq_galoisClosureC {k : Type} [Field k] [NumberField k]
    {p : ℕ} [hp : Fact p.Prime] (hp_discr : ¬(p : ℤ) ∣ NumberField.discr k)
    (w : FinPlace (galoisClosureC k)) (hw : (p : 𝓞 (galoisClosureC k)) ∈ w.asIdeal) :
    (p : 𝓞 (galoisClosureC k)) ∉ w.asIdeal ^ 2 := by
  classical
  let liftΩ : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let U : Subgroup Gal(Ω/ℚ) := IntermediateField.fixingSubgroup (galoisClosureΩ k)
  have hU_open : Fact U.IsOpen := ⟨(galoisClosureΩ k).fixingSubgroup_isOpen⟩
  let L' : IntermediateField ℚ Ω := fixedFieldOf U
  have hL'_eq : L' = galoisClosureΩ k := fixedFieldOf_fixingSubgroup (galoisClosureΩ k)
  have h_range_eq : (liftΩ.comp L'.val).fieldRange = galoisClosureC k := by
    refine SetLike.ext fun z ↦ ?_
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply, IntermediateField.coe_val,
      galoisClosureC]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, hL'_eq ▸ hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨⟨x, hL'_eq.symm ▸ hx⟩, rfl⟩
  let eEquiv : L' ≃ₐ[ℚ] galoisClosureC k :=
    (AlgEquiv.ofInjectiveField (liftΩ.comp L'.val)).trans (IntermediateField.equivOfEq h_range_eq)
  have : FiniteDimensional ℚ L' := eEquiv.symm.toLinearEquiv.finiteDimensional
  have : NumberField L' := {}
  let eInt : 𝓞 L' ≃+* 𝓞 (galoisClosureC k) :=
    { toFun := RingOfIntegers.mapRingHom eEquiv.toRingHom
      invFun := RingOfIntegers.mapRingHom eEquiv.symm.toRingHom
      left_inv := fun x ↦ Subtype.ext (eEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eEquiv.apply_symm_apply y.1)
      map_mul' := (RingOfIntegers.mapRingHom eEquiv.toRingHom).map_mul
      map_add' := (RingOfIntegers.mapRingHom eEquiv.toRingHom).map_add }
  have hmap_comap : Ideal.map eInt.toRingHom (Ideal.comap eInt.toRingHom w.asIdeal) = w.asIdeal := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective eInt.toRingHom eInt.surjective]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨eInt.symm y, ?_, eInt.apply_symm_apply y⟩⟩
    change eInt (eInt.symm y) ∈ w.asIdeal
    rwa [eInt.apply_symm_apply]
  let w' : FinPlace L' :=
    { asIdeal := Ideal.comap eInt.toRingHom w.asIdeal
      isPrime := w.isPrime.comap eInt.toRingHom
      ne_bot := fun h0 ↦ w.ne_bot <| by
        rw [← hmap_comap, h0, Ideal.map_bot] }
  have hw'_p : (p : 𝓞 L') ∈ w'.asIdeal := by
    change eInt (p : 𝓞 L') ∈ w.asIdeal
    simpa [map_natCast] using hw
  let A : ClosurePlace := placeOver w'
  have hA_w' : IsPlaceOver A w' := FinPlace.isPlaceOver_placeOver w'
  have hA_p : A p < 1 := hA_w'.valuation_natCast_lt_one_iff.2 hw'_p
  have hA_rat : IsPlaceOver A (ratPlace hp.out) :=
    isPlaceOver_ratPlace_of_valuation_lt_one hp.out hA_p
  have hI_le : inertiaGroup Gal(Ω/ℚ) A ≤ U := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    change g y = y
    have h_sub : galoisClosureΩ k ≤
        ({ carrier := {z : Ω | g z = z}
           add_mem' := fun {a b} ha hb ↦ by
             change g a = a at ha; change g b = b at hb
             change g (a + b) = a + b; rw [map_add, ha, hb]
           zero_mem' := by change g 0 = 0; exact map_zero g
           mul_mem' := fun {a b} ha hb ↦ by
             change g a = a at ha; change g b = b at hb
             change g (a * b) = a * b; rw [map_mul, ha, hb]
           one_mem' := by change g 1 = 1; exact map_one g
           algebraMap_mem' := fun r ↦ by change g (algebraMap ℚ Ω r) = _; exact g.commutes r
           inv_mem' := fun {a} ha ↦ by
             change g a = a at ha; change g a⁻¹ = a⁻¹; rw [map_inv₀, ha] } :
          IntermediateField ℚ Ω) := by
      unfold galoisClosureΩ
      refine iSup_le fun e ↦ ?_
      rintro z ⟨x, rfl⟩
      have h_emb := apply_eq_self_of_mem_inertiaGroup_of_not_dvd_discr hA_p hp_discr
        (e.toRingHom.comp (Ω.fieldEmb k).toRatAlgHom.rangeRestrict.toRingHom) hg
      obtain ⟨x₀, hx₀⟩ := x.2
      have h_eq : x = (Ω.fieldEmb k).toRatAlgHom.rangeRestrict x₀ := Subtype.ext hx₀.symm
      rw [h_eq]
      exact h_emb x₀
    exact h_sub hy
  have h_ram_L' : w'.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    hA_rat.ramificationIdx_eq_one_of_inertiaGroup_le U hA_w' hI_le
  -- `w'.valuation L' p = (ratPlace hp.out).valuation ℚ p ^ 1 = exp (-1)`, so `(p : 𝓞 L') ∉ w'^2`.
  have h_below_eq : w'.below ℚ = ratPlace hp.out :=
    (hA_w'.isPlaceOver_below (K := ℚ)).unique hA_rat
  have h_lies : w'.asIdeal.LiesOver (ratPlace hp.out).asIdeal := by
    rw [← h_below_eq]; exact ⟨rfl⟩
  have hp_val_L' : w'.intValuation (p : 𝓞 L') = WithZero.exp (-1 : ℤ) := by
    have h1 : w'.valuation L' (algebraMap ℚ L' (p : ℚ)) =
        ((ratPlace hp.out).valuation ℚ (p : ℚ)) ^ w'.asIdeal.ramificationIdx (𝓞 ℚ) := by
      simpa [h_lies] using ((ratPlace hp.out).valuation_liesOver (L := L') (w := w') (p : ℚ)).symm
    rw [h_ram_L', pow_one, valuation_ratPlace hp.out] at h1
    rw [← w'.valuation_of_algebraMap (K := L')]
    simpa using h1
  have hp_not_sq_L' : (p : 𝓞 L') ∉ w'.asIdeal ^ 2 := by
    intro h_sq
    have h_le2 : w'.intValuation (p : 𝓞 L') ≤ WithZero.exp (-2 : ℤ) :=
      (w'.intValuation_le_pow_iff_mem (p : 𝓞 L') 2).2 h_sq
    rw [hp_val_L', WithZero.exp_le_exp] at h_le2
    omega
  intro h_sq
  apply hp_not_sq_L'
  have h_eq_pow : Ideal.map eInt.toRingHom (w'.asIdeal ^ 2) = w.asIdeal ^ 2 := by
    rw [Ideal.map_pow, hmap_comap]
  rw [← h_eq_pow, Ideal.mem_map_iff_of_surjective eInt.toRingHom eInt.surjective] at h_sq
  obtain ⟨x, hx, hxp⟩ := h_sq
  have h_x_eq : x = (p : 𝓞 L') := eInt.injective (by simpa [map_natCast] using hxp)
  exact h_x_eq ▸ hx

/-- Core unramified-parity lemma in `L = galoisClosureC k`: for any two distinct embeddings
`ψ₁ ≠ ψ₂ : k →ₐ[ℚ] ℂ`, the product of conjugates `τ₁(δ) * τ₂(δ)` has odd valuation (`-1`) at a
prime of `𝓞 L` above `P = Nm(δ)`, hence is never a square in `L`. -/
private lemma not_isSquare_mul_conjugates_in_galoisClosureC
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {δ : 𝓞 k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hP_prime : (Ideal.span {δ}).absNorm.Prime)
    (hP_unram : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
    {ψ₁ ψ₂ : k →ₐ[ℚ] ℂ} (hψ_ne : ψ₁ ≠ ψ₂) (z : galoisClosureC k) :
    toGaloisClosureC k ψ₁.toRingHom (δ : k) * toGaloisClosureC k ψ₂.toRingHom (δ : k) ≠ z ^ 2 := by
  classical
  intro h_sq
  have : Fact (Ideal.span {δ}).absNorm.Prime := ⟨hP_prime⟩
  set P : ℕ := (Ideal.span {δ}).absNorm
  let L : IntermediateField ℚ ℂ := galoisClosureC k
  let τ₁ : k →ₐ[ℚ] L := toGaloisClosureC k ψ₁.toRingHom
  have h_prod_L : (∏ ψ : k →ₐ[ℚ] ℂ, toGaloisClosureC k ψ.toRingHom (δ : k)) = (P : L) := by
    apply Subtype.ext
    have h_norm_pos : 0 < Algebra.norm ℤ δ := algebra_norm_pos_of_totPos hδ_pos
    have h_P_int : (P : ℤ) = Algebra.norm ℤ δ := by
      rw [show P = (Ideal.span {δ}).absNorm from rfl, Ideal.absNorm_span_singleton,
        Int.natAbs_of_nonneg h_norm_pos.le]
    have h_P_rat : (P : ℚ) = Algebra.norm ℚ (δ : k) := by
      rw [← Algebra.coe_norm_int δ, ← h_P_int]; simp
    have h_emb := Algebra.norm_eq_prod_embeddings ℚ ℂ (δ : k)
    rw [← h_P_rat] at h_emb
    calc ((∏ ψ : k →ₐ[ℚ] ℂ, toGaloisClosureC k ψ.toRingHom (δ : k) : L) : ℂ)
      _ = L.val (∏ ψ : k →ₐ[ℚ] ℂ, toGaloisClosureC k ψ.toRingHom (δ : k)) := rfl
      _ = ∏ ψ : k →ₐ[ℚ] ℂ, ψ (δ : k) := by rw [map_prod L.val]; rfl
      _ = (P : ℂ) := by simpa using h_emb.symm
  let dO (ψ : k →ₐ[ℚ] ℂ) : 𝓞 L :=
    ⟨toGaloisClosureC k ψ.toRingHom (δ : k),
      (δ.2).map (toGaloisClosureC k ψ.toRingHom).toRingHom.toIntAlgHom⟩
  have h_prod_O : (∏ ψ : k →ₐ[ℚ] ℂ, dO ψ) = (P : 𝓞 L) := by
    apply Subtype.ext
    calc ((∏ ψ : k →ₐ[ℚ] ℂ, dO ψ : 𝓞 L) : L)
      _ = algebraMap (𝓞 L) L (∏ ψ : k →ₐ[ℚ] ℂ, dO ψ) := rfl
      _ = ∏ ψ : k →ₐ[ℚ] ℂ, toGaloisClosureC k ψ.toRingHom (δ : k) := map_prod (algebraMap (𝓞 L) L) _ _
      _ = (P : L) := h_prod_L
  have hd1_not_unit : ¬IsUnit (dO ψ₁) := by
    intro hu
    have h_norm_eq : (Ideal.span {dO ψ₁}).absNorm = 1 :=
      Ideal.absNorm_eq_one_iff.2 (Ideal.span_singleton_eq_top.2 hu)
    let : Algebra k L := τ₁.toRingHom.toAlgebra
    have : IsScalarTower ℚ k L := IsScalarTower.of_algebraMap_eq fun r ↦ by
      change algebraMap ℚ L r = τ₁ (algebraMap ℚ k r)
      exact (τ₁.commutes r).symm
    have h_norm_dvd : Algebra.norm ℤ (dO ψ₁) = Algebra.norm ℤ δ ^ Module.finrank k L := by
      have h_alg : (dO ψ₁ : L) = algebraMap k L (δ : k) := rfl
      have hq : (Algebra.norm ℤ (dO ψ₁) : ℚ) = (Algebra.norm ℤ δ ^ Module.finrank k L : ℚ) := by
        rw [Algebra.coe_norm_int, h_alg, ← Algebra.norm_norm (R := ℚ) (S := k),
          Algebra.norm_algebraMap, map_pow, Algebra.coe_norm_int]
      exact_mod_cast hq
    have h_pos_d : 0 < Algebra.norm ℤ δ := algebra_norm_pos_of_totPos hδ_pos
    have h_P_eq : (P : ℤ) = Algebra.norm ℤ δ := by
      rw [show P = (Ideal.span {δ}).absNorm from rfl, Ideal.absNorm_span_singleton,
        Int.natAbs_of_nonneg h_pos_d.le]
    have h_abs : (Ideal.span {dO ψ₁}).absNorm = P ^ Module.finrank k L := by
      rw [Ideal.absNorm_span_singleton, h_norm_dvd, ← h_P_eq]
      norm_cast
    rw [h_abs] at h_norm_eq
    have h_gt : 1 < P ^ Module.finrank k L :=
      one_lt_pow₀ hP_prime.one_lt (Module.finrank_pos (R := k) (M := L)).ne'
    omega
  obtain ⟨𝔴, h𝔴_max, h𝔴_le⟩ := Ideal.exists_le_maximal (Ideal.span {dO ψ₁})
    (Ideal.span_singleton_eq_top.not.2 hd1_not_unit)
  have hd1_mem : dO ψ₁ ∈ 𝔴 := h𝔴_le (Ideal.subset_span rfl)
  have hP_mem : (P : 𝓞 L) ∈ 𝔴 := by
    rw [← h_prod_O, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ψ₁)]
    exact Ideal.mul_mem_right _ _ hd1_mem
  have h𝔴_ne_bot : 𝔴 ≠ ⊥ := fun h0 ↦ by
    rw [h0, Ideal.mem_bot] at hP_mem
    exact hP_prime.ne_zero (Nat.cast_eq_zero.1 hP_mem)
  let w : FinPlace L := ⟨𝔴, h𝔴_max.isPrime, h𝔴_ne_bot⟩
  have hP_not_sq : (P : 𝓞 L) ∉ w.asIdeal ^ 2 :=
    natCast_notMem_sq_galoisClosureC hP_unram w hP_mem
  have hP_val : w.intValuation (P : 𝓞 L) = WithZero.exp (-1 : ℤ) := by
    have h_le1 : w.intValuation (P : 𝓞 L) ≤ WithZero.exp (-1 : ℤ) :=
      (w.intValuation_le_pow_iff_mem (P : 𝓞 L) 1).2 (by simpa using hP_mem)
    have h_not_le2 : ¬w.intValuation (P : 𝓞 L) ≤ WithZero.exp (-2 : ℤ) := fun h2 ↦
      hP_not_sq ((w.intValuation_le_pow_iff_mem (P : 𝓞 L) 2).1 h2)
    have h_ne0 : w.intValuation (P : 𝓞 L) ≠ 0 := by
      rw [← w.valuation_of_algebraMap (K := L)]
      exact (Valuation.ne_zero_iff _).2 (by exact_mod_cast hP_prime.ne_zero)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 h_ne0
    rw [← hm] at h_le1 h_not_le2 ⊢
    change (WithZero.exp (Multiplicative.toAdd m) : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-1) at h_le1
    change ¬(WithZero.exp (Multiplicative.toAdd m) : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-2) at h_not_le2
    rw [WithZero.exp_le_exp] at h_le1 h_not_le2
    have hm_eq : Multiplicative.toAdd m = -1 := by omega
    exact congrArg WithZero.exp hm_eq
  have hd_le_one (ψ : k →ₐ[ℚ] ℂ) : w.intValuation (dO ψ) ≤ 1 := w.intValuation_le_one (dO ψ)
  have h_prod_val : (∏ ψ : k →ₐ[ℚ] ℂ, w.intValuation (dO ψ)) = WithZero.exp (-1 : ℤ) := by
    rw [← map_prod, h_prod_O, hP_val]
  have hd1_le : w.intValuation (dO ψ₁) ≤ WithZero.exp (-1 : ℤ) :=
    (w.intValuation_le_pow_iff_mem (dO ψ₁) 1).2 (by simpa using hd1_mem)
  have h_split : w.intValuation (dO ψ₁) * (∏ ψ ∈ Finset.univ.erase ψ₁, w.intValuation (dO ψ)) =
      WithZero.exp (-1 : ℤ) := by
    rw [Finset.mul_prod_erase Finset.univ (fun ψ ↦ w.intValuation (dO ψ)) (Finset.mem_univ ψ₁),
      h_prod_val]
  have hd1_eq : w.intValuation (dO ψ₁) = WithZero.exp (-1 : ℤ) := by
    apply le_antisymm hd1_le
    calc WithZero.exp (-1 : ℤ)
      _ = w.intValuation (dO ψ₁) * ∏ ψ ∈ Finset.univ.erase ψ₁, w.intValuation (dO ψ) := h_split.symm
      _ ≤ w.intValuation (dO ψ₁) * 1 := by
          gcongr
          exact Finset.prod_le_one fun ψ _ ↦ hd_le_one ψ
      _ = w.intValuation (dO ψ₁) := mul_one _
  have h_rest_eq_one : (∏ ψ ∈ Finset.univ.erase ψ₁, w.intValuation (dO ψ)) = 1 := by
    rw [hd1_eq] at h_split
    exact mul_left_cancel₀ (WithZero.exp_ne_zero (a := (-1 : ℤ))) (by simpa using h_split)
  have hd2_eq_one : w.intValuation (dO ψ₂) = 1 := by
    have hmem2 : ψ₂ ∈ Finset.univ.erase ψ₁ := Finset.mem_erase.2 ⟨hψ_ne.symm, Finset.mem_univ _⟩
    have h_le2 : 1 ≤ w.intValuation (dO ψ₂) := by
      calc (1 : WithZero (Multiplicative ℤ))
        _ = ∏ ψ ∈ Finset.univ.erase ψ₁, w.intValuation (dO ψ) := h_rest_eq_one.symm
        _ = w.intValuation (dO ψ₂) *
              ∏ ψ ∈ (Finset.univ.erase ψ₁).erase ψ₂, w.intValuation (dO ψ) :=
            (Finset.mul_prod_erase (Finset.univ.erase ψ₁) (fun ψ ↦ w.intValuation (dO ψ)) hmem2).symm
        _ ≤ w.intValuation (dO ψ₂) * 1 := by
            gcongr
            exact Finset.prod_le_one fun ψ _ ↦ hd_le_one ψ
        _ = w.intValuation (dO ψ₂) := mul_one _
    exact le_antisymm (hd_le_one ψ₂) h_le2
  have h_val_sq := congrArg (w.valuation L) h_sq
  rw [map_mul, map_pow] at h_val_sq
  have h1L : w.valuation L (toGaloisClosureC k ψ₁.toRingHom (δ : k)) = WithZero.exp (-1 : ℤ) := by
    change w.valuation L (algebraMap (𝓞 L) L (dO ψ₁)) = _
    rw [w.valuation_of_algebraMap, hd1_eq]
  have h2L : w.valuation L (toGaloisClosureC k ψ₂.toRingHom (δ : k)) = 1 := by
    change w.valuation L (algebraMap (𝓞 L) L (dO ψ₂)) = _
    rw [w.valuation_of_algebraMap, hd2_eq_one]
  rw [h1L, h2L, mul_one] at h_val_sq
  have h_rhs_ne : w.valuation L z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at h_val_sq
    exact WithZero.exp_ne_zero h_val_sq
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 h_rhs_ne
  rw [← hm, ← WithZero.coe_pow] at h_val_sq
  have h_m_eq : Multiplicative.ofAdd (-1 : ℤ) = m ^ 2 := WithZero.coe_inj.1 h_val_sq
  have h_int_eq : (-1 : ℤ) = 2 * Multiplicative.toAdd m := by
    have := congrArg Multiplicative.toAdd h_m_eq
    simpa [toAdd_pow, smul_eq_mul] using this
  omega

/-! ## Obstruction 1: No proper CM subfield of `F = k(√−δ)` when `[k : ℚ] ≥ 2` -/

/-- **Obstruction 1 (No proper CM subfield / `A_F` is simple of dimension `[k : ℚ]`):**
Let `k` be a totally real number field, `δ : 𝓞 k` totally positive whose principal ideal `(δ)` has
prime absolute norm `P` unramified in `k` (`¬(P : ℤ) ∣ discr k`). Then for NO proper subfield
`k₀ ⊊ k`, element `δ₀ ∈ k₀`, and `c ∈ k` can `(δ : k) = δ₀ * c ^ 2`.
In particular, `F = k(√−δ)` contains no proper CM subfield `F₀ ⊊ F` (and no imaginary quadratic
subfield when `[k : ℚ] ≥ 2`), so `(F, Φ_F)` is primitive and `A_F` is simple of dimension `[k : ℚ]`. -/
theorem no_proper_cmSubfield_of_primeNorm
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {δ : 𝓞 k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hP_prime : (Ideal.span {δ}).absNorm.Prime)
    (hP_unram : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
    (k₀ : IntermediateField ℚ k) (hk₀ : k₀ ≠ ⊤)
    (δ₀ : k₀) (c : k) :
    (δ : k) ≠ (δ₀ : k) * c ^ 2 := by
  classical
  intro h_eq
  have h_finrank_gt : 1 < Module.finrank k₀ k := by
    by_contra h_le
    have h_pos : 0 < Module.finrank k₀ k := Module.finrank_pos
    have h_one : Module.finrank k₀ k = 1 := by omega
    apply hk₀
    rw [eq_top_iff]
    intro x _
    have h_span : Submodule.span k₀ ({(1 : k)} : Set k) = ⊤ := by
      have h_li : LinearIndependent k₀ (fun _ : Unit ↦ (1 : k)) := by
        rw [linearIndependent_iff']
        intro s g hg i hi
        have hs : s = {()} := Finset.eq_singleton_iff_unique_mem.2
          ⟨by cases i; exact hi, fun j _ ↦ by cases j; rfl⟩
        have h1 : g () • (1 : k) = 0 := by simpa [hs] using hg
        cases i
        exact (smul_eq_zero.1 h1).resolve_right one_ne_zero
      have h_eq_dim : Module.finrank k₀ (Submodule.span k₀ (Set.range (fun _ : Unit ↦ (1 : k)))) =
          Module.finrank k₀ k := by
        rw [finrank_span_eq_card h_li, Fintype.card_unit, h_one]
      simpa using Submodule.eq_top_of_finrank_eq h_eq_dim
    have hx : x ∈ Submodule.span k₀ ({(1 : k)} : Set k) := h_span ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    simp [Algebra.smul_def]
  let emb₀ : k₀ →ₐ[ℚ] ℂ := (IsAlgClosed.lift : k →ₐ[ℚ] ℂ).comp k₀.val
  let : Algebra k₀ ℂ := emb₀.toRingHom.toAlgebra
  have : IsScalarTower ℚ k₀ ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap ℚ ℂ r = emb₀ (algebraMap ℚ k₀ r)
    exact (emb₀.commutes r).symm
  have h_card_k₀ : 1 < Fintype.card (k →ₐ[k₀] ℂ) := by
    rw [AlgHom.card k₀ k ℂ]; exact h_finrank_gt
  obtain ⟨σ₁, σ₂, hσ_ne⟩ := Fintype.exists_pair_of_one_lt_card h_card_k₀
  let ψ₁ : k →ₐ[ℚ] ℂ := σ₁.restrictScalars ℚ
  let ψ₂ : k →ₐ[ℚ] ℂ := σ₂.restrictScalars ℚ
  have hψ_ne : ψ₁ ≠ ψ₂ := fun h ↦ hσ_ne (AlgHom.ext fun x ↦ AlgHom.congr_fun h x)
  let τ₁ := toGaloisClosureC k ψ₁.toRingHom
  let τ₂ := toGaloisClosureC k ψ₂.toRingHom
  have hτ_k₀ : τ₁ (δ₀ : k) = τ₂ (δ₀ : k) := Subtype.ext <| by
    change σ₁ (δ₀ : k) = σ₂ (δ₀ : k)
    exact (σ₁.commutes δ₀).trans (σ₂.commutes δ₀).symm
  have h_sq_L : τ₁ (δ : k) * τ₂ (δ : k) = (τ₁ (δ₀ : k) * τ₁ c * τ₂ c) ^ 2 := by
    have h1 : τ₁ (δ : k) = τ₁ (δ₀ : k) * τ₁ c ^ 2 := by
      simpa [map_mul, map_pow] using congrArg τ₁ h_eq
    have h2 : τ₂ (δ : k) = τ₁ (δ₀ : k) * τ₂ c ^ 2 := by
      rw [hτ_k₀]
      simpa [map_mul, map_pow] using congrArg τ₂ h_eq
    rw [h1, h2]; ring
  exact not_isSquare_mul_conjugates_in_galoisClosureC hδ_pos hP_prime hP_unram hψ_ne
    (τ₁ (δ₀ : k) * τ₁ c * τ₂ c) h_sq_L

/-! ## Obstruction 1b: Cyclotomic `ℚ(i)` does not induce `Φ_s` -/

/-- **Obstruction 1b (No 1-dim `CMLattice` resolution over `ℚ(i) ⊂ E_s`):**
Suppose `E` is a CM field with CM type `Φ`, `i_E : E` satisfies `i_E ^ 2 = -1`, and there is an
automorphism `τ : E ≃ₐ[ℚ] E` preserving `Φ` and inverting `i_E` (`τ i_E = -i_E`, as complex
conjugation on `ℚ(ζ_{q₁})` inside `Gal(E_s / F)` does when `Φ_s` is induced from `Φ_F`).
Then `Φ` takes BOTH `+I` and `-I` on `i_E`, so `Φ` is not induced from any CM type of `ℚ(i)`. -/
theorem inducedCMType_takes_both_signs_on_fourthRoot
    {E : Type} [Field E] [CMType E] {i_E : E} (hi_sq : i_E ^ 2 = -1)
    (τ : E ≃ₐ[ℚ] E) (hτ_inv : τ i_E = -i_E)
    (hτ_cm : ∀ v : InfinitePlace E, ∃ w : InfinitePlace E, ∀ x : E, Φ v (τ x) = Φ w x) :
    (∃ v₁ : InfinitePlace E, Φ v₁ i_E = Complex.I) ∧
    (∃ v₂ : InfinitePlace E, Φ v₂ i_E = -Complex.I) := by
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace E) := inferInstance
  obtain ⟨w₀, hw₀⟩ := hτ_cm v₀
  have h_sq_v₀ : Φ v₀ i_E ^ 2 = -1 := by
    rw [← map_pow, hi_sq, map_neg, map_one]
  have h_cases : Φ v₀ i_E = Complex.I ∨ Φ v₀ i_E = -Complex.I := by
    have h0 : (Φ v₀ i_E - Complex.I) * (Φ v₀ i_E + Complex.I) = 0 := by
      linear_combination h_sq_v₀ - Complex.I_sq
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have h_opp : Φ w₀ i_E = -Φ v₀ i_E := by
    rw [← hw₀ i_E, hτ_inv, map_neg]
  rcases h_cases with hI | hnI
  · exact ⟨⟨v₀, hI⟩, ⟨w₀, by rw [h_opp, hI]⟩⟩
  · exact ⟨⟨w₀, by rw [h_opp, hnI, neg_neg]⟩, ⟨v₀, hnI⟩⟩

/-! ## Obstruction 2: Unsatisfiability of single-CM-type `PreservesCMType` / `HasJetConjugateTranslates` -/

/-- Any isometric ring automorphism of `ℂ` is either the identity or complex conjugation. -/
lemma isometry_ringEquiv_complex_eq_id_or_star (τ : ℂ ≃+* ℂ) (hτ : ∀ z : ℂ, ‖τ z‖ = ‖z‖) :
    τ = RingEquiv.refl ℂ ∨ τ = starRingAut := by
  have h_cont : Continuous τ := (AddMonoidHomClass.isometry_of_norm τ hτ).continuous
  have h_real (x : ℝ) : τ (x : ℂ) = (x : ℂ) :=
    isClosed_property Rat.denseRange_cast
      (isClosed_eq (h_cont.comp Complex.continuous_ofReal) Complex.continuous_ofReal)
      (fun r ↦ by simp) x
  have hI_sq : (τ Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hI_cases : τ Complex.I = Complex.I ∨ τ Complex.I = -Complex.I := by
    have h0 : (τ Complex.I - Complex.I) * (τ Complex.I + Complex.I) = 0 := by
      linear_combination hI_sq - Complex.I_sq
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  rcases hI_cases with hI | hnI
  · left
    ext z
    calc τ z = τ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im]
      _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by rw [map_add, map_mul, h_real, h_real, hI]
      _ = z := Complex.re_add_im z
  · right
    ext z
    calc τ z = τ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im]
      _ = (z.re : ℂ) + (z.im : ℂ) * (-Complex.I) := by rw [map_add, map_mul, h_real, h_real, hnI]
      _ = starRingEnd ℂ ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
          simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      _ = starRingAut z := by rw [Complex.re_add_im]; rfl

/-- **Obstruction 2 (Unsatisfiability of `HasJetConjugateTranslates` on `origin/erh-host` when
`[k : ℚ] ≥ 2`):**
For EVERY totally real number field `k` with `2 ≤ [k : ℚ]` and EVERY totally positive `δ : 𝓞 k`
whose principal ideal `(δ)` has prime norm `P` unramified in `k`, there exists `σ : ℂ ≃+* ℂ` such
that **NO** norm-preserving `σ₁ : ℂ ≃+* ℂ` (`∀ z, ‖σ z‖ = ‖σ₁ z‖`) maps every upper-half-plane root
`I * √(ψ δ).re` into the upper half-plane `{z : ℂ | 0 < z.im}` (refuting `origin/erh-host`'s
single-CM-type `New.Parameters.HasJetConjugateTranslates`). -/
theorem not_exists_preservesCMType_of_intrinsic_host
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hk : 2 ≤ Module.finrank ℚ k)
    {δ : 𝓞 k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hP_prime : (Ideal.span {δ}).absNorm.Prime)
    (hP_unram : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k) :
    ∃ σ : ℂ ≃+* ℂ, ¬∃ σ₁ : ℂ ≃+* ℂ,
      (∀ z : ℂ, ‖σ z‖ = ‖σ₁ z‖) ∧
      ∀ ψ : k →+* ℂ, 0 < (σ₁ (Complex.I * √(ψ (δ : k)).re)).im := by
  classical
  have h_card : 1 < Fintype.card (k →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card ℚ k ℂ]; omega
  obtain ⟨ψ₁, ψ₂, hψ_ne⟩ := Fintype.exists_pair_of_one_lt_card h_card
  let L : IntermediateField ℚ ℂ := galoisClosureC k
  let τ₁ : k →ₐ[ℚ] L := toGaloisClosureC k ψ₁.toRingHom
  let τ₂ : k →ₐ[ℚ] L := toGaloisClosureC k ψ₂.toRingHom
  have hL_real (z : L) : (z : ℂ).im = 0 := by
    have h_conj : starRingEnd ℂ (z : ℂ) = (z : ℂ) :=
      RingHom.congr_fun
        (NumberField.ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal L.val.toRingHom))
        z
    have him := congrArg Complex.im h_conj
    simp only [Complex.conj_im] at him
    linarith
  have hψ_real (ψ : k →ₐ[ℚ] ℂ) : ψ (δ : k) = ((ψ (δ : k)).re : ℂ) :=
    Complex.ext rfl (hL_real (toGaloisClosureC k ψ.toRingHom (δ : k)))
  have hpos₁ : 0 < (ψ₁ (δ : k)).re := hδ_pos ψ₁.toRingHom
  have hpos₂ : 0 < (ψ₂ (δ : k)).re := hδ_pos ψ₂.toRingHom
  let r₁ : ℂ := Complex.I * √(ψ₁ (δ : k)).re
  let r₂ : ℂ := Complex.I * √(ψ₂ (δ : k)).re
  have hr₁_sq : r₁ ^ 2 = -ψ₁ (δ : k) := by
    rw [hψ_real ψ₁]
    simp only [r₁, mul_pow, Complex.I_sq, neg_one_mul]
    norm_cast
    rw [Real.sq_sqrt hpos₁.le]
  have hr₂_sq : r₂ ^ 2 = -ψ₂ (δ : k) := by
    rw [hψ_real ψ₂]
    simp only [r₂, mul_pow, Complex.I_sq, neg_one_mul]
    norm_cast
    rw [Real.sq_sqrt hpos₂.le]
  have hr₁_im : 0 < r₁.im := by simp [r₁, Real.sqrt_pos.2 hpos₁]
  have hr₂_im : 0 < r₂.im := by simp [r₂, Real.sqrt_pos.2 hpos₂]
  have h_not_sq_prod : ∀ z : L, τ₁ (δ : k) * τ₂ (δ : k) ≠ z ^ 2 :=
    not_isSquare_mul_conjugates_in_galoisClosureC hδ_pos hP_prime hP_unram hψ_ne
  let L₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((L : Set ℂ) ∪ {r₂})
  have hL_le_L₁ : L ≤ L₁ := fun x hx ↦ IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have hr₂_mem : r₂ ∈ L₁ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hL₁_eq : ∀ z ∈ L₁, ∃ a b : L, z = (a : ℂ) + (b : ℂ) * r₂ := by
    let S : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ a b : L, z = (a : ℂ) + (b : ℂ) * r₂}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ - b₁ * b₂ * τ₂ (δ : k), a₁ * b₂ + b₁ * a₂, ?_⟩
          have hτ₂ : (τ₂ (δ : k) : ℂ) = ψ₂ (δ : k) := rfl
          push_cast; rw [hτ₂]
          linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hr₂_sq
        one_mem' := ⟨1, 0, by simp⟩
        algebraMap_mem' := fun q ↦ ⟨algebraMap ℚ L q, 0, by simp⟩
        inv_mem' := by
          rintro z ⟨a, b, rfl⟩
          by_cases h0 : (a : ℂ) + (b : ℂ) * r₂ = 0
          · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
          · let denom : L := a ^ 2 + b ^ 2 * τ₂ (δ : k)
            have hdenom_coe : (denom : ℂ) = ((a : ℂ) + (b : ℂ) * r₂) * ((a : ℂ) - (b : ℂ) * r₂) := by
              have hτ₂ : (τ₂ (δ : k) : ℂ) = ψ₂ (δ : k) := rfl
              simp only [denom]; push_cast; rw [hτ₂]
              linear_combination (b : ℂ) ^ 2 * hr₂_sq
            have h_conj_ne : (a : ℂ) - (b : ℂ) * r₂ ≠ 0 := by
              intro hc
              have him := congrArg Complex.im hc
              simp only [Complex.sub_im, Complex.mul_im, hL_real a, hL_real b, zero_mul, add_zero,
                zero_sub, Complex.zero_im, neg_eq_zero, mul_eq_zero] at him
              rcases him with hb0 | hr0
              · have hb_zero : (b : ℂ) = 0 := Complex.ext hb0 (hL_real b)
                have ha_zero : (a : ℂ) = 0 := by simpa [hb_zero] using hc
                exact h0 (by simp [ha_zero, hb_zero])
              · exact hr₂_im.ne' hr0
            have hdenom_ne : (denom : ℂ) ≠ 0 := hdenom_coe ▸ mul_ne_zero h0 h_conj_ne
            refine ⟨a / denom, -b / denom, ?_⟩
            push_cast
            field_simp [h0, hdenom_ne]
            linear_combination hdenom_coe }
    have hle : L₁ ≤ S := IntermediateField.adjoin_le_iff.2 fun z hz ↦ by
      rcases hz with hL | rfl
      · exact ⟨⟨z, hL⟩, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    exact fun z hz ↦ hle hz
  have hr₁_notMem : r₁ ∉ L₁ := by
    intro hmem
    obtain ⟨a, b, hab⟩ := hL₁_eq r₁ hmem
    have hre := congrArg Complex.re hab
    have hr₁_re : r₁.re = 0 := by simp [r₁]
    have hr₂_re : r₂.re = 0 := by simp [r₂]
    simp only [Complex.add_re, Complex.mul_re, hr₁_re, hr₂_re, mul_zero, hL_real b] at hre
    have ha_re : (a : ℂ).re = 0 := by linarith
    have ha0 : (a : ℂ) = 0 := Complex.ext ha_re (hL_real a)
    have hr₁_eq : r₁ = (b : ℂ) * r₂ := by simpa [ha0] using hab
    have hsq := congrArg (· ^ 2) hr₁_eq
    rw [hr₁_sq, mul_pow, hr₂_sq] at hsq
    have h_eq_L : τ₁ (δ : k) = b ^ 2 * τ₂ (δ : k) := Subtype.ext <| by
      change ψ₁ (δ : k) = (b : ℂ) ^ 2 * ψ₂ (δ : k)
      linear_combination -hsq
    exact h_not_sq_prod (b * τ₂ (δ : k)) (by rw [h_eq_L]; ring)
  have : Countable L := by
    let b := Module.finBasis ℚ L
    exact b.equivFun.toEquiv.countable_iff.2 inferInstance
  have : Countable L₁ := by
    have hsurj : Function.Surjective (fun p : L × L ↦
        (⟨(p.1 : ℂ) + (p.2 : ℂ) * r₂,
          L₁.add_mem (hL_le_L₁ p.1.2) (L₁.mul_mem (hL_le_L₁ p.2.2) hr₂_mem)⟩ : L₁)) := fun z ↦ by
      obtain ⟨a, b, hab⟩ := hL₁_eq z.1 z.2
      exact ⟨(a, b), Subtype.ext hab.symm⟩
    exact hsurj.countable
  let d₁ : L₁ := ⟨ψ₁ (δ : k), hL_le_L₁ (mem_galoisClosureC k ψ₁.toRingHom (δ : k))⟩
  let L₂ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ((L₁ : Set ℂ) ∪ {r₁})
  have hL₁_le_L₂ : L₁ ≤ L₂ := fun x hx ↦ IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have hr₁_mem_L₂ : r₁ ∈ L₂ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hL₂_eq : ∀ z ∈ L₂, ∃ a b : L₁, z = (a : ℂ) + (b : ℂ) * r₁ := by
    let S₂ : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ a b : L₁, z = (a : ℂ) + (b : ℂ) * r₁}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ - b₁ * b₂ * d₁, a₁ * b₂ + b₁ * a₂, ?_⟩
          have hd₁ : (d₁ : ℂ) = ψ₁ (δ : k) := rfl
          push_cast; rw [hd₁]
          linear_combination (b₁ : ℂ) * (b₂ : ℂ) * hr₁_sq
        one_mem' := ⟨1, 0, by simp⟩
        algebraMap_mem' := fun q ↦ ⟨algebraMap ℚ L₁ q, 0, by simp⟩
        inv_mem' := by
          rintro z ⟨a, b, rfl⟩
          by_cases h0 : (a : ℂ) + (b : ℂ) * r₁ = 0
          · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
          · let denom : L₁ := a ^ 2 + b ^ 2 * d₁
            have hdenom_coe : (denom : ℂ) = ((a : ℂ) + (b : ℂ) * r₁) * ((a : ℂ) - (b : ℂ) * r₁) := by
              have hd₁ : (d₁ : ℂ) = ψ₁ (δ : k) := rfl
              simp only [denom]; push_cast; rw [hd₁]
              linear_combination (b : ℂ) ^ 2 * hr₁_sq
            have h_conj_ne : (a : ℂ) - (b : ℂ) * r₁ ≠ 0 := by
              intro hc
              by_cases hb : (b : ℂ) = 0
              · exact h0 (by simpa [hb] using hc)
              · apply hr₁_notMem
                have hr₁_eq : r₁ = (a : ℂ) / (b : ℂ) := by
                  rw [eq_div_iff hb]; linear_combination -hc
                rw [hr₁_eq]
                exact L₁.div_mem a.2 b.2
            have hdenom_ne : (denom : ℂ) ≠ 0 := hdenom_coe ▸ mul_ne_zero h0 h_conj_ne
            refine ⟨a / denom, -b / denom, ?_⟩
            push_cast
            field_simp [h0, hdenom_ne]
            linear_combination hdenom_coe }
    have hle : L₂ ≤ S₂ := IntermediateField.adjoin_le_iff.2 fun z hz ↦ by
      rcases hz with h1 | rfl
      · exact ⟨⟨z, h1⟩, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    exact fun z hz ↦ hle hz
  have hL₂_uniq {a₁ b₁ a₂ b₂ : L₁} (h : (a₁ : ℂ) + (b₁ : ℂ) * r₁ = (a₂ : ℂ) + (b₂ : ℂ) * r₁) :
      a₁ = a₂ ∧ b₁ = b₂ := by
    by_cases hb : b₁ = b₂
    · subst hb
      exact ⟨Subtype.ext (by linear_combination h), rfl⟩
    · exfalso
      apply hr₁_notMem
      have hb_ne : (b₁ : ℂ) - (b₂ : ℂ) ≠ 0 := sub_ne_zero.2 (Subtype.coe_injective.ne hb)
      have hr₁_eq : r₁ = ((a₂ : ℂ) - (a₁ : ℂ)) / ((b₁ : ℂ) - (b₂ : ℂ)) := by
        rw [eq_div_iff hb_ne]; linear_combination h
      rw [hr₁_eq]
      exact L₁.div_mem (L₁.sub_mem a₂.2 a₁.2) (L₁.sub_mem b₁.2 b₂.2)
  have : Countable L₂ := by
    have hsurj : Function.Surjective (fun p : L₁ × L₁ ↦
        (⟨(p.1 : ℂ) + (p.2 : ℂ) * r₁,
          L₂.add_mem (hL₁_le_L₂ p.1.2) (L₂.mul_mem (hL₁_le_L₂ p.2.2) hr₁_mem_L₂)⟩ : L₂)) := fun z ↦ by
      obtain ⟨a, b, hab⟩ := hL₂_eq z.1 z.2
      exact ⟨(a, b), Subtype.ext hab.symm⟩
    exact hsurj.countable
  choose cA cB hcAB using fun z : L₂ ↦ hL₂_eq z.1 z.2
  have hcAB_eq (a b : L₁) (z : L₂) (hz : (z : ℂ) = (a : ℂ) + (b : ℂ) * r₁) :
      cA z = a ∧ cB z = b :=
    hL₂_uniq ((hcAB z).symm.trans hz)
  let g_hom : L₂ →+* ℂ :=
    { toFun := fun z ↦ (cA z : ℂ) - (cB z : ℂ) * r₁
      map_one' := by
        obtain ⟨h1, h2⟩ := hcAB_eq 1 0 1 (by simp)
        simp [h1, h2]
      map_mul' := fun x y ↦ by
        have hd₁ : (d₁ : ℂ) = ψ₁ (δ : k) := rfl
        obtain ⟨hA, hB⟩ := hcAB_eq (cA x * cA y - cB x * cB y * d₁) (cA x * cB y + cB x * cA y)
          (x * y) (by
            change (x : ℂ) * (y : ℂ) = _
            rw [hcAB x, hcAB y]; push_cast; rw [hd₁]
            linear_combination (cB x : ℂ) * (cB y : ℂ) * hr₁_sq)
        rw [hA, hB]; push_cast; rw [hd₁]
        linear_combination -(cB x : ℂ) * (cB y : ℂ) * hr₁_sq
      map_zero' := by
        obtain ⟨h1, h2⟩ := hcAB_eq 0 0 0 (by simp)
        simp [h1, h2]
      map_add' := fun x y ↦ by
        obtain ⟨hA, hB⟩ := hcAB_eq (cA x + cA y) (cB x + cB y) (x + y) (by
          change (x : ℂ) + (y : ℂ) = _
          rw [hcAB x, hcAB y]; push_cast; ring)
        rw [hA, hB]; push_cast; ring }
  obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend (L := ℂ) rfl L₂.val.toRingHom g_hom
    L₂.val.injective g_hom.injective
  have hσ_r₁ : σ r₁ = -r₁ := by
    have h := hσ ⟨r₁, hr₁_mem_L₂⟩
    obtain ⟨hA, hB⟩ := hcAB_eq 0 1 ⟨r₁, hr₁_mem_L₂⟩ (by simp)
    simpa [g_hom, hA, hB] using h
  have hσ_r₂ : σ r₂ = r₂ := by
    have h := hσ ⟨r₂, hL₁_le_L₂ hr₂_mem⟩
    obtain ⟨hA, hB⟩ := hcAB_eq ⟨r₂, hr₂_mem⟩ 0 ⟨r₂, hL₁_le_L₂ hr₂_mem⟩ (by simp)
    simpa [g_hom, hA, hB] using h
  refine ⟨σ, ?_⟩
  rintro ⟨σ₁, h_norm, h_pos⟩
  let τ : ℂ ≃+* ℂ := σ.symm.trans σ₁
  have hτ_norm (z : ℂ) : ‖τ z‖ = ‖z‖ := by
    have h := h_norm (σ.symm z)
    simpa [τ] using h.symm
  rcases isometry_ringEquiv_complex_eq_id_or_star τ hτ_norm with h_id | h_star
  · have hσ₁_eq (z : ℂ) : σ₁ z = σ z := by
      have := congrArg (fun e : ℂ ≃+* ℂ ↦ e (σ z)) h_id
      simpa [τ] using this
    have h1 : 0 < (σ₁ r₁).im := h_pos ψ₁.toRingHom
    rw [hσ₁_eq, hσ_r₁, Complex.neg_im] at h1
    linarith
  · have hσ₁_eq (z : ℂ) : σ₁ z = star (σ z) := by
      have := congrArg (fun e : ℂ ≃+* ℂ ↦ e (σ z)) h_star
      simpa [τ, starRingAut_apply] using this
    have h2 : 0 < (σ₁ r₂).im := h_pos ψ₂.toRingHom
    rw [hσ₁_eq, hσ_r₂, Complex.star_def, Complex.conj_im] at h2
    linarith

/-! ## Obstruction 3: No single scalar `jetScale` under transcendental period ratio (Theorem S (S4)) -/

/-- The subfield `ℚ̄ ⊂ ℂ` of all algebraic numbers over `ℚ`. -/
private def algSubfieldC : IntermediateField ℚ ℂ where
  carrier := {z : ℂ | IsAlgebraic ℚ z}
  add_mem' := fun {a b} ha hb ↦
    (isAlgebraic_iff_isIntegral.1 ha |>.add (isAlgebraic_iff_isIntegral.1 hb)).isAlgebraic
  zero_mem' := isAlgebraic_zero
  mul_mem' := fun {a b} ha hb ↦
    (isAlgebraic_iff_isIntegral.1 ha |>.mul (isAlgebraic_iff_isIntegral.1 hb)).isAlgebraic
  one_mem' := isAlgebraic_one
  algebraMap_mem' := fun r ↦ isAlgebraic_algebraMap r
  inv_mem' := fun {a} ha ↦ by
    by_cases h0 : a = 0
    · rw [h0, inv_zero]; exact isAlgebraic_zero
    · let p : Polynomial ℚ := minpoly ℚ a
      have hp_int : IsIntegral ℚ a := isAlgebraic_iff_isIntegral.1 ha
      have hp_irr : Irreducible p := minpoly.irreducible hp_int
      have hp_c0 : p.coeff 0 ≠ 0 := by
        intro hc0
        obtain ⟨q₀, hq₀⟩ : Polynomial.X ∣ p := Polynomial.X_dvd_iff.2 hc0
        have hq₀_unit : IsUnit q₀ :=
          (hp_irr.isUnit_or_isUnit hq₀).resolve_left Polynomial.prime_X.not_isUnit
        have h_eval := congrArg (Polynomial.aeval a) hq₀
        rw [minpoly.aeval, map_mul, Polynomial.aeval_X] at h_eval
        have hu_ne : Polynomial.aeval a q₀ ≠ 0 := (hq₀_unit.map (Polynomial.aeval a)).ne_zero
        exact hu_ne ((mul_eq_zero.1 h_eval.symm).resolve_left h0)
      let d : ℕ := p.natDegree
      let q : Polynomial ℚ := ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff (d - i)) * Polynomial.X ^ i
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hcd : q.coeff d = p.coeff 0 := by
          change (Polynomial.lcoeff ℚ d) q = p.coeff 0
          simp only [q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          rw [Finset.sum_eq_single d (fun i _ hi ↦ ite_eq_right_iff.2 (fun h ↦ (hi h.symm).elim))
            (fun h ↦ (h (Finset.mem_range.2 (Nat.lt_succ_self d))).elim)]
          simp
        rw [hq0, Polynomial.coeff_zero] at hcd
        exact hp_c0 hcd.symm
      refine ⟨q, hq_ne, ?_⟩
      have h_ev : Polynomial.aeval a⁻¹ q * a ^ d = 0 := by
        have h_term (i : ℕ) (hi : i ∈ Finset.range (d + 1)) :
            (algebraMap ℚ ℂ (p.coeff (d - i)) * a⁻¹ ^ i) * a ^ d =
              algebraMap ℚ ℂ (p.coeff (d - i)) * a ^ (d - i) := by
          have hle : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [mul_assoc, inv_pow, ← pow_sub_mul_pow a hle]
          field_simp [pow_ne_zero i h0]
        calc Polynomial.aeval a⁻¹ q * a ^ d
          _ = ∑ i ∈ Finset.range (d + 1), (algebraMap ℚ ℂ (p.coeff (d - i)) * a⁻¹ ^ i) * a ^ d := by
              simp only [q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
                Finset.sum_mul]
          _ = ∑ i ∈ Finset.range (d + 1), algebraMap ℚ ℂ (p.coeff (d - i)) * a ^ (d - i) :=
              Finset.sum_congr rfl h_term
          _ = ∑ i ∈ Finset.range (d + 1), algebraMap ℚ ℂ (p.coeff i) * a ^ i :=
              Finset.sum_range_reflect (fun i ↦ algebraMap ℚ ℂ (p.coeff i) * a ^ i) (d + 1)
          _ = Polynomial.aeval a p := by
              rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          _ = 0 := minpoly.aeval ℚ a
      exact (mul_eq_zero.1 h_ev).resolve_right (pow_ne_zero d h0)

/-- **Obstruction 3 (Theorem S (S4), `E-10163`, `erh-30` R1):**
Let `s : Φ → ℂˣ` be per-place scales with two places `τ₁, τ₂ : Φ` whose ratio
`ξ := (s τ₂ : ℂ) / (s τ₁ : ℂ)` is transcendental over `ℚ`. Let `u_α, u_β : ℂ` be two unscaled
coefficients of equal total degree `d` whose per-place rescaled values `c_α, c_β` are nonzero and
algebraic over `ℚ`, with `u_α / u_β = (c_α / c_β) * ξ`. Then:
1. For NO single scalar `a₀ : ℂˣ` are both `a₀ ^ d * u_α` and `a₀ ^ d * u_β` algebraic over `ℚ`;
2. There exists `σ : ℂ ≃+* ℂ` fixing every algebraic number (`∀ z, IsAlgebraic ℚ z → σ z = z`) with
   `σ ξ = ξ + 1`, for which NO single-scalar conjugation `(a₀, t') : ℂˣ × ℂˣ` with nonzero algebraic
   target coefficients `(c'_α, c'_β)` (`u'_α / u'_β = (c'_α / c'_β) * ξ`) satisfies both
   `σ (a₀ ^ d * u_α) = t' ^ d * u'_α` and `σ (a₀ ^ d * u_β) = t' ^ d * u'_β`. -/
theorem not_exists_single_jetScale_of_transcendental_ratio
    {Φ : Type*} (s : Φ → ℂˣ) {τ₁ τ₂ : Φ}
    (h_trans : Transcendental ℚ ((s τ₂ : ℂ) / (s τ₁ : ℂ)))
    {d : ℕ} {u_α u_β c_α c_β : ℂ}
    (hc_α_ne : c_α ≠ 0) (hc_β_ne : c_β ≠ 0)
    (hc_α_alg : IsAlgebraic ℚ c_α) (hc_β_alg : IsAlgebraic ℚ c_β)
    (h_ratio : u_α / u_β = (c_α / c_β) * ((s τ₂ : ℂ) / (s τ₁ : ℂ))) :
    (∀ a₀ : ℂˣ, ¬(IsAlgebraic ℚ ((a₀ : ℂ) ^ d * u_α) ∧ IsAlgebraic ℚ ((a₀ : ℂ) ^ d * u_β))) ∧
    ∃ σ : ℂ ≃+* ℂ, (∀ z : ℂ, IsAlgebraic ℚ z → σ z = z) ∧
      σ ((s τ₂ : ℂ) / (s τ₁ : ℂ)) = (s τ₂ : ℂ) / (s τ₁ : ℂ) + 1 ∧
      ∀ (a₀ t' : ℂˣ) (u'_α u'_β c'_α c'_β : ℂ),
        c'_α ≠ 0 → c'_β ≠ 0 → IsAlgebraic ℚ c'_α → IsAlgebraic ℚ c'_β →
        u'_α / u'_β = (c'_α / c'_β) * ((s τ₂ : ℂ) / (s τ₁ : ℂ)) →
        ¬(σ ((a₀ : ℂ) ^ d * u_α) = (t' : ℂ) ^ d * u'_α ∧
          σ ((a₀ : ℂ) ^ d * u_β) = (t' : ℂ) ^ d * u'_β) := by
  classical
  set ξ : ℂ := (s τ₂ : ℂ) / (s τ₁ : ℂ)
  let Qbar : IntermediateField ℚ ℂ := algSubfieldC
  have hQbar_mem {z : ℂ} : z ∈ Qbar ↔ IsAlgebraic ℚ z := Iff.rfl
  have h_part1 : ∀ a₀ : ℂˣ, ¬(IsAlgebraic ℚ ((a₀ : ℂ) ^ d * u_α) ∧ IsAlgebraic ℚ ((a₀ : ℂ) ^ d * u_β)) := by
    rintro a₀ ⟨h1, h2⟩
    have h_quot : u_α / u_β ∈ Qbar := by
      have heq : ((a₀ : ℂ) ^ d * u_α) / ((a₀ : ℂ) ^ d * u_β) = u_α / u_β :=
        mul_div_mul_left u_α u_β (pow_ne_zero d a₀.ne_zero)
      rw [← heq]
      exact Qbar.div_mem h1 h2
    have h_alg_ξ : ξ ∈ Qbar := by
      have heq : ξ = (c_β / c_α) * (u_α / u_β) := by
        rw [h_ratio]; field_simp [hc_α_ne, hc_β_ne]
      rw [heq]
      exact Qbar.mul_mem (Qbar.div_mem hc_β_alg hc_α_alg) h_quot
    exact h_trans h_alg_ξ
  have : Countable Qbar := by
    have h_cnt : ((Qbar : Set ℂ)).Countable := by
      have h_sub : (Qbar : Set ℂ) ⊆
          ⋃ p : {p : Polynomial ℚ // p ≠ 0}, {z : ℂ | Polynomial.aeval z p.1 = 0} := by
        intro z hz
        obtain ⟨p, hp_ne, hp_root⟩ := hQbar_mem.1 hz
        exact Set.mem_iUnion.2 ⟨⟨p, hp_ne⟩, hp_root⟩
      refine (Set.countable_iUnion fun p : {p : Polynomial ℚ // p ≠ 0} ↦ ?_).mono h_sub
      have h_map_ne : p.1.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero p.2
      refine ((p.1.map (algebraMap ℚ ℂ)).roots.toFinset.finite_toSet.countable).mono fun z hz ↦ ?_
      change Polynomial.aeval z p.1 = 0 at hz
      rw [Polynomial.aeval_def, ← Polynomial.eval_map] at hz
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots h_map_ne).2 hz)
    exact Set.countable_coe_iff.2 h_cnt
  have h_Qbar_alg : Algebra.IsAlgebraic ℚ Qbar :=
    ⟨fun x ↦ by
      obtain ⟨p, hp_ne, hp_root⟩ := x.2
      refine ⟨p, hp_ne, ?_⟩
      apply Subtype.ext
      have h_val : ((Polynomial.aeval x p : Qbar) : ℂ) = Polynomial.aeval (x : ℂ) p :=
        (Polynomial.aeval_algHom_apply Qbar.val x p).symm
      rw [h_val]
      exact hp_root⟩
  have h_trans_Qbar (z : ℂ) (hz : Transcendental ℚ z) :
      Function.Injective (Polynomial.eval₂RingHom (algebraMap Qbar ℂ) z) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    have h_alg_Qbar : IsAlgebraic Qbar z := ⟨p, hp_ne, by simpa [Polynomial.aeval_def] using hp⟩
    have h_alg_rat : IsAlgebraic ℚ z :=
      haveI := h_Qbar_alg
      h_alg_Qbar.restrictScalars (R := ℚ) (S := Qbar) (A := ℂ)
    exact hz h_alg_rat
  have h_trans_add : Transcendental ℚ (ξ + 1) := fun h_alg ↦
    h_trans (hQbar_mem.1 (by simpa using Qbar.sub_mem (hQbar_mem.2 h_alg) Qbar.one_mem))
  let f_hom : Polynomial Qbar →+* ℂ := Polynomial.eval₂RingHom (algebraMap Qbar ℂ) ξ
  let g_hom : Polynomial Qbar →+* ℂ := Polynomial.eval₂RingHom (algebraMap Qbar ℂ) (ξ + 1)
  obtain ⟨σ, hσ⟩ := New.exists_ringEquiv_extend (L := ℂ) rfl f_hom g_hom
    (h_trans_Qbar ξ h_trans) (h_trans_Qbar (ξ + 1) h_trans_add)
  have hσ_alg (z : ℂ) (hz : IsAlgebraic ℚ z) : σ z = z := by
    have h := hσ (Polynomial.C ⟨z, hz⟩)
    simpa [f_hom, g_hom] using h
  have hσ_ξ : σ ξ = ξ + 1 := by
    have h := hσ Polynomial.X
    simpa [f_hom, g_hom] using h
  refine ⟨h_part1, σ, hσ_alg, hσ_ξ, fun a₀ t' u'_α u'_β c'_α c'_β _ _ hc'_α_alg
      hc'_β_alg h_ratio' h_both ↦ ?_⟩
  obtain ⟨hα, hβ⟩ := h_both
  have h_div : σ (u_α / u_β) = u'_α / u'_β := by
    have ha0 : σ ((a₀ : ℂ) ^ d) ≠ 0 := (map_ne_zero_iff σ σ.injective).2 (pow_ne_zero d a₀.ne_zero)
    have ht0 : (t' : ℂ) ^ d ≠ 0 := pow_ne_zero d t'.ne_zero
    have h1 : σ ((a₀ : ℂ) ^ d * u_α) / σ ((a₀ : ℂ) ^ d * u_β) =
        ((t' : ℂ) ^ d * u'_α) / ((t' : ℂ) ^ d * u'_β) := by rw [hα, hβ]
    rw [map_mul, map_mul, mul_div_mul_left _ _ ha0, mul_div_mul_left _ _ ht0, ← map_div₀] at h1
    exact h1
  rw [h_ratio, h_ratio', map_mul, map_div₀, hσ_alg c_α hc_α_alg, hσ_alg c_β hc_β_alg, hσ_ξ] at h_div
  have h_diff_ne : c'_α / c'_β - c_α / c_β ≠ 0 := by
    intro h0
    have heq : c'_α / c'_β = c_α / c_β := sub_eq_zero.1 h0
    rw [heq] at h_div
    have : c_α / c_β = 0 := by linear_combination h_div
    exact div_ne_zero hc_α_ne hc_β_ne this
  have hξ_eq : ξ = (c_α / c_β) / (c'_α / c'_β - c_α / c_β) := by
    rw [eq_div_iff h_diff_ne]
    linear_combination -h_div
  have hξ_mem : ξ ∈ Qbar := by
    rw [hξ_eq]
    exact Qbar.div_mem (Qbar.div_mem hc_α_alg hc_β_alg)
      (Qbar.sub_mem (Qbar.div_mem hc'_α_alg hc'_β_alg) (Qbar.div_mem hc_α_alg hc_β_alg))
  exact h_trans hξ_mem

/-! ## Replacement algebra: Steinitz direct-sum isomorphism `I^{⊕ h} ≃ I_F^{⊕ (d h)}` (`E-19556`) -/

private lemma steinitz_ideal_coprime {R : Type*} [CommRing R] {I J : Ideal R}
    (h_cop : I ⊔ J = ⊤) :
    Nonempty ((I × J) ≃ₗ[R] (R × (I * J : Ideal R))) := by
  have h1 : (1 : R) ∈ I ⊔ J := h_cop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  refine ⟨{
    toFun := fun p ↦ (p.1.1 + p.2.1,
      ⟨b * p.1.1 - a * p.2.1, sub_mem (mul_comm b p.1.1 ▸ Ideal.mul_mem_mul p.1.2 hb)
        (Ideal.mul_mem_mul ha p.2.2)⟩)
    map_add' := fun p q ↦ Prod.ext (by simp; ring) (Subtype.ext (by simp; ring))
    map_smul' := fun r p ↦ Prod.ext (by simp [smul_eq_mul]; ring)
      (Subtype.ext (by simp [smul_eq_mul]; ring))
    invFun := fun q ↦ (⟨q.1 * a + q.2.1, add_mem (Ideal.mul_mem_left _ q.1 ha) (Ideal.mul_le_left q.2.2)⟩,
      ⟨q.1 * b - q.2.1, sub_mem (Ideal.mul_mem_left _ q.1 hb) (Ideal.mul_le_right q.2.2)⟩)
    left_inv := fun p ↦ Prod.ext
      (Subtype.ext (by linear_combination p.1.1 * hab))
      (Subtype.ext (by linear_combination p.2.1 * hab))
    right_inv := fun q ↦ Prod.ext
      (by linear_combination q.1 * hab)
      (Subtype.ext (by linear_combination q.2.1 * hab)) }⟩

private lemma mem_spanSingleton_mul_iff {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {c : K} (hc : c ≠ 0) (I : FractionalIdeal (nonZeroDivisors R) K) (y : K) :
    y ∈ FractionalIdeal.spanSingleton (nonZeroDivisors R) c * I ↔ c⁻¹ * y ∈ I := by
  constructor
  · intro hy
    have h_inv : c⁻¹ * y ∈ FractionalIdeal.spanSingleton (nonZeroDivisors R) c⁻¹ *
        (FractionalIdeal.spanSingleton (nonZeroDivisors R) c * I) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ c⁻¹) hy
    rw [← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (nonZeroDivisors R)),
      inv_mul_cancel₀ hc, map_one, one_mul] at h_inv
    exact h_inv
  · intro hy
    have h_mul : c * (c⁻¹ * y) ∈ FractionalIdeal.spanSingleton (nonZeroDivisors R) c * I :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ c) hy
    rwa [mul_inv_cancel_left₀ hc] at h_mul

private lemma fractionalIdeal_mul_equiv {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (c : K) (hc : c ≠ 0) (I : FractionalIdeal (nonZeroDivisors R) K) :
    Nonempty (↥(I : Submodule R K) ≃ₗ[R]
      ↥((FractionalIdeal.spanSingleton (nonZeroDivisors R) c * I : FractionalIdeal (nonZeroDivisors R) K) :
        Submodule R K)) := by
  refine ⟨{
    toFun := fun x ↦ ⟨c * x.1,
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ c) x.2⟩
    map_add' := fun x y ↦ Subtype.ext (mul_add c x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (by
      change c * (r • x.1) = r • (c * x.1)
      simp [Algebra.smul_def]; ring)
    invFun := fun y ↦ ⟨c⁻¹ * y.1, (mem_spanSingleton_mul_iff hc I y.1).1 y.2⟩
    left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ hc x.1)
    right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left₀ hc y.1) }⟩

private lemma coeIdeal_linearEquiv {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (I : Ideal R) :
    Nonempty (I ≃ₗ[R] ↥((I : FractionalIdeal (nonZeroDivisors R) K) : Submodule R K)) := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have h_mem (x : I) : algebraMap R K x.1 ∈ (I : FractionalIdeal (nonZeroDivisors R) K) :=
    (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).2 ⟨x.1, x.2, rfl⟩
  refine ⟨{
    toFun := fun x ↦ ⟨algebraMap R K x.1, h_mem x⟩
    map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
    map_smul' := fun r x ↦ Subtype.ext (by
      change algebraMap R K (r * x.1) = r • algebraMap R K x.1
      rw [map_mul, Algebra.smul_def])
    invFun := fun y ↦
      let hx := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).1 y.2
      ⟨hx.choose, hx.choose_spec.1⟩
    left_inv := fun x ↦ Subtype.ext (hinj ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).1
      (h_mem x)).choose_spec.2)
    right_inv := fun y ↦ Subtype.ext ((FractionalIdeal.mem_coeIdeal (nonZeroDivisors R)).1 y.2).choose_spec.2 }⟩

private lemma exists_coeIdeal_eq_of_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {I : FractionalIdeal (nonZeroDivisors R) K} (hI : I ≤ 1) :
    ∃ I₀ : Ideal R, (I₀ : FractionalIdeal (nonZeroDivisors R) K) = I := by
  let I₀ : Ideal R := (I : Submodule R K).comap (Algebra.linearMap R K)
  refine ⟨I₀, FractionalIdeal.ext fun x ↦ ?_⟩
  rw [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact hr
  · intro hx
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 (hI hx)
    exact ⟨r, hx, rfl⟩

/-- **Steinitz pair identity for nonzero fractional ideals of a Dedekind domain:**
`↥(I : Submodule R K) × ↥(J : Submodule R K) ≃ₗ[R] R × ↥((I * J : FractionalIdeal _ K) : Submodule R K)`. -/
theorem steinitz_prod_two {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (I J : FractionalIdeal (nonZeroDivisors R) K) (hI : I ≠ 0) (hJ : J ≠ 0) :
    Nonempty ((↥(I : Submodule R K) × ↥(J : Submodule R K)) ≃ₗ[R]
      (R × ↥((I * J : FractionalIdeal (nonZeroDivisors R) K) : Submodule R K))) := by
  classical
  have h_top1 : ((⊤ : Ideal R) : FractionalIdeal (nonZeroDivisors R) K) = 1 :=
    FractionalIdeal.coeIdeal_top (nonZeroDivisors R)
  obtain ⟨a, ha_ne, hI_le⟩ : ∃ a : R, a ≠ 0 ∧
      FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a) * I ≤ 1 := by
    obtain ⟨a, ha_mem, h_int⟩ := I.isFractional
    have ha_ne : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 ha_mem
    have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha_ne
    refine ⟨a, ha_ne, fun y hy ↦ ?_⟩
    have hy' : (algebraMap R K a)⁻¹ * y ∈ I := (mem_spanSingleton_mul_iff haK I y).1 hy
    obtain ⟨r, hr⟩ := h_int _ hy'
    have h_eq : algebraMap R K r = y := by
      have : algebraMap R K a * ((algebraMap R K a)⁻¹ * y) = y := mul_inv_cancel_left₀ haK y
      simpa [Algebra.smul_def, this] using hr
    exact (FractionalIdeal.mem_one_iff _).2 ⟨r, h_eq⟩
  have haK : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ha_ne
  set I₁ : FractionalIdeal (nonZeroDivisors R) K :=
    FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a) * I
  have hI₁_ne : I₁ ≠ 0 := mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 haK) hI
  obtain ⟨I₀, hI₀_eq⟩ := exists_coeIdeal_eq_of_le_one hI_le
  obtain ⟨eI₁⟩ := fractionalIdeal_mul_equiv (algebraMap R K a) haK I
  by_cases hI₀_top : I₀ = ⊤
  · have hI₁_one : I₁ = 1 := by rw [← hI₀_eq, hI₀_top, h_top1]
    obtain ⟨eR⟩ := coeIdeal_linearEquiv (R := R) (K := K) (⊤ : Ideal R)
    let eTop : R ≃ₗ[R] (⊤ : Ideal R) :=
      { toFun := fun r ↦ ⟨r, Submodule.mem_top⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have eI_R : ↥(I : Submodule R K) ≃ₗ[R] R :=
      eI₁.trans ((LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K))
        (hI₁_one.trans h_top1.symm))).trans (eR.symm.trans eTop.symm))
    obtain ⟨eJ_mul⟩ := fractionalIdeal_mul_equiv (algebraMap R K a) haK (I * J)
    have h_eq_J : FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a) * (I * J) = J := by
      rw [← mul_assoc, show FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a) * I = I₁ from rfl,
        hI₁_one, one_mul]
    have eJ_IJ : ↥(J : Submodule R K) ≃ₗ[R] ↥((I * J : FractionalIdeal _ K) : Submodule R K) :=
      (LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K))
        h_eq_J.symm)).trans eJ_mul.symm
    exact ⟨eI_R.prodCongr eJ_IJ⟩
  · obtain ⟨μ, hμ_sum⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq hI_le hI₁_ne hJ
    have hμ_ne : μ ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul, add_zero] at hμ_sum
      apply hI₀_top
      exact FractionalIdeal.coeIdeal_injective (K := K) (hI₀_eq.trans (hμ_sum.trans h_top1.symm))
    set J₁ : FractionalIdeal (nonZeroDivisors R) K :=
      FractionalIdeal.spanSingleton (nonZeroDivisors R) μ * J
    have hJ₁_le : J₁ ≤ 1 := (le_add_of_nonneg_left bot_le).trans_eq hμ_sum
    obtain ⟨J₀, hJ₀_eq⟩ := exists_coeIdeal_eq_of_le_one hJ₁_le
    have h_cop : I₀ ⊔ J₀ = ⊤ := by
      apply FractionalIdeal.coeIdeal_injective (K := K)
      dsimp only
      rw [FractionalIdeal.coeIdeal_sup, hI₀_eq, hJ₀_eq, hμ_sum, h_top1]
    obtain ⟨e_cop⟩ := steinitz_ideal_coprime h_cop
    obtain ⟨eJ₁⟩ := fractionalIdeal_mul_equiv μ hμ_ne J
    obtain ⟨eI₀⟩ := coeIdeal_linearEquiv (R := R) (K := K) I₀
    obtain ⟨eJ₀⟩ := coeIdeal_linearEquiv (R := R) (K := K) J₀
    obtain ⟨eIJ₀⟩ := coeIdeal_linearEquiv (R := R) (K := K) (I₀ * J₀)
    have h_mul_eq : ((I₀ * J₀ : Ideal R) : FractionalIdeal (nonZeroDivisors R) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K a * μ) * (I * J) := by
      rw [FractionalIdeal.coeIdeal_mul, hI₀_eq, hJ₀_eq]
      dsimp only [I₁, J₁]
      rw [mul_mul_mul_comm, ← map_mul (FractionalIdeal.spanSingleton (nonZeroDivisors R))]
    obtain ⟨e_scale⟩ := fractionalIdeal_mul_equiv (algebraMap R K a * μ) (mul_ne_zero haK hμ_ne) (I * J)
    have eI_to_I₀ : ↥(I : Submodule R K) ≃ₗ[R] I₀ :=
      eI₁.trans ((LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K))
        hI₀_eq.symm)).trans eI₀.symm)
    have eJ_to_J₀ : ↥(J : Submodule R K) ≃ₗ[R] J₀ :=
      eJ₁.trans ((LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K))
        hJ₀_eq.symm)).trans eJ₀.symm)
    have eIJ₀_to_IJ : (I₀ * J₀ : Ideal R) ≃ₗ[R] ↥((I * J : FractionalIdeal _ K) : Submodule R K) :=
      eIJ₀.trans ((LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K))
        h_mul_eq)).trans e_scale.symm)
    exact ⟨(eI_to_I₀.prodCongr eJ_to_J₀).trans (e_cop.trans ((LinearEquiv.refl R R).prodCongr eIJ₀_to_IJ))⟩

private lemma steinitz_fin_pow_equiv {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (I : FractionalIdeal (nonZeroDivisors R) K) (hI : I ≠ 0) :
    ∀ h : ℕ, Nonempty ((Fin (h + 1) → ↥(I : Submodule R K)) ≃ₗ[R]
      ((Fin h → R) × ↥((I ^ (h + 1) : FractionalIdeal (nonZeroDivisors R) K) : Submodule R K)))
  | 0 => by
    refine ⟨{
      toFun := fun f ↦ (Fin.elim0, ⟨(f 0).1, by simp⟩)
      map_add' := fun f g ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
      map_smul' := fun r f ↦ Prod.ext (funext fun i ↦ i.elim0) rfl
      invFun := fun p _ ↦ ⟨p.2.1, by simpa using p.2.2⟩
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ i.elim0) rfl }⟩
  | h + 1 => by
    obtain ⟨e_ih⟩ := steinitz_fin_pow_equiv I hI h
    obtain ⟨e_pair⟩ := steinitz_prod_two (I ^ (h + 1)) I (pow_ne_zero (h + 1) hI) hI
    have e_split : (Fin (h + 2) → ↥(I : Submodule R K)) ≃ₗ[R]
        ((Fin (h + 1) → ↥(I : Submodule R K)) × ↥(I : Submodule R K)) :=
      { toFun := fun f ↦ (fun i ↦ f (Fin.succ i), f 0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ Fin.cons p.2 p.1
        left_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ Prod.ext (by ext i; rfl) rfl }
    have e_fin : ((Fin h → R) × R) ≃ₗ[R] (Fin (h + 1) → R) :=
      { toFun := fun p ↦ Fin.cons p.2 p.1
        map_add' := fun p q ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        map_smul' := fun r p ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        invFun := fun f ↦ (fun i ↦ f (Fin.succ i), f 0)
        left_inv := fun p ↦ Prod.ext (by ext i; rfl) rfl
        right_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    have h_pow_eq : I ^ (h + 1) * I = I ^ (h + 2) := (pow_succ I (h + 1)).symm
    have e_pow : ↥((I ^ (h + 1) * I : FractionalIdeal (nonZeroDivisors R) K) : Submodule R K) ≃ₗ[R]
        ↥((I ^ (h + 2) : FractionalIdeal (nonZeroDivisors R) K) : Submodule R K) :=
      LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K)) h_pow_eq)
    exact ⟨e_split.trans
      ((e_ih.prodCongr (LinearEquiv.refl R ↥(I : Submodule R K))).trans
        ((LinearEquiv.prodAssoc R (Fin h → R)
            ↥((I ^ (h + 1) : FractionalIdeal _ K) : Submodule R K) ↥(I : Submodule R K)).trans
          (((LinearEquiv.refl R (Fin h → R)).prodCongr e_pair).trans
            ((LinearEquiv.prodAssoc R (Fin h → R) R
                ↥((I ^ (h + 1) * I : FractionalIdeal _ K) : Submodule R K)).symm.trans
              (e_fin.prodCongr e_pow)))))⟩

/-- If the h-th ideal power is principal, the direct sum of h copies is free. -/
lemma steinitz_pow_principal_equiv_free {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {I : FractionalIdeal (nonZeroDivisors R) K} (hI : I ≠ 0) {h : ℕ} (hh : 0 < h)
    {c : K} (hc : c ≠ 0) (h_princ : I ^ h = FractionalIdeal.spanSingleton (nonZeroDivisors R) c) :
    Nonempty ((Fin h → ↥(I : Submodule R K)) ≃ₗ[R] (Fin h → R)) := by
  have h_top1 : ((⊤ : Ideal R) : FractionalIdeal (nonZeroDivisors R) K) = 1 :=
    FractionalIdeal.coeIdeal_top (nonZeroDivisors R)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨e_pow⟩ := steinitz_fin_pow_equiv I hI m
  obtain ⟨e_one⟩ := fractionalIdeal_mul_equiv c hc (1 : FractionalIdeal (nonZeroDivisors R) K)
  obtain ⟨e_top⟩ := coeIdeal_linearEquiv (R := R) (K := K) (⊤ : Ideal R)
  let eR_top : R ≃ₗ[R] (⊤ : Ideal R) :=
    { toFun := fun r ↦ ⟨r, Submodule.mem_top⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h_eq1 : I ^ (m + 1) = FractionalIdeal.spanSingleton (nonZeroDivisors R) c * 1 := by
    rw [mul_one]; exact h_princ
  have e_princ_R : ↥((I ^ (m + 1) : FractionalIdeal (nonZeroDivisors R) K) : Submodule R K) ≃ₗ[R] R :=
    (LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K)) h_eq1)).trans
      (e_one.symm.trans
        ((LinearEquiv.ofEq _ _ (congrArg (fun X : FractionalIdeal _ K ↦ (X : Submodule R K))
          h_top1.symm)).trans (e_top.symm.trans eR_top.symm)))
  have e_fin : ((Fin m → R) × R) ≃ₗ[R] (Fin (m + 1) → R) :=
    { toFun := fun p ↦ Fin.cons p.2 p.1
      map_add' := fun p q ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      map_smul' := fun r p ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      invFun := fun f ↦ (fun i ↦ f (Fin.succ i), f 0)
      left_inv := fun p ↦ Prod.ext (by ext i; rfl) rfl
      right_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
  exact ⟨e_pow.trans (((LinearEquiv.refl R (Fin m → R)).prodCongr e_princ_R).trans e_fin)⟩

/-- **Steinitz direct-sum isomorphism (`E-19556`, exact induced Faltings height `h(A_n) = d · h(A_F)`):**
Over any Dedekind domain `R` with fraction field `K`, if `J : Fin d → FractionalIdeal (nonZeroDivisors R) K`
are `d` nonzero fractional ideals and `I_F` is a nonzero fractional ideal such that `J i ^ h` and
`I_F ^ h` are principal (`h > 0`, e.g. `h = exp(Cl(R))`), then:
1. `(Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → Fin d → R)` (free of rank `d * h`);
2. `(Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → Fin d → ↥(I_F : Submodule R K))`
   (hence `A_{E_s}^h ≃ A_F^{d h}` on complex tori with CM type induced from `Φ_F`, yielding
   `h_{YZ}(A_{E_s}) = d · h_{YZ}(A_F)` and dimension-linear log house `O_F(f)` in Proposition V!). -/
theorem steinitz_pow_linearEquiv_free {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {d h : ℕ} (hh : 0 < h)
    (J : Fin d → FractionalIdeal (nonZeroDivisors R) K)
    (hJ_ne : ∀ i, J i ≠ 0)
    (hJ_princ : ∀ i, ∃ c : K, c ≠ 0 ∧ J i ^ h = FractionalIdeal.spanSingleton (nonZeroDivisors R) c)
    (I_F : FractionalIdeal (nonZeroDivisors R) K) (hIF_ne : I_F ≠ 0)
    (hIF_princ : ∃ c : K, c ≠ 0 ∧ I_F ^ h = FractionalIdeal.spanSingleton (nonZeroDivisors R) c) :
    Nonempty ((Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → Fin d → R)) ∧
    Nonempty ((Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R]
      (Fin h → Fin d → ↥(I_F : Submodule R K))) := by
  have h_each (i : Fin d) : Nonempty ((Fin h → ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → R)) := by
    obtain ⟨c, hc, hpr⟩ := hJ_princ i
    exact steinitz_pow_principal_equiv_free (hJ_ne i) hh hc hpr
  obtain ⟨cF, hcF, hprF⟩ := hIF_princ
  obtain ⟨eF⟩ := steinitz_pow_principal_equiv_free hIF_ne hh hcF hprF
  let eJ (i : Fin d) : (Fin h → ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → R) :=
    Classical.choice (h_each i)
  let swap1 : (Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R]
      (∀ i : Fin d, Fin h → ↥(J i : Submodule R K)) :=
    { toFun := fun f i t ↦ f t i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g t i ↦ g i t
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let swap2 : (Fin d → Fin h → R) ≃ₗ[R] (Fin h → Fin d → R) :=
    { toFun := fun f t i ↦ f i t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g i t ↦ g t i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let swap3 : (Fin d → Fin h → ↥(I_F : Submodule R K)) ≃ₗ[R]
      (Fin h → Fin d → ↥(I_F : Submodule R K)) :=
    { toFun := fun f t i ↦ f i t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g i t ↦ g t i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e_free : (Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R] (Fin h → Fin d → R) :=
    swap1.trans ((LinearEquiv.piCongrRight eJ).trans swap2)
  let e_IF : (Fin h → ∀ i : Fin d, ↥(J i : Submodule R K)) ≃ₗ[R]
      (Fin h → Fin d → ↥(I_F : Submodule R K)) :=
    e_free.trans (swap2.symm.trans ((LinearEquiv.piCongrRight fun _ : Fin d ↦ eF.symm).trans swap3))
  exact ⟨⟨e_free⟩, ⟨e_IF⟩⟩

/-! ## Section 6. Unconditional conjugate-CM-type splitting characters, explicit conjugate `WeilData`, and `σ`-uniform Gaussian rate (`ERH.HasConjugateDatum` non-vacuity for `[k : ℚ] ≥ 2`) -/

section ConjugateCMWeilData

open WeilData

/-- **Unconditional conjugate-CM-type splitting character for every totally real `k`, stage `s`,
and place embedding `(Φ', hmk')`:**
for any field automorphism `σ : ℂ ≃+* ℂ` and place bijection `e` with
`∀ v x, σ (Φ v x) = Φ' (e v) x`, supplies `SplittingChar (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)`
with ZERO `PreservesCMType` assumption, allowing both `σ` and `conjAut σ` to share the
definitionally identical target `WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩`. -/
theorem nonempty_splittingChar_of_placeEmbedding {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ) (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : InfinitePlace (P.E s) ≃ InfinitePlace (P.E s))
    (he : ∀ (v : InfinitePlace (P.E s)) (x : P.E s), σ (Φ v x) = Φ' (e v) x) :
    Nonempty (SplittingChar (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)) := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  have : HasPrimitiveRoot5040 E' := (inferInstance : HasPrimitiveRoot5040 (P.E s))
  refine nonempty_splittingChar (E := E') fun y hy ↦ ?_
  obtain ⟨δ, hδ_prod, hδ_star⟩ := P.exists_unit_prod_phi_eq_one_and_mul_star_eq (s := s) y hy
  refine ⟨δ, ?_, hδ_star⟩
  change ∏ w : InfinitePlace (P.E s), Φ' w (δ : P.E s) = 1
  calc ∏ w : InfinitePlace (P.E s), Φ' w (δ : P.E s)
    _ = ∏ v : InfinitePlace (P.E s), Φ' (e v) (δ : P.E s) :=
        (Equiv.prod_comp e fun w : InfinitePlace (P.E s) ↦ Φ' w (δ : P.E s)).symm
    _ = ∏ v : InfinitePlace (P.E s), σ (Φ v (δ : P.E s)) :=
        Finset.prod_congr rfl fun v _ ↦ (he v (δ : P.E s)).symm
    _ = σ (∏ v : InfinitePlace (P.E s), Φ v (δ : P.E s)) := (map_prod σ _ _).symm
    _ = 1 := by rw [hδ_prod, map_one]

/-- Directly supplies the `SplittingChar` half of `WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)`
with ZERO `PreservesCMType` assumption (proving Obstruction 2 does not obstruct `ERH.HasConjugateDatum`). -/
theorem nonempty_splittingChar_conjBy {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ) :
    Nonempty (SplittingChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)) :=
  nonempty_splittingChar_of_placeEmbedding P s σ
    (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
    (placeEquivOfRingEquiv (P.E s) σ) (fun v x ↦ CMType.conjBy_Phi σ v x)

/-- **Explicit conjugate-CM-type `WeilData` construction (`conjugate-datum-repair.md` §§1–3, §5):**
Given ANY `σ : ℂ ≃+* ℂ` and any nonzero totally real algebraic integer `u : 𝓞 (P.E s)` with
`star u = u`, `2 ∣ (u - 1)` in `𝓞 (P.E s)`, positive imaginary part
`0 < (Φ_{conjBy σ} w ((u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im` at every infinite place `w`,
and even valuation at every inert finite place `star w = w`, constructs a COMPLETE
`WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)` with
`WeilData.j = (u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀`. -/
theorem exists_weilData_conjBy_of_splitNormElem {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    {u : 𝓞 (P.E s)} (hu_ne : u ≠ 0)
    (hu_real : star (u : P.E s) = (u : P.E s))
    (hu_two : (2 : 𝓞 (P.E s)) ∣ u - 1)
    (hu_im : ∀ w : InfinitePlace (P.E s),
      0 < (@PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w
        ((u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im)
    (hu_even : ∀ w : FinPlace (P.E s), star w = w →
      Even (multiplicity w.asIdeal (Ideal.span {u}))) :
    ∃ W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding),
      @WeilData.j _ _ _ W = (u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
  classical
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let : HasPrimitiveRoot5040 E' := (inferInstance : HasPrimitiveRoot5040 (P.E s))
  let : SplittingChar E' := (nonempty_splittingChar_conjBy P s σ).some
  have hu_span_ne : Ideal.span ({u} : Set (𝓞 (P.E s))) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 hu_ne
  let S : Finset (FinPlace (P.E s)) := (finite_factors hu_span_ne).toFinset
  let lt : FinPlace (P.E s) → FinPlace (P.E s) → Prop := WellOrderingRel
  have hlt_trich (w₁ w₂ : FinPlace (P.E s)) (hne : w₁ ≠ w₂) :
      (lt w₁ w₂ ∧ ¬ lt w₂ w₁) ∨ (lt w₂ w₁ ∧ ¬ lt w₁ w₂) := by
    rcases trichotomous_of lt w₁ w₂ with h | h | h
    · exact Or.inl ⟨h, asymm_of lt h⟩
    · exact absurd h hne
    · exact Or.inr ⟨h, asymm_of lt h⟩
  let m (w : FinPlace (P.E s)) : ℕ := multiplicity w.asIdeal (Ideal.span {u})
  let expAt (w : FinPlace (P.E s)) : ℕ :=
    if star w = w then m w / 2 else if lt w (star w) then m w else 0
  let γ : (𝔸f (P.E s))ˣ := ∏ w ∈ S, locIdele w ((uniformizer w) ^ expAt w)
  have hm_star (w : FinPlace (P.E s)) : m (star w) = m w := by
    have hval : (star w).intValuation u = w.intValuation u := by
      rw [← (star w).valuation_of_algebraMap (K := P.E s),
        ← w.valuation_of_algebraMap (K := P.E s)]
      change (star w).valuation (P.E s) (u : P.E s) = w.valuation (P.E s) (u : P.E s)
      rw [← v_algebraMap_eq_valuation, ← v_algebraMap_eq_valuation]
      have h_star_alg : star (algebraMap (P.E s) (𝔸f (P.E s)) (u : P.E s)) =
          algebraMap (P.E s) (𝔸f (P.E s)) (u : P.E s) := by
        have h1 : (star (toAdele (E := P.E s) (u : P.E s))).snd =
            (toAdele (E := P.E s) (star (u : P.E s))).snd :=
          congrArg Prod.snd (star_toAdele (u : P.E s))
        simp only [hu_real] at h1
        exact h1
      have h_eq := congrArg (fun z : 𝔸f (P.E s) ↦ Valued.v (z w)) h_star_alg
      simp only [finAdele_star_apply, v_conjLoc] at h_eq
      exact h_eq
    rw [intValuation_eq_exp_neg_multiplicity _ hu_ne,
      intValuation_eq_exp_neg_multiplicity _ hu_ne] at hval
    have h_neg := WithZero.exp_injective hval
    change multiplicity (star w).asIdeal (Ideal.span {u}) = multiplicity w.asIdeal (Ideal.span {u})
    omega
  have hv_γ (w : FinPlace (P.E s)) :
      Valued.v (γ.val w) = WithZero.exp (-(expAt w : ℤ)) := by
    have h_eval : γ.val w = ∏ v ∈ S, (locIdele v ((uniformizer v) ^ expAt v)).val w := by
      let f : (𝔸f (P.E s))ˣ →* LocField w :=
        (evalAt w).toMonoidHom.comp (Units.coeHom (𝔸f (P.E s)))
      exact map_prod f _ S
    rw [h_eval, map_prod]
    by_cases hw : w ∈ S
    · rw [Finset.prod_eq_single w]
      · rw [locIdele_apply_self, Units.val_pow_eq_pow_val, map_pow, v_uniformizer,
          ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
      · intro v _ hv
        rw [locIdele_apply_of_ne hv.symm, map_one]
      · intro h; exact absurd hw h
    · rw [Finset.prod_eq_one]
      · have hm0 : m w = 0 := by
          have hnd : ¬ w.asIdeal ∣ Ideal.span {u} := fun hd ↦
            hw ((finite_factors hu_span_ne).mem_toFinset.2 hd)
          exact multiplicity_eq_zero_of_not_dvd hnd
        have he0 : expAt w = 0 := by simp [expAt, hm0]
        simp [he0]
      · intro v hv
        have hne : w ≠ v := fun h ↦ hw (h ▸ hv)
        rw [locIdele_apply_of_ne hne, map_one]
  have hv_γ_star (w : FinPlace (P.E s)) :
      Valued.v (γ.val w) * Valued.v (star γ.val w) = WithZero.exp (-(m w : ℤ)) := by
    rw [finAdele_star_apply, v_conjLoc, hv_γ w, hv_γ (star w), ← WithZero.exp_add]
    congr 1
    by_cases hfix : star w = w
    · obtain ⟨r, hr⟩ := hu_even w hfix
      have hm_eq : m w = 2 * r := hr.trans (two_mul r).symm
      simp only [expAt, hfix, ↓reduceIte, hm_eq, Nat.mul_div_cancel_left _ two_pos]
      omega
    · have hne : w ≠ star w := fun h ↦ hfix h.symm
      rcases hlt_trich w (star w) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [expAt, hfix, hne, ↓reduceIte, h1, h2, star_star]
        omega
      · simp only [expAt, hfix, hne, ↓reduceIte, h1, h2, star_star, hm_star]
        omega
  have hv_u_inv (w : FinPlace (P.E s)) :
      Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (u : P.E s)⁻¹ w) = WithZero.exp (m w : ℤ) := by
    change Valued.v (algebraMap (P.E s) (LocField w) (u : P.E s)⁻¹) = _
    rw [v_algebraMap_eq_valuation, map_inv₀, coe_eq_algebraMap, valuation_of_algebraMap,
      w.intValuation_eq_exp_neg_multiplicity hu_ne, WithZero.exp_neg, inv_inv]
  let j' : E' := (u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀
  let α' : (𝔸f E')ˣ := γ * P.α s
  have h_self_dual (w : FinPlace E') :
      Valued.v ((algebraMap E' (𝔸f E') j' * α'.val * star α'.val) w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E')) : ℤ) := by
    let w₀ : FinPlace (P.E s) := w
    have h_mul : (algebraMap (P.E s) (𝔸f (P.E s)) ((u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) *
        (γ * P.α s).val * star (γ * P.α s).val) w₀ =
        (algebraMap (P.E s) (𝔸f (P.E s)) (u : P.E s)⁻¹ * γ.val * star γ.val) w₀ *
        (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) * (P.α s).val *
          star (P.α s).val) w₀ := by
      simp only [map_mul, Units.val_mul, star_mul', finAdele_mul_apply]
      ring
    change Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) ((u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) *
        (γ * P.α s).val * star (γ * P.α s).val) w₀) =
      WithZero.exp (multiplicity w₀.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ)
    rw [h_mul, map_mul, P.v_neg_inv_rEInt_mul_alpha_mul_star w₀]
    have h_one : Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (u : P.E s)⁻¹ * γ.val * star γ.val) w₀) = 1 := by
      rw [finAdele_mul_apply, finAdele_mul_apply, map_mul, map_mul, mul_assoc,
        hv_u_inv w₀, hv_γ_star w₀, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    rw [h_one, one_mul]
  have h_traceOne : IsIntegral ℤ ((1 - j'⁻¹) / 2) := by
    obtain ⟨q, hq⟩ := hu_two
    have hq_val : ((u : P.E s) - 1) = 2 * (q : P.E s) := by
      have h1 := congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) hq
      simpa only [map_sub, map_one, map_mul, map_ofNat] using h1
    let j0' : P.E s := (u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀
    have hj0'_inv : j0'⁻¹ = -((u : P.E s) * algebraMap P.F (P.E s) P.rF) := by
      simp only [j0', mul_inv, inv_inv, Parameters.j₀, map_neg, map_inv₀, inv_neg]
      ring
    have h_eq : (1 - j0'⁻¹) / 2 =
        (P.betaFInE s : P.E s) + (q : P.E s) * (P.rEInt s : P.E s) := by
      rw [hj0'_inv, sub_neg_eq_add]
      have h_beta : (P.betaFInE s : P.E s) = (1 + algebraMap P.F (P.E s) P.rF) / 2 := by
        change algebraMap P.F (P.E s) ((1 + P.rF) / 2) = _
        simp [map_div₀, map_add, map_one, map_ofNat]
      have h_rE : (P.rEInt s : P.E s) = algebraMap P.F (P.E s) P.rF := P.coe_rEInt
      rw [h_beta, h_rE]
      have h_u : (u : P.E s) = 1 + 2 * (q : P.E s) := eq_add_of_sub_eq' hq_val
      rw [h_u]
      ring
    have h_int : IsIntegral ℤ ((1 - j0'⁻¹) / 2) := by
      rw [h_eq]
      exact (isIntegral_coe (P.betaFInE s)).add
        ((isIntegral_coe q).mul (isIntegral_coe (P.rEInt s)))
    exact h_int
  refine ⟨{
    j := j'
    star_j := by
      change star ((u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) =
        -((u : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀)
      rw [star_mul', star_inv₀, hu_real, ← map_star_CM, P.star_j₀, map_neg, mul_neg, mul_comm]
    im_pos := hu_im
    α := α'
    self_dual := h_self_dual
    isIntegral_traceOne := h_traceOne
    υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }, rfl⟩

/-- For ANY place embedding `(Φ', hmk')` on `P.E s` and any infinite place `w`,
`Φ' w (algebraMap P.F (P.E s) P.j₀) = ± (I / √((P.placeRow s w).embedding δ).re)`. -/
lemma placeEmbedding_j0_eq_pm_I_div_sqrt {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ) (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (w : InfinitePlace (P.E s)) :
    Φ' w (algebraMap P.F (P.E s) P.j₀) =
        Complex.I / (Real.sqrt ((P.placeRow s w).embedding (P.δ : k)).re : ℂ) ∨
      Φ' w (algebraMap P.F (P.E s) P.j₀) =
        -(Complex.I / (Real.sqrt ((P.placeRow s w).embedding (P.δ : k)).re : ℂ)) := by
  have h_mk : InfinitePlace.mk (Φ' w) = w := hmk' w
  have h_mk_orig : InfinitePlace.mk (Φ w) = w := mk_Φ w
  rcases InfinitePlace.mk_eq_iff.1 (h_mk.trans h_mk_orig.symm) with h1 | h2
  · left
    have h_eq := RingHom.congr_fun h1 (algebraMap P.F (P.E s) P.j₀)
    simpa [P.phi_j₀ s w] using h_eq
  · right
    have h_eq := RingHom.congr_fun h2 (algebraMap P.F (P.E s) P.j₀)
    simp only [ComplexEmbedding.conjugate_coe_eq, starRingEnd_apply] at h_eq
    have h_conj : Φ' w (algebraMap P.F (P.E s) P.j₀) =
        star (Φ w (algebraMap P.F (P.E s) P.j₀)) := by
      simpa using congrArg star h_eq
    rw [h_conj, P.phi_j₀ s w]
    simp [neg_div]

/-- **Base-sign classification of `CMType.conjBy σ` (`conjugate-datum-repair.md` §2 eq. (1)):**
`(Φ_{conjBy σ} w (algebraMap P.F (P.E s) P.j₀))` equals `± (I / √((P.placeRow s w).embedding δ).re)`. -/
lemma conjBy_j0_eq_pm_I_div_sqrt {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (w : InfinitePlace (P.E s)) :
    let Φ' := @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding
    Φ' w (algebraMap P.F (P.E s) P.j₀) =
        Complex.I / (Real.sqrt ((P.placeRow s w).embedding (P.δ : k)).re : ℂ) ∨
      Φ' w (algebraMap P.F (P.E s) P.j₀) =
        -(Complex.I / (Real.sqrt ((P.placeRow s w).embedding (P.δ : k)).re : ℂ)) :=
  placeEmbedding_j0_eq_pm_I_div_sqrt P s
    (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ w

/-- For every stage `s : ℕ`, there exists a `P.F`-algebra embedding `P.E 0 →ₐ[P.F] P.E s`
(since `P.E 0 = F(ζ_{q₀})` and `P.q₁ 0 ∣ P.q₁ s`). -/
lemma exists_stageZero_algHom {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) :
    Nonempty (P.E 0 →ₐ[P.F] P.E s) := by
  have hq0_dvd : P.q₁ 0 ∣ P.q₁ s := by
    refine ⟨3 ^ Nat.log 3 s * 2 ^ s, ?_⟩
    simp only [Parameters.q₁, towerDeg, Nat.log_zero_right, zero_add, pow_zero, mul_one]
    rw [pow_add]
    ring
  let A := AlgebraicClosure P.F
  let ψ₀ : P.E 0 →ₐ[P.F] A := IsAlgClosed.lift
  let ψs : P.E s →ₐ[P.F] A := IsAlgClosed.lift
  have hζs_prim : IsPrimitiveRoot (ψs (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta (s := s)).map_of_injective ψs.injective
  have hζ0_pow : (ψ₀ (P.ζ 0)) ^ (P.q₁ s) = 1 := by
    obtain ⟨m, hm⟩ := hq0_dvd
    rw [hm, pow_mul, ← map_pow, (P.isPrimitiveRoot_zeta (s := 0)).pow_eq_one, map_one, one_pow]
  obtain ⟨r, -, hr⟩ := hζs_prim.eq_pow_of_pow_eq_one hζ0_pow
  have h_ex : ∀ x : P.E 0, ∃ y : P.E s, ψs y = ψ₀ x := by
    have h_top : Algebra.adjoin P.F ({P.ζ 0} : Set (P.E 0)) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top (P.isPrimitiveRoot_zeta (s := 0))
    intro x
    have hx : x ∈ Algebra.adjoin P.F ({P.ζ 0} : Set (P.E 0)) := h_top ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact ⟨(P.ζ s) ^ r, by rw [map_pow, hr]⟩
    · intro c
      exact ⟨algebraMap P.F (P.E s) c, by simp⟩
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
    · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩
  have hψs_inj : Function.Injective ψs := ψs.injective
  refine ⟨{
    toFun := fun x ↦ (h_ex x).choose
    map_one' := hψs_inj (by rw [(h_ex 1).choose_spec, map_one, map_one])
    map_mul' := fun x y ↦ hψs_inj (by
      rw [(h_ex (x * y)).choose_spec, map_mul, map_mul, (h_ex x).choose_spec, (h_ex y).choose_spec])
    map_zero' := hψs_inj (by rw [(h_ex 0).choose_spec, map_zero, map_zero])
    map_add' := fun x y ↦ hψs_inj (by
      rw [(h_ex (x + y)).choose_spec, map_add, map_add, (h_ex x).choose_spec, (h_ex y).choose_spec])
    commutes' := fun c ↦ hψs_inj (by
      rw [(h_ex (algebraMap P.F (P.E 0) c)).choose_spec, ψs.commutes, ψ₀.commutes]) }⟩

/-- On the conjugate CM type `CMType.conjBy σ`, `Φ' w (algebraMap P.F (P.E s) P.j₀)` depends ONLY
on the base real place `P.placeRow s w : InfinitePlace k` (so the sign pattern of `CMType.conjBy σ`
factors through `InfinitePlace k → Bool`, taking at most `2 ^ [k : ℚ]` values across all `σ` and
all stages `s`). -/
lemma conjBy_j0_eq_of_placeRow_eq {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    {w₁ w₂ : InfinitePlace (P.E s)} (hrow : P.placeRow s w₁ = P.placeRow s w₂) :
    @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w₁ (algebraMap P.F (P.E s) P.j₀) =
      @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w₂ (algebraMap P.F (P.E s) P.j₀) := by
  let e : InfinitePlace (P.E s) ≃ InfinitePlace (P.E s) := placeEquivOfRingEquiv (P.E s) σ
  let Φ' := @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding
  have h_emb_k (w : InfinitePlace (P.E s)) (x : k) :
      Φ' w (algebraMap k (P.E s) x) = (P.placeRow s w).embedding x := by
    have h_mk : InfinitePlace.mk (Φ' w) = InfinitePlace.mk (Φ w) :=
      ((CMType.conjBy σ).toPlaceEmbedding.mk_Φ w).trans (mk_Φ w).symm
    have h_orig : Φ w (algebraMap k (P.E s) x) = (P.placeRow s w).embedding x :=
      (RingHom.congr_fun (P.placeRow_embedding s w) x).symm
    have h_real : star ((P.placeRow s w).embedding x) = (P.placeRow s w).embedding x :=
      congrArg (fun f : k →+* ℂ ↦ f x)
        (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal _))
    rcases InfinitePlace.mk_eq_iff.1 h_mk with h1 | h2
    · exact (RingHom.congr_fun h1 (algebraMap k (P.E s) x)).trans h_orig
    · have h_conj : Φ' w (algebraMap k (P.E s) x) = star (Φ w (algebraMap k (P.E s) x)) := by
        simpa [ComplexEmbedding.conjugate_coe_eq] using
          congrArg star (RingHom.congr_fun h2 (algebraMap k (P.E s) x))
      rw [h_conj, h_orig, h_real]
  have h_row_symm : P.placeRow s (e.symm w₁) = P.placeRow s (e.symm w₂) := by
    have h_eq_emb : (P.placeRow s (e.symm w₁)).embedding = (P.placeRow s (e.symm w₂)).embedding := by
      ext x
      have h_ev (w : InfinitePlace (P.E s)) :
          (P.placeRow s (e.symm w)).embedding x = σ.symm ((P.placeRow s w).embedding x) := by
        have h1 : σ (Φ (e.symm w) (algebraMap k (P.E s) x)) = Φ' w (algebraMap k (P.E s) x) := by
          simpa [Φ', e] using CMType.conjBy_Phi σ (e.symm w) (algebraMap k (P.E s) x)
        have h2 : Φ (e.symm w) (algebraMap k (P.E s) x) = (P.placeRow s (e.symm w)).embedding x :=
          (RingHom.congr_fun (P.placeRow_embedding s (e.symm w)) x).symm
        rw [← h2, ← h_emb_k w x, ← h1, RingEquiv.symm_apply_apply]
      rw [h_ev w₁, h_ev w₂, hrow]
    rw [← InfinitePlace.mk_embedding (P.placeRow s (e.symm w₁)),
      ← InfinitePlace.mk_embedding (P.placeRow s (e.symm w₂)), h_eq_emb]
  have h_eq_orig : Φ (e.symm w₁) (algebraMap P.F (P.E s) P.j₀) =
      Φ (e.symm w₂) (algebraMap P.F (P.E s) P.j₀) := by
    rw [P.phi_j₀ s (e.symm w₁), P.phi_j₀ s (e.symm w₂), h_row_symm]
  have h1 : Φ' w₁ (algebraMap P.F (P.E s) P.j₀) =
      σ (Φ (e.symm w₁) (algebraMap P.F (P.E s) P.j₀)) := by
    simpa [Φ', e] using (CMType.conjBy_Phi σ (e.symm w₁) (algebraMap P.F (P.E s) P.j₀)).symm
  have h2 : Φ' w₂ (algebraMap P.F (P.E s) P.j₀) =
      σ (Φ (e.symm w₂) (algebraMap P.F (P.E s) P.j₀)) := by
    simpa [Φ', e] using (CMType.conjBy_Phi σ (e.symm w₂) (algebraMap P.F (P.E s) P.j₀)).symm
  rw [h1, h2, h_eq_orig]

/-- Unconditional construction of a split-norm real integer `u : 𝓞 (P.E 0)` with `u ≡ 1 mod 2`,
prescribed signs `b : InfinitePlace k → Bool` on every `k`-row, and even valuation at every inert
finite place `star w = w` (via `Cohomology.exists_sign_principalIdele_mul_norm_eq_one` +
`strong_approximation` + odd-prime denominator clearing). -/
private lemma exists_stageZero_splitNormElem {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (b : InfinitePlace k → Bool) :
    ∃ u : 𝓞 (P.E 0),
      u ≠ 0 ∧
      star (u : P.E 0) = (u : P.E 0) ∧
      (2 : 𝓞 (P.E 0)) ∣ u - 1 ∧
      (∀ w : FinPlace (P.E 0), star w = w → Even (multiplicity w.asIdeal (Ideal.span {u}))) ∧
      (∀ w : InfinitePlace (P.E 0),
        if b (P.placeRow 0 w) then 0 < (Φ w (u : P.E 0)).re else (Φ w (u : P.E 0)).re < 0) := by
  classical
  -- Step 1: The base-row sign pattern `s w = ±1` has product `1` over `P.Φ 0` via `neg1`-pairing.
  let s : InfinitePlace (P.E 0) → ℤˣ := fun w ↦ if b (P.placeRow 0 w) then 1 else -1
  have hs_prod : ∏ w : InfinitePlace (P.E 0), s w = 1 := by
    let neg1 : P.galSubgroup 0 := ⟨-1, P.neg_one_mem_galSubgroup 0⟩
    have hq₁_gt : 2 < P.q₁ 0 :=
      lt_of_lt_of_le (by norm_num : 2 < 12) (Nat.le_of_dvd (NeZero.pos _) P.twelve_dvd_q₁)
    have h_inv_act (w : P.Φ 0) : neg1 • (neg1 • w) = w := by
      rw [← mul_smul]
      have h1 : neg1 * neg1 = 1 := Subtype.ext (by simp [neg1])
      rw [h1, one_smul]
    have h_row_neg1 (w : P.Φ 0) : P.placeRow 0 (neg1 • w) = P.placeRow 0 w := by
      have h_emb : (P.placeRow 0 (neg1 • w)).embedding = (P.placeRow 0 w).embedding := by
        ext a
        rw [P.placeRow_embedding 0 (neg1 • w), P.placeRow_embedding 0 w,
          RingHom.comp_apply, RingHom.comp_apply, P.phi_smul 0 neg1 w]
        have hfix : P.galOfSubgroup 0 neg1 (algebraMap k (P.E 0) a) = algebraMap k (P.E 0) a := by
          change P.galOfSubgroup 0 neg1 (algebraMap P.F (P.E 0) (algebraMap k P.F a)) =
            algebraMap P.F (P.E 0) (algebraMap k P.F a)
          exact (P.galOfSubgroup 0 neg1).commutes (algebraMap k P.F a)
        rw [hfix]
      rw [← InfinitePlace.mk_embedding (P.placeRow 0 (neg1 • w)),
        ← InfinitePlace.mk_embedding (P.placeRow 0 w), h_emb]
    have hs_neg1 (w : P.Φ 0) : s (neg1 • w) = s w := by simp [s, h_row_neg1 w]
    have h_half_lt (u : (ZMod (P.q₁ 0))ˣ) :
        (((-u : (ZMod (P.q₁ 0))ˣ) : ZMod (P.q₁ 0)).val < P.q₁ 0 / 2) ↔
          ¬((u : ZMod (P.q₁ 0)).val < P.q₁ 0 / 2) := by
      have hu_lt : (u : ZMod (P.q₁ 0)).val < P.q₁ 0 := ZMod.val_lt _
      have hu_ne0 : (u : ZMod (P.q₁ 0)).val ≠ 0 := by
        intro h0
        have hu0 : (u : ZMod (P.q₁ 0)) = 0 := by
          rw [← ZMod.natCast_zmod_val (u : ZMod (P.q₁ 0)), h0, Nat.cast_zero]
        have h1 : (1 : ZMod (P.q₁ 0)) = 0 := by
          calc (1 : ZMod (P.q₁ 0)) = (u : ZMod (P.q₁ 0)) * (u⁻¹ : ZMod (P.q₁ 0)) := by simp
            _ = 0 := by rw [hu0, zero_mul]
        exact absurd (congrArg ZMod.val h1) (by simp [ZMod.val_one'' (by omega : P.q₁ 0 ≠ 1)])
      have h_even : 2 ∣ P.q₁ 0 := P.two_dvd_q₀.mul_right _
      have hu_ne_half : (u : ZMod (P.q₁ 0)).val ≠ P.q₁ 0 / 2 := by
        intro hhalf
        have h2u : (2 : ZMod (P.q₁ 0)) * (u : ZMod (P.q₁ 0)) = 0 := by
          rw [← ZMod.natCast_zmod_val (u : ZMod (P.q₁ 0)), hhalf,
            show (2 : ZMod (P.q₁ 0)) = ((2 : ℕ) : ZMod (P.q₁ 0)) from rfl, ← Nat.cast_mul,
            Nat.mul_div_cancel' h_even, ZMod.natCast_self]
        have h2_zero : (2 : ZMod (P.q₁ 0)) = 0 := by
          calc (2 : ZMod (P.q₁ 0))
              = (2 * (u : ZMod (P.q₁ 0))) * ((u⁻¹ : (ZMod (P.q₁ 0))ˣ) : ZMod (P.q₁ 0)) := by
                rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
            _ = 0 := by rw [h2u, zero_mul]
        have h_dvd2 : P.q₁ 0 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (P.q₁ 0)).1 h2_zero
        exact absurd (Nat.le_of_dvd (by norm_num) h_dvd2) (by omega)
      have hneg_val : (((-u : (ZMod (P.q₁ 0))ˣ) : ZMod (P.q₁ 0)).val) =
          P.q₁ 0 - (u : ZMod (P.q₁ 0)).val := by
        change (-(u : ZMod (P.q₁ 0))).val = P.q₁ 0 - (u : ZMod (P.q₁ 0)).val
        rw [ZMod.neg_val]
        simp [show (u : ZMod (P.q₁ 0)) ≠ 0 from fun h ↦ hu_ne0 (by simp [h])]
      rw [hneg_val]
      omega
    let S : Finset (P.Φ 0) := Finset.univ.filter fun w ↦
      (P.placeCoord 0 w : ZMod (P.q₁ 0)).val < P.q₁ 0 / 2
    have h_mem_neg1 (w : P.Φ 0) : neg1 • w ∈ S ↔ w ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P.placeCoord_smul 0 neg1 w]
      change (((-1 : (ZMod (P.q₁ 0))ˣ) * P.placeCoord 0 w : (ZMod (P.q₁ 0))ˣ) : ZMod (P.q₁ 0)).val <
          P.q₁ 0 / 2 ↔ _
      rw [neg_one_mul]
      exact h_half_lt (P.placeCoord 0 w)
    have h_disj : Disjoint S (S.image fun w ↦ neg1 • w) := by
      rw [Finset.disjoint_left]
      intro w hw himg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 himg
      exact ((h_mem_neg1 v).1 hw) hv
    have h_union : S ∪ S.image (fun w ↦ neg1 • w) = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hw : w ∈ S
      · exact Or.inl hw
      · exact Or.inr ⟨neg1 • w, (h_mem_neg1 w).2 hw, h_inv_act w⟩
    have h_inj : Function.Injective (fun w : P.Φ 0 ↦ neg1 • w) :=
      Function.LeftInverse.injective h_inv_act
    rw [← h_union, Finset.prod_union h_disj, Finset.prod_image (fun _ _ _ _ h ↦ h_inj h),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    rw [hs_neg1 w]
    exact Int.units_mul_self (s w)
  -- Step 2: Obtain `x : (P.E 0)ˣ` with signs `s` and `z : (𝔸f (P.E 0))ˣ` with `x * z * star z = 1`.
  obtain ⟨x, z, hx_sign, hxz⟩ := Cohomology.exists_sign_principalIdele_mul_norm_eq_one hs_prod
  have hx_real : star (x : P.E 0) = x := by
    have h1 : star (principalIdele x * (z * star z)) = 1 := by rw [hxz, star_one]
    have h2 : star (principalIdele x) * (z * star z) = 1 := by
      rw [star_mul, star_mul, star_star] at h1
      rwa [mul_comm]
    have h3 : star (principalIdele x) = principalIdele x :=
      mul_right_cancel (h2.trans hxz.symm)
    have h4 : star (algebraMap (P.E 0) (𝔸f (P.E 0)) x.val) = algebraMap (P.E 0) (𝔸f (P.E 0)) x.val :=
      congrArg Units.val h3
    have h5 : algebraMap (P.E 0) (𝔸f (P.E 0)) (star x.val) = algebraMap (P.E 0) (𝔸f (P.E 0)) x.val := by
      have hst : (star (toAdele (E := P.E 0) x.val)).snd = (toAdele (E := P.E 0) (star x.val)).snd :=
        congrArg Prod.snd (star_toAdele x.val)
      exact hst.symm.trans h4
    exact (algebraMap (P.E 0) (𝔸f (P.E 0))).injective h5
  have hx_im (w : P.Φ 0) : (Φ w x.val).im = 0 := by
    have h1 : star (Φ w x.val) = Φ w x.val := by rw [← map_star_complex, hx_real]
    have h2 := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  have hx_re_sign (w : P.Φ 0) :
      if b (P.placeRow 0 w) then 0 < (Φ w x.val).re else (Φ w x.val).re < 0 := by
    have hpos := (Complex.pos_iff.1 (by simpa [mk_Φ] using hx_sign (Φ w))).1
    cases hbw : b (P.placeRow 0 w)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [s, hbw, Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_re] at hpos
      linarith
    · simp only [↓reduceIte]
      simpa [s, hbw] using hpos
  have h_nat_alg (w : FinPlace (P.E 0)) (n : ℕ) :
      (n : LocField w) = algebraMap (P.E 0) (LocField w) ((n : 𝓞 (P.E 0)) : P.E 0) := by
    simp
  -- Step 3: Strong approximation off `S_two = {w | 2 ∈ w}` to make `x * a * star a ≡ 1 mod 2` at `w ∣ 2`.
  let S_odd : Set (FinPlace (P.E 0)) := {w | (2 : 𝓞 (P.E 0)) ∉ w.asIdeal}
  have hS_odd : S_odd.Nonempty := by
    have h3_not_unit : ¬ IsUnit (3 : 𝓞 (P.E 0)) := by
      intro hu
      have hn : IsUnit (Algebra.norm ℤ (3 : 𝓞 (P.E 0))) := hu.map (Algebra.norm ℤ)
      have hnorm : Algebra.norm ℤ (3 : 𝓞 (P.E 0)) = 3 ^ Module.finrank ℤ (𝓞 (P.E 0)) := by
        simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 (P.E 0)) (3 : ℤ)
      rw [hnorm] at hn
      have hrank : 0 < Module.finrank ℤ (𝓞 (P.E 0)) := Module.finrank_pos
      have hgt : 1 < (3 : ℤ) ^ Module.finrank ℤ (𝓞 (P.E 0)) := one_lt_pow₀ (by norm_num) hrank.ne'
      rcases Int.isUnit_iff.1 hn with h1 | h1 <;> omega
    have hne_top : Ideal.span ({(3 : 𝓞 (P.E 0))} : Set (𝓞 (P.E 0))) ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hne_top
    have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      have h3m : (3 : 𝓞 (P.E 0)) ∈ m := hm_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at h3m
      norm_num at h3m
    refine ⟨⟨m, hm_max.isPrime, hm_ne_bot⟩, ?_⟩
    intro h2m
    have h3m : (3 : 𝓞 (P.E 0)) ∈ m := hm_le (Ideal.subset_span rfl)
    have h1m : (1 : 𝓞 (P.E 0)) ∈ m := by
      have hsub := m.sub_mem h3m h2m
      norm_num at hsub
      exact hsub
    exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
  have h2_unit_af : IsUnit (2 : 𝔸f (P.E 0)) := isUnit_natCast_finAdele (by norm_num)
  let V_open : Set (𝔸f (P.E 0)) := {t | h2_unit_af.unit⁻¹.val * t ∈ Ô (P.E 0)}
  have hV_open : IsOpen V_open :=
    isOpen_Ô.preimage (continuous_const.mul continuous_id)
  let f_map : 𝔸 (P.E 0) → 𝔸f (P.E 0) :=
    fun y ↦ algebraMap (P.E 0) (𝔸f (P.E 0)) x.val * y.2 * star y.2 - 1
  have hf_cont : Continuous f_map := by fun_prop
  have hU_open : IsOpen (f_map ⁻¹' V_open) := hV_open.preimage hf_cont
  have hU_ne : (f_map ⁻¹' V_open).Nonempty := by
    refine ⟨(0, z.val), ?_⟩
    have hf0 : f_map (0, z.val) = 0 := by
      have hval : algebraMap (P.E 0) (𝔸f (P.E 0)) x.val * (z.val * star z.val) = 1 :=
        congrArg Units.val hxz
      simp only [f_map, mul_assoc, hval, sub_self]
    change h2_unit_af.unit⁻¹.val * f_map (0, z.val) ∈ Ô (P.E 0)
    rw [hf0, mul_zero]
    exact zero_mem _
  obtain ⟨⟨a, v⟩, hv_mem⟩ := (strong_approximation (E := P.E 0) hS_odd).exists_mem_open hU_open hU_ne
  let y_ad : 𝔸 (P.E 0) := toAdele a + Exchange.idemAdele S_odd * v
  have hy_mem : h2_unit_af.unit⁻¹.val *
      (algebraMap (P.E 0) (𝔸f (P.E 0)) x.val * y_ad.2 * star y_ad.2 - 1) ∈ Ô (P.E 0) := hv_mem
  have h_y2_eq (w : FinPlace (P.E 0)) (hw : (2 : 𝓞 (P.E 0)) ∈ w.asIdeal) :
      y_ad.2 w = algebraMap (P.E 0) (LocField w) a := by
    have hnot : w ∉ S_odd := by simp [S_odd, hw]
    change (algebraMap (P.E 0) (𝔸f (P.E 0)) a) w + (Exchange.idemAdele S_odd).2 w * v.2 w = _
    have hidem : (Exchange.idemAdele S_odd).2 w = 0 := by
      change (idem S_odd) w = 0
      rw [idem]
      exact ite_eq_right hnot
    rw [hidem, zero_mul, add_zero]
    rfl
  have h_y2_star_eq (w : FinPlace (P.E 0)) (hw : (2 : 𝓞 (P.E 0)) ∈ w.asIdeal) :
      (star y_ad.2) w = algebraMap (P.E 0) (LocField w) (star a) := by
    have hw_star : (2 : 𝓞 (P.E 0)) ∈ (star w).asIdeal := by
      change star (2 : 𝓞 (P.E 0)) ∈ w.asIdeal
      simpa only [star_ofNat] using hw
    rw [finAdele_star_apply, h_y2_eq (star w) hw_star]
    have hst : (star (toAdele (E := P.E 0) a)).snd w = (toAdele (E := P.E 0) (star a)).snd w :=
      congrArg (fun t : 𝔸 (P.E 0) ↦ t.snd w) (star_toAdele a)
    exact hst
  let y₀ : P.E 0 := x.val * a * star a
  have hy₀_two (w : FinPlace (P.E 0)) (hw : (2 : 𝓞 (P.E 0)) ∈ w.asIdeal) :
      Valued.v (algebraMap (P.E 0) (LocField w) ((y₀ - 1) / 2)) ≤ 1 := by
    have h_le := mem_Ô.1 hy_mem w
    have h_inv_w : h2_unit_af.unit⁻¹.val w = (2 : LocField w)⁻¹ := by
      have h1 : (2 : 𝔸f (P.E 0)) * h2_unit_af.unit⁻¹.val = 1 := h2_unit_af.unit.mul_inv
      have h2w : (2 : LocField w) * h2_unit_af.unit⁻¹.val w = 1 := congrArg (fun t : 𝔸f (P.E 0) ↦ t w) h1
      exact eq_inv_of_mul_eq_one_right h2w
    have h_eq_w : (h2_unit_af.unit⁻¹.val *
        (algebraMap (P.E 0) (𝔸f (P.E 0)) x.val * y_ad.2 * star y_ad.2 - 1)) w =
        algebraMap (P.E 0) (LocField w) ((y₀ - 1) / 2) := by
      rw [finAdele_mul_apply, h_inv_w, finAdele_sub_apply, finAdele_mul_apply, finAdele_mul_apply,
        h_y2_eq w hw, h_y2_star_eq w hw]
      simp only [y₀, map_div₀, map_sub, map_mul, map_one, map_ofNat]
      change (2 : LocField w)⁻¹ * (algebraMap (P.E 0) (LocField w) x.val *
        algebraMap (P.E 0) (LocField w) a * algebraMap (P.E 0) (LocField w) (star a) - 1) = _
      ring
    rwa [h_eq_w] at h_le
  have hy₀_two_le_one (w : FinPlace (P.E 0)) (hw : (2 : 𝓞 (P.E 0)) ∈ w.asIdeal) :
      Valued.v (algebraMap (P.E 0) (LocField w) y₀) ≤ 1 := by
    have h_diff_lt : Valued.v (algebraMap (P.E 0) (LocField w) (y₀ - 1)) < 1 := by
      have h2_lt : Valued.v (2 : LocField w) < 1 := by
        rw [show (2 : LocField w) = ((2 : ℕ) : LocField w) from rfl, h_nat_alg w 2,
          v_algebraMap_eq_intValuation]
        exact (w.intValuation_lt_one_iff_mem (2 : 𝓞 (P.E 0))).2 hw
      have h_eq : algebraMap (P.E 0) (LocField w) (y₀ - 1) =
          (2 : LocField w) * algebraMap (P.E 0) (LocField w) ((y₀ - 1) / 2) := by
        rw [map_div₀, map_ofNat, mul_div_cancel₀ _ (by norm_num)]
      rw [h_eq, map_mul]
      exact (mul_le_mul_of_nonneg_left (hy₀_two w hw) bot_le).trans_lt (by simpa using h2_lt)
    have h_add : algebraMap (P.E 0) (LocField w) y₀ =
        algebraMap (P.E 0) (LocField w) (y₀ - 1) + 1 := by
      rw [map_sub, map_one, sub_add_cancel]
    rw [h_add]
    exact (Valuation.map_add _ _ _).trans (max_le h_diff_lt.le (by simp))
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h2_not_unit : ¬ IsUnit (2 : 𝓞 (P.E 0)) := by
      intro hu
      have hn : IsUnit (Algebra.norm ℤ (2 : 𝓞 (P.E 0))) := hu.map (Algebra.norm ℤ)
      have hnorm : Algebra.norm ℤ (2 : 𝓞 (P.E 0)) = 2 ^ Module.finrank ℤ (𝓞 (P.E 0)) := by
        simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 (P.E 0)) (2 : ℤ)
      rw [hnorm] at hn
      have hrank : 0 < Module.finrank ℤ (𝓞 (P.E 0)) := Module.finrank_pos
      have hgt : 1 < (2 : ℤ) ^ Module.finrank ℤ (𝓞 (P.E 0)) := one_lt_pow₀ (by norm_num) hrank.ne'
      rcases Int.isUnit_iff.1 hn with h1 | h1 <;> omega
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal
      (Ideal.span ({(2 : 𝓞 (P.E 0))} : Set (𝓞 (P.E 0))))
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hm_ne_bot : m ≠ ⊥ := by
      intro hbot
      have h2m : (2 : 𝓞 (P.E 0)) ∈ m := hm_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at h2m
      norm_num at h2m
    let w₂ : FinPlace (P.E 0) := ⟨m, hm_max.isPrime, hm_ne_bot⟩
    have hw₂ : (2 : 𝓞 (P.E 0)) ∈ w₂.asIdeal := hm_le (Ideal.subset_span rfl)
    have hle := hy₀_two w₂ hw₂
    have hy₀_zero : y₀ = 0 := by simp [y₀, ha0]
    rw [hy₀_zero, zero_sub, neg_div, map_neg, Valuation.map_neg, map_div₀, map_one, map_ofNat,
      one_div, map_inv₀] at hle
    have h2_lt : Valued.v (2 : LocField w₂) < 1 := by
      rw [show (2 : LocField w₂) = ((2 : ℕ) : LocField w₂) from rfl, h_nat_alg w₂ 2,
        v_algebraMap_eq_intValuation]
      exact (w₂.intValuation_lt_one_iff_mem (2 : 𝓞 (P.E 0))).2 hw₂
    have h2_ne : Valued.v (2 : LocField w₂) ≠ 0 := by simp
    have h_gt : 1 < (Valued.v (2 : LocField w₂))⁻¹ :=
      one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h2_ne, h2_lt⟩
    exact not_lt_of_ge hle h_gt
  have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero x.ne_zero ha_ne) (star_ne_zero.2 ha_ne)
  -- Step 4: Clear odd-prime denominators of `y₀` with an odd integer `M`.
  let y₀_unit : (P.E 0)ˣ := Units.mk0 y₀ hy₀_ne
  have h_fin_den : {w : FinPlace (P.E 0) | 1 < Valued.v (algebraMap (P.E 0) (LocField w) y₀)}.Finite := by
    refine (finite_setOf_valued_val_ne_one (principalIdele y₀_unit)).subset fun w hw ↦ ?_
    exact ne_of_gt hw
  let S_den : Finset (FinPlace (P.E 0)) := h_fin_den.toFinset
  have h_odd_norm (w : FinPlace (P.E 0)) (hw : w ∈ S_den) : Odd (Ideal.absNorm w.asIdeal) := by
    have h_not2 : (2 : 𝓞 (P.E 0)) ∉ w.asIdeal := fun h2 ↦
      not_lt_of_ge (hy₀_two_le_one w h2) (h_fin_den.mem_toFinset.1 hw)
    have h_fin_q : Finite (𝓞 (P.E 0) ⧸ w.asIdeal) :=
      Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    let : Fintype (𝓞 (P.E 0) ⧸ w.asIdeal) := Fintype.ofFinite _
    have : w.asIdeal.IsMaximal := w.isMaximal
    let p : ℕ := ringChar (𝓞 (P.E 0) ⧸ w.asIdeal)
    obtain ⟨k_e, hp_prime, hcard⟩ := FiniteField.card (𝓞 (P.E 0) ⧸ w.asIdeal) p
    have h_abs : Ideal.absNorm w.asIdeal = p ^ (k_e : ℕ) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      have hchar2 : CharP (𝓞 (P.E 0) ⧸ w.asIdeal) 2 := hp2 ▸ ringChar.charP _
      have h0 : ((2 : ℕ) : 𝓞 (P.E 0) ⧸ w.asIdeal) = 0 := CharP.cast_eq_zero _ 2
      have h2m : (2 : 𝓞 (P.E 0)) ∈ w.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact (map_ofNat (Ideal.Quotient.mk w.asIdeal) 2).trans h0
      exact h_not2 h2m
    rw [h_abs]
    exact (hp_prime.odd_of_ne_two hp_ne2).pow
  let k_exp (w : FinPlace (P.E 0)) : ℕ :=
    (Valued.v (algebraMap (P.E 0) (LocField w) y₀)).log.toNat
  let M : ℕ := ∏ w ∈ S_den, (Ideal.absNorm w.asIdeal) ^ k_exp w
  have hM_odd : Odd M :=
    Finset.prod_induction (p := Odd) _ (fun _ _ ha hb ↦ ha.mul hb) odd_one fun w hw ↦
      (h_odd_norm w hw).pow
  have hM_ne : M ≠ 0 := by
    obtain ⟨t, ht⟩ := hM_odd
    omega
  let u_val : P.E 0 := (M : P.E 0) ^ 2 * y₀
  have hu_val_ne : u_val ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 hM_ne)) hy₀_ne
  have hv_M_le (w : FinPlace (P.E 0)) : Valued.v (M : LocField w) ≤ 1 := by
    rw [h_nat_alg w M, v_algebraMap_eq_intValuation]
    exact w.intValuation_le_one _
  have hv_u_le_one (w : FinPlace (P.E 0)) :
      Valued.v (algebraMap (P.E 0) (LocField w) u_val) ≤ 1 := by
    rw [show u_val = (M : P.E 0) ^ 2 * y₀ from rfl, map_mul, map_pow, map_natCast, map_mul, map_pow]
    by_cases hw : w ∈ S_den
    · have h_dvd_M : (Ideal.absNorm w.asIdeal) ^ k_exp w ∣ M :=
        Finset.dvd_prod_of_mem _ hw
      obtain ⟨c, hc⟩ := h_dvd_M
      have h_ab_lt : Valued.v (Ideal.absNorm w.asIdeal : LocField w) ≤ WithZero.exp (-1 : ℤ) := by
        rw [h_nat_alg w (Ideal.absNorm w.asIdeal), v_algebraMap_eq_intValuation]
        exact (w.intValuation_le_pow_iff_mem _ 1).2 (by simpa using Ideal.absNorm_mem w.asIdeal)
      have h_M_bd : Valued.v (M : LocField w) ≤ WithZero.exp (-(k_exp w : ℤ)) := by
        rw [hc, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
        have hc_le : Valued.v (c : LocField w) ≤ 1 := by
          rw [h_nat_alg w c, v_algebraMap_eq_intValuation]
          exact w.intValuation_le_one _
        calc Valued.v (Ideal.absNorm w.asIdeal : LocField w) ^ k_exp w * Valued.v (c : LocField w)
          _ ≤ WithZero.exp (-1 : ℤ) ^ k_exp w * 1 :=
              mul_le_mul' (pow_le_pow_left' h_ab_lt _) hc_le
          _ = WithZero.exp (-(k_exp w : ℤ)) := by
              rw [mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
      have hy_gt : 1 < Valued.v (algebraMap (P.E 0) (LocField w) y₀) := h_fin_den.mem_toFinset.1 hw
      have hy_eq : Valued.v (algebraMap (P.E 0) (LocField w) y₀) = WithZero.exp (k_exp w : ℤ) := by
        have hy_ne0 : Valued.v (algebraMap (P.E 0) (LocField w) y₀) ≠ 0 :=
          (zero_lt_one.trans hy_gt).ne'
        have h_log_pos : 0 ≤ (Valued.v (algebraMap (P.E 0) (LocField w) y₀)).log := by
          have h1 : WithZero.exp (0 : ℤ) <
              WithZero.exp (Valued.v (algebraMap (P.E 0) (LocField w) y₀)).log := by
            rw [WithZero.exp_zero, WithZero.exp_log hy_ne0]
            exact hy_gt
          exact (WithZero.exp_lt_exp.1 h1).le
        rw [← WithZero.exp_log hy_ne0]
        congr 1
        exact (Int.toNat_of_nonneg h_log_pos).symm
      calc Valued.v (M : LocField w) ^ 2 * Valued.v (algebraMap (P.E 0) (LocField w) y₀)
        _ ≤ Valued.v (M : LocField w) * Valued.v (algebraMap (P.E 0) (LocField w) y₀) := by
            rw [sq]
            exact mul_le_mul' (mul_le_of_le_one_left bot_le (hv_M_le w)) le_rfl
        _ ≤ WithZero.exp (-(k_exp w : ℤ)) * WithZero.exp (k_exp w : ℤ) := by
            rw [hy_eq]
            exact mul_le_mul' h_M_bd le_rfl
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    · have hy_le : Valued.v (algebraMap (P.E 0) (LocField w) y₀) ≤ 1 :=
        not_lt.1 fun hgt ↦ hw (h_fin_den.mem_toFinset.2 hgt)
      calc Valued.v (M : LocField w) ^ 2 * Valued.v (algebraMap (P.E 0) (LocField w) y₀)
        _ ≤ 1 ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' (hv_M_le w) 2) hy_le
        _ = 1 := by simp
  have hu_int_mem : IsIntegral ℤ u_val :=
    algebraMap_mem_Ô.1 (mem_Ô.2 hv_u_le_one)
  let u_int : 𝓞 (P.E 0) := ⟨u_val, hu_int_mem⟩
  -- Step 5: Verify all 5 properties of `u_int`.
  have hu_ne : u_int ≠ 0 := fun h0 ↦ hu_val_ne (congrArg Subtype.val h0)
  have hu_real : star (u_int : P.E 0) = (u_int : P.E 0) := by
    change star ((M : P.E 0) ^ 2 * (x.val * a * star a)) = (M : P.E 0) ^ 2 * (x.val * a * star a)
    simp only [star_mul, star_pow, star_natCast, star_star, hx_real]
    ring
  have hu_two : (2 : 𝓞 (P.E 0)) ∣ u_int - 1 := by
    have h_div2_int : IsIntegral ℤ ((u_val - 1) / 2) := by
      refine algebraMap_mem_Ô.1 (mem_Ô.2 fun w ↦ ?_)
      change Valued.v (algebraMap (P.E 0) (LocField w) ((u_val - 1) / 2)) ≤ 1
      by_cases hw2 : (2 : 𝓞 (P.E 0)) ∈ w.asIdeal
      · obtain ⟨t, ht⟩ := hM_odd
        have hM2_sub : ((M : P.E 0) ^ 2 - 1) / 2 = ((2 * t * (t + 1) : ℕ) : P.E 0) := by
          have h_nat : M ^ 2 = 1 + 2 * (2 * t * (t + 1)) := by rw [ht]; ring
          have h_cast : (M : P.E 0) ^ 2 = 1 + 2 * ((2 * t * (t + 1) : ℕ) : P.E 0) := by
            exact_mod_cast h_nat
          rw [h_cast, add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num)]
        have h_decomp : (u_val - 1) / 2 =
            (M : P.E 0) ^ 2 * ((y₀ - 1) / 2) + ((M : P.E 0) ^ 2 - 1) / 2 := by
          change ((M : P.E 0) ^ 2 * y₀ - 1) / 2 = _
          ring
        rw [h_decomp, hM2_sub, map_add, map_mul, map_pow, map_natCast, map_natCast]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [map_mul, map_pow]
          exact (mul_le_mul' (pow_le_pow_left' (hv_M_le w) 2) (hy₀_two w hw2)).trans (by simp)
        · rw [h_nat_alg w (2 * t * (t + 1)), v_algebraMap_eq_intValuation]
          exact w.intValuation_le_one _
      · have h2_val : Valued.v (2 : LocField w) = 1 := by
          rw [show (2 : LocField w) = ((2 : ℕ) : LocField w) from rfl, h_nat_alg w 2,
            v_algebraMap_eq_intValuation]
          exact w.intValuation_eq_one_iff.2 hw2
        rw [map_div₀, map_sub, map_one, map_ofNat, map_div₀, h2_val, div_one]
        exact (Valuation.map_sub _ _ _).trans (max_le (hv_u_le_one w) (by simp))
    refine ⟨⟨(u_val - 1) / 2, h_div2_int⟩, Subtype.ext ?_⟩
    change u_val - 1 = 2 * ((u_val - 1) / 2)
    ring
  have hu_even : ∀ w : FinPlace (P.E 0), star w = w →
      Even (multiplicity w.asIdeal (Ideal.span {u_int})) := by
    intro w hw_fix
    let Ma_unit : (P.E 0)ˣ := Units.mk0 ((M : P.E 0) * a) (mul_ne_zero (Nat.cast_ne_zero.2 hM_ne) ha_ne)
    let u_unit : (P.E 0)ˣ := Units.mk0 u_val hu_val_ne
    let z₂ : (𝔸f (P.E 0))ˣ := (principalIdele Ma_unit)⁻¹ * z
    have hz₂_eq : principalIdele u_unit * (z₂ * star z₂) = 1 := by
      have hu_prod : u_unit = x * Ma_unit * star Ma_unit := by
        apply Units.ext
        change (M : P.E 0) ^ 2 * (x.val * a * star a) = x.val * ((M : P.E 0) * a) * star ((M : P.E 0) * a)
        simp only [star_mul, star_natCast]
        ring
      have h_star_princ : star (principalIdele Ma_unit) = principalIdele (star Ma_unit) := by
        apply Units.ext
        exact congrArg Prod.snd (star_toAdele Ma_unit.val)
      rw [hu_prod, map_mul, map_mul, ← h_star_princ]
      simp only [z₂, star_mul, star_inv]
      calc principalIdele x * principalIdele Ma_unit * star (principalIdele Ma_unit) *
            ((principalIdele Ma_unit)⁻¹ * z * (star z * (star (principalIdele Ma_unit))⁻¹))
        _ = (principalIdele x * (z * star z)) *
            (principalIdele Ma_unit * (principalIdele Ma_unit)⁻¹) *
            (star (principalIdele Ma_unit) * (star (principalIdele Ma_unit))⁻¹) := by
              ac_rfl
        _ = 1 := by rw [hxz, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    have hv_prod : Valued.v (algebraMap (P.E 0) (LocField w) u_val) *
        (Valued.v (z₂.val w)) ^ 2 = 1 := by
      have h1 := congrArg (fun t : (𝔸f (P.E 0))ˣ ↦ Valued.v (t.val w)) hz₂_eq
      change Valued.v ((algebraMap (P.E 0) (𝔸f (P.E 0)) u_val * (z₂.val * star z₂.val)) w) =
        Valued.v (1 : LocField w) at h1
      rw [finAdele_mul_apply, Valuation.map_mul, finAdele_mul_apply, Valuation.map_mul,
        Valuation.map_one, finAdele_star_apply, v_conjLoc, hw_fix, ← sq] at h1
      exact h1
    have hv_u : Valued.v (algebraMap (P.E 0) (LocField w) u_val) =
        WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {u_int}) : ℤ)) := by
      change Valued.v (algebraMap (P.E 0) (LocField w) (u_int : P.E 0)) = _
      rw [v_algebraMap_eq_intValuation, w.intValuation_eq_exp_neg_multiplicity hu_ne]
    have hz₂_ne : Valued.v (z₂.val w) ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero, mul_zero] at hv_prod
      exact zero_ne_one hv_prod
    rw [hv_u, ← WithZero.exp_log hz₂_ne, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_zero] at hv_prod
    have h_int_eq := WithZero.exp_injective hv_prod
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h_int_eq
    have h_nonneg : 0 ≤ (Valued.v (z₂.val w)).log := by omega
    refine ⟨(Valued.v (z₂.val w)).log.toNat, ?_⟩
    omega
  have hu_sign : ∀ w : InfinitePlace (P.E 0),
      if b (P.placeRow 0 w) then 0 < (Φ w (u_int : P.E 0)).re else (Φ w (u_int : P.E 0)).re < 0 := by
    intro w
    have h_pos_fac : 0 < ((M : ℝ) ^ 2 * ‖Φ w a‖ ^ 2) := by
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM_ne)
      have ha_pos : 0 < ‖Φ w a‖ := norm_pos_iff.2 (map_ne_zero_iff (Φ w) (Φ w).injective |>.2 ha_ne)
      positivity
    have h_re_eq : (Φ w (u_int : P.E 0)).re = ((M : ℝ) ^ 2 * ‖Φ w a‖ ^ 2) * (Φ w x.val).re := by
      change (Φ w ((M : P.E 0) ^ 2 * (x.val * a * star a))).re = _
      have h_aa : Φ w (a * star a) = (‖Φ w a‖ ^ 2 : ℂ) := by
        rw [map_mul, map_star_complex, Complex.star_def, Complex.mul_conj']
      have h_eq : Φ w ((M : P.E 0) ^ 2 * (x.val * a * star a)) =
          (((M : ℝ) ^ 2 * ‖Φ w a‖ ^ 2 : ℝ) : ℂ) * Φ w x.val := by
        rw [show (M : P.E 0) ^ 2 * (x.val * a * star a) =
            (M : P.E 0) ^ 2 * (a * star a) * x.val by ring,
          map_mul, map_mul, map_pow, map_natCast, h_aa]
        push_cast
        ring
      rw [h_eq, Complex.re_ofReal_mul]
    rw [h_re_eq]
    have hxs := hx_re_sign w
    cases hbw : b (P.placeRow 0 w)
    · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at hxs ⊢
      exact mul_neg_of_pos_of_neg h_pos_fac hxs
    · simp only [hbw, ↓reduceIte] at hxs ⊢
      exact mul_pos h_pos_fac hxs
  exact ⟨u_int, hu_ne, hu_real, hu_two, hu_even, hu_sign⟩

/-- **Unconditional stage-uniform and `σ`-uniform conjugate-CM `WeilData` and positive Gaussian
rate across the ENTIRE tower `s : ℕ` and ALL `σ : ℂ ≃+* ℂ` (`conjugate-datum-repair.md` §5 eqs.
(8)–(9)):**
For EVERY totally real number field `k` and EVERY `P : Parameters k`, there exists a SINGLE
positive Gaussian rate `a_* > 0` (independent of BOTH the tower stage `s : ℕ` and the field
automorphism `σ : ℂ ≃+* ℂ`) and for EVERY `s : ℕ` and EVERY `σ : ℂ ≃+* ℂ` an explicit
`WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)` satisfying
`∀ w, a_* ≤ π * (Φ w WeilData.j).im` (with ZERO `PreservesCMType` and ZERO extra hypotheses). -/
theorem exists_stageUniform_gaussianRate_conjBy {k : Type} [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k) :
    ∃ a_rate : ℝ, 0 < a_rate ∧
      ∀ (s : ℕ) (σ : ℂ ≃+* ℂ),
        ∃ W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding),
          ∀ w : InfinitePlace (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding),
            a_rate ≤ Real.pi * (Φ w (@WeilData.j _ _ _ W)).im := by
  classical
  choose u hu_ne hu_real hu_two hu_even hu_sign using fun b : InfinitePlace k → Bool ↦
    exists_stageZero_splitNormElem P b
  have h_u0_real_im (b : InfinitePlace k → Bool) (w : InfinitePlace (P.E 0)) :
      (Φ w (u b : P.E 0)).im = 0 := by
    have h1 : star (Φ w (u b : P.E 0)) = Φ w (u b : P.E 0) := by
      rw [← map_star_complex, hu_real b]
    have h2 := congrArg Complex.im h1
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  have h_u0_re_ne (b : InfinitePlace k → Bool) (w : InfinitePlace (P.E 0)) :
      (Φ w (u b : P.E 0)).re ≠ 0 := by
    have hs := hu_sign b w
    by_cases hbw : b (P.placeRow 0 w) <;> simp [hbw] at hs <;> linarith
  let valPos (p : (InfinitePlace k → Bool) × InfinitePlace (P.E 0)) : ℝ :=
    Real.pi / (|(Φ p.2 (u p.1 : P.E 0)).re| *
      Real.sqrt ((P.placeRow 0 p.2).embedding (P.δ : k)).re)
  have h_valPos_pos (p : (InfinitePlace k → Bool) × InfinitePlace (P.E 0)) : 0 < valPos p :=
    div_pos Real.pi_pos
      (mul_pos (abs_pos.2 (h_u0_re_ne p.1 p.2)) (Real.sqrt_pos.2 (P.δ_totPos _)))
  have h_nonempty : (Finset.univ : Finset ((InfinitePlace k → Bool) × InfinitePlace (P.E 0))).Nonempty := by
    obtain ⟨w₀⟩ : Nonempty (InfinitePlace (P.E 0)) := inferInstance
    exact ⟨(fun _ ↦ true, w₀), Finset.mem_univ _⟩
  let a_rate : ℝ := Finset.univ.inf' h_nonempty valPos
  have ha_pos : 0 < a_rate :=
    (Finset.lt_inf'_iff h_nonempty).2 fun p _ ↦ h_valPos_pos p
  refine ⟨a_rate, ha_pos, fun s σ ↦ ?_⟩
  obtain ⟨ι⟩ := exists_stageZero_algHom P s
  let ιInt : 𝓞 (P.E 0) →+* 𝓞 (P.E s) := NumberField.RingOfIntegers.mapRingHom ι.toRingHom
  have hι_coe (x : 𝓞 (P.E 0)) : (ιInt x : P.E s) = ι (x : P.E 0) := rfl
  have hι_star (x : P.E 0) : star (ι x) = ι (star x) := (map_star_CM ι.toRingHom x).symm
  have hι_k (x : k) : ι (algebraMap k (P.E 0) x) = algebraMap k (P.E s) x := by
    change ι (algebraMap P.F (P.E 0) (algebraMap k P.F x)) =
      algebraMap P.F (P.E s) (algebraMap k P.F x)
    exact ι.commutes (algebraMap k P.F x)
  let Φ' := @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding
  have h_row_surj (ς : InfinitePlace k) : ∃ w : InfinitePlace (P.E s), P.placeRow s w = ς := by
    let : Algebra k ℂ := ς.embedding.toAlgebra
    let φ : P.E s →+* ℂ := (IsAlgClosed.lift (R := k) (S := P.E s) (M := ℂ)).toRingHom
    have hφ : φ.comp (algebraMap k (P.E s)) = ς.embedding := by
      ext x
      exact (IsAlgClosed.lift (R := k) (S := P.E s) (M := ℂ)).commutes x
    refine ⟨InfinitePlace.mk φ, ?_⟩
    have h_emb : (P.placeRow s (InfinitePlace.mk φ)).embedding = ς.embedding := by
      rw [P.placeRow_embedding s (InfinitePlace.mk φ)]
      rcases InfinitePlace.mk_eq_iff.1 (mk_Φ (InfinitePlace.mk φ)) with heq | hconj
      · rw [heq, hφ]
      · ext x
        have hx := RingHom.congr_fun hconj (algebraMap k (P.E s) x)
        have h_real : star (ς.embedding x) = ς.embedding x :=
          congrArg (fun f : k →+* ℂ ↦ f x)
            (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal _))
        have hφx : φ (algebraMap k (P.E s) x) = ς.embedding x := RingHom.congr_fun hφ x
        simp only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq, starRingEnd_apply] at hx ⊢
        have hst : Φ (InfinitePlace.mk φ) (algebraMap k (P.E s) x) = star (φ (algebraMap k (P.E s) x)) := by
          simpa using congrArg star hx
        rw [hst, hφx, h_real]
    rw [← InfinitePlace.mk_embedding (P.placeRow s (InfinitePlace.mk φ)),
      ← InfinitePlace.mk_embedding ς, h_emb]
  let bσ : InfinitePlace k → Bool := fun ς ↦
    decide (0 < (Φ' (h_row_surj ς).choose (algebraMap P.F (P.E s) P.j₀)).im)
  have hbσ_eq (w : InfinitePlace (P.E s)) :
      bσ (P.placeRow s w) = decide (0 < (Φ' w (algebraMap P.F (P.E s) P.j₀)).im) := by
    simp only [bσ]
    rw [conjBy_j0_eq_of_placeRow_eq P s σ (h_row_surj (P.placeRow s w)).choose_spec]
  let u_s : 𝓞 (P.E s) := ιInt (u bσ)
  have hι_inj : Function.Injective ι := ι.injective
  have hu_s_ne : u_s ≠ 0 := by
    intro h0
    have h1 : ι (u bσ : P.E 0) = 0 := by
      have hsub : (u_s : P.E s) = 0 := congrArg (fun z : 𝓞 (P.E s) ↦ (z : P.E s)) h0
      exact hι_coe (u bσ) ▸ hsub
    have h2 : (u bσ : P.E 0) = 0 := hι_inj (h1.trans (map_zero ι).symm)
    exact hu_ne bσ (Subtype.ext h2)
  have hu_s_real : star (u_s : P.E s) = (u_s : P.E s) := by
    rw [hι_coe, hι_star, hu_real bσ]
  have hu_s_two : (2 : 𝓞 (P.E s)) ∣ u_s - 1 := by
    obtain ⟨q, hq⟩ := hu_two bσ
    refine ⟨ιInt q, ?_⟩
    have h1 := congrArg ιInt hq
    simpa only [u_s, map_sub, map_one, map_mul, map_ofNat] using h1
  have h_pull_inf (w : InfinitePlace (P.E s)) :
      ∃ w₀ : InfinitePlace (P.E 0), P.placeRow 0 w₀ = P.placeRow s w ∧
        Φ w (u_s : P.E s) = ((Φ w₀ (u bσ : P.E 0)).re : ℂ) := by
    let ψ : P.E 0 →+* ℂ := (Φ w).comp ι.toRingHom
    let w₀ : InfinitePlace (P.E 0) := InfinitePlace.mk ψ
    have h_row0 : P.placeRow 0 w₀ = P.placeRow s w := by
      have h_eq_emb : (P.placeRow 0 w₀).embedding = (P.placeRow s w).embedding := by
        ext x
        have hψx : ψ (algebraMap k (P.E 0) x) = (P.placeRow s w).embedding x := by
          simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hι_k]
          exact (RingHom.congr_fun (P.placeRow_embedding s w) x).symm
        have h_real : star ((P.placeRow s w).embedding x) = (P.placeRow s w).embedding x :=
          congrArg (fun f : k →+* ℂ ↦ f x)
            (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal _))
        rw [P.placeRow_embedding 0 w₀, RingHom.comp_apply]
        rcases InfinitePlace.mk_eq_iff.1 (mk_Φ w₀) with h1 | h2
        · exact (RingHom.congr_fun h1 (algebraMap k (P.E 0) x)).trans hψx
        · have hst : Φ w₀ (algebraMap k (P.E 0) x) = star (ψ (algebraMap k (P.E 0) x)) := by
            simpa [ComplexEmbedding.conjugate_coe_eq] using
              congrArg star (RingHom.congr_fun h2 (algebraMap k (P.E 0) x))
          rw [hst, hψx, h_real]
      rw [← InfinitePlace.mk_embedding (P.placeRow 0 w₀),
        ← InfinitePlace.mk_embedding (P.placeRow s w), h_eq_emb]
    refine ⟨w₀, h_row0, ?_⟩
    have h_eq_re : Φ w₀ (u bσ : P.E 0) = ((Φ w₀ (u bσ : P.E 0)).re : ℂ) :=
      Complex.ext rfl (by simp [h_u0_real_im bσ w₀])
    change ψ (u bσ : P.E 0) = ((Φ w₀ (u bσ : P.E 0)).re : ℂ)
    rcases InfinitePlace.mk_eq_iff.1 (mk_Φ w₀) with h1 | h2
    · exact (RingHom.congr_fun h1 (u bσ : P.E 0)).symm.trans h_eq_re
    · have hst : ψ (u bσ : P.E 0) = star (Φ w₀ (u bσ : P.E 0)) := by
        simpa [ComplexEmbedding.conjugate_coe_eq] using (RingHom.congr_fun h2 (u bσ : P.E 0)).symm
      calc ψ (u bσ : P.E 0) = star (Φ w₀ (u bσ : P.E 0)) := hst
        _ = star (((Φ w₀ (u bσ : P.E 0)).re : ℂ)) := congrArg star h_eq_re
        _ = ((Φ w₀ (u bσ : P.E 0)).re : ℂ) := by simp
  have hu_s_even : ∀ w : FinPlace (P.E s), star w = w →
      Even (multiplicity w.asIdeal (Ideal.span {u_s})) := by
    intro w hw_fix
    have h_comap_ne : Ideal.comap ιInt w.asIdeal ≠ ⊥ := by
      intro hbot
      have h_norm_ne : Ideal.absNorm w.asIdeal ≠ 0 :=
        (Ideal.absNorm_ne_zero_iff w.asIdeal).2 (Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot)
      have h_mem : (Ideal.absNorm w.asIdeal : 𝓞 (P.E 0)) ∈ Ideal.comap ιInt w.asIdeal := by
        rw [Ideal.mem_comap, map_natCast]
        exact Ideal.absNorm_mem w.asIdeal
      rw [hbot, Ideal.mem_bot] at h_mem
      exact h_norm_ne (Nat.cast_eq_zero.1 h_mem)
    let w₀ : FinPlace (P.E 0) :=
      ⟨Ideal.comap ιInt w.asIdeal, w.isPrime.comap ιInt, h_comap_ne⟩
    have hw₀_fix : star w₀ = w₀ := by
      ext x
      change star x ∈ Ideal.comap ιInt w.asIdeal ↔ x ∈ Ideal.comap ιInt w.asIdeal
      simp only [Ideal.mem_comap]
      have h_st : ιInt (star x) = star (ιInt x) := Subtype.ext (hι_star (x : P.E 0)).symm
      rw [h_st]
      have h1 : star (ιInt x) ∈ w.asIdeal ↔ ιInt x ∈ (star w).asIdeal := Iff.rfl
      rw [h1, hw_fix]
    have h_map_eq : Ideal.map ιInt (Ideal.span {u bσ}) = Ideal.span {u_s} := by
      rw [Ideal.map_span, Set.image_singleton]
    have h_ne0 : Ideal.span ({u bσ} : Set (𝓞 (P.E 0))) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 (hu_ne bσ)
    have h_fact : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).prod =
        Ideal.span {u bσ} :=
      Ideal.prod_normalizedFactors_eq_self h_ne0
    have h_map_prod : Ideal.span {u_s} =
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).map
          (Ideal.map ιInt)).prod := by
      have h1 := map_multiset_prod (Ideal.mapHom ιInt)
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ}))
      change Ideal.map ιInt (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).prod =
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).map
          (Ideal.map ιInt)).prod at h1
      exact h_map_eq.symm.trans ((congrArg (Ideal.map ιInt) h_fact.symm).trans h1)
    have h_emult_prod : ∀ M : Multiset (Ideal (𝓞 (P.E 0))),
        (∀ p ∈ M, p.IsPrime ∧ p ≠ ⊥) →
        emultiplicity w.asIdeal (M.map (Ideal.map ιInt)).prod =
          (M.count w₀.asIdeal) • emultiplicity w.asIdeal (Ideal.map ιInt w₀.asIdeal) := by
      intro M
      induction M using Multiset.induction_on with
      | empty =>
        intro _
        simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero, zero_smul]
        exact emultiplicity_eq_zero.2 fun h1 ↦
          w.isPrime.ne_top (top_le_iff.1 ((Ideal.one_eq_top (R := 𝓞 (P.E s))) ▸ Ideal.dvd_iff_le.1 h1))
      | cons p M ih =>
        intro hM
        have hp := hM p (Multiset.mem_cons_self p M)
        have hM' : ∀ q ∈ M, q.IsPrime ∧ q ≠ ⊥ := fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)
        rw [Multiset.map_cons, Multiset.prod_cons, emultiplicity_mul w.prime, ih hM',
          Multiset.count_cons, add_smul]
        by_cases hpw : p = w₀.asIdeal
        · subst hpw
          rw [ite_eq_left rfl, one_smul, add_comm]
        · rw [ite_eq_right (Ne.symm hpw), zero_smul, add_zero]
          have h_nd : ¬ w.asIdeal ∣ Ideal.map ιInt p := by
            intro hdvd
            have hle : p ≤ w₀.asIdeal := Ideal.map_le_iff_le_comap.1 (Ideal.dvd_iff_le.1 hdvd)
            have hmax : p.IsMaximal := hp.1.isMaximal hp.2
            exact hpw (hmax.eq_of_le w₀.isPrime.ne_top hle)
          rw [emultiplicity_eq_zero.2 h_nd, zero_add]
    have h_prim_M : ∀ p ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ}),
        p.IsPrime ∧ p ≠ ⊥ := fun p hp ↦ by
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
      exact ⟨Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr),
        hirr.ne_zero⟩
    have h_em_eq : emultiplicity w.asIdeal (Ideal.span {u_s}) =
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).count w₀.asIdeal) •
          emultiplicity w.asIdeal (Ideal.map ιInt w₀.asIdeal) := by
      rw [h_map_prod]
      exact h_emult_prod _ h_prim_M
    have h_fin_w0 : FiniteMultiplicity w.asIdeal (Ideal.map ιInt w₀.asIdeal) := by
      refine FiniteMultiplicity.of_prime_left w.prime ?_
      intro hbot
      have h0 : w₀.asIdeal = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hx_mem : ιInt x ∈ (⊥ : Ideal (𝓞 (P.E s))) := by
          rw [← Ideal.zero_eq_bot, ← hbot]
          exact Ideal.mem_map_of_mem ιInt hx
        have hx' : ιInt x = 0 := Ideal.mem_bot.1 hx_mem
        have hxe : (x : P.E 0) = 0 := hι_inj (by
          have hsub : (ιInt x : P.E s) = 0 := congrArg (fun z : 𝓞 (P.E s) ↦ (z : P.E s)) hx'
          rw [← hι_coe x, hsub, map_zero])
        exact Ideal.mem_bot.2 (Subtype.ext hxe)
      exact w₀.ne_bot h0
    have h_mult_eq : multiplicity w.asIdeal (Ideal.span {u_s}) =
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).count w₀.asIdeal *
          multiplicity w.asIdeal (Ideal.map ιInt w₀.asIdeal) := by
      apply multiplicity_eq_of_emultiplicity_eq_some
      rw [h_em_eq, h_fin_w0.emultiplicity_eq_multiplicity, nsmul_eq_mul, Nat.cast_mul]
    have h_count_eq :
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).count w₀.asIdeal =
          multiplicity w₀.asIdeal (Ideal.span {u bσ}) := by
      have h_em0_prod : ∀ M : Multiset (Ideal (𝓞 (P.E 0))),
          (∀ p ∈ M, p.IsPrime ∧ p ≠ ⊥) →
          emultiplicity w₀.asIdeal M.prod = (M.count w₀.asIdeal : ENat) := by
        intro M
        induction M using Multiset.induction_on with
        | empty =>
          intro _
          simp only [Multiset.prod_zero, Multiset.count_zero, Nat.cast_zero]
          exact emultiplicity_eq_zero.2 fun h1 ↦
            w₀.isPrime.ne_top (top_le_iff.1 ((Ideal.one_eq_top (R := 𝓞 (P.E 0))) ▸ Ideal.dvd_iff_le.1 h1))
        | cons p M ih =>
          intro hM
          have hp := hM p (Multiset.mem_cons_self p M)
          have hM' : ∀ q ∈ M, q.IsPrime ∧ q ≠ ⊥ := fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)
          rw [Multiset.prod_cons, emultiplicity_mul w₀.prime, ih hM', Multiset.count_cons]
          by_cases hpw : p = w₀.asIdeal
          · subst hpw
            have h_self : emultiplicity w₀.asIdeal w₀.asIdeal = 1 := by
              have h1 := emultiplicity_pow_self_of_prime w₀.prime (n := 1)
              simpa only [pow_one, Nat.cast_one] using h1
            rw [ite_eq_left rfl, h_self, Nat.cast_add, Nat.cast_one, add_comm]
          · rw [ite_eq_right (Ne.symm hpw), add_zero]
            have h_nd : ¬ w₀.asIdeal ∣ p := fun hdvd ↦
              hpw ((hp.1.isMaximal hp.2).eq_of_le w₀.isPrime.ne_top (Ideal.dvd_iff_le.1 hdvd))
            rw [emultiplicity_eq_zero.2 h_nd, zero_add]
      have h_em0 : emultiplicity w₀.asIdeal (Ideal.span {u bσ}) =
          ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {u bσ})).count w₀.asIdeal : ENat) :=
        (congrArg (emultiplicity w₀.asIdeal) h_fact.symm).trans (h_em0_prod _ h_prim_M)
      exact (multiplicity_eq_of_emultiplicity_eq_some h_em0).symm
    rw [h_mult_eq, h_count_eq]
    exact (hu_even bσ w₀ hw₀_fix).mul_right _
  have h_im_s (w : InfinitePlace (P.E s)) :
      ∃ w₀ : InfinitePlace (P.E 0), P.placeRow 0 w₀ = P.placeRow s w ∧
        (Φ' w ((u_s : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im =
          1 / (|(Φ w₀ (u bσ : P.E 0)).re| * Real.sqrt ((P.placeRow 0 w₀).embedding (P.δ : k)).re) := by
    obtain ⟨w₀, h_row0, h_val_w⟩ := h_pull_inf w
    refine ⟨w₀, h_row0, ?_⟩
    have h_phi'_u : Φ' w (u_s : P.E s) = ((Φ w₀ (u bσ : P.E 0)).re : ℂ) := by
      have h_mk : InfinitePlace.mk (Φ' w) = InfinitePlace.mk (Φ w) :=
        ((CMType.conjBy σ).toPlaceEmbedding.mk_Φ w).trans (mk_Φ w).symm
      rcases InfinitePlace.mk_eq_iff.1 h_mk with h1 | h2
      · exact (RingHom.congr_fun h1 (u_s : P.E s)).trans h_val_w
      · have h_conj : Φ' w (u_s : P.E s) = star (Φ w (u_s : P.E s)) := by
          simpa [ComplexEmbedding.conjugate_coe_eq] using
            congrArg star (RingHom.congr_fun h2 (u_s : P.E s))
        calc Φ' w (u_s : P.E s) = star (Φ w (u_s : P.E s)) := h_conj
          _ = star (((Φ w₀ (u bσ : P.E 0)).re : ℂ)) := congrArg star h_val_w
          _ = ((Φ w₀ (u bσ : P.E 0)).re : ℂ) := by simp
    have hsqrt_pos : 0 < Real.sqrt ((P.placeRow s w).embedding (P.δ : k)).re :=
      Real.sqrt_pos.2 (P.δ_totPos _)
    rw [map_mul, map_inv₀, h_phi'_u]
    have h_re_coe : (((Φ w₀ (u bσ : P.E 0)).re : ℂ)⁻¹) = (((Φ w₀ (u bσ : P.E 0)).re)⁻¹ : ℝ) := by
      simp
    rw [h_re_coe, Complex.im_ofReal_mul, h_row0]
    rcases conjBy_j0_eq_pm_I_div_sqrt P s σ w with hj | hj
    · have hpos_j : 0 < (Φ' w (algebraMap P.F (P.E s) P.j₀)).im := by
        rw [hj, Complex.div_ofReal_im, Complex.I_im]
        exact div_pos one_pos hsqrt_pos
      have hb : bσ (P.placeRow 0 w₀) = true := by rw [h_row0, hbσ_eq w]; simp [hpos_j]
      have hu_pos : 0 < (Φ w₀ (u bσ : P.E 0)).re := by simpa [hb] using hu_sign bσ w₀
      rw [hj, Complex.div_ofReal_im, Complex.I_im, abs_of_pos hu_pos]
      field_simp
    · have hneg_j : (Φ' w (algebraMap P.F (P.E s) P.j₀)).im < 0 := by
        rw [hj, Complex.neg_im, Complex.div_ofReal_im, Complex.I_im]
        exact neg_lt_zero.2 (div_pos one_pos hsqrt_pos)
      have hb : bσ (P.placeRow 0 w₀) = false := by
        rw [h_row0, hbσ_eq w]; simp [not_lt.2 hneg_j.le]
      have hu_neg : (Φ w₀ (u bσ : P.E 0)).re < 0 := by simpa [hb] using hu_sign bσ w₀
      rw [hj, Complex.neg_im, Complex.div_ofReal_im, Complex.I_im, abs_of_neg hu_neg]
      field_simp
  obtain ⟨W, hW_j⟩ := exists_weilData_conjBy_of_splitNormElem P s σ hu_s_ne hu_s_real hu_s_two
    (fun w ↦ by
      obtain ⟨w₀, -, h_eq⟩ := h_im_s w
      rw [h_eq]
      exact div_pos one_pos (mul_pos (abs_pos.2 (h_u0_re_ne bσ w₀)) (Real.sqrt_pos.2 (P.δ_totPos _))))
    hu_s_even
  refine ⟨W, fun w ↦ ?_⟩
  let w_s : InfinitePlace (P.E s) := w
  obtain ⟨w₀, -, h_eq_im⟩ := h_im_s w_s
  have h_le : a_rate ≤ valPos (bσ, w₀) := Finset.inf'_le valPos (Finset.mem_univ (bσ, w₀))
  have h_eq : Real.pi * (Φ w (@WeilData.j _ _ _ W)).im = valPos (bσ, w₀) := by
    rw [hW_j]
    change Real.pi * (Φ' w_s ((u_s : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im = valPos (bσ, w₀)
    rw [h_eq_im]
    simp only [valPos, mul_one_div]
  exact h_le.trans_eq h_eq.symm

/-! ### Actual-class mod-4 ray selection and stage-uniform transport-class `WeilData` (`conjugate-datum.md` §4–§5 Item 3B; `conjugate-datum-repair.md` §§3, 5) -/

/-- Any finite adele `κ` satisfying `σ (ψf E z) = ψf E (κ * z)` is fixed by complex conjugation. -/
private lemma star_eq_self_of_map_ψf {E : Type} [Field E] [NumberField E] [IsCMField E]
    {σ : ℂ ≃+* ℂ} {κ : 𝔸f E}
    (hψ_σ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ * z)) :
    star κ = κ := by
  refine eq_of_forall_ψf_mul_eq fun t ↦ ?_
  have h1 : (ψf E (t * star κ) : ℂ) = (ψf E (t * κ) : ℂ) := by
    calc (ψf E (t * star κ) : ℂ)
      _ = (ψf E (star (t * star κ)) : ℂ) := (congrArg Subtype.val (ψf_star (t * star κ))).symm
      _ = (ψf E (κ * star t) : ℂ) := by simp [star_mul', star_star, mul_comm]
      _ = σ (ψf E (star t)) := (hψ_σ (star t)).symm
      _ = σ (ψf E t) := by rw [ψf_star]
      _ = (ψf E (κ * t) : ℂ) := hψ_σ t
      _ = (ψf E (t * κ) : ℂ) := by rw [mul_comm]
  exact Subtype.ext h1

/-- Any unit `κ : (Ô E)ˣ` satisfying `σ (ψf E z) = ψf E (κ * z)` is congruent to `1` or `3` mod `4`
in `Ô E` (unconditional deduction of the cyclotomic mod-4 congruence from `hψ_σ` alone). -/
private lemma cyclotomic_unit_congr_one_or_three_mod_four {E : Type} [Field E] [CMType E]
    [WeilData E] {σ : ℂ ≃+* ℂ} {κ : (Ô E)ˣ}
    (hψ_σ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ.val.val * z)) :
    (κ.val.val - 1) * (stdLattice.half * stdLattice.half) ∈ Ô E ∨
      (κ.val.val - 3) * (stdLattice.half * stdLattice.half) ∈ Ô E := by
  have h_I_sq : (σ Complex.I) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have h_I_cases : σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := by
    have h0 : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
      linear_combination h_I_sq - Complex.I_sq
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have h_four_half : (4 : 𝔸f E) * (stdLattice.half * stdLattice.half) = 1 := by
    have h2 : (2 : 𝔸f E) * stdLattice.half = 1 := stdLattice.two_mul_half
    calc (4 : 𝔸f E) * (stdLattice.half * stdLattice.half)
      _ = ((2 : 𝔸f E) * stdLattice.half) * ((2 : 𝔸f E) * stdLattice.half) := by ring
      _ = 1 := by rw [h2, mul_one]
  have h_mem_of (ε : ℕ) (hε : ∀ ζ : ℂ, ζ ^ 4 = 1 → σ ζ = ζ ^ ε) :
      (κ.val.val - (ε : 𝔸f E)) * (stdLattice.half * stdLattice.half) ∈ Ô E := by
    rw [← stdLattice.forall_selfDualAddChar_mul_eq_one_iff]
    intro u hu
    let J : 𝔸f E := algebraMap E (𝔸f E) WeilData.j * (WeilData.α (E := E)).val *
      star (WeilData.α (E := E)).val
    let w : 𝔸f E := J * (stdLattice.half * stdLattice.half) * u
    have h4w : (4 : ℕ) • w = J * u := by
      rw [nsmul_eq_mul]
      calc (4 : 𝔸f E) * (J * (stdLattice.half * stdLattice.half) * u)
        _ = ((4 : 𝔸f E) * (stdLattice.half * stdLattice.half)) * (J * u) := by ring
        _ = J * u := by rw [h_four_half, one_mul]
    have hJu : (ψf E (J * u) : ℂ) = 1 := by
      have h1 : stdLattice.selfDualAddChar E (1 * u) = 1 :=
        (stdLattice.forall_selfDualAddChar_mul_eq_one_iff (E := E) 1).2 (one_mem _) u hu
      simpa [stdLattice.selfDualAddChar_apply, J] using h1
    have hw_pow4 : ((ψf E w : ℂ)) ^ 4 = 1 := by
      have h_pow : (ψf E ((4 : ℕ) • w) : ℂ) = (ψf E w : ℂ) ^ 4 := by
        rw [AddChar.map_nsmul_eq_pow, Circle.coe_pow]
      rw [← h_pow, h4w, hJu]
    have h_act : (ψf E (κ.val.val * w) : ℂ) = (ψf E ((ε : 𝔸f E) * w) : ℂ) := by
      calc (ψf E (κ.val.val * w) : ℂ)
        _ = σ (ψf E w) := (hψ_σ w).symm
        _ = (ψf E w : ℂ) ^ ε := hε _ hw_pow4
        _ = (ψf E (ε • w) : ℂ) := by rw [AddChar.map_nsmul_eq_pow, Circle.coe_pow]
        _ = (ψf E ((ε : 𝔸f E) * w) : ℂ) := by rw [nsmul_eq_mul]
    have h_arg : J * ((κ.val.val - (ε : 𝔸f E)) * (stdLattice.half * stdLattice.half) * u) =
        κ.val.val * w - (ε : 𝔸f E) * w := by
      simp only [w]; ring
    rw [stdLattice.selfDualAddChar_apply]
    change (ψf E (J * ((κ.val.val - (ε : 𝔸f E)) * (stdLattice.half * stdLattice.half) * u)) : ℂ) = 1
    rw [h_arg, AddChar.map_sub_eq_div, Circle.coe_div, h_act, div_self (Circle.coe_ne_zero _)]
  have h_roots (ζ : ℂ) (hζ : ζ ^ 4 = 1) : ζ = 1 ∨ ζ = -1 ∨ ζ = Complex.I ∨ ζ = -Complex.I := by
    have h0 : (ζ - 1) * (ζ + 1) * (ζ - Complex.I) * (ζ + Complex.I) = 0 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hζ - (ζ ^ 2 - 1) * hI2
    rcases mul_eq_zero.1 h0 with h1 | h4
    · rcases mul_eq_zero.1 h1 with h2 | h3
      · rcases mul_eq_zero.1 h2 with h5 | h6
        · exact Or.inl (sub_eq_zero.1 h5)
        · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h6))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h3)))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))
  rcases h_I_cases with hI | hI
  · left
    simpa only [Nat.cast_one] using h_mem_of 1 fun ζ hζ ↦ by
      rcases h_roots ζ hζ with rfl | rfl | rfl | rfl <;> simp [hI]
  · right
    simpa only [Nat.cast_ofNat] using h_mem_of 3 fun ζ hζ ↦ by
      rcases h_roots ζ hζ with rfl | rfl | rfl | rfl
      · simp
      · simp; norm_num
      · rw [hI]; linear_combination -Complex.I * Complex.I_sq
      · rw [map_neg, hI, neg_neg]; linear_combination Complex.I * Complex.I_sq

/-- In any CM field containing a primitive 5040-th root of unity (hence `ζ_8`), `3` is an exact
norm from `𝓞 E`: `(ζ_8 + star ζ_8 + ζ_8 ^ 2) * star (ζ_8 + star ζ_8 + ζ_8 ^ 2) = 3`. -/
private lemma exists_mul_star_eq_three {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] :
    ∃ c : 𝓞 E, c * star c = 3 := by
  obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (E := E) (n := 8) (by norm_num)
  have hζ8 : ζ ^ 8 = 1 := hζ.pow_eq_one
  have hζ4 : ζ ^ 4 = -1 := by
    have hsq : (ζ ^ 4 - 1) * (ζ ^ 4 + 1) = 0 := by
      have : (ζ ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hζ8
      linear_combination this
    rcases mul_eq_zero.1 hsq with h1 | h2
    · exact absurd (sub_eq_zero.1 h1) (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    · exact eq_neg_of_add_eq_zero_left h2
  have h_star : star ζ * ζ = 1 := star_mul_self_of_isPrimitiveRoot (by norm_num) hζ
  have h_star_eq : star ζ = -(ζ ^ 3) := by
    have hmul : (star ζ + ζ ^ 3) * ζ = 0 := by
      calc (star ζ + ζ ^ 3) * ζ = star ζ * ζ + ζ ^ 4 := by ring
        _ = 1 + (-1) := by rw [h_star, hζ4]
        _ = 0 := by ring
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hmul).resolve_right (hζ.ne_zero (by norm_num)))
  have hζ6 : (-ζ ^ 3) ^ 2 = -ζ ^ 2 := by linear_combination ζ ^ 2 * hζ4
  refine ⟨ζ + star ζ + ζ ^ 2, ?_⟩
  rw [star_add, star_add, star_star, star_pow, h_star_eq, hζ6]
  linear_combination (ζ ^ 2 - 3) * hζ4

/-- **Actual-class mod-4 ray selection (`conjugate-datum.md` §§4–5 Item 3B, `conjugate-datum-repair.md`
§§3 & 5 eq. (8)):**
For EVERY CM field `E` with `[CMType E] [WeilData E] [HasPrimitiveRoot5040 E]`, EVERY `σ : ℂ ≃+* ℂ`,
and EVERY actual Tate–Deligne–Langlands transport presentation `(π₀, b_geom, κ)` satisfying
`∀ z, σ (ψf E z) = ψf E (κ * z)` and `b_geom * star b_geom = κ * π₀`, there exists an explicit
rescaling `a : Eˣ` (preserving the exact polarized CM isomorphism class!) and `π_γ : 𝓞 E` such that:
1. `(π_γ : E) = π₀ * a * star a`;
2. `star (π_γ : E) = (π_γ : E)`;
3. `(4 : 𝓞 E) ∣ π_γ - 1` (yielding BOTH `isIntegral_traceOne` AND the signed semicharacter
   identity `map_semichar` eq. (3a) unconditionally). -/
theorem exists_actualClass_modFour_rescale {E : Type} [Field E] [CMType E] [WeilData E]
    [HasPrimitiveRoot5040 E]
    {σ : ℂ ≃+* ℂ} {π₀ : Eˣ} {b_geom : (𝔸f E)ˣ} {κ : (Ô E)ˣ}
    (hψ_σ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ.val.val * z))
    (h_norm : b_geom.val * star b_geom.val = κ.val.val * algebraMap E (𝔸f E) π₀.val) :
    ∃ (a : Eˣ) (π_γ : 𝓞 E),
      (π_γ : E) = π₀.val * a.val * star a.val ∧
      star (π_γ : E) = (π_γ : E) ∧
      (4 : 𝓞 E) ∣ π_γ - 1 := by
  classical
  have hκ_star : star κ.val.val = κ.val.val := star_eq_self_of_map_ψf hψ_σ
  have hπ₀_real : star (π₀ : E) = π₀ := by
    have h1 : κ.val.val * star (algebraMap E (𝔸f E) π₀.val) =
        κ.val.val * algebraMap E (𝔸f E) π₀.val := by
      have h0 : star (κ.val.val * algebraMap E (𝔸f E) π₀.val) =
          κ.val.val * algebraMap E (𝔸f E) π₀.val := by
        rw [← h_norm, star_mul', star_star, mul_comm]
      simpa only [star_mul', hκ_star, mul_comm (star (algebraMap E (𝔸f E) π₀.val))] using h0
    have h2 : algebraMap E (𝔸f E) (star π₀.val) = algebraMap E (𝔸f E) π₀.val := by
      have hst : (star (toAdele (E := E) π₀.val)).snd = (toAdele (E := E) (star π₀.val)).snd :=
        congrArg Prod.snd (star_toAdele π₀.val)
      have h3 := congrArg (κ⁻¹.val.val * ·) h1
      simp only [← mul_assoc, ← Subring.coe_mul, κ.inv_mul, Subring.coe_one, one_mul] at h3
      exact hst.symm.trans h3
    exact (algebraMap E (𝔸f E)).injective h2
  have h_four_half : (4 : 𝔸f E) * (stdLattice.half * stdLattice.half) = 1 := by
    have h2 : (2 : 𝔸f E) * stdLattice.half = 1 := stdLattice.two_mul_half
    calc (4 : 𝔸f E) * (stdLattice.half * stdLattice.half)
      _ = ((2 : 𝔸f E) * stdLattice.half) * ((2 : 𝔸f E) * stdLattice.half) := by ring
      _ = 1 := by rw [h2, mul_one]
  -- Step 1: Pick `c_κ : Eˣ` (`1` or `ζ_8 + star ζ_8 + ζ_8 ^ 2` of norm `3`) with `κ * c_κ * star c_κ ≡ 1 mod 4`.
  obtain ⟨c_κ, hc_norm_mem, hc_val_one⟩ : ∃ c_κ : Eˣ,
      (κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val) - 1) *
          (stdLattice.half * stdLattice.half) ∈ Ô E ∧
      ∀ w : FinPlace E, (2 : 𝓞 E) ∈ w.asIdeal →
        Valued.v ((κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val)) w) = 1 := by
    have hκ_v1 (w : FinPlace E) : Valued.v (κ.val.val w) = 1 := by
      have hle1 : Valued.v (κ.val.val w) ≤ 1 := mem_Ô.1 κ.val.2 w
      have hle2 : Valued.v (κ⁻¹.val.val w) ≤ 1 := mem_Ô.1 κ⁻¹.val.2 w
      have hprod : Valued.v (κ.val.val w) * Valued.v (κ⁻¹.val.val w) = 1 := by
        have h1 : (κ.val.val * κ⁻¹.val.val) w = 1 := by
          rw [← Subring.coe_mul, κ.mul_inv]; rfl
        rw [← Valuation.map_mul, ← finAdele_mul_apply, h1, Valuation.map_one]
      refine le_antisymm hle1 ?_
      have := mul_le_mul' (le_refl (Valued.v (κ.val.val w))) hle2
      rwa [hprod, mul_one] at this
    rcases cyclotomic_unit_congr_one_or_three_mod_four hψ_σ with h1 | h3
    · refine ⟨1, ?_, fun w _ ↦ by simpa using hκ_v1 w⟩
      simpa using h1
    · obtain ⟨c₃, hc₃⟩ := exists_mul_star_eq_three (E := E)
      have hc₃_ne : (c₃ : E) ≠ 0 := by
        intro h0
        have h30 : (3 : E) = 0 := by
          have := congrArg (algebraMap (𝓞 E) E) hc₃
          simpa [h0] using this.symm
        norm_num at h30
      let c_unit : Eˣ := Units.mk0 (c₃ : E) hc₃_ne
      have hc_prod : c_unit.val * star c_unit.val = 3 := by
        have := congrArg (algebraMap (𝓞 E) E) hc₃
        simpa [c_unit, map_ofNat] using this
      refine ⟨c_unit, ?_, fun w hw2 ↦ ?_⟩
      · rw [hc_prod, map_ofNat]
        have h_eq : (κ.val.val * 3 - 1) * (stdLattice.half * stdLattice.half) =
            3 * ((κ.val.val - 3) * (stdLattice.half * stdLattice.half)) + 2 := by
          linear_combination 2 * h_four_half
        have h2_mem : (2 : 𝔸f E) ∈ Ô E := by
          rw [show (2 : 𝔸f E) = 1 + 1 by norm_num]
          exact (Ô E).add_mem (Ô E).one_mem (Ô E).one_mem
        have h3_mem : (3 : 𝔸f E) ∈ Ô E := by
          rw [show (3 : 𝔸f E) = 2 + 1 by norm_num]
          exact (Ô E).add_mem h2_mem (Ô E).one_mem
        rw [h_eq]
        exact (Ô E).add_mem ((Ô E).mul_mem h3_mem h3) h2_mem
      · rw [hc_prod, map_ofNat, finAdele_mul_apply, Valuation.map_mul, hκ_v1 w, one_mul]
        have h3_not : (3 : 𝓞 E) ∉ w.asIdeal := fun h3m ↦ by
          have h1m : (1 : 𝓞 E) ∈ w.asIdeal := by
            have hsub := w.asIdeal.sub_mem h3m hw2
            norm_num at hsub
            exact hsub
          exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1m isUnit_one)
        have h3_eq : (3 : LocField w) = algebraMap E (LocField w) ((3 : 𝓞 E) : E) := by
          rw [show ((3 : 𝓞 E) : E) = (3 : E) from map_ofNat _ 3, map_ofNat]
        change Valued.v (3 : LocField w) = 1
        rw [h3_eq, v_algebraMap_eq_intValuation]
        exact w.intValuation_eq_one_iff.2 h3_not
  -- Step 2: Strong approximation off `S_odd = {w | 2 ∉ w.asIdeal}` using `z = (c_κ * b_geom)⁻¹`.
  let S₂ : Set (FinPlace E) := {w | (2 : 𝓞 E) ∈ w.asIdeal}
  let S_odd : Set (FinPlace E) := {w | (2 : 𝓞 E) ∉ w.asIdeal}
  have hS_odd : S_odd.Nonempty := by
    have h3_not_unit : ¬ IsUnit (3 : 𝓞 E) := by
      intro hu
      have hn : IsUnit (Algebra.norm ℤ (3 : 𝓞 E)) := hu.map (Algebra.norm ℤ)
      have hnorm : Algebra.norm ℤ (3 : 𝓞 E) = 3 ^ Module.finrank ℤ (𝓞 E) := by
        simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (3 : ℤ)
      rw [hnorm] at hn
      have hgt : 1 < (3 : ℤ) ^ Module.finrank ℤ (𝓞 E) :=
        one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
      rcases Int.isUnit_iff.1 hn with h1 | h1 <;> omega
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span ({(3 : 𝓞 E)} : Set (𝓞 E)))
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
      have h3m : (3 : 𝓞 E) ∈ m := hm_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at h3m
      norm_num at h3m
    refine ⟨⟨m, hm_max.isPrime, hm_ne_bot⟩, fun h2m ↦ ?_⟩
    have h1m : (1 : 𝓞 E) ∈ m := by
      have hsub := m.sub_mem (hm_le (Ideal.subset_span rfl)) h2m
      norm_num at hsub
      exact hsub
    exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
  let z : (𝔸f E)ˣ := (principalIdele c_κ * b_geom)⁻¹
  let mask : 𝔸f E := idem S₂ * (stdLattice.half * stdLattice.half)
  let V₄ : Set (𝔸f E) := {t | mask * t ∈ Ô E}
  have hV₄_open : IsOpen V₄ := isOpen_Ô.preimage (continuous_const.mul continuous_id)
  let f_map : 𝔸 E → 𝔸f E := fun y ↦ algebraMap E (𝔸f E) π₀.val * y.2 * star y.2 - 1
  have hU_open : IsOpen (f_map ⁻¹' V₄) := hV₄_open.preimage (by fun_prop)
  have hU_ne : (f_map ⁻¹' V₄).Nonempty := by
    refine ⟨(0, z.val), ?_⟩
    change mask * (algebraMap E (𝔸f E) π₀.val * z.val * star z.val - 1) ∈ Ô E
    rw [mem_Ô]
    intro w
    by_cases hw2 : (2 : 𝓞 E) ∈ w.asIdeal
    · have hidem : idem S₂ w = 1 := by simp [S₂, hw2]
      have h_st_c : star (principalIdele c_κ).val = algebraMap E (𝔸f E) (star c_κ.val) :=
        congrArg Prod.snd (star_toAdele c_κ.val)
      have hz_prod : algebraMap E (𝔸f E) π₀.val * z.val * star z.val *
          (κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val)) = 1 := by
        have h_z_mul : z.val * star z.val *
            (algebraMap E (𝔸f E) (c_κ.val * star c_κ.val) * (b_geom.val * star b_geom.val)) = 1 := by
          have hz1 : z.val * (principalIdele c_κ).val * b_geom.val = 1 := by
            have h : (principalIdele c_κ * b_geom) * z = 1 := mul_inv_cancel (principalIdele c_κ * b_geom)
            have h' := congrArg Units.val h
            simp only [Units.val_mul, Units.val_one] at h'
            linear_combination h'
          have hz2 : star z.val * star (principalIdele c_κ).val * star b_geom.val = 1 := by
            simpa [star_mul'] using congrArg star hz1
          rw [map_mul, ← h_st_c]
          calc z.val * star z.val *
                ((principalIdele c_κ).val * star (principalIdele c_κ).val * (b_geom.val * star b_geom.val))
            _ = (z.val * (principalIdele c_κ).val * b_geom.val) *
                (star z.val * star (principalIdele c_κ).val * star b_geom.val) := by ring
            _ = 1 := by rw [hz1, hz2, mul_one]
        calc algebraMap E (𝔸f E) π₀.val * z.val * star z.val *
              (κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val))
          _ = z.val * star z.val *
              (algebraMap E (𝔸f E) (c_κ.val * star c_κ.val) *
                (κ.val.val * algebraMap E (𝔸f E) π₀.val)) := by ring
          _ = z.val * star z.val *
              (algebraMap E (𝔸f E) (c_κ.val * star c_κ.val) * (b_geom.val * star b_geom.val)) := by
              rw [h_norm]
          _ = 1 := h_z_mul
      have h_sub_eq : (algebraMap E (𝔸f E) π₀.val * z.val * star z.val - 1) *
            (κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val)) =
          -(κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val) - 1) := by
        linear_combination hz_prod
      have h_mul_eq :
          (mask * (algebraMap E (𝔸f E) π₀.val * z.val * star z.val - 1)) w *
            (κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val)) w =
          -(((κ.val.val * algebraMap E (𝔸f E) (c_κ.val * star c_κ.val) - 1) *
            (stdLattice.half * stdLattice.half) : 𝔸f E) w) := by
        have h_eval := congrArg (fun t : 𝔸f E ↦ (mask * t) w) h_sub_eq
        simp only [mask, finAdele_mul_apply, hidem, one_mul, finAdele_neg_apply] at h_eval ⊢
        linear_combination h_eval
      have hv_prod := congrArg Valued.v h_mul_eq
      rw [Valuation.map_mul, hc_val_one w hw2, mul_one, Valuation.map_neg] at hv_prod
      rw [hv_prod]
      exact mem_Ô.1 hc_norm_mem w
    · have hidem : idem S₂ w = 0 := by simp [S₂, hw2]
      simp [mask, hidem]
  obtain ⟨⟨a, v⟩, hv_mem⟩ := (strong_approximation (E := E) hS_odd).exists_mem_open hU_open hU_ne
  let y_ad : 𝔸 E := toAdele a + Exchange.idemAdele S_odd * v
  have hy_mem : mask * (algebraMap E (𝔸f E) π₀.val * y_ad.2 * star y_ad.2 - 1) ∈ Ô E := hv_mem
  have h_y2_eq (w : FinPlace E) (hw : (2 : 𝓞 E) ∈ w.asIdeal) :
      y_ad.2 w = algebraMap E (LocField w) a := by
    have hnot : w ∉ S_odd := by simp [S_odd, hw]
    change (algebraMap E (𝔸f E) a) w + (Exchange.idemAdele S_odd).2 w * v.2 w = _
    have hidem : (Exchange.idemAdele S_odd).2 w = 0 := by
      change idem S_odd w = 0
      simp [S_odd, hw]
    rw [hidem, zero_mul, add_zero]
    rfl
  have h_y2_star_eq (w : FinPlace E) (hw : (2 : 𝓞 E) ∈ w.asIdeal) :
      (star y_ad.2) w = algebraMap E (LocField w) (star a) := by
    have hw_star : (2 : 𝓞 E) ∈ (star w).asIdeal := by
      change star (2 : 𝓞 E) ∈ w.asIdeal
      simpa only [star_ofNat] using hw
    rw [finAdele_star_apply, h_y2_eq (star w) hw_star]
    exact congrArg (fun t : 𝔸 E ↦ t.snd w) (star_toAdele a)
  let y₀ : E := π₀.val * a * star a
  have h_nat_alg (w : FinPlace E) (n : ℕ) :
      (n : LocField w) = algebraMap E (LocField w) ((n : 𝓞 E) : E) := by simp
  have hy₀_four (w : FinPlace E) (hw : (2 : 𝓞 E) ∈ w.asIdeal) :
      Valued.v (algebraMap E (LocField w) ((y₀ - 1) / 4)) ≤ 1 := by
    have h_le := mem_Ô.1 hy_mem w
    have hidem : idem S₂ w = 1 := by simp [S₂, hw]
    have h4w : (stdLattice.half * stdLattice.half : 𝔸f E) w = (4 : LocField w)⁻¹ := by
      have h1 : (4 : LocField w) * (stdLattice.half * stdLattice.half : 𝔸f E) w = 1 :=
        congrArg (fun t : 𝔸f E ↦ t w) h_four_half
      exact eq_inv_of_mul_eq_one_right h1
    have h_eq_w : (mask * (algebraMap E (𝔸f E) π₀.val * y_ad.2 * star y_ad.2 - 1)) w =
        algebraMap E (LocField w) ((y₀ - 1) / 4) := by
      simp only [mask, finAdele_mul_apply, hidem, one_mul, h4w, finAdele_sub_apply,
        h_y2_eq w hw, h_y2_star_eq w hw, y₀, map_div₀, map_sub, map_mul, map_one, map_ofNat]
      change (4 : LocField w)⁻¹ * (algebraMap E (LocField w) π₀.val *
        algebraMap E (LocField w) a * algebraMap E (LocField w) (star a) - 1) = _
      ring
    rwa [h_eq_w] at h_le
  have hy₀_two_le_one (w : FinPlace E) (hw : (2 : 𝓞 E) ∈ w.asIdeal) :
      Valued.v (algebraMap E (LocField w) y₀) ≤ 1 := by
    have h2_lt : Valued.v (2 : LocField w) < 1 := by
      rw [show (2 : LocField w) = ((2 : ℕ) : LocField w) from rfl, h_nat_alg w 2,
        v_algebraMap_eq_intValuation]
      exact (w.intValuation_lt_one_iff_mem (2 : 𝓞 E)).2 hw
    have h4_le : Valued.v (4 : LocField w) ≤ 1 := by
      have h4 : (4 : LocField w) = 2 * 2 := by norm_num
      rw [h4, map_mul]
      exact (mul_le_mul' h2_lt.le h2_lt.le).trans (by simp)
    have h_eq : algebraMap E (LocField w) y₀ =
        (4 : LocField w) * algebraMap E (LocField w) ((y₀ - 1) / 4) + 1 := by
      rw [map_div₀, map_sub, map_one, map_ofNat, mul_div_cancel₀ _ (by norm_num), sub_add_cancel]
    rw [h_eq]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul _ _ _).trans_le ((mul_le_mul' h4_le (hy₀_four w hw)).trans (by simp)))
      (by simp))
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h2_not_unit : ¬ IsUnit (2 : 𝓞 E) := by
      intro hu
      have hn : IsUnit (Algebra.norm ℤ (2 : 𝓞 E)) := hu.map (Algebra.norm ℤ)
      have hnorm : Algebra.norm ℤ (2 : 𝓞 E) = 2 ^ Module.finrank ℤ (𝓞 E) := by
        simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 E) (2 : ℤ)
      rw [hnorm] at hn
      have hgt : 1 < (2 : ℤ) ^ Module.finrank ℤ (𝓞 E) :=
        one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
      rcases Int.isUnit_iff.1 hn with h1 | h1 <;> omega
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span ({(2 : 𝓞 E)} : Set (𝓞 E)))
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
      have h2m : (2 : 𝓞 E) ∈ m := hm_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at h2m
      norm_num at h2m
    let w₂ : FinPlace E := ⟨m, hm_max.isPrime, hm_ne_bot⟩
    have hw₂ : (2 : 𝓞 E) ∈ w₂.asIdeal := hm_le (Ideal.subset_span rfl)
    have hle := hy₀_four w₂ hw₂
    have hy₀_zero : y₀ = 0 := by simp [y₀, ha0]
    rw [hy₀_zero, zero_sub, neg_div, map_neg, Valuation.map_neg, map_div₀, map_one, map_ofNat,
      one_div, map_inv₀] at hle
    have h2_lt : Valued.v (2 : LocField w₂) < 1 := by
      rw [show (2 : LocField w₂) = ((2 : ℕ) : LocField w₂) from rfl, h_nat_alg w₂ 2,
        v_algebraMap_eq_intValuation]
      exact (w₂.intValuation_lt_one_iff_mem (2 : 𝓞 E)).2 hw₂
    have h4_lt : Valued.v (4 : LocField w₂) < 1 := by
      have h4 : (4 : LocField w₂) = 2 * 2 := by norm_num
      rw [h4, map_mul]
      calc Valued.v (2 : LocField w₂) * Valued.v (2 : LocField w₂)
        _ ≤ 1 * Valued.v (2 : LocField w₂) := mul_le_mul' h2_lt.le le_rfl
        _ = Valued.v (2 : LocField w₂) := one_mul _
        _ < 1 := h2_lt
    have h4_ne : Valued.v (4 : LocField w₂) ≠ 0 := by simp
    exact not_lt_of_ge hle (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h4_ne, h4_lt⟩)
  have hy₀_ne : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero π₀.ne_zero ha_ne) (star_ne_zero.2 ha_ne)
  -- Step 3: Clear odd-prime denominators with an odd integer `M` (automatically `4 ∣ M ^ 2 - 1`).
  let y₀_unit : Eˣ := Units.mk0 y₀ hy₀_ne
  have h_fin_den : {w : FinPlace E | 1 < Valued.v (algebraMap E (LocField w) y₀)}.Finite :=
    (finite_setOf_valued_val_ne_one (principalIdele y₀_unit)).subset fun _ hw ↦ ne_of_gt hw
  let S_den : Finset (FinPlace E) := h_fin_den.toFinset
  have h_odd_norm (w : FinPlace E) (hw : w ∈ S_den) : Odd (Ideal.absNorm w.asIdeal) := by
    have h_not2 : (2 : 𝓞 E) ∉ w.asIdeal := fun h2 ↦
      not_lt_of_ge (hy₀_two_le_one w h2) (h_fin_den.mem_toFinset.1 hw)
    have h_fin_q : Finite (𝓞 E ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    let : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
    have : w.asIdeal.IsMaximal := w.isMaximal
    let p : ℕ := ringChar (𝓞 E ⧸ w.asIdeal)
    obtain ⟨k_e, hp_prime, hcard⟩ := FiniteField.card (𝓞 E ⧸ w.asIdeal) p
    have h_abs : Ideal.absNorm w.asIdeal = p ^ (k_e : ℕ) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    have hp_ne2 : p ≠ 2 := fun hp2 ↦ by
      have : CharP (𝓞 E ⧸ w.asIdeal) 2 := hp2 ▸ ringChar.charP _
      have h0 : ((2 : ℕ) : 𝓞 E ⧸ w.asIdeal) = 0 := CharP.cast_eq_zero _ 2
      exact h_not2 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_ofNat (Ideal.Quotient.mk w.asIdeal) 2).trans h0))
    rw [h_abs]
    exact (hp_prime.odd_of_ne_two hp_ne2).pow
  let k_exp (w : FinPlace E) : ℕ := (Valued.v (algebraMap E (LocField w) y₀)).log.toNat
  let M : ℕ := ∏ w ∈ S_den, (Ideal.absNorm w.asIdeal) ^ k_exp w
  have hM_odd : Odd M :=
    Finset.prod_induction (p := Odd) _ (fun _ _ ha hb ↦ ha.mul hb) odd_one fun w hw ↦
      (h_odd_norm w hw).pow
  have hM_ne : M ≠ 0 := by obtain ⟨t, ht⟩ := hM_odd; omega
  let a_final : Eˣ := Units.mk0 ((M : E) * a) (mul_ne_zero (Nat.cast_ne_zero.2 hM_ne) ha_ne)
  let π_val : E := (M : E) ^ 2 * y₀
  have hv_M_le (w : FinPlace E) : Valued.v (M : LocField w) ≤ 1 := by
    rw [h_nat_alg w M, v_algebraMap_eq_intValuation]
    exact w.intValuation_le_one _
  have hv_π_le_one (w : FinPlace E) : Valued.v (algebraMap E (LocField w) π_val) ≤ 1 := by
    rw [show π_val = (M : E) ^ 2 * y₀ from rfl, map_mul, map_pow, map_natCast, map_mul, map_pow]
    by_cases hw : w ∈ S_den
    · obtain ⟨c, hc⟩ : (Ideal.absNorm w.asIdeal) ^ k_exp w ∣ M := Finset.dvd_prod_of_mem _ hw
      have h_ab_lt : Valued.v (Ideal.absNorm w.asIdeal : LocField w) ≤ WithZero.exp (-1 : ℤ) := by
        rw [h_nat_alg w (Ideal.absNorm w.asIdeal), v_algebraMap_eq_intValuation]
        exact (w.intValuation_le_pow_iff_mem _ 1).2 (by simpa using Ideal.absNorm_mem w.asIdeal)
      have h_M_bd : Valued.v (M : LocField w) ≤ WithZero.exp (-(k_exp w : ℤ)) := by
        rw [hc, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
        have hc_le : Valued.v (c : LocField w) ≤ 1 := by
          rw [h_nat_alg w c, v_algebraMap_eq_intValuation]
          exact w.intValuation_le_one _
        calc Valued.v (Ideal.absNorm w.asIdeal : LocField w) ^ k_exp w * Valued.v (c : LocField w)
          _ ≤ WithZero.exp (-1 : ℤ) ^ k_exp w * 1 :=
              mul_le_mul' (pow_le_pow_left' h_ab_lt _) hc_le
          _ = WithZero.exp (-(k_exp w : ℤ)) := by
              rw [mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]
      have hy_gt : 1 < Valued.v (algebraMap E (LocField w) y₀) := h_fin_den.mem_toFinset.1 hw
      have hy_eq : Valued.v (algebraMap E (LocField w) y₀) = WithZero.exp (k_exp w : ℤ) := by
        have hy_ne0 : Valued.v (algebraMap E (LocField w) y₀) ≠ 0 := (zero_lt_one.trans hy_gt).ne'
        have h_log_pos : 0 ≤ (Valued.v (algebraMap E (LocField w) y₀)).log := by
          have h1 : WithZero.exp (0 : ℤ) < WithZero.exp (Valued.v (algebraMap E (LocField w) y₀)).log := by
            rw [WithZero.exp_zero, WithZero.exp_log hy_ne0]; exact hy_gt
          exact (WithZero.exp_lt_exp.1 h1).le
        rw [← WithZero.exp_log hy_ne0]
        congr 1
        exact (Int.toNat_of_nonneg h_log_pos).symm
      calc Valued.v (M : LocField w) ^ 2 * Valued.v (algebraMap E (LocField w) y₀)
        _ ≤ Valued.v (M : LocField w) * Valued.v (algebraMap E (LocField w) y₀) := by
            rw [sq]; exact mul_le_mul' (mul_le_of_le_one_left bot_le (hv_M_le w)) le_rfl
        _ ≤ WithZero.exp (-(k_exp w : ℤ)) * WithZero.exp (k_exp w : ℤ) := by
            rw [hy_eq]; exact mul_le_mul' h_M_bd le_rfl
        _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    · have hy_le : Valued.v (algebraMap E (LocField w) y₀) ≤ 1 :=
        not_lt.1 fun hgt ↦ hw (h_fin_den.mem_toFinset.2 hgt)
      exact (mul_le_mul' (pow_le_pow_left' (hv_M_le w) 2) hy_le).trans (by simp)
  let π_γ : 𝓞 E := ⟨π_val, algebraMap_mem_Ô.1 (mem_Ô.2 hv_π_le_one)⟩
  have hπ_eq : (π_γ : E) = π₀.val * a_final.val * star a_final.val := by
    change (M : E) ^ 2 * (π₀.val * a * star a) = π₀.val * ((M : E) * a) * star ((M : E) * a)
    simp only [star_mul, star_natCast]
    ring
  have hπ_real : star (π_γ : E) = (π_γ : E) := by
    rw [hπ_eq]
    simp only [star_mul, star_star, hπ₀_real]
    ring
  have hπ_four : (4 : 𝓞 E) ∣ π_γ - 1 := by
    have h_div4_int : IsIntegral ℤ ((π_val - 1) / 4) := by
      refine algebraMap_mem_Ô.1 (mem_Ô.2 fun w ↦ ?_)
      change Valued.v (algebraMap E (LocField w) ((π_val - 1) / 4)) ≤ 1
      by_cases hw2 : (2 : 𝓞 E) ∈ w.asIdeal
      · obtain ⟨t, ht⟩ := hM_odd
        have hM2_sub : ((M : E) ^ 2 - 1) / 4 = ((t * (t + 1) : ℕ) : E) := by
          have h_nat : M ^ 2 = 1 + 4 * (t * (t + 1)) := by rw [ht]; ring
          have h_cast : (M : E) ^ 2 = 1 + 4 * ((t * (t + 1) : ℕ) : E) := by exact_mod_cast h_nat
          rw [h_cast, add_sub_cancel_left, mul_div_cancel_left₀ _ (by norm_num)]
        have h_decomp : (π_val - 1) / 4 =
            (M : E) ^ 2 * ((y₀ - 1) / 4) + ((M : E) ^ 2 - 1) / 4 := by
          change ((M : E) ^ 2 * y₀ - 1) / 4 = _; ring
        rw [h_decomp, hM2_sub, map_add, map_mul, map_pow, map_natCast, map_natCast]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [map_mul, map_pow]
          exact (mul_le_mul' (pow_le_pow_left' (hv_M_le w) 2) (hy₀_four w hw2)).trans (by simp)
        · rw [h_nat_alg w (t * (t + 1)), v_algebraMap_eq_intValuation]
          exact w.intValuation_le_one _
      · have h2_val : Valued.v (2 : LocField w) = 1 := by
          rw [show (2 : LocField w) = ((2 : ℕ) : LocField w) from rfl, h_nat_alg w 2,
            v_algebraMap_eq_intValuation]
          exact w.intValuation_eq_one_iff.2 hw2
        have h4_val : Valued.v (4 : LocField w) = 1 := by
          have h4 : (4 : LocField w) = 2 * 2 := by norm_num
          rw [h4, map_mul, h2_val, one_mul]
        rw [map_div₀, map_sub, map_one, map_ofNat, map_div₀, h4_val, div_one]
        exact (Valuation.map_sub _ _ _).trans (max_le (hv_π_le_one w) (by simp))
    refine ⟨⟨(π_val - 1) / 4, h_div4_int⟩, Subtype.ext ?_⟩
    change π_val - 1 = 4 * ((π_val - 1) / 4)
    ring
  exact ⟨a_final, π_γ, hπ_eq, hπ_real, hπ_four⟩

/-- Internal builder: turns any mod-4 actual-class rescaling `(a, π_γ)` on `P.E s` into a complete
`WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)` for ANY place embedding `(Φ', hmk')`
related to `Φ` by `(σ, e, he)` (`∀ v x, σ (Φ v x) = Φ' (e v) x`), together with BOTH
Heisenberg self-dual character transport (`h_sd`, eq. (2)) and signed semicharacter transport
(`h_semi`, eq. (3a)). Using an explicit `(Φ', hmk')` lets `σ` and `conjAut σ` share the
definitionally identical target type `WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩` (`two-target-check.md` Gap G4). -/
private lemma exists_weilData_actualClass_of_modFour {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ) (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : InfinitePlace (P.E s) ≃ InfinitePlace (P.E s))
    (he : ∀ (v : InfinitePlace (P.E s)) (x : P.E s), σ (Φ v x) = Φ' (e v) x)
    {π₀ : (P.E s)ˣ} {b_geom : (𝔸f (P.E s))ˣ} {κ : (Ô (P.E s))ˣ}
    (hψ_σ : ∀ z : 𝔸f (P.E s), σ (ψf (P.E s) z) = ψf (P.E s) (κ.val.val * z))
    (h_norm : b_geom.val * star b_geom.val = κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) π₀.val)
    (h_im : ∀ w : InfinitePlace (P.E s),
      0 < (Φ' w (π₀⁻¹.val * algebraMap P.F (P.E s) P.j₀)).im)
    {a : (P.E s)ˣ} {π_γ : 𝓞 (P.E s)}
    (hπ_eq : (π_γ : P.E s) = π₀.val * a.val * star a.val)
    (hπ_real : star (π_γ : P.E s) = (π_γ : P.E s))
    (hπ_four : (4 : 𝓞 (P.E s)) ∣ π_γ - 1)
    (b_σ : (Ô (P.E s))ˣ) :
    let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
    ∃ W : WeilData E',
      @WeilData.j _ _ _ W = (π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      @WeilData.α _ _ _ W =
        (Units.map (Ô (P.E s)).subtype.toMonoidHom b_σ)⁻¹ *
          (principalIdele a * b_geom) * P.α s ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) =
          @stdLattice.selfDualAddChar E' _ _ W (b_σ.val.val * star b_σ.val.val * z)) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)),
        x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) =
            @stdLattice.semichar E' n _ _ W _ (b_σ.val.val • x)) := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  let : HasPrimitiveRoot5040 E' := (inferInstance : HasPrimitiveRoot5040 (P.E s))
  let : SplittingChar E' := (nonempty_splittingChar_of_placeEmbedding P s σ Φ' hmk' e he).some
  let b_geom' : (𝔸f (P.E s))ˣ := principalIdele a * b_geom
  let b_σ_af : (𝔸f (P.E s))ˣ := Units.map (Ô (P.E s)).subtype.toMonoidHom b_σ
  let j' : E' := (π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀
  let α' : (𝔸f E')ˣ := b_σ_af⁻¹ * b_geom' * P.α s
  have hπ_ne : (π_γ : P.E s) ≠ 0 := by
    rw [hπ_eq]
    exact mul_ne_zero (mul_ne_zero π₀.ne_zero a.ne_zero) (star_ne_zero.2 a.ne_zero)
  have h_bgeom'_norm : b_geom'.val * star b_geom'.val =
      κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s) := by
    have h_st_a : star (principalIdele a).val = algebraMap (P.E s) (𝔸f (P.E s)) (star a.val) :=
      congrArg Prod.snd (star_toAdele a.val)
    calc b_geom'.val * star b_geom'.val
      _ = ((principalIdele a).val * star (principalIdele a).val) * (b_geom.val * star b_geom.val) := by
          simp only [b_geom', Units.val_mul, star_mul']; ring
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) a.val * algebraMap (P.E s) (𝔸f (P.E s)) (star a.val)) *
            (κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) π₀.val) := by
          rw [h_st_a, h_norm]; rfl
      _ = κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π₀.val * a.val * star a.val) := by
          rw [map_mul, map_mul]; ring
      _ = κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s) := by rw [hπ_eq]
  have hv_unit_one (u : (Ô (P.E s))ˣ) (w : FinPlace (P.E s)) : Valued.v (u.val.val w) = 1 := by
    have hle1 : Valued.v (u.val.val w) ≤ 1 := mem_Ô.1 u.val.2 w
    have hle2 : Valued.v (u⁻¹.val.val w) ≤ 1 := mem_Ô.1 u⁻¹.val.2 w
    have hprod : Valued.v (u.val.val w) * Valued.v (u⁻¹.val.val w) = 1 := by
      have h1 : (u.val.val * u⁻¹.val.val) w = 1 := by rw [← Subring.coe_mul, u.mul_inv]; rfl
      rw [← Valuation.map_mul, ← finAdele_mul_apply, h1, Valuation.map_one]
    refine le_antisymm hle1 ?_
    have := mul_le_mul' (le_refl (Valued.v (u.val.val w))) hle2
    rwa [hprod, mul_one] at this
  have h_j_alpha_eq :
      algebraMap (P.E s) (𝔸f (P.E s)) ((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) *
          (b_σ_af⁻¹ * b_geom' * P.α s).val * star (b_σ_af⁻¹ * b_geom' * P.α s).val =
        (b_σ_af⁻¹.val * star b_σ_af⁻¹.val) *
          (κ.val.val * (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) *
            (P.α s).val * star (P.α s).val)) := by
    have hπ_inv : algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s)⁻¹ *
        algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hπ_ne, map_one]
    calc algebraMap (P.E s) (𝔸f (P.E s)) ((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) *
          (b_σ_af⁻¹ * b_geom' * P.α s).val * star (b_σ_af⁻¹ * b_geom' * P.α s).val
      _ = (b_σ_af⁻¹.val * star b_σ_af⁻¹.val) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s)⁻¹ * (b_geom'.val * star b_geom'.val)) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) *
              (P.α s).val * star (P.α s).val) := by
          simp only [map_mul, Units.val_mul, star_mul']; ring
      _ = (b_σ_af⁻¹.val * star b_σ_af⁻¹.val) *
            (κ.val.val * (algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s)⁻¹ *
              algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s))) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) *
              (P.α s).val * star (P.α s).val) := by
          rw [h_bgeom'_norm]; ring
      _ = _ := by rw [hπ_inv, mul_one]; ring
  have h_self_dual (w : FinPlace E') :
      Valued.v ((algebraMap E' (𝔸f E') j' * α'.val * star α'.val) w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E')) : ℤ) := by
    let w₀ : FinPlace (P.E s) := w
    change Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) ((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) *
        (b_σ_af⁻¹ * b_geom' * P.α s).val * star (b_σ_af⁻¹ * b_geom' * P.α s).val) w₀) = _
    rw [h_j_alpha_eq, finAdele_mul_apply, finAdele_mul_apply, finAdele_mul_apply,
      Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      P.v_neg_inv_rEInt_mul_alpha_mul_star w₀, hv_unit_one κ w₀, one_mul]
    have hb_v1 : Valued.v (b_σ_af⁻¹.val w₀) = 1 := hv_unit_one b_σ⁻¹ w₀
    have hb_st_v1 : Valued.v ((star b_σ_af⁻¹.val) w₀) = 1 := by
      rw [finAdele_star_apply, v_conjLoc]
      exact hv_unit_one b_σ⁻¹ (star w₀)
    rw [hb_v1, hb_st_v1, one_mul, one_mul]
    rfl
  have h_im_j' (w : InfinitePlace E') :
      0 < (@PlaceEmbedding.Φ E' _ inferInstance w j').im := by
    let w₀ : InfinitePlace (P.E s) := w
    change 0 < (Φ' w₀ ((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im
    have h_aa : Φ' w₀ (a.val * star a.val) = ((‖Φ' w₀ a.val‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_star_complex, Complex.star_def, Complex.mul_conj']
      simp only [Complex.ofReal_pow]
    have h_eq : Φ' w₀ ((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) =
        (((‖Φ' w₀ a.val‖ ^ 2)⁻¹ : ℝ) : ℂ) * Φ' w₀ (π₀⁻¹.val * algebraMap P.F (P.E s) P.j₀) := by
      have h_inv_eq : (π_γ : P.E s)⁻¹ = (a.val * star a.val)⁻¹ * π₀⁻¹.val := by
        rw [hπ_eq]
        have : π₀.val * a.val * star a.val = π₀.val * (a.val * star a.val) := by ring
        rw [this, mul_inv, Units.val_inv_eq_inv_val, mul_comm]
      rw [h_inv_eq, mul_assoc, map_mul, map_inv₀, h_aa]
      simp
    rw [h_eq, Complex.im_ofReal_mul]
    have ha_pos : 0 < ‖Φ' w₀ a.val‖ := norm_pos_iff.2 ((map_ne_zero_iff (Φ' w₀) (Φ' w₀).injective).2 a.ne_zero)
    exact mul_pos (inv_pos.2 (pow_pos ha_pos 2)) (h_im w₀)
  have h_traceOne : IsIntegral ℤ ((1 - j'⁻¹) / 2) := by
    obtain ⟨q₄, hq₄⟩ := hπ_four
    have hq_val : ((π_γ : P.E s) - 1) = 2 * ((2 * q₄ : 𝓞 (P.E s)) : P.E s) := by
      have h1 := congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) hq₄
      simp only [map_sub, map_one, map_mul, map_ofNat] at h1 ⊢
      linear_combination h1
    let j0' : P.E s := (π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀
    have hj0'_inv : j0'⁻¹ = -((π_γ : P.E s) * algebraMap P.F (P.E s) P.rF) := by
      simp only [j0', mul_inv, inv_inv, Parameters.j₀, map_neg, map_inv₀, inv_neg]; ring
    have h_eq : (1 - j0'⁻¹) / 2 =
        (P.betaFInE s : P.E s) + ((2 * q₄ : 𝓞 (P.E s)) : P.E s) * (P.rEInt s : P.E s) := by
      rw [hj0'_inv, sub_neg_eq_add]
      have h_beta : (P.betaFInE s : P.E s) = (1 + algebraMap P.F (P.E s) P.rF) / 2 := by
        change algebraMap P.F (P.E s) ((1 + P.rF) / 2) = _
        simp [map_div₀, map_add, map_one, map_ofNat]
      rw [h_beta, P.coe_rEInt, eq_add_of_sub_eq' hq_val]; ring
    have h_int : IsIntegral ℤ ((1 - j0'⁻¹) / 2) := by
      rw [h_eq]
      exact (isIntegral_coe (P.betaFInE s)).add ((isIntegral_coe (2 * q₄)).mul (isIntegral_coe (P.rEInt s)))
    exact h_int
  let W : WeilData E' := {
    j := j'
    star_j := by
      change star ((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) =
        -((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀)
      rw [star_mul', star_inv₀, hπ_real, ← map_star_CM, P.star_j₀, map_neg, mul_neg, mul_comm]
    im_pos := h_im_j'
    α := α'
    self_dual := h_self_dual
    isIntegral_traceOne := h_traceOne
    υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }
  have h_sd (z : 𝔸f (P.E s)) :
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W (b_σ.val.val * star b_σ.val.val * z) := by
    rw [stdLattice.selfDualAddChar_apply, hψ_σ]
    change (ψf (P.E s) (κ.val.val * (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) *
        (P.α s).val * star (P.α s).val * z)) : ℂ) =
      (ψf (P.E s) (algebraMap (P.E s) (𝔸f (P.E s)) ((π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀) *
        (b_σ_af⁻¹ * b_geom' * P.α s).val * star (b_σ_af⁻¹ * b_geom' * P.α s).val *
        (b_σ.val.val * star b_σ.val.val * z)) : ℂ)
    congr 2
    rw [h_j_alpha_eq]
    have hb_inv_mul : b_σ_af⁻¹.val * b_σ.val.val = 1 := b_σ_af.inv_mul
    have hb_st_inv_mul : star b_σ_af⁻¹.val * star b_σ.val.val = 1 := by
      rw [← star_mul', hb_inv_mul, star_one]
    calc κ.val.val * (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) *
          (P.α s).val * star (P.α s).val * z)
      _ = (b_σ_af⁻¹.val * b_σ.val.val) * (star b_σ_af⁻¹.val * star b_σ.val.val) *
            (κ.val.val * (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) P.j₀) *
              (P.α s).val * star (P.α s).val * z)) := by
          rw [hb_inv_mul, hb_st_inv_mul, one_mul, one_mul]
      _ = _ := by ring
  have h_semi {n : Type} [Fintype n] (x : n → 𝔸f (P.E s))
      (hx : x ∈ stdLattice (P.E s) n) :
      σ (stdLattice.semichar (E := P.E s) x) =
        @stdLattice.semichar E' n _ _ W _ (b_σ.val.val • x) := by
    classical
    let : WeilData E' := W
    obtain ⟨q₄, hq₄⟩ := hπ_four
    have hq_mem : algebraMap (P.E s) (𝔸f (P.E s)) (q₄ : P.E s) ∈ Ô (P.E s) :=
      algebraMap_mem_Ô.2 (isIntegral_coe q₄)
    have hπ_sub : algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s) - 1 =
        4 * algebraMap (P.E s) (𝔸f (P.E s)) (q₄ : P.E s) := by
      have h1 := congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) hq₄
      simp only [map_sub, map_one, map_mul, map_ofNat] at h1
      have h2 := congrArg (algebraMap (P.E s) (𝔸f (P.E s))) h1
      simpa only [map_sub, map_one, map_mul, map_ofNat] using h2
    have h_diff (w : FinPlace (P.E s)) :
        Valued.v (((WeilData.α (E := P.E s)).val * star (WeilData.α (E := P.E s)).val) w) ≤
          WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by
      have hj_le : Valued.v (algebraMap (P.E s) (LocField w) (-(P.rEInt s : P.E s))) ≤ 1 := by
        rw [map_neg, Valuation.map_neg, v_algebraMap_eq_intValuation]
        exact w.intValuation_le_one (P.rEInt s)
      have hj_eq : algebraMap P.F (P.E s) P.j₀ = (-(P.rEInt s : P.E s))⁻¹ := by
        rw [Parameters.j₀, map_neg, map_inv₀, P.coe_rEInt, inv_neg]
      have hj_ge : 1 ≤ Valued.v (algebraMap (P.E s) (LocField w) (algebraMap P.F (P.E s) P.j₀)) := by
        rw [hj_eq, map_inv₀, map_inv₀]
        have hne : Valued.v (algebraMap (P.E s) (LocField w) (-(P.rEInt s : P.E s))) ≠ 0 := by
          simp [P.coe_rEInt, P.rF_ne_zero]
        exact one_le_inv_iff₀.2 ⟨zero_lt_iff.2 hne, hj_le⟩
      have h_prod := P.v_neg_inv_rEInt_mul_alpha_mul_star w
      rw [finAdele_mul_apply, finAdele_mul_apply, Valuation.map_mul, Valuation.map_mul,
        mul_assoc] at h_prod
      calc Valued.v (((P.α s).val * star (P.α s).val) w)
        _ = 1 * (Valued.v ((P.α s).val w) * Valued.v ((star (P.α s).val) w)) := by
            rw [finAdele_mul_apply, Valuation.map_mul, one_mul]
        _ ≤ Valued.v (algebraMap (P.E s) (LocField w) (algebraMap P.F (P.E s) P.j₀)) *
              (Valued.v ((P.α s).val w) * Valued.v ((star (P.α s).val) w)) :=
            mul_le_mul_of_nonneg_right hj_ge bot_le
        _ = WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := h_prod
    have h_b_eq :
        (show 𝔸f (P.E s) from (@WeilData.α E' _ _ W)⁻¹.val) * b_geom'.val *
          (WeilData.α (E := P.E s)).val = b_σ.val.val := by
      change (b_σ_af⁻¹ * b_geom' * P.α s)⁻¹.val * b_geom'.val * (P.α s).val = b_σ.val.val
      simp only [mul_inv_rev, inv_inv, Units.val_mul]
      calc ((P.α s)⁻¹.val * (b_geom'⁻¹.val * b_σ_af.val)) * b_geom'.val * (P.α s).val
        _ = b_σ_af.val * (b_geom'⁻¹.val * b_geom'.val) * ((P.α s)⁻¹.val * (P.α s).val) := by ring
        _ = b_σ.val.val := by rw [b_geom'.inv_mul, (P.α s).inv_mul, mul_one, mul_one]; rfl
    have h_res := map_semichar_of_actualClass_tate (E := P.E s) (n := n)
      ⟨Φ', hmk'⟩ (σ := (σ : ℂ →+* ℂ))
      (κ := κ.val.val) (q_int := algebraMap (P.E s) (𝔸f (P.E s)) (q₄ : P.E s))
      (π_γ := algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s)) (b_geom := b_geom')
      κ.val.2 hq_mem hπ_sub hψ_σ h_bgeom'_norm h_diff hx
    simpa only [h_b_eq, RingEquiv.coe_toRingHom] using h_res
  exact ⟨W, rfl, rfl, h_sd, h_semi⟩

/-- **Unconditional single-stage actual-class `WeilData` + Heisenberg & signed semicharacter
transport with `b_σ = 1` fixed explicitly (`lower-supplier-joins.md` §1 eq. (3);
`two-target-check.md` Gaps G2 & G4; `lead-c 22:45 UTC`):**
For EVERY totally real `k`, `P : Parameters k`, stage `s : ℕ`, `σ : ℂ ≃+* ℂ`, ANY place embedding
`(Φ', hmk')` compatible with `σ` (`∀ v x, σ (Φ v x) = Φ' (e v) x`), and ANY actual
Tate–Deligne–Langlands transport presentation `(π₀, b_geom, κ)`, unconditionally constructs a
rescaling `a : (P.E s)ˣ`, star-fixed `π_γ : 𝓞 (P.E s)` with `(4 : 𝓞 (P.E s)) ∣ π_γ - 1`, and a
COMPLETE Lean `WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)` in the EXACT transport class
with `b_σ = 1` (`W.α = (principalIdele a * b_geom) * P.α s`) satisfying BOTH `h_sd` and `h_semi`.
Note: the finite-family `Γ` wrapper `exists_stageUniform_actualClass_weilData_conjBy` is strictly
superseded by the unconditional base-field supplier `exists_explicit_stageUniform_actualClass_weilData_conjBy`. -/
theorem exists_actualClass_weilData_conjBy {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ) (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : InfinitePlace (P.E s) ≃ InfinitePlace (P.E s))
    (he : ∀ (v : InfinitePlace (P.E s)) (x : P.E s), σ (Φ v x) = Φ' (e v) x)
    {π₀ : (P.E s)ˣ} {b_geom : (𝔸f (P.E s))ˣ} {κ : (Ô (P.E s))ˣ}
    (hψ_σ : ∀ z : 𝔸f (P.E s), σ (ψf (P.E s) z) = ψf (P.E s) (κ.val.val * z))
    (h_norm : b_geom.val * star b_geom.val = κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) π₀.val)
    (h_im : ∀ w : InfinitePlace (P.E s),
      0 < (Φ' w (π₀⁻¹.val * algebraMap P.F (P.E s) P.j₀)).im) :
    let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
    ∃ (a : (P.E s)ˣ) (π_γ : 𝓞 (P.E s)) (W : WeilData E'),
      (π_γ : P.E s) = π₀.val * a.val * star a.val ∧
      star (π_γ : P.E s) = (π_γ : P.E s) ∧
      (4 : 𝓞 (P.E s)) ∣ π_γ - 1 ∧
      @WeilData.j _ _ _ W = (π_γ : P.E s)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      @WeilData.α _ _ _ W = (principalIdele a * b_geom) * P.α s ∧
      (principalIdele a * b_geom).val * star (principalIdele a * b_geom).val =
        κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s) ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)),
        x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) := by
  obtain ⟨a, π_γ, hπ_eq, hπ_real, hπ_four⟩ :=
    exists_actualClass_modFour_rescale (E := P.E s) hψ_σ h_norm
  obtain ⟨W, hW_j, hW_α, h_sd, h_semi⟩ :=
    exists_weilData_actualClass_of_modFour P s σ Φ' hmk' e he hψ_σ h_norm h_im hπ_eq hπ_real hπ_four 1
  simp only [map_one, inv_one, one_mul, Units.val_one, OneMemClass.coe_one, star_one, one_smul] at hW_α h_sd h_semi
  have h_fnorm : (principalIdele a * b_geom).val * star (principalIdele a * b_geom).val =
      κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s) := by
    have h_st_a : star (principalIdele a).val = algebraMap (P.E s) (𝔸f (P.E s)) (star a.val) :=
      congrArg Prod.snd (star_toAdele a.val)
    calc (principalIdele a * b_geom).val * star (principalIdele a * b_geom).val
      _ = ((principalIdele a).val * star (principalIdele a).val) * (b_geom.val * star b_geom.val) := by
          simp only [Units.val_mul, star_mul']; ring
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) a.val * algebraMap (P.E s) (𝔸f (P.E s)) (star a.val)) *
            (κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) π₀.val) := by rw [h_st_a, h_norm]; rfl
      _ = κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π₀.val * a.val * star a.val) := by
          rw [map_mul, map_mul]; ring
      _ = κ.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π_γ : P.E s) := by rw [hπ_eq]
  exact ⟨a, π_γ, W, hπ_eq, hπ_real, hπ_four, hW_j, hW_α, h_fnorm, h_sd, h_semi⟩

/-! ### Explicit Minkowski actual-class bound & stage-uniform base-field supplier (`actual-conjugate-presentation-verification.md` §§2–4 eqs. (3)–(9); `lower-supplier-joins.md` §§1–2; GoldbachResearch PR 1501; `lead-c 22:45 UTC`) -/

/-- Algebraic descent of star-fixed mod-4 integers from `P.F = k(√−δ)` to `𝓞 k`
(`lower-supplier-joins.md` §2): since `P.F / k` is quadratic CM over totally real `k`, any
star-fixed `x : 𝓞 P.F` with `(4 : 𝓞 P.F) ∣ x - 1` descends uniquely to `x_k : 𝓞 k` with
`algebraMap (𝓞 k) (𝓞 P.F) x_k = x` and `(4 : 𝓞 k) ∣ x_k - 1`. -/
lemma exists_k_int_of_star_eq_in_F {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k)
    {x : 𝓞 P.F} (hx_real : star (x : P.F) = (x : P.F))
    (hx_four : (4 : 𝓞 P.F) ∣ x - 1) :
    ∃ x_k : 𝓞 k,
      algebraMap (𝓞 k) (𝓞 P.F) x_k = x ∧
      (4 : 𝓞 k) ∣ x_k - 1 := by
  have h_star_k (c : k) : star (algebraMap k P.F c) = algebraMap k P.F c := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace P.F))
    apply w.embedding.injective
    rw [map_star_complex]
    exact congrArg (fun f : k →+* ℂ ↦ f c)
      (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal
        (w.embedding.comp (algebraMap k P.F))))
  have h_li : LinearIndependent k ![1, P.rF] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hg
    have hg_star : algebraMap k P.F (g 0) - algebraMap k P.F (g 1) * P.rF = 0 := by
      have h1 := congrArg star hg
      rw [star_add, star_zero, star_mul', h_star_k, h_star_k, P.star_rF] at h1
      linear_combination h1
    have h0 : (2 : P.F) * algebraMap k P.F (g 0) = 0 := by linear_combination hg + hg_star
    have hg0 : g 0 = 0 :=
      (map_eq_zero_iff (algebraMap k P.F) (algebraMap k P.F).injective).1
        ((mul_eq_zero.1 h0).resolve_left (by norm_num))
    have h1 : algebraMap k P.F (g 1) * P.rF = 0 := by rw [hg0, map_zero, zero_add] at hg; exact hg
    have hg1 : g 1 = 0 :=
      (map_eq_zero_iff (algebraMap k P.F) (algebraMap k P.F).injective).1
        ((mul_eq_zero.1 h1).resolve_right P.rF_ne_zero)
    fin_cases i <;> assumption
  let B : Module.Basis (Fin 2) k P.F := basisOfLinearIndependentOfCardEqFinrank h_li
    (by rw [Fintype.card_fin, P.finrank_k_F])
  have h_desc {y : 𝓞 P.F} (hy : star (y : P.F) = (y : P.F)) :
      ∃ y_k : 𝓞 k, algebraMap (𝓞 k) (𝓞 P.F) y_k = y := by
    have h_repr : (y : P.F) = algebraMap k P.F (B.repr (y : P.F) 0) +
        algebraMap k P.F (B.repr (y : P.F) 1) * P.rF := by
      have h1 := (B.sum_repr (y : P.F)).symm
      rw [Fin.sum_univ_two] at h1
      simpa only [B, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero,
        Matrix.cons_val_one, Algebra.smul_def, mul_one] using h1
    have h_diff : (2 : P.F) * (algebraMap k P.F (B.repr (y : P.F) 1) * P.rF) = 0 := by
      have h_st : star (y : P.F) = algebraMap k P.F (B.repr (y : P.F) 0) -
          algebraMap k P.F (B.repr (y : P.F) 1) * P.rF := by
        conv_lhs => rw [h_repr]
        rw [star_add, star_mul', h_star_k, h_star_k, P.star_rF]
        ring
      linear_combination h_repr.symm - (hy.symm.trans h_st).symm
    have hb1 : algebraMap k P.F (B.repr (y : P.F) 1) = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 h_diff).resolve_left (by norm_num))).resolve_right P.rF_ne_zero
    have h_alg : algebraMap k P.F (B.repr (y : P.F) 0) = (y : P.F) := by
      linear_combination -h_repr - hb1 * P.rF
    have ht_int : IsIntegral ℤ (B.repr (y : P.F) 0) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := k) (B := P.F)).1
        (h_alg.symm ▸ isIntegral_coe y)
    exact ⟨⟨B.repr (y : P.F) 0, ht_int⟩, Subtype.ext h_alg⟩
  obtain ⟨x_k, hx_k⟩ := h_desc hx_real
  obtain ⟨q, hq⟩ := hx_four
  have hq_real : star (q : P.F) = (q : P.F) := by
    have h1 : (4 : P.F) * (q : P.F) = (x : P.F) - 1 := by
      have := congrArg (algebraMap (𝓞 P.F) P.F) hq
      simpa only [map_sub, map_one, map_mul, map_ofNat] using this.symm
    have h2 : (4 : P.F) * star (q : P.F) = (4 : P.F) * (q : P.F) := by
      calc (4 : P.F) * star (q : P.F)
        _ = star ((4 : P.F) * (q : P.F)) := by rw [star_mul', star_ofNat, mul_comm]
        _ = star ((x : P.F) - 1) := by rw [h1]
        _ = (x : P.F) - 1 := by rw [star_sub, hx_real, star_one]
        _ = (4 : P.F) * (q : P.F) := h1.symm
    exact mul_left_cancel₀ (by norm_num : (4 : P.F) ≠ 0) h2
  obtain ⟨q_k, hq_k⟩ := h_desc hq_real
  refine ⟨x_k, hx_k, ⟨q_k, Subtype.ext ?_⟩⟩
  change (x_k : k) - 1 = 4 * (q_k : k)
  apply (algebraMap k P.F).injective
  have h_xk : algebraMap k P.F (x_k : k) = (x : P.F) := congrArg Subtype.val hx_k
  have h_qk : algebraMap k P.F (q_k : k) = (q : P.F) := congrArg Subtype.val hq_k
  have h_q : (x : P.F) - 1 = 4 * (q : P.F) := by
    simpa only [map_sub, map_one, map_mul, map_ofNat] using congrArg (algebraMap (𝓞 P.F) P.F) hq
  rw [map_sub, map_one, map_mul, map_ofNat, h_xk, h_qk, h_q]

/-- Sharp Banaszczyk covering-radius height bound `4 d |disc F|^{1/d}` for the actual-class mod-4
representative `π_σ ∈ 𝓞 P.F` (`d = [k : ℚ]`). -/
def actualClassHeightBoundSharp {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) : ℝ :=
  4 * (Module.finrank ℚ k : ℝ) * ((NumberField.discr P.F).natAbs : ℝ) ^ ((Module.finrank ℚ k : ℝ)⁻¹)

/-- Explicit height bound `H_F = 16 d² |disc F|` (`actual-conjugate-presentation-verification.md`
§2 eq. (3), `lead-c` 21:11 UTC Item 4). -/
def actualClassHeightBound {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) : ℝ :=
  16 * (Module.finrank ℚ k : ℝ) ^ 2 * ((NumberField.discr P.F).natAbs : ℝ)

lemma actualClassHeightBoundSharp_pos {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) :
    0 < actualClassHeightBoundSharp P := by
  have hd : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hD : (0 : ℝ) < ((NumberField.discr P.F).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero P.F))
  exact mul_pos (mul_pos (by norm_num) hd) (Real.rpow_pos_of_pos hD _)

lemma actualClassHeightBoundSharp_le {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) :
    actualClassHeightBoundSharp P ≤ actualClassHeightBound P := by
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := k)
  have hD1 : (1 : ℝ) ≤ ((NumberField.discr P.F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero P.F)
  have h_inv_le : ((Module.finrank ℚ k : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hd1
  have h_rpow : ((NumberField.discr P.F).natAbs : ℝ) ^ ((Module.finrank ℚ k : ℝ)⁻¹) ≤
      ((NumberField.discr P.F).natAbs : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD1 h_inv_le
  have h_d_le : 4 * (Module.finrank ℚ k : ℝ) ≤ 16 * (Module.finrank ℚ k : ℝ) ^ 2 := by
    nlinarith
  exact mul_le_mul h_d_le h_rpow (by positivity) (by positivity)

lemma actualClassHeightBound_pos {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) :
    0 < actualClassHeightBound P :=
  (actualClassHeightBoundSharp_pos P).trans_le (actualClassHeightBoundSharp_le P)

/-- Every dyadic place `w` of `P.F` splits from `k`, so `P.betaF ∈ w` and `star P.betaF ∈ w`
partition the dyadic places into two conjugate-disjoint halves; hence any `star`-invariant unit
`κ : (Ô P.F)ˣ` is locally a norm `y_κ * star y_κ = κ` at all dyadic places. -/
private lemma exists_dyadic_norm_unit_F {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) {κ : (Ô P.F)ˣ}
    (hκ_star : star κ.val.val = κ.val.val) :
    ∃ y_κ : (Ô P.F)ˣ,
      ∀ w : FinPlace P.F, (2 : 𝓞 P.F) ∈ w.asIdeal →
        (y_κ.val.val * star y_κ.val.val) w = κ.val.val w := by
  classical
  have h2_dvd_prod : (2 : 𝓞 P.F) ∣ P.betaF * star P.betaF := by
    obtain ⟨c, hc⟩ := P.eight_dvd_δ_add_one
    refine ⟨algebraMap (𝓞 k) (𝓞 P.F) c, ?_⟩
    have h4 := P.four_mul_betaF_mul_star
    have hcF : (1 : 𝓞 P.F) + algebraMap (𝓞 k) (𝓞 P.F) P.δ =
        (4 : 𝓞 P.F) * ((2 : 𝓞 P.F) * algebraMap (𝓞 k) (𝓞 P.F) c) := by
      have h1 := congrArg (algebraMap (𝓞 k) (𝓞 P.F)) hc
      simp only [map_add, map_one, map_mul, map_ofNat] at h1
      linear_combination h1
    exact mul_left_cancel₀ (by norm_num : (4 : 𝓞 P.F) ≠ 0) (h4.trans hcF)
  have h_split (w : FinPlace P.F) (hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal) :
      (P.betaF ∈ w.asIdeal ∨ star P.betaF ∈ w.asIdeal) ∧
        ¬(P.betaF ∈ w.asIdeal ∧ star P.betaF ∈ w.asIdeal) := by
    constructor
    · refine w.isPrime.mem_or_mem ?_
      obtain ⟨c, hc⟩ := h2_dvd_prod
      rw [hc]
      exact Ideal.mul_mem_right c w.asIdeal hw2
    · rintro ⟨h1, h2⟩
      have h_one : (1 : 𝓞 P.F) ∈ w.asIdeal := by
        simpa only [P.betaF_add_star] using w.asIdeal.add_mem h1 h2
      exact w.isPrime.one_notMem h_one
  let S_β : Set (FinPlace P.F) := {w | (2 : 𝓞 P.F) ∈ w.asIdeal ∧ P.betaF ∈ w.asIdeal}
  have h_star_iff (w : FinPlace P.F) (hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal) :
      star w ∈ S_β ↔ w ∉ S_β := by
    have hw2_star : (2 : 𝓞 P.F) ∈ (star w).asIdeal := by
      change star (2 : 𝓞 P.F) ∈ w.asIdeal
      simpa only [star_ofNat] using hw2
    have h_mem_star : P.betaF ∈ (star w).asIdeal ↔ star P.betaF ∈ w.asIdeal := Iff.rfl
    simp only [S_β, Set.mem_ofPred_eq, hw2, hw2_star, true_and, h_mem_star]
    rcases (h_split w hw2).1 with h1 | h2
    · exact ⟨fun h2 ↦ ((h_split w hw2).2 ⟨h1, h2⟩).elim, fun hn ↦ (hn h1).elim⟩
    · exact ⟨fun _ h1 ↦ (h_split w hw2).2 ⟨h1, h2⟩, fun _ ↦ h2⟩
  let y_val : Ô P.F :=
    ⟨idem S_β * κ.val.val + (1 - idem S_β),
      (Ô P.F).add_mem ((Ô P.F).mul_mem (idem_mem_Ô S_β) κ.val.2)
        ((Ô P.F).sub_mem (Ô P.F).one_mem (idem_mem_Ô S_β))⟩
  let y_inv : Ô P.F :=
    ⟨idem S_β * κ⁻¹.val.val + (1 - idem S_β),
      (Ô P.F).add_mem ((Ô P.F).mul_mem (idem_mem_Ô S_β) κ⁻¹.val.2)
        ((Ô P.F).sub_mem (Ô P.F).one_mem (idem_mem_Ô S_β))⟩
  have h_idem_sq : idem S_β * idem S_β = idem S_β :=
    DFunLike.ext _ _ fun w ↦ by simp [idem_apply]
  have h_mul1 : y_val * y_inv = 1 := by
    apply Subtype.ext
    change (idem S_β * κ.val.val + (1 - idem S_β)) *
        (idem S_β * κ⁻¹.val.val + (1 - idem S_β)) = 1
    have hκ1 : κ.val.val * κ⁻¹.val.val = 1 := congrArg Subtype.val κ.mul_inv
    calc (idem S_β * κ.val.val + (1 - idem S_β)) * (idem S_β * κ⁻¹.val.val + (1 - idem S_β))
      _ = (idem S_β * idem S_β) * (κ.val.val * κ⁻¹.val.val) +
            (idem S_β - idem S_β * idem S_β) * (κ.val.val + κ⁻¹.val.val) +
            (1 - 2 * idem S_β + idem S_β * idem S_β) := by ring
      _ = 1 := by rw [h_idem_sq, hκ1]; ring
  let y_κ : (Ô P.F)ˣ := ⟨y_val, y_inv, h_mul1, mul_comm y_val y_inv ▸ h_mul1⟩
  refine ⟨y_κ, fun w hw2 ↦ ?_⟩
  rw [finAdele_mul_apply, finAdele_star_apply]
  by_cases hw : w ∈ S_β
  · have hsw : star w ∉ S_β := (h_star_iff w hw2).1.mt (not_not.2 hw)
    have h1 : y_κ.val.val w = κ.val.val w := by
      change (idem S_β * κ.val.val + (1 - idem S_β)) w = κ.val.val w
      simp [hw]
    have h2 : y_κ.val.val (star w) = 1 := by
      change (idem S_β * κ.val.val + (1 - idem S_β)) (star w) = 1
      simp [hsw]
    rw [h1, h2, map_one, mul_one]
  · have hsw : star w ∈ S_β := (h_star_iff w hw2).2 hw
    have h1 : y_κ.val.val w = 1 := by
      change (idem S_β * κ.val.val + (1 - idem S_β)) w = 1
      simp [hw]
    have h2 : y_κ.val.val (star w) = κ.val.val (star w) := by
      change (idem S_β * κ.val.val + (1 - idem S_β)) (star w) = κ.val.val (star w)
      simp [hsw]
    rw [h1, one_mul, h2]
    calc conjLoc (star_star w) (κ.val.val (star w))
      _ = (star κ.val.val) w := (finAdele_star_apply (w := w) κ.val.val).symm
      _ = κ.val.val w := congrArg (fun t : 𝔸f P.F ↦ t w) hκ_star

/-- **Explicit Minkowski / Banaszczyk actual-class mod-4 rescaling over `P.F`**
(`actual-conjugate-presentation-verification.md` §2 eq. (3), sharpened via Banaszczyk linear
transference `New.weak_transference_covering_radius` from `16 d² |disc F|` to `4 d |disc F|^{1/d}`):
for EVERY totally real `k`, `P : Parameters k`, EVERY `σ : ℂ ≃+* ℂ`, and EVERY actual base transport
`(π₀, b_geom, κ)` of `P.F` (`hψ_σ`, `h_norm`), constructs `b : P.Fˣ` and `π_σ : 𝓞 P.F` in the EXACT
actual transport class with `star π_σ = π_σ`, `(4 : 𝓞 P.F) ∣ π_σ - 1`, and
`∀ w : InfinitePlace P.F, ‖w.embedding (π_σ : P.F)‖ ≤ 4 d |disc F|^{1/d} ≤ 16 d² |disc F|`. -/
theorem exists_actualClass_modFour_rescale_bounded {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) {σ : ℂ ≃+* ℂ}
    {π₀ : P.Fˣ} {b_geom : (𝔸f P.F)ˣ} {κ : (Ô P.F)ˣ}
    (hψ_σ : ∀ z : 𝔸f P.F, σ (ψf P.F z) = ψf P.F (κ.val.val * z))
    (h_norm : b_geom.val * star b_geom.val = κ.val.val * algebraMap P.F (𝔸f P.F) π₀.val) :
    ∃ (b : P.Fˣ) (π_σ : 𝓞 P.F),
      (π_σ : P.F) = π₀.val * b.val * star b.val ∧
      star (π_σ : P.F) = (π_σ : P.F) ∧
      (4 : 𝓞 P.F) ∣ π_σ - 1 ∧
      (∀ w : InfinitePlace P.F, ‖w.embedding (π_σ : P.F)‖ ≤ actualClassHeightBoundSharp P) ∧
      (∀ w : InfinitePlace P.F, ‖w.embedding (π_σ : P.F)‖ ≤ actualClassHeightBound P) := by
  classical
  -- `PlaceEmbedding P.F` uses the low-priority canonical instance `InfinitePlace.embedding`.
  have hΦ_eq (w : InfinitePlace P.F) (x : P.F) : Φ w x = w.embedding x := rfl
  have hd_eq : Fintype.card (InfinitePlace P.F) = Module.finrank ℚ k := by
    have h1 : Module.finrank ℚ P.F = 2 * Fintype.card (InfinitePlace P.F) :=
      finrank_eq_two_mul_card_infinitePlace (K := P.F)
    have h2 : Module.finrank ℚ P.F = Module.finrank ℚ k * 2 := by
      rw [← P.finrank_k_F, Module.finrank_mul_finrank ℚ k P.F]
    omega
  set d : ℕ := Module.finrank ℚ k with hd_def
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_pos_R : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  have hκ_star : star κ.val.val = κ.val.val := star_eq_self_of_map_ψf hψ_σ
  have hv_unit_one (u : (Ô P.F)ˣ) (w : FinPlace P.F) : Valued.v (u.val.val w) = 1 := by
    have hle1 : Valued.v (u.val.val w) ≤ 1 := mem_Ô.1 u.val.2 w
    have hle2 : Valued.v (u⁻¹.val.val w) ≤ 1 := mem_Ô.1 u⁻¹.val.2 w
    have hprod : Valued.v (u.val.val w) * Valued.v (u⁻¹.val.val w) = 1 := by
      have h1 : (u.val.val * u⁻¹.val.val) w = 1 := by rw [← Subring.coe_mul, u.mul_inv]; rfl
      rw [← Valuation.map_mul, ← finAdele_mul_apply, h1, Valuation.map_one]
    refine le_antisymm hle1 ?_
    have := mul_le_mul' (le_refl (Valued.v (u.val.val w))) hle2
    rwa [hprod, mul_one] at this
  have h_four_half : (4 : 𝔸f P.F) * (stdLattice.half * stdLattice.half) = 1 := by
    have h2 : (2 : 𝔸f P.F) * stdLattice.half = 1 := stdLattice.two_mul_half
    calc (4 : 𝔸f P.F) * (stdLattice.half * stdLattice.half)
      _ = ((2 : 𝔸f P.F) * stdLattice.half) * ((2 : 𝔸f P.F) * stdLattice.half) := by ring
      _ = 1 := by rw [h2, mul_one]
  have h_half_sq_w (w : FinPlace P.F) :
      (stdLattice.half * stdLattice.half : 𝔸f P.F) w = (4 : LocField w)⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg (fun t : 𝔸f P.F ↦ t w) h_four_half)
  have h_v4_lt_one (w : FinPlace P.F) (hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal) :
      Valued.v (4 : LocField w) < 1 := by
    have h2_lt : Valued.v (2 : LocField w) < 1 := by
      have h2_eq : (2 : LocField w) = algebraMap P.F (LocField w) ((2 : 𝓞 P.F) : P.F) := by
        change (2 : LocField w) = algebraMap P.F (LocField w) (2 : P.F)
        rw [map_ofNat]
      rw [h2_eq, v_algebraMap_eq_intValuation]
      exact (w.intValuation_lt_one_iff_mem (2 : 𝓞 P.F)).2 hw2
    rw [show (4 : LocField w) = 2 * 2 by norm_num, map_mul]
    calc Valued.v (2 : LocField w) * Valued.v (2 : LocField w)
      _ ≤ 1 * Valued.v (2 : LocField w) := mul_le_mul' h2_lt.le le_rfl
      _ < 1 := by rwa [one_mul]
  -- Step 1: Dyadic norm unit `y_κ : (Ô P.F)ˣ` with `y_κ * star y_κ = κ` at all dyadic places.
  obtain ⟨y_κ, hy_κ⟩ := exists_dyadic_norm_unit_F P hκ_star
  -- Step 2: Weak approximation at `S₂ = {w | 2 ∈ w.asIdeal}` -> `b₀ : P.Fˣ` with `b₀ b_geom / y_κ ≡ 1 mod 4`.
  let S₂ : Set (FinPlace P.F) := {w | (2 : 𝓞 P.F) ∈ w.asIdeal}
  let mask : 𝔸f P.F := idem S₂ * (stdLattice.half * stdLattice.half)
  let U₀ : Set (𝔸f P.F) := {u | mask * (u * b_geom.val * y_κ⁻¹.val.val - 1) ∈ Ô P.F}
  have hU₀_open : IsOpen U₀ := isOpen_Ô.preimage (by fun_prop)
  have hU₀_ne : U₀.Nonempty := ⟨y_κ.val.val * b_geom⁻¹.val, by
    change mask * ((y_κ.val.val * b_geom⁻¹.val) * b_geom.val * y_κ⁻¹.val.val - 1) ∈ Ô P.F
    have h1 : (y_κ.val.val * b_geom⁻¹.val) * b_geom.val * y_κ⁻¹.val.val = 1 := by
      have hb : b_geom⁻¹.val * b_geom.val = 1 := b_geom.inv_mul
      have hy : y_κ.val.val * y_κ⁻¹.val.val = 1 := congrArg Subtype.val y_κ.mul_inv
      calc (y_κ.val.val * b_geom⁻¹.val) * b_geom.val * y_κ⁻¹.val.val
        _ = (y_κ.val.val * y_κ⁻¹.val.val) * (b_geom⁻¹.val * b_geom.val) := by ring
        _ = 1 := by rw [hb, hy, mul_one]
    rw [h1, sub_self, mul_zero]
    exact (Ô P.F).zero_mem⟩
  obtain ⟨b₀_val, hb₀_mem⟩ := denseRange_algebraMap_finAdele.exists_mem_open hU₀_open hU₀_ne
  have hb₀_ne : b₀_val ≠ 0 := by
    intro hb0
    have h2_not_unit : ¬ IsUnit (2 : 𝓞 P.F) := by
      intro hu
      have hn : IsUnit (Algebra.norm ℤ (2 : 𝓞 P.F)) := hu.map (Algebra.norm ℤ)
      have hnorm : Algebra.norm ℤ (2 : 𝓞 P.F) = 2 ^ Module.finrank ℤ (𝓞 P.F) := by
        simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 P.F) (2 : ℤ)
      rw [hnorm] at hn
      have hgt : 1 < (2 : ℤ) ^ Module.finrank ℤ (𝓞 P.F) :=
        one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
      rcases Int.isUnit_iff.1 hn with h1 | h1 <;> omega
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span ({(2 : 𝓞 P.F)} : Set (𝓞 P.F)))
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
      have h2m : (2 : 𝓞 P.F) ∈ m := hm_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at h2m; norm_num at h2m
    let w₂ : FinPlace P.F := ⟨m, hm_max.isPrime, hm_ne_bot⟩
    have hw₂ : (2 : 𝓞 P.F) ∈ w₂.asIdeal := hm_le (Ideal.subset_span rfl)
    have h_le := mem_Ô.1 hb₀_mem w₂
    simp only [hb0, map_zero, zero_mul, zero_sub, mask, finAdele_mul_apply, finAdele_neg_apply,
      idem_apply, S₂, Set.mem_ofPred_eq, hw₂, ↓reduceIte, one_mul, h_half_sq_w,
      mul_neg, mul_one, Valuation.map_neg, map_inv₀] at h_le
    exact not_lt_of_ge h_le (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (by simp), h_v4_lt_one w₂ hw₂⟩)
  let b₀ : P.Fˣ := Units.mk0 b₀_val hb₀_ne
  let a₀ : (𝔸f P.F)ˣ := principalIdele b₀ * b_geom
  let t₀ : P.Fˣ := π₀ * b₀ * star b₀
  have ha₀_norm : a₀.val * star a₀.val = κ.val.val * algebraMap P.F (𝔸f P.F) t₀.val := by
    have h_st_b₀ : star (principalIdele b₀).val = algebraMap P.F (𝔸f P.F) (star b₀.val) :=
      congrArg Prod.snd (star_toAdele b₀.val)
    calc a₀.val * star a₀.val
      _ = ((principalIdele b₀).val * star (principalIdele b₀).val) * (b_geom.val * star b_geom.val) := by
          simp only [a₀, Units.val_mul, star_mul']; ring
      _ = (algebraMap P.F (𝔸f P.F) b₀.val * algebraMap P.F (𝔸f P.F) (star b₀.val)) *
            (κ.val.val * algebraMap P.F (𝔸f P.F) π₀.val) := by
          rw [h_st_b₀, h_norm]; rfl
      _ = κ.val.val * algebraMap P.F (𝔸f P.F) (π₀.val * b₀.val * star b₀.val) := by
          rw [map_mul, map_mul]; ring
      _ = κ.val.val * algebraMap P.F (𝔸f P.F) t₀.val := rfl
  have h_a₀_div_y_congr (w : FinPlace P.F) (hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal) :
      Valued.v (((a₀.val * y_κ⁻¹.val.val - 1) * (stdLattice.half * stdLattice.half) : 𝔸f P.F) w) ≤ 1 := by
    have h1 := mem_Ô.1 hb₀_mem w
    have ha₀_val : a₀.val = algebraMap P.F (𝔸f P.F) b₀_val * b_geom.val := rfl
    have hmask_w : mask w = (stdLattice.half * stdLattice.half : 𝔸f P.F) w := by
      change (idem S₂ * (stdLattice.half * stdLattice.half) : 𝔸f P.F) w = _
      rw [finAdele_mul_apply, idem_apply, ite_eq_left (show w ∈ S₂ from hw2), one_mul]
    have h_eq : (mask * (algebraMap P.F (𝔸f P.F) b₀_val * b_geom.val * y_κ⁻¹.val.val - 1) : 𝔸f P.F) w =
        ((a₀.val * y_κ⁻¹.val.val - 1) * (stdLattice.half * stdLattice.half) : 𝔸f P.F) w := by
      calc (mask * (algebraMap P.F (𝔸f P.F) b₀_val * b_geom.val * y_κ⁻¹.val.val - 1) : 𝔸f P.F) w
        _ = mask w * (algebraMap P.F (𝔸f P.F) b₀_val * b_geom.val * y_κ⁻¹.val.val - 1) w := rfl
        _ = (stdLattice.half * stdLattice.half : 𝔸f P.F) w *
              (a₀.val * y_κ⁻¹.val.val - 1) w := by rw [hmask_w, ha₀_val]
        _ = (a₀.val * y_κ⁻¹.val.val - 1) w *
              (stdLattice.half * stdLattice.half : 𝔸f P.F) w := mul_comm _ _
        _ = ((a₀.val * y_κ⁻¹.val.val - 1) * (stdLattice.half * stdLattice.half) : 𝔸f P.F) w := rfl
    rwa [← h_eq]
  have ha₀_dyadic_unit (w : FinPlace P.F) (hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal) :
      Valued.v (a₀.val w) = 1 := by
    have h_lt : Valued.v ((a₀.val * y_κ⁻¹.val.val - 1) w) < 1 := by
      have h1 := h_a₀_div_y_congr w hw2
      rw [finAdele_mul_apply, h_half_sq_w, map_mul, map_inv₀] at h1
      have h4_ne : Valued.v (4 : LocField w) ≠ 0 := by simp
      calc Valued.v ((a₀.val * y_κ⁻¹.val.val - 1) w)
        _ = Valued.v ((a₀.val * y_κ⁻¹.val.val - 1) w) * (Valued.v (4 : LocField w))⁻¹ *
              Valued.v (4 : LocField w) := by
            rw [mul_assoc, inv_mul_cancel₀ h4_ne, mul_one]
        _ ≤ 1 * Valued.v (4 : LocField w) := mul_le_mul' h1 le_rfl
        _ = Valued.v (4 : LocField w) := one_mul _
        _ < 1 := h_v4_lt_one w hw2
    have h_v1 : Valued.v ((a₀.val * y_κ⁻¹.val.val) w) = 1 := by
      have h_eq : (a₀.val * y_κ⁻¹.val.val) w = (a₀.val * y_κ⁻¹.val.val - 1) w + 1 := by
        simp [finAdele_sub_apply]
      have h_lt' : Valued.v ((a₀.val * y_κ⁻¹.val.val - 1) w) < Valued.v (1 : LocField w) := by
        simpa only [Valuation.map_one] using h_lt
      rw [h_eq, Valuation.map_add_eq_of_lt_right Valued.v h_lt', Valuation.map_one]
    rw [finAdele_mul_apply, Valuation.map_mul, hv_unit_one y_κ⁻¹ w, mul_one] at h_v1
    exact h_v1
  have ht₀_four (w : FinPlace P.F) (hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal) :
      Valued.v (algebraMap P.F (LocField w) ((t₀.val - 1) / 4)) ≤ 1 := by
    have hw2_star : (2 : 𝓞 P.F) ∈ (star w).asIdeal := by
      change star (2 : 𝓞 P.F) ∈ w.asIdeal
      simpa only [star_ofNat] using hw2
    set q₁ : LocField w := ((a₀.val * y_κ⁻¹.val.val - 1) * (stdLattice.half * stdLattice.half) : 𝔸f P.F) w
    set q₂ : LocField w := conjLoc (star_star w)
      (((a₀.val * y_κ⁻¹.val.val - 1) * (stdLattice.half * stdLattice.half) : 𝔸f P.F) (star w))
    have hq₁ : Valued.v q₁ ≤ 1 := h_a₀_div_y_congr w hw2
    have hq₂ : Valued.v q₂ ≤ 1 := by
      rw [v_conjLoc]; exact h_a₀_div_y_congr (star w) hw2_star
    have h_ay : (a₀.val * y_κ⁻¹.val.val) w = 1 + 4 * q₁ := by
      simp only [q₁, finAdele_mul_apply, finAdele_sub_apply, finAdele_one_apply, h_half_sq_w]
      have h4ne : (4 : LocField w) ≠ 0 := by norm_num
      field_simp [h4ne]; ring
    have h_ay_star : (star (a₀.val * y_κ⁻¹.val.val)) w = 1 + 4 * q₂ := by
      rw [finAdele_star_apply]
      have h_st : (a₀.val * y_κ⁻¹.val.val) (star w) = 1 + 4 *
          (((a₀.val * y_κ⁻¹.val.val - 1) * (stdLattice.half * stdLattice.half) : 𝔸f P.F) (star w)) := by
        simp only [finAdele_mul_apply, finAdele_sub_apply, finAdele_one_apply, h_half_sq_w]
        have h4ne : (4 : LocField (star w)) ≠ 0 := by norm_num
        field_simp [h4ne]; ring
      rw [h_st, map_add, map_one, map_mul, map_ofNat]
    have h_t₀_w : algebraMap P.F (LocField w) t₀.val = (1 + 4 * q₁) * (1 + 4 * q₂) := by
      have h1 := congrArg (fun t : 𝔸f P.F ↦ t w) ha₀_norm
      have hy_prod : (y_κ.val.val * star y_κ.val.val) w = κ.val.val w := hy_κ w hw2
      have h_lhs : (a₀.val * star a₀.val) w =
          (y_κ.val.val * star y_κ.val.val) w *
            ((a₀.val * y_κ⁻¹.val.val) w * (star (a₀.val * y_κ⁻¹.val.val)) w) := by
        have hy_cancel : y_κ.val.val * y_κ⁻¹.val.val = 1 := congrArg Subtype.val y_κ.mul_inv
        have h_id : a₀.val * star a₀.val =
            (y_κ.val.val * star y_κ.val.val) *
              ((a₀.val * y_κ⁻¹.val.val) * star (a₀.val * y_κ⁻¹.val.val)) := by
          rw [star_mul']
          have hst_cancel : star y_κ.val.val * star y_κ⁻¹.val.val = 1 := by
            rw [← star_mul', hy_cancel, star_one]
          calc a₀.val * star a₀.val
            _ = (y_κ.val.val * y_κ⁻¹.val.val) * (star y_κ.val.val * star y_κ⁻¹.val.val) *
                  (a₀.val * star a₀.val) := by rw [hy_cancel, hst_cancel, one_mul, one_mul]
            _ = _ := by ring
        exact congrArg (fun t : 𝔸f P.F ↦ t w) h_id
      rw [h_lhs, hy_prod, h_ay, h_ay_star, finAdele_mul_apply] at h1
      have hκ_ne : κ.val.val w ≠ 0 := fun h0 ↦ by
        have := hv_unit_one κ w; rw [h0, map_zero] at this; exact zero_ne_one this
      exact (mul_left_cancel₀ hκ_ne h1).symm
    have h_div_eq : algebraMap P.F (LocField w) ((t₀.val - 1) / 4) = q₁ + q₂ + 4 * (q₁ * q₂) := by
      rw [map_div₀, map_sub, map_one, map_ofNat, h_t₀_w]
      have h4ne : (4 : LocField w) ≠ 0 := by norm_num
      field_simp [h4ne]; ring
    rw [h_div_eq]
    have h4_le : Valued.v (4 : LocField w) ≤ 1 := (h_v4_lt_one w hw2).le
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le hq₁ hq₂)) ?_)
    rw [map_mul, map_mul]
    have hq12 : Valued.v q₁ * Valued.v q₂ ≤ 1 := (mul_le_mul' hq₁ hq₂).trans (one_mul 1).le
    exact (mul_le_mul' h4_le hq12).trans (one_mul 1).le
  -- Step 3: Coset representative `x₀ ∈ A⁻¹` with `x₀ ≡ 1 mod 4` at `S₂`.
  let U_coset : Set (𝔸f P.F) :=
    {u | u * a₀.val ∈ Ô P.F ∧ mask * (u - 1) ∈ Ô P.F}
  have hU_coset_open : IsOpen U_coset :=
    (isOpen_Ô.preimage (by fun_prop)).inter (isOpen_Ô.preimage (by fun_prop))
  have hU_coset_ne : U_coset.Nonempty := by
    refine ⟨idem S₂, ?_, ?_⟩
    · rw [mem_Ô]; intro w
      by_cases hw : w ∈ S₂
      · rw [finAdele_mul_apply, idem_apply, ite_eq_left hw, one_mul, ha₀_dyadic_unit w hw]
      · rw [finAdele_mul_apply, idem_apply, ite_eq_right hw, zero_mul, Valuation.map_zero]
        exact zero_le
    · rw [mem_Ô]; intro w
      by_cases hw : w ∈ S₂
      · change Valued.v ((idem S₂ * (stdLattice.half * stdLattice.half) * (idem S₂ - 1) : 𝔸f P.F) w) ≤ 1
        rw [finAdele_mul_apply, finAdele_sub_apply, finAdele_one_apply, idem_apply, ite_eq_left hw,
          sub_self, mul_zero, Valuation.map_zero]
        exact zero_le
      · change Valued.v ((idem S₂ * (stdLattice.half * stdLattice.half) * (idem S₂ - 1) : 𝔸f P.F) w) ≤ 1
        rw [finAdele_mul_apply, finAdele_mul_apply, idem_apply, ite_eq_right hw, zero_mul, zero_mul,
          Valuation.map_zero]
        exact zero_le
  obtain ⟨x₀, hx₀_int, hx₀_four⟩ :=
    denseRange_algebraMap_finAdele.exists_mem_open hU_coset_open hU_coset_ne
  -- Step 4: Weighted Euclidean space `V = EuclideanSpace ℝ (InfinitePlace P.F × Fin 2)` and Banaszczyk covering radius.
  have h_finAbs_star (u : (𝔸f P.F)ˣ) : finIdeleAbs (star u) = finIdeleAbs u := by
    have h_incl : finIdeleIncl (star u) = star (finIdeleIncl u) :=
      Units.ext (Prod.ext (by ext v; simp) rfl)
    change ideleAbs (finIdeleIncl (star u)) = _
    rw [h_incl, ideleAbs_star]; rfl
  have h_finAbs_unit (u : (Ô P.F)ˣ) : finIdeleAbs (Units.map (Ô P.F).subtype.toMonoidHom u) = 1 :=
    ideleAbs_finIdeleIncl_eq_one (by rw [mem_idelesUnitOff]; intro w _; exact hv_unit_one u w)
  have h_N_A_eq : (finIdeleAbs a₀)⁻¹ = ∏ w : InfinitePlace P.F, ‖w.embedding t₀.val‖ := by
    let κ_af : (𝔸f P.F)ˣ := Units.map (Ô P.F).subtype.toMonoidHom κ
    have h_unit_eq : a₀ * star a₀ = κ_af * principalIdele t₀ := Units.ext ha₀_norm
    have h_abs_eq : finIdeleAbs (a₀ * star a₀) = finIdeleAbs (κ_af * principalIdele t₀) :=
      congrArg finIdeleAbs h_unit_eq
    have h_κ_abs : finIdeleAbs κ_af = 1 := h_finAbs_unit κ
    rw [map_mul finIdeleAbs a₀ (star a₀), h_finAbs_star,
      map_mul finIdeleAbs κ_af (principalIdele t₀), h_κ_abs, one_mul,
      finIdeleAbs_principalIdele, Rat.cast_inv, Rat.cast_abs, abs_norm_eq_prod_norm_sq] at h_abs_eq
    have h_pos_lhs : 0 < (finIdeleAbs a₀)⁻¹ := inv_pos.2 ideleAbs_pos
    have h_pos_rhs : 0 < ∏ w : InfinitePlace P.F, ‖w.embedding t₀.val‖ :=
      Finset.prod_pos fun w _ ↦ norm_pos_iff.2 ((map_ne_zero_iff w.embedding w.embedding.injective).2 t₀.ne_zero)
    have h_sq : ((finIdeleAbs a₀)⁻¹) ^ 2 = (∏ w : InfinitePlace P.F, ‖w.embedding t₀.val‖) ^ 2 := by
      rw [sq, ← mul_inv, h_abs_eq, inv_inv, ← Finset.prod_pow]
      rfl
    exact (sq_eq_sq₀ h_pos_lhs.le h_pos_rhs.le).1 h_sq
  set N_A : ℝ := (finIdeleAbs a₀)⁻¹ with hN_A_def
  have hN_A_pos : 0 < N_A := inv_pos.2 ideleAbs_pos
  have ht₀_norm_pos (w : InfinitePlace P.F) : 0 < ‖w.embedding t₀.val‖ :=
    norm_pos_iff.2 ((map_ne_zero_iff w.embedding w.embedding.injective).2 t₀.ne_zero)
  let R : InfinitePlace P.F → ℝ := fun w ↦ Real.sqrt (N_A ^ ((d : ℝ)⁻¹) / ‖w.embedding t₀.val‖)
  have hR_pos (w : InfinitePlace P.F) : 0 < R w :=
    Real.sqrt_pos.2 (div_pos (Real.rpow_pos_of_pos hN_A_pos _) (ht₀_norm_pos w))
  have hR_sq (w : InfinitePlace P.F) : R w ^ 2 = N_A ^ ((d : ℝ)⁻¹) / ‖w.embedding t₀.val‖ :=
    Real.sq_sqrt (div_nonneg (Real.rpow_nonneg hN_A_pos.le _) (ht₀_norm_pos w).le)
  have hR_prod_sq : ∏ w : InfinitePlace P.F, R w ^ 2 = 1 := by
    simp_rw [hR_sq]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hd_eq, ← Real.rpow_natCast,
      ← Real.rpow_mul hN_A_pos.le, inv_mul_cancel₀ hd_pos_R.ne', Real.rpow_one, ← h_N_A_eq,
      div_self hN_A_pos.ne']
  -- Euclidean space `V = EuclideanSpace ℝ (InfinitePlace P.F × Fin 2)` of real dimension `2 d`.
  let V := EuclideanSpace ℝ (InfinitePlace P.F × Fin 2)
  let toV : (InfinitePlace P.F → ℂ) →ₗ[ℝ] V :=
    { toFun := fun z ↦ WithLp.toLp 2 fun p ↦ if p.2 = 0 then (z p.1).re else (z p.1).im
      map_add' := fun u v ↦ by
        ext ⟨w, i⟩; fin_cases i <;> rfl
      map_smul' := fun r u ↦ by
        ext ⟨w, i⟩
        fin_cases i
        · change (r • u w).re = r * (u w).re; simp
        · change (r • u w).im = r * (u w).im; simp }
  have h_toV_inner (u v : InfinitePlace P.F → ℂ) :
      inner ℝ (toV u) (toV v) = ∑ w : InfinitePlace P.F, (u w * star (v w)).re := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fin.sum_univ_two]
    change (v w).re * (u w).re + (v w).im * (u w).im = (u w * star (v w)).re
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h_toV_norm_sq (u : InfinitePlace P.F → ℂ) :
      ‖toV u‖ ^ 2 = ∑ w : InfinitePlace P.F, ‖u w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fin.sum_univ_two]
    change ‖(u w).re‖ ^ 2 + ‖(u w).im‖ ^ 2 = ‖u w‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    ring
  let ι_R : P.F →ₗ[ℚ] V :=
    { toFun := fun x ↦ toV (fun w ↦ ((R w)⁻¹ : ℝ) • w.embedding x)
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; funext w; simp [map_add, smul_add]
      map_smul' := fun q x ↦ by
        have h_eq : (fun w : InfinitePlace P.F ↦ ((R w)⁻¹ : ℝ) • w.embedding (q • x)) =
            (q : ℝ) • fun w : InfinitePlace P.F ↦ ((R w)⁻¹ : ℝ) • w.embedding x := by
          funext w
          simp only [Pi.smul_apply, Rat.smul_def, map_mul, map_ratCast, Complex.real_smul,
            Complex.ofReal_ratCast]
          ring
        rw [h_eq, map_smul, Rat.cast_smul_eq_qsmul, RingHom.id_apply] }
  let J_sub : Submodule ℤ P.F :=
    { carrier := {j | algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half) ∈ Ô P.F}
      add_mem' := fun {x y} hx hy ↦ by
        change algebraMap P.F (𝔸f P.F) (x + y) * a₀.val * (stdLattice.half * stdLattice.half) ∈ Ô P.F
        have : algebraMap P.F (𝔸f P.F) (x + y) * a₀.val * (stdLattice.half * stdLattice.half) =
            algebraMap P.F (𝔸f P.F) x * a₀.val * (stdLattice.half * stdLattice.half) +
              algebraMap P.F (𝔸f P.F) y * a₀.val * (stdLattice.half * stdLattice.half) := by
          rw [map_add]; ring
        rw [this]; exact (Ô P.F).add_mem hx hy
      zero_mem' := by change _ ∈ Ô P.F; simp [(Ô P.F).zero_mem]
      smul_mem' := fun n {x} hx ↦ by
        change algebraMap P.F (𝔸f P.F) (n • x) * a₀.val * (stdLattice.half * stdLattice.half) ∈ Ô P.F
        have : algebraMap P.F (𝔸f P.F) (n • x) * a₀.val * (stdLattice.half * stdLattice.half) =
            (n : 𝔸f P.F) * (algebraMap P.F (𝔸f P.F) x * a₀.val * (stdLattice.half * stdLattice.half)) := by
          rw [zsmul_eq_mul, map_mul, map_intCast]; ring
        rw [this]; exact (Ô P.F).mul_mem (intCast_mem (Ô P.F) n) hx }
  let Λ : Submodule ℤ V := J_sub.map (ι_R.restrictScalars ℤ)
  -- Auxiliary: clearing denominators for any `b ∈ P.F` puts `N • b ∈ J_sub`.
  have h_clear_J (b : P.F) : ∃ N : ℕ, 0 < N ∧ (N : P.F) * b ∈ J_sub := by
    let U_nb : Set (𝔸f P.F) :=
      {u | u * (algebraMap P.F (𝔸f P.F) b * a₀.val * (stdLattice.half * stdLattice.half)) ∈ Ô P.F}
    have hU_nb : U_nb ∈ nhds (0 : 𝔸f P.F) :=
      (isOpen_Ô.preimage (by fun_prop)).mem_nhds (by simp)
    obtain ⟨N, hN_ne, hN_sub⟩ := mem_nhds_zero_finAdele_iff.1 hU_nb
    refine ⟨N, Nat.pos_of_ne_zero hN_ne, ?_⟩
    have h1 : ((N : 𝔸f P.F) * 1) *
        (algebraMap P.F (𝔸f P.F) b * a₀.val * (stdLattice.half * stdLattice.half)) ∈ Ô P.F :=
      hN_sub 1 (Ô P.F).one_mem
    simpa only [J_sub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      mul_one, map_mul, map_natCast, mul_assoc] using h1
  -- Auxiliary: `t_diff` generating the different ideal of `P.F` with `(finIdeleAbs t_diff)⁻¹ = |discr P.F|`.
  obtain ⟨ρ_d, hρ_d_ext, -, t_diff, ⟨ht_d_int, -, ht_d_ker⟩, -, ht_d_gen⟩ :=
    exists_reduction_and_idele_generator (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 P.F))
  have h_finAbs_t_diff : (finIdeleAbs t_diff)⁻¹ = |(NumberField.discr P.F : ℝ)| := by
    have hρ_surj : Function.Surjective ρ_d := fun q ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨algebraMap (𝓞 P.F) (Ô P.F) a, hρ_d_ext a⟩
    have h_ker : Ideal.span {(⟨t_diff.val, ht_d_int⟩ : Ô P.F)} = RingHom.ker ρ_d := by
      ext y
      simp only [Ideal.mem_span_singleton, RingHom.mem_ker, ht_d_ker, dvd_def, Subtype.ext_iff]
      exact ⟨fun ⟨z, hz⟩ ↦ by simp [hz, ← mul_assoc],
        fun hy ↦ ⟨⟨t_diff⁻¹.val * y.val, hy⟩, by simp [← mul_assoc]⟩⟩
    rw [← genIndex_eq_inv_finIdeleAbs, genIndex_eq_card isOpen_Ô isCompact_Ô ht_d_int t_diff.isUnit,
      h_ker, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hρ_surj).toEquiv]
    change ((Submodule.cardQuot (differentIdeal ℤ (𝓞 P.F)) : ℕ) : ℝ) = _
    rw [← Ideal.absNorm_apply, NumberField.absNorm_differentIdeal P.F, Nat.cast_natAbs, Int.cast_abs]
  -- Dual lattice lower bound: `∀ y ∈ LinearMap.BilinForm.dualSubmodule (innerₗ V) Λ, y ≠ 0 → ρ ≤ ‖y‖`.
  set D_abs : ℝ := |(NumberField.discr P.F : ℝ)| with hD_abs_def
  have hD_pos : 0 < D_abs := abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero P.F))
  set ρ : ℝ := Real.sqrt ((d : ℝ) / 4 * (N_A / D_abs) ^ ((d : ℝ)⁻¹)) with hρ_def
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 (mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hN_A_pos hD_pos) _))
  have h_dual : ∀ y ∈ LinearMap.BilinForm.dualSubmodule (innerₗ V) Λ, y ≠ 0 → ρ ≤ ‖y‖ := by
    intro y hy hy_ne
    let u : InfinitePlace P.F → ℂ := fun w ↦ ⟨y (w, 0), y (w, 1)⟩
    have hy_eq : toV u = y := by
      ext ⟨w, i⟩; fin_cases i <;> simp [toV, u]
    let z_inf : InfinitePlace P.F → ℂ := fun w ↦ (((2 * R w)⁻¹ : ℝ) : ℂ) * star (u w)
    have h_inner_eq (b : P.F) :
        inner ℝ y (ι_R b) = ∑ w : InfinitePlace P.F, 2 * (Φ w b * z_inf w).re := by
      rw [← hy_eq]
      change inner ℝ (toV u) (toV (fun w ↦ ((R w)⁻¹ : ℝ) • w.embedding b)) = _
      rw [h_toV_inner]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hR_ne : R w ≠ 0 := (hR_pos w).ne'
      simp only [z_inf, hΦ_eq, Complex.real_smul, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hR_ne]
      ring
    have h_rat (b : P.F) : ∃ q : ℚ, ∑ w : InfinitePlace P.F, 2 * (Φ w b * z_inf w).re = q := by
      obtain ⟨N, hN_pos, hNb⟩ := h_clear_J b
      obtain ⟨k_int, hk_int⟩ := hy (ι_R ((N : P.F) * b)) ⟨(N : P.F) * b, hNb, rfl⟩
      simp only [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one, innerₗ_apply_apply] at hk_int
      refine ⟨(k_int : ℚ) / (N : ℚ), ?_⟩
      have h_smul : ι_R ((N : P.F) * b) = (N : ℝ) • ι_R b := by
        have h1 : (N : P.F) * b = (N : ℚ) • b := by simp [Algebra.smul_def]
        rw [h1, ι_R.map_smul, ← Rat.cast_smul_eq_qsmul ℝ]; simp
      have h_in : inner ℝ y (ι_R ((N : P.F) * b)) = (N : ℝ) * inner ℝ y (ι_R b) := by
        rw [h_smul, real_inner_smul_right]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
      rw [← h_inner_eq b, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, eq_div_iff hN_ne]
      linarith [hk_int, h_in]
    obtain ⟨z, hz_eq⟩ := exists_eq_Φ_of_forall_sum_re_rat h_rat
    have hz_ne : z ≠ 0 := by
      intro hz0
      apply hy_ne
      rw [← hy_eq]
      have hu0 : u = 0 := by
        ext w
        have h1 := congrFun hz_eq w
        simp only [z_inf, hz0, map_zero] at h1
        have hc_ne : (((2 * R w)⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero (hR_pos w).ne'))
        have hst : star (u w) = 0 := (mul_eq_zero.1 h1).resolve_left hc_ne
        simpa using congrArg star hst
      rw [hu0, map_zero]
    have hu_eq (w : InfinitePlace P.F) : u w = ((2 * R w : ℝ) : ℂ) * star (Φ w z) := by
      have h1 := congrFun hz_eq w
      have h2 := congrArg (fun c : ℂ ↦ ((2 * R w : ℝ) : ℂ) * star c) h1
      have hR_ne : R w ≠ 0 := (hR_pos w).ne'
      simp only [z_inf, Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at h2
      have h_cancel : ((2 * R w : ℝ) : ℂ) * (((2 * R w)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hR_ne), Complex.ofReal_one]
      simpa only [← mul_assoc, h_cancel, one_mul, Complex.star_def] using h2
    have h_norm_y : ‖y‖ ^ 2 = ∑ w : InfinitePlace P.F, 4 * R w ^ 2 * ‖Φ w z‖ ^ 2 := by
      rw [← hy_eq, h_toV_norm_sq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hu_eq w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg zero_le_two (hR_pos w).le),
        norm_star]
      ring
    -- Adelic trace-duality of `z`: `ψf (u * (4 * a₀⁻¹ * z)) = 1` for all `u ∈ Ô P.F`.
    let c_scale : (𝔸f P.F)ˣ :=
      ⟨(4 : 𝔸f P.F), stdLattice.half * stdLattice.half, h_four_half,
        mul_comm (4 : 𝔸f P.F) (stdLattice.half * stdLattice.half) ▸ h_four_half⟩
    have hc_scale_inv : c_scale⁻¹.val = stdLattice.half * stdLattice.half := rfl
    have h_dense : DenseRange fun j : P.F ↦
        algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half) := by
      let m_unit : (𝔸f P.F)ˣ := a₀ * c_scale⁻¹
      have h_eq : (fun j : P.F ↦ algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half)) =
          (fun t : 𝔸f P.F ↦ m_unit.val * t) ∘ algebraMap P.F (𝔸f P.F) := by
        funext j
        change algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half) =
          (a₀.val * c_scale⁻¹.val) * algebraMap P.F (𝔸f P.F) j
        rw [hc_scale_inv]; ring
      rw [h_eq]
      exact (MulAction.surjective m_unit).denseRange.comp denseRange_algebraMap_finAdele (by fun_prop)
    have h_ψ_triv : ∀ v : 𝔸f P.F, v ∈ (Ô P.F : Set (𝔸f P.F)) →
        ψf P.F (v * (c_scale.val * a₀⁻¹.val * algebraMap P.F (𝔸f P.F) z)) = 1 := by
      refine isClosed_property h_dense
        (isClosed_imp isOpen_Ô (isClosed_eq (by fun_prop) continuous_one)) fun j hj ↦ ?_
      obtain ⟨k_int, hk_int⟩ := hy (ι_R j) ⟨j, hj, rfl⟩
      simp only [LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one, innerₗ_apply_apply] at hk_int
      have h_tr : (Algebra.trace ℚ P.F (j * z) : ℝ) = k_int := by
        rw [trace_eq_sum_Φ, hk_int, h_inner_eq j]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_mul, hz_eq]
      have h_prod : (algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half)) *
          (c_scale.val * a₀⁻¹.val * algebraMap P.F (𝔸f P.F) z) =
          algebraMap P.F (𝔸f P.F) (j * z) := by
        rw [map_mul]
        have ha : a₀.val * a₀⁻¹.val = 1 := a₀.mul_inv
        have h4 : (stdLattice.half * stdLattice.half) * c_scale.val = 1 := by
          rw [mul_comm]; exact h_four_half
        calc (algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half)) *
              (c_scale.val * a₀⁻¹.val * algebraMap P.F (𝔸f P.F) z)
          _ = (a₀.val * a₀⁻¹.val) * ((stdLattice.half * stdLattice.half) * c_scale.val) *
                (algebraMap P.F (𝔸f P.F) j * algebraMap P.F (𝔸f P.F) z) := by ring
          _ = algebraMap P.F (𝔸f P.F) j * algebraMap P.F (𝔸f P.F) z := by rw [ha, h4, one_mul, one_mul]
      rw [h_prod, ψf_coe]
      exact fourierChar_eq_one_iff.2 ⟨k_int, h_tr⟩
    -- Hence `t_diff * (4 * a₀⁻¹ * principalIdele z)` lies in `Ô P.F`.
    let z_unit : P.Fˣ := Units.mk0 z hz_ne
    let w_idele : (𝔸f P.F)ˣ := t_diff * (c_scale * a₀⁻¹ * principalIdele z_unit)
    have hw_mem_Ô : w_idele.val ∈ Ô P.F :=
      (ht_d_gen (c_scale.val * a₀⁻¹.val * algebraMap P.F (𝔸f P.F) z)).1
        (forall_ψf_mul_eq_one_iff.1 h_ψ_triv)
    -- Taking `finIdeleAbs` gives `4 ^ (-2 * d) * N_A / D_abs ≤ |Algebra.norm ℚ z|`.
    have hw_abs_le : finIdeleAbs w_idele ≤ 1 := by
      have h_ge_one : 1 ≤ genIndex w_idele.val := one_le_genIndex hw_mem_Ô w_idele.isUnit
      rw [genIndex_eq_inv_finIdeleAbs] at h_ge_one
      exact (one_le_inv₀ ideleAbs_pos).1 h_ge_one
    have h_four_abs : finIdeleAbs c_scale = ((4 : ℝ) ^ (2 * d))⁻¹ := by
      let four_u : P.Fˣ := Units.mk0 (4 : P.F) (by norm_num)
      have hc_eq : c_scale = principalIdele four_u := by
        apply Units.ext
        change (4 : 𝔸f P.F) = algebraMap P.F (𝔸f P.F) 4
        rw [map_ofNat]
      rw [hc_eq, finIdeleAbs_principalIdele]
      have h_n4 : Algebra.norm ℚ (four_u.val : P.F) = (4 : ℚ) ^ Module.finrank ℚ P.F := by
        change Algebra.norm ℚ (4 : P.F) = _
        simpa using Algebra.norm_algebraMap (R := ℚ) (S := P.F) (4 : ℚ)
      have h_fr : Module.finrank ℚ P.F = 2 * d := by
        rw [← Module.finrank_mul_finrank ℚ k P.F, P.finrank_k_F, mul_comm]
      rw [h_n4, h_fr]
      simp [abs_of_pos]
    have h_norm_z_ge : ((4 : ℝ) ^ (2 * d))⁻¹ * N_A / D_abs ≤ ∏ w : InfinitePlace P.F, ‖Φ w z‖ ^ 2 := by
      have h_mul_le : finIdeleAbs t_diff * (finIdeleAbs c_scale * (finIdeleAbs a₀)⁻¹ *
          finIdeleAbs (principalIdele z_unit)) ≤ 1 := by
        simpa [w_idele, map_mul, map_inv] using hw_abs_le
      rw [h_four_abs, finIdeleAbs_principalIdele, Rat.cast_inv, Rat.cast_abs,
        abs_norm_eq_prod_norm_sq] at h_mul_le
      have h_td : finIdeleAbs t_diff = D_abs⁻¹ := by
        rw [← inv_inv (finIdeleAbs t_diff), h_finAbs_t_diff]
      rw [h_td] at h_mul_le
      have h_pz_pos : 0 < ∏ w : InfinitePlace P.F, ‖Φ w z‖ ^ 2 :=
        Finset.prod_pos fun w _ ↦ sq_pos_of_pos (norm_pos_iff.2 ((map_ne_zero_iff (Φ w) (Φ w).injective).2 hz_ne))
      rw [← hN_A_def] at h_mul_le
      have h1 := mul_le_mul_of_nonneg_right h_mul_le h_pz_pos.le
      rw [one_mul] at h1
      have h_eq : D_abs⁻¹ * (((4 : ℝ) ^ (2 * d))⁻¹ * N_A *
            (∏ w : InfinitePlace P.F, ‖Φ w z‖ ^ 2)⁻¹) *
            (∏ w : InfinitePlace P.F, ‖Φ w z‖ ^ 2) =
          ((4 : ℝ) ^ (2 * d))⁻¹ * N_A / D_abs := by
        field_simp [hD_pos.ne', h_pz_pos.ne']
      exact h_eq ▸ h1
    -- AM-GM on `‖y‖ ^ 2 = ∑ w, 4 * R w ^ 2 * ‖Φ w z‖ ^ 2`.
    have h_amgm : (d : ℝ) * (∏ w : InfinitePlace P.F, (4 * R w ^ 2 * ‖Φ w z‖ ^ 2)) ^ ((d : ℝ)⁻¹) ≤
        ∑ w : InfinitePlace P.F, 4 * R w ^ 2 * ‖Φ w z‖ ^ 2 := by
      have h_w_sum : ∑ _w ∈ (Finset.univ : Finset (InfinitePlace P.F)), ((d : ℝ)⁻¹) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, hd_eq, nsmul_eq_mul, mul_inv_cancel₀ hd_pos_R.ne']
      have h_gm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (d : ℝ)⁻¹)
        (fun w ↦ 4 * R w ^ 2 * ‖Φ w z‖ ^ 2) (fun _ _ ↦ by positivity) h_w_sum
        (fun _ _ ↦ by positivity)
      have h_prod_rpow (S : Finset (InfinitePlace P.F)) :
          ∏ w ∈ S, (4 * R w ^ 2 * ‖Φ w z‖ ^ 2) ^ ((d : ℝ)⁻¹) =
            (∏ w ∈ S, (4 * R w ^ 2 * ‖Φ w z‖ ^ 2)) ^ ((d : ℝ)⁻¹) := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has, ih,
            Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      rw [h_prod_rpow Finset.univ, ← Finset.mul_sum] at h_gm
      have h1 := mul_le_mul_of_nonneg_left h_gm hd_pos_R.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos_R.ne', one_mul] at h1
    have h_prod_lb : (4 : ℝ) ^ d * (((4 : ℝ) ^ (2 * d))⁻¹ * N_A / D_abs) ≤
        ∏ w : InfinitePlace P.F, (4 * R w ^ 2 * ‖Φ w z‖ ^ 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        hd_eq, hR_prod_sq, mul_one]
      exact mul_le_mul_of_nonneg_left h_norm_z_ge (by positivity)
    have h_simp_lb : (4 : ℝ) ^ d * (((4 : ℝ) ^ (2 * d))⁻¹ * N_A / D_abs) =
        (4 : ℝ)⁻¹ ^ d * (N_A / D_abs) := by
      rw [show (4 : ℝ) ^ (2 * d) = (4 : ℝ) ^ d * (4 : ℝ) ^ d by rw [← pow_add, two_mul],
        inv_pow, mul_inv]
      field_simp [pow_ne_zero d (by norm_num : (4 : ℝ) ≠ 0), hD_pos.ne']
    have h_rpow_lb : (4 : ℝ)⁻¹ * (N_A / D_abs) ^ ((d : ℝ)⁻¹) ≤
        (∏ w : InfinitePlace P.F, (4 * R w ^ 2 * ‖Φ w z‖ ^ 2)) ^ ((d : ℝ)⁻¹) := by
      calc (4 : ℝ)⁻¹ * (N_A / D_abs) ^ ((d : ℝ)⁻¹)
        _ = ((4 : ℝ)⁻¹ ^ d) ^ ((d : ℝ)⁻¹) * (N_A / D_abs) ^ ((d : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ hd_pos_R.ne', Real.rpow_one]
        _ = ((4 : ℝ)⁻¹ ^ d * (N_A / D_abs)) ^ ((d : ℝ)⁻¹) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (h_simp_lb ▸ h_prod_lb) (by positivity)
    have h_sq_ge : ρ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), h_norm_y]
      calc (d : ℝ) / 4 * (N_A / D_abs) ^ ((d : ℝ)⁻¹)
        _ = (d : ℝ) * ((4 : ℝ)⁻¹ * (N_A / D_abs) ^ ((d : ℝ)⁻¹)) := by ring
        _ ≤ (d : ℝ) * (∏ w : InfinitePlace P.F, (4 * R w ^ 2 * ‖Φ w z‖ ^ 2)) ^ ((d : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left h_rpow_lb hd_pos_R.le
        _ ≤ _ := h_amgm
    exact le_of_sq_le_sq h_sq_ge (norm_nonneg y)
  -- Step 5: Apply Banaszczyk's linear transference covering-radius theorem to `ι_R x₀`.
  obtain ⟨v_lat, hv_lat, h_dist⟩ := weak_transference_covering_radius Λ hρ_pos h_dual (ι_R x₀)
  obtain ⟨j, hj_mem, rfl⟩ := hv_lat
  have h_finrank_V : Module.finrank ℝ V = 2 * d := by
    rw [finrank_euclideanSpace, Fintype.card_prod, hd_eq, Fintype.card_fin, mul_comm]
  rw [h_finrank_V] at h_dist
  let x : P.F := x₀ - j
  have hx_dist : ‖ι_R x‖ ^ 2 ≤ 4 * (d : ℝ) * D_abs ^ ((d : ℝ)⁻¹) / N_A ^ ((d : ℝ)⁻¹) := by
    have h1 : ‖ι_R x‖ ≤ (d : ℝ) / ρ := by
      have hsub : ι_R x = ι_R x₀ - ι_R j := map_sub ι_R x₀ j
      rw [hsub]
      refine h_dist.trans_eq ?_
      push_cast; field_simp [hρ_pos.ne']
    have h2 : ‖ι_R x‖ ^ 2 ≤ ((d : ℝ) / ρ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans_eq ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.div_rpow hN_A_pos.le hD_pos.le]
    field_simp [hd_pos_R.ne', (Real.rpow_pos_of_pos hN_A_pos _).ne', (Real.rpow_pos_of_pos hD_pos _).ne']
  -- Verify `x` is in `A⁻¹`, `x ≡ 1 mod 4` at `S₂` (hence `x ≠ 0`), and `π_σ = t₀ * x * star x` is integral & `≡ 1 mod 4`.
  have hx_int : algebraMap P.F (𝔸f P.F) x * a₀.val ∈ Ô P.F := by
    have h4_mem : (4 : 𝔸f P.F) ∈ Ô P.F := natCast_mem (Ô P.F) 4
    have hj_A : algebraMap P.F (𝔸f P.F) j * a₀.val ∈ Ô P.F := by
      have h1 := (Ô P.F).mul_mem h4_mem hj_mem
      have h_eq : (4 : 𝔸f P.F) * (algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half)) =
          algebraMap P.F (𝔸f P.F) j * a₀.val := by
        calc (4 : 𝔸f P.F) * (algebraMap P.F (𝔸f P.F) j * a₀.val * (stdLattice.half * stdLattice.half))
          _ = ((4 : 𝔸f P.F) * (stdLattice.half * stdLattice.half)) * (algebraMap P.F (𝔸f P.F) j * a₀.val) := by ring
          _ = algebraMap P.F (𝔸f P.F) j * a₀.val := by rw [h_four_half, one_mul]
      rwa [h_eq] at h1
    have h_sub : algebraMap P.F (𝔸f P.F) x * a₀.val =
        algebraMap P.F (𝔸f P.F) x₀ * a₀.val - algebraMap P.F (𝔸f P.F) j * a₀.val := by
      simp only [x, map_sub]; ring
    rw [h_sub]; exact (Ô P.F).sub_mem hx₀_int hj_A
  have hx_four (w : FinPlace P.F) (hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal) :
      Valued.v (algebraMap P.F (LocField w) ((x - 1) / 4)) ≤ 1 := by
    have h1 := mem_Ô.1 hx₀_four w
    have h2 := mem_Ô.1 hj_mem w
    have h_j_div4 : Valued.v (algebraMap P.F (LocField w) (j / 4)) ≤ 1 := by
      rw [finAdele_mul_apply, finAdele_mul_apply, Valuation.map_mul, Valuation.map_mul,
        ha₀_dyadic_unit w hw2, mul_one, h_half_sq_w] at h2
      change Valued.v (algebraMap P.F (LocField w) j) * Valued.v (4 : LocField w)⁻¹ ≤ 1 at h2
      rwa [map_div₀, map_ofNat, div_eq_mul_inv, Valuation.map_mul]
    have h_x0_div4 : Valued.v (algebraMap P.F (LocField w) ((x₀ - 1) / 4)) ≤ 1 := by
      simp only [mask, finAdele_mul_apply, idem_apply, S₂, Set.mem_ofPred_eq, hw2, ↓reduceIte,
        one_mul, h_half_sq_w, finAdele_sub_apply, finAdele_one_apply] at h1
      change Valued.v ((4 : LocField w)⁻¹ * (algebraMap P.F (LocField w) x₀ - 1)) ≤ 1 at h1
      rwa [map_div₀, map_sub, map_one, map_ofNat, div_eq_mul_inv, mul_comm]
    have h_eq : (x - 1) / 4 = (x₀ - 1) / 4 - j / 4 := by simp only [x]; ring
    rw [h_eq, map_sub]
    exact (Valuation.map_sub _ _ _).trans (max_le h_x0_div4 h_j_div4)
  have hx_ne : x ≠ 0 := by
    intro hx0
    have h2_not_unit : ¬ IsUnit (2 : 𝓞 P.F) := by
      intro hu
      have hn : IsUnit (Algebra.norm ℤ (2 : 𝓞 P.F)) := hu.map (Algebra.norm ℤ)
      have hnorm : Algebra.norm ℤ (2 : 𝓞 P.F) = 2 ^ Module.finrank ℤ (𝓞 P.F) := by
        simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 P.F) (2 : ℤ)
      rw [hnorm] at hn
      have hgt : 1 < (2 : ℤ) ^ Module.finrank ℤ (𝓞 P.F) :=
        one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'
      rcases Int.isUnit_iff.1 hn with h1 | h1 <;> omega
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span ({(2 : 𝓞 P.F)} : Set (𝓞 P.F)))
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have hm_ne_bot : m ≠ ⊥ := fun hbot ↦ by
      have h2m : (2 : 𝓞 P.F) ∈ m := hm_le (Ideal.subset_span rfl)
      rw [hbot, Ideal.mem_bot] at h2m; norm_num at h2m
    let w₂ : FinPlace P.F := ⟨m, hm_max.isPrime, hm_ne_bot⟩
    have hw₂ : (2 : 𝓞 P.F) ∈ w₂.asIdeal := hm_le (Ideal.subset_span rfl)
    have hle := hx_four w₂ hw₂
    rw [hx0, zero_sub, neg_div, map_neg, Valuation.map_neg, map_div₀, map_one, map_ofNat,
      one_div, map_inv₀] at hle
    exact not_lt_of_ge hle (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 (by simp), h_v4_lt_one w₂ hw₂⟩)
  let x_unit : P.Fˣ := Units.mk0 x hx_ne
  let b : P.Fˣ := b₀ * x_unit
  let π_val : P.F := π₀.val * b.val * star b.val
  have hπ_val_eq : π_val = t₀.val * x * star x := by
    have hx_val : x_unit.val = x := rfl
    change π₀.val * (b₀.val * x_unit.val) * star (b₀.val * x_unit.val) =
      (π₀.val * b₀.val * star b₀.val) * x * star x
    rw [hx_val, star_mul']; ring
  have hπ_int : IsIntegral ℤ π_val := by
    refine algebraMap_mem_Ô.1 ?_
    have h_prod_mem : (algebraMap P.F (𝔸f P.F) x * a₀.val) *
        star (algebraMap P.F (𝔸f P.F) x * a₀.val) ∈ Ô P.F :=
      (Ô P.F).mul_mem hx_int (star_mem_Ô hx_int)
    have h_st_x : star (algebraMap P.F (𝔸f P.F) x) = algebraMap P.F (𝔸f P.F) (star x) :=
      congrArg Prod.snd (star_toAdele x)
    have h_eq : (algebraMap P.F (𝔸f P.F) x * a₀.val) *
        star (algebraMap P.F (𝔸f P.F) x * a₀.val) =
        κ.val.val * algebraMap P.F (𝔸f P.F) π_val := by
      rw [star_mul', h_st_x, hπ_val_eq]
      calc (algebraMap P.F (𝔸f P.F) x * a₀.val) * (algebraMap P.F (𝔸f P.F) (star x) * star a₀.val)
        _ = (a₀.val * star a₀.val) *
              (algebraMap P.F (𝔸f P.F) x * algebraMap P.F (𝔸f P.F) (star x)) := by ring
        _ = (κ.val.val * algebraMap P.F (𝔸f P.F) t₀.val) *
              (algebraMap P.F (𝔸f P.F) x * algebraMap P.F (𝔸f P.F) (star x)) := by rw [ha₀_norm]
        _ = κ.val.val * algebraMap P.F (𝔸f P.F) (t₀.val * x * star x) := by rw [map_mul, map_mul]; ring
    rw [h_eq] at h_prod_mem
    have h_cancel := (Ô P.F).mul_mem κ⁻¹.val.2 h_prod_mem
    have hκ1 : κ⁻¹.val.val * κ.val.val = 1 := congrArg Subtype.val κ.inv_mul
    rwa [← mul_assoc, hκ1, one_mul] at h_cancel
  let π_σ : 𝓞 P.F := ⟨π_val, hπ_int⟩
  have hπ_real : star (π_σ : P.F) = (π_σ : P.F) := by
    have hπ₀_real : star (π₀ : P.F) = π₀ := by
      have h0 : star (κ.val.val * algebraMap P.F (𝔸f P.F) π₀.val) =
          κ.val.val * algebraMap P.F (𝔸f P.F) π₀.val := by
        rw [← h_norm, star_mul', star_star, mul_comm]
      have h1 : κ.val.val * star (algebraMap P.F (𝔸f P.F) π₀.val) =
          κ.val.val * algebraMap P.F (𝔸f P.F) π₀.val := by
        simpa only [star_mul', hκ_star, mul_comm (star (algebraMap P.F (𝔸f P.F) π₀.val))] using h0
      have h2 := congrArg (κ⁻¹.val.val * ·) h1
      simp only [← mul_assoc, ← Subring.coe_mul, κ.inv_mul, Subring.coe_one, one_mul] at h2
      have hst : star (algebraMap P.F (𝔸f P.F) π₀.val) = algebraMap P.F (𝔸f P.F) (star π₀.val) :=
        congrArg Prod.snd (star_toAdele π₀.val)
      exact (algebraMap P.F (𝔸f P.F)).injective (hst.symm.trans h2)
    change star (π₀.val * b.val * star b.val) = π₀.val * b.val * star b.val
    simp only [star_mul', star_star, hπ₀_real]; ring
  have hπ_four : (4 : 𝓞 P.F) ∣ π_σ - 1 := by
    have h_div4_int : IsIntegral ℤ ((π_val - 1) / 4) := by
      refine algebraMap_mem_Ô.1 (mem_Ô.2 fun w ↦ ?_)
      change Valued.v (algebraMap P.F (LocField w) ((π_val - 1) / 4)) ≤ 1
      by_cases hw2 : (2 : 𝓞 P.F) ∈ w.asIdeal
      · have hw2_star : (2 : 𝓞 P.F) ∈ (star w).asIdeal := by
          change star (2 : 𝓞 P.F) ∈ w.asIdeal
          simpa only [star_ofNat] using hw2
        set q_t : LocField w := algebraMap P.F (LocField w) ((t₀.val - 1) / 4)
        set q_x : LocField w := algebraMap P.F (LocField w) ((x - 1) / 4)
        set q_xs : LocField w := algebraMap P.F (LocField w) ((star x - 1) / 4)
        have hqt : Valued.v q_t ≤ 1 := ht₀_four w hw2
        have hqx : Valued.v q_x ≤ 1 := hx_four w hw2
        have hqxs : Valued.v q_xs ≤ 1 := by
          have h_st : q_xs =
              conjLoc (star_star w) (algebraMap P.F (LocField (star w)) ((x - 1) / 4)) := by
            have h1 := congrArg (fun t : 𝔸 P.F ↦ t.snd w) (star_toAdele ((x - 1) / 4))
            change conjLoc (star_star w) (algebraMap P.F (LocField (star w)) ((x - 1) / 4)) =
              algebraMap P.F (LocField w) (star ((x - 1) / 4)) at h1
            rw [star_div₀, star_sub, star_one, star_ofNat] at h1
            exact h1.symm
          rw [h_st, v_conjLoc]
          exact hx_four (star w) hw2_star
        have h4_le : Valued.v (4 : LocField w) ≤ 1 := (h_v4_lt_one w hw2).le
        have h_id : algebraMap P.F (LocField w) ((π_val - 1) / 4) =
            q_t + q_x + q_xs + 4 * (q_t * q_x + q_t * q_xs + q_x * q_xs) +
              4 * (4 * (q_t * q_x * q_xs)) := by
          have h4ne : (4 : LocField w) ≠ 0 := by norm_num
          simp only [q_t, q_x, q_xs, hπ_val_eq, map_div₀, map_sub, map_mul, map_one, map_ofNat]
          field_simp [h4ne]; ring
        rw [h_id]
        have h_mul_le {u₁ u₂ : LocField w} (h1 : Valued.v u₁ ≤ 1) (h2 : Valued.v u₂ ≤ 1) :
            Valued.v (u₁ * u₂) ≤ 1 := by
          rw [map_mul]; exact (mul_le_mul' h1 h2).trans (by simp)
        have h_add_le {u₁ u₂ : LocField w} (h1 : Valued.v u₁ ≤ 1) (h2 : Valued.v u₂ ≤ 1) :
            Valued.v (u₁ + u₂) ≤ 1 := (Valuation.map_add _ _ _).trans (max_le h1 h2)
        exact h_add_le (h_add_le (h_add_le (h_add_le hqt hqx) hqxs)
          (h_mul_le h4_le (h_add_le (h_add_le (h_mul_le hqt hqx) (h_mul_le hqt hqxs)) (h_mul_le hqx hqxs))))
          (h_mul_le h4_le (h_mul_le h4_le (h_mul_le (h_mul_le hqt hqx) hqxs)))
      · have h2_val : Valued.v (2 : LocField w) = 1 := by
          have h2_eq : (2 : LocField w) = algebraMap P.F (LocField w) ((2 : 𝓞 P.F) : P.F) := by
            change (2 : LocField w) = algebraMap P.F (LocField w) (2 : P.F)
            rw [map_ofNat]
          rw [h2_eq, v_algebraMap_eq_intValuation]
          exact w.intValuation_eq_one_iff.2 hw2
        have h4_val : Valued.v (4 : LocField w) = 1 := by
          rw [show (4 : LocField w) = 2 * 2 by norm_num, map_mul, h2_val, one_mul]
        have hv_π : Valued.v (algebraMap P.F (LocField w) π_val) ≤ 1 :=
          mem_Ô.1 (algebraMap_mem_Ô.2 hπ_int) w
        rw [map_div₀, map_sub, map_one, map_ofNat, map_div₀, h4_val, div_one]
        exact (Valuation.map_sub _ _ _).trans (max_le hv_π (by simp))
    refine ⟨⟨(π_val - 1) / 4, h_div4_int⟩, Subtype.ext ?_⟩
    change π_val - 1 = 4 * ((π_val - 1) / 4); ring
  -- Step 6: Sharp archimedean bound `‖w.embedding π_σ‖ ≤ 4 d |disc F|^{1/d} ≤ 16 d² |disc F|`.
  have hπ_sharp (w : InfinitePlace P.F) :
      ‖w.embedding (π_σ : P.F)‖ ≤ actualClassHeightBoundSharp P := by
    have h_coord : ‖w.embedding x‖ ^ 2 / R w ^ 2 ≤ ‖ι_R x‖ ^ 2 := by
      have h_single : ‖((R w)⁻¹ : ℝ) • w.embedding x‖ ^ 2 ≤
          ∑ u : InfinitePlace P.F, ‖((R u)⁻¹ : ℝ) • u.embedding x‖ ^ 2 :=
        Finset.single_le_sum (f := fun u : InfinitePlace P.F ↦ ‖((R u)⁻¹ : ℝ) • u.embedding x‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)
      change _ ≤ ‖toV (fun u ↦ ((R u)⁻¹ : ℝ) • u.embedding x)‖ ^ 2
      rw [h_toV_norm_sq]
      refine le_trans ?_ h_single
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hR_pos w).le), mul_pow, inv_pow,
        div_eq_inv_mul]
    have h_eq_norm : ‖w.embedding (π_σ : P.F)‖ =
        N_A ^ ((d : ℝ)⁻¹) * (‖w.embedding x‖ ^ 2 / R w ^ 2) := by
      change ‖w.embedding π_val‖ = _
      rw [hπ_val_eq, map_mul, map_mul, norm_mul, norm_mul, map_star_complex, norm_star,
        hR_sq w, mul_assoc, ← sq]
      field_simp [(ht₀_norm_pos w).ne']
    rw [h_eq_norm]
    calc N_A ^ ((d : ℝ)⁻¹) * (‖w.embedding x‖ ^ 2 / R w ^ 2)
      _ ≤ N_A ^ ((d : ℝ)⁻¹) * ‖ι_R x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h_coord (Real.rpow_nonneg hN_A_pos.le _)
      _ ≤ N_A ^ ((d : ℝ)⁻¹) * (4 * (d : ℝ) * D_abs ^ ((d : ℝ)⁻¹) / N_A ^ ((d : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hx_dist (Real.rpow_nonneg hN_A_pos.le _)
      _ = actualClassHeightBoundSharp P := by
          have hD_nat : D_abs = ((NumberField.discr P.F).natAbs : ℝ) := by
            rw [hD_abs_def, Nat.cast_natAbs, Int.cast_abs]
          rw [actualClassHeightBoundSharp, hD_nat, hd_def]
          field_simp [(Real.rpow_pos_of_pos hN_A_pos _).ne']
  exact ⟨b, π_σ, rfl, hπ_real, hπ_four, hπ_sharp,
    fun w ↦ (hπ_sharp w).trans (actualClassHeightBoundSharp_le P)⟩

/-- **Explicit stage-uniform & `σ`-uniform base-field actual-class `WeilData` supplier with
`b_σ = 1` fixed explicitly and literal rate
`a_* = ERH.VacuumDescent.uniformGaussianRate P = π / (16 d² |disc F| √(max_τ τ(δ)))`
(`actual-conjugate-presentation-verification.md` §§2–4 eqs. (3)–(9); `conjugate-mean-assembly.md`
§3 eq. (3); `lower-supplier-joins.md` §§1–2; `two-target-check.md` Gaps G2–G4; GoldbachResearch
PR 1501; `lead-c 22:45 UTC`):**
ZERO finite-family `Γ` hypothesis and ZERO existential `a_rate`: for EVERY totally real `k`,
`P : Parameters k`, EVERY stage `s : ℕ`, EVERY `σ : ℂ ≃+* ℂ`, EVERY compatible place embedding
`(Φ', hmk')` (`∀ v x, σ (Φ v x) = Φ' (e v) x`, allowing `σ` and `conjAut σ` to share the
definitionally identical target `WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩`), and EVERY actual base
transport `(π₀, b₀, κ₀)` of `P.F` extending to `(b_geom, κ_s)` on `P.E s`, constructs `b : P.Fˣ`,
star-fixed `π_σ : 𝓞 P.F` (descending to `𝓞 k` via `exists_k_int_of_star_eq_in_F`!) with
`(4 : 𝓞 P.F) ∣ π_σ - 1`, and a COMPLETE Lean `WeilData` in the exact stage-`s` transport class
with `b_σ = 1` fixed explicitly (`W.α = (principalIdele (ιF b) * b_geom) * P.α s`), satisfying
`W.j`, `W.α`, `h_sd`, `h_semi`, AND
`∀ w, ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ' w W.j).im`!
Strictly supersedes the finite-family `Γ` wrapper `exists_stageUniform_actualClass_weilData_conjBy`. -/
theorem exists_explicit_stageUniform_actualClass_weilData_conjBy {k : Type} [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ) (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : InfinitePlace (P.E s) ≃ InfinitePlace (P.E s))
    (he : ∀ (v : InfinitePlace (P.E s)) (x : P.E s), σ (Φ v x) = Φ' (e v) x)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ} {κ₀ : (Ô P.F)ˣ}
    (hψ₀ : ∀ z : 𝔸f P.F, σ (ψf P.F z) = ψf P.F (κ₀.val.val * z))
    (hnorm₀ : b₀.val * star b₀.val = κ₀.val.val * algebraMap P.F (𝔸f P.F) π₀.val)
    {b_geom : (𝔸f (P.E s))ˣ} {κ_s : (Ô (P.E s))ˣ}
    (hψ_s : ∀ z : 𝔸f (P.E s), σ (ψf (P.E s) z) = ψf (P.E s) (κ_s.val.val * z))
    (hnorm_s : b_geom.val * star b_geom.val =
      κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val))
    (him_s : ∀ w : InfinitePlace (P.E s),
      0 < (Φ' w ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im) :
    let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
    ∃ (b : P.Fˣ) (π_σ : 𝓞 P.F) (W : WeilData E'),
      (π_σ : P.F) = π₀.val * b.val * star b.val ∧
      star (π_σ : P.F) = (π_σ : P.F) ∧
      (4 : 𝓞 P.F) ∣ π_σ - 1 ∧
      (∀ w : InfinitePlace P.F, ‖w.embedding (π_σ : P.F)‖ ≤ actualClassHeightBound P) ∧
      @WeilData.j _ _ _ W = (algebraMap P.F (P.E s) (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      @WeilData.α _ _ _ W =
        (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom) * P.α s ∧
      (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom).val *
          star (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom).val =
        κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (π_σ : P.F)) ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)),
        x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      (∀ w : InfinitePlace (P.E s),
        ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ' w (@WeilData.j _ _ _ W)).im) := by
  obtain ⟨b, π_σ, hπ_eq, hπ_real, hπ_four, -, hπ_bd⟩ :=
    exists_actualClass_modFour_rescale_bounded P hψ₀ hnorm₀
  let ιF : P.F →+* P.E s := algebraMap P.F (P.E s)
  let ιInt : 𝓞 P.F →+* 𝓞 (P.E s) := NumberField.RingOfIntegers.mapRingHom ιF
  have hι_coe (x : 𝓞 P.F) : (ιInt x : P.E s) = ιF (x : P.F) := rfl
  have hι_star (x : P.F) : star (ιF x) = ιF (star x) := (map_star_CM ιF x).symm
  let π₀_s : (P.E s)ˣ := Units.map ιF.toMonoidHom π₀
  let b_s : (P.E s)ˣ := Units.map ιF.toMonoidHom b
  let π_s : 𝓞 (P.E s) := ιInt π_σ
  have hπs_eq : (π_s : P.E s) = π₀_s.val * b_s.val * star b_s.val := by
    rw [hι_coe, hπ_eq, map_mul, map_mul, ← hι_star]; rfl
  have hπs_real : star (π_s : P.E s) = (π_s : P.E s) := by
    rw [hι_coe, hι_star, hπ_real]
  have hπs_four : (4 : 𝓞 (P.E s)) ∣ π_s - 1 := by
    obtain ⟨q, hq⟩ := hπ_four
    refine ⟨ιInt q, ?_⟩
    simpa only [π_s, map_sub, map_one, map_mul, map_ofNat] using congrArg ιInt hq
  have him_s' : ∀ w : InfinitePlace (P.E s),
      0 < (Φ' w (π₀_s⁻¹.val * algebraMap P.F (P.E s) P.j₀)).im := fun w ↦ by
    have hinv : π₀_s⁻¹.val = (ιF π₀.val)⁻¹ := by rw [Units.val_inv_eq_inv_val]; rfl
    rw [hinv]; exact him_s w
  have hnorm_s' : b_geom.val * star b_geom.val =
      κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) π₀_s.val := hnorm_s
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  obtain ⟨W, hW_j, hW_α, h_sd, h_semi⟩ :=
    exists_weilData_actualClass_of_modFour P s σ Φ' hmk' e he hψ_s hnorm_s' him_s'
      hπs_eq hπs_real hπs_four 1
  simp only [map_one, inv_one, one_mul, Units.val_one, OneMemClass.coe_one, star_one, one_smul] at hW_α h_sd h_semi
  have hW_j' : @WeilData.j E' _ _ W = (ιF (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
    simpa only [π_s, hι_coe] using hW_j
  have h_fnorm : (principalIdele b_s * b_geom).val * star (principalIdele b_s * b_geom).val =
      κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (ιF (π_σ : P.F)) := by
    have h_st_b : star (principalIdele b_s).val = algebraMap (P.E s) (𝔸f (P.E s)) (star b_s.val) :=
      congrArg Prod.snd (star_toAdele b_s.val)
    calc (principalIdele b_s * b_geom).val * star (principalIdele b_s * b_geom).val
      _ = ((principalIdele b_s).val * star (principalIdele b_s).val) * (b_geom.val * star b_geom.val) := by
          simp only [Units.val_mul, star_mul']; ring
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) b_s.val * algebraMap (P.E s) (𝔸f (P.E s)) (star b_s.val)) *
            (κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) π₀_s.val) := by rw [h_st_b, hnorm_s']; rfl
      _ = κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (π₀_s.val * b_s.val * star b_s.val) := by
          rw [map_mul, map_mul]; ring
      _ = κ_s.val.val * algebraMap (P.E s) (𝔸f (P.E s)) (ιF (π_σ : P.F)) := by rw [← hπs_eq, hι_coe]
  refine ⟨b, π_σ, W, hπ_eq, hπ_real, hπ_four, hπ_bd, hW_j', hW_α, h_fnorm, h_sd, h_semi, fun w ↦ ?_⟩
  let w_s : InfinitePlace (P.E s) := w
  have h_im_pos : 0 < (Φ' w_s ((ιF (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀)).im := by
    have h0 : 0 < (Φ' w_s (@WeilData.j E' _ _ W)).im := W.im_pos w
    rw [hW_j'] at h0
    exact h0
  let wF : InfinitePlace P.F := InfinitePlace.mk ((Φ' w_s).comp ιF)
  have h_norm_π : ‖Φ' w_s (ιF (π_σ : P.F))‖ = ‖wF.embedding (π_σ : P.F)‖ := by
    have h_mk : InfinitePlace.mk ((Φ' w_s).comp ιF) = InfinitePlace.mk wF.embedding :=
      (InfinitePlace.mk_embedding wF).symm
    rcases InfinitePlace.mk_eq_iff.1 h_mk with h1 | h2
    · exact congrArg norm (RingHom.congr_fun h1 (π_σ : P.F))
    · have hc : Φ' w_s (ιF (π_σ : P.F)) = star (wF.embedding (π_σ : P.F)) := by
        simpa [ComplexEmbedding.conjugate_coe_eq] using
          congrArg star (RingHom.congr_fun h2 (π_σ : P.F))
      rw [hc, norm_star]
  have h_re_π : Φ' w_s (ιF (π_σ : P.F)) = ((Φ' w_s (ιF (π_σ : P.F))).re : ℂ) := by
    have hst : star (Φ' w_s (ιF (π_σ : P.F))) = Φ' w_s (ιF (π_σ : P.F)) := by
      rw [← map_star_complex, hι_star, hπ_real]
    have him0 : (Φ' w_s (ιF (π_σ : P.F))).im = 0 := by
      have h1 := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at h1; linarith
    exact Complex.ext rfl (by simp [him0])
  have h_abs_im : |(Φ' w_s ((ιF (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀)).im| =
      1 / (‖wF.embedding (π_σ : P.F)‖ * Real.sqrt ((P.placeRow s w_s).embedding (P.δ : k)).re) := by
    have h_eq1 : (Φ' w_s ((ιF (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀)).im =
        ((Φ' w_s (ιF (π_σ : P.F))).re)⁻¹ * (Φ' w_s (algebraMap P.F (P.E s) P.j₀)).im := by
      conv_lhs => rw [map_mul, map_inv₀, h_re_π, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    have h_abs_re : |(Φ' w_s (ιF (π_σ : P.F))).re| = ‖wF.embedding (π_σ : P.F)‖ := by
      rw [← h_norm_π]
      conv_rhs => rw [h_re_π, Complex.norm_real, Real.norm_eq_abs]
    have hsqrt_pos : 0 < Real.sqrt ((P.placeRow s w_s).embedding (P.δ : k)).re :=
      Real.sqrt_pos.2 (P.δ_totPos _)
    have h_j_abs : |(Φ' w_s (algebraMap P.F (P.E s) P.j₀)).im| =
        1 / Real.sqrt ((P.placeRow s w_s).embedding (P.δ : k)).re := by
      rcases placeEmbedding_j0_eq_pm_I_div_sqrt P s Φ' hmk' w_s with hj | hj
      · rw [hj, Complex.div_ofReal_im, Complex.I_im, abs_of_pos (div_pos one_pos hsqrt_pos)]
      · rw [hj, Complex.neg_im, abs_neg, Complex.div_ofReal_im, Complex.I_im,
          abs_of_pos (div_pos one_pos hsqrt_pos)]
    rw [h_eq1, abs_mul, abs_inv, h_abs_re, h_j_abs, one_div, one_div, mul_inv]
  have h_im_eq : (Φ' w_s ((ιF (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀)).im =
      1 / (‖wF.embedding (π_σ : P.F)‖ * Real.sqrt ((P.placeRow s w_s).embedding (P.δ : k)).re) :=
    (abs_of_pos h_im_pos).symm.trans h_abs_im
  have hπ_norm_pos : 0 < ‖wF.embedding (π_σ : P.F)‖ := by
    have hne : (π_σ : P.F) ≠ 0 := by
      rw [hπ_eq]
      exact mul_ne_zero (mul_ne_zero π₀.ne_zero b.ne_zero) (star_ne_zero.2 b.ne_zero)
    exact norm_pos_iff.2 ((map_ne_zero_iff wF.embedding wF.embedding.injective).2 hne)
  let maxDelta : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun v : InfinitePlace k ↦ (v.embedding (P.δ : k)).re
  have hsqrt_le : Real.sqrt ((P.placeRow s w_s).embedding (P.δ : k)).re ≤ Real.sqrt maxDelta :=
    Real.sqrt_le_sqrt (Finset.le_sup' (fun v : InfinitePlace k ↦ (v.embedding (P.δ : k)).re)
      (Finset.mem_univ (P.placeRow s w_s)))
  have h_den_le : ‖wF.embedding (π_σ : P.F)‖ * Real.sqrt ((P.placeRow s w_s).embedding (P.δ : k)).re ≤
      actualClassHeightBound P * Real.sqrt maxDelta :=
    mul_le_mul (hπ_bd wF) hsqrt_le (Real.sqrt_nonneg _) (actualClassHeightBound_pos P).le
  have h_den_pos : 0 < ‖wF.embedding (π_σ : P.F)‖ * Real.sqrt ((P.placeRow s w_s).embedding (P.δ : k)).re :=
    mul_pos hπ_norm_pos (Real.sqrt_pos.2 (P.δ_totPos _))
  change ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ' w_s (@WeilData.j E' _ _ W)).im
  rw [hW_j', h_im_eq, ERH.VacuumDescent.uniformGaussianRate, mul_one_div]
  rw [actualClassHeightBound] at h_den_le
  dsimp only [maxDelta] at h_den_le
  exact div_le_div_of_nonneg_left Real.pi_pos.le h_den_pos h_den_le

/-! ### Unconditional adelic cyclotomic character on `ψf` and base-field-only stage-uniform supplier -/

/-- For every field automorphism `σ : ℂ ≃+* ℂ`, there exists a unit `ε : (Ô ℚ)ˣ` (the adelic
cyclotomic character of `σ`) such that `σ (ψf E z) = ψf E (finAdeleIncl ℚ E ε * z)` for EVERY
number field `E` and EVERY finite adele `z : 𝔸f E`. -/
private theorem exists_cyclotomicUnit_ψf (σ : ℂ ≃+* ℂ) :
    ∃ ε : (Ô ℚ)ˣ, ∀ (E : Type) [Field E] [NumberField E] (z : 𝔸f E),
      σ (ψf E z) = ψf E (finAdeleIncl ℚ E ε.val.val * z) := by
  let C (t : 𝔸f ℚ) : Set (𝔸f ℚ × 𝔸f ℚ) :=
    {p | σ (ψf ℚ t) = (ψf ℚ (t * p.1) : ℂ) ∧ ψf ℚ (t * (p.1 * p.2)) = ψf ℚ t}
  have hC_closed (t : 𝔸f ℚ) : IsClosed (C t) := by
    refine (isClosed_eq continuous_const
      (continuous_subtype_val.comp (continuous_ψf.comp (continuous_const.mul continuous_fst)))).inter
      (isClosed_eq
        (continuous_ψf.comp (continuous_const.mul (continuous_fst.mul continuous_snd)))
        continuous_const)
  have h_fin (U : Finset (𝔸f ℚ)) :
      ((Ô ℚ : Set (𝔸f ℚ)) ×ˢ (Ô ℚ : Set (𝔸f ℚ)) ∩ ⋂ t ∈ U, C t).Nonempty := by
    obtain ⟨N, hN, hU⟩ := exists_forall_mul_mem_Ô fun t : U ↦ (t : 𝔸f ℚ)
    have : NeZero N := ⟨hN⟩
    have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
      Complex.isPrimitiveRoot_exp N hN
    have hσω : IsPrimitiveRoot (σ (Complex.exp (2 * Real.pi * Complex.I / N))) N :=
      hω.map_of_injective σ.injective
    obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one hσω.pow_eq_one
    obtain ⟨l, -, hl⟩ := hσω.eq_pow_of_pow_eq_one hω.pow_eq_one
    refine ⟨((k : 𝔸f ℚ), (l : 𝔸f ℚ)), ⟨natCast_mem (Ô ℚ) k, natCast_mem (Ô ℚ) l⟩,
      Set.mem_biInter fun t ht ↦ ?_⟩
    have ht_pow : (ψf ℚ t : ℂ) ^ N = 1 := by
      have h1 : ψf ℚ ((N : 𝔸f ℚ) * t) = 1 := ψf_eq_one_of_mem (hU ⟨t, ht⟩)
      have h2 : ψf ℚ (N • t) = 1 := by simpa [nsmul_eq_mul] using h1
      rw [AddChar.map_nsmul_eq_pow] at h2
      simpa [← Circle.coe_pow] using congrArg Subtype.val h2
    obtain ⟨a, -, ha⟩ := hω.eq_pow_of_pow_eq_one ht_pow
    have h_act : σ (ψf ℚ t) = (ψf ℚ t : ℂ) ^ k := by
      rw [← ha, map_pow, ← hk, pow_right_comm]
    have h_undo : ((ψf ℚ t : ℂ) ^ k) ^ l = (ψf ℚ t : ℂ) := by
      rw [← ha, ← pow_mul, ← pow_mul, mul_assoc, mul_comm a, ← mul_assoc, pow_mul, pow_mul, hk, hl]
    refine ⟨?_, ?_⟩
    · have hmul : ψf ℚ (t * (k : 𝔸f ℚ)) = ψf ℚ t ^ k := by
        rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      rw [hmul, Circle.coe_pow, h_act]
    · apply Subtype.ext
      have hmul : ψf ℚ (t * ((k : 𝔸f ℚ) * (l : 𝔸f ℚ))) = (ψf ℚ t ^ k) ^ l := by
        rw [← Nat.cast_mul, mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, pow_mul]
      rw [hmul, Circle.coe_pow, Circle.coe_pow, h_undo]
  obtain ⟨⟨ε, ε'⟩, ⟨hε, hε'⟩, h_mem⟩ :=
    (isCompact_Ô.prod isCompact_Ô).inter_iInter_nonempty C hC_closed h_fin
  rw [Set.mem_iInter] at h_mem
  have h_unit : ε * ε' = 1 :=
    eq_of_forall_ψf_mul_eq fun t ↦ by
      simpa [mul_one] using (h_mem t).2
  let εu : (Ô ℚ)ˣ := Units.mkOfMulEqOne ⟨ε, hε⟩ ⟨ε', hε'⟩ (Subtype.ext h_unit)
  refine ⟨εu, fun E _ _ z ↦ ?_⟩
  obtain ⟨a, ha⟩ := mk_algebraMap_surjective E z
  have h_sub : z - algebraMap E (𝔸f E) a ∈ Ô E := by
    have hq : QuotientAddGroup.mk (s := (Ô E).toAddSubgroup) (algebraMap E (𝔸f E) a) =
        QuotientAddGroup.mk (s := (Ô E).toAddSubgroup) z := ha
    rw [QuotientAddGroup.eq] at hq
    simpa [sub_eq_add_neg, add_comm] using hq
  let q : ℚ := Algebra.trace ℚ E a
  have hψz : ψf E z = ψf ℚ (algebraMap ℚ (𝔸f ℚ) q) := by
    have hz : ψf E z = ψf E (algebraMap E (𝔸f E) a) := by
      have h1 := ψf_eq_one_of_mem h_sub
      rw [AddChar.map_sub_eq_div, div_eq_one] at h1
      exact h1
    rw [hz, ψf_coe, ψf_coe, Algebra.trace_self, LinearMap.id_apply]
  have h_lift (x : Ô ℚ) :
      ψf E (finAdeleIncl ℚ E x.1 * z) = ψf ℚ (x.1 * algebraMap ℚ (𝔸f ℚ) q) := by
    have h_fun : (fun x : Ô ℚ ↦ ψf E (finAdeleIncl ℚ E x.1 * z)) =
        (fun x : Ô ℚ ↦ ψf ℚ (x.1 * algebraMap ℚ (𝔸f ℚ) q)) := by
      refine denseRange_algebraMap_Ô.equalizer
        (continuous_ψf.comp ((continuous_adeleMap (algebraMap ℚ E) |>.comp continuous_subtype_val).mul
          continuous_const))
        (continuous_ψf.comp (continuous_subtype_val.mul continuous_const)) (funext fun r ↦ ?_)
      obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ) |>.1 r.2
      have hcoe : ((algebraMap (𝓞 ℚ) (Ô ℚ) r : Ô ℚ) : 𝔸f ℚ) = (n : 𝔸f ℚ) := by
        change algebraMap ℚ (𝔸f ℚ) r.1 = (n : 𝔸f ℚ)
        rw [← hn]
        simp
      change ψf E (finAdeleIncl ℚ E ((algebraMap (𝓞 ℚ) (Ô ℚ) r : Ô ℚ) : 𝔸f ℚ) * z) =
        ψf ℚ (((algebraMap (𝓞 ℚ) (Ô ℚ) r : Ô ℚ) : 𝔸f ℚ) * algebraMap ℚ (𝔸f ℚ) q)
      rw [hcoe, map_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow,
        AddChar.map_zsmul_eq_zpow, hψz]
    exact congrFun h_fun x
  have h_rat : σ (ψf ℚ (algebraMap ℚ (𝔸f ℚ) q)) =
      (ψf ℚ (εu.val.val * algebraMap ℚ (𝔸f ℚ) q) : ℂ) := by
    have h1 := (h_mem (algebraMap ℚ (𝔸f ℚ) q)).1
    have h2 : εu.val.val = ε := rfl
    rw [h2, mul_comm]
    exact h1
  rw [hψz, h_rat, ← h_lift εu.val]

/-- The canonical adelic cyclotomic unit `cyclotomicUnit σ : (Ô ℚ)ˣ` characterizing the action of
`σ : ℂ ≃+* ℂ` on `ψf E` across every number field `E`. -/
noncomputable def cyclotomicUnit (σ : ℂ ≃+* ℂ) : (Ô ℚ)ˣ :=
  (exists_cyclotomicUnit_ψf σ).choose

/-- Action of `σ : ℂ ≃+* ℂ` on `ψf E` via `cyclotomicUnit σ` for every number field `E`. -/
lemma map_ψf_eq_cyclotomicUnit (σ : ℂ ≃+* ℂ) (E : Type) [Field E] [NumberField E] (z : 𝔸f E) :
    σ (ψf E z) = ψf E (finAdeleIncl ℚ E (cyclotomicUnit σ).val.val * z) :=
  (exists_cyclotomicUnit_ψf σ).choose_spec E z

/-- Uniqueness of the cyclotomic multiplier on `ψf ℚ`. -/
private lemma cyclotomicUnit_unique {σ : ℂ ≃+* ℂ} {ε : (Ô ℚ)ˣ}
    (hε : ∀ z : 𝔸f ℚ, σ (ψf ℚ z) = ψf ℚ (ε.val.val * z)) :
    ε = cyclotomicUnit σ := by
  apply Units.ext
  apply Subtype.ext
  refine eq_of_forall_ψf_mul_eq fun t ↦ ?_
  apply Subtype.ext
  have h1 := hε t
  have h2 := map_ψf_eq_cyclotomicUnit σ ℚ t
  have hid : finAdeleIncl ℚ ℚ (cyclotomicUnit σ).val.val = (cyclotomicUnit σ).val.val :=
    adeleMap_id _
  rw [hid] at h2
  rw [mul_comm t ε.val.val, ← h1, h2, mul_comm]

/-- `star ∘ σ ∘ star` has the exact same adelic cyclotomic unit as `σ`. -/
lemma cyclotomicUnit_star_conj (σ : ℂ ≃+* ℂ) :
    cyclotomicUnit (starRingAut * σ * starRingAut) = cyclotomicUnit σ := by
  refine (cyclotomicUnit_unique fun z ↦ ?_).symm
  have h1 : (starRingAut * σ * starRingAut : ℂ ≃+* ℂ) (ψf ℚ z) =
      star (σ (star (ψf ℚ z : ℂ))) := rfl
  have hst (t : 𝔸f ℚ) : star (ψf ℚ t : ℂ) = (ψf ℚ (-t) : ℂ) := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]
  have hid : finAdeleIncl ℚ ℚ (cyclotomicUnit σ).val.val = (cyclotomicUnit σ).val.val :=
    adeleMap_id _
  rw [h1, hst z, map_ψf_eq_cyclotomicUnit σ ℚ (-z), hid, hst, mul_neg, neg_neg]

/-- The image of `cyclotomicUnit σ` inside `(Ô E)ˣ` for any number field `E`. -/
private noncomputable def cyclotomicUnitE (E : Type) [Field E] [NumberField E] (σ : ℂ ≃+* ℂ) : (Ô E)ˣ :=
  Units.mkOfMulEqOne
    ⟨finAdeleIncl ℚ E (cyclotomicUnit σ).val.val,
      (adeleMap_mem_Ô (algebraMap ℚ E)).2 (cyclotomicUnit σ).val.2⟩
    ⟨finAdeleIncl ℚ E (cyclotomicUnit σ)⁻¹.val.val,
      (adeleMap_mem_Ô (algebraMap ℚ E)).2 (cyclotomicUnit σ)⁻¹.val.2⟩
    (Subtype.ext <| by
      change finAdeleIncl ℚ E (cyclotomicUnit σ).val.val *
          finAdeleIncl ℚ E (cyclotomicUnit σ)⁻¹.val.val = 1
      rw [← map_mul]
      have hmul : (cyclotomicUnit σ).val.val * (cyclotomicUnit σ)⁻¹.val.val = 1 :=
        congrArg Subtype.val (congrArg Units.val (mul_inv_cancel (cyclotomicUnit σ)))
      rw [hmul, map_one])

private lemma cyclotomicUnitE_val (E : Type) [Field E] [NumberField E] (σ : ℂ ≃+* ℂ) :
    (cyclotomicUnitE E σ).val.val = finAdeleIncl ℚ E (cyclotomicUnit σ).val.val := rfl

/-- **Base-field-only stage-uniform actual-class `WeilData` supplier (ZERO stage-`s` reciprocity
data, ZERO `κ₀`/`κ_s`, ZERO `hψ₀`/`hψ_s`, ZERO `b_geom`/`hnorm_s`/`him_s`):**
Given ONLY a base-field Milne FTCM reciprocity pair `(π₀ : P.Fˣ, b₀ : (𝔸f P.F)ˣ)` on the fixed
base CM field `P.F` (independent of `s`), constructs the complete stage-`s` actual-class `WeilData`
certificate for EVERY `s : ℕ` by pushing `b₀` along `finAdeleIncl P.F (P.E s)` and supplying the
cyclotomic action unconditionally via `cyclotomicUnit σ`. -/
theorem exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ) (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : InfinitePlace (P.E s) ≃ InfinitePlace (P.E s))
    (he : ∀ (v : InfinitePlace (P.E s)) (x : P.E s), σ (Φ v x) = Φ' (e v) x)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₀.val)
    (him₀ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im) :
    let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
    let b_geom : (𝔸f (P.E s))ˣ := Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀
    ∃ (b : P.Fˣ) (π_σ : 𝓞 P.F) (W : WeilData E'),
      (π_σ : P.F) = π₀.val * b.val * star b.val ∧
      star (π_σ : P.F) = (π_σ : P.F) ∧
      (4 : 𝓞 P.F) ∣ π_σ - 1 ∧
      (∀ w : InfinitePlace P.F, ‖w.embedding (π_σ : P.F)‖ ≤ actualClassHeightBound P) ∧
      @WeilData.j _ _ _ W = (algebraMap P.F (P.E s) (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      @WeilData.α _ _ _ W =
        (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom) * P.α s ∧
      (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom).val *
          star (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom).val =
        finAdeleIncl ℚ (P.E s) (cyclotomicUnit σ).val.val *
          algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (π_σ : P.F)) ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)),
        x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      (∀ w : InfinitePlace (P.E s),
        ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ' w (@WeilData.j _ _ _ W)).im) := by
  let b_geom : (𝔸f (P.E s))ˣ := Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀
  have hψ₀ : ∀ z : 𝔸f P.F, σ (ψf P.F z) = ψf P.F ((cyclotomicUnitE P.F σ).val.val * z) :=
    fun z ↦ by rw [cyclotomicUnitE_val]; exact map_ψf_eq_cyclotomicUnit σ P.F z
  have hψ_s : ∀ z : 𝔸f (P.E s), σ (ψf (P.E s) z) = ψf (P.E s) ((cyclotomicUnitE (P.E s) σ).val.val * z) :=
    fun z ↦ by rw [cyclotomicUnitE_val]; exact map_ψf_eq_cyclotomicUnit σ (P.E s) z
  have hnorm₀' : b₀.val * star b₀.val =
      (cyclotomicUnitE P.F σ).val.val * algebraMap P.F (𝔸f P.F) π₀.val := by
    rwa [cyclotomicUnitE_val]
  have hnorm_s : b_geom.val * star b_geom.val =
      (cyclotomicUnitE (P.E s) σ).val.val *
        algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) := by
    rw [cyclotomicUnitE_val]
    have h_incl := congrArg (finAdeleIncl P.F (P.E s)) hnorm₀
    have h_comp : finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val) =
        finAdeleIncl ℚ (P.E s) (cyclotomicUnit σ).val.val := by
      change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
        adeleMap (algebraMap ℚ (P.E s)) _
      rw [adeleMap_adeleMap]
      congr 1
    have h_star : finAdeleIncl P.F (P.E s) (star b₀.val) = star b_geom.val := by
      change adeleMap (algebraMap P.F (P.E s)) (star b₀.val) =
        star (adeleMap (algebraMap P.F (P.E s)) b₀.val)
      exact adeleMap_star (algebraMap P.F (P.E s)) b₀.val
    have h_alg : finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) π₀.val) =
        algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) :=
      adeleMap_algebraMap (algebraMap P.F (P.E s)) π₀.val
    rw [map_mul, map_mul, h_star, h_comp, h_alg] at h_incl
    exact h_incl
  have him_s : ∀ w : InfinitePlace (P.E s),
      0 < (Φ' w ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)).im := by
    intro w
    let v : InfinitePlace (P.E s) := e.symm w
    have hv : e v = w := e.apply_symm_apply w
    let φF : P.F →+* ℂ := (Φ v).comp (algebraMap P.F (P.E s))
    have hφF_im : 0 < (φF P.rF).im := by
      change 0 < (Φ v (P.rE s)).im
      exact P.phi_rE_im_pos s v
    have h_eq : Φ' w ((algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀) =
        σ (φF (π₀.val⁻¹ * P.j₀)) := by
      rw [← hv, ← he v]
      simp only [φF, RingHom.comp_apply, map_mul, map_inv₀]
    rw [h_eq]
    exact him₀ φF hφF_im
  simpa only [cyclotomicUnitE_val] using
    exists_explicit_stageUniform_actualClass_weilData_conjBy P s σ Φ' hmk' e he
      hψ₀ hnorm₀' hψ_s hnorm_s him_s

/-! ### Principal-rescaling `u = 1` transport and one-sided raw Shimura reduction of `h_act` -/

/-- Complex conjugation commutes with `CMType.conjBy` on `PlaceEmbedding`:
`(CMType.conjBy (starRingAut * σ * starRingAut)).toPlaceEmbedding = (CMType.conjBy σ).toPlaceEmbedding`. -/
lemma conjBy_star_conj_toPlaceEmbedding_eq {E : Type} [Field E] [cE : CMType E] (σ : ℂ ≃+* ℂ) :
    (cE.conjBy (starRingAut * σ * starRingAut)).toPlaceEmbedding =
      (cE.conjBy σ).toPlaceEmbedding := by
  let σ' : ℂ ≃+* ℂ := starRingAut * σ * starRingAut
  have hpe : ∀ w : InfinitePlace E,
      @PlaceEmbedding.Φ E _ (cE.conjBy σ').toPlaceEmbedding w =
        @PlaceEmbedding.Φ E _ (cE.conjBy σ).toPlaceEmbedding w := by
    intro w
    let v : InfinitePlace E := (placeEquivOfRingEquiv E σ).symm w
    have hv : placeEquivOfRingEquiv E σ v = w := (placeEquivOfRingEquiv E σ).apply_symm_apply w
    have hcomp : (σ' : ℂ →+* ℂ).comp (Φ v) =
        @PlaceEmbedding.Φ E _ (cE.conjBy σ).toPlaceEmbedding w := by
      ext x
      rw [RingHom.comp_apply, ← hv]
      exact cE.conjBy_Phi_star_conj σ v x
    have hv' : placeEquivOfRingEquiv E σ' v = w := by
      change InfinitePlace.mk ((σ' : ℂ →+* ℂ).comp (Φ v)) = w
      rw [hcomp]
      exact (cE.conjBy σ).toPlaceEmbedding.mk_Φ w
    ext x
    calc
      @PlaceEmbedding.Φ E _ (cE.conjBy σ').toPlaceEmbedding w x
          = @PlaceEmbedding.Φ E _ (cE.conjBy σ').toPlaceEmbedding
              (placeEquivOfRingEquiv E σ' v) x := by rw [hv']
      _ = σ' (Φ v x) := (cE.conjBy_Phi σ' v x).symm
      _ = @PlaceEmbedding.Φ E _ (cE.conjBy σ).toPlaceEmbedding w x :=
            RingHom.congr_fun hcomp x
  have hΦ : (cE.conjBy σ').toPlaceEmbedding.Φ = (cE.conjBy σ).toPlaceEmbedding.Φ :=
    funext hpe
  rcases h1 : (cE.conjBy σ').toPlaceEmbedding with ⟨Φ₁, mk₁⟩
  rcases h2 : (cE.conjBy σ).toPlaceEmbedding with ⟨Φ₂, mk₂⟩
  rw [h1, h2] at hΦ
  subst hΦ
  rfl

/-- Exact `u = 1` `WeilDataChange W₁ W₂ r` for a principal-idele rescaling `W₁.α = r * W₂.α`,
`W₁.j * r * star r = W₂.j`, with matching `selfDualAddChar` and `semichar`. -/
private def weilDataChange_principalRescale {E : Type} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) (r : Eˣ)
    (hj : @WeilData.j E _ _ W₁ * (r : E) * star (r : E) = @WeilData.j E _ _ W₂)
    (hα : @WeilData.α E _ _ W₁ = principalIdele r * @WeilData.α E _ _ W₂)
    (hsd : ∀ z : 𝔸f E, @stdLattice.selfDualAddChar E _ _ W₁ z = @stdLattice.selfDualAddChar E _ _ W₂ z)
    (hsemi : ∀ z : 𝔸f E, z ∈ Ô E →
      @stdLattice.semichar E Unit _ _ W₁ _ (fun _ ↦ z) =
        @stdLattice.semichar E Unit _ _ W₂ _ (fun _ ↦ z)) :
    WeilDataChange W₁ W₂ r where
  j_eq := hj
  u := 1
  alpha_eq := by
    change (@WeilData.α E _ _ W₁).val * (1 : 𝔸f E) =
      algebraMap E (𝔸f E) (r : E) * (@WeilData.α E _ _ W₂).val
    rw [mul_one, hα]
    rfl
  selfDualAddChar_eq := hsd
  semichar_eq := hsemi

/-- Rank-1 finite-part jet conjugation predicate for a fixed target scale `t` and `[WeilData E']`. -/
def IsRankOneVacuumJetConj {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ)
    (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩))
    [WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)]
    (t : InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) → ℂ) : Prop :=
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  ∃ F_tgt : 𝒮 (stdSpace E' Unit),
    F_tgt ∈ (stdSpace E' Unit).finitePart ∧
    (∀ x : Unit → 𝔸f (P.E s),
      Space.IsJetConjugateToPi (σ : ℂ →+* ℂ) e s₀ t
        ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
        ((stdSpace E' Unit).ϱ (finVec x) F_tgt))

private lemma transport_rankOneVacuumJetConj_aux
    {E₀ E : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    [Field E] [CMType E] {W₁ W₂ : WeilData E} {r : Eˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    (V₀ : Space E₀ Unit 1)
    (V₁ V₂ : Space E Unit 1) [V₁.IsStd] [V₂.IsStd]
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E₀ ≃ InfinitePlace E}
    {s₀ : InfinitePlace E₀ → ℂ} {t₂ : InfinitePlace E → ℂ}
    (β : 𝔸f E₀ → 𝔸f E)
    {F₂ : @𝒮 E _ _ W₂ Unit _ _ 1 V₂}
    (hF₂ : F₂ ∈ @Space.finitePart E _ _ W₂ Unit _ _ 1 V₂)
    (hJ₂ : ∀ x : Unit → 𝔸f E₀,
      (V₀.jetSeriesPi s₀ (V₀.ϱ (finVec x) V₀.vacElem)).map (σ : ℂ →+* ℂ) =
        (@Space.jetSeriesPi E _ _ W₂ Unit _ _ 1 V₂ t₂
          (@Space.ϱ E _ _ W₂ Unit _ _ 1 V₂ (@finVec E _ _ W₂ Unit (β ∘ x)) F₂)).rename
          (Prod.map e.symm id)) :
    ∃ F₁ : @𝒮 E _ _ W₁ Unit _ _ 1 V₁,
      F₁ ∈ @Space.finitePart E _ _ W₁ Unit _ _ 1 V₁ ∧
      ∀ x : Unit → 𝔸f E₀,
        (V₀.jetSeriesPi s₀ (V₀.ϱ (finVec x) V₀.vacElem)).map (σ : ℂ →+* ℂ) =
          (@Space.jetSeriesPi E _ _ W₁ Unit _ _ 1 V₁ (fun w ↦ D.phase w * t₂ w)
            (@Space.ϱ E _ _ W₁ Unit _ _ 1 V₁ (@finVec E _ _ W₁ Unit (β ∘ x)) F₁)).rename
            (Prod.map e.symm id) := by
  obtain ⟨c, -, hjet⟩ := D.exists_jetSeriesPi_eq V₁ V₂
  refine ⟨c • D.modelMap V₁ V₂ F₂,
    (@Space.finitePart E _ _ W₁ Unit _ _ 1 V₁).smul_mem c (D.map_mem_finitePart V₁ V₂ hF₂),
    fun x ↦ ?_⟩
  have hmap := D.map_finVec (V₁ := V₁) (V₂ := V₂) (β ∘ x) F₂
  have hu1 : D.u.val • (β ∘ x) = β ∘ x := by
    funext i
    rw [hu]
    exact one_mul (β (x i))
  rw [hu1] at hmap
  have h_rho :
      @Space.ϱ E _ _ W₁ Unit _ _ 1 V₁ (@finVec E _ _ W₁ Unit (β ∘ x)) (c • D.modelMap V₁ V₂ F₂) =
      c • D.modelMap V₁ V₂
        (@Space.ϱ E _ _ W₂ Unit _ _ 1 V₂ (@finVec E _ _ W₂ Unit (β ∘ x)) F₂) := by
    rw [map_smul, hmap]
  have h_ser :
      @Space.jetSeriesPi E _ _ W₁ Unit _ _ 1 V₁ (fun w ↦ D.phase w * t₂ w)
        (@Space.ϱ E _ _ W₁ Unit _ _ 1 V₁ (@finVec E _ _ W₁ Unit (β ∘ x))
          (c • D.modelMap V₁ V₂ F₂)) =
      @Space.jetSeriesPi E _ _ W₂ Unit _ _ 1 V₂ t₂
        (@Space.ϱ E _ _ W₂ Unit _ _ 1 V₂ (@finVec E _ _ W₂ Unit (β ∘ x)) F₂) := by
    rw [h_rho, map_smul, ← hjet t₂]
  rw [h_ser]
  exact hJ₂ x

private lemma transport_rankOneVacuumJetConj
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ}
    {hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {W₁ W₂ : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {r : (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)ˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) → ℂ}
    (h₂ : @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ Φ' hmk' e W₂ t₂) :
    @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ Φ' hmk' e W₁ (fun w ↦ D.phase w * t₂ w) := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  obtain ⟨F₂, hF₂, hJ₂⟩ := h₂
  exact transport_rankOneVacuumJetConj_aux D hu
    (stdSpace (P.E s) Unit) (stdSpace E' Unit) (stdSpace E' Unit)
    id hF₂ hJ₂

/-- Single-`σ` rank-1 raw Shimura-reciprocity datum for a fixed `(Φ', hmk', W_raw)` (NO `4 ∣ π₀ - 1`,
NO `ERH.VacuumDescent.uniformGaussianRate P`, NO `σ'` pair, NO `WeilDataChange`, NO `ν_emb`, and
NO `selfDualAddChar` hypothesis — `selfDualAddChar` compatibility is deduced automatically from the
actual-class norm equation). -/
def IsRawOneSidedCMThetaConjAt {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ)
    (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩))
    [WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)]
    (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) : Prop :=
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  b₀.val * star b₀.val =
    finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₀.val ∧
  (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im) ∧
  (WeilData.j : E') = (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
  (WeilData.α : (𝔸f E')ˣ) = Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s ∧
  (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
    σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
      stdLattice.semichar (E := E') (fun _ : Unit ↦ z)) ∧
  ∃ t_raw : InfinitePlace E' → ℂ,
    (∀ w, t_raw w ≠ 0) ∧
    (∀ τ : P.Φ s, Real.log (‖t_raw (e τ)‖ ^ 2) =
      μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
    IsRankOneVacuumJetConj P s s₀ σ Φ' hmk' e t_raw

/-- **Principal-rescaling `u = 1` transport onto the Banaszczyk-bounded `WeilData`:**
Given a raw actual-class Shimura tuple `IsRawOneSidedCMThetaConjAt` for `σ : ℂ ≃+* ℂ`
(requiring NEITHER `4 ∣ π₀ - 1` NOR `ERH.VacuumDescent.uniformGaussianRate P`!), rescales by
`b : P.Fˣ` via `exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField` to produce
`W` with `(4 : 𝓞 P.F) ∣ π_σ - 1` and `ERH.VacuumDescent.uniformGaussianRate P ≤ π * Im(Φ' w W.j)`,
and transports `(t_raw, F_raw)` along `D : WeilDataChange W W_raw r` with **`D.u = 1`**, preserving
`b = 1` identically and `‖t w‖ = ‖t_raw w‖` at every place `w`. -/
theorem exists_stageUniform_actualClass_transport_of_raw
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F] (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ)
    (Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ)
    (hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w)
    (e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩))
    (he : ∀ (v : P.Φ s) (x : P.E s), σ (Φ v x) = Φ' (e v) x)
    [W_raw : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)]
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (h_raw : IsRawOneSidedCMThetaConjAt P s s₀ F μ_emb σ Φ' hmk' e π₀ b₀) :
    let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
    let b_geom : (𝔸f (P.E s))ˣ := Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀
    ∃ (b : P.Fˣ) (π_σ : 𝓞 P.F) (W : WeilData E'),
      (π_σ : P.F) = π₀.val * b.val * star b.val ∧
      star (π_σ : P.F) = (π_σ : P.F) ∧
      (4 : 𝓞 P.F) ∣ π_σ - 1 ∧
      @WeilData.j E' _ _ W = (algebraMap P.F (P.E s) (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      @WeilData.α E' _ _ W =
        (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom) * P.α s ∧
      (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom).val *
          star (principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b) * b_geom).val =
        finAdeleIncl ℚ (P.E s) (cyclotomicUnit σ).val.val *
          algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (π_σ : P.F)) ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)),
        x ∈ stdLattice (P.E s) n →
          σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      (∀ w : InfinitePlace (P.E s),
        ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ' w (@WeilData.j E' _ _ W)).im) ∧
      ∃ t : InfinitePlace E' → ℂ,
        (∀ w, t w ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t (e τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ Φ' hmk' e W t := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  obtain ⟨hnorm₀, him₀, hW_raw_j, hW_raw_α, hsemi_raw,
    t_raw, ht_raw, hμ_raw, hJ_raw⟩ := h_raw
  obtain ⟨b, π_σ, W, hπ_eq, hπ_real, hπ_four, -, hW_j, hW_α, h_fnorm, hsd, hsemi, hrate⟩ :=
    exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField P s σ Φ' hmk' e he
      hnorm₀ him₀
  let r : E'ˣ := Units.map (algebraMap P.F (P.E s)).toMonoidHom b
  let ι : P.F →+* E' := algebraMap P.F (P.E s)
  have hj_rel : @WeilData.j E' _ _ W * (r : E') * star (r : E') = @WeilData.j E' _ _ W_raw := by
    have hW_j' : @WeilData.j E' _ _ W = (ι (π_σ : P.F))⁻¹ * ι P.j₀ := hW_j
    have hW_raw_j' : @WeilData.j E' _ _ W_raw = (ι π₀.val)⁻¹ * ι P.j₀ := hW_raw_j
    rw [hW_j', hW_raw_j']
    have hπ_s : ι (π_σ : P.F) = ι π₀.val * (r : E') * star (r : E') := by
      change algebraMap P.F (P.E s) (π_σ : P.F) =
        algebraMap P.F (P.E s) π₀.val * algebraMap P.F (P.E s) b.val *
          star (algebraMap P.F (P.E s) b.val)
      rw [hπ_eq, map_mul, map_mul, ← map_star_CM]
    have hr_ne : (r : E') ≠ 0 := r.ne_zero
    have hrs_ne : star (r : E') ≠ 0 := star_ne_zero.2 hr_ne
    have hπ₀_ne : ι π₀.val ≠ 0 := (map_ne_zero ι).2 π₀.ne_zero
    rw [hπ_s]
    field_simp [hπ₀_ne, hr_ne, hrs_ne]
  have hα_rel : @WeilData.α E' _ _ W = principalIdele r * @WeilData.α E' _ _ W_raw := by
    rw [hW_α, hW_raw_α, mul_assoc]
    rfl
  have h_raw_norm :
      (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ : (𝔸f E')ˣ).val *
          star (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ : (𝔸f E')ˣ).val =
        finAdeleIncl ℚ (P.E s) (cyclotomicUnit σ).val.val *
          algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) := by
    have h_incl := congrArg (finAdeleIncl P.F (P.E s)) hnorm₀
    have h_comp : finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val) =
        finAdeleIncl ℚ (P.E s) (cyclotomicUnit σ).val.val := by
      change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
        adeleMap (algebraMap ℚ (P.E s)) _
      rw [adeleMap_adeleMap]
      congr 1
    have h_star : finAdeleIncl P.F (P.E s) (star b₀.val) =
        star (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ : (𝔸f E')ˣ).val :=
      adeleMap_star (algebraMap P.F (P.E s)) b₀.val
    have h_alg : finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) π₀.val) =
        algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) :=
      adeleMap_algebraMap (algebraMap P.F (P.E s)) π₀.val
    rw [map_mul, map_mul, h_star, h_comp, h_alg] at h_incl
    exact h_incl
  have hsd_fun : @stdLattice.selfDualAddChar E' _ _ W = @stdLattice.selfDualAddChar E' _ _ W_raw :=
    selfDualAddChar_eq_of_actualClass W W_raw hW_j hW_raw_j hW_α hW_raw_α h_fnorm h_raw_norm
  have hsd_eq (z : 𝔸f E') :
      @stdLattice.selfDualAddChar E' _ _ W z = @stdLattice.selfDualAddChar E' _ _ W_raw z :=
    congrArg (fun f ↦ f z) hsd_fun
  have hsemi_eq (z : 𝔸f E') (hz : z ∈ Ô E') :
      @stdLattice.semichar E' Unit _ _ W _ (fun _ ↦ z) =
        @stdLattice.semichar E' Unit _ _ W_raw _ (fun _ ↦ z) :=
    (hsemi (fun _ : Unit ↦ z) (fun _ ↦ hz)).symm.trans (hsemi_raw z hz)
  let D : WeilDataChange W W_raw r :=
    weilDataChange_principalRescale W W_raw r hj_rel hα_rel hsd_eq hsemi_eq
  refine ⟨b, π_σ, W, hπ_eq, hπ_real, hπ_four, hW_j, hW_α, h_fnorm, hsd, hsemi, hrate,
    fun w ↦ D.phase w * t_raw w,
    fun w ↦ mul_ne_zero (D.phase_ne_zero w) (ht_raw w),
    fun τ ↦ by
      have htn : ‖D.phase (e τ) * t_raw (e τ)‖ = ‖t_raw (e τ)‖ := by simp [D.norm_phase]
      rw [htn, hμ_raw τ],
    transport_rankOneVacuumJetConj D rfl hJ_raw⟩

/-- **The exact single-`σ` Shimura reciprocity / CM-theta conjugation statement still needing a
Lean proof (`02:55 UTC ASSIGNMENTS.md` row `carbon-30`):**
Requires ONLY `IsRawOneSidedCMThetaConjAt` for each single `σ : ℂ ≃+* ℂ` — ZERO `σ'` pair,
ZERO `W₁/W₂`, ZERO `WeilDataChange`, ZERO `4 ∣ π - 1`, ZERO `uniformGaussianRate P`, ZERO `ν_emb`,
ZERO `b_geom`, and ZERO `κ`. -/
def RawOneSidedCMThetaConjugation {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ,
    ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ)
      (W_raw : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W_raw π₀ b₀

private lemma transport_raw_conj {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ} {σ' : ℂ ≃+* ℂ}
    {Φ₁ Φ₂ : InfinitePlace (P.E s) → P.E s →+* ℂ}
    {hmk₁ : ∀ w, InfinitePlace.mk (Φ₁ w) = w}
    {hmk₂ : ∀ w, InfinitePlace.mk (Φ₂ w) = w}
    (hΦ : Φ₁ = Φ₂)
    {e₁ e₂ : P.Φ s ≃ InfinitePlace (P.E s)} (he : e₁ = e₂)
    (h : ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ)
      (W_raw : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ₁, hmk₁⟩)),
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ' Φ₁ hmk₁ e₁ W_raw π₀ b₀) :
    ∃ (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ)
      (W_raw : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ₂, hmk₂⟩)),
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ' Φ₂ hmk₂ e₂ W_raw π₀ b₀ := by
  subst hΦ
  subst he
  exact h

/-- **Two-target actual-class transport assembly from a single one-sided `RawOneSidedCMThetaConjugation`:**
Combines `exists_stageUniform_actualClass_transport_of_raw` (at `σ` and `σ' = star ∘ σ ∘ star`),
`conjBy_star_conj_toPlaceEmbedding_eq`, `cyclotomicUnit_star_conj`, and
`New.WeilDataChange.exists_of_actualClass_subfield` (`CrossWeilData` + `TwoTargetsCharacters`)
to produce BOTH Banaszczyk-bounded targets `(W₁, W₂, r, D : WeilDataChange W₁ W₂ r)` with
`ERH.VacuumDescent.uniformGaussianRate P ≤ π * Im(Φ w W₁.j)` AND the transported rank-1 vectors
`(t₁, t₂, F₁, F₂)` satisfying the exact symmetrized lower-table identity
`(μ_emb (σ|_F) τ + μ_emb (σ'|_F) τ) / 2 = Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)`. -/
theorem exists_twoTarget_actualClass_transport_of_rawShimura
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    (h_raw : RawOneSidedCMThetaConjugation P s s₀ F μ_emb)
    (σ : ℂ ≃+* ℂ) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let σ' : ℂ ≃+* ℂ := starRingAut * σ * starRingAut
    let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
    ∃ (W₁ W₂ : WeilData E') (r : E'ˣ),
      Nonempty (WeilDataChange W₁ W₂ r) ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₁ z) ∧
      (∀ z : 𝔸f (P.E s),
        σ' (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W₂ z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₁ _ x) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ' (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W₂ _ x) ∧
      (∀ w : InfinitePlace E',
        ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W₁)).im) ∧
      ∃ (t₁ t₂ : InfinitePlace E' → ℂ),
        (∀ w, t₁ w ≠ 0) ∧ (∀ w, t₂ w ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        (∀ τ : P.Φ s, Real.log (‖t₂ (e τ)‖ ^ 2) =
          μ_emb (σ'.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        (∀ τ : P.Φ s,
          (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ +
            μ_emb (σ'.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) / 2 =
          Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖)) ∧
        @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
          (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e W₁ t₁ ∧
        @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ'
          (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e W₂ t₂ := by
  let σ' : ℂ ≃+* ℂ := starRingAut * σ * starRingAut
  let Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ := (CMType.conjBy σ).toPlaceEmbedding.Φ
  have hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w := (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  have hΦ : (CMType.conjBy σ').toPlaceEmbedding.Φ = Φ' :=
    congrArg (@PlaceEmbedding.Φ (P.E s) _) (conjBy_star_conj_toPlaceEmbedding_eq σ)
  have he_eq : placeEquivOfRingEquiv (P.E s) σ' = placeEquivOfRingEquiv (P.E s) σ := by
    refine Equiv.ext fun v ↦ ?_
    change InfinitePlace.mk ((σ' : ℂ →+* ℂ).comp (Φ v)) = placeEquivOfRingEquiv (P.E s) σ v
    have hcomp : (σ' : ℂ →+* ℂ).comp (Φ v) = Φ' (placeEquivOfRingEquiv (P.E s) σ v) := by
      ext x
      exact CMType.conjBy_Phi_star_conj σ v x
    rw [hcomp]
    exact hmk' _
  obtain ⟨π₀₁, b₀₁, W_r₁, h_r₁⟩ := h_raw σ
  obtain ⟨b₁, π₁, W₁, -, -, hπ₁_four, hW₁_j, hW₁_α, hf₁, hsd₁, hsemi₁, hrate₁,
    t₁, ht₁, hμ₁, hJ₁⟩ :=
    @exists_stageUniform_actualClass_transport_of_raw k _ _ _ P s s₀ F _ μ_emb σ Φ' hmk' e
      (CMType.conjBy_Phi σ) W_r₁ π₀₁ b₀₁ h_r₁
  obtain ⟨π₀₂, b₀₂, W_r₂, h_r₂⟩ := transport_raw_conj hΦ he_eq (h_raw σ')
  obtain ⟨b₂, π₂, W₂, -, -, hπ₂_four, hW₂_j, hW₂_α, hf₂, hsd₂, hsemi₂, -,
    t₂, ht₂, hμ₂, hJ₂⟩ :=
    @exists_stageUniform_actualClass_transport_of_raw k _ _ _ P s s₀ F _ μ_emb σ' Φ' hmk' e
      (CMType.conjBy_Phi_star_conj σ) W_r₂ π₀₂ b₀₂ h_r₂
  rw [cyclotomicUnit_star_conj σ] at hf₂
  have hj₀ : IsIntegral ℤ (algebraMap P.F (P.E s) P.j₀)⁻¹ := by
    have h_eq : (WeilData.j : P.E s)⁻¹ = 1 - (1 + 1) * ((1 - (WeilData.j : P.E s)⁻¹) / 2) := by ring
    change IsIntegral ℤ (WeilData.j : P.E s)⁻¹
    rw [h_eq]
    exact isIntegral_one.sub ((isIntegral_one.add isIntegral_one).mul WeilData.isIntegral_traceOne)
  obtain ⟨r, hD⟩ := WeilDataChange.exists_of_actualClass_subfield (F := P.F) (E := E')
    (algebraMap P.F (P.E s)) W₁ W₂ (j₀ := algebraMap P.F (P.E s) P.j₀) (π₁ := π₁) (π₂ := π₂)
    (α₀ := P.α s)
    (f₁ := principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b₁) *
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀₁)
    (f₂ := principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b₂) *
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀₂)
    (κ := finAdeleIncl ℚ (P.E s) (cyclotomicUnit σ).val.val)
    (σ := σ) (σ' := σ') (fun _ ↦ rfl) (map_ψf_eq_cyclotomicUnit σ (P.E s)) hj₀
    hW₁_j hW₂_j hW₁_α hW₂_α hf₁ hf₂ hπ₁_four hπ₂_four
  have hμ_mid (τ : P.Φ s) :
      (μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ +
        μ_emb (σ'.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) / 2 =
      Real.log (‖t₂ (e τ)‖ * ‖t₁ (e τ)‖) := by
    rw [← hμ₁ τ, ← hμ₂ τ, Real.log_pow, Real.log_pow,
      Real.log_mul (norm_ne_zero_iff.2 (ht₂ (e τ))) (norm_ne_zero_iff.2 (ht₁ (e τ)))]
    push_cast
    ring
  exact ⟨W₁, W₂, r, hD, hsd₁, hsd₂, hsemi₁, hsemi₂, hrate₁,
    t₁, t₂, ht₁, ht₂, hμ₁, hμ₂, hμ_mid, hJ₁, hJ₂⟩

/-- **Minimal single-`σ`, single-`W` rank-1 CM-theta conjugation target (Team C `carbon-30` / Team E T10):**
For each single `σ : ℂ ≃+* ℂ` and each single Banaszczyk-bounded actual-class `W : WeilData E'`
(supplied unconditionally by `exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField`
+ `ERH.PhysicalTransport.exists_actualClass_base_reciprocity_of_cyclotomic`), asks ONLY for a single
rank-1 scale `t : InfinitePlace E' → ℂ` and rank-1 finite-part vector `F_tgt ∈ (stdSpace E' Unit).finitePart`
conjugating the vacuum translates `ϱ(finVec x) vacElem` at `(σ, e, s₀, t)` with
`Real.log (‖t (e τ)‖ ^ 2) = μ_emb (σ|_F) τ`.
ZERO `(π₀, b₀)`, ZERO `σ₁`, ZERO `σ'`, ZERO `(W₁, W₂)` pair, ZERO `WeilDataChange`, ZERO `ν_emb`,
ZERO `b_geom`, ZERO `κ`. -/
def SingleSigmaCMThetaConjugation {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ,
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
    ∀ (W : WeilData E'),
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) →
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) →
      (∀ w : InfinitePlace E',
        ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w (@WeilData.j E' _ _ W)).im) →
      ∃ t : InfinitePlace E' → ℂ,
        (∀ w, t w ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t (e τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
          (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e W t

/-- A prescribed polarized bottom idele class admits bounded Weil data at every stage.
The normalization changes its finite label only by the displayed bottom field scalar. -/
theorem exists_bounded_weilData_in_principal_class
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ) {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₀.val)
    (him₀ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (b π₁ : P.Fˣ) (W : WeilData E'),
      let b₁ := principalIdele b * b₀
      π₁.val = π₀.val * b.val * star b.val ∧
      b₁.val * star b₁.val = finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₁.val ∧
      (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₁.val⁻¹ * P.j₀))).im) ∧
      W.j = (algebraMap P.F (P.E s) π₁.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      W.α = Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₁ * P.α s ∧
      (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      (∀ w : InfinitePlace E', ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w W.j).im) := by
  let Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ := (CMType.conjBy σ).toPlaceEmbedding.Φ
  have hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w := (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
  let e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) :=
    placeEquivOfRingEquiv (P.E s) σ
  obtain ⟨b, π_σ, W, hπ_eq, -, -, -, hW_j, hW_α, -, hsd, hsemi, hrate⟩ :=
    exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField P s σ Φ' hmk' e
      (CMType.conjBy_Phi σ) hnorm₀ him₀
  have hπ_ne : (π_σ : P.F) ≠ 0 := by
    rw [hπ_eq]
    exact mul_ne_zero (mul_ne_zero π₀.ne_zero b.ne_zero) (star_ne_zero.2 b.ne_zero)
  let π₁ : P.Fˣ := Units.mk0 (π_σ : P.F) hπ_ne
  let b₁ : (𝔸f P.F)ˣ := principalIdele b * b₀
  have hnorm₁ : b₁.val * star b₁.val =
      finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₁.val := by
    have hb_princ : (principalIdele b).val * star (principalIdele b).val =
        algebraMap P.F (𝔸f P.F) (b.val * star b.val) := by
      have hst : star (algebraMap P.F (𝔸f P.F) b.val) = algebraMap P.F (𝔸f P.F) (star b.val) := by
        simp
      change algebraMap P.F (𝔸f P.F) b.val * star (algebraMap P.F (𝔸f P.F) b.val) = _
      rw [hst, ← map_mul]
    calc
      b₁.val * star b₁.val =
          ((principalIdele b).val * star (principalIdele b).val) * (b₀.val * star b₀.val) := by
        simp only [b₁, Units.val_mul, star_mul']
        ring
      _ = algebraMap P.F (𝔸f P.F) (b.val * star b.val) *
            (finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₀.val) := by
        rw [hb_princ, hnorm₀]
      _ = finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val *
            algebraMap P.F (𝔸f P.F) (π₀.val * b.val * star b.val) := by
        simp only [map_mul]
        ring
      _ = finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₁.val := by
        change _ = finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val *
          algebraMap P.F (𝔸f P.F) (π_σ : P.F)
        rw [hπ_eq]
  have him₁ (φF : P.F →+* ℂ) (hφ : 0 < (φF P.rF).im) :
      0 < (σ (φF (π₁.val⁻¹ * P.j₀))).im := by
    have h_mul : σ (φF (b.val * star b.val)) = ((‖σ (φF b.val)‖ ^ 2 : ℝ) : ℂ) := by
      have h_st : σ (φF (star b.val)) = star (σ (φF b.val)) := by
        simpa [RingHom.comp_apply] using map_star_complex ((σ : ℂ →+* ℂ).comp φF) b.val
      rw [map_mul, map_mul, h_st, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hbb_pos : 0 < ‖σ (φF b.val)‖ ^ 2 := by
      have hne : σ (φF b.val) ≠ 0 :=
        (map_ne_zero σ.toRingHom).2 ((map_ne_zero φF).2 b.ne_zero)
      exact sq_pos_of_pos (norm_pos_iff.2 hne)
    have h_eq : σ (φF (π₁.val⁻¹ * P.j₀)) =
        (((‖σ (φF b.val)‖ ^ 2)⁻¹ : ℝ) : ℂ) * σ (φF (π₀.val⁻¹ * P.j₀)) := by
      have hπ_inv : π₁.val⁻¹ * P.j₀ = (b.val * star b.val)⁻¹ * (π₀.val⁻¹ * P.j₀) := by
        have hπ' : π₁.val = π₀.val * (b.val * star b.val) := by
          change (π_σ : P.F) = _; rw [hπ_eq, mul_assoc]
        rw [hπ', mul_inv_rev, mul_assoc]
      rw [hπ_inv, map_mul, map_mul, map_inv₀, map_inv₀, h_mul, Complex.ofReal_inv]
    rw [h_eq, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 hbb_pos) (him₀ φF hφ)
  have hW_α₁ : @WeilData.α (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) _ _ W =
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₁ * P.α s := by
    rw [hW_α]
    congr 1
    apply Units.ext
    change algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) b.val) *
        finAdeleIncl P.F (P.E s) b₀.val =
      finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) b.val * b₀.val)
    rw [map_mul, adeleMap_algebraMap]
  exact ⟨b, π₁, W, hπ_eq, hnorm₁, him₁, hW_j, hW_α₁, hsd, hsemi, hrate⟩

private theorem polarizer_principal_quotient {E : Type} [Field E] [StarRing E]
    {x x₀ j j' j₀ : E} (c q : Eˣ) (hx₀ : x₀ ≠ 0)
    (hx : x = x₀ * c.val * star c.val) (hj : j = x⁻¹ * j₀)
    (hj' : j' * (q.val * star q.val) = x₀⁻¹ * j₀) :
    j * (c / q).val * star (c / q).val = j' := by
  rw [Units.val_div_eq_div_val, star_div₀, hj, hx]
  apply mul_right_cancel₀ (mul_ne_zero q.ne_zero (star_ne_zero.2 q.ne_zero))
  rw [hj']
  field_simp [hx₀, c.ne_zero, star_ne_zero.2 c.ne_zero, q.ne_zero, star_ne_zero.2 q.ne_zero]

private theorem selfDualAddChar_principal {E : Type} [Field E] [CMType E]
    (W W₀ : WeilData E) (r : Eˣ)
    (hj : W.j * r.val * star r.val = W₀.j)
    (hα : W.α = principalIdele r * W₀.α) (z : 𝔸f E) :
    @stdLattice.selfDualAddChar E _ _ W z = @stdLattice.selfDualAddChar E _ _ W₀ z := by
  apply congrArg (fun x : 𝔸f E ↦ (ψf E x : ℂ))
  change algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val * z =
    algebraMap E (𝔸f E) W₀.j * W₀.α.val * star W₀.α.val * z
  rw [hα, ← hj]
  change _ * (algebraMap E (𝔸f E) r.val * W₀.α.val) *
    star (algebraMap E (𝔸f E) r.val * W₀.α.val) * z = _
  simp only [map_mul, star_mul', star_algebraMap_finAdele]
  ring

section

variable
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ) (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ) (σ : ℂ ≃+* ℂ)
    (π₀ : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (q : (P.E s)ˣ)
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hn : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (cyclotomicUnit σ).val.val * algebraMap P.F (𝔸f P.F) π₀.val)
    (hi : ∀ φ : P.F →+* ℂ, 0 < (φ P.rF).im → 0 < (σ (φ (π₀.val⁻¹ * P.j₀))).im)
    (hJ : (show P.E s from W₀.j) * (q.val * star q.val) =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hA : (show (𝔸f (P.E s))ˣ from W₀.α) =
      principalIdele q * (b₀.map (finAdeleIncl P.F (P.E s)).toMonoidHom) * P.α s)
    (hsemi : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar _ Unit _ _ W₀ _ (fun _ ↦ z))
    (ht : let e := placeEquivOfRingEquiv (P.E s) σ
      ∃ t : P.Φ s → ℂ, (∀ w, t w ≠ 0) ∧
        (∀ v, Real.log (‖t (e v)‖ ^ 2) = μ (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom v) ∧
        @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ (CMType.conjBy σ).toPlaceEmbedding.Φ
          (CMType.conjBy σ).toPlaceEmbedding.mk_Φ e W₀ t)

include hn hi hJ hA hsemi

/-- Normalize a marked jet at its specified scale. The same principal change and
phased jet realize the bounded frame and the raw one-sided reading. -/
theorem exists_raw_of_principal_stage_frame_at_scale
    (t : P.Φ s → ℂ) (ht₀ : ∀ w, t w ≠ 0)
    (hμ : ∀ v, Real.log (‖t (placeEquivOfRingEquiv (P.E s) σ v)‖ ^ 2) =
      μ (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom v)
    (hjets : @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ (CMType.conjBy σ).toPlaceEmbedding.Φ
      (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ) W₀ t) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (c π₁ : P.Fˣ) (W : WeilData E'),
      π₁.val = π₀.val * c.val * star c.val ∧
      (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      (∀ w : InfinitePlace E', ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w W.j).im) ∧
      ∃ D : WeilDataChange W W₀ (c.map (algebraMap P.F (P.E s)).toMonoidHom / q), D.u = 1 ∧
      @IsRankOneVacuumJetConj k _ _ _ P s s₀ σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ)
        W (fun w ↦ D.phase w * t w) ∧
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ)
        W π₁ (principalIdele c * b₀) := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  obtain ⟨c,π₁,W,hπ,hn',hi',hj,hα,hd,hs,rate⟩ := exists_bounded_weilData_in_principal_class P s σ hn hi
  let ι := algebraMap P.F (P.E s)
  let cE := c.map ι.toMonoidHom
  let r : E'ˣ := cE / q
  have hπs : ι π₁.val = ι π₀.val * cE.val * star cE.val := by
    change ι π₁.val = ι π₀.val * ι c.val * star (ι c.val)
    rw [hπ, map_mul, map_mul, map_star_CM]
  have hjrel : W.j * r.val * star r.val = W₀.j :=
    polarizer_principal_quotient (E := P.E s) cE q ((map_ne_zero ι).2 π₀.ne_zero) hπs hj hJ
  have hp : (principalIdele c).map (finAdeleIncl P.F (P.E s)).toMonoidHom = principalIdele cE :=
    Units.ext (adeleMap_algebraMap (algebraMap P.F (P.E s)) c.val)
  have hαrel : (show (𝔸f E')ˣ from W.α) = principalIdele r * W₀.α := by
    change (show (𝔸f (P.E s))ˣ from W.α) = principalIdele (cE / q) * (show (𝔸f (P.E s))ˣ from W₀.α)
    rw [hα, hA, map_mul, hp, map_div]
    simp only [← mul_assoc, div_mul_cancel]
  have hχ (z : 𝔸f E') (hz : z ∈ Ô E') :
      @stdLattice.semichar E' Unit _ _ W _ (fun _ ↦ z) = @stdLattice.semichar E' Unit _ _ W₀ _ (fun _ ↦ z) :=
    (hs (fun _ : Unit ↦ z) (fun _ ↦ hz)).symm.trans (hsemi z hz)
  let D := weilDataChange_principalRescale W W₀ r hjrel hαrel (selfDualAddChar_principal W W₀ r hjrel hαrel) hχ
  have jets := transport_rankOneVacuumJetConj D rfl hjets
  refine ⟨c, π₁, W, hπ, hd, hs, rate, D, rfl, jets, hn', hi', hj, hα,
    fun z hz ↦ (hsemi z hz).trans (D.semichar_eq z hz).symm,
    fun w ↦ D.phase w * t w, fun w ↦ mul_ne_zero (D.phase_ne_zero _) (ht₀ _), ?_, jets⟩
  intro v
  rw [norm_mul, D.norm_phase, one_mul]
  exact hμ v

include ht

/-- The principal bottom normalization of a geometric frame gives one raw datum
with its bounded polarization and the principal change to the marked frame. -/
theorem exists_raw_of_principal_stage_frame_with_change :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (c π₁ : P.Fˣ) (W : WeilData E'),
      π₁.val = π₀.val * c.val * star c.val ∧
      (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      (∀ w : InfinitePlace E', ERH.VacuumDescent.uniformGaussianRate P ≤ Real.pi * (Φ w W.j).im) ∧
      (∃ D : WeilDataChange W W₀ (c.map (algebraMap P.F (P.E s)).toMonoidHom / q), D.u = 1) ∧
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ)
        W π₁ (principalIdele c * b₀) := by
  obtain ⟨t, ht₀, hμ, hjets⟩ := ht
  obtain ⟨c, π₁, W, hπ, hd, hs, rate, D, hu, _, raw⟩ :=
    exists_raw_of_principal_stage_frame_at_scale P s s₀ F μ σ π₀ b₀ q W₀ hn hi hJ hA hsemi
      t ht₀ hμ hjets
  exact ⟨c, π₁, W, hπ, hd, hs, rate, ⟨D, hu⟩, raw⟩

/-- The principal bottom normalization of a geometric frame gives one raw datum
with the displayed bottom scalar, polarizer, and finite characters. -/
theorem exists_raw_of_principal_stage_frame_with_scalar :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (c π₁ : P.Fˣ) (W : WeilData E'),
      π₁.val = π₀.val * c.val * star c.val ∧
      (∀ z : 𝔸f (P.E s), σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ)
        W π₁ (principalIdele c * b₀) := by
  obtain ⟨c, π₁, W, hπ, hd, hs, _, _, raw⟩ := exists_raw_of_principal_stage_frame_with_change
    P s s₀ F μ σ π₀ b₀ q W₀ hn hi hJ hA hsemi ht
  exact ⟨c, π₁, W, hπ, hd, hs, raw⟩

/-- The raw CM target needs the geometric class to descend to the bottom only
modulo one stage principal idele. Transport along that scalar and the bottom
normalization preserves the logarithms of the marked tangent scales. -/
theorem exists_raw_of_principal_stage_frame :
    ∃ (π₁ : P.Fˣ) (b : (𝔸f P.F)ˣ) (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      @IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ σ (CMType.conjBy σ).toPlaceEmbedding.Φ
        (CMType.conjBy σ).toPlaceEmbedding.mk_Φ (placeEquivOfRingEquiv (P.E s) σ) W π₁ b := by
  obtain ⟨c, π₁, W, _, _, _, h⟩ := exists_raw_of_principal_stage_frame_with_scalar
    P s s₀ F μ σ π₀ b₀ q W₀ hn hi hJ hA hsemi ht
  exact ⟨π₁, principalIdele c * b₀, W, h⟩

end

end ConjugateCMWeilData

end ERH.IntrinsicWeil

end
